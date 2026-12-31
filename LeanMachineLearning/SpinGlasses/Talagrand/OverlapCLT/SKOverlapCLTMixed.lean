/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Global.SKOverlapCLTGlobalGaussian
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianMomentBound
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogRpow
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
import LeanMachineLearning.ForMathlib.Analysis.RatioBound
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Pair.SKOverlapCLTPairGaussian
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Single.SKOverlapCLTSingleFinal
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint

/-!
# Theorem 1.10.1 (Talagrand, Eq. (1.290)): the mixed moments of the overlaps

The T-moment `νT s` of a finite family of pair, single and global factors is, up to
`O(card s + 1)`, the product of Gaussian moments: the pair factors with the same ordered pair of
replica labels share a Gaussian of variance `A²/(N+1)` (Proposition 1.10.4), the single factors with
the same replica label share a Gaussian of variance `B²/(N+1)` (Proposition 1.10.5), and the global
factors are the powers of one Gaussian of variance `C²/(N+1)` (the induction of Section 1.10).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Nat

namespace SpinGlasses

/-- The sizes of the classes partition the selected factors. -/
private theorem card_filter_eq_sum_class {J ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset J)
    (P : J → Prop) [DecidablePred P] (f : J → ι) :
    (s.filter P).card = ∑ k : ι, (s.filter fun j => P j ∧ f j = k).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (s := s.filter P) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.filter_filter]

/-- Removing the factors with two centred replicas does not change a class of factors with one
centred replica. -/
private theorem filter_filter_not_and_eq_filter {J R : Type*} [DecidableEq R] (L S : J → Bool)
    (a : J → R) (s : Finset J) (k : R) :
    ((s.filter fun j => ¬(L j = true ∧ S j = true)).filter
      fun j => (L j = true ∧ S j = false) ∧ a j = k) =
      s.filter fun j => (L j = true ∧ S j = false) ∧ a j = k := by
  rw [Finset.filter_filter]
  exact Finset.filter_congr fun j _ => and_iff_right_of_imp fun hj h => by simp [hj.1.2] at h

/-- The factors without a centred replica are those left after removing the factors with one and
with two centred replicas. -/
private theorem filter_not_filter_not_and_eq_filter {J : Type*} (L S : J → Bool)
    (s : Finset J) (hnorm : ∀ j ∈ s, ¬(L j = true ∧ S j = true) → S j = false) :
    ((s.filter fun j => ¬(L j = true ∧ S j = true)).filter
      fun j => ¬(L j = true ∧ S j = false)) = s.filter fun j => L j = false ∧ S j = false := by
  rw [Finset.filter_filter]
  refine Finset.filter_congr fun j hj => ?_
  have hj := hnorm j hj
  cases hL : L j <;> cases hS : S j <;> simp [hL, hS] at hj ⊢

/-- The factors other than the pairs are the single factors, sorted by the label of the centred
replica, and the global factors. -/
private theorem card_filter_not_and_eq_sum_class_add {J R : Type*} [Fintype R] [DecidableEq R]
    (L S : J → Bool) (a : J → R) (s : Finset J)
    (hnorm : ∀ j ∈ s, ¬(L j = true ∧ S j = true) → S j = false) :
    (s.filter fun j => ¬(L j = true ∧ S j = true)).card =
      (∑ k, (s.filter fun j => (L j = true ∧ S j = false) ∧ a j = k).card) +
        (s.filter fun j => L j = false ∧ S j = false).card := by
  rw [← card_filter_add_card_filter_not fun j => L j = true ∧ S j = false,
    filter_not_filter_not_and_eq_filter L S s hnorm, card_filter_eq_sum_class _ _ a]
  simp only [filter_filter_not_and_eq_filter L S a s]

/-- The mean of a product of factors with the same constant value. -/
private theorem integral_prod_eq_pow_card {Ω J 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Finset J} {f : J → Ω → 𝕜} {c : 𝕜}
    (h : ∀ j ∈ s, ∀ ω, f j ω = c) : ∫ ω, ∏ j ∈ s, f j ω ∂μ = c ^ s.card := by
  simp [prod_eq_pow_card fun j hj => h j hj _]

/-- **Theorem 1.10.1 (Eq. (1.290)), enumerated form.** The moment `νT s` of a finite family of
pair, single and global factors is the product of the Gaussian moments of the three classes, up
to `O(card s + 1)`. The single factors are normalized as `(L,S) = (true,false)`. -/
theorem sk_T_mixed_gaussian_moment_uniform
    {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R J : Type*} [Fintype R] [LinearOrder R]
    (L S : J → Bool) (a b : J → R) (s : Finset J)
    (hnorm : ∀ j ∈ s, ¬(L j = true ∧ S j = true) → S j = false)
    (hord : ∀ j ∈ s, L j = true → S j = true → a j < b j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q qhat : ℝ), (β, h, q) ∈ Θ →
      ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 = qhat → ∀ N : ℕ,
      ∀ bmean : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ,
      (∀ g i, bmean g i = ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ)
        ∂(Measure.count.tilted ((skEnergy% N β h) g))) →
    |(∫ g, ∫ ρ : R → Fin (N + 1) → ℤˣ, ∏ j ∈ s, (((N + 1 : ℝ)⁻¹ * ∑ i,
          (if L j then (ρ (a j) i : ℝ) - bmean g i else bmean g i) *
          (if S j then (ρ (b j) i : ℝ) - bmean g i else bmean g i)) -
            (if L j || S j then 0 else q))
          ∂(Measure.pi fun _ : R => Measure.count.tilted ((skEnergy% N β h) g))
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
        (∏ κ : R × R, ∫ x : ℝ,
          (Real.sqrt (skPairLimitVariance β q qhat / (N + 1 : ℝ)) * x) ^
            (s.filter fun j => (L j = true ∧ S j = true) ∧ (a j, b j) = κ).card
            ∂gaussianReal 0 1) *
        (∏ k : R, ∫ x : ℝ, (Real.sqrt (skSingleLimitVariance β q qhat / (N + 1 : ℝ)) * x) ^
            (s.filter fun j => (L j = true ∧ S j = false) ∧ a j = k).card ∂gaussianReal 0 1) *
        ∫ x : ℝ, (Real.sqrt (skGlobalLimitVariance β q qhat / (N + 1 : ℝ)) * x) ^
          (s.filter fun j => L j = false ∧ S j = false).card ∂gaussianReal 0 1| ≤
      C / ((N : ℝ) + 1) ^ (((s.card + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨A₀, hA₀, hbd⟩ := hΘ.exists_bound
  have hA₀0 : 0 < A₀ := one_pos.trans_le hA₀
  let sn : Finset J := s.filter fun j => ¬(L j = true ∧ S j = true)
  let sg : Finset J := s.filter fun j => L j = false ∧ S j = false
  let cP : R × R → ℕ := fun κ =>
    (s.filter fun j => (L j = true ∧ S j = true) ∧ (a j, b j) = κ).card
  let cS : R → ℕ := fun k => (s.filter fun j => (L j = true ∧ S j = false) ∧ a j = k).card
  obtain ⟨C₁, hC₁0, hC₁⟩ := sk_T_pair_gaussian_moment_uniform hΘ L S a b s hord
  obtain ⟨C₂, hC₂0, hC₂⟩ := sk_T_single_gaussian_moment_uniform hΘ L S a b sn fun j hj =>
    hnorm j (mem_filter.1 hj).1 (mem_filter.1 hj).2
  obtain ⟨C₃, hC₃0, hC₃⟩ := sk_T_global_gaussian_moment_uniform hΘ sg.card
  have hc₁ : s.card = (∑ κ, cP κ) + sn.card :=
    (card_filter_add_card_filter_not fun j => L j = true ∧ S j = true).symm.trans
      (congrArg (· + _) (card_filter_eq_sum_class s _ fun j => (a j, b j)))
  have hc₂ : sn.card = (∑ k, cS k) + sg.card :=
    card_filter_not_and_eq_sum_class_add L S a s hnorm
  have hcS (k : R) : (sn.filter _) = _ := filter_filter_not_and_eq_filter L S a s k
  have hsg : (sn.filter _) = sg := filter_not_filter_not_and_eq_filter L S s hnorm
  let MP : ℝ := (∏ κ, ((cP κ)! : ℝ)) * Real.sqrt (A₀ ^ 2) ^ (∑ κ, cP κ)
  let MS : ℝ := (∏ k, ((cS k)! : ℝ)) * Real.sqrt (A₀ ^ 2) ^ (∑ k, cS k)
  refine ⟨C₁ + MP * C₂ + MP * MS * C₃, by positivity,
    fun β h q qhat hx hqhat N bmean hb => ?_⟩
  have hfix := hΘ.fixedPoint hx
  let νT : Finset J → ℝ := fun s => ∫ g, ∫ ρ : R → Fin (N + 1) → ℤˣ, ∏ j ∈ s, (((N + 1 : ℝ)⁻¹ * ∑ i,
            (if L j then (ρ (a j) i : ℝ) - bmean g i else bmean g i) *
            (if S j then (ρ (b j) i : ℝ) - bmean g i else bmean g i)) -
              (if L j || S j then 0 else q))
    ∂(Measure.pi fun _ : R => Measure.count.tilted ((skEnergy% N β h) g))
    ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
  have hZ : νT sg = ∫ g, (((N + 1 : ℝ)⁻¹ * ∑ i, bmean g i * bmean g i) - q) ^ sg.card
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) :=
    integral_congr_ae (ae_of_all _ fun g => integral_prod_eq_pow_card fun j hj ρ => by
      simp [(mem_filter.1 hj).2])
  subst hqhat
  obtain rfl : bmean = _ := funext₂ hb
  obtain ⟨-, -, hB0, hB2⟩ := sk_single_variance_coefficient_bounds hA₀0 hfix rfl (hbd hx).2
  obtain ⟨hA0, hA1⟩ := div_mem_Icc_of_inv_le hA₀0 (hbd hx).2
    (tanh_fourth_sub_two_mul_add_one_mem_Icc_of_fixedPoint hfix)
  have e₂ := hC₂ β h q _ hx rfl N _ (fun _ _ => rfl) νT (fun _ => rfl)
  simp only [hsg, hcS] at e₂
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  exact Real.abs_sub_mul_mul_le_div_rpow hN hC₂0.le hC₃0.le (hC₁ β h q hx N _ _ νT _ rfl
    (fun _ _ => rfl) (fun _ => rfl) rfl) e₂
    ((congrArg (|· - _|) hZ).trans_le (hC₃ β h q _ hx rfl N _ fun _ _ => rfl))
    (abs_prod_integral_pow_scaled_gaussianReal_le_div_rpow cP hN hA0
      (hA1.trans (le_self_pow₀ hA₀ two_ne_zero)))
    (abs_prod_integral_pow_scaled_gaussianReal_le_div_rpow cS hN hB0 hB2)
    (by rw [hc₁]; push_cast; ring) (by rw [hc₁, hc₂]; push_cast; ring)

end SpinGlasses

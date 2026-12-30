/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Analysis.RatioBound
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Subtype
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Single.SKOverlapCLTSingleII
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianClassRecurrence
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Contractions.SKOverlapCLTFreshMoments
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Contractions.SKOverlapCLTRecurrence
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Single.SKOverlapCLTSingleRecurrence
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKSecondMoment
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint

/-!
# The single-factor recurrence (1.320) and Proposition 1.10.5

The recurrence with the term II explicit and the evaluation (1.319) give Talagrand's Eq. (1.320).
Converted to `T`-moments by (1.305), it is the input of the generic Gaussian class reference
`exists_gaussian_class_moment_error_smul`, which then proves Proposition 1.10.5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- Combining the recurrence, the evaluation of the term II and the replacement of the truncated
by the full product, whose errors have the rates `1 / r`, `1 / r` and `1 / r'`. The last rate is
compensated by the size `A / n` of the coefficient `c₂`. -/
private theorem abs_single_recurrence_sub_le {A F D' Dm II κ a₁ d w m c₂ C₁ C₂ C₃ n r r' : ℝ}
    (ht : |κ * d| ≤ A) (hm : 0 ≤ m) (hc : c₂ ∈ Set.Icc 0 (A / n)) (hn : 0 < n)
    (hr' : 0 < r') (hrr : m ≠ 0 → r = n * r')
    (h₁ : |(1 - κ * a₁) * F - w * D' - κ * d * II| ≤ C₁ / r)
    (h₂ : |II - m * c₂ * Dm| ≤ C₂ / r) (h₃ : |D' - Dm| ≤ C₃ / r') :
    |(1 - κ * a₁) * F - (w + κ * d * m * c₂) * D'| ≤ (C₁ + A * C₂ + A ^ 2 * m * C₃) / r := by
  have hA : 0 ≤ A := (abs_nonneg _).trans ht
  have e₃ : |κ * d * m * c₂| * |Dm - D'| ≤ A ^ 2 * m * C₃ / r := by
    obtain rfl | hm0 := eq_or_ne m 0
    · simp
    · have habs : |κ * d * m * c₂| = |κ * d| * m * c₂ := by
        rw [abs_mul, abs_mul, abs_of_nonneg hm, abs_of_nonneg hc.1]
      rw [hrr hm0, habs, abs_sub_comm]
      calc |κ * d| * m * c₂ * |D' - Dm| ≤ A * m * (A / n) * (C₃ / r') := by
            have := hc.1
            gcongr
            exact hc.2
        _ = _ := by field_simp
  calc |(1 - κ * a₁) * F - (w + κ * d * m * c₂) * D'| =
        |((1 - κ * a₁) * F - w * D' - κ * d * II) + κ * d * (II - m * c₂ * Dm) +
          κ * d * m * c₂ * (Dm - D')| := by ring_nf
    _ ≤ C₁ / r + A * (C₂ / r) + A ^ 2 * m * C₃ / r := by
        refine (abs_add_three _ _ _).trans (add_le_add_three h₁ ?_ ((abs_mul _ _).trans_le e₃))
        exact abs_mul_le_mul_of_abs_le ht h₂
    _ = _ := by ring

/-- **Eq. (1.320) for the fresh-factor products.** The recurrence of the leading single factor
with the term II evaluated: the leading product is the multiplicity `|cls| - 1` times
`(q - q̂)(1 + β² A²)/(N+1)` times the product with two members of the class deleted, up to
`O(k+1)`; here `A²` is `skPairLimitVariance β q q̂`. -/
theorem sk_cavity_fresh_single_recurrence_final_uniform
    {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R J : Type*} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    (L S : J → Bool) (hnp : ∀ j, S j = false) (p : J) (hLp : L p = true)
    (a b : J → R) (u₀ : J)
    (href : ((Finset.univ.filter fun u => L u = true ∧ S u = false ∧ a u = a p).erase p).Nonempty →
      u₀ ∈ (Finset.univ.filter fun u => L u = true ∧ S u = false ∧ a u = a p).erase p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q qhat : ℝ), (β, h, q) ∈ Θ →
      ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 = qhat → ∀ N : ℕ,
      ∀ U : J → ((R ⊕ (J ⊕ J)) → Fin (N + 1) → ℤˣ) → ℝ,
        U = skReplicaOverlapStat% (N + 1) N q L S a b →
      ∀ ν : (((R ⊕ (J ⊕ J)) → Fin (N + 1) → ℤˣ) → ℝ) → ℝ, (∀ f, ν f = ∫ g, ∫ σ, f σ
        ∂(Measure.pi fun _ : R ⊕ (J ⊕ J) => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) →
    |(1 - β ^ 2 * (1 - 4 * q + 3 * qhat)) * ν (fun σ => ∏ j, U j σ) -
      ((q - qhat) / (N + 1 : ℝ)) *
        (((univ.filter fun u => L u = true ∧ S u = false ∧ a u = a p).card - 1 : ℕ) : ℝ) *
        (1 + β ^ 2 * skPairLimitVariance β q qhat) *
        ν (fun σ => ∏ j ∈ (Finset.univ.erase p).erase u₀, U j σ)| ≤
      C / ((N : ℝ) + 1) ^ (((Fintype.card J + 1 : ℕ) : ℝ) / 2) := by
  have hLS : ∀ j, S j = true → L j = true := fun j hs => by simp [hnp j] at hs
  have hab : ∀ j, L j = true → S j = true → a j ≠ b j := fun j _ hs => by simp [hnp j] at hs
  obtain ⟨C₁, hC₁0, hC₁⟩ := sk_cavity_fresh_single_recurrence_uniform hΘ L S hLS p hLp
    (hnp p) a b hab u₀ href
  obtain ⟨C₂, hC₂0, hC₂⟩ := sk_cavity_single_II_eval_uniform hΘ L S hnp p hLp a b u₀ href
  obtain ⟨C₃, hC₃0, hC₃⟩ := sk_fresh_prod_full_trunc_uniform hΘ L S a b hab
    ((Finset.univ.erase p).erase u₀)
  let clsF : Finset J := Finset.univ.filter fun u => L u = true ∧ S u = false ∧ a u = a p
  obtain ⟨A₀, hA₀, hbd⟩ := hΘ.exists_bound
  have hA₀0 : 0 < A₀ := one_pos.trans_le hA₀
  have hCpos : 0 < C₁ + A₀ * C₂ + A₀ ^ 2 * ((clsF.card - 1 : ℕ) : ℝ) * C₃ + 1 := by positivity
  refine ⟨_, hCpos, fun β h q qhat hx hqhat N U hU ν hν => ?_⟩
  subst hqhat
  have hfix := hΘ.fixedPoint hx
  let cls : Finset J := univ.filter fun u => L u = true ∧ S u = false ∧ a u = a p
  have hc := div_one_sub_sq_mul_div_bounds (N := N) hA₀0
    (tanh_fourth_sub_two_mul_add_one_mem_Icc_of_fixedPoint hfix) (hbd hx).2
  rw [← skPairLimitVariance_def] at hc
  have ht : |β ^ 2 * (q - ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1)| ≤
      A₀ := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg β)]
    exact (mul_le_of_le_one_right (sq_nonneg β)
      (abs_sub_integral_tanh_fourth_le_one_of_fixedPoint hfix)).trans (hbd hx).1
  have hr : ((cls.card - 1 : ℕ) : ℝ) ≠ 0 → ((N : ℝ) + 1) ^ (((Fintype.card J + 1 : ℕ) : ℝ) / 2) =
      ((N : ℝ) + 1) * ((N : ℝ) + 1) ^
        ((((((Finset.univ : Finset J).erase p).erase u₀).card + 1 : ℕ) : ℝ) / 2) := fun hm => by
    have hne : (cls.erase p).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (by simp [cls, hLp, hnp p])]
      exact Nat.pos_of_ne_zero (Nat.cast_ne_zero.1 hm)
    exact rpow_card_erase_erase p u₀ (Finset.ne_of_mem_erase (href hne)) N
  have h₃ := hC₃ β h q hx N
  rw [← hU] at h₃
  simp only [← hν] at h₃
  have key := abs_single_recurrence_sub_le ht (Nat.cast_nonneg _) hc (by positivity)
    (by positivity) hr (hC₁ β h q _ hx rfl N U hU _ rfl ν hν _ fun _ _ => rfl)
    (by simpa only [← hν] using hC₂ β h q hx N _ rfl _ (fun _ _ => rfl) _ rfl) h₃
  refine (congrArg abs ?_).trans_le (key.trans ?_)
  · ring
  · exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

/-- **Eq. (1.320) for `T`-moments on an arbitrary finite set of factors.** -/
theorem sk_T_single_recurrence_finset_uniform
    {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R J : Type*} [Fintype R] [DecidableEq R] [DecidableEq J]
    (L S : J → Bool) (s : Finset J) (hnp : ∀ j ∈ s, S j = false) (p : J) (hp : p ∈ s)
    (hLp : L p = true) (a b : J → R) (u₀ : J) (hu₀ : u₀ ∈ s)
    (href : ((s.filter fun u => L u = true ∧ S u = false ∧ a u = a p).erase p).Nonempty →
      u₀ ∈ (s.filter fun u => L u = true ∧ S u = false ∧ a u = a p).erase p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q qhat : ℝ), (β, h, q) ∈ Θ →
      ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 = qhat → ∀ N : ℕ,
      ∀ bmean : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ,
      (∀ g i, bmean g i = ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ)
        ∂(Measure.count.tilted ((skEnergy% N β h) g))) →
      ∀ νT : Finset J → ℝ, (∀ t, νT t = ∫ g, ∫ ρ : R → Fin (N + 1) → ℤˣ,
        ∏ j ∈ t, (((N + 1 : ℝ)⁻¹ * ∑ i,
          (if L j then (ρ (a j) i : ℝ) - bmean g i else bmean g i) *
          (if S j then (ρ (b j) i : ℝ) - bmean g i else bmean g i)) -
            (if L j || S j then 0 else q))
        ∂(Measure.pi fun _ : R => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) →
    |(1 - β ^ 2 * (1 - 4 * q + 3 * qhat)) * νT s -
      ((q - qhat) / (N + 1 : ℝ)) *
        (((s.filter fun u => L u = true ∧ S u = false ∧ a u = a p).card - 1 : ℕ) : ℝ) *
        (1 + β ^ 2 * skPairLimitVariance β q qhat) * νT ((s.erase p).erase u₀)| ≤
      C / ((N : ℝ) + 1) ^ (((s.card + 1 : ℕ) : ℝ) / 2) := by
  let p' : s := ⟨p, hp⟩
  let u' : s := ⟨u₀, hu₀⟩
  have href' : (((univ : Finset s).filter fun u =>
      L u.val = true ∧ S u.val = false ∧ a u.val = a p).erase p').Nonempty →
      u' ∈ ((univ : Finset s).filter fun u =>
        L u.val = true ∧ S u.val = false ∧ a u.val = a p).erase p' := by
    rintro ⟨v, hv⟩
    simp only [mem_erase, mem_filter, mem_univ, true_and, ne_eq, Subtype.ext_iff] at hv ⊢
    have hu := href ⟨v, mem_erase.2 ⟨hv.1, mem_filter.2 ⟨v.property, hv.2⟩⟩⟩
    exact ⟨ne_of_mem_erase hu, (mem_filter.1 (mem_of_mem_erase hu)).2⟩
  obtain ⟨C, hC0, hC⟩ := sk_cavity_fresh_single_recurrence_final_uniform hΘ
    (fun j : s => L j.val) (fun j : s => S j.val) (fun j => hnp j.val j.property) p' hLp
    (fun j : s => a j.val) (fun j : s => b j.val) u' href'
  refine ⟨C, hC0, fun β h q qhat hx hqhat N bmean hb νT hνT => ?_⟩
  have h1 := hC β h q qhat hx hqhat N _ rfl _ (fun _ => rfl)
  have havg (t : Finset s) (t' : Finset J) (ht : ∀ f : J → ℝ, ∏ j ∈ t, f j = ∏ j ∈ t', f j) :=
    (hνT t').trans (Eq.trans (by simp only [← ht]) (sk_flagged_T_moment_eq_fresh N q hb
      (fun j : s => a j.val) (fun j => b j.val) (fun j => L j.val) (fun j => S j.val) t))
  have hcard := card_univ_filter_coe s fun u => L u = true ∧ S u = false ∧ a u = a p
  rw [havg univ s (prod_coe_sort s), havg _ _ (prod_univ_erase_erase_coe s p' u'), ← hcard,
    ← Fintype.card_coe s]
  exact h1

/-- The coefficients of Eq. (1.320) are bounded: if `1 - β² α ≥ A⁻¹` for `α = 1 - 2q + q̂`, then
`q - q̂ ≥ 0`, the denominator is at least `A⁻¹`, and the variance `skSingleLimitVariance β q q̂`
lies in `[0, A²]`. -/
theorem sk_single_variance_coefficient_bounds {β h q qhat A : ℝ} (hA : 0 < A)
    (hfix : ∫ t : ℝ, Real.tanh (β * Real.sqrt q * t + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hqhat : qhat = ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1)
    (hAT : A⁻¹ ≤ 1 - β ^ 2 * (qhat - 2 * q + 1)) :
    0 ≤ q - qhat ∧ A⁻¹ ≤ 1 - β ^ 2 * (1 - 4 * q + 3 * qhat) ∧
      0 ≤ skSingleLimitVariance β q qhat ∧ skSingleLimitVariance β q qhat ≤ A ^ 2 := by
  rw [skSingleLimitVariance_def, skPairLimitVariance_def]
  set α : ℝ := qhat - 2 * q + 1 with hα'
  have hd : q - qhat ∈ Set.Icc 0 1 := hqhat ▸ sub_integral_tanh_fourth_mem_Icc_of_fixedPoint hfix
  have hα : A⁻¹ ≤ 1 - β ^ 2 * α := hAT
  have hα0 : 0 < 1 - β ^ 2 * α := (inv_pos.2 hA).trans_le hα
  have hden : A⁻¹ ≤ 1 - β ^ 2 * (1 - 4 * q + 3 * qhat) := by
    refine hα.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg β)) 1)
    linarith only [hd.1, hα']
  have he : 1 + β ^ 2 * (α / (1 - β ^ 2 * α)) = (1 - β ^ 2 * α)⁻¹ := by
    field_simp
    ring
  have hn : (q - qhat) * (1 - β ^ 2 * α)⁻¹ ∈ Set.Icc 0 A :=
    ⟨mul_nonneg hd.1 (inv_pos.2 hα0).le,
      (mul_le_mul hd.2 (inv_le_of_inv_le₀ hA hα) (inv_pos.2 hα0).le zero_le_one).trans_eq
        (one_mul A)⟩
  rw [he]
  refine ⟨hd.1, hden, div_nonneg hn.1 ((inv_pos.2 hA).le.trans hden), ?_⟩
  exact (le_abs_self _).trans ((abs_div_le_mul_of_inv_le hA hden
    ((abs_of_nonneg hn.1).trans_le hn.2)).trans_eq (sq A).symm)

/-- **Proposition 1.10.5 (Eq. (1.314)), enumerated form.** Every single factor class contributes
the Gaussian moments of variance `B²/(N+1)` of its size, with `B² = skSingleLimitVariance β q q̂`,
times the actual moment of the non-single factors, up to `O(k+1)`. -/
theorem sk_T_single_gaussian_moment_uniform
    {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R J : Type*} [Fintype R] [DecidableEq R]
    (L S : J → Bool) (a b : J → R) (s : Finset J) (hnp : ∀ j ∈ s, S j = false) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q qhat : ℝ), (β, h, q) ∈ Θ →
      ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 = qhat → ∀ N : ℕ,
      ∀ bmean : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ,
      (∀ g i, bmean g i = ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ)
        ∂(Measure.count.tilted ((skEnergy% N β h) g))) →
      ∀ νT : Finset J → ℝ, (∀ t, νT t = ∫ g, ∫ ρ : R → Fin (N + 1) → ℤˣ,
        ∏ j ∈ t, (((N + 1 : ℝ)⁻¹ * ∑ i,
          (if L j then (ρ (a j) i : ℝ) - bmean g i else bmean g i) *
          (if S j then (ρ (b j) i : ℝ) - bmean g i else bmean g i)) -
            (if L j || S j then 0 else q))
        ∂(Measure.pi fun _ : R => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) →
    |νT s - (∏ k : R, ∫ x : ℝ,
        (Real.sqrt (skSingleLimitVariance β q qhat / (N + 1 : ℝ)) * x) ^
          (s.filter fun j => (L j = true ∧ S j = false) ∧ a j = k).card ∂gaussianReal 0 1) *
      νT (s.filter fun j => ¬(L j = true ∧ S j = false))| ≤
      C / ((N : ℝ) + 1) ^ (((s.card + 1 : ℕ) : ℝ) / 2) := by
  classical
  obtain ⟨A₀, hA₀, hbd⟩ := hΘ.exists_bound
  have hA₀0 : 0 < A₀ := one_pos.trans_le hA₀
  let P : J → Prop := fun j => L j = true ∧ S j = false
  let qhat : ℝ × ℝ × ℝ → ℝ := fun θ =>
    ∫ t : ℝ, Real.tanh (θ.1 * t * Real.sqrt θ.2.2 + θ.2.1) ^ 4 ∂gaussianReal 0 1
  let c : ℝ × ℝ × ℝ → ℝ := fun θ => skSingleLimitVariance θ.1 θ.2.2 (qhat θ)
  have hc : ∀ θ ∈ Θ, c θ ∈ Set.Icc 0 (A₀ ^ 2) := fun θ hθ =>
    (sk_single_variance_coefficient_bounds hA₀0 (hΘ.fixedPoint hθ) rfl (hbd hθ).2).2.2
  let m : ℝ × ℝ × ℝ → (N : ℕ) → (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ := fun θ N g i =>
    ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ) ∂(Measure.count.tilted ((skEnergy% N θ.1 θ.2.1) g))
  let F : ℝ × ℝ × ℝ → ℕ → Finset J → ℝ := fun θ N s =>
    ∫ g, ∫ ρ : R → Fin (N + 1) → ℤˣ, ∏ j ∈ s, (((N + 1 : ℝ)⁻¹ * ∑ i,
        (if L j then (ρ (a j) i : ℝ) - m θ N g i else m θ N g i) *
        (if S j then (ρ (b j) i : ℝ) - m θ N g i else m θ N g i)) -
          (if L j || S j then 0 else θ.2.2))
      ∂(Measure.pi fun _ : R => Measure.count.tilted ((skEnergy% N θ.1 θ.2.1) g))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
  obtain ⟨K, hK, hK'⟩ := exists_gaussian_class_moment_error_smul (J := J) (ι := R) P a (· ∈ Θ) F c
    (A₀ ^ 2) (fun θ hθ => (hc θ hθ).1)
    (fun θ hθ => (abs_of_nonneg (hc θ hθ).1).trans_le (hc θ hθ).2) s
    (fun s hs p u hps hP hus href => by
      simp only [P, and_assoc] at href ⊢
      obtain ⟨C, hC0, hC⟩ := sk_T_single_recurrence_finset_uniform hΘ L S s
        (fun j hj => hnp j (hs hj)) p hps hP.1 a b u hus href
      refine ⟨A₀ * C, by positivity, ?_⟩
      rintro ⟨β, h, q⟩ hθ N
      have hD := (sk_single_variance_coefficient_bounds hA₀0 (hΘ.fixedPoint hθ) rfl (hbd hθ).2).2.1
      refine Eq.trans_le ?_ ((abs_sub_div_mul_le_of_inv_le _ _ _ hA₀0 hD (hC β h q _ hθ rfl N _
        (fun _ _ => rfl) (F (β, h, q) N) (fun _ => rfl))).trans_eq
        (mul_div_assoc _ _ _).symm)
      rw [smul_eq_mul]
      exact congrArg abs (by rw [show c (β, h, q) = _ from skSingleLimitVariance_def ..]; ring))
  refine ⟨K, hK, fun β h q qhat hx hqhat N bmean hb νT hνT => ?_⟩
  subst hqhat
  obtain rfl : bmean = _ := funext₂ hb
  obtain rfl : νT = _ := funext hνT
  exact hK' (β, h, q) hx N

end SpinGlasses

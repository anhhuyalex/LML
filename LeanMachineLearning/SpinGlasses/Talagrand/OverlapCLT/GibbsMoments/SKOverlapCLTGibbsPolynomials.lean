/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.SKOverlapCLTMixed
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.GibbsMoments.SKOverlapCLTLiveMoments
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.FiniteProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FreshReplicas
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
import Mathlib.Order.Sum.Order
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.Probability.Moments.FiniteRecurrence

/-!
# Conditional moments of products of finite linear combinations

Talagrand (1.292)--(1.294) compares a normalized conditional Gibbs moment with a nonrandom
Gaussian moment. We prove this for arbitrary products of finite linear combinations of the pair
and single factors, with one family of independent Gaussian coordinates as reference.

The mean over the disorder is the mixed-moment theorem (1.290), expanded over the monomials. The
square of the conditional moment is the conditional moment of the doubled family of factors, on
two disjoint copies of the replicas. The estimate of the mean therefore applies to the square as
well, and the two estimates together bound the mean-square error.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real ENNReal

universe u v w

namespace SpinGlasses

/-- **Talagrand (1.291) for enumerated factors.** The normalized moment of a finite product of pair
and single factors is, up to `C / sqrt (N+1)`, the mean of the corresponding product of independent
Gaussian coordinates. -/
theorem sk_T_normalized_gaussian_moment_uniform
    {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R : Type u} [Fintype R] [LinearOrder R] {K : Type v} [Fintype K] (S : K → Bool)
    (a b : K → R) (hord : ∀ j, S j = true → a j < b j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ → ∀ (N : ℕ)
      (E : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ), E = (skEnergy% N β h) →
      ∀ bmean : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ,
      (∀ g i, bmean g i = ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ) ∂(Measure.count.tilted (E g))) →
      ∀ qhat : ℝ, qhat = ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 →
      |((N : ℝ) + 1) ^ ((Fintype.card K : ℝ) / 2) *
          (∫ g, ∫ ρ : R → Fin (N + 1) → ℤˣ,
            ∏ j, (N + 1 : ℝ)⁻¹ * ∑ i, ((ρ (a j) i : ℝ) - bmean g i) *
              (if S j then (ρ (b j) i : ℝ) - bmean g i else bmean g i)
            ∂(Measure.pi fun _ : R => Measure.count.tilted (E g))
            ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
        ∫ z : (R × R) ⊕ R → ℝ, ∏ j,
          (if S j then √(skPairLimitVariance β q qhat) * z (.inl (a j, b j))
            else √(skSingleLimitVariance β q qhat) * z (.inr (a j)))
          ∂(Measure.pi fun _ : (R × R) ⊕ R => gaussianReal 0 1)| ≤
        C / Real.sqrt ((N : ℝ) + 1) := by
  obtain ⟨C, hC0, hC⟩ := sk_T_mixed_gaussian_moment_uniform hΘ (fun _ => true) S a b univ
    (by simp) fun j _ _ => hord j
  refine ⟨C, hC0, ?_⟩
  rintro β h q hx N E rfl bmean hb qhat rfl
  obtain rfl : bmean = _ := funext fun g => funext fun i => hb g i
  have hm : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h := hC β h q _ hx rfl N _ fun _ _ => rfl
  set A2 : ℝ := skPairLimitVariance β q _
  set B2 : ℝ := skSingleLimitVariance β q _
  let d : K → (R × R) ⊕ R := fun j => if S j then .inl (a j, b j) else .inr (a j)
  let σ : (R × R) ⊕ R → ℝ := Sum.elim (fun _ => √A2) fun _ => √B2
  have hP (κ : R × R) : (univ.filter fun j => S j = true ∧ (a j, b j) = κ) =
      univ.filter fun j => d j = .inl κ :=
    filter_congr fun j _ => by cases hs : S j <;> simp [d, hs]
  have hS (k : R) : (univ.filter fun j => S j = false ∧ a j = k) =
      univ.filter fun j => d j = .inr k :=
    filter_congr fun j _ => by cases hs : S j <;> simp [d, hs]
  have hG := integral_prod_pi (fun _ : (R × R) ⊕ R => gaussianReal 0 1) d
    fun κ x => σ κ / √((N : ℝ) + 1) * x
  rw [Fintype.prod_sum_type] at hG
  simp only [true_and, hP, hS, Bool.true_eq_false, false_and, filter_false, card_empty, pow_zero,
    integral_const, probReal_univ, one_smul, mul_one, Bool.true_or, ite_true, sub_zero, card_univ,
    Real.sqrt_div' _ hm.le] at h
  refine (abs_normalized_moment_sub_le_iff hm).2 ?_
  convert h using 2
  · refine congrArg (_ - ·) (Eq.trans ?_ hG)
    simp_rw [div_mul_eq_mul_div, prod_div_distrib, integral_div, prod_const, card_univ]
    rw [Real.rpow_div_two_eq_sqrt _ hm.le, Real.rpow_natCast]
    refine congrArg (· / _) (integral_congr_ae (ae_of_all _ fun z => prod_congr rfl fun j _ => ?_))
    cases hs : S j <;> simp [d, σ, hs]
  · push_cast
    ring_nf

/-- **Talagrand (1.291) for products of linear combinations**, obtained by expanding both sides
over the monomials. -/
theorem sk_T_lincomb_normalized_gaussian_moment_uniform
    {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R : Type u} [Fintype R] [LinearOrder R]
    {K : Type v} [Fintype K] {M : Type w} [Fintype M]
    (S : K → M → Bool) (a b : K → M → R) (γ : K → M → ℝ)
    (hord : ∀ j m, S j m = true → a j m < b j m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ → ∀ (N : ℕ)
      (E : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ), E = (skEnergy% N β h) →
      ∀ bmean : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ,
      (∀ g i, bmean g i = ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ) ∂(Measure.count.tilted (E g))) →
      ∀ qhat : ℝ, qhat = ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 →
      |((N : ℝ) + 1) ^ ((Fintype.card K : ℝ) / 2) *
          (∫ g, ∫ ρ : R → Fin (N + 1) → ℤˣ,
            ∏ j, ∑ m, γ j m * ((N + 1 : ℝ)⁻¹ * ∑ i, ((ρ (a j m) i : ℝ) - bmean g i) *
              (if S j m then (ρ (b j m) i : ℝ) - bmean g i else bmean g i))
            ∂(Measure.pi fun _ : R => Measure.count.tilted (E g))
            ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
        ∫ z : (R × R) ⊕ R → ℝ, ∏ j, ∑ m, γ j m *
          (if S j m then √(skPairLimitVariance β q qhat) * z (.inl (a j m, b j m))
            else √(skSingleLimitVariance β q qhat) * z (.inr (a j m)))
          ∂(Measure.pi fun _ : (R × R) ⊕ R => gaussianReal 0 1)| ≤
        C / Real.sqrt ((N : ℝ) + 1) := by
  classical
  choose C hC0 hC using fun f : K → M => sk_T_normalized_gaussian_moment_uniform hΘ
    (fun j => S j (f j)) (fun j => a j (f j)) (fun j => b j (f j)) fun j => hord j (f j)
  refine ⟨∑ f, |∏ j, γ j (f j)| * C f + 1, add_pos_of_nonneg_of_pos
    (sum_nonneg fun f _ => mul_nonneg (abs_nonneg _) (hC0 f).le) one_pos, ?_⟩
  rintro β h q hx N E rfl bmean hb qhat hqhat
  set A2 : ℝ := skPairLimitVariance β q qhat
  set B2 : ℝ := skSingleLimitVariance β q qhat
  obtain rfl : bmean = _ := funext fun g => funext fun i => hb g i
  have hmom := sk_live_T_expansion_exact N β h 0 rfl (fun _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    (fun _ _ => true) S a b γ
  simp only [Bool.true_or, ite_true, sub_zero] at hmom
  have hint (f : K → M) : Integrable (fun z : (R × R) ⊕ R → ℝ => ∏ j,
      (if S j (f j) then √A2 * z (.inl (a j (f j), b j (f j))) else √B2 * z (.inr (a j (f j)))))
      (Measure.pi fun _ => gaussianReal 0 1) := by
    let σ : (R × R) ⊕ R → ℝ := Sum.elim (fun _ => √A2) fun _ => √B2
    refine (integrable_prod_pi (fun _ => gaussianReal 0 1)
      (fun j => if S j (f j) then .inl (a j (f j), b j (f j)) else .inr (a j (f j)))
      (fun κ x => σ κ * x) fun κ => ?_).congr (ae_of_all _ fun z => prod_congr rfl fun j _ => ?_)
    · simpa only [mul_pow] using (TauCeti.integrable_pow_gaussianReal 0 1 _).const_mul _
    · cases S j (f j) <;> simp [σ]
  refine (congrArg (fun x => |_ * x - _|) hmom).trans_le ?_
  have hsum := integral_prod_sum _ γ (fun j m (z : (R × R) ⊕ R → ℝ) =>
    if S j m then √A2 * z (.inl (a j m, b j m)) else √B2 * z (.inr (a j m)))
    fun f => (hint f).const_mul _
  rw [hsum, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun f _ => ?_).trans
    ((sum_div _ _ _).symm.le.trans (by gcongr; exact le_add_of_nonneg_right zero_le_one)))
  rw [mul_left_comm, ← mul_sub, abs_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hC f β h q hx N _ rfl _ (fun _ _ => rfl) qhat hqhat)
    (abs_nonneg _)

/-- **The second moment in Talagrand (1.293).** The square of the conditional moment is the
conditional moment of two copies of the family of factors on disjoint sets of replicas, so its mean
is close to the square of the Gaussian reference. -/
theorem sk_T_lincomb_gibbs_second_moment_uniform
    {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R : Type u} [Fintype R] [LinearOrder R]
    {K : Type v} [Fintype K] {M : Type w} [Fintype M]
    (S : K → M → Bool) (a b : K → M → R) (γ : K → M → ℝ)
    (hord : ∀ j m, S j m = true → a j m < b j m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ → ∀ (N : ℕ)
      (E : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ), E = (skEnergy% N β h) →
      ∀ bmean : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ,
      (∀ g i, bmean g i = ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ) ∂(Measure.count.tilted (E g))) →
      ∀ qhat : ℝ, qhat = ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 →
      ∀ T : K → M → (FinPairs (N + 1) → ℝ) → (R → Fin (N + 1) → ℤˣ) → ℝ,
      (∀ j m g ρ, T j m g ρ = (N + 1 : ℝ)⁻¹ * ∑ i, ((ρ (a j m) i : ℝ) - bmean g i) *
        (if S j m then (ρ (b j m) i : ℝ) - bmean g i else bmean g i)) →
      |(∫ g, (((N : ℝ) + 1) ^ ((Fintype.card K : ℝ) / 2) *
          ∫ ρ : R → Fin (N + 1) → ℤˣ, ∏ j, ∑ m, γ j m * T j m g ρ
            ∂(Measure.pi fun _ : R => Measure.count.tilted (E g))) ^ 2
            ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
        (∫ z : (R × R) ⊕ R → ℝ, ∏ j, ∑ m, γ j m *
          (if S j m then √(skPairLimitVariance β q qhat) * z (.inl (a j m, b j m))
            else √(skSingleLimitVariance β q qhat) * z (.inr (a j m)))
          ∂(Measure.pi fun _ : (R × R) ⊕ R => gaussianReal 0 1)) ^ 2| ≤
        C / Real.sqrt ((N : ℝ) + 1) := by
  -- the embedding of two copies of the Gaussian coordinates
  let ι : ((R × R) ⊕ R) ⊕ ((R × R) ⊕ R) → ((R ⊕ R) × (R ⊕ R)) ⊕ (R ⊕ R) :=
    Sum.elim (Sum.map (Prod.map .inl .inl) .inl) (Sum.map (Prod.map .inr .inr) .inr)
  have hι : Function.Injective ι :=
    ((Sum.inl_injective.prodMap Sum.inl_injective).sumMap Sum.inl_injective).sumElim
      ((Sum.inr_injective.prodMap Sum.inr_injective).sumMap Sum.inr_injective) (by simp)
  let ord : LinearOrder (R ⊕ R) :=
    LinearOrder.lift' (toLex : (R ⊕ R) ≃ (R ⊕ₗ R)) toLex.injective
  obtain ⟨C, hC0, hC⟩ := @sk_T_lincomb_normalized_gaussian_moment_uniform Θ hΘ (R ⊕ R) _ ord
    (K ⊕ K) _ M _ (Sum.elim S S) (Sum.elim (fun j m => .inl (a j m)) fun j m => .inr (a j m))
    (Sum.elim (fun j m => .inl (b j m)) fun j m => .inr (b j m)) (Sum.elim γ γ) <| by
      rintro (j | j) m hs
      · exact Sum.Lex.inl_lt_inl_iff.2 (hord j m hs)
      · exact Sum.Lex.inr_lt_inr_iff.2 (hord j m hs)
  refine ⟨C, hC0, fun β h q hx N E hE bmean hb qhat hqhat T hT => ?_⟩
  have h₂ := hC β h q hx N E hE bmean hb qhat hqhat
  set A2 : ℝ := skPairLimitVariance β q qhat
  set B2 : ℝ := skSingleLimitVariance β q qhat
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr] at h₂
  -- the Gaussian coordinates of the two copies are independent
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ((R × R) ⊕ R → ℝ) → ℝ, ∀ z, Φ z = ∏ j, ∑ m, γ j m *
    (if S j m then √A2 * z (.inl (a j m, b j m)) else √B2 * z (.inr (a j m))) := ⟨_, fun _ => rfl⟩
  have hΦc : Continuous Φ := by
    rw [funext hΦ]
    refine continuous_finsetProd _ fun j _ => continuous_finsetSum _ fun m _ => ?_
    split_ifs <;> fun_prop
  have hG := (integral_pi_comp_injective (gaussianReal 0 1) hι
    (fun z => Φ (fun k => z (.inl k)) • Φ (fun k => z (.inr k)))
    (by fun_prop)).trans (integral_pi_sum_smul (gaussianReal 0 1) Φ Φ)
  -- so are the two copies of the replicas
  have hI (g) := integral_pi_sum_smul (R := R) (S := R) (Measure.count.tilted (E g))
    (fun ρ => ∏ j, ∑ m, γ j m * T j m g ρ) fun ρ => ∏ j, ∑ m, γ j m * T j m g ρ
  have hk : (((N : ℝ) + 1) ^ ((Fintype.card K : ℝ) / 2)) ^ 2 =
      ((N : ℝ) + 1) ^ ((Fintype.card (K ⊕ K) : ℝ) / 2) := by
    simp only [Fintype.card_sum, Nat.cast_add, add_div, sq,
      Real.rpow_add (Nat.cast_add_one_pos N : (0 : ℝ) < N + 1)]
  simp only [smul_eq_mul, hΦ, ι, Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr,
    Prod.map_apply, ← sq] at hG hI
  simp_rw [← hG, mul_pow, integral_const_mul, hk, ← hI, hT]
  exact h₂

/-- **Talagrand (1.292)--(1.294) for products of linear combinations.** The normalized conditional
moment is square integrable. Its mean, its mean-square distance to the Gaussian reference and its
variance over the disorder are controlled by `C / sqrt (N+1)`. Coefficients and labels are fixed
before the uniform constant; factors may be repeated. -/
theorem sk_T_lincomb_gibbs_moments_uniform
    {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R : Type u} [Fintype R] [LinearOrder R]
    {K : Type v} [Fintype K] {M : Type w} [Fintype M]
    (S : K → M → Bool) (a b : K → M → R) (γ : K → M → ℝ)
    (hord : ∀ j m, S j m = true → a j m < b j m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q qhat : ℝ), (β, h, q) ∈ Θ →
      ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 = qhat → ∀ (N : ℕ)
      (E : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ), E = skEnergy% N β h →
      ∀ bmean : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ,
      (∀ g i, bmean g i = ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ) ∂(Measure.count.tilted (E g))) →
      ∀ V : (FinPairs (N + 1) → ℝ) → ℝ, (∀ g, V g = ((N : ℝ) + 1) ^ ((Fintype.card K : ℝ) / 2) *
        ∫ ρ : R → Fin (N + 1) → ℤˣ, ∏ j, ∑ m, γ j m * ((N + 1 : ℝ)⁻¹ * ∑ i,
          ((ρ (a j m) i : ℝ) - bmean g i) *
            (if S j m then (ρ (b j m) i : ℝ) - bmean g i else bmean g i))
          ∂(Measure.pi fun _ : R => Measure.count.tilted (E g))) →
      ∀ G : ℝ, G = ∫ z : (R × R) ⊕ R → ℝ, ∏ j, ∑ m, γ j m *
          (if S j m then √(skPairLimitVariance β q qhat) * z (.inl (a j m, b j m))
            else √(skSingleLimitVariance β q qhat) * z (.inr (a j m)))
        ∂(Measure.pi fun _ : (R × R) ⊕ R => gaussianReal 0 1) →
      ∀ P : Measure (FinPairs (N + 1) → ℝ), P = Measure.pi (fun _ => gaussianReal 0 1) →
      MemLp V 2 P ∧ |(∫ g, V g ∂P) - G| ≤ C / Real.sqrt ((N : ℝ) + 1) ∧
        (∫ g, (V g - G) ^ 2 ∂P) ≤ C / Real.sqrt ((N : ℝ) + 1) ∧
        (∫ g, (V g - ∫ g', V g' ∂P) ^ 2 ∂P) ≤ C / Real.sqrt ((N : ℝ) + 1) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := sk_T_lincomb_normalized_gaussian_moment_uniform hΘ S a b γ hord
  obtain ⟨C₂, hC₂0, hC₂⟩ := sk_T_lincomb_gibbs_second_moment_uniform hΘ S a b γ hord
  let B : ℝ := ∏ j, ∑ m, |γ j m| * 4
  have hB : 0 ≤ B := by positivity
  refine ⟨C₂ + 2 * (B + C₁) * C₁ + C₁, by positivity,
    fun β h q qhat hx hqhat N E hE bmean hb V hV G hG P hP => ?_⟩
  obtain ⟨rfl, rfl⟩ : bmean = _ ∧ P = _ := ⟨funext₂ hb, hP⟩
  have hbound (n : ℕ) := sk_live_T_family_meas_bound n β h 0 rfl (fun _ _ => rfl)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ => true) S a b γ
  simp only [Bool.true_or, ite_true, sub_zero, abs_zero, add_zero] at hbound
  have h₁ : |(∫ g, V g ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) - G| ≤
      C₁ / Real.sqrt ((N : ℝ) + 1) := by
    simp only [hV, hG, integral_const_mul]
    exact hC₁ β h q hx N E hE _ (fun _ _ => rfl) qhat hqhat.symm
  have h₂ : |(∫ g, V g ^ 2 ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) - G ^ 2| ≤
      C₂ / Real.sqrt ((N : ℝ) + 1) := by
    simp only [hV, hG]
    exact hC₂ β h q hx N E hE _ (fun _ _ => rfl) qhat hqhat.symm _ fun _ _ _ _ => rfl
  -- the reference is bounded, by the estimate of the mean for one spin
  have hB₀ (x : ℝ) (h : |((0 : ℕ) + 1 : ℝ) ^ ((Fintype.card K : ℝ) / 2) * x - G| ≤
      C₁ / √((0 : ℕ) + 1 : ℝ)) (hx : ‖x‖ ≤ B) : |G| ≤ B + C₁ := by
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, one_mul, Real.sqrt_one, div_one] at h
    linarith [abs_sub_abs_le_abs_sub G x, abs_sub_comm G x, Real.norm_eq_abs x]
  have hX (n : ℕ) (E₀ : (FinPairs (n + 1) → ℝ) → (Fin (n + 1) → ℤˣ) → ℝ)
      (hE₀ : E₀ = (skEnergy% n β h)) := norm_integral_le_of_norm_le_const
    (μ := Measure.pi fun _ : FinPairs (n + 1) => gaussianReal 0 1) (C := B) (ae_of_all _ fun g =>
      (norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : R =>
        Measure.count.tilted (E₀ g)) (C := B) (ae_of_all _ fun ρ =>
          (Real.norm_eq_abs _).trans_le ((hbound n).2 g ρ))).trans_eq
            (by rw [probReal_univ, mul_one]))
  have h₀ := hC₁ β h q hx 0 _ rfl _ (fun _ _ => rfl) qhat hqhat.symm
  rw [← hG] at h₀
  have hGB : |G| ≤ B + C₁ := hB₀ _ h₀ ((hX 0 _ rfl).trans_eq (by rw [probReal_univ, mul_one]))
  have hV₂ : MemLp V 2 (Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) := by
    rw [funext hV]
    refine (memLp_integral_pi_count_tilted_of_bound 2 E (fun τ => ?_) _ (fun ρ => ?_) B
      (ae_of_all _ fun g => ?_)).const_mul _ <;> subst hE
    · exact Measurable.aemeasurable (by fun_prop)
    · exact ((hbound N).1 ρ).aemeasurable
    · exact (hbound N).2 g
  have hmse : (∫ g, (V g - G) ^ 2 ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) ≤
      (C₂ + 2 * (B + C₁) * C₁ + C₁) / Real.sqrt ((N : ℝ) + 1) := by
    refine (integral_sub_const_sq_le_of_moment_errors (by simp) hV₂ h₁ h₂).trans ?_
    rw [← mul_div_assoc, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    nlinarith
  refine ⟨hV₂, h₁.trans ?_, hmse, ?_⟩
  · exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (Real.sqrt_nonneg _)
  · rw [← variance_eq_integral hV₂.aemeasurable]
    exact (variance_le_integral_sub_const_sq hV₂.aestronglyMeasurable G).trans hmse

end SpinGlasses

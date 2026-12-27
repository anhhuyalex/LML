/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.OrnsteinUhlenbeck.Potential
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.DominatedFDeriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Probability.OrnsteinUhlenbeck.Gradient

/-!
# Higher derivatives of the potential and the resolvent of the Ornstein–Uhlenbeck semigroup

The resolvent `R_a g = ∫_{t > 0} e^(-a t) P_t g dt`, `a > 0`, satisfies `‖R_a g‖ ≤ ‖g‖ / a`. A
directional derivative commutes with `P_t` up to the factor `e^(-t)`. Hence it takes `R_a` to
`R_(a + 1)`, and it takes the potential `𝒢` to `R_1`. So a derivative of order `k ≥ 1` of `𝒢 f` is
`R_k` applied to the same derivative of `f`, and it is at most `1 / k` times the supremum of that
derivative.

## Main definitions

* `ProbabilityTheory.ouResolvent`: the resolvent of the Ornstein–Uhlenbeck semigroup.

## Main results

* `ProbabilityTheory.abs_ouResolvent_le`: the bound `‖R_a g‖ ≤ ‖g‖ / a`.
* `ProbabilityTheory.contDiff_ouResolvent_and_iteratedFDeriv_apply` and
  `ProbabilityTheory.contDiff_ouPotential_and_iteratedFDeriv_apply`: the derivatives of the
  resolvent and of the potential.
* `ProbabilityTheory.abs_iteratedFDeriv_ouPotential_apply_le` and
  `ProbabilityTheory.norm_iteratedFDeriv_ouPotential_le`: the bound `1 / k`, for derivatives in
  given directions and for the operator norm.

## References

* R. van Handel, *Probability in High Dimension*, Lemma 9.11 (second item).
-/

public section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ContDiff NNReal

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] {g : EuclideanSpace ℝ ι → ℝ} {a B : ℝ}

/-- The **resolvent** `R_a g(x) = ∫_{t > 0} e^(-a t) P_t g(x) dt` of the Ornstein–Uhlenbeck
semigroup. -/
noncomputable def ouResolvent (a : ℝ) (g : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∫ t in Ioi 0, exp (-a * t) * ouSemigroup t g x

theorem ouResolvent_def (a : ℝ) (g : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    ouResolvent a g x = ∫ t in Ioi 0, exp (-a * t) * ouSemigroup t g x := by
  rw [ouResolvent]

/-- The semigroup does not increase a bound. -/
theorem abs_ouSemigroup_le_of_forall_abs_le (hB : ∀ y, |g y| ≤ B) (t : ℝ)
    (x : EuclideanSpace ℝ ι) : |ouSemigroup t g x| ≤ B := by
  rw [ouSemigroup_def]
  simpa using norm_integral_le_of_norm_le_const (μ := ouKernel t x) (f := g) (.of_forall hB)

private theorem integrableOn_exp_neg_mul (ha : 0 < a) (c : ℝ) :
    IntegrableOn (fun t ↦ exp (-a * t) * c) (Ioi 0) :=
  Integrable.mul_const (f := fun t ↦ exp (-a * t))
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0) c

/-- **The resolvent has norm at most `1 / a`** on bounded functions. -/
theorem abs_ouResolvent_le (ha : 0 < a) (hB : ∀ y, |g y| ≤ B) (x : EuclideanSpace ℝ ι) :
    |ouResolvent a g x| ≤ B / a := by
  rw [ouResolvent_def]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrableOn_exp_neg_mul ha B)
    (.of_forall fun t ↦ ?_)).trans_eq ?_
  · rw [norm_mul, norm_of_nonneg (exp_nonneg _)]
    gcongr
    exact abs_ouSemigroup_le_of_forall_abs_le hB t x
  · rw [integral_mul_const, integral_exp_mul_Ioi (neg_neg_of_pos ha)]
    simp [div_eq_inv_mul]

/-- **A directional derivative takes `R_a` to `R_(a + 1)`**: for a differentiable `g`, bounded
with a bounded derivative, `D(R_a g)(x) v = R_(a + 1) (Dg(·) v) (x)`. -/
theorem differentiable_ouResolvent_and_fderiv_apply (ha : 0 < a) (hg : Differentiable ℝ g)
    (hB : ∀ y, |g y| ≤ B) {D : ℝ} (hD : ∀ y, ‖fderiv ℝ g y‖ ≤ D) :
    Differentiable ℝ (ouResolvent a g) ∧
      ∀ x v, fderiv ℝ (ouResolvent a g) x v = ouResolvent (a + 1) (fun y ↦ fderiv ℝ g y v) x := by
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hD' : ∀ y, ‖fderiv ℝ g y‖ ≤ D * (1 + ‖y‖) ^ 0 := by simpa using hD
  have hd (t : ℝ) : Differentiable ℝ (ouSemigroup t g) := differentiable_ouSemigroup hg hD' t
  have hi (x : EuclideanSpace ℝ ι) :
      Integrable (fun t ↦ exp (-a * t) * ouSemigroup t g x) (volume.restrict (Ioi 0)) := by
    have hc : Continuous fun t ↦ ouSemigroup t g x :=
      continuous_ouSemigroup_apply hg.continuous (D := B) (k := 0) (by simpa using hB) x
    refine (integrableOn_exp_neg_mul ha B).mono' (by fun_prop) (.of_forall fun t ↦ ?_)
    rw [norm_mul, norm_of_nonneg (exp_nonneg _)]
    gcongr
    exact abs_ouSemigroup_le_of_forall_abs_le hB t x
  have hd' : ∀ᵐ t ∂volume.restrict (Ioi 0),
      Differentiable ℝ fun x ↦ exp (-a * t) * ouSemigroup t g x :=
    .of_forall fun t ↦ (hd t).const_mul _
  have hb : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ x,
      ‖fderiv ℝ (fun x ↦ exp (-a * t) * ouSemigroup t g x) x‖ ≤ exp (-a * t) * D := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x
    simp only [fderiv_const_mul (hd t x), fderiv_ouSemigroup hg hD', norm_smul,
      norm_of_nonneg (exp_nonneg _)]
    have h1 : ‖∫ y, fderiv ℝ g y ∂ouKernel t x‖ ≤ D := by
      simpa using norm_integral_le_of_norm_le_const (μ := ouKernel t x) (.of_forall hD)
    have h2 : exp (-t) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (mem_Ioi.1 ht).le)
    gcongr
    exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans h1
  have hR : ouResolvent a g = fun x ↦ ∫ t in Ioi 0, exp (-a * t) * ouSemigroup t g x :=
    funext (ouResolvent_def a g)
  refine ⟨fun x ↦ ?_, fun x v ↦ ?_⟩
  · rw [hR]
    exact (hasFDerivAt_integral_of_norm_fderiv_le ℝ hi hd'
      (integrableOn_exp_neg_mul ha D) hb x).differentiableAt
  · rw [hR, (integrable_fderiv_apply_and_fderiv_integral_apply ℝ hi hd'
      (integrableOn_exp_neg_mul ha D) hb x v).2, ouResolvent_def]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [fderiv_const_mul (hd t x), smul_apply, smul_eq_mul,
      fderiv_ouSemigroup_apply hg hD', ← mul_assoc, ← exp_add]
    ring_nf

/-- The resolvent of a bounded continuous function is continuous. -/
theorem continuous_ouResolvent (ha : 0 < a) (hg : Continuous g) (hB : ∀ y, |g y| ≤ B) :
    Continuous (ouResolvent a g) := by
  rw [funext (ouResolvent_def a g)]
  refine continuous_of_dominated (fun x ↦ ?_) (fun x ↦ .of_forall fun t ↦ ?_)
    (integrableOn_exp_neg_mul ha B) (.of_forall fun t ↦ continuous_const.mul ?_)
  · have hc : Continuous fun t ↦ ouSemigroup t g x :=
      continuous_ouSemigroup_apply hg (D := B) (k := 0) (by simpa using hB) x
    fun_prop
  · rw [norm_mul, norm_of_nonneg (exp_nonneg _)]
    gcongr
    exact abs_ouSemigroup_le_of_forall_abs_le hB t x
  · rw [funext (ouSemigroup_def t g)]
    simp_rw [integral_ouKernel_eq_integral_stdGaussian]
    exact continuous_of_dominated (fun x ↦ by fun_prop) (fun x ↦ .of_forall fun z ↦ hB _)
      (integrable_const B) (.of_forall fun z ↦ by fun_prop)

/-- The first `k` derivatives of `y ↦ Dg(y) v` are bounded if those of `g` of order at most `k + 1`
are. -/
private theorem exists_norm_iteratedFDeriv_fderiv_apply_le {k : ℕ} (hg : ContDiff ℝ (k + 1) g)
    (hB : ∀ j ≤ k + 1, 1 ≤ j → ∃ B, ∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ B)
    (v : EuclideanSpace ℝ ι) :
    ∀ j ≤ k, ∃ B, ∀ y, ‖iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ g y v) y‖ ≤ B := by
  intro j hj
  obtain ⟨B, hB⟩ := hB (j + 1) (by lia) (by lia)
  refine ⟨B * ‖v‖, fun y ↦ ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg ((norm_nonneg _).trans (hB y)) (norm_nonneg v)) fun m ↦ ?_⟩
  have h := (iteratedFDeriv ℝ (j + 1) g y).le_of_opNorm_le (hB y) (Fin.snoc m v)
  rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last, Fin.prod_univ_castSucc] at h
  rw [iteratedFDeriv_clm_apply_const_apply (hg.fderiv_right le_rfl) (mod_cast hj)]
  simpa [mul_assoc, mul_comm ‖v‖] using h

/-- **Derivatives of the resolvent.** If `g` is of class `C^k` and its derivatives of order at most
`k` are bounded, then `R_a g` is of class `C^k`, and `D^k(R_a g)(x) v = R_(a + k) (D^k g(·) v) (x)`.
-/
theorem contDiff_ouResolvent_and_iteratedFDeriv_apply (k : ℕ) (ha : 0 < a) (hg : ContDiff ℝ k g)
    (hB : ∀ j ≤ k, ∃ B, ∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ B) :
    ContDiff ℝ k (ouResolvent a g) ∧ ∀ x v, iteratedFDeriv ℝ k (ouResolvent a g) x v =
      ouResolvent (a + k) (fun y ↦ iteratedFDeriv ℝ k g y v) x := by
  induction k generalizing a g with
  | zero =>
    obtain ⟨B, hB⟩ := hB 0 le_rfl
    exact ⟨contDiff_zero.2 (continuous_ouResolvent ha hg.continuous (by simpa using hB)), by simp⟩
  | succ k ih =>
    push_cast at hg ⊢
    obtain ⟨B₀, h₀⟩ := hB 0 (by lia)
    obtain ⟨B₁, h₁⟩ := hB 1 (by lia)
    obtain ⟨hd, hD⟩ := differentiable_ouResolvent_and_fderiv_apply ha
      (hg.differentiable (by simp)) (by simpa using h₀) (by simpa using h₁)
    have h (v : EuclideanSpace ℝ ι) := ih (g := fun y ↦ fderiv ℝ g y v) (by positivity : 0 < a + 1)
      ((hg.fderiv_right le_rfl).clm_apply contDiff_const)
      (exists_norm_iteratedFDeriv_fderiv_apply_le hg (fun j hj _ ↦ hB j hj) v)
    have hc : ContDiff ℝ (k + 1) (ouResolvent a g) :=
      contDiff_succ_iff_fderiv_apply.2 ⟨hd, by simp, fun v ↦ by simpa only [hD] using (h v).1⟩
    refine ⟨hc, fun x v ↦ ?_⟩
    simp only [iteratedFDeriv_succ_apply_right]
    rw [← iteratedFDeriv_clm_apply_const_apply (hc.fderiv_right le_rfl) le_rfl]
    simp only [hD, (h _).2]
    simp only [iteratedFDeriv_clm_apply_const_apply (hg.fderiv_right le_rfl) le_rfl]
    rw [add_assoc, add_comm (1 : ℝ)]

/-- **A directional derivative takes the potential to the resolvent `R_1`.** -/
theorem fderiv_ouPotential_apply {K : ℝ≥0} (hf : LipschitzWith K g) (hd : Differentiable ℝ g)
    (x v : EuclideanSpace ℝ ι) :
    fderiv ℝ (ouPotential g) x v = ouResolvent 1 (fun y ↦ fderiv ℝ g y v) x := by
  have hK (y : EuclideanSpace ℝ ι) : ‖fderiv ℝ g y‖ ≤ K * (1 + ‖y‖) ^ 0 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ hf
  rw [(hasFDerivAt_ouPotential hf x).fderiv, ouResolvent_def,
    ContinuousLinearMap.integral_apply (integrableOn_fderiv_ouSemigroup hf x)]
  simp only [fderiv_ouSemigroup_apply hd hK, neg_mul, one_mul]

/-- **Derivatives of the potential.** If `f` is of class `C^(k + 1)` and its derivatives of orders
`1, …, k + 1` are bounded, then `𝒢 f` is of class `C^(k + 1)`, and
`D^(k + 1)(𝒢 f)(x) v = R_(k + 1) (D^(k + 1) f(·) v) (x)`. -/
theorem contDiff_ouPotential_and_iteratedFDeriv_apply (k : ℕ) (hg : ContDiff ℝ (k + 1) g)
    (hB : ∀ j ≤ k + 1, 1 ≤ j → ∃ B, ∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ B) :
    ContDiff ℝ (k + 1) (ouPotential g) ∧ ∀ x v, iteratedFDeriv ℝ (k + 1) (ouPotential g) x v =
      ouResolvent (k + 1) (fun y ↦ iteratedFDeriv ℝ (k + 1) g y v) x := by
  have hd : Differentiable ℝ g := hg.differentiable (by simp)
  obtain ⟨B, hB₁⟩ := hB 1 (by lia) le_rfl
  have hf : LipschitzWith B.toNNReal g := lipschitzWith_of_nnNorm_fderiv_le hd fun y ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (by simpa using hB₁ y : ‖fderiv ℝ g y‖ ≤ B).trans (le_coe_toNNReal B)
  have h (v : EuclideanSpace ℝ ι) := contDiff_ouResolvent_and_iteratedFDeriv_apply k one_pos
    ((hg.fderiv_right le_rfl).clm_apply contDiff_const)
    (exists_norm_iteratedFDeriv_fderiv_apply_le hg hB v)
  have hc : ContDiff ℝ (k + 1) (ouPotential g) := contDiff_succ_iff_fderiv_apply.2
    ⟨fun x ↦ (hasFDerivAt_ouPotential hf x).differentiableAt, by simp,
      fun v ↦ by simpa only [fderiv_ouPotential_apply hf hd] using (h v).1⟩
  refine ⟨hc, fun x v ↦ ?_⟩
  simp only [iteratedFDeriv_succ_apply_right]
  rw [← iteratedFDeriv_clm_apply_const_apply (hc.fderiv_right le_rfl) le_rfl]
  simp only [fderiv_ouPotential_apply hf hd, (h _).2]
  simp only [iteratedFDeriv_clm_apply_const_apply (hg.fderiv_right le_rfl) le_rfl]
  rw [add_comm (1 : ℝ)]

/-- **The derivatives of the potential of order `k + 1` in given directions are at most
`1 / (k + 1)` times those of `f`**: a bound `C` for `D^(k + 1) f(·) v` gives the bound
`C / (k + 1)` for `D^(k + 1)(𝒢 f)(·) v`. -/
theorem abs_iteratedFDeriv_ouPotential_apply_le (k : ℕ) (hg : ContDiff ℝ (k + 1) g)
    (hB : ∀ j ≤ k + 1, 1 ≤ j → ∃ B, ∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ B)
    (v : Fin (k + 1) → EuclideanSpace ℝ ι) {C : ℝ}
    (hC : ∀ y, |iteratedFDeriv ℝ (k + 1) g y v| ≤ C) (x : EuclideanSpace ℝ ι) :
    |iteratedFDeriv ℝ (k + 1) (ouPotential g) x v| ≤ C / (k + 1) := by
  rw [(contDiff_ouPotential_and_iteratedFDeriv_apply k hg hB).2]
  exact abs_ouResolvent_le (by positivity) hC x

/-- **The derivative of the potential of order `k + 1` has norm at most `1 / (k + 1)` times the
supremum of that of `f`.** -/
theorem norm_iteratedFDeriv_ouPotential_le (k : ℕ) (hg : ContDiff ℝ (k + 1) g)
    (hB : ∀ j ≤ k + 1, 1 ≤ j → ∃ B, ∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ B) {C : ℝ}
    (hC : ∀ y, ‖iteratedFDeriv ℝ (k + 1) g y‖ ≤ C) (x : EuclideanSpace ℝ ι) :
    ‖iteratedFDeriv ℝ (k + 1) (ouPotential g) x‖ ≤ C / (k + 1) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  rw [Real.norm_eq_abs, div_mul_eq_mul_div]
  exact abs_iteratedFDeriv_ouPotential_apply_le k hg hB v
    (fun y ↦ (iteratedFDeriv ℝ (k + 1) g y).le_of_opNorm_le (hC y) v) x

end ProbabilityTheory

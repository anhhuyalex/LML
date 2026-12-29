/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AverageLipschitz
import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.TwoResolventEquivalent
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.RidgeResolvent
import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.DeterministicEquivalent
import Mathlib.Probability.Moments.Variance

/-!
# Ridge regression with an anisotropic covariance in the proportional regime

Let `zᵢ` be `n` independent samples in `ℝ^d` with common second moment matrix `S`, let `Ĉ` be
the sample covariance and `R = (Ĉ + λ)⁻¹` with `λ > 0`. For labels `yᵢ = ⟨θ, zᵢ⟩ + σ εᵢ` the
excess risk of the ridge estimator splits into the bias `λ² θᵀ R S R θ` and the variance
`σ² / n · tr (S R Ĉ R)`. Here `θ` is averaged over a random signal with `d E θθᵀ = A`.

If `d / n → α > 0` then, with `ν` the solution of `λ = ν (1 - tr (S (S + ν)⁻¹) / n)`,
`G = (S + ν)⁻¹` and `Υ = tr (S G S G) / n`, both converge in `L¹`:
`bias ≈ ν² tr (A G S G) / d / (1 - Υ)` and `variance ≈ σ² Υ / (1 - Υ)`.

## Main results

* `LinearRegression.tendsto_integral_abs_ridge_bias_sub`: the bias.
* `LinearRegression.tendsto_integral_abs_ridge_variance_sub`: the variance.

## References

* F. Bach, *High-dimensional analysis of double descent for linear regression with random
  projections*, SIAM Journal on Mathematics of Data Science 6 (2024), Propositions 1 and 3:
  these limits, for designs `z S^{1/2}` with independent entries.
* B. Loureiro, habilitation thesis, Proposition 2.1.1, after Bach.

Here the entries need not be independent: only the second moment matrix and the variance of
quadratic forms of the samples are used.
-/

public section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped Topology Matrix.Norms.L2Operator MatrixOrder

namespace LinearRegression

/-- The sample covariance matrix. -/
local notation "𝐒[" I ", " z "]" =>
  ((Fintype.card I : ℝ)⁻¹ • ∑ i, vecMulVec (z i) (z i))

section Algebra

variable {d : Type*} [Fintype d] [DecidableEq d] {S : Matrix d d ℝ} {lam ν n : ℝ}

/-- The effective regularisation `ν` in terms of the self-consistent scale `κ = λ / ν`. -/
private lemma kappa_of_effective (hS : S.PosSemidef) (hlam : 0 < lam) (hν : 0 < ν)
    (h : lam = ν * (1 - (S * (S + ν • 1)⁻¹).trace / n)) :
    0 < lam / ν ∧ ((lam / ν) • S + lam • 1)⁻¹ = (lam / ν)⁻¹ • (S + ν • 1)⁻¹ ∧
      lam / ν * (1 + (S * ((lam / ν) • S + lam • 1)⁻¹).trace / n) = 1 := by
  have hκ : 0 < lam / ν := div_pos hlam hν
  have hu : IsUnit (S + ν • 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (hS.posDef_add_smul_one hν).isUnit
  have e : (lam / ν) • S + lam • 1 = (lam / ν) • (S + ν • (1 : Matrix d d ℝ)) := by
    rw [smul_add, smul_smul, div_mul_cancel₀ _ hν.ne']
  have hT : ((lam / ν) • S + lam • 1)⁻¹ = (lam / ν)⁻¹ • (S + ν • 1)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [e, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hκ.ne', one_smul,
      Matrix.mul_nonsing_inv _ hu]
  refine ⟨hκ, hT, ?_⟩
  have ht : lam / ν = 1 - (S * (S + ν • 1)⁻¹).trace / n := by
    rw [div_eq_iff hν.ne', mul_comm]
    exact h
  rw [hT, Matrix.mul_smul, trace_smul, smul_eq_mul, mul_div_assoc, mul_add, mul_one,
    mul_inv_cancel_left₀ hκ.ne']
  linear_combination ht

/-- `R C R = R - λ R²` for `R = (C + λ)⁻¹`. -/
private lemma inv_mul_self_mul_inv {C : Matrix d d ℝ} (hC : C.PosSemidef) (hlam : 0 < lam) :
    (C + lam • 1)⁻¹ * C * (C + lam • 1)⁻¹ =
      (C + lam • 1)⁻¹ - lam • ((C + lam • 1)⁻¹ * (C + lam • 1)⁻¹) := by
  have hu : IsUnit (C + lam • 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (hC.posDef_add_smul_one hlam).isUnit
  have h : (C + lam • 1)⁻¹ * C = 1 - lam • (C + lam • 1)⁻¹ := by
    refine eq_sub_of_add_eq ?_
    conv_rhs => rw [← Matrix.nonsing_inv_mul _ hu]
    rw [mul_add, Matrix.mul_smul, mul_one]
  rw [h, sub_mul, one_mul, Matrix.smul_mul]

/-- The deterministic equivalent of the variance: `g - λ h = Υ / (1 - Υ)`. -/
private lemma variance_identity (hS : S.PosSemidef) (hlam : 0 < lam) (hn : 0 < n) {κ : ℝ}
    (hκ : 0 < κ) (hκeq : κ * (1 + (S * (κ • S + lam • 1)⁻¹).trace / n) = 1) :
    let T := (κ • S + lam • 1)⁻¹
    let D := 1 - κ ^ 2 * ((S * T * S * T).trace / n)
    (S * T).trace / n - lam * ((S * T *
        ((κ ^ 2 * ((S * T * 1 * T).trace / n) / D) • S + 1) * T).trace / n) =
      κ ^ 2 * ((S * T * S * T).trace / n) / D := by
  intro T D
  have hD : D ≠ 0 :=
    (hκ.trans_le (hS.le_one_sub_sq_mul_trace_resolvent hlam hn hκ hκeq)).ne'
  have hu : IsUnit (κ • S + lam • 1).det := (Matrix.isUnit_iff_isUnit_det _).1
    ((hS.smul hκ.le).posDef_add_smul_one hlam).isUnit
  have hST : κ * ((S * T * S * T).trace / n) + lam * ((S * T * T).trace / n) =
      (S * T).trace / n := by
    have e : S * T * (κ • S + lam • 1) * T = S * T := by
      rw [Matrix.mul_assoc (S * T), Matrix.mul_assoc S T, Matrix.mul_nonsing_inv _ hu, mul_one]
    conv_rhs => rw [← e]
    rw [mul_add, add_mul, trace_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, trace_smul, trace_smul, mul_one]
    simp only [smul_eq_mul]
    ring
  have e : (S * T * ((κ ^ 2 * ((S * T * 1 * T).trace / n) / D) • S + 1) * T).trace / n =
      κ ^ 2 * ((S * T * T).trace / n) / D * ((S * T * S * T).trace / n) +
        (S * T * T).trace / n := by
    rw [mul_one, mul_add, add_mul, trace_add, Matrix.mul_smul, Matrix.smul_mul, trace_smul,
      mul_one, smul_eq_mul]
    ring
  have hg : κ * (1 + (S * T).trace / n) = 1 := hκeq
  rw [e]
  simp only [D] at hD ⊢
  generalize (S * T * S * T).trace / n = w at hD hST ⊢
  generalize (S * T * T).trace / n = u at hST ⊢
  generalize (S * T).trace / n = g at hST hg ⊢
  have hc : κ ^ 2 * u / (1 - κ ^ 2 * w) * w * (1 - κ ^ 2 * w) = κ ^ 2 * u * w := by field_simp
  rw [eq_div_iff hD]
  linear_combination (-1 : ℝ) * hST + (-(κ * w)) * hg - lam * hc

/-- The deterministic bias, rewritten with the effective regularisation. -/
private lemma bias_identity (hS : S.PosSemidef) (hlam : 0 < lam) (hn : 0 < n) (hν : 0 < ν)
    (h : lam = ν * (1 - (S * (S + ν • 1)⁻¹).trace / n)) (A : Matrix d d ℝ) (p : ℝ) :
    let T := ((lam / ν) • S + lam • 1)⁻¹
    let G := (S + ν • 1)⁻¹
    lam ^ 2 * ((A * T * (((lam / ν) ^ 2 * ((S * T * S * T).trace / n) /
        (1 - (lam / ν) ^ 2 * ((S * T * S * T).trace / n))) • S + S) * T).trace / p) =
      ν ^ 2 * ((A * G * S * G).trace / p) / (1 - (S * G * S * G).trace / n) := by
  intro T G
  obtain ⟨hκ, hT, hκeq⟩ := kappa_of_effective hS hlam hν h
  have hD := (hκ.trans_le (hS.le_one_sub_sq_mul_trace_resolvent hlam hn hκ hκeq)).ne'
  have hW : (lam / ν) ^ 2 * ((S * T * S * T).trace / n) = (S * G * S * G).trace / n := by
    simp only [T, G, hT, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_smul, smul_eq_mul]
    have := hκ.ne'
    field_simp
  have hD' : 1 - (S * G * S * G).trace / n ≠ 0 := hW ▸ hD
  rw [hW]
  generalize (S * G * S * G).trace / n = W at hD' ⊢
  have e : (W / (1 - W)) • S + S = (1 - W)⁻¹ • S := by
    rw [show (1 - W)⁻¹ = W / (1 - W) + 1 by field_simp; ring, add_smul, one_smul]
  rw [e]
  simp only [T, G, hT, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_smul, smul_eq_mul]
  have hν0 := hν.ne'
  have hl := hlam.ne'
  field_simp

/-- The deterministic variance, as the difference of two equivalents. -/
private lemma variance_identity_effective (hS : S.PosSemidef) (hlam : 0 < lam) (hn : 0 < n)
    (hν : 0 < ν) (h : lam = ν * (1 - (S * (S + ν • 1)⁻¹).trace / n)) :
    let κ := lam / ν
    let T := (κ • S + lam • 1)⁻¹
    let G := (S + ν • 1)⁻¹
    (S * G * S * G).trace / n / (1 - (S * G * S * G).trace / n) =
      (S * T).trace / n - lam * ((S * T * ((κ ^ 2 * ((S * T * 1 * T).trace / n) /
        (1 - κ ^ 2 * ((S * T * S * T).trace / n))) • S + 1) * T).trace / n) := by
  intro κ T G
  obtain ⟨hκ, hT, hκeq⟩ := kappa_of_effective hS hlam hν h
  have hW : κ ^ 2 * ((S * T * S * T).trace / n) = (S * G * S * G).trace / n := by
    simp only [κ, T, G, hT, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_smul, smul_eq_mul]
    have := hκ.ne'
    field_simp
  rw [variance_identity hS hlam hn hκ hκeq, hW]

/-- `tr (S R C R) / n = (d / n) (tr (S R) / d - λ tr (S R R) / d)` for `R = (C + λ)⁻¹`. -/
private lemma trace_variance_eq [Nonempty d] {C : Matrix d d ℝ} (hC : C.PosSemidef)
    (hlam : 0 < lam) (hn : 0 < n) :
    (S * (C + lam • 1)⁻¹ * C * (C + lam • 1)⁻¹).trace / n =
      Fintype.card d / n * ((S * (C + lam • 1)⁻¹).trace / Fintype.card d -
        lam * ((S * (C + lam • 1)⁻¹ * 1 * (C + lam • 1)⁻¹).trace / Fintype.card d)) := by
  have hd : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e : S * (C + lam • 1)⁻¹ * C * (C + lam • 1)⁻¹ =
      S * (C + lam • 1)⁻¹ - lam • (S * (C + lam • 1)⁻¹ * (C + lam • 1)⁻¹) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (C + lam • 1)⁻¹,
      inv_mul_self_mul_inv hC hlam, mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc]
  rw [e, mul_one, trace_sub, trace_smul, smul_eq_mul]
  field_simp

/-- A normalised trace of a continuous bounded family of matrices is integrable. -/
private lemma integrable_trace_mul_div {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (A : Matrix d d ℝ) {X : Ω → Matrix d d ℝ} (hX : Continuous X) {x : ℝ}
    (hXb : ∀ z, ‖X z‖ ≤ x) : Integrable (fun z => (A * X z).trace / Fintype.card d) P := by
  exact Integrable.of_bound
    ((continuous_const.matrix_mul hX).matrix_trace.div_const _).aestronglyMeasurable (‖A‖ * x)
    (ae_of_all _ fun z => abs_trace_mul_div_card_le le_rfl (hXb z))

end Algebra

variable {d ι : ℕ → Type*} [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)] [∀ k, Nonempty (d k)]
  [∀ k, Fintype (ι k)] [∀ k, Nonempty (ι k)] {ρ : ∀ k, ι k → Measure (d k → ℝ)}
  [∀ k i, IsProbabilityMeasure (ρ k i)] {S A : ∀ k, Matrix (d k) (d k) ℝ} {v ν : ℕ → ℝ}
  {s a lam α : ℝ}

/-- **The bias of ridge regression** in the proportional regime, for a general covariance. -/
theorem tendsto_integral_abs_ridge_bias_sub
    (h4 : ∀ k i, MemLp (fun w => w ⬝ᵥ w) 2 (ρ k i))
    (hmean : ∀ k i (C : Matrix (d k) (d k) ℝ), ∫ w, w ⬝ᵥ (C *ᵥ w) ∂ρ k i = (C * S k).trace)
    (hvar : ∀ k i (C : Matrix (d k) (d k) ℝ),
      ∫ w, (w ⬝ᵥ (C *ᵥ w) - (C * S k).trace) ^ 2 ∂ρ k i ≤ v k * ‖C‖ ^ 2)
    (hs : ∀ k, ‖S k‖ ≤ s) (hlam : 0 < lam) (ha : ∀ k, ‖A k‖ ≤ a)
    (hν : ∀ k, 0 < ν k)
    (hνeq : ∀ k, lam = ν k * (1 - (S k * (S k + ν k • 1)⁻¹).trace / Fintype.card (ι k)))
    (hα : 0 < α) (hn : Tendsto (fun k => Fintype.card (ι k)) atTop atTop)
    (hratio : Tendsto (fun k => (Fintype.card (d k) : ℝ) / Fintype.card (ι k)) atTop (𝓝 α))
    (hvd : Tendsto (fun k => v k / (Fintype.card (d k) : ℝ) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ z, |lam ^ 2 *
          ((A k * (𝐒[ι k, z] + lam • 1)⁻¹ * S k * (𝐒[ι k, z] + lam • 1)⁻¹).trace / Fintype.card
    (d k)) -
        ν k ^ 2 * ((A k * (S k + ν k • 1)⁻¹ * S k * (S k + ν k • 1)⁻¹).trace /
            Fintype.card (d k)) /
          (1 - (S k * (S k + ν k • 1)⁻¹ * S k * (S k + ν k • 1)⁻¹).trace /
            Fintype.card (ι k))| ∂Measure.pi (ρ k)) atTop (𝓝 0) := by
  have hS k : (S k).PosSemidef :=
    posSemidef_of_integral_quadForm (hmean k (Classical.arbitrary (ι k)))
  have hκ k := kappa_of_effective (hS k) hlam (hν k) (hνeq k)
  have h := (tendsto_integral_abs_trace_two_resolvents_sub (B := S) (κ := fun k => lam / ν k)
    h4 hmean hvar hs hlam hS hs ha (fun k => (hκ k).1) (fun k => (hκ k).2.2) hα hn hratio
    hvd).const_mul (lam ^ 2)
  rw [mul_zero] at h
  refine h.congr fun k => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [← abs_of_nonneg (sq_nonneg lam), ← abs_mul, abs_of_nonneg (sq_nonneg lam), mul_sub]
  congr 2
  exact bias_identity (hS k) hlam (Nat.cast_pos.2 Fintype.card_pos) (hν k) (hνeq k) (A k)
    _

/-- `tr (S R) / d` is close to `tr (S T) / d` in `L¹`. -/
private lemma tendsto_integral_abs_trace_resolvent_sub
    (h4 : ∀ k i, MemLp (fun w => w ⬝ᵥ w) 2 (ρ k i))
    (hmean : ∀ k i (C : Matrix (d k) (d k) ℝ), ∫ w, w ⬝ᵥ (C *ᵥ w) ∂ρ k i = (C * S k).trace)
    (hvar : ∀ k i (C : Matrix (d k) (d k) ℝ),
      ∫ w, (w ⬝ᵥ (C *ᵥ w) - (C * S k).trace) ^ 2 ∂ρ k i ≤ v k * ‖C‖ ^ 2)
    (hs : ∀ k, ‖S k‖ ≤ s) (hlam : 0 < lam) {κ : ℕ → ℝ} (hκ : ∀ k, 0 < κ k)
    (hκeq : ∀ k, κ k * (1 + (S k * (κ k • S k + lam • 1)⁻¹).trace / Fintype.card (ι k)) = 1)
    (hα : 0 < α) (hn : Tendsto (fun k => Fintype.card (ι k)) atTop atTop)
    (hratio : Tendsto (fun k => (Fintype.card (d k) : ℝ) / Fintype.card (ι k)) atTop (𝓝 α))
    (hvd : Tendsto (fun k => v k / (Fintype.card (d k) : ℝ) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ z, |(S k * (𝐒[ι k, z] + lam • 1)⁻¹).trace / Fintype.card (d k) -
        (S k * (κ k • S k + lam • 1)⁻¹).trace / Fintype.card (d k)| ∂Measure.pi (ρ k))
      atTop (𝓝 0) := by
  have herr := (tendsto_resolvent_trace_bound (s := s) (lam := lam) (a := s) hα hn hratio
    hvd).sqrt
  rw [Real.sqrt_zero] at herr
  refine squeeze_zero (fun k => integral_nonneg fun z => abs_nonneg _) (fun k => ?_) herr
  have hS : (S k).PosSemidef :=
    posSemidef_of_integral_quadForm (hmean k (Classical.arbitrary (ι k)))
  have hpsd (z : ι k → d k → ℝ) : (𝐒[ι k, z]).PosSemidef :=
    posSemidef_smul_sum_vecMulVec (by positivity) z
  have hi := (integrable_trace_mul_div (P := Measure.pi (ρ k)) (S k)
    (continuous_inv_add_smul_one (M := fun x : ι k → d k → ℝ => 𝐒[ι k, x]) (by fun_prop) hpsd
      hlam) fun z => (hpsd z).l2_opNorm_inv_add_smul_one_le hlam).sub
    (integrable_const ((S k * (κ k • S k + lam • 1)⁻¹).trace / Fintype.card (d k)))
  have key := integral_sq_trace_resolvent_add_sub_le (h4 k) (hmean k) (hvar k) (hs k)
    hlam PosSemidef.zero (hκ k) (by rw [add_zero]; exact hκeq k) (S k) (hs k)
  simp only [add_zero] at key
  have hsq : Integrable (fun z => ((S k * (𝐒[ι k, z] + lam • 1)⁻¹).trace / Fintype.card (d k) -
      (S k * (κ k • S k + lam • 1)⁻¹).trace / Fintype.card (d k)) ^ 2) (Measure.pi (ρ k)) := by
    refine (MemLp.of_bound (p := 2) hi.aestronglyMeasurable
      (s * lam⁻¹ + ‖(S k * (κ k • S k + lam • 1)⁻¹).trace / Fintype.card (d k)‖)
      (ae_of_all _ fun z => (norm_sub_le _ _).trans (add_le_add ?_ le_rfl))).integrable_sq
    exact abs_trace_mul_div_card_le (hs k) ((hpsd z).l2_opNorm_inv_add_smul_one_le hlam)
  exact (integrable_and_integral_abs_le_sqrt hi.aestronglyMeasurable hsq key).2

/-- The error of the variance is controlled by the errors of one and of two resolvents. -/
private lemma integral_abs_variance_le {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {S : Matrix d d ℝ} {C : Ω → Matrix d d ℝ} {lam ν n c : ℝ}
    (hS : S.PosSemidef) (hlam : 0 < lam) (hn : 0 < n) (hν : 0 < ν)
    (h : lam = ν * (1 - (S * (S + ν • 1)⁻¹).trace / n)) (hc : Fintype.card d / n ≤ c) (σ : ℝ)
    (hC : ∀ z, (C z).PosSemidef) (hR : Continuous fun z => (C z + lam • 1)⁻¹)
    (hRn : ∀ z, ‖(C z + lam • 1)⁻¹‖ ≤ lam⁻¹) :
    let κ := lam / ν
    let T := (κ • S + lam • 1)⁻¹
    let M := (κ ^ 2 * ((S * T * 1 * T).trace / n) /
        (1 - κ ^ 2 * ((S * T * S * T).trace / n))) • S + 1
    ∫ z, |σ ^ 2 * ((S * (C z + lam • 1)⁻¹ * C z * (C z + lam • 1)⁻¹).trace / n) -
        σ ^ 2 * ((S * (S + ν • 1)⁻¹ * S * (S + ν • 1)⁻¹).trace / n /
          (1 - (S * (S + ν • 1)⁻¹ * S * (S + ν • 1)⁻¹).trace / n))| ∂P ≤
      σ ^ 2 * c * ((∫ z, |(S * (C z + lam • 1)⁻¹).trace / Fintype.card d -
          (S * T).trace / Fintype.card d| ∂P) +
        lam * ∫ z, |(S * (C z + lam • 1)⁻¹ * 1 * (C z + lam • 1)⁻¹).trace / (Fintype.card d : ℝ) -
          (S * T * M * T).trace / (Fintype.card d : ℝ)| ∂P) := by
  intro κ T M
  have hF : Integrable (fun z => |(S * (C z + lam • 1)⁻¹).trace / (Fintype.card d : ℝ) -
      (S * T).trace / (Fintype.card d : ℝ)|) P :=
    ((integrable_trace_mul_div S hR hRn).sub (integrable_const _)).abs
  have hH : Integrable (fun z => |(S * (C z + lam • 1)⁻¹ * 1 * (C z + lam • 1)⁻¹).trace /
      (Fintype.card d : ℝ) - (S * T * M * T).trace / (Fintype.card d : ℝ)|) P := by
    refine ((Integrable.sub ?_ (integrable_const _))).abs
    simp only [mul_one, Matrix.mul_assoc S]
    exact integrable_trace_mul_div S (hR.matrix_mul hR) fun z =>
      norm_mul_le_of_le (hRn z) (hRn z)
  have hd : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [← integral_const_mul lam, ← integral_add hF (hH.const_mul _), ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun z => abs_nonneg _)
    ((hF.add (hH.const_mul _)).const_mul _) (ae_of_all _ fun z => ?_)
  dsimp only
  have e : (S * (S + ν • 1)⁻¹ * S * (S + ν • 1)⁻¹).trace / n /
        (1 - (S * (S + ν • 1)⁻¹ * S * (S + ν • 1)⁻¹).trace / n) =
      Fintype.card d / n * ((S * T).trace / Fintype.card d -
        lam * ((S * T * M * T).trace / Fintype.card d)) := by
    refine (variance_identity_effective hS hlam hn hν h).trans ?_
    simp only [κ, T, M]
    field_simp
  rw [trace_variance_eq (hC z) hlam hn, e, ← mul_sub, ← mul_sub, abs_mul,
    abs_of_nonneg (sq_nonneg σ), abs_mul, abs_of_nonneg (by positivity), mul_assoc (σ ^ 2) c]
  refine mul_le_mul_of_nonneg_left (mul_le_mul hc ?_ (abs_nonneg _)
    ((by positivity : (0 : ℝ) ≤ Fintype.card d / n).trans hc)) (sq_nonneg σ)
  rw [sub_sub_sub_comm, ← mul_sub]
  refine (abs_sub _ _).trans_eq ?_
  rw [abs_mul, abs_of_pos hlam]

/-- **The variance of ridge regression** in the proportional regime, for a general
covariance. -/
theorem tendsto_integral_abs_ridge_variance_sub
    (h4 : ∀ k i, MemLp (fun w => w ⬝ᵥ w) 2 (ρ k i))
    (hmean : ∀ k i (C : Matrix (d k) (d k) ℝ), ∫ w, w ⬝ᵥ (C *ᵥ w) ∂ρ k i = (C * S k).trace)
    (hvar : ∀ k i (C : Matrix (d k) (d k) ℝ),
      ∫ w, (w ⬝ᵥ (C *ᵥ w) - (C * S k).trace) ^ 2 ∂ρ k i ≤ v k * ‖C‖ ^ 2)
    (hs : ∀ k, ‖S k‖ ≤ s) (hlam : 0 < lam) (hν : ∀ k, 0 < ν k)
    (hνeq : ∀ k, lam = ν k * (1 - (S k * (S k + ν k • 1)⁻¹).trace / Fintype.card (ι k)))
    (hα : 0 < α) (hn : Tendsto (fun k => Fintype.card (ι k)) atTop atTop)
    (hratio : Tendsto (fun k => (Fintype.card (d k) : ℝ) / Fintype.card (ι k)) atTop (𝓝 α))
    (hvd : Tendsto (fun k => v k / (Fintype.card (d k) : ℝ) ^ 2) atTop (𝓝 0)) (σ : ℝ) :
    Tendsto (fun k => ∫ z, |σ ^ 2 *
          ((S k * (𝐒[ι k, z] + lam • 1)⁻¹ * 𝐒[ι k, z] * (𝐒[ι k, z] + lam • 1)⁻¹).trace /
            Fintype.card (ι k)) -
        σ ^ 2 * ((S k * (S k + ν k • 1)⁻¹ * S k * (S k + ν k • 1)⁻¹).trace /
              Fintype.card (ι k) /
            (1 - (S k * (S k + ν k • 1)⁻¹ * S k * (S k + ν k • 1)⁻¹).trace /
              Fintype.card (ι k)))| ∂Measure.pi (ρ k)) atTop (𝓝 0) := by
  have hS k : (S k).PosSemidef :=
    posSemidef_of_integral_quadForm (hmean k (Classical.arbitrary (ι k)))
  have hκ k := kappa_of_effective (hS k) hlam (hν k) (hνeq k)
  have h1 := tendsto_integral_abs_trace_resolvent_sub h4 hmean hvar hs hlam (fun k => (hκ k).1)
    (fun k => (hκ k).2.2) hα hn hratio hvd
  have h2 := tendsto_integral_abs_trace_two_resolvents_sub (A := S) (B := fun _ => 1) (b := 1)
    h4 hmean hvar hs hlam (fun _ => PosSemidef.one) (fun _ => norm_one.le) hs
    (fun k => (hκ k).1) (fun k => (hκ k).2.2) hα hn hratio hvd
  have h := (h1.add (h2.const_mul lam)).const_mul (σ ^ 2 * (α + 1))
  rw [mul_zero, add_zero, mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun k => integral_nonneg fun z => abs_nonneg _) ?_ h
  filter_upwards [hratio.eventually_le_const (lt_add_one α)] with k hk
  have hn0 : (0 : ℝ) < Fintype.card (ι k) := Nat.cast_pos.2 Fintype.card_pos
  have hpsd (z : ι k → d k → ℝ) : (𝐒[ι k, z]).PosSemidef :=
    posSemidef_smul_sum_vecMulVec (by positivity) z
  have hR : Continuous fun z : ι k → d k → ℝ => (𝐒[ι k, z] + lam • 1)⁻¹ :=
    continuous_inv_add_smul_one (M := fun x : ι k → d k → ℝ => 𝐒[ι k, x]) (by fun_prop) hpsd hlam
  have hRn (z : ι k → d k → ℝ) := (hpsd z).l2_opNorm_inv_add_smul_one_le hlam
  exact integral_abs_variance_le (hS k) hlam hn0 (hν k) (hνeq k) hk σ hpsd hR hRn

end LinearRegression

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.SqrtSub
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Gaussian expectations are Lipschitz in a covariance near a nondegenerate one

For a pseudo-Lipschitz function `f` of order two and a positive definite matrix `T`,
`|E_{N(0,S)} f - E_{N(0,T)} f| ≤ C ∑_{ij} |S_ij - T_ij|` for **every** positive semidefinite `S`,
close to `T` or not. The function `f` need not be bounded or differentiable, so the estimate applies
to products `φ(x_a) φ(x_b)` of Lipschitz activations such as the ReLU.

The two Gaussians are coupled as `√S g` and `√T g`.

## Main results

* `ProbabilityTheory.exists_abs_integral_multivariateGaussian_sub_le`.
-/

public section

open MeasureTheory Matrix
open scoped RealInnerProductSpace MatrixOrder

namespace ProbabilityTheory

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The square root of a positive semidefinite matrix as a symmetric nonnegative operator whose
square is the matrix. -/
private lemma sqrt_toEuclideanLin {S : Matrix κ κ ℝ} (hS : S.PosSemidef) :
    (toEuclideanLin (CFC.sqrt S)).IsPositive ∧
      ∀ v, toEuclideanLin (CFC.sqrt S) (toEuclideanLin (CFC.sqrt S) v) = toEuclideanLin S v := by
  refine ⟨isPositive_toEuclideanLin_iff.2 (CFC.sqrt_nonneg S).posSemidef, fun v => ?_⟩
  have h : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  conv_rhs => rw [← h]
  simp [toLpLin_apply, mulVec_mulVec]

/-- The norm of `M v` is at most the sum of the absolute entries of `M` times that of `v`. -/
private lemma norm_toEuclideanLin_le_sum_abs (M : Matrix κ κ ℝ) (v : EuclideanSpace ℝ κ) :
    ‖toEuclideanLin M v‖ ≤ (∑ i, ∑ j, |M i j|) * ‖v‖ := by
  have hrow : ∀ i, |(toEuclideanLin M v) i| ≤ (∑ j, |M i j|) * ‖v‖ := fun i => by
    rw [toLpLin_apply, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v j) (abs_nonneg _)
  refine (show ‖toEuclideanLin M v‖ ≤ ∑ i, |(toEuclideanLin M v) i| from ?_).trans
    ((Finset.sum_le_sum fun i _ => hrow i).trans_eq (Finset.sum_mul _ _ _).symm)
  refine (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)).1 ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  simp_rw [← sq_abs ((toEuclideanLin M v) _)]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _

/-- The coupling of the two Gaussians: `‖(√S - √T) v‖ ≤ (Δ / c) ‖v‖` and
`‖√S v‖ ≤ √(Δ + ‖√T‖²) ‖v‖`, where `Δ = ∑ |S - T|`. -/
private lemma exists_sqrt_bounds {T : Matrix κ κ ℝ} (hT : T.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ S : Matrix κ κ ℝ, S.PosSemidef → ∀ v,
      ‖toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) v - toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt T) v‖
          ≤ (∑ i, ∑ j, |S i j - T i j|) / c * ‖v‖ ∧
      ‖toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt T) v‖ ≤ K * ‖v‖ ∧
      ‖toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) v‖
          ≤ Real.sqrt ((∑ i, ∑ j, |S i j - T i j|) + K ^ 2) * ‖v‖ := by
  set Y := toEuclideanLin (CFC.sqrt T) with hY
  obtain ⟨hYp, hY2⟩ := sqrt_toEuclideanLin hT.posSemidef
  have hker : LinearMap.ker Y = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun v hv => ?_
    have h : toEuclideanLin T v = 0 := by rw [← hY2, ← hY, hv, map_zero]
    have h' := congrArg (toEuclideanLin T⁻¹) h
    rw [map_zero] at h'
    simpa [toLpLin_apply, mulVec_mulVec, nonsing_inv_mul T hT.det_pos.ne'.isUnit] using h'
  obtain ⟨c, hc, hcY⟩ := hYp.exists_pos_mul_norm_sq_le_re_inner hker
  set K := ‖toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt T)‖ with hK
  refine ⟨c, hc, K, norm_nonneg _, fun S hS v => ?_⟩
  set X := toEuclideanLin (CFC.sqrt S) with hX
  obtain ⟨hXp, hX2⟩ := sqrt_toEuclideanLin hS
  have hsq : ∀ w, ‖X (X w) - Y (Y w)‖ ≤ (∑ i, ∑ j, |S i j - T i j|) * ‖w‖ := fun w => by
    rw [hX2, hY2, ← LinearMap.sub_apply, ← map_sub]
    exact norm_toEuclideanLin_le_sum_abs (S - T) w
  have hΔ : 0 ≤ ∑ i, ∑ j, |S i j - T i j| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨hXp.isSymmetric.norm_sub_apply_le_of_norm_sq_sub_le hYp.isSymmetric hc hΔ
    (fun w => by simpa using hXp.re_inner_nonneg_left w) (fun w => by simpa using hcY w) hsq v,
    (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt T)).le_opNorm v, ?_⟩
  have h1 : ‖X v‖ ^ 2 = ⟪X (X v) - Y (Y v), v⟫ + ‖Y v‖ ^ 2 := by
    rw [inner_sub_left, hXp.isSymmetric (X v), hYp.isSymmetric (Y v), real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, sub_add_cancel]
  have h2 : ⟪X (X v) - Y (Y v), v⟫ ≤ (∑ i, ∑ j, |S i j - T i j|) * ‖v‖ ^ 2 :=
    (real_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_right (hsq v) (norm_nonneg _)).trans_eq (by ring)
  have h3 : ‖Y v‖ ^ 2 ≤ K ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt T)).le_opNorm v) 2
  change ‖X v‖ ≤ _
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1 ?_
  rw [mul_pow, Real.sq_sqrt (add_nonneg hΔ (sq_nonneg K)), h1, add_mul]
  exact add_le_add h2 h3

section Coupling

variable {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℝ E] {γ : Measure E} [IsFiniteMeasure γ]
  {f : F → ℝ} {L : ℝ}

/-- A pseudo-Lipschitz function of a linear image `Z` with `‖Z g‖ ≤ r ‖g‖` is integrable, and its
mean is within `L (r m₁ + r² m₂)` of `γ(E) f 0`. -/
private lemma integrable_and_abs_integral_comp_sub_le (hf : Continuous f) (hL : 0 ≤ L)
    (hfL : ∀ x y, |f x - f y| ≤ L * ‖x - y‖ * (1 + ‖x‖ + ‖y‖)) (h1 : Integrable (‖·‖) γ)
    (h2 : Integrable (fun g => ‖g‖ ^ 2) γ) (Z : E →L[ℝ] F) {r : ℝ} (hr : 0 ≤ r)
    (hZ : ∀ g, ‖Z g‖ ≤ r * ‖g‖) :
    Integrable (fun g => f (Z g)) γ ∧
      |∫ g, f (Z g) ∂γ - ∫ _, f 0 ∂γ| ≤ L * (r * (∫ g, ‖g‖ ∂γ) + r ^ 2 * ∫ g, ‖g‖ ^ 2 ∂γ) := by
  have hpt : ∀ g, |f (Z g) - f 0| ≤ L * (r * ‖g‖ + r ^ 2 * ‖g‖ ^ 2) := fun g => by
    refine (hfL _ _).trans ?_
    rw [sub_zero, norm_zero, add_zero]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (hZ g) hL) (add_le_add le_rfl (hZ g))
      (by positivity) (by positivity)).trans_eq (by ring)
  have hbi : Integrable (fun g => L * (r * ‖g‖ + r ^ 2 * ‖g‖ ^ 2)) γ :=
    ((h1.const_mul r).add (h2.const_mul (r ^ 2))).const_mul L
  have hpt' : ∀ᵐ g ∂γ, ‖f (Z g) - f 0‖ ≤ L * (r * ‖g‖ + r ^ 2 * ‖g‖ ^ 2) := .of_forall hpt
  have hd : Integrable (fun g => f (Z g) - f 0) γ :=
    hbi.mono' ((hf.comp Z.continuous).sub continuous_const).aestronglyMeasurable hpt'
  have hfi : Integrable (fun g => f (Z g)) γ :=
    (hd.add (integrable_const (f 0))).congr (.of_forall fun g => sub_add_cancel _ _)
  refine ⟨hfi, ?_⟩
  rw [← integral_sub hfi (integrable_const _)]
  refine (norm_integral_le_of_norm_le hbi hpt').trans_eq ?_
  rw [integral_const_mul, integral_add (h1.const_mul _) (h2.const_mul _), integral_const_mul,
    integral_const_mul]

omit [BorelSpace E] [IsFiniteMeasure γ] in
/-- Two linear images that are `δ`-close: the means of `f` differ by at most `L δ (m₁ + M m₂)`,
where `M` bounds the sum of the operator sizes. -/
private lemma abs_integral_comp_sub_integral_comp_le (hL : 0 ≤ L)
    (hfL : ∀ x y, |f x - f y| ≤ L * ‖x - y‖ * (1 + ‖x‖ + ‖y‖)) (h1 : Integrable (‖·‖) γ)
    (h2 : Integrable (fun g => ‖g‖ ^ 2) γ) {X Y : E →L[ℝ] F} {δ M : ℝ} (hδ : 0 ≤ δ)
    (hXY : ∀ g, ‖X g - Y g‖ ≤ δ * ‖g‖) (hM : ∀ g, ‖X g‖ + ‖Y g‖ ≤ M * ‖g‖)
    (hX : Integrable (fun g => f (X g)) γ) (hY : Integrable (fun g => f (Y g)) γ) :
    |∫ g, f (X g) ∂γ - ∫ g, f (Y g) ∂γ|
      ≤ L * δ * ((∫ g, ‖g‖ ∂γ) + M * ∫ g, ‖g‖ ^ 2 ∂γ) := by
  have hpt : ∀ᵐ g ∂γ, ‖f (X g) - f (Y g)‖ ≤ L * δ * (‖g‖ + M * ‖g‖ ^ 2) :=
    .of_forall fun g => by
      refine (hfL _ _).trans ?_
      have hsum : 1 + ‖X g‖ + ‖Y g‖ ≤ 1 + M * ‖g‖ := by linarith [hM g]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (hXY g) hL) hsum (by positivity)
        (mul_nonneg hL (mul_nonneg hδ (norm_nonneg _)))).trans_eq (by ring)
  have hbi : Integrable (fun g => L * δ * (‖g‖ + M * ‖g‖ ^ 2)) γ :=
    (h1.add (h2.const_mul M)).const_mul _
  rw [← integral_sub hX hY]
  refine (norm_integral_le_of_norm_le hbi hpt).trans_eq ?_
  rw [integral_const_mul, integral_add h1 (h2.const_mul _), integral_const_mul]

end Coupling

/-- The bookkeeping of a large perturbation: the two crude bounds are linear in `Δ ≥ 1`. -/
private lemma crude_le_linear {K Δ r m₁ m₂ : ℝ} (hΔ : 1 ≤ Δ) (hr : 0 ≤ r)
    (hr2 : r ^ 2 = Δ + K ^ 2) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) :
    (r * m₁ + r ^ 2 * m₂) + (K * m₁ + K ^ 2 * m₂)
      ≤ (1 + K ^ 2) * (2 * m₁ + 2 * (1 + K ^ 2) * m₂) * Δ := by
  have hA : (1 : ℝ) ≤ 1 + K ^ 2 := le_add_of_nonneg_right (sq_nonneg K)
  have hAΔ : 1 + K ^ 2 ≤ (1 + K ^ 2) * Δ := le_mul_of_one_le_right (by positivity) hΔ
  have hr2le : r ^ 2 ≤ (1 + K ^ 2) * Δ := by
    rw [hr2]
    nlinarith [mul_le_mul_of_nonneg_left hΔ (sq_nonneg K)]
  have hrle : r ≤ (1 + K ^ 2) * Δ := by
    have h1 : 1 ≤ r := (one_le_sq_iff₀ hr).1 (hr2 ▸ le_add_of_le_of_nonneg hΔ (sq_nonneg K))
    exact (le_self_pow₀ h1 two_ne_zero).trans hr2le
  have hKle : K ≤ (1 + K ^ 2) * Δ := le_trans (by nlinarith [sq_nonneg (K - 1)]) hAΔ
  have hK2le : K ^ 2 ≤ (1 + K ^ 2) * Δ := le_trans (by linarith) hAΔ
  have hm : m₂ ≤ (1 + K ^ 2) * m₂ := le_mul_of_one_le_left hm₂ hA
  have h0 : 0 ≤ (1 + K ^ 2) * Δ := le_trans (by positivity) hAΔ
  have h1 := mul_le_mul_of_nonneg_right hrle hm₁
  have h2 := mul_le_mul hr2le hm hm₂ h0
  have h3 := mul_le_mul_of_nonneg_right hKle hm₁
  have h4 := mul_le_mul hK2le hm hm₂ h0
  linear_combination h1 + h2 + h3 + h4

/-- **Gaussian expectations are Lipschitz in the covariance near a positive definite matrix `T`**,
for pseudo-Lipschitz functions of order two, uniformly over all positive semidefinite `S`. -/
theorem exists_abs_integral_multivariateGaussian_sub_le {T : Matrix κ κ ℝ} (hT : T.PosDef)
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : EuclideanSpace ℝ κ → ℝ, Continuous f →
      (∀ x y, |f x - f y| ≤ L * ‖x - y‖ * (1 + ‖x‖ + ‖y‖)) → ∀ S : Matrix κ κ ℝ, S.PosSemidef →
        |∫ x, f x ∂multivariateGaussian 0 S - ∫ x, f x ∂multivariateGaussian 0 T|
          ≤ C * ∑ i, ∑ j, |S i j - T i j| := by
  obtain ⟨c, hc, K, hK, hb⟩ := exists_sqrt_bounds hT
  set γ := stdGaussian (EuclideanSpace ℝ κ) with hγ
  have h1 : Integrable (fun g : EuclideanSpace ℝ κ => ‖g‖) γ :=
    (ProbabilityTheory.IsGaussian.memLp_two_id (μ := γ)).integrable one_le_two |>.norm
  have h2 : Integrable (fun g : EuclideanSpace ℝ κ => ‖g‖ ^ 2) γ :=
    (ProbabilityTheory.IsGaussian.memLp_two_id (μ := γ)).integrable_norm_pow two_ne_zero
  set m₁ := ∫ g, ‖g‖ ∂γ with hm₁
  set m₂ := ∫ g, ‖g‖ ^ 2 ∂γ with hm₂
  have hm₁0 : 0 ≤ m₁ := integral_nonneg fun _ => norm_nonneg _
  have hm₂0 : 0 ≤ m₂ := integral_nonneg fun _ => sq_nonneg _
  set B := Real.sqrt (1 + K ^ 2) with hB
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  set C₁ := L / c * (m₁ + (B + K) * m₂) with hC₁
  set C₂ := L * ((1 + K ^ 2) * (2 * m₁ + 2 * (1 + K ^ 2) * m₂)) with hC₂
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun f hf hfL S hS => ?_⟩
  set Δ := ∑ i, ∑ j, |S i j - T i j| with hΔ
  have hΔ0 : 0 ≤ Δ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hlaw : ∀ (M : Matrix κ κ ℝ), ∫ x, f x ∂multivariateGaussian 0 M
      = ∫ g, f (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt M) g) ∂γ := fun M => by
    rw [multivariateGaussian, integral_map (by fun_prop) hf.aestronglyMeasurable]
    simp only [zero_add, hγ]
  rw [hlaw, hlaw]
  set X := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) with hX
  set Y := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt T) with hY
  set r := Real.sqrt (Δ + K ^ 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = Δ + K ^ 2 := Real.sq_sqrt (add_nonneg hΔ0 (sq_nonneg K))
  have hXr : ∀ g, ‖X g‖ ≤ r * ‖g‖ := fun g => (hb S hS g).2.2
  have hYK : ∀ g, ‖Y g‖ ≤ K * ‖g‖ := fun g => (hb S hS g).2.1
  obtain ⟨hXi, hXb⟩ := integrable_and_abs_integral_comp_sub_le hf hL hfL h1 h2 X hr0 hXr
  obtain ⟨hYi, hYb⟩ := integrable_and_abs_integral_comp_sub_le hf hL hfL h1 h2 Y hK hYK
  rw [add_mul]
  rcases le_total Δ 1 with h | h
  · refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hC₂0 hΔ0))
    have hrB : r ≤ B := Real.sqrt_le_sqrt (add_le_add h le_rfl)
    have hM : ∀ g, ‖X g‖ + ‖Y g‖ ≤ (B + K) * ‖g‖ := fun g => by
      rw [add_mul]
      exact add_le_add ((hXr g).trans (mul_le_mul_of_nonneg_right hrB (norm_nonneg g))) (hYK g)
    refine (abs_integral_comp_sub_integral_comp_le hL hfL h1 h2 (div_nonneg hΔ0 hc.le)
      (fun g => (hb S hS g).1) hM hXi hYi).trans_eq ?_
    rw [← hm₁, ← hm₂, hC₁]
    ring
  · refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hC₁0 hΔ0))
    refine (abs_sub_le _ (∫ _, f 0 ∂γ) _).trans ?_
    rw [abs_sub_comm (∫ _, f 0 ∂γ)]
    refine (add_le_add hXb hYb).trans ?_
    rw [← mul_add, ← hm₁, ← hm₂, hC₂, mul_assoc L]
    exact mul_le_mul_of_nonneg_left (crude_le_linear h hr0 hr2 hm₁0 hm₂0) hL

/-- A Lipschitz function of a coordinate of a Gaussian vector has all moments. -/
theorem _root_.LipschitzWith.memLp_comp_apply_multivariateGaussian {ι : Type*} [Fintype ι]
    [DecidableEq ι] {φ : ℝ → ℝ} {L : NNReal} (hφ : LipschitzWith L φ) (S : Matrix ι ι ℝ) (i : ι)
    {q : ENNReal} (hq : q ≠ ⊤) :
    MeasureTheory.MemLp (fun h : EuclideanSpace ℝ ι => φ (h i)) q (multivariateGaussian 0 S) := by
  have h : MeasureTheory.MemLp (fun h : EuclideanSpace ℝ ι => h i) q
      (multivariateGaussian 0 S) := IsGaussian.memLp_dual _ (EuclideanSpace.proj i) q hq
  refine ((h.norm.const_mul (L : ℝ)).add (MeasureTheory.memLp_const |φ 0|)).mono'
    (hφ.continuous.comp_aestronglyMeasurable h.aestronglyMeasurable) (.of_forall fun x => ?_)
  have hx := hφ.dist_le_mul (x i) 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero] at hx
  simp only [Pi.add_apply, Real.norm_eq_abs]
  linarith [abs_sub_abs_le_abs_sub (φ (x i)) (φ 0)]

end ProbabilityTheory

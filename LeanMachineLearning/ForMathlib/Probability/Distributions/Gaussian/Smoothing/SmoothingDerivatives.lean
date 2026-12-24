/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.GaussianAffineDerivative
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivDiv
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.AffineTiltedBounds
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.FiniteMeasureExpContinuity
import LeanMachineLearning.ForMathlib.Analysis.Calculus.ExpIteratedDeriv
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.WeightedProduct

/-!
# Relative derivative bounds for Gaussian smoothing
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- A polynomial norm bound gives an exponentially weighted moment under any real Gaussian. -/
theorem ProbabilityTheory.integrable_exp_mul_abs_smul_gaussianReal_of_norm_le_pow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℝ} {v : ℝ≥0} {g : ℝ → E} (hg : AEStronglyMeasurable g (gaussianReal m v))
    {C : ℝ} {k : ℕ} (h : ∀ᵐ z ∂gaussianReal m v, ‖g z‖ ≤ C * (1 + |z|) ^ k)
    (D : ℝ) : Integrable (fun z => Real.exp (D * |z|) • g z) (gaussianReal m v) := by
  have hC : 0 ≤ C := by
    obtain ⟨z, hz⟩ := h.exists
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hz) (by positivity)
  refine ((integrable_exp_mul_abs_gaussianReal (m := m) (v := v) (D + k)).const_mul C).mono'
    ((by fun_prop : AEStronglyMeasurable (fun z => Real.exp (D * |z|)) _).smul hg) ?_
  filter_upwards [h] with z hz
  have hp : (1 + |z|) ^ k ≤ Real.exp ((k : ℝ) * |z|) := by
    rw [Real.exp_natCast_mul]
    have hb : 1 + |z| ≤ Real.exp |z| := by simpa only [add_comm] using Real.add_one_le_exp |z|
    exact pow_le_pow_left₀ (by positivity) hb k
  calc
    ‖Real.exp (D * |z|) • g z‖ = ‖g z‖ * Real.exp (D * |z|) := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    _ ≤ C * Real.exp ((k : ℝ) * |z|) * Real.exp (D * |z|) :=
      mul_le_mul_of_nonneg_right (hz.trans (mul_le_mul_of_nonneg_left hp hC))
        (Real.exp_pos _).le
    _ = C * Real.exp ((D + k) * |z|) := by
      rw [mul_assoc, ← Real.exp_add, add_mul, add_comm (D * |z|)]

namespace ProbabilityTheory

/-- The smoothed Boltzmann weight `W(x) = 𝔼 exp (u (x + c z))`, as a function of `x`. -/
local notation "W[" u ", " c "]" =>
  fun x : ℝ => ∫ z, Real.exp (u (x + c * z)) ∂gaussianReal 0 1

/-- The value of the smoothed Boltzmann weight at `x`. -/
local notation "W[" u ", " c ", " x "]" => ∫ z, Real.exp (u (x + c * z)) ∂gaussianReal 0 1

/-- Bounded derivatives of the potential give location derivatives of its smoothed Boltzmann
weight through two further orders. A nonzero thermal scale is needed for the extra derivatives. -/
theorem differentiable_iteratedDeriv_integral_exp_comp_add_mul_gaussianReal
    {n : ℕ} {D U : ℝ} {u : ℝ → ℝ} (hu : Measurable u) (hU : ∀ x, u x ≤ U)
    (hd : ∀ j < n, Differentiable ℝ (iteratedDeriv j u))
    (hD : ∀ j, 1 ≤ j → j ≤ n → ∀ x, |iteratedDeriv j u x| ≤ D)
    {c : ℝ} (hc : c ≠ 0) :
    ∀ j < n + 2, Differentiable ℝ (iteratedDeriv j W[u, c]) := by
  obtain ⟨C, -, h⟩ := exists_norm_iteratedDeriv_exp_comp_le_of_forall_le n D
  obtain ⟨hdf, hnorm⟩ := h u U hU hd hD
  exact differentiable_iteratedDeriv_integral_comp_add_mul_gaussianReal
    hdf ((Real.measurable_exp.comp hu).iteratedDeriv n).aestronglyMeasurable hnorm hc

/-- Integrating a normalized derivative mark against the Boltzmann weight turns it into the
same normalized derivative mark of the smoothed weight. This uses only derivatives up to
the order of the mark, including at zero thermal scale. -/
theorem integral_iteratedDeriv_exp_div_mul_exp {μ : Measure ℝ} [IsFiniteMeasure μ]
    {n : ℕ} {D U : ℝ} {u : ℝ → ℝ} (hU : ∀ x, u x ≤ U)
    (hd : ∀ j < n, Differentiable ℝ (iteratedDeriv j u))
    (hD : ∀ j, 1 ≤ j → j ≤ n → ∀ x, |iteratedDeriv j u x| ≤ D)
    {j : ℕ} (hj : j ≤ n) (c x : ℝ) :
    (∫ z, iteratedDeriv j (fun s => Real.exp (u s)) (x + c * z) / Real.exp (u (x + c * z)) *
        Real.exp (u (x + c * z)) ∂μ) / ∫ z, Real.exp (u (x + c * z)) ∂μ =
      iteratedDeriv j (fun s => ∫ z, Real.exp (u (s + c * z)) ∂μ) x /
        ∫ z, Real.exp (u (x + c * z)) ∂μ := by
  obtain ⟨K, -, h⟩ := exists_norm_iteratedDeriv_exp_comp_le_of_forall_le n D
  obtain ⟨hdf, hnorm⟩ := h u U hU hd hD
  simp only [div_mul_cancel₀ _ (Real.exp_pos _).ne']
  exact congrArg (· / _) (congrFun (iteratedDeriv_integral_comp_add_mul_of_norm_le (μ := μ) c
    (fun i hi => hdf i (hi.trans_le hj)) fun i hi => hnorm i (hi.trans hj)) x).symm

/-- On a bounded range of thermal scales, derivatives of the smoothed Boltzmann
weight are bounded relative to the weight. Each of the two orders gained from the
Gaussian density costs one inverse power of the scale. -/
theorem exists_abs_iteratedDeriv_integral_exp_comp_add_mul_gaussianReal_le
    (n : ℕ) (D : ℝ) (L S : ℝ≥0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ u : ℝ → ℝ, LipschitzWith L u →
      (∃ U : ℝ, ∀ x, u x ≤ U) →
      (∀ j < n, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j, 1 ≤ j → j ≤ n → ∀ x, |iteratedDeriv j u x| ≤ D) →
      ∀ c : ℝ, |c| ≤ S → ∀ s, 0 < W[u, c, s] ∧
        (∀ j ≤ n, |iteratedDeriv j W[u, c] s| ≤ K * W[u, c, s]) ∧
        (c ≠ 0 → |c| * |iteratedDeriv (n + 1) W[u, c] s| ≤ K * W[u, c, s] ∧
                  c ^ 2 * |iteratedDeriv (n + 2) W[u, c] s| ≤ K * W[u, c, s]) := by
  obtain ⟨C, hC, hAll⟩ := exists_abs_iteratedDeriv_exp_comp_le_of_forall_abs_le n D
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  let γ := gaussianReal 0 1
  let B (z : ℝ) := (L : ℝ) * S * |z|
  let P (z : ℝ) := (1 + |z|) ^ 2
  let Z := ∫ z, Real.exp (-B z) ∂γ
  have hEi : Integrable (fun z => Real.exp (B z)) γ :=
    integrable_exp_mul_abs_gaussianReal _
  have hPi : Integrable (fun z => P z * Real.exp (B z)) γ := by
    have hP : AEStronglyMeasurable P γ := by dsimp only [P]; fun_prop
    refine (integrable_exp_mul_abs_smul_gaussianReal_of_norm_le_pow hP (C := 1) (k := 2)
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (by positivity), one_mul])
      ((L : ℝ) * S)).congr (ae_of_all _ fun z => ?_)
    simp only [B, smul_eq_mul, mul_comm (Real.exp _)]
  let K := max 1 (C * (∫ z, P z * Real.exp (B z) ∂γ) / Z)
  refine ⟨K, le_max_left _ _, fun u hu ⟨U, huU⟩ hd hD c hc => ?_⟩
  let f := Real.exp ∘ u
  obtain ⟨hdf, hb⟩ := hAll u hd hD
  have hnorm (j : ℕ) (hj : j ≤ n) (x : ℝ) : ‖iteratedDeriv j f x‖ ≤ C * Real.exp U := by
    rw [Real.norm_eq_abs]
    exact (hb j hj x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (huU x)) hC₀)
  have hm (j : ℕ) : Measurable (iteratedDeriv j f) :=
    (Real.measurable_exp.comp hu.continuous.measurable).iteratedDeriv j
  intro s
  set W : ℝ → ℝ := W[u, c]
  have hZ : 0 < W s :=
    integral_exp_pos_of_ae_le (hu.continuous.measurable.comp (by fun_prop)).aemeasurable
      (ae_of_all γ fun z => huU _)
  have hratio (p : ℝ → ℝ) (hpm : Measurable p) (hp : ∀ z, |p z| ≤ P z)
      (j : ℕ) (hj : j ≤ n) :
      |∫ z, p z * iteratedDeriv j f (s + c * z) ∂γ| ≤ K * W s := by
    have hpi : Integrable (fun z => |p z| * Real.exp (B z)) γ := by
      have hBm : Measurable (fun z => Real.exp (B z)) := by dsimp only [B]; fun_prop
      refine hPi.mono' ((continuous_abs.measurable.comp hpm).mul hBm).aestronglyMeasurable ?_
      exact ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (hp z) (Real.exp_pos _).le
    have hle := norm_integral_smul_comp_add_smul_div_exp_le_of_lipschitzWith aemeasurable_id hu
      (hm j).stronglyMeasurable (fun x => by rw [Real.norm_eq_abs]; exact hb j hj x)
      hpm.aestronglyMeasurable hEi hpi s hc
    change ‖∫ z, p z • iteratedDeriv j f (s + c * z) ∂γ‖ / W s ≤
      C * (∫ z, |p z| * Real.exp (B z) ∂γ) / Z at hle
    rw [div_le_iff₀ hZ] at hle
    replace hle : |∫ z, p z * iteratedDeriv j f (s + c * z) ∂γ| ≤
        (C * (∫ z, |p z| * Real.exp (B z) ∂γ) / Z) * W s := by
      simpa only [Real.norm_eq_abs, smul_eq_mul] using hle
    refine hle.trans (mul_le_mul_of_nonneg_right ?_ hZ.le)
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (integral_mono hpi hPi fun z => mul_le_mul_of_nonneg_right (hp z) (Real.exp_pos _).le)
      hC₀) (integral_nonneg fun z => (Real.exp_pos _).le)).trans (le_max_right _ _)
  have hP₁ (z : ℝ) : 1 ≤ P z := by
    dsimp only [P]
    nlinarith [abs_nonneg z, sq_nonneg |z|]
  have hP₂ (z : ℝ) : |z| ≤ P z := by
    dsimp only [P]
    nlinarith [abs_nonneg z, sq_nonneg |z|]
  have hP₃ (z : ℝ) : |z ^ 2 - 1| ≤ P z := by
    rw [← sq_abs z]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg _), abs_one]
    dsimp only [P]
    nlinarith [abs_nonneg z]
  refine ⟨hZ, fun j hj => ?_, fun hc₀ => ?_⟩
  · change |iteratedDeriv j (fun s => ∫ z, f (s + c * z) ∂γ) s| ≤ K * W s
    rw [iteratedDeriv_integral_comp_add_mul_of_norm_le (μ := γ) (f := f) c
      (fun i hi => hdf i (hi.trans_le hj)) (fun i hi => hnorm i (hi.trans hj))]
    simpa only [one_mul] using hratio (fun _ => 1) measurable_const
      (fun z => by rw [abs_one]; exact hP₁ z) j hj
  · obtain ⟨h1, h2⟩ := iteratedDeriv_succ_succ_integral_comp_add_mul_gaussianReal hdf
      (hm n).aestronglyMeasurable hnorm hc₀
    change iteratedDeriv (n + 1) W = _ at h1
    change iteratedDeriv (n + 2) W = _ at h2
    constructor
    · simp only [h1]
      have he : (∫ z, (z / c) • iteratedDeriv n f (s + c * z) ∂γ) =
          c⁻¹ * ∫ z, z * iteratedDeriv n f (s + c * z) ∂γ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun z => by
          simp only [smul_eq_mul, div_eq_mul_inv]; ring)
      rw [he, abs_mul, abs_inv, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.2 hc₀), one_mul]
      exact hratio id measurable_id hP₂ n le_rfl
    · simp only [h2]
      have he : (∫ z, ((z ^ 2 - 1) / c ^ 2) • iteratedDeriv n f (s + c * z) ∂γ) =
          (c ^ 2)⁻¹ * ∫ z, (z ^ 2 - 1) * iteratedDeriv n f (s + c * z) ∂γ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun z => by
          simp only [smul_eq_mul, div_eq_mul_inv]; ring)
      rw [he, abs_mul, abs_of_nonneg (inv_nonneg.2 (sq_nonneg _)), ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hc₀), one_mul]
      exact hratio (fun z => z ^ 2 - 1) (by fun_prop) hP₃ n le_rfl

/-- For heat variance w times δ with δ bounded away from zero, the weight w bounds
products of normalized smoothed derivatives even if one factor has two extra derivatives. -/
theorem exists_mul_prod_abs_iteratedDeriv_integral_exp_comp_add_mul_gaussianReal_div_le
    (n : ℕ) (hn : 1 ≤ n) (D : ℝ)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (δ₁ : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ u : ℝ → ℝ,
      (∃ U : ℝ, ∀ x, u x ≤ U) →
      (∀ j < n, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j, 1 ≤ j → j ≤ n → ∀ x, |iteratedDeriv j u x| ≤ D) →
      ∀ δ ∈ Icc δ₀ δ₁, ∀ w ∈ Icc (0 : ℝ) 1,
        ∀ {I : Type*} (s : Finset I) (d : I → ℕ) (x : I → ℝ),
          (∑ i ∈ s, d i ≤ n + 2) →
          w * ∏ i ∈ s, |iteratedDeriv (d i) W[u, Real.sqrt (w * δ)] (x i) /
            W[u, Real.sqrt (w * δ), x i]| ≤ K ^ s.card := by
  let S : ℝ≥0 := ⟨Real.sqrt δ₁, Real.sqrt_nonneg δ₁⟩
  obtain ⟨K₀, hK₀, hK⟩ := exists_abs_iteratedDeriv_integral_exp_comp_add_mul_gaussianReal_le
    n D D.toNNReal S
  let A := max 1 (((S : ℝ) + 1) / δ₀)
  let K := K₀ * A
  have hA : 1 ≤ A := le_max_left _ _
  have hK₁ : 1 ≤ K := one_le_mul_of_one_le_of_one_le hK₀ hA
  refine ⟨K, hK₁, fun u hU hd hD δ hδ w hw => ?_⟩
  have hu : LipschitzWith D.toNNReal u := by
    have hD₀ : 0 ≤ D := (abs_nonneg _).trans (hD 1 le_rfl hn 0)
    have hdiff : Differentiable ℝ u := by simpa only [iteratedDeriv_zero] using hd 0 hn
    refine lipschitzWith_of_nnNorm_deriv_le hdiff fun x => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal D hD₀, Real.norm_eq_abs,
      ← iteratedDeriv_one]
    exact hD 1 le_rfl hn x
  intro I s d x hsum
  set c := Real.sqrt (w * δ)
  set W : ℝ → ℝ := W[u, c]
  rcases eq_or_lt_of_le hw.1 with hw0 | hw_pos
  · rw [← hw0, zero_mul]
    exact pow_nonneg (zero_le_one.trans hK₁) _
  have hδpos := hδ₀.trans_le hδ.1
  have hcpos : 0 < c := Real.sqrt_pos.2 (mul_pos hw_pos hδpos)
  have hc : c ≤ S :=
    Real.sqrt_le_sqrt ((mul_le_of_le_one_left hδpos.le hw.2).trans hδ.2)
  have hc_sq : c ^ 2 = w * δ := Real.sq_sqrt (mul_nonneg hw.1 hδpos.le)
  have hscale : |c| ≤ S := (abs_of_pos hcpos).trans_le hc
  have hW (y) : 0 < W y := (hK u hu hU hd hD c hscale y).1
  have hKle : K₀ ≤ K := le_mul_of_one_le_right (zero_le_one.trans hK₀) hA
  apply Finset.mul_prod_le_pow_card_of_sum_le_two_mul_add_one s n hw.2
    (hsum.trans (by omega)) (fun _ _ => abs_nonneg _)
  · intro i hi hdi
    rw [abs_div, abs_of_pos (hW (x i))]
    exact ((div_le_iff₀ (hW (x i))).2 ((hK u hu hU hd hD c hscale (x i)).2.1 _ hdi)).trans hKle
  · intro i hi hdi
    have himax : d i ≤ n + 2 :=
      (Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hi).trans hsum
    obtain ⟨h₁, h₂⟩ := (hK u hu hU hd hD c hscale (x i)).2.2 hcpos.ne'
    rw [abs_of_pos hcpos] at h₁
    have hA₁ : c / δ ≤ A := by
      have hc' : c ≤ (S : ℝ) + 1 := hc.trans (by linarith)
      exact (div_le_div_of_nonneg_right hc' hδpos.le).trans
        ((div_le_div_of_nonneg_left (by positivity : 0 ≤ (S : ℝ) + 1) hδ₀ hδ.1).trans
          (le_max_right _ _))
    have hA₂ : δ⁻¹ ≤ A := by
      refine (inv_le_inv₀ hδpos hδ₀).2 hδ.1 |>.trans ?_
      rw [← one_div]
      exact (div_le_div_of_nonneg_right (le_add_of_nonneg_left (NNReal.coe_nonneg S)) hδ₀.le).trans
        (le_max_right _ _)
    rw [abs_div, abs_of_pos (hW (x i))]
    rcases (show d i = n + 1 ∨ d i = n + 2 by omega) with hj | hj
    · rw [hj]
      calc
        w * (|iteratedDeriv (n + 1) W (x i)| / W (x i)) =
            (c * |iteratedDeriv (n + 1) W (x i)| / W (x i)) * (c / δ) := by
          field_simp [(hW (x i)).ne', hδpos.ne']
          linear_combination -|iteratedDeriv (n + 1) W (x i)| * hc_sq
        _ ≤ K₀ * A := mul_le_mul ((div_le_iff₀ (hW (x i))).2 h₁) hA₁
          (by positivity) (zero_le_one.trans hK₀)
    · rw [hj]
      calc
        w * (|iteratedDeriv (n + 2) W (x i)| / W (x i)) =
            (c ^ 2 * |iteratedDeriv (n + 2) W (x i)| / W (x i)) * δ⁻¹ := by
          field_simp [(hW (x i)).ne', hδpos.ne']
          linear_combination -|iteratedDeriv (n + 2) W (x i)| * hc_sq
        _ ≤ K₀ * A := mul_le_mul ((div_le_iff₀ (hW (x i))).2 h₂) hA₂
          (by positivity) (zero_le_one.trans hK₀)

/-- At a fixed nonzero scale, the smoothed Boltzmann weight is positive, differentiable through
order `n + 2`, and has bounded ratios of each derivative to the weight. The constant can depend
on the scale and the original derivative bound. -/
theorem exists_differentiable_iteratedDeriv_and_abs_div_le_gaussian_smoothing
    (n : ℕ) (hn : 1 ≤ n) (D : ℝ) {c : ℝ} (hc : c ≠ 0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (u : ℝ → ℝ) {U : ℝ}, (∀ x, u x ≤ U) →
      (∀ j < n, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j, 1 ≤ j → j ≤ n → ∀ x, |iteratedDeriv j u x| ≤ D) →
      (∀ x, 0 < W[u, c, x] ∧ W[u, c, x] ≤ Real.exp U) ∧
        (∀ j < n + 2, Differentiable ℝ (iteratedDeriv j W[u, c])) ∧
        ∀ j ≤ n + 2, ∀ x, |iteratedDeriv j W[u, c] x / W[u, c, x]| ≤ K := by
  obtain ⟨K, hK, hb⟩ :=
    exists_mul_prod_abs_iteratedDeriv_integral_exp_comp_add_mul_gaussianReal_div_le
      n hn D (sq_pos_of_ne_zero hc) (c ^ 2)
  refine ⟨K, hK, fun u U hU hd hD => ?_⟩
  have hu : Measurable u := (by simpa only [iteratedDeriv_zero] using hd 0 (by omega) :
    Differentiable ℝ u).continuous.measurable
  refine ⟨fun x => ?_,
    differentiable_iteratedDeriv_integral_exp_comp_add_mul_gaussianReal hu hU hd hD hc,
    fun j hj x => ?_⟩
  · have hm : Measurable fun z => u (x + c * z) := hu.comp (by fun_prop)
    have hbound := ae_of_all (gaussianReal 0 1) fun z => hU (x + c * z)
    refine ⟨integral_exp_pos_of_ae_le hm.aemeasurable hbound, ?_⟩
    exact (integral_mono_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le)
      (integrable_const (Real.exp U)) (hbound.mono fun _ h => Real.exp_le_exp.2 h)).trans_eq
      (by simp)
  · have hW (x : ℝ) : W[u, c, x] = W[u, Real.sqrt (c ^ 2), x] := by
      rw [Real.sqrt_sq_eq_abs]
      exact (integral_gaussianReal_abs_mul 1 (fun z => Real.exp (u (x + z))) c).symm
    have h := hb u ⟨U, hU⟩ hd hD (c ^ 2) ⟨le_rfl, le_rfl⟩ 1 ⟨zero_le_one, le_rfl⟩
      ({()} : Finset Unit) (fun _ => j) (fun _ => x) (by simpa only [Finset.sum_singleton] using hj)
    simpa only [hW, one_mul, Finset.prod_singleton, Finset.card_singleton, pow_one] using h

end ProbabilityTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.NTK.Foundations.MatrixMeasurability
public import LeanMachineLearning.Optimization.NTK.Initialization.GaussianQuadraticVariance

/-!
# Conditional Chebyshev Bounds for the Residual of a Gaussian Weight Matrix

Let `V ~ 𝒩(0,1)^{n×p}` be a layer's weight matrix and `P` an orthogonal projector built from the
*past* `a ∈ Ω` (e.g. onto the span of the forward features). By Lemma 2.26 the projected part
`V P` and the residual `V Pᗮ` are independent. Quantities such as the backward sensitivities `u`
depend on `V` only through `V P` (and on the *future*, also part of `a`), so, conditionally on
`(a, V P)`, the residual contributes a centred Gaussian quadratic or linear form with explicitly
bounded variance.

* `gaussianInit_measure_le_lintegral_of_section`: the generic transfer. A bound `B x` on the
  `Pᗮ`-section probability, for every value `x` of `V P`, bounds the joint probability by
  `∫ B (V P)`.
* `conditional_measure_le_lintegral_of_section`: the same with a random past `a`. All three
  conditional Chebyshev bounds below are instances.
* `conditional_traceForm_chebyshev`: for a weight matrix `B = B(V P, a)`,
  `P(|∑ᵢⱼ Bᵢⱼ ((V Pᗮ) A (V Pᗮ)ᵀ)ᵢⱼ − tr B · tr(Pᗮ A Pᗮ)| ≥ ε) ≤ ∫ min 1 (2 ‖B‖_F² ‖A‖_F² / ε²)`;
* `conditional_quadForm_chebyshev`, its rank-one case `B = u vᵀ`: for vectors `u = u(V P, a)`,
  `v = v(V P, a)` and a weight matrix `A(a)`,
  `P(|uᵀ (V Pᗮ) A (V Pᗮ)ᵀ v − (u ⬝ᵥ v) tr(Pᗮ A Pᗮ)| ≥ ε) ≤ ∫ min 1 (2 ‖u‖² ‖v‖² ‖A‖_F² / ε²)`
  (the `min 1` makes the bound usable with convergence in measure of the integrand).
* `conditional_linearForm_chebyshev`: `P(|u ⬝ᵥ ((V Pᗮ) b)| ≥ ε) ≤ ∫ min 1 (‖u‖² ‖b‖² / ε²)`.
* `gaussianInit_linearForm_chebyshev`, `integral_linearForm_sq_gaussianInit`: the unconditional
  linear-form analogue of `gaussianInit_quadForm_chebyshev`.

These are the probabilistic core of the decoupling approximation `G_k ≈ G_{k+1} · Φ'_k` and of the
gradient-independence invariant in `Deep/BackwardConcentration.lean`.
-/

@[expose]
public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace NTK

/-- **Conditional measure bound from sections.** Let `W` have i.i.d. standard Gaussian entries and
`P` be an orthogonal projector, so that `W P` and `W (1 - P)` are independent. If every section
`{V | (x, V (1 - P)) ∈ E}` of an event `E` has probability at most `B x`, then `{V | (V P, V (1
- P)) ∈ E}` has probability at most `∫⁻ B (V P)`. -/
theorem gaussianInit_measure_le_lintegral_of_section
    (n p : ℕ) (P : Matrix (Fin p) (Fin p) ℝ) (hP : IsStarProjection P)
    (E : Set (Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ)) (hE : MeasurableSet E)
    (B : Matrix (Fin n) (Fin p) ℝ → ℝ≥0∞) (hB : Measurable B)
    (hsec : ∀ x : Matrix (Fin n) (Fin p) ℝ,
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p => gaussianReal 0 1) {V | (x, Matrix.of
          V * (1 - P)) ∈ E} ≤ B x) :
    (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p => gaussianReal 0 1) {V | (Matrix.of V *
        P, Matrix.of V * (1 - P)) ∈ E} ≤
      ∫⁻ V, B (Matrix.of V * P) ∂(Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p =>
          gaussianReal 0 1) := by
  have hX : Measurable (fun V : Fin n → Fin p → ℝ => Matrix.of V * P) := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    simp only [Matrix.mul_apply, Matrix.of_apply]
    exact Finset.measurable_sum _ fun k _ =>
      ((measurable_pi_apply k).comp (measurable_pi_apply i)).mul_const _
  have hY : Measurable (fun V : Fin n → Fin p → ℝ => Matrix.of V * (1 - P)) := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    simp only [Matrix.mul_apply, Matrix.of_apply]
    exact Finset.measurable_sum _ fun k _ =>
      ((measurable_pi_apply k).comp (measurable_pi_apply i)).mul_const _
  have hind := indepFun_gaussian_orthogonal_projection (ι := Fin n) P hP
  rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable] at hind
  have hpair : Measurable (fun V : Fin n → Fin p → ℝ =>
      (Matrix.of V * P, Matrix.of V * (1 - P))) := hX.prodMk hY
  have h1 : (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p =>
      gaussianReal 0 1) {V | (Matrix.of V * P, Matrix.of V * (1 - P)) ∈ E} =
      ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p => gaussianReal 0 1).map (fun V : Fin n
          → Fin p → ℝ =>
        (Matrix.of V * P, Matrix.of V * (1 - P)))) E := by
    rw [Measure.map_apply hpair hE]; rfl
  rw [h1, hind, Measure.prod_apply hE]
  calc ∫⁻ x, ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p => gaussianReal 0 1).map (fun V
      : Fin n → Fin p → ℝ =>
          Matrix.of V * (1 - P))) (Prod.mk x ⁻¹' E)
        ∂((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p => gaussianReal 0 1).map (fun V :
            Fin n → Fin p → ℝ => Matrix.of V * P))
      ≤ ∫⁻ x, B x ∂((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p => gaussianReal 0 1).map
          (fun V : Fin n → Fin p → ℝ => Matrix.of V * P)) := by
        refine lintegral_mono fun x => ?_
        have hsect : MeasurableSet (Prod.mk x ⁻¹' E) := measurable_prodMk_left hE
        rw [Measure.map_apply hY hsect]
        exact hsec x
    _ = ∫⁻ V, B (Matrix.of V * P) ∂(Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p =>
        gaussianReal 0 1) := lintegral_map hB hX


section linear

/-- Second moment of the bilinear Gaussian linear form: `E[(u ⬝ᵥ W c)²] = ‖u‖² ‖c‖²`. This is the
diagonal case of `integral_gaussianMatrix_bilinear_mul_bilinear`. -/
theorem integral_linearForm_sq_gaussianInit (n p : ℕ) (u : Fin n → ℝ) (c : Fin p → ℝ) :
    ∫ W : Fin n → Fin p → ℝ, (u ⬝ᵥ (Matrix.of W *ᵥ c)) ^ 2 ∂(Measure.pi fun _ : Fin n => Measure.pi
        fun _ : Fin p => gaussianReal 0 1) =
      (u ⬝ᵥ u) * (c ⬝ᵥ c) := by
  simp only [sq, integral_gaussianMatrix_bilinear_mul_bilinear]

/-- **Chebyshev bound for the Gaussian linear form** `u ⬝ᵥ (W c)`: it is centred with second
moment `‖u‖² ‖c‖²`. -/
theorem gaussianInit_linearForm_chebyshev (n p : ℕ) (u : Fin n → ℝ) (c : Fin p → ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p =>
        gaussianReal 0 1) {W | ε ≤ |u ⬝ᵥ (Matrix.of W *ᵥ c)|} ≤
      ENNReal.ofReal ((u ⬝ᵥ u) * (c ⬝ᵥ c) / ε ^ 2) := by
  have hmem := memLp_linearForm_gaussianInit u c
  have h := meas_ge_le_variance_div_sq hmem hε
  have hmean : (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p => gaussianReal 0 1)[fun W :
      Fin n → Fin p → ℝ => u ⬝ᵥ (Matrix.of W *ᵥ c)] = 0 :=
    integral_linearForm_gaussianInit u c
  simp only [hmean, sub_zero] at h
  refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [variance_eq_sub hmem]
  simp only [Pi.pow_apply]
  rw [integral_linearForm_sq_gaussianInit, hmean]
  ring

end linear

section conditional

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Conditional measure bound from sections, with a random projector.** Let `P` be a random
orthogonal projector on `(Ω, μ)`, let `W` be an independent standard Gaussian matrix, and let `E`
be a measurable set of points `((x, y), a)`. If for all `a` and `x` the event
`((x, W (1 - P a)), a) ∈ E` has probability at most `b (x, a)`, then `((W P, W (1 - P)), a) ∈ E`
has joint measure at most `∫⁻ b (W P, a)`. -/
theorem conditional_measure_le_lintegral_of_section
    (μ : Measure Ω) {n p : ℕ} {P : Ω → Matrix (Fin p) (Fin p) ℝ} (hP : ∀ a, IsStarProjection (P a))
    (hPm : Measurable P)
    {E : Set ((Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ) × Ω)} (hE : MeasurableSet E)
    {b : Matrix (Fin n) (Fin p) ℝ × Ω → ℝ≥0∞} (hb : Measurable b)
    (hsec : ∀ (a : Ω) (x : Matrix (Fin n) (Fin p) ℝ),
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p => gaussianReal 0 1)
        {V | ((x, Matrix.of V * (1 - P a)), a) ∈ E} ≤ b (x, a)) :
    (μ.prod (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p => gaussianReal 0 1))
        {q | ((Matrix.of q.2 * P q.1, Matrix.of q.2 * (1 - P q.1)), q.1) ∈ E} ≤
      ∫⁻ q, b (Matrix.of q.2 * P q.1, q.1)
        ∂(μ.prod (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p => gaussianReal 0 1)) := by
  have hOf : Measurable
      (fun q : Ω × (Fin n → Fin p → ℝ) => (Matrix.of q.2 : Matrix (Fin n) (Fin p) ℝ)) :=
    measurable_snd
  have hX : Measurable (fun q : Ω × (Fin n → Fin p → ℝ) => Matrix.of q.2 * P q.1) :=
    Measurable.matrix_mul hOf (hPm.comp measurable_fst)
  have hY := Measurable.matrix_mul hOf
    ((measurable_orthogonalComplement hPm).comp measurable_fst)
  refine (Measure.prod_apply (((hX.prodMk hY).prodMk measurable_fst) hE)).trans_le ?_
  refine le_of_le_of_eq ?_
    (lintegral_prod _ (hb.comp (hX.prodMk measurable_fst)).aemeasurable).symm
  exact lintegral_mono fun a => gaussianInit_measure_le_lintegral_of_section n p (P a) (hP a) _
    (measurable_prodMk_right hE) _ (hb.comp measurable_prodMk_right) (hsec a)

/-- Section bound for the trace form: for a fixed `B₀` and a projector `Q = Pᗮ`, the `Pᗮ`-trace form
concentrates. -/
lemma traceForm_section_le (n p : ℕ) (Q A : Matrix (Fin p) (Fin p) ℝ)
    (hQ : IsStarProjection Q) (B₀ : Matrix (Fin n) (Fin n) ℝ) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p =>
        gaussianReal 0 1) {V | ε ≤ |∑ i, ∑ j, B₀ i j *
          (((Matrix.of V * Q) * A * (Matrix.of V * Q)ᵀ) i j) - B₀.trace * (Q * A * Q).trace|} ≤
      ENNReal.ofReal (2 * (∑ i, ∑ j, B₀ i j ^ 2) * (∑ k, ∑ l, A k l ^ 2) / ε ^ 2) := by
  have hmat : ∀ V : Fin n → Fin p → ℝ,
      ((Matrix.of V * Q) * A * (Matrix.of V * Q)ᵀ) =
        Matrix.of V * (Q * A * Q) * (Matrix.of V)ᵀ := by
    intro V
    rw [Matrix.transpose_mul, hQ.transpose_eq]
    simp only [Matrix.mul_assoc]
  simp_rw [hmat]
  refine (gaussianInit_traceForm_chebyshev n p B₀ (Q * A * Q) hε).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg ε)
  have hB : 0 ≤ ∑ i, ∑ j, B₀ i j ^ 2 :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _
  have := frobSq_compress_le Q hQ A
  exact mul_le_mul_of_nonneg_left this (by positivity)

/-- **Conditional Chebyshev bound for the residual trace form.** Let `P` be a random orthogonal
projector and `W` a standard Gaussian matrix. The trace form `∑ᵢⱼ Bᵢⱼ ((W Pᗮ) A (W Pᗮ)ᵀ)ᵢⱼ` of the
residual part deviates from its conditional mean `tr B · tr (Pᗮ A Pᗮ)` by at least `ε` with
probability at most `∫⁻ min 1 (2 ‖B‖_F² ‖A‖_F² / ε²)`, where the weight `B` may depend on the
projected part `W P` and on the past. -/
theorem conditional_traceForm_chebyshev
    (μ : Measure Ω) (n p : ℕ)
    (P : Ω → Matrix (Fin p) (Fin p) ℝ) (hP : ∀ a, IsStarProjection (P a))
    (hPm : Measurable P) (A : Ω → Matrix (Fin p) (Fin p) ℝ) (hAm : Measurable A)
    (B : Matrix (Fin n) (Fin p) ℝ × Ω → Matrix (Fin n) (Fin n) ℝ) (hBm : Measurable B)
    {ε : ℝ} (hε : 0 < ε) :
    (μ.prod (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p => gaussianReal 0 1))
      {q | ε ≤ |∑ i, ∑ j, B (Matrix.of q.2 * P q.1, q.1) i j *
          ((Matrix.of q.2 * (1 - P q.1) * A q.1 * (Matrix.of q.2 * (1 - P q.1))ᵀ :
            Matrix (Fin n) (Fin n) ℝ) i j) -
        (B (Matrix.of q.2 * P q.1, q.1)).trace * ((1 - P q.1) * A q.1 * (1 - P q.1)).trace|} ≤
    ∫⁻ q, min 1 (ENNReal.ofReal
      (2 * (∑ i, ∑ j, B (Matrix.of q.2 * P q.1, q.1) i j ^ 2) * (∑ k, ∑ l, A q.1 k l ^ 2) /
        ε ^ 2)) ∂(μ.prod (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p =>
          gaussianReal 0 1)) := by
  have hB : Measurable fun z : (Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ) × Ω =>
      B (z.1.1, z.2) := hBm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hA : Measurable fun z : (Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ) × Ω =>
      A z.2 := hAm.comp measurable_snd
  have hPc : Measurable fun z : (Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ) × Ω =>
      1 - P z.2 := (measurable_orthogonalComplement hPm).comp measurable_snd
  have hY : Measurable fun z : (Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ) × Ω =>
      z.1.2 := measurable_snd.comp measurable_fst
  have hquad := Measurable.matrix_mul (Measurable.matrix_mul hY hA) (Measurable.matrix_transpose hY)
  have htr := (Measurable.matrix_trace hB).mul
    (Measurable.matrix_trace (Measurable.matrix_mul (Measurable.matrix_mul hPc hA) hPc))
  have hE : MeasurableSet {z : (Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ) × Ω |
      ε ≤ |∑ i, ∑ j, B (z.1.1, z.2) i j * ((z.1.2 * A z.2 * z.1.2ᵀ) i j) -
        (B (z.1.1, z.2)).trace * ((1 - P z.2) * A z.2 * (1 - P z.2)).trace|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp
      ((Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
        (hB.eval_matrix (i := i) (j := j)).mul (hquad.eval_matrix (i := i) (j := j))).sub htr))
  have hb : Measurable fun z : Matrix (Fin n) (Fin p) ℝ × Ω => min 1 (ENNReal.ofReal
      (2 * (∑ i, ∑ j, B z i j ^ 2) * (∑ k, ∑ l, A z.2 k l ^ 2) / ε ^ 2)) := by
    refine measurable_const.min (ENNReal.measurable_ofReal.comp (Measurable.div_const
      ((measurable_const.mul ?_).mul ?_) _))
    · exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
        (hBm.eval_matrix (i := i) (j := j)).pow_const 2
    · exact Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun l _ =>
        ((hAm.comp measurable_snd).eval_matrix (i := k) (j := l)).pow_const 2
  exact conditional_measure_le_lintegral_of_section μ hP hPm hE hb fun a x =>
    le_min prob_le_one (traceForm_section_le n p (1 - P a) (A a)
      (orthogonalComplement_isOrthogonalProjection _ (hP a)) (B (x, a)) hε)

/-- Section bound for the quadratic form: for fixed vectors `u₀, v₀` and a projector `Q = Pᗮ`,
the `Pᗮ`-quadratic form concentrates. It is `traceForm_section_le` for the rank-one weight
`u₀ v₀ᵀ`. -/
lemma quadForm_section_le (n p : ℕ) (Q A : Matrix (Fin p) (Fin p) ℝ)
    (hQ : IsStarProjection Q) (u₀ v₀ : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p =>
        gaussianReal 0 1) {V | ε ≤ |u₀ ⬝ᵥ (((Matrix.of V * Q) * A * (Matrix.of V * Q)ᵀ) *ᵥ v₀) -
        (u₀ ⬝ᵥ v₀) * (Q * A * Q).trace|} ≤
      ENNReal.ofReal (2 * (u₀ ⬝ᵥ u₀) * (v₀ ⬝ᵥ v₀) * (∑ k, ∑ l, A k l ^ 2) / ε ^ 2) := by
  have h := traceForm_section_le n p Q A hQ (Matrix.vecMulVec u₀ v₀) hε
  simp only [sum_sq_vecMulVec, trace_vecMulVec] at h
  simp only [dotProduct_mulVec_eq_sum_vecMulVec u₀ v₀]
  convert h using 3
  ring

/-- **Conditional Chebyshev bound for the residual quadratic form.** Let `P` be a random orthogonal
projector and `W` a standard Gaussian matrix. The quadratic form `u ⬝ᵥ (W (1 - P) A (W (1 - P))ᵀ
v)` of the residual part deviates from its conditional mean `(u ⬝ᵥ v) tr ((1 - P) A (1 - P))` by
at least `ε` with probability at most `∫⁻ min 1 (2 ‖u‖² ‖v‖² ‖A‖_F² / ε²)`, where `u`, `v` may
depend on the projected part `W P` and on the past. This is `conditional_traceForm_chebyshev` for
the rank-one weight `u vᵀ`. -/
theorem conditional_quadForm_chebyshev
    (μ : Measure Ω) (n p : ℕ)
    (P : Ω → Matrix (Fin p) (Fin p) ℝ) (hP : ∀ a, IsStarProjection (P a))
    (hPm : Measurable P) (A : Ω → Matrix (Fin p) (Fin p) ℝ) (hAm : Measurable A)
    (u v : Matrix (Fin n) (Fin p) ℝ × Ω → Fin n → ℝ) (hum : Measurable u) (hvm : Measurable v)
    {ε : ℝ} (hε : 0 < ε) :
    (μ.prod (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p => gaussianReal 0 1))
      {q | ε ≤ |u (Matrix.of q.2 * P q.1, q.1) ⬝ᵥ
          ((Matrix.of q.2 * (1 - P q.1) * A q.1 *
            (Matrix.of q.2 * (1 - P q.1))ᵀ) *ᵥ v (Matrix.of q.2 * P q.1, q.1)) -
        (u (Matrix.of q.2 * P q.1, q.1) ⬝ᵥ v (Matrix.of q.2 * P q.1, q.1)) *
          ((1 - P q.1) * A q.1 * (1 - P q.1)).trace|} ≤
    ∫⁻ q, min 1 (ENNReal.ofReal
      (2 * (u (Matrix.of q.2 * P q.1, q.1) ⬝ᵥ u (Matrix.of q.2 * P q.1, q.1)) *
      (v (Matrix.of q.2 * P q.1, q.1) ⬝ᵥ v (Matrix.of q.2 * P q.1, q.1)) *
      (∑ k, ∑ l, A q.1 k l ^
          2) / ε ^ 2)) ∂(μ.prod (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p =>
              gaussianReal 0 1)) := by
  have hB : Measurable fun y : Matrix (Fin n) (Fin p) ℝ × Ω => Matrix.vecMulVec (u y) (v y) :=
    Measurable.of_eval_matrix _ fun i j => by
      simp only [vecMulVec_apply]
      exact ((measurable_pi_apply i).comp hum).mul ((measurable_pi_apply j).comp hvm)
  have h := conditional_traceForm_chebyshev μ n p P hP hPm A hAm _ hB hε
  simp only [sum_sq_vecMulVec, trace_vecMulVec] at h
  simp only [dotProduct_mulVec_eq_sum_vecMulVec]
  refine h.trans (le_of_eq (lintegral_congr fun q => ?_))
  congr 3
  ring

/-- **Normalized conditional quadratic-form bound.** The same statement as
`conditional_quadForm_chebyshev` in the `n⁻²` normalization of the backward Gram matrices: with
`ũ = n⁻¹ ‖u‖²`, `ṽ = n⁻¹ ‖v‖²`, `Ã = n⁻¹ ‖A‖_F²` the right-hand side is
`min 1 (2 ũ ṽ Ã / (n ε²))`, so the `O(1/n)` decay is explicit. -/
theorem conditional_quadForm_chebyshev_normalized
    (μ : Measure Ω) (n p : ℕ) (hn : 0 < n)
    (P : Ω → Matrix (Fin p) (Fin p) ℝ) (hP : ∀ a, IsStarProjection (P a))
    (hPm : Measurable P) (A : Ω → Matrix (Fin p) (Fin p) ℝ) (hAm : Measurable A)
    (u v : Matrix (Fin n) (Fin p) ℝ × Ω → Fin n → ℝ) (hum : Measurable u) (hvm : Measurable v)
    {ε : ℝ} (hε : 0 < ε) :
    (μ.prod (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p => gaussianReal 0 1))
      {q | ε ≤ |((n : ℝ) ^ 2)⁻¹ * (u (Matrix.of q.2 * P q.1, q.1) ⬝ᵥ
          ((Matrix.of q.2 * (1 - P q.1) * A q.1 *
            (Matrix.of q.2 * (1 - P q.1))ᵀ) *ᵥ v (Matrix.of q.2 * P q.1, q.1))) -
        ((n : ℝ) ^ 2)⁻¹ * ((u (Matrix.of q.2 * P q.1, q.1) ⬝ᵥ v (Matrix.of q.2 * P q.1, q.1)) *
          ((1 - P q.1) * A q.1 * (1 - P q.1)).trace)|} ≤
    ∫⁻ q, min 1 (ENNReal.ofReal
      (2 * ((n : ℝ)⁻¹ * (u (Matrix.of q.2 * P q.1, q.1) ⬝ᵥ u (Matrix.of q.2 * P q.1, q.1))) *
      ((n : ℝ)⁻¹ * (v (Matrix.of q.2 * P q.1, q.1) ⬝ᵥ v (Matrix.of q.2 * P q.1, q.1))) *
      ((n : ℝ)⁻¹ * ∑ k, ∑ l, A q.1 k l ^ 2) / ((n : ℝ) * ε ^ 2)))
      ∂(μ.prod (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p => gaussianReal 0 1)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc : (0 : ℝ) < ((n : ℝ) ^ 2)⁻¹ := by positivity
  have hε' : 0 < (n : ℝ) ^ 2 * ε := by positivity
  have h := conditional_quadForm_chebyshev μ n p P hP hPm A hAm u v hum hvm hε'
  have hset : ∀ q : Ω × (Fin n → Fin p → ℝ),
      ε ≤ |((n : ℝ) ^ 2)⁻¹ * (u (Matrix.of q.2 * P q.1, q.1) ⬝ᵥ
          ((Matrix.of q.2 * (1 - P q.1) * A q.1 *
            (Matrix.of q.2 * (1 - P q.1))ᵀ) *ᵥ v (Matrix.of q.2 * P q.1, q.1))) -
        ((n : ℝ) ^ 2)⁻¹ * ((u (Matrix.of q.2 * P q.1, q.1) ⬝ᵥ v (Matrix.of q.2 * P q.1, q.1)) *
          ((1 - P q.1) * A q.1 * (1 - P q.1)).trace)| ↔
      (n : ℝ) ^ 2 * ε ≤ |u (Matrix.of q.2 * P q.1, q.1) ⬝ᵥ
          ((Matrix.of q.2 * (1 - P q.1) * A q.1 *
            (Matrix.of q.2 * (1 - P q.1))ᵀ) *ᵥ v (Matrix.of q.2 * P q.1, q.1)) -
        (u (Matrix.of q.2 * P q.1, q.1) ⬝ᵥ v (Matrix.of q.2 * P q.1, q.1)) *
          ((1 - P q.1) * A q.1 * (1 - P q.1)).trace| := by
    intro q
    rw [← mul_sub, abs_mul, abs_of_pos hc]
    exact le_inv_mul_iff₀ (by positivity)
  simp_rw [hset]
  refine h.trans (le_of_eq (lintegral_congr fun q => ?_))
  congr 2
  field_simp

/-- Chebyshev bound for a linear form of the residual part: for an orthogonal projector `Q` and a
standard Gaussian matrix `V`, `ℙ(ε ≤ |u₀ ⬝ᵥ ((V Q) b)|) ≤ (u₀ ⬝ᵥ u₀)(b ⬝ᵥ b) / ε²`. -/
lemma linearForm_section_le (n p : ℕ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (hQ : IsStarProjection Q) (u₀ : Fin n → ℝ) (b : Fin p → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p =>
        gaussianReal 0 1) {V | ε ≤ |u₀ ⬝ᵥ ((Matrix.of V * Q) *ᵥ b)|} ≤
      ENNReal.ofReal ((u₀ ⬝ᵥ u₀) * (b ⬝ᵥ b) / ε ^ 2) := by
  simp_rw [← Matrix.mulVec_mulVec]
  refine (gaussianInit_linearForm_chebyshev n p u₀ (Q *ᵥ b) hε).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg ε)
  have hu : 0 ≤ u₀ ⬝ᵥ u₀ := dotProduct_self_star_nonneg _
  exact mul_le_mul_of_nonneg_left (mulVec_dot_self_le Q hQ b) hu

/-- **Conditional Chebyshev bound for the residual linear form.** Let `P` be a random orthogonal
projector and `W` a standard Gaussian matrix. The linear form `u ⬝ᵥ (W (1 - P) b)` is at least
`ε` in absolute value with probability at most `∫⁻ min 1 ((u ⬝ᵥ u)(b ⬝ᵥ b) / ε²)`, where `u` may
depend on the projected part `W P` and on the past. -/
theorem conditional_linearForm_chebyshev
    (μ : Measure Ω) (n p : ℕ)
    (P : Ω → Matrix (Fin p) (Fin p) ℝ) (hP : ∀ a, IsStarProjection (P a))
    (hPm : Measurable P) (b : Ω → Fin p → ℝ) (hbm : Measurable b)
    (u : Matrix (Fin n) (Fin p) ℝ × Ω → Fin n → ℝ) (hum : Measurable u)
    {ε : ℝ} (hε : 0 < ε) :
    (μ.prod (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p => gaussianReal 0 1))
      {q | ε ≤ |u (Matrix.of q.2 * P q.1, q.1) ⬝ᵥ
          ((Matrix.of q.2 * (1 - P q.1)) *ᵥ b q.1)|} ≤
    ∫⁻ q, min 1 (ENNReal.ofReal
      ((u (Matrix.of q.2 * P q.1, q.1) ⬝ᵥ u (Matrix.of q.2 * P q.1, q.1)) *
      (b q.1 ⬝ᵥ b q.1) / ε ^ 2)) ∂(μ.prod (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p =>
          gaussianReal 0 1)) := by
  have hu : Measurable fun z : (Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ) × Ω =>
      u (z.1.1, z.2) := hum.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hE : MeasurableSet {z : (Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ) × Ω |
      ε ≤ |u (z.1.1, z.2) ⬝ᵥ (z.1.2 *ᵥ b z.2)|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (Measurable.dotProduct hu
      (Measurable.matrix_mulVec (measurable_snd.comp measurable_fst) (hbm.comp measurable_snd))))
  have hb : Measurable fun z : Matrix (Fin n) (Fin p) ℝ × Ω =>
      min 1 (ENNReal.ofReal ((u z ⬝ᵥ u z) * (b z.2 ⬝ᵥ b z.2) / ε ^ 2)) :=
    measurable_const.min (ENNReal.measurable_ofReal.comp (Measurable.div_const
      ((Measurable.dotProduct hum hum).mul (Measurable.dotProduct (hbm.comp measurable_snd)
        (hbm.comp measurable_snd))) _))
  exact conditional_measure_le_lintegral_of_section μ hP hPm hE hb fun a x =>
    le_min prob_le_one (linearForm_section_le n p (1 - P a)
      (orthogonalComplement_isOrthogonalProjection _ (hP a)) (u (x, a)) (b a) hε)

/-- **Normalized conditional linear-form bound.** With `ũ = n⁻¹ ‖u‖²` and `b̃ = n⁻¹ ‖b‖²`:
`P(|n⁻¹ √(n⁻¹) u ⬝ᵥ ((V Pᗮ) b)| ≥ ε) ≤ ∫ min 1 (ũ b̃ / (n ε²))`. This is the size of
`n⁻¹ ⟨b, y⟩` for the residual `y = n^{-1/2} (V Pᗮ)ᵀ u`. -/
theorem conditional_linearForm_chebyshev_normalized
    (μ : Measure Ω) (n p : ℕ) (hn : 0 < n)
    (P : Ω → Matrix (Fin p) (Fin p) ℝ) (hP : ∀ a, IsStarProjection (P a))
    (hPm : Measurable P) (b : Ω → Fin p → ℝ) (hbm : Measurable b)
    (u : Matrix (Fin n) (Fin p) ℝ × Ω → Fin n → ℝ) (hum : Measurable u)
    {ε : ℝ} (hε : 0 < ε) :
    (μ.prod (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p => gaussianReal 0 1))
      {q | ε ≤ |((n : ℝ)⁻¹ * Real.sqrt ((n : ℝ)⁻¹)) * (u (Matrix.of q.2 * P q.1, q.1) ⬝ᵥ
          ((Matrix.of q.2 * (1 - P q.1)) *ᵥ b q.1))|} ≤
    ∫⁻ q, min 1 (ENNReal.ofReal
      (((n : ℝ)⁻¹ * (u (Matrix.of q.2 * P q.1, q.1) ⬝ᵥ u (Matrix.of q.2 * P q.1, q.1))) *
      ((n : ℝ)⁻¹ * (b q.1 ⬝ᵥ b q.1)) / ((n : ℝ) * ε ^ 2)))
      ∂(μ.prod (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p => gaussianReal 0 1)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs : 0 < Real.sqrt ((n : ℝ)⁻¹) := Real.sqrt_pos.2 (by positivity)
  have hc : 0 < (n : ℝ)⁻¹ * Real.sqrt ((n : ℝ)⁻¹) := by positivity
  have hε' : 0 < ε / ((n : ℝ)⁻¹ * Real.sqrt ((n : ℝ)⁻¹)) := by positivity
  have h := conditional_linearForm_chebyshev μ n p P hP hPm b hbm u hum hε'
  have hset : ∀ q : Ω × (Fin n → Fin p → ℝ),
      ε ≤ |((n : ℝ)⁻¹ * Real.sqrt ((n : ℝ)⁻¹)) * (u (Matrix.of q.2 * P q.1, q.1) ⬝ᵥ
          ((Matrix.of q.2 * (1 - P q.1)) *ᵥ b q.1))| ↔
      ε / ((n : ℝ)⁻¹ * Real.sqrt ((n : ℝ)⁻¹)) ≤ |u (Matrix.of q.2 * P q.1, q.1) ⬝ᵥ
          ((Matrix.of q.2 * (1 - P q.1)) *ᵥ b q.1)| := by
    intro q
    rw [abs_mul, abs_of_pos hc, div_le_iff₀ hc, mul_comm]
  simp_rw [hset]
  refine h.trans (le_of_eq (lintegral_congr fun q => ?_))
  congr 2
  have hsq : Real.sqrt ((n : ℝ)⁻¹) ^ 2 = (n : ℝ)⁻¹ := Real.sq_sqrt (by positivity)
  rw [div_pow, mul_pow, hsq]
  field_simp

end conditional

end NTK

end

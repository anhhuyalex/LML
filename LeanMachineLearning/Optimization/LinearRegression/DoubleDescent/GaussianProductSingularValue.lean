/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.PiMulVec
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.MatrixOps
import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.RandomMatrixFoundations
import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.GramInverse
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.RidgeResolvent
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.GramProjectorRow
public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.GaussianProduct
public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.DeepFeatures
public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.GramSmallestSingularValue

/-!
# Lower bounds for products of Gaussian matrices

For a frame `V` of full column rank `r` and the product `M` of `L` independent Gaussian layers, all
of width at least `r`, we bound the probability that `|M V x|² ≥ c |V x|²` fails for some `x`, and
the same for `Mᵀ`. Together with the upper bound on `‖M‖` this locates the `r` nonzero singular
values of a product whose narrowest width is `r`.

The proof peels one layer at a time: conditionally on the other layers, a layer acts on the
`r`-dimensional range it receives as a tall Gaussian matrix.

## Main results

* `measure_not_forall_le_mulVec_gaussian`,
  `measure_not_forall_le_transpose_mulVec_gaussian`: one layer, for a fixed frame.
* `measure_not_forall_le_matrixProduct_mulVec`: the product, acting from the input side.
* `measure_not_forall_le_matrixProduct_transpose_mulVec`: the transpose of the product.
* `exists_tendsto_measure_not_forall_le_matrixProduct_mulVec`,
  `exists_tendsto_measure_not_forall_le_matrixProduct_transpose_mulVec`: along a sequence whose
  layers are wider than the rank by a fixed factor, the constant stays positive and the failure
  probability tends to zero.

## References

* K. R. Davidson and S. J. Szarek, *Local operator theory, random matrices and Banach spaces*,
  2001, Theorem II.13, for one tall Gaussian matrix. The statements for products are elementary
  consequences and are not taken from a source.
-/

public section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace LinearRegression.DoubleDescent

local notation "γ[" a ", " b "]" => Measure.pi fun _ : Fin a => Measure.pi fun _ : Fin b =>
  gaussianReal 0 1

local notation "Γ[" n ", " L "]" => Measure.pi fun ℓ : Fin L =>
  Measure.pi fun _ : Fin (n (Fin.val ℓ + 1)) => Measure.pi fun _ : Fin (n (Fin.val ℓ)) =>
    gaussianReal 0 1

/-- The failure probability `2 · 25^r · exp (-m (β - 1 - log β) / 2)`, `m = w - r + 1`, of one
layer of width `w` on an `r`-dimensional range. -/
local notation "ε[" β ", " w ", " r "]" => (2 * 25 ^ r *
  Real.exp (-(((w - r + 1 : ℕ) : ℝ) * (β - 1 - Real.log β) / 2)))

/-- A matrix which expands every vector of the range of a full rank frame keeps the rank. -/
private lemma isUnit_det_gram_of_le {a b r : ℕ} {V : Matrix (Fin a) (Fin r) ℝ}
    (hV : IsUnit (Vᵀ * V).det) {M : Matrix (Fin b) (Fin a) ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ x, c * ((V *ᵥ x) ⬝ᵥ (V *ᵥ x)) ≤ (M *ᵥ (V *ᵥ x)) ⬝ᵥ (M *ᵥ (V *ᵥ x))) :
    IsUnit ((M * V)ᵀ * (M * V)).det := by
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  obtain ⟨x, hx0, hx⟩ := exists_mulVec_eq_zero_iff.2 h0
  have h1 : (M *ᵥ (V *ᵥ x)) ⬝ᵥ (M *ᵥ (V *ᵥ x)) = 0 := by
    have h2 := congrArg (x ⬝ᵥ ·) hx
    simp only [dotProduct_zero] at h2
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at h2
    simpa only [mulVec_mulVec] using h2
  have h3 : (V *ᵥ x) ⬝ᵥ (V *ᵥ x) = 0 := by
    refine le_antisymm (nonpos_of_mul_nonpos_right ((h x).trans_eq h1) hc) ?_
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h4 : V *ᵥ x = 0 := dotProduct_self_eq_zero.1 h3
  refine hx0 (eq_zero_of_mulVec_eq_zero (isUnit_iff_ne_zero.1 hV) ?_)
  rw [← mulVec_mulVec, h4, mulVec_zero]

/-- If `‖(Hᵀ H)⁻¹‖ ≤ c`, then `|y|² ≤ c |H y|²`. -/
private lemma dotProduct_le_of_norm_inv_gram_le {p r : ℕ} (H : Matrix (Fin p) (Fin r) ℝ)
    (hdet : IsUnit (Hᵀ * H).det) {c : ℝ} (hc : 0 < c) (hH : ‖(Hᵀ * H)⁻¹‖ ≤ c)
    (y : Fin r → ℝ) : y ⬝ᵥ y ≤ c * ((H *ᵥ y) ⬝ᵥ (H *ᵥ y)) := by
  have hpd : (Hᵀ * H).PosDef := by
    have h := posSemidef_conjTranspose_mul_self H
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact h.posDef_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hdet)
  have hquad (u : Fin r → ℝ) : u ⬝ᵥ ((Hᵀ * H)⁻¹ *ᵥ u) ≤ c * (u ⬝ᵥ u) := by
    refine (le_abs_self _).trans ((Matrix.abs_dotProduct_mulVec_le _ u u).trans ?_)
    have hu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
    rw [Real.mul_self_sqrt hu]
    exact mul_le_mul_of_nonneg_right hH hu
  have h := hpd.dotProduct_self_le_of_inv_le hc hquad y
  rwa [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at h

/-- **One Gaussian layer expands a fixed range.** For a `p × q` standard Gaussian `W` and a
`q × r` frame `V` of full column rank, `r ≤ p`, `m = p - r + 1` and `0 < β ≤ 1`: the bound
`|W V x|² ≥ (β m / 8) |V x|²` fails for some `x` with probability at most
`2 · 25^r · exp (-m (β - 1 - log β) / 2)`. -/
theorem measure_not_forall_le_mulVec_gaussian {p q r : ℕ} (hr : r ≤ p)
    (V : Matrix (Fin q) (Fin r) ℝ) (hV : IsUnit (Vᵀ * V).det) {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) :
    γ[p, q] {W | ¬ ∀ x, β * ((p - r + 1 : ℕ) : ℝ) / 8 * ((V *ᵥ x) ⬝ᵥ (V *ᵥ x)) ≤
        (Matrix.of W *ᵥ (V *ᵥ x)) ⬝ᵥ (Matrix.of W *ᵥ (V *ᵥ x))} ≤
      ENNReal.ofReal ε[β, p, r] := by
  rcases r with _ | s
  · have h0 (x : Fin 0 → ℝ) : V *ᵥ x = 0 := by
      rw [Subsingleton.elim x 0, mulVec_zero]
    simp [h0]
  have hm : p - (s + 1) + 1 = p - s := by omega
  rw [hm]
  have hm0 : (0 : ℝ) < ((p - s : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  obtain ⟨Q, R, hQ, -, -, hQR⟩ := exists_orthonormal_factor V hV
  set c : ℝ := 8 / (β * ((p - s : ℕ) : ℝ)) with hc
  have hc0 : 0 < c := by positivity
  set E : Set (Fin p → Fin (s + 1) → ℝ) :=
    {H | c < ‖((Matrix.of H)ᵀ * Matrix.of H)⁻¹‖} ∪
      {H | ¬ IsUnit ((Matrix.of H)ᵀ * Matrix.of H).det} with hE
  set f : (Fin p → Fin q → ℝ) → Fin p → Fin (s + 1) → ℝ :=
    fun W i k => (Matrix.of W * Q) i k with hf
  have hsub : {W : Fin p → Fin q → ℝ | ¬ ∀ x, β * ((p - s : ℕ) : ℝ) / 8 *
      ((V *ᵥ x) ⬝ᵥ (V *ᵥ x)) ≤
        (Matrix.of W *ᵥ (V *ᵥ x)) ⬝ᵥ (Matrix.of W *ᵥ (V *ᵥ x))} ⊆ f ⁻¹' E := by
    intro W hW
    by_contra hnot
    simp only [hE, Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt,
      not_not] at hnot
    refine hW fun x => ?_
    have he : Matrix.of (f W) = Matrix.of W * Q := rfl
    have h := dotProduct_le_of_norm_inv_gram_le _ hnot.2 hc0 hnot.1 (R *ᵥ x)
    have hQx : (V *ᵥ x) ⬝ᵥ (V *ᵥ x) = (R *ᵥ x) ⬝ᵥ (R *ᵥ x) := by
      rw [hQR, ← mulVec_mulVec, dotProduct_mulVec, vecMul_mulVec]
      rw [hQ, vecMul_one]
    have hWx : Matrix.of W *ᵥ (V *ᵥ x) = Matrix.of (f W) *ᵥ (R *ᵥ x) := by
      rw [he, hQR]
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    rw [hQx, hWx]
    have hcc : β * ((p - s : ℕ) : ℝ) / 8 = c⁻¹ := by rw [hc, inv_div]
    rw [hcc]
    exact (inv_mul_le_iff₀ hc0).2 h
  have hmap : γ[p, q].map f = γ[p, s + 1] := map_gaussianMatrix_mul_orthonormal Q hQ
  have hfm : Measurable f := Matrix.measurable_array_mul_const Q
  refine (measure_mono hsub).trans ((Measure.le_map_apply hfm.aemeasurable E).trans ?_)
  rw [hmap]
  refine (measure_union_le _ _).trans ?_
  have hdet : γ[p, s + 1] {H | ¬ IsUnit ((Matrix.of H)ᵀ * Matrix.of H).det} = 0 :=
    ae_iff.1 (ae_isUnit_det_gram_gaussianMatrix (s + 1) p hr)
  rw [hdet, add_zero, ← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal (measure_le_norm_inv_gram_le hr hβ0 hβ1)

/-- **One Gaussian layer, transposed, expands a fixed range.** -/
theorem measure_not_forall_le_transpose_mulVec_gaussian {p q r : ℕ} (hr : r ≤ p)
    (V : Matrix (Fin q) (Fin r) ℝ) (hV : IsUnit (Vᵀ * V).det) {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) :
    γ[q, p] {W | ¬ ∀ x, β * ((p - r + 1 : ℕ) : ℝ) / 8 * ((V *ᵥ x) ⬝ᵥ (V *ᵥ x)) ≤
        ((Matrix.of W)ᵀ *ᵥ (V *ᵥ x)) ⬝ᵥ ((Matrix.of W)ᵀ *ᵥ (V *ᵥ x))} ≤
      ENNReal.ofReal ε[β, p, r] := by
  have ht : MeasurePreserving (fun W : Fin q → Fin p → ℝ => fun i j => W j i) γ[q, p] γ[p, q] :=
    ⟨by fun_prop, map_gaussianMatrix_transpose _ _⟩
  refine le_trans ?_ (((Measure.le_map_apply ht.aemeasurable _).trans_eq
    (by rw [ht.map_eq])).trans (measure_not_forall_le_mulVec_gaussian hr V hV hβ0 hβ1))
  exact measure_mono fun W hW => hW

/-- The event that `M` expands the range of `U` by `c` is measurable. -/
private lemma measurableSet_forall_le_mulVec {a b r : ℕ} (c : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {M : Ω → Matrix (Fin b) (Fin a) ℝ} (hM : Measurable M) {U : Ω → Matrix (Fin a) (Fin r) ℝ}
    (hU : Measurable U) :
    MeasurableSet {ω | ∀ x, c * ((U ω *ᵥ x) ⬝ᵥ (U ω *ᵥ x)) ≤
      (M ω *ᵥ (U ω *ᵥ x)) ⬝ᵥ (M ω *ᵥ (U ω *ᵥ x))} := by
  have h : IsClosed {q : (Fin b → Fin a → ℝ) × (Fin a → Fin r → ℝ) |
      ∀ x, c * ((Matrix.of q.2 *ᵥ x) ⬝ᵥ (Matrix.of q.2 *ᵥ x)) ≤
        (Matrix.of q.1 *ᵥ (Matrix.of q.2 *ᵥ x)) ⬝ᵥ
          (Matrix.of q.1 *ᵥ (Matrix.of q.2 *ᵥ x))} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun x => isClosed_le ?_ ?_
    all_goals simp only [mulVec, dotProduct, Matrix.of_apply]; fun_prop
  have hM' : Measurable fun ω i j => M ω i j :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => hM.eval_matrix (i := i) (j := j)
  have hU' : Measurable fun ω i j => U ω i j :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => hU.eval_matrix (i := i) (j := j)
  have hm : Measurable fun ω => ((fun i j => M ω i j), fun i j => U ω i j) := hM'.prodMk hU'
  exact hm h.measurableSet

/-- Expansion bounds compose: if `B` expands the range of `V` by `c` and `A` expands the range of
`B V` by `d`, then `w^(-1/2) A B` expands the range of `V` by `d c / w`. -/
private lemma forall_le_mulVec_smul_mul {a b e r : ℕ} (A : Matrix (Fin e) (Fin b) ℝ)
    (B : Matrix (Fin b) (Fin a) ℝ) (V : Matrix (Fin a) (Fin r) ℝ) {w c d : ℝ} (hw : 0 ≤ w)
    (hd : 0 ≤ d)
    (h1 : ∀ x, c * ((V *ᵥ x) ⬝ᵥ (V *ᵥ x)) ≤ (B *ᵥ (V *ᵥ x)) ⬝ᵥ (B *ᵥ (V *ᵥ x)))
    (h2 : ∀ x, d * (((B * V) *ᵥ x) ⬝ᵥ ((B * V) *ᵥ x)) ≤
      (A *ᵥ ((B * V) *ᵥ x)) ⬝ᵥ (A *ᵥ ((B * V) *ᵥ x))) (x : Fin r → ℝ) :
    w⁻¹ * (d * c) * ((V *ᵥ x) ⬝ᵥ (V *ᵥ x)) ≤
      (((√w)⁻¹ • (A * B)) *ᵥ (V *ᵥ x)) ⬝ᵥ (((√w)⁻¹ • (A * B)) *ᵥ (V *ᵥ x)) := by
  have h := h2 x
  simp only [← mulVec_mulVec] at h
  have hs (y : Fin e → ℝ) : ((√w)⁻¹ • y) ⬝ᵥ ((√w)⁻¹ • y) = w⁻¹ * (y ⬝ᵥ y) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hw]
  rw [smul_mulVec, hs, ← mulVec_mulVec]
  rw [mul_assoc, mul_assoc d]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (h1 x) hd).trans h)
    (inv_nonneg.2 hw)

/-- **One Gaussian layer against an independent random frame** `U`, on an event `G` on which the
frame has full column rank. -/
private lemma measure_prod_not_forall_le_mulVec_le {p q r : ℕ} (hr : r ≤ p) {Ω : Type*}
    [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    {U : Ω → Matrix (Fin q) (Fin r) ℝ} (hU : Measurable U) {G : Set Ω} (hG : MeasurableSet G)
    (hfull : ∀ ω ∈ G, IsUnit ((U ω)ᵀ * U ω).det) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    (γ[p, q].prod ν) {z | z.2 ∈ G ∧ ¬ ∀ x,
        β * ((p - r + 1 : ℕ) : ℝ) / 8 * ((U z.2 *ᵥ x) ⬝ᵥ (U z.2 *ᵥ x)) ≤
          (Matrix.of z.1 *ᵥ (U z.2 *ᵥ x)) ⬝ᵥ (Matrix.of z.1 *ᵥ (U z.2 *ᵥ x))} ≤
      ENNReal.ofReal ε[β, p, r] := by
  have hm : MeasurableSet {z : (Fin p → Fin q → ℝ) × Ω | z.2 ∈ G ∧ ¬ ∀ x,
      β * ((p - r + 1 : ℕ) : ℝ) / 8 * ((U z.2 *ᵥ x) ⬝ᵥ (U z.2 *ᵥ x)) ≤
        (Matrix.of z.1 *ᵥ (U z.2 *ᵥ x)) ⬝ᵥ (Matrix.of z.1 *ᵥ (U z.2 *ᵥ x))} :=
    (measurable_snd hG).inter (measurableSet_forall_le_mulVec _ measurable_fst.matrix_of
      (hU.comp measurable_snd)).compl
  rw [Measure.prod_apply_symm hm]
  refine (lintegral_mono fun ω => ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  by_cases hω : ω ∈ G
  · refine le_trans ?_
      (measure_not_forall_le_mulVec_gaussian hr (U ω) (hfull ω hω) hβ0 hβ1)
    exact measure_mono fun W hW => hW.2
  · refine le_of_eq_of_le (measure_mono_null (fun W hW => ?_) measure_empty) zero_le
    exact hω hW.1

/-- **A random matrix against an independent random frame** `U`: if for every frame of the good
event `G` the matrix `M` fails to expand its range with probability at most `e`, then the joint
failure on `G` has probability at most `e`. -/
private lemma measure_prod_frame_le {a b r : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ω') [SFinite ν]
    {U : Ω → Matrix (Fin a) (Fin r) ℝ} (hU : Measurable U) {M : Ω' → Matrix (Fin b) (Fin a) ℝ}
    (hM : Measurable M) {G : Set Ω} (hG : MeasurableSet G) (c : ℝ) {e : ℝ≥0∞}
    (h : ∀ ω ∈ G, ν {y | ¬ ∀ x, c * ((U ω *ᵥ x) ⬝ᵥ (U ω *ᵥ x)) ≤
      (M y *ᵥ (U ω *ᵥ x)) ⬝ᵥ (M y *ᵥ (U ω *ᵥ x))} ≤ e) :
    (μ.prod ν) {z | z.1 ∈ G ∧ ¬ ∀ x, c * ((U z.1 *ᵥ x) ⬝ᵥ (U z.1 *ᵥ x)) ≤
      (M z.2 *ᵥ (U z.1 *ᵥ x)) ⬝ᵥ (M z.2 *ᵥ (U z.1 *ᵥ x))} ≤ e := by
  have hm : MeasurableSet {z : Ω × Ω' | z.1 ∈ G ∧ ¬ ∀ x,
      c * ((U z.1 *ᵥ x) ⬝ᵥ (U z.1 *ᵥ x)) ≤
        (M z.2 *ᵥ (U z.1 *ᵥ x)) ⬝ᵥ (M z.2 *ᵥ (U z.1 *ᵥ x))} :=
    (measurable_fst hG).inter (measurableSet_forall_le_mulVec c (hM.comp measurable_snd)
      (hU.comp measurable_fst)).compl
  rw [Measure.prod_apply hm]
  refine (lintegral_mono fun ω => ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  by_cases hω : ω ∈ G
  · refine le_trans ?_ (h ω hω)
    exact measure_mono fun y hy => hy.2
  · refine le_of_eq_of_le (measure_mono_null (fun y hy => ?_) measure_empty) zero_le
    exact hω hy.1

/-- **A product of Gaussian layers expands a fixed range** (input side). If every layer has width
at least `r`, then `|M V x|² ≥ c |V x|²` with `c = ∏ β (n_{j+1} - r + 1) / (8 n_{j+1})`, except
with probability at most the sum of the failure probabilities of the layers. -/
theorem measure_not_forall_le_matrixProduct_mulVec (n : ℕ → ℕ) {r : ℕ} (hr0 : 0 < r)
    (V : Matrix (Fin (n 0)) (Fin r) ℝ) (hV : IsUnit (Vᵀ * V).det) {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) : ∀ L : ℕ, (∀ j < L, r ≤ n (j + 1)) →
    Γ[n, L] {Y | ¬ ∀ x, (∏ j ∈ Finset.range L,
          β * ((n (j + 1) - r + 1 : ℕ) : ℝ) / (8 * n (j + 1))) *
          ((V *ᵥ x) ⬝ᵥ (V *ᵥ x)) ≤
        (matrixProduct n L Y *ᵥ (V *ᵥ x)) ⬝ᵥ (matrixProduct n L Y *ᵥ (V *ᵥ x))} ≤
      ∑ j ∈ Finset.range L, ENNReal.ofReal ε[β, n (j + 1), r]
  | 0, _ => by simp [matrixProduct]
  | L + 1, hn => by
    have IH := measure_not_forall_le_matrixProduct_mulVec n hr0 V hV hβ0 hβ1 L
      fun j hj => hn j (hj.trans L.lt_succ_self)
    set c := ∏ j ∈ Finset.range L,
      β * ((n (j + 1) - r + 1 : ℕ) : ℝ) / (8 * n (j + 1)) with hc
    have hw : r ≤ n (L + 1) := hn L L.lt_succ_self
    have hw0 : (0 : ℝ) < n (L + 1) := Nat.cast_pos.2 (hr0.trans_le hw)
    have hc0 : 0 < c := by
      refine Finset.prod_pos fun j hj => ?_
      have h := hn j ((Finset.mem_range.1 hj).trans L.lt_succ_self)
      have h1 : (0 : ℝ) < n (j + 1) := Nat.cast_pos.2 (hr0.trans_le h)
      exact div_pos (mul_pos hβ0 (Nat.cast_pos.2 (Nat.succ_pos _))) (by positivity)
    set G : Set (∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) :=
      {Y | ∀ x, c * ((V *ᵥ x) ⬝ᵥ (V *ᵥ x)) ≤
        (matrixProduct n L Y *ᵥ (V *ᵥ x)) ⬝ᵥ (matrixProduct n L Y *ᵥ (V *ᵥ x))} with hG
    have hGm : MeasurableSet G :=
      measurableSet_forall_le_mulVec c (measurable_matrixProduct n L) measurable_const
    set d := β * ((n (L + 1) - r + 1 : ℕ) : ℝ) / 8 with hd
    have hP : Measurable fun Y => matrixProduct n L Y * V :=
      (measurable_matrixProduct n L).matrix_mul measurable_const
    have hBle := measure_prod_not_forall_le_mulVec_le (q := n L) hw Γ[n, L] hP hGm
      (fun Y hY => isUnit_det_gram_of_le hV hc0 hY) hβ0 hβ1
    set B : Set ((Fin (n (L + 1)) → Fin (n L) → ℝ) ×
        (∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ)) :=
      {z | z.2 ∈ G ∧ ¬ ∀ x, d * (((matrixProduct n L z.2 * V) *ᵥ x) ⬝ᵥ
        ((matrixProduct n L z.2 * V) *ᵥ x)) ≤
          (Matrix.of z.1 *ᵥ ((matrixProduct n L z.2 * V) *ᵥ x)) ⬝ᵥ
            (Matrix.of z.1 *ᵥ ((matrixProduct n L z.2 * V) *ᵥ x))} with hB
    have hsplit := measurePreserving_split_last n L
    rw [Finset.sum_range_succ, Finset.prod_range_succ, ← hc]
    refine (measure_mono (t := (fun X : (∀ ℓ : Fin (L + 1), Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) =>
      ((show Fin (n (L + 1)) → Fin (n L) → ℝ from X (Fin.last L)),
        fun ℓ : Fin L => X ℓ.castSucc)) ⁻¹' (Set.univ ×ˢ Gᶜ ∪ B)) fun Y hY => ?_).trans ?_
    · by_contra hnot
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_univ, true_and,
        Set.mem_compl_iff, not_or, not_not] at hnot
      obtain ⟨hgood, hlayer⟩ := hnot
      refine hY fun x => ?_
      have h := forall_le_mulVec_smul_mul
        (Matrix.of (show Fin (n (L + 1)) → Fin (n L) → ℝ from Y (Fin.last L)))
        (matrixProduct n L fun ℓ => Y ℓ.castSucc) V hw0.le (show 0 ≤ d by positivity) hgood
        (fun x => by
          by_contra h
          exact hlayer ⟨hgood, fun h' => h (h' x)⟩) x
      have h3 : c * (β * ((n (L + 1) - r + 1 : ℕ) : ℝ) / (8 * n (L + 1))) =
          (n (L + 1) : ℝ)⁻¹ * (d * c) := by
        rw [hd]
        field_simp
      rw [h3, matrixProduct]
      exact h
    refine (Measure.le_map_apply hsplit.aemeasurable _).trans ?_
    rw [hsplit.map_eq]
    refine (measure_union_le _ _).trans (add_le_add ?_ hBle)
    rw [Measure.prod_prod, measure_univ, one_mul]
    exact (measure_mono fun Y hY => hY).trans IH

/-- **The transpose of a product of Gaussian layers expands a fixed range** (output side). If every
layer has input width at least `r`, then `|Mᵀ V x|² ≥ c |V x|²` with
`c = ∏ β (n_j - r + 1) / (8 n_{j+1})`, except with probability at most the sum of the failure
probabilities of the layers. -/
theorem measure_not_forall_le_matrixProduct_transpose_mulVec (n : ℕ → ℕ) {r : ℕ} (hr0 : 0 < r)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) : ∀ L : ℕ, (∀ j < L, r ≤ n j) →
    (∀ j < L, 0 < n (j + 1)) →
    ∀ V : Matrix (Fin (n L)) (Fin r) ℝ, IsUnit (Vᵀ * V).det →
    Γ[n, L] {Y | ¬ ∀ x, (∏ j ∈ Finset.range L,
          β * ((n j - r + 1 : ℕ) : ℝ) / (8 * n (j + 1))) * ((V *ᵥ x) ⬝ᵥ (V *ᵥ x)) ≤
        ((matrixProduct n L Y)ᵀ *ᵥ (V *ᵥ x)) ⬝ᵥ ((matrixProduct n L Y)ᵀ *ᵥ (V *ᵥ x))} ≤
      ∑ j ∈ Finset.range L, ENNReal.ofReal ε[β, n j, r]
  | 0, _, _, V, _ => by simp [matrixProduct]
  | L + 1, hn, hpos, V, hV => by
    have IH := measure_not_forall_le_matrixProduct_transpose_mulVec n hr0 hβ0 hβ1 L
      (fun j hj => hn j (hj.trans L.lt_succ_self)) (fun j hj => hpos j (hj.trans L.lt_succ_self))
    set c := ∏ j ∈ Finset.range L, β * ((n j - r + 1 : ℕ) : ℝ) / (8 * n (j + 1)) with hc
    have hw : r ≤ n L := hn L L.lt_succ_self
    have hw0 : (0 : ℝ) < n (L + 1) := Nat.cast_pos.2 (hpos L L.lt_succ_self)
    have hc0 : 0 ≤ c := Finset.prod_nonneg fun j _ => by positivity
    set d := β * ((n L - r + 1 : ℕ) : ℝ) / 8 with hd
    have hd0 : 0 < d :=
      div_pos (mul_pos hβ0 (Nat.cast_pos.2 (Nat.succ_pos _))) (by norm_num)
    set G : Set (Fin (n (L + 1)) → Fin (n L) → ℝ) :=
      {W | ∀ x, d * ((V *ᵥ x) ⬝ᵥ (V *ᵥ x)) ≤
        ((Matrix.of W)ᵀ *ᵥ (V *ᵥ x)) ⬝ᵥ ((Matrix.of W)ᵀ *ᵥ (V *ᵥ x))} with hG
    have hGm : MeasurableSet G :=
      measurableSet_forall_le_mulVec d measurable_id.matrix_of.matrix_transpose measurable_const
    have hU : Measurable fun W : Fin (n (L + 1)) → Fin (n L) → ℝ => (Matrix.of W)ᵀ * V :=
      measurable_id.matrix_of.matrix_transpose.matrix_mul measurable_const
    have hBle := measure_prod_frame_le γ[n (L + 1), n L] Γ[n, L] hU
      (measurable_matrixProduct n L).matrix_transpose hGm c
      fun W hW => IH ((Matrix.of W)ᵀ * V) (isUnit_det_gram_of_le hV hd0 hW)
    set B : Set ((Fin (n (L + 1)) → Fin (n L) → ℝ) ×
        (∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ)) :=
      {p | p.1 ∈ G ∧ ¬ ∀ x, c * ((((Matrix.of p.1)ᵀ * V) *ᵥ x) ⬝ᵥ
        (((Matrix.of p.1)ᵀ * V) *ᵥ x)) ≤
          ((matrixProduct n L p.2)ᵀ *ᵥ (((Matrix.of p.1)ᵀ * V) *ᵥ x)) ⬝ᵥ
            ((matrixProduct n L p.2)ᵀ *ᵥ (((Matrix.of p.1)ᵀ * V) *ᵥ x))} with hB
    have hGle : γ[n (L + 1), n L] Gᶜ ≤ ENNReal.ofReal ε[β, n L, r] :=
      measure_not_forall_le_transpose_mulVec_gaussian hw V hV hβ0 hβ1
    have hsplit := measurePreserving_split_last n L
    rw [Finset.sum_range_succ, Finset.prod_range_succ, ← hc,
      add_comm (∑ j ∈ Finset.range L, _)]
    refine (measure_mono (t := (fun X : (∀ ℓ : Fin (L + 1), Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) =>
      ((show Fin (n (L + 1)) → Fin (n L) → ℝ from X (Fin.last L)),
        fun ℓ : Fin L => X ℓ.castSucc)) ⁻¹' (Gᶜ ×ˢ Set.univ ∪ B)) fun Y hY => ?_).trans ?_
    · by_contra hnot
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_univ, and_true,
        Set.mem_compl_iff, not_or, not_not] at hnot
      obtain ⟨hgood, hlower⟩ := hnot
      refine hY fun x => ?_
      have h := forall_le_mulVec_smul_mul
        (matrixProduct n L fun ℓ => Y ℓ.castSucc)ᵀ
        (Matrix.of (show Fin (n (L + 1)) → Fin (n L) → ℝ from Y (Fin.last L)))ᵀ V hw0.le hc0
        hgood (fun x => by
          by_contra h
          exact hlower ⟨hgood, fun h' => h (h' x)⟩) x
      have h3 : c * (β * ((n L - r + 1 : ℕ) : ℝ) / (8 * n (L + 1))) =
          (n (L + 1) : ℝ)⁻¹ * (c * d) := by
        rw [hd]
        field_simp
      rw [h3, matrixProduct, transpose_smul, transpose_mul]
      exact h
    refine (Measure.le_map_apply hsplit.aemeasurable _).trans ?_
    rw [hsplit.map_eq]
    refine (measure_union_le _ _).trans (add_le_add ?_ hBle)
    rw [Measure.prod_prod, measure_univ, mul_one]
    exact hGle

/-- For `r ≤ ρ w` with `ρ < 1` there is a `β ∈ (0, 1]` for which the failure probability of one
layer is at most `2 exp (-r)`, uniformly in `r` and `w`. -/
private lemma exists_layer_failure_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧ ∀ r w : ℕ, (r : ℝ) ≤ ρ * w →
      r ≤ w ∧ (1 - ρ) * w ≤ ((w - r + 1 : ℕ) : ℝ) ∧ ε[β, w, r] ≤ 2 * Real.exp (-(r : ℝ)) := by
  set δ := (1 - ρ) / ρ with hδ
  have hδ0 : 0 < δ := div_pos (sub_pos.2 hρ1) hρ0
  set A := 2 * (Real.log 25 + 1) / δ with hA
  have hA0 : 0 ≤ A := by
    have h25 : (0 : ℝ) ≤ Real.log 25 := Real.log_nonneg (by norm_num)
    positivity
  set β := Real.exp (-(A + 1)) with hβ
  refine ⟨β, Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith), fun r w hrw => ?_⟩
  have hw : r ≤ w := by
    exact_mod_cast hrw.trans (mul_le_of_le_one_left (Nat.cast_nonneg w) hρ1.le)
  have hm : (1 - ρ) * w ≤ ((w - r + 1 : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub hw]
    linarith
  refine ⟨hw, hm, ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  have hδr : δ * r ≤ ((w - r + 1 : ℕ) : ℝ) := by
    refine le_trans ?_ hm
    have h := mul_le_mul_of_nonneg_left hrw hδ0.le
    have e : δ * (ρ * w) = (1 - ρ) * w := by
      rw [hδ]
      field_simp
    exact h.trans_eq e
  have hf : A ≤ β - 1 - Real.log β := by
    have h := Real.exp_pos (-(A + 1))
    rw [hβ, Real.log_exp]
    linarith
  have h25 : (25 : ℝ) ^ r = Real.exp (r * Real.log 25) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  rw [h25, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : δ * r * A ≤ ((w - r + 1 : ℕ) : ℝ) * (β - 1 - Real.log β) :=
    mul_le_mul hδr hf hA0 (Nat.cast_nonneg _)
  have e : δ * r * A = 2 * (r * Real.log 25) + 2 * r := by
    rw [hA]
    field_simp
  linarith

/-- Finitely many layer failure probabilities, each at most `2 exp (-r)`, tend to zero. -/
private lemma tendsto_of_le_sum_exp_neg {P : ℕ → ℝ≥0∞} {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    (L : ℕ) (h : ∀ᶠ k in atTop, P k ≤ L * ENNReal.ofReal (2 * Real.exp (-(r k : ℝ)))) :
    Tendsto P atTop (𝓝 0) := by
  have h1 : Tendsto (fun k => 2 * Real.exp (-(r k : ℝ))) atTop (𝓝 (2 * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.comp hr)).const_mul 2
  rw [mul_zero] at h1
  have h2 := ENNReal.Tendsto.const_mul (a := (L : ℝ≥0∞)) (ENNReal.tendsto_ofReal h1)
    (Or.inr (ENNReal.natCast_ne_top L))
  rw [ENNReal.ofReal_zero, mul_zero] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (.of_forall fun _ => zero_le) h

/-- **Asymptotic form, input side.** If `r → ∞` and every layer has `r ≤ ρ n_{j+1}` with `ρ < 1`,
then `|M V x|² ≥ c |V x|²` for all `x` with probability tending to one, for some `c > 0`. -/
theorem exists_tendsto_measure_not_forall_le_matrixProduct_mulVec (n : ℕ → ℕ → ℕ) (L : ℕ)
    {r : ℕ → ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hr : Tendsto r atTop atTop)
    (V : ∀ k, Matrix (Fin (n k 0)) (Fin (r k)) ℝ) (hV : ∀ k, IsUnit ((V k)ᵀ * V k).det)
    (hn : ∀ᶠ k in atTop, ∀ j < L, (r k : ℝ) ≤ ρ * n k (j + 1)) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun k => Γ[n k, L] {Y | ¬ ∀ x,
      c * ((V k *ᵥ x) ⬝ᵥ (V k *ᵥ x)) ≤
        (matrixProduct (n k) L Y *ᵥ (V k *ᵥ x)) ⬝ᵥ
          (matrixProduct (n k) L Y *ᵥ (V k *ᵥ x))}) atTop (𝓝 0) := by
  obtain ⟨β, hβ0, hβ1, hlayer⟩ := exists_layer_failure_le hρ0 hρ1
  set c := (β * (1 - ρ) / 8) ^ L with hc
  have hc0 : 0 < c := pow_pos (div_pos (mul_pos hβ0 (sub_pos.2 hρ1)) (by norm_num)) L
  refine ⟨c, hc0, tendsto_of_le_sum_exp_neg hr L ?_⟩
  filter_upwards [hn, hr.eventually_gt_atTop 0] with k hk hr0
  have hw (j : ℕ) (hj : j < L) := hlayer (r k) (n k (j + 1)) (hk j hj)
  have hcle : c ≤ ∏ j ∈ Finset.range L,
      β * ((n k (j + 1) - r k + 1 : ℕ) : ℝ) / (8 * n k (j + 1)) := by
    rw [hc, ← Finset.card_range L, ← Finset.prod_const, Finset.card_range]
    refine Finset.prod_le_prod₀ (fun _ _ => ?_) fun j hj => ?_
    · exact (div_pos (mul_pos hβ0 (sub_pos.2 hρ1)) (by norm_num)).le
    have h := hw j (Finset.mem_range.1 hj)
    have hn0 : (0 : ℝ) < n k (j + 1) := Nat.cast_pos.2 (hr0.trans_le h.1)
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have h2 := mul_le_mul_of_nonneg_left h.2.1 hβ0.le
    nlinarith [h2]
  refine le_trans (measure_mono fun Y hY => ?_) ((measure_not_forall_le_matrixProduct_mulVec
    (n k) hr0 (V k) (hV k) hβ0 hβ1 L fun j hj => (hw j hj).1).trans ?_)
  · refine fun h => hY fun x => ?_
    refine le_trans (mul_le_mul_of_nonneg_right hcle ?_) (h x)
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  · rw [← nsmul_eq_mul]
    refine (Finset.sum_le_card_nsmul _ _ _ fun j hj => ?_).trans_eq (by rw [Finset.card_range])
    exact ENNReal.ofReal_le_ofReal (hw j (Finset.mem_range.1 hj)).2.2

/-- **Asymptotic form, output side.** As above for `Mᵀ`, when every layer has `r ≤ ρ n_j` and the
widths grow by at most a factor `A`. -/
theorem exists_tendsto_measure_not_forall_le_matrixProduct_transpose_mulVec (n : ℕ → ℕ → ℕ)
    (L : ℕ) {r : ℕ → ℕ} {ρ A : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hA : 0 < A)
    (hr : Tendsto r atTop atTop)
    (V : ∀ k, Matrix (Fin (n k L)) (Fin (r k)) ℝ) (hV : ∀ k, IsUnit ((V k)ᵀ * V k).det)
    (hn : ∀ᶠ k in atTop, ∀ j < L, (r k : ℝ) ≤ ρ * n k j)
    (hgrow : ∀ᶠ k in atTop, ∀ j < L, 0 < n k (j + 1) ∧ (n k (j + 1) : ℝ) ≤ A * n k j) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun k => Γ[n k, L] {Y | ¬ ∀ x,
      c * ((V k *ᵥ x) ⬝ᵥ (V k *ᵥ x)) ≤
        ((matrixProduct (n k) L Y)ᵀ *ᵥ (V k *ᵥ x)) ⬝ᵥ
          ((matrixProduct (n k) L Y)ᵀ *ᵥ (V k *ᵥ x))}) atTop (𝓝 0) := by
  obtain ⟨β, hβ0, hβ1, hlayer⟩ := exists_layer_failure_le hρ0 hρ1
  set b := β * (1 - ρ) / (8 * A) with hb
  have hb0 : 0 < b := div_pos (mul_pos hβ0 (sub_pos.2 hρ1)) (by positivity)
  refine ⟨b ^ L, pow_pos hb0 L, tendsto_of_le_sum_exp_neg hr L ?_⟩
  filter_upwards [hn, hgrow, hr.eventually_gt_atTop 0] with k hk hg hr0
  have hw (j : ℕ) (hj : j < L) := hlayer (r k) (n k j) (hk j hj)
  have hcle : b ^ L ≤ ∏ j ∈ Finset.range L,
      β * ((n k j - r k + 1 : ℕ) : ℝ) / (8 * n k (j + 1)) := by
    rw [← Finset.card_range L, ← Finset.prod_const, Finset.card_range]
    refine Finset.prod_le_prod₀ (fun _ _ => hb0.le) fun j hj => ?_
    have h := hw j (Finset.mem_range.1 hj)
    have hg' := hg j (Finset.mem_range.1 hj)
    have hn1 : (0 : ℝ) < n k (j + 1) := Nat.cast_pos.2 hg'.1
    rw [hb, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hg'.2 (sub_pos.2 hρ1).le
    have h2 := mul_le_mul_of_nonneg_left h.2.1 hA.le
    have h3 := mul_le_mul_of_nonneg_left (h1.trans_eq (by ring) |>.trans h2)
      (show 0 ≤ 8 * β by positivity)
    nlinarith [h3]
  refine le_trans (measure_mono fun Y hY => ?_)
    ((measure_not_forall_le_matrixProduct_transpose_mulVec (n k) hr0 hβ0 hβ1 L
      (fun j hj => (hw j hj).1) (fun j hj => (hg j hj).1) (V k) (hV k)).trans ?_)
  · refine fun h => hY fun x => ?_
    refine le_trans (mul_le_mul_of_nonneg_right hcle ?_) (h x)
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  · rw [← nsmul_eq_mul]
    refine (Finset.sum_le_card_nsmul _ _ _ fun j hj => ?_).trans_eq (by rw [Finset.card_range])
    exact ENNReal.ofReal_le_ofReal (hw j (Finset.mem_range.1 hj)).2.2

end LinearRegression.DoubleDescent

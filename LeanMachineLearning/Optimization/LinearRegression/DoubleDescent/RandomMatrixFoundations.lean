/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.PiMulVec
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.StdGaussianRadial
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.StdGaussianChiSqTails
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiTranspose
import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.GramInverse
import LeanMachineLearning.Optimization.NTK.Foundations.MatrixMeasurability
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.Optimization.NTK.Initialization.GaussianQuadraticVariance
import LeanMachineLearning.Optimization.NTK.Initialization.ResidualConcentration
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.GramProjector
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.MatrixOps

/-!
# Gaussian random matrices: invariance, full rank and the inverse Gram diagonal

The probabilistic half of the random-matrix input to double descent (Milestone 7c of the plan;
[Bach, 2024]; [Hastie et al., 2022]; [Belkin et al., 2019]). Let `W` be a `p × q` matrix with
i.i.d. standard normal entries, written `Measure.pi fun _ : Fin p => Measure.pi fun _ : Fin q =>
gaussianReal 0 1` as in `NTK/Initialization`. We prove:

* `map_gaussianMatrix_mul_orthonormal`: **orthogonal invariance**: if `Qᵀ Q = 1` then `W Q` has
  again i.i.d. standard normal entries (from `ProbabilityTheory.map_mulVec_multivariateGaussian`);
* `map_gaussianMatrix_transpose`, `map_gaussianMatrix_orthogonal_mul`: `Wᵀ` is Gaussian and so
  is `U W` for `Uᵀ U = 1` (left invariance, the transpose of the above);
* `measure_preimage_mul_orthonormal_le`, `measure_preimage_transpose_le`,
  `measure_prod_preimage_transpose_le`: the same invariances as one-sided bounds on events,
  `ℙ (W Q ∈ E) ≤ ℙ (G ∈ E)` and `ℙ (Wᵀ ∈ E) ≤ ℙ (G ∈ E)` (also for a pair `(a, Wᵀ)` with an
  independent `a`), with no measurability assumption on `E`;
* `map_dotProduct_projector_mulVec`: for a Gaussian vector `g` and an orthogonal projection `P`
  of trace `r`, `‖P g‖²` is `χ²_r` (`Matrix.exists_orthonormal_rows_of_isStarProjection`);
* `measurePreserving_columnSplit`, `map_prod_eq_of_ae`: column `j` of `W` is independent of the
  remaining columns, and the law under a product measure follows from the conditional law;
* `ae_isUnit_det_gram_gaussianMatrix`: **almost-sure full column rank** for `q ≤ p`;
* `map_inv_gram_diag_gaussianMatrix`: **the diagonal entries of the inverse Gram matrix are exact
  inverse chi-squared variables**, `((Wᵀ W)⁻¹)ⱼⱼ ~ 1 / χ²_(p-q+1)`, from the dual-vector formula of
  `GramInverse.lean` and the radial moments of `StdGaussianRadial.lean`. No Wishart density,
  Bartlett decomposition or Haar measure is used.

Together with `StdGaussianChiSqTails.lean` these are the inputs for the concentration of
`Tr ((Wᵀ W)⁻¹)` (Milestone 7d).
-/

@[expose]
public section

namespace LinearRegression.DoubleDescent

open MeasureTheory ProbabilityTheory Matrix NTK

universe u

/-- **Orthogonal invariance of a Gaussian matrix.** If `X` has i.i.d. standard normal entries and
`Q` has orthonormal columns (`Qᵀ Q = 1`), then `X Q` again has i.i.d. standard normal entries. -/
theorem map_gaussianMatrix_mul_orthonormal {ρ ι κ : Type*} [Fintype ρ] [Fintype ι]
    [Fintype κ] [DecidableEq κ] (Q : Matrix ι κ ℝ) (hQ : Qᵀ * Q = 1) :
    (Measure.pi fun _ : ρ => Measure.pi fun _ : ι => gaussianReal 0 1).map
        (fun W : ρ → ι → ℝ => fun i k => (Matrix.of W * Q) i k) =
      Measure.pi fun _ : ρ => Measure.pi fun _ : κ => gaussianReal 0 1 := by
  have hrow := map_pi_gaussianReal_mulVec Qᵀ (by simpa using hQ)
  have h := Measure.pi_map_pi (μ := fun _ : ρ => Measure.pi fun _ : ι => gaussianReal 0 1)
    (f := fun _ x => Qᵀ *ᵥ x) (fun _ => by fun_prop)
  simp only [hrow] at h
  rw [← h]
  congr 1
  funext W i k
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- **Transposing a Gaussian matrix.** If `W` has i.i.d. standard normal entries, so does `Wᵀ`;
this holds for any finite index types and is the Gaussian case of
`MeasureTheory.measurePreserving_pi_pi_swap`. -/
theorem map_gaussianMatrix_transpose (ι κ : Type*) [Fintype ι] [Fintype κ] :
    (Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 1).map
        (fun W : ι → κ → ℝ => fun k i => W i k) =
      Measure.pi fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1 :=
  (measurePreserving_pi_pi_swap fun (_ : ι) (_ : κ) => gaussianReal 0 1).map_eq

/-- **Left orthogonal invariance of a Gaussian matrix.** If `W` has i.i.d. standard normal entries
and `Uᵀ U = 1`, then `U W` again has i.i.d. standard normal entries. This is
`map_gaussianMatrix_mul_orthonormal` for `Wᵀ Uᵀ`, conjugated by `map_gaussianMatrix_transpose`. -/
theorem map_gaussianMatrix_orthogonal_mul {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : Uᵀ * U = 1) :
    (Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 1).map
        (fun W : ι → κ → ℝ => fun i k => (U * Matrix.of W) i k) =
      Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 1 := by
  have hU' : (Uᵀ)ᵀ * Uᵀ = 1 := by rw [transpose_transpose]; exact mul_eq_one_comm.mp hU
  have hR := map_gaussianMatrix_mul_orthonormal (ρ := κ) (ι := ι) Uᵀ hU'
  have hT1 := map_gaussianMatrix_transpose ι κ
  have hT2 := map_gaussianMatrix_transpose κ ι
  have mT₁ : Measurable (fun W : ι → κ → ℝ => fun k i => W i k) := by fun_prop
  have mT₂ : Measurable (fun W : κ → ι → ℝ => fun k i => W i k) := by fun_prop
  have mR : Measurable (fun W : κ → ι → ℝ => fun i k => (Matrix.of W * Uᵀ) i k) :=
    Measurable.of_eval fun i => Measurable.of_eval fun k => by
      simp only [Matrix.mul_apply, Matrix.of_apply]
      exact Finset.measurable_sum _ fun l _ => by fun_prop
  have key : (fun W : ι → κ → ℝ => fun i k => (U * Matrix.of W) i k) =
      (fun W : κ → ι → ℝ => fun k i => W i k) ∘
        (fun W : κ → ι → ℝ => fun i k => (Matrix.of W * Uᵀ) i k) ∘
        (fun W : ι → κ → ℝ => fun k i => W i k) := by
    funext W i k
    simp [Matrix.mul_apply, mul_comm]
  rw [key, ← Measure.map_map mT₂ (mR.comp mT₁), ← Measure.map_map mR mT₁, hT1, hR, hT2]

/-- **Pulling back an event along right multiplication by an orthonormal frame.** If `W` is a
`ρ × ι` Gaussian matrix and `Qᵀ Q = 1`, then the event `{W | W Q ∈ E}` has at most the probability
of `E` under the `ρ × κ` Gaussian law (`map_gaussianMatrix_mul_orthonormal`). No measurability of
`E` is needed. -/
theorem measure_preimage_mul_orthonormal_le {ρ ι κ : Type*} [Fintype ρ] [Fintype ι] [Fintype κ]
    [DecidableEq κ] (Q : Matrix ι κ ℝ) (hQ : Qᵀ * Q = 1) (E : Set (ρ → κ → ℝ)) :
    (Measure.pi fun _ : ρ => Measure.pi fun _ : ι => gaussianReal 0 1)
        {W | (fun i k => (Matrix.of W * Q) i k) ∈ E} ≤
      (Measure.pi fun _ : ρ => Measure.pi fun _ : κ => gaussianReal 0 1) E := by
  have hfm := Matrix.measurable_array_mul_const (m := ρ) Q
  rw [← map_gaussianMatrix_mul_orthonormal (ρ := ρ) Q hQ]
  exact Measure.le_map_apply hfm.aemeasurable E

/-- **Pulling back an event along transposition.** If `W` is a `ι × κ` matrix with i.i.d. entries
of law `ν` (for instance Gaussian), the event `{W | Wᵀ ∈ E}` has at most the probability of `E`
under the `κ × ι` law (`MeasureTheory.measurePreserving_pi_pi_swap`). Any σ-finite `ν` and finite
index types work. -/
theorem measure_preimage_transpose_le {ι κ : Type*} [Fintype ι] [Fintype κ] (ν : Measure ℝ)
    [SigmaFinite ν] (E : Set (κ → ι → ℝ)) :
    (Measure.pi fun _ : ι => Measure.pi fun _ : κ => ν)
        {W | (fun k i => W i k) ∈ E} ≤
      (Measure.pi fun _ : κ => Measure.pi fun _ : ι => ν) E := by
  rw [← (measurePreserving_pi_pi_swap fun (_ : ι) (_ : κ) => ν).map_eq]
  have hfm : Measurable fun W : ι → κ → ℝ => fun k i => W i k := by fun_prop
  exact Measure.le_map_apply hfm.aemeasurable E

/-- **Pulling back an event of a pair `(a, W)` along transposition of the second component.** For
any measure `μ`, a `ι × κ` matrix `W` with i.i.d. entries of a σ-finite law `ν` independent of it
(for instance Gaussian), and any event `E` of pairs `(a, Wᵀ)`,
`(μ ⊗ ν^{ι×κ}) {(a, W) | (a, Wᵀ) ∈ E} ≤ (μ ⊗ ν^{κ×ι}) E`. -/
theorem measure_prod_preimage_transpose_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (ν : Measure ℝ) [SigmaFinite ν]
    (E : Set (α × (κ → ι → ℝ))) :
    (μ.prod (Measure.pi fun _ : ι => Measure.pi fun _ : κ => ν))
        {x | (x.1, fun k i => x.2 i k) ∈ E} ≤
      (μ.prod (Measure.pi fun _ : κ => Measure.pi fun _ : ι => ν)) E := by
  have hft : Measurable (fun W : ι → κ → ℝ => fun k i => W i k) := by fun_prop
  have hmap := Measure.map_prod_map μ (Measure.pi fun _ : ι =>
    Measure.pi fun _ : κ => ν) measurable_id hft
  rw [Measure.map_id, (measurePreserving_pi_pi_swap fun (_ : ι) (_ : κ) => ν).map_eq] at hmap
  refine le_trans (Measure.le_map_apply (measurable_id.prodMap hft).aemeasurable E)
    (le_of_eq ?_)
  rw [← hmap]

/-- **Projected Gaussian norm is chi-squared.** If `g` has i.i.d. standard normal coordinates and
`P` is an orthogonal projection matrix of trace `r`, then `‖P g‖²` has the law of `‖x‖²` for `x` a
standard Gaussian vector in `ℝ^r`, i.e. `χ²_r`. -/
theorem map_dotProduct_projector_mulVec {ι : Type u} [Fintype ι]
    (P : Matrix ι ι ℝ) (hP : IsStarProjection P) (r : ℕ) (hr : (r : ℝ) = P.trace) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun g => (P *ᵥ g) ⬝ᵥ (P *ᵥ g)) =
      (stdGaussian (EuclideanSpace ℝ (Fin r))).map (fun x => ‖x‖ ^ 2) := by
  obtain ⟨κ, _, _, O, hOO, hOtO, hcard⟩ := exists_orthonormal_rows_of_isStarProjection P hP
  have hκ : Fintype.card κ = r := by
    have : (Fintype.card κ : ℝ) = r := hcard.trans hr.symm
    exact_mod_cast this
  have hdot : ∀ (v : κ → ℝ) (x : ι → ℝ), (Oᵀ *ᵥ v) ⬝ᵥ x = v ⬝ᵥ (O *ᵥ x) := fun v x => by
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have h1 : ∀ g : ι → ℝ, (P *ᵥ g) ⬝ᵥ (P *ᵥ g) = (O *ᵥ g) ⬝ᵥ (O *ᵥ g) := fun g => by
    have hPg : P *ᵥ g = Oᵀ *ᵥ (O *ᵥ g) := by rw [← hOtO, Matrix.mulVec_mulVec]
    rw [hPg, hdot, Matrix.mulVec_mulVec, hOO, Matrix.one_mulVec]
  have e1 : (fun g : ι → ℝ => (P *ᵥ g) ⬝ᵥ (P *ᵥ g)) =
      (fun y : κ → ℝ => y ⬝ᵥ y) ∘ (fun g : ι → ℝ => O *ᵥ g) := funext h1
  have e2 : (fun y : κ → ℝ => y ⬝ᵥ y) =
      (fun x : EuclideanSpace ℝ κ => ‖x‖ ^ 2) ∘
        (fun y : κ → ℝ => (WithLp.toLp 2 y : EuclideanSpace ℝ κ)) := by
    funext y
    rw [Function.comp_apply, EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  rw [e1, ← Measure.map_map (by fun_prop) (by fun_prop), map_pi_gaussianReal_mulVec O hOO, e2,
    ← Measure.map_map (by fun_prop) (by fun_prop), map_pi_eq_stdGaussian]
  let e : κ ≃ Fin r := Fintype.equivFinOfCardEq hκ
  let f : EuclideanSpace ℝ κ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  rw [← stdGaussian_map f, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp [f]

/-- **Column splitting of a Gaussian matrix.** For `W` with i.i.d. standard normal entries, column
`j` and the matrix of the remaining columns are independent: the map
`W ↦ (W · j, W with column j deleted)` is measure preserving into a product measure. -/
theorem measurePreserving_columnSplit {p q : ℕ} (j : Fin (q + 1)) :
    MeasurePreserving
      (fun W : Fin p → Fin (q + 1) → ℝ => (fun i => W i j, fun i k => W i (j.succAbove k)))
      (Measure.pi fun _ : Fin p => Measure.pi fun _ : Fin (q + 1) => gaussianReal 0 1)
      ((Measure.pi fun _ : Fin p => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin p => Measure.pi fun _ : Fin q => gaussianReal 0 1)) := by
  have hrow : MeasurePreserving (fun x : Fin (q + 1) → ℝ => (x j, fun k => x (j.succAbove k)))
      (Measure.pi fun _ : Fin (q + 1) => gaussianReal 0 1)
      ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin q => gaussianReal 0 1)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (q + 1) => gaussianReal 0 1) j
  have h1 := measurePreserving_pi
    (fun _ : Fin p => Measure.pi fun _ : Fin (q + 1) => gaussianReal 0 1)
    (fun _ : Fin p => (gaussianReal 0 1).prod (Measure.pi fun _ : Fin q => gaussianReal 0 1))
    (f := fun _ => fun x : Fin (q + 1) → ℝ => (x j, fun k => x (j.succAbove k))) (fun _ => hrow)
  have h2 := measurePreserving_arrowProdEquivProdArrow ℝ (Fin q → ℝ) (Fin p)
    (fun _ => gaussianReal 0 1) (fun _ => Measure.pi fun _ : Fin q => gaussianReal 0 1)
  exact h2.comp h1

/-- **Law under a product measure from the conditional law.** If `F : α × β → γ` is measurable and,
for `B`-a.e. `b`, the law of `a ↦ F (a, b)` under `A` is a fixed probability measure `λ`, then the
law of `F` under `A ⊗ B` is `λ`. -/
theorem map_prod_eq_of_ae {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (A : Measure α) (B : Measure β) [SFinite A] [IsProbabilityMeasure B]
    (F : α × β → γ) (hF : Measurable F) (lam : Measure γ)
    (h : ∀ᵐ b ∂B, A.map (fun a => F (a, b)) = lam) : (A.prod B).map F = lam := by
  ext s hs
  rw [Measure.map_apply hF hs, Measure.prod_apply_symm (hF hs)]
  have : ∀ᵐ b ∂B, A ((fun a => (a, b)) ⁻¹' (F ⁻¹' s)) = lam s := by
    filter_upwards [h] with b hb
    rw [← hb]
    exact (Measure.map_apply (f := fun a => F (a, b))
      (hF.comp (measurable_id.prodMk measurable_const)) hs).symm
  rw [lintegral_congr_ae this]
  simp

/-- **Prepending a column keeps full column rank** if the new column is outside the span of the
others: if `W'` is injective and `g ∉ range W'`, then `[g | W']` is injective. -/
theorem injective_mulVec_cons {p q : ℕ} (W' : Matrix (Fin p) (Fin q) ℝ) (g : Fin p → ℝ)
    (hW' : Function.Injective W'.mulVec) (hg : ∀ v, W' *ᵥ v ≠ g) :
    Function.Injective (Matrix.of fun i => (Fin.cons (g i) (W' i) : Fin (q + 1) → ℝ)).mulVec := by
  intro v w hvw
  set M : Matrix (Fin p) (Fin (q + 1)) ℝ :=
    Matrix.of fun i => (Fin.cons (g i) (W' i) : Fin (q + 1) → ℝ) with hM
  have hd : M *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
  have hexp : ∀ x : Fin (q + 1) → ℝ,
      M *ᵥ x = x 0 • g + W' *ᵥ (fun k : Fin q => x k.succ) := fun x => by
    ext i
    simp [hM, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mul_comm]
  rw [hexp] at hd
  set d := v - w with hdd
  by_cases h0 : d 0 = 0
  · rw [h0, zero_smul, zero_add] at hd
    have htail : (fun k : Fin q => d k.succ) = 0 := hW' (by rw [hd, Matrix.mulVec_zero])
    have : d = 0 := by
      funext k
      refine Fin.cases h0 (fun k => ?_) k
      exact congrFun htail k
    exact sub_eq_zero.mp this
  · exfalso
    refine hg (-(d 0)⁻¹ • fun k : Fin q => d k.succ) ?_
    rw [Matrix.mulVec_smul]
    have : W' *ᵥ (fun k : Fin q => d k.succ) = -(d 0 • g) := eq_neg_of_add_eq_zero_right hd
    rw [this, smul_neg, neg_smul, smul_smul, inv_mul_cancel₀ h0, one_smul, neg_neg]

private theorem measurable_consColumns {p q : ℕ} :
    Measurable (fun y : (Fin p → ℝ) × (Fin p → Fin q → ℝ) =>
      Matrix.of fun i => (Fin.cons (y.1 i) (y.2 i) : Fin (q + 1) → ℝ)) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun k => ?_
  refine Fin.cases ?_ (fun k => ?_) k
  · simp only [Matrix.of_apply, Fin.cons_zero]
    exact (measurable_pi_apply i).comp measurable_fst
  · simp only [Matrix.of_apply, Fin.cons_succ]
    exact (measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_snd)

/-- The set where a matrix assembled from a first column and the other columns has singular Gram
matrix is null when the other columns have invertible Gram matrix almost surely. -/
private theorem prod_pi_gaussianReal_not_isUnit_consColumns {p q : ℕ} (hqp : q + 1 ≤ p)
    (ih : ∀ᵐ W' ∂(Measure.pi fun _ : Fin p => Measure.pi fun _ : Fin q => gaussianReal 0 1),
      IsUnit ((Matrix.of W')ᵀ * Matrix.of W').det)
    (hN : MeasurableSet {y : (Fin p → ℝ) × (Fin p → Fin q → ℝ) |
      ¬ IsUnit (((Matrix.of fun i => (Fin.cons (y.1 i) (y.2 i) : Fin (q + 1) → ℝ))ᵀ *
        (Matrix.of fun i => (Fin.cons (y.1 i) (y.2 i) : Fin (q + 1) → ℝ))).det)}) :
    ((Measure.pi fun _ : Fin p => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin p => Measure.pi fun _ : Fin q => gaussianReal 0 1))
      {y : (Fin p → ℝ) × (Fin p → Fin q → ℝ) |
        ¬ IsUnit (((Matrix.of fun i => (Fin.cons (y.1 i) (y.2 i) : Fin (q + 1) → ℝ))ᵀ *
          (Matrix.of fun i => (Fin.cons (y.1 i) (y.2 i) : Fin (q + 1) → ℝ))).det)} = 0 := by
  rw [Measure.prod_apply_symm hN]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [ih] with W' hW'
  have hinj := (isUnit_det_gram_iff_injective (Matrix.of W')).1 hW'
  have hne : LinearMap.range (Matrix.mulVecLin (Matrix.of W')) ≠ ⊤ := by
    intro h
    have h1 := LinearMap.finrank_range_le (Matrix.mulVecLin (Matrix.of W'))
    rw [h, finrank_top] at h1
    simp at h1
    omega
  refine measure_mono_null (t := (LinearMap.range (Matrix.mulVecLin (Matrix.of W')) :
    Set (Fin p → ℝ))) ?_ (pi_gaussianReal_submodule_eq_zero _ hne)
  intro g hg
  by_contra hgr
  refine hg ?_
  rw [isUnit_det_gram_iff_injective]
  exact injective_mulVec_cons (Matrix.of W') g hinj fun v hv => hgr ⟨v, by simpa using hv⟩

/-- **A Gaussian matrix with at least as many rows as columns has full column rank almost
surely.** Proved by induction on the number of columns: a new Gaussian column avoids the proper
subspace spanned by the previous ones (`pi_gaussianReal_submodule_eq_zero`). -/
theorem ae_isUnit_det_gram_gaussianMatrix :
    ∀ (q p : ℕ), q ≤ p →
      ∀ᵐ W ∂(Measure.pi fun _ : Fin p => Measure.pi fun _ : Fin q => gaussianReal 0 1),
        IsUnit ((Matrix.of W)ᵀ * Matrix.of W).det := by
  intro q
  induction q with
  | zero => intro p _; exact Filter.Eventually.of_forall fun W => by simp
  | succ q ih =>
    intro p hqp
    have hmp := measurePreserving_columnSplit (p := p) (q := q) 0
    have hN : MeasurableSet {y : (Fin p → ℝ) × (Fin p → Fin q → ℝ) |
        ¬ IsUnit (((Matrix.of fun i => (Fin.cons (y.1 i) (y.2 i) : Fin (q + 1) → ℝ))ᵀ *
          (Matrix.of fun i => (Fin.cons (y.1 i) (y.2 i) : Fin (q + 1) → ℝ))).det)} := by
      have hdet : Measurable fun W : Matrix (Fin p) (Fin (q + 1)) ℝ => (Wᵀ * W).det :=
        (continuous_id.matrix_transpose.matrix_mul continuous_id).matrix_det.measurable
      have := (measurableSet_singleton (0 : ℝ)).preimage (hdet.comp measurable_consColumns)
      have e : {y : (Fin p → ℝ) × (Fin p → Fin q → ℝ) |
          ¬ IsUnit (((Matrix.of fun i => (Fin.cons (y.1 i) (y.2 i) : Fin (q + 1) → ℝ))ᵀ *
            (Matrix.of fun i => (Fin.cons (y.1 i) (y.2 i) : Fin (q + 1) → ℝ))).det)} =
          ((fun W : Matrix (Fin p) (Fin (q + 1)) ℝ => (Wᵀ * W).det) ∘ fun y =>
            Matrix.of fun i => (Fin.cons (y.1 i) (y.2 i) : Fin (q + 1) → ℝ)) ⁻¹' {0} := by
        ext y; simp [isUnit_iff_ne_zero]
      rw [e]; exact this
    have hnull := prod_pi_gaussianReal_not_isUnit_consColumns hqp
      (ih p (Nat.le_of_succ_le hqp)) hN
    have hae := hmp.quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.mp hnull)
    filter_upwards [hae] with W hW
    have e : (fun i => (Fin.cons (W i 0) (fun k : Fin q => W i (Fin.succAbove 0 k)) :
        Fin (q + 1) → ℝ)) = W := by
      funext i
      simp only [Fin.succAbove_zero]
      exact Fin.cons_self_tail (W i)
    have h : IsUnit (((Matrix.of fun i => (Fin.cons (W i 0) (fun k : Fin q =>
        W i (Fin.succAbove 0 k)) : Fin (q + 1) → ℝ))ᵀ * (Matrix.of fun i => (Fin.cons (W i 0)
        (fun k : Fin q => W i (Fin.succAbove 0 k)) : Fin (q + 1) → ℝ))).det) := not_not.mp hW
    rw [e] at h
    exact h

/-- A Gaussian matrix with at most as many rows as columns has full row rank almost surely:
`S Sᵀ` is invertible (`ae_isUnit_det_gram_gaussianMatrix` for `Sᵀ`). -/
theorem ae_isUnit_det_mul_transpose_gaussianMatrix {p q : ℕ} (hpq : p ≤ q) :
    ∀ᵐ S ∂(Measure.pi fun _ : Fin p => Measure.pi fun _ : Fin q => gaussianReal 0 1),
      IsUnit (Matrix.of S * (Matrix.of S)ᵀ).det := by
  rw [ae_iff]
  refine measure_mono_null (t := {S | (fun k i => S i k) ∈
    {W : Fin q → Fin p → ℝ | ¬ IsUnit ((Matrix.of W)ᵀ * Matrix.of W).det}}) (fun S hS => hS) ?_
  refine le_antisymm ((measure_preimage_transpose_le _ _).trans ?_) zero_le
  exact le_of_eq (ae_iff.1 (ae_isUnit_det_gram_gaussianMatrix p q hpq))

/-- **Dual-vector formula for a `Fin`-indexed Gaussian matrix.** For `W` with `Wᵀ W` invertible,
`((Wᵀ W)⁻¹)ⱼⱼ = ‖(1 - P) wⱼ‖⁻²` with `wⱼ` the `j`-th column and `P` the Gram projector of the
remaining columns, indexed by `Fin q` through `Fin.succAbove`. -/
theorem inv_gram_apply_self_succAbove {p q : ℕ} (W : Fin p → Fin (q + 1) → ℝ)
    (hW : IsUnit ((Matrix.of W)ᵀ * Matrix.of W).det) (j : Fin (q + 1)) :
    ((Matrix.of W)ᵀ * Matrix.of W)⁻¹ j j =
      (((1 - gramProjector (Matrix.of fun i k => W i (j.succAbove k))) *ᵥ fun i => W i j) ⬝ᵥ
        ((1 - gramProjector (Matrix.of fun i k => W i (j.succAbove k))) *ᵥ fun i => W i j))⁻¹ := by
  have h := inv_gram_apply_self (Matrix.of W) hW j
  have e : (Matrix.of fun i k => W i (j.succAbove k) : Matrix (Fin p) (Fin q) ℝ) =
      ((Matrix.of W).submatrix id (Subtype.val : {k // k ≠ j} → Fin (q + 1))).submatrix id
        (finSuccAboveEquiv j) := by
    ext i k
    rfl
  rw [e, gramProjector_submatrix_equiv]
  exact h

/-- **Law of a diagonal entry of the inverse Gram matrix.** For a `p × (q+1)` matrix `W` with
i.i.d. standard normal entries and `q + 1 ≤ p`, `((Wᵀ W)⁻¹)ⱼⱼ` has the law of `(‖x‖²)⁻¹` for `x` a
standard Gaussian vector in `ℝ^(p-q)`, i.e. of `1 / χ²_(p-q)` with `p - q = p - (q+1) + 1`. -/
theorem map_inv_gram_diag_gaussianMatrix {p q : ℕ} (hqp : q + 1 ≤ p) (j : Fin (q + 1)) :
    (Measure.pi fun _ : Fin p => Measure.pi fun _ : Fin (q + 1) => gaussianReal 0 1).map
        (fun W => ((Matrix.of W)ᵀ * Matrix.of W)⁻¹ j j) =
      (stdGaussian (EuclideanSpace ℝ (Fin (p - q)))).map (fun x => (‖x‖ ^ 2)⁻¹) := by
  set A : Measure (Fin p → ℝ) := Measure.pi fun _ : Fin p => gaussianReal 0 1 with hA
  set B : Measure (Fin p → Fin q → ℝ) :=
    Measure.pi fun _ : Fin p => Measure.pi fun _ : Fin q => gaussianReal 0 1 with hB
  have hmp := measurePreserving_columnSplit (p := p) (q := q) j
  set F : (Fin p → ℝ) × (Fin p → Fin q → ℝ) → ℝ := fun y =>
    (((1 - Matrix.gramProjector (Matrix.of y.2)) *ᵥ y.1) ⬝ᵥ
      ((1 - Matrix.gramProjector (Matrix.of y.2)) *ᵥ y.1))⁻¹ with hFdef
  have hF : Measurable F := by
    have hP : Measurable fun y : (Fin p → ℝ) × (Fin p → Fin q → ℝ) =>
        Matrix.gramProjector (Matrix.of y.2) :=
      NTK.measurable_gramProjector (Φ := fun y : (Fin p → ℝ) × (Fin p → Fin q → ℝ) =>
        (Matrix.of y.2 : Matrix (Fin p) (Fin q) ℝ))
        (Measurable.of_eval fun i => Measurable.of_eval fun k =>
          (measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_snd))
    have hv : Measurable fun y : (Fin p → ℝ) × (Fin p → Fin q → ℝ) =>
        (1 - Matrix.gramProjector (Matrix.of y.2)) *ᵥ y.1 :=
      Measurable.matrix_mulVec (NTK.measurable_orthogonalComplement hP) measurable_fst
    exact (Measurable.dotProduct hv hv).inv
  have hlam : ∀ᵐ W' ∂B, A.map (fun g => F (g, W')) =
      (stdGaussian (EuclideanSpace ℝ (Fin (p - q)))).map (fun x => (‖x‖ ^ 2)⁻¹) := by
    filter_upwards [ae_isUnit_det_gram_gaussianMatrix q p (Nat.le_of_succ_le hqp)] with W' hW'
    have hP := Matrix.isOrthogonalProjection_gramProjector (Matrix.of W')
    have h1 : IsStarProjection (1 - Matrix.gramProjector (Matrix.of W')) := hP.one_sub
    have htr : ((p - q : ℕ) : ℝ) = (1 - Matrix.gramProjector (Matrix.of W')).trace := by
      rw [Matrix.trace_sub, Matrix.trace_one, Matrix.trace_gramProjector _ hW']
      simp [Nat.cast_sub (Nat.le_of_succ_le hqp)]
    have hlaw := map_dotProduct_projector_mulVec _ h1 (p - q) htr
    have e : (fun g : Fin p → ℝ => F (g, W')) = (fun s : ℝ => s⁻¹) ∘
        (fun g : Fin p → ℝ => ((1 - Matrix.gramProjector (Matrix.of W')) *ᵥ g) ⬝ᵥ
          ((1 - Matrix.gramProjector (Matrix.of W')) *ᵥ g)) := rfl
    have hm1 : Measurable fun g : Fin p → ℝ => ((1 - Matrix.gramProjector (Matrix.of W')) *ᵥ g) ⬝ᵥ
        ((1 - Matrix.gramProjector (Matrix.of W')) *ᵥ g) :=
      Measurable.dotProduct (Measurable.matrix_mulVec measurable_const measurable_id)
        (Measurable.matrix_mulVec measurable_const measurable_id)
    rw [e, ← Measure.map_map measurable_inv hm1, hlaw,
      Measure.map_map measurable_inv (by fun_prop)]
    rfl
  have hlaw : (A.prod B).map F = (stdGaussian (EuclideanSpace ℝ (Fin (p - q)))).map
      (fun x => (‖x‖ ^ 2)⁻¹) := by
    have : IsProbabilityMeasure ((stdGaussian (EuclideanSpace ℝ (Fin (p - q)))).map
        (fun x => (‖x‖ ^ 2)⁻¹)) :=
      inferInstance
    exact map_prod_eq_of_ae A B F hF _ hlam
  rw [← hlaw, ← hmp.map_eq, Measure.map_map hF hmp.measurable]
  refine Measure.map_congr ?_
  filter_upwards [ae_isUnit_det_gram_gaussianMatrix (q + 1) p hqp] with W hW
  exact inv_gram_apply_self_succAbove W hW j

/-- A random vector with i.i.d. coordinates of a law `ν` without an atom at `0`, indexed by a
nonempty finite type, is almost surely nonzero. -/
theorem ae_dotProduct_self_ne_zero_pi {ι : Type*} [Fintype ι] [Nonempty ι] (ν : Measure ℝ)
    [SigmaFinite ν] (hν : ν {0} = 0) :
    ∀ᵐ g ∂(Measure.pi fun _ : ι => ν), g ⬝ᵥ g ≠ 0 := by
  rw [ae_iff]
  have : {g : ι → ℝ | ¬ g ⬝ᵥ g ≠ 0} = Set.univ.pi fun _ => {0} := by
    ext g; simp [dotProduct_self_eq_zero, funext_iff]
  rw [this, Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ (Classical.arbitrary ι)) hν

/-- A Gaussian vector (any mean, nonzero variance) indexed by a nonempty finite type is almost
surely nonzero. -/
theorem ae_dotProduct_self_ne_zero_pi_gaussianReal {ι : Type*} [Fintype ι] [Nonempty ι]
    {μ : ℝ} {v : NNReal} (hv : v ≠ 0) :
    ∀ᵐ g ∂(Measure.pi fun _ : ι => gaussianReal μ v), g ⬝ᵥ g ≠ 0 :=
  ae_dotProduct_self_ne_zero_pi _ ((gaussianReal_absolutelyContinuous μ hv) (by simp))

end LinearRegression.DoubleDescent

end

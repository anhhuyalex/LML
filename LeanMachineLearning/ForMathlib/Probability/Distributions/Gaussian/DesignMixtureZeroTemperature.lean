/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import
  LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.DesignMixturePosterior
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegralRatio
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.Matrix.MeasurableSpace
public import TauCeti.LinearAlgebra.Matrix.PosDef.CoordinateBound

/-!
# The zero temperature limit of a Gaussian linear model with a random design

For a design `X ⊗ (M θ)ᵀ`, as in a deep linear network with `d` outputs, `X` being the inputs and
`M θ` the product of the layers after the first, the evidence rescaled by `β ^ (p d / 2)` is
bounded uniformly in `β` and `θ` as soon as the labels have full column rank. So the zero
temperature limit can be taken under the scale average with no moment of the inverse scale: the
predictive mean tends to the minimum norm interpolator, and the predictive covariance to the
Gaussian process covariance times the average output coupling `E L`, `L = MᵀM`.

## Main results

* `ProbabilityTheory.exists_evidence_kronecker_le`: the uniform bound on the rescaled evidence.
* `ProbabilityTheory.tendsto_integral_tilted_evidence`: the limit of a scale average, for any
  random design of full row rank.
* `ProbabilityTheory.tendsto_posteriorMean_kroneckerDesign`: the mean at zero temperature.
* `ProbabilityTheory.tendsto_posteriorSecondMoment_kroneckerDesign`: the second moments.
* `ProbabilityTheory.tendsto_kernelCorrection_kronecker`: the kernel correction (10.39).

## References

* J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*,
  PhD thesis, Harvard University, 2024, Section 10.3.3, equations (10.27)–(10.31). The thesis
  assumes that the limit and the average over `L` commute.
-/

public section

open Filter MeasureTheory Matrix Real
open scoped Kronecker Topology

namespace ProbabilityTheory

variable {m n d : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype d]
  [DecidableEq d]

/-- Finitely many positive weights `g a` make `b + g a * l` comparable to `b + l`. -/
private lemma exists_pos_mul_add_le_and_le_mul {n : Type*} [Finite n] [Nonempty n] {g : n → ℝ}
    (hg : ∀ a, 0 < g a) :
    ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ b l : ℝ, 0 ≤ b → 0 ≤ l → ∀ a,
      lo * (b + l) ≤ b + g a * l ∧ b + g a * l ≤ hi * (b + l) := by
  refine ⟨min 1 (⨅ a, g a), max 1 (⨆ a, g a), lt_min one_pos ?_, lt_max_of_lt_left one_pos,
    fun b l hb hl a => ⟨?_, ?_⟩⟩
  · obtain ⟨a, ha⟩ := exists_eq_ciInf_of_finite (f := g)
    exact ha ▸ hg a
  · have h : min 1 (⨅ a, g a) ≤ g a :=
      (min_le_right _ _).trans (ciInf_le (Set.finite_range g).bddBelow a)
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left 1 (⨅ a, g a)) hb,
      mul_le_mul_of_nonneg_right h hl]
  · have h : g a ≤ max 1 (⨆ a, g a) :=
      (le_ciSup (Set.finite_range g).bddAbove a).trans (le_max_right _ _)
    nlinarith [mul_le_mul_of_nonneg_right (le_max_left 1 (⨆ a, g a)) hb,
      mul_le_mul_of_nonneg_right h hl]

omit [DecidableEq n] in
/-- One output direction: the factor of the rescaled evidence at scale `t` is bounded. -/
private lemma exists_evidence_factor_le {g : n → ℝ} (hg : ∀ a, 0 < g a) {c : ℝ} (hc : 0 < c) :
    ∃ C, 0 ≤ C ∧ ∀ (b l : ℝ), 0 < b → 0 ≤ l → ∀ z : n → ℝ, c ≤ ∑ a, z a ^ 2 →
      (√(∏ a, (b + g a * l)))⁻¹ * exp (-(∑ a, z a ^ 2 / (b + g a * l)) / 2) ≤ C := by
  rcases isEmpty_or_nonempty n with hn | hn
  · refine ⟨0, le_rfl, fun b l _ _ z hz => absurd hz (not_le.2 ?_)⟩
    simpa using hc
  obtain ⟨lo, hi, hlo0, hhi0, hbnd⟩ := exists_pos_mul_add_le_and_le_mul hg
  obtain ⟨C, hC⟩ := exists_sqrt_pow_mul_exp_neg_le (Fintype.card n)
    (c := c / (2 * hi)) (by positivity)
  have hC0 : 0 ≤ C := le_trans (by positivity) (hC 0 le_rfl)
  refine ⟨(√lo)⁻¹ ^ Fintype.card n * C, by positivity, fun b l hb hl z hz => ?_⟩
  have ht : 0 < b + l := add_pos_of_pos_of_nonneg hb hl
  have hlow (a : n) := (hbnd b l hb.le hl a).1
  have hupp (a : n) := (hbnd b l hb.le hl a).2
  have hpos (a : n) : 0 < b + g a * l := (mul_pos hlo0 ht).trans_le (hlow a)
  have hprod : (√(∏ a, (b + g a * l)))⁻¹ ≤
      (√lo)⁻¹ ^ Fintype.card n * √((b + l)⁻¹) ^ Fintype.card n := by
    have h1 : (lo * (b + l)) ^ Fintype.card n ≤ ∏ a, (b + g a * l) := by
      rw [← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => (mul_pos hlo0 ht).le) fun a _ => hlow a
    have h2 : √(lo * (b + l)) ^ Fintype.card n ≤ √(∏ a, (b + g a * l)) := by
      refine (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).1 ?_
      rw [← pow_mul, mul_comm (Fintype.card n), pow_mul]
      rw [sq_sqrt (mul_pos hlo0 ht).le, sq_sqrt (Finset.prod_nonneg fun a _ => (hpos a).le)]
      exact h1
    refine (inv_anti₀ (pow_pos (sqrt_pos.2 (mul_pos hlo0 ht)) _) h2).trans_eq ?_
    rw [sqrt_mul hlo0.le, sqrt_inv, mul_pow]
    rw [mul_inv, inv_pow, inv_pow]
  have hexp : exp (-(∑ a, z a ^ 2 / (b + g a * l)) / 2) ≤ exp (-(c / (2 * hi) * (b + l)⁻¹)) := by
    have h : c / (hi * (b + l)) ≤ ∑ a, z a ^ 2 / (b + g a * l) := by
      refine (div_le_div_of_nonneg_right hz (mul_pos hhi0 ht).le).trans ?_
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun a _ =>
        div_le_div_of_nonneg_left (sq_nonneg _) (hpos a) (hupp a)
    have e : c / (2 * hi) * (b + l)⁻¹ = c / (hi * (b + l)) / 2 := by
      field_simp
    exact exp_le_exp.2 (by rw [e]; linarith)
  refine (mul_le_mul hprod hexp (exp_pos _).le (by positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC _ (inv_nonneg.2 ht.le)) (by positivity)

omit [DecidableEq d] in
/-- A column of the labels, rotated by an orthogonal `U`, has squared norm the quadratic form of
`Yᵀ Y`. -/
private lemma sum_sq_kronecker_transpose_mulVec_apply {U : Matrix n n ℝ} (hU : U * Uᵀ = 1)
    (V : Matrix d d ℝ) (Y : Matrix n d ℝ) (i : d) :
    ∑ a, ((U ⊗ₖ V)ᵀ *ᵥ fun q : n × d => Y q.1 q.2) (a, i) ^ 2 =
      (fun k => V k i) ⬝ᵥ (Yᵀ * Y) *ᵥ fun k => V k i := by
  set v : d → ℝ := fun k => V k i with hv
  set z := (U ⊗ₖ V)ᵀ *ᵥ fun q : n × d => Y q.1 q.2 with hz
  have hzi : (fun a => z (a, i)) = Uᵀ *ᵥ (Y *ᵥ v) := by
    funext a
    simp only [hz, hv, mulVec, dotProduct, transpose_apply, kroneckerMap_apply,
      Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun k _ => by ring
  have h1 : ∑ a, z (a, i) ^ 2 = (Uᵀ *ᵥ (Y *ᵥ v)) ⬝ᵥ (Uᵀ *ᵥ (Y *ᵥ v)) := by
    rw [← hzi]
    simp only [dotProduct, sq]
  rw [h1, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec _ U]
  rw [hU, one_mulVec, ← mulVec_mulVec]
  rw [dotProduct_mulVec v, vecMul_transpose]

omit [DecidableEq n] [DecidableEq d] in
/-- The rescaled evidence with a diagonal covariance factorizes over the output directions. -/
private lemma inv_sqrt_prod_mul_exp_eq_prod (g : n → ℝ) (l : d → ℝ) (b : ℝ) (z : n × d → ℝ)
    (hpos : ∀ q : n × d, 0 < b + g q.1 * l q.2) :
    (√(∏ q : n × d, (b + g q.1 * l q.2)))⁻¹ *
        exp (-(∑ q : n × d, z q ^ 2 / (b + g q.1 * l q.2)) / 2) =
      ∏ i, (√(∏ a, (b + g a * l i)))⁻¹ *
        exp (-(∑ a, z (a, i) ^ 2 / (b + g a * l i)) / 2) := by
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, ← exp_sum]
  congr 2
  · rw [Fintype.prod_prod_type_right, sqrt_eq_rpow,
      ← finsetProd_rpow _ _ fun i _ => Finset.prod_nonneg fun a _ => (hpos (a, i)).le]
    simp only [sqrt_eq_rpow]
  · rw [Fintype.sum_prod_type_right, ← Finset.sum_div, Finset.sum_neg_distrib]

/-- **The rescaled evidence of a Kronecker design is uniformly bounded** when the labels `Y` have
full column rank: over all positive semidefinite scales `L` and all noise variances `b > 0`. -/
theorem exists_evidence_kronecker_le {G : Matrix n n ℝ} (hG : G.PosDef) {Y : Matrix n d ℝ}
    (hY : (Yᵀ * Y).PosDef) :
    ∃ C, ∀ (b : ℝ), 0 < b → ∀ L : Matrix d d ℝ, L.PosSemidef →
      (√(b • 1 + G ⊗ₖ L).det)⁻¹ *
        exp (-((fun q : n × d => Y q.1 q.2) ⬝ᵥ (b • 1 + G ⊗ₖ L)⁻¹ *ᵥ
          (fun q : n × d => Y q.1 q.2)) / 2) ≤ C := by
  obtain ⟨c, hc, hYc⟩ := Matrix.exists_pos_mul_sum_sq_le_dotProduct_mulVec (S := Yᵀ * Y)
    fun x hx => by simpa using hY.dotProduct_mulVec_pos hx
  obtain ⟨U, hU1, hU2, hGU⟩ := hG.isHermitian.exists_orthogonal_mul_diagonal
  set g := hG.isHermitian.eigenvalues with hg
  obtain ⟨C, hC0, hC⟩ := exists_evidence_factor_le (hG.eigenvalues_pos) hc
  refine ⟨C ^ Fintype.card d, fun b hb L hL => ?_⟩
  obtain ⟨V, hV1, hV2, hLV⟩ := hL.isHermitian.exists_orthogonal_mul_diagonal
  set l := hL.isHermitian.eigenvalues with hl
  set y : n × d → ℝ := fun q => Y q.1 q.2 with hy
  set W := U ⊗ₖ V with hW
  have hW2 : W * Wᵀ = 1 := by
    rw [hW, ← kroneckerMap_transpose, ← mul_kronecker_mul]
    rw [hU2, hV2, one_kronecker_one]
  have hW1 : Wᵀ * W = 1 := mul_eq_one_comm.1 hW2
  have hK : b • 1 + G ⊗ₖ L = W * diagonal (fun q => b + g q.1 * l q.2) * Wᵀ := by
    have h : G ⊗ₖ L = W * diagonal (fun q => g q.1 * l q.2) * Wᵀ := by
      conv_lhs => rw [hGU, hLV]
      rw [mul_kronecker_mul, mul_kronecker_mul, diagonal_kronecker_diagonal,
        kroneckerMap_transpose]
    rw [h, add_comm, orthogonal_mul_diagonal_mul_transpose_add_smul_one hW2]
    simp only [add_comm b]
  have hpos (q : n × d) : 0 < b + g q.1 * l q.2 :=
    add_pos_of_pos_of_nonneg hb (mul_nonneg (hG.eigenvalues_pos _).le (hL.eigenvalues_nonneg _))
  set z := Wᵀ *ᵥ y with hz
  have hdet : (b • 1 + G ⊗ₖ L).det = ∏ q : n × d, (b + g q.1 * l q.2) := by
    rw [hK, det_orthogonal_mul_diagonal_mul_transpose hW2]
  have hquad : y ⬝ᵥ (b • 1 + G ⊗ₖ L)⁻¹ *ᵥ y = ∑ q : n × d, z q ^ 2 / (b + g q.1 * l q.2) := by
    rw [hK, inv_orthogonal_mul_diagonal_mul_transpose hW2 fun q => (hpos q).ne',
      dotProduct_mul_diagonal_mul_transpose_mulVec, ← hz]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hcol (i : d) : c ≤ ∑ a, z (a, i) ^ 2 := by
    have hvv : ∑ k, V k i ^ 2 = 1 := by
      have h := congrFun (congrFun (mul_eq_one_comm.1 hV2 : Vᵀ * V = 1) i) i
      simpa [Matrix.mul_apply, sq] using h
    rw [hz, hW, sum_sq_kronecker_transpose_mulVec_apply hU2]
    simpa [hvv] using hYc fun k => V k i
  rw [hdet, hquad, inv_sqrt_prod_mul_exp_eq_prod g l b z hpos]
  rw [← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ =>
    hC b (l i) hb (hL.eigenvalues_nonneg _) (fun a => z (a, i)) (hcol i)

section Evidence

variable {Θ ι κ : Type*} [MeasurableSpace Θ] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {ν : Measure Θ} {A : Θ → Matrix κ ι ℝ} {y : κ → ℝ}

/-- `(β⁻¹ + Q)⁻¹ → Q⁻¹` as `β → ∞` for a positive definite `Q`. -/
private lemma tendsto_inv_smul_one_add {Q : Matrix κ κ ℝ} (hQ : Q.PosDef) :
    Tendsto (fun β : ℝ => (β⁻¹ • 1 + Q)⁻¹) atTop (𝓝 Q⁻¹) := by
  have h0 : Tendsto (fun β : ℝ => β⁻¹ • (1 : Matrix κ κ ℝ) + Q) atTop (𝓝 Q) := by
    have := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const (1 : Matrix κ κ ℝ)).add_const Q
    simpa using this
  exact (continuousAt_matrix_inv Q
    (by simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ hQ.det_pos.ne')).tendsto.comp h0

/-- The rescaled evidence is measurable in the parameter. -/
private lemma measurable_rescaledEvidence (hA : Measurable A) (y : κ → ℝ) (b : ℝ) :
    Measurable fun θ => (√(b • 1 + A θ * (A θ)ᵀ).det)⁻¹ *
      exp (-(y ⬝ᵥ (b • 1 + A θ * (A θ)ᵀ)⁻¹ *ᵥ y) / 2) := by
  have hAT : Measurable fun θ => (A θ)ᵀ :=
    Measurable.of_eval_matrix _ fun i j => hA.eval_matrix
  have hK : Measurable fun θ => b • (1 : Matrix κ κ ℝ) + A θ * (A θ)ᵀ :=
    Measurable.of_eval_matrix _ fun i j => by
      simp only [Matrix.add_apply]
      exact measurable_const.add (hA.matrix_mul hAT).eval_matrix
  have hinv := hK.inv
  exact hK.matrix_det.sqrt.inv.mul
    ((measurable_const.dotProduct (hinv.matrix_mulVec measurable_const)).neg.div_const 2).exp

/-- The rescaled evidence converges as the noise vanishes. -/
private lemma tendsto_rescaledEvidence {Q : Matrix κ κ ℝ} (hQ : Q.PosDef) (y : κ → ℝ) :
    Tendsto (fun β : ℝ => (√(β⁻¹ • 1 + Q).det)⁻¹ * exp (-(y ⬝ᵥ (β⁻¹ • 1 + Q)⁻¹ *ᵥ y) / 2))
      atTop (𝓝 ((√Q.det)⁻¹ * exp (-(y ⬝ᵥ Q⁻¹ *ᵥ y) / 2))) := by
  have h0 : Tendsto (fun β : ℝ => β⁻¹ • (1 : Matrix κ κ ℝ) + Q) atTop (𝓝 Q) := by
    have := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const (1 : Matrix κ κ ℝ)).add_const Q
    simpa using this
  have hdet := ((continuous_id.matrix_det).tendsto _).comp h0
  have hform : Continuous fun M : Matrix κ κ ℝ => y ⬝ᵥ M *ᵥ y :=
    continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  have hquad := (hform.tendsto _).comp (tendsto_inv_smul_one_add hQ)
  exact (hdet.sqrt.inv₀ (sqrt_pos.2 hQ.det_pos).ne').mul ((hquad.neg.div_const 2).rexp)

/-- A uniform bound on the rescaled evidence passes to the zero-noise limit. -/
private lemma ae_limitEvidence_le (hQ : ∀ᵐ θ ∂ν, (A θ * (A θ)ᵀ).PosDef) {C : ℝ}
    (hC : ∀ b : ℝ, 0 < b → ∀ᵐ θ ∂ν, (√(b • 1 + A θ * (A θ)ᵀ).det)⁻¹ *
      exp (-(y ⬝ᵥ (b • 1 + A θ * (A θ)ᵀ)⁻¹ *ᵥ y) / 2) ≤ C) :
    ∀ᵐ θ ∂ν, (√(A θ * (A θ)ᵀ).det)⁻¹ *
      exp (-(y ⬝ᵥ (A θ * (A θ)ᵀ)⁻¹ *ᵥ y) / 2) ≤ C := by
  have hall := ae_all_iff.2 fun k : ℕ => hC ((k : ℝ) + 1)⁻¹ (by positivity)
  filter_upwards [hall, hQ] with θ hθ h
  refine le_of_tendsto' ((tendsto_rescaledEvidence h y).comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)) fun k => ?_
  exact hθ k

/-- The limit of the rescaled evidence is integrable with positive integral. -/
private lemma integrable_and_integral_pos_limitEvidence [IsFiniteMeasure ν] (hν : ν ≠ 0)
    (hA : Measurable A) (hQ : ∀ᵐ θ ∂ν, (A θ * (A θ)ᵀ).PosDef) {C : ℝ}
    (hC : ∀ b : ℝ, 0 < b → ∀ᵐ θ ∂ν, (√(b • 1 + A θ * (A θ)ᵀ).det)⁻¹ *
      exp (-(y ⬝ᵥ (b • 1 + A θ * (A θ)ᵀ)⁻¹ *ᵥ y) / 2) ≤ C) :
    Integrable (fun θ => (√(A θ * (A θ)ᵀ).det)⁻¹ *
        exp (-(y ⬝ᵥ (A θ * (A θ)ᵀ)⁻¹ *ᵥ y) / 2)) ν ∧
      0 < ∫ θ, (√(A θ * (A θ)ᵀ).det)⁻¹ * exp (-(y ⬝ᵥ (A θ * (A θ)ᵀ)⁻¹ *ᵥ y) / 2) ∂ν := by
  have hm : Measurable fun θ => (√(A θ * (A θ)ᵀ).det)⁻¹ *
      exp (-(y ⬝ᵥ (A θ * (A θ)ᵀ)⁻¹ *ᵥ y) / 2) := by
    simpa only [zero_smul, zero_add] using measurable_rescaledEvidence hA y 0
  have hpos : ∀ᵐ θ ∂ν, 0 < (√(A θ * (A θ)ᵀ).det)⁻¹ *
      exp (-(y ⬝ᵥ (A θ * (A θ)ᵀ)⁻¹ *ᵥ y) / 2) :=
    hQ.mono fun θ h => mul_pos (inv_pos.2 (sqrt_pos.2 h.det_pos)) (exp_pos _)
  have hle := ae_limitEvidence_le hQ hC
  have hint : Integrable (fun θ => (√(A θ * (A θ)ᵀ).det)⁻¹ *
      exp (-(y ⬝ᵥ (A θ * (A θ)ᵀ)⁻¹ *ᵥ y) / 2)) ν :=
    .of_bound hm.aestronglyMeasurable C (by
      filter_upwards [hpos, hle] with θ h0 h1
      rwa [Real.norm_of_nonneg h0.le])
  refine ⟨hint, ?_⟩
  rw [integral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ h => h.le) hint, pos_iff_ne_zero]
  intro h0
  refine hν (Measure.measure_univ_eq_zero.1 ?_)
  refine measure_mono_null_ae (hpos.mono fun θ h _ => ?_) h0
  exact h.ne'

/-- **Zero temperature limit of an evidence-weighted average** over random designs of full row
rank. If the rescaled evidence is uniformly bounded and `h β` is dominated and converges, the
averages under the posterior law of the parameter converge to the average of the limit against
`det (A Aᵀ) ^ (-1/2) exp (-yᵀ (A Aᵀ)⁻¹ y / 2)`, the density of (10.31). -/
theorem tendsto_integral_tilted_evidence [IsFiniteMeasure ν] (hν : ν ≠ 0)
    (hA : Measurable A) (hQ : ∀ᵐ θ ∂ν, (A θ * (A θ)ᵀ).PosDef) {C : ℝ}
    (hC : ∀ b : ℝ, 0 < b → ∀ᵐ θ ∂ν, (√(b • 1 + A θ * (A θ)ᵀ).det)⁻¹ *
      exp (-(y ⬝ᵥ (b • 1 + A θ * (A θ)ᵀ)⁻¹ *ᵥ y) / 2) ≤ C)
    {h : ℝ → Θ → ℝ} {h' g : Θ → ℝ} (hm : ∀ β, AEStronglyMeasurable (h β) ν)
    (hg : Integrable g ν) (hb : ∀ β, 1 ≤ β → ∀ᵐ θ ∂ν, |h β θ| ≤ g θ)
    (hl : ∀ᵐ θ ∂ν, Tendsto (fun β => h β θ) atTop (𝓝 (h' θ))) :
    Tendsto (fun β => ∫ θ, h β θ ∂ν.tilted fun θ =>
        Real.log ((√(1 + β • (A θ * (A θ)ᵀ)).det)⁻¹ *
          exp (-(β / 2) * (y ⬝ᵥ (1 + β • (A θ * (A θ)ᵀ))⁻¹ *ᵥ y)))) atTop
      (𝓝 ((∫ θ, (√(A θ * (A θ)ᵀ).det)⁻¹ *
          exp (-(y ⬝ᵥ (A θ * (A θ)ᵀ)⁻¹ *ᵥ y) / 2) * h' θ ∂ν) /
        ∫ θ, (√(A θ * (A θ)ᵀ).det)⁻¹ *
          exp (-(y ⬝ᵥ (A θ * (A θ)ᵀ)⁻¹ *ᵥ y) / 2) ∂ν)) := by
  set w : ℝ → Θ → ℝ := fun β θ => (√(β⁻¹ • 1 + A θ * (A θ)ᵀ).det)⁻¹ *
    exp (-(y ⬝ᵥ (β⁻¹ • 1 + A θ * (A θ)ᵀ)⁻¹ *ᵥ y) / 2) with hw
  have hlim : ∀ᵐ θ ∂ν, Tendsto (fun β => w β θ) atTop
      (𝓝 ((√(A θ * (A θ)ᵀ).det)⁻¹ * exp (-(y ⬝ᵥ (A θ * (A θ)ᵀ)⁻¹ *ᵥ y) / 2))) := by
    exact hQ.mono fun θ hθ => tendsto_rescaledEvidence hθ y
  refine (tendsto_integral_mul_div_integral hν hg
    (fun β => (measurable_rescaledEvidence hA y β⁻¹).aestronglyMeasurable) hm
    ((eventually_gt_atTop 0).mono fun β hβ => (hC β⁻¹ (inv_pos.2 hβ)).mono fun θ hθ =>
      ⟨by positivity, hθ⟩)
    ((eventually_ge_atTop 1).mono hb) hlim hl
    (hQ.mono fun θ hθ => mul_pos (inv_pos.2 (sqrt_pos.2 hθ.det_pos)) (exp_pos _))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  have hZ (θ : Θ) : (√(1 + β • (A θ * (A θ)ᵀ)).det)⁻¹ *
      exp (-(β / 2) * (y ⬝ᵥ (1 + β • (A θ * (A θ)ᵀ))⁻¹ *ᵥ y)) =
      (√(β ^ Fintype.card κ))⁻¹ * w β θ := by
    have hK : (β⁻¹ • 1 + A θ * (A θ)ᵀ).PosDef := (PosDef.one.smul (inv_pos.2 hβ)).add_posSemidef
      (by simpa using posSemidef_self_mul_conjTranspose (A θ))
    have e : 1 + β • (A θ * (A θ)ᵀ) = β • (β⁻¹ • 1 + A θ * (A θ)ᵀ) := by
      rw [smul_add, smul_inv_smul₀ hβ.ne']
    have einv : (β • (β⁻¹ • 1 + A θ * (A θ)ᵀ))⁻¹ = β⁻¹ • (β⁻¹ • 1 + A θ * (A θ)ᵀ)⁻¹ := by
      refine inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [mul_inv_cancel₀ hβ.ne', one_smul]
      exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hK.isUnit)
    simp only [hw]
    rw [e, det_smul, einv]
    rw [sqrt_mul (pow_nonneg hβ.le _), _root_.mul_inv, mul_assoc]
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 3
    field_simp
  have hpos (θ : Θ) : 0 < (√(β ^ Fintype.card κ))⁻¹ * w β θ := by
    have hK : (β⁻¹ • 1 + A θ * (A θ)ᵀ).PosDef := (PosDef.one.smul (inv_pos.2 hβ)).add_posSemidef
      (by simpa using posSemidef_self_mul_conjTranspose (A θ))
    exact mul_pos (inv_pos.2 (sqrt_pos.2 (pow_pos hβ _)))
      (mul_pos (inv_pos.2 (sqrt_pos.2 hK.det_pos)) (exp_pos _))
  have hsm (θ : Θ) (a c : ℝ) : ((√(β ^ Fintype.card κ))⁻¹ * w β θ / c) • a =
      ((√(β ^ Fintype.card κ))⁻¹ / c) * (w β θ * a) := by
    rw [smul_eq_mul]
    ring
  rw [integral_tilted]
  simp only [hZ, exp_log (hpos _), hsm]
  rw [integral_const_mul, integral_const_mul]
  have hc : (√(β ^ Fintype.card κ))⁻¹ ≠ 0 := inv_ne_zero (sqrt_pos.2 (pow_pos hβ _)).ne'
  rw [div_mul_eq_mul_div, mul_div_mul_left _ _ hc]

/-- Splitting a weighted average of an affine function. -/
private lemma integral_mul_add_div_integral {w l : Θ → ℝ} {s k : ℝ} (hw : Integrable w ν)
    (hwl : Integrable (fun θ => w θ * l θ) ν) (h0 : ∫ θ, w θ ∂ν ≠ 0) :
    (∫ θ, w θ * (s * l θ + k) ∂ν) / ∫ θ, w θ ∂ν =
      k + s * ((∫ θ, w θ * l θ ∂ν) / ∫ θ, w θ ∂ν) := by
  have e (θ : Θ) : w θ * (s * l θ + k) = s * (w θ * l θ) + k * w θ := by ring
  simp only [e]
  rw [integral_add (hwl.const_mul _) (hw.const_mul _), integral_const_mul, integral_const_mul]
  rw [add_div, mul_div_assoc, mul_div_assoc]
  rw [div_self h0, mul_one, add_comm]

end Evidence

section Dual

variable {Θ ι κ τ : Type*} [MeasurableSpace Θ] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {A : Matrix κ ι ℝ} {B : Matrix τ ι ℝ} {R : Matrix τ κ ℝ}

/-- Every coordinate of `Q (λ + Q)⁻¹ y` is at most twice the norm of `y`. -/
private lemma abs_mul_inv_add_mulVec_apply_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Q : Matrix κ κ ℝ} (hQ : Q.PosSemidef) {lam : ℝ} (hlam : 0 < lam) (y : κ → ℝ) (k : κ) :
    |(Q *ᵥ ((lam • 1 + Q)⁻¹ *ᵥ y)) k| ≤ 2 * √(y ⬝ᵥ y) := by
  have hK : (Q + lam • 1).PosDef := hQ.posDef_add_smul_one hlam
  have h1 : (Q + lam • 1) *ᵥ ((Q + lam • 1)⁻¹ *ᵥ y) = y := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hK.isUnit), one_mulVec]
  have e : Q *ᵥ ((lam • 1 + Q)⁻¹ *ᵥ y) = y - lam • ((Q + lam • 1)⁻¹ *ᵥ y) := by
    rw [add_comm (lam • (1 : Matrix κ κ ℝ)), eq_sub_iff_add_eq]
    rwa [add_mulVec, smul_mulVec, one_mulVec] at h1
  have h0 : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hyk : |y k| ≤ √(y ⬝ᵥ y) := by
    refine (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).1 ?_
    rw [sq_abs, sq_sqrt h0, sq]
    exact Finset.single_le_sum (f := fun j => y j * y j) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ k)
  rw [e, Pi.sub_apply, two_mul]
  exact (abs_sub _ _).trans
    (add_le_add hyk (hQ.abs_smul_inv_add_smul_one_mulVec_apply_le hlam y k))

/-- The dual form of the posterior mean is bounded uniformly in the noise. -/
private lemma abs_dualMean_apply_le (hBA : B * Aᵀ = R * (A * Aᵀ)) (hQ : (A * Aᵀ).PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) (y : κ → ℝ) (i : τ) :
    |((B * Aᵀ) *ᵥ ((lam • 1 + A * Aᵀ)⁻¹ *ᵥ y)) i| ≤ ∑ k, |R i k| * (2 * √(y ⬝ᵥ y)) := by
  rw [hBA, ← mulVec_mulVec]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_mul_inv_add_mulVec_apply_le hQ hlam y k) (abs_nonneg _)

/-- The dual form of the posterior mean tends to `R y` as the noise vanishes. -/
private lemma tendsto_dualMean_apply (hBA : B * Aᵀ = R * (A * Aᵀ)) (hQ : (A * Aᵀ).PosDef)
    (y : κ → ℝ) (i : τ) :
    Tendsto (fun β : ℝ => ((B * Aᵀ) *ᵥ ((β⁻¹ • 1 + A * Aᵀ)⁻¹ *ᵥ y)) i) atTop
      (𝓝 ((R *ᵥ y) i)) := by
  have hform : Continuous fun N : Matrix κ κ ℝ => ((B * Aᵀ) *ᵥ (N *ᵥ y)) i :=
    (continuous_apply i).comp (continuous_const.matrix_mulVec
      (continuous_id.matrix_mulVec continuous_const))
  have e : ((B * Aᵀ) *ᵥ ((A * Aᵀ)⁻¹ *ᵥ y)) i = (R *ᵥ y) i := by
    rw [hBA, ← mulVec_mulVec, mulVec_mulVec _ (A * Aᵀ)]
    rw [mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hQ.isUnit), one_mulVec]
  exact e ▸ (hform.tendsto _).comp (tendsto_inv_smul_one_add hQ)

/-- The dual posterior covariance is dominated by the prior one, uniformly in the noise. -/
private lemma abs_dualCov_apply_le [Finite τ] (hQ : (A * Aᵀ).PosSemidef) {β : ℝ} (hβ : 0 < β)
    (a b : τ) :
    |(B * Bᵀ - B * Aᵀ * (β⁻¹ • 1 + A * Aᵀ)⁻¹ * (A * Bᵀ) : Matrix τ τ ℝ) a b| ≤
      ((B * Bᵀ) a a + (B * Bᵀ) b b) / 2 := by
  classical
  have := Fintype.ofFinite τ
  have hpsd := posSemidef_mul_transpose_sub_dual A B hβ
  have hsub : (B * Aᵀ * (β⁻¹ • 1 + A * Aᵀ)⁻¹ * (A * Bᵀ)).PosSemidef := by
    have hK : (β⁻¹ • 1 + A * Aᵀ).PosDef := (PosDef.one.smul (inv_pos.2 hβ)).add_posSemidef hQ
    simpa [transpose_mul] using hK.inv.posSemidef.mul_mul_conjTranspose_same (B * Aᵀ)
  refine (hpsd.abs_apply_le_add_div_two a b).trans ?_
  have h1 := hsub.diag_nonneg (i := a)
  have h2 := hsub.diag_nonneg (i := b)
  simp only [Matrix.sub_apply]
  linarith

/-- The dual posterior covariance tends to the Gaussian process covariance. -/
private lemma tendsto_dualCov_apply (hBA : B * Aᵀ = R * (A * Aᵀ)) (hQ : (A * Aᵀ).PosDef)
    (a b : τ) :
    Tendsto (fun β : ℝ =>
        (B * Bᵀ - B * Aᵀ * (β⁻¹ • 1 + A * Aᵀ)⁻¹ * (A * Bᵀ) : Matrix τ τ ℝ) a b)
      atTop (𝓝 ((B * Bᵀ - R * (A * Bᵀ) : Matrix τ τ ℝ) a b)) := by
  have hform : Continuous fun N : Matrix κ κ ℝ =>
      (B * Bᵀ - B * Aᵀ * N * (A * Bᵀ) : Matrix τ τ ℝ) a b :=
    (continuous_const.sub ((continuous_const.matrix_mul continuous_id).matrix_mul
      continuous_const)).matrix_elem a b
  have e : (B * Bᵀ - B * Aᵀ * (A * Aᵀ)⁻¹ * (A * Bᵀ) : Matrix τ τ ℝ) a b =
      (B * Bᵀ - R * (A * Bᵀ) : Matrix τ τ ℝ) a b := by
    rw [hBA, mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 hQ.isUnit)]
  exact e ▸ (hform.tendsto _).comp (tendsto_inv_smul_one_add hQ)

omit [DecidableEq κ] in
/-- The second moment of the dual posterior splits into covariance and squared mean. -/
private lemma add_mul_vecMulVec_sub_mul_apply (A : Matrix κ ι ℝ) (B : Matrix τ ι ℝ)
    (N : Matrix κ κ ℝ) (v : κ → ℝ) (a b : τ) :
    (B * Bᵀ + B * Aᵀ * (vecMulVec v v - N) * (A * Bᵀ) : Matrix τ τ ℝ) a b =
      (B * Bᵀ - B * Aᵀ * N * (A * Bᵀ) : Matrix τ τ ℝ) a b +
        ((B * Aᵀ) *ᵥ v) a * ((B * Aᵀ) *ᵥ v) b := by
  have hT : A * Bᵀ = (B * Aᵀ)ᵀ := by rw [transpose_mul, transpose_transpose]
  have e : B * Aᵀ * vecMulVec v v * (A * Bᵀ) =
      vecMulVec ((B * Aᵀ) *ᵥ v) ((B * Aᵀ) *ᵥ v) := by
    rw [hT, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
  rw [Matrix.mul_sub, Matrix.sub_mul, e]
  simp only [Matrix.add_apply, Matrix.sub_apply, vecMulVec_apply]
  ring

/-- The dual posterior second moment is dominated uniformly in the noise. -/
private lemma abs_dualSecond_apply_le [Finite τ] (hBA : B * Aᵀ = R * (A * Aᵀ))
    (hQ : (A * Aᵀ).PosSemidef) {β : ℝ} (hβ : 0 < β) (y : κ → ℝ) (a b : τ) :
    |(B * Bᵀ - B * Aᵀ * (β⁻¹ • 1 + A * Aᵀ)⁻¹ * (A * Bᵀ) : Matrix τ τ ℝ) a b +
        ((B * Aᵀ) *ᵥ ((β⁻¹ • 1 + A * Aᵀ)⁻¹ *ᵥ y)) a *
          ((B * Aᵀ) *ᵥ ((β⁻¹ • 1 + A * Aᵀ)⁻¹ *ᵥ y)) b| ≤
      ((B * Bᵀ) a a + (B * Bᵀ) b b) / 2 +
        (∑ k, |R a k| * (2 * √(y ⬝ᵥ y))) * ∑ k, |R b k| * (2 * √(y ⬝ᵥ y)) := by
  have hμ := abs_dualMean_apply_le hBA hQ (inv_pos.2 hβ) y
  refine (abs_add_le _ _).trans (add_le_add (abs_dualCov_apply_le hQ hβ a b) ?_)
  rw [abs_mul]
  exact mul_le_mul (hμ a) (hμ b) (abs_nonneg _) ((abs_nonneg _).trans (hμ a))

/-- The dual posterior second moment tends to the Gaussian process one. -/
private lemma tendsto_dualSecond_apply (hBA : B * Aᵀ = R * (A * Aᵀ)) (hQ : (A * Aᵀ).PosDef)
    (y : κ → ℝ) (a b : τ) :
    Tendsto (fun β : ℝ =>
        (B * Bᵀ - B * Aᵀ * (β⁻¹ • 1 + A * Aᵀ)⁻¹ * (A * Bᵀ) : Matrix τ τ ℝ) a b +
          ((B * Aᵀ) *ᵥ ((β⁻¹ • 1 + A * Aᵀ)⁻¹ *ᵥ y)) a *
            ((B * Aᵀ) *ᵥ ((β⁻¹ • 1 + A * Aᵀ)⁻¹ *ᵥ y)) b)
      atTop (𝓝 ((B * Bᵀ - R * (A * Bᵀ) : Matrix τ τ ℝ) a b + (R *ᵥ y) a * (R *ᵥ y) b)) :=
  (tendsto_dualCov_apply hBA hQ a b).add
    ((tendsto_dualMean_apply hBA hQ y a).mul (tendsto_dualMean_apply hBA hQ y b))

variable {A : Θ → Matrix κ ι ℝ} {B : Θ → Matrix τ ι ℝ}

/-- The dual posterior mean is measurable in the parameter. -/
private lemma measurable_dualMean (hA : Measurable A) (hB : Measurable B) (y : κ → ℝ) (c : ℝ)
    (i : τ) :
    Measurable fun θ => ((B θ * (A θ)ᵀ) *ᵥ ((c • 1 + A θ * (A θ)ᵀ)⁻¹ *ᵥ y)) i := by
  have hAT : Measurable fun θ => (A θ)ᵀ :=
    Measurable.of_eval_matrix _ fun _ _ => hA.eval_matrix
  have hK : Measurable fun θ => c • (1 : Matrix κ κ ℝ) + A θ * (A θ)ᵀ :=
    Measurable.of_eval_matrix _ fun i j => by
      simp only [Matrix.add_apply]
      exact measurable_const.add (hA.matrix_mul hAT).eval_matrix
  have hinv : Measurable fun θ => (c • (1 : Matrix κ κ ℝ) + A θ * (A θ)ᵀ)⁻¹ := hK.inv
  exact ((hB.matrix_mul hAT).matrix_mulVec (hinv.matrix_mulVec measurable_const)).eval

/-- The dual posterior covariance is measurable in the parameter. -/
private lemma measurable_dualCov [Finite τ] (hA : Measurable A) (hB : Measurable B) (c : ℝ)
    (a b : τ) :
    Measurable fun θ => (B θ * (B θ)ᵀ -
      B θ * (A θ)ᵀ * (c • 1 + A θ * (A θ)ᵀ)⁻¹ * (A θ * (B θ)ᵀ) : Matrix τ τ ℝ) a b := by
  have := Fintype.ofFinite τ
  have hAT : Measurable fun θ => (A θ)ᵀ :=
    Measurable.of_eval_matrix _ fun _ _ => hA.eval_matrix
  have hBT : Measurable fun θ => (B θ)ᵀ :=
    Measurable.of_eval_matrix _ fun _ _ => hB.eval_matrix
  have hK : Measurable fun θ => c • (1 : Matrix κ κ ℝ) + A θ * (A θ)ᵀ :=
    Measurable.of_eval_matrix _ fun i j => by
      simp only [Matrix.add_apply]
      exact measurable_const.add (hA.matrix_mul hAT).eval_matrix
  have hinv : Measurable fun θ => (c • (1 : Matrix κ κ ℝ) + A θ * (A θ)ᵀ)⁻¹ := hK.inv
  have h1 : Measurable fun θ => (B θ * (B θ)ᵀ) a b := (hB.matrix_mul hBT).eval_matrix
  have h2 : Measurable fun θ => (B θ * (A θ)ᵀ *
      (c • (1 : Matrix κ κ ℝ) + A θ * (A θ)ᵀ)⁻¹ * (A θ * (B θ)ᵀ) : Matrix τ τ ℝ) a b :=
    (((hB.matrix_mul hAT).matrix_mul hinv).matrix_mul (hA.matrix_mul hBT)).eval_matrix
  simp only [Matrix.sub_apply]
  exact h1.sub h2

end Dual

/-- The quadratic form of `e_μ e_νᵀ ⊗ A` at the vectorized labels is `(Y A Yᵀ) μ ν`. -/
private lemma dotProduct_single_kronecker_mulVec {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] (A : Matrix q q ℝ) (Y : Matrix p q ℝ) (μ ν : p) :
    (fun k : p × q => Y k.1 k.2) ⬝ᵥ (Matrix.single μ ν 1 ⊗ₖ A) *ᵥ (fun k : p × q => Y k.1 k.2) =
      (Y * A * Yᵀ) μ ν := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, kroneckerMap_apply, single_apply,
    ite_and, ite_mul, one_mul, zero_mul, Finset.mul_sum, mul_ite, mul_zero,
    Matrix.mul_apply, Finset.sum_mul, transpose_apply]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

section KernelCorrection

variable {p : Type*} [Fintype p] [DecidableEq p]

/-- **The kernel correction at zero temperature** (Zavatone-Veth, (10.39)): the scale-dependent
correction (10.36) to the average first layer kernel, with `Γ = 1 + β (G ⊗ L)`, tends to
`Y L⁻¹ Yᵀ - n_d G`. -/
theorem tendsto_kernelCorrection_kronecker {G : Matrix p p ℝ} {L : Matrix d d ℝ} (hG : G.PosDef)
    (hL : L.PosDef) (Y : Matrix p d ℝ) (μ ν : p) :
    Tendsto (fun β : ℝ =>
        β ^ 2 * ((fun k : p × d => Y k.1 k.2) ⬝ᵥ
          ((1 + β • (G ⊗ₖ L))⁻¹ * ((G * Matrix.single μ ν 1 * G) ⊗ₖ L) *
            (1 + β • (G ⊗ₖ L))⁻¹) *ᵥ fun k : p × d => Y k.1 k.2) -
          β * ((1 + β • (G ⊗ₖ L))⁻¹ * ((G * Matrix.single μ ν 1 * G) ⊗ₖ L)).trace)
      atTop (𝓝 ((Y * L⁻¹ * Yᵀ) μ ν - Fintype.card d * G ν μ)) := by
  set y : p × d → ℝ := fun k => Y k.1 k.2 with hy
  set χ : Matrix p p ℝ := Matrix.single μ ν 1 with hχ
  set Q := G ⊗ₖ L with hQdef
  set N := (G * χ * G) ⊗ₖ L with hN
  have hQ : Q.PosDef := hG.kronecker hL
  have hGu := (isUnit_iff_isUnit_det _).1 hG.isUnit
  have hLu := (isUnit_iff_isUnit_det _).1 hL.isUnit
  have hQN : Q⁻¹ * N = (χ * G) ⊗ₖ (1 : Matrix d d ℝ) := by
    rw [hQdef, hN, inv_kronecker]
    rw [← mul_kronecker_mul, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hGu]
    rw [nonsing_inv_mul _ hLu]
  have hQNQ : Q⁻¹ * N * Q⁻¹ = χ ⊗ₖ L⁻¹ := by
    rw [hQN, hQdef, inv_kronecker]
    rw [← mul_kronecker_mul, mul_nonsing_inv_cancel_right _ _ hGu, Matrix.one_mul]
  have hlim : y ⬝ᵥ (Q⁻¹ * N * Q⁻¹) *ᵥ y - (Q⁻¹ * N).trace =
      (Y * L⁻¹ * Yᵀ) μ ν - Fintype.card d * G ν μ := by
    rw [hQNQ, hQN, trace_kronecker, trace_one]
    rw [hχ, trace_single_mul, hy, dotProduct_single_kronecker_mulVec]
    ring
  have hform : Continuous fun K : Matrix (p × d) (p × d) ℝ =>
      y ⬝ᵥ (K * N * K) *ᵥ y - (K * N).trace :=
    (continuous_const.dotProduct (((continuous_id.matrix_mul continuous_const).matrix_mul
      continuous_id).matrix_mulVec continuous_const)).sub
      (continuous_id.matrix_mul continuous_const).matrix_trace
  refine hlim ▸ ((hform.tendsto _).comp (tendsto_inv_smul_one_add hQ)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  have hK : (β⁻¹ • 1 + Q).PosDef := (PosDef.one.smul (inv_pos.2 hβ)).add_posSemidef hQ.posSemidef
  have e : (1 + β • Q)⁻¹ = β⁻¹ • (β⁻¹ • 1 + Q)⁻¹ := by
    refine inv_eq_right_inv ?_
    have h : 1 + β • Q = β • (β⁻¹ • 1 + Q) := by rw [smul_add, smul_inv_smul₀ hβ.ne']
    rw [h, Matrix.smul_mul, Matrix.mul_smul]
    rw [smul_smul, mul_inv_cancel₀ hβ.ne', one_smul]
    exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hK.isUnit)
  simp only [Function.comp_apply, e, Matrix.smul_mul, Matrix.mul_smul, smul_mulVec,
    dotProduct_smul, trace_smul, smul_eq_mul]
  field_simp

end KernelCorrection

section Kronecker

variable {Θ p q n₀ n₁ : Type*} [MeasurableSpace Θ] [Fintype p] [DecidableEq p] [Finite q]
  [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁] {ν : Measure Θ}
  {X : Matrix p n₀ ℝ} {X' : Matrix q n₀ ℝ} {Y : Matrix p d ℝ} {M : Θ → Matrix n₁ d ℝ}

omit [Finite q] [Fintype d] [DecidableEq p] [DecidableEq n₀] [DecidableEq n₁] [DecidableEq d] in
/-- `(X ⊗ Mᵀ) (X' ⊗ Mᵀ)ᵀ = (X X'ᵀ) ⊗ (Mᵀ M)`. -/
private lemma kronecker_transpose_mul_kronecker_transpose {r : Type*} (Z : Matrix r n₀ ℝ)
    (W : Matrix q n₀ ℝ) (N : Matrix n₁ d ℝ) :
    (Z ⊗ₖ Nᵀ) * (W ⊗ₖ Nᵀ)ᵀ = (Z * Wᵀ) ⊗ₖ (Nᵀ * N) := by
  rw [← kroneckerMap_transpose, transpose_transpose, ← mul_kronecker_mul]

omit [Fintype d] [DecidableEq d] [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁] in
/-- The design `X ⊗ Mᵀ` is measurable. -/
private lemma measurable_kroneckerDesign {r : Type*} (Z : Matrix r n₀ ℝ) (hM : Measurable M) :
    Measurable fun θ => Z ⊗ₖ (M θ)ᵀ :=
  Measurable.of_eval_matrix _ fun _ _ => measurable_const.mul hM.eval_matrix

omit [Finite q] [DecidableEq n₀] [DecidableEq n₁] in
/-- The cross Gram matrix of a Kronecker design factors through the Gram matrix of the inputs. -/
private lemma kronecker_cross_gram_eq (hG : (X * Xᵀ).PosDef) (N : Matrix n₁ d ℝ) :
    (X' ⊗ₖ Nᵀ) * (X ⊗ₖ Nᵀ)ᵀ =
      ((X' * Xᵀ * (X * Xᵀ)⁻¹) ⊗ₖ (1 : Matrix d d ℝ)) * ((X ⊗ₖ Nᵀ) * (X ⊗ₖ Nᵀ)ᵀ) := by
  rw [kronecker_transpose_mul_kronecker_transpose X' X,
    kronecker_transpose_mul_kronecker_transpose X X, ← mul_kronecker_mul, Matrix.one_mul]
  rw [nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 hG.isUnit)]

omit [Finite q] [DecidableEq n₀] [DecidableEq n₁] in
/-- The Gaussian process covariance of a Kronecker design factorizes. -/
private lemma kronecker_dualCov_apply (N : Matrix n₁ d ℝ) (a b : q × d) :
    ((X' ⊗ₖ Nᵀ) * (X' ⊗ₖ Nᵀ)ᵀ -
        ((X' * Xᵀ * (X * Xᵀ)⁻¹) ⊗ₖ (1 : Matrix d d ℝ)) * ((X ⊗ₖ Nᵀ) * (X' ⊗ₖ Nᵀ)ᵀ) :
          Matrix (q × d) (q × d) ℝ) a b =
      (X' * X'ᵀ - X' * Xᵀ * (X * Xᵀ)⁻¹ * (X * X'ᵀ)) a.1 b.1 * (Nᵀ * N) a.2 b.2 := by
  rw [kronecker_transpose_mul_kronecker_transpose X' X' N,
    kronecker_transpose_mul_kronecker_transpose X X' N, ← mul_kronecker_mul, Matrix.one_mul]
  simp only [Matrix.sub_apply, kroneckerMap_apply]
  ring

omit [Finite q] [DecidableEq p] in
/-- `(T ⊗ 1)` applied to the vectorized labels is the vectorization of `T Y`. -/
private lemma kronecker_one_mulVec_apply {r : Type*} (T : Matrix r p ℝ) (Y : Matrix p d ℝ)
    (a : r × d) :
    ((T ⊗ₖ (1 : Matrix d d ℝ)) *ᵥ fun k : p × d => Y k.1 k.2) a = (T * Y) a.1 a.2 := by
  simp [mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

omit [Finite q] [DecidableEq n₀] [DecidableEq n₁] in
/-- The evidence of a Kronecker design with positive definite output couplings is nondegenerate
and uniformly bounded. -/
private lemma ae_posDef_and_evidence_le (hG : (X * Xᵀ).PosDef) (hY : (Yᵀ * Y).PosDef)
    (hL : ∀ᵐ θ ∂ν, ((M θ)ᵀ * M θ).PosDef) :
    (∀ᵐ θ ∂ν, ((X ⊗ₖ (M θ)ᵀ) * (X ⊗ₖ (M θ)ᵀ)ᵀ).PosDef) ∧
      ∃ C, ∀ c : ℝ, 0 < c → ∀ᵐ θ ∂ν,
        (√(c • 1 + (X ⊗ₖ (M θ)ᵀ) * (X ⊗ₖ (M θ)ᵀ)ᵀ).det)⁻¹ *
          exp (-((fun k : p × d => Y k.1 k.2) ⬝ᵥ
            (c • 1 + (X ⊗ₖ (M θ)ᵀ) * (X ⊗ₖ (M θ)ᵀ)ᵀ)⁻¹ *ᵥ
              (fun k : p × d => Y k.1 k.2)) / 2) ≤ C := by
  have hAA (θ : Θ) := kronecker_transpose_mul_kronecker_transpose X X (M θ)
  obtain ⟨C, hC⟩ := exists_evidence_kronecker_le hG hY
  refine ⟨hL.mono fun θ h => hAA θ ▸ hG.kronecker h, C, fun c hc => hL.mono fun θ h => ?_⟩
  rw [hAA]
  exact hC c hc _ h.posSemidef

omit [Fintype d] [Finite q] [DecidableEq d] [DecidableEq n₀] [DecidableEq n₁] [DecidableEq p] in
/-- The prior second moment of a test output is integrable when the output coupling is. -/
private lemma integrable_kronecker_gram_diag (i : q × d)
    (hi : Integrable (fun θ => ((M θ)ᵀ * M θ) i.2 i.2) ν) :
    Integrable (fun θ => ((X' ⊗ₖ (M θ)ᵀ) * (X' ⊗ₖ (M θ)ᵀ)ᵀ) i i) ν := by
  refine (hi.const_mul ((X' * X'ᵀ) i.1 i.1)).congr (.of_forall fun θ => ?_)
  dsimp only
  rw [kronecker_transpose_mul_kronecker_transpose X' X', kroneckerMap_apply]

omit [Fintype d] [DecidableEq d] [DecidableEq n₁] in
/-- Every entry of the output coupling is integrable when its diagonal is. -/
private lemma integrable_apply_of_posSemidef [Finite d] (hM : Measurable M)
    (hL : ∀ᵐ θ ∂ν, ((M θ)ᵀ * M θ).PosSemidef) {i j : d}
    (hi : Integrable (fun θ => ((M θ)ᵀ * M θ) i i) ν)
    (hj : Integrable (fun θ => ((M θ)ᵀ * M θ) j j) ν) :
    Integrable (fun θ => ((M θ)ᵀ * M θ) i j) ν := by
  have := Fintype.ofFinite d
  have hm : Measurable fun θ => ((M θ)ᵀ * M θ) i j := by
    simp only [Matrix.mul_apply, transpose_apply]
    exact Finset.measurable_sum _ fun _ _ => hM.eval_matrix.mul hM.eval_matrix
  exact ((hi.add hj).div_const 2).mono' hm.aestronglyMeasurable
    (hL.mono fun θ h => h.abs_apply_le_add_div_two i j)

omit [DecidableEq d] [DecidableEq n₀] [DecidableEq n₁] in
/-- **The predictive mean at zero temperature** (Zavatone-Veth, (10.29)): it tends to the minimum
norm interpolator `X' Xᵀ (X Xᵀ)⁻¹ Y`, whatever the law of the later layers. -/
theorem tendsto_posteriorMean_kroneckerDesign [IsFiniteMeasure ν] (hν : ν ≠ 0)
    (hM : Measurable M) (hG : (X * Xᵀ).PosDef) (hY : (Yᵀ * Y).PosDef)
    (hL : ∀ᵐ θ ∂ν, ((M θ)ᵀ * M θ).PosDef) (a : q × d)
    (ha : Integrable (fun θ => ((M θ)ᵀ * M θ) a.2 a.2) ν) :
    Tendsto (fun β => ∫ z, ((X' ⊗ₖ (M z.1)ᵀ) *ᵥ z.2.ofLp) a
        ∂(ν.prod (stdGaussian (EuclideanSpace ℝ (n₀ × n₁)))).tilted (fun z =>
          -(β / 2) * (((fun k : p × d => Y k.1 k.2) - (X ⊗ₖ (M z.1)ᵀ) *ᵥ z.2.ofLp) ⬝ᵥ
            ((fun k : p × d => Y k.1 k.2) - (X ⊗ₖ (M z.1)ᵀ) *ᵥ z.2.ofLp))))
      atTop (𝓝 ((X' * Xᵀ * (X * Xᵀ)⁻¹ * Y) a.1 a.2)) := by
  classical
  have := Fintype.ofFinite q
  set y : p × d → ℝ := fun k => Y k.1 k.2 with hy
  set A : Θ → Matrix (p × d) (n₀ × n₁) ℝ := fun θ => X ⊗ₖ (M θ)ᵀ with hA
  set B : Θ → Matrix (q × d) (n₀ × n₁) ℝ := fun θ => X' ⊗ₖ (M θ)ᵀ with hB
  set R := (X' * Xᵀ * (X * Xᵀ)⁻¹) ⊗ₖ (1 : Matrix d d ℝ) with hR
  have hAm : Measurable A := measurable_kroneckerDesign X hM
  have hBm : Measurable B := measurable_kroneckerDesign X' hM
  have hBA (θ : Θ) : B θ * (A θ)ᵀ = R * (A θ * (A θ)ᵀ) := kronecker_cross_gram_eq hG (M θ)
  obtain ⟨hQ, C, hC⟩ := ae_posDef_and_evidence_le hG hY hL
  have hmain := tendsto_integral_tilted_evidence hν hAm hQ (y := y) hC
    (h := fun β θ => ((B θ * (A θ)ᵀ) *ᵥ ((β⁻¹ • 1 + A θ * (A θ)ᵀ)⁻¹ *ᵥ y)) a)
    (h' := fun _ => (R *ᵥ y) a) (g := fun _ => ∑ k, |R a k| * (2 * √(y ⬝ᵥ y)))
    (fun β => (measurable_dualMean hAm hBm y β⁻¹ a).aestronglyMeasurable) (integrable_const _)
    (fun β hβ => hQ.mono fun θ h => abs_dualMean_apply_le (hBA θ) h.posSemidef
      (inv_pos.2 (zero_lt_one.trans_le hβ)) y a)
    (hQ.mono fun θ h => tendsto_dualMean_apply (hBA θ) h y a)
  have hw := (integrable_and_integral_pos_limitEvidence (y := y) hν hAm hQ hC).2
  rw [integral_mul_const, mul_div_cancel_left₀ _ hw.ne', hR] at hmain
  rw [hy, kronecker_one_mulVec_apply] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  exact (integral_mulVec_tilted_prod_stdGaussian_sq_residual hAm hBm y hβ
    (integrable_kronecker_gram_diag a ha)).symm

omit [DecidableEq n₀] [DecidableEq n₁] in
/-- **The predictive second moments at zero temperature** (Zavatone-Veth, (10.30)): they tend to
those of the minimum norm interpolator plus the Gaussian process posterior covariance
`X' X'ᵀ - X' Xᵀ (X Xᵀ)⁻¹ X X'ᵀ` times the average output coupling `E L`, `L = Mᵀ M`, under the
density `det (L) ^ (-p / 2) exp (-tr (Yᵀ (X Xᵀ)⁻¹ Y L⁻¹) / 2)` against `ν` of (10.31). -/
theorem tendsto_posteriorSecondMoment_kroneckerDesign [IsFiniteMeasure ν] (hν : ν ≠ 0)
    (hM : Measurable M) (hG : (X * Xᵀ).PosDef) (hY : (Yᵀ * Y).PosDef)
    (hL : ∀ᵐ θ ∂ν, ((M θ)ᵀ * M θ).PosDef) (a b : q × d)
    (ha : Integrable (fun θ => ((M θ)ᵀ * M θ) a.2 a.2) ν)
    (hb : Integrable (fun θ => ((M θ)ᵀ * M θ) b.2 b.2) ν) :
    Tendsto (fun β => ∫ z, ((X' ⊗ₖ (M z.1)ᵀ) *ᵥ z.2.ofLp) a * ((X' ⊗ₖ (M z.1)ᵀ) *ᵥ z.2.ofLp) b
        ∂(ν.prod (stdGaussian (EuclideanSpace ℝ (n₀ × n₁)))).tilted (fun z =>
          -(β / 2) * (((fun k : p × d => Y k.1 k.2) - (X ⊗ₖ (M z.1)ᵀ) *ᵥ z.2.ofLp) ⬝ᵥ
            ((fun k : p × d => Y k.1 k.2) - (X ⊗ₖ (M z.1)ᵀ) *ᵥ z.2.ofLp))))
      atTop (𝓝 ((X' * Xᵀ * (X * Xᵀ)⁻¹ * Y) a.1 a.2 * (X' * Xᵀ * (X * Xᵀ)⁻¹ * Y) b.1 b.2 +
        (X' * X'ᵀ - X' * Xᵀ * (X * Xᵀ)⁻¹ * (X * X'ᵀ)) a.1 b.1 *
          ((∫ θ, (√((X * Xᵀ) ⊗ₖ ((M θ)ᵀ * M θ)).det)⁻¹ *
              exp (-((fun k : p × d => Y k.1 k.2) ⬝ᵥ ((X * Xᵀ) ⊗ₖ ((M θ)ᵀ * M θ))⁻¹ *ᵥ
                (fun k : p × d => Y k.1 k.2)) / 2) * ((M θ)ᵀ * M θ) a.2 b.2 ∂ν) /
            ∫ θ, (√((X * Xᵀ) ⊗ₖ ((M θ)ᵀ * M θ)).det)⁻¹ *
              exp (-((fun k : p × d => Y k.1 k.2) ⬝ᵥ ((X * Xᵀ) ⊗ₖ ((M θ)ᵀ * M θ))⁻¹ *ᵥ
                (fun k : p × d => Y k.1 k.2)) / 2) ∂ν))) := by
  classical
  have := Fintype.ofFinite q
  set y : p × d → ℝ := fun k => Y k.1 k.2 with hy
  set A : Θ → Matrix (p × d) (n₀ × n₁) ℝ := fun θ => X ⊗ₖ (M θ)ᵀ with hA
  set B : Θ → Matrix (q × d) (n₀ × n₁) ℝ := fun θ => X' ⊗ₖ (M θ)ᵀ with hB
  set T := X' * Xᵀ * (X * Xᵀ)⁻¹ with hT
  set R := T ⊗ₖ (1 : Matrix d d ℝ) with hR
  have hAm : Measurable A := measurable_kroneckerDesign X hM
  have hBm : Measurable B := measurable_kroneckerDesign X' hM
  have hAA (θ : Θ) : A θ * (A θ)ᵀ = (X * Xᵀ) ⊗ₖ ((M θ)ᵀ * M θ) :=
    kronecker_transpose_mul_kronecker_transpose X X (M θ)
  have hBA (θ : Θ) : B θ * (A θ)ᵀ = R * (A θ * (A θ)ᵀ) := kronecker_cross_gram_eq hG (M θ)
  obtain ⟨hQ, C, hC⟩ := ae_posDef_and_evidence_le hG hY hL
  have haa := integrable_kronecker_gram_diag (X' := X') a ha
  have hbb := integrable_kronecker_gram_diag (X' := X') b hb
  set μ : ℝ → Θ → q × d → ℝ := fun β θ =>
    (B θ * (A θ)ᵀ) *ᵥ ((β⁻¹ • 1 + A θ * (A θ)ᵀ)⁻¹ *ᵥ y) with hμ
  set Cv : ℝ → Θ → Matrix (q × d) (q × d) ℝ := fun β θ =>
    B θ * (B θ)ᵀ - B θ * (A θ)ᵀ * (β⁻¹ • 1 + A θ * (A θ)ᵀ)⁻¹ * (A θ * (B θ)ᵀ) with hCv
  have hmain := tendsto_integral_tilted_evidence hν hAm hQ (y := y) hC
    (h := fun β θ => Cv β θ a b + μ β θ a * μ β θ b)
    (h' := fun θ => (X' * X'ᵀ - T * (X * X'ᵀ)) a.1 b.1 * ((M θ)ᵀ * M θ) a.2 b.2 + (T * Y) a.1 a.2
      * (T * Y) b.1 b.2)
    (g := fun θ => ((B θ * (B θ)ᵀ) a a + (B θ * (B θ)ᵀ) b b) / 2 +
      (∑ k, |R a k| * (2 * √(y ⬝ᵥ y))) * ∑ k, |R b k| * (2 * √(y ⬝ᵥ y)))
    (fun β => ((measurable_dualCov hAm hBm β⁻¹ a b).add ((measurable_dualMean hAm hBm y β⁻¹ a).mul
      (measurable_dualMean hAm hBm y β⁻¹ b))).aestronglyMeasurable)
    (((haa.add hbb).div_const 2).add (integrable_const _))
    (fun β hβ => hQ.mono fun θ h =>
      abs_dualSecond_apply_le (hBA θ) h.posSemidef (zero_lt_one.trans_le hβ) y a b)
    (hQ.mono fun θ h => by
      rw [← kronecker_dualCov_apply (X := X) (X' := X') (M θ) a b,
        ← kronecker_one_mulVec_apply T Y a, ← kronecker_one_mulVec_apply T Y b]
      exact tendsto_dualSecond_apply (hBA θ) h y a b)
  have hw := integrable_and_integral_pos_limitEvidence (y := y) hν hAm hQ hC
  have hLint : Integrable (fun θ => ((M θ)ᵀ * M θ) a.2 b.2) ν :=
    integrable_apply_of_posSemidef hM (hL.mono fun _ h => h.posSemidef) ha hb
  have hwL : Integrable (fun θ => (√(A θ * (A θ)ᵀ).det)⁻¹ *
      exp (-(y ⬝ᵥ (A θ * (A θ)ᵀ)⁻¹ *ᵥ y) / 2) * ((M θ)ᵀ * M θ) a.2 b.2) ν := by
    refine hLint.bdd_mul (c := C) hw.1.aestronglyMeasurable ?_
    filter_upwards [ae_limitEvidence_le hQ hC] with θ h
    rwa [Real.norm_of_nonneg (by positivity)]
  rw [integral_mul_add_div_integral hw.1 hwL hw.2.ne'] at hmain
  simp only [hAA] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  refine Eq.symm ((integral_mulVec_mul_mulVec_tilted_prod_stdGaussian_sq_residual hAm hBm y hβ
    haa hbb).trans ?_)
  simp only [← hAA]
  exact integral_congr_ae (.of_forall fun θ => add_mul_vecMulVec_sub_mul_apply _ _ _ _ a b)

end Kronecker

end ProbabilityTheory

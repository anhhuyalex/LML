/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.MeasureTheory.Measure.Tilted
public import TauCeti.Probability.Distributions.Wishart.Congruence
public import TauCeti.MeasureTheory.Measure.Tilted
public import TauCeti.Probability.Distributions.Wishart.Agreement
public import LeanMachineLearning.ForMathlib.Analysis.Matrix.LogDetTraceMinimizer
import TauCeti.Analysis.Matrix.PosDef.Measurable
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef

/-!
# The matrix generalized inverse Gaussian law as a tilted Wishart law

A Wishart law is an exponential tilt of Lebesgue measure on the positive definite cone. So a
further tilt by `det L ^ (-q / 2) exp (-tr (B L⁻¹) / 2)`, which is the evidence of a Gaussian
linear model at zero noise, gives the matrix generalized inverse Gaussian density.

## Main results

* `TauCeti.Probability.nonsingularWishartMeasure_eq_tilted`: the Wishart law as a tilt.
* `ProbabilityTheory.tilted_nonsingularWishartMeasure_evidence`: the zero temperature law of the
  output coupling of a two layer linear network.
* `ProbabilityTheory.tendsto_integral_tilted_nonsingularWishartMeasure_evidence`: that law
  concentrates as the width grows.

## References

* J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*,
  PhD thesis, Harvard University, 2024, equations (10.32), (10.33).
-/

public section

open Filter Topology MeasureTheory Matrix Real TauCeti TauCeti.Probability
open scoped Kronecker

namespace TauCeti.Probability

variable {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} {n : ℝ}

/-- **The Wishart law is a tilt of Lebesgue measure** on the positive definite cone. -/
theorem nonsingularWishartMeasure_eq_tilted (hS : S.PosDef) (hn : (p : ℝ) - 1 < n) :
    nonsingularWishartMeasure n S =
      ((symmetricLebesgue p).restrict {A | (A : Matrix (Fin p) (Fin p) ℝ).PosDef}).tilted
          (fun A => (n - p - 1) / 2 * log (A : Matrix (Fin p) (Fin p) ℝ).det -
            (S⁻¹ * (A : Matrix (Fin p) (Fin p) ℝ)).trace / 2) ∧
      Integrable (fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) =>
        exp ((n - p - 1) / 2 * log (A : Matrix (Fin p) (Fin p) ℝ).det -
          (S⁻¹ * (A : Matrix (Fin p) (Fin p) ℝ)).trace / 2))
        ((symmetricLebesgue p).restrict {A | (A : Matrix (Fin p) (Fin p) ℝ).PosDef}) := by
  set P : Set (selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :=
    {A | (A : Matrix (Fin p) (Fin p) ℝ).PosDef} with hP
  set ρ := (symmetricLebesgue p).restrict P with hρ
  set g : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) → ℝ := fun A =>
    (n - p - 1) / 2 * log (A : Matrix (Fin p) (Fin p) ℝ).det -
      (S⁻¹ * (A : Matrix (Fin p) (Fin p) ℝ)).trace / 2 with hg
  set K : ℝ := (2 : ℝ) ^ (n * (p : ℝ) / 2) * S.det ^ (n / 2) * multivariateGamma p (n / 2) with hK
  have := isProbabilityMeasure_nonsingularWishartMeasure hS hn
  have hW : nonsingularWishartMeasure n S = (symmetricLebesgue p).withDensity
      (nonsingularWishartPDF n S) := nonsingularWishartMeasure_of_posDef hS hn
  have hsupp : (nonsingularWishartPDF n S).support ⊆ P := fun A hA => by
    by_contra h
    exact hA (nonsingularWishartPDF_of_not_posDef n S h)
  have hPm : MeasurableSet P := by
    have e : P = (nonsingularWishartPDF n S).support := by
      refine Set.Subset.antisymm (fun A hA => ?_) hsupp
      exact ((nonsingularWishartPDF_pos_iff hS hn).2 hA).ne'
    rw [e]
    exact measurableSet_support (measurable_nonsingularWishartPDF n S)
  have hρd : nonsingularWishartMeasure n S = ρ.withDensity (nonsingularWishartPDF n S) := by
    rw [hW, hρ, ← withDensity_indicator hPm, Set.indicator_eq_self.2 hsupp]
  have hK0 : 0 < K := by
    have h1 := multivariateGamma_pos (p := p) (a := n / 2) (by linarith)
    have h2 := hS.det_pos
    positivity
  have hpdf : ∀ᵐ A ∂ρ, nonsingularWishartPDF n S A = ENNReal.ofReal (K⁻¹ * exp (g A)) := by
    refine (ae_restrict_iff' hPm).2 (.of_forall fun A hA => ?_)
    have hdet : 0 < (A : Matrix (Fin p) (Fin p) ℝ).det := PosDef.det_pos hA
    rw [nonsingularWishartPDF_of_posDef n S hA, inv_mul_eq_div, hg]
    rw [hK, rpow_def_of_pos hdet, ← exp_add]
    congr 3
    ring
  have hgm : Measurable g := by
    have hc : Measurable fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) =>
        (A : Matrix (Fin p) (Fin p) ℝ) := measurable_subtypeVal
    have h1 : Continuous fun M : Matrix (Fin p) (Fin p) ℝ => M.det := continuous_id.matrix_det
    have h2 : Continuous fun M : Matrix (Fin p) (Fin p) ℝ => (S⁻¹ * M).trace :=
      (continuous_const.matrix_mul continuous_id).matrix_trace
    exact ((h1.measurable.comp hc).log.const_mul _).sub ((h2.measurable.comp hc).div_const 2)
  have hW' : nonsingularWishartMeasure n S =
      ρ.withDensity fun A => ENNReal.ofReal (K⁻¹ * exp (g A)) :=
    hρd.trans (withDensity_congr_ae hpdf)
  have : IsProbabilityMeasure (ρ.withDensity fun A => ENNReal.ofReal (K⁻¹ * exp (g A))) :=
    hW' ▸ this
  have htilt : nonsingularWishartMeasure n S = ρ.tilted g :=
    hW'.trans (MeasureTheory.Measure.tilted_eq_withDensity_of_isProbabilityMeasure
      hgm.aemeasurable).symm
  refine ⟨htilt, by_contra fun h => ?_⟩
  rw [tilted_of_not_integrable h] at htilt
  exact IsProbabilityMeasure.ne_zero _ htilt

end TauCeti.Probability

namespace ProbabilityTheory

variable {d : ℕ} {m : Type*} [Fintype m] [DecidableEq m] {S : Matrix (Fin d) (Fin d) ℝ} {n : ℝ}

/-- **The zero temperature law of the output coupling** (Zavatone-Veth, (10.32), (10.33)): for a
Wishart prior of degree `n` and scale `S` (the thesis has `S = n⁻¹`), tilting by the rescaled
evidence of the design gives the matrix generalized inverse Gaussian density
`det L ^ ((n - p - d - 1) / 2) exp (-tr (S⁻¹ L + Yᵀ G⁻¹ Y L⁻¹) / 2)`, `p` training inputs. -/
theorem tilted_nonsingularWishartMeasure_evidence (hS : S.PosDef) (hn : (d : ℝ) - 1 < n)
    {G : Matrix m m ℝ} (hG : G.PosDef) (Y : Matrix m (Fin d) ℝ) :
    (nonsingularWishartMeasure n S).tilted (fun L =>
        log ((√(G ⊗ₖ (L : Matrix (Fin d) (Fin d) ℝ)).det)⁻¹ *
          exp (-((fun k : m × Fin d => Y k.1 k.2) ⬝ᵥ
            (G ⊗ₖ (L : Matrix (Fin d) (Fin d) ℝ))⁻¹ *ᵥ fun k => Y k.1 k.2) / 2))) =
      ((symmetricLebesgue d).restrict {L | (L : Matrix (Fin d) (Fin d) ℝ).PosDef}).tilted
        (fun L => (n - Fintype.card m - d - 1) / 2 * log (L : Matrix (Fin d) (Fin d) ℝ).det -
          ((S⁻¹ * (L : Matrix (Fin d) (Fin d) ℝ)).trace +
            (Yᵀ * G⁻¹ * Y * (L : Matrix (Fin d) (Fin d) ℝ)⁻¹).trace) / 2) := by
  obtain ⟨hW, hint⟩ := nonsingularWishartMeasure_eq_tilted hS hn
  set y : m × Fin d → ℝ := fun k => Y k.1 k.2 with hy
  set c : ℝ := log (√(G.det ^ d))⁻¹ with hc
  have hquad (L : Matrix (Fin d) (Fin d) ℝ) (hL : L.PosDef) :
      y ⬝ᵥ (G ⊗ₖ L)⁻¹ *ᵥ y = (Yᵀ * G⁻¹ * Y * L⁻¹).trace := by
    have hLT : (L⁻¹)ᵀ = L⁻¹ := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact hL.inv.isHermitian
    have hGT : (G⁻¹)ᵀ = G⁻¹ := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact hG.inv.isHermitian
    have e : y = vec Yᵀ := rfl
    rw [e, inv_kronecker, kronecker_mulVec_vec, vec_dotProduct_vec]
    rw [transpose_transpose, hGT, trace_mul_comm Y]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm L⁻¹]
    simp only [Matrix.mul_assoc]
  set e : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) → ℝ := fun L =>
    -(Fintype.card m : ℝ) / 2 * log (L : Matrix (Fin d) (Fin d) ℝ).det -
      (Yᵀ * G⁻¹ * Y * (L : Matrix (Fin d) (Fin d) ℝ)⁻¹).trace / 2 with he
  have hae : (fun L : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) =>
      log ((√(G ⊗ₖ (L : Matrix (Fin d) (Fin d) ℝ)).det)⁻¹ *
        exp (-(y ⬝ᵥ (G ⊗ₖ (L : Matrix (Fin d) (Fin d) ℝ))⁻¹ *ᵥ y) / 2)))
      =ᵐ[nonsingularWishartMeasure n S] fun L => c + e L := by
    refine (ae_posDef_nonsingularWishartMeasure n S).mono fun L hL => ?_
    have hGd := hG.det_pos
    have hLd := PosDef.det_pos hL
    have h1 : 0 < √(G.det ^ d) := sqrt_pos.2 (pow_pos hGd _)
    have h2 : 0 < √((L : Matrix (Fin d) (Fin d) ℝ).det ^ Fintype.card m) :=
      sqrt_pos.2 (pow_pos hLd _)
    dsimp only
    rw [hquad _ hL, det_kronecker, Fintype.card_fin, sqrt_mul (pow_nonneg hGd.le _)]
    rw [_root_.mul_inv,
      log_mul (mul_ne_zero (inv_ne_zero h1.ne') (inv_ne_zero h2.ne')) (exp_ne_zero _),
      log_mul (inv_ne_zero h1.ne') (inv_ne_zero h2.ne'), log_exp]
    rw [log_inv (√(_ ^ Fintype.card m)), log_sqrt (pow_nonneg hLd.le _), log_pow, hc]
    rw [he]
    ring
  rw [tilted_congr hae]
  have hconst : (nonsingularWishartMeasure n S).tilted (fun L => c + e L) =
      (nonsingularWishartMeasure n S).tilted e := by
    have := isProbabilityMeasure_nonsingularWishartMeasure hS hn
    simp only [add_comm c]
    exact MeasureTheory.Measure.tilted_add_const _ e c
  rw [hconst, hW, tilted_tilted hint]
  refine tilted_congr (.of_forall fun L => ?_)
  simp only [Pi.add_apply, he]
  ring

/-- The finite width law of `tilted_nonsingularWishartMeasure_evidence`, with scale `n⁻¹`,
written as a Boltzmann measure at inverse temperature `n / 2`. -/
private theorem integral_tilted_trace_sub_log_det_eq {n : ℝ} (hn0 : 0 < n) (hn : (d : ℝ) < n)
    {p : ℕ} {G : Matrix (Fin p) (Fin p) ℝ} (hG : G.PosDef) (Y : Matrix (Fin p) (Fin d) ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Matrix (Fin d) (Fin d) ℝ → E) :
    ∫ M, g M ∂(((symmetricLebesgue d).restrict
        {A | (A : Matrix (Fin d) (Fin d) ℝ).PosDef}).map Subtype.val).tilted
          (fun M => -(n / 2 * (1 * M.trace + (n⁻¹ • (Yᵀ * G⁻¹ * Y) * M⁻¹).trace -
            (n - p - d - 1) / n * log M.det))) =
      ∫ A, g (A : Matrix (Fin d) (Fin d) ℝ) ∂(nonsingularWishartMeasure n
        (n⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))).tilted
        (fun A => log ((√(G ⊗ₖ (A : Matrix (Fin d) (Fin d) ℝ)).det)⁻¹ *
          exp (-((fun k : Fin p × Fin d => Y k.1 k.2) ⬝ᵥ
            (G ⊗ₖ (A : Matrix (Fin d) (Fin d) ℝ))⁻¹ *ᵥ fun k => Y k.1 k.2) / 2))) := by
  have hS : (n⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := PosDef.one.smul (inv_pos.2 hn0)
  have hSi : (n⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = n • 1 := by
    refine inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]
    rw [smul_smul, inv_mul_cancel₀ hn0.ne', one_smul]
  have hs : MeasurableSet (selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) :
      Set (Matrix (Fin d) (Fin d) ℝ)) :=
    (Submodule.isClosed_of_finiteDimensional _).measurableSet
  have he (A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :
      -(n / 2 * (1 * (A : Matrix (Fin d) (Fin d) ℝ).trace +
        (n⁻¹ • (Yᵀ * G⁻¹ * Y) * (A : Matrix (Fin d) (Fin d) ℝ)⁻¹).trace -
          (n - p - d - 1) / n * log (A : Matrix (Fin d) (Fin d) ℝ).det)) =
      (n - Fintype.card (Fin p) - d - 1) / 2 * log (A : Matrix (Fin d) (Fin d) ℝ).det -
        (((n⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ * (A : Matrix (Fin d) (Fin d) ℝ)).trace +
          (Yᵀ * G⁻¹ * Y * (A : Matrix (Fin d) (Fin d) ℝ)⁻¹).trace) / 2 := by
    rw [hSi, Fintype.card_fin]
    simp only [Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul]
    field_simp
    ring
  have hm : Measurable fun M : Matrix (Fin d) (Fin d) ℝ => -(n / 2 * (1 * M.trace +
      (n⁻¹ • (Yᵀ * G⁻¹ * Y) * M⁻¹).trace - (n - p - d - 1) / n * log M.det)) :=
    ((measurable_trace_sub_log_det _ _ _).const_mul (n / 2)).neg
  have hval : MeasurableEmbedding (Subtype.val :
      selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) → Matrix (Fin d) (Fin d) ℝ) :=
    MeasurableEmbedding.subtypeVal hs
  rw [tilted_nonsingularWishartMeasure_evidence hS (by linarith) hG Y,
    ← MeasureTheory.Measure.map_tilted _ measurable_subtypeVal hm]
  refine (hval.integral_map g).trans ?_
  exact congrArg (fun ρ : Measure (selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) =>
    ∫ A, g (A : Matrix (Fin d) (Fin d) ℝ) ∂ρ)
    (tilted_congr (.of_forall he))

/-- The exponent `-β₀ (tr M + tr (C M⁻¹) - a log det M)` of the matrix generalized inverse
Gaussian density is integrable on the positive definite cone when `-1 < β₀ a`. -/
private theorem integrable_exp_neg_trace_sub_log_det {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.PosSemidef) {a β₀ : ℝ} (hβ0 : 0 < β₀) (hβa : -1 < β₀ * a) :
    Integrable (fun L : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) =>
      Real.exp (-(β₀ * (1 * (L : Matrix (Fin d) (Fin d) ℝ).trace +
        (C * (L : Matrix (Fin d) (Fin d) ℝ)⁻¹).trace -
          a * log (L : Matrix (Fin d) (Fin d) ℝ).det))))
      ((symmetricLebesgue d).restrict {L | (L : Matrix (Fin d) (Fin d) ℝ).PosDef}) := by
  have hS : ((2 * β₀)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    PosDef.one.smul (by positivity)
  have hSi : ((2 * β₀)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = (2 * β₀) • 1 := by
    refine inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]
    rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  have hn : (d : ℝ) - 1 < 2 * (β₀ * a) + d + 1 := by linarith only [hβa]
  have h := (nonsingularWishartMeasure_eq_tilted hS hn).2
  refine h.mono' ?_ ?_
  · have hc : Measurable fun L : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) =>
        (L : Matrix (Fin d) (Fin d) ℝ) := measurable_subtypeVal
    exact
      ((measurable_trace_sub_log_det C a 1).comp hc |>.const_mul β₀).neg.exp.aestronglyMeasurable
  have hPm : MeasurableSet {L : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) |
      (L : Matrix (Fin d) (Fin d) ℝ).PosDef} := measurableSet_setOf_posDef_selfAdjoint
  refine (ae_restrict_iff' hPm).2 (.of_forall fun L hL => ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le, hSi]
  refine exp_le_exp.2 ?_
  have htr : 0 ≤ (C * (L : Matrix (Fin d) (Fin d) ℝ)⁻¹).trace :=
    hC.trace_mul_nonneg (PosDef.inv hL).posSemidef
  rw [Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul]
  have := mul_nonneg hβ0.le htr
  linear_combination this

/-- The Lebesgue measure of the positive definite cone, seen in all matrices, has every positive
definite matrix in its support. -/
private theorem mem_support_map_symmetricLebesgue {L : Matrix (Fin d) (Fin d) ℝ} (hL : L.PosDef) :
    L ∈ (((symmetricLebesgue d).restrict
      {A | (A : Matrix (Fin d) (Fin d) ℝ).PosDef}).map Subtype.val).support := by
  refine (Measure.mem_support_iff_forall L).2 fun U hU => ?_
  obtain ⟨V, hVU, hVo, hLV⟩ := mem_nhds_iff.1 hU
  set P : Set (selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :=
    {A | (A : Matrix (Fin d) (Fin d) ℝ).PosDef} with hP
  have ho : IsOpen (Subtype.val ⁻¹' V ∩ P) :=
    (hVo.preimage continuous_subtypeVal).inter (isOpen_setOfPred_posDef_selfAdjoint_submodule)
  have hL' : L ∈ selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) := hL.isHermitian
  have hpos := ho.measure_pos (symmetricLebesgue d) ⟨⟨L, hL'⟩, hLV, hL⟩
  refine hpos.trans_le ?_
  rw [← Measure.restrict_eq_self _ (Set.inter_subset_right (s := Subtype.val ⁻¹' V) (t := P))]
  exact (measure_mono (t := Subtype.val ⁻¹' U)
    (fun A (hA : A ∈ Subtype.val ⁻¹' V ∩ P) => hVU hA.1)).trans
    (Measure.le_map_apply measurable_subtypeVal.aemeasurable U)

/-- **The output coupling of a wide two layer linear network concentrates** (Zavatone-Veth,
Section 10.5): at widths `n → ∞`, with `p` training inputs such that `p / n → α` and
`Yᵀ G⁻¹ Y / n → C` positive definite, the zero temperature posterior averages of an observable of
linear growth in `tr L + tr L⁻¹`, such as `L` and `L⁻¹`, tend to its value at the positive
  definite solution of `L² - (1 - α) L = C`. -/
theorem tendsto_integral_tilted_nonsingularWishartMeasure_evidence {ι : Type*} {l : Filter ι}
    {w p : ι → ℕ} {α : ℝ} {G : ∀ q, Matrix (Fin (p q)) (Fin (p q)) ℝ}
    {Y : ∀ q, Matrix (Fin (p q)) (Fin d) ℝ} {C L : Matrix (Fin d) (Fin d) ℝ}
    (hw : Tendsto (fun q => (w q : ℝ)) l atTop)
    (hp : Tendsto (fun q => (p q : ℝ) / w q) l (𝓝 α)) (hG : ∀ q, (G q).PosDef)
    (hGY : Tendsto (fun q => (w q : ℝ)⁻¹ • ((Y q)ᵀ * (G q)⁻¹ * Y q)) l (𝓝 C))
    (hC : C.PosDef) (hL : L.PosDef) (hLC : L * L - (1 - α) • L = C)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : Matrix (Fin d) (Fin d) ℝ → E} (hg : ContinuousAt g L) (hgm : StronglyMeasurable g)
    {B : ℝ} (hgB : ∀ M : Matrix (Fin d) (Fin d) ℝ, M.PosDef →
      ‖g M‖ ≤ B * (1 + M.trace + (M⁻¹).trace)) :
    Tendsto (fun q => ∫ A, g (A : Matrix (Fin d) (Fin d) ℝ) ∂(nonsingularWishartMeasure (w q)
      ((w q : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))).tilted
      (fun A => log ((√(G q ⊗ₖ (A : Matrix (Fin d) (Fin d) ℝ)).det)⁻¹ *
        exp (-((fun k : Fin (p q) × Fin d => Y q k.1 k.2) ⬝ᵥ
          (G q ⊗ₖ (A : Matrix (Fin d) (Fin d) ℝ))⁻¹ *ᵥ fun k => Y q k.1 k.2) / 2))))
      l (𝓝 (g L)) := by
  set ν := (symmetricLebesgue d).restrict {A | (A : Matrix (Fin d) (Fin d) ℝ).PosDef} with hν
  set μ := ν.map Subtype.val with hμdef
  have hs : MeasurableSet (selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) :
      Set (Matrix (Fin d) (Fin d) ℝ)) :=
    (Submodule.isClosed_of_finiteDimensional _).measurableSet
  have hval : MeasurableEmbedding (Subtype.val :
      selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) → Matrix (Fin d) (Fin d) ℝ) :=
    MeasurableEmbedding.subtypeVal hs
  have hμ : ∀ᵐ M ∂μ, M.PosDef := by
    rw [hμdef, hval.ae_map_iff]
    exact ae_restrict_mem (measurableSet_setOf_posDef_selfAdjoint)
  set β₀ : ℝ := (4 * (|1 - α| + 1))⁻¹ with hβ₀
  have hβ0 : 0 < β₀ := by positivity
  have hβa : |β₀ * (1 - α)| < 1 / 2 := by
    rw [abs_mul, abs_of_pos hβ0, hβ₀, inv_mul_lt_iff₀ (by positivity)]
    linarith only [abs_nonneg (1 - α)]
  have hi (β : ℝ) (hβ : 0 < β) (hβ' : -1 < β * (1 - α)) : Integrable (fun M =>
      Real.exp (-(β * (1 * M.trace + (C * M⁻¹).trace - (1 - α) * log M.det)))) μ := by
    rw [hμdef, hval.integrable_map_iff]
    exact integrable_exp_neg_trace_sub_log_det hC.posSemidef hβ hβ'
  have h2 := hi (2 * β₀) (by positivity) (by linarith only [(abs_lt.1 hβa).1])
  have hg2 := integrable_exp_neg_trace_sub_log_det_smul hμ one_pos hC (1 - α) hβ0
    (hi β₀ hβ0 (by linarith only [(abs_lt.1 hβa).1])) h2 hgm.aestronglyMeasurable
    (hμ.mono hgB)
  have haq : Tendsto (fun q => ((w q : ℝ) - p q - d - 1) / w q) l (𝓝 (1 - α)) := by
    have hinv : Tendsto (fun q => (w q : ℝ)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hw
    have h := (hp.const_sub 1).sub (hinv.const_mul ((d : ℝ) + 1))
    rw [mul_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hw.eventually_gt_atTop 0] with q hq
    field_simp
    ring
  have h := tendsto_integral_tilted_trace_sub_log_det_of_tendsto (μ := μ) (C := C) (b := 1)
    (a := 1 - α) hμ one_pos hC hL (by rwa [one_smul]) (mem_support_map_symmetricLebesgue hL)
    (bq := fun _ => 1) tendsto_const_nhds hGY haq (hw.atTop_div_const two_pos) hg h2 hg2
  refine h.congr' ?_
  filter_upwards [hw.eventually_gt_atTop (d : ℝ), hw.eventually_gt_atTop 0] with q hqd hq0
  exact integral_tilted_trace_sub_log_det_eq hq0 hqd (hG q) (Y q) g

end ProbabilityTheory

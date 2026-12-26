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

/-!
# The matrix generalized inverse Gaussian law as a tilted Wishart law

A Wishart law is an exponential tilt of Lebesgue measure on the positive definite cone. So a
further tilt by `det L ^ (-q / 2) exp (-tr (B L⁻¹) / 2)`, which is the evidence of a Gaussian
linear model at zero noise, gives the matrix generalized inverse Gaussian density.

## Main results

* `TauCeti.Probability.nonsingularWishartMeasure_eq_tilted`: the Wishart law as a tilt.
* `ProbabilityTheory.tilted_nonsingularWishartMeasure_evidence`: the zero temperature law of the
  output coupling of a two layer linear network.

## References

* J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*,
  PhD thesis, Harvard University, 2024, equations (10.32), (10.33).
-/

public section

open MeasureTheory Matrix Real TauCeti TauCeti.Probability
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
    have h := nonsingularWishartMeasure_compl_posDef n S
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

end ProbabilityTheory

/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
public import TauCeti.InformationTheory.KullbackLeibler.Gaussian
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Moments

/-!
# The Kullback-Leibler divergence between two nondegenerate Gaussian laws

`KL(N(a, C) ‖ N(b, S)) = (tr (S⁻¹ C) + ⟪a - b, S⁻¹ (a - b)⟫ - d - log (det C / det S)) / 2` for
positive definite `C` and `S`. This is the classical formula (see e.g. C. M. Bishop, *Pattern
Recognition and Machine Learning*, 2006, Exercise 2.13 / Eq. (1.113) in one dimension). Tau Ceti
has the isotropic case `TauCeti.klDiv_multivariateGaussian`.

## Main results

* `ProbabilityTheory.klDiv_multivariateGaussian_of_posDef`
* `ProbabilityTheory.klDiv_multivariateGaussian_one_sub_mul`: for centred laws with covariances
  `(1 - E) S` and `S`, the divergence is `-(tr E + log det (1 - E)) / 2`, which no longer involves
  `S` explicitly. This is the relaxation of a linear Langevin sampler towards its stationary law,
  Eqs. (H.99) and (H.114) of J. A. Zavatone-Veth's PhD thesis (Harvard, 2024).
-/

public section

open MeasureTheory InformationTheory Matrix Real
open TauCeti TauCeti.Probability
open scoped RealInnerProductSpace

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma integrable_inner_toEuclideanLin_sub_and_integral {C : Matrix ι ι ℝ}
    (hC : C.PosSemidef) (a b : EuclideanSpace ℝ ι) {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    Integrable (fun x => ⟪x - b, M.toEuclideanLin (x - b)⟫) (multivariateGaussian a C) ∧
      ∫ x, ⟪x - b, M.toEuclideanLin (x - b)⟫ ∂multivariateGaussian a C
        = (M * C).trace + ⟪a - b, M.toEuclideanLin (a - b)⟫ := by
  set μ := multivariateGaussian a C
  set L := M.toEuclideanLin.toContinuousLinearMap with hL
  have hsym : ∀ u v : EuclideanSpace ℝ ι, ⟪u, L v⟫ = ⟪v, L u⟫ := fun u v => by
    have h : M.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr (by
      simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hM.eq)
    simp only [hL, LinearMap.coe_toContinuousLinearMap']
    rw [← h u v, real_inner_comm]
  have hx : MemLp (fun x : EuclideanSpace ℝ ι => x - a) 2 μ :=
    IsGaussian.memLp_two_id.sub (memLp_const a)
  have h1 : Integrable (fun x => ⟪x - a, L (x - a)⟫) μ :=
    (hx.norm.integrable_sq.const_mul ‖L‖).mono'
      (hx.aestronglyMeasurable.inner (L.comp_memLp' hx).aestronglyMeasurable)
      (ae_of_all _ fun x => (norm_inner_le_norm _ _).trans <| by
        rw [sq, mul_left_comm]
        gcongr
        exact L.le_opNorm _)
  have h2 : Integrable (fun x => 2 * ⟪x - a, L (a - b)⟫) μ :=
    ((hx.integrable (by norm_num)).inner_const _).const_mul 2
  have hsplit : (fun x => ⟪x - b, L (x - b)⟫)
      = fun x => ⟪x - a, L (x - a)⟫ + 2 * ⟪x - a, L (a - b)⟫ + ⟪a - b, L (a - b)⟫ := by
    funext x
    rw [show x - b = (x - a) + (a - b) by abel, map_add, inner_add_left, inner_add_right,
      inner_add_right, hsym (a - b) (x - a)]
    ring
  have h0 : ∫ x, ⟪x - a, L (a - b)⟫ ∂μ = 0 := by
    simp_rw [real_inner_comm (L (a - b))]
    rw [integral_inner (hx.integrable (by norm_num)), integral_sub
      (f := fun x => x) IsGaussian.integrable_id (integrable_const a),
      integral_id_multivariateGaussian]
    simp
  change Integrable (fun x => ⟪x - b, L (x - b)⟫) μ ∧ ∫ x, ⟪x - b, L (x - b)⟫ ∂μ = _
  rw [hsplit]
  refine ⟨(h1.add h2).add (integrable_const _), ?_⟩
  rw [integral_add (h1.fun_add h2) (integrable_const _), integral_add h1 h2, integral_const_mul, h0,
    show ∫ x, ⟪x - a, L (x - a)⟫ ∂μ = (M * C).trace from
      integral_inner_toEuclideanLin_sub_multivariateGaussian a hC M]
  simp [hL]

/-- **The Kullback-Leibler divergence between two nondegenerate Gaussian laws.** -/
theorem klDiv_multivariateGaussian_of_posDef {C S : Matrix ι ι ℝ} (hC : C.PosDef) (hS : S.PosDef)
    (a b : EuclideanSpace ℝ ι) :
    klDiv (multivariateGaussian a C) (multivariateGaussian b S)
      = ENNReal.ofReal (((S⁻¹ * C).trace + ⟪a - b, S⁻¹.toEuclideanLin (a - b)⟫
          - Fintype.card ι - log (C.det / S.det)) / 2) := by
  set μ := multivariateGaussian a C
  set ν := multivariateGaussian b S
  have hμ := multivariateGaussian_absolutelyContinuous hC a
  have hμν : μ ≪ ν := multivariateGaussian_absolutelyContinuous_multivariateGaussian hC hS a b
  have hdens : ∀ (m : EuclideanSpace ℝ ι) {T : Matrix ι ι ℝ}, T.PosDef →
      llr (multivariateGaussian m T) volume =ᵐ[volume] fun x =>
        log ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2)) - log T.det / 2
          - ⟪x - m, T⁻¹.toEuclideanLin (x - m)⟫ / 2 := fun m T hT => by
    filter_upwards [rnDeriv_multivariateGaussian hT m] with x hx
    have hdet := hT.det_pos
    have hpos : 0 ≤ multivariateGaussianPDFReal m T x := by
      rw [multivariateGaussianPDFReal_def]; positivity
    rw [llr_def]
    dsimp only
    rw [hx, multivariateGaussianPDF_def, ENNReal.toReal_ofReal hpos,
      multivariateGaussianPDFReal_def, log_mul (by positivity) (exp_pos _).ne',
      log_mul (by positivity) (by positivity), log_rpow hdet, log_exp]
    ring
  have hsymm : ∀ {T : Matrix ι ι ℝ}, T.PosDef → (T⁻¹).IsSymm := fun hT => by
    have h := hT.inv.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hllr : llr μ ν =ᵐ[μ] fun x => (log S.det - log C.det) / 2
      + (⟪x - b, S⁻¹.toEuclideanLin (x - b)⟫ - ⟪x - a, C⁻¹.toEuclideanLin (x - a)⟫) / 2 := by
    filter_upwards [llr_add_llr hμν hμ,
      hμ.ae_le (hdens a hC), hμ.ae_le (hdens b hS)] with x hx h1 h2
    rw [Pi.add_apply, h1, h2] at hx
    linear_combination hx
  obtain ⟨hib, hIb⟩ := integrable_inner_toEuclideanLin_sub_and_integral hC.posSemidef a b (hsymm hS)
  obtain ⟨hia, hIa⟩ := integrable_inner_toEuclideanLin_sub_and_integral hC.posSemidef a a (hsymm hC)
  have hquad := (hib.sub hia).div_const 2
  have hint : Integrable (llr μ ν) μ :=
    (integrable_congr hllr).mpr ((integrable_const _).add hquad)
  rw [← ENNReal.ofReal_toReal (klDiv_ne_top hμν hint), toReal_klDiv hμν hint,
    integral_congr_ae hllr, integral_add (integrable_const _) (by exact hquad), integral_div,
    integral_div,
    integral_sub hib hia, hIb, hIa, nonsing_inv_mul _ hC.det_pos.ne'.isUnit,
    log_div hC.det_pos.ne' hS.det_pos.ne']
  congr 1
  simp
  ring

/-- The divergence from `N(0, S)` of the centred Gaussian law with covariance `(1 - E) S`. -/
theorem klDiv_multivariateGaussian_one_sub_mul {E S : Matrix ι ι ℝ} (hC : ((1 - E) * S).PosDef)
    (hS : S.PosDef) :
    klDiv (multivariateGaussian 0 ((1 - E) * S)) (multivariateGaussian 0 S)
      = ENNReal.ofReal (-(E.trace + log (1 - E).det) / 2) := by
  have htr : (S⁻¹ * ((1 - E) * S)).trace = Fintype.card ι - E.trace := by
    rw [trace_mul_comm, Matrix.mul_assoc, mul_nonsing_inv _ hS.det_pos.ne'.isUnit,
      Matrix.mul_one, trace_sub, trace_one]
  have hdet : ((1 - E) * S).det / S.det = (1 - E).det := by
    rw [det_mul, mul_div_cancel_right₀ _ hS.det_pos.ne']
  rw [klDiv_multivariateGaussian_of_posDef hC hS, htr, hdet, sub_zero, map_zero, inner_zero_right]
  congr 1
  ring

end ProbabilityTheory

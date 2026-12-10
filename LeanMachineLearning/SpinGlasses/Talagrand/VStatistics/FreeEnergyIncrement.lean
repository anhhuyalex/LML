/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyBase
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.SplitDifference
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSnoc

/-! # Adding a constraint to the auxiliary V-statistics pressure (Talagrand (5.95)) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped SpinGlasses.FreeEnergyNotation

namespace SpinGlasses

private theorem pairFieldEnergy_eq_init_add {M : ℕ} (c : ℝ) {u : ℝ → ℝ → ℝ}
    (hu : ∀ x y, u x y = u y x) (S : Fin (M + 1) → ℝ) :
    pairFieldEnergy c u S = pairFieldEnergy c u (Fin.init S) +
      c * ∑ i : Fin M, u (S i.castSucc) (S (Fin.last M)) := by
  have hsum (g : Fin (M + 1) → ℝ) :
      ∑ i ∈ univ.erase (Fin.last M), g i = ∑ i : Fin M, g i.castSucc := by
    rw [sum_erase_eq_sum_ite, Fin.sum_univ_castSucc]
    simp only [Ne.symm (Fin.castSucc_ne_last _), ite_false, ite_true, add_zero]
  rw [pairFieldEnergy_eq_sum_erase_add c hu S (Fin.last M),
    pairFieldEnergy_def, hsum, hsum]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  rw [sum_erase_eq_sub (by simp [Fin.castSucc_ne_last]), hsum,
    sum_erase_eq_sub (mem_univ i)]
  rfl

/-- **Talagrand (5.95).** Adding one Gaussian constraint to `pStar` gives a log average of
its interactions with the old fields. Symmetry of `u` is the book's standing assumption (5.2).
Measurability and a uniform bound ensure integrability of the exponential weights and the
quenched logarithms. The log increment uses TauCeti's MGF ratio through
`MeasureTheory.log_integral_exp_prod_add_sub_log_integral_exp`. -/
theorem mul_sub_pStar_succ_eq_integral_log {N M : ℕ} {u : ℝ → ℝ → ℝ} {D q : ℝ}
    (hu : ∀ x y, |u x y| ≤ D) (hum : Measurable (Function.uncurry u))
    (hsymm : ∀ x y, u x y = u y x) :
    let γ := gaussianReal 0 1
    let P := Measure.pi fun _ : Fin M => γ
    let c := 1 / ((N : ℝ) + 1)
    let θ (z ξ : Fin M → ℝ) (i : Fin M) := √q * z i + √(1 - q) * ξ i
    ((N : ℝ) + 1) * (pStar[N, M + 1, u, q] - pStar[N, M, u, q]) =
      ∫ z, ∫ z', Real.log (∫ ξ', ∫ ξ, Real.exp
        (c * ∑ i, u (θ z ξ i) (√q * z' + √(1 - q) * ξ'))
        ∂(P.tilted (fun ξ => pairFieldEnergy c u (θ z ξ))) ∂γ) ∂γ ∂P := by
  intro γ P c θ
  let R (m : ℕ) := Measure.pi fun _ : Fin m => γ
  let V (m : ℕ) (z ξ : Fin m → ℝ) :=
    pairFieldEnergy c u (fun i => √q * z i + √(1 - q) * ξ i)
  let L (m : ℕ) (z : Fin m → ℝ) := Real.log (∫ ξ, Real.exp (V m z ξ) ∂R m)
  let A (p t : (Fin M → ℝ) × ℝ) :=
    c * ∑ i, u (θ p.1 t.1 i) (√q * p.2 + √(1 - q) * t.2)
  let e := MeasurableEquiv.finSuccProd ℝ M
  have hmp : MeasurePreserving e (R (M + 1)) (P.prod γ) := measurePreserving_finSuccProd γ M
  have hV_m (m : ℕ) : Measurable (Function.uncurry (V m)) := by
    refine (measurable_pairFieldSum hum c univ measurable_pi_apply).comp ?_
    exact measurable_pi_iff.mpr fun i => by fun_prop
  have hV_b (m : ℕ) (z ξ : Fin m → ℝ) : |V m z ξ| ≤ |c| / 2 * (m : ℝ) ^ 2 * D := by
    simpa only [V, pairFieldEnergy_def, card_univ, Fintype.card_fin] using
      abs_pairFieldSum_le (c := c) hu (univ : Finset (Fin m))
        (fun i => √q * z i + √(1 - q) * ξ i)
  have hV_i (m : ℕ) (z : Fin m → ℝ) : Integrable (fun ξ => Real.exp (V m z ξ)) (R m) :=
    integrable_exp_of_ae_le ((hV_m m).comp (measurable_const.prodMk measurable_id)).aemeasurable
      (ae_of_all _ fun ξ => (le_abs_self _).trans (hV_b m z ξ))
  have hL_m (m : ℕ) : Measurable (L m) :=
    Real.measurable_log.comp (hV_m m).exp.stronglyMeasurable.integral_prod_right'.measurable
  have hL_i (m : ℕ) : Integrable (L m) (R m) :=
    integrable_of_measurable_bound (hL_m m) fun z =>
      abs_log_integral_exp_le_of_ae_abs_le
        ((hV_m m).comp (measurable_const.prodMk measurable_id)).aemeasurable
        (ae_of_all _ (hV_b m z))
  have hsplit (p t : (Fin M → ℝ) × ℝ) :
      V (M + 1) (e.symm p) (e.symm t) = V M p.1 t.1 + A p t := by
    rw [show V (M + 1) (e.symm p) (e.symm t) = pairFieldEnergy c u
      (fun i => √q * e.symm p i + √(1 - q) * e.symm t i) from rfl,
      pairFieldEnergy_eq_init_add c hsymm]
    simp [e, V, A, θ, Fin.init_def]
  have hlog (p : (Fin M → ℝ) × ℝ) :
      L (M + 1) (e.symm p) - L M p.1 =
        Real.log (∫ y, ∫ x, Real.exp (A p (x, y)) ∂(P.tilted (V M p.1)) ∂γ) := by
    have hi : Integrable (fun t => Real.exp (V M p.1 t.1 + A p t)) (P.prod γ) :=
      (hmp.symm.integrable_comp_of_integrable (hV_i (M + 1) (e.symm p))).congr
        (ae_of_all _ fun t => congrArg Real.exp (hsplit p t))
    have h := log_integral_exp_prod_add_sub_log_integral_exp (hV_i M p.1) hi
    have hZ : (∫ t, Real.exp (V M p.1 t.1 + A p t) ∂(P.prod γ)) =
        ∫ ξ, Real.exp (V (M + 1) (e.symm p) ξ) ∂R (M + 1) := by
      rw [← hmp.symm.integral_comp' (fun ξ => Real.exp (V (M + 1) (e.symm p) ξ))]
      exact integral_congr_ae (ae_of_all _ fun t => congrArg Real.exp (hsplit p t).symm)
    rw [hZ] at h
    exact h
  let f (p : (Fin M → ℝ) × ℝ) := L (M + 1) (e.symm p) - L M p.1
  have hf : Measurable f := ((hL_m (M + 1)).comp e.symm.measurable).sub
    ((hL_m M).comp measurable_fst)
  have hincr := integral_integral_eq_sub_of_measurePreserving_prod hmp hf.aestronglyMeasurable
    (hL_i (M + 1)) (hL_i M) (f := f) (fun z => by simp [f])
  change ((N : ℝ) + 1) * ((c * ∫ z, L (M + 1) z ∂R (M + 1)) -
    (c * ∫ z, L M z ∂R M)) = _
  rw [← mul_sub, ← mul_assoc, show ((N : ℝ) + 1) * c = 1 by dsimp [c]; field_simp, one_mul,
    ← hincr]
  exact integral_congr_ae (ae_of_all _ fun z =>
    integral_congr_ae (ae_of_all _ fun z' => hlog (z, z')))

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyBase
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityModel
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.SplitDifference
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSnoc
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.CenteredFieldSum

/-! # Adding a constraint to the auxiliary V-statistics pressure (Talagrand (5.95)) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped SpinGlasses.FreeEnergyNotation

namespace SpinGlasses

/-- Split the last constraint off a symmetric pair energy, keeping the scale of the old pairs. -/
theorem pairFieldEnergy_eq_init_add {M : ℕ} (c : ℝ) {u : ℝ → ℝ → ℝ}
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

/-- The condition `4 e⁴ x ≤ 1` of Lemma 5.4.2 implies `x ≤ 1` for `x ≥ 0`. -/
theorem le_one_of_four_mul_exp_four_mul_le_one {x : ℝ} (hx : 0 ≤ x)
    (h : 4 * Real.exp 4 * x ≤ 1) : x ≤ 1 :=
  (le_mul_of_one_le_left hx (by linarith [Real.add_one_le_exp (4 : ℝ)])).trans h

/-- The energy of the fields `a z_k + b ξ_k` is jointly measurable in `(z, ξ)`. -/
theorem measurable_pairFieldEnergy_mul_add_mul {M : ℕ} {u : ℝ → ℝ → ℝ}
    (hu : Measurable (Function.uncurry u)) (c a b : ℝ) :
    Measurable fun p : (Fin M → ℝ) × (Fin M → ℝ) =>
      pairFieldEnergy c u fun k => a * p.1 k + b * p.2 k :=
  (measurable_pairFieldEnergy hu c).comp (measurable_pi_iff.2 fun k => by fun_prop)

/-- The interaction `c ∑_k u(a z_k + b ξ_k, a z' + b ξ')` of a fresh constraint `(z', ξ')` with
the constraints `(z_k, ξ_k)` is jointly measurable. -/
theorem measurable_freshPairField {M : ℕ} {u : ℝ → ℝ → ℝ} (hu : Measurable (Function.uncurry u))
    (c a b : ℝ) :
    Measurable fun p : ((Fin M → ℝ) × ℝ) × ((Fin M → ℝ) × ℝ) =>
      c * ∑ k, u (a * p.1.1 k + b * p.2.1 k) (a * p.1.2 + b * p.2.2) :=
  (Finset.measurable_sum univ fun k _ => hu.comp
    (Measurable.prodMk (by fun_prop) (by fun_prop))).const_mul c

/-- **Splitting off the last constraint.** In the coordinates of `MeasurableEquiv.finSuccProd`,
the energy of `M + 1` constraints is the energy of the first `M` plus their interaction with the
last one. -/
theorem pairFieldEnergy_mul_add_mul_eq_finSuccProd {M : ℕ} (c a b : ℝ) {u : ℝ → ℝ → ℝ}
    (hu : ∀ x y, u x y = u y x) (z ξ : Fin (M + 1) → ℝ) :
    pairFieldEnergy c u (fun k => a * z k + b * ξ k) =
      pairFieldEnergy c u (fun k => a * (MeasurableEquiv.finSuccProd ℝ M z).1 k +
        b * (MeasurableEquiv.finSuccProd ℝ M ξ).1 k) +
      c * ∑ k, u (a * (MeasurableEquiv.finSuccProd ℝ M z).1 k +
          b * (MeasurableEquiv.finSuccProd ℝ M ξ).1 k)
          (a * (MeasurableEquiv.finSuccProd ℝ M z).2 +
            b * (MeasurableEquiv.finSuccProd ℝ M ξ).2) := by
  rw [pairFieldEnergy_eq_init_add c hu]
  simp [Fin.init_def]

/-- **Quenched average with the last constraint split off.** The average of
`h (z, ξ)`, written in the coordinates of `MeasurableEquiv.finSuccProd`, for the Gibbs law of
`M + 1` constraints is an average over the first `M` constraints and one fresh constraint. -/
theorem integral_integral_tilted_pairFieldEnergy_succ_eq {M : ℕ} (c a b : ℝ) {u : ℝ → ℝ → ℝ}
    (hum : Measurable (Function.uncurry u)) (hu : ∀ x y, u x y = u y x) {μ ν : Measure ℝ}
    [SigmaFinite μ] [SigmaFinite ν] {h : (Fin M → ℝ) × ℝ → (Fin M → ℝ) × ℝ → ℝ}
    (hh : Measurable (Function.uncurry h)) :
    ∫ z, ∫ ξ, h (MeasurableEquiv.finSuccProd ℝ M z) (MeasurableEquiv.finSuccProd ℝ M ξ)
        ∂((Measure.pi fun _ : Fin (M + 1) => ν).tilted
          fun ξ => pairFieldEnergy c u fun k => a * z k + b * ξ k)
        ∂(Measure.pi fun _ : Fin (M + 1) => μ) =
      ∫ p, ∫ t, h p t ∂(((Measure.pi fun _ : Fin M => ν).prod ν).tilted
          fun t => pairFieldEnergy c u (fun k => a * p.1 k + b * t.1 k) +
            c * ∑ k, u (a * p.1 k + b * t.1 k) (a * p.2 + b * t.2))
        ∂((Measure.pi fun _ : Fin M => μ).prod μ) := by
  simp_rw [pairFieldEnergy_mul_add_mul_eq_finSuccProd c a b hu]
  have hμ := measurePreserving_finSuccProd μ M
  have hν := measurePreserving_finSuccProd ν M
  exact integral_integral_tilted_comp_of_map_eq hμ.measurable hν.measurable hμ.map_eq hν.map_eq
    (γ := fun p t => pairFieldEnergy c u (fun k => a * p.1 k + b * t.1 k) +
      c * ∑ k, u (a * p.1 k + b * t.1 k) (a * p.2 + b * t.2)) hh
    (((measurable_pairFieldEnergy_mul_add_mul hum c a b).comp
      (f := fun p : ((Fin M → ℝ) × ℝ) × ((Fin M → ℝ) × ℝ) => (p.1.1, p.2.1))
      (by fun_prop)).add (measurable_freshPairField hum c a b))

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

/-- **Talagrand (5.99).** The auxiliary Gibbs second moment is bounded by the cavity term
with one summand removed. This holds for any center `g` with `|g| ≤ c M D`. For the fixed
point, that bound follows by applying `abs_tiltedFieldOperator_le` to (5.46). Both averages
use the full auxiliary Gibbs law, before comparing to the deleted system. -/
theorem sq_empiricalField_le_auxiliary_cavity_term {M : ℕ} {u : ℝ → ℝ → ℝ} {D : ℝ}
    (hum : Measurable (Function.uncurry u)) (hu : ∀ a b, |u a b| ≤ D)
    {c : ℝ} (hc : 0 ≤ c) (q y : ℝ) {g : ℝ} (hg : |g| ≤ c * M * D) (k₀ : Fin M) :
    let γ := gaussianReal 0 1
    let P := Measure.pi fun _ : Fin M => γ
    let θ (z ξ : Fin M → ℝ) (k : Fin M) := √q * z k + √(1 - q) * ξ k
    let V := pairFieldEnergy c u
    let a (J : Finset (Fin M)) (z ξ : Fin M → ℝ) := c * ∑ k ∈ J, u (θ z ξ k) y - g
    (∫ z, ∫ ξ, (a univ z ξ) ^ 2 ∂(P.tilted fun ξ => V (θ z ξ)) ∂P) ≤
      (∫ z, ∫ ξ, (c * M * u (θ z ξ k₀) y - g) * a (univ.erase k₀) z ξ
        ∂(P.tilted fun ξ => V (θ z ξ)) ∂P) + 2 * (c * M * D) * (c * D) := by
  intro γ P θ V a
  have hθ : Measurable (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) := by fun_prop
  have hV : Measurable V := measurable_pairFieldSum hum c univ measurable_pi_apply
  have hVb (S : Fin M → ℝ) : V S ≤ |c| / 2 * (M : ℝ) ^ 2 * D := by
    refine (le_abs_self _).trans ?_
    simpa only [V, pairFieldEnergy_def, card_univ, Fintype.card_fin] using
      abs_pairFieldSum_le (c := c) hu (univ : Finset (Fin M)) S
  have hf : Measurable (u · y) := hum.comp (measurable_id.prodMk measurable_const)
  have hsq := integral_integral_pi_tilted_sq_sum_eq γ γ hθ hV (mem_univ k₀)
    (fun π _ S => pairFieldEnergy_comp_perm c u π S) hf (fun x => hu x y) c g
  have hcoord (k : Fin M) : Measurable (fun p : (Fin M → ℝ) × (Fin M → ℝ) => θ p.1 p.2 k) :=
    hθ.comp (f := fun p : (Fin M → ℝ) × (Fin M → ℝ) => (p.1 k, p.2 k))
      (((measurable_pi_apply k).comp measurable_fst).prodMk
        ((measurable_pi_apply k).comp measurable_snd))
  have hF (k : Fin M) : Measurable (fun p : (Fin M → ℝ) × (Fin M → ℝ) => u (θ p.1 p.2 k) y) :=
    hf.comp (hcoord k)
  have hE : Measurable (fun p : (Fin M → ℝ) × (Fin M → ℝ) => V (θ p.1 p.2)) :=
    hV.comp (measurable_pi_iff.mpr hcoord)
  have hprob (z : Fin M → ℝ) : IsProbabilityMeasure (P.tilted fun ξ => V (θ z ξ)) :=
    isProbabilityMeasure_tilted_of_ae_le
      (hE.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (ae_of_all _ fun ξ => hVb (θ z ξ))
  have hU (z ξ : Fin M → ℝ) : |c * M * u (θ z ξ k₀) y - g| ≤ 2 * (c * M * D) := by
    have h0 : 0 ≤ c * (M : ℝ) := by positivity
    have h : |c * M * u (θ z ξ k₀) y| ≤ c * M * D := by
      rw [abs_mul, abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left (hu _ _) h0
    exact (abs_sub _ _).trans ((add_le_add h hg).trans_eq (by ring))
  simp only [card_univ, Fintype.card_fin] at hsq
  refine hsq.trans_le ?_
  simpa only [abs_of_nonneg hc] using
    integral_integral_tilted_mul_sum_le_erase (P := P) hE hprob (mem_univ k₀)
      (F := fun k z ξ => u (θ z ξ k) y)
      (U := fun z ξ => c * M * u (θ z ξ k₀) y - g)
      (fun k _ => hF k) (fun k _ z ξ => hu (θ z ξ k) y)
      (((hF k₀).const_mul (c * M)).sub_const g) hU c g

end SpinGlasses

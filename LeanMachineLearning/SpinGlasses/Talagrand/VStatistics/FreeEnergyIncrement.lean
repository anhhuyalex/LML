/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyBase
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityModel
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.SplitDifference
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSnoc
import LeanMachineLearning.ForMathlib.Probability.Gibbs.CenteredFieldSum
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import TauCeti.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Embedding
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.OffDiag
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaTransport

/-!
# Adding a constraint to the auxiliary V-statistics pressure (Talagrand (5.95) and (5.99))

* `SpinGlasses.isProbabilityMeasure_pi_tilted_pairFieldEnergy`: the Gibbs laws of the auxiliary
  system are probability measures;
* `SpinGlasses.mul_sub_pStar_succ_eq_integral_log`: (5.95);
* `SpinGlasses.sq_empiricalField_le_auxiliary_cavity_term`: (5.99).
-/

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

open scoped SpinGlasses.StdGaussianNotation

/-- The Gibbs laws of the auxiliary system are probability measures: for a jointly measurable
bounded `u`, the energy `pairFieldEnergy c u` of `θ_k = √q z_k + √(1-q) ξ_k` is bounded. -/
theorem isProbabilityMeasure_pi_tilted_pairFieldEnergy {u : ℝ → ℝ → ℝ} {D : ℝ} {m : ℕ}
    (hum : Measurable (Function.uncurry u)) (hu : ∀ x y, |u x y| ≤ D) (c q : ℝ) (z : Fin m → ℝ) :
    IsProbabilityMeasure ((Measure.pi fun _ : Fin m => γ).tilted
      fun ξ => pairFieldEnergy c u fun k => √q * z k + √(1 - q) * ξ k) :=
  isProbabilityMeasure_tilted_of_ae_le
    ((measurable_pairFieldEnergy_mul_add_mul hum c _ _).comp measurable_prodMk_left).aemeasurable
    (ae_of_all _ fun _ => (le_abs_self _).trans (abs_pairFieldEnergy_le hu _))

/-- **Talagrand (5.95).** Adding one Gaussian constraint to `pStar` gives a log average of
its interactions with the old fields. Symmetry of `u` is the book's standing assumption (5.2).
Measurability and a uniform bound ensure integrability of the exponential weights and the
quenched logarithms. The log increment uses TauCeti's MGF ratio through
`MeasureTheory.log_integral_exp_prod_add_sub_log_integral_exp`. -/
theorem mul_sub_pStar_succ_eq_integral_log {N M : ℕ} {u : ℝ → ℝ → ℝ} {D q : ℝ}
    (hu : ∀ x y, |u x y| ≤ D) (hum : Measurable (Function.uncurry u))
    (hsymm : ∀ x y, u x y = u y x) :
    ((N : ℝ) + 1) * (pStar[N, M + 1, u, q] - pStar[N, M, u, q]) =
      ∫ z, ∫ z', Real.log (∫ ξ', ∫ ξ, Real.exp (1 / ((N : ℝ) + 1) *
          ∑ k, u (√q * z k + √(1 - q) * ξ k) (√q * z' + √(1 - q) * ξ'))
        ∂((Measure.pi fun _ : Fin M => γ).tilted fun ξ =>
          pairFieldEnergy (1 / ((N : ℝ) + 1)) u fun k => √q * z k + √(1 - q) * ξ k) ∂γ)
        ∂γ ∂(Measure.pi fun _ : Fin M => γ) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / ((N : ℝ) + 1) := ⟨_, rfl⟩
  let V (m : ℕ) (z ξ : Fin m → ℝ) := pairFieldEnergy c u fun k => √q * z k + √(1 - q) * ξ k
  let L (m : ℕ) (z : Fin m → ℝ) :=
    Real.log (∫ ξ, Real.exp (V m z ξ) ∂(Measure.pi fun _ : Fin m => γ))
  let e := MeasurableEquiv.finSuccProd ℝ M
  have hmp := measurePreserving_finSuccProd γ M
  have hVm (m : ℕ) : Measurable (Function.uncurry (V m)) :=
    measurable_pairFieldEnergy_mul_add_mul hum c _ _
  have hVb (m : ℕ) (z ξ : Fin m → ℝ) : |V m z ξ| ≤ |c| / 2 * (m : ℝ) ^ 2 * D :=
    abs_pairFieldEnergy_le hu _
  have hVi (m : ℕ) (z : Fin m → ℝ) :
      Integrable (fun ξ => Real.exp (V m z ξ)) (Measure.pi fun _ : Fin m => γ) :=
    integrable_exp_of_ae_le ((hVm m).comp measurable_prodMk_left).aemeasurable
      (ae_of_all _ fun ξ => (le_abs_self _).trans (hVb m z ξ))
  have hLm (m : ℕ) : Measurable (L m) :=
    (hVm m).exp.stronglyMeasurable.integral_prod_right'.measurable.log
  have hLi (m : ℕ) : Integrable (L m) (Measure.pi fun _ : Fin m => γ) :=
    integrable_of_measurable_bound (hLm m) fun z => abs_log_integral_exp_le_of_ae_abs_le
      ((hVm m).comp measurable_prodMk_left).aemeasurable (ae_of_all _ (hVb m z))
  have hlog (p : (Fin M → ℝ) × ℝ) : L (M + 1) (e.symm p) - L M p.1 =
      Real.log (∫ y, ∫ x, Real.exp (c * ∑ k, u (√q * p.1 k + √(1 - q) * x k)
        (√q * p.2 + √(1 - q) * y)) ∂((Measure.pi fun _ : Fin M => γ).tilted (V M p.1)) ∂γ) := by
    have hs (t : (Fin M → ℝ) × ℝ) : V (M + 1) (e.symm p) (e.symm t) = V M p.1 t.1 +
        c * ∑ k, u (√q * p.1 k + √(1 - q) * t.1 k) (√q * p.2 + √(1 - q) * t.2) := by
      simpa only [e, MeasurableEquiv.apply_symm_apply] using
        pairFieldEnergy_mul_add_mul_eq_finSuccProd c √q √(1 - q) hsymm (e.symm p) (e.symm t)
    rw [← log_integral_exp_prod_add_sub_log_integral_exp (hVi M p.1)
      ((hmp.symm.integrable_comp_of_integrable (hVi (M + 1) (e.symm p))).congr
        (ae_of_all _ fun t => congrArg Real.exp (hs t)))]
    simp_rw [← hs]
    rw [hmp.symm.integral_comp' (fun ξ => Real.exp (V (M + 1) (e.symm p) ξ))]
  have hincr := integral_integral_eq_sub_of_measurePreserving_prod hmp
    (((hLm (M + 1)).comp e.symm.measurable).sub ((hLm M).comp measurable_fst)).aestronglyMeasurable
    (hLi (M + 1)) (hLi M) (f := fun p => L (M + 1) (e.symm p) - L M p.1) fun z => by
      simp only [e, MeasurableEquiv.symm_apply_apply]
  simp only [← hc]
  rw [← mul_sub, ← mul_assoc, show ((N : ℝ) + 1) * c = 1 by rw [hc]; field_simp, one_mul]
  exact hincr.symm.trans (integral_congr_ae (ae_of_all _ fun z =>
    integral_congr_ae (ae_of_all _ fun z' => hlog (z, z'))))

/-- **Talagrand (5.99).** The auxiliary Gibbs second moment is bounded by the cavity term
with one summand removed. This holds for any center `g` with `|g| ≤ c M D`. For the fixed
point, that bound follows by applying `abs_tiltedFieldOperator_le` to (5.46). Both averages
use the full auxiliary Gibbs law, before comparing to the deleted system. -/
theorem sq_empiricalField_le_auxiliary_cavity_term {M : ℕ} {u : ℝ → ℝ → ℝ} {D : ℝ}
    (hum : Measurable (Function.uncurry u)) (hu : ∀ a b, |u a b| ≤ D)
    {c : ℝ} (hc : 0 ≤ c) (q y : ℝ) {g : ℝ} (hg : |g| ≤ c * M * D) (k₀ : Fin M) :
    𝔼ξ⟨(c * ∑ k, u (√q * z k + √(1 - q) * ξ k) y - g) ^ 2⟩[z, ξ : Fin M;
        pairFieldEnergy c u, q] ≤
      𝔼ξ⟨(c * M * u (√q * z k₀ + √(1 - q) * ξ k₀) y - g) *
          (c * ∑ k ∈ univ.erase k₀, u (√q * z k + √(1 - q) * ξ k) y - g)⟩[z, ξ : Fin M;
        pairFieldEnergy c u, q] + 2 * (c * M * D) * (c * D) := by
  have hf : Measurable (u · y) := hum.comp (measurable_id.prodMk measurable_const)
  have hsq := integral_integral_pi_tilted_sq_sum_eq γ γ
    (θ := fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) (by fun_prop)
    (measurable_pairFieldEnergy hum c) (mem_univ k₀)
    (fun π _ S => pairFieldEnergy_comp_perm c u π S) hf (fun x => hu x y) c g
  have hF (k : Fin M) : Measurable fun p : (Fin M → ℝ) × (Fin M → ℝ) =>
      u (√q * p.1 k + √(1 - q) * p.2 k) y := hf.comp (by fun_prop)
  have hU (x : ℝ) : |c * M * u x y - g| ≤ 2 * (c * M * D) := by
    refine (abs_sub _ _).trans ((add_le_add ?_ hg).trans_eq (two_mul _).symm)
    grw [abs_mul, abs_of_nonneg (by positivity), hu]
  simp only [card_univ, Fintype.card_fin] at hsq
  refine hsq.trans_le ?_
  simpa only [abs_of_nonneg hc] using
    integral_integral_tilted_mul_sum_le_erase (P := Measure.pi fun _ : Fin M => γ)
      (measurable_pairFieldEnergy_mul_add_mul hum c √q √(1 - q))
      (isProbabilityMeasure_pi_tilted_pairFieldEnergy hum hu c q) (mem_univ k₀)
      (F := fun k z ξ => u (√q * z k + √(1 - q) * ξ k) y)
      (U := fun z ξ => c * M * u (√q * z k₀ + √(1 - q) * ξ k₀) y - g)
      (fun k _ => hF k) (fun k _ z ξ => hu _ y)
      (((hF k₀).const_mul (c * M)).sub_const g) (fun _ _ => hU _) c g

end SpinGlasses

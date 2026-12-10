/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyBase
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PiCoordinates
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianPiExp
public import LeanMachineLearning.SpinGlasses.Talagrand.DecoupledSystems.SKDecoupled

/-!
# Endpoint pressures of the V-statistics model

Talagrand (5.88), (5.89) at `M = 0`, and (5.103).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped SpinGlasses.FreeEnergyNotation

namespace SpinGlasses

local notation "γ" => gaussianReal 0 1

/-- **The endpoint `M = 0` of (5.89), `p*_{N,0} = 0`.** With no constraints, the auxiliary
pressure vanishes. -/
theorem pStar_zero (N : ℕ) (u : ℝ → ℝ → ℝ) (q : ℝ) : pStar[N, 0, u, q] = 0 := by
  simp [pairFieldEnergy_def]

/-- **Talagrand (5.103).** At `q = 1` the auxiliary field is entirely quenched. Each pair
contains two distinct Gaussian coordinates, so its expectation is against the product law.
The number of ordered distinct pairs is written as `M * (M - 1)` in `ℕ`, including `M = 0`.
Only integrability of `u` under that two-coordinate law is needed. -/
theorem pStar_one {N M : ℕ} {u : ℝ → ℝ → ℝ}
    (hu : Integrable (Function.uncurry u) (Measure.prod γ γ)) :
    pStar[N, M, u, 1] = (↑(M * (M - 1)) : ℝ) / (2 * ((N : ℝ) + 1) ^ 2) *
      ∫ p, u p.1 p.2 ∂(Measure.prod γ γ) := by
  let c := 1 / ((N : ℝ) + 1)
  let P := Measure.pi fun _ : Fin M => γ
  have h : pStar[N, M, u, 1] = c * ∫ z, pairFieldEnergy c u z ∂P := by
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [Real.sqrt_one, one_mul, sub_self, Real.sqrt_zero, zero_mul, add_zero,
      integral_const, probReal_univ, one_smul, Real.log_exp, c]
  rw [h]
  simp only [pairFieldEnergy_def, integral_const_mul]
  have hs := integral_sum_sum_erase_pi_pair (univ : Finset (Fin M)) γ hu
  dsimp only [Function.uncurry] at hs
  rw [hs]
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, c]
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- At `s = 1`, the interpolation is the original spin pressure. The auxiliary coordinates
have no effect at this endpoint, and symmetry converts the ordered pair sum to the book's sum
over increasing pairs. -/
theorem interpPressure_one {u : ℝ → ℝ → ℝ} (hsymm : ∀ x y, u x y = u y x)
    (N M : ℕ) (q r : ℝ) :
    interpPressure N M (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) q r 1 = pFree[N, M, u] := by
  simp only [interpPressure, interpDisorderLaw]
  congr 1
  let E (g : Fin M → Fin (N + 1) → ℝ) (σ : Fin (N + 1) → ℤˣ) := 1 / ((N : ℝ) + 1) *
      ∑ p : Fin M × Fin M with p.1 < p.2,
        u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g p.1 i * ((σ i : ℤ) : ℝ))
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g p.2 i * ((σ i : ℤ) : ℝ))
  let L (g : Fin M → Fin (N + 1) → ℝ) :=
    Real.log (∫ σ, Real.exp (E g σ) ∂Measure.count)
  have hstate (ω : InterpDisorder N M) (x : InterpState N M) :
      interpEnergy N M (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) q r 1 ω x =
        E ω.1.1 x.1 := by
    simp [interpEnergy, interpField, pairFieldEnergy_eq_sum_lt _ hsymm, E]
  have hlog (ω : InterpDisorder N M) :
      Real.log (∫ x, Real.exp (interpEnergy N M
        (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) q r 1 ω x) ∂interpBase N M) = L ω.1.1 := by
    simp_rw [hstate, interpBase, L]
    exact congrArg Real.log (integral_prod_fun_fst_of_isProbabilityMeasure
      (Measure.count : Measure (Fin (N + 1) → ℤˣ)) (Measure.pi fun _ : Fin M => γ)
      (fun σ => Real.exp (E ω.1.1 σ)))
  simp_rw [hlog]
  let Pg := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => γ
  let P := Measure.pi fun _ : Fin M => γ
  let Q := Measure.pi fun _ : Fin (N + 1) => γ
  change (∫ ω : InterpDisorder N M, L ω.1.1 ∂((Pg.prod P).prod Q)) = ∫ g, L g ∂Pg
  rw [integral_prod_fun_fst_of_isProbabilityMeasure (Pg.prod P) Q (fun p => L p.1),
    integral_prod_fun_fst_of_isProbabilityMeasure Pg P L]

/-- **Talagrand (5.88).** At `s = 0`, a field-only energy separates from the independent spin
fields. The contribution of those spin fields is `log 2 + E log cosh(z √r)`. The factorization
works for any bounded measurable field energy, without symmetry, derivative, or sign conditions
on the spin field parameter. -/
theorem interpPressure_zero {N M : ℕ} {V : (Fin M → ℝ) → ℝ} (hV : Measurable V)
    {B : ℝ} (hB : ∀ z, |V z| ≤ B) (q r : ℝ) :
    interpPressure N M V q r 0 = Real.log 2 + (∫ z, Real.log (Real.cosh (z * √r)) ∂γ) +
      (1 / ((N : ℝ) + 1)) * ∫ z : Fin M → ℝ,
        Real.log (∫ ξ : Fin M → ℝ, Real.exp (V (fun k => √q * z k + √(1 - q) * ξ k))
          ∂(Measure.pi fun _ : Fin M => γ)) ∂(Measure.pi fun _ : Fin M => γ) := by
  let P := Measure.pi fun _ : Fin M => γ
  let Q := Measure.pi fun _ : Fin (N + 1) => γ
  let Pg := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => γ
  let c := 1 / ((N : ℝ) + 1)
  let F (z ξ : Fin M → ℝ) := V (fun k => √q * z k + √(1 - q) * ξ k)
  let H (y : Fin (N + 1) → ℝ) (σ : Fin (N + 1) → ℤˣ) :=
    ∑ i, ((σ i : ℤ) : ℝ) * (y i * √r)
  let Lf (z : Fin M → ℝ) := Real.log (∫ ξ, Real.exp (F z ξ) ∂P)
  let Ls (y : Fin (N + 1) → ℝ) := Real.log (∑ σ, Real.exp (H y σ))
  have hFm : Measurable (Function.uncurry F) :=
    hV.comp (measurable_pi_iff.mpr fun k => by fun_prop)
  have hFi : Integrable Lf P := integrable_of_measurable_bound
    (Real.measurable_log.comp hFm.exp.stronglyMeasurable.integral_prod_right'.measurable)
    (fun z => abs_log_integral_exp_le_of_ae_abs_le
      (hFm.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (ae_of_all _ fun ξ => hB _))
  let g (z : ℝ) := Real.log (Real.cosh (z * √r))
  have hgi : Integrable g γ := by
    simpa only [g, mul_comm _ (√r), add_zero] using
      integrable_log_cosh_affine_gaussianReal (√r) 0
  have hmp (i : Fin (N + 1)) := measurePreserving_eval (fun _ : Fin (N + 1) => γ) i
  have hLs : Integrable Ls Q := by
    simp only [Ls, H, log_decoupled_partition_function_eq]
    exact (integrable_const _).add (integrable_finsetSum univ fun i _ =>
      (hmp i).integrable_comp_of_integrable hgi)
  have hspin : c * ∫ y, Ls y ∂Q = Real.log 2 + ∫ z, g z ∂γ := by
    let i₀ := Fin.last N
    have hY (i : Fin (N + 1)) : IdentDistrib (fun y : Fin (N + 1) → ℝ => y i * √r)
        (fun y => y i₀ * √r) Q Q :=
      (show IdentDistrib (fun y : Fin (N + 1) → ℝ => y i) (fun y => y i₀) Q Q from
        ⟨(hmp i).measurable.aemeasurable, (hmp i₀).measurable.aemeasurable,
          (hmp i).map_eq.trans (hmp i₀).map_eq.symm⟩).comp (measurable_id.mul_const _)
    have hd := decoupled_free_energy_eq (fun i (y : Fin (N + 1) → ℝ) => y i * √r) i₀ hY
      ((hmp i₀).integrable_comp_of_integrable hgi)
    rw [(hmp i₀).integral_comp_of_aestronglyMeasurable hgi.aestronglyMeasurable] at hd
    simpa only [c, Ls, H, Fintype.card_fin, Nat.cast_add, Nat.cast_one, one_div] using hd
  have hlog (ω : InterpDisorder N M) :
      Real.log (∫ x, Real.exp (interpEnergy N M V q r 0 ω x) ∂interpBase N M) =
        Ls ω.2 + Lf ω.1.2 := by
    have hpt (x : InterpState N M) : interpEnergy N M V q r 0 ω x =
        H ω.2 x.1 + F ω.1.2 x.2 := by
      have hfield : interpField N M q 0 ω x = fun k => √q * ω.1.2 k + √(1 - q) * x.2 k := by
        funext k
        simp [interpField]
      rw [interpEnergy, hfield]
      simp [H, F, mul_assoc, add_comm]
    have hX : Integrable (fun ξ => Real.exp (F ω.1.2 ξ)) P :=
      integrable_exp_of_ae_le (hFm.comp (measurable_const.prodMk measurable_id)).aemeasurable
        (ae_of_all _ fun ξ => (le_abs_self _).trans (hB _))
    have hZs : 0 < ∑ σ, Real.exp (H ω.2 σ) :=
      Finset.sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
    simp_rw [hpt, Real.exp_add, interpBase]
    rw [integral_prod_mul (fun σ => Real.exp (H ω.2 σ)) (fun ξ => Real.exp (F ω.1.2 ξ)),
      integral_count]
    exact Real.log_mul hZs.ne' (integral_exp_pos hX).ne'
  have hLs' : Integrable (fun ω : InterpDisorder N M => Ls ω.2) ((Pg.prod P).prod Q) :=
    measurePreserving_snd.integrable_comp_of_integrable hLs
  have hLf' : Integrable (fun ω : InterpDisorder N M => Lf ω.1.2) ((Pg.prod P).prod Q) :=
    measurePreserving_fst.integrable_comp_of_integrable
      (measurePreserving_snd.integrable_comp_of_integrable hFi)
  change c * (∫ ω, Real.log (∫ x, Real.exp (interpEnergy N M V q r 0 ω x)
    ∂interpBase N M) ∂((Pg.prod P).prod Q)) = _
  simp_rw [hlog]
  rw [integral_add hLs' hLf', integral_prod_fun_snd_of_isProbabilityMeasure (Pg.prod P) Q Ls,
    integral_prod_fun_fst_of_isProbabilityMeasure (Pg.prod P) Q (fun p => Lf p.2),
    integral_prod_fun_snd_of_isProbabilityMeasure Pg P Lf,
    mul_add, hspin]

end SpinGlasses

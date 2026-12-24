/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingSystem
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
public import LeanMachineLearning.SpinGlasses.Talagrand.DecoupledSystems.SKDecoupled

/-!
# The interpolating pressure at `s = 0`

Talagrand, *Spin Glasses* Vol. I, (5.88): at `s = 0` the interpolating pressure of a field-only
energy separates into the spin part and the field part. This is model-neutral, so it lives with
the interpolating system of `FieldInterpolation/` and is shared by Chapter 2 and Chapter 5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace SpinGlasses

/-- **Talagrand (5.88).** At `s = 0`, a field-only energy separates from the independent spin
fields. The contribution of those spin fields is `log 2 + E log cosh(z √r)`. The factorization
works for any bounded measurable field energy, without symmetry, derivative, or sign conditions
on the spin field parameter. -/
theorem interpPressure_zero {N M : ℕ} {V : (Fin M → ℝ) → ℝ} (hV : Measurable V)
    {B : ℝ} (hB : ∀ z, |V z| ≤ B) (q r : ℝ) :
    interpPressure N M V q r 0 = Real.log 2 +
      (∫ z, Real.log (Real.cosh (z * √r)) ∂(gaussianReal 0 1)) +
      (1 / ((N : ℝ) + 1)) * ∫ z : Fin M → ℝ,
        Real.log (∫ ξ : Fin M → ℝ, Real.exp (V (fun k => √q * z k + √(1 - q) * ξ k))
          ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1))
        ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1) := by
  let P := Measure.pi fun _ : Fin M => gaussianReal 0 1
  let Q := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
  let Pg := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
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
  have hgi : Integrable g (gaussianReal 0 1) := by
    simpa only [g, mul_comm _ (√r), add_zero] using
      integrable_log_cosh_affine_gaussianReal (√r) 0
  have hmp (i : Fin (N + 1)) :=
    measurePreserving_eval (fun _ : Fin (N + 1) => gaussianReal 0 1) i
  have hLs : Integrable Ls Q := by
    simp only [Ls, H, log_decoupled_partition_function_eq]
    exact (integrable_const _).add (integrable_finsetSum univ fun i _ =>
      (hmp i).integrable_comp_of_integrable hgi)
  have hspin : c * ∫ y, Ls y ∂Q = Real.log 2 + ∫ z, g z ∂(gaussianReal 0 1) := by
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
      simp [H, F, mul_assoc, add_comm (V _)]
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

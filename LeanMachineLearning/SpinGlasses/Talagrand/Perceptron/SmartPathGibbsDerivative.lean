/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Order.Interval.UnitIoo
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathBounds
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathDifferentiation

/-!
# Differentiating replica Gibbs averages of the perceptron smart path

The auxiliary Gaussian coordinates belong to each replica's configuration. At fixed
quenched disorder the derivative of a bounded replica average is the sum of the energy
derivative terms at the observed replicas, minus their number times a fresh-replica term.

The proof supplies the integrable Gaussian envelope needed to differentiate the numerator
and normalizer. It reuses arbitrary-base exponential-tilt and replica differentiation lemmas.
No passage through the quenched-disorder integral or Gaussian integration by parts is
asserted in this file yet. Empty constraint and replica types and one full spin are allowed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology
namespace SpinGlasses

/-- The smart-path base law with the spin law `ρ`: `ρ ⊗ γ^M` (`smartPathBase N M` is the case of
the counting measure). -/
local notation "smartBase[" ρ ", " M "]" =>
  Measure.prod ρ (Measure.pi fun _ : Fin M => gaussianReal 0 1)

/-- **Talagrand (2.26) and (5.13)–(5.14), at fixed disorder, for a general field energy.**
Differentiation through all replica and auxiliary integrals is justified by Gaussian first moments.
A field energy `V` bounded above, with Fréchet derivative `∑_k V' k S · dS_k` and measurable
partials bounded by `D`, suffices; the replica observable is bounded and independent of `t`. The
observed replicas are indexed by `R`, and `none : Option R` is one fresh replica. The perceptron
is `V(S) = ∑_k u(S_k)`. -/
theorem hasDerivAt_integral_pi_smartPathFieldEnergy {N M : ℕ}
    {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ] {R : Type*} [Fintype R]
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {V : (Fin M → ℝ) → ℝ} {V' : Fin M → (Fin M → ℝ) → ℝ}
    (hV : ∀ S, HasFDerivAt V
      (∑ k, V' k S • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℝ) k) S)
    (hV'm : ∀ k, Measurable (V' k)) {B D : ℝ} (hB : ∀ S, V S ≤ B) (hD : ∀ k S, |V' k S| ≤ D)
    (ω : SmartPathDisorder N M) (F : (R → SmartPathState N M) → ℝ)
    (hF : Measurable F) {C : ℝ} (hFb : ∀ σ, |F σ| ≤ C) :
    HasDerivAt (fun s => ∫ σ, F σ
        ∂(Measure.pi fun _ : R => (smartBase[ρ, M]).tilted (smartPathFieldEnergy V s ω)))
      (replicaDiff ((smartBase[ρ, M]).tilted (smartPathFieldEnergy V t ω)) F
        (fun x => smartPathFieldEnergyDerivA V' t ω x + smartPathFieldEnergyDerivXi V' t ω x +
          smartPathEnergyDerivY t ω x)) t := by
  have hVm : Measurable V :=
    (continuous_iff_continuousAt.2 fun S => (hV S).continuousAt).measurable
  obtain ⟨δ, hδ, hδt, hδ1⟩ := exists_pos_lt_of_mem_Ioo ht
  let s := Set.Ioo δ (1 - δ)
  have hs : s ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨hδt, by linarith⟩
  have hmE (r : ℝ) : Measurable (smartPathFieldEnergy V r ω) :=
    measurable_smartPathFieldEnergy_slice hVm r ω
  have hEb (r : ℝ) (hr : r ∈ s) (x : SmartPathState N M) :
      smartPathFieldEnergy V r ω x ≤ B + |ω.2| :=
    smartPathFieldEnergy_le_of_nonneg hB r (hδ.trans hr.1).le ω x
  have hib := integrable_perceptron_smart_path_envelope (ρ := ρ) (M := M) D δ ω.2 ω.1.2
  have hcalc (x : SmartPathState N M) (r : ℝ) (hr : r ∈ s) :
      HasDerivAt (fun q => smartPathFieldEnergy V q ω x)
        (smartPathFieldEnergyDerivA V' r ω x + smartPathFieldEnergyDerivXi V' r ω x +
          smartPathEnergyDerivY r ω x) r :=
    hasDerivAt_smartPathFieldEnergy ⟨hδ.trans hr.1, by linarith [hr.2, hδ]⟩ hV ω x
  have hdb (r : ℝ) (hr : r ∈ s) (x : SmartPathState N M) :
      |smartPathFieldEnergyDerivA V' r ω x + smartPathFieldEnergyDerivXi V' r ω x +
        smartPathEnergyDerivY r ω x| ≤
      |ω.2| / (2 * Real.sqrt δ) + ∑ k, D * (1 / (2 * Real.sqrt (N + 1 : ℕ))) *
        ((|ω.1.2 k| + |x.2 k|) / Real.sqrt δ) :=
    abs_deriv_smartPathFieldEnergy_le hδ ⟨hr.1.le, hr.2.le⟩ hD ω x
  have hres := hasDerivAt_integral_pi_tilted_of_dominated (μ := smartBase[ρ, M])
    (E := fun r => smartPathFieldEnergy V r ω)
    (E' := fun r x => smartPathFieldEnergyDerivA V' r ω x +
      smartPathFieldEnergyDerivXi V' r ω x + smartPathEnergyDerivY r ω x) hs (fun r _ => hmE r)
    (measurable_smartPathFieldEnergyDeriv_slice hV'm t ω) hEb hib hdb hcalc hF hFb
  have hts : t ∈ s := mem_of_mem_nhds hs
  have hν :=
    isProbabilityMeasure_tilted_smartPathFieldEnergy (μ := smartBase[ρ, M]) hVm hB ω t
  have hiTilted := integrable_tilted_of_abs_le_envelope (hmE t).aemeasurable
    (measurable_smartPathFieldEnergyDeriv_slice hV'm t ω).aestronglyMeasurable hib
    (ae_of_all _ (hEb t hts)) (ae_of_all _ (hdb t hts))
  convert hres using 1
  exact (integral_pi_cov_sum_eq_sum_sub_fresh _ F hF.aestronglyMeasurable hFb _ hiTilted).symm

/-- The energy derivative is integrable against the tilted measure for any `t ∈ (0, 1)`. -/
theorem integrable_tilted_smartPathFieldEnergy_deriv {N M : ℕ}
    {μ : Measure (SmartPathState N M)} [IsFiniteMeasure μ]
    (hξ : ∀ k : Fin M, Integrable (fun x : SmartPathState N M => |x.2 k|) μ)
    {V : (Fin M → ℝ) → ℝ} {V' : Fin M → (Fin M → ℝ) → ℝ} (hVm : Measurable V)
    (hV'm : ∀ k, Measurable (V' k)) {B D : ℝ} (hB : ∀ S, V S ≤ B) (hD : ∀ k S, |V' k S| ≤ D)
    (ω : SmartPathDisorder N M) (t : ℝ) (ht : t ∈ Set.Ioo 0 1) :
    Integrable (fun x => smartPathFieldEnergyDerivA V' t ω x +
      smartPathFieldEnergyDerivXi V' t ω x + smartPathEnergyDerivY t ω x)
      (μ.tilted (smartPathFieldEnergy V t ω)) := by
  obtain ⟨δ, hδ, hδt, hδ1⟩ := exists_pos_lt_of_mem_Ioo ht
  exact integrable_tilted_of_abs_le_envelope
    (measurable_smartPathFieldEnergy_slice hVm t ω).aemeasurable
    (measurable_smartPathFieldEnergyDeriv_slice hV'm t ω).aestronglyMeasurable
    (integrable_perceptron_smart_path_envelope_of hξ D δ ω.2 ω.1.2)
    (ae_of_all _ (smartPathFieldEnergy_le_of_nonneg hB t ht.1.le ω))
    (ae_of_all _ (abs_deriv_smartPathFieldEnergy_le hδ ⟨hδt.le, by linarith⟩ hD ω))

end SpinGlasses

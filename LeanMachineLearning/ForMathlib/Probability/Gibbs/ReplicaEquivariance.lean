/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.WithDensity
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedSmul
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Tilted
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Probability.Moments.Variance

/-!
# Equivariance of Gibbs replica averages under a measurable equivalence

* `map_tilted_measurableEquiv`: the pushforward of `μ.tilted e` under a `μ`-preserving measurable
  equivalence `ψ` is `μ.tilted (e ∘ ψ.symm)`;
* `isNegInvariant_tilted`: a tilt by an even function preserves negation invariance;
* `replicaDiff_map_equiv`, `replicaPairAverage_map_equiv`: the replica difference and the
  two-fresh-replica average against `ν.map ψ` are those against `ν` of the observable (and kernel)
  precomposed with `ψ`;
* `integral_pi_tilted_prod_map_add`: marks that enter through an image `φ b` may be replaced by
  marks with the law of that image.

Together they transport a replica average along a symmetry of the base measure (the permutation of
constraints in the exchangeable form of Talagrand's Proposition 2.2.3).
-/

@[expose] public section

open MeasureTheory Filter

open scoped MeasureTheory

namespace MeasureTheory

/-- Transport a tilt across a measurable equivalence that preserves the base law up to a
nonzero finite scale. The Jacobian cancels in the normalizer. -/
theorem map_tilted_of_map_eq_smul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (T : α ≃ᵐ β) {a : ENNReal} (ha : a ≠ 0) (ha' : a ≠ ⊤)
    (hT : μ.map T = a • ν) (e : α → ℝ) :
    (μ.tilted e).map T = ν.tilted (e ∘ T.symm) := by
  rw [← Measure.tilted_smul_measure ν (e ∘ T.symm) ha ha', ← hT]
  have hZ : (∫ y, Real.exp (e (T.symm y)) ∂(μ.map T)) = ∫ x, Real.exp (e x) ∂μ := by
    rw [integral_map_equiv T]
    simp only [T.symm_apply_apply]
  ext s hs
  rw [T.map_apply, tilted_apply' _ _ (T.measurable hs), tilted_apply' _ _ hs,
    ← (T.measurable.measurePreserving μ).setLIntegral_comp_preimage_emb T.measurableEmbedding]
  simp only [Function.comp_apply, T.symm_apply_apply, hZ]

/-- Tilting commutes with measure-preserving equivalences. -/
theorem map_tilted_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (ψ : α ≃ᵐ β) (hψ : MeasurePreserving ⇑ψ μ ν)
    {e : α → ℝ} :
    (μ.tilted e).map ψ = ν.tilted (e ∘ ψ.symm) :=
  map_tilted_of_map_eq_smul ψ one_ne_zero ENNReal.one_ne_top
    (by simpa only [one_smul] using hψ.map_eq) e

/-- A tilt of a negation-invariant measure by an even function is negation-invariant. Neither
measurability nor integrability is needed. -/
theorem isNegInvariant_tilted {E : Type*} [MeasurableSpace E] [InvolutiveNeg E] [MeasurableNeg E]
    (μ : Measure E) [μ.IsNegInvariant] {f : E → ℝ} (hf : Function.Even f) :
    (μ.tilted f).IsNegInvariant :=
  ⟨(map_tilted_measurableEquiv (MeasurableEquiv.neg E) (Measure.measurePreserving_neg μ)).trans
    (congrArg μ.tilted (funext hf))⟩

/-- Changing variables by a nonzero scalar in a tilted Haar measure absorbs the Jacobian
in the normalizer. -/
theorem map_tilted_smul_of_isAddHaarMeasure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {c : ℝ} (hc : c ≠ 0) {e : E → ℝ} :
    (μ.tilted e).map (c • ·) = μ.tilted (fun x => e (c⁻¹ • x)) :=
  map_tilted_of_map_eq_smul (MeasurableEquiv.smul₀ c hc)
    (ENNReal.ofReal_pos.2 (abs_pos.2 (inv_ne_zero (pow_ne_zero _ hc)))).ne'
    ENNReal.ofReal_ne_top (Measure.map_addHaar_smul μ hc) e

/-- Pushing forward a tilted measure commutes with pulling the energy back along the map. -/
theorem map_tilted_comp_of_aemeasurable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {T : A → B} (hT : AEMeasurable T μ)
    {e : B → ℝ} (he : AEMeasurable e (μ.map T)) :
    (μ.tilted (e ∘ T)).map T = (μ.map T).tilted e := by
  have hcore {T : A → B} (hT : Measurable T)
      {e : B → ℝ} (he : Measurable e) :
      (μ.tilted (e ∘ T)).map T = (μ.map T).tilted e := by
    have hZ := integral_map (μ := μ) hT.aemeasurable he.exp.aestronglyMeasurable
    have hf : Measurable (fun y => ENNReal.ofReal (Real.exp (e y) /
        ∫ z, Real.exp (e z) ∂(μ.map T))) := (he.exp.div_const _).ennreal_ofReal
    rw [Measure.tilted_eq_withDensity_ofReal, Measure.tilted_eq_withDensity_ofReal]
    simp only [Function.comp_apply]
    rw [← hZ]
    exact map_withDensity_comp (μ := μ) hT hf
  let T' := hT.mk T
  let e' := he.mk e
  have hTm : Measurable T' := hT.measurable_mk
  have hem : Measurable e' := he.measurable_mk
  have hTT' : T =ᵐ[μ] T' := hT.ae_eq_mk
  have hee' : e =ᵐ[μ.map T] e' := he.ae_eq_mk
  have hmap : μ.map T = μ.map T' := Measure.map_congr hTT'
  have hcomp : e ∘ T =ᵐ[μ] e' ∘ T' := by
    filter_upwards [ae_of_ae_map hT hee', hTT'] with x hx hTx
    exact hx.trans (congrArg e' hTx)
  rw [Measure.map_congr ((tilted_absolutelyContinuous μ (e ∘ T)).ae_eq hTT'),
    tilted_congr hcomp, tilted_congr hee', hmap]
  exact hcore hTm hem

/-- Change variables coordinatewise in a tilted replica average when the energy factors
through the coordinate map. -/
theorem integral_pi_tilted_comp_of_aemeasurable
    {A B R F : Type*} [MeasurableSpace A] [MeasurableSpace B] [Fintype R]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure A} {T : A → B} (hT : AEMeasurable T μ)
    {e : B → ℝ} (he : AEMeasurable e (μ.map T)) {f : (R → B) → F}
    (hf : AEStronglyMeasurable f (Measure.pi fun _ : R => (μ.map T).tilted e)) :
    (∫ σ : R → A, f (fun r => T (σ r)) ∂(Measure.pi fun _ : R => μ.tilted (e ∘ T))) =
      ∫ σ, f σ ∂(Measure.pi fun _ : R => (μ.map T).tilted e) := by
  let ν := μ.tilted (e ∘ T)
  have hTν : AEMeasurable T ν := hT.mono_ac (tilted_absolutelyContinuous _ _)
  have hm := Measure.pi_map_pi (μ := fun _ : R => ν) (f := fun _ => T) (fun _ => hTν)
  have hmap : ν.map T = (μ.map T).tilted e := map_tilted_comp_of_aemeasurable hT he
  simp only [hmap] at hm
  rw [← hm] at hf ⊢
  have h : AEMeasurable (fun σ : R → A => fun r => T (σ r))
      (Measure.pi fun _ : R => ν) := by
    refine AEMeasurable.of_eval fun r => ?_
    exact hTν.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval (fun _ => ν) r)
  exact (integral_map h hf).symm

/-- **The pair average is equivariant under a measurable equivalence of the base space.** -/
theorem replicaPairAverage_map_equiv {α R : Type*} [MeasurableSpace α] [Fintype R]
    [LinearOrder R] (ν : Measure α) [IsProbabilityMeasure ν] (ψ : α ≃ᵐ α) (F : (R → α) → ℝ)
    (U : α → α → ℝ) :
    replicaPairAverage (ν.map ψ) F U =
      replicaPairAverage ν (fun ρ => F (fun r => ψ (ρ r))) (fun a b => U (ψ a) (ψ b)) :=
  integral_pi_map_equiv ν ψ _

/-- **The replica difference is equivariant under a measurable equivalence of the base space.** -/
theorem replicaDiff_map_equiv {α R : Type*} [MeasurableSpace α] [Fintype R]
    (ν : Measure α) [IsProbabilityMeasure ν] (ψ : α ≃ᵐ α) (F : (R → α) → ℝ) (h : α → ℝ) :
    replicaDiff (ν.map ψ) F h =
      replicaDiff ν (fun ρ => F (fun r => ψ (ρ r))) (fun a => h (ψ a)) := by
  rw [replicaDiff_eq, replicaDiff_eq]
  simp only [integral_pi_map_equiv ν ψ]

/-- The measure-preserving form of `integral_pi_tilted_comp_of_aemeasurable`: all
measurability premises live on the target law. -/
theorem integral_pi_tilted_comp_of_measurePreserving
    {A B R F : Type*} [MeasurableSpace A] [MeasurableSpace B] [Fintype R]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure A} {ν : Measure B} {T : A → B} (hT : MeasurePreserving T μ ν)
    {e : B → ℝ} (he : AEMeasurable e ν) {f : (R → B) → F}
    (hf : AEStronglyMeasurable f (Measure.pi fun _ : R => ν.tilted e)) :
    (∫ σ : R → A, f (fun r => T (σ r)) ∂(Measure.pi fun _ : R => μ.tilted (e ∘ T))) =
      ∫ σ, f σ ∂(Measure.pi fun _ : R => ν.tilted e) := by
  obtain rfl := hT.map_eq
  exact integral_pi_tilted_comp_of_aemeasurable hT.measurable.aemeasurable he hf

/-- **Replacing a mark by its image.** Every replica has a state `x` with law `μ` and a mark `b`
with law `γ`, and the energy and the observables depend on the mark only through `s x + φ b`. Then
the replica average is the same for the marks `φ b`, which have the law `γ.map φ`. -/
theorem integral_pi_tilted_prod_map_add {A B G R F : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace G] [Add G] [MeasurableAdd₂ G] [Fintype R]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure A} [SFinite μ] {γ : Measure B}
    [SFinite γ] {φ : B → G} (hφ : Measurable φ) {E : A → ℝ} (hE : AEMeasurable E μ)
    {s : A → G} (hs : Measurable s) {u : G → ℝ} (hu : Measurable u) {f : (R → A) → F}
    (hf : StronglyMeasurable f) {g : R → G → ℝ} (hg : ∀ r, Measurable (g r)) :
    (∫ σ : R → A × B, (∏ r, g r (s (σ r).1 + φ (σ r).2)) • f (fun r => (σ r).1)
      ∂(Measure.pi fun _ : R => (μ.prod γ).tilted fun p => E p.1 + u (s p.1 + φ p.2))) =
    ∫ σ : R → A × G, (∏ r, g r (s (σ r).1 + (σ r).2)) • f (fun r => (σ r).1)
      ∂(Measure.pi fun _ : R =>
        (μ.prod (γ.map φ)).tilted fun p => E p.1 + u (s p.1 + p.2)) := by
  have hθ : Measurable fun p : A × G => s p.1 + p.2 :=
    (hs.comp measurable_fst).add measurable_snd
  have hT : MeasurePreserving (fun p : A × B => (p.1, φ p.2)) (μ.prod γ) (μ.prod (γ.map φ)) :=
    (MeasurePreserving.id μ).prod ⟨hφ, rfl⟩
  exact integral_pi_tilted_comp_of_measurePreserving hT (e := fun p => E p.1 + u (s p.1 + p.2))
    (hE.comp_fst.add (hu.comp hθ).aemeasurable)
    (f := fun σ => (∏ r, g r (s (σ r).1 + (σ r).2)) • f (fun r => (σ r).1))
    ((Finset.measurable_prod _ fun r _ => (hg r).comp
      (hθ.comp (measurable_pi_apply r))).stronglyMeasurable.smul
        (hf.comp_measurable (by fun_prop))).aestronglyMeasurable

end MeasureTheory

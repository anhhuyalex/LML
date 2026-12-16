/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.RankedMarks

/-!
# The root step of the Parisi recursion

The analytic step of Theorem 2.9, on a canonical product space. The ranked masses `uₙ` of the root
of a Ruelle cascade are marked by i.i.d. labels `λₙ ~ ρ` and i.i.d. subtree data `sₙ ~ σ`. If the
subtree quantity `Φ(θ, s)` has, for every fixed label `θ`, the law of `exp (h θ) V(s)` (the
induction hypothesis), then `∑ uₙ Φ(λₙ, sₙ)` has the law of `exp h₀ ∑ uₙ V(sₙ)`, where
`exp (ζ h₀) = ∫ exp (ζ h) dρ`. This is the recursion `X₀ = ζ⁻¹ log E exp ζ X₁`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace SpinGlasses

variable {Ξ S : Type*} [MeasurableSpace Ξ] [MeasurableSpace S]

/-- Replacing the subtree quantity `Φ(λₙ, sₙ)` by a variable with the same conditional law given
the label does not change the law of the root sum. -/
theorem map_root_sum_replace (nu : ℕ → Measure ℝ)
    (rate : ℕ → ℝ≥0) (ρ : Measure Ξ) (σ : Measure S)
    [IsProbabilityMeasure σ] (Φ Ψ : Ξ → S → ℝ≥0∞) (hΦ : Measurable (Function.uncurry Φ))
    (hΨ : Measurable (Function.uncurry Ψ)) (h : ∀ θ, σ.map (Φ θ) = σ.map (Ψ θ)) :
    (((Measure.infinitePi fun k => Po(rate k).prod (Measure.infinitePi fun _ : ℕ => nu k)).prod
        (Measure.infinitePi fun _ : ℕ => ρ)).prod (Measure.infinitePi fun _ : ℕ => σ)).map
      (fun p => ∑' n, nthLargestAtom n (poissonCountingMeasure
        (fun k => (p.1.1 k).1) (fun k l => (p.1.1 k).2 l)) * Φ (p.1.2 n) (p.2 n)) =
    (((Measure.infinitePi fun k => Po(rate k).prod (Measure.infinitePi fun _ : ℕ => nu k)).prod
        (Measure.infinitePi fun _ : ℕ => ρ)).prod (Measure.infinitePi fun _ : ℕ => σ)).map
      (fun p => ∑' n, nthLargestAtom n (poissonCountingMeasure
        (fun k => (p.1.1 k).1) (fun k l => (p.1.1 k).2 l)) * Ψ (p.1.2 n) (p.2 n)) := by
  set μ := (Measure.infinitePi fun k => Po(rate k).prod (Measure.infinitePi fun _ : ℕ => nu k)).prod
    (Measure.infinitePi fun _ : ℕ => ρ)
  have hrep := Measure.map_prod_infinitePi_replace μ (fun x n => x.2 n)
    (by fun_prop) σ σ Φ Ψ hΦ hΨ h
  have hG : Measurable fun q : ((ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ)) × (ℕ → ℝ≥0∞) =>
      ∑' n, nthLargestAtom n (poissonCountingMeasure
        (fun k => (q.1.1 k).1) (fun k l => (q.1.1 k).2 l)) * q.2 n :=
    Measurable.tsum fun n => ((measurable_nthLargestAtom n).comp
      (measurable_poissonCountingMeasure.comp (measurable_fst.comp measurable_fst))).mul
      ((measurable_pi_apply n).comp measurable_snd)
  have hm : ∀ Φ : Ξ → S → ℝ≥0∞, Measurable (Function.uncurry Φ) →
      Measurable fun p : ((ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ)) × (ℕ → S) =>
        (p.1, fun n => Φ (p.1.2 n) (p.2 n)) := fun Φ hΦ =>
    measurable_fst.prodMk (measurable_pi_iff.2 fun n =>
      hΦ.comp (f := fun p : ((ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ)) × (ℕ → S) => (p.1.2 n, p.2 n))
        (by fun_prop))
  refine (Measure.map_map hG (hm Φ hΦ)).symm.trans ?_
  rw [hrep]
  exact Measure.map_map hG (hm Ψ hΨ)

/-- The `ζ`-moment of `exp (h θ) V(s)` over independent `θ ~ ρ` and `s ~ σ` factors.  Only
`0 ≤ ζ`, almost everywhere measurability and an s-finite `σ` are needed (the case `f = exp ∘ h` of
`lintegral_prod_rpow_mul`). -/
theorem lintegral_prod_rpow_exp_mul {ζ : ℝ} (hζ : 0 ≤ ζ) (ρ : Measure Ξ) (σ : Measure S)
    [SFinite σ] {h : Ξ → ℝ}
    (hh : AEMeasurable h ρ) {V : S → ℝ} (hV : AEMeasurable V σ)
    (hint : Integrable (fun θ => Real.exp (ζ * h θ)) ρ) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (h y.1) * V y.2) ^ ζ ∂ρ.prod σ) =
      ENNReal.ofReal (∫ θ, Real.exp (ζ * h θ) ∂ρ) * ∫⁻ s, ENNReal.ofReal (V s) ^ ζ ∂σ := by
  rw [lintegral_prod_rpow_mul (f := fun θ => Real.exp (h θ)) hζ ρ σ hh.exp hV
    (Filter.Eventually.of_forall fun θ => (Real.exp_pos _).le),
    ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun θ =>
      (Real.exp_pos _).le)]
  congr 1
  refine lintegral_congr fun θ => ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hζ, ← Real.exp_mul, mul_comm (h θ) ζ]

/-- **The root step of Theorem 2.9.** Let the ranked masses `uₙ` of ζ-Poisson blocks be marked by
i.i.d. labels `λₙ ~ ρ` and i.i.d. subtree data `sₙ ~ σ`. Suppose that for every label `θ` the
subtree quantity `Φ(θ, s)` has the law of `exp (h θ) V(s)`, with `V` positive and
`E V^ζ < ∞`, and that `E exp (ζ h) = exp (ζ h₀)`. Then `∑ uₙ Φ(λₙ, sₙ)` has the law of
`exp h₀ ∑ uₙ V(sₙ)`. -/
theorem map_root_sum_parisi {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (nu : ℕ → Measure ℝ) [∀ k, IsProbabilityMeasure (nu k)] (rate : ℕ → ℝ≥0)
    (hmu : zetaPoissonMeasure ζ = Measure.sum fun k => (rate k : ℝ≥0∞) • nu k)
    (ρ : Measure Ξ) [IsProbabilityMeasure ρ] (σ : Measure S) [IsProbabilityMeasure σ]
    (Φ : Ξ → S → ℝ≥0∞) (hΦ : Measurable (Function.uncurry Φ)) {V : S → ℝ} (hV : Measurable V)
    {h : Ξ → ℝ} (hh : Measurable h) (h₀ : ℝ)
    (hlaw : ∀ θ, σ.map (Φ θ) = σ.map (fun s => ENNReal.ofReal (Real.exp (h θ) * V s)))
    (hVpos : ∀ᵐ s ∂σ, 0 < V s)
    (hVf : ∫⁻ s, ENNReal.ofReal (V s) ^ ζ ∂σ < ∞)
    (hint : Integrable (fun θ => Real.exp (ζ * h θ)) ρ)
    (hh₀ : ∫ θ, Real.exp (ζ * h θ) ∂ρ = Real.exp (ζ * h₀)) :
    (((Measure.infinitePi fun k => Po(rate k).prod (Measure.infinitePi fun _ : ℕ => nu k)).prod
        (Measure.infinitePi fun _ : ℕ => ρ)).prod (Measure.infinitePi fun _ : ℕ => σ)).map
      (fun p => ∑' n, nthLargestAtom n (poissonCountingMeasure
        (fun k => (p.1.1 k).1) (fun k l => (p.1.1 k).2 l)) * Φ (p.1.2 n) (p.2 n)) =
    (((Measure.infinitePi fun k => Po(rate k).prod (Measure.infinitePi fun _ : ℕ => nu k)).prod
        (Measure.infinitePi fun _ : ℕ => ρ)).prod (Measure.infinitePi fun _ : ℕ => σ)).map
      (fun p => ENNReal.ofReal (Real.exp h₀) * ∑' n, nthLargestAtom n (poissonCountingMeasure
        (fun k => (p.1.1 k).1) (fun k l => (p.1.1 k).2 l)) * ENNReal.ofReal (V (p.2 n))) := by
  have hΨ : Measurable (Function.uncurry fun (θ : Ξ) (s : S) =>
      ENNReal.ofReal (Real.exp (h θ) * V s)) :=
    ENNReal.measurable_ofReal.comp (((hh.comp measurable_fst).exp).mul (hV.comp measurable_snd))
  rw [map_root_sum_replace nu rate ρ σ Φ _ hΦ hΨ hlaw]
  -- the pairs `(λₙ, sₙ)` are marks of the ranked atoms with law `ρ ⊗ σ`
  have hmarks : HasLaw (fun p : ((ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ)) × (ℕ → S) =>
      ((fun k => p.1.1 k), fun n => (p.1.2 n, p.2 n)))
      ((Measure.infinitePi fun k => Po(rate k).prod (Measure.infinitePi fun _ : ℕ => nu k)).prod
        (Measure.infinitePi fun _ : ℕ => ρ.prod σ))
      (((Measure.infinitePi fun k => Po(rate k).prod (Measure.infinitePi fun _ : ℕ => nu k)).prod
        (Measure.infinitePi fun _ : ℕ => ρ)).prod (Measure.infinitePi fun _ : ℕ => σ)) :=
    ⟨by fun_prop, Measure.prod_infinitePi_map_assoc_zip _ _ _⟩
  -- the moments of the two marks
  have hm1 := lintegral_prod_rpow_exp_mul hζ0.le ρ σ hh.aemeasurable hV.aemeasurable hint
  have hm2 : ∫⁻ y, ENNReal.ofReal (V y.2) ^ ζ ∂ρ.prod σ = ∫⁻ s, ENNReal.ofReal (V s) ^ ζ ∂σ := by
    rw [lintegral_prod _ (by fun_prop)]
    simp
  have hVpos' : ∀ᵐ y ∂ρ.prod σ, 0 < V y.2 := Measure.quasiMeasurePreserving_snd.ae hVpos
  -- Theorem 2.6 for ranked atoms, applied to both marks
  have hA := identDistrib_ranked_marked_sum hζ0 hζ1 hmu hmarks
    (X := fun y : Ξ × S => Real.exp (h y.1) * V y.2) (by fun_prop)
    (hVpos'.mono fun y hy => mul_pos (Real.exp_pos _) hy)
    (by rw [hm1]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hVf)
  have hB := (identDistrib_ranked_marked_sum hζ0 hζ1 hmu hmarks
    (X := fun y : Ξ × S => V y.2) (by fun_prop) hVpos' (by rwa [hm2])).comp
    (u := fun z => ENNReal.ofReal (Real.exp h₀) * z) (by fun_prop)
  refine hA.map_eq.trans (Eq.trans ?_ hB.map_eq.symm)
  refine congrArg (fun f => Measure.map f _) (funext fun p => ?_)
  rw [Function.comp_apply, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, hm1, hm2, hh₀,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.mul_rpow
    (Real.exp_pos _).le ENNReal.toReal_nonneg, ← Real.exp_mul,
    show ζ * h₀ * ζ⁻¹ = h₀ by field_simp]

/-- The root sum `∑ uₙ Φ(λₙ, sₙ)` is a measurable function of the root data and subtree data. -/
theorem measurable_rootMarkedSum (Φ : Ξ → S → ℝ≥0∞) (hΦ : Measurable (Function.uncurry Φ)) :
    Measurable fun q : ((ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ)) × (ℕ → S) =>
      ∑' n, nthLargestAtom n (poissonCountingMeasure
        (fun k => (q.1.1 k).1) (fun k l => (q.1.1 k).2 l)) * Φ (q.1.2 n) (q.2 n) := by
  exact Measurable.tsum fun n => ((measurable_nthLargestAtom n).comp
    (measurable_poissonCountingMeasure.comp (measurable_fst.comp measurable_fst))).mul
    (hΦ.comp (f := fun q : ((ℕ → ℕ × (ℕ → ℝ)) × (ℕ → Ξ)) × (ℕ → S) => (q.1.2 n, q.2 n))
      (by fun_prop))

end SpinGlasses

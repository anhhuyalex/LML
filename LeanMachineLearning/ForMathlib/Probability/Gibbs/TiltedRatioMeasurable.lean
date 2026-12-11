/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedTilted

/-!
# Measurability of tilted ratios in two parameters

For a jointly measurable random energy `E ω ρ` and a jointly measurable random weight `W ω ρ ε`, the
ratio `⟨exp (W ω · ε)⟩ / ⟨∫ exp (W ω · ε') dη'(ε')⟩` of Gibbs averages of the tilted measure
`μ₀.tilted (E ω)` is a measurable function of `(ω, ε)`
(`MeasureTheory.measurable_tilted_exp_div`), and so is the same ratio read on the diagonal of
independent copies of the Gibbs measure (`MeasureTheory.measurable_pi_tilted_diag_exp_div`).
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  {μ₀ : Measure α} {E : Ω → α → ℝ} {W : Ω → α → β → ℝ}

/-- **Measurability of a tilted ratio in two parameters.** For a jointly measurable random energy
`E` and a jointly measurable random weight `exp (W ω ρ ε)`, the ratio of the Gibbs average of
`ε' ↦ exp (W ω ρ ε)` to its average over `ε'` against `η'` is measurable in `(ω, ε)`. -/
theorem measurable_tilted_exp_div (hE : Measurable fun p : Ω × α => E p.1 p.2)
    (hW : Measurable fun p : Ω × α × β => W p.1 p.2.1 p.2.2) (η' : Measure β) [SFinite η'] :
    Measurable fun q : Ω × β =>
      (∫ ρ, Real.exp (W q.1 ρ q.2) ∂μ₀.tilted (E q.1)) /
        ∫ ρ, ∫ ε', Real.exp (W q.1 ρ ε') ∂η' ∂μ₀.tilted (E q.1) := by
  have hY : Measurable fun p : Ω × α => ∫ ε', Real.exp (W p.1 p.2 ε') ∂η' := by
    have h1 : Measurable fun z : (Ω × α) × β => Real.exp (W z.1.1 z.1.2 z.2) :=
      Real.measurable_exp.comp (hW.comp (show Measurable fun z : (Ω × α) × β =>
        (z.1.1, z.1.2, z.2) from (measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    exact (h1.stronglyMeasurable.integral_prod_right' (ν := η')).measurable
  have hN : Measurable fun q : Ω × β => ∫ ρ, Real.exp (W q.1 ρ q.2) ∂μ₀.tilted (E q.1) := by
    have h1 : Measurable fun z : (Ω × β) × α => E z.1.1 z.2 :=
      hE.comp (show Measurable fun z : (Ω × β) × α => (z.1.1, z.2) from
        (measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have h2 : Measurable fun z : (Ω × β) × α => Real.exp (W z.1.1 z.2 z.1.2) :=
      Real.measurable_exp.comp (hW.comp (show Measurable fun z : (Ω × β) × α =>
        (z.1.1, z.2, z.1.2) from (measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
    have := measurable_integral_tilted_dep (Ω := Ω × β) (α := α) (μ := μ₀)
      (e := fun q ρ => E q.1 ρ) (Y := fun q ρ => Real.exp (W q.1 ρ q.2)) h1 h2
    exact this
  have hZ : Measurable fun ω : Ω => ∫ ρ, ∫ ε', Real.exp (W ω ρ ε') ∂η' ∂μ₀.tilted (E ω) :=
    measurable_integral_tilted_dep (μ := μ₀) (e := E)
      (Y := fun ω ρ => ∫ ε', Real.exp (W ω ρ ε') ∂η') hE hY
  have hZ' : Measurable fun q : Ω × β =>
      ∫ ρ, ∫ ε', Real.exp (W q.1 ρ ε') ∂η' ∂μ₀.tilted (E q.1) := hZ.comp measurable_fst
  exact Measurable.div hN hZ'

/-- **Measurability of the replica-diagonal tilted ratio in two parameters.** The same for the
average over the diagonal `τ ↦ (τ k k)_k` of independent copies of the Gibbs measure. -/
theorem measurable_pi_tilted_diag_exp_div {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    {μ₀ : Measure (ι → X)} [SigmaFinite μ₀] {E : Ω → (ι → X) → ℝ} {W : Ω → (ι → X) → β → ℝ}
    (hE : Measurable fun p : Ω × (ι → X) => E p.1 p.2)
    (hW : Measurable fun p : Ω × (ι → X) × β => W p.1 p.2.1 p.2.2) (η' : Measure β) [SFinite η'] :
    Measurable fun q : Ω × β =>
      (∫ τ : ι → ι → X, Real.exp (W q.1 (fun k => τ k k) q.2)
          ∂Measure.pi fun _ : ι => μ₀.tilted (E q.1)) /
        ∫ τ : ι → ι → X, ∫ ε', Real.exp (W q.1 (fun k => τ k k) ε') ∂η'
          ∂Measure.pi fun _ : ι => μ₀.tilted (E q.1) := by
  have hd : Measurable fun τ : ι → ι → X => fun k => τ k k :=
    measurable_pi_iff.2 fun k => (measurable_pi_apply k).comp (measurable_pi_apply k)
  have hY : Measurable fun p : Ω × (ι → X) => ∫ ε', Real.exp (W p.1 p.2 ε') ∂η' := by
    have h1 : Measurable fun z : (Ω × (ι → X)) × β => Real.exp (W z.1.1 z.1.2 z.2) :=
      Real.measurable_exp.comp (hW.comp (show Measurable fun z : (Ω × (ι → X)) × β =>
        (z.1.1, z.1.2, z.2) from (measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    exact (h1.stronglyMeasurable.integral_prod_right' (ν := η')).measurable
  have hN : Measurable fun q : Ω × β => ∫ τ : ι → ι → X, Real.exp (W q.1 (fun k => τ k k) q.2)
      ∂Measure.pi fun _ : ι => μ₀.tilted (E q.1) := by
    have h1 : Measurable fun z : (Ω × β) × (ι → X) => E z.1.1 z.2 :=
      hE.comp (show Measurable fun z : (Ω × β) × (ι → X) => (z.1.1, z.2) from
        (measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have h2 : Measurable fun z : (Ω × β) × (ι → ι → X) =>
        Real.exp (W z.1.1 (fun k => z.2 k k) z.1.2) :=
      Real.measurable_exp.comp (hW.comp (show Measurable fun z : (Ω × β) × (ι → ι → X) =>
        (z.1.1, (fun k => z.2 k k), z.1.2) from (measurable_fst.comp measurable_fst).prodMk
          ((hd.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst))))
    have := measurable_integral_pi_tilted (Ω := Ω × β) (α := ι → X) (ι := ι) (μ := μ₀)
      (E := fun q ρ => E q.1 ρ) (G := fun q τ => Real.exp (W q.1 (fun k => τ k k) q.2)) h1 h2
    exact this
  have hZ : Measurable fun ω : Ω => ∫ τ : ι → ι → X, ∫ ε', Real.exp (W ω (fun k => τ k k) ε') ∂η'
      ∂Measure.pi fun _ : ι => μ₀.tilted (E ω) := by
    have h2 : Measurable fun z : Ω × (ι → ι → X) =>
        ∫ ε', Real.exp (W z.1 (fun k => z.2 k k) ε') ∂η' := by
      have h3 : Measurable fun z : (Ω × (ι → ι → X)) × β =>
          Real.exp (W z.1.1 (fun k => z.1.2 k k) z.2) :=
        Real.measurable_exp.comp (hW.comp (show Measurable fun z : (Ω × (ι → ι → X)) × β =>
          (z.1.1, (fun k => z.1.2 k k), z.2) from (measurable_fst.comp measurable_fst).prodMk
            ((hd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)))
      exact (h3.stronglyMeasurable.integral_prod_right' (ν := η')).measurable
    have := measurable_integral_pi_tilted (Ω := Ω) (α := ι → X) (ι := ι) (μ := μ₀) (E := E)
      (G := fun ω τ => ∫ ε', Real.exp (W ω (fun k => τ k k) ε') ∂η') hE h2
    exact this
  have hZ' : Measurable fun q : Ω × β => ∫ τ : ι → ι → X,
      ∫ ε', Real.exp (W q.1 (fun k => τ k k) ε') ∂η'
      ∂Measure.pi fun _ : ι => μ₀.tilted (E q.1) := hZ.comp measurable_fst
  exact Measurable.div hN hZ'

end MeasureTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The second-order variation of a quadratic functional along a coupling

For a symmetric `F`, the quadratic functional `ν ↦ ∬ F d(ν ⊗ ν)` changes between two laws `ν₀`,
`ν₁` coupled by `π` by twice its first variation `∫ (∫ F (y.2) u dν₀(u) - ∫ F (y.1) u dν₀(u)) dπ(y)`
plus a remainder which is at most `M (𝔼 d(y.1, y.2))²` if the mixed second differences of `F` are
bounded by `M d(a, a') d(b, b')`, for any cost `d` (on `ℝ`, `d(a, b) = |b - a|`). This is the
bilinear version of `ProbabilityTheory.abs_integral_compoundLaw_sub_le`.
-/

@[expose] public section

open MeasureTheory Measure

variable {X : Type*} [MeasurableSpace X] {π : Measure (X × X)} [IsProbabilityMeasure π]

/-- A double integral against two image measures is an integral against the product of the original
measures. -/
theorem integral_prod_map_map {Ω Ω' X Y E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} {ν : Measure Ω'} [SFinite ν] {f : Ω → X} {g : Ω' → Y}
    (hf : Measurable f) (hg : Measurable g) {F : X × Y → E} (hF : StronglyMeasurable F) :
    ∫ z, F z ∂(μ.map f).prod (ν.map g) = ∫ w, F (f w.1, g w.2) ∂μ.prod ν := by
  rw [Measure.map_prod_map _ _ hf hg,
    integral_map (hf.prodMap hg).aemeasurable hF.aestronglyMeasurable]
  rfl

/-- **The second-order variation of a quadratic functional along a coupling.** The mixed second
differences of `F` are measured by any cost `d` that is integrable along the coupling (for laws on
`ℝ`, `d a b = |b - a|`). -/
theorem abs_integral_prod_sub_sub_le {F : X → X → ℝ} (hF : Measurable fun z : X × X => F z.1 z.2)
    (hFs : ∀ a b, F a b = F b a) {T : Set X} (hT : ∀ᵐ y ∂π, y.1 ∈ T ∧ y.2 ∈ T) {C M : ℝ}
    (hC : ∀ a ∈ T, ∀ b ∈ T, |F a b| ≤ C) {d : X → X → ℝ}
    (hM : ∀ a ∈ T, ∀ a' ∈ T, ∀ b ∈ T, ∀ b' ∈ T,
      |F a' b' - F a b' - F a' b + F a b| ≤ M * d a a' * d b b')
    (hd : Integrable (fun y : X × X => d y.1 y.2) π) :
    |∫ z, F z.1 z.2 ∂(π.map Prod.snd).prod (π.map Prod.snd) -
        ∫ z, F z.1 z.2 ∂(π.map Prod.fst).prod (π.map Prod.fst) -
      2 * ∫ y, (∫ u, F y.2 u ∂π.map Prod.fst - ∫ u, F y.1 u ∂π.map Prod.fst) ∂π| ≤
    M * (∫ y, d y.1 y.2 ∂π) ^ 2 := by
  have hae1 : ∀ᵐ w ∂π.prod π, w.1.1 ∈ T ∧ w.1.2 ∈ T :=
    (measurePreserving_fst (μ := π) (ν := π)).quasiMeasurePreserving.ae hT
  have hae2 : ∀ᵐ w ∂π.prod π, w.2.1 ∈ T ∧ w.2.2 ∈ T :=
    (measurePreserving_snd (μ := π) (ν := π)).quasiMeasurePreserving.ae hT
  have hI : ∀ u v : X × X → X, Measurable u → Measurable v → (∀ᵐ y ∂π, u y ∈ T) →
      (∀ᵐ y ∂π, v y ∈ T) → Integrable (fun w => F (u w.1) (v w.2)) (π.prod π) :=
    fun u v hu hv h h' => .of_bound (hF.comp (hu.prodMap hv)).aestronglyMeasurable C (by
      filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae h,
        measurePreserving_snd.quasiMeasurePreserving.ae h'] with w h1 h2 using hC _ h1 _ h2)
  have hT1 : ∀ᵐ y ∂π, y.1 ∈ T := hT.mono fun y hy => hy.1
  have hT2 : ∀ᵐ y ∂π, y.2 ∈ T := hT.mono fun y hy => hy.2
  have hA := hI _ _ measurable_snd measurable_snd hT2 hT2
  have hB := hI _ _ measurable_fst measurable_snd hT1 hT2
  have hD := hI _ _ measurable_fst measurable_fst hT1 hT1
  have hE := hI _ _ measurable_snd measurable_fst hT2 hT1
  have e4 : ∫ w, F w.1.1 w.2.2 ∂π.prod π = ∫ w, F w.1.2 w.2.1 ∂π.prod π := by
    rw [← integral_prod_swap (μ := π) (ν := π) (fun w : (X × X) × (X × X) => F w.1.2 w.2.1)]
    exact integral_congr_ae (.of_forall fun w => hFs _ _)
  have hin : ∀ g : X × X → X, ∀ y : X × X,
      ∫ u, F (g y) u ∂π.map Prod.fst = ∫ y', F (g y) y'.1 ∂π := fun g y =>
    integral_map measurable_fst.aemeasurable
      (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hmid : ∫ y, (∫ u, F y.2 u ∂π.map Prod.fst - ∫ u, F y.1 u ∂π.map Prod.fst) ∂π =
      ∫ w, F w.1.2 w.2.1 ∂π.prod π - ∫ w, F w.1.1 w.2.1 ∂π.prod π := by
    simp only [hin (fun y => y.2), hin (fun y => y.1)]
    rw [integral_sub hE.integral_prod_left hD.integral_prod_left,
      ← integral_prod (fun w : (X × X) × (X × X) => F w.1.2 w.2.1) hE,
      ← integral_prod (fun w : (X × X) × (X × X) => F w.1.1 w.2.1) hD]
  have hR : ∫ w, (F w.1.2 w.2.2 - F w.1.1 w.2.2 - F w.1.2 w.2.1 + F w.1.1 w.2.1) ∂π.prod π =
      ∫ w, F w.1.2 w.2.2 ∂π.prod π - 2 * ∫ w, F w.1.2 w.2.1 ∂π.prod π +
        ∫ w, F w.1.1 w.2.1 ∂π.prod π := by
    have hAB := hA.sub hB
    have hABE := hAB.sub hE
    simp only [Pi.sub_def] at hAB hABE
    rw [integral_add hABE hD, integral_sub hAB hE, integral_sub hA hB, e4]
    ring
  rw [integral_prod_map_map measurable_snd measurable_snd hF.stronglyMeasurable,
    integral_prod_map_map measurable_fst measurable_fst hF.stronglyMeasurable, hmid,
    show ∀ a b c : ℝ, a - c - 2 * (b - c) = a - 2 * b + c by intros; ring, ← hR]
  have hbd : Integrable (fun w : (X × X) × (X × X) => M * (d w.1.1 w.1.2 * d w.2.1 w.2.2))
      (π.prod π) := (hd.mul_prod hd).const_mul M
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono_of_nonneg (.of_forall fun w => abs_nonneg _) hbd ?_).trans_eq ?_
  · filter_upwards [hae1, hae2] with w h1 h2
    have := hM _ h1.1 _ h1.2 _ h2.1 _ h2.2
    rwa [mul_assoc] at this
  · rw [integral_const_mul, integral_prod_mul (fun y : X × X => d y.1 y.2)
      (fun y : X × X => d y.1 y.2)]
    ring

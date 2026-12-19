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
  have hI : ∀ u v : (X × X) × (X × X) → X, Measurable u → Measurable v →
      (∀ᵐ w ∂π.prod π, u w ∈ T ∧ v w ∈ T) → Integrable (fun w => F (u w) (v w)) (π.prod π) :=
    fun u v hu hv h => .of_bound (hF.comp (hu.prodMk hv)).aestronglyMeasurable C
      (h.mono fun w hw => by rw [Real.norm_eq_abs]; exact hC _ hw.1 _ hw.2)
  have hA := hI (fun w => w.1.2) (fun w => w.2.2) (by fun_prop) (by fun_prop)
    (by filter_upwards [hae1, hae2] with w h1 h2 using ⟨h1.2, h2.2⟩)
  have hB := hI (fun w => w.1.1) (fun w => w.2.2) (by fun_prop) (by fun_prop)
    (by filter_upwards [hae1, hae2] with w h1 h2 using ⟨h1.1, h2.2⟩)
  have hD := hI (fun w => w.1.1) (fun w => w.2.1) (by fun_prop) (by fun_prop)
    (by filter_upwards [hae1, hae2] with w h1 h2 using ⟨h1.1, h2.1⟩)
  have hE := hI (fun w => w.1.2) (fun w => w.2.1) (by fun_prop) (by fun_prop)
    (by filter_upwards [hae1, hae2] with w h1 h2 using ⟨h1.2, h2.1⟩)
  have hFm : ∀ u v : X × X → X, Measurable u → Measurable v →
      Measurable fun w : (X × X) × (X × X) => F (u w.1) (v w.2) := fun u v hu hv =>
    hF.comp ((hu.comp measurable_fst).prodMk (hv.comp measurable_snd))
  have e1 : ∫ z, F z.1 z.2 ∂(π.map Prod.snd).prod (π.map Prod.snd) =
      ∫ w, F w.1.2 w.2.2 ∂π.prod π := by
    rw [Measure.map_prod_map _ _ measurable_snd measurable_snd,
      integral_map (measurable_snd.prodMap measurable_snd).aemeasurable hF.aestronglyMeasurable]
    rfl
  have e0 : ∫ z, F z.1 z.2 ∂(π.map Prod.fst).prod (π.map Prod.fst) =
      ∫ w, F w.1.1 w.2.1 ∂π.prod π := by
    rw [Measure.map_prod_map _ _ measurable_fst measurable_fst,
      integral_map (measurable_fst.prodMap measurable_fst).aemeasurable hF.aestronglyMeasurable]
    rfl
  have hin : ∀ g : X × X → X, ∀ y : X × X,
      ∫ u, F (g y) u ∂π.map Prod.fst = ∫ y', F (g y) y'.1 ∂π := fun g y =>
    integral_map measurable_fst.aemeasurable
      (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have e4 : ∫ w, F w.1.1 w.2.2 ∂π.prod π = ∫ w, F w.1.2 w.2.1 ∂π.prod π := by
    have := integral_prod_swap (μ := π) (ν := π) (fun w : (X × X) × (X × X) => F w.1.2 w.2.1)
    rw [← this]
    exact integral_congr_ae (.of_forall fun w => hFs _ _)
  have hmid : ∫ y, (∫ u, F y.2 u ∂π.map Prod.fst - ∫ u, F y.1 u ∂π.map Prod.fst) ∂π =
      ∫ w, F w.1.2 w.2.1 ∂π.prod π - ∫ w, F w.1.1 w.2.1 ∂π.prod π := by
    simp only [hin (fun y => y.2), hin (fun y => y.1)]
    rw [integral_sub hE.integral_prod_left hD.integral_prod_left,
      ← integral_prod (fun w : (X × X) × (X × X) => F w.1.2 w.2.1) hE,
      ← integral_prod (fun w : (X × X) × (X × X) => F w.1.1 w.2.1) hD]
  have hR : ∫ w, (F w.1.2 w.2.2 - F w.1.1 w.2.2 - F w.1.2 w.2.1 + F w.1.1 w.2.1) ∂π.prod π =
      ∫ w, F w.1.2 w.2.2 ∂π.prod π - 2 * ∫ w, F w.1.2 w.2.1 ∂π.prod π +
        ∫ w, F w.1.1 w.2.1 ∂π.prod π := by
    have hAB : Integrable (fun w : (X × X) × (X × X) => F w.1.2 w.2.2 - F w.1.1 w.2.2)
      (π.prod π) := hA.sub hB
    have hABE : Integrable (fun w : (X × X) × (X × X) =>
      F w.1.2 w.2.2 - F w.1.1 w.2.2 - F w.1.2 w.2.1) (π.prod π) := hAB.sub hE
    rw [integral_add hABE hD, integral_sub hAB hE, integral_sub hA hB, e4]
    ring
  have hmain : ∫ z, F z.1 z.2 ∂(π.map Prod.snd).prod (π.map Prod.snd) -
        ∫ z, F z.1 z.2 ∂(π.map Prod.fst).prod (π.map Prod.fst) -
      2 * ∫ y, (∫ u, F y.2 u ∂π.map Prod.fst - ∫ u, F y.1 u ∂π.map Prod.fst) ∂π =
      ∫ w, (F w.1.2 w.2.2 - F w.1.1 w.2.2 - F w.1.2 w.2.1 + F w.1.1 w.2.1) ∂π.prod π := by
    rw [e1, e0, hmid, hR]
    ring
  rw [hmain]
  have hbd : Integrable (fun w : (X × X) × (X × X) => M * (d w.1.1 w.1.2 * d w.2.1 w.2.2))
      (π.prod π) := (hd.mul_prod hd).const_mul M
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono_of_nonneg (.of_forall fun w => abs_nonneg _) hbd ?_).trans_eq ?_
  · filter_upwards [hae1, hae2] with w h1 h2
    have := hM _ h1.1 _ h1.2 _ h2.1 _ h2.2
    calc _ ≤ M * d w.1.1 w.1.2 * d w.2.1 w.2.2 := this
      _ = _ := by ring
  · rw [integral_const_mul, integral_prod_mul (fun y : X × X => d y.1 y.2)
      (fun y : X × X => d y.1 y.2)]
    ring

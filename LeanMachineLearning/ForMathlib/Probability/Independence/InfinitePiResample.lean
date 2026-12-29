/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.InfinitePiUpdate
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.ProductMeasure

/-!
# Resampling a coordinate of a mixture of product measures

Let `G i ω` be random probability measures. Given `ω`, let `x` be a sample from the product
`⨂ i, G i ω`. If the coordinate `x j` is replaced by a new sample from `G j ω`, the joint law of
`ω` and `x` does not change (`measurePreserving_update_compProd_infinitePi`). So a function that
depends on `x j` in one argument only can be integrated in this argument first:
`integral_compProd_infinitePi_apply_coord`, with versions for `[0, ∞]`-valued functions and for
events.

For an i.i.d. sequence from one random measure, `integral_compProd_infinitePi_mul_prod` integrates
out several points at once, and `integral_compProd_infinitePi_prefix` is the average of a function
of the first `n` points.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal

namespace MeasureTheory

section Mixture

variable {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] {X : ι → Type*}
  [∀ i, MeasurableSpace (X i)] {P : Measure Ω} [SFinite P] {G : ∀ i, Ω → Measure (X i)}
  [∀ i ω, IsProbabilityMeasure (G i ω)] {κ : Kernel Ω (∀ i, X i)} [IsMarkovKernel κ]
  (hκ : ∀ ω, κ ω = Measure.infinitePi fun i => G i ω) (j : ι)
  {η : Kernel (Ω × ∀ i, X i) (X j)} [IsMarkovKernel η] (hη : ∀ w, η w = G j w.1)

include hκ hη in
/-- **Resampling a coordinate of a mixture of product measures** does not change the law. Here `x`
is a sample from the product of the random measures `G i ω`, and its coordinate `j` is replaced by a
new sample from `G j ω`. -/
theorem measurePreserving_update_compProd_infinitePi :
    MeasurePreserving (fun q : (Ω × ∀ i, X i) × X j => (q.1.1, update q.1.2 j q.2))
      ((P ⊗ₘ κ) ⊗ₘ η) (P ⊗ₘ κ) := by
  have hm : Measurable fun q : (Ω × ∀ i, X i) × X j => (q.1.1, update q.1.2 j q.2) := by fun_prop
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs),
    Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left (hm hs)),
    Measure.compProd_apply hs]
  refine lintegral_congr fun ω => ?_
  have h := measurePreserving_update_infinitePi (fun i => G i ω) j
  have hs' := (measurable_prodMk_left (x := ω)) hs
  rw [hκ, ← h.measure_preimage hs'.nullMeasurableSet, Measure.prod_apply (h.measurable hs')]
  exact lintegral_congr fun σ => by rw [hη]; rfl

include hκ in
/-- **Integrating out a coordinate of a mixture of product measures.**  If `Φ (ω, x) t` does not
depend on the coordinate `x j`, then the averages of `Φ (ω, x) (x j)` and of
`∫ Φ (ω, x) t G j ω (dt)` agree. -/
theorem integral_compProd_infinitePi_apply_coord {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hG : Measurable (G j)) {Φ : (Ω × ∀ i, X i) → X j → E}
    (hΦ : ∀ ω σ y x, Φ (ω, update σ j y) x = Φ (ω, σ) x)
    (hf : Integrable (fun w => Φ w (w.2 j)) (P ⊗ₘ κ)) :
    ∫ w, Φ w (w.2 j) ∂(P ⊗ₘ κ) = ∫ w, ∫ x, Φ w x ∂G j w.1 ∂(P ⊗ₘ κ) := by
  let η : Kernel (Ω × ∀ i, X i) (X j) := ⟨fun w => G j w.1, hG.comp measurable_fst⟩
  have : IsMarkovKernel η := ⟨fun w => inferInstanceAs (IsProbabilityMeasure (G j w.1))⟩
  have h := measurePreserving_update_compProd_infinitePi (P := P) hκ j (η := η) fun _ => rfl
  have h1 := h.integrable_comp_of_integrable hf
  simp only [comp_def, update_self, hΦ] at h1
  refine Eq.trans ?_ (Measure.integral_compProd h1)
  rw [← h.hasLaw.integral_comp hf.aestronglyMeasurable]
  simp only [comp_def, update_self, hΦ]

include hκ in
/-- The version of `integral_compProd_infinitePi_apply_coord` for functions with values in
`[0, ∞]`. -/
theorem lintegral_compProd_infinitePi_apply_coord (hG : Measurable (G j))
    {Φ : (Ω × ∀ i, X i) → X j → ℝ≥0∞} (hm : Measurable (uncurry Φ))
    (hΦ : ∀ ω σ y x, Φ (ω, update σ j y) x = Φ (ω, σ) x) :
    ∫⁻ w, Φ w (w.2 j) ∂(P ⊗ₘ κ) = ∫⁻ w, ∫⁻ x, Φ w x ∂G j w.1 ∂(P ⊗ₘ κ) := by
  let η : Kernel (Ω × ∀ i, X i) (X j) := ⟨fun w => G j w.1, hG.comp measurable_fst⟩
  have : IsMarkovKernel η := ⟨fun w => inferInstanceAs (IsProbabilityMeasure (G j w.1))⟩
  have h := measurePreserving_update_compProd_infinitePi (P := P) hκ j (η := η) fun _ => rfl
  have hm' : Measurable fun w : Ω × (∀ i, X i) => Φ w (w.2 j) :=
    hm.comp (show Measurable fun w : Ω × (∀ i, X i) => (w, w.2 j) by fun_prop)
  refine Eq.trans ?_ (Measure.lintegral_compProd (κ := η) hm)
  rw [← h.lintegral_comp hm']
  simp only [update_self, hΦ, uncurry]

include hκ in
/-- The version of `integral_compProd_infinitePi_apply_coord` for events. -/
theorem measure_compProd_infinitePi_apply_coord (hG : Measurable (G j))
    {C : Set ((Ω × ∀ i, X i) × X j)} (hC : MeasurableSet C)
    (hi : ∀ ω σ y x, ((ω, update σ j y), x) ∈ C ↔ ((ω, σ), x) ∈ C) :
    (P ⊗ₘ κ) {w | (w, w.2 j) ∈ C} = ∫⁻ w, G j w.1 {x | (w, x) ∈ C} ∂(P ⊗ₘ κ) := by
  have h := lintegral_compProd_infinitePi_apply_coord (P := P) hκ j hG
    (Φ := fun w x => C.indicator 1 (w, x)) (measurable_one.indicator hC)
    fun ω σ y x => Set.indicator_eq_indicator (hi ω σ y x) rfl
  have hm : MeasurableSet {w : Ω × (∀ i, X i) | (w, w.2 j) ∈ C} :=
    (show Measurable fun w : Ω × (∀ i, X i) => (w, w.2 j) by fun_prop) hC
  refine (lintegral_indicator_one hm).symm.trans (h.trans (lintegral_congr fun w => ?_))
  exact lintegral_indicator_one (measurable_prodMk_left hC)

include hκ in
/-- Let `B` be an event for a sample `x` from the mixture, and suppose that on `B` the measure of
the points that can replace `x j` in `B` is at most `W`.  Then the probability of `B ∩ {W ≤ δ}` is
at most `δ`. -/
theorem measure_inter_le_of_measure_update_mem_le [IsProbabilityMeasure P] (hG : Measurable (G j))
    {B : Set (Ω × ∀ i, X i)} (hB : MeasurableSet B) {W : (Ω × ∀ i, X i) → ℝ≥0∞}
    (hBW : ∀ᵐ w ∂(P ⊗ₘ κ), w ∈ B → G j w.1 {x | (w.1, update w.2 j x) ∈ B} ≤ W w) (δ : ℝ≥0∞) :
    (P ⊗ₘ κ) (B ∩ {w | W w ≤ δ}) ≤ δ := by
  let η : Kernel (Ω × ∀ i, X i) (X j) := ⟨fun w => G j w.1, hG.comp measurable_fst⟩
  have hη : IsMarkovKernel η := ⟨fun w => inferInstanceAs (IsProbabilityMeasure (G j w.1))⟩
  have hB' : MeasurableSet {q : (Ω × ∀ i, X i) × X j | (q.1.1, update q.1.2 j q.2) ∈ B} :=
    (show Measurable fun q : (Ω × ∀ i, X i) × X j => (q.1.1, update q.1.2 j q.2) by fun_prop) hB
  let m : (Ω × ∀ i, X i) → ℝ≥0∞ := fun w => G j w.1 {x | (w.1, update w.2 j x) ∈ B}
  have hm : Measurable m := Kernel.measurable_kernel_prodMk_left (κ := η) hB'
  have hmk : ∀ ω σ y, m (ω, update σ j y) = m (ω, σ) := fun ω σ y => by simp only [m, update_idem]
  have h1 := measure_compProd_infinitePi_apply_coord (P := P) hκ j hG
    (C := {q | m q.1 ≤ δ ∧ (q.1.1, update q.1.2 j q.2) ∈ B})
    ((measurableSet_le (hm.comp measurable_fst) measurable_const).inter hB') fun ω σ y x => by
      simp only [Set.mem_ofPred_eq, hmk, update_idem]
  calc (P ⊗ₘ κ) (B ∩ {w | W w ≤ δ}) ≤ (P ⊗ₘ κ) {w | m w ≤ δ ∧ (w.1, update w.2 j (w.2 j)) ∈ B} :=
        measure_mono_ae (by
          filter_upwards [hBW] with w hw h
          exact ⟨(hw h.1).trans h.2, by rw [update_eq_self]; exact h.1⟩)
    _ = ∫⁻ w, G j w.1 {x | m w ≤ δ ∧ (w.1, update w.2 j x) ∈ B} ∂(P ⊗ₘ κ) := h1
    _ ≤ ∫⁻ _, δ ∂(P ⊗ₘ κ) := lintegral_mono fun w => by
        by_cases h : m w ≤ δ
        · simp only [h, true_and]; exact h
        · simp [h]
    _ = δ := by simp

end Mixture

/-- **Integrating out further points of a sample.**  Let `H` and the functions `v i` depend on `ω`
and on the first `n` points of a sample `σ` from the random measure `G ω`.  In the average of
`H * ∏ i, v i (σ (n + i))` the factors can be replaced by their integrals against `G ω`. -/
theorem integral_compProd_infinitePi_mul_prod {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → Measure X} [∀ ω, IsProbabilityMeasure (G ω)] {κ : Kernel Ω (ℕ → X)} [IsMarkovKernel κ]
    (hκ : ∀ ω, κ ω = Measure.infinitePi fun _ : ℕ => G ω) (hG : Measurable G) {n k : ℕ}
    {𝕜 : Type*} [RCLike 𝕜] {H : Ω × (ℕ → X) → 𝕜} (hH : Measurable H) {C : ℝ}
    (hC : ∀ w, ‖H w‖ ≤ C)
    (hHn : ∀ ω σ i y, n ≤ i → H (ω, update σ i y) = H (ω, σ))
    {v : Fin k → Ω × (ℕ → X) → X → 𝕜} (hv : ∀ i, Measurable (uncurry (v i))) {D : ℝ}
    (hD : ∀ i w x, ‖v i w x‖ ≤ D)
    (hvn : ∀ i ω σ i' y, n ≤ i' → v i (ω, update σ i' y) = v i (ω, σ)) :
    ∫ w, H w * ∏ i : Fin k, v i w (w.2 (n + i)) ∂(P ⊗ₘ κ) =
      ∫ w, H w * ∏ i : Fin k, ∫ x, v i w x ∂G w.1 ∂(P ⊗ₘ κ) := by
  let η : Kernel (Ω × (ℕ → X)) X := ⟨fun w => G w.1, hG.comp measurable_fst⟩
  have hη : IsMarkovKernel η := ⟨fun w => inferInstanceAs (IsProbabilityMeasure (G w.1))⟩
  induction k generalizing H C with
  | zero => simp
  | succ k ih =>
    have hVm : Measurable fun w => ∫ x, v (Fin.last k) w x ∂G w.1 :=
      (StronglyMeasurable.integral_kernel_prod_right' (κ := η)
        (hv (Fin.last k)).stronglyMeasurable).measurable
    have hVb : ∀ w : Ω × (ℕ → X), ‖∫ x, v (Fin.last k) w x ∂G w.1‖ ≤ D := fun w => by
      simpa using norm_integral_le_of_norm_le_const (μ := G w.1) (f := v (Fin.last k) w) (C := D)
        (ae_of_all _ (hD _ w))
    have hp : Measurable fun w : Ω × (ℕ → X) => ∏ i : Fin k, v i.castSucc w (w.2 (n + i)) :=
      Finset.measurable_prod _ fun i _ => (hv _).comp
        (show Measurable fun w : Ω × (ℕ → X) => (w, w.2 (n + i)) by fun_prop)
    have hb : ∀ w : Ω × (ℕ → X), ‖H w * (∏ i : Fin k, v i.castSucc w (w.2 (n + i))) *
        v (Fin.last k) w (w.2 (n + k))‖ ≤ C * D ^ k * D := fun w => by
      have hC0 := (norm_nonneg _).trans (hC w)
      have hD0 := (norm_nonneg _).trans (hD (Fin.last k) w (w.2 0))
      rw [norm_mul, norm_mul, norm_prod]
      refine mul_le_mul (mul_le_mul (hC w) ?_ (by positivity) hC0) (hD _ w _) (norm_nonneg _)
        (by positivity)
      exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hD _ w _).trans (by simp)
    have hl : Measurable fun w : Ω × (ℕ → X) => v (Fin.last k) w (w.2 (n + k)) :=
      (hv _).comp (show Measurable fun w : Ω × (ℕ → X) => (w, w.2 (n + k)) by fun_prop)
    have h1 := integral_compProd_infinitePi_apply_coord (P := P) (X := fun _ : ℕ => X)
      (G := fun _ => G) hκ (n + k) hG
      (Φ := fun w x => H w * (∏ i : Fin k, v i.castSucc w (w.2 (n + i))) * v (Fin.last k) w x)
      (fun ω σ y x => ?_)
      (.of_bound ((hH.mul hp).mul hl).aestronglyMeasurable (C * D ^ k * D) (ae_of_all _ hb))
    · have h2 := ih (H := fun w => H w * ∫ x, v (Fin.last k) w x ∂G w.1) (hH.mul hVm) (C := C * D)
        (fun w => by
          rw [norm_mul]
          exact mul_le_mul (hC w) (hVb w) (norm_nonneg _) ((norm_nonneg _).trans (hC w)))
        (fun ω σ i y hi => by simp only [hHn ω σ i y hi, hvn _ ω σ i y hi])
        (v := fun i => v i.castSucc) (fun i => hv _) (fun i => hD _) fun i => hvn _
      simp only [Fin.prod_univ_castSucc, Fin.val_last, Fin.val_castSucc]
      calc _ = _ := integral_congr_ae (ae_of_all _ fun w => by ring)
        _ = _ := h1
        _ = _ := integral_congr_ae (ae_of_all _ fun w => by
          beta_reduce; rw [integral_const_mul]; ring)
        _ = _ := h2
        _ = _ := integral_congr_ae (ae_of_all _ fun w => by ring)
    · simp only [hHn ω σ _ y (Nat.le_add_right n k), hvn _ ω σ _ y (Nat.le_add_right n k)]
      congr 2
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [update_of_ne (by omega)]

/-- **Integrating out further points of a sample**, for functions `H` and `v i` of `ω` and of the
first `n` points of the sample `σ`. -/
theorem integral_compProd_infinitePi_prefix_mul_prod {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → Measure X} [∀ ω, IsProbabilityMeasure (G ω)] {κ : Kernel Ω (ℕ → X)} [IsMarkovKernel κ]
    (hκ : ∀ ω, κ ω = Measure.infinitePi fun _ : ℕ => G ω) (hG : Measurable G) {n k : ℕ}
    {𝕜 : Type*} [RCLike 𝕜] {H : Ω × (Fin n → X) → 𝕜} (hH : Measurable H) {C : ℝ}
    (hC : ∀ ω (σ : ℕ → X), ‖H (ω, fun j => σ j)‖ ≤ C)
    {v : Fin k → Ω × (Fin n → X) → X → 𝕜} (hv : ∀ i, Measurable (uncurry (v i))) {D : ℝ}
    (hD : ∀ i q x, ‖v i q x‖ ≤ D) :
    ∫ w, H (w.1, fun j => w.2 j) * ∏ i : Fin k, v i (w.1, fun j => w.2 j) (w.2 (n + i)) ∂(P ⊗ₘ κ) =
      ∫ w, H (w.1, fun j => w.2 j) * ∏ i : Fin k, ∫ x, v i (w.1, fun j => w.2 j) x ∂G w.1
        ∂(P ⊗ₘ κ) := by
  have hr : Measurable fun w : Ω × (ℕ → X) => (w.1, fun j : Fin n => w.2 j) := by fun_prop
  have hup (σ : ℕ → X) (i : ℕ) (y : X) (hi : n ≤ i) :
      (fun j : Fin n => update σ i y j) = fun j : Fin n => σ j :=
    funext fun j => update_of_ne (by omega) _ _
  exact integral_compProd_infinitePi_mul_prod (H := fun w => H (w.1, fun j => w.2 j))
    (v := fun i w x => v i (w.1, fun j => w.2 j) x) hκ hG (hH.comp hr) (fun w => hC w.1 w.2)
    (fun ω σ i y hi => by simp only [hup σ i y hi])
    (fun i => (hv i).comp (hr.prodMap measurable_id)) (fun i w x => hD i _ x)
    fun i ω σ i' y hi => by simp only [hup σ i' y hi]

/-- **Averages of functions of the first `n` sample points.**  If `σ` is an i.i.d. sequence from the
random measure `G`, the average of a function of `ω` and of `σ 0, …, σ (n - 1)` is an integral
against the product of `n` copies of `G ω`. -/
theorem integral_compProd_infinitePi_prefix {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} [SFinite P]
    {G : Ω → Measure X} [∀ ω, IsProbabilityMeasure (G ω)] {κ : Kernel Ω (ℕ → X)} [IsMarkovKernel κ]
    (hκ : ∀ ω, κ ω = Measure.infinitePi fun _ : ℕ => G ω) {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Ω → (Fin n → X) → F}
    (hg : StronglyMeasurable (uncurry g))
    (hi : Integrable (fun w : Ω × (ℕ → X) => g w.1 fun i : Fin n => w.2 i) (P ⊗ₘ κ)) :
    ∫ w, g w.1 (fun i : Fin n => w.2 i) ∂(P ⊗ₘ κ) =
      ∫ ω, ∫ σ, g ω σ ∂Measure.pi (fun _ : Fin n => G ω) ∂P := by
  rw [Measure.integral_compProd hi]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [hκ]
  exact (Measure.measurePreserving_prefixMap (G ω) n).hasLaw.integral_comp (f := g ω)
    (hg.comp_measurable measurable_prodMk_left).aestronglyMeasurable

end MeasureTheory

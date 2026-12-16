/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Resampling a coordinate of an infinite product measure

For the infinite product `P = ⊗_i ν_i` and a function `Φ τ x` that ignores the `k`th coordinate of
`τ`, `E Φ(τ, τ_k) = E ∫ Φ(τ, x) dν_k(x)`. This is the step where, in Talagrand's proof of
Lemma 6.5.4, the new term of the Hamiltonian is a fresh independent copy. The proof uses the
independence of the coordinate `k` from the other coordinates
(`iIndepFun.indepFun_set_of_disjoint`), so no finite-dimensional reduction is needed.

`integral_compProd_infinitePi_apply_coord` is the version for a sample from a random measure,
`measure_compProd_infinitePi_apply_coord` is the same statement for events,
`integral_compProd_infinitePi_mul_prod` resamples several points at once, and
`integral_compProd_infinitePi_prefix` is the average of a function of the first `n` points.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function

namespace MeasureTheory

variable {κ T : Type*} [DecidableEq κ] [MeasurableSpace T]

/-- **Resampling a coordinate of an infinite product.** If `Φ τ x` does not depend on the `k`th
coordinate of `τ`, then `E Φ(τ, τ_k)` equals `E ∫ Φ(τ, x) dν_k(x)`: replacing the `k`th coordinate
by an independent copy does not change the expectation. -/
theorem integral_apply_coord_eq_integral_integral_infinitePi (ν : κ → Measure T)
    [∀ i, IsProbabilityMeasure (ν i)] (k : κ) (Φ : (κ → T) → T → ℝ)
    (hΦ : ∀ τ s x, Φ (update τ k s) x = Φ τ x) (hm : Measurable (uncurry Φ))
    (hint : Integrable (fun τ => Φ τ (τ k)) (Measure.infinitePi ν)) :
    ∫ τ, Φ τ (τ k) ∂Measure.infinitePi ν =
      ∫ τ, ∫ x, Φ τ x ∂ν k ∂Measure.infinitePi ν := by
  set P := Measure.infinitePi ν with hP
  have hne : Nonempty T := nonempty_of_isProbabilityMeasure (ν k)
  obtain ⟨d⟩ := hne
  set X : (κ → T) → T := fun τ => τ k with hX
  set Y : (κ → T) → (κ → T) := fun τ => update τ k d with hY
  have hXm : Measurable X := measurable_pi_apply k
  have hYm : Measurable Y := measurable_update_left
  have hind : IndepFun X Y P := by
    have h := iIndepFun_infinitePi (Ω := fun _ : κ => T) (P := ν) (X := fun _ => id)
      (fun _ => measurable_id)
    have h2 := h.indepFun_set_of_disjoint (fun i => measurable_pi_apply i) {k} {k}ᶜ
      disjoint_compl_right
    let g : (({k}ᶜ : Set κ) → T) → (κ → T) := fun b i => if hi : i = k then d else b ⟨i, hi⟩
    have hg : Measurable g := measurable_pi_iff.2 fun i => by
      by_cases hi : i = k
      · simp [g, hi]
      · simpa [g, hi] using measurable_pi_apply (⟨i, hi⟩ : ({k}ᶜ : Set κ))
    have hA : Measurable (fun a : (({k} : Set κ) → T) => a ⟨k, rfl⟩) :=
      measurable_pi_apply (⟨k, rfl⟩ : ({k} : Set κ))
    have h3 := h2.comp hA hg
    have hYeq : Y = fun τ => g (fun i : ({k}ᶜ : Set κ) => τ i) := by
      funext τ i
      by_cases hi : i = k
      · simp [hY, g, hi]
      · simp [hY, g, hi]
    rw [hYeq]
    exact h3
  have hlaw : P.map (fun τ => (X τ, Y τ)) = (ν k).prod (P.map Y) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hYm.aemeasurable).1 hind,
      hP, Measure.infinitePi_map_eval]
  set F : T × (κ → T) → ℝ := fun z => Φ z.2 z.1 with hF
  have hFm : Measurable F := hm.comp (measurable_snd.prodMk measurable_fst)
  have hXY : Measurable fun τ : κ → T => (X τ, Y τ) := hXm.prodMk hYm
  have hFXY : ∀ τ, F (X τ, Y τ) = Φ τ (τ k) := fun τ => hΦ τ d (τ k)
  have hint' : Integrable F ((ν k).prod (P.map Y)) := by
    rw [← hlaw, integrable_map_measure hFm.aestronglyMeasurable hXY.aemeasurable]
    exact hint.congr (ae_of_all _ fun τ => (hFXY τ).symm)
  calc ∫ τ, Φ τ (τ k) ∂P = ∫ τ, F (X τ, Y τ) ∂P := by simp only [hFXY]
    _ = ∫ z, F z ∂P.map (fun τ => (X τ, Y τ)) :=
        (integral_map hXY.aemeasurable hFm.aestronglyMeasurable).symm
    _ = ∫ z, F z ∂(ν k).prod (P.map Y) := by rw [hlaw]
    _ = ∫ y, ∫ x, Φ y x ∂ν k ∂P.map Y := integral_prod_symm _ hint'
    _ = ∫ τ, ∫ x, Φ (Y τ) x ∂ν k ∂P :=
        integral_map hYm.aemeasurable
          ((MeasureTheory.StronglyMeasurable.integral_prod_right' (ν := ν k)
            hm.stronglyMeasurable).aestronglyMeasurable)
    _ = ∫ τ, ∫ x, Φ τ x ∂ν k ∂P := by simp only [hY, hΦ]

/-- **Resampling a point of a sample from a random measure.**  Let `σ` be a sample from the random
measure `G ω`.  If `Φ (ω, σ) x` does not depend on the point `σ i`, then the averages of
`Φ (ω, σ) (σ i)` and of `∫ Φ (ω, σ) x G ω (dx)` agree. -/
theorem integral_compProd_infinitePi_apply_coord {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → Measure X} [∀ ω, IsProbabilityMeasure (G ω)] {κ : Kernel Ω (ℕ → X)} [IsMarkovKernel κ]
    (hκ : ∀ ω, κ ω = Measure.infinitePi fun _ : ℕ => G ω) (hG : Measurable G) (i : ℕ)
    {Φ : Ω × (ℕ → X) → X → ℝ} (hΦ : Measurable (uncurry Φ)) {C : ℝ} (hC : ∀ w x, |Φ w x| ≤ C)
    (hi : ∀ ω σ y x, Φ (ω, update σ i y) x = Φ (ω, σ) x) :
    ∫ w, Φ w (w.2 i) ∂(P ⊗ₘ κ) = ∫ w, ∫ x, Φ w x ∂G w.1 ∂(P ⊗ₘ κ) := by
  let η : Kernel (Ω × (ℕ → X)) X := ⟨fun w => G w.1, hG.comp measurable_fst⟩
  have : IsMarkovKernel η := ⟨fun w => inferInstanceAs (IsProbabilityMeasure (G w.1))⟩
  have h1 : StronglyMeasurable fun w => ∫ x, Φ w x ∂G w.1 :=
    StronglyMeasurable.integral_kernel_prod_right' (κ := η) hΦ.stronglyMeasurable
  have h2 : Measurable fun w : Ω × (ℕ → X) => Φ w (w.2 i) :=
    hΦ.comp (measurable_id.prodMk ((measurable_pi_apply i).comp measurable_snd))
  rw [Measure.integral_compProd (.of_bound h2.aestronglyMeasurable C (ae_of_all _ fun w => hC _ _)),
    Measure.integral_compProd (.of_bound h1.aestronglyMeasurable C (ae_of_all _ fun w => by
      simpa using norm_integral_le_of_norm_le_const (μ := G w.1) (f := Φ w) (C := C)
        (ae_of_all _ (hC w))))]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  beta_reduce
  rw [hκ]
  exact integral_apply_coord_eq_integral_integral_infinitePi (fun _ => G ω) i
    (fun σ x => Φ (ω, σ) x) (hi ω)
    (hΦ.comp (show Measurable fun p : (ℕ → X) × X => ((ω, p.1), p.2) by fun_prop))
    (.of_bound (h2.comp measurable_prodMk_left).aestronglyMeasurable C
      (ae_of_all _ fun σ => hC _ _))

/-- **Resampling a point of a sample from a random measure, for events.**  Let `σ` be a sample from
the random measure `G ω`, and let the condition `((ω, σ), x) ∈ C` not depend on the point `σ i`.
The probability of `((ω, σ), σ i) ∈ C` is the average of the `G ω`-measure of the points `x` with
`((ω, σ), x) ∈ C`. -/
theorem measure_compProd_infinitePi_apply_coord {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → Measure X} [∀ ω, IsProbabilityMeasure (G ω)] {κ : Kernel Ω (ℕ → X)} [IsMarkovKernel κ]
    (hκ : ∀ ω, κ ω = Measure.infinitePi fun _ : ℕ => G ω) (hG : Measurable G) (i : ℕ)
    {C : Set ((Ω × (ℕ → X)) × X)} (hC : MeasurableSet C)
    (hi : ∀ ω σ y x, ((ω, update σ i y), x) ∈ C ↔ ((ω, σ), x) ∈ C) :
    (P ⊗ₘ κ) {w | (w, w.2 i) ∈ C} = ∫⁻ w, G w.1 {x | (w, x) ∈ C} ∂(P ⊗ₘ κ) := by
  let η : Kernel (Ω × (ℕ → X)) X := ⟨fun w => G w.1, hG.comp measurable_fst⟩
  have hη : IsMarkovKernel η := ⟨fun w => inferInstanceAs (IsProbabilityMeasure (G w.1))⟩
  have hm : Measurable fun w : Ω × (ℕ → X) => G w.1 {x | (w, x) ∈ C} :=
    Kernel.measurable_kernel_prodMk_left (κ := η) hC
  have hm' : MeasurableSet {w : Ω × (ℕ → X) | (w, w.2 i) ∈ C} :=
    (show Measurable fun w : Ω × (ℕ → X) => (w, w.2 i) by fun_prop) hC
  have h := integral_compProd_infinitePi_apply_coord (P := P) hκ hG i
    (Φ := fun w x => C.indicator 1 (w, x)) (measurable_one.indicator hC) (C := 1)
    (fun w x => by by_cases hx : (w, x) ∈ C <;> simp [hx])
    (fun ω σ y x => by
      by_cases hx : ((ω, σ), x) ∈ C
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((hi ω σ y x).2 hx)]; rfl
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun h => hx ((hi ω σ y x).1 h)])
  have h1 : ∀ w : Ω × (ℕ → X), ∫ x, C.indicator (1 : (Ω × (ℕ → X)) × X → ℝ) (w, x) ∂G w.1 =
      (G w.1 {x | (w, x) ∈ C}).toReal := fun w =>
    integral_indicator_one (measurable_prodMk_left hC)
  have h2 : ∫ w, C.indicator (1 : (Ω × (ℕ → X)) × X → ℝ) (w, w.2 i) ∂(P ⊗ₘ κ) =
      ((P ⊗ₘ κ) {w | (w, w.2 i) ∈ C}).toReal := integral_indicator_one hm'
  rw [h2] at h
  simp only [h1] at h
  rw [integral_toReal hm.aemeasurable (ae_of_all _ fun w => measure_lt_top _ _)] at h
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ne_of_lt ?_)).1 h
  exact (lintegral_mono fun w => prob_le_one).trans_lt (by simp)

/-- **Integrating out further points of a sample.**  Let `H` and the functions `v i` depend on `ω`
and on the first `n` points of a sample `σ` from the random measure `G ω`.  In the average of
`H * ∏ i, v i (σ (n + i))` the factors can be replaced by their integrals against `G ω`. -/
theorem integral_compProd_infinitePi_mul_prod {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → Measure X} [∀ ω, IsProbabilityMeasure (G ω)] {κ : Kernel Ω (ℕ → X)} [IsMarkovKernel κ]
    (hκ : ∀ ω, κ ω = Measure.infinitePi fun _ : ℕ => G ω) (hG : Measurable G) {n k : ℕ}
    {H : Ω × (ℕ → X) → ℝ} (hH : Measurable H) {C : ℝ} (hC : ∀ w, |H w| ≤ C)
    (hHn : ∀ ω σ i y, n ≤ i → H (ω, update σ i y) = H (ω, σ))
    {v : Fin k → Ω × (ℕ → X) → X → ℝ} (hv : ∀ i, Measurable (uncurry (v i))) {D : ℝ}
    (hD : ∀ i w x, |v i w x| ≤ D)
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
    have hVb : ∀ w : Ω × (ℕ → X), |∫ x, v (Fin.last k) w x ∂G w.1| ≤ D := fun w => by
      simpa using norm_integral_le_of_norm_le_const (μ := G w.1) (f := v (Fin.last k) w) (C := D)
        (ae_of_all _ (hD _ w))
    have hp : Measurable fun w : Ω × (ℕ → X) => ∏ i : Fin k, v i.castSucc w (w.2 (n + i)) :=
      Finset.measurable_prod _ fun i _ => (hv _).comp
        (show Measurable fun w : Ω × (ℕ → X) => (w, w.2 (n + i)) by fun_prop)
    have h1 := integral_compProd_infinitePi_apply_coord (P := P) hκ hG (n + k)
      (Φ := fun w x => H w * (∏ i : Fin k, v i.castSucc w (w.2 (n + i))) * v (Fin.last k) w x)
      (C := C * D ^ k * D) (((hH.mul hp).comp measurable_fst).mul (hv _)) (fun w x => ?_)
      fun ω σ y x => ?_
    · have h2 := ih (H := fun w => H w * ∫ x, v (Fin.last k) w x ∂G w.1) (hH.mul hVm) (C := C * D)
        (fun w => by
          rw [abs_mul]
          exact mul_le_mul (hC w) (hVb w) (abs_nonneg _) ((abs_nonneg _).trans (hC w)))
        (fun ω σ i y hi => by simp only [hHn ω σ i y hi, hvn _ ω σ i y hi])
        (v := fun i => v i.castSucc) (fun i => hv _) (fun i => hD _) fun i => hvn _
      simp only [Fin.prod_univ_castSucc, Fin.val_last, Fin.val_castSucc]
      calc _ = _ := integral_congr_ae (ae_of_all _ fun w => by ring)
        _ = _ := h1
        _ = _ := integral_congr_ae (ae_of_all _ fun w => by
          beta_reduce; rw [integral_const_mul]; ring)
        _ = _ := h2
        _ = _ := integral_congr_ae (ae_of_all _ fun w => by ring)
    · have hC0 := (abs_nonneg _).trans (hC w)
      have hD0 := (abs_nonneg _).trans (hD (Fin.last k) w x)
      rw [abs_mul, abs_mul, Finset.abs_prod]
      refine mul_le_mul (mul_le_mul (hC w) ?_ (by positivity) hC0) (hD _ w x) (abs_nonneg _)
        (by positivity)
      exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hD _ w _).trans (by simp)
    · simp only [hHn ω σ _ y (Nat.le_add_right n k), hvn _ ω σ _ y (Nat.le_add_right n k)]
      congr 2
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [update_of_ne (by omega)]

/-- **Averages of functions of the first `n` sample points.**  If `σ` is an i.i.d. sequence from the
random measure `G`, the average of a function of `ω` and of `σ 0, …, σ (n - 1)` is an integral
against the product of `n` copies of `G ω`. -/
theorem integral_compProd_infinitePi_prefix {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → Measure X} [∀ ω, IsProbabilityMeasure (G ω)] {κ : Kernel Ω (ℕ → X)} [IsMarkovKernel κ]
    (hκ : ∀ ω, κ ω = Measure.infinitePi fun _ : ℕ => G ω) {n : ℕ} {g : Ω → (Fin n → X) → ℝ}
    (hg : Measurable (uncurry g)) {C : ℝ} (hC : ∀ ω σ, |g ω σ| ≤ C) :
    ∫ w, g w.1 (fun i : Fin n => w.2 i) ∂(P ⊗ₘ κ) =
      ∫ ω, ∫ σ, g ω σ ∂Measure.pi (fun _ : Fin n => G ω) ∂P := by
  rw [Measure.integral_compProd]
  · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [hκ]
    exact (Measure.measurePreserving_prefixMap (G ω) n).hasLaw.integral_comp (f := g ω)
      (hg.comp measurable_prodMk_left).aestronglyMeasurable
  · exact .of_bound (hg.comp (show Measurable fun w : Ω × (ℕ → X) =>
      (w.1, fun i : Fin n => w.2 i) by fun_prop)).aestronglyMeasurable C
      (ae_of_all _ fun w => hC _ _)

end MeasureTheory

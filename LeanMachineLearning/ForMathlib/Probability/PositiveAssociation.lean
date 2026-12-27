/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProductMeasure
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.FiniteCoordinateApproximation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ChebyshevAssociation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.TendstoMul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.ProductMeasure

/-!
# Positively associated measures

A measure `μ` on a preordered space is *positively associated* if two increasing functions are never
negatively correlated under `μ`. If any two points are comparable, every `μ` has this property, by
Chebyshev's association inequality. It is preserved by products and by monotone maps. Hence
increasing functions of independent random variables are positively correlated, which is Harris'
inequality. No density and no lattice condition is needed, and the index type of the product may be
uncountable.

Tau Ceti has the case of upper sets under a countable product of measures on `Prop`
(`TauCeti.infinitePi_mul_le_of_isUpperSet`), which follows from `of_total`, `infinitePi` and
`measure_mul_le_of_isUpperSet`.

## Main definitions

* `ProbabilityTheory.IsPositivelyAssociated`: positively associated measures.

## Main results

* `ProbabilityTheory.IsPositivelyAssociated.of_total`, `….map`, `….prod`, `….pi`,
  `….infinitePi`: total preorders, monotone images, finite and infinite products.
* `ProbabilityTheory.IsPositivelyAssociated.measure_mul_le_of_isUpperSet`: increasing events.
* `ProbabilityTheory.IsPositivelyAssociated.integral_mul_integral_le`: the inequality for unbounded
  functions.

## Implementation notes

The functions in the definition are Borel measurable. The class of functions could be enlarged to
almost everywhere strongly measurable monotone functions.

## References

* T. E. Harris, *A lower bound for the critical probability in a certain percolation process*,
  Proc. Cambridge Philos. Soc. 56 (1960).
* J. D. Esary, F. Proschan and D. W. Walkup, *Association of random variables, with applications*,
  Ann. Math. Statist. 38 (1967).
* R. van Handel, *Probability in High Dimension*, Problem 2.11 (c).
-/

open Filter MeasureTheory
open scoped Topology

public section

namespace ProbabilityTheory

/-- A measure on a preordered space is **positively associated** if bounded increasing functions are
nonnegatively correlated: `∫ f * ∫ g ≤ ∫ f g`. -/
@[expose]
def IsPositivelyAssociated {α : Type*} [Preorder α] [MeasurableSpace α] (μ : Measure α) : Prop :=
  ∀ f g : α → ℝ, Monotone f → Monotone g → Measurable f → Measurable g →
    (∃ C, ∀ x, |f x| ≤ C) → (∃ C, ∀ x, |g x| ≤ C) →
      (∫ x, f x ∂μ) * ∫ x, g x ∂μ ≤ ∫ x, f x * g x ∂μ

namespace IsPositivelyAssociated

variable {α β : Type*} [Preorder α] [Preorder β] [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

omit [Preorder α] in
/-- A bounded measurable function is integrable. -/
private theorem integrable_of_bounded [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f)
    (hb : ∃ C, ∀ x, |f x| ≤ C) : Integrable f μ :=
  .of_bound hf.aestronglyMeasurable hb.choose (ae_of_all _ hb.choose_spec)

omit [Preorder α] [MeasurableSpace α] in
/-- A product of bounded functions is bounded. -/
private theorem exists_bound_mul {f g : α → ℝ} (hf : ∃ C, ∀ x, |f x| ≤ C)
    (hg : ∃ C, ∀ x, |g x| ≤ C) : ∃ C, ∀ x, |f x * g x| ≤ C := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  exact ⟨C * D, fun x ↦ (abs_mul _ _).trans_le
    (mul_le_mul (hC x) (hD x) (abs_nonneg _) ((abs_nonneg _).trans (hC x)))⟩

/-- **Every probability measure on a totally preordered space is positively associated**, by
Chebyshev's association inequality. -/
theorem of_total {α : Type*} [Preorder α] [@Std.Total α (· ≤ ·)] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] : IsPositivelyAssociated μ :=
  fun _ _ hf hg hfm hgm hfb hgb ↦
  integral_comp_mul_integral_comp_le (X := id) hf hg (integrable_of_bounded hfm hfb)
    (integrable_of_bounded hgm hgb)
    (integrable_of_bounded (hfm.mul hgm) (exists_bound_mul hfb hgb))

/-- **Monotone images** of positively associated measures are positively associated. -/
theorem map (h : IsPositivelyAssociated μ) {X : α → β} (hX : Monotone X) (hXm : Measurable X) :
    IsPositivelyAssociated (μ.map X) := fun f g hf hg hfm hgm hfb hgb ↦ by
  rw [integral_map hXm.aemeasurable hfm.aestronglyMeasurable,
    integral_map hXm.aemeasurable hgm.aestronglyMeasurable,
    integral_map (f := fun x ↦ f x * g x) hXm.aemeasurable (hfm.mul hgm).aestronglyMeasurable]
  exact h _ _ (hf.comp hX) (hg.comp hX) (hfm.comp hXm) (hgm.comp hXm)
    ⟨_, fun x ↦ hfb.choose_spec _⟩ ⟨_, fun x ↦ hgb.choose_spec _⟩

/-- Integrating out one variable keeps a bounded increasing function bounded and increasing. -/
private theorem partialIntegral {γ : Type*} [MeasurableSpace γ] {ν : Measure γ}
    [IsProbabilityMeasure ν] {f : β → ℝ} (hf : Monotone f) (hfm : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) {φ : α × γ → β} (hφ : ∀ y, Monotone fun x ↦ φ (x, y))
    (hφm : Measurable φ) : Monotone (fun x ↦ ∫ y, f (φ (x, y)) ∂ν) ∧
      Measurable (fun x ↦ ∫ y, f (φ (x, y)) ∂ν) ∧ ∀ x, |∫ y, f (φ (x, y)) ∂ν| ≤ C := by
  have hi (x : α) : Integrable (fun y ↦ f (φ (x, y))) ν :=
    .of_bound ((hfm.comp hφm).comp measurable_prodMk_left).aestronglyMeasurable C
      (ae_of_all _ fun y ↦ hC _)
  refine ⟨fun x x' hx ↦ integral_mono (hi x) (hi x') fun y ↦ hf (hφ y hx),
    (hfm.comp hφm).stronglyMeasurable.integral_prod_right'.measurable, fun x ↦ ?_⟩
  simpa using norm_integral_le_of_norm_le_const (μ := ν) (f := fun y ↦ f (φ (x, y)))
    (ae_of_all _ fun y ↦ hC (φ (x, y)))

/-- **Products** of positively associated probability measures are positively associated. -/
theorem prod [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : IsPositivelyAssociated μ)
    (hν : IsPositivelyAssociated ν) : IsPositivelyAssociated (μ.prod ν) := by
  intro f g hf hg hfm hgm hfb hgb
  have hfgb := exists_bound_mul hfb hgb
  have hfgm := hfm.mul hgm
  have hmono (y : β) : Monotone fun x : α ↦ (x, y) := fun x x' hx ↦ ⟨hx, le_rfl⟩
  obtain ⟨hF, hFm, hFb⟩ := partialIntegral (ν := ν) hf hfm hfb.choose_spec hmono measurable_id
  obtain ⟨hG, hGm, hGb⟩ := partialIntegral (ν := ν) hg hgm hgb.choose_spec hmono measurable_id
  have hfgi : Integrable (fun z ↦ f z * g z) (μ.prod ν) := integrable_of_bounded hfgm hfgb
  rw [integral_prod _ (integrable_of_bounded hfm hfb),
    integral_prod _ (integrable_of_bounded hgm hgb), integral_prod _ hfgi]
  refine (hμ _ _ hF hG hFm hGm ⟨_, hFb⟩ ⟨_, hGb⟩).trans (integral_mono
    (integrable_of_bounded (hFm.mul hGm) (exists_bound_mul ⟨_, hFb⟩ ⟨_, hGb⟩))
    hfgi.integral_prod_left fun x ↦ ?_)
  exact hν _ _ (fun y y' hy ↦ hf ⟨le_rfl, hy⟩) (fun y y' hy ↦ hg ⟨le_rfl, hy⟩)
    (hfm.comp measurable_prodMk_left) (hgm.comp measurable_prodMk_left)
    ⟨_, fun y ↦ hfb.choose_spec _⟩ ⟨_, fun y ↦ hgb.choose_spec _⟩

/-- **Harris' inequality.** A finite product of positively associated probability measures, for
example of probability measures on totally preordered spaces, is positively associated: increasing
functions of independent random variables are nonnegatively correlated. -/
theorem pi {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Preorder (α i)]
    [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    (h : ∀ i, IsPositivelyAssociated (μ i)) : IsPositivelyAssociated (Measure.pi μ) := by
  -- The case of `Fin n` is by induction.
  have key (n : ℕ) : ∀ {α : Fin n → Type _} [∀ i, Preorder (α i)] [∀ i, MeasurableSpace (α i)]
      {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)],
      (∀ i, IsPositivelyAssociated (μ i)) → IsPositivelyAssociated (Measure.pi μ) := by
    induction n with
    | zero =>
      intro α _ _ μ _ _ f g _ _ _ _ _ _
      simp [integral_unique]
    | succ n ih =>
      intro α _ _ μ _ h
      have hm := (measurePreserving_piFinSuccAbove μ 0).symm
      rw [← hm.map_eq]
      refine ((h 0).prod (ih fun i ↦ h _)).map (fun x y hxy i ↦ ?_) hm.measurable
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact hxy.1
      · exact hxy.2 j
  have hm := measurePreserving_piCongrLeft μ (Fintype.equivFin ι).symm
  rw [← hm.map_eq]
  refine (key _ fun i ↦ h _).map (fun x y hxy i ↦ ?_) hm.measurable
  obtain ⟨j, rfl⟩ := (Fintype.equivFin ι).symm.surjective i
  simpa [MeasurableEquiv.coe_piCongrLeft] using hxy j

/-- Prescribing finitely many coordinates is increasing in the prescribed values. -/
private theorem monotone_updateFinset {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [∀ i, Preorder (α i)] (F : Finset ι) (y : ∀ i, α i) :
    Monotone fun a : ∀ i : F, α i ↦ Function.updateFinset y F a := fun a a' ha i ↦ by
  by_cases hi : i ∈ F <;> simp only [Function.updateFinset, hi, dite_true, dite_false]
  exacts [ha _, le_rfl]

/-- Prescribing finitely many coordinates is measurable in all variables. -/
private theorem measurable_updateFinset {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (F : Finset ι) :
    Measurable fun z : (∀ i : F, α i) × ∀ i, α i ↦ Function.updateFinset z.2 F z.1 :=
  Measurable.of_eval fun i ↦ by
    by_cases hi : i ∈ F <;> simp only [Function.updateFinset, hi, dite_true, dite_false] <;>
      fun_prop

/-- **Harris' inequality for infinite products.** A product of positively associated probability
measures is positively associated, for any index type. The coordinates outside a finite set are
integrated out, and these averages converge in `L¹` along the finite sets. -/
theorem infinitePi {ι : Type*} {α : ι → Type*} [∀ i, Preorder (α i)] [∀ i, MeasurableSpace (α i)]
    {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    (h : ∀ i, IsPositivelyAssociated (μ i)) : IsPositivelyAssociated (Measure.infinitePi μ) := by
  classical
  intro f g hf hg hfm hgm hfb hgb
  obtain ⟨C, hC⟩ := id hfb
  obtain ⟨D, hD⟩ := id hgb
  set P := Measure.infinitePi μ
  let φ (F : Finset ι) (z : (∀ i : F, α i) × ∀ i, α i) : ∀ i, α i := Function.updateFinset z.2 F z.1
  have hφr (F : Finset ι) (x y : ∀ i, α i) : φ F (F.restrict x, y) = F.piecewise x y := by
    ext i
    by_cases hi : i ∈ F <;> simp [φ, Function.updateFinset, hi]
  -- The average of `f` over the coordinates outside `F`, as a function of the others.
  let A (f : (∀ i, α i) → ℝ) (F : Finset ι) (a : ∀ i : F, α i) : ℝ := ∫ y, f (φ F (a, y)) ∂P
  have hA {f : (∀ i, α i) → ℝ} (hf : Monotone f) (hfm : Measurable f) {C : ℝ}
      (hC : ∀ x, |f x| ≤ C) (F : Finset ι) :
      Monotone (A f F) ∧ Measurable (A f F) ∧ ∀ a, |A f F a| ≤ C :=
    partialIntegral hf hfm hC (monotone_updateFinset F) (measurable_updateFinset F)
  have hmean {f : (∀ i, α i) → ℝ} (hf : Monotone f) (hfm : Measurable f) {C : ℝ}
      (hC : ∀ x, |f x| ≤ C) (F : Finset ι) :
      ∫ a, A f F a ∂Measure.pi (fun i : F ↦ μ i) = ∫ x, f x ∂P := by
    have hmp : MeasurePreserving (fun z : (∀ i, α i) × (∀ i, α i) ↦ F.piecewise z.1 z.2)
      (P.prod P) P := TauCeti.measurePreserving_finset_piecewise_infinitePi μ F
    rw [← integral_restrict_infinitePi μ (hA hf hfm hC F).2.1.aestronglyMeasurable]
    simp_rw [A, hφr]
    conv_rhs => rw [← hmp.map_eq]
    rw [integral_map hmp.aemeasurable hfm.aestronglyMeasurable]
    exact (integral_prod _
      (hmp.integrable_comp_of_integrable (integrable_of_bounded hfm ⟨C, hC⟩))).symm
  -- The averages are bounded and converge in `L¹`, so the integrals of their products converge.
  have hr {f : (∀ i, α i) → ℝ} (hf : Monotone f) (hfm : Measurable f) {C : ℝ}
      (hC : ∀ x, |f x| ≤ C) (F : Finset ι) : Integrable (fun x ↦ A f F (F.restrict x)) P :=
    integrable_of_bounded ((hA hf hfm hC F).2.1.comp (Finset.measurable_restrict F))
      ⟨C, fun x ↦ (hA hf hfm hC F).2.2 _⟩
  have hl {f : (∀ i, α i) → ℝ} (hfi : Integrable f P) :
      Tendsto (fun F : Finset ι ↦ ∫ x, ‖A f F (F.restrict x) - f x‖ ∂P) atTop (𝓝 0) := by
    simpa only [A, hφr] using hfi.tendsto_integral_norm_integral_piecewise_sub μ
  have hfi := integrable_of_bounded (μ := P) hfm hfb
  have hgi := integrable_of_bounded (μ := P) hgm hgb
  refine ge_of_tendsto' (tendsto_integral_mul_of_tendsto_integral_norm_sub
    (fun F ↦ (hr hf hfm hC F).1) hgi.1 (fun F ↦ ae_of_all _ fun x ↦ (hA hf hfm hC F).2.2 _)
    (ae_of_all _ hD) (fun F ↦ (hr hf hfm hC F).sub hfi) (fun F ↦ (hr hg hgm hD F).sub hgi)
    (integrable_of_bounded (hfm.mul hgm) (exists_bound_mul hfb hgb)) (hl hfi) (hl hgi)) fun F ↦ ?_
  -- The inequality for the averages is the finite case.
  obtain ⟨hf1, hf2, hf3⟩ := hA hf hfm hC F
  obtain ⟨hg1, hg2, hg3⟩ := hA hg hgm hD F
  rw [← hmean hf hfm hC F, ← hmean hg hgm hD F, integral_restrict_infinitePi μ
    (f := fun a ↦ A f F a * A g F a) (hf2.mul hg2).aestronglyMeasurable]
  exact pi (fun i : F ↦ h i) _ _ hf1 hg1 hf2 hg2 ⟨C, hf3⟩ ⟨D, hg3⟩

/-- **Increasing events are positively correlated** under a positively associated measure. -/
theorem measure_mul_le_of_isUpperSet [IsFiniteMeasure μ] (h : IsPositivelyAssociated μ)
    {S T : Set α} (hS : MeasurableSet S) (hT : MeasurableSet T) (hSu : IsUpperSet S)
    (hTu : IsUpperSet T) : μ S * μ T ≤ μ (S ∩ T) := by
  classical
  have hm {S : Set α} (hS : IsUpperSet S) : Monotone (S.indicator (1 : α → ℝ)) := fun x y hxy ↦ by
    by_cases hx : x ∈ S
    · simp [hx, hS hxy hx]
    · rw [Set.indicator_of_notMem hx]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
  have hb (S : Set α) : ∃ C, ∀ x, |S.indicator (1 : α → ℝ) x| ≤ C := ⟨1, fun x ↦ by
    by_cases hx : x ∈ S <;> simp [hx]⟩
  have := h _ _ (hm hSu) (hm hTu) (measurable_one.indicator hS) (measurable_one.indicator hT)
    (hb S) (hb T)
  have hST (x : α) : S.indicator (1 : α → ℝ) x * T.indicator 1 x = (S ∩ T).indicator 1 x := by
    rw [Set.inter_indicator_one, Pi.mul_apply]
  simp_rw [hST] at this
  rw [integral_indicator_one hS, integral_indicator_one hT, integral_indicator_one (hS.inter hT),
    measureReal_def] at this
  rw [measureReal_def, measureReal_def, ← ENNReal.toReal_mul] at this
  exact (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).1 this

/-- The inequality for increasing functions that need not be bounded. -/
theorem integral_mul_integral_le (h : IsPositivelyAssociated μ) {f g : α → ℝ} (hf : Monotone f)
    (hg : Monotone g) (hfm : Measurable f) (hgm : Measurable g) (hfi : Integrable f μ)
    (hgi : Integrable g μ) (hfgi : Integrable (fun x ↦ f x * g x) μ) :
    (∫ x, f x ∂μ) * ∫ x, g x ∂μ ≤ ∫ x, f x * g x ∂μ := by
  -- Truncate both functions at the level `n`, and let `n` tend to infinity.
  let c (n : ℕ) (x : ℝ) : ℝ := max (-n) (min x n)
  have hcm (n : ℕ) : Measurable (c n) := by fun_prop
  have hcmono (n : ℕ) : Monotone (c n) := fun x y hxy ↦
    max_le_max le_rfl (min_le_min hxy le_rfl)
  have hcb (n : ℕ) (x : ℝ) : |c n x| ≤ n := by
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hcx (n : ℕ) (x : ℝ) : |c n x| ≤ |x| := by
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have hx := abs_nonneg x
    exact abs_le.2 ⟨le_max_of_le_right (le_min (neg_abs_le x) (by linarith)),
      max_le (by linarith) ((min_le_left _ _).trans (le_abs_self x))⟩
  have hclim (x : ℝ) : Tendsto (fun n ↦ c n x) atTop (𝓝 x) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈|x|⌉₊] with n hn
    obtain ⟨h1, h2⟩ := abs_le.1 (Nat.ceil_le.1 hn)
    simp only [c, min_eq_left h2, max_eq_right h1]
  have h1 {f : α → ℝ} (hfm : Measurable f) (hfi : Integrable f μ) :
      Tendsto (fun n ↦ ∫ x, c n (f x) ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ |f x|)
      (fun n ↦ ((hcm n).comp hfm).aestronglyMeasurable) hfi.abs
      (fun n ↦ ae_of_all _ fun x ↦ hcx n _) (ae_of_all _ fun x ↦ hclim _)
  have h2 : Tendsto (fun n ↦ ∫ x, c n (f x) * c n (g x) ∂μ) atTop (𝓝 (∫ x, f x * g x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |f x * g x|)
      (fun n ↦ (((hcm n).comp hfm).mul ((hcm n).comp hgm)).aestronglyMeasurable) hfgi.abs
      (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ (hclim _).mul (hclim _))
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (hcx n _) (hcx n _) (abs_nonneg _) (abs_nonneg _)
  exact le_of_tendsto_of_tendsto' ((h1 hfm hfi).mul (h1 hgm hgi)) h2 fun n ↦
    h _ _ ((hcmono n).comp hf) ((hcmono n).comp hg) ((hcm n).comp hfm) ((hcm n).comp hgm)
      ⟨n, fun x ↦ hcb n _⟩ ⟨n, fun x ↦ hcb n _⟩

end IsPositivelyAssociated

end ProbabilityTheory

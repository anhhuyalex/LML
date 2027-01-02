/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Floor

/-!
# Finitely many atoms below a finite measure on the real line

Let `ν` be a finite measure on `ℝ`. Rounding down to a grid, and removing the mass near `-∞`, gives
finitely many atoms whose total mass is at most the mass of `ν`. For a nonincreasing function
`g ≤ 0` both operations increase the integral. So the inequality `∫ g dν ≤ ∑ x, p x * g x` holds for
all such `g` at the same time, and it is almost an equality for one continuous function.

## Main results

* `MeasureTheory.exists_finset_integral_le_sum_and_sum_le`: the atoms.
-/

public section

open Set Filter
open scoped Topology

namespace MeasureTheory

/-- The integral of a function of a map with finitely many values on a set. -/
private theorem sum_measureReal_mul_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] {ν : Measure α} [IsFiniteMeasure ν] {φ : α → β}
    (hφ : Measurable φ) {I : Set α} (hI : MeasurableSet I) {s : Finset β}
    (hs : ∀ x ∈ I, φ x ∈ s) (g : β → ℝ) :
    ∑ y ∈ s, ν.real (I ∩ φ ⁻¹' {y}) * g y = ∫ x, I.indicator (fun x => g (φ x)) x ∂ν := by
  classical
  have hm (y : β) : MeasurableSet (I ∩ φ ⁻¹' {y}) := hI.inter (hφ (measurableSet_singleton y))
  have h (y : β) : ν.real (I ∩ φ ⁻¹' {y}) * g y =
      ∫ x, (I ∩ φ ⁻¹' {y}).indicator (fun _ => g y) x ∂ν := by
    rw [integral_indicator_const _ (hm y), smul_eq_mul]
  simp only [h]
  rw [← integral_finsetSum s fun y _ => (integrable_const (g y)).indicator (hm y)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  by_cases hx : x ∈ I
  · rw [Finset.sum_eq_single (φ x) (fun y _ hy => indicator_of_notMem
        (fun h : x ∈ I ∩ φ ⁻¹' {y} => hy h.2.symm) _)
      fun h => absurd (hs x hx) h, indicator_of_mem hx,
      indicator_of_mem (show x ∈ I ∩ φ ⁻¹' {φ x} from ⟨hx, rfl⟩)]
  · rw [indicator_of_notMem hx]
    exact Finset.sum_eq_zero fun y _ => indicator_of_notMem
      (fun h : x ∈ I ∩ φ ⁻¹' {y} => hx h.1) _

/-- **Rounding down to finer and finer grids.** There are measurable maps `φ n` with `φ n x ≤ x`
which converge to the identity, and `φ n` takes only finitely many values on `[-n, ∞)`. -/
private theorem exists_rounding_down :
    ∃ φ : ℕ → ℝ → ℝ, (∀ n, Measurable (φ n)) ∧ (∀ n x, φ n x ≤ x) ∧
      (∀ x, Tendsto (fun n => φ n x) atTop (𝓝 x)) ∧
      ∀ n : ℕ, ∃ s : Finset ℝ, ∀ x ∈ Ici (-n : ℝ), φ n x ∈ s := by
  -- rounding down to the grid of step `1 / (n + 1)`, after a cut at `n`
  have hle (n : ℕ) (x : ℝ) : (⌊min x n * (n + 1)⌋ : ℝ) / (n + 1) ≤ x := by
    refine le_trans ?_ (min_le_left x (n : ℝ))
    rw [div_le_iff₀ (by positivity)]
    exact Int.floor_le _
  refine ⟨fun n x => (⌊min x n * (n + 1)⌋ : ℝ) / (n + 1), fun n => ?_, hle, fun x => ?_, fun n =>
    ⟨(Finset.Icc (-(n * (n + 1) : ℤ)) (n * (n + 1))).image fun k : ℤ => (k : ℝ) / (n + 1),
      fun x hx => ?_⟩⟩
  · exact ((measurable_from_top.comp (Int.measurable_floor.comp
      ((measurable_id.min measurable_const).mul_const _)) : Measurable fun x : ℝ =>
        (⌊min x n * (n + 1)⌋ : ℝ))).div_const _
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds ?_
      (Eventually.of_forall fun n => hle n x) (g := fun n : ℕ => x - 1 / ((n : ℝ) + 1))
    · simpa using (tendsto_const_nhds (x := x)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop x] with n hn
      have h0 : (0 : ℝ) < n + 1 := by positivity
      rw [min_eq_left hn, le_div_iff₀ h0, sub_mul, one_div, inv_mul_cancel₀ h0.ne']
      exact (Int.sub_one_lt_floor _).le
  · refine Finset.mem_image.2 ⟨⌊min x n * (n + 1)⌋, Finset.mem_Icc.2 ⟨Int.le_floor.2 ?_, ?_⟩, rfl⟩
    · push_cast
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (le_min hx (by linarith [n.cast_nonneg (α := ℝ)]))
        (by positivity)
    · refine Int.cast_le.1 ((Int.floor_le _).trans ?_ : (_ : ℝ) ≤ _)
      push_cast
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)

/-- **Finitely many atoms below a finite measure on `ℝ`.** For every `η > 0` and every continuous
nonincreasing integrable function `f ≤ 0` there are finitely many atoms `x ∈ s` with masses
`p x ≥ 0`, of total mass at most the mass of `ν`, such that `∫ g dν ≤ ∑ x ∈ s, p x * g x` for
*every* nonincreasing integrable `g ≤ 0`, and `∑ x ∈ s, p x * f x ≤ ∫ f dν + η`. -/
theorem exists_finset_integral_le_sum_and_sum_le {ν : Measure ℝ} [IsFiniteMeasure ν] {f : ℝ → ℝ}
    (hf : Continuous f) (hfa : Antitone f) (hf0 : ∀ x, f x ≤ 0) (hfi : Integrable f ν) {η : ℝ}
    (hη : 0 < η) :
    ∃ (s : Finset ℝ) (p : ℝ → ℝ), (∀ x, 0 ≤ p x) ∧ ∑ x ∈ s, p x ≤ ν.real univ ∧
      (∀ g : ℝ → ℝ, Antitone g → (∀ x, g x ≤ 0) → Integrable g ν →
        ∫ x, g x ∂ν ≤ ∑ x ∈ s, p x * g x) ∧
      ∑ x ∈ s, p x * f x ≤ ∫ x, f x ∂ν + η := by
  obtain ⟨φ, hφm, hφle, hφlim, hφs⟩ := exists_rounding_down
  have hmono (n : ℕ) {g : ℝ → ℝ} (hg : Antitone g) (hg0 : ∀ x, g x ≤ 0) (x : ℝ) :
      g x ≤ (Ici (-n : ℝ)).indicator (fun x => g (φ n x)) x := by
    by_cases hx : x ∈ Ici (-n : ℝ)
    · rw [indicator_of_mem hx]
      exact hg (hφle n x)
    · rw [indicator_of_notMem hx]
      exact hg0 x
  have hnonpos (n : ℕ) {g : ℝ → ℝ} (hg0 : ∀ x, g x ≤ 0) (x : ℝ) :
      (Ici (-n : ℝ)).indicator (fun x => g (φ n x)) x ≤ 0 := indicator_nonpos (fun _ _ => hg0 _) x
  have hmeas (n : ℕ) {g : ℝ → ℝ} (hg : Measurable g) :
      Measurable ((Ici (-n : ℝ)).indicator fun x => g (φ n x)) :=
    (hg.comp (hφm n)).indicator measurableSet_Ici
  -- the error for `f` tends to zero
  have hlim : Tendsto (fun n : ℕ => ∫ x, (Ici (-n : ℝ)).indicator (fun x => f (φ n x)) x ∂ν) atTop
      (𝓝 (∫ x, f x ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |f x|)
      (fun n => (hmeas n hf.measurable).aestronglyMeasurable) hfi.abs
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [Real.norm_of_nonpos (hnonpos n hf0 x), abs_of_nonpos (hf0 x)]
      exact neg_le_neg (hmono n hfa hf0 x)
    · refine ((hf.tendsto x).comp (hφlim x)).congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (-x)] with n hn
      rw [Function.comp_apply, indicator_of_mem (neg_le.1 hn : -(n : ℝ) ≤ x)]
  obtain ⟨n, hn⟩ := (hlim.eventually_le_const (lt_add_of_pos_right _ hη)).exists
  obtain ⟨s, hs⟩ := hφs n
  have hsum := sum_measureReal_mul_eq (ν := ν) (hφm n) measurableSet_Ici hs
  refine ⟨s, fun y => ν.real (Ici (-n : ℝ) ∩ φ n ⁻¹' {y}), fun _ => measureReal_nonneg, ?_,
    fun g hg hg0 hgi => ?_, (hsum f).trans_le hn⟩
  · have h1 := hsum fun _ => 1
    simp only [mul_one] at h1
    rw [h1, integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one]
    exact measureReal_mono (subset_univ _)
  · rw [hsum g]
    refine integral_mono hgi (hgi.mono (hmeas n hg.measurable).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)) (hmono n hg hg0)
    rw [Real.norm_of_nonpos (hnonpos n hg0 x), Real.norm_of_nonpos (hg0 x)]
    exact neg_le_neg (hmono n hg hg0 x)

end MeasureTheory

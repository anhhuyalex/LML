/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Replacing the independent factors of a partition function

Let `x a`, `a ∈ ι`, be finitely many independent variables with any laws, and let
`Z(g) = ∫ t, ∏ a, g a t (x a) ∂ν` be a partition function with factors in `[0, 1]`. This file
compares the means of `log (max b Z(g))` and `log (max b Z(g'))`. The factors are replaced one at a
time. All other factors join the weight of the integral over `t`, so it is enough to know the effect
of the replacement of one factor, for every weight with values in `[0, 1]`.

## Main results

* `ProbabilityTheory.integral_log_max_sub_log_max_prod_le_sum`: the replacement of all factors.
-/

public section

open MeasureTheory Set Function Finset

namespace ProbabilityTheory

variable {T : Type*} [MeasurableSpace T] {ν : Measure T} [IsProbabilityMeasure ν]

/-- The integral of a weight with values in `[0, 1]` lies in `[0, 1]`. -/
theorem integral_mem_Icc_of_forall_mem_Icc {f : T → ℝ} (h0 : ∀ t, 0 ≤ f t) (h1 : ∀ t, f t ≤ 1) :
    ∫ t, f t ∂ν ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg h0, ?_⟩
  simpa using integral_mono_of_nonneg (μ := ν) (.of_forall h0) (integrable_const 1) (.of_forall h1)

/-- A truncated logarithm of a number in `[0, 1]` is bounded by the level of the truncation. -/
theorem abs_log_max_le {b x : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hx : x ≤ 1) :
    |Real.log (max b x)| ≤ -Real.log b := by
  have h1 := Real.log_le_log hb (le_max_left b x)
  have h2 := Real.log_nonpos (hb.le.trans (le_max_left b x)) (max_le hb1 hx)
  rw [abs_of_nonpos h2]
  exact neg_le_neg h1

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ a, MeasurableSpace (Ω a)] {W : T → ℝ}
  {g g' : ∀ a, T → Ω a → ℝ} {b : ℝ}

/-- The truncated logarithm of a partition function with factors in `[0, 1]` is integrable. -/
theorem integrable_log_max_integral_mul_prod {P : Measure (∀ a, Ω a)} [IsFiniteMeasure P]
    (hb : 0 < b) (hb1 : b ≤ 1) (hW : Measurable W) (hW0 : ∀ t, 0 ≤ W t) (hW1 : ∀ t, W t ≤ 1)
    (hg : ∀ a, Measurable (uncurry (g a))) (hg0 : ∀ a t y, 0 ≤ g a t y)
    (hg1 : ∀ a t y, g a t y ≤ 1) :
    Integrable (fun x => Real.log (max b (∫ t, W t * ∏ a, g a t (x a) ∂ν))) P := by
  have hm : Measurable fun z : (∀ a, Ω a) × T => W z.2 * ∏ a, g a z.2 (z.1 a) :=
    (hW.comp measurable_snd).mul (Finset.measurable_fun_prod _ fun a _ =>
      (hg a).comp (measurable_snd.prodMk ((measurable_pi_apply a).comp measurable_fst)))
  refine .of_bound (measurable_const.max
    hm.stronglyMeasurable.integral_prod_right'.measurable).log.aestronglyMeasurable (-Real.log b)
    (.of_forall fun x => abs_log_max_le hb hb1 (integral_mem_Icc_of_forall_mem_Icc
      (fun t => mul_nonneg (hW0 t) (Finset.prod_nonneg fun a _ => hg0 _ _ _)) fun t =>
        (mul_le_of_le_one_right (hW0 t) (Finset.prod_le_one₀ (fun a _ => hg0 _ _ _)
          fun a _ => hg1 _ _ _)).trans (hW1 t)).2)

/-- **The replacement of all factors, from the replacement of one factor.** Let the variables `x a`
be independent with laws `P a`. Suppose that for every `a` the replacement of the factor `g a` by
`g' a` changes the mean of the truncated logarithm by at most `K a`, for every weight `W` with
values in `[0, 1]`. Then the replacement of all factors changes it by at most `∑ a, K a`. -/
theorem integral_log_max_sub_log_max_prod_le_sum {P : ∀ a, Measure (Ω a)}
    [∀ a, IsProbabilityMeasure (P a)] (hb : 0 < b) (hb1 : b ≤ 1)
    (hg : ∀ a, Measurable (uncurry (g a))) (hg0 : ∀ a t y, 0 ≤ g a t y)
    (hg1 : ∀ a t y, g a t y ≤ 1) (hg' : ∀ a, Measurable (uncurry (g' a)))
    (hg0' : ∀ a t y, 0 ≤ g' a t y) (hg1' : ∀ a t y, g' a t y ≤ 1) {K : ι → ℝ}
    (hK : ∀ a, ∀ {W : T → ℝ}, Measurable W → (∀ t, 0 ≤ W t) → (∀ t, W t ≤ 1) →
      ∫ y, (Real.log (max b (∫ t, W t * g a t y ∂ν)) -
        Real.log (max b (∫ t, W t * g' a t y ∂ν))) ∂P a ≤ K a)
    (hW : Measurable W) (hW0 : ∀ t, 0 ≤ W t) (hW1 : ∀ t, W t ≤ 1) :
    ∫ x, (Real.log (max b (∫ t, W t * ∏ a, g a t (x a) ∂ν)) -
        Real.log (max b (∫ t, W t * ∏ a, g' a t (x a) ∂ν))) ∂Measure.pi P ≤ ∑ a, K a := by
  classical
  -- the factors in `s` are replaced
  set G : Finset ι → ∀ a, T → Ω a → ℝ := fun s a => if a ∈ s then g' a else g a with hG
  have hGm (s) (a) : Measurable (uncurry (G s a)) := by
    simp only [hG]; split_ifs <;> simp only [hg, hg']
  have hG0 (s) (a) (t) (y) : 0 ≤ G s a t y := by
    simp only [hG]; split_ifs <;> simp only [hg0, hg0']
  have hG1 (s) (a) (t) (y) : G s a t y ≤ 1 := by
    simp only [hG]; split_ifs <;> simp only [hg1, hg1']
  set L : Finset ι → (∀ a, Ω a) → ℝ := fun s x =>
    Real.log (max b (∫ t, W t * ∏ a, G s a t (x a) ∂ν)) with hL
  have hi (s) : Integrable (L s) (Measure.pi P) :=
    integrable_log_max_integral_mul_prod hb hb1 hW hW0 hW1 (hGm s) (hG0 s) (hG1 s)
  have key (s : Finset ι) : ∫ x, (L ∅ x - L s x) ∂Measure.pi P ≤ ∑ a ∈ s, K a := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have h1 : Integrable (fun x => L ∅ x - L s x) (Measure.pi P) := (hi ∅).sub (hi s)
      have h2 : Integrable (fun x => L s x - L (insert a s) x) (Measure.pi P) :=
        (hi s).sub (hi (insert a s))
      rw [Finset.sum_insert ha, add_comm, integral_congr_ae (.of_forall fun x =>
        (sub_add_sub_cancel (L ∅ x) (L s x) (L (insert a s) x)).symm),
        integral_add h1 h2]
      refine add_le_add ih ?_
      rw [integral_pi_eq_integral_update P a h2]
      have h3 :=
        ((TauCeti.measurePreserving_update_prod_pi P a).integrable_comp_of_integrable
          h2).integral_prod_left
      refine (integral_mono h3 (integrable_const (K a)) fun x => ?_).trans_eq (by simp)
      have e (r : Finset ι) (t : T) (y : Ω a) : W t * ∏ b, G r b t (update x a y b) =
          W t * (∏ b ∈ univ.erase a, G r b t (x b)) * G r a t y := by
        rw [← Finset.prod_erase_mul _ _ (mem_univ a), update_self, mul_assoc]
        congr 2
        exact Finset.prod_congr rfl fun b hb => by rw [update_of_ne (ne_of_mem_erase hb)]
      have e' (t : T) : ∏ b ∈ univ.erase a, G (insert a s) b t (x b) =
          ∏ b ∈ univ.erase a, G s b t (x b) :=
        Finset.prod_congr rfl fun b hb => by simp [hG, ne_of_mem_erase hb]
      have h := hK a (W := fun t => W t * ∏ b ∈ univ.erase a, G s b t (x b))
        (hW.mul (Finset.measurable_fun_prod _ fun b _ =>
          (hGm s b).comp (measurable_id.prodMk measurable_const)))
        (fun t => mul_nonneg (hW0 t) (Finset.prod_nonneg fun b _ => hG0 _ _ _ _))
        (fun t => (mul_le_of_le_one_right (hW0 t) (Finset.prod_le_one₀ (fun b _ => hG0 _ _ _ _)
          fun b _ => hG1 _ _ _ _)).trans (hW1 t))
      simpa only [comp_apply, hL, e, e', show G s a = g a by simp [hG, ha],
        show G (insert a s) a = g' a by simp [hG]] using h
  simpa [hL, hG] using key Finset.univ

end ProbabilityTheory

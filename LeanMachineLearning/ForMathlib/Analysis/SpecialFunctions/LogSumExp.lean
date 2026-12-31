/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExp
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AddConst
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Probability.Moments.Variance

/-!
# Elementary bounds on the logarithm of a finite sum of exponentials

This module contains uniform Lipschitz and absolute bounds on `log ∑ exp`:
* `Finset.log_sum_exp_mono`: `log ∑ exp u` is nondecreasing in `u`.
* `Finset.rpow_sum_exp_le_sum_exp_mul`, `Finset.log_sum_exp_le_inv_mul_log_sum_exp_mul`: for
  `0 < t ≤ 1` we have `(∑ exp u) ^ t ≤ ∑ exp (t u)` and `log ∑ exp u ≤ t⁻¹ log ∑ exp (t u)`.
* `abs_log_sum_exp_sub_le_of_forall`: `log ∑ exp (u + h)` is 1-Lipschitz for the supremum norm
  (the counting-measure case of `MeasureTheory.abs_log_integral_exp_sub_le`); in the `ℓ¹` form,
  `abs_log_sum_exp_sub_le`.
* `abs_log_sum_exp_le`: `|log ∑ exp (w + h)| ≤ |log ∑ exp h| + ∑ |w|`.
* `abs_log_sum_exp_sub_log_card_le`: `|log ∑ exp u - log (card α)| ≤ sup |u|`.
* `abs_log_inv_card_mul_sum_exp_le`: `|log ((card α)⁻¹ ∑ exp u)| ≤ sup |u|`.
* `abs_log_sum_exp_le_of_forall`: bound on `|log ∑ exp u|` by `log (card α) + sup |u|`.
* `log_sum_exp_le_add_log_sum_sum_exp`: the finite-cover bound, comparing one energy with a finite
  family of energies.
* `log_sum_exp_le_log_two_add_of_notMem_range`: configurations of low energy can be left out at the
  cost of `log 2`.
* `log_sum_mem_Icc_sup'_log`: the logarithm of a sum of positive terms is within `log #terms` of
  the logarithm of its largest term; `log_sum_exp_comp_mem_Icc` applies it to the energy levels
  of a partition function.
-/

@[expose] public section

open Finset Real

/-- **The logarithm of a sum of exponentials is nondecreasing in the exponents.** The finite set
`s` may be empty; then both sides are `0`. -/
theorem Finset.log_sum_exp_mono {ι : Type*} {s : Finset ι} {u v : ι → ℝ}
    (h : ∀ a ∈ s, u a ≤ v a) :
    Real.log (∑ a ∈ s, Real.exp (u a)) ≤ Real.log (∑ a ∈ s, Real.exp (v a)) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · exact Real.log_le_log (sum_pos (fun _ _ => Real.exp_pos _) hs)
      (sum_le_sum fun a ha => Real.exp_le_exp.2 (h a ha))

/-- The average of `exp (E i)` over `s` is at least `1` if `E` is nonnegative on `s`. The number `c`
is the number of elements of `s`, or any smaller positive number. -/
theorem Finset.one_le_inv_mul_sum_exp {ι : Type*} {s : Finset ι} {E : ι → ℝ} {c : ℝ} (hc0 : 0 < c)
    (hc : c ≤ s.card) (hE : ∀ i ∈ s, 0 ≤ E i) : 1 ≤ c⁻¹ * ∑ i ∈ s, Real.exp (E i) := by
  rw [← div_eq_inv_mul, one_le_div₀ hc0]
  refine hc.trans ?_
  simpa using s.card_nsmul_le_sum _ (1 : ℝ) fun i hi => Real.one_le_exp (hE i hi)

/-- **A power of a sum of exponentials.** For `0 < t ≤ 1` we have
`(∑ a, exp (u a)) ^ t ≤ ∑ a, exp (t u a)`, because `x ↦ x ^ t` is subadditive. -/
theorem Finset.rpow_sum_exp_le_sum_exp_mul {ι : Type*} (s : Finset ι) (u : ι → ℝ) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (∑ a ∈ s, Real.exp (u a)) ^ t ≤ ∑ a ∈ s, Real.exp (t * u a) :=
  (Real.rpow_sum_le_sum_rpow s (fun _ _ => (Real.exp_pos _).le) ht0 ht1).trans_eq
    (Finset.sum_congr rfl fun a _ => by rw [← Real.exp_mul, mul_comm])

/-- **The free energy at a higher temperature is an upper bound.** For `0 < t ≤ 1` we have
`log ∑ a, exp (u a) ≤ t⁻¹ log ∑ a, exp (t u a)`. The finite set `s` may be empty; then both sides
are `0`. -/
theorem Finset.log_sum_exp_le_inv_mul_log_sum_exp_mul {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    Real.log (∑ a ∈ s, Real.exp (u a)) ≤ t⁻¹ * Real.log (∑ a ∈ s, Real.exp (t * u a)) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hpos := Finset.sum_pos (fun a _ => Real.exp_pos (u a)) hs
  rw [le_inv_mul_iff₀ ht0, ← Real.log_rpow hpos]
  exact Real.log_le_log (Real.rpow_pos_of_pos hpos t) (s.rpow_sum_exp_le_sum_exp_mul u ht0 ht1)

variable {α : Type*} [Fintype α] [Nonempty α]

/-- **`log ∑ₐ exp (· + h)` is 1-Lipschitz for the sup norm:** if `|uₐ - vₐ| ≤ M` for all `a`, then
`|log ∑ₐ exp (uₐ + hₐ) - log ∑ₐ exp (vₐ + hₐ)| ≤ M`. -/
theorem abs_log_sum_exp_sub_le_of_forall (h u v : α → ℝ) {M : ℝ} (hM : ∀ a, |u a - v a| ≤ M) :
    |Real.log (∑ a, Real.exp (u a + h a)) - Real.log (∑ a, Real.exp (v a + h a))| ≤ M := by
  let _ : MeasurableSpace α := ⊤
  have := MeasureTheory.abs_log_integral_exp_sub_le (μ := .count) (f := fun a => u a + h a)
    (g := fun a => v a + h a) .of_finite .of_finite
    (MeasureTheory.ae_of_all _ fun a => by simpa using hM a)
  simpa using this

omit [Nonempty α] in
/-- **`log ∑ₐ exp (· + h)` is 1-Lipschitz** for the `ℓ¹` norm:
`|log ∑ₐ exp (uₐ + hₐ) - log ∑ₐ exp (vₐ + hₐ)| ≤ ∑ₐ |uₐ - vₐ|`. For an empty `α` both sides
are `0`. -/
theorem abs_log_sum_exp_sub_le (h u v : α → ℝ) :
    |Real.log (∑ a, Real.exp (u a + h a)) - Real.log (∑ a, Real.exp (v a + h a))| ≤
      ∑ a, |u a - v a| := by
  cases isEmpty_or_nonempty α
  · simp
  exact abs_log_sum_exp_sub_le_of_forall h u v fun a => Finset.single_le_sum
    (f := fun b => |u b - v b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)

omit [Nonempty α] in
/-- `|log ∑ₐ exp (wₐ + hₐ)| ≤ |log ∑ₐ exp hₐ| + ∑ₐ |wₐ|`, for any finite `α`. -/
theorem abs_log_sum_exp_le (h w : α → ℝ) :
    |Real.log (∑ a, Real.exp (w a + h a))| ≤ |Real.log (∑ a, Real.exp (h a))| + ∑ a, |w a| := by
  have h₁ := abs_log_sum_exp_sub_le h w (fun _ => 0)
  simp only [zero_add, sub_zero] at h₁
  linarith [abs_sub_abs_le_abs_sub (Real.log (∑ a, Real.exp (w a + h a)))
    (Real.log (∑ a, Real.exp (h a)))]

/-- **`log ∑ₐ exp (uₐ)` is within `M` of `log (card α)`** when `|uₐ| ≤ M` for all `a`. -/
theorem abs_log_sum_exp_sub_log_card_le (u : α → ℝ) {M : ℝ} (hM : ∀ a, |u a| ≤ M) :
    |Real.log (∑ a, Real.exp (u a)) - Real.log (Fintype.card α)| ≤ M := by
  have h := abs_log_sum_exp_sub_le_of_forall (fun _ => 0) u (fun _ => 0) (by simpa using hM)
  simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h

/-- **The logarithm of the average `(card α)⁻¹ ∑ₐ exp (uₐ)` is at most `M` in absolute value**
when `|uₐ| ≤ M` for all `a`. -/
theorem abs_log_inv_card_mul_sum_exp_le (u : α → ℝ) {M : ℝ} (hM : ∀ a, |u a| ≤ M) :
    |Real.log ((Fintype.card α : ℝ)⁻¹ * ∑ a, Real.exp (u a))| ≤ M := by
  have hd : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have hs : 0 < ∑ a, Real.exp (u a) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  rw [Real.log_mul (inv_pos.2 hd).ne' hs.ne', Real.log_inv, neg_add_eq_sub]
  exact abs_log_sum_exp_sub_log_card_le u hM

/-- Bound on `|log ∑ₐ exp (uₐ)|` by `log (card α) + M` when `|uₐ| ≤ M` for all `a`. -/
theorem abs_log_sum_exp_le_of_forall (u : α → ℝ) {M : ℝ} (hM : ∀ a, |u a| ≤ M) :
    |Real.log (∑ a, Real.exp (u a))| ≤ Real.log (Fintype.card α) + M := by
  have h_tri := abs_le.mp (abs_log_sum_exp_sub_log_card_le u hM)
  have h1 : 1 ≤ (Fintype.card α : ℝ) := by
    have : 1 ≤ Fintype.card α := Fintype.card_pos
    exact_mod_cast this
  have hlog_nonneg : 0 ≤ Real.log (Fintype.card α) := Real.log_nonneg h1
  rw [abs_le]
  constructor
  · linarith [h_tri.1, hlog_nonneg]
  · linarith [h_tri.2]

/-- `abs_log_sum_exp_le_of_forall` with positive weights `pₐ`: if `|uₐ| ≤ M` and `|log pₐ| ≤ b` for
all `a`, then `|log ∑ₐ exp (uₐ) pₐ| ≤ log (card α) + M + b`. -/
theorem abs_log_sum_exp_mul_le_of_forall {u p : α → ℝ} {M b : ℝ} (hM : ∀ a, |u a| ≤ M)
    (hp : ∀ a, 0 < p a) (hb : ∀ a, |Real.log (p a)| ≤ b) :
    |Real.log (∑ a, Real.exp (u a) * p a)| ≤ Real.log (Fintype.card α) + M + b := by
  have h := abs_log_sum_exp_le_of_forall (fun a => u a + Real.log (p a)) (M := M + b) fun a =>
    (abs_add_le _ _).trans (add_le_add (hM a) (hb a))
  simpa only [Real.exp_add, Real.exp_log (hp _), add_assoc] using h

/-- **Finite-cover bound.** If every configuration `a` has an index `j` with `E a ≤ ε + T j a`,
then `log ∑ₐ exp (E a) ≤ ε + log ∑ⱼ ∑ₐ exp (T j a)`. -/
theorem log_sum_exp_le_add_log_sum_sum_exp {ι : Type*} [Fintype ι] [Nonempty ι]
    {E : α → ℝ} {T : ι → α → ℝ} {ε : ℝ} (h : ∀ a, ∃ j, E a ≤ ε + T j a) :
    log (∑ a, exp (E a)) ≤ ε + log (∑ j, ∑ a, exp (T j a)) := by
  have hpos : (0 : ℝ) < ∑ j, ∑ a, exp (T j a) :=
    sum_pos (fun _ _ => sum_pos (fun _ _ => exp_pos _) univ_nonempty) univ_nonempty
  have hle : ∑ a, exp (E a) ≤ exp ε * ∑ j, ∑ a, exp (T j a) := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun a _ => ?_
    obtain ⟨j, hj⟩ := h a
    calc exp (E a) ≤ exp ε * exp (T j a) := by rw [← exp_add]; exact exp_le_exp.2 hj
      _ ≤ exp ε * ∑ j, exp (T j a) := mul_le_mul_of_nonneg_left
          (single_le_sum (f := fun j => exp (T j a)) (fun _ _ => (exp_pos _).le) (mem_univ j))
          (exp_pos _).le
  calc log (∑ a, exp (E a)) ≤ log (exp ε * ∑ j, ∑ a, exp (T j a)) :=
        log_le_log (sum_pos (fun _ _ => exp_pos _) univ_nonempty) hle
    _ = _ := by rw [log_mul (exp_pos _).ne' hpos.ne', log_exp]

omit [Nonempty α] in
/-- **Configurations of low energy can be left out of `log ∑ exp`.** If the energy of every
configuration outside the image of `ι` is below the energy of one configuration `ι t₀` by at least
the logarithm of the number of configurations, then the configurations in the image of `ι` carry
at least one half of the sum. -/
theorem log_sum_exp_le_log_two_add_of_notMem_range {β : Type*} [Fintype β]
    {ι : β → α} (hι : Function.Injective ι) (u : α → ℝ) {t₀ : β}
    (h : ∀ a ∉ Set.range ι, u a + log (Fintype.card α) ≤ u (ι t₀)) :
    log (∑ a, exp (u a)) ≤ log 2 + log (∑ t, exp (u (ι t))) := by
  classical
  have hα : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨ι t₀⟩)
  have hβ : 0 < ∑ t, exp (u (ι t)) := sum_pos (fun _ _ => exp_pos _) ⟨t₀, by simp⟩
  have h1 : ∑ s with s ∉ Set.range ι, exp (u s) ≤ ∑ t, exp (u (ι t)) := by
    refine (sum_le_card_nsmul _ _ (exp (u (ι t₀)) / Fintype.card α) fun s hs => ?_).trans ?_
    · rw [le_div_iff₀ hα]
      calc _ = exp (u s + log (Fintype.card α)) := by rw [exp_add, exp_log hα]
        _ ≤ _ := exp_le_exp.2 (h s (mem_filter.1 hs).2)
    · refine le_trans ?_ (single_le_sum (f := fun t => exp (u (ι t)))
        (fun _ _ => (exp_pos _).le) (mem_univ t₀))
      rw [nsmul_eq_mul, mul_div_left_comm]
      exact mul_le_of_le_one_right (exp_pos _).le ((div_le_one hα).2
        (Nat.cast_le.2 (card_le_univ _)))
  have h2 : ∑ s with s ∈ Set.range ι, exp (u s) = ∑ t, exp (u (ι t)) := by
    rw [← sum_image (f := fun s => exp (u s)) (g := ι) hι.injOn]
    exact sum_congr (by ext; simp) fun _ _ => rfl
  rw [← log_mul two_ne_zero hβ.ne']
  refine log_le_log (sum_pos (fun _ _ => exp_pos _) ⟨ι t₀, by simp⟩) ?_
  rw [← sum_filter_add_sum_filter_not _ (· ∈ Set.range ι), h2, two_mul]
  exact add_le_add_right h1 _

/-- **The logarithm of a finite sum of positive terms** lies between the logarithm of its largest
term and that plus the logarithm of the number of terms. -/
theorem log_sum_mem_Icc_sup'_log {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {y : ι → ℝ}
    (hy : ∀ i ∈ s, 0 < y i) :
    log (∑ i ∈ s, y i) ∈
      Set.Icc (s.sup' hs fun i => log (y i)) (s.sup' hs (fun i => log (y i)) + log #s) := by
  have hpos : 0 < ∑ i ∈ s, y i := sum_pos hy hs
  refine ⟨sup'_le _ _ fun i hi => log_le_log (hy i hi) ?_, ?_⟩
  · exact single_le_sum (f := y) (fun j hj => (hy j hj).le) hi
  · have hn : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
    rw [log_le_iff_le_exp hpos, add_comm, exp_add, exp_log hn]
    refine (sum_le_card_nsmul _ _ _ fun i hi => ?_).trans_eq (nsmul_eq_mul _ _)
    rw [← exp_log (hy i hi), exp_le_exp]
    exact le_sup' (fun i => log (y i)) hi

/-- **The logarithm of a partition function is the largest one over the fibres of a map** `H`, up to
the logarithm of the number of values of `H`. -/
theorem log_sum_exp_mem_Icc_sup'_fiber {κ : Type*} [DecidableEq κ] (H : α → κ) (E : α → ℝ) :
    log (∑ a, exp (E a)) ∈ Set.Icc
      ((univ.image H).sup' (univ_nonempty.image H) fun e => log (∑ a with H a = e, exp (E a)))
      ((univ.image H).sup' (univ_nonempty.image H) (fun e => log (∑ a with H a = e, exp (E a))) +
        log #(univ.image H)) := by
  rw [← sum_fiberwise_of_maps_to (g := H) (t := univ.image H) (by simp)]
  refine log_sum_mem_Icc_sup'_log _ fun e he => sum_pos (fun _ _ => exp_pos _) ?_
  obtain ⟨a, -, ha⟩ := mem_image.1 he
  exact ⟨a, by simpa using ha⟩

/-- **The logarithm of a partition function is the largest term of its sum over energy levels**, up
to the logarithm of the number of levels: if `N e` configurations have the energy level `e`,
`log ∑ₐ exp (f (H a))` lies in `[M, M + log #levels]` for `M = max_e (log N e + f e)`. -/
theorem log_sum_exp_comp_mem_Icc {κ : Type*} [DecidableEq κ] (H : α → κ) (f : κ → ℝ) :
    log (∑ a, exp (f (H a))) ∈ Set.Icc
      ((univ.image H).sup' (univ_nonempty.image H) fun e => log #{a | H a = e} + f e)
      ((univ.image H).sup' (univ_nonempty.image H) (fun e => log #{a | H a = e} + f e) +
        log #(univ.image H)) := by
  have hsup : (univ.image H).sup' (univ_nonempty.image H)
        (fun e => log (∑ a with H a = e, exp (f (H a)))) =
      (univ.image H).sup' (univ_nonempty.image H) fun e => log #{a | H a = e} + f e := by
    refine sup'_congr _ rfl fun e he => ?_
    obtain ⟨a, -, ha⟩ := mem_image.1 he
    have hcard : (0 : ℝ) < #{a | H a = e} := by
      exact_mod_cast card_pos.2 ⟨a, by simpa using ha⟩
    have hsum : ∑ a with H a = e, exp (f (H a)) = #{a | H a = e} * exp (f e) := by
      rw [sum_congr rfl fun a ha => by rw [(mem_filter.1 ha).2], sum_const, nsmul_eq_mul]
    rw [hsum, log_mul hcard.ne' (exp_pos _).ne', log_exp]
  exact hsup ▸ log_sum_exp_mem_Icc_sup'_fiber H fun a => f (H a)

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

omit [Nonempty α] in
/-- The log-partition function of a finite measurable random energy is measurable. -/
theorem measurable_log_sum_exp {H : Ω → α → ℝ}
    (hmeas : ∀ a, Measurable fun ω => H ω a) (β : ℝ) :
    Measurable fun ω => Real.log (∑ a, Real.exp (β * H ω a)) :=
  (Finset.measurable_sum _ fun a _ => ((hmeas a).const_mul β).exp).log

omit [Nonempty α] in
/-- An integrable envelope for a finite random energy gives an integrable log-partition
function. The envelope may depend on the environment, for example through a Gaussian field. -/
theorem integrable_log_sum_exp_of_abs_le [IsFiniteMeasure μ] {E : Ω → α → ℝ}
    (hE : ∀ a, AEMeasurable (fun ω => E ω a) μ) {B : Ω → ℝ} (hB : Integrable B μ)
    (hb : ∀ᵐ ω ∂μ, ∀ a, |E ω a| ≤ B ω) :
    Integrable (fun ω => Real.log (∑ a, Real.exp (E ω a))) μ := by
  cases isEmpty_or_nonempty α
  · simp
  refine ((integrable_const (Real.log (Fintype.card α))).add hB).mono'
    (Finset.aemeasurable_fun_sum _ fun a _ => (hE a).exp).log.aestronglyMeasurable ?_
  filter_upwards [hb] with ω hω
  simpa only [Real.norm_eq_abs, Pi.add_apply] using abs_log_sum_exp_le_of_forall (E ω) hω

/-- The expected log-partition function is within the expected energy envelope of `log card`.
This keeps an environment-dependent envelope rather than requiring a uniform constant. -/
theorem abs_integral_log_sum_exp_sub_log_card_le [IsProbabilityMeasure μ] {E : Ω → α → ℝ}
    (hE : ∀ a, AEMeasurable (fun ω => E ω a) μ) {B : Ω → ℝ} (hB : Integrable B μ)
    (hb : ∀ᵐ ω ∂μ, ∀ a, |E ω a| ≤ B ω) :
    |(∫ ω, Real.log (∑ a, Real.exp (E ω a)) ∂μ) - Real.log (Fintype.card α)| ≤ ∫ ω, B ω ∂μ := by
  have hi := integrable_log_sum_exp_of_abs_le hE hB hb
  have hc : (∫ ω, Real.log (∑ a, Real.exp (E ω a)) ∂μ) - Real.log (Fintype.card α) =
      ∫ ω, Real.log (∑ a, Real.exp (E ω a)) - Real.log (Fintype.card α) ∂μ := by
    exact (integral_sub_const_of_isProbabilityMeasure μ _ _ hi).symm
  rw [hc, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hB ?_
  filter_upwards [hb] with ω hω
  simpa only [Real.norm_eq_abs] using abs_log_sum_exp_sub_log_card_le (E ω) hω

/-- A uniform energy bound bounds the expected log-partition function's difference from
`log card` by the same constant. -/
theorem abs_integral_log_sum_exp_sub_log_card_le_const [IsProbabilityMeasure μ]
    {E : Ω → α → ℝ} (hE : ∀ a, AEMeasurable (fun ω => E ω a) μ) {B : ℝ}
    (hb : ∀ ω a, |E ω a| ≤ B) :
    |(∫ ω, Real.log (∑ a, Real.exp (E ω a)) ∂μ) - Real.log (Fintype.card α)| ≤ B := by
  simpa using abs_integral_log_sum_exp_sub_log_card_le (μ := μ) hE (B := fun _ => B)
    (integrable_const B) (ae_of_all _ hb)

end MeasureTheory

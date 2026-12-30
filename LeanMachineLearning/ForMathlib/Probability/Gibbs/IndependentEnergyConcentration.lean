/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogSumExpShift
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.LogSumExp
public import TauCeti.Probability.McDiarmid.Basic
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.ExponentialGap
import LeanMachineLearning.ForMathlib.Topology.Order.UniformThresholdBound

/-!
# Concentration of the free energy of independent bounded energy terms

Let `x a` be independent random points and let `g a s (x a)` be the energy that the point `x a`
gives to the configuration `s` of a finite set. The free energy is
`log ∑ s, exp (h s + ∑ a, g a s (x a))`, where `h` is deterministic. If `|g a s t| ≤ C a`, then one
point changes the free energy by at most `2 C a`. So the free energy is sub-Gaussian by the
inequality of McDiarmid. As a consequence, the mean free energy of all configurations is close to
the largest mean free energy of the classes of a partition of the configurations, if the number of
classes is not exponentially large.

## Main results

* `MeasureTheory.hasSubgaussianMGF_log_sum_exp_add_sum_sub_integral`: the free energy is
  sub-Gaussian.
* `MeasureTheory.integral_log_sum_exp_add_sum_le_of_forall_fiber`: the mean free energy is at most
  the largest mean free energy of a class, up to `log n / t + v t / 2`, where `n` is the number of
  classes.
* `MeasureTheory.integral_log_sum_exp_add_sum_le_of_cover`: the same for a finite cover instead of a
  partition.
* `MeasureTheory.eventually_forall_integral_log_sum_exp_add_sum_le_of_cover`: in the limit of many
  energy terms, a finite cover does not change a bound for the mean free energy per unit of volume.
* `MeasureTheory.integral_log_sum_exp_sum_le_of_forall_integral`: the case of one configuration in
  each class.
* `MeasureTheory.integral_real_count_tilted_le_exp`: a set of configurations with a smaller mean
  free energy has an exponentially small Gibbs mass.

## References

* [S. Boucheron, G. Lugosi, P. Massart, *Concentration inequalities*], Theorem 6.2.
-/

@[expose] public section

open Filter Finset ProbabilityTheory Topology
open scoped NNReal

namespace MeasureTheory

variable {S : Type*} [Fintype S] {ι : Type*} [Fintype ι] {X : ι → Type*}
  [∀ a, MeasurableSpace (X a)] {μ : ∀ a, Measure (X a)} [∀ a, IsProbabilityMeasure (μ a)]
  {g : ∀ a, S → X a → ℝ} {C : ι → ℝ} {v : ℝ≥0}

/-- **The free energy of independent bounded energy terms is sub-Gaussian.** The statement holds for
every number `v` that is at least the sum of the squares of the bounds, so that `v` may be chosen
positive. -/
theorem hasSubgaussianMGF_log_sum_exp_add_sum_sub_integral [Nonempty S]
    (hg : ∀ a s, Measurable (g a s)) (hC : ∀ a s t, |g a s t| ≤ C a) (h : S → ℝ)
    (hv : ∑ a, C a ^ 2 ≤ v) :
    HasSubgaussianMGF (fun x => Real.log (∑ s, Real.exp (h s + ∑ a, g a s (x a))) -
      ∫ y, Real.log (∑ s, Real.exp (h s + ∑ a, g a s (y a))) ∂Measure.pi μ) v (Measure.pi μ) := by
  have hC0 (a : ι) : 0 ≤ C a := by
    obtain ⟨t⟩ := nonempty_of_isProbabilityMeasure (μ a)
    exact (abs_nonneg _).trans (hC a (Classical.arbitrary S) t)
  have hsub := TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences μ
    (fun x => Real.log (∑ s, Real.exp (h s + ∑ a, g a s (x a)))) (by fun_prop)
    (fun a => 2 * C a) fun a x x' hx => by
      simp only [add_comm (h _)]
      refine abs_log_sum_exp_sub_le_of_forall h _ _ fun s => ?_
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single a
        (fun j _ hj => by rw [hx j hj, sub_self]) (by simp), two_mul]
      exact (abs_sub _ _).trans (add_le_add (hC _ _ _) (hC _ _ _))
  refine hsub.mono ?_
  rw [← NNReal.coe_le_coe, TauCeti.Probability.coe_sum_toNNReal_sq_div_four fun a =>
    mul_nonneg zero_le_two (hC0 a)]
  simpa only [mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))] using hv

omit [Fintype S] in
/-- The mean of the energy of one configuration. -/
theorem integrable_and_integral_add_sum_eval (hg : ∀ a s, Measurable (g a s))
    (hC : ∀ a s t, |g a s t| ≤ C a) (h : S → ℝ) (s : S) :
    Integrable (fun x => h s + ∑ a, g a s (x a)) (Measure.pi μ) ∧
      ∫ x, (h s + ∑ a, g a s (x a)) ∂Measure.pi μ = h s + ∑ a, ∫ t, g a s t ∂μ a := by
  have hi (a : ι) : Integrable (fun x : ∀ a, X a => g a s (x a)) (Measure.pi μ) :=
    .of_bound ((hg a s).comp (measurable_pi_apply a)).aestronglyMeasurable (C a)
      (ae_of_all _ fun x => hC a s _)
  have hs := integrable_finsetSum univ fun a _ => hi a
  refine ⟨(integrable_const _).add hs, ?_⟩
  rw [integral_add (integrable_const _) hs, integral_finsetSum _ fun a _ => hi a]
  simp only [integral_const, probReal_univ, one_smul]
  exact congrArg (h s + ·) (sum_congr rfl fun a _ =>
    integral_comp_eval (hg a s).aestronglyMeasurable)

/-- The mean free energy is at least the mean energy of every configuration. -/
theorem add_sum_integral_le_integral_log_sum_exp (hg : ∀ a s, Measurable (g a s))
    (hC : ∀ a s t, |g a s t| ≤ C a) (h : S → ℝ) (s : S) :
    h s + ∑ a, ∫ t, g a s t ∂μ a ≤
      ∫ x, Real.log (∑ s, Real.exp (h s + ∑ a, g a s (x a))) ∂Measure.pi μ := by
  have hi := integrable_and_integral_add_sum_eval (μ := μ) hg hC h
  rw [← (hi s).2]
  refine integral_mono (hi s).1 (integrable_log_sum_exp fun s => (hi s).1) fun x => ?_
  refine (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) ?_)
  exact single_le_sum (f := fun s => Real.exp (h s + ∑ a, g a s (x a)))
    (fun _ _ => (Real.exp_pos _).le) (mem_univ s)

/-- **The mean free energy is close to the largest mean free energy of a class.** Let the
configurations be divided into classes by a map `H` with `n` values. If the mean free energy of
every class is at most `B`, then the mean free energy of all configurations is at most
`B + (log n / t + v t / 2)` for every `t ∈ (0, 1]`. -/
theorem integral_log_sum_exp_add_sum_le_of_forall_fiber [Nonempty S]
    (hg : ∀ a s, Measurable (g a s)) (hC : ∀ a s t, |g a s t| ≤ C a) (h : S → ℝ)
    (hv : ∑ a, C a ^ 2 ≤ v) {κ : Type*} [DecidableEq κ] (H : S → κ) {B : ℝ}
    (hB : ∀ r ∈ univ.image H, ∫ x, Real.log (∑ s with H s = r, Real.exp (h s + ∑ a, g a s (x a)))
      ∂Measure.pi μ ≤ B) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∫ x, Real.log (∑ s, Real.exp (h s + ∑ a, g a s (x a))) ∂Measure.pi μ ≤
      B + (Real.log #(univ.image H) / t + v * t / 2) := by
  have hne : Nonempty (univ.image H) := (univ_nonempty.image H).to_subtype
  have hfib (r : univ.image H) : Nonempty {s // s ∈ univ.filter fun s => H s = r} := by
    obtain ⟨s, -, hs⟩ := mem_image.1 r.property
    exact ⟨⟨s, by simpa using hs⟩⟩
  let Y (r : {r // r ∈ univ.image H}) (x : ∀ a, X a) : ℝ :=
    Real.log (∑ s with H s = r.val, Real.exp (h s + ∑ a, g a s (x a)))
  have hsum (x : ∀ a, X a) : Real.log (∑ s, Real.exp (h s + ∑ a, g a s (x a))) =
      Real.log (∑ r, Real.exp (Y r x)) := by
    rw [← sum_fiberwise_of_maps_to (g := H) (t := univ.image H) (by simp), ← sum_coe_sort]
    refine congrArg Real.log (sum_congr rfl fun r _ => (Real.exp_log ?_).symm)
    exact sum_pos (fun _ _ => Real.exp_pos _) (nonempty_coe_sort.1 (hfib r))
  have hY (r : {r // r ∈ univ.image H}) :
      HasSubgaussianMGF (fun x => Y r x - ∫ y, Y r y ∂Measure.pi μ) v (Measure.pi μ) := by
    have hr := hasSubgaussianMGF_log_sum_exp_add_sum_sub_integral (μ := μ)
      (S := {s // s ∈ univ.filter fun s => H s = r.val}) (g := fun a s => g a s.val)
      (fun a s => hg a s.val) (fun a s => hC a s.val) (fun s => h s.val) hv
    have hcoe (x : ∀ a, X a) := sum_coe_sort (univ.filter fun s => H s = r.val)
      fun s => Real.exp (h s + ∑ a, g a s (x a))
    simp only [hcoe] at hr
    exact hr
  have hmain := integral_log_sum_exp_le_of_hasSubgaussianMGF_sub_integral hY
    (fun r => hB r.val r.property) ht0 ht1
  rw [Fintype.card_coe] at hmain
  simpa only [hsum] using hmain

/-- **The mean free energy for a cover of the configurations.** Let `h' k s` be finitely many base
energies such that every configuration `s` has `h s ≤ h' k s` for one of the numbers `k`. If the
mean free energy with every base energy `h' k` is at most `B`, then the mean free energy with the
base energy `h` is at most `B + (log n / t + v t / 2)` for every `t ∈ (0, 1]`, where `n` is the
number of the values `k`. -/
theorem integral_log_sum_exp_add_sum_le_of_cover [Nonempty S]
    (hg : ∀ a s, Measurable (g a s)) (hC : ∀ a s t, |g a s t| ≤ C a) (hv : ∑ a, C a ^ 2 ≤ v)
    {κ : Type*} [Fintype κ] {h : S → ℝ} {h' : κ → S → ℝ} (hcov : ∀ s, ∃ k, h s ≤ h' k s) {B : ℝ}
    (hB : ∀ k, ∫ x, Real.log (∑ s, Real.exp (h' k s + ∑ a, g a s (x a))) ∂Measure.pi μ ≤ B)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∫ x, Real.log (∑ s, Real.exp (h s + ∑ a, g a s (x a))) ∂Measure.pi μ ≤
      B + (Real.log (Fintype.card κ) / t + v * t / 2) := by
  classical
  choose j hj using hcov
  have : Nonempty κ := ⟨j (Classical.arbitrary S)⟩
  have hi := integrable_and_integral_add_sum_eval (μ := μ) hg hC
  have h1 := integral_log_sum_exp_le_add_of_injective (ν := Measure.pi μ)
    (E := fun x s => h s + ∑ a, g a s (x a))
    (H := fun x (p : κ × S) => h' p.1 p.2 + ∑ a, g a p.2 (x a)) (fun s => (hi h s).1)
    (fun p => (hi (h' p.1) p.2).1) (ι := fun s => (j s, s)) (fun _ _ h => (Prod.ext_iff.1 h).2)
    (k := 0) fun x s => by linarith [hj s]
  have h2 := integral_log_sum_exp_add_sum_le_of_forall_fiber (S := κ × S) (μ := μ)
    (fun a p => hg a p.2) (fun a p => hC a p.2) (fun p => h' p.1 p.2) hv Prod.fst (B := B)
    (fun k _ => by
      have hfib (F : κ × S → ℝ) : ∑ p with p.1 = k, F p = ∑ s, F (k, s) := by
        rw [Finset.sum_filter, Fintype.sum_prod_type,
          Finset.sum_eq_single k (fun k' _ hk' => by simp [hk']) (by simp)]
        simp
      simpa only [hfib] using hB k) ht0 ht1
  have hcard : Real.log #((univ : Finset (κ × S)).image Prod.fst) ≤ Real.log (Fintype.card κ) :=
    Real.log_le_log (Nat.cast_pos.2 (univ_nonempty.image _).card_pos)
      (Nat.cast_le.2 (Finset.card_le_univ _))
  linarith [div_le_div_of_nonneg_right hcard ht0.le]

omit [Fintype S] [Fintype ι] [∀ a, MeasurableSpace (X a)] in
/-- **A finite cover in the limit of large volumes.** For every index `i` let `g i a s (x a)`,
`a ∈ ι i`, be independent energy terms with `|g| ≤ C`, and let `c i` be a volume with `c i → ∞` such
that the number of terms divided by `c i` converges to `α`. For every `η > 0` and eventually in `i`,
let every configuration `s` have a number `k ∈ κ` with `h s ≤ h' k s`. If the mean free energy per
unit of volume with the base energy `h' k` is at most `B` for every `k`, then it is at most `B + η`
with the base energy `h`. The threshold depends on `C`, `c`, `κ`, `η` and the numbers of terms, not
on the base energies, `B`, or the laws of the points. -/
theorem eventually_forall_integral_log_sum_exp_add_sum_le_of_cover {β : Type*} {l : Filter β}
    {S : β → Type*} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] {ι : β → Type*}
    [∀ i, Fintype (ι i)] {X : ∀ i, ι i → Type*} [∀ i a, MeasurableSpace (X i a)]
    {μ : ∀ i a, Measure (X i a)} [∀ i a, IsProbabilityMeasure (μ i a)]
    {g : ∀ i a, S i → X i a → ℝ} (hg : ∀ i a s, Measurable (g i a s)) {C : ℝ≥0}
    (hC : ∀ i a s t, |g i a s t| ≤ C) {c : β → ℝ} (hc : Tendsto c l atTop) {α : ℝ}
    (hα : Tendsto (fun i => (Fintype.card (ι i) : ℝ) / c i) l (𝓝 α)) (κ : Type*) [Finite κ]
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, ∀ (h : S i → ℝ) (h' : κ → S i → ℝ) (B : ℝ), (∀ s, ∃ k, h s ≤ h' k s) →
      (∀ k, (c i)⁻¹ * ∫ x, Real.log (∑ s, Real.exp (h' k s + ∑ a, g i a s (x a)))
        ∂Measure.pi (μ i) ≤ B) →
      (c i)⁻¹ * ∫ x, Real.log (∑ s, Real.exp (h s + ∑ a, g i a s (x a))) ∂Measure.pi (μ i) ≤
        B + η := by
  have := Fintype.ofFinite κ
  have hlog : Tendsto (fun i => (c i)⁻¹ * Real.log (Fintype.card κ)) l (𝓝 0) := by
    simpa using hc.inv_tendsto_atTop.mul_const (Real.log (Fintype.card κ))
  obtain ⟨t, ht0, ht1, ht⟩ := hlog.exists_eventually_div_add_mul_div_lt
    (hα.mul_const ((C : ℝ) ^ 2)) hη
  filter_upwards [ht, hc.eventually_gt_atTop 0] with i hti hci h h' B hcov hB
  simp only [inv_mul_le_iff₀ hci] at hB ⊢
  refine (integral_log_sum_exp_add_sum_le_of_cover (μ := μ i) (g := g i) (C := fun _ => (C : ℝ))
    (v := Fintype.card (ι i) * C ^ 2) (hg i) (hC i) (by simp) hcov hB ht0 ht1).trans ?_
  have h4 := mul_le_mul_of_nonneg_left hti.le hci.le
  have h5 : c i * ((c i)⁻¹ * Real.log (Fintype.card κ) / t +
      (Fintype.card (ι i) : ℝ) / c i * C ^ 2 * t / 2) =
        Real.log (Fintype.card κ) / t + Fintype.card (ι i) * C ^ 2 * t / 2 := by field_simp
  rw [h5] at h4
  push_cast
  linarith

/-- **The mean free energy of few configurations.** If the mean of the energy of every configuration
is at most `B`, then the mean free energy of `n` configurations is at most
`B + (log n / t + v t / 2)` for every `t ∈ (0, 1]`. -/
theorem integral_log_sum_exp_sum_le_of_forall_integral [Nonempty S]
    (hg : ∀ a s, Measurable (g a s)) (hC : ∀ a s t, |g a s t| ≤ C a) (h : S → ℝ)
    (hv : ∑ a, C a ^ 2 ≤ v) {B : ℝ} (hB : ∀ s, h s + ∑ a, ∫ t, g a s t ∂μ a ≤ B) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∫ x, Real.log (∑ s, Real.exp (h s + ∑ a, g a s (x a))) ∂Measure.pi μ ≤
      B + (Real.log (Fintype.card S) / t + v * t / 2) := by
  classical
  have hmain := integral_log_sum_exp_add_sum_le_of_forall_fiber (μ := μ) hg hC h hv id
    (B := B) (fun s _ => ?_) ht0 ht1
  · simpa using hmain
  · refine le_of_eq_of_le ?_ (hB s)
    have hs : (univ.filter fun s' => id s' = s) = {s} := by ext; simp
    simp only [hs, sum_singleton, Real.log_exp]
    exact (integrable_and_integral_add_sum_eval hg hC h s).2

/-- **A set of configurations with a small mean free energy has a small Gibbs mass.** If the mean
free energy of the configurations in `T` is at most the mean free energy of all configurations plus
`Δ`, then the mean Gibbs mass of `T` is at most `exp (l Δ + 2 v l²)` for every `l ∈ [0, 1]`. This is
useful for negative `Δ`. -/
theorem integral_real_count_tilted_le_exp [MeasurableSpace S] [MeasurableSingletonClass S]
    (hg : ∀ a s, Measurable (g a s)) (hC : ∀ a s t, |g a s t| ≤ C a) (h : S → ℝ)
    (hv : ∑ a, C a ^ 2 ≤ v) (T : S → Prop) [DecidablePred T] [Nonempty {s // T s}] {Δ : ℝ}
    (hΔ : ∫ x, Real.log (∑ s : {s // T s}, Real.exp (h s.val + ∑ a, g a s.val (x a)))
      ∂Measure.pi μ - ∫ x, Real.log (∑ s, Real.exp (h s + ∑ a, g a s (x a))) ∂Measure.pi μ ≤ Δ)
    {l : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1) :
    ∫ x, (Measure.count.tilted fun s => h s + ∑ a, g a s (x a)).real {s | T s} ∂Measure.pi μ ≤
      Real.exp (l * Δ + 2 * v * l ^ 2) := by
  have : Nonempty S := Nonempty.map Subtype.val ‹Nonempty {s // T s}›
  have hprob (x : ∀ a, X a) := isProbabilityMeasure_tilted (μ := (Measure.count : Measure S))
    (f := fun s => h s + ∑ a, g a s (x a)) .of_finite
  refine (integral_le_exp_of_le_exp_sub_of_hasSubgaussianMGF (x := 0)
    (hasSubgaussianMGF_log_sum_exp_add_sum_sub_integral (μ := μ) (S := {s // T s})
      (g := fun a s => g a s.val) (fun a s => hg a s.val) (fun a s => hC a s.val)
        (fun s => h s.val) hv)
    (hasSubgaussianMGF_log_sum_exp_add_sum_sub_integral hg hC h hv)
    (ae_of_all _ fun _ => measureReal_nonneg) (ae_of_all _ fun _ => measureReal_le_one)
    (ae_of_all _ fun x => le_of_eq ?_) hΔ hl hl1).trans_eq (by ring_nf)
  rw [real_count_tilted_setOf, sub_zero, ← Real.log_div (by positivity) (by positivity),
    Real.exp_log (by positivity)]

end MeasureTheory

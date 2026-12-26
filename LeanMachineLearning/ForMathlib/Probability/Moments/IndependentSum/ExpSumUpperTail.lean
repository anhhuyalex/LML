/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Complex.Exponential
public import Mathlib.Probability.Moments.Basic

/-!
# The upper tail of a sum of exponentials of independent variables

Let `X i`, `i ∈ s`, be independent. An upper bound for `P (b ≤ ∑ i ∈ s, exp (t X i))` by the mean of
the sum, or by a moment of the sum, ignores that this event has two different causes. Either one
variable is above a level `v`, or the variables below `v` have a sum much larger than its mean. The
second probability is much smaller. For `0 ≤ r ≤ t` the bound is

`∑ i ∈ s, P (v < X i) + exp (2 ∑ i ∈ s, exp (-r v) E exp (r X i) - b exp (-t v))`.

If the logarithms of the number of variables and of `b exp (-t v)` are proportional to `N`, then the
last term is smaller than every exponential of `N`, and only the first term matters.

## Main results

* `ProbabilityTheory.iIndepFun.measureReal_le_sum_le_exp`: the upper tail of a sum of independent
  variables with values in `[0, 1]`.
* `ProbabilityTheory.iIndepFun.measureReal_le_sum_exp_le`: the bound for a sum of exponentials.
* `ProbabilityTheory.iIndepFun.measureReal_mul_exp_le_sum_exp_le`: the bound with exponential
  moments only, for the comparison with a term `δ exp (t m)`. It can be integrated if `m` and the
  laws of the variables are random.

## References

* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, 1963.
-/

public section

open MeasureTheory Finset Real

namespace ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- For `0 ≤ Y ≤ 1` almost everywhere, `E exp Y ≤ exp (2 E Y)`. -/
theorem mgf_one_le_exp_two_mul_integral [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : AEMeasurable Y P) (h01 : ∀ᵐ ω ∂P, Y ω ∈ Set.Icc 0 1) :
    mgf Y P 1 ≤ exp (2 * ∫ ω, Y ω ∂P) := by
  have hint : Integrable Y P := .of_bound hY.aestronglyMeasurable 1 (h01.mono fun ω h => by
    rw [norm_eq_abs, abs_of_nonneg h.1]
    exact h.2)
  calc mgf Y P 1 ≤ ∫ ω, (1 + 2 * Y ω) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun ω => (exp_pos _).le)
          ((integrable_const _).add (hint.const_mul 2)) (h01.mono fun ω h => by
            have h1 := exp_le_one_add_add_of_abs_le_one (abs_le.2 ⟨by linarith [h.1], h.2⟩)
            simp only [one_mul]
            nlinarith [mul_nonneg h.1 (sub_nonneg.2 h.2), h.1])
    _ = 2 * ∫ ω, Y ω ∂P + 1 := by
        rw [integral_add (integrable_const _) (hint.const_mul 2), integral_const_mul]
        simp [add_comm]
    _ ≤ _ := add_one_le_exp _

/-- **The upper tail of a sum of independent variables in `[0, 1]`:**
`P (a ≤ ∑ i ∈ s, Y i) ≤ exp (2 ∑ i ∈ s, E Y i - a)`. -/
theorem iIndepFun.measureReal_le_sum_le_exp {Y : ι → Ω → ℝ} (hind : iIndepFun Y P)
    (hY : ∀ i, AEMeasurable (Y i) P) (h01 : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc 0 1) (s : Finset ι)
    (a : ℝ) :
    P.real {ω | a ≤ ∑ i ∈ s, Y i ω} ≤ exp (2 * ∑ i ∈ s, ∫ ω, Y i ω ∂P - a) := by
  have := hind.isProbabilityMeasure
  have hsum : AEMeasurable (fun ω => ∑ i ∈ s, Y i ω) P := by fun_prop
  have hint : Integrable (fun ω => exp (1 * ∑ i ∈ s, Y i ω)) P := by
    refine .of_bound (by fun_prop) (exp s.card) ?_
    filter_upwards [(ae_ball_iff s.countable_toSet).2 fun i _ => h01 i] with ω h
    rw [norm_eq_abs, abs_exp, one_mul]
    refine exp_le_exp.2 ((sum_le_card_nsmul s _ 1 fun i hi => (h i hi).2).trans_eq ?_)
    rw [nsmul_eq_mul, mul_one]
  have hmgf : mgf (fun ω => ∑ i ∈ s, Y i ω) P 1 ≤ exp (2 * ∑ i ∈ s, ∫ ω, Y i ω ∂P) := by
    have h := hind.mgf_sum₀ hY s (t := 1)
    rw [show (fun ω => ∑ i ∈ s, Y i ω) = ∑ i ∈ s, Y i by ext; simp, h]
    rw [mul_sum, exp_sum]
    exact prod_le_prod₀ (fun i _ => mgf_nonneg) fun i _ =>
      mgf_one_le_exp_two_mul_integral (hY i) (h01 i)
  refine (measure_ge_le_exp_mul_mgf a zero_le_one hint).trans ?_
  rw [sub_eq_neg_add, exp_add, neg_one_mul]
  gcongr

/-- **The upper tail of a sum of exponentials of independent variables.** For `0 ≤ r ≤ t` and every
level `v`, either one variable is above `v`, or the terms of the variables below `v`, which are
at most `exp (t v)`, have a sum much larger than its mean. -/
theorem iIndepFun.measureReal_le_sum_exp_le {X : ι → Ω → ℝ} (hind : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) (s : Finset ι) {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t)
    (hint : ∀ i ∈ s, Integrable (fun ω => exp (r * X i ω)) P) (v b : ℝ) :
    P.real {ω | b ≤ ∑ i ∈ s, exp (t * X i ω)} ≤ ∑ i ∈ s, P.real {ω | v < X i ω} +
      exp (2 * ∑ i ∈ s, exp (-(r * v)) * mgf (X i) P r - b * exp (-(t * v))) := by
  have := hind.isProbabilityMeasure
  have ht := hr.trans hrt
  set g : ℝ → ℝ := (Set.Iic v).indicator fun x => exp (t * (x - v)) with hg
  have hgm : Measurable g := (by fun_prop : Measurable _).indicator measurableSet_Iic
  have hg0 (x : ℝ) : 0 ≤ g x := Set.indicator_nonneg (fun _ _ => (exp_pos _).le) x
  have hg1 (x : ℝ) : g x ≤ 1 := Set.indicator_le' (fun y hy => exp_le_one_iff.2
    (mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.2 hy))) (fun _ _ => zero_le_one) x
  have hgr (x : ℝ) : g x ≤ exp (-(r * v)) * exp (r * x) := by
    by_cases hx : x ∈ Set.Iic v
    · rw [hg, Set.indicator_of_mem hx, ← exp_add]
      exact exp_le_exp.2 (by linarith [mul_le_mul_of_nonpos_right hrt (sub_nonpos.2 hx)])
    · rw [hg, Set.indicator_of_notMem hx]
      positivity
  have h := (hind.comp (fun _ => g) fun _ => hgm).measureReal_le_sum_le_exp
    (fun i => hgm.comp_aemeasurable (hX i)) (fun i => ae_of_all _ fun ω => ⟨hg0 _, hg1 _⟩) s
    (b * exp (-(t * v)))
  have hmean : ∑ i ∈ s, ∫ ω, (g ∘ X i) ω ∂P ≤ ∑ i ∈ s, exp (-(r * v)) * mgf (X i) P r :=
    sum_le_sum fun i hi => (integral_mono_of_nonneg (ae_of_all _ fun ω => hg0 _)
      ((hint i hi).const_mul _) (ae_of_all _ fun ω => hgr _)).trans_eq (integral_const_mul _ _)
  refine le_trans ?_ (add_le_add_right (h.trans (exp_le_exp.2 (by gcongr))) _)
  have hsub : {ω | b ≤ ∑ i ∈ s, exp (t * X i ω)} ⊆ (⋃ i ∈ s, {ω | v < X i ω}) ∪
      {ω | b * exp (-(t * v)) ≤ ∑ i ∈ s, (g ∘ X i) ω} := by
    intro ω hω
    by_cases hv : ∃ i ∈ s, v < X i ω
    · exact Or.inl (by simpa using hv)
    · push Not at hv
      refine Or.inr (((mul_le_mul_of_nonneg_right hω (exp_pos _).le)).trans_eq ?_)
      rw [sum_mul]
      refine sum_congr rfl fun i hi => ?_
      rw [Function.comp_apply, hg, Set.indicator_of_mem (hv i hi), ← exp_add]
      ring_nf
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add_left (measureReal_biUnion_finset_le _ _) _))

/-- **An exponential against a sum of exponentials of independent variables.** The level is
`v = m - w`. The first term is the bound for one large variable, by the moment of order `θ`. The
second term is the bound for the sum of the other variables, if `exp (r w)` times the sum of the
normalized moments of order `r` is at most one. If it is larger than one, then its power of order
`p` bounds the probability. -/
theorem iIndepFun.measureReal_mul_exp_le_sum_exp_le {X : ι → Ω → ℝ} (hind : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) (s : Finset ι) {θ r t p : ℝ} (hθ : 0 ≤ θ) (hr : 0 ≤ r)
    (hrt : r ≤ t) (hp : 0 ≤ p) (hiθ : ∀ i ∈ s, Integrable (fun ω => exp (θ * X i ω)) P)
    (hir : ∀ i ∈ s, Integrable (fun ω => exp (r * X i ω)) P) (m w δ : ℝ) :
    P.real {ω | δ * exp (t * m) ≤ ∑ i ∈ s, exp (t * X i ω)} ≤
      exp (θ * w) * ∑ i ∈ s, exp (-(θ * m)) * mgf (X i) P θ + exp (2 - δ * exp (t * w)) +
        (exp (r * w) * ∑ i ∈ s, exp (-(r * m)) * mgf (X i) P r) ^ p := by
  have := hind.isProbabilityMeasure
  have hshift (a : ℝ) : exp (-(a * (m - w))) = exp (a * w) * exp (-(a * m)) := by
    rw [← exp_add]
    ring_nf
  have hsum0 (a : ℝ) : 0 ≤ exp (a * w) * ∑ i ∈ s, exp (-(a * m)) * mgf (X i) P a :=
    mul_nonneg (exp_pos _).le (sum_nonneg fun i _ => mul_nonneg (exp_pos _).le mgf_nonneg)
  have h := hind.measureReal_le_sum_exp_le hX s hr hrt hir (m - w) (δ * exp (t * m))
  have htail : ∑ i ∈ s, P.real {ω | m - w < X i ω} ≤
      exp (θ * w) * ∑ i ∈ s, exp (-(θ * m)) * mgf (X i) P θ := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    refine (measureReal_mono (Set.ofPred_subset_ofPred.2 fun ω hω => hω.le)).trans
      ((measure_ge_le_exp_mul_mgf (m - w) hθ (hiθ i hi)).trans_eq ?_)
    rw [neg_mul, hshift, mul_assoc]
  have hsig : δ * exp (t * m) * exp (-(t * (m - w))) = δ * exp (t * w) := by
    rw [mul_assoc, ← exp_add]
    ring_nf
  have hmean : ∑ i ∈ s, exp (-(r * (m - w))) * mgf (X i) P r =
      exp (r * w) * ∑ i ∈ s, exp (-(r * m)) * mgf (X i) P r := by
    simp only [hshift, mul_sum, mul_assoc]
  rw [hsig, hmean] at h
  rcases le_total (exp (r * w) * ∑ i ∈ s, exp (-(r * m)) * mgf (X i) P r) 1 with h1 | h1
  · refine (h.trans (add_le_add htail (exp_le_exp.2 ?_))).trans
      (le_add_of_nonneg_right (rpow_nonneg (hsum0 r) p))
    linarith
  · exact measureReal_le_one.trans ((one_le_rpow h1 hp).trans (le_add_of_nonneg_left
      (add_nonneg (hsum0 θ) (exp_pos _).le)))

end ProbabilityTheory

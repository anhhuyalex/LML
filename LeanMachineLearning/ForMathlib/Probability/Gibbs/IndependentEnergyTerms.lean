/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpTilt
public import LeanMachineLearning.ForMathlib.MeasureTheory.ConditionalExpectation.EfronStein
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.JensenLog
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogSumExpShift
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ReplicaIntegrateOut
public import LeanMachineLearning.ForMathlib.Probability.Moments.ConvexFunctionalApproximation

/-!
# The free energy of a sum of independent random energy terms

Let `x a` be independent random points and let `g a s (x a)` be the energy that the point `x a`
gives to the configuration `s` of a finite set. The free energy is
`log ∑ s, exp (h s + ∑ a, g a s (x a))`, where `h` is deterministic. Examples are the perceptron
(the `x a` are the patterns) and other models with independent constraints.

## Main results

* `MeasureTheory.integral_sq_log_sum_exp_sub_le`: the variance of the free energy is at most the sum
  of the exponential moments `C a ≥ 𝔼 exp |g a s (x a)|`. The terms `g` need not be bounded.
* `MeasureTheory.variance_log_sum_exp_add_sum_le_of_abs_le`: if `|g a s t| ≤ C`, the variance is at
  most `C² |ι|`.
* `MeasureTheory.integral_log_sum_exp_mem_Icc`: if the mean and the exponential moment of
  `g a s (x a)` do not depend on `s`, then the mean free energy lies between the values that
  correspond to these two numbers.
* `MeasureTheory.eventually_forall_abs_integral_log_sum_exp_sub_le`: let the terms be `f (φ s x)`,
  where `φ s x` has a law `ν` that does not depend on `s`. If `f n → f` almost everywhere for `ν`,
  with a dominating function that has exponential moments, then the mean free energies for `f n`
  converge to the one for `f`, with an error at most `ε` per term, uniformly in the set of
  configurations, the number of terms, and the maps `φ`.

The last theorem is the argument by which the free energy of the perceptron is reduced to smooth
functions; it uses convexity in `f` in place of a bound for a density.

## References

* [S. Boucheron, G. Lugosi, P. Massart, *Concentration inequalities*], Section 3.1.
* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 8.1.
-/

@[expose] public section

open Finset Filter Topology ProbabilityTheory

namespace MeasureTheory

variable {S : Type*} [Fintype S] [Nonempty S]

/-- **The effect of one more energy term on a log-partition function:** the square of the change
is at most the Gibbs average of `exp |v|`. -/
theorem sq_log_sum_exp_add_sub_le (u v : S → ℝ) :
    (Real.log (∑ s, Real.exp (u s + v s)) - Real.log (∑ s, Real.exp (u s))) ^ 2 ≤
      ∑ s, Real.exp (u s) / (∑ t, Real.exp (u t)) * Real.exp |v s| := by
  have hZ : 0 < ∑ s, Real.exp (u s) := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have hZv : 0 < ∑ s, Real.exp (u s + v s) := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  set y := ∑ s, Real.exp (u s) / (∑ t, Real.exp (u t)) * Real.exp |v s| with hy
  have hy' : y * ∑ s, Real.exp (u s) = ∑ s, Real.exp (u s) * Real.exp |v s| := by
    rw [hy, sum_mul]
    exact sum_congr rfl fun s _ => by field_simp
  have h1 : 1 ≤ y := by
    refine le_of_mul_le_mul_right ?_ hZ
    rw [hy', one_mul]
    exact sum_le_sum fun s _ =>
      le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp (abs_nonneg _))
  have hy0 : 0 < y := one_pos.trans_le h1
  have hup : Real.log (∑ s, Real.exp (u s + v s)) - Real.log (∑ s, Real.exp (u s)) ≤
      Real.log y := by
    rw [sub_le_iff_le_add, ← Real.log_mul hy0.ne' hZ.ne', hy']
    exact Real.log_le_log hZv (sum_le_sum fun s _ => by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith [le_abs_self (v s)]))
  -- by the inequality of Cauchy and Schwarz, `Z² ≤ (∑ exp (u + v)) * ∑ exp (u - v)`
  have hlow : -Real.log y ≤
      Real.log (∑ s, Real.exp (u s + v s)) - Real.log (∑ s, Real.exp (u s)) := by
    have hcs : (∑ s, Real.exp (u s)) ^ 2 ≤ (∑ s, Real.exp (u s + v s)) *
        (y * ∑ s, Real.exp (u s)) := by
      refine (sum_sq_le_sum_mul_sum_of_sq_le_mul univ
        (f := fun s => Real.exp (u s + v s)) (g := fun s => Real.exp (u s - v s))
        (fun _ _ => (Real.exp_pos _).le) (fun _ _ => (Real.exp_pos _).le) fun s _ => by
          rw [← Real.exp_add, sq, ← Real.exp_add]
          exact (congrArg _ (by ring)).le).trans ?_
      rw [hy']
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => ?_) hZv.le
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith [neg_abs_le (v s)])
    have hZy : ∑ s, Real.exp (u s) ≤ (∑ s, Real.exp (u s + v s)) * y := by
      refine le_of_mul_le_mul_right ?_ hZ
      linarith
    have := Real.log_le_log hZ hZy
    rw [Real.log_mul hZv.ne' hy0.ne'] at this
    linarith
  have hl0 : 0 ≤ Real.log y := Real.log_nonneg h1
  calc (Real.log (∑ s, Real.exp (u s + v s)) - Real.log (∑ s, Real.exp (u s))) ^ 2
      ≤ Real.log y ^ 2 := sq_le_sq' hlow hup
    _ ≤ Real.exp (Real.log y / 2) ^ 2 := by
        refine pow_le_pow_left₀ hl0 ?_ 2
        have := Real.quadratic_le_exp_of_nonneg (div_nonneg hl0 zero_le_two)
        nlinarith [sq_nonneg (Real.log y / 2 - 1)]
    _ = y := by rw [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * (Real.log y / 2) = Real.log y by
        push_cast; ring, Real.exp_log hy0]

omit [Nonempty S] in
/-- The log-partition function of a random energy with coordinates in `L²` is in `L²`. -/
theorem memLp_two_log_sum_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {H : Ω → S → ℝ} (hH : ∀ s, MemLp (fun ω => H ω s) 2 μ) :
    MemLp (fun ω => Real.log (∑ s, Real.exp (H ω s))) 2 μ := by
  refine MemLp.mono' (g := fun ω => |Real.log (Fintype.card S)| + ∑ s, |H ω s|)
    ((memLp_const _).add (memLp_finsetSum _ fun s _ => (hH s).abs))
    (Finset.aemeasurable_fun_sum _ fun s _ =>
      (hH s).aestronglyMeasurable.aemeasurable.exp).log.aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  simpa using abs_log_sum_exp_le (fun _ : S => (0 : ℝ)) (H ω)

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ a, MeasurableSpace (X a)]
  {μ : ∀ a, Measure (X a)} [∀ a, IsProbabilityMeasure (μ a)] {g : ∀ a, S → X a → ℝ}

omit [Fintype S] [Nonempty S] in
/-- A random energy term with an exponential moment is in `L²`, also as a function of all points. -/
theorem memLp_two_comp_eval_of_integrable_exp_abs (hg : ∀ a s, Measurable (g a s))
    (hgi : ∀ a s, Integrable (fun t => Real.exp |g a s t|) (μ a)) (a : ι) (s : S) :
    MemLp (fun x : ∀ a, X a => g a s (x a)) 2 (Measure.pi μ) := by
  have h : MemLp (g a s) 2 (μ a) := by
    refine (memLp_two_iff_integrable_sq (hg a s).aestronglyMeasurable).2
      (((hgi a s).const_mul 2).mono' ((hg a s).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun t => ?_))
    have := Real.quadratic_le_exp_of_nonneg (abs_nonneg (g a s t))
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    linarith [abs_nonneg (g a s t)]
  exact h.comp_measurePreserving (measurePreserving_eval μ a)

/-- **The variance of the free energy of independent energy terms.** Let `x a` be independent random
points, and let `𝔼 exp |g a s (x a)| ≤ C a` for all configurations `s`. Then the variance of
`log ∑ s, exp (h s + ∑ a, g a s (x a))` is at most `∑ a, C a`. This is the inequality of Efron and
Stein, with the free energy without the term `a` as the comparison for the point `x a`. -/
theorem integral_sq_log_sum_exp_sub_le (hg : ∀ a s, Measurable (g a s))
    (hgi : ∀ a s, Integrable (fun t => Real.exp |g a s t|) (μ a)) {C : ι → ℝ}
    (hC : ∀ a s, ∫ t, Real.exp |g a s t| ∂μ a ≤ C a) (h : S → ℝ) {φ : (∀ a, X a) → ℝ}
    (hφ : ∀ x, φ x = Real.log (∑ s, Real.exp (h s + ∑ a, g a s (x a)))) :
    MemLp φ 2 (Measure.pi μ) ∧
    ∫ x, (φ x - ∫ y, φ y ∂Measure.pi μ) ^ 2 ∂Measure.pi μ ≤ ∑ a, C a := by
  classical
  have hL2 := memLp_two_comp_eval_of_integrable_exp_abs hg hgi
  let u : ι → (∀ a, X a) → S → ℝ := fun a x s => h s + ∑ b ∈ univ.erase a, g b s (x b)
  have hadd : ∀ a x s, h s + ∑ b, g b s (x b) = u a x s + g a s (x a) := fun a x s => by
    rw [← add_sum_erase _ _ (mem_univ a)]
    ring
  have hφ2 : MemLp φ 2 (Measure.pi μ) := by
    simp only [funext hφ]
    exact memLp_two_log_sum_exp fun s =>
      (memLp_const _).add (memLp_finsetSum _ fun a _ => hL2 a s)
  refine ⟨hφ2, (integral_sq_sub_integral_le_sum_pi μ hφ2
    (ψ := fun a x => Real.log (∑ s, Real.exp (u a x s))) (fun a => ?_) fun a =>
      memLp_two_log_sum_exp fun s =>
        (memLp_const _).add (memLp_finsetSum _ fun b _ => hL2 b s)).trans
          (sum_le_sum fun a _ => ?_)⟩
  · refine (Real.measurable_log.comp (Finset.measurable_fun_sum _ fun s _ =>
      Real.measurable_exp.comp (measurable_const.add (Finset.measurable_fun_sum _ fun b hb =>
        (hg b s).comp ?_)))).stronglyMeasurable
    exact measurable_iff_comap_le.2 (le_iSup₂_of_le b (ne_of_mem_erase hb) le_rfl)
  -- the weights of the measure without the term `a`
  let w : S → (∀ a, X a) → ℝ := fun s x => Real.exp (u a x s) / ∑ t, Real.exp (u a x t)
  have hum : ∀ s, Measurable fun x => u a x s := fun s => measurable_const.add
    (Finset.measurable_fun_sum _ fun b _ => (hg b s).comp (measurable_pi_apply b))
  have hwm : ∀ s, Measurable (w s) := fun s =>
    (hum s).exp.div (Finset.measurable_fun_sum _ fun t _ => (hum t).exp)
  have hZ : ∀ x, 0 < ∑ t, Real.exp (u a x t) := fun x =>
    sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have hw0 : ∀ s x, 0 ≤ w s x := fun s x => div_nonneg (Real.exp_pos _).le (hZ x).le
  have hw1 : ∀ x, ∑ s, w s x = 1 := fun x => by
    rw [← sum_div, div_self (hZ x).ne']
  have hwle : ∀ s x, w s x ≤ 1 := fun s x =>
    (single_le_sum (fun s _ => hw0 s x) (mem_univ s)).trans_eq (hw1 x)
  have hgi' : ∀ s, Integrable (fun x : ∀ a, X a => Real.exp |g a s (x a)|) (Measure.pi μ) :=
    fun s => (measurePreserving_eval μ a).integrable_comp_of_integrable (hgi a s)
  have hint : Integrable (fun x => ∑ s, w s x * Real.exp |g a s (x a)|) (Measure.pi μ) :=
    integrable_finsetSum _ fun s _ => (hgi' s).mono'
      ((hwm s).mul (measurable_norm.comp
        ((hg a s).comp (measurable_pi_apply a))).exp).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (hw0 s x) (Real.exp_pos _).le)]
        exact mul_le_of_le_one_left (Real.exp_pos _).le (hwle s x))
  calc ∫ x, (φ x - Real.log (∑ s, Real.exp (u a x s))) ^ 2 ∂Measure.pi μ
      ≤ ∫ x, ∑ s, w s x * Real.exp |g a s (x a)| ∂Measure.pi μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) hint
          (ae_of_all _ fun x => ?_)
        simp only [hφ, hadd a]
        exact sq_log_sum_exp_add_sub_le (u a x) fun s => g a s (x a)
    _ = ∫ x, ∫ t, ∑ s, w s x * Real.exp |g a s t| ∂μ a ∂Measure.pi μ :=
        integral_pi_integrate_out_coordinate μ a (fun x t => ∑ s, w s x * Real.exp |g a s t|)
          (fun x y t => by
            have : ∀ s, u a (Function.update x a y) s = u a x s := fun s => by
              simp only [u]
              exact congrArg _ (sum_congr rfl fun b hb => by
                rw [Function.update_of_ne (ne_of_mem_erase hb)])
            simp only [w, this]) hint
    _ ≤ ∫ _, C a ∂Measure.pi μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => integral_nonneg fun t =>
          sum_nonneg fun s _ => mul_nonneg (hw0 s x) (Real.exp_pos _).le) (integrable_const _)
          (ae_of_all _ fun x => ?_)
        dsimp only
        rw [integral_finsetSum _ fun s _ => (hgi a s).const_mul _]
        simp only [integral_const_mul]
        calc ∑ s, w s x * ∫ t, Real.exp |g a s t| ∂μ a ≤ ∑ s, w s x * C a :=
              sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hC a s) (hw0 s x)
          _ = C a := by rw [← sum_mul, hw1, one_mul]
    _ = C a := by simp

/-- **The variance of the free energy of bounded independent energy terms.** If `|g a s t| ≤ C`,
then `Var[log ∑ s, exp (h s + ∑ a, g a s (x a))] ≤ C² |ι|`. The comparison for the point `x a` is
the free energy without the term `a`, which differs by at most `C`
(`variance_pi_le_sum_sq_of_abs_sub_le`). -/
theorem variance_log_sum_exp_add_sum_le_of_abs_le (hg : ∀ a s, Measurable (g a s)) {C : ℝ}
    (hC : ∀ a s t, |g a s t| ≤ C) (h : S → ℝ) :
    Var[fun x : ∀ a, X a => Real.log (∑ s, Real.exp (h s + ∑ a, g a s (x a))); Measure.pi μ] ≤
      C ^ 2 * Fintype.card ι := by
  classical
  have hlse : ∀ T : Finset ι, Measurable fun x : ∀ a, X a =>
      Real.log (∑ s, Real.exp (h s + ∑ b ∈ T, g b s (x b))) := fun T =>
    Real.measurable_log.comp (Finset.measurable_sum _ fun s _ => (measurable_const.add
      (Finset.measurable_sum _ fun b _ => (hg b s).comp (measurable_pi_apply b))).exp)
  refine (variance_pi_le_sum_sq_of_abs_sub_le μ (by simpa using hlse univ)
    (ψ := fun a x => Real.log (∑ s, Real.exp (h s + ∑ b ∈ univ.erase a, g b s (x b))))
    (fun a => hlse _) (fun a x y => ?_) (c := fun _ => C) (fun a x => ?_)).trans_eq
      (by simp [mul_comm])
  · congr 1
    refine sum_congr rfl fun s _ => congrArg _ (congrArg _ (sum_congr rfl fun b hb => ?_))
    rw [Function.update_of_ne (ne_of_mem_erase hb)]
  · simpa only [← add_sum_erase _ _ (mem_univ a), add_zero, add_sub_cancel_left] using
      abs_log_sum_exp_sub_le_of_forall (fun _ => 0)
        (fun s => h s + ∑ b, g b s (x b)) (fun s => h s + ∑ b ∈ univ.erase a, g b s (x b))
        fun s => by
          rw [← add_sum_erase _ _ (mem_univ a)]
          simpa [add_sub_cancel_left, ← add_assoc, add_comm, add_left_comm] using hC a s (x a)

/-- **The mean free energy of independent energy terms lies between the mean and the exponential
moment of the terms.** If `𝔼 g a s (x a) = m a` and `𝔼 exp (g a s (x a)) = K a` for all `s`, then
`Z₀ + ∑ m a ≤ 𝔼 log ∑ s, exp (h s + ∑ a, g a s (x a)) ≤ Z₀ + ∑ log (K a)`, where
`Z₀ = log ∑ s, exp (h s)`. -/
theorem integral_log_sum_exp_mem_Icc (hgi : ∀ a s, Integrable (g a s) (μ a))
    (hge : ∀ a s, Integrable (fun t => Real.exp (g a s t)) (μ a)) {m K : ι → ℝ}
    (hm : ∀ a s, ∫ t, g a s t ∂μ a = m a) (hK : ∀ a s, ∫ t, Real.exp (g a s t) ∂μ a = K a)
    (h : S → ℝ) :
    ∫ x, Real.log (∑ s, Real.exp (h s + ∑ a, g a s (x a))) ∂Measure.pi μ ∈
      Set.Icc (Real.log (∑ s, Real.exp (h s)) + ∑ a, m a)
        (Real.log (∑ s, Real.exp (h s)) + ∑ a, Real.log (K a)) := by
  have hZ : 0 < ∑ s, Real.exp (h s) := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have hi : ∀ a s, Integrable (fun x : ∀ a, X a => g a s (x a)) (Measure.pi μ) := fun a s =>
    (measurePreserving_eval μ a).integrable_comp_of_integrable (hgi a s)
  have hF : Integrable (fun x => Real.log (∑ s, Real.exp (h s + ∑ a, g a s (x a))))
      (Measure.pi μ) := integrable_log_sum_exp fun s =>
    (integrable_const _).add (integrable_finsetSum _ fun a _ => hi a s)
  constructor
  · have hs : ∀ s, ∫ x : ∀ a, X a, (h s + ∑ a, g a s (x a)) ∂Measure.pi μ = h s + ∑ a, m a :=
      fun s => by
        rw [integral_add (integrable_const _) (integrable_finsetSum _ fun a _ => hi a s),
          integral_finsetSum _ fun a _ => hi a s]
        simp [integral_comp_eval (hgi _ s).aestronglyMeasurable, hm]
    refine le_trans (le_of_eq ?_) (log_sum_exp_integral_le fun s =>
      (integrable_const _).add (integrable_finsetSum _ fun a _ => hi a s))
    simp only [hs, Real.exp_add, ← sum_mul]
    rw [Real.log_mul hZ.ne' (Real.exp_pos _).ne', Real.log_exp]
  · have he : ∀ s, Integrable (fun x : ∀ a, X a => Real.exp (h s + ∑ a, g a s (x a)))
        (Measure.pi μ) := fun s => by
      simp only [Real.exp_add, Real.exp_sum]
      exact (Integrable.fintype_prod_dep fun a => hge a s).const_mul _
    have hK0 : ∀ a, 0 < K a := fun a => by
      obtain ⟨s⟩ := ‹Nonempty S›
      rw [← hK a s]
      exact integral_exp_pos (hge a s)
    refine (integral_log_le_log_integral (fun x => sum_pos (fun _ _ => Real.exp_pos _)
      univ_nonempty) (integrable_finsetSum _ fun s _ => he s) hF).trans_eq ?_
    rw [integral_finsetSum _ fun s _ => he s]
    have hP : ∀ s, ∫ x : ∀ a, X a, ∏ a, Real.exp (g a s (x a)) ∂Measure.pi μ = ∏ a, K a :=
      fun s => by
        rw [integral_fintype_prod_eq_prod fun a t => Real.exp (g a s t)]
        exact prod_congr rfl fun a _ => hK a s
    simp only [Real.exp_add, Real.exp_sum, integral_const_mul, hP, ← sum_mul]
    rw [Real.log_mul hZ.ne' (prod_pos fun a _ => hK0 a).ne',
      Real.log_prod fun a _ => (hK0 a).ne']

/-- **The mean free energy is convex in the energy.** If every energy `H v s` is a convex function
of a parameter `v`, then so is `𝔼 log ∑ s, exp (H v s)`. -/
theorem convexOn_integral_log_sum_exp {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [AddCommGroup V] [Module ℝ V] {D : Set V} (hD : Convex ℝ D)
    {H : V → Ω → S → ℝ} (hH : ∀ ω s, ConvexOn ℝ D fun v => H v ω s)
    (hi : ∀ v ∈ D, ∀ s, Integrable (fun ω => H v ω s) P) :
    ConvexOn ℝ D fun v => ∫ ω, Real.log (∑ s, Real.exp (H v ω s)) ∂P := by
  let _ : MeasurableSpace S := ⊤
  refine integral_convexOn_of_integrand_ae hD (ae_of_all _ fun ω => ?_) fun v hv =>
    integrable_log_sum_exp (hi v hv)
  have := convexOn_log_integral_exp (μ := (.count : Measure S)) hD (hH ω) fun _ _ => .of_finite
  simpa using this

section Approximation

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {J : Type*} {S ι X : J → Type*}
  [∀ j, Fintype (S j)] [∀ j, Nonempty (S j)] [∀ j, Fintype (ι j)] [∀ j, MeasurableSpace (X j)]
  {μ : ∀ j, Measure (X j)} [∀ j, IsProbabilityMeasure (μ j)] {φ : ∀ j, S j → X j → E}

/-- **The mean free energy depends continuously on the energy function, uniformly in the model.**
Let the energy of the configuration `s` be `h s + ∑ a, f (φ s (x a))` for independent points `x a`,
where `φ s (x a)` has a law `ν` that does not depend on `s`. Let `f n → f` almost everywhere for
`ν`, with `|f n| ≤ B`, where `exp (t * B)` is integrable for every `t`. Then the mean free energies
for `f n` converge to the one for `f` with an error of at most `ε` per term, uniformly over all sets
of configurations, numbers of terms, maps `φ` and functions `h`. -/
theorem eventually_forall_abs_integral_log_sum_exp_sub_le
    (hφ : ∀ j s, MeasurePreserving (φ j s) (μ j) ν) (h : ∀ j, S j → ℝ) {f : E → ℝ} {g : ℕ → E → ℝ}
    (hf : Measurable f) (hg : ∀ n, Measurable (g n)) {B : E → ℝ}
    (hgB : ∀ n, ∀ᵐ x ∂ν, |g n x| ≤ B x) (hB : ∀ t, Integrable (fun x => Real.exp (t * B x)) ν)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun n => g n x) atTop (𝓝 (f x))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ j,
      |∫ x, Real.log (∑ s, Real.exp (h j s + ∑ a, g n (φ j s (x a))))
          ∂(Measure.pi fun _ : ι j => μ j) -
        ∫ x, Real.log (∑ s, Real.exp (h j s + ∑ a, f (φ j s (x a))))
          ∂(Measure.pi fun _ : ι j => μ j)| ≤ ε * Fintype.card (ι j) := by
  cases isEmpty_or_nonempty J
  · exact .of_forall fun _ j => isEmptyElim j
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have : IsProbabilityMeasure ν := by
    rw [← (hφ j₀ (Classical.arbitrary _)).map_eq]
    infer_instance
  let Z : ∀ j, (E → ℝ) → ℝ := fun j u => ∫ x,
    Real.log (∑ s, Real.exp (h j s + ∑ a, u (φ j s (x a))))
    ∂(Measure.pi fun _ : ι j => μ j)
  let L : J → ℝ := fun j => Real.log (∑ s, Real.exp (h j s))
  have hZ : ∀ j, ∀ u ∈ measurableExpMoments ν, Z j u ∈ Set.Icc
      (L j + Fintype.card (ι j) * ∫ x, u x ∂ν)
      (L j + Fintype.card (ι j) * Real.log (∫ x, Real.exp (u x) ∂ν)) := fun j u hu => by
    have := integral_log_sum_exp_mem_Icc (μ := fun _ : ι j => μ j) (g := fun _ s x => u (φ j s x))
      (fun _ s => (hφ j s).integrable_comp_of_integrable
        (integrable_of_mem_measurableExpMoments hu))
      (fun _ s => (hφ j s).integrable_comp_of_integrable
        (integrable_exp_of_mem_measurableExpMoments hu))
      (m := fun _ => ∫ x, u x ∂ν) (K := fun _ => ∫ x, Real.exp (u x) ∂ν)
      (fun _ s => by rw [← (hφ j s).map_eq, integral_map (hφ j s).aemeasurable
        hu.1.aestronglyMeasurable])
      (fun _ s => by rw [← (hφ j s).map_eq, integral_map (hφ j s).aemeasurable
        hu.1.exp.aestronglyMeasurable]) (h j)
    simpa only [sum_const, card_univ, nsmul_eq_mul] using this
  have hc : ∀ j, ConvexOn ℝ (measurableExpMoments ν : Set (E → ℝ)) (Z j) := fun j => by
    refine convexOn_integral_log_sum_exp (Submodule.convex _) (fun x s => ?_) fun u hu s => ?_
    · refine ⟨Submodule.convex _, fun u _ v _ a b _ _ hab => le_of_eq ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
      linear_combination -h j s * hab
    · exact (integrable_const _).add (integrable_finsetSum _ fun a _ =>
        (measurePreserving_eval (fun _ : ι j => μ j) a).integrable_comp_of_integrable
          ((hφ j s).integrable_comp_of_integrable (integrable_of_mem_measurableExpMoments hu)))
  -- apply the approximation theorem to the mean free energy per term
  have key := eventually_forall_abs_sub_lt_of_convexOn_measurableExpMoments (μ := ν)
    (Φ := fun (j : {j // Nonempty (ι j)}) u => (Fintype.card (ι j.val) : ℝ)⁻¹ *
        (Z j.val u - L j.val))
    (fun j => ((hc j.val).add_const (-L j.val)).smul (by positivity))
    (fun ⟨j, hj⟩ u hu => by
      have : (0 : ℝ) < Fintype.card (ι j) := Nat.cast_pos.2 Fintype.card_pos
      rw [← div_eq_inv_mul, le_div_iff₀ this]
      linarith [(hZ j u hu).1])
    (fun ⟨j, hj⟩ u hu => by
      have : (0 : ℝ) < Fintype.card (ι j) := Nat.cast_pos.2 Fintype.card_pos
      rw [← div_eq_inv_mul, div_le_iff₀ this]
      linarith [(hZ j u hu).2]) hf hg hgB hB hlim hε
  filter_upwards [key] with n hn j
  rcases isEmpty_or_nonempty (ι j) with hj | hj
  · simp
  · have hcard : (0 : ℝ) < Fintype.card (ι j) := Nat.cast_pos.2 Fintype.card_pos
    have := hn ⟨j, hj⟩
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hcard),
      sub_sub_sub_cancel_right, ← div_eq_inv_mul, div_lt_iff₀ hcard] at this
    exact this.le

end Approximation

end MeasureTheory

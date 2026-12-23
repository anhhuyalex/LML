/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedTilted
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.QuadraticTaylor
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IndependentEnergyTerms
public import LeanMachineLearning.ForMathlib.Probability.Moments.LindebergReplacement

/-!
# Universality of the free energy for smooth functions of linear forms

Let the energy of a configuration `s` be `h s + ∑ p, u (∑ i, w s i * x p i)`, where the entries
`x p i` are independent and `u` has three bounded derivatives. If the weights `w s i` are small, the
mean of `log ∑ s, exp` depends on the law of the entries only through its first two moments, up to
a small error. The proof is the Lindeberg replacement method. The second-order expansion in one
entry is the expansion of a log-partition function whose energy is a smooth function of a real
parameter.

The case of energies that are linear in the entries is in `LogPartitionUniversality.lean`.

## Main results

* `ProbabilityTheory.exists_forall_abs_log_integral_exp_sub_quadratic_le`: the expansion of
  `y ↦ log ∫ exp (g y a) dη` up to the second order.
* `ProbabilityTheory.abs_integral_log_integral_exp_sub_le_of_hasDerivAt`: the comparison of two
  families of laws of the entries, for any energy on a finite measure space that has three bounded
  derivatives in every entry.
* `ProbabilityTheory.abs_integral_log_integral_exp_comp_linear_sub_le`: the case of smooth functions
  of linear forms, for any space of configurations.
* `ProbabilityTheory.abs_integral_log_sum_exp_comp_linear_sub_le`: the same for finitely many
  configurations.

## References

* [S. Chatterjee, *A generalization of the Lindeberg principle*, Ann. Probab. 34, 2006].
* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 8.3.
-/

@[expose] public section

open MeasureTheory Filter Topology Function Finset

namespace ProbabilityTheory

section Expansion

variable {α : Type*} [MeasurableSpace α] {η : Measure α} [IsFiniteMeasure η] [NeZero η]

/-- **Second-order expansion of a log-partition function in a parameter.** Let the energy `g y a`
have three derivatives in `y`, bounded by `D₁`, `D₂` and `D₃`. Then `y ↦ log ∫ exp (g y a) dη` is a
quadratic polynomial up to an error of at most `(D₃ + 6 D₁ D₂ + 6 D₁ ^ 3) / 6 * |y| ^ 3`. -/
theorem exists_forall_abs_log_integral_exp_sub_quadratic_le {g g₁ g₂ g₃ : ℝ → α → ℝ}
    (hm : ∀ t, Measurable (g t)) (hm₁ : ∀ t, Measurable (g₁ t)) (hm₂ : ∀ t, Measurable (g₂ t))
    (hm₃ : ∀ t, Measurable (g₃ t)) (hg : ∀ a t, HasDerivAt (fun r => g r a) (g₁ t a) t)
    (hg₁ : ∀ a t, HasDerivAt (fun r => g₁ r a) (g₂ t a) t)
    (hg₂ : ∀ a t, HasDerivAt (fun r => g₂ r a) (g₃ t a) t) {A D₁ D₂ D₃ : ℝ}
    (hA : ∀ a, g 0 a ≤ A) (hD₁ : ∀ t a, |g₁ t a| ≤ D₁) (hD₂ : ∀ t a, |g₂ t a| ≤ D₂)
    (hD₃ : ∀ t a, |g₃ t a| ≤ D₃) :
    ∃ b c, ∀ y, |Real.log (∫ a, Real.exp (g y a) ∂η) -
      (Real.log (∫ a, Real.exp (g 0 a) ∂η) + y * b + y ^ 2 * c)| ≤
        (D₃ + 6 * (D₁ * D₂) + 6 * D₁ ^ 3) / 6 * |y| ^ 3 := by
  obtain ⟨a₀⟩ : Nonempty α := η.nonempty_of_neZero
  have h1 : 0 ≤ D₁ := (abs_nonneg _).trans (hD₁ 0 a₀)
  have h2 : 0 ≤ D₂ := (abs_nonneg _).trans (hD₂ 0 a₀)
  -- the energy is bounded above, locally uniformly in the parameter
  have hup (t : ℝ) (a : α) : g t a ≤ A + D₁ * |t| := by
    have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ => (hg a r).hasDerivWithinAt) (fun r _ => hD₁ r a) (Set.mem_univ 0) (Set.mem_univ t)
    rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
    linarith [le_abs_self (g t a - g 0 a), hA a]
  have hball (t : ℝ) : ∀ r ∈ Metric.ball t 1, ∀ a, g r a ≤ A + D₁ * (|t| + 1) := fun r hr a => by
    refine (hup r a).trans ?_
    have h := abs_sub_abs_le_abs_sub r t
    rw [Metric.mem_ball, Real.dist_eq] at hr
    gcongr
    linarith
  have hi (t : ℝ) : Integrable (fun a => Real.exp (g t a)) η :=
    .of_bound (hm t).exp.aestronglyMeasurable (Real.exp (A + D₁ * |t|)) (ae_of_all _ fun a => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (hup t a))
  have hP (t : ℝ) : IsProbabilityMeasure (η.tilted (g t)) := isProbabilityMeasure_tilted (hi t)
  -- the average of an observable with a bounded derivative
  have hav {F F' : ℝ → α → ℝ} (hF : ∀ t, Measurable (F t)) (hF' : ∀ t, Measurable (F' t))
      {C C' : ℝ} (hC : ∀ t a, |F t a| ≤ C) (hC' : ∀ t a, |F' t a| ≤ C')
      (hd : ∀ a t, HasDerivAt (fun r => F r a) (F' t a) t) (t : ℝ) :=
    hasDerivAt_integral_tilted_of_bounded_moving (μ := η) (Metric.ball_mem_nhds t one_pos)
      (fun r _ => hm r) (hm₁ t) (hball t) (integrable_const D₁) (fun r _ => hD₁ r)
      (fun a r _ => hg a r) (fun r _ => hF r) (hF' t) (fun r _ => hC r) (fun r _ => hC' r)
      fun a r _ => hd a r
  have hbd (t : ℝ) {F : α → ℝ} {C : ℝ} (hC : ∀ a, |F a| ≤ C) :
      |∫ a, F a ∂η.tilted (g t)| ≤ C := by
    simpa using norm_integral_le_of_norm_le_const (μ := η.tilted (g t)) (f := F) (C := C)
      (ae_of_all _ hC)
  have hsq (t : ℝ) (a : α) : |g₁ t a ^ 2| ≤ D₁ ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hD₁ t a) 2
  have h12 (t : ℝ) (a : α) : |2 * g₁ t a * g₂ t a| ≤ 2 * D₁ * D₂ := by
    rw [abs_mul, abs_mul, abs_two]
    exact mul_le_mul (by linarith [hD₁ t a]) (hD₂ t a) (abs_nonneg _) (by positivity)
  let m : ℝ → ℝ := fun t => ∫ a, g₁ t a ∂η.tilted (g t)
  let v : ℝ → ℝ := fun t => (∫ a, g₂ t a ∂η.tilted (g t)) +
    ((∫ a, g₁ t a ^ 2 ∂η.tilted (g t)) - m t ^ 2)
  have hZ (t : ℝ) : HasDerivAt (fun r => Real.log (∫ a, Real.exp (g r a) ∂η)) (m t) t :=
    hasDerivAt_log_integral_exp_of_dominated (Metric.ball_mem_nhds t one_pos)
      (.of_forall fun r => (hm r).exp.aestronglyMeasurable) (hi t)
      ((hm₁ t).mul (hm t).exp).aestronglyMeasurable
      (integrable_const (D₁ * Real.exp (A + D₁ * (|t| + 1)))) (ae_of_all _ fun a r hr => by
        rw [abs_mul, Real.abs_exp]
        exact mul_le_mul (hD₁ r a) (Real.exp_le_exp.2 (hball t r hr a)) (Real.exp_pos _).le h1)
      (ae_of_all _ fun a r _ => hg a r)
  have hm' (t : ℝ) : HasDerivAt m (v t) t := by
    refine (hav hm₁ hm₂ hD₁ hD₂ hg₁ t).congr_deriv ?_
    simp only [v, m, sq]
  have hv' (t : ℝ) := ((hav hm₂ hm₃ hD₂ hD₃ hg₂ t).add
    ((hav (F := fun t a => g₁ t a ^ 2) (F' := fun t a => 2 * g₁ t a * g₂ t a)
      (fun t => (hm₁ t).pow_const 2) (fun t => ((hm₁ t).const_mul 2).mul (hm₂ t)) hsq h12
      (fun a t => ((hg₁ a t).pow 2).congr_deriv (by simp)) t).sub ((hm' t).pow 2)))
  have hvL (t : ℝ) : ‖v t - v 0‖ ≤ (D₃ + 6 * (D₁ * D₂) + 6 * D₁ ^ 3) * |t - 0| := by
    refine convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ => (hv' r).hasDerivWithinAt) (fun r _ => ?_) (Set.mem_univ 0) (Set.mem_univ t)
    have e1 := hbd r (hD₃ r)
    have e2 := hbd r (F := fun a => g₂ r a * g₁ r a) (C := D₂ * D₁) fun a => by
      rw [abs_mul]; exact mul_le_mul (hD₂ r a) (hD₁ r a) (abs_nonneg _) h2
    have e3 := hbd r (hD₂ r)
    have e4 := hbd r (hD₁ r)
    have e5 := hbd r (h12 r)
    have e6 := hbd r (F := fun a => g₁ r a ^ 2 * g₁ r a) (C := D₁ ^ 2 * D₁) fun a => by
      rw [abs_mul]; exact mul_le_mul (hsq r a) (hD₁ r a) (abs_nonneg _) (by positivity)
    have e7 := hbd r (hsq r)
    have p1 := mul_le_mul e3 e4 (abs_nonneg _) h2
    have p2 := mul_le_mul e7 e4 (abs_nonneg _) (sq_nonneg D₁)
    have p3 : |v r| ≤ D₂ + (D₁ ^ 2 + D₁ ^ 2) := by
      refine (abs_add_le _ _).trans (add_le_add e3 ((abs_sub _ _).trans (add_le_add e7 ?_)))
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) e4 2
    have p4 := mul_le_mul e4 p3 (abs_nonneg _) h1
    rw [← abs_mul] at p1 p2 p4
    rw [Real.norm_eq_abs]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    rw [abs_le] at *
    constructor <;> nlinarith
  refine ⟨m 0, v 0 / 2, fun y => ?_⟩
  have h := norm_sub_sub_smul_sub_smul_le_of_norm_deriv_sub_le_mul_abs (x₀ := 0) (x := y)
    (fun t _ => (hZ t).hasDerivWithinAt) (fun t _ => (hm' t).hasDerivWithinAt) fun t _ => hvL t
  simp only [sub_zero, smul_eq_mul, Real.norm_eq_abs] at h
  refine (le_of_eq (congrArg _ ?_)).trans h
  ring

end Expansion

section Replacement

variable {α K : Type*} [MeasurableSpace α] {η : Measure α} [IsFiniteMeasure η] [NeZero η]
  [Fintype K] [DecidableEq K]

/-- **Universality of the free energy for an energy that is smooth in every entry.** Let the energy
`H x a` depend on independent real entries `x k`, with three bounded derivatives in every entry. If
the entries have the same first two moments under two families of laws, then the means of
`log ∫ exp (H x a) dη` differ by at most the sum over the entries of
`(D₃ k + 6 D₁ k D₂ k + 6 D₁ k ^ 3) / 6` times the sum of the third absolute moments. -/
theorem abs_integral_log_integral_exp_sub_le_of_hasDerivAt {μ ν : K → Measure ℝ}
    [∀ k, IsProbabilityMeasure (μ k)] [∀ k, IsProbabilityMeasure (ν k)]
    (hμ : ∀ k, Integrable (fun x => |x| ^ 3) (μ k)) (hν : ∀ k, Integrable (fun x => |x| ^ 3) (ν k))
    (h1 : ∀ k, ∫ x, x ∂μ k = ∫ x, x ∂ν k) (h2 : ∀ k, ∫ x, x ^ 2 ∂μ k = ∫ x, x ^ 2 ∂ν k)
    {H : (K → ℝ) → α → ℝ} {H₁ H₂ H₃ : K → (K → ℝ) → α → ℝ} (hm : ∀ x, Measurable (H x))
    (hm₁ : ∀ k x, Measurable (H₁ k x)) (hm₂ : ∀ k x, Measurable (H₂ k x))
    (hm₃ : ∀ k x, Measurable (H₃ k x))
    (hH : ∀ k x a t, HasDerivAt (fun y => H (update x k y) a) (H₁ k (update x k t) a) t)
    (hH₁ : ∀ k x a t, HasDerivAt (fun y => H₁ k (update x k y) a) (H₂ k (update x k t) a) t)
    (hH₂ : ∀ k x a t, HasDerivAt (fun y => H₂ k (update x k y) a) (H₃ k (update x k t) a) t)
    {A : (K → ℝ) → ℝ} (hA : ∀ x a, H x a ≤ A x) {D₁ D₂ D₃ : K → ℝ}
    (hD₁ : ∀ k x a, |H₁ k x a| ≤ D₁ k) (hD₂ : ∀ k x a, |H₂ k x a| ≤ D₂ k)
    (hD₃ : ∀ k x a, |H₃ k x a| ≤ D₃ k)
    (hi : ∀ s : Finset K, Integrable (fun x => Real.log (∫ a, Real.exp (H x a) ∂η))
      (Measure.pi (s.piecewise μ ν))) :
    |(∫ x, Real.log (∫ a, Real.exp (H x a) ∂η) ∂Measure.pi μ) -
      ∫ x, Real.log (∫ a, Real.exp (H x a) ∂η) ∂Measure.pi ν| ≤
      ∑ k, (D₃ k + 6 * (D₁ k * D₂ k) + 6 * D₁ k ^ 3) / 6 *
        ((∫ x, |x| ^ 3 ∂μ k) + ∫ x, |x| ^ 3 ∂ν k) := by
  refine norm_integral_pi_sub_integral_pi_le_of_norm_sub_quadratic_le hμ hν
    (fun k => (integral_clm_eq_and_integral_clm_apply_self_eq (h1 k) (h2 k)).1)
    (fun k => (integral_clm_eq_and_integral_clm_apply_self_eq (h1 k) (h2 k)).2) hi fun k x => ?_
  obtain ⟨b, c, h⟩ := exists_forall_abs_log_integral_exp_sub_quadratic_le (η := η)
    (g := fun y => H (update x k y)) (g₁ := fun y => H₁ k (update x k y))
    (g₂ := fun y => H₂ k (update x k y)) (g₃ := fun y => H₃ k (update x k y)) (fun _ => hm _)
    (fun _ => hm₁ k _) (fun _ => hm₂ k _) (fun _ => hm₃ k _) (hH k x) (hH₁ k x) (hH₂ k x)
    (hA _) (fun _ => hD₁ k _) (fun _ => hD₂ k _) fun _ => hD₃ k _
  refine ⟨Real.log (∫ a, Real.exp (H (update x k 0) a) ∂η), b • ContinuousLinearMap.id ℝ ℝ,
    (c • ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ), fun y =>
      (le_of_eq (congrArg _ ?_)).trans (h y)⟩
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul]
  ring

end Replacement

variable {T S P I : Type*} [MeasurableSpace T] [Fintype S] [Nonempty S] [Fintype P] [Fintype I]

/-- A function with the derivative bounded by `D` has linear growth. -/
private theorem abs_le_of_hasDerivAt {u u₁ : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (u₁ t) t) {D : ℝ}
    (hD : ∀ t, |u₁ t| ≤ D) (t : ℝ) : |u t| ≤ |u 0| + D * |t| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (hu r).hasDerivWithinAt) (fun r _ => hD r) (Set.mem_univ 0) (Set.mem_univ t)
  rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
  linarith [abs_sub_abs_le_abs_sub (u t) (u 0)]

/-- The free energy is integrable, because `u` has linear growth and the entries have a mean. -/
private theorem integrable_log_integral_exp_comp_linear {η : Measure T} [IsFiniteMeasure η]
    [NeZero η] {κ : P × I → Measure ℝ} [∀ k, IsProbabilityMeasure (κ k)]
    (hκ : ∀ k, Integrable (fun x => |x| ^ 3) (κ k)) {u u₁ : ℝ → ℝ}
    (hu : ∀ t, HasDerivAt u (u₁ t) t) {D : ℝ} (hD : ∀ t, |u₁ t| ≤ D) {h : T → ℝ}
    (hh : Measurable h) {B : ℝ} (hB : ∀ s, |h s| ≤ B) {w : T → I → ℝ} (hwm : Measurable w) {δ : ℝ}
    (hw : ∀ s i, |w s i| ≤ δ) :
    Integrable (fun x : P × I → ℝ =>
      Real.log (∫ s, Real.exp (h s + ∑ p, u (∑ i, w s i * x (p, i))) ∂η)) (Measure.pi κ) := by
  have hum : Measurable u :=
    (continuous_iff_continuousAt.2 fun t => (hu t).continuousAt).measurable
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hE : Measurable fun z : (P × I → ℝ) × T =>
      h z.2 + ∑ p, u (∑ i, w z.2 i * z.1 (p, i)) := by fun_prop
  have h1 (k : P × I) : Integrable (fun x : P × I → ℝ => |x k|) (Measure.pi κ) := by
    refine integrable_comp_eval (E := ℝ) (μ := κ) (f := fun x : ℝ => |x|) ?_
    simpa using integrable_norm_pow_of_le (f := fun x : ℝ => x) aestronglyMeasurable_id
      (by norm_num : 1 ≤ 3) (hκ k)
  refine Integrable.mono' (g := fun x => |Real.log (η.real Set.univ)| +
    (B + ∑ p, (|u 0| + D * ∑ i, δ * |x (p, i)|)))
    ((integrable_const _).add ((integrable_const _).add
      (integrable_finsetSum _ fun p _ => (integrable_const _).add ((integrable_finsetSum _
        fun i _ => (h1 (p, i)).const_mul δ).const_mul D))))
    hE.exp.stronglyMeasurable.integral_prod_right'.measurable.log.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  refine sub_le_iff_le_add'.1 ((abs_sub_abs_le_abs_sub _ _).trans
    (abs_log_integral_exp_sub_log_measureReal_le (hE.comp measurable_prodMk_left).aemeasurable
      (ae_of_all _ fun s => ?_)))
  refine (abs_add_le _ _).trans (add_le_add (hB s) ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun p _ => (abs_le_of_hasDerivAt hu hD _).trans ?_)))
  gcongr
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hw s i) (abs_nonneg _)

omit [Fintype P] in
/-- The linear form of the vector `p` as a function of the entry `(p, i)`. -/
private theorem hasDerivAt_linear_update [DecidableEq P] [DecidableEq I] (w : I → ℝ) (k : P × I)
    (x : P × I → ℝ) (q : P) (t : ℝ) :
    HasDerivAt (fun y => ∑ j, w j * update x k y (q, j)) (if q = k.1 then w k.2 else 0) t := by
  have h (j : I) : HasDerivAt (fun y => w j * update x k y (q, j))
      (w j * if (q, j) = k then 1 else 0) t := by
    refine HasDerivAt.const_mul _ ?_
    by_cases hq : (q, j) = k
    · subst hq; simpa using hasDerivAt_id' t
    · simpa [update_of_ne hq, hq] using hasDerivAt_const t (x (q, j))
  refine (HasDerivAt.fun_sum fun j _ => h j).congr_deriv ?_
  obtain ⟨p, i⟩ := k
  by_cases hq : q = p <;> simp [hq, Prod.mk.injEq]

/-- **Universality of the free energy for a smooth function of linear forms,** for any finite
measure `η` on the configurations. Let the energy of `s` be `h s + ∑ p, u (∑ i, w s i * x p i)` with
independent entries `x p i`, where `h` is bounded, `|w s i| ≤ δ` and `u` has three bounded
derivatives. If two laws of the entry `(p, i)` have the same first two moments, for all `p` and
`i`, then the mean free energies differ by at most `L δ ^ 3 / 6` times the sum of all third
absolute moments, where `L = D₃ + 6 D₁ D₂ + 6 D₁ ^ 3`. -/
theorem abs_integral_log_integral_exp_comp_linear_sub_le {η : Measure T} [IsFiniteMeasure η]
    [NeZero η] {μ ν : P × I → Measure ℝ} [∀ k, IsProbabilityMeasure (μ k)]
    [∀ k, IsProbabilityMeasure (ν k)] (hμ : ∀ k, Integrable (fun x => |x| ^ 3) (μ k))
    (hν : ∀ k, Integrable (fun x => |x| ^ 3) (ν k)) (h1 : ∀ k, ∫ x, x ∂μ k = ∫ x, x ∂ν k)
    (h2 : ∀ k, ∫ x, x ^ 2 ∂μ k = ∫ x, x ^ 2 ∂ν k) {u u₁ u₂ u₃ : ℝ → ℝ}
    (hu : ∀ t, HasDerivAt u (u₁ t) t) (hu₁ : ∀ t, HasDerivAt u₁ (u₂ t) t)
    (hu₂ : ∀ t, HasDerivAt u₂ (u₃ t) t) {D₁ D₂ D₃ : ℝ}
    (hD₁ : ∀ t, |u₁ t| ≤ D₁) (hD₂ : ∀ t, |u₂ t| ≤ D₂) (hD₃ : ∀ t, |u₃ t| ≤ D₃) {h : T → ℝ}
    (hh : Measurable h) {B : ℝ} (hB : ∀ s, |h s| ≤ B) {w : T → I → ℝ} (hwm : Measurable w) {δ : ℝ}
    (hw : ∀ s i, |w s i| ≤ δ) :
    |(∫ x, Real.log (∫ s, Real.exp (h s + ∑ p, u (∑ i, w s i * x (p, i))) ∂η) ∂Measure.pi μ) -
      ∫ x, Real.log (∫ s, Real.exp (h s + ∑ p, u (∑ i, w s i * x (p, i))) ∂η) ∂Measure.pi ν| ≤
      ∑ k, (D₃ + 6 * (D₁ * D₂) + 6 * D₁ ^ 3) / 6 * δ ^ 3 *
        ((∫ x, |x| ^ 3 ∂μ k) + ∫ x, |x| ^ 3 ∂ν k) := by
  classical
  have hD0 : 0 ≤ D₁ := (abs_nonneg _).trans (hD₁ 0)
  have hm {v v' : ℝ → ℝ} (hv : ∀ t, HasDerivAt v (v' t) t) : Measurable v :=
    (continuous_iff_continuousAt.2 fun t => (hv t).continuousAt).measurable
  have hum := hm hu
  have hu₃ : Measurable u₃ := by
    rw [← funext fun t => (hu₂ t).deriv]
    exact measurable_deriv u₂
  have hpow (s : T) (i : I) (n : ℕ) {z D : ℝ} (hz : |z| ≤ D) : |w s i ^ n * z| ≤ δ ^ n * D := by
    have hδ : 0 ≤ δ := (abs_nonneg _).trans (hw s i)
    rw [abs_mul, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hw s i) n) hz (abs_nonneg _) (by positivity)
  -- the derivatives in the entry `(p, i)` involve only the term `p`
  have hder {v v' : ℝ → ℝ} (hv : ∀ t, HasDerivAt v (v' t) t) (n : ℕ) (k : P × I)
      (x : P × I → ℝ) (s : T) (t : ℝ) :
      HasDerivAt (fun y => w s k.2 ^ n * v (∑ j, w s j * update x k y (k.1, j)))
        (w s k.2 ^ (n + 1) * v' (∑ j, w s j * update x k t (k.1, j))) t :=
    (((hv _).comp t (hasDerivAt_linear_update (w s) k x k.1 t)).const_mul _).congr_deriv (by
      rw [ite_eq_left rfl]; ring)
  have hdm {v : ℝ → ℝ} (hv : Measurable v) (n : ℕ) (k : P × I) (x : P × I → ℝ) :
      Measurable fun s => w s k.2 ^ n * v (∑ i, w s i * x (k.1, i)) := by fun_prop
  refine (abs_integral_log_integral_exp_sub_le_of_hasDerivAt (η := η) hμ hν h1 h2
    (H := fun x s => h s + ∑ p, u (∑ i, w s i * x (p, i)))
    (H₁ := fun k x s => w s k.2 ^ 1 * u₁ (∑ i, w s i * x (k.1, i)))
    (H₂ := fun k x s => w s k.2 ^ 2 * u₂ (∑ i, w s i * x (k.1, i)))
    (H₃ := fun k x s => w s k.2 ^ 3 * u₃ (∑ i, w s i * x (k.1, i)))
    (fun _ => by fun_prop) (hdm (hm hu₁) 1) (hdm (hm hu₂) 2) (hdm hu₃ 3) (fun k x s t => ?_)
    (hder hu₁ 1) (hder hu₂ 2) (A := fun x => B + ∑ p, (|u 0| + D₁ * ∑ i, δ * |x (p, i)|))
    (fun x s => ?_) (fun k x s => hpow s k.2 1 (hD₁ _)) (fun k x s => hpow s k.2 2 (hD₂ _))
    (fun k x s => hpow s k.2 3 (hD₃ _)) (fun s => ?_)).trans_eq ?_
  · refine ((HasDerivAt.fun_sum fun p _ =>
      (hu _).comp t (hasDerivAt_linear_update (w s) k x p t)).const_add (h s)).congr_deriv ?_
    simp [mul_comm]
  · refine add_le_add ((le_abs_self _).trans (hB s)) (sum_le_sum fun p _ =>
      (le_abs_self _).trans ((abs_le_of_hasDerivAt hu hD₁ _).trans ?_))
    gcongr
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hw s i) (abs_nonneg _)
  · have hpi (k : P × I) : IsProbabilityMeasure (s.piecewise μ ν k) := by
      by_cases hk : k ∈ s <;> simp only [hk, piecewise_eq_of_mem, piecewise_eq_of_notMem,
        not_false_eq_true] <;> infer_instance
    refine integrable_log_integral_exp_comp_linear (fun k => ?_) hu hD₁ hh hB hwm hw
    by_cases hk : k ∈ s
    · simpa only [piecewise_eq_of_mem _ _ _ hk] using hμ k
    · simpa only [piecewise_eq_of_notMem _ _ _ hk] using hν k
  · exact sum_congr rfl fun k _ => by ring

/-- **Universality of the free energy for a smooth function of linear forms.** Let the energy of
`s` be `h s + ∑ p, u (∑ i, w s i * x p i)` with independent entries `x p i`, where `|w s i| ≤ δ` and
`u` has three bounded derivatives. If two laws of the entries have the same first two moments, then
the mean free energies differ by at most `#P * #I * L * δ ^ 3 / 6` times the sum of the third
absolute moments, where `L = D₃ + 6 D₁ D₂ + 6 D₁ ^ 3`. -/
theorem abs_integral_log_sum_exp_comp_linear_sub_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable (fun x => |x| ^ 3) μ)
    (hν : Integrable (fun x => |x| ^ 3) ν) (h1 : ∫ x, x ∂μ = ∫ x, x ∂ν)
    (h2 : ∫ x, x ^ 2 ∂μ = ∫ x, x ^ 2 ∂ν) {u u₁ u₂ u₃ : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (u₁ t) t)
    (hu₁ : ∀ t, HasDerivAt u₁ (u₂ t) t) (hu₂ : ∀ t, HasDerivAt u₂ (u₃ t) t) {D₁ D₂ D₃ : ℝ}
    (hD₁ : ∀ t, |u₁ t| ≤ D₁) (hD₂ : ∀ t, |u₂ t| ≤ D₂) (hD₃ : ∀ t, |u₃ t| ≤ D₃) (h : S → ℝ)
    {w : S → I → ℝ} {δ : ℝ} (hw : ∀ s i, |w s i| ≤ δ) :
    |(∫ x, Real.log (∑ s, Real.exp (h s + ∑ p, u (∑ i, w s i * x p i)))
        ∂(Measure.pi fun _ : P => Measure.pi fun _ : I => μ)) -
      ∫ x, Real.log (∑ s, Real.exp (h s + ∑ p, u (∑ i, w s i * x p i)))
        ∂(Measure.pi fun _ : P => Measure.pi fun _ : I => ν)| ≤
      Fintype.card P * Fintype.card I * ((D₃ + 6 * (D₁ * D₂) + 6 * D₁ ^ 3) / 6 * δ ^ 3 *
        ((∫ x, |x| ^ 3 ∂μ) + ∫ x, |x| ^ 3 ∂ν)) := by
  let _ : MeasurableSpace S := ⊤
  have hcurry (κ : Measure ℝ) [IsProbabilityMeasure κ] :
      ∫ x, Real.log (∑ s, Real.exp (h s + ∑ p, u (∑ i, w s i * x p i)))
        ∂(Measure.pi fun _ : P => Measure.pi fun _ : I => κ) =
      ∫ x, Real.log (∑ s, Real.exp (h s + ∑ p, u (∑ i, w s i * x (p, i))))
        ∂(Measure.pi fun _ : P × I => κ) :=
    (measurePreserving_curry_symm (ι := P) (κ := I) fun _ _ => κ).integral_comp'
      (g := fun x => Real.log (∑ s, Real.exp (h s + ∑ p, u (∑ i, w s i * x (p, i)))))
  have hL := abs_integral_log_integral_exp_comp_linear_sub_le (η := (Measure.count : Measure S))
    (μ := fun _ : P × I => μ) (ν := fun _ => ν) (fun _ => hμ) (fun _ => hν) (fun _ => h1)
    (fun _ => h2) hu hu₁ hu₂ hD₁ hD₂ hD₃ (h := h) measurable_from_top (B := ∑ s, |h s|)
    (fun s => single_le_sum (f := fun s => |h s|) (fun _ _ => abs_nonneg _) (mem_univ s))
    (w := w) measurable_from_top hw
  simp only [integral_count] at hL
  rw [hcurry μ, hcurry ν]
  refine hL.trans_eq ?_
  simp only [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]

end ProbabilityTheory

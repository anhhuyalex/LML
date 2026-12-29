/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedAverageContinuity
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedProd
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionVariancePathConfined
import TauCeti.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedMeasurable
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.QuadraticTilt
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionConfined
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfined

/-!
# Continuity of disorder averages for confined energies

Let `e t ω x` be an energy with a parameter `t`, a disorder `ω` and a state `x` in a
finite-dimensional space. Suppose that it is at most `C S ω ‖x‖ - κ ‖x‖²` and at least `-C S ω` on
the unit ball, where `S ≥ 1` is a random variable with finite moments. The bounds are uniform in
`t`, and no bound from below is needed far from the origin. If the energy is continuous in `t` for
every disorder and state, then the mean free energy is continuous in `t`, and so are the disorder
averages of Gibbs averages of observables with polynomial growth. The parameter space is any first
countable space, for instance the variances of several Gaussian fields together with the
confinement.

## Main results

* `ProbabilityTheory.integrable_integral_tilted_of_confining`: the Gibbs average is integrable in
  the disorder.
* `ProbabilityTheory.integrable_integral_prod_tilted_of_confining`: the same with two replicas.
* `ProbabilityTheory.continuousOn_integral_integral_tilted_of_confining`: continuity of averages,
  and `ProbabilityTheory.continuousOn_integral_integral_prod_tilted_of_confining` with two replicas.
* `ProbabilityTheory.continuousOn_integral_log_integral_exp_of_confining`: continuity of the mean of
  the logarithm of the partition function.
-/

@[expose] public section

open MeasureTheory Filter Topology Function

namespace ProbabilityTheory

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {P : Measure Ω} {κ C L : ℝ} {m : ℕ} {S : Ω → ℝ}

/-- An observable of polynomial growth is integrable for a confined Gibbs measure. -/
theorem integrable_tilted_of_confining {V : Type*} [NormedAddCommGroup V] (hκ : 0 < κ) {B : ℝ}
    {e : E → ℝ} (he : Measurable e) (hconf : ∀ x, e x ≤ B * ‖x‖ - κ * ‖x‖ ^ 2) {Y : E → V}
    (hY : AEStronglyMeasurable Y μ) (hYL : ∀ x, ‖Y x‖ ≤ L * (1 + ‖x‖) ^ m) :
    Integrable Y (μ.tilted e) := by
  have h := memLp_of_poly_bound_of_confining (μ := μ) hκ he.aestronglyMeasurable (A := 0)
    (by simpa only [zero_add] using hconf) hY hYL 1
  exact h.integrable (by simp)

/-- **A Gibbs average of an observable of polynomial growth is integrable in the disorder**, for an
energy which is confined up to a random linear term. -/
theorem integrable_integral_tilted_of_confining {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (hκ : 0 < κ) (hC : 0 ≤ C) (hS1 : ∀ ω, 1 ≤ S ω)
    (hSm : Integrable (fun ω => S ω ^ m) P) {e : Ω → E → ℝ} (he : Measurable (uncurry e))
    (hconf : ∀ ω x, e ω x ≤ C * S ω * ‖x‖ - κ * ‖x‖ ^ 2)
    (hlow : ∀ ω x, ‖x‖ ≤ 1 → -(C * S ω) ≤ e ω x) {Y : Ω → E → V}
    (hY : StronglyMeasurable (uncurry Y)) (hYL : ∀ ω x, ‖Y ω x‖ ≤ L * (1 + ‖x‖) ^ m) :
    Integrable (fun ω => ∫ x, Y ω x ∂μ.tilted (e ω)) P := by
  obtain ⟨K, -, hK⟩ := exists_integral_one_add_norm_pow_tilted_le_mul_pow μ hκ hC m
  refine ((hSm.const_mul K).const_mul |L|).mono'
    (stronglyMeasurable_integral_tilted_dep he hY).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  refine (norm_integral_le_of_norm_le ((integrable_tilted_of_confining (L := 1) (m := m) hκ
    he.of_uncurry_left (hconf ω) (by fun_prop) fun x => ?_).const_mul |L|)
    (ae_of_all _ fun x => (hYL ω x).trans
      (mul_le_mul_of_nonneg_right (le_abs_self L) (by positivity)))).trans ?_
  · rw [Real.norm_of_nonneg (by positivity), one_mul]
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hK _ he.of_uncurry_left _ (hS1 ω) (hconf ω) (hlow ω))
      (abs_nonneg L)

variable {T : Type*} [TopologicalSpace T] [FirstCountableTopology T] {s : Set T}

/-- **Continuity of a disorder average of Gibbs averages.** The energies `e t` are confined
uniformly in `t ∈ s`, up to a linear term with a random coefficient. The observables `Y t` grow at
most polynomially, uniformly in `t` and in the disorder. If both are continuous in `t ∈ s` for every
disorder and every state, then `𝔼⟨Y t⟩` is continuous on `s`. -/
theorem continuousOn_integral_integral_tilted_of_confining {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (hκ : 0 < κ) (hC : 0 ≤ C) (hS1 : ∀ ω, 1 ≤ S ω)
    (hSm : Integrable (fun ω => S ω ^ m) P) {e : T → Ω → E → ℝ}
    (he : ∀ t ∈ s, Measurable (uncurry (e t)))
    (hconf : ∀ t ∈ s, ∀ ω x, e t ω x ≤ C * S ω * ‖x‖ - κ * ‖x‖ ^ 2)
    (hlow : ∀ t ∈ s, ∀ ω x, ‖x‖ ≤ 1 → -(C * S ω) ≤ e t ω x)
    (hec : ∀ ω x, ContinuousOn (fun t => e t ω x) s) {Y : T → Ω → E → V}
    (hY : ∀ t ∈ s, StronglyMeasurable (uncurry (Y t)))
    (hYL : ∀ t ∈ s, ∀ ω x, ‖Y t ω x‖ ≤ L * (1 + ‖x‖) ^ m)
    (hYc : ∀ ω x, ContinuousOn (fun t => Y t ω x) s) :
    ContinuousOn (fun t => ∫ ω, ∫ x, Y t ω x ∂μ.tilted (e t ω) ∂P) s := by
  obtain ⟨K, -, hK⟩ := exists_integral_one_add_norm_pow_tilted_le_mul_pow μ hκ hC m
  refine continuousOn_of_dominated (bound := fun ω => |L| * (K * S ω ^ m)) (fun t ht =>
    (stronglyMeasurable_integral_tilted_dep (he t ht) (hY t ht)).aestronglyMeasurable)
    (fun t ht => ae_of_all _ fun ω => ?_) ((hSm.const_mul K).const_mul |L|)
    (ae_of_all _ fun ω t ht => ?_)
  · refine (norm_integral_le_of_norm_le ((integrable_tilted_of_confining (L := 1) (m := m) hκ
      (he t ht).of_uncurry_left (hconf t ht ω) (by fun_prop) fun x => ?_).const_mul |L|)
      (ae_of_all _ fun x => (hYL t ht ω x).trans
        (mul_le_mul_of_nonneg_right (le_abs_self L) (by positivity)))).trans ?_
    · rw [Real.norm_of_nonneg (by positivity), one_mul]
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hK _ (he t ht).of_uncurry_left _ (hS1 ω) (hconf t ht ω)
        (hlow t ht ω)) (abs_nonneg L)
  · have hw (n : ℕ) := integrable_one_add_norm_pow_mul_exp (μ := μ) hκ (C * S ω) n
    refine tendsto_integral_tilted_of_dominated
      (eventually_mem_nhdsWithin.mono fun q hq =>
        ((he q hq).of_uncurry_left (x := ω)).exp.aestronglyMeasurable)
      (eventually_mem_nhdsWithin.mono fun q hq =>
        ((hY q hq).comp_measurable measurable_prodMk_left).aestronglyMeasurable)
      (hw 0) ((hw m).const_mul L) (eventually_mem_nhdsWithin.mono fun q hq =>
        ae_of_all _ fun x => ?_) (eventually_mem_nhdsWithin.mono fun q hq =>
        ae_of_all _ fun x => ?_) (ae_of_all _ fun x => hec ω x t ht)
      (ae_of_all _ fun x => hYc ω x t ht)
    · rw [pow_zero, one_mul]
      exact Real.exp_le_exp.2 (hconf q hq ω x)
    · rw [mul_comm, ← mul_assoc]
      exact mul_le_mul (hYL q hq ω x) (Real.exp_le_exp.2 (hconf q hq ω x)) (Real.exp_pos _).le
        ((norm_nonneg _).trans (hYL q hq ω x))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The sum of a confined energy over two states is a confined energy on the product space. -/
theorem confining_prod (hκ : 0 ≤ κ) {B : ℝ} (hB : 0 ≤ B) {e : E → ℝ}
    (hconf : ∀ x, e x ≤ B * ‖x‖ - κ * ‖x‖ ^ 2) (hlow : ∀ x, ‖x‖ ≤ 1 → -B ≤ e x) (z : E × E) :
    e z.1 + e z.2 ≤ 2 * B * ‖z‖ - κ * ‖z‖ ^ 2 ∧ (‖z‖ ≤ 1 → -(2 * B) ≤ e z.1 + e z.2) := by
  have h1 := norm_fst_le z
  have h2 := norm_snd_le z
  refine ⟨?_, fun hz => by linarith only [hlow _ (h1.trans hz), hlow _ (h2.trans hz)]⟩
  have h3 : ‖z‖ ^ 2 ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
    rcases max_choice ‖z.1‖ ‖z.2‖ with h | h <;> rw [Prod.norm_def, h]
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  linarith only [hconf z.1, hconf z.2, mul_le_mul_of_nonneg_left h1 hB,
    mul_le_mul_of_nonneg_left h2 hB, mul_le_mul_of_nonneg_left h3 hκ]

/-- **Integrability for two replicas.** This is `integrable_integral_tilted_of_confining` for two
independent states with the same disorder. The observable is integrable for every disorder, and its
Gibbs average is integrable in the disorder. -/
theorem integrable_integral_prod_tilted_of_confining {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (hκ : 0 < κ) (hC : 0 ≤ C) (hS1 : ∀ ω, 1 ≤ S ω)
    (hSm : Integrable (fun ω => S ω ^ m) P) {e : Ω → E → ℝ} (he : Measurable (uncurry e))
    (hconf : ∀ ω x, e ω x ≤ C * S ω * ‖x‖ - κ * ‖x‖ ^ 2)
    (hlow : ∀ ω x, ‖x‖ ≤ 1 → -(C * S ω) ≤ e ω x) {Y : Ω → E × E → V}
    (hY : StronglyMeasurable (uncurry Y)) (hYL : ∀ ω z, ‖Y ω z‖ ≤ L * (1 + ‖z‖) ^ m) :
    (∀ ω, Integrable (Y ω) ((μ.tilted (e ω)).prod (μ.tilted (e ω)))) ∧
      Integrable (fun ω => ∫ z, Y ω z ∂(μ.tilted (e ω)).prod (μ.tilted (e ω))) P := by
  have h (ω) := confining_prod hκ.le (mul_nonneg hC (zero_le_one.trans (hS1 ω))) (hconf ω) (hlow ω)
  have h1 : Measurable (uncurry fun (ω : Ω) (z : E × E) => e ω z.1 + e ω z.2) :=
    (he.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).add
      (he.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have h2 (ω : Ω) := integrable_tilted_of_confining (μ := μ.prod μ) (B := 2 * (C * S ω)) hκ
    (h1.of_uncurry_left (x := ω)) (fun z => (h ω z).1)
    (hY.comp_measurable measurable_prodMk_left).aestronglyMeasurable (hYL ω)
  have h3 := integrable_integral_tilted_of_confining (μ := μ.prod μ) (C := 2 * C) hκ
    (mul_nonneg zero_le_two hC) hS1 hSm h1
    (fun ω z => ((h ω z).1).trans_eq (by rw [mul_assoc 2 C]))
    (fun ω z hz => (by rw [mul_assoc 2 C]; exact (h ω z).2 hz)) hY hYL
  simp only [Measure.prod_tilted]
  exact ⟨h2, h3⟩

/-- **Continuity of a disorder average of Gibbs averages with two replicas.** This is
`continuousOn_integral_integral_tilted_of_confining` for two independent states with the same
disorder. -/
theorem continuousOn_integral_integral_prod_tilted_of_confining {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (hκ : 0 < κ) (hC : 0 ≤ C) (hS1 : ∀ ω, 1 ≤ S ω)
    (hSm : Integrable (fun ω => S ω ^ m) P) {e : T → Ω → E → ℝ}
    (he : ∀ t ∈ s, Measurable (uncurry (e t)))
    (hconf : ∀ t ∈ s, ∀ ω x, e t ω x ≤ C * S ω * ‖x‖ - κ * ‖x‖ ^ 2)
    (hlow : ∀ t ∈ s, ∀ ω x, ‖x‖ ≤ 1 → -(C * S ω) ≤ e t ω x)
    (hec : ∀ ω x, ContinuousOn (fun t => e t ω x) s) {Y : T → Ω → E × E → V}
    (hY : ∀ t ∈ s, StronglyMeasurable (uncurry (Y t)))
    (hYL : ∀ t ∈ s, ∀ ω z, ‖Y t ω z‖ ≤ L * (1 + ‖z‖) ^ m)
    (hYc : ∀ ω z, ContinuousOn (fun t => Y t ω z) s) :
    ContinuousOn (fun t => ∫ ω, ∫ z, Y t ω z ∂(μ.tilted (e t ω)).prod (μ.tilted (e t ω)) ∂P) s := by
  have h (t) (ht : t ∈ s) (ω) := confining_prod hκ.le (mul_nonneg hC (zero_le_one.trans (hS1 ω)))
    (hconf t ht ω) (hlow t ht ω)
  have h1 (t) (ht : t ∈ s) : Measurable (uncurry fun (ω : Ω) (z : E × E) =>
      e t ω z.1 + e t ω z.2) :=
    ((he t ht).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).add
      ((he t ht).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have h2 := continuousOn_integral_integral_tilted_of_confining (μ := μ.prod μ) (κ := κ)
    (C := 2 * C) (S := S) (P := P) (s := s) hκ (mul_nonneg zero_le_two hC) hS1 hSm h1
    (fun t ht ω z => ((h t ht ω z).1).trans_eq (by rw [mul_assoc 2 C]))
    (fun t ht ω z hz => (by rw [mul_assoc 2 C]; exact (h t ht ω z).2 hz))
    (fun ω z => (hec ω z.1).add (hec ω z.2)) hY hYL hYc
  simpa only [Measure.prod_tilted] using h2

/-- **Continuity of the mean free energy** in the parameter, for energies which are confined
uniformly in `t ∈ s` up to a linear term with a random coefficient. -/
theorem continuousOn_integral_log_integral_exp_of_confining [IsFiniteMeasure P] (hκ : 0 < κ)
    (hC : 0 ≤ C) (hS1 : ∀ ω, 1 ≤ S ω) (hSm : MemLp S 2 P) {e : T → Ω → E → ℝ}
    (he : ∀ t ∈ s, Measurable (uncurry (e t)))
    (hconf : ∀ t ∈ s, ∀ ω x, e t ω x ≤ C * S ω * ‖x‖ - κ * ‖x‖ ^ 2)
    (hlow : ∀ t ∈ s, ∀ ω x, ‖x‖ ≤ 1 → -(C * S ω) ≤ e t ω x)
    (hec : ∀ ω x, ContinuousOn (fun t => e t ω x) s) :
    ContinuousOn (fun t => ∫ ω, Real.log (∫ x, Real.exp (e t ω x) ∂μ) ∂P) s := by
  have hw (ω : Ω) := integrable_one_add_norm_pow_mul_exp (μ := μ) hκ (C * S ω) 0
  simp only [pow_zero, one_mul] at hw
  have hS0 (ω) : 0 ≤ C * S ω := mul_nonneg hC (zero_le_one.trans (hS1 ω))
  -- the comparison energies
  obtain ⟨S', hS'm, hS'⟩ := hSm.aestronglyMeasurable
  have hU : Integrable (fun ω => Real.log (∫ x, Real.exp (C * S ω * ‖x‖ - κ * ‖x‖ ^ 2) ∂μ)) P := by
    have hS'2 := (memLp_congr_ae hS').1 hSm
    refine (integrable_log_integral_exp_of_confining μ hκ (B := fun ω => C * |S' ω|)
      (c := fun _ => κ) (by simpa only [mul_pow, sq_abs] using
        hS'2.integrable_sq.const_mul (C ^ 2)) (integrable_const κ)
      (e := fun ω x => C * |S' ω| * ‖x‖ - κ * ‖x‖ ^ 2) ?_ (fun _ _ => le_rfl)
      fun ω x hx => ?_).congr (hS'.mono fun ω h => ?_)
    · have := hS'm.measurable
      fun_prop
    · have h1 : κ * ‖x‖ ^ 2 ≤ κ := mul_le_of_le_one_right hκ.le (pow_le_one₀ (norm_nonneg _) hx)
      have h2 : 0 ≤ C * |S' ω| * ‖x‖ := by positivity
      linarith
    · dsimp only
      rw [← h, abs_of_nonneg (zero_le_one.trans (hS1 ω))]
  have hV : 0 < μ.real (Metric.closedBall (0 : E) 1) := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos μ (0 : E) one_pos).ne' measure_closedBall_lt_top.ne
  set V := μ.real (Metric.closedBall (0 : E) 1)
  refine continuousOn_of_dominated (fun t ht =>
      (he t ht).exp.stronglyMeasurable.integral_prod_right'.measurable.log.aestronglyMeasurable)
    (fun t ht => ae_of_all _ fun ω => ?_)
    (hU.abs.add ((integrable_const |Real.log V|).add ((hSm.integrable one_le_two).const_mul C)))
    (ae_of_all _ fun ω t ht => ?_)
  · have hZ : Integrable (fun x => Real.exp (e t ω x)) μ := (hw ω).mono'
      (he t ht).of_uncurry_left.exp.aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.2 (hconf t ht ω x))
    have h1 := Real.log_le_log (integral_exp_pos hZ)
      (integral_mono hZ (hw ω) fun x => Real.exp_le_exp.2 (hconf t ht ω x))
    have h2 := (setIntegral_ge_of_const_le_real (μ := μ) measurableSet_closedBall
      (s := Metric.closedBall (0 : E) 1) measure_closedBall_lt_top.ne (c := Real.exp (-(C * S ω)))
      (fun x hx => Real.exp_le_exp.2 (hlow t ht ω x (by simpa using hx))) hZ.integrableOn).trans
      (setIntegral_le_integral hZ (ae_of_all _ fun x => (Real.exp_pos _).le))
    have h3 := Real.log_le_log (mul_pos (Real.exp_pos _) hV) h2
    rw [Real.log_mul (Real.exp_ne_zero _) hV.ne', Real.log_exp] at h3
    simp only [Pi.add_apply, Real.norm_eq_abs]
    have h5 := neg_abs_le (Real.log V)
    have h6 := abs_nonneg (Real.log V)
    set U := Real.log (∫ x, Real.exp (C * S ω * ‖x‖ - κ * ‖x‖ ^ 2) ∂μ)
    have h7 := abs_nonneg U
    have h8 := le_abs_self U
    exact abs_le.2 ⟨by linarith only [h3, h5, h7], by linarith only [h1, hS0 ω, h6, h8]⟩
  · exact tendsto_log_integral_exp_of_dominated (eventually_mem_nhdsWithin.mono fun q hq =>
      ((he q hq).of_uncurry_left (x := ω)).exp.aestronglyMeasurable) (hw ω)
      (eventually_mem_nhdsWithin.mono fun q hq => ae_of_all _ fun x =>
        Real.exp_le_exp.2 (hconf q hq ω x)) (ae_of_all _ fun x => hec ω x t ht)

end ProbabilityTheory

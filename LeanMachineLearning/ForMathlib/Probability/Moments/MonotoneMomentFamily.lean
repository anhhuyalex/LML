/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.TendstoOfConcentration
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Upper bounds for the moments in a monotone family of laws

Let `P i t` be probability laws on a bounded interval of the real line, where the index `i` tends to
a limit and `t ≥ γ` is a parameter. Suppose that all moments are nondecreasing in `t`, and that the
standard deviation tends to zero on average over `t`. Then an asymptotic upper bound `q` for the
means near `γ` gives the bounds `q ^ k` for all moments at `γ`. So the laws at `γ` asymptotically
have no mass outside of `[-q, q]`, although the standard deviation at `γ` itself is not controlled.

In the applications `P i t` is the law of the overlap in an inference problem with an additional
side channel of strength `t`, and the parameter value of interest is `γ = 0`.

## Main results

* `MeasureTheory.abs_integral_pow_sub_pow_le`: a moment is close to the power of a number if the
  law is concentrated at this number.
* `MeasureTheory.eventually_integral_pow_lt_of_monotoneOn`: the bounds for all moments.
* `MeasureTheory.tendsto_measureReal_le_abs_of_eventually_integral_pow_lt`: the bounds for the
  moments give a bound in probability.
* `MeasureTheory.tendsto_measureReal_le_abs_abs_sub_of_forall_eventually_lt_integral`: if also the
  means of a suitable function are large enough, then the absolute value converges to `q`.
* `MeasureTheory.tendsto_measureReal_le_abs_sub_of_forall_eventually_lt_integral`: a condition under
  which the variable itself converges to `q`.
* `MeasureTheory.tendsto_integral_sq_sub_of_tendsto_integral`: if also the means converge to `q`,
  then the laws concentrate at `q`.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Section 5.3.1, where the bounds for the moments are obtained from a tensor observation.
-/

public section

open Filter Set TauCeti
open scoped Topology

namespace MeasureTheory

/-- If a law on `[-D, D]` has the mean square distance `v` from `m ∈ [-D, D]`, then its `k`-th
moment differs from `m ^ k` by at most `k * D ^ (k - 1) * √v`. -/
theorem abs_integral_pow_sub_pow_le {P : Measure ℝ} [IsProbabilityMeasure P] {D m : ℝ}
    (hD : ∀ᵐ x ∂P, |x| ≤ D) (hm : |m| ≤ D) (k : ℕ) :
    |∫ x, x ^ k ∂P - m ^ k| ≤ k * D ^ (k - 1) * √(∫ x, (x - m) ^ 2 ∂P) := by
  have hD0 : 0 ≤ D := (abs_nonneg m).trans hm
  have hb : ∀ᵐ x ∂P, |x - m| ≤ D + D := hD.mono fun x hx => (abs_sub _ _).trans (add_le_add hx hm)
  have hi : Integrable (fun x => |x - m|) P :=
    .of_bound (by fun_prop) (D + D) (hb.mono fun x hx => by rwa [Real.norm_eq_abs, abs_abs])
  have hi2 : Integrable (fun x => |x - m| ^ 2) P :=
    integrable_pow_of_ae_norm_le hi.aestronglyMeasurable (hb.mono fun x hx => by
      rwa [Real.norm_eq_abs, abs_abs]) 2
  have h1 : ∫ x, |x - m| ∂P ≤ √(∫ x, (x - m) ^ 2 ∂P) := by
    refine Real.le_sqrt_of_sq_le ((sq_integral_le_integral_sq hi2).trans_eq ?_)
    simp only [sq_abs]
  have hk := integrable_pow_of_ae_abs_le hD k
  calc |∫ x, x ^ k ∂P - m ^ k| = |∫ x, (x ^ k - m ^ k) ∂P| := by
        rw [integral_sub hk (integrable_const _), integral_const, probReal_univ, one_smul]
    _ ≤ ∫ x, |x ^ k - m ^ k| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ x, k * D ^ (k - 1) * |x - m| ∂P := by
        refine integral_mono_ae (hk.sub (integrable_const _)).abs (hi.const_mul _)
          (hD.mono fun x hx => (abs_pow_sub_pow_le x m k).trans ?_)
        rw [mul_assoc, mul_comm]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          ((abs_nonneg x).trans (le_max_left _ _)) (max_le hx hm) _) k.cast_nonneg) (abs_nonneg _)
    _ ≤ k * D ^ (k - 1) * √(∫ x, (x - m) ^ 2 ∂P) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- A function which is at least `η > 0` on `[s, T]` has an integral of at least `η * (T - s)`. So
a function with a smaller integral has a value below `η`. -/
private theorem exists_mem_Icc_lt_of_lintegral_lt {V : ℝ → ℝ} {s T η : ℝ} (hη : 0 ≤ η)
    (h : ∫⁻ t in Icc s T, ENNReal.ofReal (V t) < ENNReal.ofReal (η * (T - s))) :
    ∃ t ∈ Icc s T, V t < η := by
  by_contra! hV
  refine h.not_ge ?_
  calc ENNReal.ofReal (η * (T - s)) = ∫⁻ _ in Icc s T, ENNReal.ofReal η := by
        rw [setLIntegral_const, Real.volume_Icc, ENNReal.ofReal_mul hη]
    _ ≤ _ := setLIntegral_mono' measurableSet_Icc fun t ht => ENNReal.ofReal_le_ofReal (hV t ht)

variable {T : Type*} {l : Filter T} {D γ q : ℝ}

/-- **Bounds for the moments at the end of a monotone family.** The laws `P i t` are on `[-D, D]`,
their means are nonnegative, and all moments are nondecreasing in `t ≥ γ`. The average of the
standard deviation over `t ∈ [s, S]` tends to zero for all `γ < s`. If the means for `t > γ` near
`γ` are eventually below every number `b > q`, then the `k`-th moments for `t = γ` are eventually
below every number `c > q ^ k`. -/
theorem eventually_integral_pow_lt_of_monotoneOn {P : T → ℝ → Measure ℝ}
    [∀ i t, IsProbabilityMeasure (P i t)] (hD : ∀ i t, ∀ᵐ x ∂P i t, |x| ≤ D)
    (hmono : ∀ i (k : ℕ), MonotoneOn (fun t => ∫ x, x ^ k ∂P i t) (Ici γ))
    (h0 : ∀ i t, 0 ≤ ∫ x, x ∂P i t)
    (hmean : ∀ b > q, ∀ᶠ t in 𝓝[>] γ, ∀ᶠ i in l, ∫ x, x ∂P i t < b)
    (hvar : ∀ s > γ, ∀ S, Tendsto (fun i => ∫⁻ t in Icc s S,
      ENNReal.ofReal √(∫ x, (x - ∫ y, y ∂P i t) ^ 2 ∂P i t)) l (𝓝 0))
    (k : ℕ) {c : ℝ} (hc : q ^ k < c) : ∀ᶠ i in l, ∫ x, x ^ k ∂P i γ < c := by
  obtain ⟨b, hbc, hb⟩ := (((continuous_pow k).continuousWithinAt.eventually_lt_const hc).and
    (self_mem_nhdsWithin : Ioi q ∈ 𝓝[>] q)).exists
  obtain ⟨S, hS, hγS⟩ := ((hmean b hb).and (self_mem_nhdsWithin : Ioi γ ∈ 𝓝[>] γ)).exists
  have hsS : (γ + S) / 2 < S := by linarith [mem_Ioi.1 hγS]
  have hγs : γ < (γ + S) / 2 := by linarith [mem_Ioi.1 hγS]
  generalize (γ + S) / 2 = s at hsS hγs
  obtain ⟨η, hη, hηc⟩ : ∃ η > 0, k * |D| ^ (k - 1) * η < c - b ^ k := by
    refine ⟨(c - b ^ k) / (k * |D| ^ (k - 1) + 1), by have := sub_pos.2 hbc; positivity, ?_⟩
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm]
    exact mul_lt_mul_of_pos_left (lt_add_one _) (sub_pos.2 hbc)
  filter_upwards [hS, (hvar s hγs S).eventually_lt_const
    (ENNReal.ofReal_pos.2 (mul_pos hη (sub_pos.2 hsS)))] with i hi hv
  obtain ⟨t, ht, hvt⟩ := exists_mem_Icc_lt_of_lintegral_lt hη.le hv
  have hγt : γ ≤ t := hγs.le.trans ht.1
  have hm : |∫ x, x ∂P i t| ≤ D := norm_integral_le_of_ae_norm_le (f := fun x => x) (hD i t)
  have h1 := (abs_le.1 (abs_integral_pow_sub_pow_le (hD i t) hm k)).2
  rw [← abs_of_nonneg ((abs_nonneg _).trans hm)] at h1
  have h2 : ∫ x, x ∂P i t ≤ b := by
    have h := hmono i 1 hγt (hγt.trans ht.2) ht.2
    simp only [pow_one] at h
    exact h.trans hi.le
  calc ∫ x, x ^ k ∂P i γ ≤ ∫ x, x ^ k ∂P i t := hmono i k self_mem_Ici hγt hγt
    _ ≤ (∫ x, x ∂P i t) ^ k +
        k * |D| ^ (k - 1) * √(∫ x, (x - ∫ y, y ∂P i t) ^ 2 ∂P i t) := by linarith
    _ ≤ b ^ k + k * |D| ^ (k - 1) * η :=
        add_le_add (pow_le_pow_left₀ (h0 i t) h2 k)
          (mul_le_mul_of_nonneg_left hvt.le (by positivity))
    _ < c := by linarith

/-- **Bounds for all moments give a bound in probability.** The laws `P i` are on `[-D, D]`. If the
`k`-th moments are eventually below every number `c > q ^ k`, for every `k`, then the probability of
`|x| ≥ b` tends to zero for every `b > q`. -/
theorem tendsto_measureReal_le_abs_of_eventually_integral_pow_lt {P : T → Measure ℝ}
    [∀ i, IsProbabilityMeasure (P i)] (hD : ∀ i, ∀ᵐ x ∂P i, |x| ≤ D) (hq : 0 ≤ q)
    (h : ∀ k : ℕ, ∀ c > q ^ k, ∀ᶠ i in l, ∫ x, x ^ k ∂P i < c) {b : ℝ} (hb : q < b) :
    Tendsto (fun i => (P i).real {x | b ≤ |x|}) l (𝓝 0) := by
  have hb0 : 0 < b := hq.trans_lt hb
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun i => ha.trans_le measureReal_nonneg,
    fun η hη => ?_⟩
  have hlim : Tendsto (fun k : ℕ => (q / b) ^ (2 * k)) atTop (𝓝 0) := by
    simp only [pow_mul]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (pow_lt_one₀ (by positivity) ((div_lt_one hb0).2 hb) two_ne_zero)
  obtain ⟨k, hk⟩ := (hlim.eventually_lt_const hη).exists
  rw [div_pow, div_lt_iff₀ (by positivity)] at hk
  filter_upwards [h (2 * k) _ hk] with i hi
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := P i)
    (.of_forall fun x => (even_two_mul k).pow_nonneg x) (integrable_pow_of_ae_abs_le (hD i) (2 * k))
    (b ^ (2 * k))
  have h2 : {x : ℝ | b ≤ |x|} ⊆ {x | b ^ (2 * k) ≤ x ^ (2 * k)} := fun x hx => by
    rw [mem_ofPred_eq, ← (even_two_mul k).pow_abs x]
    exact pow_le_pow_left₀ hb0.le hx _
  refine lt_of_mul_lt_mul_left ?_ (by positivity : 0 ≤ b ^ (2 * k))
  calc b ^ (2 * k) * (P i).real {x | b ≤ |x|}
      ≤ b ^ (2 * k) * (P i).real {x | b ^ (2 * k) ≤ x ^ (2 * k)} :=
        mul_le_mul_of_nonneg_left (measureReal_mono h2) (by positivity)
    _ < b ^ (2 * k) * η := (h1.trans_lt hi).trans_eq (mul_comm _ _)

/-- **Concentration from the mean and an upper bound for the second moment.** The laws `P i` are on
`[-D, D]`. If their means converge to `q`, and if the second moments are eventually below every
number `c > q ^ 2`, then the mean square distance from `q` tends to zero. -/
theorem tendsto_integral_sq_sub_of_tendsto_integral {P : T → Measure ℝ}
    [∀ i, IsProbabilityMeasure (P i)] (hD : ∀ i, ∀ᵐ x ∂P i, |x| ≤ D)
    (h1 : Tendsto (fun i => ∫ x, x ∂P i) l (𝓝 q))
    (h2 : ∀ c > q ^ 2, ∀ᶠ i in l, ∫ x, x ^ 2 ∂P i < c) :
    Tendsto (fun i => ∫ x, (x - q) ^ 2 ∂P i) l (𝓝 0) := by
  have e (i : T) : ∫ x, (x - q) ^ 2 ∂P i = ∫ x, x ^ 2 ∂P i - 2 * q * ∫ x, x ∂P i + q ^ 2 := by
    have hi := integrable_pow_of_ae_abs_le (hD i) 2
    have hi1 : Integrable (fun x : ℝ => 2 * q * x) (P i) := by
      simpa only [pow_one] using (integrable_pow_of_ae_abs_le (hD i) 1).const_mul (2 * q)
    have hs : Integrable (fun x : ℝ => x ^ 2 - 2 * q * x) (P i) := hi.sub hi1
    have e' (x : ℝ) : (x - q) ^ 2 = x ^ 2 - 2 * q * x + q ^ 2 := by ring
    simp only [e']
    rw [integral_add hs (integrable_const _), integral_sub hi hi1, integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun i =>
    ha.trans_le (integral_nonneg fun x => sq_nonneg _), fun η hη => ?_⟩
  have h3 : Tendsto (fun i => 2 * q * ∫ x, x ∂P i) l (𝓝 (2 * q * q)) := h1.const_mul _
  filter_upwards [h2 (q ^ 2 + η / 2) (by linarith),
    h3.eventually_const_lt (by linarith : 2 * q * q - η / 2 < 2 * q * q)] with i hi hi'
  rw [e]
  linarith [sq q]

/-- **A lower bound for the mean of a monotone function gives a lower bound in probability.** Let
`G` be continuous and bounded, nondecreasing on `x ≥ 0`, with `G x ≤ G |x|`. Suppose that the laws
`P i` asymptotically have no mass outside of `[-q, q]`, and that the means of `G` are asymptotically
at least `G q`. Then they have no mass on `[-a, a]` if `G a < G q`. -/
theorem tendsto_measureReal_abs_le_of_forall_eventually_lt_integral {T : Type*} {l : Filter T}
    {P : T → Measure ℝ} [∀ i, IsProbabilityMeasure (P i)]
    {G : ℝ → ℝ} (hG : Continuous G) {C : ℝ} (hC : ∀ x, |G x| ≤ C)
    (hmono : MonotoneOn G (Ici 0)) (habs : ∀ x, G x ≤ G |x|) {q : ℝ}
    (hup : ∀ b > q, Tendsto (fun i => (P i).real {x | b ≤ |x|}) l (𝓝 0))
    (hlow : ∀ c < G q, ∀ᶠ i in l, c < ∫ x, G x ∂P i) {a : ℝ} (ha : 0 ≤ a) (haq : G a < G q) :
    Tendsto (fun i => (P i).real {x | |x| ≤ a}) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hη : 0 < G q - G a := sub_pos.2 haq
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  obtain ⟨b, hGb, hqb⟩ : ∃ b, G b < G q + ε * (G q - G a) / 4 ∧ q < b :=
    (((hG.tendsto q).eventually_lt_const (by linarith [mul_pos hε hη])).filter_mono
      nhdsWithin_le_nhds |>.and self_mem_nhdsWithin).exists (f := 𝓝[>] q)
  have h1 : Tendsto (fun i => 2 * C * (P i).real {x | b ≤ |x|}) l (𝓝 0) := by
    simpa using (hup b hqb).const_mul (2 * C)
  filter_upwards [hlow _ (sub_lt_self (G q) (show 0 < ε * (G q - G a) / 4 by positivity)),
    h1.eventually_lt_const (show 0 < ε * (G q - G a) / 4 by positivity)] with i hi h2
  have hma : MeasurableSet {x : ℝ | |x| ≤ a} := measurableSet_le (by fun_prop) measurable_const
  have hmb : MeasurableSet {x : ℝ | b ≤ |x|} := measurableSet_le measurable_const (by fun_prop)
  have i1 : Integrable ({x : ℝ | |x| ≤ a}.indicator fun _ => G q - G a) (P i) :=
    (integrable_const _).indicator hma
  have i2 : Integrable ({x : ℝ | b ≤ |x|}.indicator fun _ => 2 * C) (P i) :=
    (integrable_const _).indicator hmb
  have h3 : ∫ x, G x ∂P i ≤ ∫ x, (G q + ε * (G q - G a) / 4 -
      {x : ℝ | |x| ≤ a}.indicator (fun _ => G q - G a) x +
        {x : ℝ | b ≤ |x|}.indicator (fun _ => 2 * C) x) ∂P i := by
    refine integral_mono (.of_bound hG.aestronglyMeasurable C (.of_forall hC))
      (((integrable_const _).sub i1).add i2) fun x => ?_
    have h4 := (abs_le.1 (hC x)).2
    have h5 := (abs_le.1 (hC q)).1
    have h6 : 0 < ε * (G q - G a) / 4 := by positivity
    by_cases hxa : |x| ≤ a
    · have h7 := (habs x).trans (hmono (abs_nonneg x) ha hxa)
      by_cases hxb : b ≤ |x| <;> simp [indicator, hxa, hxb] <;> linarith
    · by_cases hxb : b ≤ |x|
      · simp [indicator, hxa, hxb]
        linarith
      · have h7 := (habs x).trans (hmono (abs_nonneg x)
          ((abs_nonneg x).trans (not_le.1 hxb).le) (not_le.1 hxb).le)
        simp [indicator, hxa, hxb]
        linarith
  have i3 : Integrable (fun x => G q + ε * (G q - G a) / 4 -
      {x : ℝ | |x| ≤ a}.indicator (fun _ => G q - G a) x) (P i) := (integrable_const _).sub i1
  rw [integral_add i3 i2, integral_sub (integrable_const _) i1,
    integral_indicator_const _ hma, integral_indicator_const _ hmb] at h3
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h3
  rw [Real.dist_0_eq_abs, abs_of_nonneg measureReal_nonneg]
  refine lt_of_mul_lt_mul_right ?_ hη.le
  nlinarith

/-- **Concentration of the absolute value.** In the situation of
`tendsto_measureReal_abs_le_of_forall_eventually_lt_integral`, let `G a < G q` for all `a ∈ [0, q)`.
Then the absolute value converges to `q` in probability. -/
theorem tendsto_measureReal_le_abs_abs_sub_of_forall_eventually_lt_integral {T : Type*}
    {l : Filter T} {P : T → Measure ℝ} [∀ i, IsProbabilityMeasure (P i)] {G : ℝ → ℝ}
    (hG : Continuous G) {C : ℝ} (hC : ∀ x, |G x| ≤ C) (hmono : MonotoneOn G (Ici 0))
    (habs : ∀ x, G x ≤ G |x|) {q : ℝ} (hq : ∀ a ∈ Ico 0 q, G a < G q)
    (hup : ∀ b > q, Tendsto (fun i => (P i).real {x | b ≤ |x|}) l (𝓝 0))
    (hlow : ∀ c < G q, ∀ᶠ i in l, c < ∫ x, G x ∂P i) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => (P i).real {x | ε ≤ |(|x| - q)|}) l (𝓝 0) := by
  have h1 : Tendsto (fun i => (P i).real {x | |x| ≤ q - ε}) l (𝓝 0) := by
    rcases lt_or_ge (q - ε) 0 with h | h
    · have h0 : {x : ℝ | |x| ≤ q - ε} = ∅ :=
        eq_empty_of_forall_notMem fun x hx => (h.trans_le (abs_nonneg x)).not_ge hx
      simp only [h0, measureReal_empty, tendsto_const_nhds]
    · exact tendsto_measureReal_abs_le_of_forall_eventually_lt_integral hG hC hmono habs hup hlow h
        (hq _ ⟨h, sub_lt_self q hε⟩)
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun i => ?_)
    (by simpa using h1.add (hup _ (lt_add_of_pos_right q hε)))
  refine (measureReal_mono fun x hx => ?_).trans (measureReal_union_le _ _)
  rcases le_abs.1 (show ε ≤ |(|x| - q)| from hx) with h | h
  · exact .inr (show q + ε ≤ |x| by linarith)
  · exact .inl (show |x| ≤ q - ε by linarith)

/-- **From the absolute value to the variable.** Let `|x|` converge to `q ≥ 0` in probability under
the laws `P i`, and let `G` be continuous and bounded with `G x ≤ G |x|`. Suppose that the means of
`G` are asymptotically at least `G q`, and that `G (-q) < G q` if `q > 0`. Then `x` converges to `q`
in probability. -/
theorem tendsto_measureReal_le_abs_sub_of_forall_eventually_lt_integral {T : Type*} {l : Filter T}
    {P : T → Measure ℝ} [∀ i, IsProbabilityMeasure (P i)] {G : ℝ → ℝ} (hG : Continuous G) {C : ℝ}
    (hC : ∀ x, |G x| ≤ C) (habs : ∀ x, G x ≤ G |x|) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : 0 < q → G (-q) < G q)
    (h : ∀ ε > 0, Tendsto (fun i => (P i).real {x | ε ≤ |(|x| - q)|}) l (𝓝 0))
    (hlow : ∀ c < G q, ∀ᶠ i in l, c < ∫ x, G x ∂P i) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => (P i).real {x | ε ≤ |x - q|}) l (𝓝 0) := by
  rcases hq0.eq_or_lt with rfl | hq1
  · simpa using h ε hε
  have hη := sub_pos.2 (hq hq1)
  have hGa : Continuous fun x => G |x| := hG.comp continuous_abs
  have hi {g : ℝ → ℝ} (hg : Continuous g) (hgC : ∀ x, |g x| ≤ C) (i : T) : Integrable g (P i) :=
    .of_bound hg.aestronglyMeasurable C (.of_forall hgC)
  -- the mean of the nonnegative function `G |x| - G x` tends to zero
  have h1 : Tendsto (fun i => ∫ x, (G |x| - G x) ∂P i) l (𝓝 0) := by
    have h2 := tendsto_integral_comp_of_tendsto_measureReal_le_dist (X := fun _ x => |x|) P
      (hG.continuousAt (x := q)) (fun i => hGa.aestronglyMeasurable)
      (.of_forall fun i => .of_forall fun x => hC |x|) h
    refine tendsto_order.2 ⟨fun c hc => .of_forall fun i => hc.trans_le
      (integral_nonneg fun x => sub_nonneg.2 (habs x)), fun c hc => ?_⟩
    filter_upwards [h2.eventually_lt_const (lt_add_of_pos_right (G q) (half_pos hc)),
      hlow _ (sub_lt_self (G q) (half_pos hc))] with i h3 h4
    rw [integral_sub (hi hGa (fun x => hC |x|) i) (hi hG hC i)]
    linarith
  obtain ⟨δ, hδ, hδG⟩ := Metric.continuousAt_iff.1 ((hGa.sub hG).continuousAt (x := -q)) _
    (half_pos hη)
  have h5 : Tendsto (fun i => (P i).real {x | min δ ε ≤ |(|x| - q)|} +
      (∫ x, (G |x| - G x) ∂P i) / ((G q - G (-q)) / 2)) l (𝓝 0) := by
    simpa using (h _ (lt_min hδ hε)).add (h1.div_const _)
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun i => ?_) h5
  have h6 := mul_meas_ge_le_integral_of_nonneg (μ := P i)
    (.of_forall fun x => sub_nonneg.2 (habs x))
    ((hi hGa (fun x => hC |x|) i).sub (hi hG hC i)) ((G q - G (-q)) / 2)
  refine (measureReal_mono fun x hx => ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ((le_div_iff₀' (half_pos hη)).2 h6)))
  refine or_iff_not_imp_left.2 fun h7 => ?_
  have h8 : |(|x| - q)| < min δ ε := not_le.1 h7
  have hx0 : x < 0 := by
    by_contra! hx0
    rw [abs_of_nonneg hx0] at h8
    exact (h8.trans_le (min_le_right _ _)).not_ge hx
  have h9 := hδG (x := x) (by
    rw [Real.dist_eq, ← abs_neg]
    refine lt_of_eq_of_lt ?_ (h8.trans_le (min_le_left _ _))
    rw [abs_of_neg hx0]
    ring_nf)
  simp only [abs_neg, abs_of_nonneg hq0, Real.dist_eq, Pi.sub_apply] at h9
  have := (abs_lt.1 h9).1
  simp only [mem_ofPred_eq]
  linarith

end MeasureTheory

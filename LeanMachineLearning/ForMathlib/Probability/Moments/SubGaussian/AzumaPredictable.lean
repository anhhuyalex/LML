/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.MeasureTheory.ConditionalExpectation.Monotone
import TauCeti.Analysis.SpecialFunctions.Exp.Chord
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Moments.Azuma

/-!
# The Azuma-Hoeffding inequality with predictable bounds

Let `Δ i` be martingale differences with values in an interval `[A i, B i]`, whose ends are known
before time `i + 1`. If the width `B i - A i` is at most a constant `c i`, then the sum is
sub-Gaussian with variance proxy `∑ (c i / 2) ^ 2`. For random and unbounded widths there is still a
Gaussian tail bound on the event that the sum of the squared widths is small, also uniformly in
time. No regular conditional distributions, hence no standard Borel space, are needed.

Both follow from a conditional Hoeffding lemma, in which the exponential is compensated by the
random width: `E[exp (t Δ - t² (B - A)² / 8) | m] ≤ 1`.

## Main results

* `MeasureTheory.condExp_exp_sub_sq_le_one`: the conditional Hoeffding lemma on a random interval.
* `MeasureTheory.condExp_exp_mul_le_of_mem_Icc_add`: its form for a deterministic width.
* `ProbabilityTheory.hasSubgaussianMGF_add_of_predictable_mem_Icc`: one increment.
* `ProbabilityTheory.hasSubgaussianMGF_sum_range_of_predictable_mem_Icc`: the Azuma-Hoeffding
  inequality for deterministic widths.
* `ProbabilityTheory.measureReal_le_sum_range_and_sum_sq_le_le`,
  `ProbabilityTheory.measureReal_exists_le_sum_range_and_sum_sq_le_le`: the inequality for random
  widths, at a fixed time and uniformly in time.

## References

* R. van Handel, *Probability in High Dimension*, Corollary 3.9 and Problem 3.11.
-/

open Finset MeasureTheory Real Set
open scoped NNReal

public section

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X A B : Ω → ℝ} {c : ℝ}

namespace MeasureTheory

/-- A conditionally centred variable with values in `[A, B]`, where `A` and `B` are known
conditionally, satisfies `|X| ≤ B - A`. -/
theorem ae_abs_le_sub_of_condExp_eq_zero [IsFiniteMeasure μ] (hm : m ≤ mΩ) (hX : Integrable X μ)
    (hmean : μ[X | m] =ᵐ[μ] 0) (hA : StronglyMeasurable[m] A) (hB : StronglyMeasurable[m] B)
    (hbound : ∀ᵐ ω ∂μ, X ω ∈ Icc (A ω) (B ω)) : ∀ᵐ ω ∂μ, |X ω| ≤ B ω - A ω := by
  filter_upwards [hbound, hmean, ae_le_condExp_of_ae_le hm hX hA (hbound.mono fun _ h ↦ h.1),
    ae_condExp_le_of_ae_le hm hX hB (hbound.mono fun _ h ↦ h.2)] with ω h h0 h1 h2
  have h3 : A ω ≤ 0 := h1.trans_eq h0
  have h4 : 0 ≤ B ω := h0.symm.trans_le h2
  exact abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The slope of the chord of `exp` over `[a, b]`, damped by `exp (-(b - a)² / 8)`, is bounded if
the interval contains `0`. -/
private theorem exp_neg_sq_mul_slope_mem_Icc {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    exp (-(b - a) ^ 2 / 8) * ((exp b - exp a) / (b - a)) ∈ Icc 0 (exp 2) := by
  have hab : a ≤ b := ha.trans hb
  refine ⟨mul_nonneg (exp_pos _).le (div_nonneg (sub_nonneg.2 (exp_le_exp.2 hab))
    (sub_nonneg.2 hab)), ?_⟩
  have h1 : (exp b - exp a) / (b - a) ≤ exp b := by
    refine div_le_of_le_mul₀ (sub_nonneg.2 hab) (exp_pos _).le ?_
    have h2 := mul_le_mul_of_nonneg_left (add_one_le_exp (a - b)) (exp_pos b).le
    rw [← exp_add, add_sub_cancel] at h2
    linarith
  refine (mul_le_mul_of_nonneg_left h1 (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  linarith [sq_nonneg (b - a - 4)]

/-- The chord bound of Hoeffding's lemma, damped by `exp (-(b - a)² / 8)`. -/
private theorem exp_sub_sq_le_one_add_slope_mul {a b x : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hx : x ∈ Icc a b) : exp (x - (b - a) ^ 2 / 8) ≤
      1 + exp (-(b - a) ^ 2 / 8) * ((exp b - exp a) / (b - a)) * x := by
  rcases (ha.trans hb).eq_or_lt with hab | hab
  · have hx0 : x = 0 := by linarith [hx.1, hx.2]
    simp [hx0, hab]
  have h1 := exp_mul_le_add_mul hab hx 1
  have h2 := chord_exp_mul_le_exp a b 1
  simp only [one_mul, one_pow, mul_one, coe_nnNorm, Real.norm_eq_abs, div_pow, sq_abs] at h1 h2
  have h3 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_left h2 _))
    (exp_pos (-(b - a) ^ 2 / 8)).le
  rw [← exp_add, mul_add, ← exp_add] at h3
  convert h3 using 2
  · ring_nf
  · rw [eq_comm, exp_eq_one_iff]
    ring
  · ring

/-- The case `t = 1` of the conditional Hoeffding lemma. -/
private theorem condExp_exp_sub_sq_le_one_aux [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (hX : Integrable X μ) (hmean : μ[X | m] =ᵐ[μ] 0) (hA : StronglyMeasurable[m] A)
    (hB : StronglyMeasurable[m] B) (hbound : ∀ᵐ ω ∂μ, X ω ∈ Icc (A ω) (B ω)) :
    Integrable (fun ω ↦ exp (X ω - (B ω - A ω) ^ 2 / 8)) μ ∧
      μ[fun ω ↦ exp (X ω - (B ω - A ω) ^ 2 / 8) | m] ≤ᵐ[μ] 1 := by
  have hA0 := (ae_le_condExp_of_ae_le hm hX hA (hbound.mono fun _ h ↦ h.1)).trans hmean.le
  have hB0 := hmean.symm.le.trans (ae_condExp_le_of_ae_le hm hX hB (hbound.mono fun _ h ↦ h.2))
  set s : Ω → ℝ := fun ω ↦
    exp (-(B ω - A ω) ^ 2 / 8) * ((exp (B ω) - exp (A ω)) / (B ω - A ω)) with hs
  have hsm : StronglyMeasurable[m] s := by
    have hA' := hA.measurable
    have hB' := hB.measurable
    exact Measurable.stronglyMeasurable (by fun_prop)
  have hsX : Integrable (s * X) μ := by
    refine hX.bdd_mul (hsm.mono hm).aestronglyMeasurable (c := exp 2) ?_
    filter_upwards [hA0, hB0] with ω h1 h2
    have := exp_neg_sq_mul_slope_mem_Icc h1 (h2)
    rw [Real.norm_of_nonneg this.1]
    exact this.2
  have hchord : (fun ω ↦ exp (X ω - (B ω - A ω) ^ 2 / 8)) ≤ᵐ[μ] (fun _ ↦ 1) + s * X := by
    filter_upwards [hbound, hA0, hB0] with ω hω h1 h2
    have h3 : 0 ≤ B ω := h2
    exact exp_sub_sq_le_one_add_slope_mul h1 h3 hω
  have hint : Integrable (fun ω ↦ exp (X ω - (B ω - A ω) ^ 2 / 8)) μ := by
    refine ((integrable_const (1 : ℝ)).add hsX).mono' ?_ (hchord.mono fun ω hω ↦ ?_)
    · have hA' := (hA.mono hm).measurable
      have hB' := (hB.mono hm).measurable
      have hX' := hX.aemeasurable
      exact AEMeasurable.aestronglyMeasurable (by fun_prop)
    · rw [Real.norm_of_nonneg (exp_pos _).le]
      exact hω
  refine ⟨hint, ?_⟩
  have h1 := condExp_mono (m := m) hint ((integrable_const 1).add hsX) hchord
  have h2 := condExp_add (m := m) (integrable_const (1 : ℝ)) hsX
  have h3 := condExp_mul_of_stronglyMeasurable_left hsm hsX hX
  rw [condExp_const hm] at h2
  filter_upwards [h1, h2, h3, hmean] with ω h1 h2 h3 h4
  refine h1.trans (h2.trans ?_).le
  rw [Pi.add_apply, h3, Pi.mul_apply, h4]
  rw [Pi.zero_apply, mul_zero, add_zero, Pi.one_apply]

/-- **Conditional Hoeffding lemma on a random interval:** if `X ∈ [A, B]` is conditionally centred
and `A` and `B` are known conditionally, then `E[exp (t X - t² (B - A)² / 8) | m] ≤ 1`. The width
`B - A` may be unbounded. -/
theorem condExp_exp_sub_sq_le_one [IsFiniteMeasure μ] (hm : m ≤ mΩ) (hX : Integrable X μ)
    (hmean : μ[X | m] =ᵐ[μ] 0) (hA : StronglyMeasurable[m] A) (hB : StronglyMeasurable[m] B)
    (hbound : ∀ᵐ ω ∂μ, X ω ∈ Icc (A ω) (B ω)) (t : ℝ) :
    Integrable (fun ω ↦ exp (t * X ω - t ^ 2 * (B ω - A ω) ^ 2 / 8)) μ ∧
      μ[fun ω ↦ exp (t * X ω - t ^ 2 * (B ω - A ω) ^ 2 / 8) | m] ≤ᵐ[μ] 1 := by
  have hmean' : μ[fun ω ↦ t * X ω | m] =ᵐ[μ] 0 := by
    refine (condExp_smul t X m).trans (hmean.mono fun ω hω ↦ ?_)
    rw [Pi.smul_apply, hω, Pi.zero_apply, smul_zero]
  rcases le_total 0 t with ht | ht
  · have h := condExp_exp_sub_sq_le_one_aux hm (hX.const_mul t) hmean' (hA.const_mul t)
      (hB.const_mul t) (hbound.mono fun ω h ↦
        ⟨mul_le_mul_of_nonneg_left h.1 ht, mul_le_mul_of_nonneg_left h.2 ht⟩)
    simpa only [← mul_sub, mul_pow] using h
  · have h := condExp_exp_sub_sq_le_one_aux hm (hX.const_mul t) hmean' (hB.const_mul t)
      (hA.const_mul t) (hbound.mono fun ω h ↦
        ⟨mul_le_mul_of_nonpos_left h.2 ht, mul_le_mul_of_nonpos_left h.1 ht⟩)
    simpa only [← mul_sub, mul_pow, sub_sq_comm (A _)] using h

/-- A conditionally centred variable with values in `[A, A + c]`, with `A` known conditionally,
has its lower end `A` in `[-c, 0]`. -/
theorem ae_mem_Icc_neg_zero_of_mem_Icc_add_of_condExp_eq_zero [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (hX : Integrable X μ) (hmean : μ[X | m] =ᵐ[μ] 0) (hA : StronglyMeasurable[m] A)
    (hbound : ∀ᵐ ω ∂μ, X ω ∈ Icc (A ω) (A ω + c)) : ∀ᵐ ω ∂μ, A ω ∈ Icc (-c) 0 := by
  filter_upwards [hmean, ae_le_condExp_of_ae_le hm hX hA (hbound.mono fun _ h ↦ h.1),
    ae_condExp_le_of_ae_le hm hX (hA.add_const c) (hbound.mono fun _ h ↦ h.2)] with ω h0 h1 h2
  exact ⟨neg_le_iff_add_nonneg.2 (h0.symm.trans_le h2), h1.trans_eq h0⟩

/-- **Conditional Hoeffding lemma on a random interval of fixed width:** if `X ∈ [A, A + c]` is
conditionally centred and `A` is known conditionally, then
`E[exp (t X) | m] ≤ exp ((c / 2) ^ 2 t ^ 2 / 2)`. -/
theorem condExp_exp_mul_le_of_mem_Icc_add [IsFiniteMeasure μ] (hm : m ≤ mΩ) (hX : Integrable X μ)
    (hmean : μ[X | m] =ᵐ[μ] 0) (hA : StronglyMeasurable[m] A)
    (hbound : ∀ᵐ ω ∂μ, X ω ∈ Icc (A ω) (A ω + c)) (t : ℝ) :
    μ[fun ω ↦ exp (t * X ω) | m] ≤ᵐ[μ] fun _ ↦ exp ((‖c‖₊ / 2) ^ 2 * t ^ 2 / 2) := by
  have h := (condExp_exp_sub_sq_le_one hm hX hmean hA (hA.add_const c) hbound t).2
  have h1 : (fun ω ↦ exp (t * X ω)) = exp ((‖c‖₊ / 2) ^ 2 * t ^ 2 / 2) •
      fun ω ↦ exp (t * X ω - t ^ 2 * (A ω + c - A ω) ^ 2 / 8) := by
    ext ω
    rw [Pi.smul_apply, smul_eq_mul, ← exp_add, coe_nnNorm]
    rw [Real.norm_eq_abs, div_pow, sq_abs]
    ring_nf
  rw [h1]
  filter_upwards [condExp_smul (exp ((‖c‖₊ / 2) ^ 2 * t ^ 2 / 2))
    (fun ω ↦ exp (t * X ω - t ^ 2 * (A ω + c - A ω) ^ 2 / 8)) m, h] with ω h2 h3
  rw [h2, Pi.smul_apply, smul_eq_mul]
  exact mul_le_of_le_one_right (exp_pos _).le h3

end MeasureTheory

namespace ProbabilityTheory

/-- A conditionally centred increment on a random interval of width `c` adds `(c / 2) ^ 2` to the
variance proxy of a sub-Gaussian variable that is known conditionally. -/
theorem hasSubgaussianMGF_add_of_predictable_mem_Icc [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    {S : Ω → ℝ} {v : ℝ≥0} (hS : HasSubgaussianMGF S v μ) (hSm : AEStronglyMeasurable[m] S μ)
    (hX : Integrable X μ) (hmean : μ[X | m] =ᵐ[μ] 0) (hA : StronglyMeasurable[m] A)
    (hbound : ∀ᵐ ω ∂μ, X ω ∈ Icc (A ω) (A ω + c)) :
    HasSubgaussianMGF (fun ω => S ω + X ω) (v + (‖c‖₊ / 2) ^ 2) μ := by
  have hXb : ∀ᵐ ω ∂μ, X ω ∈ Icc (-c) c := by
    filter_upwards [hbound,
      ae_mem_Icc_neg_zero_of_mem_Icc_add_of_condExp_eq_zero hm hX hmean hA hbound] with ω h1 h2
    exact ⟨h2.1.trans h1.1, h1.2.trans (by linarith only [h2.2])⟩
  have hZ (t : ℝ) : AEStronglyMeasurable[m] (fun ω => exp (t * S ω)) μ :=
    continuous_exp.comp_aestronglyMeasurable (hSm.const_mul t)
  have hWint (t : ℝ) : Integrable (fun ω => exp (t * X ω)) μ :=
    integrable_exp_mul_of_mem_Icc hX.aemeasurable hXb
  have hZW (t : ℝ) : Integrable (fun ω => exp (t * S ω) * exp (t * X ω)) μ := by
    refine (hS.integrable_exp_mul t).mul_bdd (c := exp (|t| * |c|))
      (hWint t).aestronglyMeasurable ?_
    filter_upwards [hXb] with ω hω
    rw [norm_eq_abs, abs_exp, exp_le_exp]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_le.2 hω).trans (le_abs_self c)) (abs_nonneg t)
  refine ⟨fun t => by simpa only [mul_add, exp_add] using hZW t, fun t => ?_⟩
  have hmul : mgf (fun ω => S ω + X ω) μ t = ∫ ω, exp (t * S ω) * exp (t * X ω) ∂μ := by
    simp only [mgf, mul_add, exp_add]
  rw [hmul]
  calc _ ≤ exp ((‖c‖₊ / 2) ^ 2 * t ^ 2 / 2) * ∫ ω, exp (t * S ω) ∂μ :=
        TauCeti.MeasureTheory.integral_mul_le_of_condExp_le hm (hZ t)
          (hS.integrable_exp_mul t) (hWint t) (hZW t) <| by
            filter_upwards [condExp_exp_mul_le_of_mem_Icc_add hm hX hmean hA hbound t] with ω hω
            rw [mul_comm _ (exp (t * S ω))]
            exact mul_le_mul_of_nonneg_left hω (exp_pos _).le
    _ ≤ exp ((‖c‖₊ / 2) ^ 2 * t ^ 2 / 2) * exp (v * t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (hS.mgf_le t) (exp_pos _).le
    _ = _ := by
      rw [← exp_add]
      push_cast
      ring_nf

/-- **Azuma-Hoeffding inequality with predictable bounds** (van Handel, Corollary 3.9): if
`Δ i` is known at time `i + 1`, has conditional mean zero at time `i` and lies in
`[A i, A i + c i]` with `A i` known at time `i`, then `∑_{i < n} Δ i` is sub-Gaussian with variance
proxy `∑_{i < n} (c i / 2) ^ 2`. -/
theorem hasSubgaussianMGF_sum_range_of_predictable_mem_Icc [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {Δ A : ℕ → Ω → ℝ} {c : ℕ → ℝ} (n : ℕ)
    (hΔ : ∀ i < n, StronglyMeasurable[ℱ (i + 1)] (Δ i)) (hint : ∀ i < n, Integrable (Δ i) μ)
    (hmean : ∀ i < n, μ[Δ i | ℱ i] =ᵐ[μ] 0) (hA : ∀ i < n, StronglyMeasurable[ℱ i] (A i))
    (hbound : ∀ i < n, ∀ᵐ ω ∂μ, Δ i ω ∈ Icc (A i ω) (A i ω + c i)) :
    HasSubgaussianMGF (fun ω => ∑ i ∈ range n, Δ i ω) (∑ i ∈ range n, (‖c i‖₊ / 2) ^ 2) μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hS := ih (fun i hi => hΔ i (by lia)) (fun i hi => hint i (by lia))
      (fun i hi => hmean i (by lia)) (fun i hi => hA i (by lia)) fun i hi => hbound i (by lia)
    have hSm : StronglyMeasurable[ℱ n] fun ω => ∑ i ∈ range n, Δ i ω :=
      stronglyMeasurable_fun_sum _ fun i hi =>
        (hΔ i (by grind)).mono (ℱ.mono (by simpa using mem_range.1 hi))
    simp only [sum_range_succ]
    exact hasSubgaussianMGF_add_of_predictable_mem_Icc (ℱ.le n) hS hSm.aestronglyMeasurable
      (hint n n.lt_succ_self) (hmean n n.lt_succ_self) (hA n n.lt_succ_self)
      (hbound n n.lt_succ_self)

/-- The exponential process of a sum of conditionally centred increments on random intervals has
mean at most one. -/
theorem integral_exp_sum_range_sub_sq_le_one [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {Δ A B : ℕ → Ω → ℝ} (n : ℕ) (hΔ : ∀ i < n, StronglyMeasurable[ℱ (i + 1)] (Δ i))
    (hint : ∀ i < n, Integrable (Δ i) μ) (hmean : ∀ i < n, μ[Δ i | ℱ i] =ᵐ[μ] 0)
    (hA : ∀ i < n, StronglyMeasurable[ℱ i] (A i)) (hB : ∀ i < n, StronglyMeasurable[ℱ i] (B i))
    (hbound : ∀ i < n, ∀ᵐ ω ∂μ, Δ i ω ∈ Icc (A i ω) (B i ω)) (t : ℝ) :
    Integrable (fun ω ↦ exp (∑ i ∈ range n, (t * Δ i ω - t ^ 2 * (B i ω - A i ω) ^ 2 / 8))) μ ∧
      ∫ ω, exp (∑ i ∈ range n, (t * Δ i ω - t ^ 2 * (B i ω - A i ω) ^ 2 / 8)) ∂μ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (fun i hi ↦ hΔ i (by lia)) (fun i hi ↦ hint i (by lia))
      (fun i hi ↦ hmean i (by lia)) (fun i hi ↦ hA i (by lia)) (fun i hi ↦ hB i (by lia))
      fun i hi ↦ hbound i (by lia)
    obtain ⟨h3, h4⟩ := condExp_exp_sub_sq_le_one (ℱ.le n) (hint n n.lt_succ_self)
      (hmean n n.lt_succ_self) (hA n n.lt_succ_self) (hB n n.lt_succ_self)
      (hbound n n.lt_succ_self) t
    have hZ : StronglyMeasurable[ℱ n]
        fun ω ↦ exp (∑ i ∈ range n, (t * Δ i ω - t ^ 2 * (B i ω - A i ω) ^ 2 / 8)) := by
      refine continuous_exp.comp_stronglyMeasurable (stronglyMeasurable_fun_sum _ fun i hi ↦ ?_)
      have hi' := Finset.mem_range.1 hi
      have hΔ' := ((hΔ i (by lia)).mono (ℱ.mono (Nat.succ_le_of_lt hi'))).measurable
      have hA' := ((hA i (by lia)).mono (ℱ.mono hi'.le)).measurable
      have hB' := ((hB i (by lia)).mono (ℱ.mono hi'.le)).measurable
      exact Measurable.stronglyMeasurable (by fun_prop)
    simp only [sum_range_succ, exp_add]
    have h5 : Integrable (fun ω ↦
        exp (∑ i ∈ range n, (t * Δ i ω - t ^ 2 * (B i ω - A i ω) ^ 2 / 8)) *
          exp (t * Δ n ω - t ^ 2 * (B n ω - A n ω) ^ 2 / 8)) μ := by
      refine h1.mul_bdd (c := exp 2) h3.aestronglyMeasurable ?_
      filter_upwards [ae_abs_le_sub_of_condExp_eq_zero (ℱ.le n) (hint n n.lt_succ_self)
        (hmean n n.lt_succ_self) (hA n n.lt_succ_self) (hB n n.lt_succ_self)
        (hbound n n.lt_succ_self)] with ω hω
      rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_exp]
      have h6 : t * Δ n ω ≤ |t| * (B n ω - A n ω) :=
        (le_abs_self _).trans ((abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_left hω (abs_nonneg t)))
      rw [← sq_abs t]
      linarith [sq_nonneg (|t| * (B n ω - A n ω) - 4)]
    refine ⟨h5, (TauCeti.MeasureTheory.integral_mul_le_of_condExp_le (ℱ.le n)
      hZ.aestronglyMeasurable h1 h3 h5 (K := 1) ?_).trans (by simpa using h2)⟩
    filter_upwards [h4] with ω hω
    rw [mul_comm 1]
    exact mul_le_mul_of_nonneg_left hω (exp_pos _).le

/-- **Azuma-Hoeffding inequality with random widths** (van Handel, Problem 3.11). Let `Δ i` be known
at time `i + 1`, have conditional mean zero at time `i` and lie in `[A i, B i]`, where `A i` and
`B i` are known at time `i`. No bound on the widths `B i - A i` is assumed. The probability that the
sum is at least `ε` while the sum of the squared widths is at most `v` is at most
`exp (-2 ε² / v)`. -/
theorem measureReal_le_sum_range_and_sum_sq_le_le [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {Δ A B : ℕ → Ω → ℝ} (n : ℕ) (hΔ : ∀ i < n, StronglyMeasurable[ℱ (i + 1)] (Δ i))
    (hint : ∀ i < n, Integrable (Δ i) μ) (hmean : ∀ i < n, μ[Δ i | ℱ i] =ᵐ[μ] 0)
    (hA : ∀ i < n, StronglyMeasurable[ℱ i] (A i)) (hB : ∀ i < n, StronglyMeasurable[ℱ i] (B i))
    (hbound : ∀ i < n, ∀ᵐ ω ∂μ, Δ i ω ∈ Icc (A i ω) (B i ω)) {ε v : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ i ∈ range n, Δ i ω ∧ ∑ i ∈ range n, (B i ω - A i ω) ^ 2 ≤ v} ≤
      exp (-2 * ε ^ 2 / v) := by
  rcases le_or_gt v 0 with hv | hv
  · exact measureReal_le_one.trans (one_le_exp (div_nonneg_of_nonpos (by nlinarith) hv))
  obtain ⟨h1, h2⟩ := integral_exp_sum_range_sub_sq_le_one n hΔ hint hmean hA hB hbound (4 * ε / v)
  have h3 := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ (exp_pos _).le) h1
    (exp (2 * ε ^ 2 / v))).trans h2
  rw [mul_comm, ← le_div_iff₀ (exp_pos _), one_div, ← exp_neg] at h3
  refine (measureReal_mono fun ω hω ↦ ?_).trans (h3.trans_eq (by ring_nf))
  refine exp_le_exp.2 ?_
  have h4 : ∑ i ∈ range n, (4 * ε / v * Δ i ω - (4 * ε / v) ^ 2 * (B i ω - A i ω) ^ 2 / 8) =
      4 * ε / v * ∑ i ∈ range n, Δ i ω -
        (4 * ε / v) ^ 2 / 8 * ∑ i ∈ range n, (B i ω - A i ω) ^ 2 := by
    rw [sum_sub_distrib, mul_sum, mul_sum]
    exact congrArg₂ _ rfl (sum_congr rfl fun i _ ↦ by ring)
  rw [h4]
  calc 2 * ε ^ 2 / v = 4 * ε / v * ε - (4 * ε / v) ^ 2 / 8 * v := by
        field_simp
        ring
    _ ≤ _ := sub_le_sub (mul_le_mul_of_nonneg_left hω.1 (by positivity))
        (mul_le_mul_of_nonneg_left hω.2 (by positivity))

/-- The event that the partial sum at time `k` is large while the sum of the squared widths is small
is known at time `k`. -/
private theorem measurableSet_le_sum_range_and_sum_sq_le {ℱ : Filtration ℕ mΩ}
    {Δ A B : ℕ → Ω → ℝ} {k : ℕ} (hΔ : ∀ i < k, StronglyMeasurable[ℱ (i + 1)] (Δ i))
    (hA : ∀ i < k, StronglyMeasurable[ℱ i] (A i)) (hB : ∀ i < k, StronglyMeasurable[ℱ i] (B i))
    (ε v : ℝ) : MeasurableSet[ℱ k]
      {ω | ε ≤ ∑ i ∈ range k, Δ i ω ∧ ∑ i ∈ range k, (B i ω - A i ω) ^ 2 ≤ v} := by
  have h1 : Measurable[ℱ k] fun ω ↦ ∑ i ∈ range k, Δ i ω := Finset.measurable_fun_sum _
    fun i hi ↦ ((hΔ i (Finset.mem_range.1 hi)).mono
      (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.1 hi)))).measurable
  have h2 : Measurable[ℱ k] fun ω ↦ ∑ i ∈ range k, (B i ω - A i ω) ^ 2 :=
    Finset.measurable_fun_sum _ fun i hi ↦ by
      have hi' := Finset.mem_range.1 hi
      have hA' := ((hA i hi').mono (ℱ.mono hi'.le)).measurable
      have hB' := ((hB i hi').mono (ℱ.mono hi'.le)).measurable
      fun_prop
  exact (measurableSet_le measurable_const h1).inter (measurableSet_le h2 measurable_const)

/-- **Azuma-Hoeffding inequality with random widths, uniformly in time.** Under the hypotheses of
`measureReal_le_sum_range_and_sum_sq_le_le`, the same bound holds for the probability that at some
time `k ≤ n` the partial sum is at least `ε` while the sum of the squared widths is at most `v`. The
proof stops the process at the first such time. -/
theorem measureReal_exists_le_sum_range_and_sum_sq_le_le [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {Δ A B : ℕ → Ω → ℝ} (n : ℕ)
    (hΔ : ∀ i < n, StronglyMeasurable[ℱ (i + 1)] (Δ i))
    (hint : ∀ i < n, Integrable (Δ i) μ) (hmean : ∀ i < n, μ[Δ i | ℱ i] =ᵐ[μ] 0)
    (hA : ∀ i < n, StronglyMeasurable[ℱ i] (A i)) (hB : ∀ i < n, StronglyMeasurable[ℱ i] (B i))
    (hbound : ∀ i < n, ∀ᵐ ω ∂μ, Δ i ω ∈ Icc (A i ω) (B i ω)) {ε v : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ∃ k ≤ n, ε ≤ ∑ i ∈ range k, Δ i ω ∧ ∑ i ∈ range k, (B i ω - A i ω) ^ 2 ≤ v} ≤
      exp (-2 * ε ^ 2 / v) := by
  let E (k : ℕ) : Set Ω :=
    {ω | ε ≤ ∑ i ∈ range k, Δ i ω ∧ ∑ i ∈ range k, (B i ω - A i ω) ^ 2 ≤ v}
  let J (i : ℕ) : Set Ω := ⋂ k ∈ Finset.range (i + 1), (E k)ᶜ
  have hE (k : ℕ) (hk : k ≤ n) : MeasurableSet[ℱ k] (E k) :=
    measurableSet_le_sum_range_and_sum_sq_le (fun i hi ↦ hΔ i (hi.trans_le hk))
      (fun i hi ↦ hA i (hi.trans_le hk)) (fun i hi ↦ hB i (hi.trans_le hk)) ε v
  have hJ (i : ℕ) (hi : i < n) : MeasurableSet[ℱ i] (J i) :=
    Finset.measurableSet_biInter _ fun k hk ↦ (ℱ.mono (by simpa [Nat.lt_succ_iff] using hk) _
      (hE k (by simp only [Finset.mem_range] at hk; lia))).compl
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_le_sum_range_and_sum_sq_le_le
    (Δ := fun i ↦ (J i).indicator (Δ i)) (A := fun i ↦ (J i).indicator (A i))
    (B := fun i ↦ (J i).indicator (B i)) n
    (fun i hi ↦ (hΔ i hi).indicator (ℱ.mono i.le_succ _ (hJ i hi)))
    (fun i hi ↦ (hint i hi).indicator (ℱ.le i _ (hJ i hi)))
    (fun i hi ↦ (condExp_indicator (hint i hi) (hJ i hi)).trans
      ((hmean i hi).mono fun ω hω ↦ by simp [hω]))
    (fun i hi ↦ (hA i hi).indicator (hJ i hi)) (fun i hi ↦ (hB i hi).indicator (hJ i hi))
    (fun i hi ↦ (hbound i hi).mono fun ω hω ↦ by
      by_cases h : ω ∈ J i <;> simp [h, hω.1, hω.2]) hε)
  -- On the event, the stopped sums at time `n` are the sums at the first time.
  classical
  have hex : ∃ k, ω ∈ E k := hω.imp fun k hk ↦ hk.2
  have hkn : Nat.find hex ≤ n := by
    obtain ⟨k, hk, h⟩ := hω
    exact (Nat.find_min' hex h).trans hk
  have hmem (i : ℕ) : ω ∈ J i ↔ i < Nat.find hex := by
    simp only [J, Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff, Nat.lt_succ_iff,
      Nat.lt_find_iff]
  have hsum (g : ℕ → ℝ) :
      ∑ i ∈ range n, (if ω ∈ J i then g i else 0) = ∑ i ∈ range (Nat.find hex), g i := by
    rw [← Finset.sum_filter]
    refine sum_congr (Finset.ext fun i ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_filter, Finset.mem_range, hmem]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans_le hkn, h⟩⟩
  have h1 := Nat.find_spec hex
  refine ⟨h1.1.trans_eq ?_, (Eq.trans_le ?_ h1.2)⟩
  · rw [← hsum]
    simp only [indicator_apply]
  · rw [← hsum]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases h : ω ∈ J i <;> simp [h]

end ProbabilityTheory

end

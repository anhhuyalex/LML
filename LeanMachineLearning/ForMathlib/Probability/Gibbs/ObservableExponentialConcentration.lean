/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.ObservableDerivativeInterval
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Basic
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ObservableConcentration
import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted.Basic

/-!
# Exponential concentration of an observable for random measures

Let `ν i ω` be random finite measures and let `b i ω` be random observables. Suppose that the
cumulant generating functions `cgf (b i ω) (ν i ω) y`, divided by `n i`, are asymptotically at most
`Λ y`, with a probability that tends to `1`, for every `y` near `0`. If `Λ 0 = 0` and `Λ` has the
derivative `d` at `0`, then the set `{n i ε ≤ |b i ω - n i d|}` has a mass of at most
`2 exp (-(n i c))`, again with a probability that tends to `1`. The rate `c > 0` is not random.

Only one small slope `y` on each side of `0` is used in the proof. So convergence in probability at
two points is enough, and almost sure convergence is not needed. For a sequence that is not random,
`exists_slope_add_rate_le` and `measureReal_le_exp_neg_of_cgf_le` give the bound directly, and this
also covers almost sure convergence.

The main example is the Gibbs measure of a random energy `X i + t b i` on a finite set. Its cumulant
generating function is the difference `φ i (t + y) - φ i t` of the free energies.

The bound for the probability of the exceptional event is not exponential. It cannot be better than
the concentration of the free energies.

## Main results

* `ProbabilityTheory.exists_tendsto_measure_exp_neg_lt_measureReal_of_hasDerivWithinAt_Ioi`: the
  upper tail, from the right derivative of `Λ`.
* `ProbabilityTheory.exists_tendsto_measure_two_mul_exp_neg_lt_measureReal_of_hasDerivWithinAt`:
  both tails, from the left and the right derivative of `Λ`.
* `ProbabilityTheory.exists_tendsto_measure_card_mul_exp_neg_lt_exists_abs_of_hasDerivAt`:
  finitely many observables at once, with one rate.
* `ProbabilityTheory.exists_tendsto_measure_two_mul_exp_neg_lt_count_tilted_of_hasDerivWithinAt`:
  the Gibbs measure of a random energy. The observable is close to the interval between the
  one-sided derivatives of the limiting free energy.

## References

* [A. Dembo, O. Zeitouni, *Large Deviations Techniques and Applications*, Springer, 2010],
  Section 2.3, has the upper bound of the Gärtner–Ellis theorem for measures that are not random.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace ProbabilityTheory

/-- **A slope for the exponential Chebyshev inequality.** Let `Λ 0 = 0` and let `Λ` have the right
derivative `d` at `0`. For every `ε > 0` there are arbitrarily small slopes `y > 0` and a rate
`c > 0` such that `Λ y + 2 c ≤ y (d + ε)`. -/
theorem exists_slope_add_rate_le {Λ : ℝ → ℝ} {d ε : ℝ} (h0 : Λ 0 = 0)
    (hd : HasDerivWithinAt Λ d (Ioi 0) 0) (hε : 0 < ε) {S : ℝ → Prop} (hS : ∀ᶠ y in 𝓝[>] 0, S y) :
    ∃ y c, 0 < y ∧ 0 < c ∧ S y ∧ Λ y + 2 * c ≤ y * (d + ε) := by
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hd
  obtain ⟨y, hy, hSy, hy0⟩ := ((hslope.eventually_lt_const (lt_add_of_pos_right d hε)).and
    (hS.and eventually_mem_nhdsWithin)).exists
  rw [mem_Ioi] at hy0
  simp only [slope_def_field, h0, sub_zero, div_lt_iff₀ hy0] at hy
  exact ⟨y, (y * (d + ε) - Λ y) / 2, hy0, by linarith, hSy, by linarith⟩

/-- **The exponential Chebyshev inequality at one slope.** If `cgf b ν y ≤ n (Λ y + c)` and
`Λ y + 2 c ≤ y s`, then `ν {n s ≤ b} ≤ exp (-(n c))`. -/
theorem measureReal_le_exp_neg_of_cgf_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {b : α → ℝ} {n y c s L : ℝ} (hn : 0 ≤ n) (hy : 0 ≤ y)
    (hint : Integrable (fun a => Real.exp (y * b a)) ν) (hL : L + 2 * c ≤ y * s)
    (h : cgf b ν y ≤ n * (L + c)) : ν.real {a | n * s ≤ b a} ≤ Real.exp (-(n * c)) := by
  refine (measure_ge_le_exp_cgf (n * s) hy hint).trans (Real.exp_le_exp.2 ?_)
  linarith [mul_le_mul_of_nonneg_left hL hn]

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : ∀ i, Measure (Ω i)} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {ν : ∀ i, Ω i → Measure (α i)} [∀ i ω, IsFiniteMeasure (ν i ω)] {b : ∀ i, Ω i → α i → ℝ}
  {n : ι → ℝ} {Λ : ℝ → ℝ} {d ε : ℝ}

/-- **Exponential decay of the upper tail for random measures.** Suppose that `Λ 0 = 0`, that `Λ`
has the right derivative `d` at `0`, and that for every small `y > 0` and every `δ > 0` the
probability of `n i (Λ y + δ) < cgf (b i ω) (ν i ω) y` tends to `0`. Let `exp (y b i ω)` be
integrable for these `y`. Then for every `ε > 0` there is a rate `c > 0` such that `ν i ω {n i (d +
ε) ≤ b i ω} ≤ exp (-(n i c))` with a probability that tends to `1`. The numbers `n i ≥ 0` are
arbitrary, and nothing has to be measurable in `ω`. -/
theorem exists_tendsto_measure_exp_neg_lt_measureReal_of_hasDerivWithinAt_Ioi
    (hn : ∀ᶠ i in l, 0 ≤ n i) (h0 : Λ 0 = 0) (hd : HasDerivWithinAt Λ d (Ioi 0) 0)
    (hint : ∀ᶠ y in 𝓝[>] (0 : ℝ), ∀ᶠ i in l, ∀ ω,
      Integrable (fun a => Real.exp (y * b i ω a)) (ν i ω))
    (hΛ : ∀ᶠ y in 𝓝[>] (0 : ℝ), ∀ δ > 0, Tendsto (fun i =>
      P i {ω | n i * (Λ y + δ) < cgf (b i ω) (ν i ω) y}) l (𝓝 0)) (hε : 0 < ε) :
    ∃ c > 0, Tendsto (fun i => P i {ω | Real.exp (-(n i * c)) <
      (ν i ω).real {a | n i * (d + ε) ≤ b i ω a}}) l (𝓝 0) := by
  obtain ⟨y, c, hy, hc, ⟨hi, hΛ⟩, hyc⟩ := exists_slope_add_rate_le h0 hd hε (hint.and hΛ)
  refine ⟨c, hc, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hΛ c hc)
    (.of_forall fun _ => zero_le) ?_⟩
  filter_upwards [hn, hi] with i hn hi
  refine measure_mono fun ω hω => ?_
  rw [mem_ofPred_eq] at hω ⊢
  by_contra h
  exact hω.not_ge (measureReal_le_exp_neg_of_cgf_le hn hy.le (hi ω) hyc (not_lt.1 h))

omit [∀ i ω, IsFiniteMeasure (ν i ω)] in
/-- **A union bound for exponentially small random masses.** Let `A k i ω` be a finite family of
sets. Suppose that for every `k` there is a rate `c > 0` such that the mass of `A k i ω` is at most
`C exp (-(n i c))` with a probability that tends to `1`. Then there is one rate `c > 0` such that
the mass of the union is at most `|K| C exp (-(n i c))` with a probability that tends to `1`. The
numbers `n i` and `C` are nonnegative, and nothing has to be measurable. -/
theorem exists_tendsto_measure_card_mul_exp_neg_lt_measureReal_iUnion {K : Type*} [Fintype K]
    {A : K → ∀ i, Ω i → Set (α i)} {C : ℝ} (hC : 0 ≤ C) (hn : ∀ᶠ i in l, 0 ≤ n i)
    (h : ∀ k, ∃ c > 0, Tendsto (fun i => P i {ω | C * Real.exp (-(n i * c)) <
      (ν i ω).real (A k i ω)}) l (𝓝 0)) :
    ∃ c > 0, Tendsto (fun i => P i {ω | Fintype.card K * (C * Real.exp (-(n i * c))) <
      (ν i ω).real (⋃ k, A k i ω)}) l (𝓝 0) := by
  choose c hc h using h
  obtain ⟨c₀, hc₀, hle⟩ : ∃ c₀ > 0, ∀ k, c₀ ≤ c k := by
    rcases isEmpty_or_nonempty K with _ | _
    · exact ⟨1, one_pos, isEmptyElim⟩
    · obtain ⟨k, hk⟩ := Finite.exists_min c
      exact ⟨c k, hc k, hk⟩
  refine ⟨c₀, hc₀, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using tendsto_finsetSum Finset.univ fun k _ => h k) (.of_forall fun _ => zero_le) ?_⟩
  filter_upwards [hn] with i hn
  refine (measure_mono fun ω hω => ?_).trans (measure_iUnion_fintype_le _ _)
  rw [mem_iUnion]
  by_contra! hk
  refine hω.not_ge ((measureReal_iUnion_fintype_le _).trans ?_)
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun k _ => (not_lt.1 (hk k)).trans ?_
  gcongr
  exact hle k

/-- **Exponential concentration for random measures, with one-sided derivatives.** Suppose that
`Λ 0 = 0`, that `Λ` has the left derivative `d₁` and the right derivative `d₂` at `0`, and that for
every `y` near `0` and every `δ > 0` the probability of `n i (Λ y + δ) < cgf (b i ω) (ν i ω) y`
tends to `0`. Let `exp (y b i ω)` be integrable for these `y`. Then for every `ε > 0` there is a
rate `c > 0` such that the values of `b i ω` outside of the interval from `n i (d₁ - ε)` to
`n i (d₂ + ε)` have a mass of at most `2 exp (-(n i c))`, with a probability that tends to `1`. -/
theorem exists_tendsto_measure_two_mul_exp_neg_lt_measureReal_of_hasDerivWithinAt {d₁ d₂ : ℝ}
    (hn : ∀ᶠ i in l, 0 ≤ n i) (h0 : Λ 0 = 0) (hd₁ : HasDerivWithinAt Λ d₁ (Iio 0) 0)
    (hd₂ : HasDerivWithinAt Λ d₂ (Ioi 0) 0)
    (hint : ∀ᶠ y in 𝓝 (0 : ℝ), ∀ᶠ i in l, ∀ ω,
      Integrable (fun a => Real.exp (y * b i ω a)) (ν i ω))
    (hΛ : ∀ᶠ y in 𝓝 (0 : ℝ), ∀ δ > 0, Tendsto (fun i =>
      P i {ω | n i * (Λ y + δ) < cgf (b i ω) (ν i ω) y}) l (𝓝 0)) (hε : 0 < ε) :
    ∃ c > 0, Tendsto (fun i => P i {ω | 2 * Real.exp (-(n i * c)) <
      (ν i ω).real {a | b i ω a ≤ n i * (d₁ - ε) ∨ n i * (d₂ + ε) ≤ b i ω a}}) l (𝓝 0) := by
  have hneg : Tendsto (fun x : ℝ => -x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_neg (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hup := exists_tendsto_measure_exp_neg_lt_measureReal_of_hasDerivWithinAt_Ioi
    hn h0 hd₂ (hint.filter_mono nhdsWithin_le_nhds) (hΛ.filter_mono nhdsWithin_le_nhds) hε
  have hd' : HasDerivWithinAt (fun x => Λ (-x)) (-d₁) (Ioi 0) 0 := by
    simpa [Function.comp_def] using HasDerivWithinAt.scomp (0 : ℝ) (s := Ioi 0)
      (h := fun x : ℝ => -x) (h' := -1) (t' := Iio 0) (by simpa using hd₁)
      (hasDerivAt_neg 0).hasDerivWithinAt fun x hx => neg_lt_zero.2 hx
  have hlow := exists_tendsto_measure_exp_neg_lt_measureReal_of_hasDerivWithinAt_Ioi
    (b := fun i ω a => -b i ω a) (P := P) (ν := ν) hn (by simpa using h0) hd'
      (by simpa using hneg.eventually hint)
      (by simpa only [← Pi.neg_def, cgf_neg] using hneg.eventually hΛ) hε
  have hset (i : ι) (ω : Ω i) : {a | n i * (-d₁ + ε) ≤ -b i ω a} =
      {a | b i ω a ≤ n i * (d₁ - ε)} := by
    ext a
    simp only [mem_ofPred_eq, mul_add, mul_sub, mul_neg]
    constructor <;> intro h <;> linarith
  simp only [hset] at hlow
  obtain ⟨c, hc, h⟩ := exists_tendsto_measure_card_mul_exp_neg_lt_measureReal_iUnion
    (P := P) (ν := ν) (A := fun (s : Bool) i ω => bif s then {a | b i ω a ≤ n i * (d₁ - ε)}
      else {a | n i * (d₂ + ε) ≤ b i ω a}) zero_le_one hn
    (Bool.forall_bool.2 ⟨by simpa using hup, by simpa using hlow⟩)
  exact ⟨c, hc, by simpa only [Fintype.card_bool, Nat.cast_ofNat, one_mul, ← union_eq_iUnion,
    union_def, mem_ofPred_eq] using h⟩

/-- The distance of `x` from `n d` is at least `n ε` outside of the interval from `n (d - ε)` to
`n (d + ε)`. -/
private theorem mul_le_abs_sub_mul_iff {n x d ε : ℝ} :
    n * ε ≤ |x - n * d| ↔ x ≤ n * (d - ε) ∨ n * (d + ε) ≤ x := by
  rw [le_abs', mul_sub, mul_add]
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith

/-- **Exponential concentration for random measures.** Suppose that `Λ 0 = 0`, that `Λ` has the
derivative `d` at `0`, and that for every `y` near `0` and every `δ > 0` the probability of
`n i (Λ y + δ) < cgf (b i ω) (ν i ω) y` tends to `0`. Let `exp (y b i ω)` be integrable for these
`y`. Then for every `ε > 0` there is a rate `c > 0` such that
`ν i ω {n i ε ≤ |b i ω - n i d|} ≤ 2 exp (-(n i c))` with a probability that tends to `1`. -/
theorem exists_tendsto_measure_two_mul_exp_neg_lt_measureReal_abs_of_hasDerivAt
    (hn : ∀ᶠ i in l, 0 ≤ n i) (h0 : Λ 0 = 0) (hd : HasDerivAt Λ d 0)
    (hint : ∀ᶠ y in 𝓝 (0 : ℝ), ∀ᶠ i in l, ∀ ω,
      Integrable (fun a => Real.exp (y * b i ω a)) (ν i ω))
    (hΛ : ∀ᶠ y in 𝓝 (0 : ℝ), ∀ δ > 0, Tendsto (fun i =>
      P i {ω | n i * (Λ y + δ) < cgf (b i ω) (ν i ω) y}) l (𝓝 0)) (hε : 0 < ε) :
    ∃ c > 0, Tendsto (fun i => P i {ω | 2 * Real.exp (-(n i * c)) <
      (ν i ω).real {a | n i * ε ≤ |b i ω a - n i * d|}}) l (𝓝 0) := by
  simpa only [mul_le_abs_sub_mul_iff] using
    exists_tendsto_measure_two_mul_exp_neg_lt_measureReal_of_hasDerivWithinAt hn h0
      hd.hasDerivWithinAt hd.hasDerivWithinAt hint hΛ hε

/-- **Exponential concentration of finitely many observables at once.** Let `b k`, for `k` in a
finite type, be observables which satisfy the hypotheses of
`exists_tendsto_measure_two_mul_exp_neg_lt_measureReal_abs_of_hasDerivAt` with limits `Λ k` and
derivatives `d k`. Then for every `ε > 0` there is one rate `c > 0` such that the set of the points
where some `b k i ω` differs from `n i d k` by at least `n i ε` has a mass of at most
`2 |K| exp (-(n i c))`, with a probability that tends to `1`. -/
theorem exists_tendsto_measure_card_mul_exp_neg_lt_exists_abs_of_hasDerivAt
    {K : Type*} [Fintype K] {b : K → ∀ i, Ω i → α i → ℝ} {Λ : K → ℝ → ℝ} {d : K → ℝ}
    (hn : ∀ᶠ i in l, 0 ≤ n i) (h0 : ∀ k, Λ k 0 = 0) (hd : ∀ k, HasDerivAt (Λ k) (d k) 0)
    (hint : ∀ k, ∀ᶠ y in 𝓝 (0 : ℝ), ∀ᶠ i in l, ∀ ω,
      Integrable (fun a => Real.exp (y * b k i ω a)) (ν i ω))
    (hΛ : ∀ k, ∀ᶠ y in 𝓝 (0 : ℝ), ∀ δ > 0, Tendsto (fun i =>
      P i {ω | n i * (Λ k y + δ) < cgf (b k i ω) (ν i ω) y}) l (𝓝 0)) (hε : 0 < ε) :
    ∃ c > 0, Tendsto (fun i => P i {ω | Fintype.card K * (2 * Real.exp (-(n i * c))) <
      (ν i ω).real {a | ∃ k, n i * ε ≤ |b k i ω a - n i * d k|}}) l (𝓝 0) := by
  simpa only [← ofPred_exists] using
    exists_tendsto_measure_card_mul_exp_neg_lt_measureReal_iUnion zero_le_two hn fun k =>
      exists_tendsto_measure_two_mul_exp_neg_lt_measureReal_abs_of_hasDerivAt
        hn (h0 k) (hd k) (hint k) (hΛ k) hε

section FiniteGibbs

variable [∀ i, Fintype (α i)] [∀ i, MeasurableSingletonClass (α i)]
  [∀ i, IsProbabilityMeasure (P i)] {X : ∀ i, Ω i → α i → ℝ} {φ : ∀ i, ℝ → Ω i → ℝ}
  {p : ℝ → ℝ} {t : ℝ}

/-- **The cumulant generating function of an observable under a random Gibbs measure.** Let `φ i x`
be the free energy of `X i + x b i`, and let `n i > 0`. Suppose that at the two points `x = t` and
`x = t + y` the means `𝔼 φ i x / n i` converge to `p x` and `𝔼|φ i x - 𝔼 φ i x| = o(n i)`. Then the
cumulant generating function of `b i` at `y`, under the Gibbs measure with the coefficient `t`, is
at most `n i (p (t + y) - p t + δ)` with a probability that tends to `1`, for every `δ > 0`. -/
theorem tendsto_measure_add_lt_cgf_count_tilted {y δ : ℝ}
    (hX : ∀ᶠ i in l, ∀ a, AEMeasurable (fun ω => X i ω a) (P i))
    (hb : ∀ᶠ i in l, ∀ a, Integrable (fun ω => b i ω a) (P i))
    (hZ : ∀ᶠ i in l, Integrable (fun ω => Real.log (∑ a, Real.exp (X i ω a))) (P i))
    (hφ : ∀ i x ω, φ i x ω = Real.log (∑ a, Real.exp (X i ω a + x * b i ω a)))
    (hn : ∀ᶠ i in l, 0 < n i)
    (hpt : Tendsto (fun i => (∫ ω, φ i t ω ∂P i) / n i) l (𝓝 (p t)))
    (hpy : Tendsto (fun i => (∫ ω, φ i (t + y) ω ∂P i) / n i) l (𝓝 (p (t + y))))
    (hvt : Tendsto (fun i => (∫ ω, |φ i t ω - ∫ ω', φ i t ω' ∂P i| ∂P i) / n i) l (𝓝 0))
    (hvy : Tendsto (fun i =>
      (∫ ω, |φ i (t + y) ω - ∫ ω', φ i (t + y) ω' ∂P i| ∂P i) / n i) l (𝓝 0)) (hδ : 0 < δ) :
    Tendsto (fun i => P i {ω | n i * (p (t + y) - p t + δ) <
      cgf (b i ω) (Measure.count.tilted fun a => X i ω a + t * b i ω a) y}) l (𝓝 0) := by
  have hdiff := hpy.sub hpt
  have hlim := (hvy.add hvt).div_const (δ / 2)
  rw [add_zero, zero_div] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ENNReal.tendsto_ofReal hlim) (.of_forall fun _ => zero_le) ?_
  filter_upwards [hdiff.eventually_lt_const (lt_add_of_pos_right _ (half_pos hδ)), hn, hX, hb, hZ]
    with i hi hn hX hb hZ
  rw [← sub_div, div_lt_iff₀ hn] at hi
  have hint (x : ℝ) : Integrable (fun ω => |φ i x ω - ∫ ω', φ i x ω' ∂P i|) (P i) := by
    rcases isEmpty_or_nonempty (α i) with _ | _
    · simp [hφ]
    have h := (hasDerivAt_integral_log_sum_exp_add_mul_random hX hb hZ x).1
    simp only [← hφ] at h
    exact (h.sub (integrable_const _)).abs
  have hcgf (ω : Ω i) : cgf (b i ω) (Measure.count.tilted fun a => X i ω a + t * b i ω a) y =
      φ i (t + y) ω - φ i t ω := by
    rcases isEmpty_or_nonempty (α i) with _ | _
    · simp [hφ, cgf, mgf, integral_of_isEmpty]
    rw [cgf_tilted .of_finite _ _ .of_finite]
    simp only [integral_count, add_assoc, ← add_mul, ← hφ]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P i) (ε := n i * (δ / 2))
    (.of_forall fun ω => add_nonneg (abs_nonneg (φ i (t + y) ω - ∫ ω', φ i (t + y) ω' ∂P i))
      (abs_nonneg (φ i t ω - ∫ ω', φ i t ω' ∂P i))) ((hint _).add (hint _))
  rw [integral_add (hint _) (hint _)] at hmarkov
  have hsub : {ω | n i * (p (t + y) - p t + δ) <
      cgf (b i ω) (Measure.count.tilted fun a => X i ω a + t * b i ω a) y} ⊆
      {ω | n i * (δ / 2) ≤ |φ i (t + y) ω - ∫ ω', φ i (t + y) ω' ∂P i| +
        |φ i t ω - ∫ ω', φ i t ω' ∂P i|} := fun ω hω => by
    rw [mem_ofPred_eq, hcgf] at hω
    rw [mem_ofPred_eq]
    linarith [le_abs_self (φ i (t + y) ω - ∫ ω', φ i (t + y) ω' ∂P i),
      neg_abs_le (φ i t ω - ∫ ω', φ i t ω' ∂P i)]
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← add_div, div_div, le_div_iff₀' (by positivity)]
  exact hmarkov

/-- **An observable is exponentially concentrated between the one-sided derivatives of the limiting
free energy.** Let `φ i x` be the free energy of `X i + x b i`, and let `n i > 0`. Suppose that
`𝔼 φ i x / n i` converges to `p x` and that `𝔼|φ i x - 𝔼 φ i x| = o(n i)` for every `x` near `t`,
and that `p` has the left derivative `d₁` and the right derivative `d₂` at `t`. Then for every
`ε > 0` there is a rate `c > 0` such that the values of `b i` outside of the interval from
`n i (d₁ - ε)` to `n i (d₂ + ε)` have a mass of at most `2 exp (-(n i c))` under the Gibbs measure
with the coefficient `t`, with a probability that tends to `1`. -/
theorem exists_tendsto_measure_two_mul_exp_neg_lt_count_tilted_of_hasDerivWithinAt {d₁ d₂ : ℝ}
    (hX : ∀ᶠ i in l, ∀ a, AEMeasurable (fun ω => X i ω a) (P i))
    (hb : ∀ᶠ i in l, ∀ a, Integrable (fun ω => b i ω a) (P i))
    (hZ : ∀ᶠ i in l, Integrable (fun ω => Real.log (∑ a, Real.exp (X i ω a))) (P i))
    (hφ : ∀ i x ω, φ i x ω = Real.log (∑ a, Real.exp (X i ω a + x * b i ω a)))
    (hn : ∀ᶠ i in l, 0 < n i)
    (hp : ∀ᶠ x in 𝓝 t, Tendsto (fun i => (∫ ω, φ i x ω ∂P i) / n i) l (𝓝 (p x)))
    (hv : ∀ᶠ x in 𝓝 t, Tendsto (fun i =>
      (∫ ω, |φ i x ω - ∫ ω', φ i x ω' ∂P i| ∂P i) / n i) l (𝓝 0))
    (hd₁ : HasDerivWithinAt p d₁ (Iio t) t) (hd₂ : HasDerivWithinAt p d₂ (Ioi t) t)
    (hε : 0 < ε) :
    ∃ c > 0, Tendsto (fun i => P i {ω | 2 * Real.exp (-(n i * c)) <
      (Measure.count.tilted fun a => X i ω a + t * b i ω a).real
        {a | b i ω a ≤ n i * (d₁ - ε) ∨ n i * (d₂ + ε) ≤ b i ω a}}) l (𝓝 0) := by
  have hadd : Tendsto (fun y : ℝ => t + y) (𝓝 0) (𝓝 t) := by
    simpa using (continuous_const_add t).tendsto 0
  have hshift {d : ℝ} {s s' : Set ℝ} (hd : HasDerivWithinAt p d s t)
      (hs : MapsTo (fun y => t + y) s' s) :
      HasDerivWithinAt (fun y => p (t + y) - p t) d s' 0 := by
    simpa [Function.comp_def] using (HasDerivWithinAt.scomp (0 : ℝ) (h := fun y : ℝ => t + y)
      (h' := 1) (by simpa using hd) ((hasDerivAt_id 0).const_add t).hasDerivWithinAt hs).sub_const
        (p t)
  refine exists_tendsto_measure_two_mul_exp_neg_lt_measureReal_of_hasDerivWithinAt
    (Λ := fun y => p (t + y) - p t) (hn.mono fun _ h => h.le) (by simp)
    (hshift hd₁ fun y hy => add_lt_of_neg_right t hy)
    (hshift hd₂ fun y hy => lt_add_of_pos_right t hy)
    (.of_forall fun y => .of_forall fun i ω => .of_finite) ?_ hε
  filter_upwards [hadd.eventually hp, hadd.eventually hv] with y hpy hvy δ hδ
  exact tendsto_measure_add_lt_cgf_count_tilted hX hb hZ hφ hn hp.self_of_nhds hpy
    hv.self_of_nhds hvy hδ

/-- **An observable is exponentially concentrated at the derivative of the limiting free energy.**
Let `φ i x` be the free energy of `X i + x b i`, and let `n i > 0`. Suppose that `𝔼 φ i x / n i`
converges to `p x` and that `𝔼|φ i x - 𝔼 φ i x| = o(n i)` for every `x` near `t`, and that `p` has
the derivative `d` at `t`. Then for every `ε > 0` there is a rate `c > 0` such that the Gibbs
measure with the coefficient `t` gives the set `{n i ε ≤ |b i - n i d|}` a mass of at most `2 exp
(-(n i c))`, with a probability that tends to `1`. The theorem
`tendsto_integral_integral_abs_div_sub_of_hasDerivAt` gives the convergence of the mean distance. -/
theorem exists_tendsto_measure_two_mul_exp_neg_lt_count_tilted_abs_of_hasDerivAt
    (hX : ∀ᶠ i in l, ∀ a, AEMeasurable (fun ω => X i ω a) (P i))
    (hb : ∀ᶠ i in l, ∀ a, Integrable (fun ω => b i ω a) (P i))
    (hZ : ∀ᶠ i in l, Integrable (fun ω => Real.log (∑ a, Real.exp (X i ω a))) (P i))
    (hφ : ∀ i x ω, φ i x ω = Real.log (∑ a, Real.exp (X i ω a + x * b i ω a)))
    (hn : ∀ᶠ i in l, 0 < n i)
    (hp : ∀ᶠ x in 𝓝 t, Tendsto (fun i => (∫ ω, φ i x ω ∂P i) / n i) l (𝓝 (p x)))
    (hv : ∀ᶠ x in 𝓝 t, Tendsto (fun i =>
      (∫ ω, |φ i x ω - ∫ ω', φ i x ω' ∂P i| ∂P i) / n i) l (𝓝 0))
    (hd : HasDerivAt p d t) (hε : 0 < ε) :
    ∃ c > 0, Tendsto (fun i => P i {ω | 2 * Real.exp (-(n i * c)) <
      (Measure.count.tilted fun a => X i ω a + t * b i ω a).real
        {a | n i * ε ≤ |b i ω a - n i * d|}}) l (𝓝 0) := by
  simpa only [mul_le_abs_sub_mul_iff] using
    exists_tendsto_measure_two_mul_exp_neg_lt_count_tilted_of_hasDerivWithinAt hX hb hZ hφ hn hp hv
      hd.hasDerivWithinAt hd.hasDerivWithinAt hε

end FiniteGibbs

end ProbabilityTheory

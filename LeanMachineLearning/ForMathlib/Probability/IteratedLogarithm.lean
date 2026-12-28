/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.MillsRatio
import LeanMachineLearning.ForMathlib.Probability.Martingale.SubGaussianMaximal
import Mathlib.Analysis.PSeries
import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Probability.Distributions.Gaussian.Sum.Real
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.BorelCantelli
import TauCeti.Probability.Martingale.Difference.Independent
import TauCeti.Probability.Moments.SubGaussian.Gaussian.Real

/-!
# The law of the iterated logarithm

The upper half of the law of the iterated logarithm holds for every process whose running maximum
has Gaussian tails: if `P (max_{k ≤ n} S k ≥ x) ≤ C exp (-x² / (2 v n))`, then almost surely
`limsup S n / √(2 n log log n) ≤ √v`. The proof is the slicing method. The time axis is cut into the
blocks `β ^ l ≤ n < β ^ (l + 1)`, the maximal inequality is applied in each block, and the
Borel-Cantelli lemma sums the errors. This covers submartingales with `S n` sub-Gaussian of
variance proxy `v n`, and in particular sums of independent centred sub-Gaussian variables.

For sums of independent standard Gaussian variables the constant is exact: the `limsup` is equal to
`1` almost surely. The lower half uses the independent increments over the blocks `q ^ j`, for a
large integer `q`.

## Main results

* `MeasureTheory.ae_eventually_lt_mul_sqrt_log_log`: the upper half from a maximal inequality.
* `MeasureTheory.Submartingale.ae_eventually_lt_mul_sqrt_log_log`: sub-Gaussian submartingales.
* `ProbabilityTheory.iIndepFun.ae_eventually_sum_lt_mul_sqrt_log_log`: sums of independent
  sub-Gaussian variables.
* `ProbabilityTheory.iIndepFun.ae_frequently_mul_sqrt_log_log_lt_sum_gaussian`: the lower half for
  Gaussian variables.
* `ProbabilityTheory.iIndepFun.ae_limsup_sum_gaussian_div_sqrt_log_log_eq_one`: the law of the
  iterated logarithm for Gaussian variables.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 5.14.
-/

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

public section

namespace MeasureTheory

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- The probability that the maximum over the block of `β ^ l` crosses the boundary is at most
a power of `l` with exponent `-c² / (v β)`. -/
private theorem measureReal_block_le {S : ℕ → Ω → ℝ} {v C : ℝ} (hv : 0 < v) (hC : 0 ≤ C)
    (h : ∀ (n : ℕ) (x : ℝ), 0 ≤ x →
      μ.real {ω | ∃ k ≤ n, x ≤ S k ω} ≤ C * exp (-x ^ 2 / (2 * (n * v))))
    {c β : ℝ} (hc : 0 ≤ c) (hβ : 1 < β) {l : ℕ} (hl : 1 ≤ l * log β) :
    μ.real {ω | ∃ k ≤ ⌊β ^ (l + 1)⌋₊, c * √(2 * β ^ l * log (l * log β)) ≤ S k ω} ≤
      C * (l * log β) ^ (-(c ^ 2 / (v * β))) := by
  have hβ0 : 0 < β := one_pos.trans hβ
  have hL : 0 ≤ log (l * log β) := log_nonneg hl
  have hn : (0 : ℝ) < ⌊β ^ (l + 1)⌋₊ :=
    Nat.cast_pos.2 (Nat.floor_pos.2 (one_le_pow₀ hβ.le))
  refine (h _ _ (by positivity)).trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [rpow_def_of_pos (one_pos.trans_le hl), exp_le_exp, mul_pow, sq_sqrt (by positivity)]
  rw [neg_div, mul_neg, neg_le_neg_iff]
  calc log (l * log β) * (c ^ 2 / (v * β))
      = c ^ 2 * (2 * β ^ l * log (l * log β)) / (2 * (β ^ (l + 1) * v)) := by
        rw [pow_succ β]
        field_simp
    _ ≤ _ := by
        gcongr
        exact Nat.floor_le (by positivity)

/-- The upper half of the law of the iterated logarithm, for one constant `c > √v`. -/
private theorem ae_eventually_lt_mul_sqrt_log_log_of_lt_sq [IsFiniteMeasure μ] {S : ℕ → Ω → ℝ}
    {v C : ℝ} (hv : 0 < v) (hC : 0 ≤ C) (h : ∀ (n : ℕ) (x : ℝ), 0 ≤ x →
      μ.real {ω | ∃ k ≤ n, x ≤ S k ω} ≤ C * exp (-x ^ 2 / (2 * (n * v))))
    {c : ℝ} (hc : 0 ≤ c) (hvc : v < c ^ 2) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, S n ω < c * √(2 * n * log (log n)) := by
  obtain ⟨β, hβ, hβc⟩ := exists_between ((one_lt_div hv).2 hvc)
  have hβ0 : 0 < β := one_pos.trans hβ
  have hlβ : 0 < log β := log_pos hβ
  have hθ : 1 < c ^ 2 / (v * β) := by
    rw [lt_div_iff₀ hv] at hβc
    rw [one_lt_div (by positivity)]
    linarith
  have hsum : Summable fun l : ℕ ↦ C * (l * log β) ^ (-(c ^ 2 / (v * β))) := by
    simp_rw [mul_rpow (Nat.cast_nonneg _) hlβ.le]
    exact ((summable_nat_rpow.2 (neg_lt_neg hθ)).mul_right _).mul_left C
  have hlarge : ∀ᶠ l : ℕ in atTop, 1 ≤ l * log β :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hlβ).eventually_ge_atTop 1
  filter_upwards [TauCeti.MeasureTheory.ae_eventually_notMem_of_eventually_measureReal_le hsum
    (hlarge.mono fun l hl ↦ measureReal_block_le hv hC h hc hβ hl)] with ω hω
  obtain ⟨l₀, hl₀⟩ := eventually_atTop.1 (hω.and hlarge)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (β ^ l₀)] with n hn
  obtain ⟨l, hl1, hl2⟩ := exists_nat_pow_near ((one_le_pow₀ hβ.le).trans hn) hβ
  obtain ⟨h1, h2⟩ := hl₀ l (Nat.lt_succ_iff.1 ((pow_lt_pow_iff_right₀ hβ).1 (hn.trans_lt hl2)))
  have h3 : S n ω < c * √(2 * β ^ l * log (l * log β)) :=
    not_le.1 fun h' ↦ h1 ⟨n, Nat.le_floor hl2.le, h'⟩
  have h4 : l * log β ≤ log n := by
    rw [← log_pow]
    exact log_le_log (by positivity) hl1
  refine h3.trans_le (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) hc)
  exact mul_le_mul (by linarith) (log_le_log (one_pos.trans_le h2) h4) (log_nonneg h2)
    (by positivity)

/-- **The upper half of the law of the iterated logarithm from a maximal inequality.** If the
running maximum of a process `S` satisfies `P (max_{k ≤ n} S k ≥ x) ≤ C exp (-x² / (2 n v))`, then
almost surely, for every `c > √v`, `S n < c √(2 n log log n)` for all large `n`. -/
theorem ae_eventually_lt_mul_sqrt_log_log [IsFiniteMeasure μ] {S : ℕ → Ω → ℝ} {v C : ℝ}
    (hv : 0 < v) (h : ∀ (n : ℕ) (x : ℝ), 0 ≤ x →
      μ.real {ω | ∃ k ≤ n, x ≤ S k ω} ≤ C * exp (-x ^ 2 / (2 * (n * v)))) :
    ∀ᵐ ω ∂μ, ∀ c > √v, ∀ᶠ n : ℕ in atTop, S n ω < c * √(2 * n * log (log n)) := by
  have hC : 0 ≤ C := by simpa using measureReal_nonneg.trans (h 0 0 le_rfl)
  have hm (m : ℕ) : v < (√v + 1 / (m + 1)) ^ 2 := by
    have h1 : √v < √v + 1 / (m + 1) := lt_add_of_pos_right _ Nat.one_div_pos_of_nat
    simpa only [sq_sqrt hv.le] using pow_lt_pow_left₀ h1 (sqrt_nonneg v) two_ne_zero
  filter_upwards [ae_all_iff.2 fun m : ℕ ↦
    ae_eventually_lt_mul_sqrt_log_log_of_lt_sq hv hC h (by positivity) (hm m)] with ω hω c hc
  obtain ⟨m, hmc⟩ := exists_nat_one_div_lt (sub_pos.2 hc)
  filter_upwards [hω m] with n hn
  exact hn.trans_le (mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _))

/-- **The upper half of the law of the iterated logarithm for submartingales.** If `S` is a
submartingale and `S n` is sub-Gaussian with variance proxy `n v`, then almost surely, for every
`c > √v`, `S n < c √(2 n log log n)` for all large `n`. -/
theorem Submartingale.ae_eventually_lt_mul_sqrt_log_log [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0}
    {S : ℕ → Ω → ℝ} (hS : Submartingale S ℱ μ) {v : ℝ≥0}
    (h : ∀ n : ℕ, HasSubgaussianMGF (S n) (n * v) μ) :
    ∀ᵐ ω ∂μ, ∀ c > √v, ∀ᶠ n : ℕ in atTop, S n ω < c * √(2 * n * log (log n)) := by
  -- The variance proxy may vanish, so it is first enlarged.
  have h1 (m : ℕ) := MeasureTheory.ae_eventually_lt_mul_sqrt_log_log (μ := μ) (S := S)
    (v := v + 1 / (m + 1)) (C := 1) (by positivity) fun n x hx ↦ by
      have hle := hS.measureReal_exists_mem_le_le_exp (Set.to_countable (Iic n)) (fun _ h ↦ h)
        (c := n * (v + 1 / (m + 1)))
        ⟨(h n).integrable_exp_mul, fun t ↦ ((h n).mgf_le t).trans (exp_le_exp.2 ?_)⟩ hx
      · simpa using hle
      · gcongr
        exact le_self_add
  filter_upwards [ae_all_iff.2 h1] with ω hω c hc
  have h2 : Tendsto (fun m : ℕ ↦ √(v + 1 / ((m : ℝ) + 1))) atTop (𝓝 √v) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_add (v : ℝ)).sqrt
  obtain ⟨m, hm⟩ := (h2.eventually_lt_const hc).exists
  exact hω m c hm

end MeasureTheory

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {X : ℕ → Ω → ℝ}

/-- **The upper half of the law of the iterated logarithm for independent variables.** If `X i` are
independent, centred and sub-Gaussian with variance proxy `v`, then almost surely, for every
`c > √v`, `∑ i < n, X i < c √(2 n log log n)` for all large `n`. -/
theorem ae_eventually_sum_lt_mul_sqrt_log_log (hind : iIndepFun X μ) {v : ℝ≥0}
    (hX : ∀ i, HasSubgaussianMGF (X i) v μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) :
    ∀ᵐ ω ∂μ, ∀ c > √v, ∀ᶠ n : ℕ in atTop,
      ∑ i ∈ Finset.range n, X i ω < c * √(2 * n * log (log n)) := by
  have := hind.isProbabilityMeasure
  obtain ⟨Y, hY, heq, -, hindY⟩ :=
    hind.exists_measurable_ae_eq (s := univ) (fun i _ ↦ (hX i).aemeasurable) 0
  have hYX (i : ℕ) : HasSubgaussianMGF (Y i) v μ := (hX i).congr (heq i (mem_univ i))
  have hmart := hindY.martingale_partialSum (fun i ↦ (hY i).stronglyMeasurable)
    (fun i ↦ (hYX i).integrable)
    fun i ↦ (integral_congr_ae (heq i (mem_univ i))).symm.trans (hmean i)
  have h := hmart.submartingale.ae_eventually_lt_mul_sqrt_log_log (v := v) fun n ↦ by
    have h1 := HasSubgaussianMGF.sum_of_iIndepFun hindY (s := Finset.range n) fun i _ ↦ hYX i
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    exact h1.congr (.of_forall fun ω ↦ (TauCeti.Probability.partialSum_apply Y n ω).symm)
  filter_upwards [h, ae_all_iff.2 fun i ↦ heq i (mem_univ i)] with ω hω hXY c hc
  simpa only [TauCeti.Probability.partialSum_apply, hXY] using hω c hc

/-- The normalized sum of independent standard Gaussian variables is a standard Gaussian. -/
private theorem hasLaw_sum_inv_sqrt_card_mul (hind : iIndepFun X μ)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) μ) {s : Finset ℕ} (hs : s.Nonempty) :
    HasLaw (fun ω ↦ ∑ i ∈ s, (√s.card)⁻¹ * X i ω) (gaussianReal 0 1) μ := by
  have hm : (0 : ℝ) < s.card := Nat.cast_pos.2 hs.card_pos
  convert (hind.precomp Subtype.val_injective).hasLaw_sum_mul_gaussianReal (s := s)
    (fun i _ ↦ hX i) fun _ ↦ (√s.card)⁻¹ using 2
  · simp
  · ext
    simp only [one_mul, Finset.sum_const, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast,
      NNReal.coe_pow, coe_nnNorm, norm_inv, norm_eq_abs, inv_pow, sq_abs, sq_sqrt hm.le,
      NNReal.coe_one, mul_inv_cancel₀ hm.ne']

/-- The increment over the block from `q ^ j` to `q ^ (j + 1)` exceeds the boundary with
probability at least of the order `1 / (j + 1)`. -/
private theorem exists_le_measureReal_block (hind : iIndepFun X μ)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) μ) {q : ℕ} {y : ℝ} (hq : 2 ≤ q) (hy : 0 < y)
    (hyq : y ^ 2 * q < q - 1) : ∃ δ > 0, ∀ᶠ j : ℕ in atTop, δ / (j + 1) ≤
      μ.real {ω | ∑ i ∈ Finset.range (q ^ (j + 1)), X i ω - ∑ i ∈ Finset.range (q ^ j), X i ω ∈
        Ici (y * √(2 * (q ^ (j + 1) : ℕ) * log (log (q ^ (j + 1) : ℕ))))} := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := one_pos.trans hq1
  have hlq : 0 < log q := log_pos hq1
  have hyq0 : 0 < y ^ 2 * q := by positivity
  set s := (q - 1) / (y ^ 2 * q) - 1 with hs
  have hs0 : 0 < s := sub_pos.2 ((one_lt_div hyq0).2 hyq)
  refine ⟨1 / (log q * (2 * √(1 + s⁻¹))), by positivity, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hlq).eventually_ge_atTop 1]
    with j hj
  have hlog : log (q ^ (j + 1) : ℕ) = (j + 1) * log q := by push_cast; rw [log_pow]; push_cast; rfl
  have hL : 0 ≤ log ((j + 1) * log q) := log_nonneg (by linarith)
  set m : ℝ := q ^ j * (q - 1) with hmdef
  have hm : 0 < m := mul_pos (by positivity) (sub_pos.2 hq1)
  have hjle : q ^ j ≤ q ^ (j + 1) := Nat.pow_le_pow_right (by lia) j.le_succ
  have hcard : (((Finset.Ico (q ^ j) (q ^ (j + 1))).card : ℕ) : ℝ) = m := by
    rw [Nat.card_Ico, Nat.cast_sub hjle, hmdef]
    push_cast
    ring
  have hlaw := hind.hasLaw_sum_inv_sqrt_card_mul hX (s := Finset.Ico (q ^ j) (q ^ (j + 1)))
    (Finset.nonempty_Ico.2 (Nat.pow_lt_pow_right (by lia) j.lt_succ_self))
  rw [hcard] at hlaw
  set u := (√m)⁻¹ * (y * √(2 * (q ^ (j + 1) : ℕ) * log ((j + 1) * log q))) with hu
  have hexp : (1 + s) * u ^ 2 / 2 = log ((j + 1) * log q) := by
    rw [hu, mul_pow, mul_pow, sq_sqrt (by positivity)]
    rw [inv_pow, sq_sqrt hm.le, hs, hmdef]
    have : (q : ℝ) - 1 ≠ 0 := (sub_pos.2 hq1).ne'
    push_cast
    field_simp
    ring
  have htail := exp_neg_mul_sq_div_le_measureReal_Ici hs0 u
  rw [hexp, exp_neg, exp_log (by positivity)] at htail
  refine le_trans (le_of_eq (by field_simp)) (htail.trans_eq ?_)
  rw [← hlaw.map_eq, map_measureReal_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ici,
    hlog]
  congr 1 with ω
  simp only [mem_preimage, mem_Ici, ← Finset.mul_sum, hu, mem_ofPred_eq,
    ← Finset.sum_Ico_eq_sub _ hjle]
  exact mul_le_mul_iff_right₀ (inv_pos.2 (sqrt_pos.2 hm))

/-- The boundary at `q ^ j` is smaller than the boundary at `q ^ (j + 1)` by a factor `√q`. -/
private theorem sqrt_mul_sqrt_log_log_le {q j : ℕ} (hq : 0 < q)
    (hj : 1 ≤ log ((q ^ j : ℕ) : ℝ)) : √q * √(2 * (q ^ j : ℕ) * log (log (q ^ j : ℕ))) ≤
      √(2 * (q ^ (j + 1) : ℕ) * log (log (q ^ (j + 1) : ℕ))) := by
  rw [← sqrt_mul q.cast_nonneg]
  refine sqrt_le_sqrt ?_
  have h1 : log ((q ^ j : ℕ) : ℝ) ≤ log ((q ^ (j + 1) : ℕ) : ℝ) :=
    log_le_log (by positivity) (by exact_mod_cast Nat.pow_le_pow_right hq j.le_succ)
  calc (q : ℝ) * (2 * (q ^ j : ℕ) * log (log (q ^ j : ℕ)))
      = 2 * (q ^ (j + 1) : ℕ) * log (log (q ^ j : ℕ)) := by push_cast; ring
    _ ≤ _ := by gcongr

/-- The lower half of the law of the iterated logarithm, for one constant `c < 1`. -/
private theorem ae_frequently_mul_sqrt_log_log_lt_sum_gaussian_of_lt_one (hind : iIndepFun X μ)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) μ) {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1) :
    ∀ᵐ ω ∂μ, ∃ᶠ n : ℕ in atTop,
      c * √(2 * n * log (log n)) < ∑ i ∈ Finset.range n, X i ω := by
  obtain ⟨y, hcy, hy1⟩ := exists_between hc
  have hy0 : 0 < y := hc0.trans_lt hcy
  have hy2 : 0 < 1 - y ^ 2 := by nlinarith
  obtain ⟨q, hq⟩ := exists_nat_gt (max 2 (max (1 / (1 - y ^ 2)) ((2 / (y - c)) ^ 2)))
  obtain ⟨hq2, hq3, hq4⟩ := by simpa only [max_lt_iff] using hq
  have hq0 : (0 : ℝ) < q := two_pos.trans hq2
  have hq2' : 2 ≤ q := by exact_mod_cast hq2.le
  rw [div_lt_iff₀ hy2] at hq3
  obtain ⟨δ, hδ, hle⟩ := hind.exists_le_measureReal_block hX hq2' hy0 (by linarith)
  have hfreq := hind.ae_frequently_sum_sub_mem_of_not_summable (fun i ↦ (hX i).aemeasurable)
    (S := fun j ↦ Finset.range (q ^ j))
    (fun i j hij ↦ Finset.range_mono (Nat.pow_le_pow_right (by lia) hij))
    (fun _ ↦ measurableSet_Ici) fun hs ↦ by
      have h1 : Summable fun j : ℕ ↦ δ / ((j : ℝ) + 1) :=
        .of_norm_bounded_eventually_nat hs (hle.mono fun j hj ↦ by
          rwa [norm_of_nonneg (by positivity)])
      refine not_summable_one_div_natCast ((summable_nat_add_iff 1).1 ?_)
      refine (h1.mul_left δ⁻¹).congr fun j ↦ ?_
      push_cast
      field_simp
  have hXneg (i : ℕ) : HasLaw (-X i) (gaussianReal 0 1) μ := by
    simpa using gaussianReal_neg (hX i)
  have hneg := (hind.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg)
    |>.ae_eventually_sum_lt_mul_sqrt_log_log (v := 1)
      (fun i ↦ (hXneg i).hasSubgaussianMGF)
      fun i ↦ (hXneg i).integral_eq.trans integral_id_gaussianReal
  have hpow : Tendsto (fun j : ℕ ↦ q ^ j) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by lia)
  filter_upwards [hfreq, hneg] with ω h1 h2
  have h3 := hpow.eventually (h2 2 (by simp))
  have h4 : ∀ᶠ j : ℕ in atTop, 1 ≤ log ((q ^ j : ℕ) : ℝ) :=
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hpow)).eventually_ge_atTop 1
  refine (hpow.comp (tendsto_add_atTop_nat 1)).frequently
    ((h1.and_eventually (h3.and h4)).mono fun j ⟨h5, h6, h7⟩ ↦ ?_)
  set A := √(2 * (q ^ (j + 1) : ℕ) * log (log (q ^ (j + 1) : ℕ)))
  set B := √(2 * (q ^ j : ℕ) * log (log (q ^ j : ℕ)))
  have h8 : √q * B ≤ A := sqrt_mul_sqrt_log_log_le (by lia) h7
  have h9 : 2 ≤ (y - c) * √q :=
    ((div_le_iff₀' (sub_pos.2 hcy)).1 (le_sqrt_of_sq_le hq4.le))
  have h10 : 2 * B ≤ (y - c) * A :=
    calc 2 * B ≤ (y - c) * √q * B := mul_le_mul_of_nonneg_right h9 (sqrt_nonneg _)
      _ = (y - c) * (√q * B) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h8 (sub_pos.2 hcy).le
  have h11 : y * A ≤ _ := h5
  simp only [Function.comp_apply, Finset.sum_neg_distrib] at h6
  change c * A < ∑ i ∈ Finset.range (q ^ (j + 1)), X i ω
  linarith

/-- **The lower half of the law of the iterated logarithm for Gaussian variables.** For independent
standard Gaussian variables `X i`, almost surely, for every `c < 1`,
`∑ i < n, X i > c √(2 n log log n)` for infinitely many `n`. -/
theorem ae_frequently_mul_sqrt_log_log_lt_sum_gaussian (hind : iIndepFun X μ)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) μ) :
    ∀ᵐ ω ∂μ, ∀ c < 1, ∃ᶠ n : ℕ in atTop,
      c * √(2 * n * log (log n)) < ∑ i ∈ Finset.range n, X i ω := by
  have hm (m : ℕ) : (0 : ℝ) ≤ 1 - 1 / (m + 1) ∧ 1 - 1 / ((m : ℝ) + 1) < 1 :=
    ⟨sub_nonneg.2 ((div_le_one m.cast_add_one_pos).2 (by linarith [m.cast_nonneg (α := ℝ)])),
      sub_lt_self _ Nat.one_div_pos_of_nat⟩
  filter_upwards [ae_all_iff.2 fun m : ℕ ↦
    hind.ae_frequently_mul_sqrt_log_log_lt_sum_gaussian_of_lt_one hX (hm m).1 (hm m).2]
    with ω hω c hc
  obtain ⟨m, hmc⟩ := exists_nat_one_div_lt (sub_pos.2 hc)
  exact (hω m).mono fun n hn ↦
    (mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)).trans_lt hn

/-- **The law of the iterated logarithm for Gaussian variables.** For independent standard Gaussian
variables `X i`, almost surely `limsup (∑ i < n, X i) / √(2 n log log n) = 1`. -/
theorem ae_limsup_sum_gaussian_div_sqrt_log_log_eq_one (hind : iIndepFun X μ)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) μ) :
    ∀ᵐ ω ∂μ, limsup (fun n : ℕ ↦
      (∑ i ∈ Finset.range n, X i ω) / √(2 * n * log (log n))) atTop = 1 := by
  have hup := hind.ae_eventually_sum_lt_mul_sqrt_log_log (v := 1)
    (fun i ↦ (hX i).hasSubgaussianMGF)
    fun i ↦ (hX i).integral_eq.trans integral_id_gaussianReal
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < √(2 * n * log (log n)) := by
    filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 1,
      eventually_gt_atTop 0] with n h1 h2
    have := log_pos h1
    have : (0 : ℝ) < n := by exact_mod_cast h2
    simp only [Function.comp_apply] at *
    positivity
  filter_upwards [hup, hind.ae_frequently_mul_sqrt_log_log_lt_sum_gaussian hX] with ω h1 h2
  have h3 (c : ℝ) (hc : 1 < c) : ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ Finset.range n, X i ω) / √(2 * n * log (log n)) ≤ c := by
    filter_upwards [h1 c (by simpa using hc), hpos] with n h4 h5
    exact (div_le_iff₀ h5).2 h4.le
  have h4 (c : ℝ) (hc : c < 1) : ∃ᶠ n : ℕ in atTop,
      c ≤ (∑ i ∈ Finset.range n, X i ω) / √(2 * n * log (log n)) :=
    ((h2 c hc).and_eventually hpos).mono fun n ⟨h5, h6⟩ ↦ (le_div_iff₀ h6).2 h5.le
  have hbdd : IsBoundedUnder (· ≤ ·) atTop fun n : ℕ ↦
      (∑ i ∈ Finset.range n, X i ω) / √(2 * n * log (log n)) := ⟨2, h3 2 one_lt_two⟩
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_)
    (le_of_forall_lt_imp_le_of_dense fun c hc ↦ le_limsup_of_frequently_le (h4 c hc) hbdd)
  exact limsup_le_of_le (IsCoboundedUnder.of_frequently_ge (h4 0 one_pos)) (h3 c hc)

end ProbabilityTheory.iIndepFun

end

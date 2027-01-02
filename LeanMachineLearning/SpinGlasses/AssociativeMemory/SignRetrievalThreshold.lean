/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.Analysis.SpecialFunctions.Softmax.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.BinaryEntropyTanh
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.BinomialEntropy
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SoftmaxBounds
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
import LeanMachineLearning.ForMathlib.Probability.Moments.PairSecondMoment
import LeanMachineLearning.ForMathlib.Probability.PiHitting
import LeanMachineLearning.SpinGlasses.AssociativeMemory.SimultaneousRetrieval
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# Sharp threshold for retrieving all sign patterns at once

There are `N` neurons and `M = |κ|` independent patterns `ξ μ ∈ {-1, 1}^N`. The cue of pattern `ν`
is `(d ν j * ξ ν j)_j` with fixed signs `d ν j ∈ {-1, 1}`; the positions with `d ν j = -1` are the
reversed ones. A softmax memory with coupling `λ > 0` gives pattern `ν` the weight
`softmax (fun μ => λ * ∑ j, ξ μ j * (d ν j * ξ ν j)) ν`. With a fraction `ρ < 1 / 2` of reversed
signs, all patterns are retrieved at once exactly when `2 a < log 2 - H(ρ)`, where `M = exp (a N)`
and `H = Real.binEntropy`:

* `SpinGlasses.tendsto_measureReal_pi_exists_softmax_le_half_rademacher`: if
  `2 a > log 2 - H(ρ)`, then for every `λ > 0` some pattern has weight at most `1 / 2` with
  probability tending to `1`;
* `SpinGlasses.exists_tendsto_measureReal_pi_exists_softmax_le_rademacher_of_artanh_le`: if
  `2 a < log 2 - H(ρ)` and `λ ≥ artanh (1 - 2 ρ)`, then with probability tending to `1` all
  patterns have weight larger than `1 - exp (-c N)`, for some `c > 0`;
* `SpinGlasses.exists_tendsto_measureReal_pi_exists_softmax_le_rademacher_of_lt_binEntropy`: the
  same for all large `λ`, including `ρ = 0`.

For the first statement, let `k = ⌊ρ N⌋`. The pattern `ξ μ` differs from the cue of `ξ ν` in
exactly `k` places with probability `p = C(N, k) / 2 ^ N`, and this remains true when one of the
two patterns is fixed. Hence these events are pairwise uncorrelated when they share one index, and
`ProbabilityTheory.tendsto_measureReal_pi_exists_pair_mem` gives such a pair as soon as
`M² p → ∞`. The score of `ξ μ` is then `N - 2 k`, at least the score of `ξ ν`.

## References

* M. Demircigil, J. Heusel, M. Löwe, S. Upgang and F. Vermet, *On a model of associative memory
  with huge storage capacity*, J. Stat. Phys. 168 (2017), 288--299 (retrieval below the threshold,
  for the sign update).
* C. Lucibello and M. Mézard, *Exponential capacity of dense associative memories*, Phys. Rev.
  Lett. 132 (2024), 077301.

The failure of retrieval above `(log 2 - H(ρ)) / 2` is not taken from a source.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Real TauCeti TauCeti.Probability
open scoped Topology

namespace SpinGlasses

section Pairs

variable {ι : Type*} [Fintype ι]

/-- For a fixed sign vector `σ`, a uniform sign vector `y` satisfies `y j * σ j = -1` at exactly
`k` places with probability `C(N, k) / 2 ^ N`. -/
private theorem measureReal_pi_ncard_mul_eq_neg_one {σ : ι → ℝ} (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    {k : ℕ} (hk : k ≤ Fintype.card ι) :
    (Measure.pi fun _ : ι => rademacherMeasure).real
        {y | {j | y j * σ j ∈ ({-1} : Set ℝ)}.ncard = k} =
      (Fintype.card ι).choose k / 2 ^ Fintype.card ι := by
  have h := congrArg ENNReal.toReal
    ((measurePreserving_mul_pi_rademacherMeasure hσ).measure_preimage
      (measurableSet_ncard_mem_eq (measurableSet_singleton (-1)) k).nullMeasurableSet)
  have hhalf : rademacherMeasure.real {-1} = 1 / 2 := by
    rw [measureReal_def, rademacherMeasure_apply]
    norm_num
  refine h.trans ((measureReal_pi_ncard_mem_eq _ (measurableSet_singleton (-1)) k).trans ?_)
  rw [hhalf, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_assoc, ← pow_add, Nat.add_sub_of_le hk,
    one_div_pow, mul_one_div]

/-- If two sign vectors satisfy `y j * σ j = -1` at exactly `k` places, then their inner product
is `N - 2 k`. -/
private theorem sum_mul_eq_sub_two_mul_ncard {y σ : ι → ℝ} (hy : ∀ j, y j = 1 ∨ y j = -1)
    (hσ : ∀ j, σ j = 1 ∨ σ j = -1) :
    ∑ j, y j * σ j = Fintype.card ι - 2 * ({j | y j * σ j ∈ ({-1} : Set ℝ)}.ncard : ℝ) := by
  classical
  have h (j : ι) : y j * σ j = 1 - 2 * if y j * σ j = -1 then 1 else 0 := by
    rcases hy j with h1 | h1 <;> rcases hσ j with h2 | h2 <;> norm_num [h1, h2]
  rw [sum_congr rfl fun j _ => h j, sum_sub_distrib, ← mul_sum, sum_boole,
    Set.ncard_eq_toFinset_card']
  simp

/-- **Some pattern lies at distance `k` from the cue of another one.** For `M = |κ n|` independent
uniform sign vectors in dimension `N` and fixed signs `d`, if `M² C(N, k) / 2 ^ N → ∞`, then with
probability tending to `1` there are `ν ≠ μ` such that `ξ μ` and the cue `(d ν j * ξ ν j)_j` differ
in exactly `k` places. -/
private theorem tendsto_measureReal_pi_exists_ncard_eq {β : Type*} {l : Filter β} {κ ι : β → Type*}
    [∀ n, Fintype (κ n)] [∀ n, Fintype (ι n)] {k : β → ℕ} (hk : ∀ n, k n ≤ Fintype.card (ι n))
    {d : ∀ n, κ n → ι n → ℝ} (hd : ∀ n ν j, d n ν j = 1 ∨ d n ν j = -1)
    (hM : Tendsto (fun n => (Fintype.card (κ n) : ℝ) ^ 2 *
      ((Fintype.card (ι n)).choose (k n) / 2 ^ Fintype.card (ι n))) l atTop) :
    Tendsto (fun n => (Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => rademacherMeasure).real
      {ξ | ∃ ν μ, ν ≠ μ ∧ {j | ξ μ j * (d n ν j * ξ ν j) ∈ ({-1} : Set ℝ)}.ncard = k n})
      l (𝓝 1) := by
  set p := fun n => ((Fintype.card (ι n)).choose (k n) : ℝ) / 2 ^ Fintype.card (ι n)
  have hp (n) : 0 < p n := div_pos (Nat.cast_pos.2 (Nat.choose_pos (hk n))) (by positivity)
  have hmul {x y : ℝ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) : x * y = 1 ∨ x * y = -1 := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
  let S (n) (ν : κ n) : Set ((ι n → ℝ) × (ι n → ℝ)) :=
    {z | {j | z.2 j * (d n ν j * z.1 j) ∈ ({-1} : Set ℝ)}.ncard = k n}
  have hS (n ν) : MeasurableSet (S n ν) :=
    measurableSet_preimage (f := fun (z : (ι n → ℝ) × (ι n → ℝ)) j => z.2 j * (d n ν j * z.1 j))
      (by fun_prop) (measurableSet_ncard_mem_eq (measurableSet_singleton (-1)) (k n))
  have hrow (n ν) : ∀ᵐ x ∂(Measure.pi fun _ : ι n => rademacherMeasure),
      (Measure.pi fun _ : ι n => rademacherMeasure).real (Prod.mk x ⁻¹' S n ν) = p n := by
    filter_upwards [ae_eq_one_or_eq_neg_one_pi_rademacherMeasure] with x hx
    exact measureReal_pi_ncard_mul_eq_neg_one (fun j => hmul (hd n ν j) (hx j)) (hk n)
  have hcol (n ν) : ∀ᵐ y ∂(Measure.pi fun _ : ι n => rademacherMeasure),
      (Measure.pi fun _ : ι n => rademacherMeasure).real ((·, y) ⁻¹' S n ν) = p n := by
    filter_upwards [ae_eq_one_or_eq_neg_one_pi_rademacherMeasure] with y hy
    refine Eq.trans ?_
      (measureReal_pi_ncard_mul_eq_neg_one (fun j => hmul (hd n ν j) (hy j)) (hk n))
    congr 1
    ext x
    simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, mul_left_comm (y _), mul_comm (y _),
      mul_left_comm (x _)]
  refine tendsto_measureReal_pi_exists_pair_mem hS (p := p) (q := fun n => p n ^ 2) ?_ ?_ ?_ hM ?_
  · intro n ν
    rw [← integral_measureReal_prodMk_left (hS n ν) (measure_ne_top _ _),
      integral_congr_ae (hrow n ν)]
    simp
  · intro n ν
    rw [integral_congr_ae ((hrow n ν).mono fun x hx => congrArg (· ^ 2) hx)]
    simp
  · intro n ν ν' _
    rw [integral_congr_ae ((hcol n ν).mp ((hcol n ν').mono fun x h1 h2 => congrArg₂ (· * ·) h2 h1))]
    simp [sq]
  · have hinv : Tendsto (fun n => (Fintype.card (κ n) : ℝ)) l atTop := by
      refine (tendsto_sqrt_atTop.comp (tendsto_atTop_mono (fun n => ?_) hM)).congr
        fun n => sqrt_sq (Nat.cast_nonneg _)
      refine mul_le_of_le_one_right (sq_nonneg _) (div_le_one_of_le₀ ?_ (by positivity))
      exact_mod_cast Nat.choose_le_two_pow _ _
    refine hinv.inv_tendsto_atTop.congr fun n => ?_
    rw [Pi.inv_apply, mul_comm, ← div_div, div_self (pow_pos (hp n) 2).ne', one_div]

end Pairs

section Threshold

/-- For `k = ⌊ρ N⌋` with `0 ≤ ρ ≤ 1`, and for `M ≥ exp (a N)` with `log 2 - H(ρ) < 2 a`, the
expected number of pairs `M² C(N, k) / 2 ^ N` tends to infinity. -/
private theorem tendsto_sq_mul_choose_floor_div {β : Type*} {l : Filter β} {N : β → ℕ} {M : β → ℝ}
    (hN : Tendsto N l atTop) {a ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hM : ∀ᶠ n in l, exp (a * N n) ≤ M n) (ha : log 2 - binEntropy ρ < 2 * a) :
    Tendsto (fun n => M n ^ 2 * ((N n).choose ⌊ρ * N n⌋₊ / 2 ^ N n)) l atTop := by
  have hNr : Tendsto (fun n => (N n : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have hk (n) : ⌊ρ * N n⌋₊ ≤ N n :=
    Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hρ.2)
  have hlim := ((Nat.tendsto_log_choose_div hN hk
    ((tendsto_nat_floor_mul_div_atTop hρ.1).comp hNr)).sub_const (log 2)).const_add (2 * a)
  refine tendsto_atTop_mono' l ?_
    (tendsto_exp_atTop.comp (hNr.atTop_mul_pos (by linarith) hlim))
  filter_upwards [hM, hN.eventually_gt_atTop 0] with n hMn hn
  have hn' : (N n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hch : (0 : ℝ) < (N n).choose ⌊ρ * N n⌋₊ := Nat.cast_pos.2 (Nat.choose_pos (hk n))
  have he : (N n : ℝ) * (2 * a + (log ((N n).choose ⌊ρ * N n⌋₊) / N n - log 2)) =
      2 * (a * N n) + (log ((N n).choose ⌊ρ * N n⌋₊) - N n * log 2) := by field_simp
  calc exp (N n * (2 * a + (log ((N n).choose ⌊ρ * N n⌋₊) / N n - log 2)))
      = exp (a * N n) ^ 2 * ((N n).choose ⌊ρ * N n⌋₊ / 2 ^ N n) := by
        rw [he, exp_add, exp_sub, exp_log hch, exp_natCast_mul, exp_log two_pos,
          ← Nat.cast_ofNat (R := ℝ) (n := 2), exp_natCast_mul]
    _ ≤ _ := by gcongr

/-- **Failure of retrieval above the threshold, for uniform sign patterns.** There are
`N = |ι n|` neurons and `M = |κ n|` independent uniform sign patterns, with `M ≥ exp (a N)`
eventually. The cue of pattern `ν` is `(d n ν j * ξ ν j)_j`, where at least `⌊ρ N⌋` of the signs
`d n ν j` are `-1` (this is the hypothesis `∑ j, d n ν j ≤ N - 2 ⌊ρ N⌋`). If
`2 a > log 2 - H(ρ)`, then for every `λ > 0` some pattern has softmax weight at most `1 / 2` with
probability tending to `1`. -/
theorem tendsto_measureReal_pi_exists_softmax_le_half_rademacher {β : Type*} {l : Filter β}
    {κ ι : β → Type*} [∀ n, Fintype (κ n)] [∀ n, Fintype (ι n)]
    (hN : Tendsto (fun n => Fintype.card (ι n)) l atTop) {a ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hκ : ∀ᶠ n in l, exp (a * Fintype.card (ι n)) ≤ Fintype.card (κ n))
    (ha : log 2 - binEntropy ρ < 2 * a)
    {d : ∀ n, κ n → ι n → ℝ} (hd : ∀ n ν j, d n ν j = 1 ∨ d n ν j = -1)
    (hflip : ∀ n ν, ∑ j, d n ν j ≤ (Fintype.card (ι n) : ℝ) - 2 * ⌊ρ * Fintype.card (ι n)⌋₊)
    {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun n =>
      (Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => rademacherMeasure).real
        {ξ | ∃ ν, softmax (fun μ => lam * ∑ j, ξ μ j * (d n ν j * ξ ν j)) ν ≤ 1 / 2})
      l (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_measureReal_pi_exists_ncard_eq
    (fun n => Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hρ.2)) hd
    (tendsto_sq_mul_choose_floor_div hN hρ hκ ha)) tendsto_const_nhds (fun n => ?_)
    fun n => measureReal_le_one
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  have hae : ∀ᵐ ξ ∂(Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => rademacherMeasure),
      ∀ ν j, ξ ν j = 1 ∨ ξ ν j = -1 :=
    Measure.ae_pi_of_ae fun _ => ae_eq_one_or_eq_neg_one_pi_rademacherMeasure
  filter_upwards [hae] with ξ hξ ⟨ν, μ, hne, hcard⟩
  refine ⟨ν, softmax_le_half_of_le hne (mul_le_mul_of_nonneg_left ?_ hlam.le)⟩
  have hcue (j) : d n ν j * ξ ν j = 1 ∨ d n ν j * ξ ν j = -1 := by
    rcases hd n ν j with h | h <;> rcases hξ ν j with h' | h' <;> norm_num [h, h']
  rw [sum_mul_eq_sub_two_mul_ncard (hξ μ) hcue, hcard]
  refine (sum_congr rfl fun j _ => ?_).trans_le (hflip n ν)
  rcases hξ ν j with h | h <;> simp [h]

/-- Retrieval of all sign patterns below the exponent `θ m - log cosh θ`, where `m` is a lower bound
for the overlap per neuron between a cue and its pattern: the case where every pattern is queried,
and where the number of patterns is at most `exp (a N)` for a possibly negative `a`. -/
private theorem exists_tendsto_measureReal_pi_exists_softmax_le_rademacher_of_lt_sub_log_cosh
    {β : Type*} {l : Filter β} {κ ι : β → Type*} [∀ n, Fintype (κ n)] [∀ n, Fintype (ι n)]
    (hN : Tendsto (fun n => Fintype.card (ι n)) l atTop) {a m θ lam : ℝ}
    (hκ : ∀ᶠ n in l, (Fintype.card (κ n) : ℝ) ≤ exp (a * Fintype.card (ι n)))
    {d : ∀ n, κ n → ι n → ℝ} (hd : ∀ n ν j, d n ν j = 1 ∨ d n ν j = -1)
    (hm : ∀ n ν, m * Fintype.card (ι n) ≤ ∑ j, d n ν j) (hθ : θ ∈ Set.Ioc 0 lam)
    (h0 : 0 < θ * m - log (cosh θ)) (ha : 2 * a < θ * m - log (cosh θ)) :
    ∃ c > 0, Tendsto (fun n =>
      (Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => rademacherMeasure).real
        {ξ | ∃ ν, softmax (fun μ => lam * ∑ j, ξ μ j * (d n ν j * ξ ν j)) ν ≤
          1 - exp (-(c * Fintype.card (ι n)))}) l (𝓝 0) := by
  have hκ' : ∀ᶠ n in l, (Fintype.card (κ n) : ℝ) ≤ exp (max a 0 * Fintype.card (ι n)) :=
    hκ.mono fun n h => h.trans (by gcongr; exact le_max_left a 0)
  have hmax : 2 * max a 0 < θ * m - log (cosh θ) := by
    rcases max_cases a 0 with h | h <;> linarith
  simpa using exists_tendsto_measureReal_pi_exists_softmax_le_rademacher hN (fun _ => univ)
    (by simpa using hκ') hκ' hd (fun n ν _ => hm n ν) hθ.1.le hθ (by linarith)
    (by linarith [le_max_right a 0])

/-- **Retrieval below the threshold, for uniform sign patterns and an explicit coupling.** Let
`0 < ρ < 1 / 2` and `M ≤ exp (a N)` eventually, with `2 a < log 2 - H(ρ)`. If each cue has overlap
at least `(1 - 2 ρ) N` with its pattern and `λ ≥ artanh (1 - 2 ρ)`, then with probability tending
to `1` all patterns have softmax weight larger than `1 - exp (-c N)`, for some `c > 0`. -/
theorem exists_tendsto_measureReal_pi_exists_softmax_le_rademacher_of_artanh_le
    {β : Type*} {l : Filter β} {κ ι : β → Type*} [∀ n, Fintype (κ n)] [∀ n, Fintype (ι n)]
    (hN : Tendsto (fun n => Fintype.card (ι n)) l atTop) {a ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hκ : ∀ᶠ n in l, (Fintype.card (κ n) : ℝ) ≤ exp (a * Fintype.card (ι n)))
    (ha : 2 * a < log 2 - binEntropy ρ)
    {d : ∀ n, κ n → ι n → ℝ} (hd : ∀ n ν j, d n ν j = 1 ∨ d n ν j = -1)
    (hm : ∀ n ν, (1 - 2 * ρ) * Fintype.card (ι n) ≤ ∑ j, d n ν j)
    {lam : ℝ} (hlam : artanh (1 - 2 * ρ) ≤ lam) :
    ∃ c > 0, Tendsto (fun n =>
      (Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => rademacherMeasure).real
        {ξ | ∃ ν, softmax (fun μ => lam * ∑ j, ξ μ j * (d n ν j * ξ ν j)) ν ≤
          1 - exp (-(c * Fintype.card (ι n)))}) l (𝓝 0) := by
  have hm0 : 1 - 2 * ρ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
  have h := log_two_sub_binEntropy_tanh (artanh (1 - 2 * ρ))
  rw [tanh_artanh ⟨by linarith [hm0.1], hm0.2⟩,
    show (1 + (1 - 2 * ρ)) / 2 = 1 - ρ by ring, binEntropy_one_sub] at h
  exact exists_tendsto_measureReal_pi_exists_softmax_le_rademacher_of_lt_sub_log_cosh hN hκ hd hm
    ⟨artanh_pos hm0, hlam⟩
    (h ▸ sub_pos.2 (binEntropy_lt_log_two.2 (by linarith [hρ.2] : ρ < 2⁻¹).ne)) (h ▸ ha)

/-- **Retrieval below the threshold, for uniform sign patterns and a large coupling.** Let
`0 ≤ ρ < 1 / 2` and `M ≤ exp (a N)` eventually, with `2 a < log 2 - H(ρ)`. There is `λ₀ > 0` such
that for every `λ ≥ λ₀`, if each cue has overlap at least `(1 - 2 ρ) N` with its pattern, then with
probability tending to `1` all patterns have softmax weight larger than `1 - exp (-c N)`, for some
`c > 0`. -/
theorem exists_tendsto_measureReal_pi_exists_softmax_le_rademacher_of_lt_binEntropy
    {β : Type*} {l : Filter β} {κ ι : β → Type*} [∀ n, Fintype (κ n)] [∀ n, Fintype (ι n)]
    (hN : Tendsto (fun n => Fintype.card (ι n)) l atTop) {a ρ : ℝ}
    (hρ : ρ ∈ Set.Ico (0 : ℝ) (1 / 2))
    (hκ : ∀ᶠ n in l, (Fintype.card (κ n) : ℝ) ≤ exp (a * Fintype.card (ι n)))
    (ha : 2 * a < log 2 - binEntropy ρ)
    {d : ∀ n, κ n → ι n → ℝ} (hd : ∀ n ν j, d n ν j = 1 ∨ d n ν j = -1)
    (hm : ∀ n ν, (1 - 2 * ρ) * Fintype.card (ι n) ≤ ∑ j, d n ν j) :
    ∃ lam₀ > 0, ∀ lam ≥ lam₀, ∃ c > 0, Tendsto (fun n =>
      (Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => rademacherMeasure).real
        {ξ | ∃ ν, softmax (fun μ => lam * ∑ j, ξ μ j * (d n ν j * ξ ν j)) ν ≤
          1 - exp (-(c * Fintype.card (ι n)))}) l (𝓝 0) := by
  have h0 : 0 < log 2 - binEntropy ρ :=
    sub_pos.2 (binEntropy_lt_log_two.2 (by linarith [hρ.2] : ρ < 2⁻¹).ne)
  obtain ⟨θ, hθ0, hθ⟩ := exists_nonneg_lt_mul_sub_log_cosh (t := 1 - 2 * ρ) (a := max (2 * a) 0)
    (by linarith [hρ.2]) (by linarith [hρ.1]) (by
      rw [show (1 + (1 - 2 * ρ)) / 2 = 1 - ρ by ring, binEntropy_one_sub]
      exact max_lt ha h0)
  have hθ1 := (le_max_right _ _).trans_lt hθ
  have hθpos : 0 < θ := hθ0.lt_of_ne (by rintro rfl; simp at hθ1)
  exact ⟨θ, hθpos, fun lam hlam =>
    exists_tendsto_measureReal_pi_exists_softmax_le_rademacher_of_lt_sub_log_cosh hN hκ hd hm
      ⟨hθpos, hlam⟩ hθ1 ((le_max_left _ _).trans_lt hθ)⟩

end Threshold

end SpinGlasses

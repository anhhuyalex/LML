/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.Softmax.Basic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SoftmaxBounds
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.DominatingInnerProduct
import LeanMachineLearning.ForMathlib.Probability.Moments.PairSecondMoment

/-!
# Sharp threshold for retrieving all Gaussian patterns at once

There are `N` neurons and `M = |κ|` independent standard Gaussian patterns `ξ μ ∈ ℝ^N`, and each
pattern is its own query. A softmax memory with coupling `λ > 0` gives pattern `ν` the weight
`softmax (fun μ => λ * ∑ j, ξ μ j * ξ ν j) ν`.

* `SpinGlasses.tendsto_measureReal_pi_exists_softmax_le_half_gaussian`: if `M ≥ exp (a N)`
  eventually with `a > log 2 / 4`, then for every `λ > 0` some pattern has weight at most `1 / 2`
  with probability tending to `1`.

With `SpinGlasses.exists_tendsto_measureReal_pi_exists_softmax_le_gaussian_of_one_le`, which
retrieves all patterns when `a < log 2 / 4` and `λ ≥ 1`, the threshold for `λ ≥ 1` is exactly
`log 2 / 4`.

## Proof

Count the pairs `ν ≠ μ` with `ξ ν ⬝ᵥ ξ ν ≤ ξ ν ⬝ᵥ ξ μ`. The following estimates hold up to
constants and for every `s > 0`, see `ForMathlib/Probability/Distributions/Gaussian/
DominatingInnerProduct.lean`:

* one pair satisfies the inequality with probability `p ≥ (2 + s) ^ (-N / 2)`, so the mean number
  `M² p` tends to infinity when `log (2 + s) < 4 a`;
* two pairs with a common index both satisfy it with probability `q ≤ 3 ^ (-N / 2)`, so their
  contribution `q / (M p²)` to the relative variance tends to `0` when
  `log (2 + s) < a + log 3 / 2`.

For `a > log 2 / 4` both conditions hold for small `s`. The second one holds at `s = 0` because
`log 2 < log 2 / 4 + log 3 / 2`, which is the inequality `2 ^ 3 < 3 ^ 2`.

The statement is not taken from a source.
-/

public section

open MeasureTheory ProbabilityTheory Filter Real TauCeti Matrix
open scoped Topology

namespace SpinGlasses

/-- For `a > log 2 / 4` there is `s > 0` with `log (2 + s) < 4 a` and
`log (2 + s) < a + log 3 / 2`. -/
private theorem exists_pos_log_two_add_lt {a : ℝ} (ha : log 2 / 4 < a) :
    ∃ s > 0, log (2 + s) < 4 * a ∧ log (2 + s) < a + log 3 / 2 := by
  have h89 : 3 * log 2 < 2 * log 3 := by
    have h := log_lt_log (by norm_num) (show (2 : ℝ) ^ 3 < 3 ^ 2 by norm_num)
    rw [log_pow, log_pow] at h
    exact_mod_cast h
  have hlim : Tendsto (fun s : ℝ => log (2 + s)) (𝓝[>] 0) (𝓝 (log 2)) := by
    have h : ContinuousAt (fun s : ℝ => log (2 + s)) 0 :=
      (continuousAt_const.add continuousAt_id).log (by norm_num)
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, h1, h2⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and
    ((hlim.eventually_lt_const (show log 2 < 4 * a by linarith)).and
      (hlim.eventually_lt_const (show log 2 < a + log 3 / 2 by linarith)))).exists
  exact ⟨s, hs, h1, h2⟩

/-- `√b⁻¹ ^ N = exp (-(log b / 2) N)` for `b > 0`. -/
private theorem inv_sqrt_pow_eq_exp {b : ℝ} (hb : 0 < b) (N : ℕ) :
    (√b)⁻¹ ^ N = exp (-(log b / 2) * N) := by
  rw [mul_comm, exp_natCast_mul, exp_neg, exp_half, exp_log hb]

/-- **Failure of retrieval above the threshold, for Gaussian patterns.** There are `N = |ι n|`
neurons and `M = |κ n|` independent standard Gaussian patterns, with `M ≥ exp (a N)` eventually. If
`a > log 2 / 4`, then for every `λ > 0` some pattern has softmax weight at most `1 / 2` with
probability tending to `1`. -/
theorem tendsto_measureReal_pi_exists_softmax_le_half_gaussian {β : Type*} {l : Filter β}
    {κ ι : β → Type*} [∀ n, Fintype (κ n)] [∀ n, Fintype (ι n)]
    (hN : Tendsto (fun n => Fintype.card (ι n)) l atTop) {a : ℝ}
    (hκ : ∀ᶠ n in l, exp (a * Fintype.card (ι n)) ≤ Fintype.card (κ n))
    (ha : log 2 / 4 < a) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun n =>
      (Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => gaussianReal 0 1).real
        {ξ | ∃ ν, softmax (fun μ => lam * ∑ j, ξ μ j * ξ ν j) ν ≤ 1 / 2})
      l (𝓝 1) := by
  obtain ⟨s, hs, hs1, hs2⟩ := exists_pos_log_two_add_lt ha
  obtain ⟨c, hc, hp⟩ := exists_mul_le_measureReal_dotProduct_self_le_dotProduct hs
  have h2s : 0 < 2 + s := by linarith
  have hNr : Tendsto (fun n => (Fintype.card (ι n) : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have h := tendsto_measureReal_pi_exists_pair_mem (l := l) (κ := κ)
    (Q := fun n => Measure.pi fun _ : ι n => gaussianReal 0 1)
    (S := fun n _ => {z | z.1 ⬝ᵥ z.1 ≤ z.1 ⬝ᵥ z.2}) (q := fun n => (√3)⁻¹ ^ Fintype.card (ι n))
    (fun n _ => measurableSet_le (by fun_prop) (by fun_prop)) (fun n _ => rfl)
    (fun n _ => integral_sq_measureReal_dotProduct_self_le_dotProduct_le)
    (fun n _ _ _ => by
      simp only [← sq]
      exact integral_sq_measureReal_setOf_dotProduct_self_le_dotProduct_le) ?_ ?_
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
      (fun n => measureReal_mono ?_) fun n => measureReal_le_one
    rintro ξ ⟨ν, μ, hne, hle⟩
    refine ⟨ν, softmax_le_half_of_le hne (mul_le_mul_of_nonneg_left ?_ hlam.le)⟩
    exact hle.trans_eq (dotProduct_comm _ _)
  · refine tendsto_atTop_mono' l ?_ ((tendsto_exp_atTop.comp
      (hNr.const_mul_atTop (show 0 < 2 * a - log (2 + s) / 2 by linarith))).const_mul_atTop hc)
    filter_upwards [hκ] with n hn
    refine le_trans (le_of_eq ?_) (mul_le_mul (pow_le_pow_left₀ (exp_pos _).le hn 2) (hp (ι n))
      (by positivity) (sq_nonneg _))
    rw [inv_sqrt_pow_eq_exp h2s, ← exp_nsmul, mul_left_comm, ← exp_add]
    simp only [Function.comp_apply, nsmul_eq_mul]
    push_cast
    ring_nf
  · refine squeeze_zero' (.of_forall fun n => by positivity) ?_
      (by simpa using ((tendsto_exp_neg_atTop_nhds_zero.comp (hNr.const_mul_atTop
        (show 0 < a + log 3 / 2 - log (2 + s) by linarith))).const_mul ((c ^ 2)⁻¹)))
    filter_upwards [hκ] with n hn
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul hn
      (pow_le_pow_left₀ (by positivity) (hp (ι n)) 2) (by positivity) (by positivity))).trans_eq ?_
    rw [inv_sqrt_pow_eq_exp h2s, inv_sqrt_pow_eq_exp (by norm_num), mul_pow, ← exp_nsmul,
      mul_left_comm, ← exp_add, ← div_div, div_right_comm, ← exp_sub, div_eq_inv_mul]
    simp only [nsmul_eq_mul]
    push_cast
    ring_nf

end SpinGlasses

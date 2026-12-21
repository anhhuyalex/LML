/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The growth rate of a multinomial coefficient is the entropy of the frequencies

## Main results

* `Real.tendsto_log_factorial_sub_div`: `log n! = n log n - n + o(n)`;
* `Real.tendsto_log_factorial_sub_sum_div`: if `∑ t, n M t = M` and `n M t / M → b t > 0`, then
  `(log M! - ∑ t, log (n M t)!) / M → ∑ t, -b t log (b t)`;
* `Real.tendsto_log_multinomial_div`: the same for `log (Nat.multinomial s (n M)) / M`.
-/

@[expose] public section

open Filter Finset
open scoped Nat Topology

namespace Real

/-- **Stirling's formula at first order**: `log n! = n log n - n + o(n)`. -/
theorem tendsto_log_factorial_sub_div :
    Tendsto (fun n : ℕ => (log n ! - (n * log n - n)) / n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => log (Stirling.stirlingSeq n) / n) atTop (𝓝 0) := by
    have h := (continuousAt_log (by positivity : √π ≠ 0)).tendsto.comp
      Stirling.tendsto_stirlingSeq_sqrt_pi
    exact h.div_atTop tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ => log 2 / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have h := h1.add ((h3.add h2).div_const 2)
  rw [add_zero, zero_div, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [Stirling.log_stirlingSeq_formula, log_mul two_ne_zero hn', log_div hn' (exp_pos _).ne',
    log_exp]
  field_simp
  ring

/-- **The growth rate of a multinomial coefficient is the entropy**: if `∑ t, n M t = M` and
`n M t / M → b t > 0`, then `(log M! - ∑ t, log (n M t)!) / M → ∑ t, -b t log (b t)`. -/
theorem tendsto_log_factorial_sub_sum_div {β : Type*} {s : Finset β} {n : ℕ → β → ℕ} {b : β → ℝ}
    (hb : ∀ t ∈ s, 0 < b t) (hsum : ∀ᶠ M in atTop, ∑ t ∈ s, n M t = M)
    (h : ∀ t ∈ s, Tendsto (fun M => (n M t : ℝ) / M) atTop (𝓝 (b t))) :
    Tendsto (fun M : ℕ => (log M ! - ∑ t ∈ s, log (n M t)!) / M) atTop
      (𝓝 (∑ t ∈ s, negMulLog (b t))) := by
  set err : ℕ → ℝ := fun n => log n ! - (n * log n - n) with herr
  have hntop : ∀ t ∈ s, Tendsto (fun M => n M t) atTop atTop := fun t ht => by
    refine tendsto_natCast_atTop_iff.1 (((h t ht).pos_mul_atTop (hb t ht)
      tendsto_natCast_atTop_atTop).congr' ?_)
    filter_upwards [eventually_ne_atTop 0] with M hM
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hM)
  have herrn : ∀ t ∈ s, Tendsto (fun M => err (n M t) / M) atTop (𝓝 0) := fun t ht => by
    have h' := (tendsto_log_factorial_sub_div.comp (hntop t ht)).mul (h t ht)
    rw [zero_mul] at h'
    refine h'.congr' ?_
    filter_upwards [(hntop t ht).eventually_ne_atTop 0] with M hM
    exact div_mul_div_cancel₀ (Nat.cast_ne_zero.2 hM)
  have hlim := (tendsto_log_factorial_sub_div.sub (tendsto_finsetSum s herrn)).add
    (tendsto_finsetSum s fun t ht => (continuous_negMulLog.tendsto _).comp (h t ht))
  rw [Finset.sum_const_zero, sub_zero, zero_add] at hlim
  refine hlim.congr' ?_
  have hpos : ∀ᶠ M in atTop, ∀ t ∈ s, n M t ≠ 0 :=
    (eventually_all_finset s).2 fun t ht => (hntop t ht).eventually_ne_atTop 0
  filter_upwards [hsum, hpos, eventually_ne_atTop 0] with M hM hMpos hM0
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM0
  have hcast : ∑ t ∈ s, (n M t : ℝ) = M := by exact_mod_cast hM
  have hent : ∑ t ∈ s, negMulLog ((n M t : ℝ) / M) =
      (M * log M - ∑ t ∈ s, (n M t : ℝ) * log (n M t)) / M := by
    have ht : ∀ t ∈ s, negMulLog ((n M t : ℝ) / M) =
        ((n M t : ℝ) * log M - (n M t : ℝ) * log (n M t)) / M := fun t ht => by
      rw [negMulLog, log_div (Nat.cast_ne_zero.2 (hMpos t ht)) hM']
      ring
    rw [sum_congr rfl ht, ← sum_div, sum_sub_distrib, ← sum_mul, hcast]
  simp only [Function.comp_def]
  rw [hent, ← sum_div, ← sub_div, ← add_div]
  congr 1
  simp only [herr, sum_sub_distrib]
  rw [hcast]
  ring

/-- **The exponential growth rate of multinomial coefficients**: if `∑ t, n M t = M` and
`n M t / M → b t > 0`, then `log (Nat.multinomial s (n M)) / M → ∑ t, -b t log (b t)`. -/
theorem tendsto_log_multinomial_div {β : Type*} {s : Finset β} {n : ℕ → β → ℕ} {b : β → ℝ}
    (hb : ∀ t ∈ s, 0 < b t) (hsum : ∀ᶠ M in atTop, ∑ t ∈ s, n M t = M)
    (h : ∀ t ∈ s, Tendsto (fun M => (n M t : ℝ) / M) atTop (𝓝 (b t))) :
    Tendsto (fun M : ℕ => log (Nat.multinomial s (n M)) / M) atTop
      (𝓝 (∑ t ∈ s, negMulLog (b t))) := by
  refine (tendsto_log_factorial_sub_sum_div hb hsum h).congr' ?_
  filter_upwards [hsum] with M hM
  have h := congrArg (fun k : ℕ => log k) (Nat.multinomial_spec s (n M))
  simp only [hM, Nat.cast_mul, Nat.cast_prod] at h
  rw [log_mul (prod_pos fun t _ => Nat.cast_pos.2 (Nat.factorial_pos _)).ne'
    (Nat.cast_pos.2 (Nat.multinomial_pos _ _)).ne',
    log_prod fun t _ => (Nat.cast_pos.2 (Nat.factorial_pos _)).ne'] at h
  rw [← h, add_sub_cancel_left]

end Real

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Combinatorics.Tribes
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.OneAddPow
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The critical window of the tribes function

Consider `k` tribes with `ℓ` members each and the family of the sets which contain a whole tribe,
`ProbabilityTheory.tribes`. If `ℓ → ∞` and `k / 2 ^ ℓ → r > 0`, then the probability of the family
at the parameter `p = (1 + c / ℓ) / 2` tends to `1 - exp (-r e ^ c)`. So the critical parameter
tends to `1 / 2`, and the width of the critical window is of the order `1 / ℓ`, that is, of the
order `1 / log n` for the number `n = k ℓ` of points. The Friedgut–Kalai bound for families
invariant under a transitive family of permutations is therefore sharp.

If `ℓ - (log₂ n - log₂ (log n)) → 0`, then `k / 2 ^ ℓ → log 2`, so that the limit is
`1 - 2 ^ (-e ^ c)`. If `ℓ` is this number rounded up to an integer, `k / 2 ^ ℓ` need not converge to
`log 2`: for `k = 2 ^ (ℓ - 1)` the limit at `p = 1 / 2` is `1 - e ^ (-1 / 2)`, not `1 / 2`. The
critical parameter still tends to `1 / 2`.

## Main results

* `ProbabilityTheory.tendsto_setBernoulli_real_tribes`: the limit in the critical window.
* `ProbabilityTheory.tendsto_card_mul_two_mul_sub_one_of_tribes`,
  `ProbabilityTheory.tendsto_card_mul_sub_of_tribes`: the position and the width of the window.
* `ProbabilityTheory.tendsto_half_of_tribes`: the critical parameter tends to `1 / 2`.
* `ProbabilityTheory.tendsto_card_div_two_pow_of_logb`,
  `ProbabilityTheory.tendsto_setBernoulli_real_tribes_logb`: the choice of `ℓ` in terms of `n`.
* `ProbabilityTheory.eventually_ceil_logb_eq_and_tendsto_tribes`: the counterexample for the
  number rounded up.
* `ProbabilityTheory.tendsto_sum_pivotalSet_tribes_div`: the sum of the influences is of the order
  `log n`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problems 8.9 and
  8.10(c).
-/

public section

open Filter Finset MeasureTheory unitInterval
open scoped Topology

namespace ProbabilityTheory

section Bounds

variable {κ ν : Type*} [Fintype κ] [Fintype ν]

/-- The expected number of the unanimous tribes bounds the probability of a unanimous tribe. -/
theorem setBernoulli_real_tribes_le (p : I) :
    setBer(Set.univ, p).real (tribes κ ν) ≤ Fintype.card κ * (p : ℝ) ^ Fintype.card ν := by
  have hx1 : (p : ℝ) ^ Fintype.card ν ≤ 1 := pow_le_one₀ p.property.1 p.property.2
  have h := one_add_mul_le_pow (a := -(p : ℝ) ^ Fintype.card ν) (by linarith) (Fintype.card κ)
  rw [setBernoulli_real_tribes, sub_eq_add_neg 1 ((p : ℝ) ^ _)]
  linarith

/-- If the probability of a unanimous tribe is at most `1 - δ`, the expected number of the
unanimous tribes is at most `log (1 / δ)`. -/
theorem card_mul_pow_le_of_setBernoulli_real_tribes_le {p : I} {δ : ℝ} (hδ : 0 < δ)
    (h : setBer(Set.univ, p).real (tribes κ ν) ≤ 1 - δ) :
    Fintype.card κ * (p : ℝ) ^ Fintype.card ν ≤ -Real.log δ := by
  have hx1 : (p : ℝ) ^ Fintype.card ν ≤ 1 := pow_le_one₀ p.property.1 p.property.2
  have h1 : δ ≤ Real.exp (-(Fintype.card κ * (p : ℝ) ^ Fintype.card ν)) := by
    rw [setBernoulli_real_tribes] at h
    rw [← mul_neg, Real.exp_natCast_mul]
    exact (by linarith : δ ≤ _).trans
      (pow_le_pow_left₀ (sub_nonneg.2 hx1) (Real.one_sub_le_exp_neg _) _)
  linarith [(Real.log_le_iff_le_exp hδ).2 h1]

end Bounds

variable {α : Type*} {l : Filter α} {κ ν : α → Type*} [∀ a, Fintype (κ a)] [∀ a, Fintype (ν a)]
  {p q : α → I}

/-- If the expected number of the unanimous tribes tends to `θ` and the probability that a given
tribe is unanimous tends to `0`, then some tribe is unanimous with a probability which tends to
`1 - exp (-θ)`. -/
theorem tendsto_setBernoulli_real_tribes_of_tendsto_mul {θ : ℝ}
    (h0 : Tendsto (fun a => (p a : ℝ) ^ Fintype.card (ν a)) l (𝓝 0))
    (h : Tendsto (fun a => Fintype.card (κ a) * (p a : ℝ) ^ Fintype.card (ν a)) l (𝓝 θ)) :
    Tendsto (fun a => setBer(Set.univ, p a).real (tribes (κ a) (ν a))) l
      (𝓝 (1 - Real.exp (-θ))) := by
  simp only [setBernoulli_real_tribes, sub_eq_add_neg (1 : ℝ) (_ ^ _)]
  rw [sub_eq_add_neg]
  refine (Real.tendsto_one_add_pow_exp_of_tendsto_zero (by simpa using h0.neg) ?_).neg.const_add 1
  simpa only [mul_neg] using h.neg

private theorem tendsto_two_mul_sub_one {c : ℝ}
    (hν : Tendsto (fun a => Fintype.card (ν a)) l atTop)
    (hp : Tendsto (fun a => Fintype.card (ν a) * (2 * (p a : ℝ) - 1)) l (𝓝 c)) :
    Tendsto (fun a => 2 * (p a : ℝ) - 1) l (𝓝 0) := by
  refine (hp.div_atTop (tendsto_natCast_atTop_atTop.comp hν)).congr' ?_
  filter_upwards [hν.eventually_gt_atTop 0] with a ha
  have : (Fintype.card (ν a) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ha.ne'
  simp only [Function.comp_apply]
  field_simp

/-- In the critical window, the expected number of the unanimous tribes tends to `r e ^ c`. -/
theorem tendsto_card_mul_pow_of_tendsto {r c : ℝ}
    (hν : Tendsto (fun a => Fintype.card (ν a)) l atTop)
    (hκ : Tendsto (fun a => Fintype.card (κ a) / (2 : ℝ) ^ Fintype.card (ν a)) l (𝓝 r))
    (hp : Tendsto (fun a => Fintype.card (ν a) * (2 * (p a : ℝ) - 1)) l (𝓝 c)) :
    Tendsto (fun a => (p a : ℝ) ^ Fintype.card (ν a)) l (𝓝 0) ∧
      Tendsto (fun a => Fintype.card (κ a) * (p a : ℝ) ^ Fintype.card (ν a)) l
        (𝓝 (r * Real.exp c)) := by
  have h := Real.tendsto_one_add_pow_exp_of_tendsto_zero (tendsto_two_mul_sub_one hν hp) hp
  simp only [add_sub_cancel, mul_pow] at h
  have h2 : Tendsto (fun a => (2 : ℝ) ^ Fintype.card (ν a)) l atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hν
  refine ⟨(h.div_atTop h2).congr fun a => mul_div_cancel_left₀ _ (by positivity),
    (hκ.mul h).congr fun a => ?_⟩
  field_simp

/-- **The critical window of the tribes function** (van Handel, Problem 8.9(b)): if the size `ℓ` of
the tribes tends to infinity, the number `k` of the tribes satisfies `k / 2 ^ ℓ → r`, and
`p = (1 + c / ℓ) / 2` up to `o(1 / ℓ)`, then some tribe is unanimous with a probability which tends
to `1 - exp (-r e ^ c)`. -/
theorem tendsto_setBernoulli_real_tribes {r c : ℝ}
    (hν : Tendsto (fun a => Fintype.card (ν a)) l atTop)
    (hκ : Tendsto (fun a => Fintype.card (κ a) / (2 : ℝ) ^ Fintype.card (ν a)) l (𝓝 r))
    (hp : Tendsto (fun a => Fintype.card (ν a) * (2 * (p a : ℝ) - 1)) l (𝓝 c)) :
    Tendsto (fun a => setBer(Set.univ, p a).real (tribes (κ a) (ν a))) l
      (𝓝 (1 - Real.exp (-(r * Real.exp c)))) :=
  have h := tendsto_card_mul_pow_of_tendsto hν hκ hp
  tendsto_setBernoulli_real_tribes_of_tendsto_mul h.1 h.2

/-- For every `c` there are parameters `(1 + c / ℓ) / 2` in `[0, 1]`, for large `ℓ`. -/
private theorem exists_eventually_card_mul_eq
    (hν : Tendsto (fun a => Fintype.card (ν a)) l atTop) (c : ℝ) :
    ∃ q : α → I, ∀ᶠ a in l, Fintype.card (ν a) * (2 * (q a : ℝ) - 1) = c := by
  refine ⟨fun a => Set.projIcc 0 1 zero_le_one ((1 + c / Fintype.card (ν a)) / 2), ?_⟩
  have h : Tendsto (fun a => (1 + c / Fintype.card (ν a)) / 2) l (𝓝 ((1 + 0) / 2)) :=
    ((tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hν)).const_add 1).div_const 2
  filter_upwards [h.eventually (Icc_mem_nhds (a := 0) (b := 1) (by norm_num) (by norm_num)),
    hν.eventually_gt_atTop 0] with a ha ha0
  have : (Fintype.card (ν a) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ha0.ne'
  rw [Set.projIcc_of_mem _ ha]
  field_simp
  ring

/-- **The position of the critical window**: if some tribe is unanimous with a probability which
tends to `δ ∈ (0, 1)`, then `ℓ (2 p - 1)` tends to `log (log (1 / (1 - δ)) / r)`. -/
theorem tendsto_card_mul_two_mul_sub_one_of_tribes {r δ : ℝ} (hr : 0 < r)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hν : Tendsto (fun a => Fintype.card (ν a)) l atTop)
    (hκ : Tendsto (fun a => Fintype.card (κ a) / (2 : ℝ) ^ Fintype.card (ν a)) l (𝓝 r))
    (hP : Tendsto (fun a => setBer(Set.univ, p a).real (tribes (κ a) (ν a))) l (𝓝 δ)) :
    Tendsto (fun a => Fintype.card (ν a) * (2 * (p a : ℝ) - 1)) l
      (𝓝 (Real.log (-Real.log (1 - δ) / r))) := by
  have hlog : 0 < -Real.log (1 - δ) / r :=
    div_pos (neg_pos.2 (Real.log_neg (by linarith [hδ.2]) (by linarith [hδ.1]))) hr
  have hmono (a : α) {x y : I}
      (h : setBer(Set.univ, x).real (tribes (κ a) (ν a)) <
        setBer(Set.univ, y).real (tribes (κ a) (ν a))) : (x : ℝ) ≤ y := by
    by_contra! hxy
    have := isUpperSet_tribes.monotone_setBernoulli_real (S := tribes (κ a) (ν a)) Finset.univ
      (show y ≤ x from hxy.le)
    rw [coe_univ] at this
    exact h.not_ge this
  have hlow (c : ℝ) :
      1 - Real.exp (-(r * Real.exp c)) < δ ↔ c < Real.log (-Real.log (1 - δ) / r) := by
    calc 1 - Real.exp (-(r * Real.exp c)) < δ ↔ 1 - δ < Real.exp (-(r * Real.exp c)) := sub_lt_comm
      _ ↔ Real.log (1 - δ) < -(r * Real.exp c) :=
        (Real.log_lt_iff_lt_exp (by linarith [hδ.2])).symm
      _ ↔ Real.exp c < -Real.log (1 - δ) / r := by rw [lt_div_iff₀ hr, lt_neg, mul_comm r]
      _ ↔ _ := (Real.lt_log_iff_exp_lt hlog).symm
  have hupp (c : ℝ) :
      δ < 1 - Real.exp (-(r * Real.exp c)) ↔ Real.log (-Real.log (1 - δ) / r) < c := by
    calc δ < 1 - Real.exp (-(r * Real.exp c)) ↔ Real.exp (-(r * Real.exp c)) < 1 - δ := lt_sub_comm
      _ ↔ -(r * Real.exp c) < Real.log (1 - δ) :=
        (Real.lt_log_iff_exp_lt (by linarith [hδ.2])).symm
      _ ↔ -Real.log (1 - δ) / r < Real.exp c := by rw [div_lt_iff₀ hr, neg_lt, mul_comm r]
      _ ↔ _ := (Real.log_lt_iff_lt_exp hlog).symm
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨c', hc', hc''⟩ := exists_between hc
    obtain ⟨q, hq⟩ := exists_eventually_card_mul_eq hν c'
    filter_upwards [hq, (tendsto_setBernoulli_real_tribes hν hκ
      (tendsto_const_nhds.congr' (hq.mono fun _ h => h.symm))).eventually_lt hP
        ((hlow c').2 hc'')] with a ha hlt
    refine hc'.trans_le (ha.ge.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
    linarith [hmono a hlt]
  · obtain ⟨c', hc', hc''⟩ := exists_between hc
    obtain ⟨q, hq⟩ := exists_eventually_card_mul_eq hν c'
    filter_upwards [hq, hP.eventually_lt (tendsto_setBernoulli_real_tribes hν hκ
      (tendsto_const_nhds.congr' (hq.mono fun _ h => h.symm))) ((hupp c').2 hc')] with a ha hlt
    refine ((mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)).trans ha.le).trans_lt hc''
    linarith [hmono a hlt]

/-- **The width of the critical window** (van Handel, Problem 8.9(b)): the distance between the
parameters at which the probability tends to `δ` and to `δ'` is of the exact order `1 / ℓ`. The
constant does not depend on the limit `r` of `k / 2 ^ ℓ`. -/
theorem tendsto_card_mul_sub_of_tribes {r δ δ' : ℝ} (hr : 0 < r) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hδ' : δ' ∈ Set.Ioo (0 : ℝ) 1) (hν : Tendsto (fun a => Fintype.card (ν a)) l atTop)
    (hκ : Tendsto (fun a => Fintype.card (κ a) / (2 : ℝ) ^ Fintype.card (ν a)) l (𝓝 r))
    (hP : Tendsto (fun a => setBer(Set.univ, p a).real (tribes (κ a) (ν a))) l (𝓝 δ))
    (hQ : Tendsto (fun a => setBer(Set.univ, q a).real (tribes (κ a) (ν a))) l (𝓝 δ')) :
    Tendsto (fun a => Fintype.card (ν a) * ((q a : ℝ) - p a)) l
      (𝓝 (Real.log (Real.log (1 - δ') / Real.log (1 - δ)) / 2)) := by
  have hlog {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : Real.log (1 - x) ≠ 0 :=
    (Real.log_neg (by linarith [hx.2]) (by linarith [hx.1])).ne
  have h := ((tendsto_card_mul_two_mul_sub_one_of_tribes hr hδ' hν hκ hQ).sub
    (tendsto_card_mul_two_mul_sub_one_of_tribes hr hδ hν hκ hP)).div_const 2
  rw [← Real.log_div (div_ne_zero (neg_ne_zero.2 (hlog hδ')) hr.ne')
    (div_ne_zero (neg_ne_zero.2 (hlog hδ)) hr.ne'), div_div_div_cancel_right₀ hr.ne',
    neg_div_neg_eq] at h
  exact h.congr fun a => by ring

/-- **The critical parameter tends to `1 / 2`** (van Handel, Problem 8.9(a)): if the size `ℓ` of the
tribes tends to infinity, the number of the tribes divided by `2 ^ ℓ` stays between two positive
constants, and the probability of a unanimous tribe stays between `δ > 0` and `1 - δ`, then the
parameters tend to `1 / 2`. -/
theorem tendsto_half_of_tribes {b B δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (hν : Tendsto (fun a => Fintype.card (ν a)) l atTop)
    (hκ : ∀ᶠ a in l, Fintype.card (κ a) / (2 : ℝ) ^ Fintype.card (ν a) ∈ Set.Icc b B)
    (hP : ∀ᶠ a in l, setBer(Set.univ, p a).real (tribes (κ a) (ν a)) ∈ Set.Icc δ (1 - δ)) :
    Tendsto (fun a => (p a : ℝ)) l (𝓝 (1 / 2)) := by
  have hbound : ∀ᶠ a in l, δ ≤ B * (2 * (p a : ℝ)) ^ Fintype.card (ν a) ∧
      b * (2 * (p a : ℝ)) ^ Fintype.card (ν a) ≤ -Real.log δ := by
    filter_upwards [hκ, hP] with a ha hPa
    have hx : 0 ≤ (2 * (p a : ℝ)) ^ Fintype.card (ν a) :=
      pow_nonneg (mul_nonneg zero_le_two (p a).property.1) _
    have heq : Fintype.card (κ a) / (2 : ℝ) ^ Fintype.card (ν a) *
        (2 * (p a : ℝ)) ^ Fintype.card (ν a) =
          Fintype.card (κ a) * (p a : ℝ) ^ Fintype.card (ν a) := by
      rw [mul_pow]
      field_simp
    exact ⟨(hPa.1.trans (setBernoulli_real_tribes_le _)).trans
        (heq.symm.le.trans (mul_le_mul_of_nonneg_right ha.2 hx)),
      (mul_le_mul_of_nonneg_right ha.1 hx).trans
        (heq.le.trans (card_mul_pow_le_of_setBernoulli_real_tribes_le hδ hPa.2))⟩
  refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hy : max x 0 < 1 / 2 := max_lt hx (by norm_num)
    have h0 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2 * max x 0) (by positivity)
      (by linarith)).comp hν).const_mul B
    rw [mul_zero] at h0
    filter_upwards [hbound, hκ, h0.eventually_lt_const hδ] with a ha hka hlt
    by_contra! hpx
    have hB : 0 ≤ B := hb.le.trans (hka.1.trans hka.2)
    refine (ha.1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ _) hB)).not_gt hlt
    · exact mul_nonneg zero_le_two (p a).property.1
    · linarith [le_max_left x 0]
  · have h0 := ((tendsto_pow_atTop_atTop_of_one_lt (r := 2 * x) (by linarith)).comp
      hν).const_mul_atTop hb
    filter_upwards [hbound, h0.eventually_gt_atTop (-Real.log δ)] with a ha hlt
    by_contra! hpx
    exact ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _)
      hb.le).trans ha.2).not_gt hlt

/-- **The influences in the critical window** (van Handel, Problem 8.10(c)): the sum of the `n`
influences, divided by `ℓ`, tends to `2 θ e ^ (-θ)` with `θ = r e ^ c`. Therefore the lower bound of
Bourgain, Kahn, Kalai, Katznelson and Linial for the largest influence cannot be improved. -/
theorem tendsto_sum_pivotalSet_tribes_div {r c : ℝ}
    (hν : Tendsto (fun a => Fintype.card (ν a)) l atTop)
    (hκ : Tendsto (fun a => Fintype.card (κ a) / (2 : ℝ) ^ Fintype.card (ν a)) l (𝓝 r))
    (hp : Tendsto (fun a => Fintype.card (ν a) * (2 * (p a : ℝ) - 1)) l (𝓝 c)) :
    Tendsto (fun a => (∑ x, setBer(Set.univ, p a).real (pivotalSet (tribes (κ a) (ν a)) x)) /
      Fintype.card (ν a)) l (𝓝 (2 * (r * Real.exp c) * Real.exp (-(r * Real.exp c)))) := by
  obtain ⟨h0, h1⟩ := tendsto_card_mul_pow_of_tendsto hν hκ hp
  have h2 := (tendsto_setBernoulli_real_tribes hν hκ hp).const_sub 1
  have hhalf : Tendsto (fun a => (p a : ℝ)) l (𝓝 (1 / 2)) := by
    have h := ((tendsto_two_mul_sub_one hν hp).add_const 1).div_const 2
    rw [zero_add] at h
    exact h.congr fun a => by ring
  have h3 := (h1.div hhalf (by norm_num)).mul (h2.div (h0.const_sub 1) (by norm_num))
  simp only [sub_sub_cancel, sub_zero, div_one, div_div_eq_mul_div] at h3
  rw [mul_comm _ (2 : ℝ)] at h3
  refine h3.congr' ?_
  filter_upwards [hν.eventually_gt_atTop 0, hhalf.eventually_const_lt (u := 0) (by norm_num),
    h0.eventually_lt_const zero_lt_one] with a ha hpa hx
  have hν0 : (Fintype.card (ν a) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ha.ne'
  have hx1 : 1 - (p a : ℝ) ^ Fintype.card (ν a) ≠ 0 := (sub_pos.2 hx).ne'
  simp only [Pi.div_apply]
  rw [sum_pivotalSet_tribes, setBernoulli_real_tribes, sub_sub_cancel]
  rcases (Fintype.card (κ a)).eq_zero_or_pos with hk | hk
  · simp [hk]
  · rw [eq_div_of_mul_eq hx1 (pow_sub_one_mul hk.ne' _),
      eq_div_of_mul_eq hpa.ne' (pow_sub_one_mul ha.ne' _)]
    field_simp

/-! ### The size of the tribes in terms of the number of points -/

section Size

/-- If the size `ℓ` of the tribes is `log₂ n - log₂ (log n)` up to a bounded error, where `n` is the
number of points, then `log n / ℓ → log 2`. -/
private theorem tendsto_log_card_div {C : ℝ}
    (hn : Tendsto (fun a => Fintype.card (κ a × ν a)) l atTop)
    (hC : ∀ᶠ a in l, |Real.logb 2 (Fintype.card (κ a × ν a)) -
      Real.logb 2 (Real.log (Fintype.card (κ a × ν a))) - Fintype.card (ν a)| ≤ C) :
    Tendsto (fun a => Real.log (Fintype.card (κ a × ν a)) / Fintype.card (ν a)) l
      (𝓝 (Real.log 2)) := by
  have hL : Tendsto (fun a => Real.log (Fintype.card (κ a × ν a))) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have h1 := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL).div_const (Real.log 2)
  have h2 : Tendsto (fun a => (Real.logb 2 (Fintype.card (κ a × ν a)) -
      Real.logb 2 (Real.log (Fintype.card (κ a × ν a))) - Fintype.card (ν a)) /
        Real.log (Fintype.card (κ a × ν a))) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := C).div_atTop hL)
    filter_upwards [hC, hL.eventually_gt_atTop 0] with a ha hpos
    rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right ha hpos.le
  have h3 := ((h1.const_sub (Real.log 2)⁻¹).sub h2).inv₀ (by simp; norm_num)
  simp only [zero_div, sub_zero, inv_inv] at h3
  refine h3.congr' ?_
  filter_upwards [hL.eventually_gt_atTop 0] with a ha
  have h2ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  simp only [Function.comp_apply, id_eq] at ha ⊢
  rw [← inv_div (Fintype.card (ν a) : ℝ), Real.logb, Real.logb]
  congr 1
  field_simp
  ring

/-- The number of the tribes in terms of the number `n` of points and the size `ℓ` of the tribes. -/
private theorem card_div_two_pow_eq {κ ν : Type*} [Fintype κ] [Fintype ν]
    (hν : 0 < Fintype.card ν) (hn : 1 < Fintype.card (κ × ν)) :
    Fintype.card κ / (2 : ℝ) ^ Fintype.card ν =
      Real.log (Fintype.card (κ × ν)) / Fintype.card ν *
        2 ^ (Real.logb 2 (Fintype.card (κ × ν)) -
          Real.logb 2 (Real.log (Fintype.card (κ × ν))) - Fintype.card ν) := by
  have hn0 : (0 : ℝ) < Fintype.card (κ × ν) := by positivity
  have hL : 0 < Real.log (Fintype.card (κ × ν)) := Real.log_pos (by exact_mod_cast hn)
  have hν0 : (Fintype.card ν : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hν.ne'
  simp only [Real.rpow_sub two_pos, Real.rpow_natCast]
  rw [Real.rpow_logb two_pos (by norm_num) hn0, Real.rpow_logb two_pos (by norm_num) hL]
  rw [Fintype.card_prod] at hL ⊢
  push_cast at hL ⊢
  field_simp

private theorem tendsto_card_of_logb {C : ℝ}
    (hn : Tendsto (fun a => Fintype.card (κ a × ν a)) l atTop)
    (hC : ∀ᶠ a in l, |Real.logb 2 (Fintype.card (κ a × ν a)) -
      Real.logb 2 (Real.log (Fintype.card (κ a × ν a))) - Fintype.card (ν a)| ≤ C) :
    Tendsto (fun a => Fintype.card (ν a)) l atTop := by
  have hL : Tendsto (fun a => Real.log (Fintype.card (κ a × ν a))) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine tendsto_natCast_atTop_iff.1 ((hL.atTop_mul_pos (inv_pos.2 h2)
    ((tendsto_log_card_div hn hC).inv₀ h2.ne')).congr' ?_)
  filter_upwards [hL.eventually_gt_atTop 0] with a ha
  rw [inv_div, mul_div_cancel₀ _ ha.ne']

/-- **The size of the tribes** (van Handel, Problem 8.9): if the size `ℓ` is `log₂ n - log₂ (log n)`
up to `o(1)`, where `n` is the number of points, then `k / 2 ^ ℓ → log 2`. -/
theorem tendsto_card_div_two_pow_of_logb
    (hn : Tendsto (fun a => Fintype.card (κ a × ν a)) l atTop)
    (hν : Tendsto (fun a => Real.logb 2 (Fintype.card (κ a × ν a)) -
      Real.logb 2 (Real.log (Fintype.card (κ a × ν a))) - Fintype.card (ν a)) l (𝓝 0)) :
    Tendsto (fun a => Fintype.card (κ a) / (2 : ℝ) ^ Fintype.card (ν a)) l
      (𝓝 (Real.log 2)) := by
  have hC := (hν.abs.eventually_le_const (by simp : |(0 : ℝ)| < 1))
  have h := (tendsto_log_card_div hn hC).mul
    ((Real.continuous_const_rpow two_ne_zero).tendsto (0 : ℝ) |>.comp hν)
  rw [Real.rpow_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [(tendsto_card_of_logb hn hC).eventually_gt_atTop 0, hn.eventually_gt_atTop 1]
    with a ha hna
  exact (card_div_two_pow_eq ha hna).symm

/-- **The critical window of the tribes function** (van Handel, Problem 8.9(b)): if the size of the
tribes is `log₂ n - log₂ (log n)` up to `o(1)`, where `n` is the number of points, and
`p = (1 + c / log₂ n) / 2` up to `o(1 / log n)`, then some tribe is unanimous with a probability
which tends to `1 - 2 ^ (-e ^ c)`. -/
theorem tendsto_setBernoulli_real_tribes_logb {c : ℝ}
    (hn : Tendsto (fun a => Fintype.card (κ a × ν a)) l atTop)
    (hν : Tendsto (fun a => Real.logb 2 (Fintype.card (κ a × ν a)) -
      Real.logb 2 (Real.log (Fintype.card (κ a × ν a))) - Fintype.card (ν a)) l (𝓝 0))
    (hp : Tendsto (fun a => Real.logb 2 (Fintype.card (κ a × ν a)) * (2 * (p a : ℝ) - 1)) l
      (𝓝 c)) :
    Tendsto (fun a => setBer(Set.univ, p a).real (tribes (κ a) (ν a))) l
      (𝓝 (1 - 2 ^ (-Real.exp c))) := by
  have hC := (hν.abs.eventually_le_const (by simp : |(0 : ℝ)| < 1))
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hc := (((tendsto_log_card_div hn hC).inv₀ h2).mul_const (Real.log 2)).mul hp
  rw [inv_mul_cancel₀ h2, one_mul] at hc
  have h := tendsto_setBernoulli_real_tribes (tendsto_card_of_logb hn hC)
    (tendsto_card_div_two_pow_of_logb hn hν) (p := p) (c := c) (hc.congr' ?_)
  · rwa [Real.rpow_def_of_pos two_pos, mul_neg]
  · filter_upwards [hn.eventually_gt_atTop 1] with a ha
    have hL : Real.log (Fintype.card (κ a × ν a)) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast ha)).ne'
    rw [Real.logb, inv_div]
    field_simp

/-- **The critical parameter tends to `1 / 2`** (van Handel, Problem 8.9(a)): this holds if the size
of the tribes is `log₂ n - log₂ (log n)` up to a bounded error, for example rounded up. -/
theorem tendsto_half_of_tribes_logb {C δ : ℝ} (hδ : 0 < δ)
    (hn : Tendsto (fun a => Fintype.card (κ a × ν a)) l atTop)
    (hC : ∀ᶠ a in l, |Real.logb 2 (Fintype.card (κ a × ν a)) -
      Real.logb 2 (Real.log (Fintype.card (κ a × ν a))) - Fintype.card (ν a)| ≤ C)
    (hP : ∀ᶠ a in l, setBer(Set.univ, p a).real (tribes (κ a) (ν a)) ∈ Set.Icc δ (1 - δ)) :
    Tendsto (fun a => (p a : ℝ)) l (𝓝 (1 / 2)) := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hν := tendsto_card_of_logb hn hC
  refine tendsto_half_of_tribes (b := Real.log 2 / 2 * 2 ^ (-C)) (B := 2 * Real.log 2 * 2 ^ C)
    (by positivity) hδ hν ?_ hP
  filter_upwards [hC, hν.eventually_gt_atTop 0, hn.eventually_gt_atTop 1,
    (tendsto_log_card_div hn hC).eventually (Icc_mem_nhds (half_lt_self h2)
      (by linarith : Real.log 2 < 2 * Real.log 2))] with a ha hνa hna hL
  rw [card_div_two_pow_eq hνa hna]
  obtain ⟨h3, h4⟩ := abs_le.1 ha
  have h0 := (half_pos h2).le.trans hL.1
  exact ⟨mul_le_mul hL.1 (Real.rpow_le_rpow_of_exponent_le one_le_two h3) (by positivity) h0,
    mul_le_mul hL.2 (Real.rpow_le_rpow_of_exponent_le one_le_two h4) (by positivity)
      (by positivity)⟩

/-- **The size of the tribes cannot be rounded up** in van Handel's Problem 8.9(b): for `2 ^ m`
tribes with `m + 1` members each, that is, `n = 2 ^ m (m + 1)` points, the size of the tribes is
`⌈log₂ n - log₂ (log n)⌉` for large `m`. But the probability of a unanimous tribe at `p = 1 / 2`
tends to `1 - e ^ (-1 / 2)`, not to `1 - 2 ^ (-1) = 1 / 2`. -/
theorem eventually_ceil_logb_eq_and_tendsto_tribes :
    (∀ᶠ m : ℕ in atTop, ⌈Real.logb 2 (Fintype.card (Fin (2 ^ m) × Fin (m + 1))) -
      Real.logb 2 (Real.log (Fintype.card (Fin (2 ^ m) × Fin (m + 1))))⌉ =
        Fintype.card (Fin (m + 1))) ∧
    Tendsto (fun m : ℕ => setBer(Set.univ, half).real (tribes (Fin (2 ^ m)) (Fin (m + 1)))) atTop
      (𝓝 (1 - Real.exp (-(1 / 2)))) ∧ 1 - Real.exp (-(1 / 2)) ≠ 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have hm : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h1 := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hm).sub
      ((tendsto_const_nhds (x := Real.log 2)).div_atTop hm)
    have h2 := (h1.const_add (Real.log 2)).eventually (Ioo_mem_nhds (a := 1 / 2) (b := 1)
      (by linarith [Real.log_two_gt_d9]) (by linarith [Real.log_two_lt_d9]))
    filter_upwards [h2] with m hmem
    have hm0 : (0 : ℝ) < m + 1 := by positivity
    have hlog : Real.log (2 ^ m * (m + 1)) = Real.log 2 * (m + 1) + (Real.log (m + 1) -
        Real.log 2) := by
      rw [Real.log_mul (by positivity) hm0.ne', Real.log_pow]
      ring
    have heq : Real.log 2 + (Real.log (m + 1) / (m + 1) - Real.log 2 / (m + 1)) =
        Real.log (2 ^ m * (m + 1)) / (m + 1) := by
      rw [hlog]
      field_simp
    change Real.log 2 + (Real.log (m + 1) / (m + 1) - Real.log 2 / (m + 1)) ∈
      Set.Ioo (1 / 2 : ℝ) 1 at hmem
    rw [heq, Set.mem_Ioo, lt_div_iff₀ hm0, div_lt_one hm0] at hmem
    have hL0 : 0 < Real.log (2 ^ m * (m + 1)) := by linarith [hmem.1]
    have h3 := Real.logb_lt_logb one_lt_two hL0 hmem.2
    have h4 := Real.logb_lt_logb one_lt_two (by positivity) hmem.1
    rw [Real.logb_mul (by norm_num) hm0.ne', one_div, Real.logb_inv,
      Real.logb_self_eq_one one_lt_two] at h4
    have h5 : Real.logb 2 (2 ^ m * (m + 1)) = m + Real.logb 2 (m + 1) := by
      rw [Real.logb_mul (by positivity) hm0.ne', Real.logb_pow, Real.logb_self_eq_one one_lt_two,
        mul_one]
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_add, Nat.cast_one]
    rw [h5, Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  · have h := tendsto_setBernoulli_real_tribes (l := atTop) (κ := fun m : ℕ => Fin (2 ^ m))
      (ν := fun m => Fin (m + 1)) (p := fun _ => half) (r := 1 / 2) (c := 0) ?_ ?_ ?_
    · simpa using h
    · simpa using tendsto_add_atTop_nat 1
    · refine tendsto_const_nhds.congr fun m => ?_
      simp only [Fintype.card_fin]
      push_cast
      field_simp
      ring
    · simp
  · linarith [Real.add_one_lt_exp (by norm_num : (-(1 / 2) : ℝ) ≠ 0)]

end Size

end ProbabilityTheory

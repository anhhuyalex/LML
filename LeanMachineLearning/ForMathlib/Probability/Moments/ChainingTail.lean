/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Tail bounds for chaining

For countably many sub-Gaussian links `Y e` with variance proxies `(σ e)²` and any levels `a e`,
the union bound gives `ℙ(∃ e, σ e * a e < Y e) ≤ ∑ e, exp (-(a e)² / 2)`, with no metric or
independence assumption.

For admissible nets, the chain to a point starts with a direct link from `t₀` to the level `m`,
where `2 ^ m` is of order `x²`, and follows the net from there. The direct links are only as long
as the radius `D` of the nets around `t₀`, so the deviation `x` multiplies `D` and not the whole
chaining sum `S`: `ℙ(sup (X t - X t₀) > 3 S + 5 x D) ≤ exp (-x²)` for `x ≥ 1`.

## Main results

* `ProbabilityTheory.measure_exists_mul_lt_le`: the union bound for sub-Gaussian links.
* `ProbabilityTheory.measure_exists_lt_sub_le_of_admissible`: the chaining tail bound along
  admissible nets.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Theorem 5.29.
* M. Talagrand, *Upper and Lower Bounds for Stochastic Processes*, Theorem 2.2.27.
-/

public section

open MeasureTheory Real Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **The union bound for sub-Gaussian links**: for countably many sub-Gaussian variables `Y e` with
variance proxies `(σ e)²`, the probability that some `Y e` exceeds `σ e * a e` is at most
`∑ e, exp (-(a e)² / 2)`. -/
theorem measure_exists_mul_lt_le {E : Type*} [Countable E] {Y : E → Ω → ℝ} {σ a : E → ℝ≥0}
    (h : ∀ e, HasSubgaussianMGF (Y e) (σ e ^ 2) μ) :
    μ {ω | ∃ e, (σ e * a e : ℝ) < Y e ω} ≤ ∑' e, ENNReal.ofReal (exp (-(a e : ℝ) ^ 2 / 2)) := by
  have hunion : {ω | ∃ e, (σ e * a e : ℝ) < Y e ω} = ⋃ e, {ω | (σ e * a e : ℝ) < Y e ω} := by
    ext ω
    simp
  rw [hunion]
  refine (measure_iUnion_le _).trans (tsum_le_tsum fun e => ?_)
  rcases eq_or_ne (σ e) 0 with hs | hs
  · have h0 : HasSubgaussianMGF (Y e) 0 μ := by simpa [hs] using h e
    have hae : ∀ᵐ ω ∂μ, ω ∉ {ω | (σ e * a e : ℝ) < Y e ω} := by
      filter_upwards [h0.ae_eq_zero_of_hasSubgaussianMGF_zero] with ω hω
      simp [hs, hω]
    rw [measure_eq_zero_iff_ae_notMem.2 hae]
    exact zero_le
  have : IsFiniteMeasure μ := ⟨(h e).measure_univ_le_one.trans_lt ENNReal.one_lt_top⟩
  refine (measure_mono (t := {ω | (σ e * a e : ℝ) ≤ Y e ω}) fun ω => ?_).trans ?_
  · exact fun hω => le_of_lt (α := ℝ) hω
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (((h e).measure_ge_le (by positivity)).trans_eq ?_)
  have hs' : (σ e : ℝ) ≠ 0 := by exact_mod_cast hs
  congr 1
  push_cast
  field_simp

/-- At the level `3 √(2 ^ k)`, at most `8 ^ 2 ^ k` links have total weight at most
`exp (-2 * 2 ^ k)`. -/
private lemma natCast_mul_ofReal_exp_le {c k : ℕ} (hc : c ≤ 8 ^ 2 ^ k) :
    (c : ℝ≥0∞) * ENNReal.ofReal (exp (-((3 * NNReal.sqrt (2 ^ k) : ℝ≥0) : ℝ) ^ 2 / 2)) ≤
      ENNReal.ofReal (exp (-2 * 2 ^ k)) := by
  have ha : -((3 * NNReal.sqrt (2 ^ k) : ℝ≥0) : ℝ) ^ 2 / 2 = (2 ^ k : ℕ) * (-(9 / 2)) := by
    have h2 : √((2 : ℝ) ^ k) ^ 2 = 2 ^ k := sq_sqrt (by positivity)
    push_cast
    linear_combination (-9 / 2 : ℝ) * h2
  have h8 : (8 : ℝ) ≤ exp (5 / 2) := by
    have h1 : (8 / 3 : ℝ) ≤ exp 1 := by linarith only [exp_one_gt_d9]
    have h2 : (3 / 2 : ℝ) ≤ exp (1 / 2) := by linarith only [add_one_le_exp (1 / 2 : ℝ)]
    have h52 : exp (5 / 2) = exp 1 * exp 1 * exp (1 / 2) := by
      rw [← exp_add, ← exp_add]
      norm_num
    rw [h52]
    refine le_trans ?_ (mul_le_mul (mul_le_mul h1 h1 (by norm_num) (exp_pos _).le) h2 (by norm_num)
      (mul_nonneg (exp_pos _).le (exp_pos _).le))
    norm_num
  have hbase : 8 * exp (-(9 / 2)) ≤ exp (-2) := by
    have h52 : exp (-2) = exp (5 / 2) * exp (-(9 / 2)) := by
      rw [← exp_add]
      norm_num
    rw [h52]
    exact mul_le_mul_of_nonneg_right h8 (exp_pos _).le
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ha, exp_natCast_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc' : (c : ℝ) ≤ 8 ^ 2 ^ k := by exact_mod_cast hc
  refine (mul_le_mul_of_nonneg_right hc' (by positivity)).trans ?_
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) hbase _).trans_eq ?_
  rw [← exp_natCast_mul, mul_comm]
  norm_num

variable {T ι : Type*} {X : T → Ω → ℝ} {d : T → T → ℝ≥0} {net : ℕ → ι → T} {t₀ : T}

/-- The direct links from `t₀` to the levels up to `m` have total weight at most
`exp (-2 * 2 ^ m)`. -/
private lemma tsum_direct_links_le (hfin : ∀ n, (range (net n)).Finite)
    (hcard : ∀ n, (range (net n)).ncard ≤ 2 ^ 2 ^ n) (m : ℕ) :
    ∑' _ : Σ N : Fin (m + 1), range (net N),
      ENNReal.ofReal (exp (-((3 * NNReal.sqrt (2 ^ m) : ℝ≥0) : ℝ) ^ 2 / 2)) ≤
      ENNReal.ofReal (exp (-2 * 2 ^ m)) := by
  have (N : ℕ) : Fintype (range (net N)) := (hfin N).fintype
  have hle : Fintype.card (Σ N : Fin (m + 1), range (net N)) ≤ 8 ^ 2 ^ m := by
    have hfib (N : Fin (m + 1)) : Fintype.card (range (net N)) ≤ 2 ^ 2 ^ m := by
      rw [← Nat.card_eq_fintype_card]
      exact (hcard N).trans (Nat.pow_le_pow_right two_pos
        (Nat.pow_le_pow_right two_pos (Nat.le_of_lt_succ N.isLt)))
    rw [Fintype.card_sigma]
    refine (Finset.sum_le_card_nsmul _ _ _ fun N _ => hfib N).trans ?_
    have hm : m + 1 ≤ 2 ^ 2 ^ m :=
      Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le)
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    refine (Nat.mul_le_mul_right _ hm).trans ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) _
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact natCast_mul_ofReal_exp_le hle

/-- The links of the levels from `m` on have total weight at most `(4 / 3) exp (-2 * 2 ^ m)`. -/
private lemma tsum_tail_links_le (hfin : ∀ n, (range (net n)).Finite)
    (hcard : ∀ n, (range (net n)).ncard ≤ 2 ^ 2 ^ n) (m : ℕ) :
    ∑' e : Σ n, range (net (m + n)) × range (net (m + n + 1)),
      ENNReal.ofReal (exp (-((3 * NNReal.sqrt (2 ^ (m + e.1)) : ℝ≥0) : ℝ) ^ 2 / 2)) ≤
      ENNReal.ofReal (4 / 3 * exp (-2 * 2 ^ m)) := by
  have hterm (n : ℕ) : exp (-2 * 2 ^ (m + n)) ≤ exp (-2 * 2 ^ m) * (1 / 4) ^ n := by
    have h4 : (1 / 4 : ℝ) ^ n ≥ exp (-2) ^ n := by
      refine pow_le_pow_left₀ (exp_pos _).le ?_ n
      have h2 : (2 : ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1 : ℝ)]
      have h4' : (4 : ℝ) ≤ exp 2 := by
        have h11 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
        rw [h11]
        exact le_trans (by norm_num) (mul_le_mul h2 h2 two_pos.le (exp_pos _).le)
      rw [exp_neg, one_div]
      exact inv_anti₀ four_pos h4'
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 (exp_pos _).le)
    rw [← exp_natCast_mul, ← exp_add, exp_le_exp]
    have hn : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
    have hm : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
    have hmn := mul_le_mul_of_nonneg_left hn (zero_le_one.trans hm)
    have hn' := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) n)
    rw [pow_add]
    linarith only [hmn, hn']
  have hgeo : HasSum (fun n : ℕ => exp (-2 * 2 ^ m) * (1 / 4) ^ n)
      (4 / 3 * exp (-2 * 2 ^ m)) := by
    have h := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (exp (-2 * 2 ^ m))
    rwa [show (1 - 1 / 4 : ℝ)⁻¹ = 4 / 3 by norm_num, mul_comm (exp _) (4 / 3)] at h
  have hpow (k : ℕ) : 2 ^ 2 ^ k * 2 ^ 2 ^ (k + 1) = 8 ^ 2 ^ k := by
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
    rw [h2, pow_add, ← mul_pow, ← mul_pow]
    norm_num
  rw [tsum_sigma', ← hgeo.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hgeo.summable]
  refine tsum_le_tsum fun n => ?_
  have := (hfin (m + n)).fintype
  have := (hfin (m + n + 1)).fintype
  have hle : Fintype.card (range (net (m + n)) × range (net (m + n + 1))) ≤ 8 ^ 2 ^ (m + n) := by
    rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact (Nat.mul_le_mul (hcard _) (hcard _)).trans_eq (hpow (m + n))
  rw [tsum_fintype]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (natCast_mul_ofReal_exp_le hle).trans (ENNReal.ofReal_le_ofReal (hterm n))

/-- If no direct link up to the level `m` and no link from the level `m` on exceeds its level,
then every increment along the nets is at most `3 S + 5 x D`. -/
private lemma sub_le_of_forall_links_le {D S x : ℝ≥0} {m : ℕ} (hm : (2 : ℝ≥0) ^ m ≤ 2 * x ^ 2)
    (hD : ∀ n i, d (net n i) t₀ ≤ D)
    (hS : ∀ i, ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * d (net (n + 1) i) (net n i) ≤ S) {ω : Ω}
    (h1 : ∀ N ≤ m, ∀ i,
      X (net N i) ω - X t₀ ω ≤ d (net N i) t₀ * (3 * NNReal.sqrt (2 ^ m) : ℝ≥0))
    (h2 : ∀ n ≥ m, ∀ i, X (net (n + 1) i) ω - X (net n i) ω ≤
      d (net (n + 1) i) (net n i) * (3 * NNReal.sqrt (2 ^ n) : ℝ≥0))
    (i : ι) (N : ℕ) : X (net N i) ω - X t₀ ω ≤ 3 * S + 5 * x * D := by
  have hsqrt : 3 * NNReal.sqrt (2 ^ m) ≤ 5 * x := by
    have h : NNReal.sqrt (2 ^ m) ≤ 5 / 3 * x := by
      refine NNReal.sqrt_le_iff_le_sq.2 (hm.trans ?_)
      rw [mul_pow]
      exact mul_le_mul_left (by rw [← NNReal.coe_le_coe]; norm_num) _
    refine (mul_le_mul_right h 3).trans_eq ?_
    rw [← mul_assoc, mul_div_cancel₀ _ three_ne_zero]
  have hdirect (N : ℕ) (hN : N ≤ m) : X (net N i) ω - X t₀ ω ≤ 5 * x * D := by
    refine (h1 N hN i).trans ?_
    have h := mul_le_mul' (hD N i) hsqrt
    rw [mul_comm D] at h
    exact_mod_cast h
  have hS0 : (0 : ℝ) ≤ 3 * S := by positivity
  rcases le_total N m with hN | hN
  · exact (hdirect N hN).trans (le_add_of_nonneg_left hS0)
  have htel : X (net N i) ω - X (net m i) ω =
      ∑ n ∈ Finset.Ico m N, (X (net (n + 1) i) ω - X (net n i) ω) :=
    (Finset.sum_Ico_sub (fun n => X (net n i) ω) hN).symm
  have hsum : ∑ n ∈ Finset.Ico m N, NNReal.sqrt (2 ^ n) * d (net (n + 1) i) (net n i) ≤ S := by
    rw [← ENNReal.coe_le_coe]
    push_cast
    exact (sum_le_tsum _).trans (hS i)
  have hlinks : X (net N i) ω - X (net m i) ω ≤ 3 * S := by
    rw [htel]
    refine (Finset.sum_le_sum fun n hn => h2 n (Finset.mem_Ico.1 hn).1 i).trans ?_
    have h := NNReal.coe_le_coe.2 (mul_le_mul_right hsum 3)
    rw [Finset.mul_sum] at h
    push_cast at h
    refine le_of_eq_of_le (Finset.sum_congr rfl fun n _ => ?_) h
    push_cast
    ring
  linarith only [hlinks, hdirect m le_rfl]

/-- **The chaining tail inequality** along admissible nets ([van Handel], Theorem 5.29). Let the
increments `X s - X t` be sub-Gaussian with variance proxy `d s t ^ 2`, let `net n` take at most
`2 ^ 2 ^ n` values, all within `D` of `t₀`, and let `∑ n, √(2 ^ n) d (net (n + 1) i) (net n i) ≤ S`.
Then for `x ≥ 1` the probability that some `X (net N i) - X t₀` exceeds `3 S + 5 x D` is at most
`exp (-x²)`. The deviation multiplies the radius `D` only. -/
theorem measure_exists_lt_sub_le_of_admissible {D S x : ℝ≥0}
    (h : ∀ s t, HasSubgaussianMGF (fun ω => X s ω - X t ω) (d s t ^ 2) μ)
    (hfin : ∀ n, (range (net n)).Finite) (hcard : ∀ n, (range (net n)).ncard ≤ 2 ^ 2 ^ n)
    (hD : ∀ n i, d (net n i) t₀ ≤ D)
    (hS : ∀ i, ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * d (net (n + 1) i) (net n i) ≤ S)
    (hx : 1 ≤ x) :
    μ {ω | ∃ i N, (3 * S + 5 * x * D : ℝ) < X (net N i) ω - X t₀ ω} ≤
      ENNReal.ofReal (exp (-(x : ℝ) ^ 2)) := by
  have (n : ℕ) : Countable (range (net n)) := (hfin n).countable.to_subtype
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near (one_le_pow₀ hx : (1 : ℝ≥0) ≤ x ^ 2) one_lt_two
  have hm : (2 : ℝ≥0) ^ (k + 1) ≤ 2 * x ^ 2 := by
    rw [pow_succ']
    exact mul_le_mul_right hk 2
  set m := k + 1 with hmdef
  let E₁ := Σ N : Fin (m + 1), range (net N)
  let E₂ := Σ n, range (net (m + n)) × range (net (m + n + 1))
  let B₁ : Set Ω := {ω | ∃ e : E₁, (d e.2 t₀ * (3 * NNReal.sqrt (2 ^ m) : ℝ≥0) : ℝ) <
    X e.2 ω - X t₀ ω}
  let B₂ : Set Ω := {ω | ∃ e : E₂, (d e.2.2 e.2.1 * (3 * NNReal.sqrt (2 ^ (m + e.1)) : ℝ≥0) : ℝ) <
    X e.2.2 ω - X e.2.1 ω}
  have hsub : {ω | ∃ i N, (3 * S + 5 * x * D : ℝ) < X (net N i) ω - X t₀ ω} ⊆ B₁ ∪ B₂ := by
    rintro ω ⟨i, N, hiN⟩
    by_contra hω
    rw [mem_union, not_or] at hω
    refine hiN.not_ge (sub_le_of_forall_links_le hm hD hS (fun N hN i => ?_) (fun n hn i => ?_) i N)
    · exact not_lt.1 fun hlt => hω.1
        ⟨⟨⟨N, Nat.lt_succ_of_le hN⟩, _, mem_range_self i⟩, hlt⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact not_lt.1 fun hlt => hω.2
      ⟨⟨n, ⟨_, mem_range_self i⟩, _, mem_range_self i⟩, hlt⟩
  have hB₁ : μ B₁ ≤ ENNReal.ofReal (exp (-2 * 2 ^ m)) :=
    (measure_exists_mul_lt_le fun e : E₁ => h e.2 t₀).trans (tsum_direct_links_le hfin hcard m)
  have hB₂ : μ B₂ ≤ ENNReal.ofReal (4 / 3 * exp (-2 * 2 ^ m)) :=
    (measure_exists_mul_lt_le fun e : E₂ => h e.2.2 e.2.1).trans (tsum_tail_links_le hfin hcard m)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hB₁ hB₂).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hxm : (x : ℝ) ^ 2 ≤ 2 ^ m := by exact_mod_cast hk'.le
  have h1m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
  have h73 : 7 / 3 * exp (-2 ^ m) ≤ (1 : ℝ) := by
    have h3 : (7 / 3 : ℝ) ≤ exp (2 ^ m) := by
      linarith only [exp_le_exp.2 h1m, exp_one_gt_d9]
    rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    exact h3
  have hsplit : exp (-2 * 2 ^ m) = exp (-2 ^ m) * exp (-2 ^ m) := by
    rw [← exp_add]
    ring_nf
  calc exp (-2 * 2 ^ m) + 4 / 3 * exp (-2 * 2 ^ m)
      = 7 / 3 * exp (-2 ^ m) * exp (-2 ^ m) := by rw [hsplit]; ring
    _ ≤ 1 * exp (-2 ^ m) := mul_le_mul_of_nonneg_right h73 (exp_pos _).le
    _ ≤ exp (-(x : ℝ) ^ 2) := by
      rw [one_mul, exp_le_exp]
      linarith only [hxm]

end ProbabilityTheory

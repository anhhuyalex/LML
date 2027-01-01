/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Probability.Distributions.Binomial
import LeanMachineLearning.ForMathlib.Probability.Combinatorics.BinomialRandomGraph
import LeanMachineLearning.ForMathlib.Probability.Distributions.BinomialUpperTail
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGammaMap
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGammaQuantile
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The largest degree of the random graph `G(n, p)`

The degrees of `G(n, p)` are binomial. The sub-gamma tail of the binomial law and the union bound
give an upper bound for the largest degree, with the right first-order term
`n p + √(2 p (1 - p) n log n)`.

The next term of the largest degree is `-(log log n) √(p (1 - p) n / (8 log n))`. So the distance to
the first-order value is not of the order `a n √(p (1 - p) n / log n)` for every sequence `a n → ∞`.
For `p = 1 / 2` this is proved here with the sharp upper tail of fair coin tosses.

## Main results

* `SimpleGraph.binomialRandom_real_sqrt_add_le_iSup_degree_le`: the upper tail.
* `SimpleGraph.tendsto_binomialRandom_real_iSup_degree_ge`: the limit form.
* `SimpleGraph.tendsto_binomialRandom_half_real_abs_iSup_degree_sub_le`: the counterexample.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 6.14.
-/

open MeasureTheory Set Real unitInterval ProbabilityTheory Filter
open scoped NNReal Topology

public section

namespace SimpleGraph

/-- The union bound for the largest degree of `G(V, p)`. -/
theorem binomialRandom_real_le_iSup_degree_le {V : Type*} [Finite V] [Nonempty V] (p : I) (x : ℝ) :
    G(V, p).real {G | x ≤ ((⨆ v, (G.neighborSet v).ncard : ℕ) : ℝ)} ≤
      Nat.card V * Bin(Nat.card V - 1, p).real {k | x ≤ k} := by
  have := Fintype.ofFinite V
  have hsub : {G : SimpleGraph V | x ≤ ((⨆ v, (G.neighborSet v).ncard : ℕ) : ℝ)} ⊆
      ⋃ v, {G | x ≤ (G.neighborSet v).ncard} := fun G hG ↦ by
    obtain ⟨v, hv⟩ := exists_eq_ciSup_of_finite (f := fun v ↦ (G.neighborSet v).ncard)
    rw [mem_ofPred_eq, ← hv] at hG
    exact mem_iUnion.2 ⟨v, hG⟩
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  have hv (v : V) : G(V, p).real {G | x ≤ (G.neighborSet v).ncard} =
      Bin(Nat.card V - 1, p).real {k | x ≤ k} := by
    have h := map_measureReal_apply_of_aemeasurable
      (hasLaw_degree_binomialRandom (p := p) v).aemeasurable
      (MeasurableSet.of_discrete (s := {k : ℕ | x ≤ k}))
    rw [(hasLaw_degree_binomialRandom v).map_eq] at h
    exact h.symm
  simp [hv, Nat.card_eq_fintype_card]

/-- **The upper tail of the largest degree** of `G(V, p)` with `n` vertices, where `N = n - 1`: it
is at least `N p + √(2 N p (1 - p) (log n + s)) + (log n + s) / 3` with probability at most
`exp (-s)`. -/
theorem binomialRandom_real_sqrt_add_le_iSup_degree_le {V : Type*} [Finite V] [Nonempty V]
    (p : I) {s : ℝ} (hs : 0 ≤ s) :
    G(V, p).real {G | (Nat.card V - 1 : ℕ) * (p : ℝ) +
        (√(2 * ((Nat.card V - 1 : ℕ) * (p * (1 - p))) * (log (Nat.card V) + s)) +
          (log (Nat.card V) + s) / 3) ≤ ((⨆ v, (G.neighborSet v).ncard : ℕ) : ℝ)} ≤ exp (-s) := by
  have := Fintype.ofFinite V
  have hv (v : V) : TauCeti.HasSubgammaMGF
      (fun G : SimpleGraph V ↦ ((G.neighborSet v).ncard : ℝ) - (Nat.card V - 1 : ℕ) * p)
      ((Nat.card V - 1 : ℕ) * (unitInterval.toNNReal p * unitInterval.toNNReal (σ p))) 3⁻¹
      G(V, p) := by
    have hc : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, Nat.card V - 1, p) Bin(Nat.card V - 1, p) :=
      ⟨measurable_from_nat.aemeasurable, rfl⟩
    have hl := hc.comp (hasLaw_degree_binomialRandom (p := p) v)
    have h := hasSubgammaMGF_sub_map_cast_binomial (Nat.card V - 1) p
    rw [← hl.map_eq] at h
    exact (TauCeti.hasSubgammaMGF_map hl.aemeasurable (by fun_prop)).1 h
  refine (measureReal_mono fun G hG ↦ ?_).trans
    (TauCeti.HasSubgammaMGF.measureReal_exists_sqrt_add_le (s := Finset.univ) (fun v _ ↦ hv v)
      (.inr (by norm_num)) hs)
  obtain ⟨v, hv⟩ := exists_eq_ciSup_of_finite (f := fun v ↦ (G.neighborSet v).ncard)
  refine ⟨v, Finset.mem_univ v, ?_⟩
  rw [mem_ofPred_eq, ← hv] at hG
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
  simp only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_inv, NNReal.coe_ofNat]
  rw [unitInterval.coe_toNNReal, unitInterval.coe_toNNReal, coe_symm_eq]
  rw [le_sub_iff_add_le', inv_mul_eq_div]
  exact hG

/-- The comparison of the two forms of the upper bound, for a variance `v ≥ 9 L ^ 3`. -/
private theorem sqrt_add_div_three_le {v L b : ℝ} (hL : 1 ≤ L) (hb : 1 ≤ b)
    (hv : 9 * L ^ 3 ≤ v) :
    √(2 * v * (L + b)) + (L + b) / 3 ≤ √(2 * v * L) + b * √(v / L) := by
  have hL0 : 0 < L := by linarith
  have hv0 : 0 ≤ v := le_trans (by positivity) hv
  set w := √(v / L) with hw
  have hw2 : w ^ 2 = v / L := sq_sqrt (by positivity)
  have hw3 : 3 * L ≤ w := by
    refine le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hL0]
    linarith
  set u := √(2 * v * L) with hu
  have hu2 : u ^ 2 = 2 * v * L := sq_sqrt (by positivity)
  have huw : 7 / 5 * v ≤ u * w := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow u, hu2, hw2]
    have : 2 * v * L * (v / L) = 2 * v ^ 2 := by field_simp
    rw [this]
    nlinarith [sq_nonneg v]
  have hsq : √(2 * v * (L + b)) ≤ u + 3 / 4 * (b * w) := by
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h1 := mul_le_mul_of_nonneg_left huw (by linarith : 0 ≤ b)
    have h2 := mul_nonneg hv0 (by linarith : 0 ≤ b)
    nlinarith [sq_nonneg (3 / 4 * (b * w))]
  have hlast : (L + b) / 3 ≤ 1 / 4 * (b * w) := by nlinarith
  linarith

/-- **The upper half of Exercise 6.14 of Boucheron, Lugosi and Massart.** If `a n → ∞`, then the
largest degree of `G(n, p)` is at least `n p + √(2 p (1 - p) n log n) + a n √(p (1 - p) n / log n)`
with a probability that tends to `0`. The probability `p` may depend on `n`, if `n p (1 - p)` grows
faster than `(log n) ^ 3`. -/
theorem tendsto_binomialRandom_real_iSup_degree_ge {p : ℕ → I} {a : ℕ → ℝ}
    (hp : Tendsto (fun n : ℕ ↦ n * (p n * (1 - p n) : ℝ) / log n ^ 3) atTop atTop)
    (ha : Tendsto a atTop atTop) :
    Tendsto (fun n : ℕ ↦ G(Fin n, p n).real {G | n * (p n : ℝ) +
      √(2 * p n * (1 - p n) * n * log n) + a n * √(p n * (1 - p n) * n / log n) ≤
        ((⨆ v, (G.neighborSet v).ncard : ℕ) : ℝ)}) atTop (𝓝 0) := by
  have hL : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦ exp (-(min (a n) (log n)))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_atTop_atTop.2 fun b ↦ by
      obtain ⟨i, hi⟩ := eventually_atTop.1
        ((ha.eventually_ge_atTop b).and (hL.eventually_ge_atTop b))
      exact ⟨i, fun n hn ↦ le_min (hi n hn).1 (hi n hn).2⟩)
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim
  filter_upwards [ha.eventually_ge_atTop 1, hL.eventually_ge_atTop 1,
    hp.eventually_ge_atTop 9, eventually_ne_atTop 0] with n h1 h2 h3 h4
  have : NeZero n := ⟨h4⟩
  set b := min (a n) (log n)
  have hb1 : 1 ≤ b := le_min h1 h2
  have hba : b ≤ a n := min_le_left _ _
  have hL0 : 0 < log n := by linarith
  have h := binomialRandom_real_sqrt_add_le_iSup_degree_le (V := Fin n) (p n) (s := b)
    (by linarith)
  rw [Nat.card_fin] at h
  refine (measureReal_mono fun G hG ↦ ?_).trans h
  rw [mem_ofPred_eq] at hG ⊢
  refine le_trans ?_ hG
  have hv0 : (0 : ℝ) ≤ p n * (1 - p n) * n :=
    mul_nonneg (mul_nonneg (p n).property.1 (sub_nonneg.2 (p n).property.2)) n.cast_nonneg
  have hv : 9 * log n ^ 3 ≤ p n * (1 - p n) * n := by
    rw [le_div_iff₀ (by positivity)] at h3
    linarith
  have hN : 2 * ((n - 1 : ℕ) * (p n * (1 - p n) : ℝ)) ≤ 2 * (p n * (1 - p n) * n) := by
    rw [mul_comm ((n - 1 : ℕ) : ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.sub_le n 1))
      (mul_nonneg (p n).property.1 (sub_nonneg.2 (p n).property.2))) zero_le_two
  have hmain := sqrt_add_div_three_le h2 hb1 hv
  have hsq : √(2 * ((n - 1 : ℕ) * (p n * (1 - p n))) * (log n + b)) ≤
      √(2 * (p n * (1 - p n) * n) * (log n + b)) := by gcongr
  have hu : √(2 * p n * (1 - p n) * n * log n) = √(2 * (p n * (1 - p n) * n) * log n) := by
    congr 1
    ring
  have hN' : ((n - 1 : ℕ) : ℝ) * p n ≤ n * p n :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le n 1)) (p n).property.1
  have haw := mul_le_mul_of_nonneg_right hba (sqrt_nonneg (p n * (1 - p n) * n / log n))
  rw [hu]
  linarith

/-- The exponent in the tail bound, with the number `n` of vertices, `L = log n` and `l = log L`. -/
private theorem le_sq_div_add {n L l u r w : ℝ} (hL : 1 ≤ L) (hn : 2 * L ^ 3 ≤ n) (hl : 0 ≤ l)
    (hlL : l ≤ L) (hu0 : 0 ≤ u) (hr0 : 0 ≤ r) (hu : u ^ 2 = n * L / 2) (hr : r ^ 2 = n / (4 * L))
    (hw : w = u - l / 4 * r) :
    u / 2 ≤ w ∧ 0 < w ∧ L - 3 / 8 * l - 1 ≤ w ^ 2 / ((n - 1) / 2 + w) := by
  have hL0 : 0 < L := by linarith
  have hn2 : 2 ≤ n := by nlinarith [one_le_pow₀ hL (n := 3)]
  have hru : r * L ≤ u := by
    refine le_of_sq_le_sq ?_ hu0
    rw [mul_pow, hr, hu]
    have : n / (4 * L) * L ^ 2 = n * L / 4 := by field_simp
    rw [this]
    nlinarith
  have hru2 : r * u ≤ 3 / 8 * n := by
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [mul_pow, hr, hu]
    have : n / (4 * L) * (n * L / 2) = n ^ 2 / 8 := by field_simp; norm_num
    rw [this]
    nlinarith
  have hlr : l * r ≤ u := (mul_le_mul_of_nonneg_right hlL hr0).trans (by linarith)
  have hwu : w ≤ u := by nlinarith [mul_nonneg hl hr0]
  have hw2 : n * L / 2 - 3 / 16 * n * l ≤ w ^ 2 := by
    rw [hw, ← hu]
    nlinarith [sq_nonneg (l / 4 * r), mul_le_mul_of_nonneg_left hru2 hl]
  have hLu : L * u ≤ n / 2 := by
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [mul_pow, hu]
    nlinarith
  have h34 : 3 / 4 * u ≤ w := by rw [hw]; linarith
  have hu1 : 1 ≤ u := by
    refine le_of_sq_le_sq ?_ hu0
    rw [hu]
    nlinarith
  refine ⟨by linarith, by linarith, ?_⟩
  rw [le_div_iff₀ (by linarith)]
  have h5 : (L - 3 / 8 * l) * w ≤ L * u := by
    have : 0 ≤ l * w := mul_nonneg hl (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hwu hL0.le]
  have h6 : 0 ≤ L - 3 / 8 * l := by linarith
  nlinarith

/-- The factor in front of the exponential function in the tail bound. -/
private theorem one_add_div_div_le {m L u w : ℝ} (hL0 : 0 < L) (hm : L ≤ m) (hw0 : 0 < w)
    (hwu : u / 2 ≤ w) (hu0 : 0 ≤ u) (hu : u ^ 2 = (2 * m + 1) * L / 2) :
    (1 + m / w) / (2 * √(π * m)) ≤ 2 * L ^ (-(1 / 2) : ℝ) := by
  have hm0 : 0 < m := hL0.trans_le hm
  set q := √(m / L) with hq
  have hq1 : 1 ≤ q := one_le_sqrt.2 ((one_le_div hL0).2 hm)
  have hq2 : q ^ 2 = m / L := sq_sqrt (by positivity)
  have hqL : q * L ≤ u := by
    refine le_of_sq_le_sq ?_ hu0
    rw [mul_pow, hq2, hu]
    have : (m : ℝ) / L * L ^ 2 = m * L := by field_simp
    rw [this]
    nlinarith
  have h1 : m / w ≤ 2 * q := by
    rw [div_le_iff₀ hw0]
    have : (m : ℝ) = q * (q * L) := by
      rw [← mul_assoc, ← sq, hq2, div_mul_cancel₀ _ hL0.ne']
    nlinarith
  have h2 : 3 / 2 * (q * √L) ≤ √(π * m) := by
    refine le_sqrt_of_sq_le ?_
    rw [mul_pow, mul_pow, hq2]
    rw [sq_sqrt hL0.le, div_mul_cancel₀ _ hL0.ne']
    nlinarith [pi_gt_three]
  have hsL : 0 < √L := sqrt_pos.2 hL0
  rw [rpow_neg hL0.le, ← sqrt_eq_rpow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hsL]
  nlinarith

/-- **The largest degree of `G(n, 1/2)` is rarely close to the first-order value**: for the odd
number `n = 2 m + 1` of vertices and `L = log n` large, it is at least
`n / 2 + √(n L / 2) - (log L / 4) √(n / (4 L))` with probability at most `2 e L ^ (-1 / 8)`. -/
theorem binomialRandom_half_real_sub_le_iSup_degree_le {m : ℕ} {L : ℝ}
    (hL : L = log (2 * m + 1 : ℕ)) (hL1 : 1 ≤ L)
    (hn : 2 * L ^ 3 ≤ (2 * m + 1 : ℕ)) (hm : L ≤ m) :
    G(Fin (2 * m + 1), half).real {G | (2 * m + 1 : ℕ) / 2 + √((2 * m + 1 : ℕ) * L / 2) -
      log L / 4 * √((2 * m + 1 : ℕ) / (4 * L)) ≤ ((⨆ v, (G.neighborSet v).ncard : ℕ) : ℝ)} ≤
      2 * exp 1 * L ^ (-(1 / 8) : ℝ) := by
  have hL0 : 0 < L := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  set n : ℝ := ((2 * m + 1 : ℕ) : ℝ) with hndef
  have hn' : n = 2 * m + 1 := by rw [hndef]; push_cast; ring
  have hn0 : 0 < n := by rw [hn']; positivity
  set u := √(n * L / 2) with hu
  set w := u - log L / 4 * √(n / (4 * L)) with hw
  obtain ⟨hwu, hw0, hkey⟩ := le_sq_div_add (r := √(n / (4 * L))) hL1 hn (log_nonneg hL1)
    (log_le_self hL0.le) (sqrt_nonneg _) (sqrt_nonneg _) (sq_sqrt (by positivity))
    (sq_sqrt (by positivity)) hw
  have hmn : (n - 1) / 2 = m := by rw [hn']; ring
  rw [hmn] at hkey
  have hsub : {G : SimpleGraph (Fin (2 * m + 1)) | n / 2 + u - log L / 4 * √(n / (4 * L)) ≤
      ((⨆ v, (G.neighborSet v).ncard : ℕ) : ℝ)} ⊆
      {G | m + w ≤ ((⨆ v, (G.neighborSet v).ncard : ℕ) : ℝ)} := fun G hG ↦ by
    rw [mem_ofPred_eq] at hG ⊢
    refine le_trans ?_ hG
    rw [hw, hn']
    linarith
  refine (measureReal_mono hsub).trans ((binomialRandom_real_le_iSup_degree_le _ _).trans ?_)
  rw [Nat.card_fin, Nat.add_sub_cancel, ← hndef]
  have hpre := one_add_div_div_le hL0 hm hw0 hwu (sqrt_nonneg _)
    ((sq_sqrt (by positivity)).trans (by rw [hn']))
  have hexp : exp (-(w ^ 2 / (m + w))) ≤ exp 1 * L ^ (3 / 8 : ℝ) * n⁻¹ := by
    have h1 : exp 1 * L ^ (3 / 8 : ℝ) * n⁻¹ = exp (1 + log L * (3 / 8) - L) := by
      rw [exp_sub, exp_add, ← rpow_def_of_pos hL0, div_eq_mul_inv]
      congr 2
      rw [hL, exp_log hn0]
    rw [h1]
    exact exp_le_exp.2 (by linarith)
  calc n * Bin(2 * m, half).real {k : ℕ | (m : ℝ) + w ≤ k}
      ≤ n * ((1 + m / w) / (2 * √(π * m)) * exp (-(w ^ 2 / (m + w)))) := by
        gcongr
        exact binomial_half_real_le m hw0
    _ ≤ n * (2 * L ^ (-(1 / 2) : ℝ) * (exp 1 * L ^ (3 / 8 : ℝ) * n⁻¹)) := by gcongr
    _ = 2 * exp 1 * (L ^ (-(1 / 2) : ℝ) * L ^ (3 / 8 : ℝ)) * (n * n⁻¹) := by ring
    _ = _ := by
      rw [← rpow_add hL0, mul_inv_cancel₀ hn0.ne', mul_one]
      norm_num

/-- **Exercise 6.14 of Boucheron, Lugosi and Massart is false for slowly growing sequences.** For
`p = 1 / 2` and every sequence with `a n ≤ log (log n) / 4` for large `n`, the probability that the
largest degree `D` satisfies `|D - n p - √(2 p (1 - p) n log n)| ≤ a n √(p (1 - p) n / log n)` tends
to `0` along the odd numbers, and not to `1`. -/
theorem tendsto_binomialRandom_half_real_abs_iSup_degree_sub_le {a : ℕ → ℝ}
    (ha : ∀ᶠ n : ℕ in atTop, a n ≤ log (log n) / 4) :
    Tendsto (fun m : ℕ ↦ G(Fin (2 * m + 1), half).real {G |
      |((⨆ v, (G.neighborSet v).ncard : ℕ) : ℝ) - (2 * m + 1 : ℕ) * (half : I) -
        √(2 * (half : I) * (1 - (half : I)) * (2 * m + 1 : ℕ) * log (2 * m + 1 : ℕ))| ≤
      a (2 * m + 1) * √((half : I) * (1 - (half : I)) * (2 * m + 1 : ℕ) / log (2 * m + 1 : ℕ))})
      atTop (𝓝 0) := by
  have hn : Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ (by omega : m ≤ 2 * m + 1)) tendsto_id
  have hnR : Tendsto (fun m : ℕ ↦ ((2 * m + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hL : Tendsto (fun m : ℕ ↦ log (2 * m + 1 : ℕ)) atTop atTop := tendsto_log_atTop.comp hnR
  have hlim : Tendsto (fun m : ℕ ↦ 2 * exp 1 * log (2 * m + 1 : ℕ) ^ (-(1 / 8) : ℝ)) atTop
      (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hL).const_mul
      (2 * exp 1)
  have h3 : ∀ᶠ m : ℕ in atTop, log (2 * m + 1 : ℕ) ^ 3 ≤ 1 / 2 * ((2 * m + 1 : ℕ) : ℝ) := by
    have h := ((isLittleO_log_rpow_rpow_atTop 3 one_pos).comp_tendsto hnR).bound
      (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [h, hL.eventually_ge_atTop 0] with m hm h0
    have h := (le_abs_self _).trans hm
    simp only [Function.comp_apply, rpow_one, norm_natCast] at h
    exact_mod_cast h
  have h1 : ∀ᶠ m : ℕ in atTop, log (2 * m + 1 : ℕ) ≤ m := by
    filter_upwards [h3, hL.eventually_ge_atTop 2] with m hm h2
    push_cast at hm h2 ⊢
    nlinarith [mul_le_mul h2 h2 zero_le_two (by linarith : (0 : ℝ) ≤ log (2 * m + 1))]
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim
  filter_upwards [hn.eventually ha, hL.eventually_ge_atTop 1, h3, h1] with m ham hL1 hm3 hm1
  refine (measureReal_mono fun G hG ↦ ?_).trans
    (binomialRandom_half_real_sub_le_iSup_degree_le rfl hL1 (by linarith) hm1)
  rw [mem_ofPred_eq, abs_le, coe_half] at hG
  rw [mem_ofPred_eq]
  have e1 : 2 * (1 / 2 : ℝ) * (1 - 1 / 2) * (2 * m + 1 : ℕ) * log (2 * m + 1 : ℕ) =
      (2 * m + 1 : ℕ) * log (2 * m + 1 : ℕ) / 2 := by ring
  have e2 : (1 / 2 : ℝ) * (1 - 1 / 2) * (2 * m + 1 : ℕ) / log (2 * m + 1 : ℕ) =
      (2 * m + 1 : ℕ) / (4 * log (2 * m + 1 : ℕ)) := by ring
  rw [e1, e2] at hG
  have h5 := mul_le_mul_of_nonneg_right ham
    (sqrt_nonneg (((2 * m + 1 : ℕ) : ℝ) / (4 * log (2 * m + 1 : ℕ))))
  linarith [hG.1]

end SimpleGraph

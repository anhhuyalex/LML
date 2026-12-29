/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.MomentSeries
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingSharpnessLattice
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingHighFieldSeries
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExp
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import TauCeti.Analysis.Convex.Function.Topology
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingEnergy
public import TauCeti.Probability.Gibbs.Ising.CriticalBeta
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingCriticalBeta
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingUniquenessField
import Mathlib.Analysis.Convex.Deriv

/-!
# The critical temperature from the coefficients of the high-field series

The high-field series of the pressure of the Ising model on `ℤ^d` is
`p β h = c β + log (2 cosh h) - ∑_{k ≥ 1} μ β k wᵏ / (2 k)`, `w = 1 / cosh² h`, with decreasing
coefficients `μ β k ∈ [0, 1]`, `μ β 0 = 1`. Its partial sums `X_N β = ∑_{k ≤ N} μ β k` locate the
critical inverse temperature: for any `a N → ∞` with `a N = o(√N)`, the first `β ≥ 0` with
`a N ≤ X_N β` tends to `β_c`, for every `d ≥ 2`.

Below `β_c` the pressure is at most quadratic in `h` (sharpness), so `X_N β` stays bounded. Above
`β_c` the pressure has a corner at `h = 0`, so `X_N β ≥ m √N` for some `m > 0`. No continuity or
monotonicity of `X_N` in `β` is used.

## Main results

* `TauCeti.tendsto_sInf_highField_partialSum`.

## References

* B. Li, H. Li, Y. Qi, C. Sun, *An exact solution of the 3D Ising model*, arXiv 2612.31314,
  Theorem 8.1, for the cubic lattice and `a N = (N + 1) ^ (1/4)`. The proof here needs neither
  analyticity of the pressure near zero field nor a lower bound on the spontaneous magnetization.
* H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
  percolation and the Ising model*, Comm. Math. Phys. 343 (2016), 725–745.
-/

public section

open Filter Real Finset SimpleGraph MeasureTheory
open scoped Topology

namespace TauCeti

variable {d : ℕ} {β : ℝ} {a : ℕ → ℝ} {c h : ℝ} {p : ℝ → ℝ}

/-- The cube `{0, …, n - 1}^d`. -/
local notation "C[" n "]" => Fintype.piFinset fun _ : Fin d ↦ Ico (0 : ℤ) (n : ℕ)

/-- The partition function of `S`. -/
local notation "Z[" S ", " β ", " h "]" =>
  ∫ s, exp (SimpleGraph.isingEnergy
    (SimpleGraph.induce (SetLike.coe (S : Finset (Fin d → ℤ))) (latticeGraph d))
    (fun _ ↦ h) (fun _ ↦ β) s) ∂Measure.count

/-- The series `∑_{k ≥ 1} aₖ wᵏ / (2 k)`. -/
local notation "S[" a ", " w "]" => ∑' k : ℕ, a (k + 1) * w ^ (k + 1) / (2 * (k + 1))

/-- The pressure given by the coefficients `a` and the constant `c`. -/
local notation "P[" a ", " c "]" => fun h : ℝ ↦ c + log (2 * cosh h) - S[a, 1 / cosh h ^ 2]

/-- The derivative of the series form of the pressure is `tanh h ∑ₖ aₖ wᵏ`. -/
private lemma hasDerivAt_series_pressure (h0 : a 0 = 1) (ha : ∀ k, a k ∈ Set.Icc (0 : ℝ) 1)
    (c : ℝ) (hh : 0 < h) :
    HasDerivAt P[a, c] (tanh h * ∑' k : ℕ, a k * (1 / cosh h ^ 2) ^ k) h := by
  have hw1 : 1 / cosh h ^ 2 < 1 :=
    (div_lt_one (pow_pos (cosh_pos h) 2)).2 (one_lt_pow₀ (one_lt_cosh.2 hh.ne') two_ne_zero)
  have hs : Summable fun k ↦ a k * (1 / cosh h ^ 2) ^ k :=
    .of_nonneg_of_le (fun k ↦ mul_nonneg (ha k).1 (by positivity))
      (fun k ↦ mul_le_of_le_one_left (by positivity) (ha k).2)
      (summable_geometric_of_lt_one (by positivity) hw1)
  rw [hs.tsum_eq_zero_add, h0, one_mul, pow_zero]
  exact Ising.hasDerivAt_highField_pressure ha c hh.ne'

/-- The series form of the pressure is even in the field. -/
private lemma series_pressure_neg (hp : ∀ h, p h = P[a, c] h) (h : ℝ) : p (-h) = p h := by
  rw [hp, hp]
  simp only [cosh_neg]

/-- A convex even function is minimal at `0`. -/
private lemma apply_zero_le_of_convexOn (hconv : ConvexOn ℝ Set.univ p)
    (heven : ∀ h, p (-h) = p h) (h : ℝ) : p 0 ≤ p h := by
  have h2 := hconv.2 (Set.mem_univ h) (Set.mem_univ (-h)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [heven, smul_eq_mul] at h2
  rw [show (1 / 2 : ℝ) * h + 1 / 2 * -h = 0 by ring] at h2
  linarith

/-- **A corner of the pressure** bounds the derivative away from `0`. -/
private lemma exists_le_deriv_of_not_differentiableAt (hconv : ConvexOn ℝ Set.univ p)
    (heven : ∀ h, p (-h) = p h) (hnd : ¬DifferentiableAt ℝ p 0) {p' : ℝ → ℝ}
    (hp' : ∀ h, 0 < h → HasDerivAt p (p' h) h) : ∃ m > 0, ∀ h, 0 < h → m ≤ p' h := by
  by_contra! H
  refine hnd (HasDerivAt.differentiableAt (f' := 0) (hasDerivAt_iff_isLittleO_nhds_zero.2 ?_))
  refine Asymptotics.isLittleO_iff.2 fun m hm ↦ ?_
  obtain ⟨h₀, hh₀, hlt⟩ := H m hm
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hh₀] with x hx
  rw [zero_add, smul_zero, sub_zero, norm_of_nonneg
    (sub_nonneg.2 (apply_zero_le_of_convexOn hconv heven x))]
  have habs : p x = p |x| := by
    obtain hx' | hx' := abs_choice x <;> rw [hx']
    rw [heven]
  have hxh : |x| < h₀ := by simpa using hx
  rw [habs, Real.norm_eq_abs]
  obtain h0 | h0 := (abs_nonneg x).eq_or_lt
  · simp [← h0]
  have h1 := hconv.slope_le_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ _) h0 (hp' _ h0)
  rw [slope_def_field, sub_zero, div_le_iff₀ h0] at h1
  have hmono : p' |x| ≤ p' h₀ :=
    (hconv.le_slope_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) hxh (hp' _ h0)).trans
      (hconv.slope_le_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) hxh (hp' _ hh₀))
  exact h1.trans (mul_le_mul_of_nonneg_right (hmono.trans hlt.le) h0.le)

/-- The limit of the finite-volume pressures is convex in the field. -/
private lemma convexOn_of_tendsto_pressure
    (hp : ∀ h, Tendsto (fun n : ℕ ↦ log Z[C[n], β, h] / #(C[n])) atTop (𝓝 (p h))) :
    ConvexOn ℝ Set.univ p := by
  refine TauCeti.convexOn_of_tendsto (.of_forall fun n ↦ ?_) fun h _ ↦ hp h
  have hn : ConvexOn ℝ Set.univ fun h : ℝ ↦ log Z[C[n], β, h] := by
    have : NeZero (Measure.count : Measure ((SetLike.coe (C[n]) : Set (Fin d → ℤ)) → ℤˣ)) :=
      ⟨fun h0 ↦ by simpa using congr($h0 {fun _ ↦ 1})⟩
    refine convexOn_log_integral_exp convex_univ (fun σ ↦ ?_) fun _ _ ↦ .of_finite
    set H := SimpleGraph.induce (SetLike.coe (C[n]) : Set (Fin d → ℤ)) (latticeGraph d)
    have e : (fun h : ℝ ↦ H.isingEnergy (fun _ ↦ h) (fun _ ↦ β) σ) =
        fun h ↦ H.isingEnergy 0 (fun _ ↦ β) σ + LinearMap.mulRight ℝ (∑ x, ((σ x : ℤ) : ℝ)) h := by
      funext h
      simp only [isingEnergy_apply, Pi.zero_apply, zero_mul, sum_const_zero,
        LinearMap.mulRight_apply, mul_sum]
      ring
    rw [e]
    exact (convexOn_const _ convex_univ).add (LinearMap.convexOn _ convex_univ)
  refine (hn.smul (inv_nonneg.2 (Nat.cast_nonneg #(C[n])))).congr fun h _ ↦ ?_
  simp only [smul_eq_mul, inv_mul_eq_div]

/-- `tanh h / h → 1` as `h → 0`. -/
private lemma tendsto_tanh_div : Tendsto (fun h : ℝ ↦ tanh h / h) (𝓝[>] 0) (𝓝 1) := by
  have h1 : HasDerivAt tanh 1 0 := by
    have h2 := (hasDerivAt_sinh 0).div (hasDerivAt_cosh 0) (cosh_pos 0).ne'
    simp only [cosh_zero, sinh_zero, mul_one, mul_zero, sub_zero, one_pow, div_one] at h2
    exact h2.congr_of_eventuallyEq (.of_forall fun x ↦ tanh_eq_sinh_div_cosh x)
  have h3 := h1.tendsto_slope_zero_right
  refine h3.congr fun x ↦ ?_
  rw [zero_add, tanh_zero, sub_zero, smul_eq_mul, inv_mul_eq_div]

/-- **A quadratic bound on the pressure bounds the partial sums** of the coefficients. -/
private lemma sum_range_le_of_pressure_le_mul_sq {K : ℝ} (h0 : a 0 = 1)
    (ha : ∀ k, a k ∈ Set.Icc (0 : ℝ) 1) (hp : ∀ h, p h = P[a, c] h)
    (hconv : ConvexOn ℝ Set.univ p) (hK : ∀ h, 0 ≤ h → p h - p 0 ≤ K * h ^ 2) (N : ℕ) :
    ∑ k ∈ range (N + 1), a k ≤ 4 * K := by
  have key (h : ℝ) (hh : 0 < h) :
      (1 / cosh h ^ 2) ^ N * (∑ k ∈ range (N + 1), a k) * (tanh h / h) ≤ 4 * K := by
    have hw0 : 0 ≤ 1 / cosh h ^ 2 := by positivity
    have hw1 : 1 / cosh h ^ 2 < 1 :=
      (div_lt_one (pow_pos (cosh_pos h) 2)).2 (one_lt_pow₀ (one_lt_cosh.2 hh.ne') two_ne_zero)
    have hs : Summable fun k ↦ a k * (1 / cosh h ^ 2) ^ k :=
      .of_nonneg_of_le (fun k ↦ mul_nonneg (ha k).1 (pow_nonneg hw0 _))
        (fun k ↦ mul_le_of_le_one_left (pow_nonneg hw0 _) (ha k).2)
        (summable_geometric_of_lt_one hw0 hw1)
    have hX : (1 / cosh h ^ 2) ^ N * ∑ k ∈ range (N + 1), a k ≤
        ∑' k, a k * (1 / cosh h ^ 2) ^ k := by
      rw [mul_sum]
      refine le_trans (sum_le_sum fun k hk ↦ ?_)
        (hs.sum_le_tsum (range (N + 1)) fun k _ ↦ mul_nonneg (ha k).1 (pow_nonneg hw0 _))
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hw0 hw1.le
        (Nat.lt_succ_iff.1 (mem_range.1 hk))) (ha k).1
    have hd : HasDerivAt p (tanh h * ∑' k, a k * (1 / cosh h ^ 2) ^ k) h := by
      rw [funext hp]
      exact hasDerivAt_series_pressure h0 ha c hh
    have h1 := hconv.le_slope_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _)
      (show h < 2 * h by linarith) hd
    rw [slope_def_field, show 2 * h - h = h by ring, le_div_iff₀ hh] at h1
    have h2 := hK (2 * h) (by linarith)
    have h3 := apply_zero_le_of_convexOn hconv (series_pressure_neg hp) h
    have ht : 0 ≤ tanh h := by
      rw [tanh_eq_sinh_div_cosh]
      exact div_nonneg (sinh_nonneg_iff.2 hh.le) (cosh_pos h).le
    rw [mul_div_assoc', div_le_iff₀ hh, mul_comm _ (tanh h)]
    refine le_of_mul_le_mul_right ?_ hh
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX ht) hh.le]
  have hlim : Tendsto (fun h : ℝ ↦ (1 / cosh h ^ 2) ^ N * (∑ k ∈ range (N + 1), a k) *
      (tanh h / h)) (𝓝[>] 0) (𝓝 ((1 / cosh 0 ^ 2) ^ N * (∑ k ∈ range (N + 1), a k) * 1)) := by
    refine Tendsto.mul (Tendsto.mul_const _ ?_) tendsto_tanh_div
    exact ((tendsto_const_nhds.div ((continuous_cosh.pow 2).tendsto 0) (by simp)).pow N).mono_left
      nhdsWithin_le_nhds
  rw [cosh_zero, one_pow, div_one, one_pow, one_mul, mul_one] at hlim
  exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall key)

/-- **A corner of the pressure makes the partial sums grow** like `√N`. -/
private lemma exists_mul_sqrt_le_sum_range (h0 : a 0 = 1) (ha : ∀ k, a k ∈ Set.Icc (0 : ℝ) 1)
    (hanti : Antitone a) (hp : ∀ h, p h = P[a, c] h) (hconv : ConvexOn ℝ Set.univ p)
    (hnd : ¬DifferentiableAt ℝ p 0) :
    ∃ m > 0, ∀ N : ℕ, 0 < N → m * √(N + 1) ≤ ∑ k ∈ range (N + 1), a k := by
  obtain ⟨m, hm, hle⟩ := exists_le_deriv_of_not_differentiableAt hconv (series_pressure_neg hp)
    hnd (p' := fun h ↦ tanh h * ∑' k, a k * (1 / cosh h ^ 2) ^ k) fun h hh ↦ by
      rw [funext hp]
      exact hasDerivAt_series_pressure h0 ha c hh
  refine ⟨m, hm, fun N hN ↦ ?_⟩
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hs1 : 1 < √((N : ℝ) + 1) := by
    rw [lt_sqrt zero_le_one]
    linarith
  set t := (√((N : ℝ) + 1))⁻¹ with ht
  have ht1 : t ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (by positivity), inv_lt_one_of_one_lt₀ hs1⟩
  set h := artanh t with hh
  have htanh : tanh h = t := tanh_artanh ht1
  have hh0 : 0 < h := artanh_pos ⟨by positivity, ht1.2⟩
  have hw : 1 / cosh h ^ 2 = (N : ℝ) / (N + 1) := by
    have h2 : 1 / cosh h ^ 2 = 1 - tanh h ^ 2 := by
      rw [tanh_eq_sinh_div_cosh, div_pow, one_sub_div (pow_ne_zero 2 (cosh_pos h).ne'),
        cosh_sq_sub_sinh_sq]
    rw [h2, htanh, ht, inv_pow, sq_sqrt (by positivity)]
    field_simp
    ring
  have h3 := hle h hh0
  rw [htanh, hw] at h3
  have h4 := h3.trans (mul_le_mul_of_nonneg_left
    (tsum_mul_natCast_div_succ_pow_le_sum_range (fun k ↦ (ha k).1) hanti N) (by positivity))
  rwa [ht, inv_mul_eq_div, le_div_iff₀ (zero_lt_one.trans hs1)] at h4

/-- **The critical inverse temperature from the high-field series.** Let `μ β` be the decreasing
coefficients of the series of the pressure of the Ising model on `ℤ^d`, `d ≥ 2`, at inverse
temperature `β`, and let `a N → ∞` with `a N = o(√N)`. Then the first `β ≥ 0` at which
`∑_{k ≤ N} μ β k` reaches `a N` tends to the critical inverse temperature. -/
theorem tendsto_sInf_highField_partialSum (hd : 2 ≤ d) {μ : ℝ → ℕ → ℝ}
    (hμ : ∀ β, 0 ≤ β → μ β 0 = 1 ∧ (∀ k, μ β k ∈ Set.Icc (0 : ℝ) 1) ∧ Antitone (μ β) ∧
      ∃ c, ∀ h, Tendsto (fun n : ℕ ↦ log Z[C[n], β, h] / #(C[n])) atTop (𝓝 (P[μ β, c] h)))
    {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    (ha' : Tendsto (fun N : ℕ ↦ a N / √(N + 1)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ sInf {β : ℝ | 0 ≤ β ∧ a N ≤ ∑ k ∈ range (N + 1), μ β k}) atTop
      (𝓝 (isingCriticalBeta d).toReal) := by
  have htop : isingCriticalBeta d ≠ ⊤ := (isingCriticalBeta_lt_top hd).ne
  have hmem (b : ℝ) (hb : (isingCriticalBeta d).toReal < b) :
      ∀ᶠ N : ℕ in atTop, 0 ≤ b ∧ a N ≤ ∑ k ∈ range (N + 1), μ b k := by
    have hb0 : 0 ≤ b := ENNReal.toReal_nonneg.trans hb.le
    obtain ⟨h0, hI, hanti, c, hp⟩ := hμ b hb0
    have hnd := not_differentiableAt_isingPressure_of_criticalBeta_lt hb0
      ((ENNReal.lt_ofReal_iff_toReal_lt htop).2 hb) hp
    obtain ⟨m, hm, hle⟩ := exists_mul_sqrt_le_sum_range (p := P[μ b, c]) h0 hI hanti
      (fun _ ↦ rfl) (convexOn_of_tendsto_pressure hp) hnd
    filter_upwards [ha'.eventually_le_const hm, eventually_gt_atTop 0] with N hN hN0
    exact ⟨hb0, ((div_le_iff₀ (by positivity)).1 hN).trans (hle N hN0)⟩
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨b', hbb', hb'⟩ := exists_between hb
    have hset : ∀ᶠ N : ℕ in atTop,
        {β : ℝ | 0 ≤ β ∧ a N ≤ ∑ k ∈ range (N + 1), μ β k}.Nonempty :=
      (hmem _ (lt_add_one _)).mono fun N h ↦ ⟨_, h⟩
    obtain hneg | hb'0 := lt_or_ge b' 0
    · filter_upwards [hset] with N hN
      exact hbb'.trans_le (hneg.le.trans (Real.sInf_nonneg fun x hx ↦ hx.1))
    have hc : ENNReal.ofReal b' < isingCriticalBeta d :=
      (ENNReal.ofReal_lt_iff_lt_toReal hb'0 htop).2 hb'
    obtain ⟨K, hK⟩ := exists_pressure_sub_le_mul_sq_of_lt_criticalBeta hb'0 hc
    filter_upwards [hset, ha.eventually_gt_atTop (4 * K)] with N hN haN
    refine hbb'.trans_le (le_csInf hN fun β hβ ↦ ?_)
    by_contra! hlt
    obtain ⟨h0, hI, -, c, hp⟩ := hμ β hβ.1
    exact (hβ.2.trans (sum_range_le_of_pressure_le_mul_sq (p := P[μ β, c]) h0 hI (fun _ ↦ rfl)
      (convexOn_of_tendsto_pressure hp) (hK β ⟨hβ.1, hlt.le⟩ _ hp) N)).not_gt haN
  · obtain ⟨b', hb', hb'b⟩ := exists_between hb
    filter_upwards [hmem b' hb'] with N hN
    have hbdd : BddBelow {β : ℝ | 0 ≤ β ∧ a N ≤ ∑ k ∈ range (N + 1), μ β k} :=
      ⟨0, fun x hx ↦ hx.1⟩
    exact (csInf_le hbdd hN).trans_lt hb'b

end TauCeti

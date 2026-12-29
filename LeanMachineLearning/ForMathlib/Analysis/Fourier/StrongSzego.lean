/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Fourier.ToeplitzHolomorphicSymbol
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.ToeplitzMultiplicative
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.Complex.Taylor.CauchyEstimate
import TauCeti.Analysis.SpecialFunctions.Complex.Log.OneAddPow
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import TauCeti.Analysis.Analytic.TaylorSeries
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.DetOneAdd
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.ToeplitzWienerHopf

/-!
# Szegő's strong limit theorem for holomorphically factorized symbols

Let `f`, `g` be holomorphic on a disc of radius greater than `1` with `f 0 = g 0 = 0`, with
Taylor coefficients `f_k`, `g_k`. The Toeplitz determinants of the symbol
`θ ↦ exp (f(e^{iθ}) + g(e^{-iθ}))` tend to `exp (∑ k f_k g_k)`.

The proof takes `N`-th roots: by multiplicativity the limit is `E_N ^ (N ^ 2)`, where `E_N` is the
limit for `f / N`, `g / N`, and `E_N = 1 + (∑ k f_k g_k) / N ^ 2 + o(N ^ (-2))`.

## Main results

* `Complex.tendsto_det_toeplitz_fourierCoeffOn_exp`: the strong limit theorem.

## References

* G. Szegő, *On certain Hermitian forms associated with the Fourier series of a positive
  function*, Comm. Sém. Math. Univ. Lund (1952), 228–238.
* H. Widom, *Asymptotic behavior of block Toeplitz matrices and determinants II*,
  Adv. Math. 21 (1976), 1–29.
* A. Böttcher, B. Silbermann, *Analysis of Toeplitz Operators*, 2nd ed., Springer (2006),
  Chapter 10.
-/

public section

open Complex Filter Finset Matrix Metric PowerSeries
open scoped Topology Real

namespace Complex

variable {f g : ℂ → ℂ} {r M : ℝ}

/-- The Taylor series of `exp ∘ (c f)`. -/
local notation "E[" c ", " f "]" => TauCeti.taylorSeries (fun z ↦ exp (c * f z)) (0 : ℂ)

section Bounds

variable (hr : 1 < r) (hf : DifferentiableOn ℂ f (ball 0 r)) (hf0 : f 0 = 0)
  (hM : ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ M) {c : ℂ}

include hr hf

private lemma analyticAt_exp (c : ℂ) : AnalyticAt ℂ (fun z ↦ exp (c * f z)) 0 :=
  ((hf.const_mul c).cexp.analyticAt (ball_mem_nhds _ (zero_lt_one.trans hr)))

include hM in
private lemma norm_coeff_exp_le (hc : ‖c‖ ≤ 1) (n : ℕ) :
    ‖coeff n E[c, f]‖ ≤ Real.exp M * r⁻¹ ^ n := by
  rw [inv_pow, ← div_eq_mul_inv]
  refine (hf.const_mul c).cexp.norm_coeff_taylorSeries_le_of_forall_mem_ball_norm_le
    (zero_lt_one.trans hr) (fun z hz ↦ ?_) n
  rw [norm_exp]
  refine Real.exp_le_exp.2 ((re_le_norm _).trans ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hM z hz)

omit hr hf in
include hf0 in
private lemma coeff_zero_exp (c : ℂ) : coeff 0 E[c, f] = 1 := by
  rw [TauCeti.coeff_taylorSeries, Function.iterate_zero_apply, hf0, mul_zero, exp_zero]

private lemma exp_mul_exp_neg (c : ℂ) : E[c, f] * E[-c, f] = 1 := by
  rw [← TauCeti.taylorSeries_mul (analyticAt_exp hr hf c) (analyticAt_exp hr hf (-c))]
  have h : ((fun z ↦ exp (c * f z)) * fun z ↦ exp (-c * f z)) = fun _ ↦ 1 := by
    funext z
    rw [Pi.mul_apply, ← exp_add, neg_mul, add_neg_cancel, exp_zero]
  rw [h, TauCeti.taylorSeries_const, map_one]

private lemma exp_pow (c : ℂ) (k : ℕ) : E[c, f] ^ k = E[k * c, f] := by
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul, exp_zero, TauCeti.taylorSeries_const, map_one]
  | succ k ih =>
    rw [pow_succ, ih, ← TauCeti.taylorSeries_mul (analyticAt_exp hr hf _)
      (analyticAt_exp hr hf c)]
    congr 1
    funext z
    rw [Pi.mul_apply, ← exp_add]
    congr 1
    push_cast
    ring

include hM in
/-- To second order in `c`, the Taylor coefficients of `exp ∘ (c f)` are those of `1 + c f`. -/
private lemma norm_coeff_exp_sub_le (hc : ‖c‖ * M ≤ 1) (n : ℕ) :
    ‖coeff n E[c, f] - coeff n (1 : PowerSeries ℂ) - c * coeff n (TauCeti.taylorSeries f 0)‖ ≤
      (‖c‖ * M) ^ 2 * r⁻¹ ^ n := by
  have hr0 := zero_lt_one.trans hr
  have hfa : AnalyticAt ℂ f 0 := hf.analyticAt (ball_mem_nhds _ hr0)
  set h : ℂ → ℂ := fun z ↦ exp (c * f z) - 1 - c * f z with hh
  have hd : DifferentiableOn ℂ h (ball 0 r) :=
    (((hf.const_mul c).cexp).sub_const 1).sub (hf.const_mul c)
  have hsplit : E[c, f] = TauCeti.taylorSeries h 0 + 1 + C c * TauCeti.taylorSeries f 0 := by
    have e : (fun z ↦ exp (c * f z)) = h + (fun _ ↦ 1) + (fun _ ↦ c) * f := by
      funext z
      simp only [hh, Pi.add_apply, Pi.mul_apply]
      ring
    have hha : AnalyticAt ℂ h 0 := hd.analyticAt (ball_mem_nhds _ hr0)
    rw [e, TauCeti.taylorSeries_add (hha.add analyticAt_const) (analyticAt_const.mul hfa),
      TauCeti.taylorSeries_add hha analyticAt_const,
      TauCeti.taylorSeries_mul analyticAt_const hfa, TauCeti.taylorSeries_const,
      TauCeti.taylorSeries_const, map_one]
  rw [hsplit, map_add, map_add, coeff_C_mul, inv_pow, ← div_eq_mul_inv]
  rw [show ∀ a b d : ℂ, a + b + d - b - d = a from fun _ _ _ ↦ by ring]
  refine hd.norm_coeff_taylorSeries_le_of_forall_mem_ball_norm_le hr0 (fun z hz ↦ ?_) n
  have hz' : ‖c * f z‖ ≤ ‖c‖ * M := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM z hz) (norm_nonneg _)
  exact (norm_exp_sub_one_sub_id_le (hz'.trans hc)).trans (pow_le_pow_left₀ (norm_nonneg _) hz' 2)

include hM in
/-- `N` times the `n`-th coefficient of `exp ∘ (f / N)`, for `n ≥ 1`. -/
private lemma norm_natCast_mul_coeff_exp_sub_le {N n : ℕ} (hN : M ≤ N) (hN0 : 0 < N)
    (hn : n ≠ 0) :
    ‖(N : ℂ) * coeff n E[(N : ℂ)⁻¹, f] - coeff n (TauCeti.taylorSeries f 0)‖ ≤
      M ^ 2 / N * r⁻¹ ^ n := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN0.ne'
  have hc : ‖(N : ℂ)⁻¹‖ = (N : ℝ)⁻¹ := by rw [norm_inv, norm_natCast]
  have h := norm_coeff_exp_sub_le hr hf hM (c := (N : ℂ)⁻¹)
    (by rw [hc, inv_mul_le_one₀ hNr]; exact hN) n
  rw [coeff_one, ite_eq_right hn, sub_zero, hc] at h
  have e : (N : ℂ) * coeff n E[(N : ℂ)⁻¹, f] - coeff n (TauCeti.taylorSeries f 0) =
      N * (coeff n E[(N : ℂ)⁻¹, f] - (N : ℂ)⁻¹ * coeff n (TauCeti.taylorSeries f 0)) := by
    rw [mul_sub, mul_inv_cancel_left₀ hNc]
  rw [e, norm_mul, norm_natCast]
  refine (mul_le_mul_of_nonneg_left h hNr.le).trans_eq ?_
  field_simp

end Bounds

/-- `det (1 + K) = 1 + tr K + O(‖K‖₁²)` for an infinite matrix with `‖K i j‖ ≤ c w_i w_j`. -/
private lemma norm_sub_one_sub_tsum_le (K : ℕ → ℕ → ℂ) {w : ℕ → ℝ} {c : ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hw : Summable w) (hc : 0 ≤ c) (hK : ∀ i j, ‖K i j‖ ≤ w i * w j * c)
    (hx : (∑' i, w i) ^ 2 * c ≤ 1) {e : ℂ}
    (he : Tendsto (fun n : ℕ ↦ (1 + Matrix.of fun i j : Fin n ↦ K i j).det) atTop (𝓝 e)) :
    ‖e - 1 - ∑' i, K i i‖ ≤ (Real.exp 1 + 2) * ((∑' i, w i) ^ 2 * c) ^ 2 := by
  have htr : Summable fun i ↦ K i i := by
    refine .of_norm_bounded ((hw.mul_left (∑' i, w i)).mul_right c) fun i ↦ (hK i i).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hw.le_tsum i fun j _ ↦ hw0 j) (hw0 i)) hc
  have htr' : Tendsto (fun n : ℕ ↦ (Matrix.of fun i j : Fin n ↦ K i j).trace) atTop
      (𝓝 (∑' i, K i i)) :=
    htr.hasSum.tendsto_sum_nat.congr fun n ↦ (Fin.sum_univ_eq_sum_range (fun i ↦ K i i) n).symm
  have hsum (n : ℕ) : ∑ i : Fin n, ∑ j : Fin n, ‖K i j‖ ≤ (∑' i, w i) ^ 2 * c := by
    refine le_trans (sum_le_sum fun (i : Fin n) _ ↦ sum_le_sum fun (j : Fin n) _ ↦ hK i j) ?_
    have h1 : ∑ i : Fin n, w i ≤ ∑' i, w i := by
      rw [Fin.sum_univ_eq_sum_range w]
      exact hw.sum_le_tsum _ fun i _ ↦ hw0 i
    have h2 : ∑ i : Fin n, ∑ j : Fin n, w i * w j * c = (∑ i : Fin n, w i) ^ 2 * c := by
      simp_rw [sq, sum_mul_sum, sum_mul]
    rw [h2]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sum_nonneg fun (i : Fin n) _ ↦ hw0 i) h1 2) hc
  refine le_of_tendsto ((he.sub_const 1).sub htr').norm (.of_forall fun n ↦ ?_)
  refine (norm_det_one_add_sub_one_sub_trace_le _ ((hsum n).trans hx)).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) (hsum n) 2) (by positivity)

/-- The dominating function of the dominated convergence is summable. -/
private lemma summable_mul_self_mul_geometric {w : ℕ → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw : Summable w)
    (C : ℝ) {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    Summable fun p : ℕ × ℕ ↦ w p.1 * w p.1 * C * q ^ p.2 := by
  have hw2 : Summable fun i ↦ w i * w i :=
    (hw.mul_of_nonneg hw hw0 hw0).comp_injective (i := fun i : ℕ ↦ (i, i))
      fun a b h ↦ (Prod.ext_iff.1 h).1
  have hg := summable_geometric_of_lt_one hq hq1
  refine .of_norm ?_
  refine ((hw2.mul_right |C|).mul_of_nonneg hg (fun i ↦ mul_nonneg (mul_nonneg (hw0 i) (hw0 i))
    (abs_nonneg C)) fun m ↦ pow_nonneg hq m).congr fun p ↦ ?_
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (mul_nonneg (hw0 _) (hw0 _)), Real.norm_eq_abs C,
    Real.norm_of_nonneg (pow_nonneg hq _)]

/-- The weight `(i + 1) ρ ^ (i + 1)` is summable. -/
private lemma summable_weight {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable fun i : ℕ ↦ ((i : ℝ) + 1) * ρ ^ (i + 1) := by
  have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := ρ)
    (by rwa [Real.norm_of_nonneg hρ])
  refine ((h1.add (summable_geometric_of_lt_one hρ hρ1)).mul_left ρ).congr fun i ↦ ?_
  rw [pow_one, pow_succ]
  ring

/-- `∑_{i, r} h (i + r + 1) = ∑_k k h k`. -/
private lemma tsum_prod_add_eq_tsum_mul (h : ℕ → ℂ)
    (hs : Summable fun p : ℕ × ℕ ↦ h (p.2 + 1 + p.1)) :
    ∑' p : ℕ × ℕ, h (p.2 + 1 + p.1) = ∑' k : ℕ, (k : ℂ) * h k := by
  set F : ℕ × ℕ → ℂ := fun p ↦ h (p.2 + 1 + p.1) with hF
  have hs' : Summable (F ∘ Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.2 hs
  have hfib (m : ℕ) :
      ∑' p : antidiagonal m, F (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd ⟨m, p⟩) =
      ((m + 1 : ℕ) : ℂ) * h (m + 1) := by
    rw [tsum_fintype]
    have hc (p : antidiagonal m) :
        F (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd ⟨m, p⟩) = h (m + 1) := by
      obtain ⟨p, hp⟩ := p
      rw [mem_antidiagonal] at hp
      change h (p.2 + 1 + p.1) = h (m + 1)
      congr 1
      omega
    rw [sum_congr rfl fun p _ ↦ hc p, sum_const, card_univ, Fintype.card_coe,
      Nat.card_antidiagonal, nsmul_eq_mul]
  have h2 : HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℂ) * h (m + 1)) (∑' p, F p) :=
    (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.2 hs.hasSum).sigma fun m ↦ by
      rw [← hfib m]
      exact (Summable.of_finite).hasSum
  have h3 := (hasSum_nat_add_iff (f := fun k : ℕ ↦ (k : ℂ) * h k) 1).1 h2
  rw [sum_range_one, Nat.cast_zero, zero_mul, add_zero] at h3
  exact h3.tsum_eq.symm

/-- The column of the Wiener–Hopf kernel: `∑_{p ≤ i} ψ'_{i-p} ψ_{m+1+p}`. -/
local notation "α[" ψ ", " ψ' "]" i:max m:max =>
  ∑ p ∈ range (i + 1), coeff (i - p) ψ' * coeff (m + 1 + p) ψ

section Kernel

variable (hr : 1 < r) (hf : DifferentiableOn ℂ f (ball 0 r)) (hf0 : f 0 = 0)
  (hM : ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ M)

include hr hf hM

/-- Uniformly in `N ≥ M`, `N` times the column of the kernel decays geometrically. -/
private lemma norm_natCast_mul_alpha_le {N : ℕ} (hN : M ≤ N) (hN1 : 1 ≤ N) (i m : ℕ) :
    ‖(N : ℂ) * α[E[(N : ℂ)⁻¹, f], E[-(N : ℂ)⁻¹, f]] i m‖ ≤
      (i + 1) * (Real.exp M * (M + M ^ 2) * r⁻¹ ^ (i + m + 1)) := by
  have hr0 := zero_lt_one.trans hr
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_ball_self hr0))
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hc : ‖-(N : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_neg, norm_inv, norm_natCast]
    exact inv_le_one_of_one_le₀ hNr
  have hψ (n : ℕ) (hn : n ≠ 0) :
      ‖(N : ℂ) * coeff n E[(N : ℂ)⁻¹, f]‖ ≤ (M + M ^ 2) * r⁻¹ ^ n := by
    have h1 := norm_natCast_mul_coeff_exp_sub_le hr hf hM hN (by omega) hn
    have h2 := hf.norm_coeff_taylorSeries_le_of_forall_mem_ball_norm_le hr0 hM n
    rw [div_eq_mul_inv, ← inv_pow] at h2
    refine (norm_le_norm_add_norm_sub' _ (coeff n (TauCeti.taylorSeries f 0))).trans ?_
    rw [add_mul]
    refine add_le_add h2 (h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
    exact div_le_self (sq_nonneg M) hNr
  rw [mul_sum]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (Real.exp M * (M + M ^ 2) * r⁻¹ ^ (i + m + 1))
    fun p hp ↦ ?_).trans_eq ?_
  · have hp' : p ≤ i := Nat.lt_succ_iff.1 (mem_range.1 hp)
    rw [mul_left_comm, norm_mul]
    refine (mul_le_mul (norm_coeff_exp_le hr hf hM hc _) (hψ _ (by omega)) (norm_nonneg _)
      (by positivity)).trans_eq ?_
    rw [mul_mul_mul_comm, ← pow_add]
    congr 2
    omega
  · rw [card_range, nsmul_eq_mul]
    push_cast
    ring

/-- `N` times the column of the kernel tends to the Hankel column of `f`. -/
private lemma tendsto_natCast_mul_alpha (i m : ℕ) :
    Tendsto (fun N : ℕ ↦ (N : ℂ) * α[E[(N : ℂ)⁻¹, f], E[-(N : ℂ)⁻¹, f]] i m) atTop
      (𝓝 (coeff (m + 1 + i) (TauCeti.taylorSeries f 0))) := by
  have hr0 := zero_lt_one.trans hr
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_ball_self hr0))
  have hψ (n : ℕ) (hn : n ≠ 0) :
      Tendsto (fun N : ℕ ↦ (N : ℂ) * coeff n E[(N : ℂ)⁻¹, f]) atTop
        (𝓝 (coeff n (TauCeti.taylorSeries f 0))) := by
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' (a := fun N : ℕ ↦ M ^ 2 / N * r⁻¹ ^ n)
      ?_ (by simpa using (tendsto_const_div_atTop_nhds_zero_nat (M ^ 2)).mul_const (r⁻¹ ^ n)))
    filter_upwards [eventually_ge_atTop (max 1 ⌈M⌉₊)] with N hN
    refine norm_natCast_mul_coeff_exp_sub_le hr hf hM ?_ (by omega) hn
    exact (Nat.le_ceil M).trans (by exact_mod_cast (le_max_right _ _).trans hN)
  have hψ' (n : ℕ) : Tendsto (fun N : ℕ ↦ coeff n E[-(N : ℂ)⁻¹, f]) atTop
      (𝓝 (coeff n (1 : PowerSeries ℂ))) := by
    have hinv : Tendsto (fun N : ℕ ↦ ‖-(N : ℂ)⁻¹‖ * M) atTop (𝓝 0) := by
      simpa [div_eq_inv_mul, mul_comm] using tendsto_const_div_atTop_nhds_zero_nat M
    have h0 : Tendsto (fun N : ℕ ↦ coeff n E[-(N : ℂ)⁻¹, f] - coeff n (1 : PowerSeries ℂ) -
        -(N : ℂ)⁻¹ * coeff n (TauCeti.taylorSeries f 0)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun N : ℕ ↦ (‖-(N : ℂ)⁻¹‖ * M) ^ 2 * r⁻¹ ^ n) ?_
        (by simpa using (hinv.pow 2).mul_const (r⁻¹ ^ n))
      filter_upwards [hinv.eventually_le_const zero_lt_one] with N hN
      exact norm_coeff_exp_sub_le hr hf hM hN n
    have h1 : Tendsto (fun N : ℕ ↦ -(N : ℂ)⁻¹ * coeff n (TauCeti.taylorSeries f 0)) atTop
        (𝓝 0) := by
      simpa using ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).neg).mul_const
        (coeff n (TauCeti.taylorSeries f 0))
    have h := (h0.add h1).add_const (coeff n (1 : PowerSeries ℂ))
    simp only [add_zero, zero_add] at h
    exact h.congr fun N ↦ by ring
  have hlim := tendsto_finsetSum (range (i + 1)) fun p (_ : p ∈ range (i + 1)) ↦
    (hψ' (i - p)).mul (hψ (m + 1 + p) (by omega))
  have e : ∑ p ∈ range (i + 1), coeff (i - p) (1 : PowerSeries ℂ) *
      coeff (m + 1 + p) (TauCeti.taylorSeries f 0) =
      coeff (m + 1 + i) (TauCeti.taylorSeries f 0) := by
    rw [sum_eq_single i fun p hp hpi ↦ ?_]
    · rw [Nat.sub_self, coeff_one, ite_eq_left rfl, one_mul]
    · exact fun h ↦ absurd (self_mem_range_succ i) h
    · have hp' : p ≤ i := Nat.lt_succ_iff.1 (mem_range.1 hp)
      rw [coeff_one, ite_eq_right (by omega), zero_mul]
  rw [e] at hlim
  refine hlim.congr fun N ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun p _ ↦ mul_left_comm _ _ _

end Kernel

/-- The Toeplitz matrix of the symbol `ψ(1/z) φ(z)`. -/
local notation "T[" φ ", " ψ ", " n "]" =>
  (Matrix.of fun i j : Fin (n + 1) ↦
    ∑' m : ℕ, coeff m (X ^ (i : ℕ) * ψ) * coeff m (X ^ (j : ℕ) * φ))

section Limit

variable {g : ℂ → ℂ} {e : ℂ} {N : ℕ}
  (hr : 1 < r) (hf : DifferentiableOn ℂ f (ball 0 r)) (hg : DifferentiableOn ℂ g (ball 0 r))
  (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hMf : ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ M)
  (hMg : ∀ z ∈ ball (0 : ℂ) r, ‖g z‖ ≤ M) (hMN : M ≤ N) (hN1 : 1 ≤ N)

include hr hf hg hf0 hg0 hMf hMg hN1

/-- **The `N`-th root**: if the Toeplitz determinants for `f / N`, `g / N` tend to `e`, those for
`f`, `g` tend to `e ^ (N * N)`. -/
private lemma tendsto_det_pow_mul_self
    (ht : Tendsto (fun n ↦ (T[E[(N : ℂ)⁻¹, f], E[(N : ℂ)⁻¹, g], n]).det) atTop (𝓝 e)) :
    Tendsto (fun n ↦ (T[E[1, f], E[1, g], n]).det) atTop (𝓝 (e ^ (N * N))) := by
  have hρ : 0 ≤ r⁻¹ := inv_nonneg.2 (zero_lt_one.trans hr).le
  have hρ1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hsmall {c : ℂ} (hc : ‖c‖ = (N : ℝ)⁻¹) : ‖c‖ ≤ 1 := hc.trans_le (inv_le_one_of_one_le₀ hNr)
  have hc : ‖(N : ℂ)⁻¹‖ = (N : ℝ)⁻¹ := by rw [norm_inv, norm_natCast]
  have hc' : ‖-(N : ℂ)⁻¹‖ = (N : ℝ)⁻¹ := by rw [norm_neg, hc]
  have hpow {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 r))
      (hMh : ∀ z ∈ ball (0 : ℂ) r, ‖h z‖ ≤ M) {c : ℂ} (hc : ‖c‖ = (N : ℝ)⁻¹) (j : ℕ)
      (hj : j ≤ N) (n : ℕ) : ‖coeff n (E[c, h] ^ j)‖ ≤ Real.exp M * r⁻¹ ^ n := by
    rw [exp_pow hr hh]
    refine norm_coeff_exp_le hr hh hMh ?_ n
    rw [norm_mul, norm_natCast, hc, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ (by exact_mod_cast hj) (Nat.cast_nonneg _)
  have hroot (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h (ball 0 r)) :
      E[(N : ℂ)⁻¹, h] ^ N = E[1, h] := by
    rw [exp_pow hr hh, mul_inv_cancel₀ hN0]
  have hN : N - 1 + 1 = N := by omega
  have h1 := tendsto_det_toeplitz_factorized_pow (k := N - 1)
    (exp_mul_exp_neg hr hf (N : ℂ)⁻¹) (exp_mul_exp_neg hr hg (N : ℂ)⁻¹)
    (coeff_zero_exp hf0 _) (coeff_zero_exp hg0 _)
    (norm_coeff_exp_le hr hf hMf (hsmall hc)) (norm_coeff_exp_le hr hf hMf (hsmall hc'))
    (hN.symm ▸ hpow hg hMg hc) (hN.symm ▸ hpow hg hMg hc') hρ hρ1 ht
  rw [hN, hroot g hg] at h1
  simp_rw [det_toeplitz_factorized_comm E[(N : ℂ)⁻¹, f]] at h1
  have h2 := tendsto_det_toeplitz_factorized_pow (k := N - 1) (φ' := E[-1, g])
    (exp_mul_exp_neg hr hg 1) (exp_mul_exp_neg hr hf (N : ℂ)⁻¹) (coeff_zero_exp hg0 _)
    (coeff_zero_exp hf0 _) (norm_coeff_exp_le hr hg hMg (by simp))
    (norm_coeff_exp_le hr hg hMg (by simp))
    (hN.symm ▸ hpow hf hMf hc) (hN.symm ▸ hpow hf hMf hc') hρ hρ1 h1
  rw [hN, hroot f hf, ← pow_mul] at h2
  simpa only [det_toeplitz_factorized_comm E[1, g]] using h2

omit hN1

omit hf0 hg0 in
/-- Uniform bound on the terms of `N ^ 2 K_N`. -/
private lemma norm_mul_alpha_le (N : ℕ) (hMN : M ≤ N) (hN1 : 1 ≤ N) (i j m : ℕ) :
    ‖((N : ℂ) * α[E[(N : ℂ)⁻¹, g], E[-(N : ℂ)⁻¹, g]] i m) *
        ((N : ℂ) * α[E[(N : ℂ)⁻¹, f], E[-(N : ℂ)⁻¹, f]] j m)‖ ≤
      ((i + 1) * r⁻¹ ^ (i + 1)) * ((j + 1) * r⁻¹ ^ (j + 1)) *
        (Real.exp M * (M + M ^ 2)) ^ 2 * (r⁻¹ ^ 2) ^ m := by
  have h1 := norm_natCast_mul_alpha_le hr hg hMg hMN hN1 i m
  refine (norm_mul_le _ _).trans ((mul_le_mul h1
    (norm_natCast_mul_alpha_le hr hf hMf hMN hN1 j m) (norm_nonneg _)
    ((norm_nonneg _).trans h1)).trans_eq ?_)
  rw [← pow_mul]
  ring

/-- The second-order estimate: `E_N = 1 + tr K_N + O(N ^ (-4))`. -/
private lemma exists_norm_sq_mul_sub_one_sub_le :
    ∃ A B : ℝ, ∀ N : ℕ, M ≤ N → 1 ≤ N → A / N ^ 2 ≤ 1 → ∀ e : ℂ,
      Tendsto (fun n ↦ (T[E[(N : ℂ)⁻¹, f], E[(N : ℂ)⁻¹, g], n]).det) atTop (𝓝 e) →
      ‖(N : ℂ) ^ 2 * (e - 1) - ∑' p : ℕ × ℕ,
        ((N : ℂ) * α[E[(N : ℂ)⁻¹, g], E[-(N : ℂ)⁻¹, g]] p.1 p.2) *
          ((N : ℂ) * α[E[(N : ℂ)⁻¹, f], E[-(N : ℂ)⁻¹, f]] p.1 p.2)‖ ≤ B / N ^ 2 := by
  have hρ : 0 ≤ r⁻¹ := inv_nonneg.2 (zero_lt_one.trans hr).le
  have hρ1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have hρ2 : r⁻¹ ^ 2 < 1 := pow_lt_one₀ hρ hρ1 two_ne_zero
  set w : ℕ → ℝ := fun i ↦ ((i : ℝ) + 1) * r⁻¹ ^ (i + 1) with hw
  have hw0 (i : ℕ) : 0 ≤ w i := by positivity
  have hws : Summable w := summable_weight hρ hρ1
  set D := (Real.exp M * (M + M ^ 2)) ^ 2 * (1 - r⁻¹ ^ 2)⁻¹ with hD
  have hD0 : 0 ≤ D := mul_nonneg (sq_nonneg _) (inv_nonneg.2 (sub_nonneg.2 hρ2.le))
  refine ⟨D * (∑' i, w i) ^ 2, (Real.exp 1 + 2) * (D * (∑' i, w i) ^ 2) ^ 2,
    fun N hMN hN1 hA e ht ↦ ?_⟩
  have hN : (0 : ℝ) < N := by exact_mod_cast hN1
  set F : ℕ → ℕ → ℕ → ℂ := fun i j m ↦
    ((N : ℂ) * α[E[(N : ℂ)⁻¹, g], E[-(N : ℂ)⁻¹, g]] i m) *
      ((N : ℂ) * α[E[(N : ℂ)⁻¹, f], E[-(N : ℂ)⁻¹, f]] j m) with hF
  set K : ℕ → ℕ → ℂ := fun i j ↦ ∑' m : ℕ,
    α[E[(N : ℂ)⁻¹, g], E[-(N : ℂ)⁻¹, g]] i m *
      α[E[(N : ℂ)⁻¹, f], E[-(N : ℂ)⁻¹, f]] j m with hK
  have hFK (i j : ℕ) : ∑' m, F i j m = (N : ℂ) ^ 2 * K i j := by
    rw [hK, ← tsum_mul_left]
    exact tsum_congr fun m ↦ by simp only [hF]; ring
  have hFb (i j m : ℕ) : ‖F i j m‖ ≤
      w i * w j * (Real.exp M * (M + M ^ 2)) ^ 2 * (r⁻¹ ^ 2) ^ m :=
    norm_mul_alpha_le hr hf hg hMf hMg N hMN hN1 i j m
  have hKb (i j : ℕ) : ‖K i j‖ ≤ w i * w j * (D / N ^ 2) := by
    have h := tsum_of_norm_bounded ((hasSum_geometric_of_lt_one (sq_nonneg r⁻¹) hρ2).mul_left
      (w i * w j * (Real.exp M * (M + M ^ 2)) ^ 2)) (hFb i j)
    rw [hFK, norm_mul, norm_pow, norm_natCast] at h
    rw [mul_div_assoc', le_div_iff₀ (by positivity), mul_comm, hD]
    exact h.trans_eq (by ring)
  have hx : (∑' i, w i) ^ 2 * (D / N ^ 2) ≤ 1 := by rwa [mul_div_assoc', mul_comm]
  have hest := norm_sub_one_sub_tsum_le K hw0 hws (div_nonneg hD0 (sq_nonneg _)) hKb hx
    (e := e) <| by
    refine (tendsto_add_atTop_iff_nat 1).1 (ht.congr fun n ↦ ?_)
    exact det_toeplitz_factorized (exp_mul_exp_neg hr hf _) (exp_mul_exp_neg hr hg _)
      (coeff_zero_exp hf0 _) (coeff_zero_exp hg0 _)
      (norm_coeff_exp_le hr hf hMf (by
        rw [norm_inv, norm_natCast]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hN1)))
      (norm_coeff_exp_le hr hg hMg (by
        rw [norm_inv, norm_natCast]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hN1)))
      hρ hρ1 n
  have hprod : Summable fun p : ℕ × ℕ ↦ F p.1 p.1 p.2 :=
    .of_norm_bounded (summable_mul_self_mul_geometric hw0 hws _ (sq_nonneg _) hρ2)
      fun p ↦ hFb p.1 p.1 p.2
  change ‖_ - ∑' p : ℕ × ℕ, F p.1 p.1 p.2‖ ≤ _
  rw [hprod.tsum_prod, tsum_congr fun i ↦ hFK i i, tsum_mul_left, ← mul_sub, norm_mul,
    norm_pow, norm_natCast]
  refine (mul_le_mul_of_nonneg_left hest (by positivity)).trans_eq ?_
  field_simp

omit hf0 hg0 in
/-- `N ^ 2 tr K_N` tends to `∑ k f_k g_k`. -/
private lemma tendsto_tsum_mul_alpha :
    Tendsto (fun N : ℕ ↦ ∑' p : ℕ × ℕ,
      ((N : ℂ) * α[E[(N : ℂ)⁻¹, g], E[-(N : ℂ)⁻¹, g]] p.1 p.2) *
        ((N : ℂ) * α[E[(N : ℂ)⁻¹, f], E[-(N : ℂ)⁻¹, f]] p.1 p.2)) atTop
      (𝓝 (∑' k : ℕ, (k : ℂ) * coeff k (TauCeti.taylorSeries f 0) *
        coeff k (TauCeti.taylorSeries g 0))) := by
  have hρ : 0 ≤ r⁻¹ := inv_nonneg.2 (zero_lt_one.trans hr).le
  have hρ1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have hρ2 : r⁻¹ ^ 2 < 1 := pow_lt_one₀ hρ hρ1 two_ne_zero
  set w : ℕ → ℝ := fun i ↦ ((i : ℝ) + 1) * r⁻¹ ^ (i + 1) with hw
  have hw0 (i : ℕ) : 0 ≤ w i := by positivity
  have hws : Summable w := summable_weight hρ hρ1
  set bound : ℕ × ℕ → ℝ := fun p ↦
    w p.1 * w p.1 * (Real.exp M * (M + M ^ 2)) ^ 2 * (r⁻¹ ^ 2) ^ p.2 with hbound
  have hbs : Summable bound := summable_mul_self_mul_geometric hw0 hws _ (sq_nonneg _) hρ2
  have hlim (p : ℕ × ℕ) := (tendsto_natCast_mul_alpha hr hg hMg p.1 p.2).mul
    (tendsto_natCast_mul_alpha hr hf hMf p.1 p.2)
  have hle : ∀ᶠ N : ℕ in atTop, ∀ p : ℕ × ℕ,
      ‖((N : ℂ) * α[E[(N : ℂ)⁻¹, g], E[-(N : ℂ)⁻¹, g]] p.1 p.2) *
        ((N : ℂ) * α[E[(N : ℂ)⁻¹, f], E[-(N : ℂ)⁻¹, f]] p.1 p.2)‖ ≤ bound p := by
    filter_upwards [eventually_ge_atTop (max 1 ⌈M⌉₊)] with N hN p
    exact norm_mul_alpha_le hr hf hg hMf hMg N
      ((Nat.le_ceil M).trans (by exact_mod_cast (le_max_right _ _).trans hN)) (by omega) _ _ _
  have h := tendsto_tsum_of_dominated_convergence hbs hlim hle
  have hs : Summable fun p : ℕ × ℕ ↦ coeff (p.2 + 1 + p.1) (TauCeti.taylorSeries g 0) *
      coeff (p.2 + 1 + p.1) (TauCeti.taylorSeries f 0) :=
    .of_norm_bounded hbs fun p ↦ le_of_tendsto (hlim p).norm (hle.mono fun N hN ↦ hN p)
  rw [tsum_prod_add_eq_tsum_mul (fun k ↦ coeff k (TauCeti.taylorSeries g 0) *
    coeff k (TauCeti.taylorSeries f 0)) hs] at h
  rwa [tsum_congr fun k : ℕ ↦ show (k : ℂ) * coeff k (TauCeti.taylorSeries f 0) *
    coeff k (TauCeti.taylorSeries g 0) = k * (coeff k (TauCeti.taylorSeries g 0) *
      coeff k (TauCeti.taylorSeries f 0)) by ring]

include hf0 hg0 in
/-- The strong limit theorem for the symbol `exp (g (1/z)) exp (f z)`, on Taylor series. -/
private lemma tendsto_det_exp :
    Tendsto (fun n ↦ (T[E[1, f], E[1, g], n]).det) atTop
      (𝓝 (exp (∑' k : ℕ, (k : ℂ) * coeff k (TauCeti.taylorSeries f 0) *
        coeff k (TauCeti.taylorSeries g 0)))) := by
  set S := ∑' k : ℕ, (k : ℂ) * coeff k (TauCeti.taylorSeries f 0) *
    coeff k (TauCeti.taylorSeries g 0) with hS
  have hρ : 0 ≤ r⁻¹ := inv_nonneg.2 (zero_lt_one.trans hr).le
  have hρ1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  set N₀ := max 1 ⌈M⌉₊ with hN₀
  have hMN (N : ℕ) (hN : N₀ ≤ N) : M ≤ N ∧ 1 ≤ N :=
    ⟨(Nat.le_ceil M).trans (by exact_mod_cast (le_max_right _ _).trans hN), by omega⟩
  have hex (N : ℕ) : ∃ e : ℂ, N₀ ≤ N →
      Tendsto (fun n ↦ (T[E[(N : ℂ)⁻¹, f], E[(N : ℂ)⁻¹, g], n]).det) atTop (𝓝 e) := by
    by_cases hN : N₀ ≤ N
    swap
    · exact ⟨0, fun h ↦ absurd h hN⟩
    have hc : ‖(N : ℂ)⁻¹‖ ≤ 1 := by
      rw [norm_inv, norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast (hMN N hN).2)
    have hc' : ‖-(N : ℂ)⁻¹‖ ≤ 1 := by rwa [norm_neg]
    obtain ⟨e, he⟩ := exists_tendsto_det_toeplitz_factorized
      (exp_mul_exp_neg hr hf _) (exp_mul_exp_neg hr hg _)
      (coeff_zero_exp hf0 _) (coeff_zero_exp hg0 _)
      (norm_coeff_exp_le hr hf hMf hc) (norm_coeff_exp_le hr hf hMf hc')
      (norm_coeff_exp_le hr hg hMg hc) (norm_coeff_exp_le hr hg hMg hc') hρ hρ1
    exact ⟨e, fun _ ↦ he⟩
  choose e he using hex
  have hroot (N : ℕ) (hN : N₀ ≤ N) :
      Tendsto (fun n ↦ (T[E[1, f], E[1, g], n]).det) atTop (𝓝 (e N ^ (N * N))) :=
    tendsto_det_pow_mul_self hr hf hg hf0 hg0 hMf hMg (hMN N hN).2 (he N hN)
  have hsq : Tendsto (fun N : ℕ ↦ (N : ℂ) ^ 2 * (e N - 1)) atTop (𝓝 S) := by
    obtain ⟨A, B, h⟩ := exists_norm_sq_mul_sub_one_sub_le hr hf hg hf0 hg0 hMf hMg
    have h0 (C : ℝ) : Tendsto (fun N : ℕ ↦ C / (N : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
    have hT := tendsto_tsum_mul_alpha hr hf hg hMf hMg
    rw [← hS] at hT
    refine hT.congr_dist (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_ (h0 B))
    filter_upwards [eventually_ge_atTop N₀, (h0 A).eventually_le_const zero_lt_one] with N hN hA
    rw [dist_comm, dist_eq_norm]
    exact h N (hMN N hN).1 (hMN N hN).2 hA _ (he N hN)
  have hpow : Tendsto (fun N : ℕ ↦ (1 + (e N - 1)) ^ (N * N)) atTop (𝓝 (exp S)) := by
    refine Complex.tendsto_one_add_pow_exp_of_tendsto_mul (N := fun N : ℕ ↦ N * N)
      (tendsto_atTop_mono (fun N ↦ Nat.le_mul_self N) tendsto_id) (hsq.congr fun N ↦ ?_)
    rw [Nat.cast_mul, sq]
  have heq : exp S = e N₀ ^ (N₀ * N₀) := by
    refine tendsto_nhds_unique (hpow.congr' ?_) tendsto_const_nhds
    filter_upwards [eventually_ge_atTop N₀] with N hN
    rw [add_sub_cancel]
    exact tendsto_nhds_unique (hroot N hN) (hroot N₀ le_rfl)
  rw [heq]
  exact hroot N₀ le_rfl

end Limit

/-- **Szegő's strong limit theorem**: for `f`, `g` holomorphic on a disc of radius greater than `1`
with `f 0 = g 0 = 0`, the Toeplitz determinants of the symbol
`θ ↦ exp (f (e^{iθ})) exp (g (e^{-iθ}))` tend to `exp (∑ k f_k g_k)`, where `f_k`, `g_k` are the
Taylor coefficients at `0`. -/
theorem tendsto_det_toeplitz_fourierCoeffOn_exp {R : ℝ} {g : ℂ → ℂ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hg : DifferentiableOn ℂ g (ball 0 R))
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    Tendsto (fun n : ℕ ↦ (Matrix.of fun i j : Fin (n + 1) ↦
      AddCircle.fourierCoeffOn Real.two_pi_pos
        (fun θ ↦ exp (f (circleMap 0 1 θ)) * exp (g (circleMap 0 1 (-θ)))) ((i : ℤ) - j)).det)
      atTop (𝓝 (exp (∑' k : ℕ, (k : ℂ) * coeff k (TauCeti.taylorSeries f 0) *
        coeff k (TauCeti.taylorSeries g 0)))) := by
  obtain ⟨r, hr, hrR⟩ := exists_between hR
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  obtain ⟨Mf, hMf⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (hf.continuousOn.mono hsub)
  obtain ⟨Mg, hMg⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (hg.continuousOn.mono hsub)
  have h := tendsto_det_exp (M := max Mf Mg) hr (hf.mono (ball_subset_ball hrR.le))
    (hg.mono (ball_subset_ball hrR.le)) hf0 hg0
    (fun z hz ↦ (hMf z (ball_subset_closedBall hz)).trans (le_max_left _ _))
    (fun z hz ↦ (hMg z (ball_subset_closedBall hz)).trans (le_max_right _ _))
  simp only [one_mul] at h
  exact h.congr fun n ↦
    (det_toeplitz_fourierCoeffOn_eq_taylorSeries hR hf.cexp hg.cexp n).symm

end Complex

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.OneJumpTangent
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionBlocks
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.SecondMomentContinuity
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.RiemannSumMonotone
public import Mathlib.Algebra.Order.Floor.Semifield

/-!
# The second moment of the derivative for a general weight function

Let `w` be a nondecreasing function on `[0, T]` with values in `[0, 1]`. Divide `[0, T]` into `N`
levels with the variance `T / N`, and give the level that starts at the time `t` the weight `w t`.
This file shows that the second moments `𝔼 (U p' (Z p))²` of the derivative along the Parisi
recursion with these weights converge for `N → ∞`. The limit at the time `t` is
`SpinGlasses.parisiDerivSecondMomentOfWeight f T w t`. In continuous time it is the number
`𝔼 (∂ₓΦ(t, X t))²`, where `Φ` is the solution of the Parisi equation and `X` is the optimal process
of the stochastic control problem. No equation in continuous time is needed here.

The proof compares the recursion with `N` levels and the recursion with `N * M` levels. The first
one is also a recursion with `N * M` levels, with weights that are constant on blocks. The distance
of the two families of weights in `L¹` is at most `T / N`, because `w` is monotone. So the bound for
the dependence on the weights shows that the sequence is a Cauchy sequence, with a rate.

## Main declarations

* `SpinGlasses.parisiDerivSecondMomentOfWeight`: the second moment at the time `t`.
* `SpinGlasses.exists_forall_abs_parisiDerivSecondMoment_sub_ofWeight_le`,
  `SpinGlasses.tendsto_parisiDerivSecondMomentOfWeight`: the convergence.
* `SpinGlasses.parisiDerivSecondMomentOfWeight_mem_Icc`,
  `SpinGlasses.parisiDerivSecondMomentOfWeight_sub_mem_Icc_of_forall_le`: it is nonnegative,
  bounded, nondecreasing and Lipschitz in the time.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set

namespace SpinGlasses

variable {f w : ℝ → ℝ} {D D₂ L T t : ℝ}

/-- **The second moment of the derivative at the time `t`,** for the recursion with the total
variance `T` and the weight `w s` at the time `s`: the limit of the second moments for `N` levels
with the variance `T / N`. -/
noncomputable def parisiDerivSecondMomentOfWeight (f : ℝ → ℝ) (T : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  limUnder atTop fun N : ℕ => parisiDerivSecondMoment f N (fun p => w (p * (T / N)))
    (fun _ => √(T / N)) ⌊t / (T / N)⌋₊ 0

theorem parisiDerivSecondMomentOfWeight_def (f : ℝ → ℝ) (T : ℝ) (w : ℝ → ℝ) (t : ℝ) :
    parisiDerivSecondMomentOfWeight f T w t =
      limUnder atTop fun N : ℕ => parisiDerivSecondMoment f N (fun p => w (p * (T / N)))
        (fun _ => √(T / N)) ⌊t / (T / N)⌋₊ 0 := rfl

/-- The second moment at the time `t` for `N` levels of equal variance. -/
local notation "𝔾[" f ", " T ", " w "; " N "]" => fun t : ℝ =>
  parisiDerivSecondMoment f N (fun p => w (p * (T / (N : ℕ)))) (fun _ => √(T / (N : ℕ)))
    ⌊t / (T / (N : ℕ))⌋₊ 0

private theorem tendsto_rate (C K T : ℝ) :
    Tendsto (fun N : ℕ => C * √(T / N) + K * (T / N)) atTop (𝓝 0) := by
  have h := tendsto_const_div_atTop_nhds_zero_nat T
  simpa only [Real.sqrt_zero, mul_zero, add_zero] using (h.sqrt.const_mul C).add (h.const_mul K)

/-- The increments of the second moments over several levels. The number `L` is a bound for
the second derivatives of all functions of the recursion. -/
theorem parisiDerivSecondMoment_sub_mem_Icc (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : Differentiable ℝ (deriv f)) (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L) {r p q : ℕ}
    (hpq : p ≤ q) (hq : q ≤ r) {ζ : ℕ → ℝ} (hζ : ∀ q < r, ζ q ∈ Icc (0 : ℝ) 1) (δ : ℕ → ℝ) (x : ℝ) :
    parisiDerivSecondMoment f r ζ δ q x - parisiDerivSecondMoment f r ζ δ p x ∈
      Icc 0 (L ^ 2 * ∑ j ∈ Finset.Ico p q, δ j ^ 2) := by
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ q hpq ih =>
    have h := ih (by omega)
    have h1 := parisiDerivSecondMoment_le_succ hf hD (Nat.lt_of_succ_le hq) ζ δ x
    have h2 := parisiDerivSecondMoment_succ_sub_le hf hD hf' hD₂
      hL (Nat.lt_of_succ_le hq) hζ δ x
    rw [Finset.sum_Ico_succ_top hpq, mul_add]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- A sum over blocks of `M` levels. -/
private theorem sum_range_mul_div {M : ℕ} (hM : M ≠ 0) (g : ℕ → ℝ) (N : ℕ) :
    ∑ q ∈ Finset.range (M * N), g (q / M) = M * ∑ p ∈ Finset.range N, g p := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h : ∑ i ∈ Finset.range M, g ((M * N + i) / M) = ∑ _i ∈ Finset.range M, g N :=
      Finset.sum_congr rfl fun i hi => by
        rw [Nat.mul_add_div (Nat.pos_of_ne_zero hM), Nat.div_eq_of_lt (Finset.mem_range.1 hi),
          add_zero]
    rw [mul_add_one, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add, h]
    simp

section Grid

variable {N M : ℕ}

private theorem natCast_mul_div_mem_Icc (hT : 0 ≤ T) {p : ℕ} (hp : p ≤ N) :
    p * (T / N) ∈ Icc 0 T := by
  refine ⟨by positivity, ?_⟩
  rcases N.eq_zero_or_pos with rfl | hN
  · simpa using hT
  · calc p * (T / N) ≤ N * (T / N) := by gcongr
      _ = T := mul_div_cancel₀ T (by positivity)

private theorem natFloor_div_div_le (hT : 0 ≤ T) (hN : N ≠ 0) (ht : t ≤ T) :
    ⌊t / (T / N)⌋₊ ≤ N := by
  refine Nat.floor_le_of_le ?_
  refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
  rwa [mul_div_cancel₀ T (Nat.cast_ne_zero.2 hN)]

/-- The distance in `L¹` of the weights for `N` levels and the weights for `M * N` levels. -/
private theorem sum_mul_abs_weight_div_sub_le (hT : 0 ≤ T) (hw : MonotoneOn w (Icc 0 T))
    (hw01 : MapsTo w (Icc 0 T) (Icc 0 1)) (hN : N ≠ 0) (hM : M ≠ 0) :
    ∑ q ∈ Finset.range (M * N), √(T / (M * N : ℕ)) ^ 2 *
      |w ((q / M : ℕ) * (T / N)) - w (q * (T / (M * N : ℕ)))| ≤ T / N := by
  have hd : (M : ℝ) * (T / (M * N : ℕ)) = T / N := by
    have : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
    push_cast; field_simp
  have he : 0 ≤ T / (M * N : ℕ) := by positivity
  have hM0 := Nat.pos_of_ne_zero hM
  calc _ ≤ ∑ q ∈ Finset.range (M * N), T / (M * N : ℕ) *
        (w ((q / M + 1 : ℕ) * (T / N)) - w ((q / M : ℕ) * (T / N))) := by
        refine Finset.sum_le_sum fun q hq => ?_
        rw [Real.sq_sqrt he]
        have hq := Finset.mem_range.1 hq
        have hqN : q / M < N := Nat.div_lt_of_lt_mul hq
        have h0 := natCast_mul_div_mem_Icc hT hqN.le
        have h1 := natCast_mul_div_mem_Icc hT hq.le
        have h2 := natCast_mul_div_mem_Icc hT (Nat.succ_le_of_lt hqN)
        have h3 : (q / M : ℕ) * (T / N) ≤ q * (T / (M * N : ℕ)) := by
          rw [← hd, ← mul_assoc]
          gcongr
          exact_mod_cast Nat.div_mul_le_self q M
        have h4 : q * (T / (M * N : ℕ)) ≤ (q / M + 1 : ℕ) * (T / N) := by
          rw [← hd, ← mul_assoc]
          gcongr
          exact_mod_cast (Nat.lt_div_mul_add hM0).le.trans_eq (by ring)
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hw h0 h1 h3))]
        gcongr
        exact hw h1 h2 h4
    _ = T / N * ∑ p ∈ Finset.range N, (w ((p + 1 : ℕ) * (T / N)) - w (p * (T / N))) := by
        rw [← Finset.mul_sum, sum_range_mul_div hM
          (fun p => w ((p + 1 : ℕ) * (T / N)) - w (p * (T / N))), ← mul_assoc, mul_comm (T / _), hd]
    _ ≤ T / N * 1 := by
        gcongr
        rw [Finset.sum_range_sub fun p : ℕ => w (p * (T / N))]
        linarith [(hw01 (natCast_mul_div_mem_Icc hT (le_refl N))).2,
          (hw01 (natCast_mul_div_mem_Icc hT N.zero_le)).1]
    _ = _ := mul_one _

/-- The second moments for `N` levels and for `M * N` levels. -/
private theorem abs_grid_sub_grid_mul_le (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : Differentiable ℝ (deriv f)) (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ {r p : ℕ} {ζ ζ' : ℕ → ℝ} (δ : ℕ → ℝ), p ≤ r → (∀ q < r, ζ q ∈ Icc (0 : ℝ) 1) →
      (∀ q < r, ζ' q ∈ Icc (0 : ℝ) 1) → ∀ x,
        |parisiDerivSecondMoment f r ζ' δ p x - parisiDerivSecondMoment f r ζ δ p x| ≤
          C * √(∑ q ∈ Finset.range r, δ q ^ 2 * |ζ q - ζ' q|))
    (hT : 0 ≤ T) (hw : MonotoneOn w (Icc 0 T)) (hw01 : MapsTo w (Icc 0 T) (Icc 0 1))
    (hN : N ≠ 0) (hM : M ≠ 0) (ht : t ∈ Icc 0 T) :
    |𝔾[f, T, w; M * N] t - 𝔾[f, T, w; N] t| ≤
      C * √(T / N) + (D₂ + D ^ 2) ^ 2 * (T / N) := by
  have hd : (M : ℝ) * (T / (M * N : ℕ)) = T / N := by
    have : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
    push_cast; field_simp
  have he : 0 ≤ T / (M * N : ℕ) := by positivity
  have hM0 := Nat.pos_of_ne_zero hM
  have hMN : M * N ≠ 0 := mul_ne_zero hM hN
  dsimp only
  have hp : ⌊t / (T / N)⌋₊ = ⌊t / (T / (M * N : ℕ))⌋₊ / M := by
    rw [← Nat.floor_div_natCast, div_div, mul_comm _ (M : ℝ), hd]
  have hq := natFloor_div_div_le hT hMN ht.2
  have hpN := natFloor_div_div_le hT hN ht.2
  set q := ⌊t / (T / (M * N : ℕ))⌋₊
  set p := ⌊t / (T / N)⌋₊
  have hblock := congrFun (parisiDerivSecondMoment_eq_of_blocks hf hD hpN (b := fun p => M * p)
    (mul_zero M) (ζ := fun p => w (p * (T / N))) (δ := fun _ => √(T / N))
    (ζ' := fun q => w ((q / M : ℕ) * (T / N))) (δ' := fun _ => √(T / (M * N : ℕ)))
    (fun p _ => Nat.mul_le_mul_left M p.le_succ) (fun p _ q hq => by
      have h := Finset.mem_Ico.1 hq
      rw [Nat.div_eq_of_lt_le (k := p) (by linarith) (by linarith)]) fun p _ => by
        rw [Finset.sum_const, Nat.card_Ico, Real.sq_sqrt he, Real.sq_sqrt (by positivity),
          ← Nat.mul_sub, Nat.add_sub_cancel_left, mul_one, nsmul_eq_mul, hd]) 0
  have hmem1 : ∀ q < M * N, w (q * (T / (M * N : ℕ))) ∈ Icc (0 : ℝ) 1 := fun q hq =>
    hw01 (natCast_mul_div_mem_Icc hT hq.le)
  have hmem2 : ∀ q < M * N, w ((q / M : ℕ) * (T / N)) ∈ Icc (0 : ℝ) 1 := fun q hq =>
    hw01 (natCast_mul_div_mem_Icc hT (Nat.div_lt_of_lt_mul hq).le)
  have hpq : M * p ≤ q := by rw [hp]; exact Nat.mul_div_le q M
  have h1 := hC (fun _ => √(T / (M * N : ℕ))) (hpq.trans hq) hmem2 hmem1 0
  have h2 := parisiDerivSecondMoment_sub_mem_Icc hf hD hf' hD₂
    (abs_deriv_deriv_parisiRecursion_le_add_sq hf hD hf' hD₂) hpq hq hmem1
    (fun _ => √(T / (M * N : ℕ))) 0
  have h3 : ∑ j ∈ Finset.Ico (M * p) q, √(T / (M * N : ℕ)) ^ 2 ≤ T / N := by
    rw [Finset.sum_const, Nat.card_Ico, Real.sq_sqrt he, nsmul_eq_mul, ← hd]
    gcongr
    rw [hp]
    have := Nat.div_add_mod q M
    have := Nat.mod_lt q hM0
    omega
  have h4 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (sum_mul_abs_weight_div_sub_le hT hw hw01 hN hM)) hC0
  have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (D₂ + D ^ 2))
  rw [hblock] at h1
  refine (abs_sub_le _ _ _).trans ((add_comm _ _).le.trans (add_le_add (h1.trans h4) ?_))
  rw [abs_of_nonneg h2.1]
  exact h2.2.trans h5

end Grid

/-- **The convergence of the second moments, with a rate.** The rate depends only on the terminal
function and on the variance `T / N` of one level. It does not depend on the weight function `w`,
which is nondecreasing on `[0, T]` with values in `[0, 1]`. -/
theorem exists_forall_abs_parisiDerivSecondMoment_sub_ofWeight_le (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) :
    ∃ C, 0 ≤ C ∧ ∀ {T t : ℝ} {w : ℝ → ℝ} {N : ℕ}, MonotoneOn w (Icc 0 T) →
      MapsTo w (Icc 0 T) (Icc 0 1) → N ≠ 0 → t ∈ Icc 0 T →
        |parisiDerivSecondMomentOfWeight f T w t - parisiDerivSecondMoment f N
          (fun p => w (p * (T / N))) (fun _ => √(T / N)) ⌊t / (T / N)⌋₊ 0| ≤
            C * √(T / N) + (D₂ + D ^ 2) ^ 2 * (T / N) := by
  obtain ⟨C, hC0, hC⟩ := exists_forall_abs_parisiDerivSecondMoment_sub_weight_le hf hD hf' hD₂
  refine ⟨C, hC0, fun {T t w N} hw hw01 hN ht => ?_⟩
  have hT : 0 ≤ T := ht.1.trans ht.2
  set ρ : ℕ → ℝ := fun N => C * √(T / N) + (D₂ + D ^ 2) ^ 2 * (T / N)
  have hρ {N M : ℕ} (hN : N ≠ 0) (hM : M ≠ 0) :
      |𝔾[f, T, w; M * N] t - 𝔾[f, T, w; N] t| ≤ ρ N :=
    abs_grid_sub_grid_mul_le hf hD hf' hD₂ hC0 (fun δ => hC δ) hT hw hw01 hN hM ht
  have hρ0 : Tendsto ρ atTop (𝓝 0) := tendsto_rate _ _ _
  have hcauchy : CauchySeq fun N => 𝔾[f, T, w; N] t := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
      ((hρ0.eventually_lt_const (half_pos hε)).and (eventually_ne_atTop 0))
    refine ⟨N₀, fun n hn => ?_⟩
    have h1 := hρ (hN₀ n hn).2 (hN₀ N₀ le_rfl).2
    have h2 := hρ (hN₀ N₀ le_rfl).2 (hN₀ n hn).2
    rw [mul_comm] at h2
    rw [Real.dist_eq]
    linarith [abs_sub_le (𝔾[f, T, w; n] t) (𝔾[f, T, w; N₀ * n] t) (𝔾[f, T, w; N₀] t),
      abs_sub_comm (𝔾[f, T, w; n] t) (𝔾[f, T, w; N₀ * n] t), (hN₀ n hn).1, (hN₀ N₀ le_rfl).1]
  refine le_of_tendsto (((hcauchy.tendsto_limUnder.comp ((tendsto_id.atTop_mul_const'
    (Nat.pos_of_ne_zero hN)))).sub_const _).abs) ?_
  filter_upwards [eventually_ne_atTop 0] with M hM using hρ hN hM

section Properties

variable (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
  (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hw : MonotoneOn w (Icc 0 T))
  (hw01 : MapsTo w (Icc 0 T) (Icc 0 1))
include hf hD hf' hD₂ hw hw01

/-- The second moment for a weight function is the limit of the second moments for `N` levels with
the variance `T / N`. -/
theorem tendsto_parisiDerivSecondMomentOfWeight (ht : t ∈ Icc 0 T) :
    Tendsto (fun N : ℕ => parisiDerivSecondMoment f N (fun p => w (p * (T / N)))
      (fun _ => √(T / N)) ⌊t / (T / N)⌋₊ 0) atTop
        (𝓝 (parisiDerivSecondMomentOfWeight f T w t)) := by
  obtain ⟨C, -, hC⟩ := exists_forall_abs_parisiDerivSecondMoment_sub_ofWeight_le hf hD hf' hD₂
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ?_ (tendsto_rate C ((D₂ + D ^ 2) ^ 2) T))
  filter_upwards [eventually_ne_atTop 0] with N hN
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact hC hw hw01 hN ht

/-- The second moments are between `0` and `D ^ 2` if `|f'| ≤ D`. -/
theorem parisiDerivSecondMomentOfWeight_mem_Icc (ht : t ∈ Icc 0 T) :
    parisiDerivSecondMomentOfWeight f T w t ∈ Icc 0 (D ^ 2) :=
  isClosed_Icc.mem_of_tendsto (tendsto_parisiDerivSecondMomentOfWeight hf hD hf' hD₂ hw hw01 ht)
    (.of_forall fun _ => ⟨parisiDerivSecondMoment_nonneg _ _ _ _ _ _,
      parisiDerivSecondMoment_le hf hD _ _ _ _ _⟩)

/-- **The second moment is nondecreasing and Lipschitz in the time.** The Lipschitz constant is the
square of a bound `L` for the second derivatives of all functions of the recursion. -/
theorem parisiDerivSecondMomentOfWeight_sub_mem_Icc_of_forall_le
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L) {s : ℝ} (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    parisiDerivSecondMomentOfWeight f T w t - parisiDerivSecondMomentOfWeight f T w s ∈
      Icc 0 (L ^ 2 * (t - s)) := by
  have hT : 0 ≤ T := hs.1.trans hs.2
  have h := (tendsto_parisiDerivSecondMomentOfWeight hf hD hf' hD₂ hw hw01 ht).sub
    (tendsto_parisiDerivSecondMomentOfWeight hf hD hf' hD₂ hw hw01 hs)
  have hev : ∀ᶠ N : ℕ in atTop, 𝔾[f, T, w; N] t - 𝔾[f, T, w; N] s ∈
      Icc 0 (L ^ 2 * (t - s + T / N)) := by
    filter_upwards [eventually_ne_atTop 0] with N hN
    have hd : 0 ≤ T / N := by positivity
    have h1 := parisiDerivSecondMoment_sub_mem_Icc hf hD hf' hD₂ hL
      (Nat.floor_mono (div_le_div_of_nonneg_right hst hd)) (natFloor_div_div_le hT hN ht.2)
      (ζ := fun p => w (p * (T / N))) (fun q hq => hw01 (natCast_mul_div_mem_Icc hT hq.le))
      (fun _ => √(T / N)) 0
    refine ⟨h1.1, h1.2.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))⟩
    rw [Finset.sum_const, Nat.card_Ico, Real.sq_sqrt hd, nsmul_eq_mul,
      Nat.cast_sub (Nat.floor_mono (div_le_div_of_nonneg_right hst hd))]
    rcases hd.eq_or_lt with h0 | h0
    · rw [← h0]; linarith
    · have h2 := (le_div_iff₀ h0).1 (Nat.floor_le (div_nonneg ht.1 hd))
      have h3 := (div_lt_iff₀ h0).1 (Nat.lt_floor_add_one (s / (T / N)))
      linarith
  refine ⟨ge_of_tendsto h (hev.mono fun _ h => h.1), le_of_tendsto_of_tendsto h ?_
    (hev.mono fun _ h => h.2)⟩
  simpa using ((tendsto_const_div_atTop_nhds_zero_nat T).const_add (t - s)).const_mul
    (L ^ 2)

/-- The second moment is Lipschitz in the time with the constant `(D₂ + D ^ 2) ^ 2`. -/
theorem parisiDerivSecondMomentOfWeight_sub_mem_Icc {s : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hst : s ≤ t) :
    parisiDerivSecondMomentOfWeight f T w t - parisiDerivSecondMomentOfWeight f T w s ∈
      Icc 0 ((D₂ + D ^ 2) ^ 2 * (t - s)) :=
  parisiDerivSecondMomentOfWeight_sub_mem_Icc_of_forall_le hf hD hf' hD₂ hw hw01
    (abs_deriv_deriv_parisiRecursion_le_add_sq hf hD hf' hD₂) hs ht hst

/-- The second moment is nondecreasing in the time. -/
theorem monotoneOn_parisiDerivSecondMomentOfWeight :
    MonotoneOn (parisiDerivSecondMomentOfWeight f T w) (Icc 0 T) := fun _ hs _ ht hst =>
  sub_nonneg.1 (parisiDerivSecondMomentOfWeight_sub_mem_Icc hf hD hf' hD₂ hw hw01 hs ht hst).1

/-- The second moment is continuous in the time. -/
theorem continuousOn_parisiDerivSecondMomentOfWeight :
    ContinuousOn (parisiDerivSecondMomentOfWeight f T w) (Icc 0 T) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨(D₂ + D ^ 2) ^ 2, sq_nonneg _⟩)
    fun s hs t ht => ?_).continuousOn
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm s]
    exact this t ht s hs (le_of_not_ge hst)
  have h := parisiDerivSecondMomentOfWeight_sub_mem_Icc hf hD hf' hD₂ hw hw01 hs ht hst
  rw [dist_comm, dist_comm s, Real.dist_eq, Real.dist_eq, abs_of_nonneg h.1,
    abs_of_nonneg (sub_nonneg.2 hst)]
  exact h.2

/-- The second moment is integrable in the time. -/
theorem intervalIntegrable_parisiDerivSecondMomentOfWeight {a b : ℝ} (ha : a ∈ Icc 0 T)
    (hb : b ∈ Icc 0 T) :
    IntervalIntegrable (parisiDerivSecondMomentOfWeight f T w) volume a b :=
  ((continuousOn_parisiDerivSecondMomentOfWeight hf hD hf' hD₂ hw hw01).mono
    (ordConnected_Icc.uIcc_subset ha hb)).intervalIntegrable

end Properties

/-- **The second moment depends continuously on the weight function,** uniformly in the time and in
the total variance: the difference is at most a constant times the square root of the distance of
the weight functions in `L¹`. -/
theorem exists_forall_abs_parisiDerivSecondMomentOfWeight_sub_le (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) :
    ∃ C, 0 ≤ C ∧ ∀ {T t : ℝ} {w w' : ℝ → ℝ}, MonotoneOn w (Icc 0 T) →
      MapsTo w (Icc 0 T) (Icc 0 1) → MonotoneOn w' (Icc 0 T) → MapsTo w' (Icc 0 T) (Icc 0 1) →
        t ∈ Icc 0 T → |parisiDerivSecondMomentOfWeight f T w' t -
          parisiDerivSecondMomentOfWeight f T w t| ≤ C * √(∫ s in 0..T, |w s - w' s|) := by
  obtain ⟨C, hC0, hC⟩ := exists_forall_abs_parisiDerivSecondMoment_sub_weight_le hf hD hf' hD₂
  refine ⟨C, hC0, fun {T t w w'} hw hw01 hw' hw01' ht => ?_⟩
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hu := (uIcc_of_le hT).le
  have hsum := tendsto_sum_smul_intervalIntegral (h := fun s => |w s - w' s|)
    (g := fun s => w s + w' s) hT ((hw.mono hu).intervalIntegrable.sub
      (hw'.mono hu).intervalIntegrable).abs fun s hs t ht hst => by
        refine (abs_abs_sub_abs_le_abs_sub _ _).trans (abs_le.2 ?_)
        constructor <;> linarith [hw hs ht hst, hw' hs ht hst]
  refine le_of_tendsto_of_tendsto
    ((tendsto_parisiDerivSecondMomentOfWeight hf hD hf' hD₂ hw' hw01' ht).sub
      (tendsto_parisiDerivSecondMomentOfWeight hf hD hf' hD₂ hw hw01 ht)).abs
    (hsum.sqrt.const_mul C) ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  refine (hC _ (natFloor_div_div_le hT hN ht.2)
    (fun q hq => hw01 (natCast_mul_div_mem_Icc hT hq.le))
    (fun q hq => hw01' (natCast_mul_div_mem_Icc hT hq.le)) 0).trans_eq ?_
  simp only [Real.sq_sqrt (show 0 ≤ T / N by positivity), smul_eq_mul]

/-- **The first variation as a limit.** Let `h` be bounded by `B` and let its increments be bounded
by the increments of `g`. The sum of `h` against the second moments for `N` levels converges to the
integral of `h` against the second moment for the weight function. -/
theorem tendsto_sum_mul_parisiDerivSecondMoment (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hT : 0 ≤ T) (hw : MonotoneOn w (Icc 0 T))
    (hw01 : MapsTo w (Icc 0 T) (Icc 0 1)) {h g : ℝ → ℝ} {B : ℝ} (hB : ∀ s ∈ Icc 0 T, |h s| ≤ B)
    (hh : IntervalIntegrable h volume 0 T)
    (hg : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → |h t - h s| ≤ g t - g s) :
    Tendsto (fun N : ℕ => ∑ p ∈ Finset.range N, h (p * (T / N)) * (T / N) *
      parisiDerivSecondMoment f N (fun p => w (p * (T / N))) (fun _ => √(T / N)) p 0) atTop
        (𝓝 (∫ t in 0..T, h t * parisiDerivSecondMomentOfWeight f T w t)) := by
  set G := parisiDerivSecondMomentOfWeight f T w
  have hB0 := (abs_nonneg _).trans (hB 0 (left_mem_Icc.2 hT))
  have hG (t : ℝ) (ht : t ∈ Icc 0 T) :=
    parisiDerivSecondMomentOfWeight_mem_Icc hf hD hf' hD₂ hw hw01 ht
  have hGm := monotoneOn_parisiDerivSecondMomentOfWeight hf hD hf' hD₂ hw hw01
  have hlim := tendsto_sum_smul_intervalIntegral (h := fun s => h s * G s)
    (g := fun s => D ^ 2 * g s + B * G s) hT
    (hh.mul_continuousOn (by
      rw [uIcc_of_le hT]
      exact continuousOn_parisiDerivSecondMomentOfWeight hf hD hf' hD₂ hw hw01))
    fun s hs t ht hst => by
      have e : h t * G t - h s * G s = (h t - h s) * G t + h s * (G t - G s) := by ring
      rw [Real.norm_eq_abs, e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hG t ht).1, abs_of_nonneg (sub_nonneg.2 (hGm hs ht hst))]
      linarith [mul_le_mul (hg s hs t ht hst) (hG t ht).2 (hG t ht).1
        ((abs_nonneg _).trans (hg s hs t ht hst)),
        mul_le_mul_of_nonneg_right (hB s hs) (sub_nonneg.2 (hGm hs ht hst))]
  obtain ⟨C, -, hC⟩ := exists_forall_abs_parisiDerivSecondMoment_sub_ofWeight_le hf hD hf' hD₂
  have hdiff := squeeze_zero_norm' (f := fun N : ℕ => ∑ p ∈ Finset.range N, h (p * (T / N)) *
    (T / N) * (parisiDerivSecondMoment f N (fun p => w (p * (T / N))) (fun _ => √(T / N)) p 0 -
      G (p * (T / N)))) ?_ (by
      simpa only [mul_zero] using (tendsto_rate C ((D₂ + D ^ 2) ^ 2) T).const_mul (B * T))
  · rw [← zero_add (∫ t in 0..T, h t * G t)]
    refine (hdiff.add hlim).congr fun N => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [smul_eq_mul]; ring
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hd : 0 ≤ T / N := by positivity
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => B * (T / N) *
    (C * √(T / N) + (D₂ + D ^ 2) ^ 2 * (T / N))) fun p hp => ?_).trans_eq ?_)
  · have hp := natCast_mul_div_mem_Icc hT (Finset.mem_range.1 hp).le
    rcases hd.eq_or_lt with h2 | h2
    · simp [← h2]
    have h3 := hC hw hw01 hN hp
    rw [mul_div_cancel_right₀ _ h2.ne', Nat.floor_natCast, abs_sub_comm] at h3
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos h2]
    gcongr
    exact hB _ hp
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, mul_left_comm,
      mul_div_cancel₀ T (Nat.cast_ne_zero.2 hN)]

end SpinGlasses

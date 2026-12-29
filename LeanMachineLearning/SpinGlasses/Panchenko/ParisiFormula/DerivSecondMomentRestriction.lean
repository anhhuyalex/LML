/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.DerivSecondMomentOfStepWeight
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.DerivSecondMomentOfWeight
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.RiemannSumMonotone

/-!
# The second moments of the derivative and the total variance

Let the weight function `w` have the value `1` on `[T, S]`. The recursion with the total variance
`S` starts with Gaussian averages with the weight `1`, which replace the terminal function `f` by
its smoothing `f_T x = log 𝔼 exp f (x + √(S - T) Z)`. So the second moments of the derivative for
`f` and the total variance `S` are, on `[0, T]`, the second moments for `f_T` and the total variance
`T`. For `f = log cosh` the function `f_T` is `f` plus a constant, and the total variance has no
effect at all.

## Main results

* `SpinGlasses.parisiDerivSecondMomentOfWeight_eq_of_smoothing`: the statement above.
* `SpinGlasses.parisiDerivSecondMomentOfWeight_add_const`: a constant in the terminal function has
  no effect.
-/

public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set

namespace SpinGlasses

variable {f w : ℝ → ℝ} {D D₂ S T t : ℝ}

/-- A constant in the terminal function has no effect on the second moments. -/
theorem parisiDerivSecondMomentOfWeight_add_const (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) (c T : ℝ) (w : ℝ → ℝ) (t : ℝ) :
    parisiDerivSecondMomentOfWeight (fun x => f x + c) T w t =
      parisiDerivSecondMomentOfWeight f T w t := by
  simp only [parisiDerivSecondMomentOfWeight_def, parisiDerivSecondMoment_add_const hf hO]

/-- The weight function that is constant on `N` intervals of the length `d`, and `1` from `T` on. -/
private noncomputable def gridWeight (w : ℝ → ℝ) (d T s : ℝ) : ℝ :=
  if s < T then w (⌊s / d⌋₊ * d) else 1

section Grid

variable (hT : 0 < T) (hTS : T ≤ S) (hw : MonotoneOn w (Icc 0 S))
  (hw01 : MapsTo w (Icc 0 S) (Icc 0 1)) (hw1 : ∀ s ∈ Icc T S, w s = 1) {N : ℕ} (hN : 0 < N)
include hT hN

private theorem gridPoint_mem_Icc {s : ℝ} (hs : s ∈ Icc 0 S) :
    (⌊s / (T / N)⌋₊ : ℝ) * (T / N) ∈ Icc 0 S ∧ (⌊s / (T / N)⌋₊ : ℝ) * (T / N) ≤ s := by
  have hd : 0 < T / N := by positivity
  have h := (le_div_iff₀ hd).1 (Nat.floor_le (div_nonneg hs.1 hd.le))
  exact ⟨⟨by positivity, h.trans hs.2⟩, h⟩

include hw hw01 in
private theorem monotoneOn_mapsTo_gridWeight :
    MonotoneOn (gridWeight w (T / N) T) (Icc 0 S) ∧
      MapsTo (gridWeight w (T / N) T) (Icc 0 S) (Icc 0 1) := by
  have hd : 0 < T / N := by positivity
  refine ⟨fun a ha b hb hab => ?_, fun a ha => ?_⟩
  · have h1 := gridPoint_mem_Icc hT hN ha
    have h2 := gridPoint_mem_Icc hT hN hb
    rw [gridWeight, gridWeight]
    split_ifs with h3 h4 h4
    · exact hw h1.1 h2.1 (by gcongr)
    · exact (hw01 h1.1).2
    · exact absurd (hab.trans_lt h4) h3
    · exact le_rfl
  · have h1 := gridPoint_mem_Icc hT hN ha
    rw [gridWeight]
    split_ifs
    exacts [hw01 h1.1, ⟨zero_le_one, le_rfl⟩]

include hTS hw hw01 hw1 in
/-- The distance in `L¹` of a weight function and its values at `N` grid points. -/
private theorem integral_abs_sub_gridWeight_le :
    ∫ s in 0..S, |w s - gridWeight w (T / N) T s| ≤ T / N := by
  have hd : 0 < T / N := by positivity
  have hNd : N * (T / N) = T := by field_simp
  have hS := hT.le.trans hTS
  have hg := monotoneOn_mapsTo_gridWeight hT hw hw01 hN
  have hi : IntervalIntegrable (fun s => |w s - gridWeight w (T / N) T s|) volume 0 S :=
    ((hw.mono (uIcc_of_le hS).le).intervalIntegrable.sub
      (hg.1.mono (uIcc_of_le hS).le).intervalIntegrable).abs
  have hsub {a b : ℝ} (ha : a ∈ Icc 0 S) (hb : b ∈ Icc 0 S) :=
    hi.mono_set (c := a) (d := b) (by
      rw [uIcc_of_le hS]; exact ordConnected_Icc.uIcc_subset ha hb)
  have h0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS⟩
  have hTm : T ∈ Icc 0 S := ⟨hT.le, hTS⟩
  have hp {p : ℕ} (hp : p ≤ N) : (p : ℝ) * (T / N) ∈ Icc 0 S :=
    ⟨by positivity, (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hp) hd.le).trans
      (hNd.le.trans hTS)⟩
  have hnode {p : ℕ} (hp : p ≤ N) : gridWeight w (T / N) T (p * (T / N)) = w (p * (T / N)) := by
    rw [gridWeight]
    split_ifs with h
    · rw [mul_div_cancel_right₀ _ hd.ne', Nat.floor_natCast]
    · rw [hw1 _ ⟨not_lt.1 h, (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hp) hd.le).trans
        (hNd.le.trans hTS)⟩]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hsub h0 hTm) (hsub hTm ⟨hS, le_rfl⟩),
    intervalIntegral.integral_congr (a := T) (g := fun _ => 0) fun s hs => by
      rw [uIcc_of_le hTS] at hs
      simp [gridWeight, hs.1.not_gt, hw1 s hs], intervalIntegral.integral_zero, add_zero]
  have h := norm_sum_smul_sub_intervalIntegral_le (N := N) (τ := fun p => p * (T / N)) (m := T / N)
    (h := fun s => |w s - gridWeight w (T / N) T s|) (g := w)
    (fun p _ => mul_le_mul_of_nonneg_right (Nat.cast_le.2 p.le_succ) hd.le)
    (fun p _ => by push_cast; linarith) (fun p hpN => hsub (hp hpN.le) (hp hpN))
    fun p hpN s hs => by
      simp only [hnode hpN.le, sub_self, abs_zero, sub_zero, Real.norm_eq_abs, abs_abs]
      have hsS : s ∈ Icc 0 S := ⟨(hp hpN.le).1.trans hs.1, hs.2.trans (hp hpN).2⟩
      have h1 := hg.1 (hp hpN.le) hsS hs.1
      have h2 := hg.1 hsS (hp hpN) hs.2
      rw [hnode hpN.le] at h1
      rw [hnode hpN] at h2
      rw [abs_le]
      constructor <;> linarith [hw (hp hpN.le) hsS hs.1, hw hsS (hp hpN) hs.2]
  simp only [hNd, Nat.cast_zero, zero_mul] at h
  rw [Finset.sum_eq_zero fun p hpN => by
    rw [hnode (Finset.mem_range.1 hpN).le, sub_self, abs_zero, smul_zero], zero_sub, norm_neg] at h
  refine (le_abs_self _).trans (h.trans (mul_le_of_le_one_right hd.le ?_))
  linarith [(hw01 hTm).2, (hw01 h0).1]

end Grid

/-- The second moments at the grid points for a weight function that is constant between them. -/
private theorem parisiDerivSecondMomentOfWeight_gridWeight (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hT : 0 < T) (hTS : T ≤ S) (hw : MonotoneOn w (Icc 0 S))
    (hw01 : MapsTo w (Icc 0 S) (Icc 0 1)) {N j : ℕ} (hN : 0 < N) (hjN : j ≤ N) :
    parisiDerivSecondMomentOfWeight f S (gridWeight w (T / N) T) (j * (T / N)) =
      parisiDerivSecondMoment (parisiRecursion f 1 (fun _ => 1) fun _ => √(S - T)) N
        (fun p => w (p * (T / N))) (fun _ => √(T / N)) j 0 := by
  have hd : 0 < T / N := by positivity
  have hNd : N * (T / N) = T := by field_simp
  have hg := monotoneOn_mapsTo_gridWeight hT hw hw01 hN
  set τ : ℕ → ℝ := fun p => if p ≤ N then p * (T / N) else S with hτ
  set ζ : ℕ → ℝ := fun p => if p < N then w (p * (T / N)) else 1 with hζ
  have hmem {p : ℕ} (hp : p ≤ N) : (p : ℝ) * (T / N) ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hp) hd.le).trans_eq hNd
  have hstep := parisiDerivSecondMomentOfWeight_eq_of_step (r := N + 1) (τ := τ) (ζ := ζ) hf hD hf'
    hD₂ (hT.trans_le hTS) hg.1 hg.2 (fun a _ b _ hab => by
      dsimp only [τ]
      split_ifs with h5 h6 h6
      exacts [by gcongr, (hmem h5).trans hTS, absurd (hab.trans h6) h5, le_rfl]) (by simp [τ])
    (by simp [τ]) (fun p _ => by
      dsimp only [ζ]
      split_ifs with h
      exacts [hw01 ⟨by positivity, (hmem h.le).trans hTS⟩, ⟨zero_le_one, le_rfl⟩])
    (fun p hp s hs => ?_) (hjN.trans N.le_succ)
  · have e : parisiDerivSecondMoment f (N + 1) ζ (fun p => √(τ (p + 1) - τ p))
        j 0 = parisiDerivSecondMoment (parisiRecursion f 1 (fun _ => 1) fun _ => √(S - T)) N
          (fun p => w (p * (T / N))) (fun _ => √(T / N)) j 0 := by
      rw [parisiDerivSecondMoment_add_levels f hjN 1]
      have e1 : parisiRecursion f 1 (fun q => ζ (N + q)) (fun q => √(τ (N + q + 1) - τ (N + q))) =
          parisiRecursion f 1 (fun _ => 1) (fun _ => √(S - T)) :=
        parisiRecursion_congr f (fun q hq => by simp [ζ]) fun q hq => by
            obtain rfl : q = 0 := by omega
            simp [τ, hNd]
      rw [e1]
      refine congrFun (parisiDerivSecondMoment_congr _ hjN (fun q hq => ite_eq_left hq)
        fun q hq => ?_) 0
      simp only [τ, hq.le, Nat.succ_le_of_lt hq, ite_true]
      congr 1; push_cast; ring
    rwa [e, show τ j = j * (T / N) from ite_eq_left hjN] at hstep
  · dsimp only [τ, ζ] at hs ⊢
    rw [gridWeight]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hp with h | rfl
    · rw [ite_eq_left h.le, ite_eq_left (Nat.succ_le_of_lt h)] at hs
      have hs' : ⌊s / (T / N)⌋₊ = p := (Nat.floor_eq_iff (div_nonneg
        (hs.1.trans' (by positivity)) hd.le)).2 ⟨(le_div_iff₀ hd).2 hs.1, (div_lt_iff₀ hd).2
          (hs.2.trans_eq (by push_cast; ring))⟩
      rw [ite_eq_left h, ite_eq_left (hs.2.trans_le (hmem (Nat.succ_le_of_lt h))), hs']
    · rw [ite_eq_left le_rfl, hNd] at hs
      rw [ite_eq_right (lt_irrefl _), ite_eq_right hs.1.not_gt]

/-- **The total variance and the smoothing of the terminal function.** Let `w` have the value `1` on
`[T, S]`. On `[0, T]` the second moments for `f` and the total variance `S` are the second moments
for the function `x ↦ log 𝔼 exp f (x + √(S - T) Z)` and the total variance `T`. -/
theorem parisiDerivSecondMomentOfWeight_eq_of_smoothing (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hT : 0 < T) (hTS : T ≤ S) (hw : MonotoneOn w (Icc 0 S))
    (hw01 : MapsTo w (Icc 0 S) (Icc 0 1)) (hw1 : ∀ s ∈ Icc T S, w s = 1) (ht : t ∈ Icc 0 T) :
    parisiDerivSecondMomentOfWeight f S w t = parisiDerivSecondMomentOfWeight
      (fun x => Real.log (∫ y, Real.exp (f (x + √(S - T) * y)) ∂gaussianReal 0 1)) T w t := by
  have hsub : Icc 0 T ⊆ Icc 0 S := Icc_subset_Icc_right hTS
  obtain ⟨h1, h2, h3, h4⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ 1 (fun _ => 1)
    fun _ => √(S - T)
  rw [← parisiRecursion_one_weight_one]
  set U := parisiRecursion f 1 (fun _ => 1) fun _ => √(S - T) with hU
  have hlim := tendsto_parisiDerivSecondMomentOfWeight h1 h2 h3 h4 (hw.mono hsub)
    (hw01.mono_left hsub) ht
  obtain ⟨C, hC0, hC⟩ := exists_forall_abs_parisiDerivSecondMomentOfWeight_sub_le hf hD hf' hD₂
  have hd0 := tendsto_const_div_atTop_nhds_zero_nat T
  -- the grid points below `t` converge to `t`
  have hj (N : ℕ) (hN : 0 < N) : (⌊t / (T / N)⌋₊ : ℝ) * (T / N) ≤ t ∧
      t - T / N ≤ ⌊t / (T / N)⌋₊ * (T / N) := by
    have hd : 0 < T / N := by positivity
    have := (div_lt_iff₀ hd).1 (Nat.lt_floor_add_one (t / (T / N)))
    exact ⟨(le_div_iff₀ hd).1 (Nat.floor_le (div_nonneg ht.1 hd.le)), by linarith⟩
  have htlim : Tendsto (fun N : ℕ => (⌊t / (T / N)⌋₊ : ℝ) * (T / N)) atTop (𝓝[Icc 0 S] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using hd0.const_sub t) tendsto_const_nhds
      ((eventually_gt_atTop 0).mono fun N hN => (hj N hN).2)
      ((eventually_gt_atTop 0).mono fun N hN => (hj N hN).1),
      (eventually_gt_atTop 0).mono fun N hN => ⟨by positivity, (hj N hN).1.trans (hsub ht).2⟩⟩
  have hcont := (continuousOn_parisiDerivSecondMomentOfWeight hf hD hf' hD₂ hw hw01 t
    (hsub ht)).tendsto.comp htlim
  refine tendsto_nhds_unique hcont (Tendsto.congr_dist hlim (squeeze_zero' (.of_forall fun _ =>
    dist_nonneg) ?_ (by
      simpa only [Real.sqrt_zero, mul_zero] using hd0.sqrt.const_mul C)))
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hd : 0 < T / N := by positivity
  have hNd : N * (T / N) = T := by field_simp
  have hg := monotoneOn_mapsTo_gridWeight hT hw hw01 hN
  have hjN : ⌊t / (T / N)⌋₊ ≤ N := Nat.floor_le_of_le
    ((div_le_iff₀ hd).2 (ht.2.trans_eq hNd.symm))
  rw [hU, ← parisiDerivSecondMomentOfWeight_gridWeight hf hD hf' hD₂ hT hTS hw hw01 hN hjN,
    Real.dist_eq, Function.comp_apply]
  refine (hC hw hw01 hg.1 hg.2 ⟨by positivity, (hj N hN).1.trans (hsub ht).2⟩).trans ?_
  gcongr
  exact integral_abs_sub_gridWeight_le hT hTS hw hw01 hw1 hN

end SpinGlasses

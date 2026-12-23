/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.MinimaxLaplaceDuality
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExponentialRate
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.LogConcaveSublevel
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.VolumeInBalls
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintMinimax
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardFunctionalConvexity

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardFunctionalThresholdLaw
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.OverlapNotation
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The volume of the solutions of hard constraints in balls

Let `M ≤ a N` with `a < 1`, let `|τ k| ≤ L`, and let `g k` be independent standard Gaussian vectors
in `ℝ^N`. This file computes the Lebesgue volume of the set of the points `σ` with
`⟪g k, σ⟫ / √N ≥ τ k` for all `k` and `‖σ‖² ≤ ρ N`, on the exponential scale. The value is
`inf_q` of the functional `thresholdLawHardFunctional` without confinement and field, at the radius
`ρ`, plus `log (2 π e) / 2`. The estimate holds for all `ρ` in a compact interval at the same time,
outside one exponentially small event.

The minimax formula for a Gaussian confinement gives the Laplace transform of the volume as a
function of `ρ`. The volume follows by duality. The lower bound uses the concavity of the
log-volume in `ρ`, and the upper bound uses the concavity of the functional in `ρ`. Only finitely
many confinements are used, so a union bound gives all the radii.

## Main results

* `SpinGlasses.exists_measureReal_volume_ball_not_le`: the volume in balls.

## References

* A. Y. Chen, A. El Alaoui, *How abundant are good interpolators?*, arXiv:2606.06469.
-/

public section

open MeasureTheory ProbabilityTheory Set Module
open scoped Real ENNReal

namespace SpinGlasses

open scoped ConstraintOverlaps

/-! ### One disorder -/

/-- An exponential lower bound for a number, as a bound for its normalized logarithm. -/
private theorem pos_and_lt_inv_mul_log_sub {d x c V : ℝ} (hd : 0 < d)
    (h : Real.exp (d * (x + c)) < V) : 0 < V ∧ x < d⁻¹ * Real.log V - c := by
  have hV := (Real.exp_pos _).trans h
  refine ⟨hV, lt_sub_iff_add_lt.2 ?_⟩
  rw [inv_mul_eq_div, lt_div_iff₀' hd]
  exact (Real.lt_log_iff_exp_lt hV).2 h

section OneDisorder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The dimension as a real number. -/
local notation "dim" => (finrank ℝ E : ℝ)

/-- The centered Gaussian measure of variance `1 / (2 κ)`. -/
local notation "confined[" κ "]" =>
  Measure.map (fun x => (√(2 * κ))⁻¹ • x) (stdGaussian E)

/-- The constant `log (2 π e) / 2`. -/
local notation "c₀" => Real.log (2 * π * Real.exp 1) / 2

/-- A grid point which is larger than a given number by between one and two steps. -/
private theorem exists_lt_add_le_grid {κ₀ κ₁ η : ℝ} (hη : 0 < η) {n : ℕ}
    (hn : (κ₁ - κ₀) / η + 2 ≤ n) {κ : ℝ} (hκ : κ ∈ Icc κ₀ κ₁) :
    ∃ i < n, κ + η ≤ κ₀ + i * η ∧ κ₀ + i * η ≤ κ + 2 * η := by
  have h0 : 0 ≤ (κ - κ₀) / η := div_nonneg (sub_nonneg.2 hκ.1) hη.le
  have h1 := Nat.le_ceil ((κ - κ₀) / η)
  have h2 := Nat.ceil_lt_add_one h0
  have h3 : (κ - κ₀) / η ≤ (κ₁ - κ₀) / η :=
    div_le_div_of_nonneg_right (sub_le_sub_right hκ.2 _) hη.le
  have e : (κ - κ₀) / η * η = κ - κ₀ := div_mul_cancel₀ _ hη.ne'
  refine ⟨⌈(κ - κ₀) / η⌉₊ + 1, ?_, ?_, ?_⟩
  · have : ((⌈(κ - κ₀) / η⌉₊ + 1 : ℕ) : ℝ) < n := by
      push_cast
      linarith only [h2, h3, hn]
    exact_mod_cast this
  · push_cast
    linarith only [mul_le_mul_of_nonneg_right h1 hη.le, e]
  · push_cast
    linarith only [mul_le_mul_of_nonneg_right h2.le hη.le, e]

/-- The normalized logarithm of the volume of a convex set in the ball of squared radius `r d` is a
concave nondecreasing function of `r` on an upper set of nonnegative numbers. -/
private theorem concaveOn_monotoneOn_log_volume_div (hd : 0 < finrank ℝ E) {C : Set E}
    (hC : MeasurableSet C) (hCc : Convex ℝ C) (c : ℝ) {I : Set ℝ}
    (hI : I = {r | 0 < volume.real {x | x ∈ C ∧ ‖x‖ ^ 2 ≤ r * dim}}) {W : ℝ → ℝ}
    (hW : W = fun r => dim⁻¹ * Real.log (volume.real {x | x ∈ C ∧ ‖x‖ ^ 2 ≤ r * dim}) - c) :
    ConcaveOn ℝ I W ∧ MonotoneOn W I ∧ IsUpperSet I ∧ I ⊆ Ici 0 := by
  have hmono {r r' : ℝ} (h : r ≤ r') : volume.real {x | x ∈ C ∧ ‖x‖ ^ 2 ≤ r * dim} ≤
      volume.real {x | x ∈ C ∧ ‖x‖ ^ 2 ≤ r' * dim} :=
    measureReal_mono (fun x hx => ⟨hx.1, hx.2.trans (by gcongr)⟩)
      (volume_inter_sq_norm_le_ne_top C _)
  have hconv : ConvexOn ℝ C fun x : E => ‖x‖ ^ 2 :=
    (convexOn_norm hCc).pow (fun _ _ => norm_nonneg _) 2
  have h1 := (hconv.concaveOn_log_measureReal_sublevel
    (fun _ h0 h1 => TauCeti.hasPrekopaLeindler_volume E h0 h1) hC (by fun_prop)
    (volume_inter_sq_norm_le_ne_top C)).comp_linearMap (LinearMap.mulRight ℝ dim)
  subst hI hW
  refine ⟨(h1.smul (inv_nonneg.2 (Nat.cast_nonneg _))).sub (convexOn_const c h1.1),
    fun r hr r' _ h => ?_,
    fun r r' h hr => lt_of_lt_of_le hr (hmono h), fun r hr => ?_⟩
  · exact sub_le_sub_right (mul_le_mul_of_nonneg_left (Real.log_le_log hr (hmono h))
      (inv_nonneg.2 (Nat.cast_nonneg _))) c
  · by_contra hneg
    rw [mem_Ici, not_le] at hneg
    have h0 : {x | x ∈ C ∧ ‖x‖ ^ 2 ≤ r * dim} = ∅ := eq_empty_of_forall_notMem fun x hx =>
      ((sq_nonneg _).trans hx.2).not_gt (mul_neg_of_neg_of_pos hneg (Nat.cast_pos.2 hd))
    rw [mem_ofPred_eq, h0, measureReal_empty] at hr
    exact lt_irrefl _ hr

variable {C : Set E} {Φ : ℝ → ℝ → ℝ} {F : ℕ → ℝ} {κ₀ κ₁ η e b B₀ γ r₁ ρ R Q ε : ℝ} {n : ℕ}

/-- **The lower bound for the volume, for one set.** The Gaussian measures of `C` at the
confinements `κ = κ₀ + i η` are at least `exp (d (F i - e + (1 + log (2 κ)) / 2))`, and `F i` is at
least `sup_r inf_q (Φ q r - κ r) - e`. -/
private theorem exists_exp_le_volume_of_confined (hd : 0 < finrank ℝ E) (hC : MeasurableSet C)
    (hCc : Convex ℝ C) (hη : 0 < η) (hn : (κ₁ - κ₀) / η + 2 ≤ n) (he : 4 * e ≤ 1)
    (heε : 4 * e < ε) (hηR : 2 * η * R ≤ e) (hG : (κ₁ + 2 * η) / η < Real.exp (dim * e))
    (hF : ∀ i < n, ∀ r, 0 < r → ∃ q, 0 ≤ q ∧ q < r ∧ Φ q r - (κ₀ + i * η) * r ≤ F i + e)
    (hZ : ∀ i < n, Real.exp (dim * (F i - e + (1 + Real.log (2 * (κ₀ + i * η))) / 2)) ≤
      confined[κ₀ + i * η].real C)
    (hκ₀ : 0 < κ₀) (hκκ : κ₀ ≤ κ₁) (hr₁ : 0 < r₁) (hr₁R : r₁ ≤ R) (hκr : κ₀ * r₁ ≤ 1)
    (hγ : 0 < γ) (hγρ : γ < ρ) (hρR : ρ ≤ R) (hκρ : 1 ≤ 2 * κ₁ * ρ)
    (hκγ : Real.log ρ / 2 + B₀ + 1 ≤ κ₁ * γ)
    (h₁ : ∀ q, 0 ≤ q → q < r₁ → Real.log ρ / 2 + 2 ≤ Φ q r₁)
    (hB : ∀ q, 0 ≤ q → q < ρ - γ → -B₀ ≤ Φ q (ρ - γ)) :
    ∃ q, 0 ≤ q ∧ q < ρ ∧
      Real.exp (dim * (Φ q ρ + c₀ - ε)) ≤ volume.real {x | x ∈ C ∧ ‖x‖ ^ 2 ≤ ρ * dim} := by
  have hd0 : (0 : ℝ) < dim := Nat.cast_pos.2 hd
  have hρ : 0 < ρ := hγ.trans hγρ
  obtain ⟨hW, hmono, hI, hI0⟩ := concaveOn_monotoneOn_log_volume_div hd hC hCc c₀ rfl rfl
  have hb : ∀ r ∈ {r | 0 < volume.real {x | x ∈ C ∧ ‖x‖ ^ 2 ≤ r * dim}}, ρ ≤ r →
      dim⁻¹ * Real.log (volume.real {x | x ∈ C ∧ ‖x‖ ^ 2 ≤ r * dim}) - c₀ - κ₁ * r ≤
        Real.log ρ / 2 - κ₁ * ρ := fun r hr hle => by
    have hr0 : 0 < r := hρ.trans_le hle
    have h1 : dim⁻¹ * Real.log (volume.real {x | x ∈ C ∧ ‖x‖ ^ 2 ≤ r * dim}) ≤
        Real.log r / 2 + c₀ :=
      (inv_mul_le_iff₀ hd0).2 ((Real.log_le_iff_le_exp hr).2 (volume_real_sq_norm_le_le_exp hr0 C))
    have h2 := Real.log_le_sub_one_of_pos (div_pos hr0 hρ)
    rw [Real.log_div hr0.ne' hρ.ne', div_sub_one hρ.ne'] at h2
    have h3 : (r - ρ) / ρ ≤ 2 * κ₁ * (r - ρ) := by
      rw [div_le_iff₀ hρ]
      linarith only [mul_le_mul_of_nonneg_right hκρ (sub_nonneg.2 hle)]
    linarith only [h1, h2, h3]
  have hS : ∀ κ ∈ Icc κ₀ κ₁, ∀ r v : ℝ, 0 < r → r ≤ R → (∀ q, 0 ≤ q → q < r → v ≤ Φ q r) →
      ∃ r' ∈ {r | 0 < volume.real {x | x ∈ C ∧ ‖x‖ ^ 2 ≤ r * dim}}, v - κ * r - 4 * e <
        dim⁻¹ * Real.log (volume.real {x | x ∈ C ∧ ‖x‖ ^ 2 ≤ r' * dim}) - c₀ - κ * r' :=
    fun κ hκ r v hr hrR hv => by
    obtain ⟨i, hi, hlo, hhi⟩ := exists_lt_add_le_grid hη hn hκ
    obtain ⟨q, hq, hqr, h1⟩ := hF i hi r hr
    have hκ0 : 0 < κ := hκ₀.trans_le hκ.1
    have hgap : η ≤ κ₀ + i * η - κ := by linarith only [hlo]
    have hratio : (κ₀ + i * η) / (κ₀ + i * η - κ) ≤ (κ₁ + 2 * η) / η :=
      div_le_div₀ (by linarith only [hκ0, hκ.2, hη]) (by linarith only [hhi, hκ.2]) hη hgap
    obtain ⟨r', hr', h2⟩ := exists_exp_lt_volume_real_inter_sq_norm_le hd (by positivity)
      (sub_pos.1 (hη.trans_le hgap)) (hratio.trans_lt hG) hC (hZ i hi)
    obtain ⟨h3, h4⟩ := pos_and_lt_inv_mul_log_sub hd0 h2
    refine ⟨r', h3, ?_⟩
    have h5 : (κ₀ + i * η) * r ≤ (κ + 2 * η) * r := mul_le_mul_of_nonneg_right hhi hr.le
    have h6 : 2 * η * r ≤ 2 * η * R := mul_le_mul_of_nonneg_left hrR (by positivity)
    linarith only [hv q hq hqr, h1, h4, h5, h6, hηR]
  obtain ⟨hρI, q, hq, hqρ, h⟩ := exists_sub_le_of_forall_exists_sub_mul (Φ := Φ)
    (b := Real.log ρ / 2) (e := 4 * e) hW hmono hI hI0 hb hS hκ₀.le hκκ hr₁ hr₁R hκr he heε hγ
    hγρ hρR hκγ h₁ hB
  refine ⟨q, hq, hqρ, ?_⟩
  rw [← Real.le_log_iff_exp_le hρI, ← le_inv_mul_iff₀ hd0]
  linarith only [h]

/-- **The upper bound for the volume, for one set.** Here `F i` is at most
`sup_r inf_q (Φ q r - κ r) + e`, where the supremum is over `0 < r ≤ Q`. -/
private theorem volume_le_exp_of_confined (hd : 0 < finrank ℝ E) (hC : MeasurableSet C)
    (hη : 0 < η) (hn : (κ₁ - κ₀) / η + 2 ≤ n)
    (hε : 2 * η * (Q + R) + 2 * e < ε)
    (hF : ∀ i < n, ∃ r, 0 < r ∧ r ≤ Q ∧ ∀ q, 0 ≤ q → q < r → F i ≤ Φ q r - (κ₀ + i * η) * r + e)
    (hZ : ∀ i < n, confined[κ₀ + i * η].real C ≤
      Real.exp (dim * (F i + e + (1 + Real.log (2 * (κ₀ + i * η))) / 2)))
    (hΦ : ∀ q ρ : ℝ, 0 ≤ q → q < ρ → ∃ m : ℝ, 0 ≤ m ∧ ∀ r, 0 < r → ∃ q', 0 ≤ q' ∧ q' < r ∧
      Φ q' r ≤ Φ q ρ + m * (r - ρ))
    (hΦ₀ : Φ 0 ρ ≤ Real.log ρ / 2)
    (hκ₀ : 0 < κ₀) (hr₁ : 0 < r₁) (hκr : κ₀ * r₁ ≤ 1)
    (hγ : 0 < γ) (hγρ : γ < ρ) (hρR : ρ ≤ R)
    (hκγ : Real.log ρ / 2 + B₀ + 1 ≤ κ₁ * γ)
    (h₁ : ∀ q, 0 ≤ q → q < r₁ → Real.log ρ / 2 + 2 ≤ Φ q r₁)
    (hB : ∀ q, 0 ≤ q → q < ρ - γ → -B₀ ≤ Φ q (ρ - γ)) {q : ℝ} (hq : 0 ≤ q) (hqρ : q < ρ) :
    volume.real {x | x ∈ C ∧ ‖x‖ ^ 2 ≤ ρ * dim} ≤ Real.exp (dim * (Φ q ρ + c₀ + ε)) := by
  have hd0 : (0 : ℝ) < dim := Nat.cast_pos.2 hd
  have hρ : 0 < ρ := hγ.trans hγρ
  rcases measureReal_nonneg.eq_or_lt with h0 | h0
  · exact h0.symm.trans_le (Real.exp_pos _).le
  rw [← Real.log_le_iff_le_exp h0, ← inv_mul_le_iff₀ hd0]
  have h := le_add_of_forall_exists_le_add_mul (Φ := Φ) (Q := Q + R)
    (w := dim⁻¹ * Real.log (volume.real {x | x ∈ C ∧ ‖x‖ ^ 2 ≤ ρ * dim}) - c₀) hΦ
    (fun m hm => ?_) hr₁ hκr hγ hγρ hκγ (by positivity : 0 ≤ 2 * η) hε hΦ₀ h₁ hB hq hqρ
  · linarith only [h]
  obtain ⟨i, hi, hlo, hhi⟩ := exists_lt_add_le_grid hη hn hm
  obtain ⟨r, hr, hrQ, h1⟩ := hF i hi
  refine ⟨κ₀ + i * η, F i, ?_, ?_, r, hr, ?_, h1⟩
  · rw [abs_of_nonneg (by linarith only [hlo, hη])]
    linarith only [hhi]
  · have h2 := volume_real_inter_sq_norm_le_le_exp (by positivity) hC (hZ i hi) ρ
    rw [← Real.log_le_iff_le_exp h0, ← inv_mul_le_iff₀ hd0] at h2
    linarith only [h2]
  · rw [abs_le]
    constructor <;> linarith only [hr, hrQ, hρ, hρR]

/-- **Both bounds for the volume, for one set.** The numbers `N`, `ρ₁`, `r₁`, `κ₁` and `η` are those
of the proof for all disorders. -/
private theorem volume_bounds_of_confined {N : ℕ} {ρ₁ : ℝ} (hdim : finrank ℝ E = N) (hN : 0 < N)
    (hC : MeasurableSet C ∧ Convex ℝ C) (hη : 0 < η) (hn : (κ₁ - r₁⁻¹) / η + 2 ≤ n) (he : 0 < e)
    (he1 : e ≤ ε / 8) (he2 : e ≤ 1 / 8) (hQ : 0 < Q) (hηe : 2 * η * (Q + R) ≤ e)
    (hG : (κ₁ + 2 * η) / η < Real.exp (N * e))
    (hF₁ : ∀ i < n, ∀ r, 0 < r → ∃ q, 0 ≤ q ∧ q < r ∧ Φ q r - (r₁⁻¹ + i * η) * r ≤ F i + e)
    (hF₂ : ∀ i < n, ∃ r, 0 < r ∧ r ≤ Q ∧ ∀ q, 0 ≤ q → q < r →
      F i ≤ Φ q r - (r₁⁻¹ + i * η) * r + e)
    (hZ : ∀ i < n, Real.exp (N * (F i - e + (1 + Real.log (2 * (r₁⁻¹ + i * η))) / 2)) ≤
      confined[r₁⁻¹ + i * η].real C ∧ confined[r₁⁻¹ + i * η].real C ≤
        Real.exp (N * (F i + e + (1 + Real.log (2 * (r₁⁻¹ + i * η))) / 2)))
    (hΦ : ∀ q ρ : ℝ, 0 ≤ q → q < ρ → ∃ m : ℝ, 0 ≤ m ∧ ∀ r, 0 < r → ∃ q', 0 ≤ q' ∧ q' < r ∧
      Φ q' r ≤ Φ q ρ + m * (r - ρ))
    (hΦ₀ : Φ 0 ρ ≤ Real.log ρ / 2) (hr₁ : 0 < r₁) (hκκ : r₁⁻¹ ≤ κ₁) (hr₁R : r₁ ≤ R)
    (hγ : 0 < γ) (hγρ : γ < ρ) (hρ₁ : ρ ≤ ρ₁) (hρR : ρ₁ ≤ R) (hκρ : 1 ≤ 2 * κ₁ * ρ)
    (hκγ : Real.log ρ₁ / 2 + B₀ + 1 ≤ κ₁ * γ)
    (h₁ : ∀ q, 0 ≤ q → q < r₁ → Real.log ρ₁ / 2 + 2 ≤ Φ q r₁)
    (hB : ∀ q, 0 ≤ q → q < ρ - γ → -B₀ ≤ Φ q (ρ - γ)) :
    (∃ q, 0 ≤ q ∧ q < ρ ∧
      Real.exp (N * (Φ q ρ + c₀ - ε)) ≤ volume.real {x | x ∈ C ∧ ‖x‖ ^ 2 ≤ ρ * N}) ∧
    ∀ q, 0 ≤ q → q < ρ →
      volume.real {x | x ∈ C ∧ ‖x‖ ^ 2 ≤ ρ * N} ≤ Real.exp (N * (Φ q ρ + c₀ + ε)) := by
  subst hdim
  have hlog : Real.log ρ ≤ Real.log ρ₁ := Real.log_le_log (hγ.trans hγρ) hρ₁
  have hκr := (inv_mul_cancel₀ hr₁.ne').le
  have hκγ' : Real.log ρ / 2 + B₀ + 1 ≤ κ₁ * γ := by linarith only [hlog, hκγ]
  have h₁' (q : ℝ) (hq : 0 ≤ q) (hqr : q < r₁) : Real.log ρ / 2 + 2 ≤ Φ q r₁ := by
    linarith only [hlog, h₁ q hq hqr]
  have hηQ : 0 < 2 * η * Q := by positivity
  exact ⟨exists_exp_le_volume_of_confined hN hC.1 hC.2 hη hn (by linarith only [he2])
      (by linarith only [he1, he]) (by linarith only [hηe, hηQ]) hG hF₁ (fun i hi => (hZ i hi).1)
      (inv_pos.2 hr₁) hκκ hr₁ hr₁R hκr hγ hγρ (hρ₁.trans hρR) hκρ hκγ' h₁' hB,
    fun q hq hqρ => volume_le_exp_of_confined hN hC.1 hη hn (by linarith only [hηe, he1, he]) hF₂
      (fun i hi => (hZ i hi).2) hΦ hΦ₀ (inv_pos.2 hr₁) hr₁ hκr hγ hγρ (hρ₁.trans hρR) hκγ' h₁'
      hB hq hqρ⟩

end OneDisorder

/-! ### All disorders -/

/-- The set of the solutions of the constraints is measurable and convex. -/
private theorem measurableSet_and_convex_hardConstraint {N M : ℕ} (τ : Fin M → ℝ)
    (g : Fin M → Fin N → ℝ) : MeasurableSet
      {σ : ℝ^N | ∀ k, τ k ≤ (√N)⁻¹ * ∑ i, g k i * σ i} ∧
      Convex ℝ {σ : ℝ^N | ∀ k, τ k ≤ (√N)⁻¹ * ∑ i, g k i * σ i} := by
  simp only [ofPred_forall]
  refine ⟨MeasurableSet.iInter fun k => measurableSet_le measurable_const (by fun_prop),
    convex_iInter fun k => convex_halfSpace_ge (f := fun σ : ℝ^N => (√N)⁻¹ * ∑ i, g k i * σ i)
      ⟨fun x y => ?_, fun c x => ?_⟩ _⟩
  · simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  · simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The minimax formula without field, for finitely many confinements at the same time. The union
bound gives the factor `n`. -/
private theorem exists_hardConstraint_minimax_grid {κ₀ κ₂ a L e : ℝ} (hκ₀ : 0 < κ₀) (ha : a < 1)
    (he : 0 < e) :
    ∃ (Q K : ℝ) (N₀ : ℕ), 0 < Q ∧ 0 < K ∧ ∀ (n : ℕ) (η : ℝ) (N M : ℕ) (τ : Fin M → ℝ)
      (ν : Measure ℝ), 0 ≤ η → κ₀ + n * η ≤ κ₂ → N₀ ≤ N → (M : ℝ) ≤ a * N → (∀ k, |τ k| ≤ L) →
      ν = (N : ℝ≥0∞)⁻¹ • ∑ k, Measure.dirac (τ k) →
      ∃ F : ℕ → ℝ,
        (∀ i < n, ∀ r, 0 < r → ∃ q, 0 ≤ q ∧ q < r ∧
          thresholdLawHardFunctional ν 0 0 q r - (κ₀ + i * η) * r ≤ F i + e) ∧
        (∀ i < n, ∃ r, 0 < r ∧ r ≤ Q ∧ ∀ q, 0 ≤ q → q < r →
          F i ≤ thresholdLawHardFunctional ν 0 0 q r - (κ₀ + i * η) * r + e) ∧
        (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1).real
          {g | ¬ ∀ i < n,
            Real.exp (N * (F i - e + (1 + Real.log (2 * (κ₀ + i * η))) / 2)) ≤
              ((stdGaussian (ℝ^N)).map fun x => (√(2 * (κ₀ + i * η)))⁻¹ • x).real
                {σ : ℝ^N | ∀ k, τ k ≤ (√N)⁻¹ * ∑ i, g k i * σ i} ∧
            ((stdGaussian (ℝ^N)).map fun x => (√(2 * (κ₀ + i * η)))⁻¹ • x).real
                {σ : ℝ^N | ∀ k, τ k ≤ (√N)⁻¹ * ∑ i, g k i * σ i} ≤
              Real.exp (N * (F i + e + (1 + Real.log (2 * (κ₀ + i * η))) / 2))} ≤
          n * (K * Real.exp (-N / K)) := by
  obtain ⟨c₁, Q, K, N₀, hc₁, hcQ, hK, H⟩ := exists_hardConstraint_minimax (κ₁ := κ₂) (h₀ := 0)
    (L := L) hκ₀ ha he
  refine ⟨Q, K, N₀, hc₁.trans_le hcQ, hK, fun n η N M τ ν hη hn hN hM hτ hν => ?_⟩
  have hgrid (i : ℕ) (hi : i < n) := H N M (κ₀ + i * η) 0 τ ν hN
    (le_add_of_nonneg_right (by positivity)) (hn.trans' (by gcongr)) abs_zero.le hM hτ hν
  choose! F h1 h2 h3 using hgrid
  refine ⟨F, fun i hi r hr => ?_, fun i hi => ?_, ?_⟩
  · simpa only [← thresholdLawHardFunctional_eq_sub] using h1 i hi r hr
  · obtain ⟨r, hr, h4⟩ := h2 i hi
    refine ⟨r, hc₁.trans_le hr.1, hr.2, ?_⟩
    simpa only [← thresholdLawHardFunctional_eq_sub] using h4
  -- the field does not occur in the event
  have h4 (i : ℕ) (hi : i < n) := h3 i hi _ rfl
  simp only [zero_mul, Real.exp_zero, setIntegral_const, smul_eq_mul, mul_one] at h4
  refine (measureReal_mono (s₂ := ⋃ i ∈ Finset.range n, {g : Fin M → Fin N → ℝ |
      ((stdGaussian (ℝ^N)).map fun x => (√(2 * (κ₀ + i * η)))⁻¹ • x).real
        {σ : ℝ^N | ∀ k, τ k ≤ (√N)⁻¹ * ∑ i, g k i * σ i} ∉ Ico (Real.exp (N *
      (F i + (1 + Real.log (2 * (κ₀ + i * η))) / 2 - e))) (Real.exp (N *
      (F i + (1 + Real.log (2 * (κ₀ + i * η))) / 2 + e)))})
      (fun g hg => ?_) (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i hi =>
      le_of_eq_of_le ?_ (h4 i (Finset.mem_range.1 hi))).trans_eq
        (by rw [Finset.card_range, nsmul_eq_mul])))
  · by_contra hcon
    simp only [mem_iUnion, Finset.mem_range, mem_ofPred_eq, not_exists, not_not] at hcon
    exact hg fun i hi => ⟨(hcon i hi).1.trans_eq' (by ring_nf),
      (hcon i hi).2.le.trans_eq (by ring_nf)⟩
  · rw [← mul_one (Measure.real _ _), ← probReal_univ (μ := Measure.pi fun _ : Fin N =>
      gaussianReal 0 1), ← measureReal_prod_prod, prod_univ]
    rfl

/-- Without confinement and field, the functional at `q = 0` is at most `log ρ / 2`. -/
private theorem thresholdLawHardFunctional_zero_le (ν : Measure ℝ) (ρ : ℝ) :
    thresholdLawHardFunctional ν 0 0 0 ρ ≤ Real.log ρ / 2 := by
  have h := integral_nonpos (μ := ν) fun t => integral_log_gaussianTail_nonpos t 0 (ρ - 0)
  rw [thresholdLawHardFunctional_def]
  simp only [sub_zero, zero_div, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at h ⊢
  linarith only [h]

/-- The step `η` and the number `n` of the grid points, and a dimension from which the loss
`log ((κ₁ + 2 η) / η) / N` in the duality is less than `e`. -/
private theorem exists_grid_constants {A e κ₀ κ₁ : ℝ} (hA : 0 < A) (he : 0 < e) (hκκ : κ₀ ≤ κ₁) :
    ∃ (η : ℝ) (n N₁ : ℕ), 0 < η ∧ 2 * η * A ≤ e ∧ (κ₁ - κ₀) / η + 2 ≤ n ∧
      κ₀ + n * η ≤ κ₁ + 3 ∧ ∀ N : ℕ, N₁ ≤ N → (κ₁ + 2 * η) / η < Real.exp (N * e) := by
  set η := min 1 (e / (2 * A)) with hη'
  have hη : 0 < η := by positivity
  have hx : 0 ≤ (κ₁ - κ₀) / η := div_nonneg (sub_nonneg.2 hκκ) hη.le
  refine ⟨η, ⌈(κ₁ - κ₀) / η + 2⌉₊, ⌈(κ₁ + 2 * η) / η / e⌉₊, hη, ?_, Nat.le_ceil _, ?_,
    fun N hN => ?_⟩
  · have h := (le_div_iff₀ (by positivity)).1 (min_le_right 1 (e / (2 * A)))
    linarith only [h, hη']
  · have h1 := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ (κ₁ - κ₀) / η + 2)).le hη.le
    have h2 : (κ₁ - κ₀) / η * η = κ₁ - κ₀ := div_mul_cancel₀ _ hη.ne'
    linarith only [h1, h2, min_le_left 1 (e / (2 * A)), hη']
  · have h := (div_le_iff₀ he).1 (Nat.ceil_le.1 hN)
    linarith only [h, Real.add_one_le_exp (N * e)]

/-- **The volume of the solutions of hard constraints in balls.** Fix a load bound `a < 1`, a bound
`L` for the thresholds, a compact interval `[ρ₀, ρ₁]` of radii with `0 < γ < ρ₀`, a number `B₀` and
`ε > 0`. Let `M ≤ a N`, `|τ k| ≤ L` and `ν = N⁻¹ ∑ k, δ_{τ k}`, and let
`Φ q ρ = thresholdLawHardFunctional ν 0 0 q ρ`. Outside an event of probability at most
`K exp (-N / K)` the following holds for all `ρ ∈ [ρ₀, ρ₁]` at the same time. If `-B₀ ≤ Φ q (ρ - γ)`
for all `q ∈ [0, ρ - γ)`, then the volume of the set of the points `σ` with
`⟪g k, σ⟫ / √N ≥ τ k` for all `k` and `‖σ‖² ≤ ρ N` is

* at least `exp (N (Φ q ρ + log (2 π e) / 2 - ε))` for some `q ∈ [0, ρ)`;
* at most `exp (N (Φ q ρ + log (2 π e) / 2 + ε))` for every `q ∈ [0, ρ)`.

So the normalized logarithm of the volume is `inf_q Φ q ρ + log (2 π e) / 2` up to `ε`. The
condition at `ρ - γ` says that `inf_q Φ q (ρ - γ) ≥ -B₀`. It is stated for all `q`, since the
infimum can be `-∞`, and the infimum of an unbounded set of real numbers is `0` in Mathlib. The
proof gives no bound with uniform constants near the radii where the infimum becomes `-∞`. The signs
of the thresholds do not matter. The probability is an outer measure if the event is not
measurable. -/
theorem exists_measureReal_volume_ball_not_le {ρ₀ ρ₁ γ a L ε : ℝ} (B₀ : ℝ) (hγ : 0 < γ)
    (hγρ : γ < ρ₀) (ha : a < 1) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (τ : Fin M → ℝ) (ν : Measure ℝ), (M : ℝ) ≤ a * N →
      (∀ k, |τ k| ≤ L) → ν = (N : ℝ≥0∞)⁻¹ • ∑ k, Measure.dirac (τ k) →
      (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1).real
        {g | ¬ ∀ ρ ∈ Icc ρ₀ ρ₁,
          (∀ q, 0 ≤ q → q < ρ - γ → -B₀ ≤ thresholdLawHardFunctional ν 0 0 q (ρ - γ)) →
          (∃ q, 0 ≤ q ∧ q < ρ ∧ Real.exp (N * (thresholdLawHardFunctional ν 0 0 q ρ +
              Real.log (2 * π * Real.exp 1) / 2 - ε)) ≤
            volume.real {σ : ℝ^N | (∀ k, τ k ≤ (√N)⁻¹ * ∑ i, g k i * σ i) ∧
              ‖σ‖ ^ 2 ≤ ρ * N}) ∧
          ∀ q, 0 ≤ q → q < ρ →
            volume.real {σ : ℝ^N | (∀ k, τ k ≤ (√N)⁻¹ * ∑ i, g k i * σ i) ∧
              ‖σ‖ ^ 2 ≤ ρ * N} ≤ Real.exp (N * (thresholdLawHardFunctional ν 0 0 q ρ +
                Real.log (2 * π * Real.exp 1) / 2 + ε))} ≤
        K * Real.exp (-N / K) := by
  -- the constants, in the order in which they depend on each other
  obtain ⟨r₁, hr₁, hlarge⟩ := exists_forall_ge_thresholdLawHardFunctional_zero (a := a)
    (T := |a| * L ^ 2) (by linarith only [ha]) (by positivity) (Real.log ρ₁ / 2 + 2)
  set κ₁ := max r₁⁻¹ (max (1 / (2 * ρ₀)) ((Real.log ρ₁ / 2 + B₀ + 1) / γ)) with hκ₁
  have hκκ : r₁⁻¹ ≤ κ₁ := le_max_left _ _
  have hκρ₀ : 1 / (2 * ρ₀) ≤ κ₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hκγ : (Real.log ρ₁ / 2 + B₀ + 1) / γ ≤ κ₁ := (le_max_right _ _).trans (le_max_right _ _)
  rw [div_le_iff₀ (by linarith only [hγ, hγρ])] at hκρ₀
  rw [div_le_iff₀ hγ] at hκγ
  set e := min (ε / 8) (1 / 8) with he'
  have he : 0 < e := by positivity
  obtain ⟨Q, K, N₀, hQ, hK, hprob⟩ := exists_hardConstraint_minimax_grid (κ₂ := κ₁ + 3) (L := L)
    (inv_pos.2 hr₁) ha he
  set R := max ρ₁ r₁ with hR'
  have hR : 0 < R := hr₁.trans_le (le_max_right _ _)
  obtain ⟨η, n, N₁, hη, hηe, hn, hnκ, hN₁⟩ := exists_grid_constants (add_pos hQ hR) he hκκ
  have hn0 : (0 : ℝ) < n := hn.trans_lt' (add_pos_of_nonneg_of_pos
    (div_nonneg (sub_nonneg.2 hκκ) hη.le) two_pos)
  set K' := n * K + (Real.exp 1 + N₀ + N₁ + 1) with hK'
  have hK'0 : 0 < K' := by positivity
  refine ⟨K', hK'0, fun N M τ ν hM hτ hν => ?_⟩
  -- small dimensions
  rcases le_or_gt (N : ℝ) K' with hN | hN
  · exact measureReal_le_one.trans (Real.one_le_mul_exp_neg_div
      (by rw [hK']; linarith only [show 0 ≤ n * K + N₀ + N₁ by positivity]) hN)
  have hNN : (N₀ : ℝ) + N₁ + 1 < N := by
    linarith only [hN, hK', show 0 ≤ n * K by positivity, Real.exp_pos 1]
  have hNN' : N₀ + N₁ + 1 < N := by exact_mod_cast hNN
  have hN0 : 0 < N := by omega
  obtain ⟨F, hF₁, hF₂, hF₃⟩ := hprob n η N M τ ν hη.le hnκ (by omega) hM hτ hν
  obtain ⟨hfin, hνa, hνi, hνT⟩ := isFiniteMeasure_and_bounds_inv_smul_sum_dirac hN0 hM hτ hν
  refine (measureReal_mono fun g hg => ?_).trans (hF₃.trans ?_)
  · refine fun hgood => hg fun ρ hρ hB => volume_bounds_of_confined finrank_euclideanSpace_fin hN0
      (measurableSet_and_convex_hardConstraint τ g) hη hn he (min_le_left _ _) (min_le_right _ _)
      hQ hηe (hN₁ N (by omega)) hF₁ hF₂ hgood
      (fun q ρ hq hqρ => exists_forall_exists_thresholdLawHardFunctional_le_add_mul
        (hνa.trans ha.le) hνi 0 hq hqρ) (thresholdLawHardFunctional_zero_le ν ρ) hr₁ hκκ
      (le_max_right _ _) hγ (hγρ.trans_le hρ.1) hρ.2 (le_max_left _ _)
      (hκρ₀.trans (by
        linarith only [mul_le_mul_of_nonneg_left hρ.1 ((inv_pos.2 hr₁).le.trans hκκ)])) hκγ
      (fun q => hlarge ν hνa hνi hνT 0 q r₁ le_rfl) hB
  · have hsum := Real.sum_mul_exp_neg_div_le (s := Finset.range n) (K := fun _ => K) (x := N)
      (fun _ _ => hK) N.cast_nonneg
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    exact hsum.trans (Real.mul_exp_neg_div_le_mul_exp_neg_div (by positivity)
      (le_add_of_nonneg_right (by positivity)) N.cast_nonneg)

end SpinGlasses

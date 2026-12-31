/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Approximation of a positive density by bounded densities

Let `η > 0` be a density with respect to a probability measure `μ`. Cutting `η` off at the levels
`(1 / 16) ^ (k + 1)` and `b k → ∞` and dividing by the new integral gives densities between two
positive constants which converge to `η` geometrically fast, both in total variation and in the
relative entropy of consecutive densities. Each of them is a continuous function of `η`, so it is
measurable with respect to every σ-algebra for which `η` is measurable. This reduces statements on
all positive densities to bounded ones, for example that a positive density of Brownian motion is a
stochastic exponential.

## Main results

* `MeasureTheory.exists_seq_density`: the approximation.
* `MeasureTheory.withDensity_ofReal_apply_le_add_integral_abs_sub`: changing a density by `ε` in
  `L¹` changes the mass of a set by at most `ε`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 4.11 (a), where
  the approximation is used.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

variable {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}

/-- Changing a density by `ε` in `L¹` changes the mass of each set by at most `ε`. -/
theorem withDensity_ofReal_apply_le_add_integral_abs_sub {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) {A : Set α} (hA : MeasurableSet A) :
    μ.withDensity (fun x ↦ ENNReal.ofReal (f x)) A ≤
      μ.withDensity (fun x ↦ ENNReal.ofReal (g x)) A + ENNReal.ofReal (∫ x, |g x - f x| ∂μ) := by
  rw [withDensity_apply _ hA, withDensity_apply _ hA, ofReal_integral_eq_lintegral_ofReal
    (f := fun x ↦ |g x - f x|) (hg.sub hf).abs (.of_forall fun _ ↦ abs_nonneg _)]
  refine le_trans ?_ (add_le_add le_rfl (setLIntegral_le_lintegral A _))
  rw [← lintegral_add_left' hg.aemeasurable.ennreal_ofReal.restrict]
  refine lintegral_mono fun x ↦ (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  linarith only [neg_abs_le (g x - f x)]

/-- Normalizing a function `θ ≥ 0` with integral `c` to a density changes its distance from `η` in
`L¹` by at most `|c - 1|`. -/
theorem integral_abs_div_integral_sub_le {θ η : α → ℝ} (hθ : Integrable θ μ) (hη : Integrable η μ)
    (h0 : ∀ x, 0 ≤ θ x) (hc : 0 < ∫ x, θ x ∂μ) :
    ∫ x, |θ x / (∫ x, θ x ∂μ) - η x| ∂μ ≤ ∫ x, |θ x - η x| ∂μ + |(∫ x, θ x ∂μ) - 1| := by
  set c := ∫ x, θ x ∂μ with hcdef
  have h2 (x : α) : |θ x / c - η x| ≤ |θ x - η x| + θ x * (|c - 1| / c) := by
    have h3 : θ x / c - η x = (θ x - η x) + θ x * ((1 - c) / c) := by
      field_simp [hc.ne']
      ring
    rw [h3]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_of_nonneg (h0 x), abs_div]
    rw [abs_of_pos hc, abs_sub_comm 1]
  have hi : Integrable (fun x ↦ |θ x - η x|) μ := (hθ.sub hη).abs
  refine (integral_mono_of_nonneg (.of_forall fun x ↦ abs_nonneg _)
    (hi.add (hθ.mul_const _)) (.of_forall h2)).trans_eq ?_
  rw [integral_add' hi (hθ.mul_const _), integral_mul_const, ← hcdef, mul_div_cancel₀ _ hc.ne']

/-- Two functions `θ, θ' > 0` with integrals `c` and `c'` satisfy
`∫ (θ / c) (log (θ / c) - log (θ' / c')) ≤ (B + c' - c) / c` if `θ (log θ - log θ') ≤ B`
everywhere. -/
theorem integral_div_mul_log_sub_log_le [IsProbabilityMeasure μ] {θ θ' : α → ℝ} {B : ℝ}
    (hθ : Integrable θ μ) (h0 : ∀ x, 0 < θ x) (h0' : ∀ x, 0 < θ' x) (hc : 0 < ∫ x, θ x ∂μ)
    (hc' : 0 < ∫ x, θ' x ∂μ) (hB0 : 0 ≤ B + (∫ x, θ' x ∂μ) - ∫ x, θ x ∂μ)
    (hB : ∀ x, θ x * (Real.log (θ x) - Real.log (θ' x)) ≤ B) :
    ∫ x, θ x / (∫ x, θ x ∂μ) *
        (Real.log (θ x / ∫ x, θ x ∂μ) - Real.log (θ' x / ∫ x, θ' x ∂μ)) ∂μ ≤
      (B + (∫ x, θ' x ∂μ) - ∫ x, θ x ∂μ) / ∫ x, θ x ∂μ := by
  set c := ∫ x, θ x ∂μ with hcdef
  set c' := ∫ x, θ' x ∂μ
  by_cases hint : Integrable (fun x ↦ θ x / c * (Real.log (θ x / c) - Real.log (θ' x / c'))) μ
  swap
  · rw [integral_undef hint]
    exact div_nonneg hB0 hc.le
  have h3 : Real.log c' - Real.log c ≤ (c' - c) / c := by
    rw [← Real.log_div hc'.ne' hc.ne', sub_div, div_self hc.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hc' hc)
  have h2 (x : α) : θ x / c * (Real.log (θ x / c) - Real.log (θ' x / c')) ≤
      B / c + θ x * ((c' - c) / c / c) := by
    rw [Real.log_div (h0 x).ne' hc.ne', Real.log_div (h0' x).ne' hc'.ne']
    calc _ = θ x * (Real.log (θ x) - Real.log (θ' x)) / c +
          θ x / c * (Real.log c' - Real.log c) := by ring
      _ ≤ B / c + θ x / c * ((c' - c) / c) :=
        add_le_add (div_le_div_of_nonneg_right (hB x) hc.le)
          (mul_le_mul_of_nonneg_left h3 (div_pos (h0 x) hc).le)
      _ = _ := by ring
  refine (integral_mono hint ((integrable_const _).add (hθ.mul_const _)) h2).trans_eq ?_
  rw [integral_add' (integrable_const _) (hθ.mul_const _), integral_mul_const, ← hcdef]
  rw [mul_div_cancel₀ _ hc.ne', integral_const, probReal_univ]
  rw [one_smul, ← add_div, add_sub_assoc]

/-- Lowering the lower cut-off level of `y` from `a ≤ r a'` to `a'`, and raising the upper one,
changes the logarithm by little on average: only the values below `a` count. -/
private theorem clamp_mul_log_sub_le {a a' b b' r y : ℝ} (ha' : 0 < a') (haa : a' ≤ a)
    (har : a ≤ r * a') (hab : a ≤ b) (hbb : b ≤ b') :
    max a (min y b) * (Real.log (max a (min y b)) - Real.log (max a' (min y b'))) ≤
      (r - 1) * a := by
  have ha : 0 < a := ha'.trans_le haa
  have hp : 0 < max a (min y b) := ha.trans_le (le_max_left _ _)
  have hp' : 0 < max a' (min y b') := ha'.trans_le (le_max_left _ _)
  have hr : 1 ≤ r := (one_le_div₀ ha').2 haa |>.trans ((div_le_iff₀ ha').2 har)
  rcases le_or_gt a y with h | h
  · have h2 : max a (min y b) ≤ max a' (min y b') := by
      rw [max_eq_right (le_min h hab)]
      exact (min_le_min_left _ hbb).trans (le_max_right _ _)
    exact (mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.2 (Real.log_le_log hp h2))).trans
      (mul_nonneg (sub_nonneg.2 hr) ha.le)
  · rw [max_eq_left ((min_le_left y b).trans h.le), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ ha.le
    rw [← Real.log_div ha.ne' hp'.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos ha hp')).trans (sub_le_sub_right ?_ 1)
    exact (div_le_iff₀ hp').2 (har.trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (zero_le_one.trans hr)))

/-- Cut-off levels which tend to `0` and `∞` do not change a positive number in the limit. -/
private theorem tendsto_clamp_div {a b c : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hb : Tendsto b atTop atTop) (hc : Tendsto c atTop (𝓝 1)) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun k ↦ max (a k) (min y (b k)) / c k) atTop (𝓝 y) := by
  have h : Tendsto (fun k ↦ max (a k) (min y (b k))) atTop (𝓝 y) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hb.eventually_ge_atTop y, ha.eventually_le_const hy] with k hk hk'
    rw [min_eq_left hk, max_eq_right hk']
  have h2 := h.div hc one_ne_zero
  rw [div_one] at h2
  exact h2

variable [IsProbabilityMeasure μ]

/-- Cutting a positive integrable function off at the levels `a k → 0` and `b k → ∞`. -/
private theorem exists_seq_clamp {η : α → ℝ} (hη : Integrable η μ) (h0 : ∀ᵐ x ∂μ, 0 < η x)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) :
    ∃ b : ℕ → ℝ, StrictMono b ∧ (∀ k, k + 1 ≤ b k) ∧
      ∀ k, ∫ x, |max (a k) (min (η x) (b k)) - η x| ∂μ ≤ 2 * a k := by
  have h (k : ℕ) : ∀ᶠ n : ℕ in atTop, ∫ x, |max (a k) (min (η x) (n + 1)) - η x| ∂μ ≤ 2 * a k := by
    have h1 : Tendsto (fun n : ℕ ↦ ∫ x, |max (a k) (min (η x) (n + 1)) - η x| ∂μ) atTop
        (𝓝 (∫ x, |max (a k) (η x) - η x| ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ a k + |η x|)
        (fun n ↦ (((aestronglyMeasurable_const.sup (hη.aestronglyMeasurable.inf
          aestronglyMeasurable_const)).sub hη.aestronglyMeasurable).norm))
        ((integrable_const _).add hη.abs) (fun n ↦ h0.mono fun x hx ↦ ?_) (.of_forall fun x ↦ ?_)
      · have hn : (0 : ℝ) ≤ n := n.cast_nonneg
        rw [Real.norm_of_nonneg (abs_nonneg _), abs_of_pos hx, abs_le]
        constructor
        · linarith only [le_max_left (a k) (min (η x) (n + 1)), ha k]
        · linarith only [max_le_add_of_nonneg (ha k).le
            (le_min hx.le (by linarith : (0 : ℝ) ≤ n + 1)), min_le_left (η x) (n + 1), hx.le]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ⌈η x⌉₊] with n hn
        rw [min_eq_left (by linarith only [(Nat.le_ceil _).trans (Nat.cast_le.2 hn)])]
    refine (h1.eventually_lt_const (u := 2 * a k) ?_).mono fun n hn ↦ hn.le
    refine lt_of_le_of_lt (integral_mono_of_nonneg (.of_forall fun x ↦ abs_nonneg _)
      (integrable_const (a k)) (h0.mono fun x hx ↦ ?_)) (by simpa using by linarith only [ha k])
    change |max (a k) (η x) - η x| ≤ a k
    rw [abs_of_nonneg (sub_nonneg.2 (le_max_right _ _))]
    linarith only [max_le_add_of_nonneg (ha k).le hx.le]
  obtain ⟨φ, hφ, hφ'⟩ := extraction_forall_of_eventually h
  exact ⟨fun k ↦ φ k + 1, fun i j hij ↦ by simpa using hφ hij,
    fun k ↦ by simpa using hφ.id_le k, hφ'⟩

/-- **Approximation of a density.** A positive density `η` is the limit of densities `φ k ∘ η`
between positive constants, where the total variation errors and the relative entropies of
consecutive densities decay geometrically. -/
theorem exists_seq_density {η : α → ℝ} (hη : Integrable η μ) (h0 : ∀ᵐ x ∂μ, 0 < η x)
    (h1 : ∫ x, η x ∂μ = 1) :
    ∃ φ : ℕ → ℝ → ℝ, (∀ k, Continuous (φ k)) ∧ (∀ k, ∃ a b, 0 < a ∧ ∀ y, φ k y ∈ Icc a b) ∧
      (∀ k, ∫ x, φ k (η x) ∂μ = 1) ∧ (∀ k, ∫ x, |φ k (η x) - η x| ∂μ ≤ (1 / 16) ^ k) ∧
      (∀ k, ∫ x, φ k (η x) * (Real.log (φ k (η x)) - Real.log (φ (k + 1) (η x))) ∂μ ≤
        2 * (1 / 16) ^ k) ∧ ∀ᵐ x ∂μ, Tendsto (fun k ↦ φ k (η x)) atTop (𝓝 (η x)) := by
  let a (k : ℕ) : ℝ := (1 / 16) ^ (k + 1)
  have ha (k : ℕ) : 0 < a k := by positivity
  have ha1 (k : ℕ) : a k ≤ 1 / 16 := pow_le_of_le_one (by norm_num) (by norm_num) k.succ_ne_zero
  have has (k : ℕ) : a k = 16 * a (k + 1) := by simp only [a, pow_succ]; ring
  have hak (k : ℕ) : 16 * a k = (1 / 16) ^ k := by simp only [a, pow_succ]; ring
  obtain ⟨b, hb, hbk, hab⟩ := exists_seq_clamp hη h0 ha
  let θ (k : ℕ) (y : ℝ) : ℝ := max (a k) (min y (b k))
  have hθc (k : ℕ) : Continuous (θ k) := by fun_prop
  have hθa (k : ℕ) (y : ℝ) : a k ≤ θ k y := le_max_left _ _
  have hθb (k : ℕ) (y : ℝ) : θ k y ≤ b k :=
    max_le (by linarith only [ha1 k, hbk k, (k.cast_nonneg : (0 : ℝ) ≤ k)]) (min_le_right _ _)
  have hθi (k : ℕ) : Integrable (fun x ↦ θ k (η x)) μ :=
    .of_bound ((hθc k).comp_aestronglyMeasurable hη.aestronglyMeasurable) (b k)
      (.of_forall fun x ↦ by rw [Real.norm_of_nonneg ((ha k).le.trans (hθa k _))]; exact hθb k _)
  let c (k : ℕ) : ℝ := ∫ x, θ k (η x) ∂μ
  have hc1 (k : ℕ) : |c k - 1| ≤ 2 * a k := by
    rw [← h1, ← integral_sub (hθi k) hη]
    exact (abs_integral_le_integral_abs).trans (hab k)
  have hc (k : ℕ) : 7 / 8 ≤ c k := by linarith only [(abs_le.1 (hc1 k)).1, ha1 k]
  have hc0 (k : ℕ) : 0 < c k := by linarith only [hc k]
  refine ⟨fun k y ↦ θ k y / c k, fun k ↦ (hθc k).div_const _,
    fun k ↦ ⟨a k / c k, b k / c k, div_pos (ha k) (hc0 k), fun y ↦
      ⟨div_le_div_of_nonneg_right (hθa k y) (hc0 k).le,
        div_le_div_of_nonneg_right (hθb k y) (hc0 k).le⟩⟩, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · rw [integral_div]
    exact div_self (hc0 k).ne'
  · refine (integral_abs_div_integral_sub_le (hθi k) hη (fun x ↦ (ha k).le.trans (hθa k _))
      (hc0 k)).trans ?_
    rw [← hak k]
    linarith only [hab k, hc1 k, ha k]
  · have h5 : 2 * (16 * a k) * (7 / 8) ≤ 2 * (16 * a k) * c k :=
      mul_le_mul_of_nonneg_left (hc k) (by linarith only [ha k])
    have h6 := abs_le.1 (hc1 k)
    have h7 := abs_le.1 (hc1 (k + 1))
    refine (integral_div_mul_log_sub_log_le (B := (16 - 1) * a k) (hθi k)
      (fun x ↦ (ha k).trans_le (hθa k _)) (fun x ↦ (ha _).trans_le (hθa _ _)) (hc0 k) (hc0 _) ?_
      fun x ↦ clamp_mul_log_sub_le (ha _) (by linarith only [has k, ha (k + 1)]) (has k).le
        (by linarith only [ha1 k, hbk k, (k.cast_nonneg : (0 : ℝ) ≤ k)])
        (hb k.lt_succ_self).le).trans ((div_le_iff₀ (hc0 k)).2 ?_)
    · linarith only [h6.2, h7.1, has k, ha k]
    · rw [← hak k]
      linarith only [h5, h6.1, h7.2, has k, ha k]
  · have ha0 : Tendsto a atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).2
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    have hc' : Tendsto c atTop (𝓝 1) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) hc1 ?_)
      simpa using ha0.const_mul 2
    filter_upwards [h0] with x hx
    exact tendsto_clamp_div ha0 (tendsto_atTop_mono hbk (tendsto_atTop_add_const_right _ 1
      tendsto_natCast_atTop_atTop)) hc' hx

end MeasureTheory

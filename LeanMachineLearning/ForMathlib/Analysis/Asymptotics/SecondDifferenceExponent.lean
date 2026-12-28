/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Recovering a power-law exponent from second differences

If `x^α g''(x) → A` as `x → 0⁺`, then the forward second difference
`g d - 2 g (2 d) + g (3 d)` is asymptotic to `A c d^{2-α}` for a constant `c > 0` depending only
on `α`. Hence, when `A ≠ 0`, the exponent is the limit of `log₂ (H d / H (2 d))` with
`H d = (g d - 2 g (2 d) + g (3 d)) / d²`. Only values of `g` are used, not of its derivatives.

The proof compares `g` with a function `φ` with `φ'' x = x^{-α}`, by the mean value theorem for
second differences.

## Main results

* `Real.tendsto_rpow_mul_secondDifference`: the asymptotics of the second difference.
* `Real.tendsto_logb_secondDifference_ratio`: recovery of the exponent.
* `Real.tendsto_threeTerm_secondDifference`: the three-term formula for the exponent.
* `Real.exists_tendsto_threeTerm_secondDifference_of_tendsto`: the same from approximations.
* `Real.lt_one_of_tendsto_rpow_mul_deriv`: `x^α f' x → A ≠ 0` with `f` bounded forces `α < 1`.
* `Real.exists_tendsto_logb_secondDifference_ratio_of_tendsto`: recovery of the exponent from
  pointwise approximations of `g`, as an iterated limit.

## References

* J. Li, Y. Li, Y. Qi, H.-Y. Sun, *An exact solution to the three-dimensional Ising model: the
  arithmetic construction*, arXiv:2612.31314 (2026), §8.2: the recovery formulas are its equations
  (8.12) and (8.13), where `g` is the zero-field pressure of the three-dimensional Ising model and
  the power law is assumed. The proofs here use L'Hôpital's rule and apply to any such `g`.
-/

public section

open Filter Set
open scoped Topology Interval

namespace Real

/-- A function on `(0, ∞)` whose second derivative is `x^{-α}`. -/
private lemma exists_hasDerivAt_hasDerivAt_rpow_neg (α : ℝ) :
    ∃ φ φ' : ℝ → ℝ, (∀ x, 0 < x → HasDerivAt φ (φ' x) x) ∧
      ∀ x, 0 < x → HasDerivAt φ' (x ^ (-α)) x := by
  have key : ∀ f : ℝ → ℝ, ContinuousOn f (Ioi 0) → ∀ x, 0 < x →
      HasDerivAt (fun y ↦ ∫ t in (1 : ℝ)..y, f t) (f x) x := fun f hf x hx ↦ by
    refine intervalIntegral.integral_hasDerivAt_right
      (hf.mono fun t ht ↦ ?_).intervalIntegrable
      (hf.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hf.continuousAt (Ioi_mem_nhds hx))
    exact lt_of_lt_of_le (lt_min one_pos hx) ht.1
  have h1 : ContinuousOn (fun t : ℝ ↦ t ^ (-α)) (Ioi 0) := fun t ht ↦
    (continuousAt_rpow_const t (-α) (.inl (ne_of_gt ht))).continuousWithinAt
  have h2 := key _ h1
  exact ⟨_, _, key _ fun x hx ↦ (h2 x hx).continuousAt.continuousWithinAt, h2⟩

/-- The forward second difference of a twice differentiable function on `[d, 3 d]` is `d²` times
a value of the second derivative. -/
private lemma exists_secondDifference_eq {f f' f'' : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (hf : ∀ x ∈ Icc d (3 * d), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc d (3 * d), HasDerivAt f' (f'' x) x) :
    ∃ ξ ∈ Ioo d (3 * d), f d - 2 * f (2 * d) + f (3 * d) = d ^ 2 * f'' ξ := by
  have h1 : 2 * d - d = d := by ring
  have h3 : 2 * d + d = 3 * d := by ring
  obtain ⟨ξ, hξ, h⟩ := TauCeti.exists_hasDerivAt_add_sub_two_mul_eq (f := f) (f' := f')
    (f'' := f'') (x := 2 * d) hd (by
      rw [h1, h3]; exact fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (by rw [h1, h3]; exact fun x hx ↦ hf x (Ioo_subset_Icc_self hx))
    (by rw [h1, h3]; exact fun x hx ↦ hf' x (Ioo_subset_Icc_self hx))
  rw [h1, h3] at h hξ
  exact ⟨ξ, hξ, by linear_combination h⟩

/-- The second difference of a function with second derivative `x^{-α}` is homogeneous of degree
`2 - α` and positive. -/
private lemma exists_secondDifference_rpow_neg (α : ℝ) :
    ∃ (φ φ' : ℝ → ℝ) (c : ℝ), 0 < c ∧ (∀ x, 0 < x → HasDerivAt φ (φ' x) x) ∧
      (∀ x, 0 < x → HasDerivAt φ' (x ^ (-α)) x) ∧
      ∀ d, 0 < d → φ d - 2 * φ (2 * d) + φ (3 * d) = d ^ (2 - α) * c := by
  obtain ⟨φ, φ', hφ, hφ'⟩ := exists_hasDerivAt_hasDerivAt_rpow_neg α
  obtain ⟨ξ, hξ, hc⟩ := exists_secondDifference_eq one_pos
    (fun x hx ↦ hφ x (one_pos.trans_le hx.1)) fun x hx ↦ hφ' x (one_pos.trans_le hx.1)
  rw [one_pow, one_mul] at hc
  refine ⟨φ, φ', _, rpow_pos_of_pos (one_pos.trans hξ.1) (-α), hφ, hφ', fun d hd ↦ ?_⟩
  have hpos (x : ℝ) (hx : x ∈ Icc (1 : ℝ) (3 * 1)) : 0 < x := one_pos.trans_le hx.1
  have hmul (x : ℝ) : HasDerivAt (fun y ↦ d * y) d x := by
    simpa using (hasDerivAt_id x).const_mul d
  obtain ⟨η, hη, h⟩ := exists_secondDifference_eq (d := 1)
    (f := fun x ↦ φ (d * x) - d ^ (2 - α) * φ x)
    (f' := fun x ↦ φ' (d * x) * d - d ^ (2 - α) * φ' x)
    (f'' := fun x ↦ (d * x) ^ (-α) * d * d - d ^ (2 - α) * x ^ (-α)) one_pos
    (fun x hx ↦ ((hφ _ (mul_pos hd (hpos x hx))).comp x (hmul x)).sub
      ((hφ x (hpos x hx)).const_mul _))
    (fun x hx ↦ (((hφ' _ (mul_pos hd (hpos x hx))).comp x (hmul x)).mul_const d).sub
      ((hφ' x (hpos x hx)).const_mul _))
  have hzero : ∀ x : ℝ, 0 ≤ x → (d * x) ^ (-α) * d * d - d ^ (2 - α) * x ^ (-α) = 0 := by
    intro x hx
    rw [mul_rpow hd.le hx, show 2 - α = -α + 1 + 1 by ring, rpow_add_one hd.ne',
      rpow_add_one hd.ne']
    ring
  rw [hzero η (zero_le_one.trans hη.1.le), mul_zero] at h
  simp only [mul_one] at h hc
  rw [mul_comm d 2, mul_comm d 3] at h
  linear_combination h + d ^ (2 - α) * hc

/-- **Asymptotics of the second difference.** If `x^α g'' x → A` as `x → 0⁺`, then
`d^{α-2} (g d - 2 g (2 d) + g (3 d)) → A c` for some `c > 0`. -/
theorem tendsto_rpow_mul_secondDifference {g g' g'' : ℝ → ℝ} {α A : ℝ}
    (hg : ∀ᶠ x in 𝓝[>] 0, HasDerivAt g (g' x) x)
    (hg' : ∀ᶠ x in 𝓝[>] 0, HasDerivAt g' (g'' x) x)
    (hA : Tendsto (fun x ↦ x ^ α * g'' x) (𝓝[>] 0) (𝓝 A)) :
    ∃ c > 0, Tendsto (fun d ↦ d ^ (α - 2) * (g d - 2 * g (2 * d) + g (3 * d)))
      (𝓝[>] 0) (𝓝 (A * c)) := by
  obtain ⟨φ, φ', c, hc, hφ, hφ', hΔ⟩ := exists_secondDifference_rpow_neg α
  refine ⟨c, hc, Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
  have hsmall := Metric.tendsto_nhds.1 hA (ε / c / 2) (half_pos (div_pos hε hc))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((hg.and hg').and hsmall)
  filter_upwards [Ioo_mem_nhdsGT (div_pos (show (0 : ℝ) < u from hu) three_pos)] with d hd
  have hd0 : 0 < d := hd.1
  have hmem (x : ℝ) (hx : x ∈ Icc d (3 * d)) : x ∈ Ioo 0 u :=
    ⟨hd0.trans_le hx.1, hx.2.trans_lt (by linarith [hd.2])⟩
  set Δ : (ℝ → ℝ) → ℝ := fun f ↦ f d - 2 * f (2 * d) + f (3 * d) with hΔdef
  set L : ℝ := Δ g / Δ φ with hL
  have hΔφ : Δ φ = d ^ (2 - α) * c := hΔ d hd0
  have hpos : 0 < Δ φ := hΔφ ▸ mul_pos (rpow_pos_of_pos hd0 _) hc
  obtain ⟨ξ, hξ, h⟩ := exists_secondDifference_eq (f := fun x ↦ g x - L * φ x)
    (f' := fun x ↦ g' x - L * φ' x) (f'' := fun x ↦ g'' x - L * x ^ (-α)) hd0
    (fun x hx ↦ (hsub (hmem x hx)).1.1.sub ((hφ x (hmem x hx).1).const_mul L))
    fun x hx ↦ (hsub (hmem x hx)).1.2.sub ((hφ' x (hmem x hx).1).const_mul L)
  have hξ' := hmem ξ (Ioo_subset_Icc_self hξ)
  have hzero : (g d - L * φ d) - 2 * (g (2 * d) - L * φ (2 * d)) +
      (g (3 * d) - L * φ (3 * d)) = 0 := by
    have : L * Δ φ = Δ g := div_mul_cancel₀ _ hpos.ne'
    simp only [hΔdef] at this
    linear_combination -this
  rw [hzero, eq_comm, mul_eq_zero, or_iff_right (pow_ne_zero 2 hd0.ne'), sub_eq_zero] at h
  have hLξ : ξ ^ α * g'' ξ = L := by
    rw [h, mul_left_comm, ← rpow_add hξ'.1, add_neg_cancel, rpow_zero, mul_one]
  have hval : d ^ (α - 2) * Δ g = L * c := by
    have h1 : d ^ (α - 2) * d ^ (2 - α) = 1 := by
      rw [← rpow_add hd0, show α - 2 + (2 - α) = 0 by ring, rpow_zero]
    rw [show Δ g = L * Δ φ from (div_mul_cancel₀ _ hpos.ne').symm, hΔφ]
    linear_combination L * c * h1
  have hdist : dist L A < ε / c / 2 := hLξ ▸ (hsub hξ').2
  change dist (d ^ (α - 2) * Δ g) (A * c) < ε
  rw [hval, dist_eq, ← sub_mul, abs_mul, abs_of_pos hc, ← dist_eq]
  calc dist L A * c ≤ ε / c / 2 * c := mul_le_mul_of_nonneg_right hdist.le hc.le
    _ < ε := by rw [div_right_comm, div_mul_cancel₀ _ hc.ne']; exact half_lt_self hε

private lemma tendsto_const_mul_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun d : ℝ ↦ c * d) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun d hd ↦
    mul_pos hc (show (0 : ℝ) < d from hd)⟩
  exact ((continuous_const_mul c).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds

/-- `b x = x D x⁻¹`, the second difference of `g` with step `x⁻¹`, scaled. -/
local notation "𝔟[" g "]" =>
  fun x : ℝ ↦ x * (g x⁻¹ - 2 * g (2 * x⁻¹) + g (3 * x⁻¹))

/-- The three-term quotient of the values of `b` at `x - 1`, `x` and `x + 1`. -/
local notation "ℜ[" b ", " x "]" =>
  (x ^ 2 * b x ^ 2 - (x ^ 2 - 1) * b (x - 1) * b (x + 1)) /
    ((x + 1) * b (x - 1) * b (x + 1) - x * b x ^ 2)

/-- **Recovery of the exponent.** If `x^α g'' x → A ≠ 0` as `x → 0⁺`, then
`log₂ (H d / H (2 d)) → α`, where `H d = (g d - 2 g (2 d) + g (3 d)) / d²`. -/
theorem tendsto_logb_secondDifference_ratio {g g' g'' : ℝ → ℝ} {α A : ℝ} (hA0 : A ≠ 0)
    (hg : ∀ᶠ x in 𝓝[>] 0, HasDerivAt g (g' x) x)
    (hg' : ∀ᶠ x in 𝓝[>] 0, HasDerivAt g' (g'' x) x)
    (hA : Tendsto (fun x ↦ x ^ α * g'' x) (𝓝[>] 0) (𝓝 A)) :
    Tendsto (fun d ↦ logb 2 (((g d - 2 * g (2 * d) + g (3 * d)) / d ^ 2) /
      ((g (2 * d) - 2 * g (2 * (2 * d)) + g (3 * (2 * d))) / (2 * d) ^ 2))) (𝓝[>] 0) (𝓝 α) := by
  obtain ⟨c, hc, h⟩ := tendsto_rpow_mul_secondDifference hg hg' hA
  set F : ℝ → ℝ := fun d ↦ d ^ (α - 2) * (g d - 2 * g (2 * d) + g (3 * d)) with hF
  have h2 := tendsto_const_mul_nhdsGT_zero two_pos
  have hratio : Tendsto (fun d ↦ F d / F (2 * d) * 2 ^ α) (𝓝[>] 0) (𝓝 (2 ^ α)) := by
    simpa [div_self (mul_ne_zero hA0 hc.ne')] using
      (h.div (h.comp h2) (mul_ne_zero hA0 hc.ne')).mul_const (2 ^ α)
  have hlog := ((continuousAt_logb (b := 2) (rpow_pos_of_pos two_pos α).ne').tendsto).comp hratio
  rw [logb_rpow two_pos (by norm_num)] at hlog
  refine hlog.congr' (eventually_nhdsWithin_of_forall fun d (hd : 0 < d) ↦ ?_)
  have h2a : (2 : ℝ) ^ (α - 2) * 2 ^ 2 = 2 ^ α := by
    rw [show (2 : ℝ) ^ 2 = 2 ^ (2 : ℝ) by norm_num, ← rpow_add two_pos, sub_add_cancel]
  have hd2 : d ^ (α - 2) ≠ 0 := (rpow_pos_of_pos hd _).ne'
  refine congrArg (logb 2) ?_
  simp only [hF, mul_rpow two_pos.le hd.le, ← h2a]
  have h22 : (2 : ℝ) ^ (α - 2) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
  rcases eq_or_ne (g (2 * d) - 2 * g (2 * (2 * d)) + g (3 * (2 * d))) 0 with h0 | h0
  · simp [h0]
  field_simp

/-- **Recovery of the exponent from approximations.** Let `G i` converge to `g` pointwise on a right
neighbourhood of `0`, where `x^α g'' x → A ≠ 0`. Then for small `d` the ratios
`log₂ (H i d / H i (2 d))` of the approximations converge along `l`, and the limits tend to `α` as
`d → 0⁺`. No rate of convergence in `d` is needed. -/
theorem exists_tendsto_logb_secondDifference_ratio_of_tendsto {ι : Type*} {l : Filter ι}
    {G : ι → ℝ → ℝ} {g g' g'' : ℝ → ℝ} {α A : ℝ} (hA0 : A ≠ 0)
    (hG : ∀ᶠ x in 𝓝[>] 0, Tendsto (fun i ↦ G i x) l (𝓝 (g x)))
    (hg : ∀ᶠ x in 𝓝[>] 0, HasDerivAt g (g' x) x)
    (hg' : ∀ᶠ x in 𝓝[>] 0, HasDerivAt g' (g'' x) x)
    (hA : Tendsto (fun x ↦ x ^ α * g'' x) (𝓝[>] 0) (𝓝 A)) :
    ∃ L : ℝ → ℝ, (∀ᶠ d in 𝓝[>] 0, Tendsto (fun i ↦ logb 2
        (((G i d - 2 * G i (2 * d) + G i (3 * d)) / d ^ 2) /
          ((G i (2 * d) - 2 * G i (2 * (2 * d)) + G i (3 * (2 * d))) / (2 * d) ^ 2)))
        l (𝓝 (L d))) ∧ Tendsto L (𝓝[>] 0) (𝓝 α) := by
  refine ⟨_, ?_, tendsto_logb_secondDifference_ratio hA0 hg hg' hA⟩
  have hscale (c : ℝ) (hc : 0 < c) := tendsto_const_mul_nhdsGT_zero hc
  obtain ⟨c, hc, h⟩ := tendsto_rpow_mul_secondDifference hg hg' hA
  have hne : ∀ᶠ d in 𝓝[>] (0 : ℝ), g d - 2 * g (2 * d) + g (3 * d) ≠ 0 :=
    (h.eventually_ne (mul_ne_zero hA0 hc.ne')).mono fun d hd h0 ↦ hd (by rw [h0, mul_zero])
  have h2 := hscale 2 two_pos
  filter_upwards [hG, h2.eventually hG, (hscale 3 three_pos).eventually hG,
    h2.eventually (h2.eventually hG), h2.eventually ((hscale 3 three_pos).eventually hG), hne,
    h2.eventually hne, self_mem_nhdsWithin] with d h1d h2d h3d h4d h6d hn1 hn2 (hd : 0 < d)
  have hq1 : (g d - 2 * g (2 * d) + g (3 * d)) / d ^ 2 ≠ 0 :=
    div_ne_zero hn1 (pow_ne_zero 2 hd.ne')
  have hq2 : (g (2 * d) - 2 * g (2 * (2 * d)) + g (3 * (2 * d))) / (2 * d) ^ 2 ≠ 0 :=
    div_ne_zero hn2 (pow_ne_zero 2 (mul_ne_zero two_ne_zero hd.ne'))
  refine ((continuousAt_logb (div_ne_zero hq1 hq2)).tendsto).comp (Tendsto.div ?_ ?_ hq2)
  · exact ((h1d.sub (h2d.const_mul 2)).add h3d).div_const _
  · exact ((h2d.sub (h4d.const_mul 2)).add h6d).div_const _

/-- If `x^α f' x → A ≠ 0` as `x → 0⁺` and `f` is bounded near `0`, then `α < 1`. -/
theorem lt_one_of_tendsto_rpow_mul_deriv {f f' : ℝ → ℝ} {α A M : ℝ} (hA0 : A ≠ 0)
    (hf : ∀ᶠ x in 𝓝[>] 0, HasDerivAt f (f' x) x) (hM : ∀ᶠ x in 𝓝[>] 0, |f x| ≤ M)
    (hA : Tendsto (fun x ↦ x ^ α * f' x) (𝓝[>] 0) (𝓝 A)) : α < 1 := by
  by_contra hα
  have hA2 : A ^ 2 / 2 < A * A := by have := mul_self_pos.2 hA0; nlinarith
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (hf.and ((hA.const_mul A).eventually_const_lt hA2))
  have hu0 : (0 : ℝ) < min u 1 := lt_min hu one_pos
  have hmem {x : ℝ} (hx : x ∈ Ioo 0 (min u 1)) := hsub ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
  have hder (x : ℝ) (hx : x ∈ Ioo 0 (min u 1)) :
      HasDerivAt (fun y ↦ A * f y - A ^ 2 / 2 * log y) (A * f' x - A ^ 2 / 2 * x⁻¹) x :=
    ((hmem hx).1.const_mul A).sub ((hasDerivAt_log hx.1.ne').const_mul _)
  have hmono : MonotoneOn (fun y ↦ A * f y - A ^ 2 / 2 * log y) (Ioo 0 (min u 1)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo _ _)
      (fun x hx ↦ (hder x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hder x (interior_subset hx)).hasDerivWithinAt) fun x hx ↦ ?_
    have hx' := interior_subset hx
    have hx1 : x ≤ 1 := hx'.2.le.trans (min_le_right _ _)
    have hpow : x ^ α ≤ x := by
      simpa using rpow_le_rpow_of_exponent_ge hx'.1 hx1 (not_lt.1 hα)
    have h2 : A ^ 2 / 2 < x ^ α * (A * f' x) := by linear_combination (hmem hx').2
    have hpos : 0 < A * f' x :=
      pos_of_mul_pos_right ((div_pos (pow_two_pos_of_ne_zero hA0) two_pos).trans h2)
        (rpow_nonneg hx'.1.le _)
    rw [sub_nonneg, ← div_eq_mul_inv, div_le_iff₀ hx'.1]
    exact h2.le.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hpow hpos.le)
  set x0 := min u 1 / 2 with hx0
  have hx0m : x0 ∈ Ioo 0 (min u 1) := ⟨half_pos hu0, half_lt_self hu0⟩
  have hbot : Tendsto (fun x ↦ A ^ 2 / 2 * log x + (A * f x0 - A ^ 2 / 2 * log x0))
      (𝓝[>] 0) atBot :=
    tendsto_atBot_add_const_right _ _ (tendsto_log_nhdsGT_zero.const_mul_atBot
      (div_pos (pow_two_pos_of_ne_zero hA0) two_pos))
  obtain ⟨x, hx1, hxM, hx2⟩ := ((hbot.eventually_lt_atBot (-(|A| * M))).and
    (hM.and (Ioo_mem_nhdsGT hx0m.1))).exists
  have h := hmono ⟨hx2.1, hx2.2.trans hx0m.2⟩ hx0m hx2.2.le
  have hlow : -(|A| * M) ≤ A * f x :=
    (abs_le.1 (show |A * f x| ≤ |A| * M by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hxM (abs_nonneg _))).1
  simp only at h
  linarith

/-- A function whose derivative is at most `M x^{-α}` with `α < 1` has a limit at `0⁺`. -/
private lemma exists_tendsto_of_abs_deriv_le_rpow {f f' : ℝ → ℝ} {α M : ℝ} (hα : α < 1)
    (hf : ∀ᶠ x in 𝓝[>] 0, HasDerivAt f (f' x) x)
    (hf' : ∀ᶠ x in 𝓝[>] 0, |f' x| ≤ M * x ^ (-α)) :
    ∃ ℓ, Tendsto f (𝓝[>] 0) (𝓝 ℓ) := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hf.and hf')
  have hα' : 0 < 1 - α := sub_pos.2 hα
  set φ : ℝ → ℝ := fun x ↦ M / (1 - α) * x ^ (1 - α) with hφ
  have hφ' (x : ℝ) (hx : 0 < x) : HasDerivAt φ (M * x ^ (-α)) x := by
    have h := (hasDerivAt_rpow_const (p := 1 - α) (.inl hx.ne')).const_mul (M / (1 - α))
    rwa [← mul_assoc, div_mul_cancel₀ _ hα'.ne', show 1 - α - 1 = -α by ring] at h
  have hmono : MonotoneOn (fun x ↦ f x + φ x) (Ioo 0 u) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo _ _)
      (fun x hx ↦ ((hsub hx).1.add (hφ' x hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ ((hsub (interior_subset hx)).1.add
        (hφ' x (interior_subset hx).1)).hasDerivWithinAt) fun x hx ↦ ?_
    linarith [(abs_le.1 (hsub (interior_subset hx)).2).1]
  have hanti : AntitoneOn (fun x ↦ f x - φ x) (Ioo 0 u) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo _ _)
      (fun x hx ↦ ((hsub hx).1.sub (hφ' x hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ ((hsub (interior_subset hx)).1.sub
        (hφ' x (interior_subset hx).1)).hasDerivWithinAt) fun x hx ↦ ?_
    linarith [(abs_le.1 (hsub (interior_subset hx)).2).2]
  have hu0 : (0 : ℝ) < u := hu
  have hx0 : u / 2 ∈ Ioo 0 u := ⟨half_pos hu0, half_lt_self hu0⟩
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hsub hx0).2)
    (rpow_pos_of_pos hx0.1 _)
  have hφ0 (x : ℝ) (hx : 0 < x) : 0 ≤ φ x :=
    mul_nonneg (div_nonneg hM hα'.le) (rpow_nonneg hx.le _)
  have hbdd : BddBelow ((fun x ↦ f x + φ x) '' Ioo 0 (u / 2)) := by
    refine ⟨f (u / 2) - φ (u / 2), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h := hanti ⟨hx.1, hx.2.trans hx0.2⟩ hx0 hx.2.le
    simp only at h ⊢
    linarith [hφ0 x hx.1]
  have hlim := (hmono.mono (Ioo_subset_Ioo_right hx0.2.le)).tendsto_nhdsWithin_Ioo_right
    (nonempty_Ioo.2 hx0.1) hbdd
  have hφlim : Tendsto φ (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun x : ℝ ↦ x ^ (1 - α)) (𝓝 0) (𝓝 0) := by
      simpa [zero_rpow hα'.ne'] using (continuousAt_rpow_const 0 (1 - α) (.inr hα'.le)).tendsto
    simpa only [hφ, mul_zero] using (h.mono_left nhdsWithin_le_nhds).const_mul (M / (1 - α))
  have := hlim.sub hφlim
  simp only [add_sub_cancel_right] at this
  exact ⟨_, this⟩

/-- L'Hôpital's rule twice: if `D` and `D'` tend to `0` at `0⁺` and `x^α D'' x → C` with `α < 1`,
then `D' x / x^{1-α} → C / (1 - α)` and `D x / x^{2-α} → C / (1 - α) / (2 - α)`. -/
private lemma tendsto_div_rpow_of_tendsto_rpow_mul_deriv₂ {D D' D'' : ℝ → ℝ} {α C : ℝ}
    (hα : α < 1) (hD : ∀ᶠ x in 𝓝[>] 0, HasDerivAt D (D' x) x)
    (hD' : ∀ᶠ x in 𝓝[>] 0, HasDerivAt D' (D'' x) x) (hD0 : Tendsto D (𝓝[>] 0) (𝓝 0))
    (hD'0 : Tendsto D' (𝓝[>] 0) (𝓝 0))
    (hC : Tendsto (fun x ↦ x ^ α * D'' x) (𝓝[>] 0) (𝓝 C)) :
    Tendsto (fun x ↦ D' x / x ^ (1 - α)) (𝓝[>] 0) (𝓝 (C / (1 - α))) ∧
      Tendsto (fun x ↦ D x / x ^ (2 - α)) (𝓝[>] 0) (𝓝 (C / (1 - α) / (2 - α))) := by
  have key {f f' : ℝ → ℝ} {β L : ℝ} (hβ : 0 < β) (hf : ∀ᶠ x in 𝓝[>] 0, HasDerivAt f (f' x) x)
      (hf0 : Tendsto f (𝓝[>] 0) (𝓝 0))
      (hL : Tendsto (fun x ↦ f' x / x ^ (β - 1)) (𝓝[>] 0) (𝓝 L)) :
      Tendsto (fun x ↦ f x / x ^ β) (𝓝[>] 0) (𝓝 (L / β)) := by
    have hpow : Tendsto (fun x : ℝ ↦ x ^ β) (𝓝[>] 0) (𝓝 0) := by
      have h := (continuousAt_rpow_const 0 β (.inr hβ.le)).tendsto
      rw [zero_rpow hβ.ne'] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine HasDerivAt.lhopital_zero_nhdsGT (f' := f') (g' := fun x ↦ β * x ^ (β - 1)) hf
      (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ hasDerivAt_rpow_const (.inl hx.ne'))
      (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦
        mul_ne_zero hβ.ne' (rpow_pos_of_pos hx _).ne') hf0 hpow ?_
    exact (hL.div_const β).congr fun x ↦ by rw [div_div, mul_comm]
  have h1 : Tendsto (fun x ↦ D' x / x ^ (1 - α)) (𝓝[>] 0) (𝓝 (C / (1 - α))) := by
    refine key (sub_pos.2 hα) hD' hD'0 (hC.congr' ?_)
    refine eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_
    simp only [show 1 - α - 1 = -α by ring, rpow_neg hx.le, div_inv_eq_mul, mul_comm]
  refine ⟨h1, key (by linarith) hD hD0 (h1.congr fun x ↦ ?_)⟩
  rw [show 2 - α - 1 = 1 - α by ring]

/-- `D d = g d - 2 g (2 d) + g (3 d)` and its derivative tend to `0` at `0⁺` if `x^α g'' x` has a
limit with `α < 1`. -/
private lemma tendsto_secondDifference_nhds_zero {g g' g'' : ℝ → ℝ} {α A : ℝ} (hα : α < 1)
    (hg : ∀ᶠ x in 𝓝[>] 0, HasDerivAt g (g' x) x)
    (hg' : ∀ᶠ x in 𝓝[>] 0, HasDerivAt g' (g'' x) x)
    (hA : Tendsto (fun x ↦ x ^ α * g'' x) (𝓝[>] 0) (𝓝 A)) :
    Tendsto (fun d ↦ g d - 2 * g (2 * d) + g (3 * d)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun d ↦ g' d - 4 * g' (2 * d) + 3 * g' (3 * d)) (𝓝[>] 0) (𝓝 0) := by
  have h2 := tendsto_const_mul_nhdsGT_zero two_pos
  have h3 := tendsto_const_mul_nhdsGT_zero three_pos
  have hbound : ∀ᶠ x in 𝓝[>] (0 : ℝ), |g'' x| ≤ (|A| + 1) * x ^ (-α) := by
    filter_upwards [hA.abs.eventually_lt_const (lt_add_one _), self_mem_nhdsWithin]
      with x hx (hx0 : 0 < x)
    have hp := rpow_pos_of_pos hx0 α
    rw [abs_mul, abs_of_pos hp] at hx
    rw [rpow_neg hx0.le, ← div_eq_mul_inv, le_div_iff₀ hp, mul_comm]
    exact hx.le
  obtain ⟨ℓ', hℓ'⟩ := exists_tendsto_of_abs_deriv_le_rpow hα hg' hbound
  obtain ⟨ℓ, hℓ⟩ := exists_tendsto_of_abs_deriv_le_rpow (α := 0) (M := |ℓ'| + 1) one_pos hg
    ((hℓ'.abs.eventually_lt_const (lt_add_one _)).mono fun x hx ↦ by
      rw [neg_zero, rpow_zero, mul_one]; exact hx.le)
  refine ⟨?_, ?_⟩
  · have := (hℓ.sub ((hℓ.comp h2).const_mul 2)).add (hℓ.comp h3)
    rwa [show ℓ - 2 * ℓ + ℓ = 0 by ring] at this
  · have := (hℓ'.sub ((hℓ'.comp h2).const_mul 4)).add ((hℓ'.comp h3).const_mul 3)
    rwa [show ℓ' - 4 * ℓ' + 3 * ℓ' = 0 by ring] at this

/-- The limit of `x^α D'' x` for `D x = g x - 2 g (2 x) + g (3 x)`. -/
private lemma tendsto_rpow_mul_secondDifference_deriv {g'' : ℝ → ℝ} {α A : ℝ}
    (hA : Tendsto (fun x ↦ x ^ α * g'' x) (𝓝[>] 0) (𝓝 A)) :
    Tendsto (fun d ↦ d ^ α * (g'' d - 8 * g'' (2 * d) + 9 * g'' (3 * d))) (𝓝[>] 0)
      (𝓝 (A * (1 - 2 * 2 ^ (2 - α) + 3 ^ (2 - α)))) := by
  have hk (k : ℝ) (hk : 0 < k) : Tendsto (fun d ↦ d ^ α * g'' (k * d)) (𝓝[>] 0)
      (𝓝 (k ^ (-α) * A)) := by
    refine ((hA.comp (tendsto_const_mul_nhdsGT_zero hk)).const_mul (k ^ (-α))).congr'
      (eventually_nhdsWithin_of_forall fun d (hd : 0 < d) ↦ ?_)
    simp only [Function.comp_apply, mul_rpow hk.le hd.le]
    rw [← mul_assoc, ← mul_assoc, ← rpow_add hk, neg_add_cancel, rpow_zero, one_mul]
  have e (k : ℝ) (hk : 0 < k) : k ^ (2 - α) = k ^ 2 * k ^ (-α) := by
    rw [sub_eq_add_neg, rpow_add hk, rpow_two]
  have h := (hA.sub ((hk 2 two_pos).const_mul 8)).add ((hk 3 three_pos).const_mul 9)
  rw [show A - 8 * (2 ^ (-α) * A) + 9 * (3 ^ (-α) * A) = A * (1 - 2 * 2 ^ (2 - α) + 3 ^ (2 - α)) by
    rw [e 2 two_pos, e 3 three_pos]; ring] at h
  exact h.congr fun d ↦ by ring

/-- Strict convexity of `x^{2-α}` for `α < 1`, at the points `1`, `2`, `3`. -/
private lemma one_sub_two_mul_rpow_add_rpow_pos {α : ℝ} (hα : α < 1) :
    (0 : ℝ) < 1 - 2 * 2 ^ (2 - α) + 3 ^ (2 - α) := by
  have h := (strictConvexOn_rpow (p := 2 - α) (by linarith)).2
    (show (1 : ℝ) ∈ Ici 0 from zero_le_one) (show (3 : ℝ) ∈ Ici 0 from zero_le_three)
    (by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul, one_rpow] at h
  rw [show (1 / 2 : ℝ) * 1 + 1 / 2 * 3 = 2 by norm_num] at h
  linarith

/-- The asymptotics of `D d = g d - 2 g (2 d) + g (3 d)` and of its first two derivatives, when
`x^α g'' x → A ≠ 0` with `α < 1`, in the form of the second logarithmic derivative of
`x ↦ x D x⁻¹`. -/
private lemma tendsto_secondDifference_logDeriv {g g' g'' : ℝ → ℝ} {α A : ℝ} (hα : α < 1)
    (hA0 : A ≠ 0) (hg : ∀ᶠ x in 𝓝[>] 0, HasDerivAt g (g' x) x)
    (hg' : ∀ᶠ x in 𝓝[>] 0, HasDerivAt g' (g'' x) x)
    (hA : Tendsto (fun x ↦ x ^ α * g'' x) (𝓝[>] 0) (𝓝 A)) :
    ∃ (D D' D'' : ℝ → ℝ) (C : ℝ), C ≠ 0 ∧ (∀ d, D d = g d - 2 * g (2 * d) + g (3 * d)) ∧
      (∀ᶠ d in 𝓝[>] 0, HasDerivAt D (D' d) d ∧ HasDerivAt D' (D'' d) d) ∧
      Tendsto (fun d ↦ D d / d ^ (2 - α)) (𝓝[>] 0) (𝓝 C) ∧
      Tendsto (fun d ↦ d ^ 2 * D'' d / D d - (1 - d * D' d / D d) ^ 2) (𝓝[>] 0)
        (𝓝 (1 - α)) := by
  have h2 := tendsto_const_mul_nhdsGT_zero two_pos
  have h3 := tendsto_const_mul_nhdsGT_zero three_pos
  set D : ℝ → ℝ := fun d ↦ g d - 2 * g (2 * d) + g (3 * d) with hD
  set D' : ℝ → ℝ := fun d ↦ g' d - 4 * g' (2 * d) + 3 * g' (3 * d) with hD'
  set D'' : ℝ → ℝ := fun d ↦ g'' d - 8 * g'' (2 * d) + 9 * g'' (3 * d) with hD''
  set C : ℝ := A * (1 - 2 * 2 ^ (2 - α) + 3 ^ (2 - α)) with hC
  have hder : ∀ᶠ d in 𝓝[>] 0, HasDerivAt D (D' d) d ∧ HasDerivAt D' (D'' d) d := by
    filter_upwards [hg, h2.eventually hg, h3.eventually hg, hg', h2.eventually hg',
      h3.eventually hg'] with d a1 a2 a3 b1 b2 b3
    have m (c : ℝ) : HasDerivAt (fun y ↦ c * y) c d := by
      simpa using (hasDerivAt_id d).const_mul c
    refine ⟨?_, ?_⟩
    · refine (((a1.sub ((a2.comp d (m 2)).const_mul 2)).add (a3.comp d (m 3)))).congr_deriv ?_
      simp only [hD']; ring
    · refine (((b1.sub ((b2.comp d (m 2)).const_mul 4)).add
        ((b3.comp d (m 3)).const_mul 3))).congr_deriv ?_
      simp only [hD'']; ring
  obtain ⟨hD0, hD'0⟩ := tendsto_secondDifference_nhds_zero hα hg hg' hA
  have hC'' : Tendsto (fun d ↦ d ^ α * D'' d) (𝓝[>] 0) (𝓝 C) :=
    (tendsto_rpow_mul_secondDifference_deriv hA).congr fun d ↦ by simp only [hD'']
  have h1 : 0 < 1 - α := sub_pos.2 hα
  have h2α : 0 < 2 - α := by linarith
  have hC0 : C ≠ 0 := mul_ne_zero hA0 (one_sub_two_mul_rpow_add_rpow_pos hα).ne'
  obtain ⟨hr1, hr2⟩ := tendsto_div_rpow_of_tendsto_rpow_mul_deriv₂ hα (hder.mono fun _ h ↦ h.1)
    (hder.mono fun _ h ↦ h.2) hD0 hD'0 hC''
  have hC2 : C / (1 - α) / (2 - α) ≠ 0 := div_ne_zero (div_ne_zero hC0 h1.ne') h2α.ne'
  refine ⟨D, D', D'', _, hC2, fun _ ↦ rfl, hder, hr2, ?_⟩
  have h := (hC''.div hr2 hC2).sub (((hr1.div hr2 hC2).const_sub 1).pow 2)
  rw [show C / (C / (1 - α) / (2 - α)) - (1 - C / (1 - α) / (C / (1 - α) / (2 - α))) ^ 2 =
      1 - α by field_simp; ring] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun d (hd : 0 < d) ↦ ?_)
  have e1 : d ^ (2 - α) = d * d ^ (1 - α) := by
    rw [show 2 - α = 1 - α + 1 by ring, rpow_add_one hd.ne', mul_comm]
  have e2 : d ^ α = d / d ^ (1 - α) := by
    rw [eq_div_iff (rpow_pos_of_pos hd _).ne', ← rpow_add hd, add_sub_cancel, rpow_one]
  have hp : d ^ (1 - α) ≠ 0 := (rpow_pos_of_pos hd _).ne'
  simp only [Pi.div_apply, e1, e2]
  rcases eq_or_ne (D d) 0 with h0 | h0
  · simp [h0]
  field_simp

/-- Points `ξ x` within distance `1` of `x` tend to infinity, and `x / ξ x → 1`. -/
private lemma tendsto_div_of_mem_Ioo {ξ : ℝ → ℝ} (hξ : ∀ᶠ x in atTop, ξ x ∈ Ioo (x - 1) (x + 1)) :
    Tendsto ξ atTop atTop ∧ Tendsto (fun x ↦ x / ξ x) atTop (𝓝 1) := by
  have hξtop : Tendsto ξ atTop atTop :=
    tendsto_atTop_mono' atTop (hξ.mono fun x hx ↦ hx.1.le)
      (tendsto_atTop_add_const_right _ (-1) tendsto_id)
  have h0 : Tendsto (fun x ↦ (x - ξ x) / ξ x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp hξtop)
    filter_upwards [hξ, hξtop.eventually_gt_atTop 0] with x hx h0
    rw [Function.comp_apply, norm_div, norm_of_nonneg h0.le, div_le_iff₀ h0,
      inv_mul_cancel₀ h0.ne', norm_eq_abs, abs_le]
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  refine ⟨hξtop, (zero_add (1 : ℝ) ▸ h0.add_const 1).congr' ?_⟩
  filter_upwards [hξtop.eventually_gt_atTop 0] with x h0
  rw [sub_div, div_self h0.ne', sub_add_cancel]

/-- If `x² (log b)'' x → c`, then the ratios `r = b (x - 1) b (x + 1) / b x²` satisfy
`x² (r - 1) → c`. -/
private lemma tendsto_sq_mul_ratio_sub_one {b b' b'' : ℝ → ℝ} {c : ℝ}
    (hb : ∀ᶠ x in atTop, HasDerivAt b (b' x) x ∧ HasDerivAt b' (b'' x) x)
    (hpos : ∀ᶠ x in atTop, b x ≠ 0 ∧ 0 < b (x - 1) * b (x + 1))
    (h : Tendsto (fun x ↦ x ^ 2 * ((b'' x * b x - b' x * b' x) / b x ^ 2)) atTop (𝓝 c)) :
    Tendsto (fun x ↦ x ^ 2 * (b (x - 1) * b (x + 1) / b x ^ 2 - 1)) atTop (𝓝 c) := by
  set L2 : ℝ → ℝ := fun x ↦ (b'' x * b x - b' x * b' x) / b x ^ 2 with hL2
  set E : ℝ → ℝ := fun x ↦ log (b (x + 1)) + log (b (x - 1)) - 2 * log (b x) with hE
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hb.and hpos)
  -- the second difference of `log b` is a value of `(log b)''`
  have hex : ∀ᶠ x in atTop, ∃ ξ ∈ Ioo (x - 1) (x + 1), E x = L2 ξ := by
    filter_upwards [eventually_ge_atTop (N + 1)] with x hx
    have hmem (y : ℝ) (hy : y ∈ Icc (x - 1) (x + 1)) := hN y (by linarith [hy.1])
    have h1 (y : ℝ) (hy : y ∈ Icc (x - 1) (x + 1)) :
        HasDerivAt (fun z ↦ log (b z)) (b' y / b y) y := (hmem y hy).1.1.log (hmem y hy).2.1
    have h2 (y : ℝ) (hy : y ∈ Icc (x - 1) (x + 1)) :
        HasDerivAt (fun z ↦ b' z / b z) (L2 y) y :=
      (hmem y hy).1.2.div (hmem y hy).1.1 (hmem y hy).2.1
    obtain ⟨ξ, hξ, h⟩ := TauCeti.exists_hasDerivAt_add_sub_two_mul_eq
      (f := fun z ↦ log (b z)) (f' := fun z ↦ b' z / b z) (f'' := L2) (x := x) one_pos
      (fun y hy ↦ (h1 y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ h1 y (Ioo_subset_Icc_self hy)) (fun y hy ↦ h2 y (Ioo_subset_Icc_self hy))
    exact ⟨ξ, hξ, by simp only [hE]; linear_combination h⟩
  obtain ⟨ξ, hξ⟩ := hex.choice
  obtain ⟨hξtop, hratio⟩ := tendsto_div_of_mem_Ioo (hξ.mono fun x hx ↦ hx.1)
  have hsq : Tendsto (fun x ↦ x ^ 2 * E x) atTop (𝓝 c) := by
    have := (hratio.pow 2).mul (h.comp hξtop)
    rw [one_pow, one_mul] at this
    refine this.congr' ?_
    filter_upwards [hξ, hξtop.eventually_gt_atTop 0] with x hx h0
    rw [Function.comp_apply, hx.2, hL2, div_pow]
    field_simp
  have hinv : Tendsto (fun x : ℝ ↦ (x ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  have hE0 : Tendsto E atTop (𝓝 0) := by
    refine (mul_zero c ▸ hsq.mul hinv).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    field_simp
  have hslope : Tendsto (fun x ↦ dslope exp 0 (E x)) atTop (𝓝 1) := by
    have hc : ContinuousAt (dslope exp 0) 0 := continuousAt_dslope_same.2 differentiableAt_exp
    have := hc.tendsto.comp hE0
    rwa [dslope_same, Real.deriv_exp, exp_zero] at this
  refine (mul_one c ▸ hsq.mul hslope).congr' ?_
  filter_upwards [eventually_ge_atTop N] with x hx
  obtain ⟨hb0, hb13⟩ := (hN x hx).2
  have hexp : exp (E x) = b (x - 1) * b (x + 1) / b x ^ 2 := by
    have h3 : b (x - 1) ≠ 0 := left_ne_zero_of_mul hb13.ne'
    have h4 : b (x + 1) ≠ 0 := right_ne_zero_of_mul hb13.ne'
    have : E x = log (b (x - 1) * b (x + 1) / b x ^ 2) := by
      rw [log_div hb13.ne' (pow_ne_zero 2 hb0), log_mul h3 h4, log_pow]
      simp only [hE]; push_cast; ring
    rw [this, exp_log (div_pos hb13 (pow_two_pos_of_ne_zero hb0))]
  have hs := sub_smul_dslope exp 0 (E x)
  rw [sub_zero, smul_eq_mul, exp_zero, hexp] at hs
  rw [mul_assoc, hs]

/-- The three-term quotient tends to `α` if `x² (r - 1) → 1 - α`, where
`r = b (x - 1) b (x + 1) / b x²`. -/
private lemma tendsto_threeTerm_of_ratio {b : ℝ → ℝ} {α : ℝ} (hb : ∀ᶠ x in atTop, b x ≠ 0)
    (h : Tendsto (fun x ↦ x ^ 2 * (b (x - 1) * b (x + 1) / b x ^ 2 - 1)) atTop (𝓝 (1 - α))) :
    Tendsto (fun x ↦ ℜ[b, x]) atTop (𝓝 α) ∧
      ∀ᶠ x in atTop, (x + 1) * b (x - 1) * b (x + 1) - x * b x ^ 2 ≠ 0 := by
  set r : ℝ → ℝ := fun x ↦ b (x - 1) * b (x + 1) / b x ^ 2 with hr
  have hr1 : Tendsto (fun x ↦ r x - 1) atTop (𝓝 0) := by
    have hinv : Tendsto (fun x : ℝ ↦ (x ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
    refine (mul_zero (1 - α) ▸ h.mul hinv).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [hr]; field_simp
  have hden : Tendsto (fun x ↦ (x + 1) * r x - x) atTop (𝓝 1) := by
    have hx : Tendsto (fun x ↦ x * (r x - 1)) atTop (𝓝 0) := by
      refine (mul_zero (1 - α) ▸ h.mul tendsto_inv_atTop_zero).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      simp only [hr]; field_simp
    have := (hx.add hr1).add_const 1
    rw [add_zero, zero_add] at this
    exact this.congr fun x ↦ by ring
  have hnum : Tendsto (fun x ↦ x ^ 2 - (x ^ 2 - 1) * r x) atTop (𝓝 α) := by
    have := (h.neg.add hr1).add_const 1
    rw [add_zero, show -(1 - α) + 1 = α by ring] at this
    refine this.congr fun x ↦ ?_
    simp only [hr]; ring
  have hfac (x : ℝ) (hx : b x ≠ 0) :
      (x + 1) * b (x - 1) * b (x + 1) - x * b x ^ 2 = b x ^ 2 * ((x + 1) * r x - x) := by
    simp only [hr]; field_simp
  refine ⟨?_, ?_⟩
  · refine (div_one α ▸ hnum.div hden one_ne_zero).congr' ?_
    filter_upwards [hb] with x hx
    have hn : x ^ 2 * b x ^ 2 - (x ^ 2 - 1) * b (x - 1) * b (x + 1) =
        b x ^ 2 * (x ^ 2 - (x ^ 2 - 1) * r x) := by simp only [hr]; field_simp
    rw [Pi.div_apply, hn, hfac x hx, mul_div_mul_left _ _ (pow_ne_zero 2 hx)]
  · filter_upwards [hb, hden.eventually_ne one_ne_zero] with x hx h0
    rw [hfac x hx]
    exact mul_ne_zero (pow_ne_zero 2 hx) h0

/-- **The three-term formula for the exponent.** Let `x^α g'' x → A ≠ 0` as `x → 0⁺` with `α < 1`,
and `b x = x (g x⁻¹ - 2 g (2 x⁻¹) + g (3 x⁻¹))`. Then the quotients
`(x² b x² - (x² - 1) b (x-1) b (x+1)) / ((x+1) b (x-1) b (x+1) - x b x²)` tend to `α`. -/
theorem tendsto_threeTerm_secondDifference {g g' g'' : ℝ → ℝ} {α A : ℝ} (hα : α < 1) (hA0 : A ≠ 0)
    (hg : ∀ᶠ x in 𝓝[>] 0, HasDerivAt g (g' x) x)
    (hg' : ∀ᶠ x in 𝓝[>] 0, HasDerivAt g' (g'' x) x)
    (hA : Tendsto (fun x ↦ x ^ α * g'' x) (𝓝[>] 0) (𝓝 A)) :
    Tendsto (fun x ↦ ℜ[𝔟[g], x]) atTop (𝓝 α) ∧ ∀ᶠ x in atTop,
      (x + 1) * 𝔟[g] (x - 1) * 𝔟[g] (x + 1) - x * 𝔟[g] x ^ 2 ≠ 0 := by
  obtain ⟨D, D', D'', C, hC, hD, hder, hr, hS⟩ :=
    tendsto_secondDifference_logDeriv hα hA0 hg hg' hA
  have hb : 𝔟[g] = fun x ↦ x * D x⁻¹ := funext fun x ↦ by rw [hD]
  rw [hb]
  have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero
  have hshift (s : ℝ) : Tendsto (fun x : ℝ ↦ x + s) atTop atTop :=
    tendsto_atTop_add_const_right _ s tendsto_id
  -- `D` has the sign of `C` near `0`
  have hsign : ∀ᶠ x : ℝ in atTop, 0 < C * (x * D x⁻¹) := by
    have h := hinv.eventually ((hr.const_mul C).eventually_const_lt
      (u := 0) (mul_self_pos.2 hC))
    filter_upwards [h, eventually_gt_atTop 0] with x hx hx0
    have hp : 0 < x⁻¹ ^ (2 - α) := rpow_pos_of_pos (inv_pos.2 hx0) _
    rw [← mul_div_assoc, div_pos_iff_of_pos_right hp] at hx
    rw [mul_left_comm]
    exact mul_pos hx0 hx
  have hb0 : ∀ᶠ x : ℝ in atTop, x * D x⁻¹ ≠ 0 :=
    hsign.mono fun x hx ↦ right_ne_zero_of_mul hx.ne'
  have hbder : ∀ᶠ x : ℝ in atTop,
      HasDerivAt (fun y ↦ y * D y⁻¹) (D x⁻¹ - x⁻¹ * D' x⁻¹) x ∧
        HasDerivAt (fun y ↦ D y⁻¹ - y⁻¹ * D' y⁻¹) (x⁻¹ ^ 3 * D'' x⁻¹) x := by
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hder
    filter_upwards [hinv.eventually (Ioo_mem_nhdsGT hu), eventually_gt_atTop 0] with x hx hx0
    have h := hsub hx
    have hi := hasDerivAt_inv hx0.ne'
    refine ⟨((hasDerivAt_id x).mul (h.1.comp x hi)).congr_deriv ?_,
      ((h.1.comp x hi).sub (hi.mul (h.2.comp x hi))).congr_deriv ?_⟩
    · simp only [id_eq, Function.comp_apply]; field_simp; ring
    · simp only [Function.comp_apply]; field_simp; ring
  refine tendsto_threeTerm_of_ratio hb0 (tendsto_sq_mul_ratio_sub_one hbder ?_ ?_)
  · filter_upwards [hb0, (hshift (-1)).eventually hsign, (hshift 1).eventually hsign]
      with x h0 h1 h2
    rw [← sub_eq_add_neg] at h1
    refine ⟨h0, pos_of_mul_pos_right (a := C * C) ?_ (mul_self_nonneg C)⟩
    rw [mul_mul_mul_comm]
    exact mul_pos h1 h2
  · refine (hS.comp hinv).congr' ?_
    filter_upwards [hb0, eventually_gt_atTop 0] with x h0 hx0
    have hD0 : D x⁻¹ ≠ 0 := right_ne_zero_of_mul h0
    simp only [Function.comp_apply]
    generalize D x⁻¹ = v at hD0 ⊢
    generalize D' x⁻¹ = v'
    generalize D'' x⁻¹ = v''
    field_simp

/-- **The three-term formula from approximations.** Let `G i` converge to `g` pointwise on a right
neighbourhood of `0`, where `x^α g'' x → A ≠ 0` with `α < 1`. Then for large `x` the three-term
quotients of the `G i` converge along `l`, and the limits tend to `α` as `x → ∞`. -/
theorem exists_tendsto_threeTerm_secondDifference_of_tendsto {ι : Type*} {l : Filter ι}
    {G : ι → ℝ → ℝ} {g g' g'' : ℝ → ℝ} {α A : ℝ} (hα : α < 1) (hA0 : A ≠ 0)
    (hG : ∀ᶠ x in 𝓝[>] 0, Tendsto (fun i ↦ G i x) l (𝓝 (g x)))
    (hg : ∀ᶠ x in 𝓝[>] 0, HasDerivAt g (g' x) x)
    (hg' : ∀ᶠ x in 𝓝[>] 0, HasDerivAt g' (g'' x) x)
    (hA : Tendsto (fun x ↦ x ^ α * g'' x) (𝓝[>] 0) (𝓝 A)) :
    ∃ L : ℝ → ℝ, (∀ᶠ x in atTop, Tendsto (fun i ↦ ℜ[𝔟[G i], x]) l (𝓝 (L x))) ∧
      Tendsto L atTop (𝓝 α) := by
  obtain ⟨h, hne⟩ := tendsto_threeTerm_secondDifference hα hA0 hg hg' hA
  refine ⟨_, ?_, h⟩
  have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero
  have hb : ∀ᶠ x in atTop, Tendsto (fun i ↦ 𝔟[G i] x) l (𝓝 (𝔟[g] x)) := by
    filter_upwards [hinv.eventually hG,
      hinv.eventually ((tendsto_const_mul_nhdsGT_zero two_pos).eventually hG),
      hinv.eventually ((tendsto_const_mul_nhdsGT_zero three_pos).eventually hG)] with x h1 h2 h3
    exact ((h1.sub (h2.const_mul 2)).add h3).const_mul x
  have hshift (s : ℝ) : Tendsto (fun x : ℝ ↦ x + s) atTop atTop :=
    tendsto_atTop_add_const_right _ s tendsto_id
  filter_upwards [hne, hb, (hshift (-1)).eventually hb, (hshift 1).eventually hb] with x h0 b0 b1 b2
  rw [← sub_eq_add_neg] at b1
  exact Tendsto.div (((b0.pow 2).const_mul (x ^ 2)).sub ((b1.const_mul (x ^ 2 - 1)).mul b2))
    (((b1.const_mul (x + 1)).mul b2).sub ((b0.pow 2).const_mul x)) h0

end Real

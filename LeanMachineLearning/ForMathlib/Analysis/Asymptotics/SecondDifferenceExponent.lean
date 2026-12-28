/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Analysis.Calculus.Deriv.MeanValue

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
* `Real.exists_tendsto_logb_secondDifference_ratio_of_tendsto`: recovery of the exponent from
  pointwise approximations of `g`, as an iterated limit.

## References

* The recovery formula is equation (8.12) of the source of `docs/Ising_solutions_plan.md`, where
  `g` is the zero-field pressure of the three-dimensional Ising model and the power law is assumed.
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
  have h2 : Tendsto (fun d : ℝ ↦ 2 * d) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun d hd ↦
      mul_pos two_pos (show (0 : ℝ) < d from hd)⟩
    exact ((continuous_const_mul (2 : ℝ)).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds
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
  have hscale (c : ℝ) (hc : 0 < c) : Tendsto (fun d : ℝ ↦ c * d) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun d hd ↦
      mul_pos hc (show (0 : ℝ) < d from hd)⟩
    exact ((continuous_const_mul c).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds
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

end Real

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.DerivSecondMomentOfWeight
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.OneJumpSecondMoment
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionBlocks
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionCurvature
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionWeightContinuity

/-!
# The second moment of the derivative for a weight function with finitely many values

If the weight function is constant on the intervals `[τ p, τ (p + 1))`, then the second moments of
the derivative at the times `τ p` are the second moments of the recursion with these levels. So all
second moments for a discrete order parameter are given by a finite recursion. For a weight function
with one jump from `0` to `1` this is `SpinGlasses.oneJumpSecondMoment`.

## Main results

* `SpinGlasses.parisiDerivSecondMomentOfWeight_eq_of_step`: a weight function with finitely many
  values.
* `SpinGlasses.parisiDerivSecondMomentOfWeight_eq_oneJumpSecondMoment`: a weight function with one
  jump.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set

namespace SpinGlasses

variable {f w : ℝ → ℝ} {D D₂ T c t : ℝ}

/-- The rounding of the time `a` to the grid of the times `q * d` converges to `a`. -/
private theorem tendsto_natCeil_div_mul {a : ℝ} (hT : 0 < T) (ha : 0 ≤ a) :
    Tendsto (fun N : ℕ => (⌈a / (T / N)⌉₊ : ℝ) * (T / N)) atTop (𝓝 a) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat T).const_add a
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with N hN
  · have hd : 0 < T / N := by positivity
    exact (div_le_iff₀ hd).1 (Nat.le_ceil _)
  · have hd : 0 < T / N := by positivity
    have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg ha hd.le)).le hd.le
    rwa [add_mul, one_mul, div_mul_cancel₀ _ hd.ne'] at this

section Step

variable {r : ℕ} {τ ζ : ℕ → ℝ}

/-- The recursion with `N` levels of equal variance, for a weight function that is constant on the
intervals `[τ p, τ (p + 1))`. The block `p` ends at the first grid point after `τ (p + 1)`. -/
private theorem parisiDerivSecondMoment_blocks_sub_grid_mem_Icc (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hT : 0 < T) (hw01 : MapsTo w (Icc 0 T) (Icc 0 1))
    (hτ : MonotoneOn τ (Iic r)) (h0 : τ 0 = 0) (hr : τ r = T)
    (hwζ : ∀ p < r, ∀ s ∈ Ico (τ p) (τ (p + 1)), w s = ζ p) {p : ℕ} (hp : p ≤ r) {N : ℕ}
    (hN : 0 < N) : parisiDerivSecondMoment f r ζ (fun p => √(((⌈τ (p + 1) / (T / N)⌉₊ : ℝ) -
        ⌈τ p / (T / N)⌉₊) * (T / N))) p 0 - parisiDerivSecondMoment f N (fun p => w (p * (T / N)))
          (fun _ => √(T / N)) ⌊τ p / (T / N)⌋₊ 0 ∈ Icc 0 ((D₂ + D ^ 2) ^ 2 * (T / N)) := by
  have hd : 0 < T / N := by positivity
  have hbr : ⌈τ r / (T / N)⌉₊ = N := by
    rw [hr, show T / (T / N) = N by field_simp, Nat.ceil_natCast]
  have hb {q q' : ℕ} (hq : q' ≤ r) (h : q ≤ q') : ⌈τ q / (T / N)⌉₊ ≤ ⌈τ q' / (T / N)⌉₊ :=
    Nat.ceil_mono (div_le_div_of_nonneg_right (hτ (h.trans hq) hq h) hd.le)
  have hblock := congrFun (parisiDerivSecondMoment_eq_of_blocks hf hD hp
    (b := fun p => ⌈τ p / (T / N)⌉₊) (by simp [h0]) (ζ := ζ)
    (δ := fun p => √(((⌈τ (p + 1) / (T / N)⌉₊ : ℝ) - ⌈τ p / (T / N)⌉₊) * (T / N)))
    (ζ' := fun p => w (p * (T / N))) (δ' := fun _ => √(T / N)) (fun q hq => hb hq q.le_succ)
    (fun q hq s hs => ?_) fun q hq => ?_) 0
  · rw [hbr] at hblock
    have h4 := parisiDerivSecondMoment_sub_mem_Icc hf hD hf' hD₂
      (abs_deriv_deriv_parisiRecursion_le_add_sq hf hD hf' hD₂) (r := N)
      (Nat.floor_le_ceil (τ p / (T / N))) ((hb le_rfl hp).trans_eq hbr)
      (ζ := fun p => w (p * (T / N))) (fun q hq => hw01 ⟨by positivity,
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hq.le) hd.le).trans_eq
          (mul_div_cancel₀ T (by positivity))⟩) (fun _ => √(T / N)) 0
    rw [← hblock]
    refine ⟨h4.1, h4.2.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))⟩
    rw [Finset.sum_const, Nat.card_Ico, Real.sq_sqrt hd.le, nsmul_eq_mul]
    refine mul_le_of_le_one_left hd.le ?_
    exact_mod_cast Nat.sub_le_iff_le_add'.2 (Nat.ceil_le_floor_add_one _)
  · have hs := Finset.mem_Ico.1 hs
    exact hwζ q hq _ ⟨(div_le_iff₀ hd).1 (Nat.ceil_le.1 hs.1), (lt_div_iff₀ hd).1
      (Nat.lt_ceil.1 hs.2)⟩
  · have hle := hb hq q.le_succ
    simp only [Finset.sum_const, Nat.card_Ico, Real.sq_sqrt hd.le, nsmul_eq_mul, Real.sq_sqrt
      (mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 hle)) hd.le), Nat.cast_sub hle]

/-- **The second moments for a weight function with finitely many values.** Let `w` be equal to
`ζ p` on `[τ p, τ (p + 1))` for `p < r`, where `0 = τ 0 ≤ … ≤ τ r = T`. Then the second moment at
the time `τ p` is the second moment at the level `p` of the recursion with the weights `ζ` and the
variances `τ (p + 1) - τ p`. -/
theorem parisiDerivSecondMomentOfWeight_eq_of_step (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hT : 0 < T) (hw : MonotoneOn w (Icc 0 T))
    (hw01 : MapsTo w (Icc 0 T) (Icc 0 1)) (hτ : MonotoneOn τ (Iic r))
    (h0 : τ 0 = 0) (hr : τ r = T) (hζ : ∀ p < r, ζ p ∈ Icc (0 : ℝ) 1)
    (hwζ : ∀ p < r, ∀ s ∈ Ico (τ p) (τ (p + 1)), w s = ζ p) {p : ℕ} (hp : p ≤ r) :
    parisiDerivSecondMomentOfWeight f T w (τ p) =
      parisiDerivSecondMoment f r ζ (fun p => √(τ (p + 1) - τ p)) p 0 := by
  have hτ0 {p : ℕ} (hp : p ≤ r) : τ p ∈ Icc 0 T :=
    ⟨h0 ▸ hτ (Nat.zero_le _) hp (Nat.zero_le _), hr ▸ hτ hp (le_refl r) hp⟩
  -- the variances of the blocks converge
  set δ : ℕ → ℕ → ℝ := fun N p => if p < r then √(((⌈τ (p + 1) / (T / N)⌉₊ : ℝ) -
    ⌈τ p / (T / N)⌉₊) * (T / N)) else 0
  have hδ : Tendsto δ atTop (𝓝 fun p => if p < r then √(τ (p + 1) - τ p) else 0) := by
    refine tendsto_pi_nhds.2 fun q => ?_
    by_cases hq : q < r
    · simp only [δ, hq, ite_true, sub_mul]
      exact ((tendsto_natCeil_div_mul hT (hτ0 hq).1).sub
        (tendsto_natCeil_div_mul hT (hτ0 hq.le).1)).sqrt
    · simp only [δ, hq, ite_false, tendsto_const_nhds]
  have h1 := ((continuous_parisiDerivSecondMoment_weight hf hD hf'.continuous hp
    (ζ := fun _ : ℕ → ℝ => ζ) (δ := fun δ => δ) continuous_const (fun _ => hζ) continuous_id
      0).tendsto _).comp hδ
  rw [parisiDerivSecondMoment_congr f hp (ζ' := ζ) (δ' := fun p => √(τ (p + 1) - τ p))
    (fun _ _ => rfl) fun q hq => ite_eq_left hq] at h1
  have h2 := tendsto_parisiDerivSecondMomentOfWeight hf hD hf' hD₂ hw hw01 (hτ0 hp)
  have h3 := (tendsto_const_div_atTop_nhds_zero_nat T).const_mul ((D₂ + D ^ 2) ^ 2)
  rw [mul_zero] at h3
  have h4 (N : ℕ) (hN : 0 < N) := parisiDerivSecondMoment_blocks_sub_grid_mem_Icc hf hD hf' hD₂ hT
    hw01 hτ h0 hr hwζ hp hN
  simp only [fun N : ℕ => parisiDerivSecondMoment_congr f hp (ζ := ζ) (ζ' := ζ)
    (δ := fun p => √(((⌈τ (p + 1) / (T / N)⌉₊ : ℝ) - ⌈τ p / (T / N)⌉₊) * (T / N))) (δ' := δ N)
    (fun _ _ => rfl) fun q hq => (ite_eq_left hq).symm] at h4
  have h5 := squeeze_zero' ((eventually_gt_atTop 0).mono fun N hN => (h4 N hN).1)
    ((eventually_gt_atTop 0).mono fun N hN => (h4 N hN).2) h3
  refine tendsto_nhds_unique h2 (sub_zero (parisiDerivSecondMoment f r ζ _ p 0) ▸
    (h1.sub h5).congr fun N => sub_sub_cancel _ _)

end Step

/-- **The second moments for a weight function with one jump.** If the weight is `0` before the time
`c` and `1` after it, then the second moment at the time `t` is `oneJumpSecondMoment f T c t`. -/
theorem parisiDerivSecondMomentOfWeight_eq_oneJumpSecondMoment (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hT : 0 < T) (hc : c ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    parisiDerivSecondMomentOfWeight f T (fun s => if c ≤ s then 1 else 0) t =
      oneJumpSecondMoment f T c t := by
  have hw : MonotoneOn (fun s : ℝ => if c ≤ s then (1 : ℝ) else 0) (Icc 0 T) :=
    fun u _ v _ huv => by
      dsimp only
      split_ifs with h1 h2
      exacts [le_rfl, absurd (h1.trans huv) h2, zero_le_one, le_rfl]
  have hw01 : MapsTo (fun s : ℝ => if c ≤ s then (1 : ℝ) else 0) (Icc 0 T) (Icc 0 1) :=
    fun s _ => by dsimp only; split_ifs <;> simp
  rcases lt_or_ge t c with h | h
  · have key := parisiDerivSecondMomentOfWeight_eq_of_step hf hD hf' hD₂ hT hw hw01 (r := 3)
      (τ := fun p => if p = 0 then 0 else if p = 1 then t else if p = 2 then c else T)
      (ζ := fun p => if p < 2 then 0 else 1) (monotoneOn_of_le_succ ordConnected_Iic
        fun p _ hp _ => ?_) rfl rfl (fun p _ => by split_ifs <;> simp) (fun p hp s hs => ?_)
      (p := 1) (by simp)
    · rw [oneJumpSecondMoment_of_lt _ _ h, ← congrFun (parisiDerivSecondMoment_congr f
        (p := 1) (r := 3) (by simp) (fun _ _ => rfl) fun q hq => ?_) 0]
      · exact key
      · interval_cases q <;> simp
    · have hp : p ≤ 3 := hp
      interval_cases p <;> simp [ht.1, h.le, hc.2]
    · interval_cases p <;> simp only [mem_Ico] at hs <;> simp at hs ⊢ <;> linarith
  · have key := parisiDerivSecondMomentOfWeight_eq_of_step hf hD hf' hD₂ hT hw hw01 (r := 3)
      (τ := fun p => if p = 0 then 0 else if p = 1 then c else if p = 2 then t else T)
      (ζ := fun p => if p < 1 then 0 else 1) (monotoneOn_of_le_succ ordConnected_Iic
        fun p _ hp _ => ?_) rfl rfl (fun p _ => by split_ifs <;> simp) (fun p hp s hs => ?_)
      (p := 2) (by simp)
    · rw [oneJumpSecondMoment_of_le _ _ h, ← congrFun (parisiDerivSecondMoment_congr f
        (p := 2) (r := 3) (by simp) (fun _ _ => rfl) fun q hq => ?_) 0]
      · exact key
      · interval_cases q <;> simp
    · have hp : p ≤ 3 := hp
      interval_cases p <;> simp [hc.1, h, ht.2]
    · interval_cases p <;> simp only [mem_Ico] at hs <;> simp at hs ⊢ <;> linarith

end SpinGlasses

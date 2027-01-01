/-
Copyright (c) 2027 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Solving `x ∏ i, (1 - a i * g x) = λ`

For `g` continuous, antitone and `0 ≤ g x ≤ B / x` on `x > 0`, and `a i ≥ 0`, the equation
`x ∏ i ∈ s, (1 - a i * g x) = λ` with all factors positive has exactly one solution `x > 0` for
every `λ > 0`. This is the ridge equation of the proportional regime, with `g` the limit of a
normalised resolvent trace and `a i` the aspect ratios.

## Main results

* `existsUnique_mul_prod_one_sub_eq`
* `exists_inverse_mul_prod_one_sub`

## References

* An elementary intermediate value argument, not taken from a source.
-/

public section

open Set
open scoped Topology

variable {ι : Type*} {s : Finset ι} {a : ι → ℝ} {g : ℝ → ℝ} {B lam : ℝ}

/-- The left side increases where all factors are positive. -/
private lemma mul_prod_one_sub_lt (ha : ∀ i ∈ s, 0 ≤ a i) (hanti : AntitoneOn g (Ioi 0))
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hpos : ∀ i ∈ s, a i * g x < 1) :
    x * ∏ i ∈ s, (1 - a i * g x) < y * ∏ i ∈ s, (1 - a i * g y) := by
  have hg : g y ≤ g x := hanti hx (hx.trans hxy) hxy.le
  have hle : ∀ i ∈ s, 1 - a i * g x ≤ 1 - a i * g y := fun i hi =>
    sub_le_sub_left (mul_le_mul_of_nonneg_left hg (ha i hi)) 1
  exact mul_lt_mul hxy (Finset.prod_le_prod₀ (fun i hi => (sub_pos.2 (hpos i hi)).le) hle)
    (Finset.prod_pos fun i hi => sub_pos.2 (hpos i hi)) (hx.trans hxy).le

/-- A point below the solution: `λ / 2`, or a point where the factor with the largest `a i`
vanishes. -/
private lemma exists_mul_prod_one_sub_lt (ha : ∀ i ∈ s, 0 ≤ a i) (hcont : ContinuousOn g (Ioi 0))
    (hg : ∀ x, 0 < x → 0 ≤ g x ∧ g x ≤ B / x) (hlam : 0 < lam) :
    ∃ x₀, 0 < x₀ ∧ (∀ i ∈ s, a i * g x₀ ≤ 1) ∧ x₀ * ∏ i ∈ s, (1 - a i * g x₀) < lam := by
  have h2 : 0 < lam / 2 := half_pos hlam
  have hlow (h : ∀ i ∈ s, a i * g (lam / 2) ≤ 1) :
      ∃ x₀, 0 < x₀ ∧ (∀ i ∈ s, a i * g x₀ ≤ 1) ∧ x₀ * ∏ i ∈ s, (1 - a i * g x₀) < lam := by
    refine ⟨lam / 2, h2, h, lt_of_le_of_lt (mul_le_of_le_one_right h2.le ?_) (half_lt_self hlam)⟩
    exact Finset.prod_le_one₀ (fun i hi => sub_nonneg.2 (h i hi)) fun i hi =>
      sub_le_self _ (mul_nonneg (ha i hi) (hg _ h2).1)
  rcases s.eq_empty_or_nonempty with hs | hs
  · exact hlow (by simp [hs])
  obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image a hs
  set A := a i₀ with hA
  have hA0 : 0 ≤ A := ha i₀ hi₀
  have hfac {x : ℝ} (hx : 0 < x) (h : A * g x ≤ 1) : ∀ i ∈ s, a i * g x ≤ 1 := fun i hi =>
    (mul_le_mul_of_nonneg_right (hmax i hi) (hg x hx).1).trans h
  by_cases h : ∀ x, 0 < x → A * g x ≤ 1
  · exact hlow (hfac h2 (h _ h2))
  push Not at h
  obtain ⟨x₁, hx₁, h1⟩ := h
  set R := max x₁ (A * B) + 1 with hR
  have hR0 : 0 < R := add_pos (lt_max_of_lt_left hx₁) one_pos
  have hRx : x₁ ≤ R := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hAgR : A * g R ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (hg R hR0).2 hA0).trans ?_
    rw [mul_div_assoc', div_le_one hR0]
    exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨x₀, hx₀, h0⟩ := intermediate_value_Icc' hRx
    (continuousOn_const.mul (hcont.mono fun x (hx : x ∈ Icc x₁ R) => hx₁.trans_le hx.1))
    (show (1 : ℝ) ∈ Icc (A * g R) (A * g x₁) from ⟨hAgR, h1.le⟩)
  have hx₀0 : 0 < x₀ := hx₁.trans_le hx₀.1
  replace h0 : A * g x₀ = 1 := h0
  refine ⟨x₀, hx₀0, hfac hx₀0 h0.le, ?_⟩
  rw [Finset.prod_eq_zero hi₀ (by rw [← hA, h0, sub_self]), mul_zero]
  exact hlam

/-- A point above the solution, where every factor is at least `1 / 2`. -/
private lemma exists_lt_mul_prod_one_sub (ha : ∀ i ∈ s, 0 ≤ a i)
    (hg : ∀ x, 0 < x → 0 ≤ g x ∧ g x ≤ B / x) (x₀ : ℝ) :
    ∃ R, x₀ ≤ R ∧ 0 < R ∧ lam < R * ∏ i ∈ s, (1 - a i * g R) := by
  set M := max (max x₀ (2 * (∑ i ∈ s, a i) * B)) (2 ^ s.card * lam) with hM
  set R := max M 0 + 1 with hR
  have hR0 : 0 < R := add_pos_of_nonneg_of_pos (le_max_right _ _) one_pos
  have hMR : M < R := (le_max_left _ _).trans_lt (lt_add_one _)
  refine ⟨R, (le_max_left x₀ (2 * (∑ i ∈ s, a i) * B)).trans ((le_max_left _ _).trans hMR.le),
    hR0, ?_⟩
  have hhalf : ∀ i ∈ s, (1 / 2 : ℝ) ≤ 1 - a i * g R := fun i hi => by
    have h1 : a i * g R ≤ (∑ j ∈ s, a j) * (B / R) :=
      mul_le_mul (Finset.single_le_sum ha hi) (hg R hR0).2 (hg R hR0).1 (Finset.sum_nonneg ha)
    have h2 : (∑ j ∈ s, a j) * (B / R) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hR0]
      have := (le_max_right x₀ (2 * (∑ i ∈ s, a i) * B)).trans ((le_max_left _ _).trans hMR.le)
      linarith
    linarith
  have hprod : (1 / 2 : ℝ) ^ s.card ≤ ∏ i ∈ s, (1 - a i * g R) := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by norm_num) hhalf
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hprod hR0.le)
  rw [one_div, inv_pow, ← div_eq_mul_inv, lt_div_iff₀ (by positivity), mul_comm]
  exact (le_max_right _ _).trans_lt hMR

/-- **The ridge equation of the proportional regime**: `x ∏ i, (1 - a i * g x) = λ`, with all
factors positive, has exactly one solution `x > 0`. -/
theorem existsUnique_mul_prod_one_sub_eq (ha : ∀ i ∈ s, 0 ≤ a i)
    (hcont : ContinuousOn g (Ioi 0)) (hanti : AntitoneOn g (Ioi 0))
    (hg : ∀ x, 0 < x → 0 ≤ g x ∧ g x ≤ B / x) (hlam : 0 < lam) :
    ∃! x, 0 < x ∧ (∀ i ∈ s, a i * g x < 1) ∧ x * ∏ i ∈ s, (1 - a i * g x) = lam := by
  obtain ⟨x₀, hx₀, hle, hlow⟩ := exists_mul_prod_one_sub_lt ha hcont hg hlam
  obtain ⟨R, hxR, hR0, hup⟩ := exists_lt_mul_prod_one_sub ha hg x₀ (lam := lam)
  have hsub : Icc x₀ R ⊆ Ioi 0 := fun x hx => hx₀.trans_le hx.1
  have hF : ContinuousOn (fun x => x * ∏ i ∈ s, (1 - a i * g x)) (Icc x₀ R) :=
    continuousOn_id.mul (continuousOn_finsetProd s fun i _ =>
      continuousOn_const.sub (continuousOn_const.mul (hcont.mono hsub)))
  obtain ⟨x, hx, hxl⟩ := intermediate_value_Icc hxR hF ⟨hlow.le, hup.le⟩
  have hx0 : 0 < x := hsub hx
  dsimp only at hxl
  have hpos : ∀ i ∈ s, a i * g x < 1 := fun i hi => by
    refine lt_of_le_of_ne ((mul_le_mul_of_nonneg_left (hanti hx₀ hx0 hx.1) (ha i hi)).trans
      (hle i hi)) fun h => hlam.ne ?_
    rw [← hxl, Finset.prod_eq_zero hi (by rw [h, sub_self]), mul_zero]
  refine ⟨x, ⟨hx0, hpos, hxl⟩, fun y ⟨hy0, hy, hyl⟩ => ?_⟩
  rcases lt_trichotomy y x with h | h | h
  · exact absurd (mul_prod_one_sub_lt ha hanti hy0 h hy) (by rw [hyl, hxl]; exact lt_irrefl _)
  · exact h
  · exact absurd (mul_prod_one_sub_lt ha hanti hx0 h hpos) (by rw [hyl, hxl]; exact lt_irrefl _)

/-- **Local inverse of the ridge map** `x ↦ x ∏ i ∈ s, (1 - a i * g x)` at a point where all factors
are positive and `g` is strictly differentiable with `g' ≤ 0`. -/
theorem exists_inverse_mul_prod_one_sub {g' ρ : ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) (hρ : 0 < ρ)
    (hpos : ∀ i ∈ s, a i * g ρ < 1) (hg' : g' ≤ 0) (hg : HasStrictDerivAt g g' ρ) :
    ∃ r : ℝ → ℝ, r (ρ * ∏ i ∈ s, (1 - a i * g ρ)) = ρ ∧
      HasStrictDerivAt r ((∏ i ∈ s, (1 - a i * g ρ)) *
          (1 + -ρ * g' * ∑ i ∈ s, a i / (1 - a i * g ρ)))⁻¹ (ρ * ∏ i ∈ s, (1 - a i * g ρ)) ∧
      ∀ᶠ t in 𝓝 (ρ * ∏ i ∈ s, (1 - a i * g ρ)),
        r t * ∏ i ∈ s, (1 - a i * g (r t)) = t := by
  classical
  have h2 : ∀ i ∈ s, 1 - a i * g ρ ≠ 0 := fun i hi => (sub_pos.2 (hpos i hi)).ne'
  set P := ∏ i ∈ s, (1 - a i * g ρ) with hP
  set S := ∑ i ∈ s, a i / (1 - a i * g ρ) with hS
  have hd : HasStrictDerivAt (fun x => x * ∏ i ∈ s, (1 - a i * g x))
      (P * (1 + -ρ * g' * S)) ρ := by
    have h := (hasStrictDerivAt_id ρ).fun_mul (HasStrictDerivAt.fun_finsetProd (u := s)
      (f := fun i x => 1 - a i * g x) (x := ρ) fun i _ => (hg.const_mul (a i)).const_sub 1)
    refine h.congr_deriv ?_
    have hsum : ∑ i ∈ s, (∏ j ∈ s.erase i, (1 - a j * g ρ)) • -(a i * g') = -(g' * P * S) := by
      rw [hS, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have e : (1 - a i * g ρ) * (a i / (1 - a i * g ρ)) = a i := mul_div_cancel₀ _ (h2 i hi)
      rw [hP, ← Finset.mul_prod_erase _ _ hi, smul_eq_mul]
      linear_combination (g' * ∏ j ∈ s.erase i, (1 - a j * g ρ)) * e
    rw [hsum, id_eq, ← hP]
    ring
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i hi =>
    div_nonneg (ha i hi) (sub_pos.2 (hpos i hi)).le
  have hne : P * (1 + -ρ * g' * S) ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.2 h2) (ne_of_gt (add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 hρ.le) hg') hS0)))
  exact ⟨hd.localInverse (fun x => x * ∏ i ∈ s, (1 - a i * g x)) _ ρ hne,
    (hd.hasStrictFDerivAt_equiv hne).localInverse_apply_image, hd.to_localInverse hne,
    (hd.hasStrictFDerivAt_equiv hne).eventually_right_inverse⟩

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# The self-consistent equations of random features regression

The asymptotic prediction error of random features regression (S. Mei and A. Montanari) is an
explicit function of the solution `(ν₁, ν₂)` of
`ν₁ = ψ₁ / (-ξ - ν₂ - ζ² ν₂ / (1 - ζ² ν₁ ν₂))`,
`ν₂ = ψ₂ / (-ξ - ν₁ - ζ² ν₁ / (1 - ζ² ν₁ ν₂))`.
For `Im ξ` large there is exactly one solution in the closed upper half plane with
`‖νₖ‖ ≤ ψₖ / Im ξ`, by Banach's fixed point theorem.

## Main results

* `Complex.exists_forall_existsUnique_randomFeatures_fixedPoint`: existence and uniqueness.
* `Complex.exists_differentiableOn_randomFeatures_fixedPoint`: the solution is holomorphic in `ξ`
  for `Im ξ` large.

## References

* S. Mei and A. Montanari, *The generalization error of random features regression: precise
  asymptotics and double descent curve*, 2019, arXiv:1908.05355, Definition 1. Analyticity is
  proved for `Im ξ` large; part (i) of the definition asks for it on the whole upper half plane.
-/

public section

open Set Metric
open scoped ComplexConjugate

namespace Complex

/-- The denominator of the equation for `ν₁`, at `a = ν₁` and `b = ν₂`. -/
local notation "den[" ξ ", " ζ "](" a ", " b ")" =>
  (-ξ - b - (ζ : ℂ) ^ 2 * b / (1 - (ζ : ℂ) ^ 2 * a * b) : ℂ)

/-- The map of the two equations. -/
local syntax "rfMap[" term ", " term ", " term ", " term "]" : term

local macro_rules
  | `(rfMap[$ψ₁, $ψ₂, $ξ, $ζ]) => `(fun p : ℂ × ℂ =>
      ((($ψ₁ : ℝ) : ℂ) / den[$ξ, $ζ](p.1, p.2), (($ψ₂ : ℝ) : ℂ) / den[$ξ, $ζ](p.2, p.1)))

/-- The region of the solution: closed upper half plane, `‖νₖ‖ ≤ ψₖ / Im ξ`. -/
local syntax "rfSet[" term ", " term ", " term "]" : term

local macro_rules
  | `(rfSet[$ψ₁, $ψ₂, $ξ]) => `({p : ℂ × ℂ | 0 ≤ p.1.im ∧ ‖p.1‖ ≤ $ψ₁ / Complex.im $ξ ∧
      0 ≤ p.2.im ∧ ‖p.2‖ ≤ $ψ₂ / Complex.im $ξ})

/-- The denominator stays below the real axis by at least `Im ξ`. -/
private theorem im_randomFeatureDen_le {ξ a b : ℂ} {ζ : ℝ} (ha : 0 ≤ a.im) (hb : 0 ≤ b.im) :
    (den[ξ, ζ](a, b)).im ≤ -ξ.im := by
  have h : 0 ≤ ((ζ : ℂ) ^ 2 * b / (1 - (ζ : ℂ) ^ 2 * a * b)).im := by
    rw [div_im, ← sub_div]
    refine div_nonneg ?_ (normSq_nonneg _)
    simp only [← ofReal_pow, sub_re, sub_im, one_re, one_im, mul_re, mul_im, ofReal_re, ofReal_im]
    have : 0 ≤ ζ ^ 2 * b.im + (ζ ^ 2) ^ 2 * a.im * (b.re ^ 2 + b.im ^ 2) := by positivity
    linear_combination this
  simp only [sub_im, neg_im]
  linarith

/-- The Lipschitz estimate of the denominator, when `ζ² ‖a b‖ ≤ 1 / 2`. -/
private theorem norm_randomFeatureDen_sub_le {ξ a b a' b' : ℂ} {ζ R δ : ℝ}
    (h : ‖(ζ : ℂ) ^ 2 * a * b‖ ≤ 1 / 2) (h' : ‖(ζ : ℂ) ^ 2 * a' * b'‖ ≤ 1 / 2)
    (hb : ‖b‖ ≤ R) (hb' : ‖b'‖ ≤ R) (ha : ‖a - a'‖ ≤ δ) (hbb : ‖b - b'‖ ≤ δ) :
    ‖den[ξ, ζ](a, b) - den[ξ, ζ](a', b')‖ ≤ (1 + 4 * ζ ^ 2 + 4 * ζ ^ 4 * R ^ 2) * δ := by
  have half {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : 1 / 2 ≤ ‖1 - w‖ := by
    have := norm_sub_norm_le (1 : ℂ) w
    rw [norm_one] at this
    linarith
  have hne {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : 1 - w ≠ 0 :=
    norm_pos_iff.1 (one_half_pos.trans_le (half hw))
  have hζ : ‖(ζ : ℂ) ^ 2‖ = ζ ^ 2 := by rw [norm_pow, norm_real, Real.norm_eq_abs, sq_abs]
  have hfrac : (ζ : ℂ) ^ 2 * b / (1 - (ζ : ℂ) ^ 2 * a * b) -
      (ζ : ℂ) ^ 2 * b' / (1 - (ζ : ℂ) ^ 2 * a' * b') =
      (ζ : ℂ) ^ 2 * ((b - b') + (ζ : ℂ) ^ 2 * b * b' * (a - a')) /
        ((1 - (ζ : ℂ) ^ 2 * a * b) * (1 - (ζ : ℂ) ^ 2 * a' * b')) := by
    rw [div_sub_div _ _ (hne h) (hne h')]
    ring
  have hnum : ‖(ζ : ℂ) ^ 2 * ((b - b') + (ζ : ℂ) ^ 2 * b * b' * (a - a'))‖ ≤
      ζ ^ 2 * (δ + ζ ^ 2 * R * R * δ) := by
    have hR : 0 ≤ R := (norm_nonneg _).trans hb
    rw [norm_mul, hζ]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hbb ?_)) (sq_nonneg _)
    rw [norm_mul, norm_mul, norm_mul, hζ]
    gcongr
  have hden : 1 / 4 ≤ ‖(1 - (ζ : ℂ) ^ 2 * a * b) * (1 - (ζ : ℂ) ^ 2 * a' * b')‖ := by
    rw [norm_mul]
    exact le_of_eq_of_le (by norm_num) (mul_le_mul (half h) (half h') (by norm_num) (norm_nonneg _))
  have hsub : den[ξ, ζ](a, b) - den[ξ, ζ](a', b') = -(b - b') -
      ((ζ : ℂ) ^ 2 * b / (1 - (ζ : ℂ) ^ 2 * a * b) -
        (ζ : ℂ) ^ 2 * b' / (1 - (ζ : ℂ) ^ 2 * a' * b')) := by ring
  rw [hsub, hfrac]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, norm_div]
  have hq := div_le_div₀ ((norm_nonneg _).trans hnum) hnum (by norm_num : (0 : ℝ) < 1 / 4) hden
  linear_combination hbb + hq

/-- One component of the map: it keeps the upper half plane with the bound `ψ / Im ξ`, and is
Lipschitz. -/
private theorem randomFeature_step {ξ a b : ℂ} {ψ ζ : ℝ} (hψ : 0 ≤ ψ) (hξ : 0 < ξ.im)
    (ha : 0 ≤ a.im) (hb : 0 ≤ b.im) :
    0 ≤ (ψ / den[ξ, ζ](a, b)).im ∧ ‖ψ / den[ξ, ζ](a, b)‖ ≤ ψ / ξ.im ∧
      ξ.im ≤ ‖den[ξ, ζ](a, b)‖ := by
  have him := im_randomFeatureDen_le (ξ := ξ) (ζ := ζ) ha hb
  have hn : ξ.im ≤ ‖den[ξ, ζ](a, b)‖ :=
    (le_abs.2 (Or.inr (by linarith))).trans (abs_im_le_norm _)
  refine ⟨?_, ?_, hn⟩
  · rw [div_im, ofReal_im, ofReal_re, zero_mul, zero_div, zero_sub, Left.nonneg_neg_iff]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hψ (him.trans (neg_nonpos.2 hξ.le))) (normSq_nonneg _)
  · rw [norm_div, norm_real, Real.norm_of_nonneg hψ]
    exact div_le_div_of_nonneg_left hψ hξ hn

/-- `‖ζ² a b‖ ≤ 1 / 2` on the ball, for `Im ξ` large. -/
private theorem norm_sq_mul_mul_le_half {a b : ℂ} {ζ η x y : ℝ} (hη : 1 ≤ η)
    (h : 2 * ζ ^ 2 * (x * y) ≤ η) (ha : ‖a‖ ≤ x / η) (hb : ‖b‖ ≤ y / η) :
    ‖(ζ : ℂ) ^ 2 * a * b‖ ≤ 1 / 2 := by
  have hη0 : 0 < η := one_pos.trans_le hη
  rw [norm_mul, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, sq_abs, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul ha hb (norm_nonneg _)
    ((norm_nonneg _).trans ha)) (sq_nonneg _)).trans ?_
  rw [div_mul_div_comm, ← pow_two, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linear_combination h / 2 + le_self_pow₀ hη two_ne_zero / 2

/-- One component of the map is `1 / 2`-Lipschitz, given the estimate of its denominator. -/
private theorem dist_randomFeature_step_le {ξ a b a' b' : ℂ} {ψ ζ M δ : ℝ} (hψ : 0 ≤ ψ)
    (hξ : 1 ≤ ξ.im) (hδ : 0 ≤ δ) (hM : 2 * (ψ * M) ≤ ξ.im) (ha : 0 ≤ a.im) (hb : 0 ≤ b.im)
    (ha' : 0 ≤ a'.im) (hb' : 0 ≤ b'.im)
    (hL : ‖den[ξ, ζ](a, b) - den[ξ, ζ](a', b')‖ ≤ M * δ) :
    dist ((ψ : ℂ) / den[ξ, ζ](a, b)) (ψ / den[ξ, ζ](a', b')) ≤ 1 / 2 * δ := by
  have hη0 : 0 < ξ.im := one_pos.trans_le hξ
  have n := (randomFeature_step (ξ := ξ) (ζ := ζ) hψ hη0 ha hb).2.2
  have n' := (randomFeature_step (ξ := ξ) (ζ := ζ) hψ hη0 ha' hb').2.2
  have h0 := norm_pos_iff.1 (hη0.trans_le n)
  have h0' := norm_pos_iff.1 (hη0.trans_le n')
  rw [dist_eq_norm, div_sub_div _ _ h0 h0', mul_comm (den[ξ, ζ](a, b)) (ψ : ℂ), ← mul_sub,
    norm_div, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hψ, norm_sub_rev]
  refine (div_le_div₀ ((mul_nonneg hψ ((norm_nonneg _).trans hL)))
    (mul_le_mul_of_nonneg_left hL hψ) (by positivity)
    (mul_le_mul n n' hη0.le (norm_nonneg _))).trans ?_
  rw [← pow_two, div_le_iff₀ (by positivity)]
  have h2 : 2 * (ψ * M) ≤ ξ.im ^ 2 := hM.trans (le_self_pow₀ hξ two_ne_zero)
  linear_combination δ / 2 * h2

/-- On the ball the map of the two equations is a contraction, for `Im ξ` large. -/
private theorem dist_randomFeature_map_le {ξ : ℂ} {ψ₁ ψ₂ ζ : ℝ} (h₁ : 0 ≤ ψ₁) (h₂ : 0 ≤ ψ₂)
    (hξ : 1 ≤ ξ.im) (hζ : 2 * ζ ^ 2 * (ψ₁ * ψ₂) ≤ ξ.im)
    (hM : 2 * (ψ₁ + ψ₂) * (1 + 4 * ζ ^ 2 + 4 * ζ ^ 4 * (ψ₁ + ψ₂) ^ 2) ≤ ξ.im) {ν ν' : ℂ × ℂ}
    (hν : 0 ≤ ν.1.im ∧ ‖ν.1‖ ≤ ψ₁ / ξ.im ∧ 0 ≤ ν.2.im ∧ ‖ν.2‖ ≤ ψ₂ / ξ.im)
    (hν' : 0 ≤ ν'.1.im ∧ ‖ν'.1‖ ≤ ψ₁ / ξ.im ∧ 0 ≤ ν'.2.im ∧ ‖ν'.2‖ ≤ ψ₂ / ξ.im) :
    dist ((ψ₁ : ℂ) / den[ξ, ζ](ν.1, ν.2), (ψ₂ : ℂ) / den[ξ, ζ](ν.2, ν.1))
      (ψ₁ / den[ξ, ζ](ν'.1, ν'.2), ψ₂ / den[ξ, ζ](ν'.2, ν'.1)) ≤ 1 / 2 * dist ν ν' := by
  have hd₁ : ‖ν.1 - ν'.1‖ ≤ dist ν ν' := by
    rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
  have hd₂ : ‖ν.2 - ν'.2‖ ≤ dist ν ν' := by
    rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _
  have hR {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ ψ₁ + ψ₂) : x / ξ.im ≤ ψ₁ + ψ₂ :=
    (div_le_self hx hξ).trans hx'
  have hsw : 2 * ζ ^ 2 * (ψ₂ * ψ₁) ≤ ξ.im := by rwa [mul_comm ψ₂]
  have hM' {ψ : ℝ} (hψ : ψ ≤ ψ₁ + ψ₂) :
      2 * (ψ * (1 + 4 * ζ ^ 2 + 4 * ζ ^ 4 * (ψ₁ + ψ₂) ^ 2)) ≤ ξ.im := by
    have := mul_le_mul_of_nonneg_right hψ
      (by positivity : 0 ≤ 1 + 4 * ζ ^ 2 + 4 * ζ ^ 4 * (ψ₁ + ψ₂) ^ 2)
    linarith
  have le₁ : ψ₁ ≤ ψ₁ + ψ₂ := le_add_of_nonneg_right h₂
  have le₂ : ψ₂ ≤ ψ₁ + ψ₂ := le_add_of_nonneg_left h₁
  rw [Prod.dist_eq]
  refine max_le
    (dist_randomFeature_step_le h₁ hξ dist_nonneg (hM' le₁) hν.1 hν.2.2.1 hν'.1 hν'.2.2.1 ?_)
    (dist_randomFeature_step_le h₂ hξ dist_nonneg (hM' le₂) hν.2.2.1 hν.1 hν'.2.2.1 hν'.1 ?_)
  · exact norm_randomFeatureDen_sub_le (norm_sq_mul_mul_le_half hξ hζ hν.2.1 hν.2.2.2)
      (norm_sq_mul_mul_le_half hξ hζ hν'.2.1 hν'.2.2.2) (hν.2.2.2.trans (hR h₂ le₂))
      (hν'.2.2.2.trans (hR h₂ le₂)) hd₁ hd₂
  · exact norm_randomFeatureDen_sub_le (norm_sq_mul_mul_le_half hξ hsw hν.2.2.2 hν.2.1)
      (norm_sq_mul_mul_le_half hξ hsw hν'.2.2.2 hν'.2.1) (hν.2.1.trans (hR h₁ le₁))
      (hν'.2.1.trans (hR h₁ le₁)) hd₂ hd₁

private theorem mapsTo_randomFeature {ξ : ℂ} {ψ₁ ψ₂ ζ : ℝ} (h₁ : 0 ≤ ψ₁) (h₂ : 0 ≤ ψ₂)
    (hξ : 0 < ξ.im) : MapsTo rfMap[ψ₁, ψ₂, ξ, ζ] rfSet[ψ₁, ψ₂, ξ] rfSet[ψ₁, ψ₂, ξ] := by
  intro ν hν
  have k₁ := randomFeature_step (ζ := ζ) h₁ hξ hν.1 hν.2.2.1
  have k₂ := randomFeature_step (ζ := ζ) h₂ hξ hν.2.2.1 hν.1
  exact ⟨k₁.1, k₁.2.1, k₂.1, k₂.2.1⟩

private theorem zero_mem_randomFeature {ξ : ℂ} {ψ₁ ψ₂ : ℝ} (h₁ : 0 ≤ ψ₁) (h₂ : 0 ≤ ψ₂)
    (hξ : 0 < ξ.im) : (0 : ℂ × ℂ) ∈ rfSet[ψ₁, ψ₂, ξ] := by
  simp only [mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, zero_im, norm_zero, le_refl, true_and]
  exact ⟨div_nonneg h₁ hξ.le, div_nonneg h₂ hξ.le⟩

/-- **The self-consistent equations of random features regression are well posed** (Mei–Montanari,
Definition 1, (ii) and (iii)): for `Im ξ` large there is exactly one solution in the closed upper
half plane with `‖ν₁‖ ≤ ψ₁ / Im ξ` and `‖ν₂‖ ≤ ψ₂ / Im ξ`. -/
theorem exists_forall_existsUnique_randomFeatures_fixedPoint {ψ₁ ψ₂ : ℝ} (h₁ : 0 ≤ ψ₁)
    (h₂ : 0 ≤ ψ₂) (ζ : ℝ) :
    ∃ C : ℝ, ∀ ξ : ℂ, C < ξ.im → ∃! ν : ℂ × ℂ,
      (0 ≤ ν.1.im ∧ ‖ν.1‖ ≤ ψ₁ / ξ.im ∧ 0 ≤ ν.2.im ∧ ‖ν.2‖ ≤ ψ₂ / ξ.im) ∧
        ν.1 = ψ₁ / den[ξ, ζ](ν.1, ν.2) ∧ ν.2 = ψ₂ / den[ξ, ζ](ν.2, ν.1) := by
  set M : ℝ := 1 + 4 * ζ ^ 2 + 4 * ζ ^ 4 * (ψ₁ + ψ₂) ^ 2 with hM
  refine ⟨1 + 2 * ζ ^ 2 * (ψ₁ * ψ₂) + 2 * (ψ₁ + ψ₂) * M, fun ξ hC => ?_⟩
  have hA : 0 ≤ 2 * ζ ^ 2 * (ψ₁ * ψ₂) := by positivity
  have hB : 0 ≤ 2 * (ψ₁ + ψ₂) * M := by positivity
  have hη1 : 1 ≤ ξ.im := by linarith
  have hη0 : 0 < ξ.im := one_pos.trans_le hη1
  set s : Set (ℂ × ℂ) := rfSet[ψ₁, ψ₂, ξ] with hs
  set F : ℂ × ℂ → ℂ × ℂ := rfMap[ψ₁, ψ₂, ξ, ζ] with hF
  have hmaps : MapsTo F s s := mapsTo_randomFeature h₁ h₂ hη0
  have hlip : ∀ ν ∈ s, ∀ ν' ∈ s, dist (F ν) (F ν') ≤ 1 / 2 * dist ν ν' := fun ν hν ν' hν' =>
    dist_randomFeature_map_le h₁ h₂ hη1 (by linarith) (by rw [← hM]; linarith) hν hν'
  have hclosed : IsClosed s := by
    simp only [hs, ofPred_and]
    exact (isClosed_le continuous_const (by fun_prop)).inter
      ((isClosed_le (by fun_prop) continuous_const).inter
        ((isClosed_le continuous_const (by fun_prop)).inter
          (isClosed_le (by fun_prop) continuous_const)))
  have hcontr : ContractingWith (1 / 2) (hmaps.restrict F s s) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simpa [Subtype.dist_eq, MapsTo.val_restrict_apply] using hlip _ x.property _ y.property
  have h0 : (0 : ℂ × ℂ) ∈ s := zero_mem_randomFeature h₁ h₂ hη0
  obtain ⟨ν, hνs, hfix, -⟩ :=
    hcontr.exists_fixedPoint' hclosed.isComplete hmaps h0 (edist_ne_top _ _)
  refine ⟨ν, ⟨hνs, (congrArg Prod.fst hfix).symm, (congrArg Prod.snd hfix).symm⟩, ?_⟩
  rintro ν' ⟨hν's, e₁, e₂⟩
  have hfix' : F ν' = ν' := Prod.ext e₁.symm e₂.symm
  have h := hlip ν' hν's ν hνs
  rw [hfix', hfix.eq] at h
  exact dist_le_zero.1 (by linarith)

/-- A component of the map is holomorphic along holomorphic arguments in the region. -/
private theorem differentiableOn_randomFeature_step {ψ ζ : ℝ} (hψ : 0 ≤ ψ) {U : Set ℂ}
    (hU : ∀ ξ ∈ U, 0 < ξ.im) {a b : ℂ → ℂ} (ha : DifferentiableOn ℂ a U)
    (hb : DifferentiableOn ℂ b U)
    (hab : ∀ ξ ∈ U, 0 ≤ (a ξ).im ∧ 0 ≤ (b ξ).im ∧ ‖(ζ : ℂ) ^ 2 * a ξ * b ξ‖ ≤ 1 / 2) :
    DifferentiableOn ℂ (fun ξ => (ψ : ℂ) / den[ξ, ζ](a ξ, b ξ)) U := by
  have h1 : ∀ ξ ∈ U, 1 - (ζ : ℂ) ^ 2 * a ξ * b ξ ≠ 0 := fun ξ hξ h0 => by
    have h := (hab ξ hξ).2.2
    rw [← sub_eq_zero.1 h0, norm_one] at h
    norm_num at h
  refine (differentiableOn_const _).div
    ((differentiableOn_id.neg.sub hb).sub
      (((differentiableOn_const _).mul hb).div ((differentiableOn_const _).sub
        (((differentiableOn_const _).mul ha).mul hb)) h1)) fun ξ hξ => ?_
  exact norm_pos_iff.1 ((hU ξ hξ).trans_le
    (randomFeature_step (ζ := ζ) hψ (hU ξ hξ) (hab ξ hξ).1 (hab ξ hξ).2.1).2.2)

/-- The Picard iterates are holomorphic for `Im ξ` large. -/
private theorem differentiableOn_randomFeature_iterate {ψ₁ ψ₂ ζ : ℝ} (h₁ : 0 ≤ ψ₁)
    (h₂ : 0 ≤ ψ₂) {U : Set ℂ} (hU : ∀ ξ ∈ U, 1 ≤ ξ.im ∧ 2 * ζ ^ 2 * (ψ₁ * ψ₂) ≤ ξ.im)
    (n : ℕ) : DifferentiableOn ℂ (fun ξ => (rfMap[ψ₁, ψ₂, ξ, ζ])^[n] 0) U := by
  induction n with
  | zero => exact differentiableOn_const 0
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    have hη0 (ξ : ℂ) (hξ : ξ ∈ U) : 0 < ξ.im := one_pos.trans_le (hU ξ hξ).1
    have hmem (ξ : ℂ) (hξ : ξ ∈ U) : (rfMap[ψ₁, ψ₂, ξ, ζ])^[n] 0 ∈ rfSet[ψ₁, ψ₂, ξ] :=
      (mapsTo_randomFeature h₁ h₂ (hη0 ξ hξ)).iterate n (zero_mem_randomFeature h₁ h₂ (hη0 ξ hξ))
    refine (differentiableOn_randomFeature_step h₁ hη0 ih.fst ih.snd fun ξ hξ => ?_).prodMk
      (differentiableOn_randomFeature_step h₂ hη0 ih.snd ih.fst fun ξ hξ => ?_)
    · have m := hmem ξ hξ
      exact ⟨m.1, m.2.2.1,
        norm_sq_mul_mul_le_half (hU ξ hξ).1 (hU ξ hξ).2 m.2.1 m.2.2.2⟩
    · have m := hmem ξ hξ
      exact ⟨m.2.2.1, m.1, norm_sq_mul_mul_le_half (hU ξ hξ).1
        (by rw [mul_comm ψ₂]; exact (hU ξ hξ).2) m.2.2.2 m.2.1⟩

/-- The Picard iterates from `0` converge geometrically to the solution. -/
private theorem dist_randomFeature_iterate_le {ξ : ℂ} {ψ₁ ψ₂ ζ : ℝ} (h₁ : 0 ≤ ψ₁)
    (h₂ : 0 ≤ ψ₂) (hξ : 1 ≤ ξ.im) (hζ : 2 * ζ ^ 2 * (ψ₁ * ψ₂) ≤ ξ.im)
    (hM : 2 * (ψ₁ + ψ₂) * (1 + 4 * ζ ^ 2 + 4 * ζ ^ 4 * (ψ₁ + ψ₂) ^ 2) ≤ ξ.im) {ν : ℂ × ℂ}
    (hν : ν ∈ rfSet[ψ₁, ψ₂, ξ]) (hfix : rfMap[ψ₁, ψ₂, ξ, ζ] ν = ν) (n : ℕ) :
    dist ν ((rfMap[ψ₁, ψ₂, ξ, ζ])^[n] 0) ≤ (1 / 2) ^ n * (ψ₁ + ψ₂) := by
  have hη0 : 0 < ξ.im := one_pos.trans_le hξ
  induction n with
  | zero =>
    rw [pow_zero, one_mul, Function.iterate_zero_apply, dist_zero_right, Prod.norm_def]
    refine max_le (hν.2.1.trans ((div_le_self h₁ hξ).trans ?_))
      (hν.2.2.2.trans ((div_le_self h₂ hξ).trans ?_))
    exacts [le_add_of_nonneg_right h₂, le_add_of_nonneg_left h₁]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    conv_lhs => rw [← hfix]
    conv_rhs => rw [pow_succ', mul_assoc]
    refine (dist_randomFeature_map_le h₁ h₂ hξ hζ hM hν ?_).trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))
    exact (mapsTo_randomFeature h₁ h₂ hη0).iterate n (zero_mem_randomFeature h₁ h₂ hη0)

open Filter Topology in
/-- **The solution is holomorphic in `ξ` for `Im ξ` large** (Mei–Montanari, Definition 1 (i), on a
half plane): the Picard iterates are holomorphic and converge uniformly. -/
theorem exists_differentiableOn_randomFeatures_fixedPoint {ψ₁ ψ₂ : ℝ} (h₁ : 0 ≤ ψ₁)
    (h₂ : 0 ≤ ψ₂) (ζ : ℝ) :
    ∃ C : ℝ, ∃ ν : ℂ → ℂ × ℂ, DifferentiableOn ℂ ν {ξ | C < ξ.im} ∧ ∀ ξ : ℂ, C < ξ.im →
      (0 ≤ (ν ξ).1.im ∧ ‖(ν ξ).1‖ ≤ ψ₁ / ξ.im ∧ 0 ≤ (ν ξ).2.im ∧ ‖(ν ξ).2‖ ≤ ψ₂ / ξ.im) ∧
        (ν ξ).1 = ψ₁ / den[ξ, ζ]((ν ξ).1, (ν ξ).2) ∧
          (ν ξ).2 = ψ₂ / den[ξ, ζ]((ν ξ).2, (ν ξ).1) := by
  obtain ⟨C, h⟩ := exists_forall_existsUnique_randomFeatures_fixedPoint h₁ h₂ ζ
  set M : ℝ := 1 + 4 * ζ ^ 2 + 4 * ζ ^ 4 * (ψ₁ + ψ₂) ^ 2 with hM
  set C' : ℝ := max C (1 + 2 * ζ ^ 2 * (ψ₁ * ψ₂) + 2 * (ψ₁ + ψ₂) * M) with hC'
  have hsol : ∀ ξ : ℂ, ∃ p : ℂ × ℂ, C' < ξ.im → p ∈ rfSet[ψ₁, ψ₂, ξ] ∧
      p.1 = ψ₁ / den[ξ, ζ](p.1, p.2) ∧ p.2 = ψ₂ / den[ξ, ζ](p.2, p.1) := fun ξ => by
    by_cases hξ : C' < ξ.im
    · obtain ⟨p, hp, -⟩ := h ξ ((le_max_left _ _).trans_lt hξ)
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun h => absurd h hξ⟩
  choose ν hν using hsol
  refine ⟨C', ν, ?_, hν⟩
  have hbig (ξ : ℂ) (hξ : C' < ξ.im) : 1 ≤ ξ.im ∧ 2 * ζ ^ 2 * (ψ₁ * ψ₂) ≤ ξ.im ∧
      2 * (ψ₁ + ψ₂) * M ≤ ξ.im := by
    have hA : 0 ≤ 2 * ζ ^ 2 * (ψ₁ * ψ₂) := by positivity
    have hB : 0 ≤ 2 * (ψ₁ + ψ₂) * M := by positivity
    have := (le_max_right _ _).trans_lt hξ
    exact ⟨by linarith, by linarith, by linarith⟩
  refine TendstoLocallyUniformlyOn.differentiableOn
    (F := fun n ξ => (rfMap[ψ₁, ψ₂, ξ, ζ])^[n] 0) (φ := atTop)
    (TendstoUniformlyOn.tendstoLocallyUniformlyOn (Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_))
    (.of_forall fun n => differentiableOn_randomFeature_iterate h₁ h₂
      (fun ξ hξ => ⟨(hbig ξ hξ).1, (hbig ξ hξ).2.1⟩) n)
    (isOpen_lt continuous_const continuous_im)
  have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * (ψ₁ + ψ₂)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).mul_const (ψ₁ + ψ₂)
  filter_upwards [hlim.eventually_lt_const hε] with n hn ξ hξ
  obtain ⟨hη1, hζ, hM'⟩ := hbig ξ hξ
  exact (dist_randomFeature_iterate_le h₁ h₂ hη1 hζ hM' (hν ξ hξ).1
    (Prod.ext (hν ξ hξ).2.1.symm (hν ξ hξ).2.2.symm) n).trans_lt hn

end Complex

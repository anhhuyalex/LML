/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import TauCeti.Analysis.Complex.Conformal.Vitali
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# The self-consistent equations of random features regression

The asymptotic prediction error of random features regression (S. Mei and A. Montanari) is an
explicit function of the solution `(ν₁, ν₂)` of
`ν₁ = ψ₁ / (-ξ - ν₂ - ζ² ν₂ / (1 - ζ² ν₁ ν₂))`,
`ν₂ = ψ₂ / (-ξ - ν₁ - ζ² ν₁ / (1 - ζ² ν₁ ν₂))`.
For `Im ξ` large there is exactly one solution in the closed upper half plane with
`‖νₖ‖ ≤ ψₖ / Im ξ`, by Banach's fixed point theorem. By Vitali's theorem it continues
analytically to a solution on the whole upper half plane.

## Main results

* `Complex.exists_forall_existsUnique_randomFeatures_fixedPoint`: existence and uniqueness.
* `Complex.exists_analytic_randomFeatures_fixedPoint`: a holomorphic solution on the upper half
  plane, which is the only admissible one for `Im ξ` large.

## References

* S. Mei and A. Montanari, *The generalization error of random features regression: precise
  asymptotics and double descent curve*, 2019, arXiv:1908.05355, Definition 1.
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

/-- With `Im a`, `Im b ≥ 0` and `a`, `b` zero or off the real axis, `1 - ζ² a b ≠ 0`. -/
private theorem one_sub_sq_mul_mul_ne_zero {a b : ℂ} {ζ : ℝ} (ha : a = 0 ∨ 0 < a.im)
    (hb : 0 ≤ b.im) : 1 - (ζ : ℂ) ^ 2 * a * b ≠ 0 := by
  intro h
  rcases ha with rfl | ha
  · simp at h
  have h1 : (ζ : ℂ) ^ 2 * a * b = 1 := (sub_eq_zero.1 h).symm
  have hζ : (ζ : ℂ) ^ 2 ≠ 0 := fun h0 => by simp [h0] at h1
  have ha0 : a ≠ 0 := fun h0 => by simp [h0] at ha
  have hb' : b = ((ζ ^ 2)⁻¹ : ℝ) * a⁻¹ := by
    rw [eq_inv_of_mul_eq_one_right h1, mul_inv]
    push_cast
    rfl
  have hζ0 : ζ ≠ 0 := fun h0 => hζ (by simp [h0])
  rw [hb', im_ofReal_mul, inv_im] at hb
  exact hb.not_gt (mul_neg_of_pos_of_neg (by positivity)
    (div_neg_of_neg_of_pos (neg_neg_of_pos ha) (normSq_pos.2 ha0)))

/-- Every value of a component of the map at admissible arguments is `0` or in the open upper half
plane, with `‖·‖ ≤ ψ / Im ξ`. -/
private theorem randomFeature_value {ξ a b : ℂ} {ψ ζ : ℝ} (hψ : 0 ≤ ψ) (hξ : 0 < ξ.im)
    (ha : 0 ≤ a.im) (hb : 0 ≤ b.im) :
    ((ψ : ℂ) / den[ξ, ζ](a, b) = 0 ∨ 0 < ((ψ : ℂ) / den[ξ, ζ](a, b)).im) ∧
      ‖(ψ : ℂ) / den[ξ, ζ](a, b)‖ ≤ ψ / ξ.im ∧ den[ξ, ζ](a, b) ≠ 0 := by
  have h := randomFeature_step (ζ := ζ) hψ hξ ha hb
  have hd : den[ξ, ζ](a, b) ≠ 0 := norm_pos_iff.1 (hξ.trans_le h.2.2)
  refine ⟨?_, h.2.1, hd⟩
  rcases hψ.eq_or_lt with rfl | hψ0
  · simp
  have him := (im_randomFeatureDen_le (ξ := ξ) (ζ := ζ) ha hb).trans_lt (neg_neg_of_pos hξ)
  refine Or.inr ?_
  rw [div_im, ofReal_im, ofReal_re, zero_mul, zero_div, zero_sub, Left.neg_pos_iff]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hψ0 him) (normSq_pos.2 hd)

/-- The Picard iterates from `0` stay admissible, at every point of the upper half plane. -/
private theorem randomFeature_iterate_mem {ξ : ℂ} {ψ₁ ψ₂ ζ : ℝ} (h₁ : 0 ≤ ψ₁) (h₂ : 0 ≤ ψ₂)
    (hξ : 0 < ξ.im) (n : ℕ) :
    (((rfMap[ψ₁, ψ₂, ξ, ζ])^[n] 0).1 = 0 ∨ 0 < ((rfMap[ψ₁, ψ₂, ξ, ζ])^[n] 0).1.im) ∧
      (((rfMap[ψ₁, ψ₂, ξ, ζ])^[n] 0).2 = 0 ∨ 0 < ((rfMap[ψ₁, ψ₂, ξ, ζ])^[n] 0).2.im) ∧
        (rfMap[ψ₁, ψ₂, ξ, ζ])^[n] 0 ∈ rfSet[ψ₁, ψ₂, ξ] := by
  have nonneg {w : ℂ} (hw : w = 0 ∨ 0 < w.im) : 0 ≤ w.im := by
    rcases hw with rfl | hw
    exacts [le_rfl, hw.le]
  induction n with
  | zero => exact ⟨Or.inl rfl, Or.inl rfl, zero_mem_randomFeature h₁ h₂ hξ⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have k₁ := randomFeature_value (ζ := ζ) h₁ hξ (nonneg ih.1) (nonneg ih.2.1)
    have k₂ := randomFeature_value (ζ := ζ) h₂ hξ (nonneg ih.2.1) (nonneg ih.1)
    exact ⟨k₁.1, k₂.1, nonneg k₁.1, k₁.2.1, nonneg k₂.1, k₂.2.1⟩

/-- On the imaginary axis the iterates stay purely imaginary. -/
private theorem randomFeature_iterate_re {ξ : ℂ} {ψ₁ ψ₂ ζ : ℝ} (hξ : ξ.re = 0) (n : ℕ) :
    ((rfMap[ψ₁, ψ₂, ξ, ζ])^[n] 0).1.re = 0 ∧ ((rfMap[ψ₁, ψ₂, ξ, ζ])^[n] 0).2.re = 0 := by
  have step {ψ : ℝ} {a b : ℂ} (ha : a.re = 0) (hb : b.re = 0) :
      ((ψ : ℂ) / den[ξ, ζ](a, b)).re = 0 := by
    have hab : (1 - (ζ : ℂ) ^ 2 * a * b).im = 0 := by
      simp [← ofReal_pow, mul_im, mul_re, ha, hb]
    have hfrac : ((ζ : ℂ) ^ 2 * b / (1 - (ζ : ℂ) ^ 2 * a * b)).re = 0 := by
      rw [div_re, hab]
      simp [← ofReal_pow, mul_re, hb]
    have hd : (den[ξ, ζ](a, b)).re = 0 := by simp only [sub_re, neg_re, hξ, hb, hfrac]; simp
    rw [div_re, hd]
    simp
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨step ih.1 ih.2, step ih.2 ih.1⟩

/-- A component of the map is holomorphic along holomorphic admissible arguments. -/
private theorem differentiableOn_randomFeature_step {ψ ζ : ℝ} (hψ : 0 ≤ ψ) {a b : ℂ → ℂ}
    (ha : DifferentiableOn ℂ a {ξ | 0 < ξ.im}) (hb : DifferentiableOn ℂ b {ξ | 0 < ξ.im})
    (hab : ∀ ξ : ℂ, 0 < ξ.im → (a ξ = 0 ∨ 0 < (a ξ).im) ∧ 0 ≤ (a ξ).im ∧ 0 ≤ (b ξ).im) :
    DifferentiableOn ℂ (fun ξ => (ψ : ℂ) / den[ξ, ζ](a ξ, b ξ)) {ξ | 0 < ξ.im} := by
  refine (differentiableOn_const _).div
    ((differentiableOn_id.neg.sub hb).sub
      (((differentiableOn_const _).mul hb).div ((differentiableOn_const _).sub
        (((differentiableOn_const _).mul ha).mul hb)) fun ξ hξ =>
          one_sub_sq_mul_mul_ne_zero (hab ξ hξ).1 (hab ξ hξ).2.2)) fun ξ hξ => ?_
  exact (randomFeature_value (ζ := ζ) hψ hξ (hab ξ hξ).2.1 (hab ξ hξ).2.2).2.2

/-- The Picard iterates are holomorphic on the upper half plane. -/
private theorem differentiableOn_randomFeature_iterate {ψ₁ ψ₂ ζ : ℝ} (h₁ : 0 ≤ ψ₁)
    (h₂ : 0 ≤ ψ₂) (n : ℕ) :
    DifferentiableOn ℂ (fun ξ => (rfMap[ψ₁, ψ₂, ξ, ζ])^[n] 0) {ξ | 0 < ξ.im} := by
  induction n with
  | zero => exact differentiableOn_const 0
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    have m (ξ : ℂ) (hξ : 0 < ξ.im) := randomFeature_iterate_mem (ζ := ζ) h₁ h₂ hξ n
    exact (differentiableOn_randomFeature_step h₁ ih.fst ih.snd fun ξ hξ =>
      ⟨(m ξ hξ).1, (m ξ hξ).2.2.1, (m ξ hξ).2.2.2.2.1⟩).prodMk
      (differentiableOn_randomFeature_step h₂ ih.snd ih.fst fun ξ hξ =>
        ⟨(m ξ hξ).2.1, (m ξ hξ).2.2.2.2.1, (m ξ hξ).2.2.1⟩)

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
    exact (dist_randomFeature_map_le h₁ h₂ hξ hζ hM hν
      (randomFeature_iterate_mem h₁ h₂ hη0 n).2.2).trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))

open Filter Topology in
/-- The iterates are locally bounded on the upper half plane. -/
private theorem isLocallyBoundedOn_randomFeature_iterate {ψ₁ ψ₂ ζ : ℝ} (h₁ : 0 ≤ ψ₁)
    (h₂ : 0 ≤ ψ₂) :
    TauCeti.IsLocallyBoundedOn (fun n ξ => (rfMap[ψ₁, ψ₂, ξ, ζ])^[n] 0) {ξ | 0 < ξ.im} := by
  refine TauCeti.isLocallyBoundedOn_def.2 fun K hK hKc => ?_
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun _ z hz => hz.elim⟩
  obtain ⟨z₀, hz₀, hmin⟩ := hKc.exists_isMinOn hne continuous_im.continuousOn
  have h0 : 0 < z₀.im := hK hz₀
  refine ⟨(ψ₁ + ψ₂) / z₀.im, fun n z hz => ?_⟩
  have m := (randomFeature_iterate_mem (ζ := ζ) h₁ h₂ (hK hz) n).2.2
  rw [Prod.norm_def]
  refine max_le (m.2.1.trans ?_) (m.2.2.2.trans ?_)
  · exact div_le_div₀ (add_nonneg h₁ h₂) (le_add_of_nonneg_right h₂) h0 (hmin hz)
  · exact div_le_div₀ (add_nonneg h₁ h₂) (le_add_of_nonneg_left h₁) h0 (hmin hz)

/-- An equation of the system which holds for `Im ξ` large, along holomorphic arguments, holds on
the whole upper half plane, by the identity theorem. -/
private theorem eq_randomFeature_of_eventually {ψ ζ C : ℝ} (hψ : 0 ≤ ψ) (hC : 0 ≤ C)
    {a b : ℂ → ℂ} (ha : DifferentiableOn ℂ a {ξ | 0 < ξ.im})
    (hb : DifferentiableOn ℂ b {ξ | 0 < ξ.im})
    (hab : ∀ ξ : ℂ, 0 < ξ.im → 0 ≤ (a ξ).im ∧ 0 ≤ (b ξ).im)
    (heq : ∀ ξ : ℂ, C < ξ.im → a ξ = ψ / den[ξ, ζ](a ξ, b ξ)) {ξ : ℂ} (hξ : 0 < ξ.im) :
    a ξ = ψ / den[ξ, ζ](a ξ, b ξ) := by
  have hΩ : IsOpen {ξ : ℂ | 0 < ξ.im} := isOpen_lt continuous_const continuous_im
  set P : ℂ → ℂ := fun ξ => a ξ * ((-ξ - b ξ) * (1 - (ζ : ℂ) ^ 2 * a ξ * b ξ) -
    (ζ : ℂ) ^ 2 * b ξ) - ψ * (1 - (ζ : ℂ) ^ 2 * a ξ * b ξ) with hP
  have hPd : DifferentiableOn ℂ P {ξ | 0 < ξ.im} := by
    have h1 := (differentiableOn_const (1 : ℂ)).fun_sub
      (((differentiableOn_const ((ζ : ℂ) ^ 2)).fun_mul ha).fun_mul hb)
    exact (ha.fun_mul (((differentiableOn_id.fun_neg.fun_sub hb).fun_mul h1).fun_sub
      ((differentiableOn_const _).fun_mul hb))).fun_sub ((differentiableOn_const _).fun_mul h1)
  have hzero : ∀ w : ℂ, C < w.im → P w = 0 := fun w hw => by
    have hw0 : 0 < w.im := hC.trans_lt hw
    have v := randomFeature_value (ζ := ζ) hψ hw0 (hab w hw0).1 (hab w hw0).2
    have h1 := one_sub_sq_mul_mul_ne_zero (ζ := ζ) ((heq w hw).symm ▸ v.1) (hab w hw0).2
    have h2 := (eq_div_iff v.2.2).1 (heq w hw)
    have h3 : (ζ : ℂ) ^ 2 * b w / (1 - (ζ : ℂ) ^ 2 * a w * b w) *
        (1 - (ζ : ℂ) ^ 2 * a w * b w) = (ζ : ℂ) ^ 2 * b w := div_mul_cancel₀ _ h1
    simp only [hP]
    linear_combination (1 - (ζ : ℂ) ^ 2 * a w * b w) * h2 + a w * h3
  set z₀ : ℂ := ((C + 1 : ℝ) : ℂ) * I with hz₀
  have hz₀C : C < z₀.im := by simp [hz₀]
  have hP0 : P ξ = 0 := by
    refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (DifferentiableOn.analyticOnNhd hPd hΩ)
      (convex_halfSpace_im_gt 0).isPreconnected (hC.trans_lt hz₀C) ?_ hξ
    filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hz₀C] with w hw
    exact hzero w hw
  have h1 : 1 - (ζ : ℂ) ^ 2 * a ξ * b ξ ≠ 0 := fun h => by
    simp only [hP, h, mul_zero, zero_sub, sub_zero] at hP0
    exact one_ne_zero (α := ℂ) (by linear_combination -hP0 + h)
  rw [eq_div_iff (randomFeature_value (ζ := ζ) hψ hξ (hab ξ hξ).1 (hab ξ hξ).2).2.2]
  have h3 : (ζ : ℂ) ^ 2 * b ξ / (1 - (ζ : ℂ) ^ 2 * a ξ * b ξ) *
      (1 - (ζ : ℂ) ^ 2 * a ξ * b ξ) = (ζ : ℂ) ^ 2 * b ξ := div_mul_cancel₀ _ h1
  refine mul_right_cancel₀ h1 ?_
  simp only [hP] at hP0
  linear_combination hP0 - a ξ * h3

open Filter Topology in
/-- The iterates converge on the whole upper half plane to a holomorphic limit, which is the
solution for `Im ξ` large. -/
private theorem exists_limit_randomFeature_iterate {ψ₁ ψ₂ : ℝ} (h₁ : 0 ≤ ψ₁) (h₂ : 0 ≤ ψ₂)
    (ζ : ℝ) : ∃ ν : ℂ → ℂ × ℂ, DifferentiableOn ℂ ν {ξ | 0 < ξ.im} ∧
      (∀ ξ : ℂ, 0 < ξ.im →
        Tendsto (fun n => (rfMap[ψ₁, ψ₂, ξ, ζ])^[n] 0) atTop (𝓝 (ν ξ))) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℂ, C < ξ.im → rfMap[ψ₁, ψ₂, ξ, ζ] (ν ξ) = ν ξ ∧
        ∀ p : ℂ × ℂ, p ∈ rfSet[ψ₁, ψ₂, ξ] → rfMap[ψ₁, ψ₂, ξ, ζ] p = p → p = ν ξ := by
  set M : ℝ := 1 + 4 * ζ ^ 2 + 4 * ζ ^ 4 * (ψ₁ + ψ₂) ^ 2 with hM
  set C : ℝ := 1 + 2 * ζ ^ 2 * (ψ₁ * ψ₂) + 2 * (ψ₁ + ψ₂) * M with hC
  have hA : 0 ≤ 2 * ζ ^ 2 * (ψ₁ * ψ₂) := by positivity
  have hB : 0 ≤ 2 * (ψ₁ + ψ₂) * M := by positivity
  have hC0 : 0 ≤ C := by linarith
  have hconv (ξ : ℂ) (hξ : C < ξ.im) (p : ℂ × ℂ) (hp : p ∈ rfSet[ψ₁, ψ₂, ξ])
      (hfix : rfMap[ψ₁, ψ₂, ξ, ζ] p = p) :
      Tendsto (fun n => (rfMap[ψ₁, ψ₂, ξ, ζ])^[n] 0) atTop (𝓝 p) := by
    have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * (ψ₁ + ψ₂)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).mul_const (ψ₁ + ψ₂)
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hlim)
    rw [dist_comm]
    exact dist_randomFeature_iterate_le h₁ h₂ (by linarith) (by linarith) (by rw [← hM]; linarith)
      hp hfix n
  obtain ⟨C₀, h⟩ := exists_forall_existsUnique_randomFeatures_fixedPoint h₁ h₂ ζ
  have hex (ξ : ℂ) (hξ : max C₀ C < ξ.im) : ∃ p : ℂ × ℂ,
      Tendsto (fun n => (rfMap[ψ₁, ψ₂, ξ, ζ])^[n] 0) atTop (𝓝 p) := by
    obtain ⟨p, hp, -⟩ := h ξ ((le_max_left _ _).trans_lt hξ)
    exact ⟨p, hconv ξ ((le_max_right _ _).trans_lt hξ) p hp.1
      (Prod.ext hp.2.1.symm hp.2.2.symm)⟩
  set z₀ : ℂ := ((max C₀ C + 1 : ℝ) : ℂ) * I with hz₀
  have hz₀A : max C₀ C < z₀.im := by simp [hz₀]
  have hm0 : 0 ≤ max C₀ C := hC0.trans (le_max_right _ _)
  have hopen : IsOpen {ξ : ℂ | max C₀ C < ξ.im} := isOpen_lt continuous_const continuous_im
  obtain ⟨ν, hν, hlu⟩ := TauCeti.vitali (A := {ξ : ℂ | max C₀ C < ξ.im})
    (isOpen_lt continuous_const continuous_im) (convex_halfSpace_im_gt 0).isPreconnected
    (differentiableOn_randomFeature_iterate (ζ := ζ) h₁ h₂)
    (isLocallyBoundedOn_randomFeature_iterate h₁ h₂) (fun ξ hξ => hm0.trans_lt hξ) (z₀ := z₀)
    (hm0.trans_lt hz₀A)
    (accPt_principal_iff_nhdsWithin.2 <| by
      rw [sdiff_eq, nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hz₀A))]
      exact inferInstanceAs (𝓝[≠] z₀).NeBot) hex
  have huniq (ξ : ℂ) (hξ : max C₀ C < ξ.im) (p : ℂ × ℂ) (hp : p ∈ rfSet[ψ₁, ψ₂, ξ])
      (hfix : rfMap[ψ₁, ψ₂, ξ, ζ] p = p) : p = ν ξ :=
    tendsto_nhds_unique (hconv ξ ((le_max_right _ _).trans_lt hξ) p hp hfix)
      (hlu.tendsto_at (show 0 < ξ.im from hm0.trans_lt hξ))
  refine ⟨ν, hν, fun ξ hξ => hlu.tendsto_at hξ, max C₀ C, hm0, fun ξ hξ => ⟨?_, huniq ξ hξ⟩⟩
  obtain ⟨p, hp, -⟩ := h ξ ((le_max_left _ _).trans_lt hξ)
  have hpfix : rfMap[ψ₁, ψ₂, ξ, ζ] p = p := Prod.ext hp.2.1.symm hp.2.2.symm
  rw [← huniq ξ hξ p hp.1 hpfix]
  exact hpfix

open Filter Topology in
/-- **The solution of the random features equations on the upper half plane** (Mei–Montanari,
Definition 1): there is a solution holomorphic on `Im ξ > 0`, with `Im νₖ ≥ 0` and
`‖νₖ‖ ≤ ψₖ / Im ξ`, and for `Im ξ` large it is the only admissible one. On the imaginary axis it
is purely imaginary, so that `χ = ν₁ ν₂` in the risk formula is real. -/
theorem exists_analytic_randomFeatures_fixedPoint {ψ₁ ψ₂ : ℝ} (h₁ : 0 ≤ ψ₁) (h₂ : 0 ≤ ψ₂)
    (ζ : ℝ) :
    ∃ ν : ℂ → ℂ × ℂ, DifferentiableOn ℂ ν {ξ | 0 < ξ.im} ∧
      (∀ ξ : ℂ, 0 < ξ.im →
        (0 ≤ (ν ξ).1.im ∧ ‖(ν ξ).1‖ ≤ ψ₁ / ξ.im ∧ 0 ≤ (ν ξ).2.im ∧ ‖(ν ξ).2‖ ≤ ψ₂ / ξ.im) ∧
          (ν ξ).1 = ψ₁ / den[ξ, ζ]((ν ξ).1, (ν ξ).2) ∧
            (ν ξ).2 = ψ₂ / den[ξ, ζ]((ν ξ).2, (ν ξ).1)) ∧
      (∀ ξ : ℂ, 0 < ξ.im → ξ.re = 0 → (ν ξ).1.re = 0 ∧ (ν ξ).2.re = 0) ∧
      ∃ C : ℝ, ∀ ξ : ℂ, C < ξ.im → ∀ p : ℂ × ℂ,
        (0 ≤ p.1.im ∧ ‖p.1‖ ≤ ψ₁ / ξ.im ∧ 0 ≤ p.2.im ∧ ‖p.2‖ ≤ ψ₂ / ξ.im) →
          p.1 = ψ₁ / den[ξ, ζ](p.1, p.2) → p.2 = ψ₂ / den[ξ, ζ](p.2, p.1) → p = ν ξ := by
  obtain ⟨ν, hν, hlim, C, hC0, huniq⟩ := exists_limit_randomFeature_iterate h₁ h₂ ζ
  have hΩ : IsOpen {ξ : ℂ | 0 < ξ.im} := isOpen_lt continuous_const continuous_im
  have hmem (ξ : ℂ) (hξ : 0 < ξ.im) : ν ξ ∈ rfSet[ψ₁, ψ₂, ξ] := by
    have hclosed : IsClosed rfSet[ψ₁, ψ₂, ξ] := by
      simp only [ofPred_and]
      exact (isClosed_le continuous_const (by fun_prop)).inter
        ((isClosed_le (by fun_prop) continuous_const).inter
          ((isClosed_le continuous_const (by fun_prop)).inter
            (isClosed_le (by fun_prop) continuous_const)))
    exact hclosed.mem_of_tendsto (hlim ξ hξ)
      (.of_forall fun n => (randomFeature_iterate_mem h₁ h₂ hξ n).2.2)
  have hre (ξ : ℂ) (hξ : 0 < ξ.im) (h0 : ξ.re = 0) : (ν ξ).1.re = 0 ∧ (ν ξ).2.re = 0 :=
    ⟨tendsto_nhds_unique ((continuous_re.comp continuous_fst).tendsto _ |>.comp (hlim ξ hξ))
        (tendsto_const_nhds.congr fun n => (randomFeature_iterate_re h0 n).1.symm),
      tendsto_nhds_unique ((continuous_re.comp continuous_snd).tendsto _ |>.comp (hlim ξ hξ))
        (tendsto_const_nhds.congr fun n => (randomFeature_iterate_re h0 n).2.symm)⟩
  refine ⟨ν, hν, fun ξ hξ => ⟨hmem ξ hξ, ?_⟩, hre,
    C, fun ξ hξ p hp e₁ e₂ => (huniq ξ hξ).2 p hp (Prod.ext e₁.symm e₂.symm)⟩
  have h₁' (ξ : ℂ) (hξ : C < ξ.im) : (ν ξ).1 = ψ₁ / den[ξ, ζ]((ν ξ).1, (ν ξ).2) :=
    (congrArg Prod.fst (huniq ξ hξ).1).symm
  have h₂' (ξ : ℂ) (hξ : C < ξ.im) : (ν ξ).2 = ψ₂ / den[ξ, ζ]((ν ξ).2, (ν ξ).1) :=
    (congrArg Prod.snd (huniq ξ hξ).1).symm
  exact ⟨eq_randomFeature_of_eventually h₁ hC0 hν.fst hν.snd
      (fun ξ hξ => ⟨(hmem ξ hξ).1, (hmem ξ hξ).2.2.1⟩) h₁' hξ,
    eq_randomFeature_of_eventually h₂ hC0 hν.snd hν.fst
      (fun ξ hξ => ⟨(hmem ξ hξ).2.2.1, (hmem ξ hξ).1⟩) h₂' hξ⟩

end Complex

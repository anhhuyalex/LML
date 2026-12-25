/-
Copyright (c) 2025 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Approximation.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Multivariate approximation (folklore construction, Theorem 2.1)

This file formalizes Theorem 2.1 and its supporting lemmas from Chapter 2 of the
deep learning theory notes:

1. Piecewise constant approximation of continuous functions (Lemma 2.1).
2. Rectangle indicator network construction (the gγ network).
3. The upper bound: for `n = ⌈1/δ⌉`, a ReLU network with two hidden layers of widths
   `4 * d * n ^ d` and `n ^ d` has L¹-error at most `2 * ε` on the unit cube. The notes state only
   that the number of nodes is `Ω(1/δᵈ)`; the explicit widths are read off from their construction.

## Main definitions

* `RectanglePartition d` : a δ-fine rectangle partition of a subset of ℝᵈ
* `piecewiseConstApprox` : piecewise constant function from Lemma 2.1
* `rectIndicatorNet` : the rectangle indicator network gγ

## Main results

* `exists_twoHiddenLayer_lintegral_eNorm_sub_le` : error at most `ε + η` for every `η > 0`
* `folkloreBound` : the approximation theorem of the notes, with error at most `2 * ε`

-/

variable {d : ℕ}

@[expose] public section

open MeasureTheory MeasureTheory.Measure Real Finset

namespace Approximation.Multivariate

/-! ### Rectangle partitions -/

/-- A half-open rectangle in ℝᵈ, given by its left endpoints and widths. -/
structure Rectangle (d : ℕ) where
  /-- Left endpoints of the rectangle in each coordinate. -/
  left : EuclideanSpace ℝ (Fin d)
  /-- Side lengths of the rectangle in each coordinate. -/
  width : EuclideanSpace ℝ (Fin d)
  width_pos : ∀ j, 0 < width j

/-- The set of points in a rectangle. -/
def Rectangle.toSet {d : ℕ} (R : Rectangle d) : Set (EuclideanSpace ℝ (Fin d)) :=
  { x | ∀ j, R.left j ≤ x j ∧ x j < R.left j + R.width j }

/-- The left corner of a rectangle lies in the rectangle. -/
lemma Rectangle.left_mem_toSet (R : Rectangle d) : R.left ∈ R.toSet :=
  fun j => ⟨le_rfl, lt_add_of_pos_right _ (R.width_pos j)⟩

/-- A rectangle is δ-fine if all side lengths are ≤ δ. -/
def Rectangle.isFine (R : Rectangle d) (δ : ℝ) : Prop :=
  ∀ j, R.width j ≤ δ

/-- A δ-fine rectangle partition of a set U: a finite collection of pairwise disjoint,
    δ-fine rectangles whose union is U (`cover` and `subset`). -/
structure RectanglePartition (d : ℕ) (U : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) where
  /-- The finite collection of rectangles forming the partition. -/
  rectangles : Finset (Rectangle d)
  cover      : ∀ x ∈ U, ∃ R ∈ rectangles, x ∈ R.toSet
  disjoint   : ∀ R₁ ∈ rectangles, ∀ R₂ ∈ rectangles, R₁ ≠ R₂ →
    R₁.toSet ∩ R₂.toSet = ∅
  subset     : ∀ R ∈ rectangles, R.toSet ⊆ U
  fine       : ∀ R ∈ rectangles, R.isFine δ

/-! ### Piecewise constant approximation (Lemma 2.1) -/

/-- Piecewise constant approximation h = ∑ᵢ g(xᵢ) · 1_{Rᵢ}, where xᵢ is the left corner of Rᵢ. -/
noncomputable def piecewiseConstApprox {U : Set (EuclideanSpace ℝ (Fin d))} {δ : ℝ}
    (g : (EuclideanSpace ℝ (Fin d)) → ℝ) (P : RectanglePartition d U δ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ R ∈ P.rectangles, g R.left * R.toSet.indicator (fun _ => (1 : ℝ)) x

/-- The defining formula of `piecewiseConstApprox`, for rewriting. -/
theorem piecewiseConstApprox_def {U : Set (EuclideanSpace ℝ (Fin d))} {δ : ℝ}
    (g : (EuclideanSpace ℝ (Fin d)) → ℝ) (P : RectanglePartition d U δ)
    (x : EuclideanSpace ℝ (Fin d)) :
    piecewiseConstApprox g P x =
      ∑ R ∈ P.rectangles, g R.left * R.toSet.indicator (fun _ => (1 : ℝ)) x := rfl

/-- On a rectangle of the partition, the piecewise constant approximation is the value of `g` at
the left corner. -/
lemma piecewiseConstApprox_eq {U : Set (EuclideanSpace ℝ (Fin d))} {δ : ℝ}
    (g : (EuclideanSpace ℝ (Fin d)) → ℝ) (P : RectanglePartition d U δ) {R : Rectangle d}
    (hR : R ∈ P.rectangles) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ R.toSet) :
    piecewiseConstApprox g P x = g R.left := by
  rw [piecewiseConstApprox_def, Finset.sum_eq_single_of_mem R hR, Set.indicator_of_mem hx, mul_one]
  intro R' hR' hne
  have hx' : x ∉ R'.toSet := fun hxR' =>
    Set.notMem_empty x (P.disjoint R hR R' hR' hne.symm ▸ ⟨hx, hxR'⟩)
  rw [Set.indicator_of_notMem hx', mul_zero]

/-- Lemma 2.1: if `g` varies by at most `ε` between points of `U` at sup-distance at most `δ`, then
the piecewise constant approximation on a `δ`-fine partition of `U` has error at most `ε` on `U`.
The notes assume the bound on the variation on all of ℝᵈ. -/
theorem piecewiseConstApprox_error {U : Set (EuclideanSpace ℝ (Fin d))} {δ ε : ℝ}
    (g : (EuclideanSpace ℝ (Fin d)) → ℝ) (P : RectanglePartition d U δ)
    (hω : ∀ x ∈ U, ∀ y ∈ U, (∀ j, |x j - y j| ≤ δ) → |g x - g y| ≤ ε) :
    ∀ x ∈ U, |piecewiseConstApprox g P x - g x| ≤ ε := by
  intro x hx
  obtain ⟨R, hR, hxR⟩ := P.cover x hx
  rw [piecewiseConstApprox_eq g P hR hxR]
  refine hω _ (P.subset R hR R.left_mem_toSet) x hx fun j => ?_
  have hw := P.fine R hR j
  rw [abs_le]
  constructor <;> linarith [(hxR j).1, (hxR j).2]

/-! ### Rectangle indicator network (gγ construction) -/

/-- The soft indicator for a single coordinate interval [a, b) at smoothing scale γ. -/
noncomputable def softStep (a b γ : ℝ) (z : ℝ) : ℝ :=
  NeuralNetwork.relu ((z - (a - γ)) / γ)
  - NeuralNetwork.relu ((z - a) / γ)
  - NeuralNetwork.relu ((z - b) / γ)
  + NeuralNetwork.relu ((z - (b + γ)) / γ)

/-- The defining formula of `softStep`, for rewriting. -/
theorem softStep_def (a b γ z : ℝ) :
    softStep a b γ z = NeuralNetwork.relu ((z - (a - γ)) / γ) - NeuralNetwork.relu ((z - a) / γ)
      - NeuralNetwork.relu ((z - b) / γ) + NeuralNetwork.relu ((z - (b + γ)) / γ) := rfl

/-- The rectangle indicator network gγ for rectangle R at smoothing scale γ. -/
noncomputable def rectIndicatorNet (R : Rectangle d) (γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  NeuralNetwork.relu (∑ j : Fin d, softStep (R.left j) (R.left j + R.width j) γ (x j) - (d - 1 : ℝ))

/-- The defining formula of `rectIndicatorNet`, for rewriting. -/
theorem rectIndicatorNet_def (R : Rectangle d) (γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rectIndicatorNet R γ x =
      NeuralNetwork.relu (∑ j : Fin d, softStep (R.left j) (R.left j + R.width j) γ (x j) - (d - 1 :
        ℝ)) := rfl

/-- If γ > 0 and a ≤ z < b, then the soft step function equals 1. -/
lemma softStep_eq_one {a b γ z : ℝ} (hγ : 0 < γ) (hz : a ≤ z ∧ z < b) : softStep a b γ z = 1 := by
  rcases hz with ⟨hle, hlt⟩
  dsimp [softStep, NeuralNetwork.relu]
  -- The four ReLU terms: analyze sign of each argument
  have hz_minus_a_nonneg : 0 ≤ z - a := by linarith
  have hz_minus_b_neg : z - b < 0 := by linarith
  have hz_minus_b_plus_γ_neg : z - (b + γ) < 0 := by linarith
  -- Nonnegativity/negativity of the divided terms
  have h_div1 : 0 ≤ (z - (a - γ)) / γ := div_nonneg (by linarith) hγ.le
  have h_div2 : 0 ≤ (z - a) / γ := div_nonneg hz_minus_a_nonneg hγ.le
  have h_div3 : (z - b) / γ < 0 := div_neg_of_neg_of_pos hz_minus_b_neg hγ
  have h_div4 : (z - (b + γ)) / γ < 0 := div_neg_of_neg_of_pos hz_minus_b_plus_γ_neg hγ
  -- Replace each max(z,0) by either z (when nonneg) or 0 (when negative)
  rw [max_eq_left h_div1, max_eq_left h_div2, max_eq_right h_div3.le, max_eq_right h_div4.le]
  -- Now it's a rational expression: (z-(a-γ))/γ - (z-a)/γ = 1
  field_simp [hγ.ne.symm]
  ring

/-- gγ = 1 inside R. -/
lemma rectIndicatorNet_one {R : Rectangle d} {γ : ℝ} (hγ : 0 < γ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ R.toSet) :
    rectIndicatorNet R γ x = 1 := by
  -- hx gives: for all j, R.left j ≤ x j < R.left j + R.width j
  dsimp [rectIndicatorNet]
  have h_softstep : ∀ j : Fin d, softStep (R.left j) (R.left j + R.width j) γ (x j) = 1 := by
    intro j
    -- hx j : R.left j ≤ x j ∧ x j < R.left j + R.width j
    exact softStep_eq_one hγ (hx j)
  -- Sum of softStep over all coordinates equals d
  have h_sum : (∑ j : Fin d, softStep (R.left j) (R.left j + R.width j) γ (x j)) = (d : ℝ) := by
    calc
      (∑ j : Fin d, softStep (R.left j) (R.left j + R.width j) γ (x j))
          = (∑ j : Fin d, (1 : ℝ)) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [h_softstep j]
      _ = (d : ℝ) := by simp
  rw [h_sum]
  -- Now: NeuralNetwork.relu ((d : ℝ) - (d - 1 : ℝ)) = 1
  dsimp [NeuralNetwork.relu]
  have h_sub : (d : ℝ) - (d - 1 : ℝ) = 1 := by
    ring
  rw [h_sub]
  norm_num

/-- If γ > 0, a ≤ b, and z is to the left of the γ-padded interval (z < a - γ)
    or to the right (z ≥ b + γ), then the soft step function equals 0. -/
lemma softStep_eq_zero {a b γ z : ℝ} (hγ : 0 < γ) (h_ab : a ≤ b) (hz : z < a - γ ∨ z ≥ b + γ) :
    softStep a b γ z = 0 := by
  rcases hz with (hz_lt | hz_ge)
  · -- Case: z < a - γ  (all four ReLU arguments are negative → all max = 0)
    dsimp [softStep, NeuralNetwork.relu]
    have h_div1 : (z - (a - γ)) / γ < 0 := div_neg_of_neg_of_pos (by linarith) hγ
    have h_div2 : (z - a) / γ < 0 := div_neg_of_neg_of_pos (by linarith) hγ
    have h_div3 : (z - b) / γ < 0 := div_neg_of_neg_of_pos (by linarith) hγ
    have h_div4 : (z - (b + γ)) / γ < 0 := div_neg_of_neg_of_pos (by linarith) hγ
    rw [max_eq_right h_div1.le, max_eq_right h_div2.le, max_eq_right h_div3.le,
      max_eq_right h_div4.le]
    norm_num
  · -- Case: z ≥ b + γ  (all four ReLU arguments are nonnegative → all max = argument)
    dsimp [softStep, NeuralNetwork.relu]
    have h_div1 : 0 ≤ (z - (a - γ)) / γ := div_nonneg (by linarith) hγ.le
    have h_div2 : 0 ≤ (z - a) / γ := div_nonneg (by linarith) hγ.le
    have h_div3 : 0 ≤ (z - b) / γ := div_nonneg (by linarith) hγ.le
    have h_div4 : 0 ≤ (z - (b + γ)) / γ := div_nonneg (by linarith) hγ.le
    rw [max_eq_left h_div1, max_eq_left h_div2, max_eq_left h_div3, max_eq_left h_div4]
    field_simp [hγ.ne.symm]
    ring_nf

/-- If γ > 0 and a ≤ b, the soft step function is bounded above by 1 for all z. -/
lemma softStep_le_one {a b γ z : ℝ} (hγ : 0 < γ) (h_ab : a ≤ b) : softStep a b γ z ≤ 1 := by
  dsimp [softStep, NeuralNetwork.relu]
  by_cases hz1 : z ≤ a - γ
  · -- Region I: z ≤ a-γ  → all terms ≤ 0 → softStep = 0 ≤ 1
    have h1 : (z - (a - γ)) / γ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hγ.le
    have h2 : (z - a) / γ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hγ.le
    have h3 : (z - b) / γ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hγ.le
    have h4 : (z - (b + γ)) / γ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hγ.le
    rw [max_eq_right h1, max_eq_right h2, max_eq_right h3, max_eq_right h4]
    norm_num
  · -- z > a-γ
    by_cases hz2 : z ≤ a
    · -- Region II: a-γ ≤ z ≤ a  → only first ReLU fires: softStep = (z-(a-γ))/γ ≤ 1
      have h1 : 0 ≤ (z - (a - γ)) / γ := div_nonneg (by linarith) hγ.le
      have h2 : (z - a) / γ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hγ.le
      have h3 : (z - b) / γ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hγ.le
      have h4 : (z - (b + γ)) / γ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hγ.le
      rw [max_eq_left h1, max_eq_right h2, max_eq_right h3, max_eq_right h4]
      field_simp [hγ.ne.symm]
      linarith
    · -- z > a
      by_cases hz3 : z ≤ b
      · -- Region III: a ≤ z ≤ b  → first two ReLUs fire: softStep = 1
        have h1 : 0 ≤ (z - (a - γ)) / γ := div_nonneg (by linarith) hγ.le
        have h2 : 0 ≤ (z - a) / γ := div_nonneg (by linarith) hγ.le
        have h3 : (z - b) / γ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hγ.le
        have h4 : (z - (b + γ)) / γ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hγ.le
        rw [max_eq_left h1, max_eq_left h2, max_eq_right h3, max_eq_right h4]
        field_simp [hγ.ne.symm]
        ring_nf
        exact le_refl γ
      · -- z > b
        by_cases hz4 : z ≤ b + γ
        · -- Region IV: b ≤ z ≤ b+γ  → first three ReLUs fire: softStep = 1 - (z-b)/γ ≤ 1
          have h1 : 0 ≤ (z - (a - γ)) / γ := div_nonneg (by linarith) hγ.le
          have h2 : 0 ≤ (z - a) / γ := div_nonneg (by linarith) hγ.le
          have h3 : 0 ≤ (z - b) / γ := div_nonneg (by linarith) hγ.le
          have h4 : (z - (b + γ)) / γ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hγ.le
          rw [max_eq_left h1, max_eq_left h2, max_eq_left h3, max_eq_right h4]
          field_simp [hγ.ne.symm]
          linarith
        · -- Region V: z ≥ b+γ  → all four ReLUs fire: softStep = 0 ≤ 1
          have h1 : 0 ≤ (z - (a - γ)) / γ := div_nonneg (by linarith) hγ.le
          have h2 : 0 ≤ (z - a) / γ := div_nonneg (by linarith) hγ.le
          have h3 : 0 ≤ (z - b) / γ := div_nonneg (by linarith) hγ.le
          have h4 : 0 ≤ (z - (b + γ)) / γ := div_nonneg (by linarith) hγ.le
          rw [max_eq_left h1, max_eq_left h2, max_eq_left h3, max_eq_left h4]
          field_simp [hγ.ne.symm]
          ring_nf
          exact hγ.le

/-- gγ = 0 outside the γ-padded rectangle. -/
lemma rectIndicatorNet_zero {R : Rectangle d} {γ : ℝ} (hγ : 0 < γ)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∃ j, x j < R.left j - γ ∨ x j ≥ R.left j + R.width j + γ) :
    rectIndicatorNet R γ x = 0 := by
  obtain ⟨j, hj⟩ := hx
  have hab (k : Fin d) : R.left k ≤ R.left k + R.width k := by linarith [R.width_pos k]
  -- One soft step vanishes and the others are at most `1`, so the sum is at most `d - 1`.
  have hsum : ∑ k, softStep (R.left k) (R.left k + R.width k) γ (x k) ≤ d - 1 :=
    calc
      ∑ k, softStep (R.left k) (R.left k + R.width k) γ (x k) ≤ ∑ k, if k = j then 0 else 1 := by
        refine Finset.sum_le_sum fun k _ => ?_
        split_ifs with hk
        · exact (hk ▸ softStep_eq_zero hγ (hab j) hj).le
        · exact softStep_le_one hγ (hab k)
      _ = (d : ℝ) - 1 := by
        have h := Finset.sum_erase_eq_sub (f := fun _ : Fin d => (1 : ℝ)) (Finset.mem_univ j)
        simp_all [Finset.sum_ite, Finset.filter_ne']
  rw [rectIndicatorNet_def, NeuralNetwork.relu_def]
  exact max_eq_right (sub_nonpos.2 hsum)

lemma rectIndicatorNet_nonneg {R : Rectangle d} {γ : ℝ} (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ rectIndicatorNet R γ x := by
  dsimp [rectIndicatorNet, NeuralNetwork.relu]
  exact le_max_right _ _

lemma rectIndicatorNet_le_one {R : Rectangle d} {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    rectIndicatorNet R γ x ≤ 1 := by
  dsimp [rectIndicatorNet, NeuralNetwork.relu]
  have h_sum :
      (∑ j : Fin d, softStep (R.left j) (R.left j + R.width j) γ (x j)) ≤
        (d : ℝ) := by
    calc
      (∑ j : Fin d, softStep (R.left j) (R.left j + R.width j) γ (x j))
          ≤ (∑ j : Fin d, (1 : ℝ)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have h_ab : R.left j ≤ R.left j + R.width j := by
              have := R.width_pos j
              linarith
            exact softStep_le_one hγ h_ab
      _ = (d : ℝ) := by simp
  have h_arg :
      (∑ j : Fin d, softStep (R.left j) (R.left j + R.width j) γ (x j))
        - (d - 1 : ℝ) ≤ 1 := by
    linarith
  exact max_le h_arg zero_le_one

-- A half-open rectangle in ℝᵈ is measurable (finite intersection of half-open intervals)
private lemma measurableSet_half_open_rectangle (l w : Fin d → ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ∀ j, l j ≤ x j ∧ x j < l j + w j} := by
  have h_proj_measurable (j : Fin d) : Measurable (fun x : EuclideanSpace ℝ (Fin d) => x j) := by
    have : (fun x : EuclideanSpace ℝ (Fin d) => x j) =
        (fun f : Fin d → ℝ => f j) ∘ (@WithLp.ofLp 2 (Fin d → ℝ)) := rfl
    rw [this]
    exact (measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _)
  have : {x | ∀ j, l j ≤ x j ∧ x j < l j + w j} = ⋂ j : Fin d,
      {x : EuclideanSpace ℝ (Fin d) | l j ≤ x j} ∩
      {x : EuclideanSpace ℝ (Fin d) | x j < l j + w j} := by
    ext x; simp
  rw [this]
  refine MeasurableSet.iInter fun j => ?_
  refine (measurableSet_le (measurable_const) (h_proj_measurable j)).inter ?_
  exact measurableSet_lt (h_proj_measurable j) measurable_const

-- Volume of a half-open rectangle in ℝᵈ: {x | ∀ j, l j ≤ x j < l j + w j}
private lemma volume_half_open_rectangle_eq_prod (l w : Fin d → ℝ) (hw_pos : ∀ j, 0 < w j) :
    volume.real {x : EuclideanSpace ℝ (Fin d) | ∀ j, l j ≤ x j ∧ x j < l j + w j} = ∏ j, w j := by
  have h_eq : {x | ∀ j, l j ≤ x j ∧ x j < l j + w j} =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' (Set.pi Set.univ (fun j => Set.Ico (l j) (l j + w j))) := by
    ext x; simp
  have h_meas : MeasurableSet (Set.pi Set.univ (fun j => Set.Ico (l j) (l j + w j))) :=
    MeasurableSet.pi Set.countable_univ (fun i _ => measurableSet_Ico)
  rw [h_eq]
  change (volume ((@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
      (Set.pi Set.univ (fun j => Set.Ico (l j) (l j + w j))))).toReal = ∏ j, w j
  rw [(PiLp.volume_preserving_ofLp (ι := Fin d)).measure_preimage h_meas.nullMeasurableSet]
  have h_le : ∀ j, l j ≤ l j + w j := by
    intro j; linarith [hw_pos j]
  rw [volume_pi_Ico_toReal h_le]
  apply Finset.prod_congr rfl
  intro j _
  ring

/-- `rectIndicatorNet` is continuous. -/
lemma rectIndicatorNet_continuous {R : Rectangle d} {γ : ℝ} :
    Continuous (rectIndicatorNet R γ) := by
  have hstep (a b : ℝ) : Continuous (softStep a b γ) := by
    have hterm (c : ℝ) : Continuous fun z : ℝ => NeuralNetwork.relu ((z - c) / γ) :=
      NeuralNetwork.continuous_relu.comp (by fun_prop)
    simp only [funext (softStep_def a b γ)]
    exact (((hterm _).sub (hterm _)).sub (hterm _)).add (hterm _)
  simp only [funext (rectIndicatorNet_def _ _)]
  exact NeuralNetwork.continuous_relu.comp ((continuous_finsetSum _ fun j _ =>
    (hstep _ _).comp (by fun_prop)).sub continuous_const)

-- Pointwise bound: |gγ - 1_R| ≤ 1_S - 1_R when R ⊆ S and gγ = 0 outside S
private lemma rectIndicatorNet_pointwise_bound {R : Rectangle d} {γ : ℝ} (hγ : 0 < γ)
    (S : Set (EuclideanSpace ℝ (Fin d))) (h_sub : R.toSet ⊆ S)
    (h_zero_outside : ∀ x, x ∉ S → rectIndicatorNet R γ x = 0) (x : EuclideanSpace ℝ (Fin d)) :
    |rectIndicatorNet R γ x - R.toSet.indicator (fun _ => (1 : ℝ)) x| ≤
    (S.indicator (fun _ => (1 : ℝ)) x : ℝ) - (R.toSet.indicator (fun _ => (1 : ℝ)) x : ℝ) := by
  by_cases hxS : x ∈ S
  · by_cases hxR : x ∈ R.toSet
    · -- x ∈ R ⊆ S: both sides = 0
      have h_rect_eq_one : rectIndicatorNet R γ x = 1 := rectIndicatorNet_one hγ hxR
      have h_ind_R : R.toSet.indicator (fun _ => (1 : ℝ)) x = (1 : ℝ) :=
        Set.indicator_of_mem hxR _
      have h_ind_S : S.indicator (fun _ => (1 : ℝ)) x = (1 : ℝ) :=
        Set.indicator_of_mem (h_sub hxR) _
      rw [h_rect_eq_one, h_ind_R, h_ind_S]
      simp
    · -- x ∈ S \ R: 0 ≤ gγ ≤ 1, so |gγ| ≤ 1 = 1_S - 1_R
      have h_ind_R : R.toSet.indicator (fun _ => (1 : ℝ)) x = (0 : ℝ) :=
        Set.indicator_of_notMem hxR _
      have h_ind_S : S.indicator (fun _ => (1 : ℝ)) x = (1 : ℝ) := Set.indicator_of_mem hxS _
      have h_nonneg : 0 ≤ rectIndicatorNet R γ x := rectIndicatorNet_nonneg x
      have h_le_one : rectIndicatorNet R γ x ≤ 1 := rectIndicatorNet_le_one hγ x
      rw [h_ind_R, h_ind_S]
      simp only [sub_zero, ge_iff_le]
      rw [abs_of_nonneg h_nonneg]
      exact h_le_one
  · -- x ∉ S: both sides = 0
    have h_rect_eq_zero : rectIndicatorNet R γ x = 0 := h_zero_outside x hxS
    have h_ind_R : R.toSet.indicator (fun _ => (1 : ℝ)) x = (0 : ℝ) :=
      Set.indicator_of_notMem (fun hxR => hxS (h_sub hxR)) _
    have h_ind_S : S.indicator (fun _ => (1 : ℝ)) x = (0 : ℝ) := Set.indicator_of_notMem hxS _
    rw [h_rect_eq_zero, h_ind_R, h_ind_S]
    simp

-- Volume of a half-open rectangle in ℝᵈ is finite
private lemma volume_half_open_rectangle_ne_top (l w : Fin d → ℝ) :
    volume {x : EuclideanSpace ℝ (Fin d) | ∀ j, l j ≤ x j ∧ x j < l j + w j} ≠ ⊤ := by
  have h_eq : {x | ∀ j, l j ≤ x j ∧ x j < l j + w j} =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' (Set.pi Set.univ (fun j => Set.Ico (l j) (l j + w j))) := by
    ext x; simp
  have h_meas : MeasurableSet (Set.pi Set.univ (fun j => Set.Ico (l j) (l j + w j))) :=
    MeasurableSet.pi Set.countable_univ (fun i _ => measurableSet_Ico)
  rw [h_eq, (PiLp.volume_preserving_ofLp (ι := Fin d)).measure_preimage h_meas.nullMeasurableSet]
  have h_bdd : Bornology.IsBounded (Set.pi Set.univ (fun j => Set.Ico (l j) (l j + w j))) := by
    rw [Bornology.isBounded_pi]
    right; intro j; exact Metric.isBounded_Ico (l j) (l j + w j)
  exact h_bdd.measure_lt_top.ne

/-- The rectangle of a `Rectangle` is measurable. -/
lemma Rectangle.measurableSet_toSet (R : Rectangle d) : MeasurableSet R.toSet :=
  measurableSet_half_open_rectangle _ _

/-- The volume of a rectangle is the product of its widths. -/
lemma Rectangle.volume_real_toSet (R : Rectangle d) : volume.real R.toSet = ∏ j, R.width j :=
  volume_half_open_rectangle_eq_prod _ _ R.width_pos

/-- The indicator of a rectangle is integrable. -/
lemma Rectangle.integrable_indicator_toSet (R : Rectangle d) :
    Integrable (R.toSet.indicator fun _ => (1 : ℝ)) :=
  (integrable_indicator_iff R.measurableSet_toSet).2
    (integrableOn_const (volume_half_open_rectangle_ne_top _ _))

/-- The error between the network gγ and the indicator of `R` is at most the difference of the
indicators of a padded rectangle and of `R`. -/
private lemma exists_padded_rectangle (R : Rectangle d) {γ : ℝ} (hγ : 0 < γ) :
    ∃ S : Rectangle d, (∀ j, S.width j = R.width j + 2 * γ) ∧ ∀ x,
      |rectIndicatorNet R γ x - R.toSet.indicator (fun _ => (1 : ℝ)) x| ≤
        S.toSet.indicator (fun _ => (1 : ℝ)) x - R.toSet.indicator (fun _ => (1 : ℝ)) x := by
  refine ⟨⟨WithLp.toLp 2 fun j => R.left j - γ, WithLp.toLp 2 fun j => R.width j + 2 * γ,
    fun j => by have := R.width_pos j; dsimp; linarith⟩, fun j => rfl, fun x => ?_⟩
  refine rectIndicatorNet_pointwise_bound hγ _ (fun y hy => ?_) (fun y hy => ?_) x
  · exact fun j => ⟨by have := (hy j).1; dsimp; linarith, by have := (hy j).2; dsimp; linarith⟩
  · refine rectIndicatorNet_zero hγ ?_
    by_contra! h
    exact hy fun j => ⟨(h j).1, by have := (h j).2; dsimp; linarith⟩

/-- The error between the network gγ and the indicator of `R` is integrable on ℝᵈ. -/
lemma integrable_abs_rectIndicatorNet_sub_indicator (R : Rectangle d) {γ : ℝ} (hγ : 0 < γ) :
    Integrable fun x => |rectIndicatorNet R γ x - R.toSet.indicator (fun _ => (1 : ℝ)) x| := by
  obtain ⟨S, -, hS⟩ := exists_padded_rectangle R hγ
  refine (S.integrable_indicator_toSet.sub R.integrable_indicator_toSet).mono'
    (rectIndicatorNet_continuous.aestronglyMeasurable.sub
      R.integrable_indicator_toSet.aestronglyMeasurable).norm (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (abs_nonneg _)]
  exact hS x

/-- L¹ error between gγ and the indicator of R is O(γ). -/
lemma rectIndicatorNet_L1_error {R : Rectangle d} {γ : ℝ} (hγ : 0 < γ) :
    ∫ x, |rectIndicatorNet R γ x - R.toSet.indicator (fun _ => (1 : ℝ)) x| ≤
    (∏ j : Fin d, (R.width j + 2 * γ)) - ∏ j : Fin d, R.width j := by
  obtain ⟨S, hwidth, hS⟩ := exists_padded_rectangle R hγ
  have hint (Q : Rectangle d) : ∫ x, Q.toSet.indicator (fun _ => (1 : ℝ)) x = ∏ j, Q.width j :=
    (integral_indicator_one Q.measurableSet_toSet).trans Q.volume_real_toSet
  calc
    ∫ x, |rectIndicatorNet R γ x - R.toSet.indicator (fun _ => (1 : ℝ)) x| ≤
        ∫ x, (S.toSet.indicator (fun _ => (1 : ℝ)) x - R.toSet.indicator (fun _ => (1 : ℝ)) x) :=
        integral_mono (integrable_abs_rectIndicatorNet_sub_indicator R hγ)
          (S.integrable_indicator_toSet.sub R.integrable_indicator_toSet) hS
    _ = ∏ j, S.width j - ∏ j, R.width j := by
        rw [integral_sub S.integrable_indicator_toSet R.integrable_indicator_toSet, hint, hint]
    _ = (∏ j : Fin d, (R.width j + 2 * γ)) - ∏ j : Fin d, R.width j := by simp only [hwidth]

/-! ### Unit cube and partition construction -/

/-- The half-open unit cube [0,1)ᵈ in ℝᵈ. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j, (0 : ℝ) ≤ x j ∧ x j < 1}

/-- The unit cube is measurable. -/
lemma measurableSet_unitCube : MeasurableSet (unitCube d) := by
  dsimp [unitCube]
  have h_proj (j : Fin d) : Measurable (fun x : EuclideanSpace ℝ (Fin d) => x j) := by
    have : (fun x : EuclideanSpace ℝ (Fin d) => x j) =
        (fun f : Fin d → ℝ => f j) ∘ (@WithLp.ofLp 2 (Fin d → ℝ)) := rfl
    rw [this]
    exact (measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _)
  have : {x | ∀ j, (0 : ℝ) ≤ x j ∧ x j < 1} = ⋂ j : Fin d,
      {x : EuclideanSpace ℝ (Fin d) | (0 : ℝ) ≤ x j} ∩
      {x : EuclideanSpace ℝ (Fin d) | x j < 1} := by
    ext x; simp
  rw [this]
  refine MeasurableSet.iInter fun j => ?_
  refine (measurableSet_le measurable_const (h_proj j)).inter ?_
  exact measurableSet_lt (h_proj j) measurable_const

/-- Volume of the unit cube is 1: it is the half-open rectangle with left `0`, width `1`. -/
lemma volume_unitCube : volume.real (unitCube d) = 1 := by
  have key := volume_half_open_rectangle_eq_prod (d := d)
    (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => zero_lt_one)
  have h_eq : {x : EuclideanSpace ℝ (Fin d) |
      ∀ j, (fun _ => (0 : ℝ)) j ≤ x j ∧ x j < (fun _ => (0 : ℝ)) j + (fun _ => (1 : ℝ)) j}
      = unitCube d := by
    ext x; simp only [unitCube, Set.mem_ofPred_eq, zero_add]
  rw [h_eq] at key
  rw [key]; simp

/-- Membership in a cell of the grid with mesh `1 / n`, in terms of the integer part. -/
private lemma div_le_and_lt_iff_floor_eq {n : ℕ} (hn : 0 < n) (k : ℕ) (x : ℝ) :
    ((k : ℝ) / n ≤ x ∧ x < (k : ℝ) / n + 1 / n) ↔ 0 ≤ x ∧ ⌊n * x⌋₊ = k := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hiff (hx : 0 ≤ x) : ⌊n * x⌋₊ = k ↔ (k : ℝ) / n ≤ x ∧ x < (k : ℝ) / n + 1 / n := by
    have h₁ : (k : ℝ) / n ≤ x ↔ (k : ℝ) ≤ n * x := div_le_iff₀' hn'
    have h₂ : x < (k : ℝ) / n + 1 / n ↔ n * x < k + 1 := by rw [← add_div, lt_div_iff₀' hn']
    exact (Nat.floor_eq_iff (by positivity)).trans (and_congr h₁.symm h₂.symm)
  exact ⟨fun h => have hx := (by positivity : (0 : ℝ) ≤ k / n).trans h.1; ⟨hx, (hiff hx).2 h⟩,
    fun h => (hiff h.1).1 h.2⟩

/-- The grid with mesh `1 / n`, for `n = ⌈1/δ⌉`, is a δ-fine rectangle partition of the unit cube
into exactly `n ^ d` rectangles. -/
lemma exists_unitCube_partition {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : RectanglePartition d (unitCube d) δ, P.rectangles.card = ⌈1 / δ⌉₊ ^ d := by
  classical
  set n := ⌈1 / δ⌉₊ with hn_def
  have hn : 0 < n := Nat.ceil_pos.2 (by positivity)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hmesh : 1 / (n : ℝ) ≤ δ := by
    rw [div_le_iff₀ hn', ← div_le_iff₀' hδ]
    exact Nat.le_ceil _
  let rect (k : Fin d → Fin n) : Rectangle d :=
    { left := WithLp.toLp 2 fun j => ((k j : ℕ) : ℝ) / n
      width := WithLp.toLp 2 fun _ => 1 / (n : ℝ)
      width_pos := fun _ => one_div_pos.2 hn' }
  have hmem (k : Fin d → Fin n) (x : EuclideanSpace ℝ (Fin d)) :
      x ∈ (rect k).toSet ↔ ∀ j, 0 ≤ x j ∧ ⌊n * x j⌋₊ = k j :=
    forall_congr' fun j => div_le_and_lt_iff_floor_eq hn (k j) (x j)
  have hinj : Function.Injective rect := fun k l hkl => funext fun j => Fin.ext <|
    (((hmem k _).1 (rect k).left_mem_toSet j).2).symm.trans
      ((hmem l _).1 (hkl ▸ (rect k).left_mem_toSet) j).2
  refine ⟨⟨Finset.univ.image rect, fun x hx => ?_, ?_, ?_, ?_⟩, ?_⟩
  · have hlt (j : Fin d) : ⌊n * x j⌋₊ < n :=
      (Nat.floor_lt (mul_nonneg hn'.le (hx j).1)).2 (mul_lt_of_lt_one_right hn' (hx j).2)
    exact ⟨rect fun j => ⟨_, hlt j⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _),
      (hmem _ x).2 fun j => ⟨(hx j).1, rfl⟩⟩
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ hne
    refine Set.eq_empty_of_forall_notMem fun x hx => hne (congrArg rect ?_)
    exact funext fun j => Fin.ext <|
      (((hmem k x).1 hx.1 j).2).symm.trans ((hmem l x).1 hx.2 j).2
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨k, rfl⟩ x hx j
    obtain ⟨h₀, hk⟩ := (hmem k x).1 hx j
    refine ⟨h₀, lt_of_mul_lt_mul_left (a := (n : ℝ)) ?_ hn'.le⟩
    rw [mul_one]
    exact Nat.lt_of_floor_lt (hk ▸ (k j).isLt)
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨k, rfl⟩ j
    exact hmesh
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun]
    simp only [Fintype.card_fin]

/-! ### Representability of rectIndicatorNet as a two-hidden-layer network -/

/-- A soft step of one coordinate is a combination of four first-layer neurons. -/
private lemma softStep_eq_sum (a b γ : ℝ) (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    softStep a b γ (x j) = ∑ l : Fin 4, ![1, -1, -1, 1] l * NeuralNetwork.relu
      (∑ k, EuclideanSpace.single j γ⁻¹ k * x k + -![a - γ, a, b, b + γ] l / γ) := by
  have hin (c : ℝ) : ∑ k, EuclideanSpace.single j γ⁻¹ k * x k + -c / γ = (x j - c) / γ := by
    simp only [PiLp.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  simp only [hin, softStep_def, Fin.sum_univ_four, Matrix.cons_val]
  ring

/-- A linear combination of the networks gγ of finitely many rectangles is a two-hidden-layer ReLU
network. The first hidden layer has `4 * d` neurons for each rectangle and the second has one. -/
lemma sum_rectIndicatorNet_mem_FunctionClass {ι : Type*} [Fintype ι]
    (R : ι → Rectangle d) (γ : ℝ) (α : ι → ℝ) :
    (fun x => ∑ i : ι, α i * rectIndicatorNet (R i) γ x) ∈ TwoHiddenLayer.FunctionClass
      NeuralNetwork.relu d (4 * d * Fintype.card ι) (Fintype.card ι) := by
  classical
  have hcard : Fintype.card (ι × Fin d × Fin 4) = 4 * d * Fintype.card ι := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  rw [← hcard]
  convert TwoHiddenLayer.mem_FunctionClass_of_fintype NeuralNetwork.relu
    (fun p : ι × Fin d × Fin 4 => EuclideanSpace.single p.2.1 γ⁻¹)
    (fun p => -![(R p.1).left p.2.1 - γ, (R p.1).left p.2.1,
      (R p.1).left p.2.1 + (R p.1).width p.2.1,
      (R p.1).left p.2.1 + (R p.1).width p.2.1 + γ] p.2.2 / γ)
    (fun i p => if p.1 = i then ![1, -1, -1, 1] p.2.2 else 0) (fun _ => -(d - 1 : ℝ)) α
    using 5 with x i
  simp only [rectIndicatorNet_def, softStep_eq_sum, Fintype.sum_prod_type, sub_eq_add_neg]
  rw [Finset.sum_eq_single i (fun i' _ hne => by simp only [hne, ite_false, zero_mul,
    Finset.sum_const_zero]) fun h => absurd (Finset.mem_univ i) h]
  simp only [ite_true]

/-- The network gγ of one rectangle is a two-hidden-layer ReLU network with `4 * d` neurons in the
first hidden layer and one neuron in the second. -/
lemma rectIndicatorNet_mem_FunctionClass {R : Rectangle d} {γ : ℝ} :
    rectIndicatorNet R γ ∈ TwoHiddenLayer.FunctionClass NeuralNetwork.relu d (4 * d) 1 := by
  simpa using sum_rectIndicatorNet_mem_FunctionClass (fun _ : Unit => R) γ fun _ => 1

/-! ### Main theorem: multivariate folklore bound (Theorem 2.1) -/

/-- The padding `γ` can be chosen so small that the total error of the indicator networks is at
most `η`. -/
private lemma exists_pos_sum_mul_prod_sub_le (s : Finset (Rectangle d)) (α : Rectangle d → ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ γ, 0 < γ ∧ ∑ R ∈ s, α R * (∏ j, (R.width j + 2 * γ) - ∏ j, R.width j) ≤ η := by
  have hcont : Continuous fun γ : ℝ =>
      ∑ R ∈ s, α R * (∏ j, (R.width j + 2 * γ) - ∏ j, R.width j) := by fun_prop
  have hsmall := (hcont.tendsto 0).eventually_lt_const (u := η) (by simpa using hη)
  obtain ⟨γ, hγ, hpos⟩ :=
    ((hsmall.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  exact ⟨γ, hpos, hγ.le⟩

/-- **Multivariate approximation with explicit widths.** Let `g` vary by at most `ε` between points
of the unit cube at sup-distance at most `δ`, and let `n = ⌈1/δ⌉`. For every `η > 0` there is a ReLU
network with two hidden layers, of widths `4 * d * n ^ d` and `n ^ d`, whose L¹-distance to `g` on
the unit cube is at most `ε + η`. Nothing else is assumed on `g`, not even measurability: the
distance is a lower Lebesgue integral. -/
theorem exists_twoHiddenLayer_lintegral_eNorm_sub_le {δ ε η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hω : ∀ x ∈ unitCube d, ∀ y ∈ unitCube d, (∀ j, |x j - y j| ≤ δ) → |g x - g y| ≤ ε) :
    ∃ f ∈ TwoHiddenLayer.FunctionClass NeuralNetwork.relu d
        (4 * d * ⌈1 / δ⌉₊ ^ d) (⌈1 / δ⌉₊ ^ d),
      ∫⁻ x in unitCube d, ‖f x - g x‖ₑ ≤ ENNReal.ofReal (ε + η) := by
  obtain ⟨P, hP⟩ := exists_unitCube_partition (d := d) hδ
  obtain ⟨γ, hγ, hsum⟩ := exists_pos_sum_mul_prod_sub_le P.rectangles (fun R => |g R.left|) hη
  refine ⟨fun x => ∑ R ∈ P.rectangles, g R.left * rectIndicatorNet R γ x, ?_, ?_⟩
  · have h := sum_rectIndicatorNet_mem_FunctionClass (fun R : P.rectangles => R.val) γ
      fun R => g R.val.left
    rw [Fintype.card_coe, hP] at h
    convert h with x
    exact (Finset.sum_coe_sort P.rectangles fun R => g R.left * rectIndicatorNet R γ x).symm
  set G : EuclideanSpace ℝ (Fin d) → ℝ := fun x => ∑ R ∈ P.rectangles, |g R.left| *
    |rectIndicatorNet R γ x - R.toSet.indicator (fun _ => (1 : ℝ)) x| with hG
  have hGint : Integrable G := integrable_finsetSum _ fun R _ =>
    (integrable_abs_rectIndicatorNet_sub_indicator R hγ).const_mul _
  have hG0 (x) : 0 ≤ G x := Finset.sum_nonneg fun R _ => by positivity
  have hGη : ∫ x in unitCube d, G x ≤ η := by
    refine (setIntegral_le_integral hGint (ae_of_all _ hG0)).trans (le_trans ?_ hsum)
    rw [integral_finsetSum _ fun R _ =>
      (integrable_abs_rectIndicatorNet_sub_indicator R hγ).const_mul _]
    refine Finset.sum_le_sum fun R _ => ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (rectIndicatorNet_L1_error hγ) (abs_nonneg _)
  have hpoint (x) (hx : x ∈ unitCube d) :
      |∑ R ∈ P.rectangles, g R.left * rectIndicatorNet R γ x - g x| ≤ G x + ε := by
    refine (abs_sub_le _ (piecewiseConstApprox g P x) _).trans
      (add_le_add ?_ (piecewiseConstApprox_error g P hω x hx))
    rw [piecewiseConstApprox_def, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun R _ => ?_)
    rw [← mul_sub, abs_mul]
  have hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ unitCube d := fun j => ⟨le_rfl, zero_lt_one⟩
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hω 0 hzero 0 hzero fun j => by simpa using hδ.le)
  have hconst : IntegrableOn (fun _ => ε) (unitCube d) := integrableOn_const <| by
    intro h
    simpa [Measure.real, h] using volume_unitCube (d := d)
  calc
    ∫⁻ x in unitCube d, ‖∑ R ∈ P.rectangles, g R.left * rectIndicatorNet R γ x - g x‖ₑ
        ≤ ∫⁻ x in unitCube d, ENNReal.ofReal (G x + ε) :=
          setLIntegral_mono' measurableSet_unitCube fun x hx =>
            (Real.eNorm_eq_ofReal_abs _).trans_le (ENNReal.ofReal_le_ofReal (hpoint x hx))
    _ = ENNReal.ofReal (∫ x in unitCube d, (G x + ε)) :=
          (ofReal_integral_eq_lintegral_ofReal (hGint.integrableOn.add hconst)
            (ae_of_all _ fun x => add_nonneg (hG0 x) hε)).symm
    _ ≤ ENNReal.ofReal (ε + η) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_add hGint.integrableOn hconst, setIntegral_const, volume_unitCube, one_smul]
          linarith

/-- Theorem 2.1 of the notes, with explicit widths. If `g` varies by at most `ε` between points of
the unit cube at sup-distance at most `δ`, and `n = ⌈1/δ⌉`, then a ReLU network with two hidden
layers, of widths `4 * d * n ^ d` and `n ^ d`, has L¹-error at most `2 * ε` on the unit cube.

The notes assume that `g` is continuous and that the bound on the variation holds on all of ℝᵈ, and
they state only that the number of nodes is `Ω(1/δᵈ)`. If `g` is not measurable, the integral can be
`0` by convention; `exists_twoHiddenLayer_lintegral_eNorm_sub_le` also covers that case. -/
theorem folkloreBound {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (g : (EuclideanSpace ℝ (Fin d)) → ℝ)
    (hω : ∀ x ∈ unitCube d, ∀ y ∈ unitCube d, (∀ j, |x j - y j| ≤ δ) → |g x - g y| ≤ ε) :
    ∃ f ∈ TwoHiddenLayer.FunctionClass NeuralNetwork.relu d
        (4 * d * ⌈1 / δ⌉₊ ^ d) (⌈1 / δ⌉₊ ^ d),
      ∫ x in unitCube d, |f x - g x| ≤ 2 * ε := by
  obtain ⟨f, hf, h⟩ := exists_twoHiddenLayer_lintegral_eNorm_sub_le hδ hε g hω
  refine ⟨f, hf, ?_⟩
  have hle : ‖∫ x in unitCube d, |f x - g x|‖ₑ ≤ ENNReal.ofReal (2 * ε) := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    simpa only [Real.eNorm_abs, two_mul] using h
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  exact (le_abs_self _).trans hle

end Approximation.Multivariate

end

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.ProductPerturbation

/-!
# Lipschitz constant of an overlap-type average

An overlap-type average is `R x = ∑_i w_i ∏_l f_{i,l} (x_{i,l})`: a weighted sum over sites `i` of a
product over replicas `l` of bounded Lipschitz functions of the coordinate `x_{i,l}`, which lives in
its own pseudo-metric space `β (i, l)` and is measured by its own constants `B (i, l)` (bound) and
`L (i, l)` (Lipschitz constant); `R` takes values in a normed commutative ring.

* `norm_overlap_sub_le_sum_mul_dist`: the `ℓ¹`-type estimate
  `‖R x - R y‖ ≤ ∑_z ‖w_i‖ (∏_{m ≠ l} B (i, m)) L z dist (x z) (y z)` on a product of
  pseudo-metric spaces;
* `norm_overlap_sub_le_mul_dist`: the `ℓ²` estimate for the `L²` product metric `PiLp 2 β`, by
  Cauchy–Schwarz.
* `sum_norm_le_sqrt_card_mul_norm`: `‖x‖₁ ≤ √card ‖x‖₂` on `PiLp 2` of any seminormed groups.

Talagrand's setting (Section 6.7, (6.180), (6.183)) is the special case `β = ℝ`, `w_i = N⁻¹`,
`B = L = D`: `R` is `D ^ n √(n / N)`-Lipschitz for the Euclidean norm on `ℝ^{N × n}`
(`abs_overlap_sub_le_mul_norm`), and `ℓ¹`-Lipschitz with constant `N⁻¹ D ^ n`
(`abs_overlap_sub_le`).
-/

@[expose] public section

open Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  {β : ι × κ → Type*} [∀ z, PseudoMetricSpace (β z)] {𝕜 : Type*} [NormedCommRing 𝕜]

/-- **Lipschitz estimate for an overlap-type average on a product of metric spaces** (the
`ℓ¹`-type form).  If `‖f z x‖ ≤ B z` and `f z` is `L z`-Lipschitz, then
`R x = ∑_i w_i ∏_l f (i, l) (x (i, l))` satisfies
`‖R x - R y‖ ≤ ∑_z ‖w_i‖ (∏_{m ≠ l} B (i, m)) L z dist (x z) (y z)` for `z = (i, l)`. -/
theorem norm_overlap_sub_le_sum_mul_dist (f : ∀ z, β z → 𝕜) (w : ι → 𝕜) {B L : ι × κ → ℝ}
    (hb : ∀ z x, ‖f z x‖ ≤ B z) (hL : ∀ z x y, ‖f z x - f z y‖ ≤ L z * dist x y)
    (x y : ∀ z, β z) :
    ‖∑ i, w i * ∏ l, f (i, l) (x (i, l)) - ∑ i, w i * ∏ l, f (i, l) (y (i, l))‖ ≤
      ∑ z : ι × κ, ‖w z.1‖ * (∏ m ∈ univ.erase z.2, B (z.1, m)) * L z * dist (x z) (y z) := by
  rw [← sum_sub_distrib, Fintype.sum_prod_type]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub]
  refine (norm_mul_le _ _).trans ?_
  have h := norm_prod_sub_prod_le_sum_prod_erase_mul (s := (univ : Finset κ))
    (a := fun l => f (i, l) (x (i, l))) (b := fun l => f (i, l) (y (i, l)))
    (B := fun l => B (i, l)) (fun l _ => hb _ _) fun l _ => hb _ _
  calc ‖w i‖ * ‖∏ l, f (i, l) (x (i, l)) - ∏ l, f (i, l) (y (i, l))‖
      ≤ ‖w i‖ * ∑ l, (∏ m ∈ univ.erase l, B (i, m)) * (L (i, l) * dist (x (i, l)) (y (i, l))) :=
        mul_le_mul_of_nonneg_left (h.trans (sum_le_sum fun l _ =>
          mul_le_mul_of_nonneg_left (hL _ _ _)
            (prod_nonneg fun m _ => (norm_nonneg _).trans (hb (i, m) (x (i, m)))))) (norm_nonneg _)
    _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun l _ => ?_
        ring

/-- **Lipschitz estimate for an overlap-type average for the `L²` product metric** (the
`ℓ²` form).  Under the hypotheses of `norm_overlap_sub_le_sum_mul_dist`, for `x y : PiLp 2 β`,
`‖R x - R y‖ ≤ √(∑_z c_z ^ 2) dist x y` with `c_z = ‖w_i‖ (∏_{m ≠ l} B (i, m)) L z`. -/
theorem norm_overlap_sub_le_mul_dist (f : ∀ z, β z → 𝕜) (w : ι → 𝕜) {B L : ι × κ → ℝ}
    (hb : ∀ z x, ‖f z x‖ ≤ B z) (hL : ∀ z x y, ‖f z x - f z y‖ ≤ L z * dist x y)
    (x y : PiLp 2 β) :
    ‖∑ i, w i * ∏ l, f (i, l) (x (i, l)) - ∑ i, w i * ∏ l, f (i, l) (y (i, l))‖ ≤
      √(∑ z : ι × κ, (‖w z.1‖ * (∏ m ∈ univ.erase z.2, B (z.1, m)) * L z) ^ 2) * dist x y := by
  refine (norm_overlap_sub_le_sum_mul_dist f w hb hL x y).trans ?_
  have hd : dist x y = √(∑ z, dist (x z) (y z) ^ 2) := by
    rw [PiLp.dist_eq_sum (by norm_num), Real.sqrt_eq_rpow, ENNReal.toReal_ofNat]
    simp only [Real.rpow_two, one_div]
  rw [hd]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

omit [DecidableEq κ] in
/-- **Lipschitz estimate for an overlap-type average** (Talagrand (6.183)). -/
theorem abs_overlap_sub_le (f : κ → ℝ → ℝ) {D : ℝ}
    (hb : ∀ l x, |f l x| ≤ D) (hL : ∀ l x y, |f l x - f l y| ≤ D * |x - y|) (x y : ι × κ → ℝ) :
    |(Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (x (i, l)) -
        (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (y (i, l))| ≤
      (Fintype.card ι : ℝ)⁻¹ * D ^ Fintype.card κ * ∑ z, |x z - y z| := by
  classical
  have h := norm_overlap_sub_le_sum_mul_dist (β := fun _ => ℝ) (fun z t => f z.2 t)
    (fun _ => (Fintype.card ι : ℝ)⁻¹) (B := fun _ => D) (L := fun _ => D)
    (fun z t => by simpa only [Real.norm_eq_abs] using hb z.2 t)
    (fun z s t => by simpa only [Real.norm_eq_abs, Real.dist_eq] using hL z.2 s t) x y
  simp only [Real.norm_eq_abs, Real.dist_eq, ← mul_sum] at h
  refine h.trans (le_of_eq ?_)
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  have hpos : 0 < Fintype.card κ := Fintype.card_pos_iff.2 ⟨z.2⟩
  rw [prod_const, card_erase_of_mem (mem_univ _), card_univ,
    abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
  have hp : D ^ (Fintype.card κ - 1) * D = D ^ Fintype.card κ := by
    rw [← pow_succ, Nat.sub_add_cancel hpos]
  rw [← hp]
  ring

/-- **The `ℓ¹` norm is at most `√(card)` times the `ℓ²` norm**, on `PiLp 2` of any family of
seminormed groups. -/
theorem sum_norm_le_sqrt_card_mul_norm {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, SeminormedAddCommGroup (β i)] (x : PiLp 2 β) :
    ∑ z, ‖x z‖ ≤ Real.sqrt (Fintype.card ι) * ‖x‖ := by
  rw [PiLp.norm_eq_of_L2, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.le_sqrt_of_sq_le ?_
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) fun z => ‖x z‖
  simpa [card_univ] using h

/-- The `ℓ¹` norm is at most `√(card)` times the Euclidean norm. -/
theorem sum_abs_le_sqrt_card_mul_norm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ∑ z, |x z| ≤ Real.sqrt (Fintype.card ι) * ‖x‖ := by
  simpa only [Real.norm_eq_abs] using sum_norm_le_sqrt_card_mul_norm (β := fun _ : ι => ℝ) x

omit [DecidableEq κ] in
/-- **Lipschitz constant of an overlap-type average for the Euclidean norm** (Talagrand (6.183)):
`R x = N⁻¹ ∑_i ∏_l f_l (x i l)` with `|f_l| ≤ D` and `f_l` `D`-Lipschitz is
`D ^ n √(n / N)`-Lipschitz on `ℝ^{N × n}`. -/
theorem abs_overlap_sub_le_mul_norm (f : κ → ℝ → ℝ) {D : ℝ}
    (hb : ∀ l x, |f l x| ≤ D) (hL : ∀ l x y, |f l x - f l y| ≤ D * |x - y|)
    (x y : EuclideanSpace ℝ (ι × κ)) :
    |(Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (x (i, l)) -
        (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (y (i, l))| ≤
      D ^ Fintype.card κ * Real.sqrt ((Fintype.card κ : ℝ) / Fintype.card ι) * ‖x - y‖ := by
  classical
  have h := norm_overlap_sub_le_mul_dist (β := fun _ => ℝ) (fun z t => f z.2 t)
    (fun _ => (Fintype.card ι : ℝ)⁻¹) (B := fun _ => D) (L := fun _ => D)
    (fun z t => by simpa only [Real.norm_eq_abs] using hb z.2 t)
    (fun z s t => by simpa only [Real.norm_eq_abs, Real.dist_eq] using hL z.2 s t) x y
  simp only [Real.norm_eq_abs, ← mul_sum, dist_eq_norm] at h
  refine h.trans (le_of_eq ?_)
  rcases isEmpty_or_nonempty (ι × κ) with hE | ⟨⟨i₀, l₀⟩⟩
  · rcases isEmpty_prod.1 hE with hι | hκ
    · simp [Fintype.card_eq_zero]
    · simp [Fintype.card_eq_zero]
  have hD : 0 ≤ D := (abs_nonneg _).trans (hb l₀ 0)
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i₀⟩)
  have hc : ∀ z : ι × κ, |(Fintype.card ι : ℝ)⁻¹| * (∏ m ∈ univ.erase z.2, D) * D =
      (Fintype.card ι : ℝ)⁻¹ * D ^ Fintype.card κ := fun z => by
    have hpos : 0 < Fintype.card κ := Fintype.card_pos_iff.2 ⟨z.2⟩
    rw [prod_const, card_erase_of_mem (mem_univ _), card_univ, abs_of_pos (inv_pos.2 hN),
      mul_assoc, ← pow_succ, Nat.sub_add_cancel hpos]
  rw [sum_congr rfl fun z _ => by rw [hc z], sum_const, card_univ, Fintype.card_prod,
    nsmul_eq_mul, Nat.cast_mul]
  congr 1
  have e : (Fintype.card ι : ℝ) * Fintype.card κ *
      ((Fintype.card ι : ℝ)⁻¹ * D ^ Fintype.card κ) ^ 2 =
      (D ^ Fintype.card κ) ^ 2 * ((Fintype.card κ : ℝ) / Fintype.card ι) := by
    field_simp
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hD _)]

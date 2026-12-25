/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.RandomWeightedSum
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.CavityRatioMonotonicity
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.CoordinateAverageBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.Decoupling
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.UniformCostWeights

/-!
# Decoupling the row ratios in the assignment problem

For (7.48), condition on the rows other than the chosen one. The two row ratios become
reciprocals of weighted sums. Negative correlation and the cavity conservation law show that
the coefficient differences are nonnegative and sum to one.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped EmbeddingSum SpinGlasses.Assignment

namespace SpinGlasses

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ]

local notation "coeff[" a "](" A ", " C ")" =>
  (fun j : κ => ite (Membership.mem C j) (Z[a](A, Finset.erase C j) / Z[a](A, C)) 0)

omit [Fintype κ] [DecidableEq ι] in
/-- The column ratios of nonnegative weights, extended by `0` to all columns, are in `[0, 1]`. -/
theorem colRatios_mem_Icc {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {A : Finset ι} {C : Finset κ} {a : ι → κ → R}
    (ha : ∀ x ∈ A, ∀ y ∈ C, 0 ≤ a x y) (j : κ) :
    coeff[a](A, C) j ∈ Set.Icc 0 1 := by
  by_cases h : j ∈ C
  · simpa only [ite_eq_left h, Set.mem_Icc] using
      And.intro (embeddingSum_erase_div_nonneg (j := j) ha)
        (embeddingSum_erase_div_le_one (j := j) ha)
  · simp [h]

omit [DecidableEq ι] in
/-- The sum of the column ratios, extended by `0` to all columns (7.26). -/
theorem sum_colRatios {R : Type*} [Field R] {A : Finset ι} {C : Finset κ} {a : ι → κ → R}
    (hZ : Z[a](A, C) ≠ 0) :
    ∑ j, coeff[a](A, C) j = (C.card - A.card : ℕ) := by
  rw [Fintype.sum_ite_mem, sum_embeddingSum_erase_div a hZ]

/-- **A row ratio as a function of its own row.** If the row `i` of `a` is replaced by `b`, then its
row ratio is the inverse of a weighted sum of `b`. The coefficients are the column ratios of the
system without the row `i`. -/
theorem embeddingSum_erase_row_div_update_eq {R : Type*} [Field R] {S : Finset ι} {C : Finset κ}
    {i : ι} (hi : i ∈ S) {a : ι → κ → R} (hZ : Z[a](S.erase i, C) ≠ 0) (b : κ → R) :
    Z[Function.update a i b](S.erase i, C) / Z[Function.update a i b](S, C) =
      1 / ∑ j, coeff[a](S.erase i, C) j * b j := by
  have hC (D : Finset κ) : Z[Function.update a i b](S.erase i, D) = Z[a](S.erase i, D) :=
    Finset.embeddingSum_congr _ fun x hx _ _ => congrFun (Function.update_of_ne
      (ne_of_mem_erase hx) b a) _
  rw [embeddingSum_erase_row_div_eq_inv _ hi (by rwa [hC]), inv_eq_one_div]
  congr 1
  simp only [Function.update_self]
  simp_rw [ite_mul, zero_mul]
  rw [Fintype.sum_ite_mem]
  refine sum_congr rfl fun j _ => ?_
  rw [hC C, hC (C.erase j), mul_comm]

/-- Conditional estimate for (7.48). The row `i` is resampled from a product law, with the
other rows held fixed. The bound is independent of those rows. -/
theorem integral_sq_sub_cavityW_erase_update_le {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (h01 : ∀ᵐ t ∂ρ, t ∈ Set.Icc (0 : ℝ) 1) {m₁ m₂ θ : ℝ}
    (hm₁ : ∫ t, t ∂ρ ≤ m₁) (hm₂ : ∫ t, t ^ 2 ∂ρ ≤ m₂) (hθ : 0 ≤ θ)
    (hL : ∀ t, 1 ≤ t → ∫ x, exp (-(t * x)) ∂ρ ≤ t ^ (-θ))
    {S : Finset ι} {T : Finset κ} {i : ι} {j₀ : κ} (hi : i ∈ S) (hj₀ : j₀ ∈ T)
    (a : ι → κ → ℝ) (ha : ∀ x ∈ S.erase i, ∀ y ∈ T, 0 < a x y)
    {s : ℝ} (hs : s + 2 ≤ ((T.erase j₀).card - (S.erase i).card : ℕ))
    (hθs : 12 ≤ θ * s) :
    ∫ b, (Z[Function.update a i b](S.erase i, T) / Z[Function.update a i b](S, T) -
        Z[Function.update a i b](S.erase i, T.erase j₀) /
          Z[Function.update a i b](S, T.erase j₀)) ^ 2 ∂(Measure.pi fun _ : κ => ρ) ≤
      4 * (exp 1 / (θ * s)) ^ 4 * (m₁ ^ 2 + m₂) + 80 * m₁ ^ 2 * (exp 1 / (θ * s)) ^ 6 := by
  let A := S.erase i
  let B := T.erase j₀
  have hB : B ⊆ T := erase_subset _ _
  have hsp : 0 < s := pos_of_mul_pos_right (by linarith) hθ
  have hcard : A.card ≤ B.card :=
    (Nat.sub_pos_iff_lt.1 (Nat.cast_pos.1 ((by linarith : (0 : ℝ) < s + 2).trans_le hs))).le
  have hZB : Z[a](A, B) ≠ 0 :=
    (Finset.embeddingSum_pos (fun x hx y hy => ha x hx y (hB hy)) hcard).ne'
  have hZT : Z[a](A, T) ≠ 0 :=
    (Finset.embeddingSum_pos ha (hcard.trans (card_le_card hB))).ne'
  let u := coeff[a](A, T)
  let v := coeff[a](A, B)
  have ha0 (x : ι) (hx : x ∈ A) (j : κ) (hj : j ∈ T) : 0 ≤ a x j := (ha x hx j hj).le
  have hb0 (x : ι) (hx : x ∈ A) (j : κ) (hj : j ∈ B) : 0 ≤ a x j := ha0 x hx j (hB hj)
  have hvu (j : κ) : v j ≤ u j := by
    by_cases hj : j ∈ B
    · simpa only [v, u, ite_eq_left hj, ite_eq_left (hB hj)] using
        embeddingSum_erase_erase_div_le ha0 (ne_of_mem_erase hj)
    · simp only [v, ite_eq_right hj]
      exact (colRatios_mem_Icc ha0 j).1
  have hu : ∑ j, u j = (T.card - A.card : ℕ) := sum_colRatios hZT
  have hv : ∑ j, v j = (B.card - A.card : ℕ) := sum_colRatios hZB
  have hcards : (T.card - A.card : ℕ) = (B.card - A.card) + 1 := by
    have h : B.card = T.card - 1 := card_erase_of_mem hj₀
    have ht := card_pos.2 ⟨j₀, hj₀⟩
    omega
  have hδ : (∑ j, (u j - v j)) = 1 := by
    rw [sum_sub_distrib, hu, hv, hcards]
    push_cast
    ring
  have hEq (b : κ → ℝ) :
      (Z[Function.update a i b](A, T) / Z[Function.update a i b](S, T) -
        Z[Function.update a i b](A, B) / Z[Function.update a i b](S, B)) ^ 2 =
      (1 / ∑ j, u j * b j - 1 / ∑ j, v j * b j) ^ 2 := by
    rw [embeddingSum_erase_row_div_update_eq hi hZT, embeddingSum_erase_row_div_update_eq hi hZB]
  change (∫ b, (Z[Function.update a i b](A, T) / Z[Function.update a i b](S, T) -
        Z[Function.update a i b](A, B) / Z[Function.update a i b](S, B)) ^ 2
      ∂(Measure.pi fun _ : κ => ρ)) ≤ _
  simp_rw [hEq]
  exact integral_sq_inv_sub_inv_le_of_sum_sub_eq_one h01 hm₁ hm₂ hθ hL
    (colRatios_mem_Icc ha0) (colRatios_mem_Icc hb0) hvu hδ (hv ▸ hs) hθs

omit [DecidableEq κ] in
/-- Conditional estimate for (7.49). Remove a second row while resampling the chosen row.
The coefficient differences have the opposite sign to the comparison in (7.48). -/
theorem integral_sq_sub_cavityW_erase_row_update_le {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (h01 : ∀ᵐ t ∂ρ, t ∈ Set.Icc (0 : ℝ) 1) {m₁ m₂ θ : ℝ}
    (hm₁ : ∫ t, t ∂ρ ≤ m₁) (hm₂ : ∫ t, t ^ 2 ∂ρ ≤ m₂) (hθ : 0 ≤ θ)
    (hL : ∀ t, 1 ≤ t → ∫ x, exp (-(t * x)) ∂ρ ≤ t ^ (-θ))
    {S : Finset ι} {T : Finset κ} {i l : ι} (hi : i ∈ S) (hl : l ∈ S.erase i)
    (a : ι → κ → ℝ) (ha : ∀ x ∈ S.erase i, ∀ y ∈ T, 0 < a x y)
    {s : ℝ} (hs : s + 2 ≤ (T.card - (S.erase i).card : ℕ)) (hθs : 12 ≤ θ * s) :
    ∫ b, (Z[Function.update a i b](S.erase i, T) / Z[Function.update a i b](S, T) -
        Z[Function.update a i b]((S.erase l).erase i, T) /
          Z[Function.update a i b](S.erase l, T)) ^ 2 ∂(Measure.pi fun _ : κ => ρ) ≤
      4 * (exp 1 / (θ * s)) ^ 4 * (m₁ ^ 2 + m₂) + 80 * m₁ ^ 2 * (exp 1 / (θ * s)) ^ 6 := by
  classical
  let A := S.erase i
  let A' := A.erase l
  have hA' : (S.erase l).erase i = A' := erase_right_comm
  have hAA : A' ⊆ A := erase_subset _ _
  have hi' : i ∈ S.erase l := mem_erase.2 ⟨(ne_of_mem_erase hl).symm, hi⟩
  have hsp : 0 < s := pos_of_mul_pos_right (by linarith) hθ
  have hcard : A.card ≤ T.card :=
    (Nat.sub_pos_iff_lt.1 (Nat.cast_pos.1 ((by linarith : (0 : ℝ) < s + 2).trans_le hs))).le
  have hZA : Z[a](A, T) ≠ 0 := (Finset.embeddingSum_pos ha hcard).ne'
  have hZA' : Z[a](A', T) ≠ 0 :=
    (Finset.embeddingSum_pos (fun x hx y hy => ha x (hAA hx) y hy)
      ((card_le_card hAA).trans hcard)).ne'
  let u := coeff[a](A, T)
  let v := coeff[a](A', T)
  have ha0 (x : ι) (hx : x ∈ A) (j : κ) (hj : j ∈ T) : 0 ≤ a x j := (ha x hx j hj).le
  have ha0' (x : ι) (hx : x ∈ A') (j : κ) (hj : j ∈ T) : 0 ≤ a x j := ha0 x (hAA hx) j hj
  have huv (j : κ) : u j ≤ v j := by
    by_cases hj : j ∈ T
    · simpa only [u, v, ite_eq_left hj] using
        embeddingSum_erase_div_le_erase_row_div ha0 l j
    · simp [u, v, hj]
  have hu : ∑ j, u j = (T.card - A.card : ℕ) := sum_colRatios hZA
  have hvu (j : κ) : v j - u j =
      if j ∈ T then Z[a](A', T.erase j) / Z[a](A', T) -
        Z[a](A, T.erase j) / Z[a](A, T) else 0 := by
    by_cases hj : j ∈ T <;> simp [u, v, hj]
  have hδ : (∑ j, (v j - u j)) = 1 := by
    simp_rw [hvu, Fintype.sum_ite_mem]
    exact sum_sub_embeddingSum_erase_row_div ha0 hl hZA
  have hEq (b : κ → ℝ) :
      (Z[Function.update a i b](A, T) / Z[Function.update a i b](S, T) -
        Z[Function.update a i b](A', T) / Z[Function.update a i b](S.erase l, T)) ^ 2 =
      (1 / ∑ j, v j * b j - 1 / ∑ j, u j * b j) ^ 2 := by
    have hZ' : Z[a]((S.erase l).erase i, T) ≠ 0 := by rwa [hA']
    have hW := embeddingSum_erase_row_div_update_eq hi' hZ' b
    rw [hA'] at hW
    rw [embeddingSum_erase_row_div_update_eq hi hZA, hW]
    change (1 / ∑ j, u j * b j - 1 / ∑ j, v j * b j) ^ 2 = _
    ring
  refine (integral_congr_ae (ae_of_all _ fun b => ?_)).trans_le
    (integral_sq_inv_sub_inv_le_of_sum_sub_eq_one h01 hm₁ hm₂ hθ hL
      (colRatios_mem_Icc ha0') (colRatios_mem_Icc ha0) huv hδ (hu ▸ hs) hθs)
  change (Z[Function.update a i b](A, T) / Z[Function.update a i b](S, T) -
      Z[Function.update a i b]((S.erase l).erase i, T) /
        Z[Function.update a i b](S.erase l, T)) ^ 2 = _
  rw [hA']
  exact hEq b

omit [Fintype κ] [DecidableEq κ] in
/-- A uniform lower bound on the weights in a row bounds its cavity ratio. The weights in
the other rows need only be nonnegative, and the row-deleted partition function nonzero. -/
theorem embeddingSum_erase_row_div_le_inv_of_le {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {S : Finset ι} {T : Finset κ} {i : ι} {a : ι → κ → R}
    {c : R} (hc : 0 < c) (hi : i ∈ S) (hST : S.card ≤ T.card)
    (ha : ∀ x ∈ S.erase i, ∀ j ∈ T, 0 ≤ a x j) (hirow : ∀ j ∈ T, c ≤ a i j)
    (hZ : Z[a](S.erase i, T) ≠ 0) : Z[a](S.erase i, T) / Z[a](S, T) ≤ c⁻¹ := by
  classical
  have h1 : (1 : R) ≤ (T.card - (S.erase i).card : ℕ) := by
    have hS := card_pos.2 ⟨i, hi⟩
    rw [card_erase_of_mem hi]
    exact_mod_cast (show 1 ≤ T.card - (S.card - 1) by omega)
  rw [embeddingSum_erase_row_div_eq_inv _ hi hZ]
  simp only [inv_eq_one_div]
  apply one_div_le_one_div_of_le hc
  calc
    c = c * 1 := by rw [mul_one]
    _ ≤ c * ((T.card - (S.erase i).card : ℕ) : R) := mul_le_mul_of_nonneg_left h1 hc.le
    _ = ∑ j ∈ T, c * (Z[a](S.erase i, T.erase j) / Z[a](S.erase i, T)) := by
      rw [← sum_embeddingSum_erase_div a hZ, mul_sum]
    _ ≤ _ := sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_right (hirow j hj) (embeddingSum_erase_div_nonneg ha)

omit [Fintype κ] [DecidableEq κ] in
/-- If all the entries of `a` are at least `c > 0` and `#S ≤ #T`, then the row ratio of `i ∈ S` is
in `[0, c⁻¹]`. -/
theorem rowRatio_mem_Icc_inv {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {S : Finset ι} {T : Finset κ} {i : ι} {a : ι → κ → R} {c : R} (hc : 0 < c)
    (ha : ∀ x y, c ≤ a x y) (hi : i ∈ S) (hST : #S ≤ #T) :
    rowRatio[a](S, T, i) ∈ Set.Icc 0 c⁻¹ := by
  have ha0 : ∀ x y, 0 < a x y := fun x y => hc.trans_le (ha x y)
  exact ⟨rowRatio_nonneg ha0 S T i, embeddingSum_erase_row_div_le_inv_of_le hc hi hST
    (fun x _ y _ => (ha0 x y).le) (fun y _ => ha i y) (embeddingSum_pos (fun x _ y _ => ha0 x y)
      ((card_le_card (erase_subset i S)).trans hST)).ne'⟩

omit [DecidableEq κ] in
/-- If the weight law is carried by `[c, ∞)` with `c > 0`, the squared difference of the row ratios
of `i` for two systems `(S, T)` and `(S', T')` is integrable. -/
theorem integrable_sq_sub_cavityW [Fintype ι] {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {c : ℝ} (hc : 0 < c) (hlower : ∀ᵐ t ∂ρ, c ≤ t)
    {S S' : Finset ι} {T T' : Finset κ} {i : ι}
    (hi : i ∈ S) (hi' : i ∈ S') (hST : S.card ≤ T.card) (hST' : S'.card ≤ T'.card) :
    Integrable (fun a => (rowRatio[a](S, T, i) - rowRatio[a](S', T', i)) ^ 2)
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ) := by
  refine Integrable.of_bound (by fun_prop) (c⁻¹ ^ 2)
    ((ae_forall_forall_pi_pi hlower).mono fun a ha => ?_)
  obtain ⟨h₁, h₂⟩ := rowRatio_mem_Icc_inv hc ha hi hST
  obtain ⟨h₃, h₄⟩ := rowRatio_mem_Icc_inv hc ha hi' hST'
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_le_sq' (by linarith) (by linarith)

omit [DecidableEq κ] in
private theorem integral_sq_sub_cavityW_le_of_update [Fintype ι] {ρ : Measure ℝ}
    [IsProbabilityMeasure ρ] {c : ℝ} (hc : 0 < c) (hlower : ∀ᵐ t ∂ρ, c ≤ t)
    {S S' : Finset ι} {T T' : Finset κ} {i : ι}
    (hi : i ∈ S) (hi' : i ∈ S') (hST : S.card ≤ T.card) (hST' : S'.card ≤ T'.card)
    {C : ℝ}
    (hinner : ∀ a : ι → κ → ℝ, (∀ x j, c ≤ a x j) →
      ∫ b, (rowRatio[Function.update a i b](S, T, i) -
        rowRatio[Function.update a i b](S', T', i)) ^ 2 ∂(Measure.pi fun _ : κ => ρ) ≤ C) :
    ∫ a, (rowRatio[a](S, T, i) - rowRatio[a](S', T', i)) ^ 2
          ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ) ≤ C := by
  let F (a : ι → κ → ℝ) := (rowRatio[a](S, T, i) - rowRatio[a](S', T', i)) ^ 2
  let P := Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ
  have hiF : Integrable F P := integrable_sq_sub_cavityW hc hlower hi hi' hST hST'
  have hae := ae_forall_forall_pi_pi (ι := ι) (κ := κ) hlower
  change (∫ a, F a ∂P) ≤ _
  rw [show (∫ a, F a ∂P) = ∫ a, ∫ b, F (Function.update a i b)
    ∂(Measure.pi fun _ : κ => ρ) ∂P from integral_pi_eq_integral_update _ i hiF]
  calc
    _ ≤ ∫ _ : ι → κ → ℝ, C ∂P :=
      integral_mono_ae (integrable_update_pi _ i hiF).integral_prod_left
        (integrable_const C) (hae.mono hinner)
    _ = _ := by simp

omit [DecidableEq κ] in
/-- If the weight law is carried by `[c, ∞)` with `c > 0`, then every power of a row ratio is
integrable. -/
theorem integrable_rowRatio_pow [Fintype ι] {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {c : ℝ}
    (hc : 0 < c) (hlower : ∀ᵐ t ∂ρ, c ≤ t) {S : Finset ι} {T : Finset κ} {i : ι} (hi : i ∈ S)
    (hST : #S ≤ #T) (n : ℕ) : Integrable (fun a => rowRatio[a](S, T, i) ^ n)
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ) :=
  Integrable.of_bound ((measurable_rowRatio S T i).pow_const n).aestronglyMeasurable (c⁻¹ ^ n)
    ((ae_forall_forall_pi_pi hlower).mono fun a ha => by
    obtain ⟨h₀, h₁⟩ := rowRatio_mem_Icc_inv hc ha hi hST
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h₀ n)]
    exact pow_le_pow_left₀ h₀ h₁ n)

omit [Fintype κ] [DecidableEq κ] in
/-- If `T` has more elements than `S` without one of its elements, then `#S ≤ #T`. -/
theorem card_le_card_of_pos_sub_card_erase {S : Finset ι} {T : Finset κ} {i : ι} (hi : i ∈ S)
    (h : (0 : ℝ) < (#T - #(S.erase i) : ℕ)) : #S ≤ #T := by
  have hgap := Nat.sub_pos_iff_lt.1 (Nat.cast_pos.1 h)
  rw [card_erase_of_mem hi] at hgap
  omega

omit [Fintype κ] [DecidableEq κ] in
private theorem card_le_of_cavity_slack {S : Finset ι} {T : Finset κ} {i : ι}
    (hi : i ∈ S) {s θ : ℝ} (hθ : 0 ≤ θ) (hθs : 12 ≤ θ * s)
    (hs : s + 2 ≤ (T.card - (S.erase i).card : ℕ)) : S.card ≤ T.card := by
  have hsp : 0 < s := pos_of_mul_pos_right (by linarith) hθ
  exact card_le_card_of_pos_sub_card_erase hi (by linarith)

/-- The scale-free estimate (7.48). The positive lower bound on the weight law guarantees
integrability before conditioning. The estimate is independent of the lower bound. -/
theorem integral_sq_sub_cavityW_erase_le [Fintype ι] {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {c : ℝ} (hc : 0 < c) (hbox : ∀ᵐ t ∂ρ, t ∈ Set.Icc c 1) {m₁ m₂ θ : ℝ}
    (hm₁ : ∫ t, t ∂ρ ≤ m₁) (hm₂ : ∫ t, t ^ 2 ∂ρ ≤ m₂) (hθ : 0 ≤ θ)
    (hL : ∀ t, 1 ≤ t → ∫ x, exp (-(t * x)) ∂ρ ≤ t ^ (-θ))
    {S : Finset ι} {T : Finset κ} {i : ι} {j₀ : κ} (hi : i ∈ S) (hj₀ : j₀ ∈ T)
    {s : ℝ} (hs : s + 2 ≤ ((T.erase j₀).card - (S.erase i).card : ℕ))
    (hθs : 12 ≤ θ * s) :
    ∫ a, (rowRatio[a](S, T, i) - rowRatio[a](S, T.erase j₀, i)) ^ 2
          ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ) ≤
      4 * (exp 1 / (θ * s)) ^ 4 * (m₁ ^ 2 + m₂) + 80 * m₁ ^ 2 * (exp 1 / (θ * s)) ^ 6 := by
  have hSB := card_le_of_cavity_slack hi hθ hθs hs
  refine integral_sq_sub_cavityW_le_of_update hc (hbox.mono fun _ ht => ht.1) hi hi
    (hSB.trans (card_le_card (erase_subset _ _))) hSB fun a ha => ?_
  exact integral_sq_sub_cavityW_erase_update_le (hbox.mono fun _ ht => ⟨hc.le.trans ht.1, ht.2⟩)
    hm₁ hm₂ hθ hL hi hj₀ a (fun x _ j _ => hc.trans_le (ha x j)) hs hθs

omit [DecidableEq κ] in
/-- The scale-free estimate (7.49) for a chosen row after removing another row. -/
theorem integral_sq_sub_cavityW_erase_row_le [Fintype ι] {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {c : ℝ} (hc : 0 < c) (hbox : ∀ᵐ t ∂ρ, t ∈ Set.Icc c 1) {m₁ m₂ θ : ℝ}
    (hm₁ : ∫ t, t ∂ρ ≤ m₁) (hm₂ : ∫ t, t ^ 2 ∂ρ ≤ m₂) (hθ : 0 ≤ θ)
    (hL : ∀ t, 1 ≤ t → ∫ x, exp (-(t * x)) ∂ρ ≤ t ^ (-θ))
    {S : Finset ι} {T : Finset κ} {i l : ι} (hi : i ∈ S) (hl : l ∈ S.erase i)
    {s : ℝ} (hs : s + 2 ≤ (T.card - (S.erase i).card : ℕ)) (hθs : 12 ≤ θ * s) :
    ∫ a, (rowRatio[a](S, T, i) - rowRatio[a](S.erase l, T, i)) ^ 2
          ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ) ≤
      4 * (exp 1 / (θ * s)) ^ 4 * (m₁ ^ 2 + m₂) + 80 * m₁ ^ 2 * (exp 1 / (θ * s)) ^ 6 := by
  have hST := card_le_of_cavity_slack hi hθ hθs hs
  have hi' : i ∈ S.erase l := mem_erase.2 ⟨(ne_of_mem_erase hl).symm, hi⟩
  refine integral_sq_sub_cavityW_le_of_update hc (hbox.mono fun _ ht => ht.1) hi hi' hST
    ((card_le_card (erase_subset _ _)).trans hST) fun a ha => ?_
  exact integral_sq_sub_cavityW_erase_row_update_le (hbox.mono fun _ ht => ⟨hc.le.trans ht.1, ht.2⟩)
    hm₁ hm₂ hθ hL hi hl a (fun x _ j _ => hc.trans_le (ha x j)) hs hθs

/-- Estimate (7.37) in terms of the same slack as (7.48). The cavity cross-ratio is the
row-ratio difference multiplied by a column ratio in `[0, 1]`. -/
theorem integral_sq_cavityL_le [Fintype ι] {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {c : ℝ} (hc : 0 < c) (hbox : ∀ᵐ t ∂ρ, t ∈ Set.Icc c 1) {m₁ m₂ θ : ℝ}
    (hm₁ : ∫ t, t ∂ρ ≤ m₁) (hm₂ : ∫ t, t ^ 2 ∂ρ ≤ m₂) (hθ : 0 ≤ θ)
    (hL : ∀ t, 1 ≤ t → ∫ x, exp (-(t * x)) ∂ρ ≤ t ^ (-θ))
    {S : Finset ι} {T : Finset κ} {i : ι} {j₀ : κ} (hi : i ∈ S) (hj₀ : j₀ ∈ T)
    {s : ℝ} (hs : s + 2 ≤ ((T.erase j₀).card - (S.erase i).card : ℕ)) (hθs : 12 ≤ θ * s) :
    ∫ a, (L[a](S, T, j₀, i)) ^ 2 ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ) ≤
      4 * (exp 1 / (θ * s)) ^ 4 * (m₁ ^ 2 + m₂) + 80 * m₁ ^ 2 * (exp 1 / (θ * s)) ^ 6 := by
  have hSB := card_le_of_cavity_slack hi hθ hθs hs
  have hST := hSB.trans (card_le_card (erase_subset j₀ T))
  have hlower : ∀ᵐ t ∂ρ, c ≤ t := hbox.mono fun _ ht => ht.1
  have hint := integrable_sq_sub_cavityW hc hlower hi hi hST hSB
  have hae := ae_forall_forall_pi_pi (ι := ι) (κ := κ) hlower
  have hcon : (∫ a, (L[a](S, T, j₀, i)) ^ 2
      ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ)) ≤
      ∫ a, (rowRatio[a](S, T, i) - rowRatio[a](S, T.erase j₀, i)) ^ 2
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hint (hae.mono fun a ha => ?_)
    have hZ : Z[a](S, T.erase j₀) ≠ 0 :=
      (Finset.embeddingSum_pos (fun x _ y _ => hc.trans_le (ha x y)) hSB).ne'
    have ha0 : ∀ x ∈ S, ∀ j ∈ T, 0 ≤ a x j := fun x _ j _ => (hc.trans_le (ha x j)).le
    have hu0 := embeddingSum_erase_div_nonneg (j := j₀) ha0
    have hu1 := embeddingSum_erase_div_le_one (j := j₀) ha0
    change (L[a](S, T, j₀, i)) ^ 2 ≤
      (rowRatio[a](S, T, i) - rowRatio[a](S, T.erase j₀, i)) ^ 2
    rw [cavityL_eq_mul_sub (i := i) a hZ, mul_pow]
    refine (mul_le_of_le_one_left (sq_nonneg _) ?_).trans_eq ?_
    · simpa using pow_le_pow_left₀ hu0 hu1 2
    · ring
  exact hcon.trans (integral_sq_sub_cavityW_erase_le hc hbox hm₁ hm₂ hθ hL hi hj₀ hs hθs)

/-- The condition `24 γ ≤ s` gives `12 ≤ θ s` for the exponent `θ = 1 / (2γ)` of the uniform-cost
weight law. -/
theorem half_inv_scale_mul_slack {γ s : ℝ} (hγ : 0 < γ) (hγs : 24 * γ ≤ s) :
    12 ≤ (2 * γ)⁻¹ * s := by
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ (by positivity)).2 (by linarith)

/-- The constant of Proposition 7.4.5 for the uniform-cost weights (`E a ≤ 1/γ`, `E a² ≤ 1/(2γ)`,
`θ = 1/(2γ)`), for a change of total mass one: it is of order `(γ / s)³ / s`. -/
theorem uniformCost_reciprocal_bound {γ s : ℝ} (hγ : 1 ≤ γ) (hγs : 24 * γ ≤ s) :
    4 * (exp 1 / ((2 * γ)⁻¹ * s)) ^ 4 * ((1 / γ) ^ 2 + 1 / (2 * γ)) +
        80 * (1 / γ) ^ 2 * (exp 1 / ((2 * γ)⁻¹ * s)) ^ 6 ≤
      ((6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6) / s) * (γ / s) ^ 3 := by
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  have h1 : (1 / γ) ^ 2 ≤ 1 / γ := by
    have h := one_div_le_one_div_of_le zero_lt_one hγ
    simpa [pow_two] using mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1 / γ)
  let E := 2 * exp 1
  have hm : (1 / γ) ^ 2 + 1 / (2 * γ) ≤ 3 / (2 * γ) := by
    calc
      _ ≤ 1 / γ + 1 / (2 * γ) := add_le_add h1 le_rfl
      _ = _ := by
        field_simp
        ring
  have hpow (n : ℕ) : (exp 1 / ((2 * γ)⁻¹ * s)) ^ n = E ^ n * (γ / s) ^ n := by
    rw [← mul_pow]
    congr 1
    dsimp [E]
    field_simp
  have hratio : γ / s ≤ 1 := (div_le_one₀ hs0).2 (by linarith)
  have hleft : 4 * (exp 1 / ((2 * γ)⁻¹ * s)) ^ 4 * ((1 / γ) ^ 2 + 1 / (2 * γ)) ≤
      (6 * E ^ 4 / s) * (γ / s) ^ 3 := by
    calc
      _ ≤ 4 * (exp 1 / ((2 * γ)⁻¹ * s)) ^ 4 * (3 / (2 * γ)) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by rw [hpow]; field_simp; ring
  have hright : 80 * (1 / γ) ^ 2 * (exp 1 / ((2 * γ)⁻¹ * s)) ^ 6 ≤
      (80 * E ^ 6 / s) * (γ / s) ^ 3 := by
    calc
      _ = (80 * E ^ 6 / s) * ((γ / s) ^ 4 * (1 / s)) := by
        rw [hpow]
        field_simp
      _ ≤ _ := by
        have hs' : 1 / s ≤ 1 := by simpa using one_div_le_one_div_of_le zero_lt_one hs1
        have hratio' : (γ / s) ^ 4 ≤ (γ / s) ^ 3 := by
          rw [pow_succ]
          exact mul_le_of_le_one_right (by positivity) hratio
        exact mul_le_mul_of_nonneg_left
          ((mul_le_of_le_one_right (by positivity) hs').trans hratio') (by positivity)
  rw [add_div, add_mul]
  exact add_le_add hleft hright

/-- The bound `uniformCost_reciprocal_bound` without the factor `(γ / s)³ ≤ 1`. -/
theorem uniformCost_reciprocal_bound_le_div {γ s : ℝ}
    (hγ : 1 ≤ γ) (hγs : 24 * γ ≤ s) :
    4 * (exp 1 / ((2 * γ)⁻¹ * s)) ^ 4 * ((1 / γ) ^ 2 + 1 / (2 * γ)) +
        80 * (1 / γ) ^ 2 * (exp 1 / ((2 * γ)⁻¹ * s)) ^ 6 ≤
      (6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6) / s := by
  have hs0 : 0 < s := by linarith
  have hratio : γ / s ≤ 1 := (div_le_one₀ hs0).2 (by linarith)
  refine (uniformCost_reciprocal_bound hγ hγs).trans (mul_le_of_le_one_right (by positivity) ?_)
  simpa using pow_le_pow_left₀ (by positivity : 0 ≤ γ / s) hratio 3

/-- The uniform-cost case of (7.48), with a universal constant divided by the slack.
A slack of order `N` immediately gives the book's `K(α) / N` estimate. -/
theorem integral_sq_sub_cavityW_erase_le_uniformCost [Fintype ι] {γ : ℝ} (hγ : 1 ≤ γ)
    {S : Finset ι} {T : Finset κ} {i : ι} {j₀ : κ} (hi : i ∈ S) (hj₀ : j₀ ∈ T)
    {s : ℝ} (hs : s + 2 ≤ ((T.erase j₀).card - (S.erase i).card : ℕ)) (hγs : 24 * γ ≤ s) :
    ∫ a, (rowRatio[a](S, T, i) - rowRatio[a](S, T.erase j₀, i)) ^ 2
          ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => weightLaw[γ]) ≤
      (6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6) / s := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  exact (integral_sq_sub_cavityW_erase_le (exp_pos (-γ))
    (ae_map_exp_neg_mul_mem_Icc hγ0.le) (integral_map_exp_neg_mul_le hγ0)
    (integral_sq_map_exp_neg_mul_le hγ0) (by positivity)
    (fun t ht => integral_exp_neg_mul_map_exp_neg_mul_le hγ ht)
    hi hj₀ hs (half_inv_scale_mul_slack hγ0 hγs)).trans
    (uniformCost_reciprocal_bound_le_div hγ hγs)

omit [DecidableEq κ] in
/-- The uniform-cost case of (7.49). -/
theorem integral_sq_sub_cavityW_erase_row_le_uniformCost [Fintype ι] {γ : ℝ} (hγ : 1 ≤ γ)
    {S : Finset ι} {T : Finset κ} {i l : ι} (hi : i ∈ S) (hl : l ∈ S.erase i)
    {s : ℝ} (hs : s + 2 ≤ (T.card - (S.erase i).card : ℕ)) (hγs : 24 * γ ≤ s) :
    ∫ a, (rowRatio[a](S, T, i) - rowRatio[a](S.erase l, T, i)) ^ 2
          ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => weightLaw[γ]) ≤
      (6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6) / s := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  exact (integral_sq_sub_cavityW_erase_row_le (exp_pos (-γ))
    (ae_map_exp_neg_mul_mem_Icc hγ0.le) (integral_map_exp_neg_mul_le hγ0)
    (integral_sq_map_exp_neg_mul_le hγ0) (by positivity)
    (fun t ht => integral_exp_neg_mul_map_exp_neg_mul_le hγ ht)
    hi hl hs (half_inv_scale_mul_slack hγ0 hγs)).trans
    (uniformCost_reciprocal_bound_le_div hγ hγs)

/-- The uniform-cost bound (7.37) keeps the small-rate factor.
When `γ = β N` and `s ≥ c N`, its right-hand side is of order `β³ / N`. -/
theorem integral_sq_cavityL_le_uniformCost [Fintype ι] {γ : ℝ} (hγ : 1 ≤ γ)
    {S : Finset ι} {T : Finset κ} {i : ι} {j₀ : κ} (hi : i ∈ S) (hj₀ : j₀ ∈ T)
    {s : ℝ} (hs : s + 2 ≤ ((T.erase j₀).card - (S.erase i).card : ℕ)) (hγs : 24 * γ ≤ s) :
    ∫ a, (L[a](S, T, j₀, i)) ^ 2
          ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => weightLaw[γ]) ≤
      ((6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6) / s) * (γ / s) ^ 3 := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  exact (integral_sq_cavityL_le (exp_pos (-γ))
    (ae_map_exp_neg_mul_mem_Icc hγ0.le) (integral_map_exp_neg_mul_le hγ0)
    (integral_sq_map_exp_neg_mul_le hγ0) (by positivity)
    (fun t ht => integral_exp_neg_mul_map_exp_neg_mul_le hγ ht)
    hi hj₀ hs (half_inv_scale_mul_slack hγ0 hγs)).trans (uniformCost_reciprocal_bound hγ hγs)

/-- **The size conditions of Theorems 7.4.1 and 7.4.7.** For `n` rows, `m = ⌊n (1 + α)⌋` columns and
`1 ≤ β n`, `β ≤ α / 80`, the threshold `s = α n / 2` leaves the slack `s + 2 ≤ m - n`, and the
weight scale `β n` is small compared with it. -/
private theorem uniformCost_slack {α β : ℝ} {n m : ℕ} (hβ : β ≤ α / 80) (hγ : 1 ≤ β * n)
    (hm : m = ⌊(n : ℝ) * (1 + α)⌋₊) :
    24 * (β * n) ≤ α * n / 2 ∧ α * n / 2 + 2 ≤ (m : ℝ) - n ∧
      α * n / 2 + 2 ≤ ((m - n : ℕ) : ℝ) := by
  have h1 : β * n ≤ α / 80 * n := mul_le_mul_of_nonneg_right hβ n.cast_nonneg
  have h2 : (n : ℝ) * (1 + α) < m + 1 := hm ▸ Nat.lt_floor_add_one _
  have h3 : α * n / 2 + 2 ≤ (m : ℝ) - n := by linarith
  have h4 : n ≤ m := by exact_mod_cast (by linarith : (n : ℝ) ≤ m)
  exact ⟨by linarith, h3, by rwa [Nat.cast_sub h4]⟩

/-- Theorems 7.4.1 and 7.4.7 in the source normalization, with a common constant `K`
that can be chosen independent of `β` and `N`. The proof uses the slack of the original rectangle
and the monotonicity bounds for the cavity coefficients. -/
theorem assignment_decoupling_uniformCost [Fintype ι] {α β : ℝ} (hα : 0 < α)
    (hβ : β ≤ α / 80) {S : Finset ι} {T : Finset κ}
    (hγ : 1 ≤ β * S.card) (hT : T.card = ⌊(S.card : ℝ) * (1 + α)⌋₊)
    {i : ι} {j₀ j : κ} (hi : i ∈ S) (hj₀ : j₀ ∈ T) (hj : j ∈ T.erase j₀)
    {K : ℝ} (hK : 2 + 2 * (6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6) / α ≤ K) :
    (∫ a, (L[a](S, T, j₀, i)) ^ 2 ∂weightMatrixLaw[ι, κ, β * S.card]) ≤ K / S.card ∧
    (∫ a, (R[a](S, T, j₀, j)) ^ 2 ∂weightMatrixLaw[ι, κ, β * S.card]) ≤ K / S.card ∧
    (∫ a, (colRatio[a](S, T, j) -
      colRatio[a](S, T.erase j₀, j)) ^ 2 ∂weightMatrixLaw[ι, κ, β * S.card]) ≤ K / S.card ∧
    (∫ a, (colRatio[a](S, T, j) -
      colRatio[a](S.erase i, T, j)) ^ 2 ∂weightMatrixLaw[ι, κ, β * S.card]) ≤ K / S.card ∧
    (∫ a, (rowRatio[a](S, T, i) - rowRatio[a](S, T.erase j₀, i)) ^ 2
      ∂weightMatrixLaw[ι, κ, β * S.card]) ≤ K / S.card ∧
    ∀ l ∈ S.erase i, (∫ a, (rowRatio[a](S, T, i) - rowRatio[a](S.erase l, T, i)) ^ 2
      ∂weightMatrixLaw[ι, κ, β * S.card]) ≤ K / S.card := by
  let n : ℝ := S.card
  let γ : ℝ := β * n
  let s := α * n / 2
  let C := 6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6
  have hnNat := card_pos.2 ⟨i, hi⟩
  have hn : 0 < n := by
    change 0 < (S.card : ℝ)
    exact_mod_cast hnNat
  have hγ' : 1 ≤ γ := hγ
  obtain ⟨hγs, hgapR, hgap⟩ : 24 * γ ≤ s ∧ s + 2 ≤ (T.card : ℝ) - n ∧
    s + 2 ≤ ((T.card - S.card : ℕ) : ℝ) := uniformCost_slack hβ hγ hT
  have hs0 : 0 < s := by positivity
  have hnT : n ≤ (T.card : ℝ) - 1 := by linarith
  have hgap' : s + 2 ≤ ((T.erase j₀).card - (S.erase i).card : ℕ) := by
    rwa [card_erase_of_mem hj₀, card_erase_of_mem hi,
      Nat.sub_sub_sub_cancel_right (by omega : 1 ≤ S.card)]
  have hgap'' : s + 2 ≤ (T.card - (S.erase i).card : ℕ) :=
    hgap.trans (by exact_mod_cast (Nat.sub_le_sub_left (card_le_card (erase_subset i S)) T.card))
  have hK1 : 1 ≤ K := by
    have h : 0 ≤ 2 * C / α := by dsimp [C]; positivity
    linarith
  have hNle : 1 / n ≤ K / n := div_le_div_of_nonneg_right hK1 hn.le
  have hC : C / s ≤ K / n := by
    calc
      _ = (2 * C / α) / n := by dsimp [s]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hn.le
  have hPos := ae_map_exp_neg_mul (show 0 ≤ γ by linarith)
  have htri : (γ / s) ^ 3 ≤ 1 := by
    have h : γ / s ≤ 1 := (div_le_one₀ hs0).2 (by linarith)
    simpa using pow_le_pow_left₀ (by positivity : 0 ≤ γ / s) h 3
  change (_ : ℝ) ≤ K / n ∧ (_ : ℝ) ≤ K / n ∧ (_ : ℝ) ≤ K / n ∧
    (_ : ℝ) ≤ K / n ∧ (_ : ℝ) ≤ K / n ∧ _
  refine ⟨(integral_sq_cavityL_le_uniformCost hγ' hi hj₀ hgap' hγs).trans
      ((mul_le_of_le_one_right (by positivity) htri).trans hC),
    ?_, ?_, ?_,
    (integral_sq_sub_cavityW_erase_le_uniformCost hγ' hi hj₀ hgap' hγs).trans hC,
    fun l hl => (integral_sq_sub_cavityW_erase_row_le_uniformCost hγ' hi hl hgap'' hγs).trans hC⟩
  · exact (integral_sq_cavityR_le (hPos.mono fun _ ht => ht.1.le) hj₀ hj).trans
      ((one_div_le_one_div_of_le hn (by linarith)).trans hNle)
  · exact (integral_sq_sub_cavityU_erase_le (hPos.mono fun _ ht => ht.1) hj₀ hj).trans
      ((one_div_le_one_div_of_le hn hnT).trans hNle)
  · exact (integral_sq_sub_cavityU_erase_row_le (hPos.mono fun _ ht => ht.1) hi
      (mem_of_mem_erase hj)).trans ((one_div_le_one_div_of_le hn (by linarith)).trans hNle)

end SpinGlasses

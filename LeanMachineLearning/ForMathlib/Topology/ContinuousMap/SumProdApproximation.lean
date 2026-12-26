/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Topology.ContinuousMap.MvPolynomialApproximation
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Support

/-!
# Approximation by sums of products of smooth functions of one variable

A continuous function vanishing outside a box is uniformly approximated on the whole space by
finite sums of products of smooth compactly supported functions of the single coordinates
(`ContinuousMap.exists_sum_prod_contDiff_hasCompactSupport_abs_sub_le`): Weierstrass on a larger
box, then multiplication of the monomials by a smooth cut-off in each coordinate.
A bounded continuous function is approximated in the same way up to an additional error
`m ∑_s exp |x_s|`, with `m > 0` as small as we like
(`ContinuousMap.exists_sum_prod_contDiff_abs_sub_le_add_exp`).
-/

@[expose] public section

open MvPolynomial
open scoped ContDiff

universe u

namespace ContinuousMap

variable {S : Type u} [Fintype S]

/-- The smooth cut-off equal to `1` on `[-(|R| + 1), |R| + 1]` and supported in
`[-(|R| + 2), |R| + 2]`. -/
noncomputable def cutoff (R : ℝ) : ContDiffBump (0 : ℝ) :=
  ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩

theorem cutoff_rIn (R : ℝ) : (cutoff R).rIn = |R| + 1 := rfl

theorem cutoff_rOut (R : ℝ) : (cutoff R).rOut = |R| + 2 := rfl

/-- **A polynomial approximation is kept by a cut-off.** If `U` vanishes as soon as one coordinate
has absolute value at least `R` and `P` approximates `U` within `ε` on the cube of radius
`|R| + 2`, then `(∏_s χ (x_s)) P (x)` approximates `U` within `ε` on the whole space. -/
theorem abs_sub_prod_cutoff_mul_eval_le {U : (S → ℝ) → ℝ} {R : ℝ}
    (hR : ∀ x : S → ℝ, (∃ s, R ≤ |x s|) → U x = 0) {ε : ℝ} (hε : 0 < ε)
    {P : MvPolynomial S ℝ}
    (hP : ∀ x ∈ Set.pi Set.univ (fun _ : S => Set.Icc (-(|R| + 2)) (|R| + 2)),
      |MvPolynomial.eval x P - U x| < ε) (x : S → ℝ) :
    |U x - (∏ s, cutoff R (x s)) * MvPolynomial.eval x P| ≤ ε := by
  let χ := cutoff R
  have hχ0 : ∀ t, 0 ≤ χ t := fun t => χ.nonneg
  have hχ1 : ∀ t, χ t ≤ 1 := fun t => χ.le_one
  have hprod1 : (∏ s, χ (x s)) ≤ 1 :=
    Finset.prod_le_one₀ (fun s _ => hχ0 _) fun s _ => hχ1 _
  have hprod0 : 0 ≤ ∏ s, χ (x s) := Finset.prod_nonneg fun s _ => hχ0 _
  by_cases h1 : ∀ s, |x s| ≤ |R| + 1
  · have : ∏ s, χ (x s) = 1 := Finset.prod_eq_one fun s _ => by
      apply χ.one_of_mem_closedBall
      simpa [Real.dist_eq, χ, cutoff_rIn] using h1 s
    rw [this, one_mul]
    by_cases hxK : ∀ s, |x s| ≤ |R| + 2
    · have := hP x (by
        intro s _
        exact abs_le.1 (hxK s))
      rw [abs_sub_comm]
      exact this.le
    · exfalso
      push Not at hxK
      obtain ⟨s, hs⟩ := hxK
      linarith [h1 s]
  · push Not at h1
    obtain ⟨s, hs⟩ := h1
    have hU0 : U x = 0 := hR x ⟨s, by linarith [le_abs_self R]⟩
    rw [hU0, zero_sub, abs_neg, abs_mul, abs_of_nonneg hprod0]
    by_cases hxK : ∀ s, |x s| < |R| + 2
    · have := hP x (by
        intro s _
        exact ⟨(abs_lt.1 (hxK s)).1.le, (abs_lt.1 (hxK s)).2.le⟩)
      rw [hU0] at this
      calc (∏ s, χ (x s)) * |MvPolynomial.eval x P| ≤ 1 * |MvPolynomial.eval x P| :=
            mul_le_mul_of_nonneg_right hprod1 (abs_nonneg _)
        _ ≤ ε := by rw [one_mul]; simpa using this.le
    · push Not at hxK
      obtain ⟨s', hs'⟩ := hxK
      have : ∏ s, χ (x s) = 0 := Finset.prod_eq_zero (Finset.mem_univ s') (by
        apply χ.zero_of_le_dist
        simpa [Real.dist_eq, χ, cutoff_rOut] using hs')
      rw [this]
      simpa using hε.le



/-- **Uniform approximation by sums of products of smooth compactly supported functions of one
variable.** Finitely many continuous functions on `S → ℝ` that vanish as soon as one coordinate has
absolute value at least `R` are, for every `ε > 0`, simultaneously and uniformly on the whole space
within `ε` of finite sums `∑_a c_{j a} ∏_s g_{a,s} (x_s)` with the same functions `g_{a,s}`, each
smooth with compact support. -/
theorem exists_sum_prod_contDiff_hasCompactSupport_abs_sub_le {J : Type*} [Finite J]
    {U : J → (S → ℝ) → ℝ} (hU : ∀ j, Continuous (U j)) {R : ℝ}
    (hR : ∀ j (x : S → ℝ), (∃ s, R ≤ |x s|) → U j x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : Type u) (_ : Fintype A) (c : J → A → ℝ) (g : A → S → ℝ → ℝ),
      (∀ a s, ContDiff ℝ ∞ (g a s)) ∧ (∀ a s, HasCompactSupport (g a s)) ∧
        ∀ j (x : S → ℝ), |U j x - ∑ a, c j a * ∏ s, g a s (x s)| ≤ ε := by
  have hP := fun j => exists_mvPolynomial_abs_sub_lt (hU j)
    (K := Set.pi Set.univ fun _ : S => Set.Icc (-(|R| + 2)) (|R| + 2))
    (isCompact_univ_pi fun _ => isCompact_Icc) hε
  choose P hP using hP
  classical
  have := Fintype.ofFinite J
  let F : Finset (S →₀ ℕ) := Finset.univ.biUnion fun j => (P j).support
  refine ⟨{μ // μ ∈ F}, inferInstance, fun j μ => (P j).coeff μ.val,
    fun μ s t => cutoff R t * t ^ (μ.val s), fun μ s => ?_, fun μ s => ?_, fun j x => ?_⟩
  · exact ((cutoff R).contDiff (n := ⊤)).mul (contDiff_id.pow _)
  · exact (cutoff R).hasCompactSupport.mul_right
  · have hsum : ∑ μ : {μ // μ ∈ F}, (P j).coeff μ.val * ∏ s, cutoff R (x s) * x s ^ (μ.val s) =
        (∏ s, cutoff R (x s)) * MvPolynomial.eval x (P j) := by
      rw [Finset.sum_coe_sort F (fun μ => (P j).coeff μ * ∏ s, cutoff R (x s) * x s ^ (μ s)),
        MvPolynomial.eval_eq', Finset.mul_sum]
      rw [← Finset.sum_subset (s₁ := (P j).support) (fun μ hμ => Finset.mem_biUnion.2
        ⟨j, Finset.mem_univ _, hμ⟩) (fun μ _ hμ => by
          rw [MvPolynomial.notMem_support_iff.1 hμ]; simp)]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.prod_mul_distrib]
      ring
    simp only [hsum]
    exact abs_sub_prod_cutoff_mul_eval_le (hR j) hε (hP j) x

end ContinuousMap

/-- **A smooth compactly supported function has bounded derivatives up to order two.** -/
theorem exists_abs_le_of_contDiff_hasCompactSupport {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) :
    ∃ D : ℝ, 0 ≤ D ∧ (∀ x, |g x| ≤ D) ∧ (∀ x, |deriv g x| ≤ D) ∧
      ∀ x, |deriv (deriv g) x| ≤ D := by
  have h1 : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
  have h2 : ContDiff ℝ ∞ (deriv (deriv g)) := (contDiff_infty_iff_deriv.1 h1).2
  obtain ⟨D₀, h0⟩ := hg.continuous.bounded_above_of_compact_support hc
  obtain ⟨D₁, h1'⟩ := h1.continuous.bounded_above_of_compact_support hc.deriv
  obtain ⟨D₂, h2'⟩ := h2.continuous.bounded_above_of_compact_support hc.deriv.deriv
  refine ⟨|D₀| + |D₁| + |D₂|, by positivity, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have := h0 x
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self D₀, abs_nonneg D₁, abs_nonneg D₂]
  · have := h1' x
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self D₁, abs_nonneg D₀, abs_nonneg D₂]
  · have := h2' x
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self D₂, abs_nonneg D₀, abs_nonneg D₁]

section Truncation

open ContinuousMap

variable {S : Type*} [Fintype S]

/-- **Truncation of a bounded function by a product of cut-offs.** For `|U| ≤ C` and
`Ucut x = U x ∏_s χ (x_s)`, `|U x - Ucut x| ≤ C ∑_s exp (|x_s| - (|R| + 1))`, `|Ucut| ≤ C`,
and `Ucut` vanishes as soon as one coordinate has absolute value at least `|R| + 2`. -/
theorem abs_sub_mul_prod_cutoff_le {U : (S → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hUb : ∀ x, |U x| ≤ C) (R : ℝ) (x : S → ℝ) :
    |U x - U x * ∏ s, cutoff R (x s)| ≤ C * ∑ s, Real.exp (|x s| - (|R| + 1)) := by
  have hχ0 : ∀ t, 0 ≤ cutoff R t := fun t => (cutoff R).nonneg
  have hχ1 : ∀ t, cutoff R t ≤ 1 := fun t => (cutoff R).le_one
  by_cases h1 : ∀ s, |x s| ≤ |R| + 1
  · have : ∏ s, cutoff R (x s) = 1 := Finset.prod_eq_one fun s _ => by
      apply (cutoff R).one_of_mem_closedBall
      simpa [Real.dist_eq, cutoff_rIn] using h1 s
    rw [this]
    simp only [mul_one, sub_self, abs_zero]
    positivity
  · push Not at h1
    obtain ⟨s, hs⟩ := h1
    have hp0 : 0 ≤ ∏ s, cutoff R (x s) := Finset.prod_nonneg fun s _ => hχ0 _
    have hp1 : ∏ s, cutoff R (x s) ≤ 1 :=
      Finset.prod_le_one₀ (fun s _ => hχ0 _) fun s _ => hχ1 _
    calc |U x - U x * ∏ s, cutoff R (x s)| = |U x| * (1 - ∏ s, cutoff R (x s)) := by
          rw [← mul_one_sub, abs_mul, abs_of_nonneg (sub_nonneg.2 hp1)]
      _ ≤ C * 1 := mul_le_mul (hUb x) (by linarith) (by linarith) hC
      _ ≤ C * Real.exp (|x s| - (|R| + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ hC
          exact Real.one_le_exp (by linarith)
      _ ≤ C * ∑ s, Real.exp (|x s| - (|R| + 1)) :=
          mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun s => Real.exp (|x s| -
            (|R| + 1))) (fun s _ => (Real.exp_pos _).le) (Finset.mem_univ s)) hC

/-- For `C ≥ 0` and `m > 0` there is `R ≥ 0` with `C exp (-(R + 1)) ≤ m`. -/
theorem exists_mul_exp_neg_le {C m : ℝ} (hC : 0 ≤ C) (hm : 0 < m) :
    ∃ R : ℝ, 0 ≤ R ∧ C * Real.exp (-(R + 1)) ≤ m := by
  refine ⟨C / m, by positivity, ?_⟩
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), ← div_le_iff₀' hm]
  linarith [Real.add_one_le_exp (C / m + 1)]

/-- **Approximation of bounded continuous functions by sums of products.** Finitely many continuous
functions on `S → ℝ` bounded by `C` are, for all `η, m > 0`, simultaneously within
`η + m ∑_s exp |x_s|` of finite sums `∑_a c_{j a} ∏_s g_{a,s} (x_s)` bounded by `C + η`, with the
same functions `g_{a,s}`, each smooth with compact support. -/
theorem _root_.ContinuousMap.exists_sum_prod_contDiff_abs_sub_le_add_exp {S : Type u} [Fintype S]
    {J : Type*} [Finite J] {U : J → (S → ℝ) → ℝ} (hU : ∀ j, Continuous (U j)) {C : ℝ} (hC : 0 ≤ C)
    (hUb : ∀ j x, |U j x| ≤ C) {η m : ℝ} (hη : 0 < η) (hm : 0 < m) :
    ∃ (A : Type u) (_ : Fintype A) (c : J → A → ℝ) (g : A → S → ℝ → ℝ),
      (∀ a s, ContDiff ℝ ∞ (g a s)) ∧ (∀ a s, HasCompactSupport (g a s)) ∧
        (∀ j (x : S → ℝ), |∑ a, c j a * ∏ s, g a s (x s)| ≤ C + η) ∧
        ∀ j (x : S → ℝ), |U j x - ∑ a, c j a * ∏ s, g a s (x s)| ≤
          η + m * ∑ s, Real.exp |x s| := by
  obtain ⟨R, hR0, hR⟩ := exists_mul_exp_neg_le hC hm
  have hcut (j) : Continuous fun x : S → ℝ => U j x * ∏ s, cutoff R (x s) :=
    (hU j).mul (continuous_finsetProd _ fun s _ =>
      (cutoff R).continuous.comp (continuous_apply s))
  have hvan (j) (x : S → ℝ) (h : ∃ s, |R| + 2 ≤ |x s|) : U j x * ∏ s, cutoff R (x s) = 0 := by
    obtain ⟨s, hs⟩ := h
    have : cutoff R (x s) = 0 :=
      (cutoff R).zero_of_le_dist (by simpa [Real.dist_eq, cutoff_rOut] using hs)
    rw [Finset.prod_eq_zero (Finset.mem_univ s) this, mul_zero]
  have hcutb (j) (x : S → ℝ) : |U j x * ∏ s, cutoff R (x s)| ≤ C := by
    rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun s _ => (cutoff R).nonneg)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one₀
      (fun s _ => (cutoff R).nonneg) fun s _ => (cutoff R).le_one)).trans (hUb j x)
  obtain ⟨A, hA, c, g, hg, hgc, happ⟩ :=
    exists_sum_prod_contDiff_hasCompactSupport_abs_sub_le hcut hvan hη
  refine ⟨A, hA, c, g, hg, hgc, fun j x => ?_, fun j x => ?_⟩
  · linarith [abs_sub_abs_le_abs_sub (∑ a, c j a * ∏ s, g a s (x s))
      (U j x * ∏ s, cutoff R (x s)), abs_sub_comm (∑ a, c j a * ∏ s, g a s (x s))
      (U j x * ∏ s, cutoff R (x s)), happ j x, hcutb j x]
  · have h1 := abs_sub_mul_prod_cutoff_le hC (hUb j) R x
    have h2 : C * ∑ s, Real.exp (|x s| - (|R| + 1)) ≤ m * ∑ s, Real.exp |x s| := by
      simp only [abs_of_nonneg hR0, sub_eq_add_neg, Real.exp_add, ← Finset.sum_mul]
      rw [mul_left_comm, mul_comm m]
      exact mul_le_mul_of_nonneg_left hR (Finset.sum_nonneg fun s _ => (Real.exp_pos _).le)
    linarith [abs_sub_le (U j x) (U j x * ∏ s, cutoff R (x s)) (∑ a, c j a * ∏ s, g a s (x s)),
      happ j x]

end Truncation

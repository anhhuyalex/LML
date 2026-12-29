/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTiltedComparison
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.GaussianConvolution
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.OrthogonalScaling
import LeanMachineLearning.SpinGlasses.Basic
import TauCeti.Algebra.Ring.Int.Units

/-!
# Restricted partition sums and the field comparison (Talagrand, Section 4.4, (4.119)--(4.124))

Fix finite sets of sites `ι` and patterns `κ`, a sign array `η : ι → κ → ℤˣ` and a pivot pattern
`k₀` with `η i k₀ = 1` for all `i`. Write `m σ = N⁻¹ ∑ i, σ i • η i ∈ ℝ^κ` for the magnetization
vector (`hopfieldMagnetization`). For `0 ≤ s ≤ 1` let `S_k = (ℝ ∙ e_k).orthogonalScaling s` be the
linear map that fixes `e_k` and multiplies the other coordinates by `s`. With the rows
`S_{k₀} (η i)` the pattern `k₀` has the coupling `β` and every other pattern has the coupling
`β s²`. The book has `s = 1`.

* `SpinGlasses.hopfieldCoordinateSet`: the spin sets `C_{k,τ}` (4.120).
* `SpinGlasses.sum_const_field_eq`: for the pivot pattern, the field term is `N h m_{k₀} σ`.
* `SpinGlasses.hopfieldMagnetizationGibbs_comp_clm`: the magnetization law of the rows `T (η i)`,
  for a linear map `T`.
* `SpinGlasses.coord_of_norm_orthogonalScaling_sub_le`: if `S_{k₀} (S_{k₀} v)` is within `m / 4` of
  `τ m e_k` and `(k, τ) ≠ (k₀, 1)`, then `τ v_k ≥ 3 m / 4`, `v_{k₀} ≤ m / 4` and
  `‖S_{k₀} v‖ ≤ ‖S_k v‖`.
* `SpinGlasses.measureReal_magnetizationGibbs_ball_le_exp_neg`: (4.123), (4.124) and the selection
  step. If `∑_{C_{k,τ}} exp (β N ‖S_k (m σ)‖² / 2)` is at most `exp (N h m / 4)` times
  `∑_{C_{k₀,1}} exp (β N ‖S_{k₀} (m σ)‖² / 2)`, then the ball `B_{k,τ}` of radius `m / 4` around
  `τ m e_k` has Gibbs mass at most `exp (-N h m / 4)`.
-/

@[expose] public section

open MeasureTheory Finset
open Submodule (orthogonalScaling)
open scoped RealInnerProductSpace

namespace SpinGlasses

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The magnetization vector `m σ = N⁻¹ ∑ i, σ i • η i` of a spin configuration, for the rows
`η i = (η i k)ₖ` of a sign array (Talagrand (4.32)). -/
noncomputable def hopfieldMagnetization (η : ι → κ → ℤˣ) (σ : ι → ℤˣ) : EuclideanSpace ℝ κ :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) •
    (WithLp.toLp 2 fun k => (((η i k : ℤˣ) : ℤ) : ℝ) : EuclideanSpace ℝ κ)

omit [Fintype κ] in
/-- The defining formula of `hopfieldMagnetization`, for rewriting. -/
theorem hopfieldMagnetization_def (η : ι → κ → ℤˣ) (σ : ι → ℤˣ) :
    hopfieldMagnetization η σ = (Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) •
      (WithLp.toLp 2 fun k => (((η i k : ℤˣ) : ℤ) : ℝ) : EuclideanSpace ℝ κ) := rfl

omit [Fintype κ] in
/-- The `k`-th coordinate of the magnetization is `N⁻¹ ∑ i, η i k σ i`. -/
theorem hopfieldMagnetization_apply (η : ι → κ → ℤˣ) (σ : ι → ℤˣ) (k : κ) :
    hopfieldMagnetization η σ k =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, (((η i k : ℤˣ) : ℤ) : ℝ) * ((σ i : ℤ) : ℝ) := by
  simp only [hopfieldMagnetization_def, PiLp.smul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

omit [Fintype κ] in
/-- **Each coordinate of the magnetization lies in `[-1, 1]`**, as an overlap of two sign
vectors (`abs_inv_mul_units_dotProduct_le_one`). -/
theorem abs_hopfieldMagnetization_apply_le_one (η : ι → κ → ℤˣ) (σ : ι → ℤˣ) (k : κ) :
    |hopfieldMagnetization η σ k| ≤ 1 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [hopfieldMagnetization_apply]
  rw [hopfieldMagnetization_apply]
  exact abs_inv_mul_units_dotProduct_le_one le_rfl _ _

open Classical in
/-- **The spin set `C_{k,τ}` of (4.120):** the signed `k`-th coordinate of the magnetization is
at least `t`. -/
noncomputable def hopfieldCoordinateSet (η : ι → κ → ℤˣ) (t : ℝ) (k : κ) (τ : ℤˣ) :
    Finset (ι → ℤˣ) :=
  Finset.univ.filter fun σ => t ≤ ((τ : ℤ) : ℝ) * hopfieldMagnetization η σ k

omit [Fintype κ] in
/-- Membership in `C_{k,τ}`, for rewriting. -/
theorem mem_hopfieldCoordinateSet (η : ι → κ → ℤˣ) (t : ℝ) (k : κ) (τ : ℤˣ) (σ : ι → ℤˣ) :
    σ ∈ hopfieldCoordinateSet η t k τ ↔ t ≤ ((τ : ℤ) : ℝ) * hopfieldMagnetization η σ k := by
  simp [hopfieldCoordinateSet]

/-- A coordinate of `v - c eₖ` is at most its norm. -/
theorem abs_coord_sub_le_norm [DecidableEq κ] (v : EuclideanSpace ℝ κ) (c : ℝ) (k j : κ) :
    |v j - if j = k then c else 0| ≤ ‖v - c • EuclideanSpace.single k (1 : ℝ)‖ := by
  have := PiLp.norm_apply_le (v - c • EuclideanSpace.single k (1 : ℝ)) j
  simpa [PiLp.single_apply, Real.norm_eq_abs] using this

/-- **The points near a center other than `m e_{k₀}`** (the step before (4.124)). Let `0 ≤ s ≤ 1`
and let `S_k` fix `e_k` and multiply the other coordinates by `s`. If `S_{k₀} (S_{k₀} v)` is within
`m / 4` of `τ m e_k`, with `(k, τ) ≠ (k₀, 1)`, then `τ v_k ≥ 3 m / 4` and `v_{k₀} ≤ m / 4`, and
`‖S_{k₀} v‖ ≤ ‖S_k v‖`, since `|v_{k₀}| ≤ |v_k|`. -/
theorem coord_of_norm_orthogonalScaling_sub_le [DecidableEq κ] {m s : ℝ} (hm : 0 < m) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) {k₀ k : κ} {τ : ℤˣ} (hne : (k, τ) ≠ (k₀, 1)) {v : EuclideanSpace ℝ κ}
    (hv : ‖orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
        (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s v) -
      (((τ : ℤ) : ℝ) * m) • EuclideanSpace.single k (1 : ℝ)‖ ≤ m / 4) :
    3 * m / 4 ≤ ((τ : ℤ) : ℝ) * v k ∧ v k₀ ≤ m / 4 ∧
      ‖orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s v‖ ^ 2 ≤
        ‖orthogonalScaling (ℝ ∙ EuclideanSpace.single k (1 : ℝ)) s v‖ ^ 2 := by
  rw [Submodule.orthogonalScaling_comp_apply] at hv
  have h1 := abs_le.1 ((abs_coord_sub_le_norm _ (((τ : ℤ) : ℝ) * m) k k).trans hv)
  have h2 := abs_le.1 ((abs_coord_sub_le_norm _ (((τ : ℤ) : ℝ) * m) k k₀).trans hv)
  simp only [Submodule.orthogonalScaling_single_apply, ite_true] at h1 h2
  by_cases hk : k = k₀
  · subst hk
    have hτ : τ = -1 := (Int.units_eq_one_or τ).resolve_left fun h => hne (by rw [h])
    simp only [ite_true, hτ, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h1 ⊢
    exact ⟨by linarith [h1.2], by linarith [h1.2], le_rfl⟩
  · simp only [hk, Ne.symm hk, ite_false, sub_zero] at h1 h2
    have hs2 : s * s ≤ 1 := (mul_le_of_le_one_left hs0 hs1).trans hs1
    have h3 : 3 * m / 4 ≤ ((τ : ℤ) : ℝ) * v k := by
      have h4 : 3 * m / 4 ≤ s * s * (((τ : ℤ) : ℝ) * v k) := by
        rcases Int.units_eq_one_or τ with h | h <;> simp only [h, Units.val_one, Units.val_neg,
          Int.cast_one, Int.cast_neg, one_mul, neg_mul] at h1 ⊢ <;> linarith [h1.1, h1.2]
      have h5 : 0 ≤ ((τ : ℤ) : ℝ) * v k := by
        by_contra h
        linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs0 hs0) (not_le.1 h).le]
      exact h4.trans (mul_le_of_le_one_left h5 hs2)
    refine ⟨h3, h2.2, ?_⟩
    simp only [Submodule.norm_sq_orthogonalScaling_single]
    have h6 : v k₀ ^ 2 ≤ v k ^ 2 := by
      have h7 : v k ^ 2 = (((τ : ℤ) : ℝ) * v k) ^ 2 := by
        rw [mul_pow, sq ((τ : ℤ) : ℝ), Int.cast_units_mul_self, one_mul]
      rw [h7]
      exact sq_le_sq' (by linarith [h2.1]) (by linarith [h2.2])
    have h8 : 0 ≤ 1 - s ^ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h6 h8]

omit [Fintype κ] in
/-- **The field term for the pivot pattern.** If `η i k₀ = 1` for all `i` and `N > 0`, then
`∑ i, h σ i = N h m_{k₀} σ`. -/
theorem sum_const_field_eq (h : ℝ) (η : ι → κ → ℤˣ) (k₀ : κ) (hη : ∀ i, η i k₀ = 1)
    (hN : 0 < Fintype.card ι) (σ : ι → ℤˣ) :
    ∑ i, h * ((σ i : ℤ) : ℝ) = Fintype.card ι * h * hopfieldMagnetization η σ k₀ := by
  have hN' : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [hopfieldMagnetization_apply]
  simp only [hη, Units.val_one, Int.cast_one, one_mul]
  rw [← Finset.mul_sum]
  field_simp

/-- **The magnetization law of the rows `T (x i)`**, for a linear map `T`: the magnetization of
these rows is the image by `T` of the magnetization of the rows `x i`. -/
theorem hopfieldMagnetizationGibbs_comp_clm {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
    (T : E →L[ℝ] F) (β : ℝ) (h : ι → ℝ) (x : ι → E) :
    hopfieldMagnetizationGibbs β h (fun i => T (x i)) =
      (Measure.count.tilted fun σ : ι → ℤˣ => β * Fintype.card ι / 2 *
        ‖T ((Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • x i)‖ ^ 2 +
        ∑ i, h i * ((σ i : ℤ) : ℝ)).map fun σ =>
      T ((Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • x i) := by
  simp only [hopfieldMagnetizationGibbs_def, map_smul, map_sum]

/-- **(4.123), (4.124) and the selection step of the proof of Theorem 4.4.3.** Let the pivot pattern
`k₀` be one, let `0 ≤ s ≤ 1`, and let `S_k` fix `e_k` and multiply the other coordinates by `s`. If
`∑_{C_{k,τ}} exp (β N ‖S_k (m σ)‖² / 2) ≤ exp (N h m / 4) ∑_{C_{k₀,1}} exp (β N ‖S_{k₀} (m σ)‖² /
2)` (the two concentration bounds of Lemma 4.4.5 with `u = h m / 8`), then for `(k, τ) ≠ (k₀, 1)`
the magnetization law `G'` of the rows `S_{k₀} (η i)` gives to the set of `x` with `S_{k₀} x` within
`m / 4` of `τ m e_k` at most the mass `exp (-N h m / 4)`. For `s < 1` the comparison uses that the
energy with the coupling `β` on the pattern `k` is larger, on this set, than the energy with the
coupling `β` on the pivot pattern. -/
theorem measureReal_magnetizationGibbs_ball_le_exp_neg [DecidableEq κ] {β h m s : ℝ} (hβ : 0 ≤ β)
    (hh : 0 ≤ h) (hm : 0 < m) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (η : ι → κ → ℤˣ) (k₀ : κ)
    (hη : ∀ i, η i k₀ = 1) (hN : 0 < Fintype.card ι) (k : κ) (τ : ℤˣ) (hne : (k, τ) ≠ (k₀, 1))
    (hS : ∑ σ ∈ hopfieldCoordinateSet η (3 * m / 4) k τ, Real.exp (β * Fintype.card ι / 2 *
          ‖orthogonalScaling (ℝ ∙ EuclideanSpace.single k (1 : ℝ)) s
            (hopfieldMagnetization η σ)‖ ^ 2) ≤
      Real.exp (1 / 4 * (Fintype.card ι * h * m)) *
        ∑ σ ∈ hopfieldCoordinateSet η (3 * m / 4) k₀ 1, Real.exp (β * Fintype.card ι / 2 *
          ‖orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
            (hopfieldMagnetization η σ)‖ ^ 2)) :
    (hopfieldMagnetizationGibbs β (fun _ => h) fun i =>
        orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
          (WithLp.toLp 2 fun k => (((η i k : ℤˣ) : ℤ) : ℝ) : EuclideanSpace ℝ κ)).real
        {x | ‖orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s x -
          (((τ : ℤ) : ℝ) * m) • EuclideanSpace.single k (1 : ℝ)‖ ≤ m / 4} ≤
      Real.exp (-(1 / 4 * (Fintype.card ι * h * m))) := by
  classical
  have hNh : 0 ≤ (Fintype.card ι : ℝ) * h := by positivity
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ κ |
      ‖orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s x -
        (((τ : ℤ) : ℝ) * m) • EuclideanSpace.single k (1 : ℝ)‖ ≤ m / 4} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  rw [hopfieldMagnetizationGibbs_comp_clm, map_measureReal_apply (measurable_of_finite _) hmeas]
  simp only [← hopfieldMagnetization_def, sum_const_field_eq h η k₀ hη hN]
  rw [show ((fun σ => orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
        (hopfieldMagnetization η σ)) ⁻¹' _ : Set (ι → ℤˣ)) = (Finset.univ.filter fun σ =>
        ‖orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
            (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
                (hopfieldMagnetization η σ)) -
          (((τ : ℤ) : ℝ) * m) • EuclideanSpace.single k (1 : ℝ)‖ ≤ m / 4 : Finset (ι → ℤˣ)) by
    ext σ
    simp]
  refine real_count_tilted_le_exp_neg_of_sum_le _ _ _ (fun σ hσ => ?_) (fun σ hσ => ?_)
    (fun σ hσ => ?_) hS
  · exact (mem_hopfieldCoordinateSet _ _ _ _ _).2
      (coord_of_norm_orthogonalScaling_sub_le hm hs0 hs1 hne (Finset.mem_filter.1 hσ).2).1
  · obtain ⟨-, h1, h2⟩ :=
      coord_of_norm_orthogonalScaling_sub_le hm hs0 hs1 hne (Finset.mem_filter.1 hσ).2
    linarith [mul_le_mul_of_nonneg_left h1 hNh,
      mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ β * Fintype.card ι / 2)]
  · have h1 := (mem_hopfieldCoordinateSet _ _ _ _ _).1 hσ
    rw [Units.val_one, Int.cast_one, one_mul] at h1
    linarith [mul_le_mul_of_nonneg_left h1 hNh]

end SpinGlasses

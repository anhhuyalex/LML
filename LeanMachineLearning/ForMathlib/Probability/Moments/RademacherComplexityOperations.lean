/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Algebra.BigOperators.Expect
public import TauCeti.Statistics.Learning.Rademacher.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Operations on classes of functions and the empirical Rademacher complexity

How the empirical Rademacher complexity of a class changes if the class is replaced by a subclass,
by its convex hull, by an affine image or by a finite union. All statements are for arbitrary
classes, and the complexity is an extended real number.

* `TauCeti.empiricalRademacherComplexity_le_of_forall_selection`: it is enough to bound the average
  of the signed sums for every choice of one member of the class for each sign vector. So a bound
  for finite classes which does not depend on the number of members holds for all classes.
* `TauCeti.empiricalRademacherComplexity_comp_left_le`,
  `TauCeti.empiricalRademacherComplexity_nonneg`: subclasses, and nonempty classes.
* `TauCeti.empiricalRademacherComplexity_le_of_mem_closure_convexHull`,
  `TauCeti.empiricalRademacherComplexity_convexHull`: the convex hull has the same complexity.
* `TauCeti.empiricalRademacherComplexity_const_mul_add`: scaling and translation.
* `TauCeti.empiricalRademacherComplexity_sigma_le`: finite unions.

## References

* M. Telgarsky, *Deep learning theory lecture notes* (2021), Lemma 14.1.
* P. L. Bartlett and S. Mendelson, *Rademacher and Gaussian complexities: risk bounds and structural
  results*, JMLR 3 (2002), Theorem 12.
-/

public section

open Finset Set
open scoped BigOperators

/-- **Exchanging a finite sum and suprema.** If `∑ i ∈ s, g i (τ i) ≤ c` for every choice function
`τ`, then the sum over `s` of the suprema of `g i` is at most `c`. -/
theorem EReal.sum_iSup_coe_le_of_forall_sum_le {ι T : Type*} [Nonempty T] {s : Finset ι}
    {g : ι → T → ℝ} {c : ℝ} (h : ∀ τ : ι → T, ∑ i ∈ s, g i (τ i) ≤ c) :
    ∑ i ∈ s, ⨆ t, (g i t : EReal) ≤ c := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simpa using h fun _ ↦ Classical.arbitrary T
  | insert a s ha ih =>
    have h₁ (t : T) : ∑ i ∈ s, ⨆ t, (g i t : EReal) ≤ ((c - g a t : ℝ) : EReal) := ih fun τ ↦ by
      have h₂ := h (Function.update τ a t)
      rw [sum_insert ha, Function.update_self, sum_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]] at h₂
      linarith
    obtain ⟨t₀⟩ := ‹Nonempty T›
    have h₀ : ((∑ i ∈ s, g i t₀ : ℝ) : EReal) ≤ ∑ i ∈ s, ⨆ t, (g i t : EReal) := by
      rw [EReal.coe_finsetSum]
      exact sum_le_sum fun i _ ↦ le_iSup (fun t ↦ (g i t : EReal)) t₀
    lift ∑ i ∈ s, ⨆ t, (g i t : EReal) to ℝ using
      ⟨ne_top_of_le_ne_top (EReal.coe_ne_top _) (h₁ t₀),
        ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h₀⟩ with r hr
    rw [sum_insert ha, ← hr]
    calc (⨆ t, (g a t : EReal)) + r ≤ ((c - r : ℝ) : EReal) + r := by
          gcongr
          refine iSup_le fun t ↦ EReal.coe_le_coe_iff.2 ?_
          linarith [EReal.coe_le_coe_iff.1 (h₁ t)]
      _ = c := by rw [← EReal.coe_add, _root_.sub_add_cancel]

namespace TauCeti

variable {S T Z : Type*} {n : ℕ} {f : T → Z → ℝ}

/-- **Reduction to selections.** If for every choice of a member `τ σ` of the class for each sign
vector `σ` the average of the signed sums `∑ i, σ i * f (τ σ) (z i)` is at most `R`, then the
empirical Rademacher complexity is at most `R / n`. A selection has finitely many values. -/
theorem empiricalRademacherComplexity_le_of_forall_selection {z : Fin n → Z} {R : ℝ}
    (h : ∀ τ : (Fin n → Bool) → T, 𝔼 σ, ∑ i, labelSign (σ i) * f (τ σ) (z i) ≤ R) :
    empiricalRademacherComplexity f z ≤ ((R / n : ℝ) : EReal) := by
  cases isEmpty_or_nonempty T with
  | inl _ => simp
  | inr _ =>
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    have hsum := EReal.sum_iSup_coe_le_of_forall_sum_le (s := (Finset.univ : Finset (Fin n → Bool)))
      (g := fun σ t ↦ (n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i)) (c := 2 ^ n * (R / n))
      fun τ ↦ by
        have h₁ := h τ
        rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ (by positivity)] at h₁
        rw [← Finset.mul_sum]
        calc (n : ℝ)⁻¹ * ∑ σ, ∑ i, labelSign (σ i) * f (τ σ) (z i)
            ≤ (n : ℝ)⁻¹ * (R * (Fintype.card (Fin n → Bool) : ℝ)) := by gcongr
          _ = 2 ^ n * (R / n) := by simp; ring
    rw [empiricalRademacherComplexity_def]
    calc _ ≤ (((2 : ℝ) ^ n)⁻¹ : ℝ) * ((2 ^ n * (R / n) : ℝ) : EReal) :=
          mul_le_mul_of_nonneg_left hsum (EReal.coe_nonneg.2 (by positivity))
      _ = _ := by rw [← EReal.coe_mul, inv_mul_cancel_left₀ h2.ne']

/-- A subclass has a smaller empirical Rademacher complexity. -/
theorem empiricalRademacherComplexity_comp_left_le (f : T → Z → ℝ) (g : S → T) (z : Fin n → Z) :
    empiricalRademacherComplexity (fun s ↦ f (g s)) z ≤ empiricalRademacherComplexity f z := by
  simp only [empiricalRademacherComplexity_def]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦
    iSup_comp_le (fun t ↦ (((n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i) : ℝ) : EReal)) g)
    (EReal.coe_nonneg.2 (by positivity))

/-- The empirical Rademacher complexity of a nonempty class is nonnegative. -/
theorem empiricalRademacherComplexity_nonneg [Nonempty T] (f : T → Z → ℝ) (z : Fin n → Z) :
    0 ≤ empiricalRademacherComplexity f z := by
  obtain ⟨t⟩ := ‹Nonempty T›
  simpa using empiricalRademacherComplexity_comp_left_le f (fun _ : Unit ↦ t) z

/-- If the values on the sample of every member of the class `g` are in the closed convex hull of
the vectors of values of `f`, then the complexity of `g` is at most the complexity of `f`. -/
theorem empiricalRademacherComplexity_le_of_mem_closure_convexHull {g : S → Z → ℝ} {z : Fin n → Z}
    (h : ∀ s, (fun i ↦ g s (z i)) ∈ closure (convexHull ℝ (range fun t i ↦ f t (z i)))) :
    empiricalRademacherComplexity g z ≤ empiricalRademacherComplexity f z := by
  simp only [empiricalRademacherComplexity_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ iSup_le fun s ↦ ?_)
    (EReal.coe_nonneg.2 (by positivity))
  let F : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    (n : ℝ)⁻¹ • ∑ i, labelSign (σ i) • LinearMap.proj i
  have hF (v : Fin n → ℝ) : F v = (n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * v i := by
    simp [F, LinearMap.sum_apply]
  have hcont : Continuous F := F.continuous_of_finiteDimensional
  refine le_of_forall_ge fun c hc ↦ ?_
  have hsub : closure (convexHull ℝ (range fun t i ↦ f t (z i))) ⊆ {v | (F v : EReal) ≤ c} := by
    refine closure_minimal (convexHull_min ?_ ?_)
      (isClosed_le (continuous_coe_real_ereal.comp hcont) continuous_const)
    · rintro _ ⟨t, rfl⟩
      simpa only [mem_ofPred_eq, hF] using (iSup_le_iff.1 hc) t
    · induction c with
      | bot => simp [convex_empty]
      | top => simp [convex_univ]
      | coe c => simpa only [EReal.coe_le_coe_iff] using convex_halfSpace_le F.isLinear c
  simpa only [mem_ofPred_eq, hF] using hsub (h s)

/-- **The convex hull of a class has the same empirical Rademacher complexity.** -/
theorem empiricalRademacherComplexity_convexHull (f : T → Z → ℝ) (z : Fin n → Z) :
    empiricalRademacherComplexity (fun g : convexHull ℝ (range f) ↦ (g : Z → ℝ)) z =
      empiricalRademacherComplexity f z := by
  refine le_antisymm (empiricalRademacherComplexity_le_of_mem_closure_convexHull fun g ↦
    subset_closure ?_) (empiricalRademacherComplexity_comp_left_le
      (fun g : convexHull ℝ (range f) ↦ (g : Z → ℝ))
      (fun t ↦ ⟨f t, subset_convexHull ℝ _ (mem_range_self t)⟩) z)
  have h := mem_image_of_mem (LinearMap.funLeft ℝ ℝ z) g.property
  rw [LinearMap.image_convexHull, ← range_comp] at h
  exact h

/-- **Scaling and translation.** The class of the functions `c * f t + u` has the empirical
Rademacher complexity of `f` multiplied by `|c|`. -/
theorem empiricalRademacherComplexity_const_mul_add [Nonempty T] (f : T → Z → ℝ) (c : ℝ)
    (u : Z → ℝ) (z : Fin n → Z) :
    empiricalRademacherComplexity (fun t w ↦ c * f t w + u w) z =
      ((|c| : ℝ) : EReal) * empiricalRademacherComplexity f z := by
  have hle (c : ℝ) (u : Z → ℝ) (f : T → Z → ℝ) :
      empiricalRademacherComplexity (fun t w ↦ c * f t w + u w) z ≤
        ((|c| : ℝ) : EReal) * empiricalRademacherComplexity f z :=
    empiricalRademacherComplexity_comp_le f (fun w r ↦ c * r + u w) ‖c‖₊
      (fun w ↦ LipschitzWith.of_dist_le_mul fun r s ↦ by
        simp only [dist_add_right, Real.dist_eq, ← mul_sub, abs_mul, coe_nnNorm,
          Real.norm_eq_abs, le_refl]) z
  refine (hle c u f).antisymm ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using empiricalRademacherComplexity_nonneg (fun (_ : T) w ↦ u w) z
  · have h := hle c⁻¹ (fun w ↦ -(c⁻¹ * u w)) fun t w ↦ c * f t w + u w
    have hf : (fun t w ↦ c⁻¹ * (c * f t w + u w) + -(c⁻¹ * u w)) = f := by
      ext t w
      field_simp
      ring
    rw [hf] at h
    have hcc : |c| * |c⁻¹| = 1 := by rw [← abs_mul, mul_inv_cancel₀ hc, abs_one]
    calc ((|c| : ℝ) : EReal) * empiricalRademacherComplexity f z
        ≤ ((|c| : ℝ) : EReal) * (((|c⁻¹| : ℝ) : EReal) *
            empiricalRademacherComplexity (fun t w ↦ c * f t w + u w) z) :=
          mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.2 (abs_nonneg c))
      _ = empiricalRademacherComplexity (fun t w ↦ c * f t w + u w) z := by
          rw [← mul_assoc, ← EReal.coe_mul, hcc]
          exact one_mul _

/-- **Finite unions.** Let the supremum of the signed sums of each class `f i` be nonnegative for
all signs. This holds if the class contains `0`, or if it is symmetric. Then the complexity of the
union of the classes is at most the sum of the complexities. -/
theorem empiricalRademacherComplexity_sigma_le {I : Type*} [Fintype I] {T : I → Type*}
    (f : ∀ i, T i → Z → ℝ) (z : Fin n → Z) (h0 : ∀ i (σ : Fin n → Bool),
      0 ≤ ⨆ t, (((n : ℝ)⁻¹ * ∑ k, labelSign (σ k) * f i t (z k) : ℝ) : EReal)) :
    empiricalRademacherComplexity (fun p : Σ i, T i ↦ f p.1 p.2) z ≤
      ∑ i, empiricalRademacherComplexity (f i) z := by
  simp only [empiricalRademacherComplexity_def]
  rw [← EReal.mul_sum_of_nonneg_of_ne_top (EReal.coe_nonneg.2 (by positivity))
    (EReal.coe_ne_top _), Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ iSup_le fun p ↦ ?_)
    (EReal.coe_nonneg.2 (by positivity))
  exact (le_iSup (fun t ↦ (((n : ℝ)⁻¹ * ∑ k, labelSign (σ k) * f p.1 t (z k) : ℝ) : EReal))
    p.2).trans (Finset.single_le_sum (f := fun i ↦ ⨆ t,
      (((n : ℝ)⁻¹ * ∑ k, labelSign (σ k) * f i t (z k) : ℝ) : EReal)) (fun i _ ↦ h0 i σ)
      (Finset.mem_univ p.1))

end TauCeti

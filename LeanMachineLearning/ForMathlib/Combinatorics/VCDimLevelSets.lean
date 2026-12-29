/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Combinatorics.SetFamily.VCDimSet
import LeanMachineLearning.ForMathlib.Combinatorics.FatShatteringExamples
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The VC dimension of level sets, half-spaces and balls

Let `V` be a space of functions on `X` of finite dimension `d`, with values in a linearly ordered
field, and let `g` be any function. The sets `{x | 0 ≤ g x + f x}`, `f ∈ V`, have VC dimension
exactly `d`, whatever the function `g` is. Half-spaces and balls are of this form.

* The half-spaces `{x | a ≤ φ x}` of a space of dimension `d` are the sets `{x | 0 ≤ f x}` for `f`
  in the space of affine functions, of dimension `d + 1`.
* A point `x` is in the ball with centre `z` and radius `r ≥ 0` if and only if
  `0 ≤ - ‖x‖ ^ 2 + (2 ⟪z, x⟫ + r ^ 2 - ‖z‖ ^ 2)`. Here `g = - ‖·‖ ^ 2`, and `f` is again affine.
  This is why the VC dimension of the balls is `d + 1`, and not only at most `d + 2`.

## Main results

* `Set.vcDimSet_image_compl`: the complements of a class have the same VC dimension.
* `Set.vcDimSet_image_setOf_nonneg_add`, `Set.vcDimSet_image_setOf_pos_add`: level sets.
* `Set.vcDimSet_range_setOf_le_dual`, `Set.vcDimSet_range_setOf_le_inner`: half-spaces.
* `Set.vcDimSet_range_closedBall`, `Set.vcDimSet_setOf_closedBall`: balls.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.5(b), (c),
  (e).
-/

public section

open Finset Module
open scoped RealInnerProductSpace

namespace Set

/-- The complements of the sets of a class shatter the same finite sets as the class, so they have
the same VC dimension. -/
theorem vcDimSet_image_compl {X : Type*} (C : Set (Set X)) :
    (compl '' C).vcDimSet = C.vcDimSet := by
  classical
  have key (D : Set (Set X)) : D.vcDimSet ≤ (compl '' D).vcDimSet := by
    refine vcDimSet_le_iff.2 fun s hs ↦ card_le_vcDimSet fun u _ ↦ ?_
    obtain ⟨A, hA, h⟩ := hs (s \ u) Finset.sdiff_subset
    refine ⟨Aᶜ, mem_image_of_mem _ hA, fun x hx ↦ ?_⟩
    simp [h x hx, hx]
  refine le_antisymm ?_ (key C)
  simpa only [compl_compl_image] using key (compl '' C)

section LevelSets

variable {K X : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A linear functional on `K ^ I` which is nonzero and constant and nonpositive on a class of
vectors prevents the class from realizing all patterns of signs. -/
private lemma false_of_forall_sum_mul_eq {ι : Type*} [Fintype ι] {c : ι → K} {γ : K} (hc : c ≠ 0)
    (hγ : γ ≤ 0) {G : Set (ι → K)} (hG : ∀ y ∈ G, ∑ i, y i * c i = γ)
    (h : ∀ u : Set ι, ∃ y ∈ G, ∀ i, 0 ≤ y i ↔ i ∈ u) : False := by
  obtain ⟨y, hy, hyu⟩ := h {i | 0 ≤ c i}
  have hy0 (i : ι) : 0 ≤ y i * c i := by
    rcases le_or_gt 0 (c i) with hi | hi
    · exact mul_nonneg ((hyu i).2 hi) hi
    · exact mul_nonneg_of_nonpos_of_nonpos (not_le.1 fun h' ↦ hi.not_ge ((hyu i).1 h')).le hi.le
  have hγ0 : γ = 0 := hγ.antisymm (hG y hy ▸ sum_nonneg fun i _ ↦ hy0 i)
  have hc0 (i : ι) : 0 ≤ c i := by
    by_contra! hi
    have h0 := (sum_eq_zero_iff_of_nonneg fun i _ ↦ hy0 i).1 ((hG y hy).trans hγ0) i
      (Finset.mem_univ i)
    exact (mul_pos_of_neg_of_neg (not_le.1 fun h' ↦ hi.not_ge ((hyu i).1 h')) hi).ne' h0
  obtain ⟨z, hz, hzu⟩ := h ∅
  have hz0 (i : ι) : z i < 0 := not_le.1 fun h' ↦ (hzu i).1 h'
  refine hc (funext fun i ↦ ?_)
  have h0 := (sum_eq_zero_iff_of_nonpos fun i _ ↦
    mul_nonpos_of_nonpos_of_nonneg (hz0 i).le (hc0 i)).1 ((hG z hz).trans hγ0) i (Finset.mem_univ i)
  exact (mul_eq_zero.1 h0).resolve_left (hz0 i).ne

/-- **The VC dimension of level sets** (van Handel, Problem 7.5(e), with a fixed function added).
For a space `V` of functions of finite dimension and any function `g`, the sets
`{x | 0 ≤ g x + f x}`, `f ∈ V`, have VC dimension exactly the dimension of `V`. -/
theorem vcDimSet_image_setOf_nonneg_add (V : Submodule K (X → K)) [FiniteDimensional K V]
    (g : X → K) :
    ((fun f : X → K ↦ {x | 0 ≤ g x + f x}) '' V).vcDimSet = finrank K V := by
  classical
  refine le_antisymm (vcDimSet_le_iff.2 fun I hI ↦ Nat.cast_le.2 ?_) ?_
  · by_contra! hlt
    let R : V →ₗ[K] I → K := (LinearMap.funLeft K K ((↑) : I → X)).domRestrict V
    have hR : LinearMap.range R < ⊤ := Submodule.lt_top_of_finrank_lt_finrank <|
      (LinearMap.finrank_range_le R).trans_lt (by simpa using hlt)
    obtain ⟨φ, hφ, hφR⟩ := Submodule.exists_le_ker_of_lt_top _ hR
    wlog hγ : φ (fun i ↦ g i) ≤ 0 generalizing φ
    · exact this (-φ) (neg_ne_zero.2 hφ) (fun y hy ↦ by simpa using hφR hy)
        (by simpa using (not_le.1 hγ).le)
    refine false_of_forall_sum_mul_eq (c := fun i ↦ φ fun j ↦ if i = j then 1 else 0)
      (G := {y | ∃ f ∈ V, y = fun i : I ↦ g i + f i}) (fun h0 ↦ hφ ?_) hγ ?_ fun u ↦ ?_
    · refine LinearMap.ext fun y ↦ ?_
      rw [φ.pi_apply_eq_sum_univ]
      exact sum_eq_zero fun i _ ↦ by simp [congrFun h0 i]
    · rintro _ ⟨f, hf, rfl⟩
      have h1 := φ.pi_apply_eq_sum_univ fun i : I ↦ g i + f i
      have h2 : φ (fun i : I ↦ f i) = 0 := hφR ⟨⟨f, hf⟩, rfl⟩
      have h3 : φ (fun i : I ↦ g i + f i) = φ (fun i ↦ g i) + φ fun i ↦ f i := φ.map_add _ _
      simp only [smul_eq_mul] at h1
      rw [← h1, h3, h2, add_zero]
    · obtain ⟨_, ⟨f, hf, rfl⟩, h⟩ := hI (I.filter fun x ↦ ∃ hx : x ∈ I, ⟨x, hx⟩ ∈ u)
        (filter_subset _ _)
      refine ⟨_, ⟨f, hf, rfl⟩, fun i ↦ (h i i.property).trans ?_⟩
      simp
  · obtain ⟨I, hIV, hI⟩ := V.exists_finset_card_eq_finrank_forall_exists_eq
    refine hIV ▸ card_le_vcDimSet fun u _ ↦ ?_
    obtain ⟨f, hf, hfu⟩ := hI fun x ↦ (if x ∈ u then 0 else -1) - g x
    refine ⟨_, mem_image_of_mem _ hf, fun x hx ↦ ?_⟩
    by_cases hxu : x ∈ u <;> simp [hfu x hx, hxu]

/-- The strict level sets `{x | 0 < g x + f x}`, `f ∈ V`, have VC dimension exactly the dimension
of `V`: they are the complements of the level sets for `-g` and `-f`. -/
theorem vcDimSet_image_setOf_pos_add (V : Submodule K (X → K)) [FiniteDimensional K V]
    (g : X → K) :
    ((fun f : X → K ↦ {x | 0 < g x + f x}) '' V).vcDimSet = finrank K V := by
  rw [← vcDimSet_image_setOf_nonneg_add V (-g), ← vcDimSet_image_compl]
  congr 1
  have h (f : X → K) : {x | 0 < g x + f x}ᶜ = {x | 0 ≤ (-g) x + (-f) x} := by
    ext x
    simp only [mem_compl_iff, mem_ofPred_eq, not_lt, Pi.neg_apply, ← neg_add, neg_nonneg]
  ext s
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨-f, V.neg_mem hf, (h f).symm⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨_, ⟨-f, V.neg_mem hf, rfl⟩, by simp only [h, neg_neg]⟩

/-- **The VC dimension of half-spaces** (van Handel, Problem 7.5(c)): in a space of dimension `d`
over a linearly ordered field it is `d + 1`. -/
theorem vcDimSet_range_setOf_le_dual (K E : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E] :
    (range fun p : Dual K E × K ↦ {x | p.2 ≤ p.1 x}).vcDimSet = finrank K E + 1 := by
  let L : Dual K E × K →ₗ[K] E → K :=
    { toFun := fun p x ↦ p.1 x - p.2
      map_add' := fun p q ↦ funext fun x ↦ by simp; ring
      map_smul' := fun c p ↦ funext fun x ↦ by simp [mul_sub] }
  have hL : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun p hp ↦ ?_
    have h (x : E) : p.1 x - p.2 = 0 := congrFun hp x
    have h2 : p.2 = 0 := by simpa using h 0
    exact Prod.ext (LinearMap.ext fun x ↦ by simpa [h2] using h x) h2
  have h := vcDimSet_image_setOf_nonneg_add (LinearMap.range L) 0
  simp only [LinearMap.finrank_range_of_inj hL, finrank_prod, Subspace.dual_finrank_eq,
    finrank_self, LinearMap.coe_range, ← range_comp] at h
  simpa [Function.comp_def, L] using h

end LevelSets

section InnerProductSpace

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The VC dimension of half-spaces** `{x | a ≤ ⟪z, x⟫}` of a Euclidean space of dimension `d`
is `d + 1`. -/
theorem vcDimSet_range_setOf_le_inner :
    (range fun p : E × ℝ ↦ {x | p.2 ≤ ⟪p.1, x⟫}).vcDimSet = finrank ℝ E + 1 := by
  rw [← vcDimSet_range_setOf_le_dual ℝ E]
  let e : E × ℝ ≃ Dual ℝ E × ℝ := ((InnerProductSpace.toDual ℝ E).toEquiv.trans
    LinearMap.toContinuousLinearMap.symm.toEquiv).prodCongr (Equiv.refl ℝ)
  exact congrArg vcDimSet (e.surjective.range_comp fun p : Dual ℝ E × ℝ ↦ {x | p.2 ≤ p.1 x})

/-- **The VC dimension of closed balls** of a Euclidean space of dimension `d` is `d + 1`. The
radius runs over all real numbers, so the empty set is a ball here. -/
theorem vcDimSet_range_closedBall :
    (range fun p : E × ℝ ↦ Metric.closedBall p.1 p.2).vcDimSet = finrank ℝ E + 1 := by
  let L : E × ℝ →ₗ[ℝ] E → ℝ :=
    { toFun := fun p x ↦ 2 * ⟪p.1, x⟫ + p.2
      map_add' := fun p q ↦ funext fun x ↦ by simp [inner_add_left]; ring
      map_smul' := fun c p ↦ funext fun x ↦ by simp [inner_smul_left]; ring }
  have hL : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun p hp ↦ ?_
    have h (x : E) : 2 * ⟪p.1, x⟫ + p.2 = 0 := congrFun hp x
    have h2 : p.2 = 0 := by simpa using h 0
    exact Prod.ext (by simpa [h2] using h p.1) h2
  have h := vcDimSet_image_setOf_nonneg_add (LinearMap.range L) fun x ↦ -‖x‖ ^ 2
  simp only [LinearMap.finrank_range_of_inj hL, finrank_prod, finrank_self, LinearMap.coe_range,
    ← range_comp] at h
  rw [← Nat.cast_add_one, ← h]
  congr 1
  have key (z x : E) (b : ℝ) :
      0 ≤ -‖x‖ ^ 2 + (2 * ⟪z, x⟫ + b) ↔ ‖x - z‖ ^ 2 ≤ b + ‖z‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm x z]
    constructor <;> intro h <;> linarith
  ext s
  constructor
  · rintro ⟨⟨z, r⟩, rfl⟩
    rcases le_or_gt 0 r with hr | hr
    · refine ⟨(z, r ^ 2 - ‖z‖ ^ 2), Set.ext fun x ↦ (key z x _).trans ?_⟩
      rw [sub_add_cancel, sq_le_sq₀ (norm_nonneg _) hr, mem_closedBall_iff_norm]
    · refine ⟨(z, -1 - ‖z‖ ^ 2), Set.ext fun x ↦ (key z x _).trans ?_⟩
      simp only [sub_add_cancel, Metric.closedBall_eq_empty.2 hr, mem_empty_iff_false, iff_false,
        not_le]
      linarith [sq_nonneg ‖x - z‖]
  · rintro ⟨⟨z, b⟩, rfl⟩
    rcases le_or_gt 0 (b + ‖z‖ ^ 2) with hb | hb
    · refine ⟨(z, √(b + ‖z‖ ^ 2)), Set.ext fun x ↦ Iff.trans ?_ (key z x b).symm⟩
      rw [mem_closedBall_iff_norm, Real.le_sqrt (norm_nonneg _) hb]
    · refine ⟨(z, -1), Set.ext fun x ↦ Iff.trans ?_ (key z x b).symm⟩
      simp only [Metric.closedBall_eq_empty.2 neg_one_lt_zero, mem_empty_iff_false, false_iff,
        not_le]
      exact hb.trans_le (sq_nonneg _)

/-- **The VC dimension of balls with radius at least `0`** (van Handel, Problem 7.5(b), for the
plane) in a Euclidean space of dimension `d ≥ 1` is `d + 1`. A small ball far from a finite set
replaces the empty set. In dimension `0` the only such ball is the whole space, and the VC dimension
is `0`. -/
theorem vcDimSet_setOf_closedBall [Nontrivial E] :
    {s | ∃ z : E, ∃ r ≥ (0 : ℝ), s = Metric.closedBall z r}.vcDimSet = finrank ℝ E + 1 := by
  rw [← vcDimSet_range_closedBall E]
  refine le_antisymm (vcDimSet_mono ?_) (vcDimSet_le_iff.2 fun I hI ↦
    card_le_vcDimSet fun u hu ↦ ?_)
  · rintro _ ⟨z, r, -, rfl⟩
    exact ⟨(z, r), rfl⟩
  obtain ⟨_, ⟨⟨z, r⟩, rfl⟩, h⟩ := hI u hu
  rcases le_or_gt 0 r with hr | hr
  · exact ⟨_, ⟨z, r, hr, rfl⟩, h⟩
  have := Module.Free.infinite ℝ E
  obtain ⟨y, hy⟩ := _root_.Infinite.exists_notMem_finset I
  refine ⟨_, ⟨y, 0, le_rfl, rfl⟩, fun x hx ↦ Iff.trans ?_ (h x hx)⟩
  have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
  simp [hxy, Metric.closedBall_eq_empty.2 hr]

end InnerProductSpace

end Set

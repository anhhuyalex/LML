/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The multilinear extension of a function on the cube

A function `c : (ι → Bool) → E` on the cube extends to all `p : ι → R` by
`∑ q, (∏ i, if q i then p i else 1 - p i) • c q`, the only function that is affine in each
coordinate and equals `c` at the vertices (Owen's multilinear extension). For `p i ∈ [0, 1]` it is
the mean of `c` when the coordinates are independent and `q i` is `true` with probability `p i`.

## Main results

* `multilinearExtension_vertex`: the extension equals `c` at the vertices.
* `multilinearExtension_update`: it is affine in each coordinate.
* `multilinearExtension_comp_update`: fixing a coordinate of `c` moves `p` to a face.
* `HasDerivWithinAt.multilinearExtension`: along a differentiable curve `p`, the derivative is
  `∑ i, p' i • (difference of the extension between the faces pᵢ = 1 and pᵢ = 0)`.

## References

* G. Owen, *Multilinear extensions of games*, Management Science 18 (1972).
-/

public section

open Finset Function

variable {ι R E : Type*} [Fintype ι] [DecidableEq ι]

section CommRing

variable [CommRing R] [AddCommGroup E] [Module R E]

/-- The **multilinear extension** of `c : (ι → Bool) → E`: the mean of `c` under the product
weights `p i` for `true` and `1 - p i` for `false`. -/
def multilinearExtension (c : (ι → Bool) → E) (p : ι → R) : E :=
  ∑ q : ι → Bool, (∏ i, if q i then p i else 1 - p i) • c q

theorem multilinearExtension_def (c : (ι → Bool) → E) (p : ι → R) :
    multilinearExtension c p = ∑ q : ι → Bool, (∏ i, if q i then p i else 1 - p i) • c q :=
  (rfl)

/-- At a vertex of the cube the multilinear extension is the function itself. -/
@[simp]
theorem multilinearExtension_vertex (c : (ι → Bool) → E) (q : ι → Bool) :
    multilinearExtension c (fun i => if q i then (1 : R) else 0) = c q := by
  rw [multilinearExtension_def, Fintype.sum_eq_single q]
  · rw [prod_eq_one fun i _ => by cases q i <;> simp, one_smul]
  · intro r hr
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hr
    rw [prod_eq_zero (mem_univ i), zero_smul]
    cases hq : q i <;> cases hr' : r i <;> simp_all

/-- The product weight after changing one coordinate: the factor of that coordinate splits off. -/
private theorem prod_ite_update (p : ι → R) (q : ι → Bool) (i : ι) (t : R) :
    (∏ j, if q j then update p i t j else 1 - update p i t j) =
      (if q i then t else 1 - t) * ∏ j ∈ univ.erase i, if q j then p j else 1 - p j := by
  rw [← mul_prod_erase univ _ (mem_univ i), update_self]
  refine congrArg _ (prod_congr rfl fun j hj => ?_)
  rw [update_of_ne (ne_of_mem_erase hj)]

/-- The multilinear extension is affine in each coordinate. -/
theorem multilinearExtension_update (c : (ι → Bool) → E) (p : ι → R) (i : ι) (t : R) :
    multilinearExtension c (update p i t) =
      (1 - t) • multilinearExtension c (update p i 0) +
        t • multilinearExtension c (update p i 1) := by
  simp only [multilinearExtension_def, smul_sum, ← sum_add_distrib, smul_smul, ← add_smul]
  refine sum_congr rfl fun q _ => congrArg (· • c q) ?_
  simp only [prod_ite_update]
  cases q i <;> simp

/-- The difference of the multilinear extension between the faces `p i = 1` and `p i = 0`. -/
theorem multilinearExtension_update_one_sub_update_zero (c : (ι → Bool) → E) (p : ι → R) (i : ι) :
    multilinearExtension c (update p i 1) - multilinearExtension c (update p i 0) =
      ∑ q : ι → Bool,
        ((∏ j ∈ univ.erase i, if q j then p j else 1 - p j) * if q i then 1 else -1) • c q := by
  simp only [multilinearExtension_def, ← sum_sub_distrib, ← sub_smul]
  refine sum_congr rfl fun q _ => congrArg (· • c q) ?_
  simp only [prod_ite_update]
  cases q i <;> simp

/-- The multilinear extension of a difference is the difference of the extensions. -/
theorem multilinearExtension_sub (c d : (ι → Bool) → E) (p : ι → R) :
    multilinearExtension (c - d) p = multilinearExtension c p - multilinearExtension d p := by
  simp only [multilinearExtension_def, Pi.sub_apply, smul_sub, sum_sub_distrib]

/-- **Fixing a coordinate of the function** is the same as moving the point to a face of the
cube. -/
theorem multilinearExtension_comp_update (c : (ι → Bool) → E) (p : ι → R) (i : ι) (b : Bool) :
    multilinearExtension (fun q => c (update q i b)) p =
      multilinearExtension c (update p i (if b then 1 else 0)) := by
  set e := Equiv.funSplitAt i Bool with he
  have hsplit (g : (ι → Bool) → E) :
      ∑ q, g q = ∑ r, (g (e.symm (true, r)) + g (e.symm (false, r))) := by
    rw [← e.symm.sum_comp g, Fintype.sum_prod_type, Fintype.sum_bool, sum_add_distrib]
  have hi (a : Bool) (r : {j // j ≠ i} → Bool) : e.symm (a, r) i = a := by
    simp [he, Equiv.funSplitAt_symm_apply]
  have hupd (a : Bool) (r : {j // j ≠ i} → Bool) : update (e.symm (a, r)) i b = e.symm (b, r) := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · rw [update_self, hi]
    · simp [he, Equiv.funSplitAt_symm_apply, hj]
  have hW (a : Bool) (r : {j // j ≠ i} → Bool) :
      (∏ j ∈ univ.erase i, if e.symm (a, r) j then p j else 1 - p j) =
        ∏ j ∈ univ.erase i, if e.symm (false, r) j then p j else 1 - p j := by
    refine prod_congr rfl fun j hj => ?_
    simp [he, Equiv.funSplitAt_symm_apply, ne_of_mem_erase hj]
  have hp (q : ι → Bool) : (∏ j, if q j then p j else 1 - p j) =
      (if q i then p i else 1 - p i) * ∏ j ∈ univ.erase i, if q j then p j else 1 - p j :=
    (mul_prod_erase univ (fun j => if q j then p j else 1 - p j) (mem_univ i)).symm
  rw [multilinearExtension_def, multilinearExtension_def, hsplit, hsplit]
  refine sum_congr rfl fun r _ => ?_
  set W := ∏ j ∈ univ.erase i, if e.symm (false, r) j then p j else 1 - p j with hWdef
  have hl (a : Bool) :
      (∏ j, if e.symm (a, r) j then p j else 1 - p j) • c (update (e.symm (a, r)) i b) =
        ((if a then p i else 1 - p i) * W) • c (e.symm (b, r)) := by
    rw [hupd, hp, hi, hW a]
  have hr (a : Bool) (t : R) :
      (∏ j, if e.symm (a, r) j then update p i t j else 1 - update p i t j) • c (e.symm (a, r)) =
        ((if a then t else 1 - t) * W) • c (e.symm (a, r)) := by
    rw [prod_ite_update, hi, hW a]
  simp only [hl, hr, ← add_smul]
  cases b <;> simp [← add_mul]

/-- A factor `q i` in front of a function that does not depend on the coordinate `i` comes out of
the multilinear extension as `p i`. -/
theorem multilinearExtension_ite_of_update_eq (d : (ι → Bool) → E) (i : ι)
    (hd : ∀ q b, d (update q i b) = d q) (p : ι → R) :
    multilinearExtension (fun q => if q i then d q else 0) p =
      p i • multilinearExtension d p := by
  have h := multilinearExtension_update (fun q => if q i then d q else 0) p i (p i)
  rw [update_eq_self] at h
  have h0 := multilinearExtension_comp_update (fun q => if q i then d q else 0) p i false
  have h1 := multilinearExtension_comp_update (fun q => if q i then d q else 0) p i true
  simp only [update_self, Bool.false_eq_true, ↓reduceIte, hd] at h0 h1
  have hz : multilinearExtension (fun _ : ι → Bool => (0 : E)) p = 0 := by
    simp [multilinearExtension_def]
  replace h0 := h0.symm.trans hz
  calc multilinearExtension (fun q => if q i then d q else 0) p
      = (1 - p i) • (0 : E) + p i • multilinearExtension d p := by rw [h, h0, ← h1]
    _ = p i • multilinearExtension d p := by simp

end CommRing

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **The derivative of the multilinear extension** along a differentiable curve: the partial
derivative in the coordinate `i` is the difference between the faces `pᵢ = 1` and `pᵢ = 0`. -/
theorem HasDerivWithinAt.multilinearExtension {p : 𝕜 → ι → 𝕜} {p' : ι → 𝕜} {s : Set 𝕜} {x : 𝕜}
    (hp : ∀ i, HasDerivWithinAt (fun t => p t i) (p' i) s x) (c : (ι → Bool) → E) :
    HasDerivWithinAt (fun t => _root_.multilinearExtension c (p t))
      (∑ i, p' i • (_root_.multilinearExtension c (update (p x) i 1) -
        _root_.multilinearExtension c (update (p x) i 0))) s x := by
  have hw (q : ι → Bool) (i : ι) : HasDerivWithinAt
      (fun t => if q i then p t i else 1 - p t i) (if q i then p' i else -p' i) s x := by
    cases q i
    · simpa using (hp i).const_sub 1
    · simpa using hp i
  have h := HasDerivWithinAt.fun_sum (u := univ) fun q (_ : q ∈ univ) =>
    (HasDerivWithinAt.fun_finsetProd (u := univ) fun i _ => hw q i).smul_const (c q)
  simp only [← multilinearExtension_def] at h
  refine h.congr_deriv ?_
  simp only [multilinearExtension_update_one_sub_update_zero, sum_smul, smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun q _ => congrArg (· • c q) ?_
  cases q i <;> simp [mul_comm]

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# First-order expansion of a finite product of factors near one

If finitely many factors satisfy `f i = 1 + a i * u + O(u ^ 2)` with `u` bounded, then their
product is `1 + (∑ i, a i) * u + O(u ^ 2)`.
-/

@[expose] public section

namespace Asymptotics

/-- If `f i = 1 + a i * u + O(u ^ 2)` for each `i ∈ s` and `u` is bounded along `l`, then
`∏ i ∈ s, f i = 1 + (∑ i ∈ s, a i) * u + O(u ^ 2)`. -/
theorem isBigO_finset_prod_sub_one_add {ι α R : Type*} [NormedCommRing R]
    {l : Filter α} {u : α → R} (hu : u =O[l] fun _ => (1 : ℝ)) (s : Finset ι) (a : ι → R)
    {f : ι → α → R}
    (hf : ∀ i ∈ s, (fun x => f i x - (1 + a i * u x)) =O[l] fun x => ‖u x‖ ^ 2) :
    (fun x => (∏ i ∈ s, f i x) - (1 + (∑ i ∈ s, a i) * u x)) =O[l] fun x => ‖u x‖ ^ 2 := by
  have hsq : (fun x => ‖u x‖ ^ 2) =O[l] fun _ => (1 : ℝ) := by
    simpa using hu.norm_left.pow 2
  have hlin (c : R) : (fun x => 1 + c * u x) =O[l] fun _ => (1 : ℝ) :=
    (isBigO_const_const (1 : R) one_ne_zero l).add (hu.const_mul_left c)
  induction s using Finset.cons_induction with
  | empty => simpa using isBigO_zero (fun x => ‖u x‖ ^ 2) l
  | cons i s hi ih =>
    have hs := ih fun j hj => hf j (Finset.mem_cons_of_mem hj)
    have hP : (fun x => ∏ j ∈ s, f j x) =O[l] fun _ => (1 : ℝ) :=
      ((hs.trans hsq).add (hlin (∑ j ∈ s, a j))).congr_left fun x => by ring
    have h1 := (hf i (Finset.mem_cons_self i s)).mul hP
    have h2 := (hlin (a i)).mul hs
    have h3 : (fun x => a i * (∑ j ∈ s, a j) * (u x * u x)) =O[l] fun x => ‖u x‖ ^ 2 := by
      refine IsBigO.const_mul_left ?_ _
      simpa only [sq] using (isBigO_refl u l).norm_right.mul (isBigO_refl u l).norm_right
    simp only [mul_one, one_mul] at h1 h2
    refine ((h1.add h2).add h3).congr_left fun x => ?_
    rw [Finset.prod_cons, Finset.sum_cons]
    ring

end Asymptotics

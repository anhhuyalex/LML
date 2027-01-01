/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# First-order expansion of a finite product of factors near one

If finitely many factors satisfy `f i = 1 + h i + O(‖b‖ ^ 2)` with `h i = O(b)` and `b` bounded,
then their product is `1 + ∑ i, h i + O(‖b‖ ^ 2)`.
-/

@[expose] public section

namespace Asymptotics

/-- If `f i = 1 + h i + O(‖b‖ ^ 2)` and `h i = O(b)` for each `i ∈ s`, where `b` is bounded along
`l`, then `∏ i ∈ s, f i = 1 + ∑ i ∈ s, h i + O(‖b‖ ^ 2)`. -/
theorem isBigO_finset_prod_sub_one_add {ι α R F : Type*} [NormedCommRing R]
    [SeminormedAddCommGroup F] {l : Filter α} {b : α → F} (hb : b =O[l] fun _ => (1 : ℝ))
    (s : Finset ι) {h f : ι → α → R} (hh : ∀ i ∈ s, h i =O[l] b)
    (hf : ∀ i ∈ s, (fun x => f i x - (1 + h i x)) =O[l] fun x => ‖b x‖ ^ 2) :
    (fun x => (∏ i ∈ s, f i x) - (1 + ∑ i ∈ s, h i x)) =O[l] fun x => ‖b x‖ ^ 2 := by
  have hsq : (fun x => ‖b x‖ ^ 2) =O[l] fun _ => (1 : ℝ) := by
    simpa using hb.norm_left.pow 2
  have hlin {g : α → R} (hg : g =O[l] b) : (fun x => 1 + g x) =O[l] fun _ => (1 : ℝ) :=
    (isBigO_const_const (1 : R) one_ne_zero l).add (hg.trans hb)
  induction s using Finset.cons_induction with
  | empty => simpa using isBigO_zero (fun x => ‖b x‖ ^ 2) l
  | cons i s hi ih =>
    have hhs := fun j hj => hh j (Finset.mem_cons_of_mem hj)
    have hs := ih hhs fun j hj => hf j (Finset.mem_cons_of_mem hj)
    have hsum : (fun x => ∑ j ∈ s, h j x) =O[l] b :=
      (IsBigO.sum hhs).congr_left fun x => Finset.sum_apply ..
    have hP : (fun x => ∏ j ∈ s, f j x) =O[l] fun _ => (1 : ℝ) :=
      ((hs.trans hsq).add (hlin hsum)).congr_left fun x => by ring
    have hhi := hh i (Finset.mem_cons_self i s)
    have h1 := (hf i (Finset.mem_cons_self i s)).mul hP
    have h2 := (hlin hhi).mul hs
    have h3 : (fun x => h i x * ∑ j ∈ s, h j x) =O[l] fun x => ‖b x‖ ^ 2 := by
      simpa only [sq] using hhi.norm_right.mul hsum.norm_right
    simp only [mul_one, one_mul] at h1 h2
    refine ((h1.add h2).add h3).congr_left fun x => ?_
    rw [Finset.prod_cons, Finset.sum_cons]
    ring

end Asymptotics

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.List.Rotate
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Tours with a bounded sum of squared steps

Finitely many points in a right-angled triangle can be visited on the way from one acute corner to
the other such that the sum of the squared lengths of the steps is at most the square of the
hypotenuse. Hence the points of a rectangle have a closed tour whose squared steps add up to at most
twice the square of the diagonal. The bound does not depend on the number of points.

The altitude divides the triangle into two similar ones, whose squared hypotenuses add up to the
square of the first one. The two routes meet in the corner with the right angle, and this corner can
be left out, since the angle there is at most a right angle. The subdivision stops when the
triangles are smaller than all distances between different points.

## Main results

* `exists_perm_sum_dist_sq_le_of_triangle`: the route through the points of a triangle.
* `exists_perm_sum_dist_sq_le_of_rectangle`: the closed tour through the points of a rectangle.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 4.8(c)-(e).
-/

open Filter
open scoped RealInnerProductSpace

public section

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The sum of the squared steps of the route from `u` through the points of `l` to `w`. -/
local notation "cost(" u ", " l ", " w ")" =>
  List.sum (List.zipWith (fun p q => dist p q ^ 2) (u :: l) (l ++ [w]))

/-- Two routes can be joined, and the common end point `o` can be left out, if it is seen under
angles of at most `90°` from the points of the two routes. -/
private lemma cost_append_le {o w : E} : ∀ {u : E} {l₁ l₂ : List E},
    (∀ p ∈ u :: l₁, ∀ q ∈ w :: l₂, 0 ≤ ⟪p - o, q - o⟫) →
      cost(u, l₁ ++ l₂, w) ≤ cost(u, l₁, o) + cost(o, l₂, w)
  | u, [], l₂, h => by
    have hstep {q : E} (hq : q ∈ w :: l₂) : dist u q ^ 2 ≤ dist u o ^ 2 + dist o q ^ 2 := by
      have h1 := h u (List.mem_singleton_self u) q hq
      have h2 := norm_sub_sq_real (u - o) (q - o)
      rw [sub_sub_sub_cancel_right] at h2
      rw [dist_eq_norm, dist_eq_norm, dist_comm o q, dist_eq_norm]
      linarith only [h1, h2]
    cases l₂ with
    | nil => simpa using hstep (List.mem_singleton_self w)
    | cons q r =>
      have := hstep (q := q) (by simp)
      simp only [List.nil_append, List.cons_append, List.zipWith_cons_cons, List.sum_cons,
        List.zipWith_nil_right, List.sum_nil, add_zero]
      linarith only [this]
  | u, a :: l₁, l₂, h => by
    have ih := cost_append_le (u := a) (l₁ := l₁) (l₂ := l₂)
      fun p hp => h p (List.mem_cons_of_mem u hp)
    simp only [List.cons_append, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
    linarith only [ih]

omit [InnerProductSpace ℝ E] in
/-- The route through points which are all equal. -/
private lemma cost_eq_of_forall_eq {q w : E} : ∀ {u : E} {l : List E}, l ≠ [] → (∀ p ∈ l, p = q) →
    cost(u, l, w) = dist u q ^ 2 + dist q w ^ 2
  | _, [], h, _ => absurd rfl h
  | u, [a], _, h => by simp [h a (by simp)]
  | u, a :: b :: l, _, h => by
    have ih := cost_eq_of_forall_eq (u := a) (w := w) (List.cons_ne_nil b l)
      fun p hp => h p (List.mem_cons_of_mem a hp)
    rw [List.cons_append, List.zipWith_cons_cons, List.sum_cons]
    rw [ih, h a (by simp)]
    simp

/-- The points of the triangle with the corners `o`, `v` and `w`. -/
private def InTriangle (o v w p : E) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧ p = o + (a • (v - o) + b • (w - o))

private lemma inner_combination {v w : E} (h : ⟪v, w⟫ = 0) (a b c d : ℝ) :
    ⟪a • v + b • w, c • v + d • w⟫ = a * c * ‖v‖ ^ 2 + b * d * ‖w‖ ^ 2 := by
  have h' : ⟪w, v⟫ = 0 := by rw [real_inner_comm, h]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h, h',
    real_inner_self_eq_norm_sq, RCLike.conj_to_real]
  ring

private lemma norm_sq_combination {v w : E} (h : ⟪v, w⟫ = 0) (a b : ℝ) :
    ‖a • v + b • w‖ ^ 2 = a ^ 2 * ‖v‖ ^ 2 + b ^ 2 * ‖w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_combination h]
  ring

section Triangle

variable {o v w : E}

private lemma norm_sub_sq_hypotenuse (h : ⟪v - o, w - o⟫ = 0) :
    ‖v - w‖ ^ 2 = ‖v - o‖ ^ 2 + ‖w - o‖ ^ 2 := by
  rw [show v - w = (1 : ℝ) • (v - o) + (-1 : ℝ) • (w - o) by module, norm_sq_combination h]
  ring

/-- The angles in the corner `o` are at most `90°`. -/
private lemma InTriangle.inner_nonneg (h : ⟪v - o, w - o⟫ = 0) {p q : E}
    (hp : InTriangle o v w p) (hq : InTriangle o v w q) : 0 ≤ ⟪p - o, q - o⟫ := by
  obtain ⟨a, b, ha, hb, -, rfl⟩ := hp
  obtain ⟨c, d, hc, hd, -, rfl⟩ := hq
  rw [add_sub_cancel_left, add_sub_cancel_left, inner_combination h]
  positivity

/-- Two routes in the triangle can be joined in the corner `o`, and this corner can be left out. -/
private lemma cost_append_le_of_inTriangle (h : ⟪v - o, w - o⟫ = 0) {l₁ l₂ : List E}
    (h₁ : ∀ p ∈ l₁, InTriangle o v w p) (h₂ : ∀ p ∈ l₂, InTriangle o v w p) :
    cost(v, l₁ ++ l₂, w) ≤ cost(v, l₁, o) + cost(o, l₂, w) := by
  have hv : InTriangle o v w v := ⟨1, 0, by simp⟩
  have hw : InTriangle o v w w := ⟨0, 1, by simp⟩
  exact cost_append_le fun p hp q hq => (List.forall_mem_cons.2 ⟨hv, h₁⟩ p hp).inner_nonneg h
    (List.forall_mem_cons.2 ⟨hw, h₂⟩ q hq)

/-- The hypotenuse is the diameter of the triangle. -/
private lemma InTriangle.dist_sq_le (h : ⟪v - o, w - o⟫ = 0) {p q : E}
    (hp : InTriangle o v w p) (hq : InTriangle o v w q) : dist p q ^ 2 ≤ ‖v - w‖ ^ 2 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
  obtain ⟨c, d, hc, hd, hcd, rfl⟩ := hq
  rw [dist_eq_norm, norm_sub_sq_hypotenuse h, add_sub_add_left_eq_sub]
  rw [show a • (v - o) + b • (w - o) - (c • (v - o) + d • (w - o))
      = (a - c) • (v - o) + (b - d) • (w - o) by module,
    norm_sq_combination h]
  have h1 : (a - c) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_le.2 ⟨by linarith, by linarith⟩)
  have h2 : (b - d) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_le.2 ⟨by linarith, by linarith⟩)
  exact add_le_add (mul_le_of_le_one_left (sq_nonneg _) h1)
    (mul_le_of_le_one_left (sq_nonneg _) h2)

/-- The hypotenuse is seen from the points of the triangle under an angle of at least `90°`. -/
private lemma InTriangle.dist_sq_add_dist_sq_le (h : ⟪v - o, w - o⟫ = 0) {p : E}
    (hp : InTriangle o v w p) : dist v p ^ 2 + dist p w ^ 2 ≤ ‖v - w‖ ^ 2 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
  rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_hypotenuse h,
    show v - (o + (a • (v - o) + b • (w - o))) = (1 - a) • (v - o) + (-b) • (w - o) by module]
  rw [show o + (a • (v - o) + b • (w - o)) - w = a • (v - o) + (b - 1) • (w - o) by module,
    norm_sq_combination h, norm_sq_combination h]
  have h1 : (1 - a) ^ 2 + a ^ 2 ≤ 1 := by nlinarith only [ha, hb, hab, mul_nonneg ha hb]
  have h2 : (-b) ^ 2 + (b - 1) ^ 2 ≤ 1 := by nlinarith only [ha, hb, hab, mul_nonneg ha hb]
  linarith only [mul_le_of_le_one_left (sq_nonneg ‖v - o‖) h1,
    mul_le_of_le_one_left (sq_nonneg ‖w - o‖) h2]

variable {s t : ℝ}

/-- The foot of the altitude `o + (s (v - o) + t (w - o))` divides the triangle into two. -/
private lemma InTriangle.or_of_foot (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1) {p : E}
    (hp : InTriangle o v w p) :
    InTriangle (o + (s • (v - o) + t • (w - o))) v o p ∨
      InTriangle (o + (s • (v - o) + t • (w - o))) o w p := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
  obtain rfl : s = 1 - t := by linarith only [hst]
  rcases le_total (b * (1 - t)) (a * t) with h | h
  · refine Or.inl ⟨a - b * (1 - t) / t, 1 - a - b, ?_, by linarith, ?_, ?_⟩
    · rw [sub_nonneg, div_le_iff₀ ht]
      exact h
    · have : 0 ≤ b * (1 - t) / t := by positivity
      linarith
    · match_scalars <;> field_simp <;> ring
  · refine Or.inr ⟨1 - a - b, b - a * t / (1 - t), by linarith, ?_, ?_, ?_⟩
    · rw [sub_nonneg, div_le_iff₀ hs]
      exact h
    · have : 0 ≤ a * t / (1 - t) := by positivity
      linarith
    · match_scalars <;> field_simp <;> ring

/-- The two smaller triangles are similar to the first one. -/
private lemma foot_similar (hst : s + t = 1) (h : ⟪v - o, w - o⟫ = 0)
    (hsq : s * ‖v - o‖ ^ 2 = t * ‖w - o‖ ^ 2) {f : E}
    (hf : f = o + (s • (v - o) + t • (w - o))) :
    (⟪v - f, o - f⟫ = 0 ∧ s * ‖v - f‖ ^ 2 = t * ‖o - f‖ ^ 2) ∧
      ⟪o - f, w - f⟫ = 0 ∧ s * ‖o - f‖ ^ 2 = t * ‖w - f‖ ^ 2 := by
  obtain rfl : s = 1 - t := by linarith only [hst]
  have h1 : v - f = t • (v - o) + (-t) • (w - o) := by rw [hf]; module
  have h2 : o - f = (-(1 - t)) • (v - o) + (-t) • (w - o) := by rw [hf]; module
  have h3 : w - f = (-(1 - t)) • (v - o) + (1 - t) • (w - o) := by rw [hf]; module
  simp only [h1, h2, h3, inner_combination h, norm_sq_combination h]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · linear_combination (-t) * hsq
  · linear_combination t * (2 * t - 1) * hsq
  · linear_combination (1 - t) * hsq
  · linear_combination (1 - t) * (1 - 2 * t) * hsq

end Triangle

variable {x : ι → E}

/-- The route for points whose distances are larger than the `k`-th power of the ratio of the
triangles times the hypotenuse, by induction on the number `k` of subdivisions. -/
private lemma exists_perm_cost_le {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1) (k : ℕ) :
    ∀ (o v w : E) (l : List ι), ⟪v - o, w - o⟫ = 0 → s * ‖v - o‖ ^ 2 = t * ‖w - o‖ ^ 2 →
      (∀ i ∈ l, InTriangle o v w (x i)) →
      (∀ i ∈ l, ∀ j ∈ l, x i ≠ x j → max s t ^ k * ‖v - w‖ ^ 2 < dist (x i) (x j) ^ 2) →
      ∃ l' : List ι, l'.Perm l ∧ cost(v, l'.map x, w) ≤ ‖v - w‖ ^ 2 := by
  classical
  induction k with
  | zero =>
    intro o v w l h _ hl hsep
    refine ⟨l, .refl l, ?_⟩
    rcases l with _ | ⟨i, l⟩
    · simp [dist_eq_norm]
    rw [cost_eq_of_forall_eq (q := x i) (by simp)]
    · exact (hl i (by simp)).dist_sq_add_dist_sq_le h
    · intro p hp
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
      by_contra hne
      have := hsep j hj i (by simp) hne
      rw [pow_zero, one_mul] at this
      exact this.not_ge ((hl j hj).dist_sq_le h (hl i (by simp)))
  | succ k ih =>
    intro o v w l h hsq hl hsep
    have hyp := norm_sub_sq_hypotenuse h
    have hv : ‖v - o‖ ^ 2 = t * ‖v - w‖ ^ 2 := by
      rw [hyp]
      linear_combination hsq - ‖v - o‖ ^ 2 * hst
    have hw : ‖o - w‖ ^ 2 = s * ‖v - w‖ ^ 2 := by
      rw [hyp, norm_sub_rev o w]
      linear_combination -hsq - ‖w - o‖ ^ 2 * hst
    have hρ : 0 ≤ max s t := hs.le.trans (le_max_left _ _)
    have hsmall {r : ℝ} (hr : r ≤ max s t) :
        max s t ^ k * (r * ‖v - w‖ ^ 2) ≤ max s t ^ (k + 1) * ‖v - w‖ ^ 2 := by
      rw [pow_succ (max s t), mul_assoc]
      gcongr
    obtain ⟨⟨h1, hs1⟩, h2, hs2⟩ := foot_similar hst h hsq rfl
    set f := o + (s • (v - o) + t • (w - o))
    obtain ⟨l₁, hp₁, hc₁⟩ := ih f v o (l.filter fun i => InTriangle f v o (x i)) h1 hs1
      (fun i hi => by simpa using (List.mem_filter.1 hi).2) fun i hi j hj hij =>
        (hv ▸ hsmall (le_max_right s t)).trans_lt
          (hsep i (List.mem_filter.1 hi).1 j (List.mem_filter.1 hj).1 hij)
    obtain ⟨l₂, hp₂, hc₂⟩ := ih f o w (l.filter fun i => ¬InTriangle f v o (x i)) h2 hs2
      (fun i hi => ((hl i (List.mem_filter.1 hi).1).or_of_foot hs ht hst).resolve_left
        (by simpa using (List.mem_filter.1 hi).2)) fun i hi j hj hij =>
        (hw ▸ hsmall (le_max_left s t)).trans_lt
          (hsep i (List.mem_filter.1 hi).1 j (List.mem_filter.1 hj).1 hij)
    refine ⟨l₁ ++ l₂, (hp₁.append hp₂).trans ?_, ?_⟩
    · simpa using List.filter_append_perm (fun i => decide (InTriangle f v o (x i))) l
    rw [List.map_append]
    refine (cost_append_le_of_inTriangle h (List.forall_mem_map.2 fun i hi => ?_)
      (List.forall_mem_map.2 fun i hi => ?_)).trans ?_
    · exact hl i (List.mem_filter.1 (hp₁.mem_iff.1 hi)).1
    · exact hl i (List.mem_filter.1 (hp₂.mem_iff.1 hi)).1
    · refine (add_le_add hc₁ hc₂).trans_eq ?_
      rw [hv, hw, ← add_mul]
      rw [add_comm t, hst, one_mul]

/-- **A route through the points of a right-angled triangle.** Finitely many points of the triangle
with the corners `o`, `v`, `w` and a right angle in `o` can be ordered such that the sum of the
squared steps of the route from `v` through the points to `w` is at most `‖v - w‖ ^ 2`. -/
theorem exists_perm_sum_dist_sq_le_of_triangle {o v w : E} (hv : v ≠ o) (hw : w ≠ o)
    (h : ⟪v - o, w - o⟫ = 0) (l : List ι)
    (hl : ∀ i ∈ l, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧ x i = o + (a • (v - o) + b • (w - o))) :
    ∃ l' : List ι, l'.Perm l ∧ cost(v, l'.map x, w) ≤ ‖v - w‖ ^ 2 := by
  have hv0 : 0 < ‖v - o‖ ^ 2 := by have := norm_pos_iff.2 (sub_ne_zero.2 hv); positivity
  have hw0 : 0 < ‖w - o‖ ^ 2 := by have := norm_pos_iff.2 (sub_ne_zero.2 hw); positivity
  set A := ‖v - o‖ ^ 2
  set B := ‖w - o‖ ^ 2
  have hs : 0 < B / (A + B) := by positivity
  have ht : 0 < A / (A + B) := by positivity
  have hst : B / (A + B) + A / (A + B) = 1 := by field_simp; ring
  have hlim : Tendsto (fun k : ℕ => max (B / (A + B)) (A / (A + B)) ^ k * ‖v - w‖ ^ 2) atTop
      (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (hs.le.trans (le_max_left _ _))
      (max_lt (by linarith) (by linarith))).mul_const (‖v - w‖ ^ 2)
  have hsep : ∀ᶠ k : ℕ in atTop, ∀ i ∈ {i | i ∈ l}, ∀ j ∈ {i | i ∈ l}, x i ≠ x j →
      max (B / (A + B)) (A / (A + B)) ^ k * ‖v - w‖ ^ 2 < dist (x i) (x j) ^ 2 := by
    refine (l.finite_toSet.eventually_all).2 fun i _ => (l.finite_toSet.eventually_all).2 fun j _ =>
      eventually_imp_distrib_left.2 fun hij => hlim.eventually_lt_const ?_
    have := dist_pos.2 hij
    positivity
  obtain ⟨k, hk⟩ := hsep.exists
  exact exists_perm_cost_le hs ht hst k o v w l h (by field_simp; exact mul_comm _ _) hl hk

/-- The points of the rectangle with the corner `o` and the sides `v` and `w`. -/
private def InRectangle (o v w p : E) : Prop :=
  ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Set.Icc (0 : ℝ) 1, p = o + (a • v + b • w)

private lemma InRectangle.symm {o v w p : E} (hp : InRectangle o v w p) : InRectangle o w v p := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hp
  exact ⟨b, hb, a, ha, by rw [add_comm (a • v)]⟩

/-- The angles in the corner `o + v` are at most `90°`. -/
private lemma InRectangle.inner_nonneg {o v w p q : E} (h : ⟪v, w⟫ = 0)
    (hp : InRectangle o v w p) (hq : InRectangle o v w q) :
    0 ≤ ⟪p - (o + v), q - (o + v)⟫ := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hp
  obtain ⟨c, hc, d, hd, rfl⟩ := hq
  rw [show o + (a • v + b • w) - (o + v) = (a - 1) • v + b • w by module,
    show o + (c • v + d • w) - (o + v) = (c - 1) • v + d • w by module, inner_combination h]
  have := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 ha.2) (sub_nonpos.2 hc.2)
  have := mul_nonneg hb.1 hd.1
  positivity

/-- The end point of a closed route can be left out, if it is seen under angles of at most `90°`
from the other points. -/
private lemma sum_zipWith_rotate_le_cost {c : E} (l : List ι)
    (h : ∀ i ∈ l, ∀ j ∈ l, 0 ≤ ⟪x i - c, x j - c⟫) :
    (List.zipWith (fun i j => dist (x i) (x j) ^ 2) l (l.rotate 1)).sum ≤
      cost(c, l.map x, c) := by
  cases l with
  | nil => simp
  | cons i r =>
    have h1 := cost_append_le (u := x i) (o := c) (w := x i) (l₁ := r.map x) (l₂ := [])
      fun p hp q hq => by
        rw [← List.map_cons] at hp
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
        rw [List.mem_singleton.1 hq]
        exact h j hj i List.mem_cons_self
    simp only [List.append_nil, List.nil_append, List.zipWith_cons_cons, List.zipWith_nil_right,
      List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.cons_append] at h1 ⊢
    rw [List.rotate_cons_succ, List.rotate_zero, ← List.zipWith_map (g := x) (h := x)
      (f := fun p q => dist p q ^ 2)]
    simp only [List.map_append, List.map_cons, List.map_nil]
    linarith only [h1]

/-- **A closed tour through the points of a rectangle.** Finitely many points of the rectangle with
the corner `o` and the sides `v` and `w` can be ordered such that the sum of the squared steps of
the closed tour is at most twice the square of the diagonal. -/
theorem exists_perm_sum_dist_sq_le_of_rectangle {o v w : E} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : ⟪v, w⟫ = 0) (l : List ι)
    (hl : ∀ i ∈ l, ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Set.Icc (0 : ℝ) 1, x i = o + (a • v + b • w)) :
    ∃ l' : List ι, l'.Perm l ∧
      (List.zipWith (fun i j => dist (x i) (x j) ^ 2) l' (l'.rotate 1)).sum ≤
        2 * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  classical
  -- The diagonal from `o + v` to `o + w` divides the rectangle into two triangles.
  let S (i : ι) : Prop := InTriangle o (o + v) (o + w) (x i)
  have hd : ‖o + v - (o + w)‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
    simpa using norm_sub_sq_hypotenuse (o := o) (v := o + v) (w := o + w) (by simpa using h)
  obtain ⟨l₁, hp₁, hc₁⟩ := exists_perm_sum_dist_sq_le_of_triangle (o := o) (v := o + v)
    (w := o + w) (x := x) (by simpa using hv) (by simpa using hw) (by simpa using h)
    (l.filter fun i => S i) fun i hi => by simpa [S, InTriangle] using (List.mem_filter.1 hi).2
  obtain ⟨l₂, hp₂, hc₂⟩ := exists_perm_sum_dist_sq_le_of_triangle (o := o + v + w) (v := o + w)
    (w := o + v) (x := x) (by simpa [add_right_comm o v w] using hv) (by simpa using hw)
    (by simpa [add_right_comm o v w, real_inner_comm] using h)
    (l.filter fun i => ¬S i) fun i hi => by
      obtain ⟨a, ha, b, hb, hx⟩ := hl i (List.mem_filter.1 hi).1
      refine ⟨1 - a, 1 - b, sub_nonneg.2 ha.2, sub_nonneg.2 hb.2, ?_, by rw [hx]; module⟩
      by_contra! hab
      have hS : S i := ⟨a, b, ha.1, hb.1, by linarith, by rw [hx]; module⟩
      simp [hS] at hi
  have hperm : (l₁ ++ l₂).Perm l := (hp₁.append hp₂).trans <| by
    simpa using List.filter_append_perm (fun i => decide (S i)) l
  have hmem {i : ι} (hi : i ∈ l₁ ++ l₂) : InRectangle o v w (x i) := hl i (hperm.mem_iff.1 hi)
  have hcorner : InRectangle o v w (o + v) := ⟨1, by simp, 0, by simp, by simp⟩
  refine ⟨l₁ ++ l₂, hperm, (sum_zipWith_rotate_le_cost (c := o + v) _ fun i hi j hj =>
    (hmem hi).inner_nonneg h (hmem hj)).trans ?_⟩
  rw [List.map_append]
  refine (cost_append_le (o := o + w) fun p hp q hq => ?_).trans ?_
  · have h₁ := List.forall_mem_cons.2 ⟨hcorner, List.forall_mem_map.2 fun i (hi : i ∈ l₁) =>
      hmem (List.mem_append_left l₂ hi)⟩
    have h₂ := List.forall_mem_cons.2 ⟨hcorner, List.forall_mem_map.2 fun i (hi : i ∈ l₂) =>
      hmem (List.mem_append_right l₁ hi)⟩
    exact (h₁ p hp).symm.inner_nonneg (by rwa [real_inner_comm]) (h₂ q hq).symm
  · rw [norm_sub_rev (o + w), hd] at hc₂
    rw [hd] at hc₁
    linarith only [hc₁, hc₂]

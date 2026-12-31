/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The monotone form of l'Hôpital's rule

Let `f` and `g` be functions on an interval `S` that vanish at a point `a` of `S`, and let `g`
decrease to the left of `a` and increase to the right of `a`. If the quotient `f' / g'` of the
derivatives is nondecreasing, then so is `f / g`. If `f'` and `g'` also vanish at `a`, and the
second derivatives satisfy `f'' g' - f' g'' ≥ 0` and `g'' a > 0`, then `f / g` with the value
`f'' a / g'' a` at `a` is continuous and nondecreasing on `S`.

## Main results

* `monotoneOn_div_of_monotoneOn_div_deriv`: the rule for the first derivatives.
* `continuousOn_and_monotoneOn_update_div`: the rule for the second derivatives.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Lemma 12.7.
-/

public section

open Function Set Filter
open scoped Topology

variable {S : Set ℝ} {f g f' g' : ℝ → ℝ} {a : ℝ}

/-- The open interval between two points of an interval `S` lies in the interior of `S`. -/
private theorem Ioo_subset_interior (hS : S.OrdConnected) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    Ioo x y ⊆ interior S :=
  interior_maximal (Ioo_subset_Icc_self.trans (hS.out hx hy)) isOpen_Ioo

/-- Cauchy's mean value theorem on an interval that does not contain `a` in its interior. -/
private theorem exists_sub_mul_eq (hS : S.OrdConnected) (hf : ContinuousOn f S)
    (hg : ContinuousOn g S) (hf' : ∀ x ∈ interior S, x ≠ a → HasDerivAt f (f' x) x)
    (hg' : ∀ x ∈ interior S, x ≠ a → HasDerivAt g (g' x) x)
    (hpos : ∀ x ∈ interior S, x ≠ a → 0 < (x - a) * g' x) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x < y) (ha : a ∉ Ioo x y) :
    ∃ c ∈ Ioo x y, f y - f x = f' c / g' c * (g y - g x) ∧ 0 < (c - a) * (g y - g x) := by
  have hsub := Ioo_subset_interior hS hx hy
  have hne : ∀ z ∈ Ioo x y, z ≠ a := fun z hz h ↦ ha (h ▸ hz)
  have hIcc := hS.out hx hy
  obtain ⟨c, hc, h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hxy (hf.mono hIcc)
    (fun z hz ↦ hf' z (hsub hz) (hne z hz)) g g' (hg.mono hIcc)
    fun z hz ↦ hg' z (hsub hz) (hne z hz)
  obtain ⟨d, hd, h'⟩ := exists_hasDerivAt_eq_slope g g' hxy (hg.mono hIcc)
    fun z hz ↦ hg' z (hsub hz) (hne z hz)
  have hcpos := hpos c (hsub hc) (hne c hc)
  have hdpos := hpos d (hsub hd) (hne d hd)
  refine ⟨c, hc, ?_, ?_⟩
  · have : g' c ≠ 0 := fun h0 ↦ by simp [h0] at hcpos
    rw [div_mul_eq_mul_div, eq_div_iff this]
    linarith
  · rw [h', mul_div_assoc', lt_div_iff₀ (sub_pos.2 hxy), zero_mul] at hdpos
    rcases le_or_gt a x with hax | hax
    · exact mul_pos (by linarith [hc.1]) (pos_of_mul_pos_right hdpos (by linarith [hd.1]))
    · have hya : y ≤ a := not_lt.1 fun h ↦ ha ⟨hax, h⟩
      exact mul_pos_of_neg_of_neg (by linarith [hc.2])
        (neg_of_mul_pos_right hdpos (by linarith [hd.2]))

/-- The quotient at `x` is the quotient of the derivatives at a point strictly between `a` and `x`,
and `g x > 0`. -/
private theorem exists_div_eq (hS : S.OrdConnected) (ha : a ∈ S) (hf : ContinuousOn f S)
    (hg : ContinuousOn g S) (hf' : ∀ x ∈ interior S, x ≠ a → HasDerivAt f (f' x) x)
    (hg' : ∀ x ∈ interior S, x ≠ a → HasDerivAt g (g' x) x)
    (hpos : ∀ x ∈ interior S, x ≠ a → 0 < (x - a) * g' x) (hfa : f a = 0) (hga : g a = 0) {x : ℝ}
    (hx : x ∈ S) (hxa : x ≠ a) :
    0 < g x ∧ ∃ c ∈ interior S, (x < c ∧ c < a ∨ a < c ∧ c < x) ∧ f x / g x = f' c / g' c := by
  rcases hxa.lt_or_gt with h | h
  · obtain ⟨c, hc, h1, h2⟩ := exists_sub_mul_eq hS hf hg hf' hg' hpos hx ha h (by simp)
    rw [hfa, hga, zero_sub, zero_sub, mul_neg, neg_inj] at h1
    have h3 : 0 < g x := by
      by_contra! hle
      exact h2.not_ge (mul_nonpos_of_nonpos_of_nonneg (by linarith [hc.2]) (by linarith))
    exact ⟨h3, c, Ioo_subset_interior hS hx ha hc, .inl hc, by
      rw [h1, mul_div_cancel_right₀ _ h3.ne']⟩
  · obtain ⟨c, hc, h1, h2⟩ := exists_sub_mul_eq hS hf hg hf' hg' hpos ha hx h (by simp)
    rw [hfa, hga, sub_zero, sub_zero] at h1
    rw [hga, sub_zero] at h2
    have h3 : 0 < g x := pos_of_mul_pos_right h2 (by linarith [hc.1])
    exact ⟨h3, c, Ioo_subset_interior hS ha hx hc, .inr hc, by
      rw [h1, mul_div_cancel_right₀ _ h3.ne']⟩

/-- **The monotone form of l'Hôpital's rule.** Let `f` and `g` be continuous on an interval `S` and
vanish at `a ∈ S`, and let `g' < 0` to the left of `a` and `g' > 0` to the right. If `f' / g'` is
nondecreasing in the interior of `S` without `a`, then `f / g` is nondecreasing on `S` without
`a`. -/
theorem monotoneOn_div_of_monotoneOn_div_deriv (hS : S.OrdConnected) (ha : a ∈ S)
    (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hf' : ∀ x ∈ interior S, x ≠ a → HasDerivAt f (f' x) x)
    (hg' : ∀ x ∈ interior S, x ≠ a → HasDerivAt g (g' x) x)
    (hpos : ∀ x ∈ interior S, x ≠ a → 0 < (x - a) * g' x) (hfa : f a = 0) (hga : g a = 0)
    (hmono : MonotoneOn (fun x ↦ f' x / g' x) (interior S \ {a})) :
    MonotoneOn (fun x ↦ f x / g x) (S \ {a}) := by
  rintro x ⟨hx, hxa : x ≠ a⟩ y ⟨hy, hya : y ≠ a⟩ hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  obtain ⟨hgx, c, hcS, hc, hcx⟩ := exists_div_eq hS ha hf hg hf' hg' hpos hfa hga hx hxa
  obtain ⟨hgy, d, hdS, hd, hdy⟩ := exists_div_eq hS ha hf hg hf' hg' hpos hfa hga hy hya
  have hca : c ≠ a := by rcases hc with h | h <;> [exact h.2.ne; exact h.1.ne']
  have hda : d ≠ a := by rcases hd with h | h <;> [exact h.2.ne; exact h.1.ne']
  by_cases haxy : a ∈ Ioo x y
  · -- the points lie on different sides of `a`
    have h1 : c < a := by rcases hc with h | h <;> linarith [haxy.1]
    have h2 : a < d := by rcases hd with h | h <;> linarith [haxy.2]
    simp only [hcx, hdy]
    exact hmono ⟨hcS, hca⟩ ⟨hdS, hda⟩ (h1.trans h2).le
  obtain ⟨e, he, h1, h2⟩ := exists_sub_mul_eq hS hf hg hf' hg' hpos hx hy hxy haxy
  have hea : e ≠ a := fun h ↦ haxy (h ▸ he)
  have heS := Ioo_subset_interior hS hx hy he
  have hfx : f x = f x / g x * g x := (div_mul_cancel₀ _ hgx.ne').symm
  have hfy : f y = f y / g y * g y := (div_mul_cancel₀ _ hgy.ne').symm
  rcases hxa.lt_or_gt with hlt | hgt
  · -- both points lie to the left of `a`
    have hyle : y < a := lt_of_le_of_ne (not_lt.1 fun h ↦ haxy ⟨hlt, h⟩) hya
    have h3 : g y - g x < 0 := neg_of_mul_pos_right h2 (by linarith [he.2])
    have h4 : f' e / g' e ≤ f y / g y := by
      rw [hdy]
      exact hmono ⟨heS, hea⟩ ⟨hdS, hda⟩ (by rcases hd with h | h <;> linarith [he.2])
    simp only
    rw [div_le_iff₀ hgx]
    linarith [mul_le_mul_of_nonpos_right h4 h3.le]
  · -- both points lie to the right of `a`
    have h3 : 0 < g y - g x := pos_of_mul_pos_right h2 (by linarith [he.1])
    have h4 : f x / g x ≤ f' e / g' e := by
      rw [hcx]
      exact hmono ⟨hcS, hca⟩ ⟨heS, hea⟩ (by rcases hc with h | h <;> linarith [he.1])
    simp only
    rw [le_div_iff₀ hgy]
    linarith [mul_le_mul_of_nonneg_right h4 h3.le]

variable {f'' g'' : ℝ → ℝ}

/-- The quotient of the first derivatives converges at `a` to that of the second derivatives. -/
private theorem tendsto_div_deriv
    (hf'' : HasDerivWithinAt f' (f'' a) S a) (hg'' : HasDerivWithinAt g' (g'' a) S a)
    (hfa' : f' a = 0) (hga' : g' a = 0) (hg2 : g'' a ≠ 0) :
    Tendsto (fun x ↦ f' x / g' x) (𝓝[S \ {a}] a) (𝓝 (f'' a / g'' a)) := by
  refine ((hasDerivWithinAt_iff_tendsto_slope.1 hf'').div
    (hasDerivWithinAt_iff_tendsto_slope.1 hg'') hg2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have : x - a ≠ 0 := sub_ne_zero.2 hx.2
  simp only [Pi.div_apply, slope_def_field, hfa', hga', sub_zero]
  exact div_div_div_cancel_right₀ this _ _

/-- The quotient of the first derivatives, with the quotient of the second derivatives as its value
at `a`, is nondecreasing. -/
private theorem monotoneOn_update_div_deriv (hS : S.OrdConnected) (ha : a ∈ S)
    (hf'' : ∀ x ∈ S, HasDerivWithinAt f' (f'' x) S x)
    (hg'' : ∀ x ∈ S, HasDerivWithinAt g' (g'' x) S x)
    (hpos : ∀ x ∈ S, x ≠ a → 0 < (x - a) * g' x) (hfa' : f' a = 0) (hga' : g' a = 0)
    (hg2 : 0 < g'' a) (h : ∀ x ∈ S, 0 ≤ f'' x * g' x - f' x * g'' x) :
    MonotoneOn (update (fun x ↦ f' x / g' x) a (f'' a / g'' a)) S := by
  have hne (x) (hx : x ∈ S) (hxa : x ≠ a) : g' x ≠ 0 := fun h0 ↦ by simpa [h0] using hpos x hx hxa
  have hcont : ContinuousOn (update (fun x ↦ f' x / g' x) a (f'' a / g'' a)) S := by
    refine continuousOn_update_iff.2 ⟨fun x hx ↦ ?_, fun _ ↦
      tendsto_div_deriv (hf'' a ha) (hg'' a ha) hfa' hga' hg2.ne'⟩
    exact ((hf'' x hx.1).continuousWithinAt.mono sdiff_subset).div
      ((hg'' x hx.1).continuousWithinAt.mono sdiff_subset) (hne x hx.1 hx.2)
  have hside (T : Set ℝ) (hT : Convex ℝ T) (hTS : T ⊆ S) (haT : a ∉ interior T) :
      MonotoneOn (update (fun x ↦ f' x / g' x) a (f'' a / g'' a)) T := by
    refine monotoneOn_of_deriv_nonneg hT (hcont.mono hTS) (fun x hx ↦ ?_) fun x hx ↦ ?_
    all_goals
      have hxa : x ≠ a := fun h ↦ haT (h ▸ hx)
      have hxS : S ∈ 𝓝 x := mem_of_superset (mem_interior_iff_mem_nhds.1 hx) hTS
      have hxm : x ∈ S := mem_of_mem_nhds hxS
      have hd : HasDerivAt (update (fun x ↦ f' x / g' x) a (f'' a / g'' a))
          ((f'' x * g' x - f' x * g'' x) / g' x ^ 2) x :=
        (((hf'' x hxm).hasDerivAt hxS).div ((hg'' x hxm).hasDerivAt hxS)
        (hne x hxm hxa)).congr_of_eventuallyEq
        ((eventually_ne_nhds hxa).mono fun z hz ↦ update_of_ne hz _ _)
    · exact hd.differentiableAt.differentiableWithinAt
    · rw [hd.deriv]
      exact div_nonneg (h x hxm) (sq_nonneg _)
  have hl := hside (S ∩ Iic a) (hS.convex.inter (convex_Iic a)) inter_subset_left (by simp)
  have hr := hside (S ∩ Ici a) (hS.convex.inter (convex_Ici a)) inter_subset_left (by simp)
  intro x hx y hy hxy
  rcases le_total y a with hya | hya
  · exact hl ⟨hx, hxy.trans hya⟩ ⟨hy, hya⟩ hxy
  rcases le_total a x with hxa | hxa
  · exact hr ⟨hx, hxa⟩ ⟨hy, hya⟩ hxy
  · exact (hl ⟨hx, hxa⟩ ⟨ha, le_rfl⟩ hxa).trans (hr ⟨ha, le_rfl⟩ ⟨hy, hya⟩ hya)

/-- **The monotone form of l'Hôpital's rule for second derivatives** (Boucheron, Lugosi and Massart,
Lemma 12.7). Let `f` and `g` be twice differentiable on an interval `S`, and let `f`, `g`, `f'` and
`g'` vanish at `a ∈ S`. Suppose that `(x - a) g' x > 0` for `x ≠ a`, that `g'' a > 0`, and that
`f'' g' - f' g'' ≥ 0`. Then `f / g`, with the value `f'' a / g'' a` at `a`, is continuous and
nondecreasing on `S`. -/
theorem continuousOn_and_monotoneOn_update_div (hS : S.OrdConnected) (ha : a ∈ S)
    (hf' : ∀ x ∈ S, HasDerivWithinAt f (f' x) S x) (hg' : ∀ x ∈ S, HasDerivWithinAt g (g' x) S x)
    (hf'' : ∀ x ∈ S, HasDerivWithinAt f' (f'' x) S x)
    (hg'' : ∀ x ∈ S, HasDerivWithinAt g' (g'' x) S x)
    (hfa : f a = 0) (hga : g a = 0) (hfa' : f' a = 0) (hga' : g' a = 0) (hg2 : 0 < g'' a)
    (hpos : ∀ x ∈ S, x ≠ a → 0 < (x - a) * g' x) (h : ∀ x ∈ S, 0 ≤ f'' x * g' x - f' x * g'' x) :
    ContinuousOn (update (fun x ↦ f x / g x) a (f'' a / g'' a)) S ∧
      MonotoneOn (update (fun x ↦ f x / g x) a (f'' a / g'' a)) S := by
  have hR := monotoneOn_update_div_deriv hS ha hf'' hg'' hpos hfa' hga' hg2 h
  have hfc : ContinuousOn f S := fun x hx ↦ (hf' x hx).continuousWithinAt
  have hgc : ContinuousOn g S := fun x hx ↦ (hg' x hx).continuousWithinAt
  have hfd (x) (hx : x ∈ interior S) (_ : x ≠ a) : HasDerivAt f (f' x) x :=
    (hf' x (interior_subset hx)).hasDerivAt (mem_interior_iff_mem_nhds.1 hx)
  have hgd (x) (hx : x ∈ interior S) (_ : x ≠ a) : HasDerivAt g (g' x) x :=
    (hg' x (interior_subset hx)).hasDerivAt (mem_interior_iff_mem_nhds.1 hx)
  have hex (x) (hx : x ∈ S \ {a}) := exists_div_eq hS ha hfc hgc hfd hgd
    (fun z hz ↦ hpos z (interior_subset hz)) hfa hga hx.1 hx.2
  have hmono := monotoneOn_div_of_monotoneOn_div_deriv hS ha hfc hgc hfd hgd
    (fun z hz ↦ hpos z (interior_subset hz)) hfa hga fun x hx y hy hxy ↦ by
      simpa [update_of_ne hx.2, update_of_ne hy.2] using
        hR (interior_subset hx.1) (interior_subset hy.1) hxy
  constructor
  · refine continuousOn_update_iff.2 ⟨fun x hx ↦ ?_, fun _ ↦ ?_⟩
    · exact ((hfc x hx.1).mono sdiff_subset).div ((hgc x hx.1).mono sdiff_subset) (hex x hx).1.ne'
    choose! c hcS hc hce using fun x hx ↦ (hex x hx).2
    have hcl : Tendsto c (𝓝[S \ {a}] a) (𝓝[S \ {a}] a) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun x ↦ dist_nonneg) ?_
          (tendsto_iff_dist_tendsto_zero.1 (tendsto_id.mono_left nhdsWithin_le_nhds)))
        filter_upwards [self_mem_nhdsWithin] with x hx
        rw [id, Real.dist_eq, Real.dist_eq]
        rcases hc x hx with h | h
        · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
          linarith
        · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
          linarith
      · filter_upwards [self_mem_nhdsWithin] with x hx
        refine ⟨interior_subset (hcS x hx), ?_⟩
        rcases hc x hx with h | h
        · exact h.2.ne
        · exact h.1.ne'
    refine ((tendsto_div_deriv (hf'' a ha) (hg'' a ha) hfa' hga' hg2.ne').comp hcl).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hce x hx).symm
  · intro x hx y hy hxy
    rcases eq_or_ne x a with rfl | hxa
    · rcases eq_or_ne y x with rfl | hya
      · exact le_rfl
      obtain ⟨-, c, hcS, hc, hce⟩ := hex y ⟨hy, hya⟩
      have hac : x < c := by rcases hc with h | h <;> linarith
      rw [update_self, update_of_ne hya, hce]
      simpa [update_of_ne hac.ne'] using hR hx (interior_subset hcS) hac.le
    · rcases eq_or_ne y a with rfl | hya
      · obtain ⟨-, c, hcS, hc, hce⟩ := hex x ⟨hx, hxa⟩
        have hac : c < y := by rcases hc with h | h <;> linarith
        rw [update_self, update_of_ne hxa, hce]
        simpa [update_of_ne hac.ne] using hR (interior_subset hcS) hy hac.le
      · rw [update_of_ne hxa, update_of_ne hya]
        exact hmono ⟨hx, hxa⟩ ⟨hy, hya⟩ hxy

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.Subgradient.Basic
public import Mathlib.Analysis.Convex.Approximation
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Legendre--Fenchel transforms, biconjugates, and convex envelopes

For a function `f : E → ℝ` on a subset `s : Set E` of a topological real vector space `E`, the
Legendre--Fenchel conjugate at `l : E →L[ℝ] ℝ` is `sSup ((fun x => l x - f x) '' s)`, and the
biconjugate at `x : E` is the supremum of `l x - sSup ((fun y => l y - f y) '' s)` over all
`l : E →L[ℝ] ℝ` for which `l - f` is bounded above on `s`.

The main results in an arbitrary locally convex space `E` are:

* `sub_le_sSup_sub_image` and `le_sSup_sub_image_add`: the Fenchel--Young inequality.
* `convexOn_sSup_sub_legendre` and `lowerSemicontinuousOn_sSup_sub_legendre`: the biconjugate
  is convex and lower semicontinuous on `s`.
* `le_sSup_sub_legendre_of_convexOn`: the **convex envelope theorem**: every convex, lower
  semicontinuous minorant of `f` on closed convex `s` lies below the biconjugate, so the
  biconjugate is the closed convex envelope of `f` on `s`.
* `sSup_sub_legendre_eq_self`: the **Fenchel--Moreau theorem** (`f^{**} = f` for convex l.s.c.
  functions on closed convex `s`).
* `sSup_sub_legendre_eq_of_hasSubgradientWithinAt` and `sSup_sub_legendre_eq_of_isMaxOn`:
  coincidence at supported / exposed points, and `sSup_sub_legendre_lt_of_strictly_below` for
  strict failure at non-convex points.
* One-dimensional specializations on `ℝ` identifying `E →L[ℝ] ℝ` with `h : ℝ`.
-/

@[expose] public section

open Set ContinuousLinearMap
open scoped Bregman

section Basic

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- **Fenchel--Young inequality:** for `x ∈ s` and `BddAbove ((l - f) '' s)`,
`l x - f x ≤ sSup ((fun y => l y - f y) '' s)`. -/
theorem sub_le_sSup_sub_image {s : Set E} {f : E → ℝ} {l : E →L[ℝ] ℝ} {x : E}
    (hx : x ∈ s) (hbdd : BddAbove ((fun y => l y - f y) '' s)) :
    l x - f x ≤ sSup ((fun y => l y - f y) '' s) :=
  le_csSup hbdd ⟨x, hx, rfl⟩

/-- **Fenchel--Young inequality** in additive form:
`l x ≤ sSup ((fun y => l y - f y) '' s) + f x`. -/
theorem le_sSup_sub_image_add {s : Set E} {f : E → ℝ} {l : E →L[ℝ] ℝ} {x : E}
    (hx : x ∈ s) (hbdd : BddAbove ((fun y => l y - f y) '' s)) :
    l x ≤ sSup ((fun y => l y - f y) '' s) + f x := by
  linarith [sub_le_sSup_sub_image hx hbdd]

/-- On a compact set `s`, any lower-bounded function makes `l - f` bounded above for every
continuous linear functional `l`. -/
theorem bddAbove_sub_image_of_isCompact {s : Set E} {f : E → ℝ} (hs : IsCompact s)
    (hf : BddBelow (f '' s)) (l : E →L[ℝ] ℝ) :
    BddAbove ((fun y => l y - f y) '' s) := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨M, hM⟩ := (hs.image l.continuous).bddAbove
  refine ⟨M - m, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact sub_le_sub (hM ⟨y, hy, rfl⟩) (hm ⟨y, hy, rfl⟩)

/-- A continuous function on a compact set makes `l - f` bounded above for every `l`. -/
theorem bddAbove_sub_image_of_isCompact_continuousOn {s : Set E} {f : E → ℝ} (hs : IsCompact s)
    (hf : ContinuousOn f s) (l : E →L[ℝ] ℝ) :
    BddAbove ((fun y => l y - f y) '' s) :=
  bddAbove_sub_image_of_isCompact hs (hs.image_of_continuousOn hf).bddBelow l

/-- Adding a constant `c` to `f` subtracts `c` from the Legendre--Fenchel transform. -/
theorem sSup_sub_add_const_image {s : Set E} (hs : s.Nonempty) {f : E → ℝ} (c : ℝ)
    {l : E →L[ℝ] ℝ} (hbdd : BddAbove ((fun y => l y - f y) '' s)) :
    sSup ((fun y => l y - (f y + c)) '' s) = sSup ((fun y => l y - f y) '' s) - c := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (hs.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    linarith [sub_le_sSup_sub_image hx hbdd]
  · rw [sub_le_iff_le_add]
    refine csSup_le (hs.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hbdd' : BddAbove ((fun y => l y - (f y + c)) '' s) := by
      obtain ⟨M, hM⟩ := hbdd
      refine ⟨M - c, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      linarith [hM ⟨y, hy, rfl⟩]
    linarith [sub_le_sSup_sub_image hx hbdd']

/-- Reversing the order: if `f ≤ g` on `s` and `l - f` is bounded above, then the
Legendre--Fenchel transform of `g` is at most that of `f`. -/
theorem sSup_sub_image_le_of_le {s : Set E} (hs : s.Nonempty) {f g : E → ℝ}
    (hfg : ∀ x ∈ s, f x ≤ g x) {l : E →L[ℝ] ℝ}
    (hbdd : BddAbove ((fun y => l y - f y) '' s)) :
    sSup ((fun y => l y - g y) '' s) ≤ sSup ((fun y => l y - f y) '' s) := by
  refine csSup_le (hs.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact le_trans (sub_le_sub_left (hfg x hx) _) (sub_le_sSup_sub_image hx hbdd)

/-- If `∀ y ∈ s, l y + c ≤ f y`, then `BddAbove ((l - f) '' s)` and
`l x + c ≤ l x - sSup ((l - f) '' s)`. -/
theorem le_sub_sSup_sub_image_of_affine_le {s : Set E} (hs : s.Nonempty) {f : E → ℝ}
    {l : E →L[ℝ] ℝ} {c : ℝ} (h : ∀ y ∈ s, l y + c ≤ f y) :
    BddAbove ((fun y => l y - f y) '' s) ∧
      ∀ x : E, l x + c ≤ l x - sSup ((fun y => l y - f y) '' s) := by
  have hbdd : BddAbove ((fun y => l y - f y) '' s) := ⟨-c, by
    rintro _ ⟨y, hy, rfl⟩
    linarith [h y hy]⟩
  refine ⟨hbdd, fun x => ?_⟩
  have hsup : sSup ((fun y => l y - f y) '' s) ≤ -c := csSup_le (hs.image _) (by
    rintro _ ⟨y, hy, rfl⟩
    linarith [h y hy])
  linarith

/-- When `∀ l, BddAbove ((l - f) '' s)` (e.g. `s` compact and `f` bounded below), the biconjugate
is the unrestricted supremum over all `l : E →L[ℝ] ℝ`. -/
theorem sSup_sub_legendre_eq_sSup_range {s : Set E} {f : E → ℝ}
    (hbdd : ∀ l : E →L[ℝ] ℝ, BddAbove ((fun y => l y - f y) '' s)) (x : E) :
    sSup ((fun l : E →L[ℝ] ℝ => l x - sSup ((fun y => l y - f y) '' s)) ''
        { l : E →L[ℝ] ℝ | BddAbove ((fun y => l y - f y) '' s) }) =
      sSup (Set.range fun l : E →L[ℝ] ℝ => l x - sSup ((fun y => l y - f y) '' s)) := by
  have hset : { l : E →L[ℝ] ℝ | BddAbove ((fun y => l y - f y) '' s) } = Set.univ :=
    Set.eq_univ_iff_forall.2 hbdd
  rw [hset, Set.image_univ]

/-- Characterization of the biconjugate as the supremum of all continuous affine minorants
of `f` on `s`. -/
theorem sSup_sub_legendre_eq_sSup_affine {s : Set E} (hs : s.Nonempty) {f : E → ℝ} {x : E}
    (hx : x ∈ s) (hminor : ∃ (l₀ : E →L[ℝ] ℝ) (c₀ : ℝ), ∀ y ∈ s, l₀ y + c₀ ≤ f y) :
    sSup ((fun l : E →L[ℝ] ℝ => l x - sSup ((fun y => l y - f y) '' s)) ''
        { l : E →L[ℝ] ℝ | BddAbove ((fun y => l y - f y) '' s) }) =
      sSup { r : ℝ | ∃ (l : E →L[ℝ] ℝ) (c : ℝ), (∀ y ∈ s, l y + c ≤ f y) ∧ r = l x + c } := by
  obtain ⟨l₀, c₀, hl₀⟩ := hminor
  have hbdd_dual : BddAbove
      ((fun l : E →L[ℝ] ℝ => l x - sSup ((fun y => l y - f y) '' s)) ''
        { l : E →L[ℝ] ℝ | BddAbove ((fun y => l y - f y) '' s) }) := by
    refine ⟨f x, ?_⟩
    rintro _ ⟨l, hl, rfl⟩
    linarith [sub_le_sSup_sub_image hx hl]
  have hbdd_aff : BddAbove
      { r : ℝ | ∃ (l : E →L[ℝ] ℝ) (c : ℝ), (∀ y ∈ s, l y + c ≤ f y) ∧ r = l x + c } := by
    refine ⟨f x, ?_⟩
    rintro _ ⟨l, c, hlc, rfl⟩
    exact hlc x hx
  have hne_aff : { r : ℝ | ∃ (l : E →L[ℝ] ℝ) (c : ℝ),
      (∀ y ∈ s, l y + c ≤ f y) ∧ r = l x + c }.Nonempty :=
    ⟨l₀ x + c₀, l₀, c₀, hl₀, rfl⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le ?_ ?_
    · obtain ⟨hbdd0, _⟩ := le_sub_sSup_sub_image_of_affine_le hs hl₀
      exact ⟨l₀ x - sSup ((fun y => l₀ y - f y) '' s), l₀, hbdd0, rfl⟩
    · rintro _ ⟨l, hl, rfl⟩
      refine le_csSup hbdd_aff ⟨l, -sSup ((fun y => l y - f y) '' s), fun y hy => ?_, by ring⟩
      linarith [sub_le_sSup_sub_image hy hl]
  · refine csSup_le hne_aff ?_
    rintro _ ⟨l, c, hlc, rfl⟩
    obtain ⟨hbdd, hle⟩ := le_sub_sSup_sub_image_of_affine_le hs hlc
    exact (hle x).trans (le_csSup hbdd_dual ⟨l, hbdd, rfl⟩)

/-- **Minorant property:** the biconjugate lies below `f` at every `x ∈ s`, whenever `f` admits a
continuous affine minorant on `s`. -/
theorem sSup_sub_legendre_le {s : Set E} {f : E → ℝ} {x : E} (hx : x ∈ s)
    (hminor : ∃ (l₀ : E →L[ℝ] ℝ) (c₀ : ℝ), ∀ y ∈ s, l₀ y + c₀ ≤ f y) :
    sSup ((fun l : E →L[ℝ] ℝ => l x - sSup ((fun y => l y - f y) '' s)) ''
      { l : E →L[ℝ] ℝ | BddAbove ((fun y => l y - f y) '' s) }) ≤ f x := by
  obtain ⟨l₀, c₀, hl₀⟩ := hminor
  obtain ⟨hbdd0, _⟩ := le_sub_sSup_sub_image_of_affine_le ⟨x, hx⟩ hl₀
  refine csSup_le ⟨l₀ x - sSup ((fun y => l₀ y - f y) '' s), l₀, hbdd0, rfl⟩ ?_
  rintro _ ⟨l, hl, rfl⟩
  linarith [sub_le_sSup_sub_image hx hl]

/-- Pointwise supremum of convex functions (bounded above on `s`) is convex on `s`. -/
theorem convexOn_ciSup {ι : Type*} [Nonempty ι] {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} {g : ι → E → ℝ} (hg : ∀ i, ConvexOn ℝ s (g i))
    (hbdd : ∀ x ∈ s, BddAbove (Set.range fun i => g i x)) :
    ConvexOn ℝ s (fun x => ⨆ i, g i x) := by
  refine ⟨(hg (Classical.arbitrary ι)).1, fun x hx y hy a b ha hb hab => ?_⟩
  refine ciSup_le fun i => ?_
  calc g i (a • x + b • y) ≤ a * g i x + b * g i y := (hg i).2 hx hy ha hb hab
    _ ≤ a * (⨆ j, g j x) + b * (⨆ j, g j y) := by
        gcongr
        · exact le_ciSup (hbdd x hx) i
        · exact le_ciSup (hbdd y hy) i

private theorem sSup_sub_legendre_eq_iSup {s : Set E} {f : E → ℝ} :
    let A := { l : E →L[ℝ] ℝ | BddAbove ((fun y => l y - f y) '' s) }
    (fun x : E => sSup ((fun l : E →L[ℝ] ℝ => l x - sSup ((fun y => l y - f y) '' s)) '' A)) =
      fun x : E => ⨆ l : A, (l.1 x - sSup ((fun y => l.1 y - f y) '' s)) := by
  intro A
  ext x
  rw [← sSup_range]
  congr 1
  ext r
  constructor
  · rintro ⟨l, hl, rfl⟩; exact ⟨⟨l, hl⟩, rfl⟩
  · rintro ⟨⟨l, hl⟩, rfl⟩; exact ⟨l, hl, rfl⟩

/-- The biconjugate is convex on `s` whenever `f` admits a continuous affine minorant on `s` and
`s` is convex. -/
theorem convexOn_sSup_sub_legendre {s : Set E} (hs : Convex ℝ s) {f : E → ℝ}
    (hminor : ∃ (l₀ : E →L[ℝ] ℝ) (c₀ : ℝ), ∀ y ∈ s, l₀ y + c₀ ≤ f y) :
    ConvexOn ℝ s (fun x : E => sSup ((fun l : E →L[ℝ] ℝ =>
        l x - sSup ((fun y => l y - f y) '' s)) ''
      { l : E →L[ℝ] ℝ | BddAbove ((fun y => l y - f y) '' s) })) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨convex_empty, by simp⟩
  obtain ⟨l₀, c₀, hl₀⟩ := hminor
  let A := { l : E →L[ℝ] ℝ | BddAbove ((fun y => l y - f y) '' s) }
  have hneA : Nonempty A := ⟨⟨l₀, (le_sub_sSup_sub_image_of_affine_le hne hl₀).1⟩⟩
  rw [sSup_sub_legendre_eq_iSup]
  refine convexOn_ciSup (fun l => ?_) (fun x hx => ?_)
  · have hl_aff : ConvexOn ℝ Set.univ
        (fun x : E => l.1 x - sSup ((fun y => l.1 y - f y) '' s)) :=
      (l.1.toLinearMap.convexOn convex_univ).sub
        (concaveOn_const (sSup ((fun y => l.1 y - f y) '' s)) convex_univ)
    exact hl_aff.subset (Set.subset_univ s) hs
  · refine ⟨f x, ?_⟩
    rintro _ ⟨l, rfl⟩
    linarith [sub_le_sSup_sub_image hx l.2]

/-- The biconjugate is lower semicontinuous on `s` whenever `f` admits a continuous affine minorant
on `s`. -/
theorem lowerSemicontinuousOn_sSup_sub_legendre {s : Set E} {f : E → ℝ}
    (hminor : ∃ (l₀ : E →L[ℝ] ℝ) (c₀ : ℝ), ∀ y ∈ s, l₀ y + c₀ ≤ f y) :
    LowerSemicontinuousOn (fun x : E => sSup ((fun l : E →L[ℝ] ℝ =>
        l x - sSup ((fun y => l y - f y) '' s)) ''
      { l : E →L[ℝ] ℝ | BddAbove ((fun y => l y - f y) '' s) })) s := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · intro x hx
    exact False.elim hx
  obtain ⟨l₀, c₀, hl₀⟩ := hminor
  let A := { l : E →L[ℝ] ℝ | BddAbove ((fun y => l y - f y) '' s) }
  have hneA : Nonempty A := ⟨⟨l₀, (le_sub_sSup_sub_image_of_affine_le hne hl₀).1⟩⟩
  rw [sSup_sub_legendre_eq_iSup]
  refine lowerSemicontinuousOn_ciSup (fun x hx => ?_) fun l => ?_
  · refine ⟨f x, ?_⟩
    rintro _ ⟨l, rfl⟩
    linarith [sub_le_sSup_sub_image hx l.2]
  · exact (l.1.continuous.sub continuous_const).lowerSemicontinuous.lowerSemicontinuousOn _

/-- **Coincidence at a subgradient point:** if `x ∈ s` and `HasSubgradientWithinAt f l s x`,
then the biconjugate at `x` equals `f x`. -/
theorem sSup_sub_legendre_eq_of_hasSubgradientWithinAt {s : Set E} {f : E → ℝ}
    {l : E →L[ℝ] ℝ} {x : E} (hx : x ∈ s) (hsub : HasSubgradientWithinAt f l s x) :
    sSup ((fun l' : E →L[ℝ] ℝ => l' x - sSup ((fun y => l' y - f y) '' s)) ''
      { l' : E →L[ℝ] ℝ | BddAbove ((fun y => l' y - f y) '' s) }) = f x := by
  have haff : ∀ y ∈ s, l y + (f x - l x) ≤ f y := fun y hy => by
    have := hasSubgradientWithinAt_iff_le.1 hsub y hy
    rw [map_sub] at this
    linarith
  obtain ⟨hbdd, hle⟩ := le_sub_sSup_sub_image_of_affine_le ⟨x, hx⟩ haff
  refine le_antisymm (sSup_sub_legendre_le hx ⟨l, f x - l x, haff⟩) ?_
  calc f x = l x + (f x - l x) := by ring
    _ ≤ l x - sSup ((fun y => l y - f y) '' s) := hle x
    _ ≤ sSup ((fun l' : E →L[ℝ] ℝ => l' x - sSup ((fun y => l' y - f y) '' s)) ''
          { l' : E →L[ℝ] ℝ | BddAbove ((fun y => l' y - f y) '' s) }) :=
        le_csSup ⟨f x, by
          rintro _ ⟨l', hl', rfl⟩
          linarith [sub_le_sSup_sub_image hx hl']⟩ ⟨l, hbdd, rfl⟩

/-- **Coincidence at an exposed / maximizing point:** if `x ∈ s` maximizes `y ↦ l y - f y` on `s`,
then the biconjugate at `x` equals `f x`. -/
theorem sSup_sub_legendre_eq_of_isMaxOn {s : Set E} {f : E → ℝ} {l : E →L[ℝ] ℝ} {x : E}
    (hx : x ∈ s) (hmax : IsMaxOn (fun y => l y - f y) s x) :
    sSup ((fun l' : E →L[ℝ] ℝ => l' x - sSup ((fun y => l' y - f y) '' s)) ''
      { l' : E →L[ℝ] ℝ | BddAbove ((fun y => l' y - f y) '' s) }) = f x := by
  refine sSup_sub_legendre_eq_of_hasSubgradientWithinAt (l := l) hx
    (hasSubgradientWithinAt_iff_le.2 fun y hy => ?_)
  have h1 := hmax hy
  change l y - f y ≤ l x - f x at h1
  rw [map_sub]
  linarith

/-- **Strict failure at non-convex points:** if `x = a • y + b • z` lies strictly above the chord
joining `(y, f y)` and `(z, f z)` on convex `s`, then the biconjugate at `x` is strictly less
than `f x`. -/
theorem sSup_sub_legendre_lt_of_strictly_below {s : Set E} (hs : Convex ℝ s) {f : E → ℝ}
    (hminor : ∃ (l₀ : E →L[ℝ] ℝ) (c₀ : ℝ), ∀ w ∈ s, l₀ w + c₀ ≤ f w)
    {x y z : E} (hy : y ∈ s) (hz : z ∈ s) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x = a • y + b • z) (hstrict : a * f y + b * f z < f x) :
    sSup ((fun l : E →L[ℝ] ℝ => l x - sSup ((fun w => l w - f w) '' s)) ''
      { l : E →L[ℝ] ℝ | BddAbove ((fun w => l w - f w) '' s) }) < f x := by
  have hconv := convexOn_sSup_sub_legendre hs hminor
  have h1 := hconv.2 hy hz ha hb hab
  rw [← hx, smul_eq_mul, smul_eq_mul] at h1
  have hy_le := sSup_sub_legendre_le hy hminor
  have hz_le := sSup_sub_legendre_le hz hminor
  nlinarith

end Basic

section LocallyConvex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- **Convex envelope theorem (maximality of the biconjugate):** in a locally convex real
topological vector space, if `s` is closed and `h` is convex and lower semicontinuous on `s` with
`h ≤ f` on `s`, then `h` lies below the biconjugate of `f` on `s`. Thus the biconjugate is the
largest lower semicontinuous convex minorant of `f` on `s`. -/
theorem le_sSup_sub_legendre_of_convexOn {s : Set E} (hsc : IsClosed s) {f h : E → ℝ}
    (hh_lsc : LowerSemicontinuousOn h s) (hh_conv : ConvexOn ℝ s h)
    (hle : ∀ y ∈ s, h y ≤ f y) {x : E} (hx : x ∈ s) :
    h x ≤ sSup ((fun l : E →L[ℝ] ℝ => l x - sSup ((fun y => l y - f y) '' s)) ''
      { l : E →L[ℝ] ℝ | BddAbove ((fun y => l y - f y) '' s) }) := by
  obtain ⟨l₀, c₀, hl₀_le, _⟩ := hh_conv.exists_affine_le_of_lt (𝕜 := ℝ) hx
    (show h x - 1 < h x by linarith) hsc hh_lsc
  have hminor : ∃ (l₀ : E →L[ℝ] ℝ) (c₀ : ℝ), ∀ y ∈ s, l₀ y + c₀ ≤ f y :=
    ⟨l₀, c₀, fun y hy => (by simpa using hl₀_le ⟨y, hy⟩ : l₀ y + c₀ ≤ h y).trans (hle y hy)⟩
  rw [sSup_sub_legendre_eq_sSup_affine ⟨x, hx⟩ hx hminor]
  have hbdd : BddAbove
      { r : ℝ | ∃ (l : E →L[ℝ] ℝ) (c : ℝ), (∀ y ∈ s, l y + c ≤ f y) ∧ r = l x + c } :=
    ⟨f x, by rintro _ ⟨l, c, hlc, rfl⟩; exact hlc x hx⟩
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨a, _, ha2⟩ := exists_between hlt
  obtain ⟨l, c, hlc_le, hlc_eq⟩ := hh_conv.exists_affine_le_of_lt (𝕜 := ℝ) hx ha2 hsc hh_lsc
  have hmem : a ∈ { r : ℝ | ∃ (l : E →L[ℝ] ℝ) (c : ℝ),
      (∀ y ∈ s, l y + c ≤ f y) ∧ r = l x + c } := by
    refine ⟨l, c, fun y hy => ?_, ?_⟩
    · exact (by simpa using hlc_le ⟨y, hy⟩ : l y + c ≤ h y).trans (hle y hy)
    · simpa using hlc_eq.symm
  have := le_csSup hbdd hmem
  linarith

/-- **Fenchel--Moreau theorem:** on a closed convex set `s` in a locally convex space, a convex
lower semicontinuous function equals its biconjugate on `s`. -/
theorem sSup_sub_legendre_eq_self {s : Set E} (hsc : IsClosed s) {f : E → ℝ}
    (hf_lsc : LowerSemicontinuousOn f s) (hf_conv : ConvexOn ℝ s f) {x : E} (hx : x ∈ s) :
    sSup ((fun l : E →L[ℝ] ℝ => l x - sSup ((fun y => l y - f y) '' s)) ''
      { l : E →L[ℝ] ℝ | BddAbove ((fun y => l y - f y) '' s) }) = f x := by
  obtain ⟨l₀, c₀, hl₀_le, _⟩ := hf_conv.exists_affine_le_of_lt (𝕜 := ℝ) hx
    (show f x - 1 < f x by linarith) hsc hf_lsc
  have hminor : ∃ (l₀ : E →L[ℝ] ℝ) (c₀ : ℝ), ∀ y ∈ s, l₀ y + c₀ ≤ f y :=
    ⟨l₀, c₀, fun y hy => by simpa using hl₀_le ⟨y, hy⟩⟩
  exact le_antisymm (sSup_sub_legendre_le hx hminor)
    (le_sSup_sub_legendre_of_convexOn hsc hf_lsc hf_conv (fun _ _ => le_rfl) hx)

end LocallyConvex

section Real

/-- Every continuous linear functional on `ℝ` has the form `(l 1) • id`. -/
theorem eq_smul_id_real (l : ℝ →L[ℝ] ℝ) : l = (l 1) • ContinuousLinearMap.id ℝ ℝ := by
  ext
  simp only [smul_apply, id_apply, smul_eq_mul]
  rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

/-- In dimension `1`, when `h * y - f y` is bounded above on `s` for all `h : ℝ` (for instance on
a compact set with `f` bounded below), the biconjugate equals
`sup_{h : ℝ} (h * x - sup_{y ∈ s} (h * y - f y))`. -/
theorem sSup_sub_legendre_real_eq {s : Set ℝ} {f : ℝ → ℝ}
    (hbdd : ∀ h : ℝ, BddAbove ((fun y : ℝ => h * y - f y) '' s)) (x : ℝ) :
    sSup ((fun l : ℝ →L[ℝ] ℝ => l x - sSup ((fun y => l y - f y) '' s)) ''
        { l : ℝ →L[ℝ] ℝ | BddAbove ((fun y => l y - f y) '' s) }) =
      sSup (Set.range fun h : ℝ => h * x - sSup ((fun y : ℝ => h * y - f y) '' s)) := by
  have hbdd' : ∀ l : ℝ →L[ℝ] ℝ, BddAbove ((fun y => l y - f y) '' s) := fun l => by
    rw [eq_smul_id_real l]
    simpa [smul_eq_mul] using hbdd (l 1)
  rw [sSup_sub_legendre_eq_sSup_range hbdd']
  congr 1
  ext r
  constructor
  · rintro ⟨l, rfl⟩
    refine ⟨l 1, ?_⟩
    have hl1 : ∀ z : ℝ, l z = l 1 * z := fun z => by
      conv_lhs => rw [eq_smul_id_real l]
      simp [smul_eq_mul]
    change l 1 * x - sSup ((fun y => l 1 * y - f y) '' s) = l x - sSup ((fun y => l y - f y) '' s)
    have hfun : (fun y => l 1 * y - f y) = fun y => l y - f y := funext fun y => by rw [hl1 y]
    rw [hl1 x, hfun]
  · rintro ⟨h, rfl⟩
    refine ⟨h • ContinuousLinearMap.id ℝ ℝ, ?_⟩
    simp [smul_eq_mul]

/-- **One-dimensional convex envelope theorem:** for a closed convex set `s : Set ℝ` and `f : ℝ → ℝ`
bounded below on bounded `s` (specifically `∀ h, BddAbove ((fun y => h * y - f y) '' s)`),
`x ↦ sup_{h : ℝ} (h * x - sup_{y ∈ s} (h * y - f y))` is convex, lower semicontinuous, lies below
`f` on `s`, and dominates every convex lower semicontinuous minorant of `f` on `s`. -/
theorem convex_envelope_real_spec {s : Set ℝ} (hsc : IsClosed s) (hsconv : Convex ℝ s) {f : ℝ → ℝ}
    (hbdd : ∀ h : ℝ, BddAbove ((fun y : ℝ => h * y - f y) '' s)) :
    let env := fun x : ℝ =>
      sSup (Set.range fun h : ℝ => h * x - sSup ((fun y : ℝ => h * y - f y) '' s))
    ConvexOn ℝ s env ∧ LowerSemicontinuousOn env s ∧ (∀ x ∈ s, env x ≤ f x) ∧
      (∀ g : ℝ → ℝ, ConvexOn ℝ s g → LowerSemicontinuousOn g s → (∀ y ∈ s, g y ≤ f y) →
        ∀ x ∈ s, g x ≤ env x) := by
  -- Boundedness at the slope `0` is a lower bound for `f`.
  obtain ⟨c₀, hc₀⟩ := hbdd 0
  have hmin : ∃ (l₀ : ℝ →L[ℝ] ℝ) (c : ℝ), ∀ y ∈ s, l₀ y + c ≤ f y := by
    refine ⟨0, -c₀, fun y hy => ?_⟩
    have h : 0 * y - f y ≤ c₀ := hc₀ (Set.mem_image_of_mem _ hy)
    rw [ContinuousLinearMap.zero_apply]
    linarith
  have heq : (fun x : ℝ =>
      sSup (Set.range fun h : ℝ => h * x - sSup ((fun y : ℝ => h * y - f y) '' s))) =
      fun x : ℝ => sSup ((fun l : ℝ →L[ℝ] ℝ => l x - sSup ((fun y => l y - f y) '' s)) ''
        { l : ℝ →L[ℝ] ℝ | BddAbove ((fun y => l y - f y) '' s) }) :=
    funext fun x => (sSup_sub_legendre_real_eq hbdd x).symm
  have h1 := convexOn_sSup_sub_legendre hsconv hmin
  have h2 := lowerSemicontinuousOn_sSup_sub_legendre hmin
  rw [← heq] at h1 h2
  refine ⟨h1, h2, fun x hx => ?_, fun g hg_conv hg_lsc hle x hx => ?_⟩
  · dsimp only
    rw [congrFun heq x]
    exact sSup_sub_legendre_le hx hmin
  · dsimp only
    rw [congrFun heq x]
    exact le_sSup_sub_legendre_of_convexOn hsc hg_lsc hg_conv hle hx

end Real

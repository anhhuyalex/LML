/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module


import LeanMachineLearning.ForMathlib.Analysis.Calculus.UniqueMaximizerEnvelope
import LeanMachineLearning.ForMathlib.Analysis.Convex.DerivConvergence
public import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Derivatives of convex functions whose limit is a variational formula

In statistical mechanics the free energies `f i` are convex functions of a parameter, their limit
is a supremum `g h = sup_t F h t`, and the derivative of `f i` is the average of an order
parameter. A convex function on an interval is differentiable except at countably many points.
Where `g` is differentiable, the averages converge, and the limit is the derivative of `h ↦ F h t`
for every maximizer `t`. Thus uniqueness of the maximizer is not a hypothesis: it is a consequence,
if different `t` give different derivatives.

## Main results

* `deriv_deriv_le_of_concaveOn_sub`: concavity of `f - C x² / 2` bounds `f''`.
* `ConvexOn.countable_not_differentiableAt`: a convex function on a set of real numbers is
  differentiable at all but countably many interior points.
* `tendsto_deriv_of_convexOn_tendsto_sSup_image`: the limit of the derivatives.
-/

@[expose] public section

open Filter Set
open scoped Topology

/-- **A convex function of one real variable is differentiable at all but countably many interior
points.** At an exceptional point the left derivative is smaller than the right derivative, and the
intervals between them are disjoint for different points. -/
theorem ConvexOn.countable_not_differentiableAt {S : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ S f) :
    {x ∈ interior S | ¬DifferentiableAt ℝ f x}.Countable := by
  have hle {x y : ℝ} (hx : x ∈ interior S) (hy : y ∈ interior S) (hxy : x < y) :
      derivWithin f (Ioi x) x ≤ derivWithin f (Iio y) y :=
    (hf.rightDeriv_le_slope_of_mem_interior hx (interior_subset hy) hxy).trans
      (hf.slope_le_leftDeriv_of_mem_interior (interior_subset hx) hy hxy)
  refine PairwiseDisjoint.countable_of_isOpen
    (s := fun x => Ioo (derivWithin f (Iio x) x) (derivWithin f (Ioi x) x)) ?_
    (fun _ _ => isOpen_Ioo) fun x hx => nonempty_Ioo.2 ?_
  · intro x hx y hy hxy
    refine disjoint_left.2 fun z hz hz' => ?_
    rcases hxy.lt_or_gt with h | h
    · exact ((hz.2.trans_le (hle hx.1 hy.1 h)).trans hz'.1).false
    · exact ((hz'.2.trans_le (hle hy.1 hx.1 h)).trans hz.1).false
  · refine (hf.leftDeriv_le_rightDeriv_of_mem_interior hx.1).lt_of_ne fun h => hx.2 ?_
    have hl := hf.hasDerivWithinAt_leftDeriv_of_mem_interior hx.1
    rw [h] at hl
    exact ((hasDerivWithinAt_Iio_iff_Iic.1 hl).union (hasDerivWithinAt_Ioi_iff_Ici.1
      (hf.hasDerivWithinAt_rightDeriv_of_mem_interior hx.1))).hasDerivAt (by simp)
        |>.differentiableAt

/-- **A bound on the second derivative from concavity.** If `f y - C y² / 2` is concave, then
`f'' ≤ C` at an interior point near which `f'` is differentiable. The function `f` itself need not
be differentiable there. -/
theorem deriv_deriv_le_of_concaveOn_sub {S : Set ℝ} {f : ℝ → ℝ} {C x : ℝ}
    (hf : ConcaveOn ℝ S fun y ↦ f y - C / 2 * y ^ 2) (hx : x ∈ interior S)
    (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (deriv f) y) : deriv (deriv f) x ≤ C := by
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (h.and (isOpen_interior.eventually_mem hx))
  set D : Set ℝ := {y | DifferentiableAt ℝ f y} with hD
  set g : ℝ → ℝ := fun y ↦ f y - C / 2 * y ^ 2 with hg
  have hq (y : ℝ) : HasDerivAt (fun y ↦ C / 2 * y ^ 2) (C * y) y := by
    refine ((hasDerivAt_pow 2 y).const_mul (C / 2)).congr_deriv ?_
    push_cast
    ring
  have hfg : f = fun y ↦ g y + C / 2 * y ^ 2 := funext fun y ↦ by simp [hg]
  have hder (y : ℝ) (hy : y ∈ D) : DifferentiableAt ℝ g y ∧ deriv g y = deriv f y - C * y :=
    ⟨hy.sub (hq y).differentiableAt, (hy.hasDerivAt.sub (hq y)).deriv⟩
  have hcount : Set.Countable (U \ D) := by
    have hsub : U \ D ⊆ {y | y ∈ interior S ∧ ¬DifferentiableAt ℝ (-g) y} := fun y hy ↦
      ⟨(hU y hy.1).2, fun h' ↦ hy.2 <| show DifferentiableAt ℝ f y by
        rw [hfg]
        exact (show DifferentiableAt ℝ g y by simpa using h'.neg).add (hq y).differentiableAt⟩
    exact Set.Countable.mono hsub hf.neg.countable_not_differentiableAt
  have hdense : U ⊆ closure (U ∩ D) := by
    refine fun y hy ↦ closure_mono (t := U ∩ D) ?_
      ((Set.Countable.dense_compl ℝ hcount).open_subset_closure_inter hUo hy)
    exact fun z hz ↦ ⟨hz.1, by_contra fun h' ↦ hz.2 ⟨hz.1, h'⟩⟩
  set φ : ℝ → ℝ := fun y ↦ deriv f y - C * y with hφ
  have hD_anti {y z : ℝ} (hy : y ∈ U ∩ D) (hz : z ∈ U ∩ D) (hyz : y < z) : φ z ≤ φ y := by
    have hyS := interior_subset (hU y hy.1).2
    have hzS := interior_subset (hU z hz.1).2
    have h1 := hf.neg.deriv_le_slope hyS hzS hyz (hder y hy.2).1.neg
    have h2 := hf.neg.slope_le_deriv hyS hzS hyz (hder z hz.2).1.neg
    have h3 := h1.trans h2
    rw [deriv.neg, deriv.neg, (hder y hy.2).2, (hder z hz.2).2] at h3
    exact neg_le_neg_iff.1 h3
  have hc (w : ℝ) (hw : w ∈ U) : Tendsto φ (𝓝[U ∩ D] w) (𝓝 (φ w)) :=
    ((hU w hw).1.continuousAt.sub (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  have hne (w : ℝ) (hw : w ∈ U) : (𝓝[U ∩ D] w).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (hdense hw)
  have hanti : AntitoneOn φ U := fun y hy z hz hyz ↦ by
    rcases hyz.eq_or_lt with rfl | hlt
    · exact le_rfl
    have hright : ∀ w ∈ U ∩ D, y < w → φ w ≤ φ y := fun w hw hyw ↦ by
      have := hne y hy
      refine ge_of_tendsto (hc y hy) ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds hyw)]
        with v hv hvw using hD_anti hv hw hvw
    have := hne z hz
    refine le_of_tendsto (hc z hz) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_gt_nhds hlt)]
      with w hw hyw using hright w hw hyw
  have h0 := hanti.derivWithin_nonpos (x := x)
  have h1 : HasDerivAt φ (deriv (deriv f) x - C * 1) x :=
    (hU x hxU).1.hasDerivAt.sub ((hasDerivAt_id x).const_mul C)
  rw [derivWithin_of_isOpen hUo hxU, h1.deriv] at h0
  linarith

/-- **The limit of the derivatives of convex functions that converge to a supremum.** Let `f i` be
convex on `(a, b)` with pointwise limit `g h = sSup (F h '' K)`, and let `f i` have the derivative
`d i` at `x`. If `g` is differentiable at `x`, then `d i` converges to the derivative at `x` of
`h ↦ F h t`, for every maximizer `t` of `F x` on `K`. -/
theorem tendsto_deriv_of_convexOn_tendsto_sSup_image {ι T : Type*} {l : Filter ι}
    {f : ι → ℝ → ℝ} {d : ι → ℝ} {F : ℝ → T → ℝ} {K : Set T} {a b x d' : ℝ} {t : T}
    (hx : x ∈ Ioo a b) (hconv : ∀ᶠ i in l, ConvexOn ℝ (Ioo a b) (f i))
    (hderiv : ∀ᶠ i in l, HasDerivAt (f i) (d i) x)
    (hlim : ∀ y ∈ Ioo a b, Tendsto (fun i => f i y) l (𝓝 (sSup (F y '' K))))
    (hg : DifferentiableAt ℝ (fun h => sSup (F h '' K)) x)
    (hbdd : ∀ᶠ h in 𝓝 x, BddAbove (F h '' K)) (ht : t ∈ K) (hmax : IsMaxOn (F x) K t)
    (hF : HasDerivAt (fun h => F h t) d' x) : Tendsto d l (𝓝 d') :=
  hg.hasDerivAt.eq_of_isMaxOn_sSup_image hbdd ht hmax hF ▸
    tendsto_deriv_of_convexOn_tendsto_of_mem_Ioo hx hconv hderiv hlim hg

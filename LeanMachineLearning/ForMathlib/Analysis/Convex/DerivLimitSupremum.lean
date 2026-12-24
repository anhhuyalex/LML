/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module


public import LeanMachineLearning.ForMathlib.Analysis.Calculus.UniqueMaximizerEnvelope
public import LeanMachineLearning.ForMathlib.Analysis.Convex.DerivConvergence
public import Mathlib.Topology.Order.Basic

/-!
# Derivatives of convex functions whose limit is a variational formula

In statistical mechanics the free energies `f i` are convex functions of a parameter, their limit
is a supremum `g h = sup_t F h t`, and the derivative of `f i` is the average of an order
parameter. A convex function on an interval is differentiable except at countably many points.
Where `g` is differentiable, the averages converge, and the limit is the derivative of `h ↦ F h t`
for every maximizer `t`. Thus uniqueness of the maximizer is not a hypothesis: it is a consequence,
if different `t` give different derivatives.

## Main results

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

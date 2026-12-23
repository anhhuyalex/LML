/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Semicontinuous functions with extended real values

The sum of a continuous real function and a lower semicontinuous function with values in the
extended real numbers is lower semicontinuous. The addition of extended real numbers is not
continuous at `(∞, -∞)`, but a real number is never infinite. A lower semicontinuous function with
finite values is also lower semicontinuous as a real function.

## Main results

* `LowerSemicontinuousOn.coe_real_add`
* `ContinuousOn.coe_real_add_const`
* `LowerSemicontinuousOn.ereal_toReal`
-/

public section

open Set Topology

variable {X : Type*} [TopologicalSpace X] {s : Set X} {f : X → EReal} {g : X → ℝ}

/-- A continuous real function plus a lower semicontinuous function with extended real values is
lower semicontinuous. -/
theorem LowerSemicontinuousOn.coe_real_add (hf : LowerSemicontinuousOn f s)
    (hg : ContinuousOn g s) : LowerSemicontinuousOn (fun x => (g x : EReal) + f x) s :=
  (continuous_coe_real_ereal.comp_continuousOn hg).lowerSemicontinuousOn.add' hf fun _ _ =>
    EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))

/-- A continuous real function plus a constant, which can be infinite, is continuous. -/
theorem ContinuousOn.coe_real_add_const (hg : ContinuousOn g s) (b : EReal) :
    ContinuousOn (fun x => (g x : EReal) + b) s := fun x hx =>
  (EReal.continuousAt_add (p := ((g x : EReal), b)) (.inl (EReal.coe_ne_top _))
    (.inl (EReal.coe_ne_bot _))).comp_continuousWithinAt (f := fun x => ((g x : EReal), b))
      (((continuous_coe_real_ereal.comp_continuousOn hg) x hx).prodMk continuousWithinAt_const)

/-- A lower semicontinuous function with finite extended real values is lower semicontinuous as a
real function. -/
theorem LowerSemicontinuousOn.ereal_toReal (hf : LowerSemicontinuousOn f s)
    (htop : ∀ x ∈ s, f x ≠ ⊤) (hbot : ∀ x ∈ s, f x ≠ ⊥) :
    LowerSemicontinuousOn (fun x => (f x).toReal) s := fun x hx y hy => by
  have h := hf x hx y ((EReal.coe_lt_coe_iff.2 hy).trans_eq
    (EReal.coe_toReal (htop x hx) (hbot x hx)))
  filter_upwards [h, self_mem_nhdsWithin] with z hz hzs
  exact EReal.coe_lt_coe_iff.1 (hz.trans_eq (EReal.coe_toReal (htop z hzs) (hbot z hzs)).symm)

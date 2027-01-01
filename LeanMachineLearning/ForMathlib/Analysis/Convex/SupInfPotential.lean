/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
import LeanMachineLearning.ForMathlib.Order.SupInfExchange

/-!
# The sup-inf value of a potential with supporting lines

Let `A` and `B` be functions with supporting lines, and consider `sup_r inf_x (A x + B r - c r x)`.
Free entropies of inference problems with two scalar channels are of this form. For every `r` let
`c * b r` be the slope of a supporting line of `B` at `r`. Then the value is the maximum of the
potential at the points `(b r, r)`. So it is not necessary to compute the infimum over `x`.

## Main results

* `exists_iSup_iInf_add_sub_mul_eq`: the value is the maximum along the slopes, and it is attained.

## References

No source found for this statement. For the free entropy of a generalized linear model see
J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
Lemmas 21 and 23.
-/

public section

open Set

/-- **A sup-inf formula is the maximum of its potential along the slopes.** On `[0, X]` let `A` have
the supporting slopes `c * a x`, and on `S` let `B` have the supporting slopes `c * b r` with
`b r ∈ [0, X]`. Let the values of `a` be in a compact set `s ⊆ S`, on which the potential
`A (b r) + B r - c * r * b r` is continuous. Then `sup_r inf_x (A x + B r - c * r * x)` is the
maximum of this potential over `r ∈ S`, and the maximum is attained in `s`. -/
theorem exists_iSup_iInf_add_sub_mul_eq {A B a b : ℝ → ℝ} {X c : ℝ} {s S : Set ℝ}
    (hs : IsCompact s) (hne : s.Nonempty) (hsS : s ⊆ S)
    (hA : ∀ x ∈ Icc 0 X, ∀ y ∈ Icc 0 X, A x + c * a x * (y - x) ≤ A y)
    (hB : ∀ r ∈ S, ∀ t ∈ S, B r + c * b r * (t - r) ≤ B t) (ha : ∀ x ∈ Icc 0 X, a x ∈ s)
    (hb : ∀ r ∈ S, b r ∈ Icc 0 X) (hc : ContinuousOn (fun r => A (b r) + B r - c * r * b r) s) :
    ∃ r₀ ∈ s, ⨆ r : S, ⨅ x : Icc 0 X, (A x + B r - c * r * x) =
      A (b r₀) + B r₀ - c * r₀ * b r₀ ∧
      ∀ r ∈ S, A (b r) + B r - c * r * b r ≤ A (b r₀) + B r₀ - c * r₀ * b r₀ := by
  obtain ⟨r₀, hr₀, hmax⟩ := hs.exists_isMaxOn hne hc
  have hX : 0 ≤ X := (hb r₀ (hsS hr₀)).1.trans (hb r₀ (hsS hr₀)).2
  -- the response `a (b r)` to `b r` increases the potential
  have hf {r t x : ℝ} (hr : r ∈ S) (ht : t ∈ S) (hx : x = b r) :
      A x + B r - c * r * x ≤ A x + B t - c * t * x := by
    subst hx
    linarith only [hB r hr t ht]
  have hg {x y : ℝ} (hx : x ∈ Icc 0 X) (hy : y ∈ Icc 0 X) :
      A x + B (a x) - c * a x * x ≤ A y + B (a x) - c * a x * y := by
    linarith only [hA x hx y hy]
  have hle (r : ℝ) (hr : r ∈ S) :
      A (b r) + B r - c * r * b r ≤ A (b r₀) + B r₀ - c * r₀ * b r₀ :=
    ((hf hr (hsS (ha _ (hb r hr))) rfl).trans
      (hg (hb r hr) (hb _ (hsS (ha _ (hb r hr)))))).trans (hmax (ha _ (hb r hr)))
  have hbdd (r : ℝ) : BddBelow (range fun x : Icc 0 X => A x + B r - c * r * x) := by
    refine ⟨A 0 + B r - |c * a 0 - c * r| * X, forall_mem_range.2 fun x => ?_⟩
    have h1 := hA 0 (left_mem_Icc.2 hX) x x.property
    have h2 := neg_abs_le ((c * a 0 - c * r) * x)
    rw [abs_mul, abs_of_nonneg x.property.1] at h2
    linarith only [h1, h2, mul_le_mul_of_nonneg_left x.property.2 (abs_nonneg (c * a 0 - c * r))]
  have : Nonempty S := ⟨⟨r₀, hsS hr₀⟩⟩
  refine ⟨r₀, hr₀, ?_, hle⟩
  rw [ciSup_ciInf_eq_ciSup_apply (K := fun (r : S) (x : Icc 0 X) => A x + B r - c * r * x)
    (f := fun r => ⟨b r, hb r r.property⟩) (g := fun x => ⟨a x, hsS (ha x x.property)⟩)
    (fun r => hbdd r) (fun r t => hf r.property t.property rfl)
    fun x y => hg x.property y.property]
  exact le_antisymm (ciSup_le fun r => hle r r.property) (le_ciSup
    (f := fun r : S => A (b r) + B r - c * r * b r)
    ⟨_, forall_mem_range.2 fun r => hle r r.property⟩ ⟨r₀, hsS hr₀⟩)

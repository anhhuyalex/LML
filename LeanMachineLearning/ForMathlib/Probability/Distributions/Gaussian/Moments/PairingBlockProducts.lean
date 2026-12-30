/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Order.Partition.WickSum
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiDisjointSupports
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Two pairings of Gaussian linear forms with disjoint block supports

Let `V a b` be the coefficient vector of the linear form `z ↦ V a b ⬝ᵥ z` of i.i.d. standard
Gaussians, symmetric in `(a, b)`, supported on pairwise disjoint sets of coordinates for
distinct unordered pairs `{a, b}`, with squared norm `s`. For two pairings `P₀`, `P` of the
labels, the Gaussian mean of the product of the block products of the two pairings is `s` to
the number of blocks if `P = P₀`, and `0` otherwise: a block that occurs in only one pairing
appears to the first power and is independent of everything else.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Matrix

namespace ProbabilityTheory

variable {D L : Type*} [Fintype D] [DecidableEq L]

/-- **Gaussian mean of two pairings with disjoint block supports.** See the module docstring. -/
theorem integral_pi_gaussian_two_pairings_eq_prod [Fintype L] (V : L → L → D → ℝ)
    (hVs : ∀ a b, V a b = V b a)
    (hdisj : ∀ a b a' b' : L, a ≠ b → a' ≠ b' → ({a, b} : Finset L) ≠ {a', b'} →
      ∀ k, V a b k = 0 ∨ V a' b' k = 0)
    (s : ℝ) (hnorm : ∀ a b : L, a ≠ b → V a b ⬝ᵥ V a b = s)
    (P₀ P : Finpartition.Pairing (Finset.univ : Finset L)) :
    ∫ z : D → ℝ, P₀.val.blockProduct (Finpartition.pairWeight fun a b => V a b ⬝ᵥ z) *
        P.val.blockProduct (Finpartition.pairWeight fun a b => V a b ⬝ᵥ z)
      ∂(Measure.pi fun _ : D => gaussianReal 0 1) =
      ∏ B ∈ P₀.val.parts ∪ P.val.parts, if B ∈ P₀.val.parts ∧ B ∈ P.val.parts then s else 0 := by
  let w (z : D → ℝ) : Finset L → ℝ := Finpartition.pairWeight fun a b => V a b ⬝ᵥ z
  have hw (z : D → ℝ) {a b : L} (hab : a ≠ b) : w z {a, b} = V a b ⬝ᵥ z :=
    Finpartition.pairWeight_pair (fun a b => V a b ⬝ᵥ z) (fun a b => by simp only [hVs a b]) hab
  have hblock {B : Finset L} (hB : B ∈ P₀.val.parts ∪ P.val.parts) : ∃ a b, a ≠ b ∧ B = {a, b} :=
    Finset.card_eq_two.1 ((Finset.mem_union.1 hB).elim (P₀.property B) (P.property B))
  -- the factor of a block: its linear form, squared if the block belongs to both pairings
  let Y (B : Finset L) (z : D → ℝ) : ℝ :=
    w z B * if B ∈ P₀.val.parts ∩ P.val.parts then w z B else 1
  have hint (z : D → ℝ) : P₀.val.blockProduct (w z) * P.val.blockProduct (w z) =
      ∏ B ∈ P₀.val.parts ∪ P.val.parts, Y B z := by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.inter_eq_right.2
      (Finset.inter_subset_left.trans Finset.subset_union_left), Finset.prod_union_inter]
    rfl
  have hYm (a b : L) (hab : a ≠ b) : Measurable (Y {a, b}) := by
    simp only [Y, hw _ hab]
    have hV : Measurable fun z : D → ℝ => V a b ⬝ᵥ z :=
      Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
    split_ifs
    exacts [hV.mul hV, hV.mul measurable_const]
  refine (integral_congr_ae (.of_forall hint)).trans ?_
  rw [integral_pi_prod_of_disjoint_supports (fun _ => gaussianReal 0 1)
    (fun B => {k | ∃ a b, a ≠ b ∧ B = {a, b} ∧ V a b k ≠ 0}) Y]
  · refine Finset.prod_congr rfl fun B hB => ?_
    obtain ⟨a, b, hab, rfl⟩ := hblock hB
    simp only [Y, hw _ hab, ← Finset.mem_inter]
    split_ifs
    · rw [integral_dotProduct_mul_dotProduct_pi_gaussianReal, hnorm a b hab]
    · simpa only [mul_one] using integral_dotProduct_pi_gaussianReal (V a b)
  · intro B _ C _ hBC
    refine Finset.disjoint_left.2 fun k hB hC => ?_
    obtain ⟨-, a, b, hab, rfl, hk⟩ := Finset.mem_filter.1 hB
    obtain ⟨-, a', b', hab', rfl, hk'⟩ := Finset.mem_filter.1 hC
    exact (hdisj a b a' b' hab hab' hBC k).elim hk hk'
  · intro B hB
    obtain ⟨a, b, hab, rfl⟩ := hblock hB
    exact hYm a b hab
  · intro B hB z z' hzz
    obtain ⟨a, b, hab, rfl⟩ := hblock hB
    have hform : V a b ⬝ᵥ z = V a b ⬝ᵥ z' := Finset.sum_congr rfl fun k _ => by
      by_cases hk : V a b k = 0
      · simp [hk]
      · rw [hzz k (Finset.mem_filter.2 ⟨Finset.mem_univ k, a, b, hab, rfl, hk⟩)]
    simp only [Y, hw _ hab, hform]

/-- **Same pairing.** The Gaussian mean of the square of a pairing's block product is `s` to the
number of blocks. -/
theorem integral_pi_gaussian_pairing_sq [Fintype L] (V : L → L → D → ℝ)
    (hVs : ∀ a b, V a b = V b a)
    (hdisj : ∀ a b a' b' : L, a ≠ b → a' ≠ b' → ({a, b} : Finset L) ≠ {a', b'} →
      ∀ k, V a b k = 0 ∨ V a' b' k = 0)
    (s : ℝ) (hnorm : ∀ a b : L, a ≠ b → V a b ⬝ᵥ V a b = s)
    (P : Finpartition.Pairing (Finset.univ : Finset L)) :
    ∫ z : D → ℝ, P.val.blockProduct (Finpartition.pairWeight fun a b => V a b ⬝ᵥ z) *
        P.val.blockProduct (Finpartition.pairWeight fun a b => V a b ⬝ᵥ z)
      ∂(Measure.pi fun _ : D => gaussianReal 0 1) = s ^ P.val.parts.card := by
  rw [integral_pi_gaussian_two_pairings_eq_prod V hVs hdisj s hnorm P P, Finset.union_self]
  rw [Finset.prod_congr rfl (g := fun _ => s) (fun B hB => by simp [hB]), Finset.prod_const]

/-- **Different pairings.** The Gaussian mean vanishes: a block of one pairing that is not a
block of the other occurs once, and its linear form is centered and independent of the rest. -/
theorem integral_pi_gaussian_two_pairings_of_ne [Fintype L] (V : L → L → D → ℝ)
    (hVs : ∀ a b, V a b = V b a)
    (hdisj : ∀ a b a' b' : L, a ≠ b → a' ≠ b' → ({a, b} : Finset L) ≠ {a', b'} →
      ∀ k, V a b k = 0 ∨ V a' b' k = 0)
    (s : ℝ) (hnorm : ∀ a b : L, a ≠ b → V a b ⬝ᵥ V a b = s)
    (P₀ P : Finpartition.Pairing (Finset.univ : Finset L)) (hne : P ≠ P₀) :
    ∫ z : D → ℝ, P₀.val.blockProduct (Finpartition.pairWeight fun a b => V a b ⬝ᵥ z) *
        P.val.blockProduct (Finpartition.pairWeight fun a b => V a b ⬝ᵥ z)
      ∂(Measure.pi fun _ : D => gaussianReal 0 1) = 0 := by
  rw [integral_pi_gaussian_two_pairings_eq_prod V hVs hdisj s hnorm P₀ P]
  have hne' : P.val.parts ≠ P₀.val.parts := fun h => hne (Subtype.ext (Finpartition.ext h))
  obtain ⟨B, hBW, hB⟩ : ∃ B ∈ P₀.val.parts ∪ P.val.parts,
      ¬(B ∈ P₀.val.parts ∧ B ∈ P.val.parts) := by
    by_contra hcon
    push Not at hcon
    exact hne' (Finset.ext fun B => ⟨fun hB => (hcon B (Finset.mem_union_right _ hB)).1,
      fun hB => (hcon B (Finset.mem_union_left _ hB)).2⟩)
  exact Finset.prod_eq_zero hBW (by simp [hB])

end ProbabilityTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Update
import LeanMachineLearning.ForMathlib.Analysis.Calculus.FDerivProdMeasurable
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathCavityBound
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathExchangeable
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.OffDiag
import LeanMachineLearning.ForMathlib.Analysis.Calculus.GronwallBackward
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEstimates
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathAssembly
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathDisorderDerivative
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathIBP

/-!
# The smart path of the V-statistics model (Proposition 5.2.2, Corollary 5.2.3)

Talagrand, Section 5.2. The Hamiltonian (5.11) is the Chapter 2 smart path with the separable
potential `∑_k u(S_k)` replaced by the two-body energy `(1/N) ∑_{k₁<k₂} u(S_{k₁}, S_{k₂})`. The
general smart-path derivative (`hasDerivAt_integral_integral_pi_smartPathFieldEnergy_ibp`) holds
for every field energy `V` satisfying `SmartPathFieldPotential`; this file shows the pairwise energy
does, and specializes.

* `PairPotential u w w₁ D`: the hypotheses (5.4), (5.7)–(5.8) on the two-body potential, through
  its partial `w = ∂u/∂x` (the `y`-partial is `w(y, x)`) and `w₁ = ∂w/∂x`;
* `pairFieldEnergy c u`: `V(S) = (c/2) ∑_{k₁ ≠ k₂} u(S_{k₁}, S_{k₂})`, which is
  `c ∑_{k₁<k₂} u(S_{k₁}, S_{k₂})` for symmetric `u`; the book takes `c = 1/N`;
* `PairPotential.toField`: its partials are
  `pairFieldPartial c w k S = c ∑_{k' ≠ k} w(S_k, S_{k'})`; it is the case `K = univ` of
  `PairPotential.toFieldOn` for the energy of a subset `K` of the constraints;
* `hasDerivAt_integral_integral_pi_pairFieldEnergy`: **Proposition 5.2.2**;
* `integral_integral_pi_smartPathFieldEnergy_le_exp_mul`: Grönwall along the path for a general
  field energy, `ν_t(f) ≤ exp(2 n² (M D²/(N+1) + v)(1 - t)) ν_1(f)` for `f ≥ 0`;
* `gronwall_exponent_pairFieldEnergy_le`, `integral_integral_pi_pairFieldEnergy_le_exp_mul`:
  **Corollary 5.2.3**.

**Conventions.** As in Chapter 2 the repository's `N + 1` spins are the book's `N`, the cavity
spin is the last one, and the variance `v` of the last field is the book's `r`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped NNReal

namespace SpinGlasses

/-- **Hypotheses (5.4)–(5.8) on a two-body potential.** `u` has the Fréchet derivative
`w(x, y) dx + w(y, x) dy` (so `w = ∂u/∂x` and, as for a symmetric `u` (5.8), `∂u/∂y (x, y) =
w(y, x)`), the partial `w` has the `x`-partial `w₁`, and `u`, `w`, `w₁` are bounded by `D` and
(for `w`, `w₁`) measurable. The book assumes all partial derivatives of order `≤ 6` bounded by
`D`; the derivative formula needs only these. The partials `w`, `w₁` are then measurable
(`PairPotential.measurable_partial`, `PairPotential.measurable_partial₂`). -/
structure PairPotential (u w w₁ : ℝ → ℝ → ℝ) (D : ℝ) : Prop where
  hasFDerivAt : ∀ x y, HasFDerivAt (uncurry u)
    (w x y • ContinuousLinearMap.fst ℝ ℝ ℝ + w y x • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y)
  hasDerivAt_partial : ∀ x y, HasDerivAt (fun x => w x y) (w₁ x y) x
  abs_le : ∀ x y, |u x y| ≤ D
  abs_partial_le : ∀ x y, |w x y| ≤ D
  abs_partial₂_le : ∀ x y, |w₁ x y| ≤ D

/-- **The V-statistics field energy** (5.11): `V(S) = (c/2) ∑_{k₁ ≠ k₂} u(S_{k₁}, S_{k₂})`.
For a symmetric `u` and `c = 1/N` this is the book's `(1/N) ∑_{k₁<k₂} u(S_{k₁}, S_{k₂})`. -/
noncomputable def pairFieldEnergy {M : ℕ} (c : ℝ) (u : ℝ → ℝ → ℝ) (S : Fin M → ℝ) : ℝ :=
  c / 2 * ∑ k₁, ∑ k₂ ∈ Finset.univ.erase k₁, u (S k₁) (S k₂)

/-- The partial `∂_kV(S) = c ∑_{k' ≠ k} w(S_k, S_{k'})` of the V-statistics energy; with `w₁` in
place of `w` it is the second partial `∂_k∂_kV`. -/
noncomputable def pairFieldPartial {M : ℕ} (c : ℝ) (w : ℝ → ℝ → ℝ) (k : Fin M)
    (S : Fin M → ℝ) : ℝ :=
  c * ∑ k' ∈ Finset.univ.erase k, w (S k) (S k')

/-- Unfolding of `pairFieldEnergy`. -/
theorem pairFieldEnergy_def {M : ℕ} (c : ℝ) (u : ℝ → ℝ → ℝ) (S : Fin M → ℝ) :
    pairFieldEnergy c u S = c / 2 * ∑ k₁, ∑ k₂ ∈ Finset.univ.erase k₁, u (S k₁) (S k₂) := rfl

/-- Unfolding of `pairFieldPartial`. -/
theorem pairFieldPartial_def {M : ℕ} (c : ℝ) (w : ℝ → ℝ → ℝ) (k : Fin M) (S : Fin M → ℝ) :
    pairFieldPartial c w k S = c * ∑ k' ∈ Finset.univ.erase k, w (S k) (S k') := rfl

/-- For a symmetric `u`, the V-statistics energy is `c ∑_{k₁<k₂} u(S_{k₁}, S_{k₂})`, the book's
(5.11) at `c = 1/N`. -/
theorem pairFieldEnergy_eq_sum_lt {M : ℕ} (c : ℝ) {u : ℝ → ℝ → ℝ} (hu : ∀ x y, u x y = u y x)
    (S : Fin M → ℝ) :
    pairFieldEnergy c u S = c * ∑ p : Fin M × Fin M with p.1 < p.2, u (S p.1) (S p.2) := by
  rw [pairFieldEnergy_def]
  simp_rw [sum_erase_eq_sum_ite]
  rw [sum_sum_offDiag_eq_two_sum_lt (fun a b => u (S a) (S b)) fun a b => hu _ _]
  ring

section PairSumOn

variable {κ : Type*} [DecidableEq κ]

/-- Separating one constraint `k ∈ K` from a symmetric two-body field sum on `K`. -/
theorem pairFieldSum_erase_add (c : ℝ) {u : ℝ → ℝ → ℝ} (hu : ∀ x y, u x y = u y x)
    {K : Finset κ} {k : κ} (hk : k ∈ K) (S : κ → ℝ) :
    c / 2 * (∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S k₁) (S k₂)) =
      c / 2 * (∑ k₁ ∈ K.erase k, ∑ k₂ ∈ (K.erase k).erase k₁, u (S k₁) (S k₂)) +
        c * ∑ i ∈ K.erase k, u (S i) (S k) := by
  rw [Finset.sum_sum_erase_eq_sum_erase_add hk]
  rw [Finset.sum_congr rfl (fun i (_ : i ∈ K.erase k) =>
    congrArg (fun x => x + u (S i) (S k)) (hu (S k) (S i)))]
  simp_rw [← two_mul]
  rw [← Finset.mul_sum]
  ring

/-- **Block splitting of a symmetric two-body field sum.** For disjoint index sets `A` and `B`,
the sum over `A ∪ B` is the sum over `A`, plus `c` times the cross interaction, plus the sum
over `B`. -/
theorem pairFieldSum_union_add (c : ℝ) {u : ℝ → ℝ → ℝ} (hu : ∀ x y, u x y = u y x)
    {A B : Finset κ} (hAB : Disjoint A B) (S : κ → ℝ) :
    c / 2 * (∑ k₁ ∈ A ∪ B, ∑ k₂ ∈ (A ∪ B).erase k₁, u (S k₁) (S k₂)) =
      c / 2 * (∑ k₁ ∈ A, ∑ k₂ ∈ A.erase k₁, u (S k₁) (S k₂)) +
        c * ∑ k₁ ∈ A, ∑ k₂ ∈ B, u (S k₁) (S k₂) +
        c / 2 * (∑ k₁ ∈ B, ∑ k₂ ∈ B.erase k₁, u (S k₁) (S k₂)) := by
  have hA (k₁ : κ) (hk : k₁ ∈ A) : (A ∪ B).erase k₁ = A.erase k₁ ∪ B := by
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem (Finset.disjoint_left.1 hAB hk)]
  have hB (k₁ : κ) (hk : k₁ ∈ B) : (A ∪ B).erase k₁ = A ∪ B.erase k₁ := by
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem (Finset.disjoint_right.1 hAB hk)]
  have hA' : ∑ k₁ ∈ A, ∑ k₂ ∈ (A ∪ B).erase k₁, u (S k₁) (S k₂) =
      ∑ k₁ ∈ A, ∑ k₂ ∈ A.erase k₁, u (S k₁) (S k₂) + ∑ k₁ ∈ A, ∑ k₂ ∈ B, u (S k₁) (S k₂) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k₁ hk => ?_
    rw [hA k₁ hk, Finset.sum_union (Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hAB)]
  have hB' : ∑ k₁ ∈ B, ∑ k₂ ∈ (A ∪ B).erase k₁, u (S k₁) (S k₂) =
      ∑ k₁ ∈ B, ∑ k₂ ∈ A, u (S k₁) (S k₂) + ∑ k₁ ∈ B, ∑ k₂ ∈ B.erase k₁, u (S k₁) (S k₂) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k₁ hk => ?_
    rw [hB k₁ hk, Finset.sum_union (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hAB)]
  have hsw : ∑ k₁ ∈ B, ∑ k₂ ∈ A, u (S k₁) (S k₂) = ∑ k₁ ∈ A, ∑ k₂ ∈ B, u (S k₁) (S k₂) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => hu _ _
  rw [Finset.sum_union hAB, hA', hB', hsw]
  ring

/-- Permutation invariance on `K` when `π` stabilizes `K`. -/
theorem pairFieldSum_comp_perm (c : ℝ) (u : ℝ → ℝ → ℝ) {K : Finset κ}
    (π : Equiv.Perm κ) (hK : ∀ k ∈ K, π k ∈ K) (S : κ → ℝ) :
    c / 2 * (∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S (π k₁)) (S (π k₂))) =
      c / 2 * (∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S k₁) (S k₂)) := by
  have hmap : K.image π = K := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.2 hK) (Finset.card_image_of_injective K π.injective).ge
  have hiff (k : κ) : k ∈ K ↔ π k ∈ K := by
    refine ⟨fun hk => hK k hk, fun h => ?_⟩
    have hmem : π k ∈ K.image π := hmap.symm ▸ h
    rcases Finset.mem_image.1 hmem with ⟨k', hk', heq⟩
    exact (π.injective heq) ▸ hk'
  refine congrArg (c / 2 * ·) (Finset.sum_equiv π hiff fun k₁ _ => ?_)
  refine Finset.sum_equiv π (fun k₂ => ?_) fun k₂ _ => rfl
  simp only [Finset.mem_erase, π.injective.ne_iff]
  exact and_congr_right fun _ => hiff k₂

end PairSumOn

/-- Removing one constraint leaves the energy of the remaining constraints and the interaction
of the removed field with each remaining field, as used in (5.54)–(5.59). -/
theorem pairFieldEnergy_eq_sum_erase_add {M : ℕ} (c : ℝ) {u : ℝ → ℝ → ℝ}
    (hu : ∀ x y, u x y = u y x) (S : Fin M → ℝ) (k : Fin M) :
    pairFieldEnergy c u S =
      c / 2 * (∑ i ∈ Finset.univ.erase k, ∑ j ∈ (Finset.univ.erase k).erase i, u (S i) (S j)) +
        c * ∑ i ∈ Finset.univ.erase k, u (S i) (S k) :=
  pairFieldSum_erase_add c hu (Finset.mem_univ k) S

/-- The V-statistics energy is invariant under permutations of its arguments. -/
theorem pairFieldEnergy_comp_perm {M : ℕ} (c : ℝ) (u : ℝ → ℝ → ℝ) (π : Equiv.Perm (Fin M))
    (S : Fin M → ℝ) : pairFieldEnergy c u (S ∘ π) = pairFieldEnergy c u S :=
  pairFieldSum_comp_perm c u π (fun _ _ => Finset.mem_univ _) S

/-- The partials of the V-statistics energy are equivariant: `∂_k V(S ∘ π) = ∂_{π k} V(S)`. -/
theorem pairFieldPartial_comp_perm {M : ℕ} (c : ℝ) (w : ℝ → ℝ → ℝ) (π : Equiv.Perm (Fin M))
    (k : Fin M) (S : Fin M → ℝ) :
    pairFieldPartial c w k (S ∘ π) = pairFieldPartial c w (π k) S := by
  simp only [pairFieldPartial_def, Function.comp_apply]
  rw [sum_erase_comp_equiv π (fun k' => w (S (π k)) (S k')) k]

/-- Uniform bound on the two-body partial sum over `K`. -/
theorem abs_pairFieldSum_le {κ : Type*} [DecidableEq κ] {c D : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ∀ x y, |u x y| ≤ D) (K : Finset κ) (S : κ → ℝ) :
    |c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S k₁) (S k₂)| ≤ |c| / 2 * K.card ^ 2 * D := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu 0 0)
  rw [Finset.sum_sum_erase_eq_sum_offDiag, ← abs_two, ← abs_div, abs_two]
  refine (Finset.abs_mul_sum_le_abs_mul_card_mul_of_abs_le _ _ _ fun p _ => hu _ _).trans ?_
  gcongr
  rw [Finset.offDiag_card, sq]
  exact_mod_cast Nat.sub_le _ _

namespace PairPotential

variable {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}

/-- The bound `D` of a `PairPotential` is nonnegative. -/
theorem D_nonneg (hu : PairPotential u w w₁ D) : 0 ≤ D := (abs_nonneg _).trans (hu.abs_le 0 0)

/-- The two-body potential of a `PairPotential` is measurable (it is differentiable). -/
theorem measurable_uncurry (hu : PairPotential u w w₁ D) : Measurable (uncurry u) :=
  (continuous_iff_continuousAt.2 fun p => (hu.hasFDerivAt p.1 p.2).continuousAt).measurable

/-- The partial `w` is measurable: it is the coefficient of `dx` in the Fréchet derivative of
`u`. -/
theorem measurable_partial (hu : PairPotential u w w₁ D) : Measurable (uncurry w) :=
  (measurable_of_hasFDerivAt_fst_snd (b := fun x y => w y x) hu.hasFDerivAt).1

/-- The second partial `w₁` is measurable: it is the derivative of `w` in its first argument. -/
theorem measurable_partial₂ (hu : PairPotential u w w₁ D) : Measurable (uncurry w₁) :=
  (measurable_uncurry_of_hasDerivAt (G := fun y x => w x y) (G' := fun y x => w₁ x y)
    (hu.measurable_partial.comp measurable_swap) fun y x => hu.hasDerivAt_partial x y).comp
    measurable_swap

/-- For fixed `x`, `t ↦ u(t, x)` is measurable. -/
theorem measurable_fst (hu : PairPotential u w w₁ D) (x : ℝ) : Measurable fun t => u t x :=
  hu.measurable_uncurry.comp (measurable_id.prodMk measurable_const)

/-- The partial derivative in the first variable: `∂_t u(t, x) = w(t, x)`. -/
theorem hasDerivAt_fst (hu : PairPotential u w w₁ D) (t x : ℝ) :
    HasDerivAt (fun t => u t x) (w t x) t := by
  have h := (hu.hasFDerivAt t x).comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  exact h.congr_deriv (by simp)

/-- The Fréchet derivative of `S ↦ u(S_{k₁}, S_{k₂})`. -/
theorem hasFDerivAt_comp_apply {M : ℕ} (hu : PairPotential u w w₁ D) (S : Fin M → ℝ)
    (k₁ k₂ : Fin M) :
    HasFDerivAt (fun S : Fin M → ℝ => u (S k₁) (S k₂))
      (w (S k₁) (S k₂) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℝ) k₁ +
        w (S k₂) (S k₁) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℝ) k₂) S := by
  have := (hu.hasFDerivAt (S k₁) (S k₂)).comp S
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℝ) k₁).prod
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℝ) k₂)).hasFDerivAt
  refine this.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
  simp

/-- **The V-statistics energy of a set `K` of constraints satisfies the smart-path hypotheses**,
with partials `c ∑_{k' ∈ K, k' ≠ k} w(S_k, S_{k'})` for `k ∈ K` (and `0` outside `K`), second
partials `c ∑_{k' ∈ K, k' ≠ k} w₁(S_k, S_{k'})`, and the bounds `|V| ≤ |c| |K|² D / 2`,
`|∂_k V|, |∂_k ∂_k V| ≤ |c| |K| D`. -/
theorem toFieldOn {M : ℕ} (hu : PairPotential u w w₁ D) (c : ℝ) (K : Finset (Fin M)) :
    SmartPathFieldPotential
      (fun S : Fin M → ℝ => c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S k₁) (S k₂))
      (fun k S => if k ∈ K then c * ∑ k' ∈ K.erase k, w (S k) (S k') else 0)
      (fun k S => if k ∈ K then c * ∑ k' ∈ K.erase k, w₁ (S k) (S k') else 0)
      (|c| * (K.card : ℝ) ^ 2 * D / 2) (|c| * (K.card : ℝ) * D) (|c| * (K.card : ℝ) * D) := by
  have hb {f : ℝ → ℝ → ℝ} (hf : ∀ x y, |f x y| ≤ D) (k : Fin M) (S : Fin M → ℝ) :
      |if k ∈ K then c * ∑ k' ∈ K.erase k, f (S k) (S k') else 0| ≤ |c| * K.card * D := by
    have hD := hu.D_nonneg
    split_ifs
    · refine (Finset.abs_mul_sum_le_abs_mul_card_mul_of_abs_le c _ _ fun k' _ => hf _ _).trans ?_
      gcongr
      exact Finset.erase_subset _ _
    · rw [abs_zero]; positivity
  refine ⟨fun S => ?_, fun k S => ?_, fun S => (abs_pairFieldSum_le hu.abs_le K S).trans_eq
    (by ring), hb hu.abs_partial_le, hb hu.abs_partial₂_le⟩
  · have h := (HasFDerivAt.fun_sum (u := K) fun k₁ _ =>
      HasFDerivAt.fun_sum (u := K.erase k₁) fun k₂ _ =>
      hu.hasFDerivAt_comp_apply S k₁ k₂).const_mul (c / 2)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
    simp only [_root_.smul_apply, _root_.sum_apply, _root_.add_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_add_distrib]
    rw [sum_sum_erase_comm (fun k₁ k₂ => w (S k₂) (S k₁) * h k₂), ← two_mul]
    simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · by_cases hk : k ∈ K
    · simp only [hk, ↓reduceIte]
      refine ((HasDerivAt.fun_sum fun k' (_ : k' ∈ K.erase k) =>
        hu.hasDerivAt_partial (S k) (S k')).const_mul c).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun r => ?_)
      simp only [update_self]
      rw [Finset.sum_erase_apply_update K (fun _ => w r)]
    · simpa [hk] using hasDerivAt_const (S k) (0 : ℝ)

/-- **The V-statistics energy satisfies the smart-path hypotheses**, with partials
`c ∑_{k' ≠ k} w(S_k, S_{k'})`, second partials `c ∑_{k' ≠ k} w₁(S_k, S_{k'})` and the bounds
`|V| ≤ |c| M² D / 2`, `|∂_kV|, |∂_k∂_kV| ≤ |c| M D`: the case `K = univ` of `toFieldOn`. -/
theorem toField {M : ℕ} (hu : PairPotential u w w₁ D) (c : ℝ) :
    SmartPathFieldPotential (pairFieldEnergy (M := M) c u) (pairFieldPartial c w)
      (pairFieldPartial c w₁) (|c| * M ^ 2 * D / 2) (|c| * M * D) (|c| * M * D) := by
  have h := hu.toFieldOn (M := M) c Finset.univ
  simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin] at h
  exact h

end PairPotential

/-- **The triple term** of the book's `A_{ℓ,ℓ'}` (5.15):
`ε_x ε_y w(S_{k₁}(x), S_{k₂}(x)) w(S_{k₁}(y), S_{k₃}(y))`, the fields taken at time `t`. -/
noncomputable def pairTripleKernel {N M : ℕ} (w : ℝ → ℝ → ℝ) (t : ℝ) (ω : SmartPathDisorder N M)
    (k₁ k₂ k₃ : Fin M) (x y : SmartPathState N M) : ℝ :=
  ((x.1.2 : ℤ) : ℝ) * ((y.1.2 : ℤ) : ℝ) *
    (w (smartPathField t ω x k₁) (smartPathField t ω x k₂) *
      w (smartPathField t ω y k₁) (smartPathField t ω y k₃))

/-- Unfolding of `pairTripleKernel`. -/
theorem pairTripleKernel_def {N M : ℕ} (w : ℝ → ℝ → ℝ) (t : ℝ) (ω : SmartPathDisorder N M)
    (k₁ k₂ k₃ : Fin M) (x y : SmartPathState N M) :
    pairTripleKernel w t ω k₁ k₂ k₃ x y = ((x.1.2 : ℤ) : ℝ) * ((y.1.2 : ℤ) : ℝ) *
      (w (smartPathField t ω x k₁) (smartPathField t ω x k₂) *
        w (smartPathField t ω y k₁) (smartPathField t ω y k₃)) := rfl

/-- The product of two partials `∂_kV(S) ∂_kV(S')` of the pairwise energy is `c²` times a double sum
of products of two values of `w`. -/
theorem pairFieldPartial_mul_pairFieldPartial {M : ℕ} (c : ℝ) (w : ℝ → ℝ → ℝ) (k : Fin M)
    (S S' : Fin M → ℝ) :
    pairFieldPartial c w k S * pairFieldPartial c w k S' =
      c ^ 2 * ∑ k₂ ∈ Finset.univ.erase k, ∑ k₃ ∈ Finset.univ.erase k,
        w (S k) (S k₂) * w (S' k) (S' k₃) := by
  rw [pairFieldPartial_def, pairFieldPartial_def, ← Finset.sum_mul_sum]
  ring

/-- The kernel `U_k` of the pairwise energy is `c² ∑_{k₂ ≠ k} ∑_{k₃ ≠ k}` of the triple terms,
the summand of the book's `A_{ℓ,ℓ'}` (5.15). -/
theorem smartPathFieldKernel_pairFieldPartial {N M : ℕ} (c : ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ)
    (ω : SmartPathDisorder N M) (k : Fin M) (x y : SmartPathState N M) :
    smartPathFieldKernel (pairFieldPartial c w) t ω k x y =
      c ^ 2 * ∑ k₂ ∈ Finset.univ.erase k, ∑ k₃ ∈ Finset.univ.erase k,
        pairTripleKernel w t ω k k₂ k₃ x y := by
  rw [smartPathFieldKernel_eq, mul_assoc, pairFieldPartial_mul_pairFieldPartial, mul_left_comm]
  simp only [Finset.mul_sum, pairTripleKernel_def]

/-- A triple term is bounded by `D²` when `|w| ≤ D`. -/
theorem abs_pairTripleKernel_le {N M : ℕ} {w : ℝ → ℝ → ℝ} {D : ℝ} (hw : ∀ x y, |w x y| ≤ D)
    (t : ℝ) (ω : SmartPathDisorder N M) (k₁ k₂ k₃ : Fin M) (x y : SmartPathState N M) :
    |pairTripleKernel w t ω k₁ k₂ k₃ x y| ≤ D ^ 2 := by
  simp only [pairTripleKernel_def, abs_mul, abs_unit_intCast, one_mul, sq]
  exact mul_le_mul (hw _ _) (hw _ _) (abs_nonneg _) ((abs_nonneg _).trans (hw 0 0))

/-- The triple term is jointly measurable in the disorder and the two states, for a
measurable `w`. -/
theorem measurable_pairTripleKernel_joint {N M : ℕ} {w : ℝ → ℝ → ℝ} (hw : Measurable (uncurry w))
    (t : ℝ) (k₁ k₂ k₃ : Fin M) :
    Measurable fun p : SmartPathDisorder N M × (SmartPathState N M × SmartPathState N M) =>
      pairTripleKernel w t p.1 k₁ k₂ k₃ p.2.1 p.2.2 := by
  have hg (k : Fin M) := measurable_lastSpin_mul_partial (N := N) (k := k₁)
    (V' := fun _ S => w (S k₁) (S k)) (hw.comp (f := fun S : Fin M → ℝ => (S k₁, S k))
      ((measurable_pi_apply k₁).prodMk (measurable_pi_apply k))) t
  have h1 := (hg k₂).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd) :
    Measurable fun p : SmartPathDisorder N M × (SmartPathState N M × SmartPathState N M) =>
      (p.1, p.2.1))
  have h2 := (hg k₃).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd) :
    Measurable fun p : SmartPathDisorder N M × (SmartPathState N M × SmartPathState N M) =>
      (p.1, p.2.2))
  convert h1.mul h2 using 1
  funext p
  simp only [pairTripleKernel_def, Pi.mul_apply, Function.comp_apply]
  ring

/-- A permutation of the constraints permutes the indices of the triple term. -/
theorem pairTripleKernel_perm {N M : ℕ} (w : ℝ → ℝ → ℝ) (t : ℝ) (π : Equiv.Perm (Fin M))
    (ω : SmartPathDisorder N M) (k₁ k₂ k₃ : Fin M) (a b : SmartPathState N M) :
    pairTripleKernel w t (smartPathDisorderPerm π ω) k₁ k₂ k₃ (smartPathStatePerm π a)
        (smartPathStatePerm π b) = pairTripleKernel w t ω (π k₁) (π k₂) (π k₃) a b := by
  simp only [pairTripleKernel_def, smartPathField_perm]
  rfl

/-- **Proposition 5.2.2.** For `0 < t < 1`, a two-body potential satisfying `PairPotential`, any
coefficient `c` (the book's `1/N`), any finite law `Pold` of the old couplings, any variance `v` of
the last field (the book's `r`) and any spin-only observable `f` of `n` replicas,
`ν_t'(f) = (1/N) ∑_k ν_t(f pd(U_k)) − v ν_t(f pd(ε ε'))` with
`U_k = ε ε' ∂_kV(S) ∂_kV(S')`, `∂_kV = c ∑_{k' ≠ k} w(S_k, S_{k'})`. Expanding `U_k`
(`smartPathFieldKernel_pairFieldPartial`) and the pair combination `pd` gives the book's
`I + II` of (5.14)–(5.17). -/
theorem hasDerivAt_integral_integral_pi_pairFieldEnergy {N M : ℕ}
    {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ] {R : Type*}
    [Fintype R] [LinearOrder R] {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {u w w₁ : ℝ → ℝ → ℝ}
    {D : ℝ} (hu : PairPotential u w w₁ D) (c : ℝ) (v : ℝ≥0)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold]
    (f : (R → PerceptronSpin N) → ℝ) :
    HasDerivAt (fun s => ∫ ω, ∫ σ : R → SmartPathState N M, f (fun r => (σ r).1)
        ∂(Measure.pi fun _ : R =>
          (smartBase[ρ, M]).tilted (smartPathFieldEnergy (pairFieldEnergy c u) s ω))
        ∂smartPathDisorder Pold v)
      (1 / ((N : ℝ) + 1) * ∑ k : Fin M, ∫ ω, replicaPairAverage
          ((smartBase[ρ, M]).tilted (smartPathFieldEnergy (pairFieldEnergy c u) t ω))
          (fun σ : R → SmartPathState N M => f (fun r => (σ r).1))
          (smartPathFieldKernel (pairFieldPartial c w) t ω k) ∂(smartPathDisorder Pold v) -
        (v : ℝ) * ∫ ω, replicaPairAverage
          ((smartBase[ρ, M]).tilted (smartPathFieldEnergy (pairFieldEnergy c u) t ω))
          (fun σ : R → SmartPathState N M => f (fun r => (σ r).1)) lastSpinKernel
          ∂(smartPathDisorder Pold v)) t :=
  hasDerivAt_integral_integral_pi_smartPathFieldEnergy_ibp ht (hu.toField c) v f

/-- **The derivative along the smart path is bounded by the average of `|f|`.** For a field
energy with `|∂_kV| ≤ D`, an observable `f` of `n` replicas and `t ∈ (0, 1)`,
`|ν_t(f)'| ≤ 2 n² (M D²/(N+1) + v) ν_t(|f|)`, whatever the spin law `ρ` and the law `Pold` of the
old couplings.  It is the derivative formula
`hasDerivAt_integral_integral_pi_smartPathFieldEnergy_ibp` with `|U_k| ≤ D²`, `|ε ε'| ≤ 1`
(`abs_integral_replicaPairAverage_tilted_le`). -/
theorem abs_deriv_integral_integral_pi_smartPathFieldEnergy_le_mul_integral_abs {N M : ℕ}
    {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ] {R : Type*} [Fintype R]
    [LinearOrder R] {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {B D D₂ : ℝ}
    (hu : SmartPathFieldPotential V V' V'' B D D₂) (v : ℝ≥0)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold]
    (f : (R → PerceptronSpin N) → ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    |deriv (fun s => ∫ ω, ∫ σ : R → SmartPathState N M, f (fun r => (σ r).1)
        ∂(Measure.pi fun _ : R => (smartBase[ρ, M]).tilted (smartPathFieldEnergy V s ω))
        ∂smartPathDisorder Pold v) t| ≤
      2 * (Fintype.card R : ℝ) ^ 2 * (M * D ^ 2 / ((N : ℝ) + 1) + v) *
        ∫ ω, ∫ σ : R → SmartPathState N M, |f (fun r => (σ r).1)|
          ∂(Measure.pi fun _ : R => (smartBase[ρ, M]).tilted (smartPathFieldEnergy V t ω))
          ∂smartPathDisorder Pold v := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun x ↦ |f x|
  have hFm := measurable_spin_only (N := N) (M := M) f
  have hFb : ∀ σ : R → SmartPathState N M, |f (fun r => (σ r).1)| ≤ C := fun σ => hC _
  rw [(hasDerivAt_integral_integral_pi_smartPathFieldEnergy_ibp (ρ := ρ) ht hu v f).deriv]
  have hE := measurable_smartPathFieldEnergy (N := N) hu.measurable t
  have hk (k : Fin M) := abs_integral_replicaPairAverage_tilted_le (μ := smartBase[ρ, M])
    (E := smartPathFieldEnergy V t) hE (P := smartPathDisorder Pold v)
    (U := fun ω => smartPathFieldKernel V' t ω k)
    (fun ω a b => abs_smartPathFieldKernel_le hu.abs_partial_le t ω k a b) hFm hFb
  have hl := abs_integral_replicaPairAverage_tilted_le (μ := smartBase[ρ, M])
    (E := smartPathFieldEnergy V t) hE (P := smartPathDisorder Pold v)
    (U := fun _ => lastSpinKernel)
    (fun _ a b => abs_lastSpinKernel_le a b) hFm hFb
  obtain ⟨G, hGdef⟩ : ∃ G, G = ∫ ω, ∫ σ : R → SmartPathState N M, |f (fun r => (σ r).1)|
      ∂(Measure.pi fun _ : R => (smartBase[ρ, M]).tilted (smartPathFieldEnergy V t ω))
      ∂smartPathDisorder Pold v := ⟨_, rfl⟩
  rw [← hGdef] at hk hl ⊢
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.2 hN), NNReal.abs_eq]
  calc 1 / ((N : ℝ) + 1) * |∑ k : Fin M, _| + (v : ℝ) * |_|
      ≤ 1 / ((N : ℝ) + 1) * ∑ _k : Fin M, 2 * (Fintype.card R : ℝ) ^ 2 * (D * D) * G +
          (v : ℝ) * (2 * (Fintype.card R : ℝ) ^ 2 * 1 * G) := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hk k)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- **Grönwall along the smart path for a general field energy.** For `f ≥ 0` spin-only,
`t ∈ [0, 1]` and a field energy with `|∂_kV| ≤ D`,
`ν_t(f) ≤ exp(2 n² (M D²/(N+1) + v)(1 − t)) ν_1(f)`, `n` the number of replicas. The derivative
formula bounds `|ν_s'(f)|` by `2 n² (M D²/(N+1) + v) ν_s(f)`
(`abs_deriv_integral_integral_pi_smartPathFieldEnergy_le_mul_integral_abs`); `t ↦ ν_t(f)` is
continuous on `[0, 1]` and backward Grönwall concludes. -/
theorem integral_integral_pi_smartPathFieldEnergy_le_exp_mul {N M : ℕ}
    {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ] {R : Type*} [Fintype R]
    [LinearOrder R] {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {B D D₂ : ℝ}
    (hu : SmartPathFieldPotential V V' V'' B D D₂) (v : ℝ≥0)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold]
    (f : (R → PerceptronSpin N) → ℝ) (hf0 : ∀ σ, 0 ≤ f σ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, ∫ σ : R → SmartPathState N M, f (fun r => (σ r).1)
        ∂(Measure.pi fun _ : R => (smartBase[ρ, M]).tilted (smartPathFieldEnergy V t ω))
        ∂smartPathDisorder Pold v ≤
      Real.exp (2 * (Fintype.card R : ℝ) ^ 2 * (M * D ^ 2 / ((N : ℝ) + 1) + v) * (1 - t)) *
        ∫ ω, ∫ σ : R → SmartPathState N M, f (fun r => (σ r).1)
          ∂(Measure.pi fun _ : R => (smartBase[ρ, M]).tilted (smartPathFieldEnergy V 1 ω))
          ∂smartPathDisorder Pold v := by
  refine le_exp_mul_endpoint_of_exists_hasDerivAt
    (continuousOn_integral_integral_pi_smartPathFieldEnergy hu.continuous hu.abs_le v f)
    (fun s hs => ?_) ht
  have hd := hasDerivAt_integral_integral_pi_smartPathFieldEnergy_ibp (ρ := ρ) (Pold := Pold)
    hs hu v f
  refine ⟨_, hd, ?_⟩
  have h := abs_deriv_integral_integral_pi_smartPathFieldEnergy_le_mul_integral_abs (ρ := ρ) hu v
    (Pold := Pold) f hs
  rw [hd.deriv] at h
  simp only [abs_of_nonneg (hf0 _)] at h
  exact neg_le_of_abs_le h

/-- The exponent of the Grönwall bound for the V-statistics energy with `c = 1/(N+1)` is at most
`4 n²` when `D² α³ ≤ 1` and `v ≤ 1` (`α = M/(N+1)`): the arithmetic of Corollary 5.2.3. -/
theorem gronwall_exponent_pairFieldEnergy_le {N M : ℕ} {D : ℝ} (n : ℝ)
    (hα : D ^ 2 * ((M : ℝ) / ((N : ℝ) + 1)) ^ 3 ≤ 1) {v : ℝ≥0} (hv : (v : ℝ) ≤ 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    2 * n ^ 2 * (M * (|1 / ((N : ℝ) + 1)| * M * D) ^ 2 / ((N : ℝ) + 1) + v) * (1 - t) ≤
      4 * n ^ 2 := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hK : (M : ℝ) * (|1 / ((N : ℝ) + 1)| * M * D) ^ 2 / ((N : ℝ) + 1) =
      D ^ 2 * ((M : ℝ) / ((N : ℝ) + 1)) ^ 3 := by
    rw [abs_of_pos (one_div_pos.2 hN)]
    field_simp
  rw [hK]
  have h1t : 1 - t ≤ 1 := by linarith [ht.1]
  have h0t : 0 ≤ 1 - t := by linarith [ht.2]
  have hsum : D ^ 2 * ((M : ℝ) / ((N : ℝ) + 1)) ^ 3 + v ≤ 2 := by linarith
  calc 2 * n ^ 2 * (D ^ 2 * ((M : ℝ) / ((N : ℝ) + 1)) ^ 3 + v) * (1 - t)
      ≤ 2 * n ^ 2 * 2 * 1 := by gcongr
    _ = 4 * n ^ 2 := by ring

/-- **Corollary 5.2.3.** For the V-statistics energy with `c = 1/N` (the repository's
`1/(N + 1)`), `α = M/N`, `D² α³ ≤ 1` and `|r| ≤ 1`, every spin-only `f ≥ 0` of `n` replicas
satisfies `ν_t(f) ≤ e^{4 n²} ν_1(f)` for `t ∈ [0, 1]`, which is (5.19) with `L = e⁴`. -/
theorem integral_integral_pi_pairFieldEnergy_le_exp_mul {N M : ℕ}
    {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ] {R : Type*} [Fintype R]
    [LinearOrder R] {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ} (hu : PairPotential u w w₁ D)
    (hα : D ^ 2 * ((M : ℝ) / ((N : ℝ) + 1)) ^ 3 ≤ 1) {v : ℝ≥0} (hv : (v : ℝ) ≤ 1)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold]
    (f : (R → PerceptronSpin N) → ℝ) (hf0 : ∀ σ, 0 ≤ f σ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, ∫ σ : R → SmartPathState N M, f (fun r => (σ r).1)
        ∂(Measure.pi fun _ : R => (smartBase[ρ, M]).tilted
          (smartPathFieldEnergy (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) t ω))
        ∂smartPathDisorder Pold v ≤
      Real.exp (4 * (Fintype.card R : ℝ) ^ 2) *
        ∫ ω, ∫ σ : R → SmartPathState N M, f (fun r => (σ r).1)
          ∂(Measure.pi fun _ : R => (smartBase[ρ, M]).tilted
            (smartPathFieldEnergy (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) 1 ω))
          ∂smartPathDisorder Pold v :=
  (integral_integral_pi_smartPathFieldEnergy_le_exp_mul (hu.toField _) v f hf0 ht).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
      (gronwall_exponent_pairFieldEnergy_le _ hα hv ht))
      (integral_nonneg fun _ => integral_nonneg fun _ => hf0 _))

end SpinGlasses

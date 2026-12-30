/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionVariancePathConfined
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The derivative of the free energy of a confined energy with random constraints

The energy is `∑ k, W r k (p r * ∑ i, g k i * X i x + β r * v k) + γ r * ∑ i, g₀ i * X i x - q x`.
The Gaussian matrix `g`, the Gaussian variables `v k` of the constraints and the Gaussian field `g₀`
are independent, and `X i` are observables of the state with `|X i x| ≤ ‖x‖`, for instance the
coordinates. The potentials `W r k` and the coefficients `p`, `β`, `γ` depend on a parameter `r`.
A Gaussian variable which is averaged inside the partition function can be put into the potential:
this is the function `W r k y = log 𝔼 exp u (y + δ r ξ)`.

The derivative in `r` contains only the products `p' p`, `β' β` and `γ' γ`, that is, half of the
derivatives of the variances.

## Main results

* `ProbabilityTheory.hasDerivAt_integral_log_integral_exp_random_constraints`: the derivative.
* `ProbabilityTheory.exists_constraint_energy_bounds`: the energy is confined up to a random linear
  term.
-/

@[expose] public section

open MeasureTheory Filter Topology Function

namespace ProbabilityTheory

variable {K ι : Type*}

section Coordinates

/-- The standard Gaussian coordinates of the disorder `(g, v, g₀)`. -/
private def constraintCoord : (K × ι) ⊕ (K ⊕ ι) → (K → ι → ℝ) × (K → ℝ) × (ι → ℝ) → ℝ :=
  Sum.elim (fun j ω => ω.1 j.1 j.2) (Sum.elim (fun k ω => ω.2.1 k) fun i ω => ω.2.2 i)

/-- The line through a disorder which moves one coordinate. -/
private def constraintLine [DecidableEq K] [DecidableEq ι] : (K × ι) ⊕ (K ⊕ ι) →
    (K → ι → ℝ) × (K → ℝ) × (ι → ℝ) → ℝ → (K → ι → ℝ) × (K → ℝ) × (ι → ℝ) :=
  Sum.elim (fun j ω τ => (update ω.1 j.1 (update (ω.1 j.1) j.2 τ), ω.2))
    (Sum.elim (fun k ω τ => (ω.1, update ω.2.1 k τ, ω.2.2)) fun i ω τ =>
      (ω.1, ω.2.1, update ω.2.2 i τ))

/-- The law of the disorder, with independent standard Gaussian entries. -/
local notation "constraintLaw" => Measure.prod
  (Measure.pi fun _ : K => Measure.pi fun _ : ι => gaussianReal 0 1)
  (Measure.prod (Measure.pi fun _ : K => gaussianReal 0 1)
    (Measure.pi fun _ : ι => gaussianReal 0 1))

private theorem isStdGaussianCoord_constraintCoord [Fintype K] [Fintype ι] [DecidableEq K]
    [DecidableEq ι] (j : (K × ι) ⊕ (K ⊕ ι)) :
    IsStdGaussianCoord constraintLaw (constraintCoord j) (constraintLine j) := by
  rcases j with ⟨k, i⟩ | k | i
  · exact (IsStdGaussianCoord.pi (μ := fun _ : K => Measure.pi fun _ : ι => gaussianReal 0 1)
      (IsStdGaussianCoord.pi (μ := fun _ : ι => gaussianReal 0 1)
        isStdGaussianCoord_gaussianReal)).prod_left
  · exact (IsStdGaussianCoord.pi (μ := fun _ : K => gaussianReal 0 1)
      isStdGaussianCoord_gaussianReal).prod_left.prod_right
  · exact (IsStdGaussianCoord.pi (μ := fun _ : ι => gaussianReal 0 1)
      isStdGaussianCoord_gaussianReal).prod_right.prod_right

private theorem measurable_constraintCoord (j : (K × ι) ⊕ (K ⊕ ι)) :
    Measurable (constraintCoord j) := by
  rcases j with ⟨k, i⟩ | k | i <;> simp only [constraintCoord, Sum.elim_inl, Sum.elim_inr] <;>
    fun_prop

private theorem constraintLine_self [DecidableEq K] [DecidableEq ι] (j : (K × ι) ⊕ (K ⊕ ι))
    (ω : (K → ι → ℝ) × (K → ℝ) × (ι → ℝ)) : constraintLine j ω (constraintCoord j ω) = ω := by
  rcases j with ⟨k, i⟩ | k | i <;> simp [constraintCoord, constraintLine]

private theorem abs_constraintCoord_line_le [DecidableEq K] [DecidableEq ι]
    (j' j : (K × ι) ⊕ (K ⊕ ι)) (ω : (K → ι → ℝ) × (K → ℝ) × (ι → ℝ)) (τ : ℝ) :
    |constraintCoord j' (constraintLine j ω τ)| ≤ |constraintCoord j' ω| + |τ| := by
  have h (x : ℝ) : |x| ≤ |x| + |τ| := le_add_of_nonneg_right (abs_nonneg τ)
  have h' (x : ℝ) : |τ| ≤ |x| + |τ| := le_add_of_nonneg_left (abs_nonneg x)
  rcases j' with ⟨k', i'⟩ | k' | i' <;> rcases j with ⟨k, i⟩ | k | i <;>
    simp only [constraintCoord, constraintLine, Sum.elim_inl, Sum.elim_inr, h]
  · rcases eq_or_ne k' k with rfl | hk
    · rw [update_self, update_apply]
      split_ifs <;> simp only [h, h']
    · rw [update_of_ne hk]
      exact h _
  · rw [update_apply]
    split_ifs <;> simp only [h, h']
  · rw [update_apply]
    split_ifs <;> simp only [h, h']

private theorem integrable_one_add_sum_abs_constraintCoord_pow [Fintype K] [Fintype ι] (n : ℕ) :
    Integrable (fun ω : (K → ι → ℝ) × (K → ℝ) × (ι → ℝ) =>
      (1 + ∑ j, |constraintCoord j ω|) ^ n) constraintLaw := by
  have h (j) : MemLp (fun ω : (K → ι → ℝ) × (K → ℝ) × (ι → ℝ) => |constraintCoord j ω|) n
      constraintLaw := by
    refine MemLp.abs ?_
    rcases j with ⟨k, i⟩ | k | i
    · exact ((memLp_coord_pi_gaussianReal i n).comp_measurePreserving
        (measurePreserving_eval (fun _ : K => Measure.pi fun _ : ι => gaussianReal 0 1)
          k)).comp_measurePreserving measurePreserving_fst
    · exact ((memLp_coord_pi_gaussianReal k n).comp_measurePreserving
        measurePreserving_fst).comp_measurePreserving measurePreserving_snd
    · exact ((memLp_coord_pi_gaussianReal i n).comp_measurePreserving
        measurePreserving_snd).comp_measurePreserving measurePreserving_snd
  have h1 := (memLp_const (1 : ℝ)).add (memLp_finsetSum Finset.univ fun j _ => h j)
  exact h1.integrable_norm_pow'.mono' (h1.aestronglyMeasurable.pow n)
    (ae_of_all _ fun ω => (norm_pow _ _).le)

private theorem hasDerivAt_sum_update_mul [Fintype ι] [DecidableEq ι] (g X : ι → ℝ) (i : ι)
    (τ : ℝ) : HasDerivAt (fun q => ∑ i', update g i q i' * X i') (X i) τ :=
  (HasDerivAt.fun_sum fun i' _ =>
    (hasDerivAt_pi.1 (hasDerivAt_update g i τ) i').mul_const (X i')).congr_deriv (by
      simp [Pi.single_apply])

/-- The derivative of the constraints along the line of one coordinate. -/
private theorem hasDerivAt_constraint_line [Fintype ι] [DecidableEq K] [DecidableEq ι]
    (p β : ℝ) (X : ι → ℝ) (ω : (K → ι → ℝ) × (K → ℝ) × (ι → ℝ))
    (j : (K × ι) ⊕ (K ⊕ ι)) (k : K) (τ : ℝ) :
    HasDerivAt (fun q => p * ∑ i, (constraintLine j ω q).1 k i * X i +
        β * (constraintLine j ω q).2.1 k)
      (Sum.elim (fun j => if k = j.1 then p * X j.2 else 0)
        (Sum.elim (fun k' => if k = k' then β else 0) fun _ => 0) j) τ := by
  rcases j with ⟨k', i⟩ | k' | i <;> simp only [constraintLine, Sum.elim_inl, Sum.elim_inr]
  · refine HasDerivAt.add_const _ ?_
    split_ifs with h
    · subst h
      simp only [update_self]
      exact (hasDerivAt_sum_update_mul _ X i τ).const_mul p
    · simp only [update_of_ne h]
      exact hasDerivAt_const _ _
  · refine HasDerivAt.const_add _ ?_
    refine ((hasDerivAt_pi.1 (hasDerivAt_update ω.2.1 k' τ) k).const_mul β).congr_deriv ?_
    simp [Pi.single_apply]
  · exact hasDerivAt_const _ _

private theorem hasDerivAt_field_line [Fintype ι] [DecidableEq K] [DecidableEq ι] (X : ι → ℝ)
    (ω : (K → ι → ℝ) × (K → ℝ) × (ι → ℝ)) (j : (K × ι) ⊕ (K ⊕ ι)) (τ : ℝ) :
    HasDerivAt (fun q => ∑ i, (constraintLine j ω q).2.2 i * X i)
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) X) j) τ := by
  rcases j with j | k | i <;> simp only [constraintLine, Sum.elim_inl, Sum.elim_inr]
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_sum_update_mul _ X i τ

/-- Bounds for the constraints and for the field by the size of the disorder. -/
private theorem abs_constraint_le [Fintype K] [Fintype ι] {p β B : ℝ} (hp : |p| ≤ B) (hβ : |β| ≤ B)
    {X : ι → ℝ} {R : ℝ} (hR0 : 0 ≤ R) (hX : ∀ i, |X i| ≤ R) (ω : (K → ι → ℝ) × (K → ℝ) × (ι → ℝ)) :
    (∀ k, R ≤ 1 → |p * ∑ i, ω.1 k i * X i + β * ω.2.1 k| ≤
      B * (1 + ∑ j, |constraintCoord j ω|)) ∧
    |∑ i, ω.2.2 i * X i| ≤ (1 + ∑ j, |constraintCoord j ω|) * R := by
  have hB : 0 ≤ B := (abs_nonneg p).trans hp
  have hsum (g : ι → ℝ) : |∑ i, g i * X i| ≤ (∑ i, |g i|) * R := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hX i) (abs_nonneg _)
  simp only [constraintCoord, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_prod_type]
  have n1 : 0 ≤ ∑ k, ∑ i, |ω.1 k i| := by positivity
  have n2 : 0 ≤ ∑ k, |ω.2.1 k| := by positivity
  have n3 : 0 ≤ ∑ i, |ω.2.2 i| := by positivity
  constructor
  · intro k hR
    have h1 : ∑ i, |ω.1 k i| ≤ ∑ k, ∑ i, |ω.1 k i| :=
      Finset.single_le_sum (f := fun k => ∑ i, |ω.1 k i|) (fun _ _ => by positivity)
        (Finset.mem_univ k)
    have h2 : |ω.2.1 k| ≤ ∑ k, |ω.2.1 k| :=
      Finset.single_le_sum (f := fun k => |ω.2.1 k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    have h3 := (hsum (ω.1 k)).trans (mul_le_of_le_one_right (by positivity) hR)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul hp h3 (abs_nonneg _) hB) (mul_le_mul hβ h2 (abs_nonneg _)
      hB)).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) hB
  · exact (hsum _).trans (mul_le_mul_of_nonneg_right (by linarith) hR0)

end Coordinates

section Derivative

/-- The law of the disorder, with independent standard Gaussian entries. -/
local notation "constraintLaw[" K ", " ι "]" => Measure.prod
  (Measure.pi fun _ : K => Measure.pi fun _ : ι => gaussianReal 0 1)
  (Measure.prod (Measure.pi fun _ : K => gaussianReal 0 1)
    (Measure.pi fun _ : ι => gaussianReal 0 1))

/-- The coefficients of the Gaussian coordinates in the energy. -/
private def constraintCoeff (p β γ : ℝ) : (K × ι) ⊕ (K ⊕ ι) → ℝ :=
  Sum.elim (fun _ => p) (Sum.elim (fun _ => β) fun _ => γ)

/-- The derivatives of the energy along the coordinates, without the coefficients. -/
private def constraintDeriv (A : K → ℝ) (X : ι → ℝ) : (K × ι) ⊕ (K ⊕ ι) → ℝ :=
  Sum.elim (fun j => A j.1 * X j.2) (Sum.elim A X)

/-- The second derivatives of the energy along the coordinates, without the coefficients. -/
private def constraintDeriv₂ (A' : K → ℝ) (X : ι → ℝ) : (K × ι) ⊕ (K ⊕ ι) → ℝ :=
  Sum.elim (fun j => A' j.1 * X j.2 ^ 2) (Sum.elim A' fun _ => 0)

private theorem abs_constraintDeriv_le {A A' : K → ℝ} {X : ι → ℝ} {D C R : ℝ}
    (hA : ∀ k, |A k| ≤ D) (hA' : ∀ k, |A' k| ≤ D) (hR : 0 ≤ R) (hX : ∀ i, |X i| ≤ R) (hC : 1 ≤ C)
    (hDC : |D| ≤ C) (j : (K × ι) ⊕ (K ⊕ ι)) :
    |constraintDeriv A X j| ≤ C * (1 + R) ∧ |constraintDeriv₂ A' X j| ≤ C * (1 + R) ^ 2 := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have h1 (k) : |A k| ≤ C := (hA k).trans ((le_abs_self D).trans hDC)
  have h2 (k) : |A' k| ≤ C := (hA' k).trans ((le_abs_self D).trans hDC)
  have h3 (i) : |X i| ≤ 1 + R := (hX i).trans (by linarith)
  have h4 : 1 ≤ 1 + R := by linarith
  have h5 := one_le_pow₀ (n := 2) h4
  have h6 (i) : |X i ^ 2| ≤ (1 + R) ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h3 i) 2
  rcases j with ⟨k, i⟩ | k | i <;>
    simp only [constraintDeriv, constraintDeriv₂, Sum.elim_inl, Sum.elim_inr, abs_mul, abs_zero]
  · exact ⟨mul_le_mul (h1 k) (h3 i) (abs_nonneg _) hC0, mul_le_mul (h2 k) (h6 i) (abs_nonneg _) hC0⟩
  · exact ⟨(h1 k).trans (le_mul_of_one_le_right hC0 h4),
      (h2 k).trans (le_mul_of_one_le_right hC0 h5)⟩
  · exact ⟨(h3 i).trans (le_mul_of_one_le_left (by linarith) hC), by positivity⟩

/-- The derivative of the energy along the line of one coordinate. -/
private theorem hasDerivAt_constraint_energy_line [Fintype K] [Fintype ι] [DecidableEq K]
    [DecidableEq ι] {W A : K → ℝ → ℝ} (hW : ∀ k y, HasDerivAt (W k) (A k y) y)
    (p β γ q₀ : ℝ) (X : ι → ℝ) (ω : (K → ι → ℝ) × (K → ℝ) × (ι → ℝ))
    (j : (K × ι) ⊕ (K ⊕ ι)) (τ : ℝ) :
    HasDerivAt (fun q => (∑ k, W k (p * ∑ i, (constraintLine j ω q).1 k i * X i +
        β * (constraintLine j ω q).2.1 k)) + γ * ∑ i, (constraintLine j ω q).2.2 i * X i - q₀)
      (constraintCoeff p β γ j * constraintDeriv (fun k => A k (p * ∑ i,
        (constraintLine j ω τ).1 k i * X i + β * (constraintLine j ω τ).2.1 k)) X j) τ := by
  refine (((HasDerivAt.fun_sum fun k _ => (hW k _).comp τ
    (hasDerivAt_constraint_line p β X ω j k τ)).add
    ((hasDerivAt_field_line X ω j τ).const_mul γ)).sub_const q₀).congr_deriv ?_
  rcases j with ⟨k, i⟩ | k | i <;>
    simp [constraintCoeff, constraintDeriv, mul_comm, mul_assoc]

/-- The second derivative of the energy along the line of one coordinate. -/
private theorem hasDerivAt_constraintDeriv_line [Fintype ι] [DecidableEq K] [DecidableEq ι]
    {A A' : K → ℝ → ℝ} (hA : ∀ k y, HasDerivAt (A k) (A' k y) y) (p β γ : ℝ) (X : ι → ℝ)
    (ω : (K → ι → ℝ) × (K → ℝ) × (ι → ℝ)) (j : (K × ι) ⊕ (K ⊕ ι)) (τ : ℝ) :
    HasDerivAt (fun q => constraintDeriv (fun k => A k (p * ∑ i,
        (constraintLine j ω q).1 k i * X i + β * (constraintLine j ω q).2.1 k)) X j)
      (constraintCoeff p β γ j * constraintDeriv₂ (fun k => A' k (p * ∑ i,
        (constraintLine j ω τ).1 k i * X i + β * (constraintLine j ω τ).2.1 k)) X j) τ := by
  have h (k) := (hA k _).comp τ (hasDerivAt_constraint_line p β X ω j k τ)
  rcases j with ⟨k, i⟩ | k | i
  · refine ((h k).mul_const (X i)).congr_deriv ?_
    simp only [constraintCoeff, constraintDeriv₂, Sum.elim_inl, ite_true]
    ring
  · refine (h k).congr_deriv ?_
    simp only [constraintCoeff, constraintDeriv₂, Sum.elim_inl, Sum.elim_inr, ite_true]
    ring
  · refine (hasDerivAt_const τ (X i)).congr_deriv ?_
    simp only [constraintCoeff, constraintDeriv₂, Sum.elim_inr, mul_zero]

/-- The derivative of the energy in the parameter. -/
private theorem hasDerivAt_constraint_energy_param [Fintype K] [Fintype ι]
    {W V A : ℝ → K → ℝ → ℝ} {r : ℝ}
    (hW : ∀ k y, HasFDerivAt (fun z : ℝ × ℝ => W z.1 k z.2)
      (V r k y • .fst ℝ ℝ ℝ + A r k y • .snd ℝ ℝ ℝ) (r, y)) {p β γ : ℝ → ℝ} {p' β' γ' : ℝ}
    (hp : HasDerivAt p p' r) (hβ : HasDerivAt β β' r) (hγ : HasDerivAt γ γ' r) (X : ι → ℝ)
    (q₀ : ℝ) (ω : (K → ι → ℝ) × (K → ℝ) × (ι → ℝ)) :
    HasDerivAt (fun r => (∑ k, W r k (p r * ∑ i, ω.1 k i * X i + β r * ω.2.1 k)) +
        γ r * ∑ i, ω.2.2 i * X i - q₀)
      ((∑ k, V r k (p r * ∑ i, ω.1 k i * X i + β r * ω.2.1 k)) + ∑ j, constraintCoeff p' β' γ' j *
        constraintCoord j ω * constraintDeriv (fun k => A r k (p r * ∑ i, ω.1 k i * X i +
          β r * ω.2.1 k)) X j) r := by
  have h (k) : HasDerivAt (fun r => (r, p r * ∑ i, ω.1 k i * X i + β r * ω.2.1 k))
      (1, p' * ∑ i, ω.1 k i * X i + β' * ω.2.1 k) r :=
    (hasDerivAt_id r).prodMk ((hp.mul_const _).add (hβ.mul_const _))
  refine (((HasDerivAt.fun_sum fun k _ =>
    (hW k _).comp_hasDerivAt_of_eq r (h k) rfl).add
    (hγ.mul_const (∑ i, ω.2.2 i * X i))).sub_const q₀).congr_deriv ?_
  simp only [constraintCoeff, constraintCoord, constraintDeriv, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, add_apply,
    smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, mul_one, Finset.sum_add_distrib, mul_add, Finset.mul_sum, add_assoc]
  congr 1
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring)
    (congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => by ring)
      (Finset.sum_congr rfl fun i _ => by ring))

/-- The energy is confined, uniformly in the parameter. -/
private theorem constraint_energy_bounds [Fintype K] [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] {κ D L B C : ℝ} {X : ι → E → ℝ} (hX : ∀ i x, |X i x| ≤ ‖x‖) {q : E → ℝ}
    (hqκ : ∀ x, κ * ‖x‖ ^ 2 ≤ q x) (hqL : ∀ x, ‖x‖ ≤ 1 → q x ≤ L) {W : K → ℝ → ℝ}
    (hW0 : ∀ k y, W k y ≤ 0)
    (hWD : ∀ k y, -D * (1 + |y|) ≤ W k y) {p β γ : ℝ} (hp : |p| ≤ B) (hβ : |β| ≤ B) (hγ : |γ| ≤ B)
    (hC : Fintype.card K * (|D| * (1 + B)) + B + |L| ≤ C)
    (ω : (K → ι → ℝ) × (K → ℝ) × (ι → ℝ)) (x : E) :
    (∑ k, W k (p * ∑ i, ω.1 k i * X i x + β * ω.2.1 k)) + γ * ∑ i, ω.2.2 i * X i x - q x ≤
      C * (1 + ∑ j, |constraintCoord j ω|) * ‖x‖ - κ * ‖x‖ ^ 2 ∧
    (‖x‖ ≤ 1 → -(C * (1 + ∑ j, |constraintCoord j ω|)) ≤
      (∑ k, W k (p * ∑ i, ω.1 k i * X i x + β * ω.2.1 k)) + γ * ∑ i, ω.2.2 i * X i x - q x) := by
  have hB : 0 ≤ B := (abs_nonneg p).trans hp
  obtain ⟨h1, h2⟩ := abs_constraint_le hp hβ (norm_nonneg x) (fun i => hX i x) ω
  set S := 1 + ∑ j, |constraintCoord j ω|
  have hS : 1 ≤ S := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hS0 : 0 ≤ S := zero_le_one.trans hS
  have hF : |γ * ∑ i, ω.2.2 i * X i x| ≤ B * (S * ‖x‖) := abs_mul_le_mul_of_abs_le hγ h2
  have hn : 0 ≤ Fintype.card K * (|D| * (1 + B)) := by positivity
  have hBC : B * (S * ‖x‖) ≤ C * (S * ‖x‖) :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg L]) (by positivity)
  constructor
  · have h3 : ∑ k, W k (p * ∑ i, ω.1 k i * X i x + β * ω.2.1 k) ≤ 0 :=
      Finset.sum_nonpos fun k _ => hW0 k _
    rw [mul_assoc]
    linarith [(abs_le.1 hF).2, hqκ x]
  · intro hx
    have h3 : -(Fintype.card K * (|D| * (1 + B)) * S) ≤
        ∑ k, W k (p * ∑ i, ω.1 k i * X i x + β * ω.2.1 k) := by
      rw [mul_assoc, ← mul_neg, ← nsmul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun k _ => le_trans ?_ (hWD k _)
      rw [neg_mul, neg_le_neg_iff]
      refine (mul_le_mul (le_abs_self D) (add_le_add_right (h1 k hx) 1) (by positivity)
        (abs_nonneg D)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg D)
    have h4 : B * (S * ‖x‖) ≤ B * S :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hS0 hx) hB
    have h5 : L ≤ |L| * S := (le_abs_self L).trans (le_mul_of_one_le_right (abs_nonneg L) hS)
    have h6 := mul_le_mul_of_nonneg_right hC hS0
    linarith [(abs_le.1 hF).1, hqL x hx]

/-- **The size of the disorder controls the energy.** There is a random variable `S ≥ 1` with finite
moments, such that every energy with nonpositive potentials `W k y ≥ -D (1 + |y|)`, coefficients
bounded by `B` and confinement `q x ≥ κ ‖x‖²` is at most `C S ‖x‖ - κ ‖x‖²`, and at least `-C S` on
the unit ball. The constant `C` is explicit. -/
theorem exists_constraint_energy_bounds (K ι E : Type*) [Fintype K] [Fintype ι]
    [NormedAddCommGroup E] :
    ∃ S : (K → ι → ℝ) × (K → ℝ) × (ι → ℝ) → ℝ, (∀ ω, 1 ≤ S ω) ∧
      (∀ n : ℕ, Integrable (fun ω => S ω ^ n) constraintLaw[K, ι]) ∧
      ∀ {κ D L B C : ℝ} {X : ι → E → ℝ} {q : E → ℝ} {W : K → ℝ → ℝ} {p β γ : ℝ},
        (∀ i x, |X i x| ≤ ‖x‖) → (∀ x, κ * ‖x‖ ^ 2 ≤ q x) →
        (∀ x, ‖x‖ ≤ 1 → q x ≤ L) → (∀ k y, W k y ≤ 0) → (∀ k y, -D * (1 + |y|) ≤ W k y) →
        |p| ≤ B → |β| ≤ B → |γ| ≤ B → C = Fintype.card K * (|D| * (1 + B)) + B + |L| →
        ∀ ω x, (∑ k, W k (p * ∑ i, ω.1 k i * X i x + β * ω.2.1 k)) +
            γ * ∑ i, ω.2.2 i * X i x - q x ≤ C * S ω * ‖x‖ - κ * ‖x‖ ^ 2 ∧
          (‖x‖ ≤ 1 → -(C * S ω) ≤ (∑ k, W k (p * ∑ i, ω.1 k i * X i x + β * ω.2.1 k)) +
            γ * ∑ i, ω.2.2 i * X i x - q x) :=
  ⟨fun ω => 1 + ∑ j, |constraintCoord j ω|, fun _ => le_add_of_nonneg_right (by positivity),
    integrable_one_add_sum_abs_constraintCoord_pow, fun hX hqκ hqL hW0 hWD hp hβ hγ hC =>
      constraint_energy_bounds hX hqκ hqL hW0 hWD hp hβ hγ hC.ge⟩

private theorem measurable_constraintDeriv [Fintype ι] {E : Type*} [MeasurableSpace E]
    {X : ι → E → ℝ} (hX : ∀ i, Measurable (X i)) {A : K → ℝ → ℝ} (hA : ∀ k, Measurable (A k))
    (p β : ℝ) (j : (K × ι) ⊕ (K ⊕ ι)) :
    Measurable (fun z : ((K → ι → ℝ) × (K → ℝ) × (ι → ℝ)) × E => constraintDeriv
      (fun k => A k (p * ∑ i, z.1.1 k i * X i z.2 + β * z.1.2.1 k)) (fun i => X i z.2) j) ∧
    Measurable (fun z : ((K → ι → ℝ) × (K → ℝ) × (ι → ℝ)) × E => constraintDeriv₂
      (fun k => A k (p * ∑ i, z.1.1 k i * X i z.2 + β * z.1.2.1 k)) (fun i => X i z.2) j) := by
  rcases j with ⟨k, i⟩ | k | i <;>
    simp only [constraintDeriv, constraintDeriv₂, Sum.elim_inl, Sum.elim_inr] <;>
    constructor <;> fun_prop

/-- The partial derivatives of a potential with two arguments, and their measurability. -/
private theorem hasDerivAt_and_measurable_of_hasFDerivAt {W : ℝ → ℝ → ℝ} {V A : ℝ → ℝ} {r : ℝ}
    (hW : ∀ y, HasFDerivAt (fun z : ℝ × ℝ => W z.1 z.2)
      (V y • .fst ℝ ℝ ℝ + A y • .snd ℝ ℝ ℝ) (r, y)) :
    (∀ y, HasDerivAt (W r) (A y) y) ∧ Measurable (W r) ∧ Measurable V ∧ Measurable A := by
  have h (y) : HasDerivAt (W r) (A y) y :=
    ((hW y).comp_hasDerivAt y ((hasDerivAt_const y r).prodMk (hasDerivAt_id y))).congr_deriv
      (by simp)
  have hV : V = fun y => fderiv ℝ (fun z : ℝ × ℝ => W z.1 z.2) (r, y) (1, 0) :=
    funext fun y => by simp [(hW y).fderiv]
  refine ⟨h, (continuous_iff_continuousAt.2 fun y => (h y).continuousAt).measurable, ?_, ?_⟩
  · rw [hV]
    exact (measurable_fderiv_apply_const ℝ (fun z : ℝ × ℝ => W z.1 z.2) (1, 0)).comp
      measurable_prodMk_left
  · exact (stronglyMeasurable_of_forall_hasDerivAt h).measurable

private theorem abs_sum_le_mul_sq [Fintype K] {V : K → ℝ} {D C R : ℝ} (hR : 0 ≤ R)
    (hV : ∀ k, |V k| ≤ D) (hC : Fintype.card K * |D| ≤ C) : |∑ k, V k| ≤ C * (1 + R) ^ 2 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ |D| fun k _ =>
    (hV k).trans (le_abs_self D)).trans ?_)
  rw [Finset.card_univ, nsmul_eq_mul]
  exact hC.trans (le_mul_of_one_le_right (le_trans (by positivity) hC)
    (one_le_pow₀ (by linarith)))

/-- **The derivative of the free energy with random constraints.** Consider the energy
`∑ k, W r k (Y r ω x k) + γ r * ∑ i, g₀ i * X i x - q x` with the constraints
`Y r ω x k = p r * ∑ i, g k i * X i x + β r * v k` and a standard Gaussian disorder
`ω = (g, v, g₀)`. The state space is finite-dimensional, `|X i x| ≤ ‖x‖`, and `q x ≥ κ ‖x‖²` with
`κ > 0`. The potentials are nonpositive and at least `-D (1 + |y|)`. They have the derivative
`V r k` in the parameter and `A r k` in the argument, `A t k` has the derivative `A' k`, and all
these are at most `D`. Let `⟨·⟩` be the Gibbs average at `t`. Then the derivative of the mean
log-partition function is the mean of
`⟨∑ k, V k⟩ + p' p ∑ k, ∑ i, (⟨(A' k + A k ^ 2) X i ^ 2⟩ - ⟨A k X i⟩ ^ 2)
+ β' β ∑ k, (⟨A' k + A k ^ 2⟩ - ⟨A k⟩ ^ 2) + γ' γ ∑ i, (⟨X i ^ 2⟩ - ⟨X i⟩ ^ 2)`. -/
theorem hasDerivAt_integral_log_integral_exp_random_constraints [Fintype K] [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {κ D L B t : ℝ}
    (hκ : 0 < κ) {s : Set ℝ} (hs : s ∈ 𝓝 t) {X : ι → E → ℝ}
    (hXm : ∀ i, Measurable (X i)) (hX : ∀ i x, |X i x| ≤ ‖x‖) {q : E → ℝ} (hqm : Measurable q)
    (hqκ : ∀ x, κ * ‖x‖ ^ 2 ≤ q x) (hqL : ∀ x, ‖x‖ ≤ 1 → q x ≤ L) {W V A : ℝ → K → ℝ → ℝ}
    {A' : K → ℝ → ℝ}
    (hW : ∀ r ∈ s, ∀ k y, HasFDerivAt (fun z : ℝ × ℝ => W z.1 k z.2)
      (V r k y • .fst ℝ ℝ ℝ + A r k y • .snd ℝ ℝ ℝ) (r, y))
    (hA : ∀ k y, HasDerivAt (A t k) (A' k y) y) (hW0 : ∀ r ∈ s, ∀ k y, W r k y ≤ 0)
    (hWD : ∀ r ∈ s, ∀ k y, -D * (1 + |y|) ≤ W r k y) (hVD : ∀ r ∈ s, ∀ k y, |V r k y| ≤ D)
    (hAD : ∀ r ∈ s, ∀ k y, |A r k y| ≤ D) (hA'D : ∀ k y, |A' k y| ≤ D) {p p' β β' γ γ' : ℝ → ℝ}
    (hp : ∀ r ∈ s, HasDerivAt p (p' r) r ∧ |p r| ≤ B ∧ |p' r| ≤ B)
    (hβ : ∀ r ∈ s, HasDerivAt β (β' r) r ∧ |β r| ≤ B ∧ |β' r| ≤ B)
    (hγ : ∀ r ∈ s, HasDerivAt γ (γ' r) r ∧ |γ r| ≤ B ∧ |γ' r| ≤ B)
    {Y : ℝ → (K → ι → ℝ) × (K → ℝ) × (ι → ℝ) → E → K → ℝ}
    (hY : ∀ r ω x k, Y r ω x k = p r * ∑ i, ω.1 k i * X i x + β r * ω.2.1 k)
    {e : ℝ → (K → ι → ℝ) × (K → ℝ) × (ι → ℝ) → E → ℝ}
    (he : ∀ r ω x, e r ω x = (∑ k, W r k (Y r ω x k)) + γ r * ∑ i, ω.2.2 i * X i x - q x) :
    HasDerivAt (fun r => ∫ ω, Real.log (∫ x, Real.exp (e r ω x) ∂μ) ∂constraintLaw[K, ι])
      (∫ ω, ((∫ x, ∑ k, V t k (Y t ω x k) ∂μ.tilted (e t ω)) +
        (p' t * p t * ∑ k, ∑ i, ((∫ x, (A' k (Y t ω x k) + A t k (Y t ω x k) ^ 2) * X i x ^ 2
            ∂μ.tilted (e t ω)) - (∫ x, A t k (Y t ω x k) * X i x ∂μ.tilted (e t ω)) ^ 2) +
          (β' t * β t * ∑ k, ((∫ x, (A' k (Y t ω x k) + A t k (Y t ω x k) ^ 2)
            ∂μ.tilted (e t ω)) - (∫ x, A t k (Y t ω x k) ∂μ.tilted (e t ω)) ^ 2) +
          γ' t * γ t * ∑ i, ((∫ x, X i x ^ 2 ∂μ.tilted (e t ω)) -
            (∫ x, X i x ∂μ.tilted (e t ω)) ^ 2)))) ∂constraintLaw[K, ι]) t := by
  classical
  have ht := mem_of_mem_nhds hs
  have hB : 0 ≤ B := (abs_nonneg _).trans (hp t ht).2.1
  obtain rfl : Y = fun r ω x k => _ :=
    funext fun r => funext fun ω => funext fun x => funext fun k => hY r ω x k
  obtain rfl : e = fun r ω x => _ := funext fun r => funext fun ω => funext fun x => he r ω x
  have hWy (r) (hr : r ∈ s) (k) := hasDerivAt_and_measurable_of_hasFDerivAt
    (W := fun r => W r k) (hW r hr k)
  set C := Fintype.card K * (|D| * (1 + B)) + B + |L| + Fintype.card K * |D| + |D| + 1 with hC
  obtain ⟨hc1, hc2, hc3, hc4⟩ : 0 ≤ Fintype.card K * (|D| * (1 + B)) ∧ 0 ≤ Fintype.card K * |D| ∧
    0 ≤ |D| ∧ 0 ≤ |L| := ⟨by positivity, by positivity, by positivity, by positivity⟩
  have hbd (r) (hr : r ∈ s) := constraint_energy_bounds (C := C) hX hqκ hqL (hW0 r hr) (hWD r hr)
    (hp r hr).2.1 (hβ r hr).2.1 (hγ r hr).2.1 (by linarith)
  have hda (r) (hr : r ∈ s) (ω : (K → ι → ℝ) × (K → ℝ) × (ι → ℝ)) (x : E) :=
    abs_constraintDeriv_le (C := C) (fun k => hAD r hr k (p r * ∑ i, ω.1 k i * X i x +
      β r * ω.2.1 k)) (fun k => hA'D k (p r * ∑ i, ω.1 k i * X i x + β r * ω.2.1 k)) (norm_nonneg x)
      (fun i => hX i x) (by linarith) (by linarith)
  have key := hasDerivAt_integral_log_integral_exp_of_gaussianCoord_of_confining μ hκ
    (P := constraintLaw[K, ι]) isStdGaussianCoord_constraintCoord measurable_constraintCoord
    constraintLine_self abs_constraintCoord_line_le
    (integrable_one_add_sum_abs_constraintCoord_pow 3) hs
    (e := fun r ω x => (∑ k, W r k (p r * ∑ i, ω.1 k i * X i x + β r * ω.2.1 k)) +
      γ r * ∑ i, ω.2.2 i * X i x - q x)
    (v := fun r ω x => ∑ k, V r k (p r * ∑ i, ω.1 k i * X i x + β r * ω.2.1 k))
    (a := fun r j ω x => constraintDeriv (fun k => A r k (p r * ∑ i, ω.1 k i * X i x +
      β r * ω.2.1 k)) (fun i => X i x) j)
    (a' := fun j ω x => constraintDeriv₂ (fun k => A' k (p t * ∑ i, ω.1 k i * X i x +
      β t * ω.2.1 k)) (fun i => X i x) j)
    (b := constraintCoeff (p t) (β t) (γ t)) (b' := fun r => constraintCoeff (p' r) (β' r) (γ' r))
    (B := B) (C := C) ?_ ?_ ?_ ?_
    (fun ω x r hr => hasDerivAt_constraint_energy_param (hW r hr) (hp r hr).1 (hβ r hr).1
      (hγ r hr).1 _ _ ω)
    (fun j ω x τ => hasDerivAt_constraint_energy_line (fun k => (hWy t ht k).1) _ _ _ _ _ ω j τ)
    (fun j ω x τ => hasDerivAt_constraintDeriv_line hA _ _ _ _ ω j τ) ?_ (by positivity) ?_
    (fun r hr j ω x => (hda r hr ω x j).1) (fun j ω x => (hda t ht ω x j).2)
    (fun r hr ω x => (hbd r hr ω x).1) fun r hr ω x => (hbd r hr ω x).2
  · refine key.congr_deriv ?_
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, constraintCoeff, constraintDeriv,
      constraintDeriv₂, Sum.elim_inl, Sum.elim_inr, zero_add, Finset.mul_sum, mul_pow, add_mul]
  · exact fun r hr => have hm := fun k => (hWy r hr k).2.1; by fun_prop
  · exact fun r hr => have hm := fun k => (hWy r hr k).2.2.1; by fun_prop
  · exact fun r hr j => (measurable_constraintDeriv hXm (fun k => (hWy r hr k).2.2.2) _ _ j).1
  · exact fun j => (measurable_constraintDeriv hXm
      (fun k => (stronglyMeasurable_of_forall_hasDerivAt (hA k)).measurable) _ _ j).2
  · rintro r hr (j | k | i)
    exacts [(hp r hr).2.2, (hβ r hr).2.2, (hγ r hr).2.2]
  · exact fun r hr ω x => abs_sum_le_mul_sq (norm_nonneg x) (fun k => hVD r hr k _) (by linarith)

end Derivative

end ProbabilityTheory

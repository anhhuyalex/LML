/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Semigroups.BakryEmery
public import TauCeti.Probability.MarkovChain.HeatSemigroup
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The Bakry–Émery criterion for finite Markov chains

Let `P` be the transition matrix of a Markov kernel `κ` on a finite set, and let
`H t = exp (t (P - 1))` be its continuous-time semigroup. If the generator `L = P - 1` satisfies the
Bakry–Émery criterion `ρ Γ ≤ Γ₂` with `ρ > 0`, and `H t f` converges to the mean of `f` under a
probability `π`, then `Var_π f ≤ ρ⁻¹ ∫ Γ(f, f) dπ`. The chain need not be reversible.

## Main results

* `ProbabilityTheory.Kernel.exp_smul_toLin'_apply`: `H t f` as the exponential of an operator.
* `ProbabilityTheory.Kernel.tfae_bakryEmery_heatSemigroup`: the criterion, the gradient bound and
  the local Poincaré inequality are equivalent.
* `ProbabilityTheory.Kernel.variance_le_of_bakryEmery`: the Poincaré inequality.

## References

* R. van Handel, *Probability in High Dimension*, Theorem 2.35.
-/

open Filter Matrix MeasureTheory
open scoped Topology

public section

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] (κ : Kernel S S)

/-- The semigroup of a finite chain is the exponential of the operator `f ↦ P f - f`. -/
theorem exp_smul_toLin'_apply (t : ℝ) (f : S → ℝ) :
    NormedSpace.exp (t • (toLin' (κ.transitionMatrix - 1)).toContinuousLinearMap) f =
      κ.heatSemigroup t *ᵥ f := by
  set L : (S → ℝ) →L[ℝ] S → ℝ := (toLin' (κ.transitionMatrix - 1)).toContinuousLinearMap with hL
  have hLf (g : S → ℝ) : L g = κ.transitionMatrix *ᵥ g - g := by simp [hL]
  have h (s : ℝ) := (κ.hasDerivAt_heatSemigroup_mulVec f s).exp_sub_smul_apply L t
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (h s).differentiableAt)
    (fun s ↦ (h s).deriv.trans (by rw [hLf, sub_self, _root_.map_zero])) 0 t
  simpa using hconst

private theorem exp_smul_toLin'_nonneg {t : ℝ} (ht : 0 ≤ t) (f : S → ℝ) (hf : 0 ≤ f) :
    0 ≤ NormedSpace.exp (t • (toLin' (κ.transitionMatrix - 1)).toContinuousLinearMap) f := by
  rw [exp_smul_toLin'_apply]
  exact fun x ↦ Finset.sum_nonneg fun y _ ↦
    mul_nonneg (κ.heatSemigroup_apply_nonneg ht x y) (hf y)

/-- **The Bakry–Émery criterion for a finite chain** (van Handel, Theorem 2.35), with
`L f = P f - f` and the semigroup `H t = exp (t (P - 1))`. -/
theorem tfae_bakryEmery_heatSemigroup (ρ : ℝ) :
    letI L : (S → ℝ) → S → ℝ := fun f ↦ (κ.transitionMatrix - 1) *ᵥ f
    List.TFAE [
      ∀ f, ρ • carreDuChamp L f f ≤ iteratedCarreDuChamp L f f,
      ∀ f, ∀ t : ℝ, 0 ≤ t → carreDuChamp L (κ.heatSemigroup t *ᵥ f) (κ.heatSemigroup t *ᵥ f) ≤
        Real.exp (-(2 * ρ * t)) • κ.heatSemigroup t *ᵥ carreDuChamp L f f,
      ∀ f, ∀ t : ℝ, 0 ≤ t → κ.heatSemigroup t *ᵥ (f * f) -
          (κ.heatSemigroup t *ᵥ f) * (κ.heatSemigroup t *ᵥ f) ≤
        (2 * ∫ s in 0..t, Real.exp (-(2 * ρ * s))) •
          κ.heatSemigroup t *ᵥ carreDuChamp L f f] := by
  have h := tfae_bakryEmery (fun t ht ↦ exp_smul_toLin'_nonneg κ ht) ρ
  simp only [exp_smul_toLin'_apply] at h
  exact h

/-- **The Bakry–Émery criterion implies a Poincaré inequality for a finite chain**: if `ρ Γ ≤ Γ₂`,
`ρ > 0`, and `H t f` converges to the mean of `f` under `π`, then
`Var_π f ≤ ρ⁻¹ ∫ Γ(f, f) dπ`. -/
theorem variance_le_of_bakryEmery [MeasurableSingletonClass S] {π : Measure S}
    [IsProbabilityMeasure π] {ρ : ℝ} (hρ : 0 < ρ)
    (h : letI L : (S → ℝ) → S → ℝ := fun f ↦ (κ.transitionMatrix - 1) *ᵥ f
      ∀ f, ρ • carreDuChamp L f f ≤ iteratedCarreDuChamp L f f)
    (hπ : ∀ f : S → ℝ, Tendsto (fun t ↦ κ.heatSemigroup t *ᵥ f) atTop (𝓝 fun _ ↦ ∫ x, f x ∂π))
    (f : S → ℝ) :
    Var[f; π] ≤ ρ⁻¹ * ∫ x, carreDuChamp (fun f ↦ (κ.transitionMatrix - 1) *ᵥ f) f f x ∂π := by
  have hm := mul_self_sub_le_of_bakryEmery (fun t ht ↦ exp_smul_toLin'_nonneg κ ht) hρ h
    (m := fun f _ ↦ ∫ x, f x ∂π) (fun f ↦ by simpa only [exp_smul_toLin'_apply] using hπ f) f
  obtain ⟨x⟩ := π.nonempty_of_neZero
  rw [variance_eq_sub .of_discrete]
  have hx := hm x
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, ← pow_two] at hx
  exact hx

end ProbabilityTheory.Kernel

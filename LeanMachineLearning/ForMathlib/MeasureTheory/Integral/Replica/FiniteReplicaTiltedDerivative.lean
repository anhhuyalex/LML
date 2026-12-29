/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Derivative of a replica average along a path of energies

Let `f s : α → ℝ` be a family of energies on a finite type and `⟨·⟩_s` the average over independent
samples `σ r`, `r : R`, of the Gibbs measure with density proportional to `exp (f s)`. If
`f s a` has derivative `f' a` at `t`, then, with `n = |R|`,

`d/ds ⟨Ψ⟩_s = ⟨(∑ᵣ f' (σ r) - n ⟨f'⟩_t) Ψ⟩_t` at `s = t`.

The observable `Ψ` takes values in a Banach space and may depend on `s`; then `⟨Ψ'⟩_t` is added.
The computation is made for each Gibbs weight `∏ᵣ exp (f s (σ r)) / ∑ b, exp (f s b)`.

## Main statements

* `MeasureTheory.hasDerivAt_prod_exp_div_sum_exp`: the derivative of one product of Gibbs weights.
* `MeasureTheory.hasDerivAt_integral_pi_count_tilted_smul`: the derivative of the replica average.
-/

@[expose] public section

open Finset

namespace MeasureTheory

variable {α R V : Type*}

/-- **Derivative of a product of Gibbs weights along a path of energies.** -/
theorem hasDerivAt_prod_exp_div_sum_exp [Fintype α] [Nonempty α] [Fintype R]
    {f : ℝ → α → ℝ} {f' : α → ℝ} {t : ℝ} (hf : ∀ a, HasDerivAt (fun s => f s a) (f' a) t)
    (σ : R → α) :
    HasDerivAt (fun s => ∏ r, Real.exp (f s (σ r)) / ∑ b, Real.exp (f s b))
      ((∏ r, Real.exp (f t (σ r)) / ∑ b, Real.exp (f t b)) *
        (∑ r, f' (σ r) -
          Fintype.card R * ∑ a, Real.exp (f t a) / (∑ b, Real.exp (f t b)) * f' a)) t := by
  have hZ : 0 < ∑ b, Real.exp (f t b) := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have hZ' : HasDerivAt (fun s => ∑ b, Real.exp (f s b)) (∑ b, Real.exp (f t b) * f' b) t :=
    HasDerivAt.fun_sum fun b _ => (hf b).exp
  simp only [prod_div_distrib, prod_const, card_univ, ← Real.exp_sum]
  have hN := (HasDerivAt.fun_sum (u := univ) fun r _ => hf (σ r)).exp
  convert hN.div (hZ'.fun_pow (Fintype.card R)) (pow_ne_zero _ hZ.ne') using 1
  simp only [div_mul_eq_mul_div, ← sum_div]
  generalize Fintype.card R = n
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp

/-- **Derivative of a replica average along a path of energies.** The observable takes values in a
Banach space and may move with the parameter. -/
theorem hasDerivAt_integral_pi_count_tilted_smul [MeasurableSpace α] [MeasurableSingletonClass α]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [Finite α] [Nonempty α] [Fintype R]
    {Ψ : ℝ → (R → α) → V} {Ψ' : (R → α) → V} {f : ℝ → α → ℝ} {f' : α → ℝ} {t : ℝ}
    (hΨ : ∀ σ, HasDerivAt (fun s => Ψ s σ) (Ψ' σ) t)
    (hf : ∀ a, HasDerivAt (fun s => f s a) (f' a) t) :
    HasDerivAt (fun s => ∫ σ, Ψ s σ ∂(Measure.pi fun _ : R => Measure.count.tilted (f s)))
      (∫ σ, (∑ r, f' (σ r) - Fintype.card R * ∫ τ, f' τ ∂(Measure.count.tilted (f t))) • Ψ t σ
        ∂(Measure.pi fun _ : R => Measure.count.tilted (f t)) +
        ∫ σ, Ψ' σ ∂(Measure.pi fun _ : R => Measure.count.tilted (f t))) t := by
  have := Fintype.ofFinite α
  classical
  simp only [integral_pi_count_tilted_smul, integral_count_tilted_smul, smul_eq_mul,
    ← sum_add_distrib]
  refine HasDerivAt.fun_sum fun σ _ => ?_
  convert (hasDerivAt_prod_exp_div_sum_exp hf σ).smul (hΨ σ) using 1
  rw [smul_smul, add_comm]

end MeasureTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Embedding
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteHyperbolic
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Adding one Ising spin: the finite cavity identities

An energy on `α × ℤˣ` of the form `A a + ε * L a` describes a system `α` with one more Ising spin
`ε` in the field `L`. Summing out `ε` gives exact identities for every finite base space `α`, every
base energy `A` and every field `L`. No model is involved: no cavity-system structure and no custom
Gibbs measure are introduced, the Gibbs law being `Measure.count.tilted`. The
Sherrington–Kirkpatrick model (Talagrand, Section 1.6), the Hopfield model and the Curie–Weiss
model (Krzakala–Zdeborová, Section 1.4) specialize these statements.

## Main results

* `MeasureTheory.integral_count_tilted_cavity_units`: the Gibbs average in the enlarged system;
* `MeasureTheory.integral_count_tilted_prod_units`: the case without a field on the new spin;
* `MeasureTheory.integral_exp_mul_count_tilted_prod_units`: summing out a new spin in a field;
* `MeasureTheory.integral_last_spin_count_tilted_snoc`: the mean of the new spin is
  `⟨sinh L⟩ / ⟨cosh L⟩`;
* `MeasureTheory.sum_exp_fin_snoc_cavity`, `MeasureTheory.log_sum_exp_fin_snoc_cavity`: the
  partition function of the enlarged system.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace MeasureTheory

variable {α : Type*} [Finite α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

/-- **Finite Gibbs cavity identity.**  For any finite base configuration space `α`, an Ising
last-spin energy `ε ↦ ε L(a)` can be summed out exactly.  The numerator is the cavity average of
the observable weighted by the two possible last spins, and the denominator is the cavity average
of `cosh L`.  This is Proposition 1.6.1 before specializing `α` to the first `N` SK spins. -/
theorem integral_count_tilted_cavity_units (A L : α → ℝ) (f : α → ℤˣ → ℝ) :
    ∫ x : α × ℤˣ, f x.1 x.2
      ∂(Measure.count.tilted fun x => A x.1 + (x.2 : ℝ) * L x.1) =
      (∫ a, (f a 1 * Real.exp (L a) + f a (-1) * Real.exp (-L a)) / 2
        ∂(Measure.count.tilted A)) /
      (∫ a, Real.cosh (L a) ∂(Measure.count.tilted A)) := by
  let _ := Fintype.ofFinite α
  rw [integral_count_tilted_fiber A (fun a (ε : ℤˣ) => (ε : ℝ) * L a) f]
  simp_rw [sum_units_int]
  norm_num
  simp only [integral_count_tilted_smul, smul_eq_mul]
  simp_rw [Real.cosh_eq]
  let Z : ℝ := ∑ a, Real.exp (A a)
  let P : ℝ := ∑ a, Real.exp (A a) *
    (Real.exp (L a) * f a 1 + Real.exp (-L a) * f a (-1))
  let Q : ℝ := ∑ a, Real.exp (A a) * (Real.exp (L a) + Real.exp (-L a))
  have hnum :
      (∑ a, Real.exp (A a) / Z *
        ((f a 1 * Real.exp (L a) + f a (-1) * Real.exp (-L a)) / 2)) =
        P / (Z * 2) := by
    calc
      _ = ∑ a, (Real.exp (A a) *
          (Real.exp (L a) * f a 1 + Real.exp (-L a) * f a (-1))) / (Z * 2) := by
        apply Finset.sum_congr rfl
        intro a ha
        ring
      _ = _ := by rw [← Finset.sum_div]
  have hden :
      (∑ a, Real.exp (A a) / Z * ((Real.exp (L a) + Real.exp (-L a)) / 2)) =
        Q / (Z * 2) := by
    calc
      _ = ∑ a, (Real.exp (A a) * (Real.exp (L a) + Real.exp (-L a))) / (Z * 2) := by
        apply Finset.sum_congr rfl
        intro a ha
        ring
      _ = _ := by rw [← Finset.sum_div]
  rw [show (∑ b, Real.exp (A b)) = Z by rfl, hnum, hden]
  have hZ : Z ≠ 0 := by
    dsimp [Z]
    positivity
  exact (div_div_div_cancel_right₀ (mul_ne_zero hZ two_ne_zero) P Q).symm

/-- **Averages over a state and an independent uniform Ising spin**: the case without a field on the
new spin. -/
theorem integral_count_tilted_prod_units (A : α → ℝ) (f : α × ℤˣ → ℝ) :
    ∫ x, f x ∂(Measure.count.tilted fun x : α × ℤˣ => A x.1) =
      ∫ a, (f (a, 1) + f (a, -1)) / 2 ∂Measure.count.tilted A := by
  have := isProbabilityMeasure_tilted (μ := (Measure.count : Measure α)) (f := A) .of_finite
  simpa using integral_count_tilted_cavity_units A 0 fun a ε => f (a, ε)

/-- The average of `exp (ε L)` over a state and an independent uniform Ising spin `ε` is the average
of `cosh L`. -/
theorem integral_exp_mul_count_tilted_prod_units (A L : α → ℝ) :
    ∫ x, Real.exp ((x.2 : ℝ) * L x.1) ∂(Measure.count.tilted fun x : α × ℤˣ => A x.1) =
      ∫ a, Real.cosh (L a) ∂Measure.count.tilted A := by
  rw [integral_count_tilted_prod_units]
  simp [Real.cosh_eq]

/-- **Last-coordinate form of the finite Gibbs cavity identity.**  This is
`integral_count_tilted_cavity_units` after the canonical `Fin.snoc` coordinate split.  It states
Proposition 1.6.1 on the actual SK configuration type, while retaining arbitrary base energy and
field.  The change of variables itself is the generic
`integral_count_tilted_equiv`, so other finite-spin models can use their own equivalence. -/
theorem integral_count_tilted_fin_snoc_cavity_units (N : ℕ)
    (A L : (Fin N → ℤˣ) → ℝ) (f : (Fin (N + 1) → ℤˣ) → ℝ) :
    ∫ σ, f σ ∂(Measure.count.tilted fun σ =>
      A (fun i => σ i.castSucc) + (σ (Fin.last N) : ℝ) * L (fun i => σ i.castSucc)) =
      (∫ ρ, (f (Fin.snoc ρ 1) * Real.exp (L ρ) +
          f (Fin.snoc ρ (-1)) * Real.exp (-L ρ)) / 2 ∂(Measure.count.tilted A)) /
        (∫ ρ, Real.cosh (L ρ) ∂(Measure.count.tilted A)) := by
  let e : ((Fin N → ℤˣ) × ℤˣ) ≃ (Fin (N + 1) → ℤˣ) :=
    (MeasurableEquiv.finSuccProd ℤˣ N).symm.toEquiv
  rw [integral_count_tilted_equiv e _ f]
  simp only [e, MeasurableEquiv.coe_toEquiv, MeasurableEquiv.finSuccProd_symm_apply,
    Fin.snoc_castSucc, Fin.snoc_last]
  exact integral_count_tilted_cavity_units A L fun ρ ε => f (Fin.snoc ρ ε)

/-- **Distinguished-site form of the finite Gibbs cavity identity.** The same identity as
`integral_count_tilted_fin_snoc_cavity_units` for configurations on `Option ι`, the extra site being
`none`; `fun o => o.elim ε ρ` is the configuration equal to `ρ` on the old sites and to `ε` at the
new one. -/
theorem integral_count_tilted_option_cavity_units {ι : Type*} [Finite ι]
    (A L : (ι → ℤˣ) → ℝ) (f : (Option ι → ℤˣ) → ℝ) :
    ∫ σ, f σ ∂(Measure.count.tilted fun σ : Option ι → ℤˣ =>
      A (fun i => σ (some i)) + (σ none : ℝ) * L (fun i => σ (some i))) =
      (∫ ρ, (f (fun o => o.elim 1 ρ) * Real.exp (L ρ) +
          f (fun o => o.elim (-1) ρ) * Real.exp (-L ρ)) / 2 ∂(Measure.count.tilted A)) /
        (∫ ρ, Real.cosh (L ρ) ∂(Measure.count.tilted A)) := by
  let e : ((ι → ℤˣ) × ℤˣ) ≃ (Option ι → ℤˣ) :=
    (Equiv.prodComm _ _).trans (Equiv.piOptionEquivProd (β := fun _ => ℤˣ)).symm
  have he : ∀ x, e x = fun o => o.elim x.2 x.1 := fun x => funext fun o => by cases o <;> rfl
  rw [integral_count_tilted_equiv e _ f]
  simp only [he, Option.elim_none, Option.elim_some]
  exact integral_count_tilted_cavity_units A L fun ρ ε => f fun o => o.elim ε ρ

/-- **Cavity formula for an observable of the old spins.**  The Gibbs average of a function of the
first `N` spins in the `(N+1)`-spin system with last-spin field `L` is the `cosh L`-weighted average
over the old Gibbs measure, divided by `⟨cosh L⟩`.  For `φ = 1` it is trivial, for
`φ ρ = ρ_i` it is the cavity formula for an old magnetization. -/
theorem integral_comp_castSucc_count_tilted_snoc (N : ℕ) (A L : (Fin N → ℤˣ) → ℝ)
    (φ : (Fin N → ℤˣ) → ℝ) :
    ∫ σ : Fin (N + 1) → ℤˣ, φ (fun i => σ i.castSucc) ∂(Measure.count.tilted fun σ =>
      A (fun i => σ i.castSucc) + (σ (Fin.last N) : ℝ) * L (fun i => σ i.castSucc)) =
      (∫ ρ, φ ρ * Real.cosh (L ρ) ∂(Measure.count.tilted A)) /
        ∫ ρ, Real.cosh (L ρ) ∂(Measure.count.tilted A) := by
  rw [integral_count_tilted_fin_snoc_cavity_units N A L (fun σ => φ (fun i => σ i.castSucc))]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ρ => ?_)
  simp only [Fin.snoc_castSucc, Real.cosh_eq]
  ring

/-- **The change of an old magnetization when a spin is added.**  In the `(N+1)`-spin system the
Gibbs mean of an observable `φ` of the first `N` spins differs from its mean in the `N`-spin system
by `⟨(φ - ⟨φ⟩) cosh L⟩ / ⟨cosh L⟩`, all averages being over the old Gibbs measure. -/
theorem integral_comp_castSucc_sub_integral (N : ℕ) (A L : (Fin N → ℤˣ) → ℝ)
    (φ : (Fin N → ℤˣ) → ℝ) :
    (∫ σ : Fin (N + 1) → ℤˣ, φ (fun i => σ i.castSucc) ∂(Measure.count.tilted fun σ =>
      A (fun i => σ i.castSucc) + (σ (Fin.last N) : ℝ) * L (fun i => σ i.castSucc))) -
        ∫ ρ, φ ρ ∂(Measure.count.tilted A) =
      (∫ ρ, (φ ρ - ∫ ρ', φ ρ' ∂(Measure.count.tilted A)) * Real.cosh (L ρ)
        ∂(Measure.count.tilted A)) / ∫ ρ, Real.cosh (L ρ) ∂(Measure.count.tilted A) := by
  rw [integral_comp_castSucc_count_tilted_snoc]
  have hd : 0 < ∫ ρ, Real.cosh (L ρ) ∂(Measure.count.tilted A) :=
    lt_of_lt_of_le one_pos (one_le_integral_cosh _ L)
  simp only [sub_mul]
  rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul]
  field_simp

/-- **The mean of the new spin.** In the `(N+1)`-spin system with last-spin field `L`, the Gibbs
mean of the last spin is `⟨sinh L⟩ / ⟨cosh L⟩`, both averages over the old Gibbs measure. -/
theorem integral_last_spin_count_tilted_snoc (N : ℕ) (A L : (Fin N → ℤˣ) → ℝ) :
    ∫ σ : Fin (N + 1) → ℤˣ, ((σ (Fin.last N) : ℤ) : ℝ) ∂(Measure.count.tilted fun σ =>
      A (fun i => σ i.castSucc) + (σ (Fin.last N) : ℝ) * L (fun i => σ i.castSucc)) =
      (∫ ρ, Real.sinh (L ρ) ∂(Measure.count.tilted A)) /
        ∫ ρ, Real.cosh (L ρ) ∂(Measure.count.tilted A) := by
  rw [integral_count_tilted_fin_snoc_cavity_units N A L
    (fun σ => ((σ (Fin.last N) : ℤ) : ℝ))]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ρ => ?_)
  simp only [Fin.snoc_last, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul,
    neg_one_mul, ← sub_eq_add_neg, Real.sinh_eq]

/-- **Unnormalised finite cavity identity.**  Summing the final Ising coordinate of
`exp (A ρ + ε L ρ)` gives `2 exp (A ρ) cosh (L ρ)`.  This is the partition-function
counterpart of `integral_count_tilted_fin_snoc_cavity_units`, and applies to any finite
base energy and cavity field. -/
theorem sum_exp_fin_snoc_cavity (N : ℕ)
    (A L : (Fin N → ℤˣ) → ℝ) :
    (∑ σ : Fin (N + 1) → ℤˣ,
      Real.exp (A (fun i => σ i.castSucc) + (σ (Fin.last N) : ℝ) *
        L (fun i => σ i.castSucc))) =
      2 * ∑ ρ : Fin N → ℤˣ, Real.exp (A ρ) * Real.cosh (L ρ) := by
  let e : ((Fin N → ℤˣ) × ℤˣ) ≃ (Fin (N + 1) → ℤˣ) :=
    (MeasurableEquiv.finSuccProd ℤˣ N).symm.toEquiv
  rw [← e.sum_comp]
  simp only [e, MeasurableEquiv.coe_toEquiv, MeasurableEquiv.finSuccProd_symm_apply,
    Fin.snoc_castSucc, Fin.snoc_last]
  exact sum_exp_prod_units A L

/-- **Logarithmic finite cavity identity.**  Taking the logarithm of the last-spin
partition-function factorization splits it into the old partition function and the logarithm
of the old Gibbs average of `cosh L`.  This is the general algebraic core of Talagrand's
Eq. (1.176), before any SK specialization or disorder expectation. -/
theorem log_sum_exp_fin_snoc_cavity (N : ℕ)
    (A L : (Fin N → ℤˣ) → ℝ) :
    Real.log (∑ σ : Fin (N + 1) → ℤˣ,
      Real.exp (A (fun i => σ i.castSucc) + (σ (Fin.last N) : ℝ) *
        L (fun i => σ i.castSucc))) =
      Real.log 2 + Real.log (∑ ρ : Fin N → ℤˣ, Real.exp (A ρ)) +
        Real.log (∫ ρ : Fin N → ℤˣ, Real.cosh (L ρ) ∂Measure.count.tilted A) := by
  let e : ((Fin N → ℤˣ) × ℤˣ) ≃ (Fin (N + 1) → ℤˣ) :=
    (MeasurableEquiv.finSuccProd ℤˣ N).symm.toEquiv
  rw [← e.sum_comp]
  simp only [e, MeasurableEquiv.coe_toEquiv, MeasurableEquiv.finSuccProd_symm_apply,
    Fin.snoc_castSucc, Fin.snoc_last]
  exact log_sum_exp_prod_units A L

end MeasureTheory

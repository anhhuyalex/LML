/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormSubLe
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AddConst
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# The log-partition function of a finite product

Let `H` be an energy on a finite set `S`, and let `Q` be an energy on `S × U` for a finite set `U`.
The logarithm of the partition function of `H + Q` on `S × U` is the sum of `log |U|`, of the
log-partition function of `H` on `S`, and of the logarithm of the Gibbs average of `exp Q`. In the
cavity method, `U` is the set of the values of a new spin. The set `U` is arbitrary here, and `Q`
may depend on both coordinates.

## Main results

* `MeasureTheory.log_sum_exp_prod_add`: the identity;
* `MeasureTheory.integrable_log_integral_exp_count_tilted_prod`: the last term is integrable for
  random energies;
* `MeasureTheory.integral_log_sum_exp_prod_add`: the identity for the means;
* `MeasureTheory.abs_integral_log_sum_exp_prod_add_sub_le`: the increment of the mean log-partition
  function if the energy `Q` is replaced by a simpler one.
-/

@[expose] public section

namespace MeasureTheory

variable {S U : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]

/-- **The log-partition function of a product** is `log |U|` plus the log-partition function of the
first factor plus the logarithm of a Gibbs average. -/
theorem log_sum_exp_prod_add (H : S → ℝ) (Q : S × U → ℝ) :
    Real.log (∑ a : S × U, Real.exp (H a.1 + Q a)) =
      Real.log (Fintype.card U) + Real.log (∑ σ, Real.exp (H σ)) +
        Real.log (∫ a, Real.exp (Q a) ∂Measure.count.tilted fun a : S × U => H a.1) := by
  rw [log_sum_exp_add_eq_log_sum_exp_add_log_integral_exp, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [Real.log_mul (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne']

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T] {P : Measure Ω} {γ : Measure T}
  [IsProbabilityMeasure P] [IsProbabilityMeasure γ] {H : Ω → S → ℝ} {Q : Ω × T → S × U → ℝ}

omit [Fintype S] [Fintype U] in
/-- The logarithm of the Gibbs average of `exp Q` is integrable if the energies `H` and `H + Q`
are. -/
theorem integrable_log_integral_exp_count_tilted_prod [Finite S] [Finite U]
    (hH : ∀ σ, Integrable (fun z => H z σ) P)
    (hQ : ∀ a, Integrable (fun p => H p.1 a.1 + Q p a) (P.prod γ)) :
    Integrable (fun p => Real.log (∫ a, Real.exp (Q p a)
      ∂Measure.count.tilted fun a : S × U => H p.1 a.1)) (P.prod γ) := by
  have := Fintype.ofFinite S
  have := Fintype.ofFinite U
  exact ((integrable_log_sum_exp hQ).sub (((integrable_const (Real.log (Fintype.card U))).add
    (integrable_log_sum_exp hH)).comp_fst γ)).congr
      (.of_forall fun p => sub_eq_of_eq_add' (log_sum_exp_prod_add (H p.1) (Q p)))

/-- **The mean log-partition function of a product.** The energy `H` depends on the disorder `z`,
and the energy `Q` also depends on an independent variable `t`. -/
theorem integral_log_sum_exp_prod_add (hH : ∀ σ, Integrable (fun z => H z σ) P)
    (hQ : ∀ a, Integrable (fun p => H p.1 a.1 + Q p a) (P.prod γ)) :
    ∫ z, ∫ t, Real.log (∑ a : S × U, Real.exp (H z a.1 + Q (z, t) a)) ∂γ ∂P =
      Real.log (Fintype.card U) + ∫ z, Real.log (∑ σ, Real.exp (H z σ)) ∂P +
        ∫ z, ∫ t, Real.log (∫ a, Real.exp (Q (z, t) a)
          ∂Measure.count.tilted fun a : S × U => H z a.1) ∂γ ∂P := by
  have h := (integrable_const (μ := P) (Real.log (Fintype.card U))).add (integrable_log_sum_exp hH)
  simp only [log_sum_exp_prod_add]
  refine (integral_integral_add (h.comp_fst γ)
    (integrable_log_integral_exp_count_tilted_prod hH hQ)).trans ?_
  simp only [integral_const, probReal_univ, one_smul]
  rw [integral_add' (integrable_const _) (integrable_log_sum_exp hH), integral_const,
    probReal_univ, one_smul]

/-- **The increment of the mean free energy, up to an error in the energy of the new variable.** Let
`Q` and `Q'` be two energies of the new variable. If for every disorder `z` the means over `t` of
the logarithms of the Gibbs averages of `exp Q` and `exp Q'` differ by the constant `k`, up to the
error `ε z`, then the increment of the mean log-partition function of `H` for the energy `H + Q` is
`log |U| + k` plus the mean of the logarithm for `Q'`, up to the mean error. -/
theorem abs_integral_log_sum_exp_prod_add_sub_le {Q' : Ω × T → S × U → ℝ}
    (hH : ∀ σ, Integrable (fun z => H z σ) P)
    (hQ : ∀ a, Integrable (fun p => H p.1 a.1 + Q p a) (P.prod γ))
    (hQ' : ∀ a, Integrable (fun p => H p.1 a.1 + Q' p a) (P.prod γ)) {k : ℝ} {ε : Ω → ℝ}
    (hε : Integrable ε P)
    (h : ∀ z, |k + ∫ t, Real.log (∫ a, Real.exp (Q' (z, t) a)
          ∂Measure.count.tilted fun a : S × U => H z a.1) ∂γ -
        ∫ t, Real.log (∫ a, Real.exp (Q (z, t) a)
          ∂Measure.count.tilted fun a : S × U => H z a.1) ∂γ| ≤ ε z) :
    |∫ z, ∫ t, Real.log (∑ a : S × U, Real.exp (H z a.1 + Q (z, t) a)) ∂γ ∂P -
        ∫ z, Real.log (∑ σ, Real.exp (H z σ)) ∂P -
      (Real.log (Fintype.card U) + k + ∫ z, ∫ t, Real.log (∫ a, Real.exp (Q' (z, t) a)
          ∂Measure.count.tilted fun a : S × U => H z a.1) ∂γ ∂P)| ≤ ∫ z, ε z ∂P := by
  have hI' := (integrable_log_integral_exp_count_tilted_prod hH hQ').integral_prod_left
  have h1 := norm_integral_sub_integral_le_of_norm_sub_le ((integrable_const k).add hI')
    (integrable_log_integral_exp_count_tilted_prod hH hQ).integral_prod_left hε (ae_of_all _ h)
  simp only [Pi.add_apply] at h1
  rw [integral_const_add_of_isProbabilityMeasure _ _ _ hI', norm_sub_rev, Real.norm_eq_abs] at h1
  rw [integral_log_sum_exp_prod_add hH hQ]
  refine le_of_eq_of_le (congrArg _ ?_) h1
  ring

end MeasureTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedProd
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedSecondOrder
import TauCeti.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import Statlib.ForMathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Replica averages as derivatives of a logarithm

The average of a bounded function `F` for a tilted measure is the derivative at `t = 0` of
`log ∫ exp (t F)`. If `F` is a function of finitely many replicas and depends only on a component
with a deterministic law, then the weight `exp (t F)` can be put into the reference measure. So
replica averages are limits of differences of logarithms of partition functions, with an explicit
error. In this way statements on mean free energies `𝔼 log ∫ exp h` give statements on mean replica
averages, without a discussion of the random normalization.

## Main results

* `MeasureTheory.log_integral_exp_tilted_comm`: two tilts in any order.
* `MeasureTheory.abs_integral_pi_tilted_prod_sub_le`: the approximation of a replica average.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MeasureTheory

/-- **Two tilts in any order.** The mean of `exp H` for the tilt by `F`, and the mean of `exp F` for
the tilt by `H`, up to the normalizations. -/
theorem log_integral_exp_tilted_comm {α : Type*} [MeasurableSpace α] {W : Measure α} [NeZero W]
    {F H : α → ℝ} (hF : Integrable (fun x => Real.exp (F x)) W)
    (hH : Integrable (fun x => Real.exp (H x)) W)
    (hFH : Integrable (fun x => Real.exp (F x + H x)) W) :
    Real.log (∫ x, Real.exp (H x) ∂W.tilted F) - Real.log (∫ x, Real.exp (H x) ∂W) +
      Real.log (∫ x, Real.exp (F x) ∂W) = Real.log (∫ x, Real.exp (F x) ∂W.tilted H) := by
  rw [integral_exp_tilted, integral_exp_tilted, add_comm H F]
  simp only [Pi.add_apply]
  rw [Real.log_div (integral_exp_pos hFH).ne' (integral_exp_pos hF).ne',
    Real.log_div (integral_exp_pos hFH).ne' (integral_exp_pos hH).ne']
  ring

/-- **A replica average as a derivative of a logarithm.** Let `G ⊗ ν` be tilted by `h`, and let `F`
be a bounded function of the second components of finitely many replicas. Then the average of `F` is
the derivative at `t = 0` of the logarithm of the partition function of all the replicas for the
reference measure with the density `exp (t F)`, normalized. The error is at most `C t`, where `C`
depends only on the bound for `F`. -/
theorem abs_integral_pi_tilted_prod_sub_le {S E R : Type*} [Fintype R] [MeasurableSpace S]
    [MeasurableSpace E] {G : Measure S} [IsProbabilityMeasure G] {ν : Measure E}
    [IsProbabilityMeasure ν] {F : (R → E) → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ e, |F e| ≤ B)
    {h : S × E → ℝ} (hh : Integrable (fun x => Real.exp (h x)) (G.prod ν)) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) :
    |∫ τ : R → S × E, F (fun r => (τ r).2) ∂(Measure.pi fun _ => (G.prod ν).tilted h) -
      (Real.log (∫ x : (R → S) × (R → E), Real.exp (∑ r, h (x.1 r, x.2 r))
          ∂((Measure.pi fun _ => G).prod ((Measure.pi fun _ => ν).tilted fun e => t * F e))) -
        Real.log (∫ x : (R → S) × (R → E), Real.exp (∑ r, h (x.1 r, x.2 r))
          ∂((Measure.pi fun _ => G).prod (Measure.pi fun _ => ν))) +
        Real.log (∫ e, Real.exp (t * F e) ∂Measure.pi fun _ : R => ν)) / t| ≤
      Real.exp B / 2 * B ^ 2 * t := by
  set W : Measure ((R → S) × (R → E)) :=
    (Measure.pi fun _ => G).prod (Measure.pi fun _ => ν) with hW
  set H : (R → S) × (R → E) → ℝ := fun x => ∑ r, h (x.1 r, x.2 r) with hHdef
  have hmp := measurePreserving_arrowProdEquivProdArrow S E R (fun _ => G) fun _ => ν
  have hH : Integrable (fun x => Real.exp (H x)) W := by
    refine (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).1 ?_
    have := Integrable.fintype_prod (μ := fun _ : R => G.prod ν) fun _ => hh
    simp only [hHdef, Real.exp_sum]
    exact this
  have hFb : ∀ e, |t * F e| ≤ B := fun e => by
    rw [abs_mul, abs_of_pos ht]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht1).trans (hB e)
  have hFm : Measurable fun x : (R → S) × (R → E) => t * F x.2 := by fun_prop
  have hFi : Integrable (fun x : (R → S) × (R → E) => Real.exp (t * F x.2)) W :=
    integrable_exp_of_ae_le hFm.aemeasurable (ae_of_all _ fun x => (le_abs_self _).trans (hFb _))
  have hFH : Integrable (fun x : (R → S) × (R → E) => Real.exp (t * F x.2 + H x)) W := by
    simp only [Real.exp_add]
    refine hH.bdd_mul (c := Real.exp B) hFi.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (hFb _))
  have e1 : ((Measure.pi fun _ : R => G).prod ((Measure.pi fun _ => ν).tilted fun e => t * F e)) =
      W.tilted fun x => t * F x.2 := by
    have := Measure.prod_tilted (μ := Measure.pi fun _ : R => G)
      (ν := Measure.pi fun _ : R => ν) (f := fun _ => 0) (g := fun e => t * F e)
    simpa using this
  have e2 : ∫ e, Real.exp (t * F e) ∂(Measure.pi fun _ : R => ν) =
      ∫ x, Real.exp (t * F x.2) ∂W := by
    rw [hW, integral_fun_snd fun e => Real.exp (t * F e)]
    simp
  have e3 : ∫ τ : R → S × E, F (fun r => (τ r).2) ∂(Measure.pi fun _ => (G.prod ν).tilted h) =
      ∫ x, F x.2 ∂W.tilted H := by
    rw [Measure.pi_tilted, integral_tilted, integral_tilted, ← hmp.integral_comp',
      ← hmp.integral_comp']
    rfl
  have hprob : IsProbabilityMeasure (W.tilted H) := isProbabilityMeasure_tilted hH
  rw [e1, e2, log_integral_exp_tilted_comm hFi hH hFH, e3]
  have key := abs_log_integral_exp_sub_integral_le (μ := W.tilted H) hFm.aemeasurable
    (ae_of_all _ fun x => hFb x.2)
  rw [integral_const_mul] at key
  have h2 : ∫ x : (R → S) × (R → E), (t * F x.2) ^ 2 ∂W.tilted H ≤ t ^ 2 * B ^ 2 := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (integrable_const (t ^ 2 * B ^ 2)) (ae_of_all _ fun x => ?_)).trans_eq (by simp)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 (hB _)).1 (abs_le.1 (hB _)).2)
      (sq_nonneg t)
  rw [abs_sub_comm, div_sub' ht.ne', abs_div, abs_of_pos ht, div_le_iff₀ ht]
  refine key.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))

end MeasureTheory

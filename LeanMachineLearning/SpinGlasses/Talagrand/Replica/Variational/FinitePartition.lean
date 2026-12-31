/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.Replica.Moments.Hyperbolic
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
import LeanMachineLearning.SpinGlasses.Talagrand.DecoupledSystems.SKFirstMoment
import LeanMachineLearning.SpinGlasses.Talagrand.Replica.Variational.ConstantCoupling
import TauCeti.Algebra.Ring.Int.Units

/-!
# Finite spin sum behind the replica variational problem

Talagrand, *Spin Glasses* Vol. I, Section 1.13, Eq. (1.408): the finite sum `skReplicaSum` over
spin configurations of `n` replicas, its equality with `2^n 𝔼 ch^n(β z √q + h)` for `q ≥ 0`, and the
spin-sum identities used to differentiate it.
-/

@[expose] public section

open Finset Real MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators

namespace SpinGlasses

/-- Finite replica partition sum $\sum_{\varepsilon} \exp(h \sum_l \varepsilon_l +
\frac{\beta^2 q}{2} (\sum_l \varepsilon_l)^2)$. -/
noncomputable def skReplicaSum (n : ℕ) (β h q : ℝ) : ℝ :=
  ∑ ε : Fin n → ℤˣ, Real.exp (h * ∑ l, ((ε l : ℤ) : ℝ) +
    β ^ 2 * (∑ l, ((ε l : ℤ) : ℝ)) ^ 2 * q / 2)

theorem skReplicaSum_def (n : ℕ) (β h q : ℝ) :
    skReplicaSum n β h q =
      ∑ ε : Fin n → ℤˣ, Real.exp (h * ∑ l, ((ε l : ℤ) : ℝ) +
        β ^ 2 * (∑ l, ((ε l : ℤ) : ℝ)) ^ 2 * q / 2) := rfl

theorem skReplicaSum_pos (n : ℕ) (β h q : ℝ) : 0 < skReplicaSum n β h q := by
  rw [skReplicaSum_def]
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private lemma sum_mul_exp_eq_integral {ι : Type*} [Fintype ι] (w m : ι → ℝ)
    (β h q : ℝ) (hq : 0 ≤ q) :
    (∑ i, w i * Real.exp (h * m i + β ^ 2 * m i ^ 2 * q / 2)) =
      ∫ z : ℝ, ∑ i, w i * Real.exp ((β * z * Real.sqrt q + h) * m i)
        ∂(gaussianReal 0 1) := by
  have H := integral_sum_mul_exp_add_mul_gaussianReal w (fun i => h * m i)
    (fun i => β * Real.sqrt q * m i)
  calc (∑ i, w i * Real.exp (h * m i + β ^ 2 * m i ^ 2 * q / 2)) =
      ∑ i, w i * Real.exp (h * m i + (β * Real.sqrt q * m i) ^ 2 / 2) := by
        apply Finset.sum_congr rfl
        intro i _
        apply congrArg (fun x => w i * Real.exp x)
        rw [mul_pow, mul_pow, Real.sq_sqrt hq]
        ring
    _ = ∫ z : ℝ, ∑ i, w i * Real.exp (h * m i + (β * Real.sqrt q * m i) * z)
        ∂(gaussianReal 0 1) := H.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with z
      apply Finset.sum_congr rfl
      intro i _
      apply congrArg (fun x => w i * Real.exp x)
      ring

theorem skReplicaSum_eq_integral (n : ℕ) (β h q : ℝ) (hq : 0 ≤ q) :
    skReplicaSum n β h q = (2 : ℝ) ^ n *
      ∫ z : ℝ, cosh (β * z * Real.sqrt q + h) ^ n ∂(gaussianReal 0 1) := by
  have H := sum_mul_exp_eq_integral (fun _ : Fin n → ℤˣ => 1)
    (fun ε => ∑ l, ((ε l : ℤ) : ℝ)) β h q hq
  simp only [one_mul, ← skReplicaSum_def] at H
  rw [H, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  simpa only [mul_pow] using sum_exp_h_mul_spin (N := n) (β * z * Real.sqrt q + h)

theorem sum_spin_pair_exp_eq (n : ℕ) (Y : ℝ) (a b : Fin n) (hab : a ≠ b) :
    ∑ ε : Fin n → ℤˣ, ((ε a : ℤ) : ℝ) * ((ε b : ℤ) : ℝ) *
        Real.exp (Y * ∑ l, ((ε l : ℤ) : ℝ)) =
      (2 * cosh Y) ^ n * tanh Y ^ 2 := by
  have h := Real.sum_prod_units_mul_exp_sum_eq {a, b} fun _ : Fin n => Y
  simp only [Finset.prod_pair hab, mul_comm _ Y, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Real.exp_natCast_mul,
    Real.exp_log (Real.cosh_pos Y)] at h
  simp only [Finset.mul_sum, h]
  ring

theorem sum_spin_sq_sub_n_exp_eq (n : ℕ) (Y : ℝ) :
    ∑ ε : Fin n → ℤˣ, ((∑ l, ((ε l : ℤ) : ℝ)) ^ 2 - (n : ℝ)) *
        Real.exp (Y * ∑ l, ((ε l : ℤ) : ℝ)) =
      (n : ℝ) * ((n : ℝ) - 1) * (2 * cosh Y) ^ n * tanh Y ^ 2 := by
  have h1 (ε : Fin n → ℤˣ) : (∑ l, ((ε l : ℤ) : ℝ)) ^ 2 - (n : ℝ) =
      ∑ l, ∑ l', if l = l' then (0 : ℝ) else ((ε l : ℤ) : ℝ) * ((ε l' : ℤ) : ℝ) := by
    have hsum : ∑ l, ((ε l : ℤ) : ℝ) ^ 2 = (n : ℝ) := by
      simp
    have := sum_const_coupling (n := n) 1 (fun l => ((ε l : ℤ) : ℝ))
    simp only [one_mul] at this
    rw [← hsum, ← this]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
    by_cases h : l = l' <;> simp [h]
  simp_rw [h1, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hswap : (∑ x : Fin n, ∑ ε : Fin n → ℤˣ, ∑ l' : Fin n,
        (if x = l' then (0 : ℝ) else ((ε x : ℤ) : ℝ) * ((ε l' : ℤ) : ℝ)) *
          Real.exp (Y * ∑ l, ((ε l : ℤ) : ℝ))) =
      ∑ x : Fin n, ∑ l' : Fin n, ∑ ε : Fin n → ℤˣ,
        (if x = l' then (0 : ℝ) else ((ε x : ℤ) : ℝ) * ((ε l' : ℤ) : ℝ)) *
          Real.exp (Y * ∑ l, ((ε l : ℤ) : ℝ)) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
  rw [hswap]
  have hterm (l l' : Fin n) : (∑ ε : Fin n → ℤˣ,
        (if l = l' then (0 : ℝ) else ((ε l : ℤ) : ℝ) * ((ε l' : ℤ) : ℝ)) *
          Real.exp (Y * ∑ k, ((ε k : ℤ) : ℝ))) =
      (if l = l' then (0 : ℝ) else 1) *
        ((2 * cosh Y) ^ n * tanh Y ^ 2) := by
    by_cases hll : l = l'
    · subst hll; simp
    · simp only [hll, ite_false, one_mul]
      exact sum_spin_pair_exp_eq n Y l l' hll
  simp_rw [hterm, ← Finset.sum_mul]
  have hcard : ∑ l : Fin n, ∑ l' : Fin n, (if l = l' then (0 : ℝ) else 1) =
      (n : ℝ) * ((n : ℝ) - 1) := by
    have := sum_sq_const_coupling (n := n) 1
    simpa using this
  rw [hcard]
  ring

theorem sum_spin_sq_exp_integral (n : ℕ) (β h q : ℝ) (hq : 0 ≤ q) :
    ∑ ε : Fin n → ℤˣ, ((∑ l, ((ε l : ℤ) : ℝ)) ^ 2 - (n : ℝ)) *
        Real.exp (h * ∑ l, ((ε l : ℤ) : ℝ) +
          β ^ 2 * (∑ l, ((ε l : ℤ) : ℝ)) ^ 2 * q / 2) =
      (n : ℝ) * ((n : ℝ) - 1) * (2 : ℝ) ^ n *
        ∫ z : ℝ, cosh (β * z * Real.sqrt q + h) ^ n *
          tanh (β * z * Real.sqrt q + h) ^ 2 ∂(gaussianReal 0 1) := by
  rw [sum_mul_exp_eq_integral
    (fun ε : Fin n → ℤˣ => (∑ l, ((ε l : ℤ) : ℝ)) ^ 2 - (n : ℝ))
    (fun ε => ∑ l, ((ε l : ℤ) : ℝ)) β h q hq]
  simp_rw [sum_spin_sq_sub_n_exp_eq, mul_pow]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  ring

end SpinGlasses

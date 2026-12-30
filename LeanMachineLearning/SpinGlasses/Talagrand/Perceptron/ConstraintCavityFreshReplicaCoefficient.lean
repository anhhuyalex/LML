/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhPolynomial
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaTransport
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ConstraintCavityInterpolationBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import Statlib.ForMathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Count.Basic
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathModel
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathBounds
import LeanMachineLearning.ForMathlib.Analysis.Convex.EvenDeriv

/-!
# The coefficient of the fresh replica in Eq. (2.41)

Talagrand prints the coefficient `-(n + 1)` in the last term of Eq. (2.41), for an observable of `n`
replicas. The coefficient is `-n` (`SpinGlasses.hasDerivAt_cavity_v_deriv_mul_deriv`). This file has
a counterexample to the printed formula: one spin, one constraint, `t = 1`, `q = 1`, `f = 1`, two
replicas and `v = 1 / 2`. The function `u` is even and increasing on `[0, ∞)`, for instance
`u = tanh²`.

The field of the constraint is `S_v = √v g ε + √(1 - v) z`, with independent standard Gaussian `g`
and `z` and the spin `ε`. At `v = 1 / 2` the fields `X` and `Y` of the two states `ε = 1` and
`ε = -1` are independent standard Gaussian variables, and the derivatives `S_v'` of the fields are
`-Y` and `-X`. Hence the term of the fresh replica is the average of
`-(Y A(X) + X A(Y)) (A(X) + A(Y))² / (exp (u X) + exp (u Y))³`, where `A = u' exp u`. The function
`A` is odd, and the average of this expression over the sign of `Y` is negative.

## Main declarations

* `SpinGlasses.integral_fresh_replica_cavity_v_neg`: the term of the fresh replica is negative.
* `SpinGlasses.not_hasDerivAt_cavity_v_printed`: the printed formula is false for every such `u`.
* `SpinGlasses.exists_even_iteratedDeriv_abs_le`: there is such a function `u` with (2.7).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace SpinGlasses

/-- The field `x S + y θ` of one spin and one constraint, at `t = 1` and `q = 1`. -/
local notation "S[" x ", " y ", " p ", " a "]" =>
  x * smartPathField 1 (Prod.fst p) (Prod.fst a) (Fin.last 0) +
    y * (√1 * Prod.snd p + √(1 - 1) * Prod.snd a)

/-- The field `S_v` at `v = 1 / 2`. -/
local notation "Sₕ[" p ", " a "]" => S[√(1 / 2), √(1 - 1 / 2), p, a]

/-- The derivative `S_v'` of the field at `v = 1 / 2`. -/
local notation "S'ₕ[" p ", " a "]" => S[1 / (2 * √(1 / 2)), -(1 / (2 * √(1 - 1 / 2))), p, a]

/-- The average `ν_{t, v}` over the replicas `R`, with the coefficients `x = √v` and
`y = √(1 - v)` of the field, of a function of the disorder and of the replicas. -/
local notation "E[" R ", " u ", " x ", " y ", " variance "] " F:67 =>
  ∫ p, ∫ a : R → SmartPathState 0 (0 + 1) × ℝ, F p a
    ∂(Measure.pi fun _ : R => Measure.tilted
      (Measure.prod (smartPathBase 0 (0 + 1)) (gaussianReal 0 1))
      fun a : SmartPathState 0 (0 + 1) × ℝ =>
        smartPathEnergy u 1 ((Fin.init (Prod.fst (Prod.fst (Prod.fst p))),
          Fin.init (Prod.snd (Prod.fst (Prod.fst p)))), Prod.snd (Prod.fst p))
          (Prod.fst (Prod.fst a), Fin.init (Prod.snd (Prod.fst a))) + u (S[x, y, p, a]))
    ∂(Measure.prod (smartPathDisorder
      (Measure.pi fun _ : Fin (0 + 1) => Measure.pi fun _ : Fin 0 => gaussianReal 0 1) variance)
      (gaussianReal 0 1))

variable {u : ℝ → ℝ} {B D D₂ : ℝ}

/-- The term of the fresh replica as a function of the fields `x` and `y` of the two states. -/
local notation "J[" u ", " x ", " y "]" =>
  -(y * (deriv u x * Real.exp (u x)) + x * (deriv u y * Real.exp (u y))) *
    (deriv u x * Real.exp (u x) + deriv u y * Real.exp (u y)) ^ 2 /
      (Real.exp (u x) + Real.exp (u y)) ^ 3

/-- The field at `v = 1 / 2` of the state `e`, for the Gaussian variables `w = (g, z)`. -/
local notation "s[" w ", " e "]" =>
  √(1 / 2) * (Prod.fst w * (((e : ℤˣ) : ℤ) : ℝ)) + √(1 - 1 / 2) * Prod.snd w

/-- The derivative in `v` of the field at `v = 1 / 2` of the state `e`. -/
local notation "s'[" w ", " e "]" =>
  1 / (2 * √(1 / 2)) * (Prod.fst w * (((e : ℤˣ) : ℤ) : ℝ)) +
    -(1 / (2 * √(1 - 1 / 2))) * Prod.snd w

/-- The Gibbs law of the spin for the Gaussian variables `w`. -/
local notation "G[" u ", " w "]" =>
  Measure.tilted (Measure.count : Measure ℤˣ) fun e => u (s[w, e])

/-- The standard Gaussian law in the plane. -/
local notation "γ₂" => Measure.prod (gaussianReal 0 1) (gaussianReal 0 1)

/-- The average over the two states of a spin. -/
private lemma integral_count_tilted_units (F E : ℤˣ → ℝ) :
    ∫ e, F e ∂(Measure.count.tilted E) =
      (F 1 * Real.exp (E 1) + F (-1) * Real.exp (E (-1))) /
        (Real.exp (E 1) + Real.exp (E (-1))) := by
  rw [integral_count_tilted_smul, sum_units_int, sum_units_int]
  simp only [smul_eq_mul]
  ring

/-- At `t = q = 1` the averages depend only on the spins and on two Gaussian variables. -/
private lemma integral_cavity_eq_integral_spins {R : Type*} [Fintype R] (hu : Measurable u)
    (variance : ℝ≥0) {Ψ : (R → ℝ) → (R → ℝ) → ℝ}
    (hΨ : Measurable fun p : (R → ℝ) × (R → ℝ) => Ψ p.1 p.2) :
    (E[R, u, √(1 / 2), √(1 - 1 / 2), variance] fun p a =>
      Ψ (fun r => S'ₕ[p, a r]) fun r => Sₕ[p, a r]) =
    ∫ w, ∫ τ : R → ℤˣ, Ψ (fun r => s'[w, τ r]) (fun r => s[w, τ r])
      ∂(Measure.pi fun _ : R => G[u, w]) ∂γ₂ := by
  have hz : ((smartPathDisorder (Measure.pi fun _ : Fin (0 + 1) => Measure.pi fun _ : Fin 0 =>
      gaussianReal 0 1) variance).prod (gaussianReal 0 1)).map
        (fun p => (p.1.1.2 (Fin.last 0), p.2)) = γ₂ := by
    rw [smartPathDisorder_eq]
    exact (((measurePreserving_eval (fun _ : Fin (0 + 1) => gaussianReal 0 1) (Fin.last 0)).comp
      (measurePreserving_snd.comp measurePreserving_fst)).prod
        (MeasurePreserving.id (gaussianReal 0 1))).map_eq
  have hξ : ((smartPathBase 0 (0 + 1)).prod (gaussianReal 0 1)).map (fun a => a.1.1.2) =
      (Measure.count : Measure ℤˣ) := by
    rw [smartPathBase_eq]
    exact (((Equiv.uniqueProd ℤˣ (Fin 0 → ℤˣ)).measurePreserving_count).comp
      (measurePreserving_fst.comp measurePreserving_fst)).map_eq
  have he : Measurable fun e : ℤˣ => ((e : ℤ) : ℝ) := measurable_of_finite _
  have hs (x y : ℝ) (r : R) : Measurable fun p : (ℝ × ℝ) × (R → ℤˣ) =>
      x * (p.1.1 * (((p.2 r : ℤˣ) : ℤ) : ℝ)) + y * p.1.2 :=
    ((measurable_fst.fst.mul (he.comp ((measurable_pi_apply r).comp measurable_snd))).const_mul
      x).add (measurable_fst.snd.const_mul y)
  refine Eq.trans ?_ (integral_integral_pi_tilted_comp_of_map_eq (R := R)
    (Tz := fun p : SmartPathDisorder 0 (0 + 1) × ℝ => (p.1.1.2 (Fin.last 0), p.2))
    (Tξ := fun a : SmartPathState 0 (0 + 1) × ℝ => a.1.1.2) (by fun_prop) (by fun_prop) hz hξ
    (h := fun w τ => Ψ (fun r => s'[w, τ r]) fun r => s[w, τ r]) (γ := fun w e => u (s[w, e]))
    (hΨ.comp ((Measurable.of_eval fun r => hs _ _ r).prodMk
      (Measurable.of_eval fun r => hs _ _ r)))
    (hu.comp (((measurable_fst.fst.mul (he.comp measurable_snd)).const_mul _).add
      (measurable_fst.snd.const_mul _))))
  simp [smartPathEnergy_eq, smartPathField_eq, smartPathFieldNoAux]

/-- The averages of `S_v'` times a bounded function of the fields are integrable. -/
private lemma integrable_integral_velocity_mul {R : Type*} [Fintype R] (hu : Measurable u)
    (l : R) {φ : (R → ℝ) → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ x, |φ x| ≤ C) :
    Integrable (fun w => ∫ τ : R → ℤˣ, s'[w, τ l] * φ (fun r => s[w, τ r])
      ∂(Measure.pi fun _ : R => G[u, w])) γ₂ := by
  have he : Measurable fun e : ℤˣ => ((e : ℤ) : ℝ) := measurable_of_finite _
  have hs (r : R) : Measurable fun p : (ℝ × ℝ) × (R → ℤˣ) => s[p.1, p.2 r] :=
    ((measurable_fst.fst.mul (he.comp ((measurable_pi_apply r).comp measurable_snd))).const_mul
      _).add (measurable_fst.snd.const_mul _)
  have hE : Measurable fun p : (ℝ × ℝ) × ℤˣ => u (s[p.1, p.2]) :=
    hu.comp (((measurable_fst.fst.mul (he.comp measurable_snd)).const_mul _).add
      (measurable_fst.snd.const_mul _))
  have hid : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  have hG : Measurable fun p : (ℝ × ℝ) × (R → ℤˣ) => φ fun r => s[p.1, p.2 r] :=
    hφ.comp (Measurable.of_eval hs)
  have hprob (w : ℝ × ℝ) : IsProbabilityMeasure (G[u, w]) :=
    isProbabilityMeasure_tilted .of_finite
  -- the average of a bounded function times a Gaussian variable is integrable
  have key {G : ℝ × ℝ → (R → ℤˣ) → ℝ}
      (hGm : Measurable fun p : (ℝ × ℝ) × (R → ℤˣ) => G p.1 p.2) (hGb : ∀ w τ, |G w τ| ≤ C)
      {x : ℝ × ℝ → ℝ} (hx : Integrable x γ₂) :
      Integrable (fun w => x w * ∫ τ, G w τ ∂(Measure.pi fun _ : R => G[u, w])) γ₂ :=
    hx.mul_bdd (c := C) (integrable_integral_pi_tilted hE hGm hGb).aestronglyMeasurable
      (ae_of_all _ fun w => (norm_integral_le_of_norm_le_const (ae_of_all _ (hGb w))).trans_eq
        (by simp))
  have h₁ := key (G := fun w τ => (((τ l : ℤˣ) : ℤ) : ℝ) * φ fun r => s[w, τ r])
    ((he.comp ((measurable_pi_apply l).comp measurable_snd)).mul hG)
    (fun w τ => by rw [abs_mul, abs_unit_intCast, one_mul]; exact hC _)
    (hid.comp_fst (gaussianReal 0 1))
  have h₂ := key (G := fun w τ => φ fun r => s[w, τ r]) hG
    (fun _ _ => hC _) (hid.comp_snd (gaussianReal 0 1))
  refine ((h₁.const_mul (1 / (2 * √(1 / 2)))).add
    (h₂.const_mul (-(1 / (2 * √(1 - 1 / 2)))))).congr (ae_of_all _ fun w => ?_)
  simp only [Pi.add_apply, ← integral_const_mul]
  rw [← integral_add .of_finite .of_finite]
  exact integral_congr_ae (ae_of_all _ fun τ => by ring)

/-- **The term of the fresh replica in independent coordinates.** -/
private lemma integral_fresh_replica_eq (hu : SmartPathPotential u B D) (variance : ℝ≥0) :
    (E[Option (Fin 2), u, √(1 / 2), √(1 - 1 / 2), variance] fun p a => S'ₕ[p, a none] *
      (deriv u (Sₕ[p, a (some 0)]) * deriv u (Sₕ[p, a (some 1)]) * deriv u (Sₕ[p, a none]))) =
    ∫ w, J[u, w.1, w.2] ∂γ₂ := by
  have hdu := measurable_deriv u
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hrot := IsGaussian.measurePreserving_rotation (μ := gaussianReal 0 1) (by simp)
    (by linear_combination h2 / 2 : (√2 / 2) ^ 2 + (√2 / 2) ^ 2 = 1)
  have hsq : √(1 / 2) = √2 / 2 := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, div_eq_div_iff (by positivity) two_ne_zero]
    simp
  have hJ : Measurable fun w : ℝ × ℝ => J[u, w.1, w.2] := by
    have := hu.measurable
    fun_prop
  rw [integral_cavity_eq_integral_spins hu.measurable variance (Ψ := fun s' s =>
    s' none * (deriv u (s (some 0)) * deriv u (s (some 1)) * deriv u (s none))) (by fun_prop)]
  conv_rhs => rw [← hrot.map_eq]
  rw [integral_map (by fun_prop) hJ.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  have hx : s[w, 1] = √2 / 2 * w.1 + √2 / 2 * w.2 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hsq]; simp
  have hy : s[w, -1] = -(√2 / 2) * w.1 + √2 / 2 * w.2 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hsq]; simp
  have hinv : 1 / (2 * (√2 / 2)) = √2 / 2 := by field_simp; nlinarith
  have hx' : s'[w, 1] = -(-(√2 / 2) * w.1 + √2 / 2 * w.2) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hsq, hinv]; simp; ring
  have hy' : s'[w, -1] = -(√2 / 2 * w.1 + √2 / 2 * w.2) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hsq, hinv]; simp; ring
  have hprod := integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : Option (Fin 2) => G[u, w])
    (fun r e => (if r = none then s'[w, e] else 1) * deriv u (s[w, e]))
  simp only [Fintype.prod_option, Fin.prod_univ_two, ite_true, reduceCtorEq, ite_false, one_mul,
    integral_count_tilted_units, hx, hy, hx', hy'] at hprod
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun τ => ?_)) (hprod.trans ?_)
  · ring
  · simp only [smul_eq_mul]
    generalize √2 / 2 * w.1 + √2 / 2 * w.2 = x
    generalize -(√2 / 2) * w.1 + √2 / 2 * w.2 = y
    field_simp
    ring

/-- The integrand `J` is integrable. -/
private lemma integrable_fresh_replica (hu : SmartPathPotential u B D) :
    Integrable (fun w : ℝ × ℝ => J[u, w.1, w.2]) γ₂ := by
  have hum := hu.measurable
  have hdu := measurable_deriv u
  have hid : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  have hA (x : ℝ) : |deriv u x * Real.exp (u x)| ≤ D * Real.exp (u x) := by
    rw [abs_mul, Real.abs_exp]
    exact mul_le_mul_of_nonneg_right (hu.abs_deriv_le x) (Real.exp_pos _).le
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu.abs_deriv_le 0)
  have hb (x y a : ℝ) (ha : |a| ≤ D * (Real.exp (u x) + Real.exp (u y))) :
      ‖a * (deriv u x * Real.exp (u x) + deriv u y * Real.exp (u y)) ^ 2 /
        (Real.exp (u x) + Real.exp (u y)) ^ 3‖ ≤ D ^ 3 := by
    have hP : 0 < Real.exp (u x) + Real.exp (u y) := by positivity
    have hnorm : ‖a * (deriv u x * Real.exp (u x) + deriv u y * Real.exp (u y)) ^ 2 /
        (Real.exp (u x) + Real.exp (u y)) ^ 3‖ =
        |a| * |deriv u x * Real.exp (u x) + deriv u y * Real.exp (u y)| ^ 2 /
          (Real.exp (u x) + Real.exp (u y)) ^ 3 := by
      simp only [norm_div, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos hP]
    refine hnorm.trans_le ((div_le_iff₀ (by positivity)).2 ?_)
    have h := (abs_add_le _ _).trans (add_le_add (hA x) (hA y))
    rw [← mul_add] at h
    calc _ ≤ D * (Real.exp (u x) + Real.exp (u y)) *
          (D * (Real.exp (u x) + Real.exp (u y))) ^ 2 := by gcongr
      _ = _ := by ring
  have h₁ := (hid.comp_snd (gaussianReal 0 1)).mul_bdd (c := D ^ 3)
    (g := fun w : ℝ × ℝ => deriv u w.1 * Real.exp (u w.1) *
      (deriv u w.1 * Real.exp (u w.1) + deriv u w.2 * Real.exp (u w.2)) ^ 2 /
        (Real.exp (u w.1) + Real.exp (u w.2)) ^ 3)
    (by fun_prop : Measurable _).aestronglyMeasurable (ae_of_all _ fun w => hb w.1 w.2 _
      ((hA _).trans (by gcongr; linarith [Real.exp_pos (u w.2)])))
  have h₂ := (hid.comp_fst (gaussianReal 0 1)).mul_bdd (c := D ^ 3)
    (g := fun w : ℝ × ℝ => deriv u w.2 * Real.exp (u w.2) *
      (deriv u w.1 * Real.exp (u w.1) + deriv u w.2 * Real.exp (u w.2)) ^ 2 /
        (Real.exp (u w.1) + Real.exp (u w.2)) ^ 3)
    (by fun_prop : Measurable _).aestronglyMeasurable (ae_of_all _ fun w => hb w.1 w.2 _
      ((hA _).trans (by gcongr; linarith [Real.exp_pos (u w.1)])))
  exact (h₁.add h₂).neg.congr (ae_of_all _ fun w => by simp only [Pi.neg_apply, Pi.add_apply]; ring)

/-- **The term of the fresh replica in (2.41) is negative**, for `f = 1`, two replicas, one spin,
one constraint, `t = q = 1`, `v = 1 / 2`, and an even function `u` that increases on `[0, ∞)`. -/
theorem integral_fresh_replica_cavity_v_neg (hu : SmartPathPotential u B D)
    (hu_even : ∀ x, u (-x) = u x) (hu_pos : ∀ x ≠ 0, 0 < x * deriv u x) (variance : ℝ≥0) :
    (E[Option (Fin 2), u, √(1 / 2), √(1 - 1 / 2), variance] fun p a => S'ₕ[p, a none] *
      (deriv u (Sₕ[p, a (some 0)]) * deriv u (Sₕ[p, a (some 1)]) * deriv u (Sₕ[p, a none]))) <
      0 := by
  have hJ := integrable_fresh_replica hu
  have hodd (x : ℝ) : deriv u (-x) = -deriv u x := Function.Even.deriv hu_even x
  have hneg : MeasurePreserving (fun w : ℝ × ℝ => (w.1, -w.2)) γ₂ γ₂ :=
    (MeasurePreserving.id _).prod ⟨measurable_neg,
      (gaussianReal_map_neg (μ := 0) (v := 1)).trans (by rw [neg_zero])⟩
  have hJ' : Integrable (fun w : ℝ × ℝ => J[u, w.1, -w.2]) γ₂ :=
    hneg.integrable_comp_of_integrable hJ
  have hsymm : ∫ w, J[u, w.1, -w.2] ∂γ₂ = ∫ w, J[u, w.1, w.2] ∂γ₂ :=
    hneg.integral_comp (MeasurableEquiv.prodCongr (.refl ℝ) (.neg ℝ)).measurableEmbedding
      fun w => J[u, w.1, w.2]
  have hsum (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) : 0 < -(J[u, x, y] + J[u, x, -y]) := by
    have h : -(J[u, x, y] + J[u, x, -y]) = 4 * (x * deriv u x * (deriv u y ^ 2 *
        (Real.exp (u x) * Real.exp (u y) ^ 2)) + y * deriv u y * (deriv u x ^ 2 *
          (Real.exp (u y) * Real.exp (u x) ^ 2))) / (Real.exp (u x) + Real.exp (u y)) ^ 3 := by
      rw [hodd, hu_even]
      ring
    rw [h]
    have h₁ := hu_pos x hx
    have h₂ := hu_pos y hy
    have h₃ := sq_nonneg (deriv u y)
    have h₄ : 0 < deriv u x ^ 2 := sq_pos_of_ne_zero (right_ne_zero_of_mul h₁.ne')
    positivity
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hae : ∀ᵐ w ∂γ₂, 0 < -(J[u, w.1, w.2] + J[u, w.1, -w.2]) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne _ 0),
      Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne _ 0)] with w h₁ h₂ using hsum _ _ h₁ h₂
  have h : 0 < ∫ w, -(J[u, w.1, w.2] + J[u, w.1, -w.2]) ∂γ₂ := by
    refine (integral_pos_iff_support_of_nonneg_ae (hae.mono fun _ h => h.le)
      (hJ.add hJ').neg).2 (pos_iff_ne_zero.2 fun h0 => ?_)
    have h1 := hae.and (measure_eq_zero_iff_ae_notMem.1 h0)
    obtain ⟨w, hw, hw'⟩ := h1.exists
    exact hw' hw.ne'
  rw [integral_fresh_replica_eq hu]
  rw [integral_neg, integral_add hJ hJ', hsymm] at h
  linarith

/-- A term with `u'' + u' u'` in (2.41) is the sum of a term with `u''` and of a term `ℓ`. -/
private lemma integral_cavity_velocity_mul_add (hu : SmartPathPotential₂ u B D D₂)
    (variance : ℝ≥0) {l m : Fin 2} (hlm : l = 0 ∧ m = 1 ∨ l = 1 ∧ m = 0) :
    (E[Fin 2, u, √(1 / 2), √(1 - 1 / 2), variance] fun p a => S'ₕ[p, a l] *
      ((deriv (deriv u) (Sₕ[p, a l]) + deriv u (Sₕ[p, a l]) * deriv u (Sₕ[p, a l])) *
        deriv u (Sₕ[p, a m]))) =
    (E[Fin 2, u, √(1 / 2), √(1 - 1 / 2), variance] fun p a => S'ₕ[p, a l] *
      (deriv (deriv u) (Sₕ[p, a l]) * deriv u (Sₕ[p, a m]))) +
    E[Fin 2, u, √(1 / 2), √(1 - 1 / 2), variance] fun p a => S'ₕ[p, a l] *
      (deriv u (Sₕ[p, a l]) * (deriv u (Sₕ[p, a 0]) * deriv u (Sₕ[p, a 1]))) := by
  have hum := hu.measurable
  have hdu := measurable_deriv u
  have hddu := measurable_deriv (deriv u)
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu.abs_deriv_le 0)
  have hD₂ : 0 ≤ D₂ := (abs_nonneg _).trans (hu.abs_deriv₂_le 0)
  rw [integral_cavity_eq_integral_spins hum variance (Ψ := fun s' s => s' l *
      ((deriv (deriv u) (s l) + deriv u (s l) * deriv u (s l)) * deriv u (s m))) (by fun_prop),
    integral_cavity_eq_integral_spins hum variance (Ψ := fun s' s => s' l *
      (deriv (deriv u) (s l) * deriv u (s m))) (by fun_prop),
    integral_cavity_eq_integral_spins hum variance (Ψ := fun s' s => s' l *
      (deriv u (s l) * (deriv u (s 0) * deriv u (s 1)))) (by fun_prop),
    ← integral_add
    (integrable_integral_velocity_mul hum l
      (φ := fun s : Fin 2 → ℝ => deriv (deriv u) (s l) * deriv u (s m)) (C := D₂ * D)
      (by fun_prop) fun s => abs_mul_le_mul_of_abs_le (hu.abs_deriv₂_le _) (hu.abs_deriv_le _))
    (integrable_integral_velocity_mul hum l
      (φ := fun s : Fin 2 → ℝ => deriv u (s l) * (deriv u (s 0) * deriv u (s 1)))
      (C := D * (D * D)) (by fun_prop) fun s => by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (hu.abs_deriv_le _) (mul_le_mul (hu.abs_deriv_le _) (hu.abs_deriv_le _)
          (abs_nonneg _) hD) (by positivity) hD)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  refine Eq.trans ?_ (integral_add .of_finite .of_finite)
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hlm <;> ring

/-- **Counterexample to the coefficient printed in (2.41).** For one spin, one constraint,
`t = q = 1`, `f = 1` and `n = 2` replicas, the derivative of the average of
`B_v = u'(S_v^1) u'(S_v^2)` at `v = 1 / 2` is not the right side of (2.41) with the coefficient
`-(n + 1)`, if `u` is even and increases on `[0, ∞)`. -/
theorem not_hasDerivAt_cavity_v_printed (hu : SmartPathPotential₂ u B D D₂)
    (hu_even : ∀ x, u (-x) = u x) (hu_pos : ∀ x ≠ 0, 0 < x * deriv u x) (variance : ℝ≥0) :
    ¬ HasDerivAt (fun v => E[Fin 2, u, √v, √(1 - v), variance] fun p a =>
        deriv u (S[√v, √(1 - v), p, a 0]) * deriv u (S[√v, √(1 - v), p, a 1]))
      ((E[Fin 2, u, √(1 / 2), √(1 - 1 / 2), variance] fun p a =>
          S'ₕ[p, a 0] * (deriv (deriv u) (Sₕ[p, a 0]) * deriv u (Sₕ[p, a 1]))) +
        (E[Fin 2, u, √(1 / 2), √(1 - 1 / 2), variance] fun p a =>
          S'ₕ[p, a 1] * (deriv (deriv u) (Sₕ[p, a 1]) * deriv u (Sₕ[p, a 0]))) +
        ∑ l, (E[Fin 2, u, √(1 / 2), √(1 - 1 / 2), variance] fun p a =>
          S'ₕ[p, a l] * (deriv u (Sₕ[p, a l]) *
            (deriv u (Sₕ[p, a 0]) * deriv u (Sₕ[p, a 1])))) -
        (2 + 1) * E[Option (Fin 2), u, √(1 / 2), √(1 - 1 / 2), variance] fun p a =>
          S'ₕ[p, a none] * (deriv u (Sₕ[p, a (some 0)]) * deriv u (Sₕ[p, a (some 1)]) *
            deriv u (Sₕ[p, a none]))) (1 / 2) := by
  intro h
  have hprob (ω : SmartPathDisorder 0 0) :
      IsProbabilityMeasure ((smartPathBase 0 0).tilted (smartPathEnergy u 1 ω)) :=
    isProbabilityMeasure_tilted_perceptron_smart_path_energy hu.measurable hu.le ω 1
  have hc := hasDerivAt_cavity_v_deriv_mul_deriv (N := 0) (M := 0) (R := Fin 2) (t := 1) (q := 1)
    (v := 1 / 2) variance (u := u) (f := fun _ _ => 1) measurable_const
    (ae_of_all _ fun _ => integrable_const 1) (by simp) ⟨by norm_num, by norm_num⟩ hu
    (i := 0) (j := 1) (by decide)
  have hempty : ((Finset.univ : Finset (Fin 2)).erase 0).erase 1 = ∅ := by decide
  simp only [one_mul, hempty, Finset.sum_empty, add_zero, Fintype.card_fin, Nat.cast_ofNat] at hc
  have heq := h.unique hc
  rw [integral_cavity_velocity_mul_add hu variance (.inl ⟨rfl, rfl⟩),
    integral_cavity_velocity_mul_add hu variance (.inr ⟨rfl, rfl⟩), Fin.sum_univ_two] at heq
  linarith [integral_fresh_replica_cavity_v_neg hu.toSmartPathPotential hu_even hu_pos variance]

/-- **There is a function `u` with (2.7), even and increasing on `[0, ∞)`:** `u = tanh²`. The
formula printed in (2.41) is false for it by `not_hasDerivAt_cavity_v_printed`. -/
theorem exists_even_iteratedDeriv_abs_le : ∃ (u : ℝ → ℝ) (D : ℝ),
    (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) ∧ (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) ∧
      (∀ x, u (-x) = u x) ∧ ∀ x ≠ 0, 0 < x * deriv u x := by
  obtain ⟨K, -, h⟩ := Real.exists_const_forall_iteratedDeriv_tanh_pow_le 3
  obtain ⟨hc, hb⟩ := h 2 (.inr rfl)
  refine ⟨fun x => Real.tanh x ^ 2, K, fun j hj => ?_, hb, fun x => by simp, fun x hx => ?_⟩
  · exact hc.differentiable_iteratedDeriv j (by exact_mod_cast hj)
  · rw [(Real.hasDerivAt_tanh_sq x).deriv]
    have h₁ := sub_pos.2 (Real.tanh_sq_lt_one x)
    have h₂ : 0 < x * Real.tanh x := by
      rcases hx.lt_or_gt with h | h
      · exact mul_pos_of_neg_of_neg h (Real.tanh_neg_iff.2 h)
      · exact mul_pos h (Real.tanh_pos_iff.2 h)
    nlinarith [mul_pos h₂ h₁]

end SpinGlasses

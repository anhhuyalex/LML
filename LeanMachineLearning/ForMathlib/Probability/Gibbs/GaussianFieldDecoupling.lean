/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedProd
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothing

import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiUnique
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionConfined
import LeanMachineLearning.ForMathlib.Probability.Gibbs.NonpositiveTilt
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfinedSteinBound
import TauCeti.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Analysis.Normed.Group.PolyGrowth
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.ProductTiltedMarginal
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfined
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfinedStein
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfinedSteinCoord

/-!
# One Gaussian constraint under a measure with concentrated overlaps

Let `G = μ.tilted E₀` be a quadratically confined probability measure on a finite-dimensional space,
and let `X x ⬝ᵥ w` be a linear Gaussian field. A Gibbs measure with the additional factor
`exp (u (X x ⬝ᵥ w))` is compared with the one-dimensional problem in which the field is replaced by
`Y ⬝ᵥ w + c ξ`: the part `Y ⬝ᵥ w` is common to all replicas and the part `c ξ` is independent for
each replica. The error is a constant times the mean distance of the overlaps `X x ⬝ᵥ X x` and
`X x ⬝ᵥ X y` under `G` from the numbers `Y ⬝ᵥ Y + c²` and `Y ⬝ᵥ Y`. The measure `G` is fixed, so the
bounds hold for each value of the disorder which it contains.

## Main results

* `MeasureTheory.abs_integral_pi_tilted_field_sub_le`: averages of `∏ r, ψ r (field r)`.
* `MeasureTheory.abs_integral_pi_tilted_field_sub_self_le`: averages of an observable which does
  not contain the field.
* `MeasureTheory.abs_integral_log_integral_exp_field_sub_le`: the logarithm of the partition
  function.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix

namespace MeasureTheory

variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] [Fintype K]

/-- A function on `[0, 1]` with a derivative bounded by `C` on `(0, 1)` changes by at most `C`. -/
theorem abs_sub_le_of_forall_Ioo_exists_hasDerivAt {φ : ℝ → ℝ} {C : ℝ}
    (hc : ContinuousOn φ (Icc 0 1))
    (hd : ∀ v ∈ Ioo (0 : ℝ) 1, ∃ d, HasDerivAt φ d v ∧ |d| ≤ C) : |φ 1 - φ 0| ≤ C := by
  choose! d hd hdC using hd
  obtain ⟨v, hv, h⟩ := exists_hasDerivAt_eq_slope φ d zero_lt_one hc hd
  rw [sub_zero, div_one] at h
  exact h ▸ hdC v hv

/-- The replica average along the square-root path is at most the average for the base measure times
an exponential moment. -/
theorem integral_integral_pi_tilted_sqrt_path_le {ι : Type*} [Fintype ι]
    {κ B₀ : ℝ} (hκ : 0 < κ) {E₀ : E → ℝ} (hE₀m : Measurable E₀)
    (hE₀_conf : ∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2)
    {X : E → K → ℝ} {Y : K → ℝ} (hXm : ∀ k, Measurable fun x => X x k)
    (horth : ∀ x, X x ⬝ᵥ Y = 0) (c : ℝ) {u : ℝ → ℝ} (hu : Measurable u)
    (hu0 : ∀ x, u x ≤ 0) {D : ℝ} (hD : ∀ s, -D * (1 + |s|) ≤ u s)
    (hG : Integrable (fun x => Real.exp ((Fintype.card ι * D) ^ 2 *
      (X x ⬝ᵥ X x + (Y ⬝ᵥ Y + c ^ 2)) / 2)) (μ.tilted E₀))
    {F : (ι → E) → ℝ} (hF0 : ∀ σ, 0 ≤ F σ)
    (hF : Integrable F (Measure.pi fun _ : ι => μ.tilted E₀)) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    ∫ w, ∫ σ : ι → E × ℝ, F (fun i => (σ i).1)
        ∂(Measure.pi fun _ : ι => (μ.prod (gaussianReal 0 1)).tilted fun p =>
          E₀ p.1 + u (Real.sqrt v * (X p.1 ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + c * p.2)))
        ∂(Measure.pi fun _ : K => gaussianReal 0 1) ≤
      2 * Real.exp (Fintype.card ι * D) * (∫ σ, F σ ∂(Measure.pi fun _ : ι => μ.tilted E₀)) *
        ∫ x, Real.exp ((Fintype.card ι * D) ^ 2 * (X x ⬝ᵥ X x + (Y ⬝ᵥ Y + c ^ 2)) / 2)
          ∂(μ.tilted E₀) := by
  have hEi : Integrable (fun x => Real.exp (E₀ x)) μ :=
    integrable_exp_of_confining (μ := μ) hκ hE₀m.aestronglyMeasurable (A := 0) (B := B₀)
      fun x => by simpa only [zero_add] using hE₀_conf x
  have : IsProbabilityMeasure (μ.tilted E₀) := isProbabilityMeasure_tilted hEi
  let A (x : E) : K → ℝ := Real.sqrt v • X x + Real.sqrt (1 - v) • Y
  have hA (k : K) : Measurable fun x => A x k := ((hXm k).const_mul _).add_const _
  have hS (w : K → ℝ) (p : E × ℝ) :
      Real.sqrt v * (X p.1 ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + c * p.2) =
        A p.1 ⬝ᵥ w + Real.sqrt (1 - v) * c * p.2 := by
    simp only [A, add_dotProduct, smul_dotProduct, smul_eq_mul]
    ring
  have hAA (x : E) : A x ⬝ᵥ A x + (Real.sqrt (1 - v) * c) ^ 2 ≤
      X x ⬝ᵥ X x + (Y ⬝ᵥ Y + c ^ 2) := by
    have h1 : A x ⬝ᵥ A x = v * (X x ⬝ᵥ X x) + (1 - v) * (Y ⬝ᵥ Y) := by
      simp only [A, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        horth x, dotProduct_comm Y (X x), mul_zero, add_zero, zero_add, ← mul_assoc,
        Real.mul_self_sqrt hv.1, Real.mul_self_sqrt (sub_nonneg.2 hv.2)]
    have h2 (a : K → ℝ) : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    rw [h1, mul_pow, Real.sq_sqrt (sub_nonneg.2 hv.2)]
    linarith only [mul_nonneg (sub_nonneg.2 hv.2) (h2 (X x)), mul_nonneg hv.1 (h2 Y),
      mul_nonneg hv.1 (sq_nonneg c)]
  have hexp (x : E) : Real.exp ((Fintype.card ι * D) ^ 2 *
      (A x ⬝ᵥ A x + (Real.sqrt (1 - v) * c) ^ 2) / 2) ≤
        Real.exp ((Fintype.card ι * D) ^ 2 * (X x ⬝ᵥ X x + (Y ⬝ᵥ Y + c ^ 2)) / 2) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hAA x) (sq_nonneg _)) two_pos.le)
  have hAm : Measurable fun x => Real.exp ((Fintype.card ι * D) ^ 2 *
      (A x ⬝ᵥ A x + (Real.sqrt (1 - v) * c) ^ 2) / 2) := by
    simp only [dotProduct]
    fun_prop
  have hI := hG.mono' hAm.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hexp x)
  have hnu (w : K → ℝ) : (μ.prod (gaussianReal 0 1)).tilted (fun p =>
      E₀ p.1 + u (A p.1 ⬝ᵥ w + Real.sqrt (1 - v) * c * p.2)) =
        ((μ.tilted E₀).prod (gaussianReal 0 1)).tilted fun p =>
          u (A p.1 ⬝ᵥ w + Real.sqrt (1 - v) * c * p.2) := by
    rw [← tilted_prod_comp_fst, tilted_tilted (hEi.comp_fst _)]
    rfl
  simp only [hS, hnu]
  refine (integral_integral_pi_tilted_comp_field_le hA _ hu hu0 hD hI hF0 hF).trans ?_
  exact mul_le_mul_of_nonneg_left (integral_mono hI hG hexp)
    (mul_nonneg (by positivity) (integral_nonneg hF0))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The replica averages of the distances of the overlaps from their centers. -/
theorem integral_pi_abs_overlap_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Measure E} [IsProbabilityMeasure G] {X : E → K → ℝ} {q ρ : ℝ}
    (h₁ : Integrable (fun x => |X x ⬝ᵥ X x - ρ|) G)
    (h₂ : Integrable (fun p : E × E => |X p.1 ⬝ᵥ X p.2 - q|) (G.prod G)) (a b : ι) :
    Integrable (fun σ : ι → E => |X (σ a) ⬝ᵥ X (σ b) - if a = b then ρ else q|)
        (Measure.pi fun _ : ι => G) ∧
      ∫ σ : ι → E, |X (σ a) ⬝ᵥ X (σ b) - if a = b then ρ else q| ∂(Measure.pi fun _ : ι => G) ≤
        (∫ x, |X x ⬝ᵥ X x - ρ| ∂G) + ∫ p : E × E, |X p.1 ⬝ᵥ X p.2 - q| ∂(G.prod G) := by
  have h1 : 0 ≤ ∫ x, |X x ⬝ᵥ X x - ρ| ∂G := integral_nonneg fun _ => abs_nonneg _
  have h2 : 0 ≤ ∫ p : E × E, |X p.1 ⬝ᵥ X p.2 - q| ∂(G.prod G) :=
    integral_nonneg fun _ => abs_nonneg _
  by_cases h : a = b
  · subst h
    have hm := measurePreserving_eval (fun _ : ι => G) a
    simp only [reduceIte]
    refine ⟨hm.integrable_comp_of_integrable h₁, ?_⟩
    rw [hm.integral_comp_of_aestronglyMeasurable (g := fun x => |X x ⬝ᵥ X x - ρ|)
      h₁.aestronglyMeasurable]
    linarith only [h2]
  · have hm := TauCeti.measurePreserving_eval_pair (fun _ : ι => G) h
    simp only [h, reduceIte]
    refine ⟨hm.integrable_comp_of_integrable h₂, ?_⟩
    rw [hm.integral_comp_of_aestronglyMeasurable (g := fun p : E × E => |X p.1 ⬝ᵥ X p.2 - q|)
      h₂.aestronglyMeasurable]
    linarith only [h1]

/-- **Decoupling of one Gaussian constraint: replica averages.** Let `G = μ.tilted E₀` be
quadratically confined, and let `u ≤ 0` have two bounded derivatives. For factors `ψ r` with two
bounded derivatives, the average of `∏ r, ψ r (X (x r) ⬝ᵥ w)` under the replicas of
`G.tilted (u (X x ⬝ᵥ w))`, averaged over the standard Gaussian vector `w`, differs from its value
for the field `Y ⬝ᵥ w + c ξ` by at most a constant times the mean distances of the overlaps from
`Y ⬝ᵥ Y + c²` and `Y ⬝ᵥ Y`. The constant contains an exponential moment of `X x ⬝ᵥ X x`. -/
theorem abs_integral_pi_tilted_field_sub_le {R : Type*} [Fintype R]
    {κ B₀ c₀ : ℝ} (hκ : 0 < κ) (hB₀ : 0 ≤ B₀) {E₀ : E → ℝ} (hE₀m : Measurable E₀)
    (hE₀_conf : ∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2) (hE₀_low : ∀ x, ‖x‖ ≤ 1 → -c₀ ≤ E₀ x)
    {X : E → K → ℝ} {Y : K → ℝ} (hXm : ∀ k, Measurable fun x => X x k)
    {L_X : ℝ} {n_X : ℕ} (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X)
    (horth : ∀ x, X x ⬝ᵥ Y = 0) (c : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (hu₂ : Differentiable ℝ (deriv u)) (hu0 : ∀ x, u x ≤ 0) {D D₁ D₂ : ℝ}
    (hD : ∀ s, -D * (1 + |s|) ≤ u s) (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂)
    {ψ : R → ℝ → ℝ} (hψ : ∀ r, Differentiable ℝ (ψ r)) (hψ₂ : ∀ r, Differentiable ℝ (deriv (ψ r)))
    {M₀ M₁ M₂ : ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀) (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁)
    (hM₂ : ∀ r x, |deriv (deriv (ψ r)) x| ≤ M₂)
    (hG : Integrable (fun x => Real.exp (((Fintype.card R + 2 : ℕ) * D) ^ 2 *
      (X x ⬝ᵥ X x + (Y ⬝ᵥ Y + c ^ 2)) / 2)) (μ.tilted E₀))
    (h₁ : Integrable (fun x => |X x ⬝ᵥ X x - (Y ⬝ᵥ Y + c ^ 2)|) (μ.tilted E₀))
    (h₂ : Integrable (fun p : E × E => |X p.1 ⬝ᵥ X p.2 - Y ⬝ᵥ Y|)
      ((μ.tilted E₀).prod (μ.tilted E₀))) :
    |(∫ w, ∫ σ : R → E × ℝ, ∏ r, ψ r (X (σ r).1 ⬝ᵥ w)
          ∂(Measure.pi fun _ : R => (μ.prod (gaussianReal 0 1)).tilted fun p =>
            E₀ p.1 + u (X p.1 ⬝ᵥ w)) ∂(Measure.pi fun _ : K => gaussianReal 0 1)) -
        ∫ w, ∫ σ : R → E × ℝ, ∏ r, ψ r (Y ⬝ᵥ w + c * (σ r).2)
          ∂(Measure.pi fun _ : R => (μ.prod (gaussianReal 0 1)).tilted fun p =>
            E₀ p.1 + u (Y ⬝ᵥ w + c * p.2)) ∂(Measure.pi fun _ : K => gaussianReal 0 1)| ≤
      ((Fintype.card R : ℝ) + 1) ^ 2 *
          (1 + |M₀| + |M₁| + |M₂| + |D₁| + |D₂|) ^ (Fintype.card R + 2) *
        ((Fintype.card R + 2 : ℕ) ^ 2 * (2 * Real.exp ((Fintype.card R + 2 : ℕ) * D) *
          ((∫ x, |X x ⬝ᵥ X x - (Y ⬝ᵥ Y + c ^ 2)| ∂(μ.tilted E₀)) +
            ∫ p : E × E, |X p.1 ⬝ᵥ X p.2 - Y ⬝ᵥ Y| ∂((μ.tilted E₀).prod (μ.tilted E₀))) *
          ∫ x, Real.exp (((Fintype.card R + 2 : ℕ) * D) ^ 2 *
            (X x ⬝ᵥ X x + (Y ⬝ᵥ Y + c ^ 2)) / 2) ∂(μ.tilted E₀))) := by
  classical
  have : IsProbabilityMeasure (μ.tilted E₀) := isProbabilityMeasure_tilted_of_confining μ hκ hE₀m
    (A := 0) (B := B₀) fun x => by simpa only [zero_add] using hE₀_conf x
  have hum := hu.continuous.measurable
  have hcard : Fintype.card (Option (Option R)) = Fintype.card R + 2 := by
    simp only [Fintype.card_option]
  have hmom (deg : ℕ) : Integrable (fun _ : Unit => (1 + B₀ + c₀) ^ deg) (Measure.dirac ()) :=
    integrable_const _
  have hcont := continuousOn_integral_integral_pi_tilted_prod_gaussianReal_sqrt (R := R) μ
    (Measure.dirac ()) hκ (fun _ => hB₀) hmom (E₀ := fun _ => E₀) (hE₀m.comp measurable_snd)
    (fun _ => hE₀_conf) (fun _ => hE₀_low) X Y hXm hXb c hu hu0 hD₁ ψ (fun r => (hψ r).continuous)
    hM₀ (f := fun _ => 1) measurable_const (C_f := 1) (m_f := 0) (by simp)
  have hder (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) :=
    exists_hasDerivAt_integral_integral_pi_tilted_prod_gaussianReal_sqrt_abs_le (R := R) μ
    (Measure.dirac ()) hκ (fun _ => hB₀) hmom (E₀ := fun _ => E₀) (hE₀m.comp measurable_snd)
    (fun _ => hE₀_conf) (fun _ => hE₀_low) X Y hXm hXb horth c hu hu₂ hu0 hD₁ hD₂ ψ hψ hψ₂
    hM₀ hM₁ hM₂ (f := fun _ => 1) measurable_const (C_f := 1) (m_f := 0) (by simp) hv
  simp only [integral_dirac, one_mul, abs_one] at hcont hder
  set T : ℝ := 2 * Real.exp ((Fintype.card R + 2 : ℕ) * D) *
    ((∫ x, |X x ⬝ᵥ X x - (Y ⬝ᵥ Y + c ^ 2)| ∂(μ.tilted E₀)) +
      ∫ p : E × E, |X p.1 ⬝ᵥ X p.2 - Y ⬝ᵥ Y| ∂((μ.tilted E₀).prod (μ.tilted E₀))) *
    ∫ x, Real.exp (((Fintype.card R + 2 : ℕ) * D) ^ 2 *
      (X x ⬝ᵥ X x + (Y ⬝ᵥ Y + c ^ 2)) / 2) ∂(μ.tilted E₀)
  have key := abs_sub_le_of_forall_Ioo_exists_hasDerivAt
    (C := ((Fintype.card R : ℝ) + 1) ^ 2 *
      (1 + |M₀| + |M₁| + |M₂| + |D₁| + |D₂|) ^ (Fintype.card R + 2) *
        ∑ _ : Option (Option R), ∑ _ : Option (Option R), T) hcont fun v hv => by
    obtain ⟨d, hd, hdle⟩ := hder v hv
    refine ⟨d, hd, hdle.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      Finset.sum_le_sum fun b _ => ?_) (by positivity))⟩
    obtain ⟨hi, hle⟩ := integral_pi_abs_overlap_sub_le h₁ h₂ a b
    have h := integral_integral_pi_tilted_sqrt_path_le μ hκ hE₀m hE₀_conf hXm horth c hum hu0 hD
      (ι := Option (Option R)) (by rw [hcard]; exact hG) (fun σ => abs_nonneg _) hi
      (Ioo_subset_Icc_self hv)
    rw [hcard] at h
    have hif : (Y ⬝ᵥ Y + if a = b then c ^ 2 else 0) =
        if a = b then Y ⬝ᵥ Y + c ^ 2 else Y ⬝ᵥ Y := by split <;> simp
    rw [hif]
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity))
      (integral_nonneg fun _ => (Real.exp_pos _).le))
  have hsum : ∑ _ : Option (Option R), ∑ _ : Option (Option R), T =
      ((Fintype.card R + 2 : ℕ) : ℝ) ^ 2 * T := by
    simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    ring
  rw [hsum] at key
  simpa only [Real.sqrt_one, sub_self, Real.sqrt_zero, zero_mul, add_zero, one_mul, sub_zero,
    zero_add] using key

/-- **Adding one Gaussian constraint, for a general observable.** Let `F` be an observable of the
replicas. After the change of density `exp (u (X x ⬝ᵥ w))`, averaged over `w`, the replica average
of `F` changes by at most a constant times the averages of `|F|` against the distances of the
overlaps from `Y ⬝ᵥ Y + c²` and `Y ⬝ᵥ Y`. If `F` is itself such a distance, then the change is of
second order. -/
theorem abs_integral_pi_tilted_field_sub_self_le {R : Type*} [Fintype R] [DecidableEq R]
    {κ B₀ c₀ : ℝ} (hκ : 0 < κ) (hB₀ : 0 ≤ B₀) {E₀ : E → ℝ} (hE₀m : Measurable E₀)
    (hE₀_conf : ∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2) (hE₀_low : ∀ x, ‖x‖ ≤ 1 → -c₀ ≤ E₀ x)
    {X : E → K → ℝ} {Y : K → ℝ} (hXm : ∀ k, Measurable fun x => X x k)
    {L_X : ℝ} {n_X : ℕ} (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X)
    (horth : ∀ x, X x ⬝ᵥ Y = 0) (c : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (hu₂ : Differentiable ℝ (deriv u)) (hu0 : ∀ x, u x ≤ 0) {D D₁ D₂ : ℝ}
    (hD : ∀ s, -D * (1 + |s|) ≤ u s) (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂)
    {F : (R → E) → ℝ} (hFm : Measurable F) {C : ℝ} {m : ℕ}
    (hFb : ∀ σ, |F σ| ≤ C * ∏ r, (1 + ‖σ r‖) ^ m)
    (hG : Integrable (fun x => Real.exp (((Fintype.card R + 2 : ℕ) * D) ^ 2 *
      (X x ⬝ᵥ X x + (Y ⬝ᵥ Y + c ^ 2)) / 2)) (μ.tilted E₀))
    (hi : ∀ a b : Option (Option R), Integrable (fun σ : Option (Option R) → E =>
      |F fun r => σ (some (some r))| *
        |X (σ a) ⬝ᵥ X (σ b) - (Y ⬝ᵥ Y + if a = b then c ^ 2 else 0)|)
      (Measure.pi fun _ : Option (Option R) => μ.tilted E₀)) :
    |(∫ w, ∫ σ : R → E × ℝ, F (fun r => (σ r).1)
          ∂(Measure.pi fun _ : R => (μ.prod (gaussianReal 0 1)).tilted fun p =>
            E₀ p.1 + u (X p.1 ⬝ᵥ w)) ∂(Measure.pi fun _ : K => gaussianReal 0 1)) -
        ∫ σ, F σ ∂(Measure.pi fun _ : R => μ.tilted E₀)| ≤
      ((Fintype.card R : ℝ) + 1) ^ 2 * (2 + |D₁| + |D₂|) ^ (Fintype.card R + 2) *
        ∑ a : Option (Option R), ∑ b : Option (Option R),
          2 * Real.exp ((Fintype.card R + 2 : ℕ) * D) *
            (∫ σ : Option (Option R) → E, |F fun r => σ (some (some r))| *
              |X (σ a) ⬝ᵥ X (σ b) - (Y ⬝ᵥ Y + if a = b then c ^ 2 else 0)|
                ∂(Measure.pi fun _ : Option (Option R) => μ.tilted E₀)) *
            ∫ x, Real.exp (((Fintype.card R + 2 : ℕ) * D) ^ 2 *
              (X x ⬝ᵥ X x + (Y ⬝ᵥ Y + c ^ 2)) / 2) ∂(μ.tilted E₀) := by
  have hprob : IsProbabilityMeasure (μ.tilted E₀) := isProbabilityMeasure_tilted_of_confining μ hκ
    hE₀m (A := 0) (B := B₀) fun x => by simpa only [zero_add] using hE₀_conf x
  have hum := hu.continuous.measurable
  have hcard : Fintype.card (Option (Option R)) = Fintype.card R + 2 := by
    simp only [Fintype.card_option]
  have hmom (deg : ℕ) : Integrable (fun _ : Unit => (1 + B₀ + c₀) ^ deg) (Measure.dirac ()) :=
    integrable_const _
  have hcont := continuousOn_integral_integral_pi_tilted_prod_gaussianReal_sqrt (R := R) μ
    (Measure.dirac ()) hκ (fun _ => hB₀) hmom (E₀ := fun _ => E₀) (hE₀m.comp measurable_snd)
    (fun _ => hE₀_conf) (fun _ => hE₀_low) X Y hXm hXb c hu hu0 hD₁ (fun _ _ => 1)
    (fun _ => continuous_const) (M₀ := 1) (by simp) hFm hFb
  have hder (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) :=
    exists_hasDerivAt_integral_integral_pi_tilted_prod_gaussianReal_sqrt_abs_le (R := R) μ
    (Measure.dirac ()) hκ (fun _ => hB₀) hmom (E₀ := fun _ => E₀) (hE₀m.comp measurable_snd)
    (fun _ => hE₀_conf) (fun _ => hE₀_low) X Y hXm hXb horth c hu hu₂ hu0 hD₁ hD₂ (fun _ _ => 1)
    (fun _ => differentiable_const _) (fun _ => by simp) (M₀ := 1) (M₁ := 0) (M₂ := 0)
    (by simp) (by simp) (by simp) hFm hFb hv
  simp only [integral_dirac, Finset.prod_const_one, mul_one, abs_one, abs_zero, add_zero]
    at hcont hder
  let T (a b : Option (Option R)) : ℝ := 2 * Real.exp ((Fintype.card R + 2 : ℕ) * D) *
    (∫ σ : Option (Option R) → E, |F fun r => σ (some (some r))| *
      |X (σ a) ⬝ᵥ X (σ b) - (Y ⬝ᵥ Y + if a = b then c ^ 2 else 0)|
        ∂(Measure.pi fun _ : Option (Option R) => μ.tilted E₀)) *
    ∫ x, Real.exp (((Fintype.card R + 2 : ℕ) * D) ^ 2 *
      (X x ⬝ᵥ X x + (Y ⬝ᵥ Y + c ^ 2)) / 2) ∂(μ.tilted E₀)
  have key := abs_sub_le_of_forall_Ioo_exists_hasDerivAt
    (C := ((Fintype.card R : ℝ) + 1) ^ 2 * (1 + 1 + |D₁| + |D₂|) ^ (Fintype.card R + 2) *
      ∑ a, ∑ b, T a b) hcont fun v hv => by
    obtain ⟨d, hd, hdle⟩ := hder v hv
    refine ⟨d, hd, hdle.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      Finset.sum_le_sum fun b _ => ?_) (by positivity))⟩
    have h := integral_integral_pi_tilted_sqrt_path_le μ hκ hE₀m hE₀_conf hXm horth c hum hu0 hD
      (ι := Option (Option R)) (by rw [hcard]; exact hG)
      (fun σ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hi a b) (Ioo_subset_Icc_self hv)
    rw [hcard] at h
    exact h
  have hzero (w : K → ℝ) : ∫ σ : R → E × ℝ, F (fun r => (σ r).1)
      ∂(Measure.pi fun _ : R => (μ.prod (gaussianReal 0 1)).tilted fun p =>
        E₀ p.1 + u (Y ⬝ᵥ w + c * p.2)) = ∫ σ, F σ ∂(Measure.pi fun _ : R => μ.tilted E₀) := by
    have : IsProbabilityMeasure ((gaussianReal 0 1).tilted fun ξ => u (Y ⬝ᵥ w + c * ξ)) :=
      isProbabilityMeasure_tilted (integrable_exp_comp_add_gaussianReal hum hu0 _ _)
    rw [← Measure.prod_tilted (μ := μ) (ν := gaussianReal 0 1) (f := E₀)
      (g := fun ξ => u (Y ⬝ᵥ w + c * ξ))]
    exact (measurePreserving_pi (fun _ : R => (μ.tilted E₀).prod
      ((gaussianReal 0 1).tilted fun ξ => u (Y ⬝ᵥ w + c * ξ))) (fun _ => μ.tilted E₀)
        fun _ => measurePreserving_fst).integral_comp_of_aestronglyMeasurable
          hFm.aestronglyMeasurable
  simp only [Real.sqrt_one, sub_self, Real.sqrt_zero, zero_mul, add_zero, one_mul, sub_zero,
    zero_add, hzero, integral_const, probReal_univ, one_smul] at key
  rwa [one_add_one_eq_two] at key

/-- The replica average along the square-root path of the product of an observable `F` of the base
configurations with a function bounded by `L`. -/
theorem abs_integral_integral_pi_tilted_sqrt_path_mul_le {ι : Type*} [Fintype ι]
    {κ B₀ c₀ : ℝ} (hκ : 0 < κ) (hB₀ : 0 ≤ B₀) {E₀ : E → ℝ} (hE₀m : Measurable E₀)
    (hE₀_conf : ∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2) (hE₀_low : ∀ x, ‖x‖ ≤ 1 → -c₀ ≤ E₀ x)
    {X : E → K → ℝ} {Y : K → ℝ} (hXm : ∀ k, Measurable fun x => X x k)
    {L_X : ℝ} {n_X : ℕ} (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X)
    (horth : ∀ x, X x ⬝ᵥ Y = 0) (c : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (hu0 : ∀ x, u x ≤ 0) {D D₁ : ℝ} (hD : ∀ s, -D * (1 + |s|) ≤ u s)
    (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (hG : Integrable (fun x => Real.exp ((Fintype.card ι * D) ^ 2 *
      (X x ⬝ᵥ X x + (Y ⬝ᵥ Y + c ^ 2)) / 2)) (μ.tilted E₀))
    {F : (ι → E) → ℝ} (hFm : Measurable F) {C : ℝ} {m : ℕ}
    (hFb : ∀ σ, |F σ| ≤ C * ∏ i, (1 + ‖σ i‖) ^ m) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
    {Φ : (K → ℝ) → (ι → E × ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L) (hΦ : ∀ w σ, |Φ w σ| ≤ L) :
    |∫ w, ∫ σ : ι → E × ℝ, F (fun i => (σ i).1) * Φ w σ
        ∂(Measure.pi fun _ : ι => (μ.prod (gaussianReal 0 1)).tilted fun p =>
          E₀ p.1 + u (Real.sqrt v * (X p.1 ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + c * p.2)))
        ∂(Measure.pi fun _ : K => gaussianReal 0 1)| ≤
      L * (2 * Real.exp (Fintype.card ι * D) *
        (∫ σ, |F σ| ∂(Measure.pi fun _ : ι => μ.tilted E₀)) *
        ∫ x, Real.exp ((Fintype.card ι * D) ^ 2 * (X x ⬝ᵥ X x + (Y ⬝ᵥ Y + c ^ 2)) / 2)
          ∂(μ.tilted E₀)) := by
  have hmom (deg : ℕ) : Integrable (fun _ : Unit => (1 + B₀ + c₀) ^ deg) (Measure.dirac ()) :=
    integrable_const _
  have hfst : Measurable fun σ : ι → E × ℝ => fun i => (σ i).1 := by fun_prop
  have hbd (σ : ι → E × ℝ) : |F fun i => (σ i).1| ≤ |C| * ∏ i, (1 + ‖σ i‖) ^ m :=
    abs_comp_le_prod_of_injective hFb norm_fst_le Function.injective_id σ
  have hi := integrable_prod_pi_tilted_prod_gaussianReal_sqrt (ι := ι) μ
    (Measure.dirac ()) hκ (fun _ => hB₀) hmom (E₀ := fun _ => E₀) (hE₀m.comp measurable_snd)
    (fun _ => hE₀_conf) (fun _ => hE₀_low) X Y hXm hXb c hu hu0 hD₁ hv.1 hv.2
    (G := fun _ σ => |F fun i => (σ i).1|) ((hFm.comp hfst).norm.comp measurable_snd)
    (C_G := |C|) (m := m) fun _ σ => by rw [abs_abs]; exact hbd σ
  obtain ⟨_, hi'⟩ := hi.prod_right_ae.exists
  have hFi : Integrable (fun σ => |F σ|) (Measure.pi fun _ : ι => μ.tilted E₀) :=
    (integrable_pi_tilted_of_confining hκ hE₀m.aestronglyMeasurable (A := 0) (B := B₀)
      (fun x => by simpa only [zero_add] using hE₀_conf x) hFm.aestronglyMeasurable
      (fun σ => (Real.norm_eq_abs _).trans_le (hFb σ))).abs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (integral_integral_pi_tilted_sqrt_path_le μ hκ
    hE₀m hE₀_conf hXm horth c hu.continuous.measurable hu0 hD hG (fun _ => abs_nonneg _) hFi hv) hL)
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi'.const_mul L) (ae_of_all _ fun w => ?_)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ?_ (ae_of_all _ fun σ => ?_)
  · have hS (p : E × ℝ) :
        Real.sqrt v * (X p.1 ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + c * p.2) =
          (Real.sqrt v • X p.1 + Real.sqrt (1 - v) • Y) ⬝ᵥ w + Real.sqrt (1 - v) * c * p.2 := by
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
      ring
    simp only [hS]
    exact (integrable_pi_tilted_prod_gaussianReal_of_poly μ hκ hB₀ hE₀m hE₀_conf
      (fun x => Real.sqrt v • X x + Real.sqrt (1 - v) • Y)
      (fun k => ((hXm k).const_mul _).add_const _) (Real.sqrt (1 - v) * c) hu hu0 w
      (fun σ => |F fun i => (σ i).1|) (hFm.comp hfst).norm (C := |C|) (m := m)
      fun σ => by rw [abs_abs]; exact hbd σ).const_mul L
  · rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hΦ w σ) (abs_nonneg _)

/-- If an exponential with the variance factor `b²` is integrable, so is the one with the smaller
factor `a²`, and its integral is not larger. -/
private theorem integrable_exp_sq_mul_and_integral_le {A : Type*} [MeasurableSpace A]
    {P : Measure A} {f : A → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (h : Integrable (fun x => Real.exp (b ^ 2 * f x / 2)) P) :
    Integrable (fun x => Real.exp (a ^ 2 * f x / 2)) P ∧
      ∫ x, Real.exp (a ^ 2 * f x / 2) ∂P ≤ ∫ x, Real.exp (b ^ 2 * f x / 2) ∂P := by
  have hle (x : A) : Real.exp (a ^ 2 * f x / 2) ≤ Real.exp (b ^ 2 * f x / 2) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab 2) (hf0 x)) two_pos.le)
  have hi : Integrable (fun x => Real.exp (a ^ 2 * f x / 2)) P :=
    h.mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hle x)
  exact ⟨hi, integral_mono hi h hle⟩

/-- The error of the self-overlap in the derivative along the square-root path. -/
private theorem abs_integral_sqrt_path_self_overlap_le
    {κ B₀ c₀ : ℝ} (hκ : 0 < κ) (hB₀ : 0 ≤ B₀) {E₀ : E → ℝ} (hE₀m : Measurable E₀)
    (hE₀_conf : ∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2) (hE₀_low : ∀ x, ‖x‖ ≤ 1 → -c₀ ≤ E₀ x)
    {X : E → K → ℝ} {Y : K → ℝ} (hXm : ∀ k, Measurable fun x => X x k)
    {L_X : ℝ} {n_X : ℕ} (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X)
    (horth : ∀ x, X x ⬝ᵥ Y = 0) (c : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (hu0 : ∀ x, u x ≤ 0) {D D₁ : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ s, -D * (1 + |s|) ≤ u s) (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (hG : Integrable (fun x => Real.exp ((2 * D) ^ 2 *
      (X x ⬝ᵥ X x + (Y ⬝ᵥ Y + c ^ 2)) / 2)) (μ.tilted E₀)) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
    {Φ : (K → ℝ) → E × ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hΦ : ∀ w p, |Φ w p| ≤ L) :
    |∫ w, ∫ p, (X p.1 ⬝ᵥ X p.1 - (Y ⬝ᵥ Y + c ^ 2)) * Φ w p
        ∂((μ.prod (gaussianReal 0 1)).tilted fun p =>
          E₀ p.1 + u (Real.sqrt v * (X p.1 ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + c * p.2)))
        ∂(Measure.pi fun _ : K => gaussianReal 0 1)| ≤
      L * (2 * Real.exp (2 * D) * (∫ x, |X x ⬝ᵥ X x - (Y ⬝ᵥ Y + c ^ 2)| ∂(μ.tilted E₀)) *
        ∫ x, Real.exp ((2 * D) ^ 2 * (X x ⬝ᵥ X x + (Y ⬝ᵥ Y + c ^ 2)) / 2) ∂(μ.tilted E₀)) := by
  have hXd : Measurable fun x : E => X x ⬝ᵥ X x := by
    simp only [dotProduct]
    fun_prop
  have h1D : (Fintype.card Unit : ℝ) * D ≤ 2 * D := by
    rw [Fintype.card_unit, Nat.cast_one, one_mul]
    linarith only [hD0]
  obtain ⟨hG₁, hJ₁⟩ := integrable_exp_sq_mul_and_integral_le (P := μ.tilted E₀)
    (hXd.add_const (Y ⬝ᵥ Y + c ^ 2))
    (fun x => add_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      (add_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (sq_nonneg c)))
    (by positivity) h1D hG
  let Q : ℝ := (∑ _k : K, |L_X| ^ 2) + (∑ k : K, Y k ^ 2) + c ^ 2
  have e₁ := abs_integral_integral_pi_tilted_sqrt_path_mul_le (ι := Unit) μ hκ hB₀ hE₀m
    hE₀_conf hE₀_low hXm hXb horth c hu hu0 hD hD₁ hG₁
    (F := fun σ => X (σ ()) ⬝ᵥ X (σ ()) - (Y ⬝ᵥ Y + c ^ 2)) (by fun_prop)
    (C := Q + c ^ 2) (m := n_X + n_X) (fun σ => by
      have h1 := abs_dotProduct_sub_dotProduct_le_of_abs_le_pow (Y := Y) hXb c (σ ()) (σ ())
      have h2 : (1 : ℝ) ≤ (1 + ‖σ ()‖) ^ (n_X + n_X) :=
        one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
      have h3 := abs_sub (X (σ ()) ⬝ᵥ X (σ ()) - Y ⬝ᵥ Y) (c ^ 2)
      rw [abs_of_nonneg (sq_nonneg c), sub_sub] at h3
      rw [Finset.univ_unique, Finset.prod_singleton, PUnit.default_eq_unit]
      have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg c)
      rw [mul_assoc, ← pow_add] at h1
      linarith only [h1, h3, h4]) hv (Φ := fun w σ => Φ w (σ ())) hL fun w σ => hΦ w _
  have i₁ := integral_pi_unique (ι := Unit) (μ.tilted E₀)
    fun x => |X x ⬝ᵥ X x - (Y ⬝ᵥ Y + c ^ 2)|
  have i₂ (w : K → ℝ) := integral_pi_unique (ι := Unit)
    ((μ.prod (gaussianReal 0 1)).tilted fun p => E₀ p.1 +
      u (Real.sqrt v * (X p.1 ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + c * p.2)))
    fun p : E × ℝ => (X p.1 ⬝ᵥ X p.1 - (Y ⬝ᵥ Y + c ^ 2)) * Φ w p
  simp only [PUnit.default_eq_unit] at i₁ i₂
  simp only [i₁, i₂] at e₁
  refine e₁.trans (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1D) two_pos.le)
      (integral_nonneg fun _ => abs_nonneg _)) hJ₁
        (integral_nonneg fun _ => (Real.exp_pos _).le) ?_) hL)
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _)

/-- The error of the overlap of two replicas in the derivative along the square-root path. -/
private theorem abs_integral_sqrt_path_pair_overlap_le
    {κ B₀ c₀ : ℝ} (hκ : 0 < κ) (hB₀ : 0 ≤ B₀) {E₀ : E → ℝ} (hE₀m : Measurable E₀)
    (hE₀_conf : ∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2) (hE₀_low : ∀ x, ‖x‖ ≤ 1 → -c₀ ≤ E₀ x)
    {X : E → K → ℝ} {Y : K → ℝ} (hXm : ∀ k, Measurable fun x => X x k)
    {L_X : ℝ} {n_X : ℕ} (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X)
    (horth : ∀ x, X x ⬝ᵥ Y = 0) (c : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (hu0 : ∀ x, u x ≤ 0) {D D₁ : ℝ}
    (hD : ∀ s, -D * (1 + |s|) ≤ u s) (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (hG : Integrable (fun x => Real.exp ((2 * D) ^ 2 *
      (X x ⬝ᵥ X x + (Y ⬝ᵥ Y + c ^ 2)) / 2)) (μ.tilted E₀))
    (h₂ : Integrable (fun p : E × E => |X p.1 ⬝ᵥ X p.2 - Y ⬝ᵥ Y|)
      ((μ.tilted E₀).prod (μ.tilted E₀))) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
    {Φ : (K → ℝ) → (Fin 2 → E × ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L) (hΦ : ∀ w σ, |Φ w σ| ≤ L) :
    |∫ w, ∫ σ : Fin 2 → E × ℝ, (X (σ 0).1 ⬝ᵥ X (σ 1).1 - Y ⬝ᵥ Y) * Φ w σ
        ∂(Measure.pi fun _ : Fin 2 => (μ.prod (gaussianReal 0 1)).tilted fun p =>
          E₀ p.1 + u (Real.sqrt v * (X p.1 ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + c * p.2)))
        ∂(Measure.pi fun _ : K => gaussianReal 0 1)| ≤
      L * (2 * Real.exp (2 * D) *
        (∫ p : E × E, |X p.1 ⬝ᵥ X p.2 - Y ⬝ᵥ Y| ∂((μ.tilted E₀).prod (μ.tilted E₀))) *
        ∫ x, Real.exp ((2 * D) ^ 2 * (X x ⬝ᵥ X x + (Y ⬝ᵥ Y + c ^ 2)) / 2) ∂(μ.tilted E₀)) := by
  have : IsProbabilityMeasure (μ.tilted E₀) := isProbabilityMeasure_tilted_of_confining μ hκ hE₀m
    (A := 0) (B := B₀) fun x => by simpa only [zero_add] using hE₀_conf x
  have e₂ := abs_integral_integral_pi_tilted_sqrt_path_mul_le (ι := Fin 2) μ hκ hB₀ hE₀m
    hE₀_conf hE₀_low hXm hXb horth c hu hu0 hD hD₁ (by simpa using hG)
    (F := fun σ => X (σ 0) ⬝ᵥ X (σ 1) - Y ⬝ᵥ Y) (by simp only [dotProduct]; fun_prop)
    (C := (∑ _k : K, |L_X| ^ 2) + (∑ k : K, Y k ^ 2) + c ^ 2) (m := n_X) (fun σ => by
      rw [Fin.prod_univ_two, ← mul_assoc]
      exact abs_dotProduct_sub_dotProduct_le_of_abs_le_pow (Y := Y) hXb c (σ 0) (σ 1)) hv hL hΦ
  rwa [(TauCeti.measurePreserving_eval_pair (fun _ : Fin 2 => μ.tilted E₀)
    (zero_ne_one : (0 : Fin 2) ≠ 1)).integral_comp_of_aestronglyMeasurable
      (g := fun p : E × E => |X p.1 ⬝ᵥ X p.2 - Y ⬝ᵥ Y|) h₂.aestronglyMeasurable,
    Fintype.card_fin, Nat.cast_ofNat] at e₂

/-- Half of the difference of two errors with the weights `L ≥ L'`. -/
private theorem abs_half_mul_sub_le {A B L L' a I₁ I₂ J : ℝ} (hL' : 0 ≤ L') (hL : L' ≤ L)
    (ha : 0 ≤ a) (hI₁ : 0 ≤ I₁) (hI₂ : 0 ≤ I₂) (hJ : 0 ≤ J) (hA : |A| ≤ L * (a * I₁ * J))
    (hB : |B| ≤ L' * (a * I₂ * J)) : |1 / 2 * (A - B)| ≤ L * (a * (I₁ + I₂) * J) := by
  have h1 := mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ a * I₂ * J)
  have h2 : 0 ≤ L * (a * I₁ * J) := mul_nonneg (hL'.trans hL) (by positivity)
  have h3 : 0 ≤ L * (a * I₂ * J) := mul_nonneg (hL'.trans hL) (by positivity)
  rw [abs_mul, abs_of_pos one_half_pos]
  linarith only [h1, h2, h3, abs_sub A B, hA, hB]

/-- **Decoupling of one Gaussian constraint: the partition function.** In the setting of
`abs_integral_pi_tilted_field_sub_le`, the expected logarithm of `G(exp (u (X x ⬝ᵥ w)))` differs
from the expected logarithm of `𝔼_ξ exp (u (Y ⬝ᵥ w + c ξ))` by at most a constant times the mean
distances of the overlaps from their centers. -/
theorem abs_integral_log_integral_exp_field_sub_le
    {κ B₀ c₀ : ℝ} (hκ : 0 < κ) (hB₀ : 0 ≤ B₀) {E₀ : E → ℝ} (hE₀m : Measurable E₀)
    (hE₀_conf : ∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2) (hE₀_low : ∀ x, ‖x‖ ≤ 1 → -c₀ ≤ E₀ x)
    {X : E → K → ℝ} {Y : K → ℝ} (hXm : ∀ k, Measurable fun x => X x k)
    {L_X : ℝ} {n_X : ℕ} (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X)
    (horth : ∀ x, X x ⬝ᵥ Y = 0) (c : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (hu₂ : Differentiable ℝ (deriv u)) (hu0 : ∀ x, u x ≤ 0) {D D₁ D₂ : ℝ}
    (hD : ∀ s, -D * (1 + |s|) ≤ u s) (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂)
    (hG : Integrable (fun x => Real.exp ((2 * D) ^ 2 *
      (X x ⬝ᵥ X x + (Y ⬝ᵥ Y + c ^ 2)) / 2)) (μ.tilted E₀))
    (h₂ : Integrable (fun p : E × E => |X p.1 ⬝ᵥ X p.2 - Y ⬝ᵥ Y|)
      ((μ.tilted E₀).prod (μ.tilted E₀))) :
    |(∫ w, Real.log (∫ x, Real.exp (u (X x ⬝ᵥ w)) ∂(μ.tilted E₀))
          ∂(Measure.pi fun _ : K => gaussianReal 0 1)) -
        ∫ w, Real.log (∫ ξ, Real.exp (u (Y ⬝ᵥ w + c * ξ)) ∂(gaussianReal 0 1))
          ∂(Measure.pi fun _ : K => gaussianReal 0 1)| ≤
      (D₂ + D₁ ^ 2) * (2 * Real.exp (2 * D) *
          ((∫ x, |X x ⬝ᵥ X x - (Y ⬝ᵥ Y + c ^ 2)| ∂(μ.tilted E₀)) +
            ∫ p : E × E, |X p.1 ⬝ᵥ X p.2 - Y ⬝ᵥ Y| ∂((μ.tilted E₀).prod (μ.tilted E₀))) *
          ∫ x, Real.exp ((2 * D) ^ 2 *
            (X x ⬝ᵥ X x + (Y ⬝ᵥ Y + c ^ 2)) / 2) ∂(μ.tilted E₀)) := by
  have : IsProbabilityMeasure (μ.tilted E₀) := isProbabilityMeasure_tilted_of_confining μ hκ hE₀m
    (A := 0) (B := B₀) fun x => by simpa only [zero_add] using hE₀_conf x
  have hD0 : 0 ≤ D := by
    have h1 := hD 0
    rw [abs_zero, add_zero, mul_one] at h1
    linarith only [h1, hu0 0]
  have hmom (deg : ℕ) : Integrable (fun _ : Unit => (1 + B₀ + c₀) ^ deg) (Measure.dirac ()) :=
    integrable_const _
  obtain ⟨hcont, hder⟩ := hasDerivAt_and_continuousOn_log_integral_exp_tilted_prod_gaussianReal_sqrt
    μ (P₀ := Measure.dirac ()) hκ (fun _ => hB₀) hmom (E₀ := fun _ => E₀)
    (hE₀m.comp measurable_snd) (fun _ => hE₀_conf) (fun _ => hE₀_low) X Y hXm hXb horth c hu hu₂
    hu0 hD₁ hD₂
  simp only [integral_dirac] at hcont hder
  have hD₂0 : 0 ≤ D₂ := (abs_nonneg _).trans (hD₂ 0)
  have key := abs_sub_le_of_forall_Ioo_exists_hasDerivAt hcont (C := (D₂ + D₁ ^ 2) *
      (2 * Real.exp (2 * D) * ((∫ x, |X x ⬝ᵥ X x - (Y ⬝ᵥ Y + c ^ 2)| ∂(μ.tilted E₀)) +
        ∫ p : E × E, |X p.1 ⬝ᵥ X p.2 - Y ⬝ᵥ Y| ∂((μ.tilted E₀).prod (μ.tilted E₀))) *
          ∫ x, Real.exp ((2 * D) ^ 2 * (X x ⬝ᵥ X x + (Y ⬝ᵥ Y + c ^ 2)) / 2)
            ∂(μ.tilted E₀))) fun v hv => by
    refine ⟨_, hder v hv, abs_half_mul_sub_le (mul_self_nonneg D₁) (by linarith only [hD₂0])
      (by positivity) (integral_nonneg fun _ => abs_nonneg _)
      (integral_nonneg fun _ => abs_nonneg _) (integral_nonneg fun _ => (Real.exp_pos _).le) ?_ ?_⟩
    · exact abs_integral_sqrt_path_self_overlap_le μ hκ hB₀ hE₀m hE₀_conf hE₀_low hXm hXb horth c
        hu hu0 hD0 hD hD₁ hG (Ioo_subset_Icc_self hv) (by positivity) fun w p =>
          ProbabilityTheory.abs_deriv_deriv_add_sq_deriv_le hD₁ hD₂ _
    · refine le_of_eq_of_le ?_ (abs_integral_sqrt_path_pair_overlap_le μ hκ hB₀ hE₀m hE₀_conf
        hE₀_low hXm hXb horth c hu hu0 hD hD₁ hG h₂ (Ioo_subset_Icc_self hv)
        (Φ := fun w σ => deriv u (Real.sqrt v * (X (σ 0).1 ⬝ᵥ w) +
          Real.sqrt (1 - v) * (Y ⬝ᵥ w + c * (σ 0).2)) * deriv u (Real.sqrt v * (X (σ 1).1 ⬝ᵥ w) +
          Real.sqrt (1 - v) * (Y ⬝ᵥ w + c * (σ 1).2))) (mul_self_nonneg D₁)
        fun w σ => abs_mul_le_mul_of_abs_le (hD₁ _) (hD₁ _))
      simp only [mul_assoc]
  have hf (w : K → ℝ) := integral_prod_fun_fst_of_isProbabilityMeasure (μ.tilted E₀)
    (gaussianReal 0 1) fun x => Real.exp (u (X x ⬝ᵥ w))
  have hs (w : K → ℝ) := integral_prod_fun_snd_of_isProbabilityMeasure (μ.tilted E₀)
    (gaussianReal 0 1) fun ξ => Real.exp (u (Y ⬝ᵥ w + c * ξ))
  simpa only [Real.sqrt_one, sub_self, Real.sqrt_zero, zero_mul, add_zero, one_mul, sub_zero,
    zero_add, hf, hs] using key

end MeasureTheory

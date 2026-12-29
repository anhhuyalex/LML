/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.ConcaveEnergyUniversality
public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.Analysis.Convex.SmoothCutoff
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.DensityBounds
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.ExpSq
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ProductReferenceFactorReplacement
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ProductReferencePartitionConcentration
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import TauCeti.Probability.Moments.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AddConst
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IndependentFactorReplacement
import LeanMachineLearning.ForMathlib.Probability.Moments.BoundedPartDecomposition

/-!
# Universality of the Gaussian measure of an intersection of random half-spaces

Let `σ` be a standard Gaussian vector with `n` coordinates, and let
`Z = P (∀ j, t j ≤ n ^ (-1/2) σ ⬝ᵥ x j | x)` for at most `α n` random rows `x j`, whose entries are
independent with mean `0`, variance `1` and third absolute moments at most `m`. This file shows that
the exponential rate of `Z` does not depend on the laws of the entries. A bound for `Z` for one
family of laws gives a bound of the mean of `log (max (exp (-β n)) Z)` for every other family. The
truncation at `exp (-β n)` is necessary: for discrete entries `Z` can be zero with positive
probability.

The indicators of the half-spaces are not smooth. So the proof replaces them by `exp (u j)` with a
smooth concave penalty `u j`, for which the mean free energy depends on the laws of the entries only
to the lower order `n ^ (1/2)`.

* For the lower bound, the penalties vanish on `[t j + δ, ∞)` and are very negative on
  `(-∞, t j]`. The return to the half-spaces uses the anti-concentration of the rows
  (`exists_forall_integral_log_max_sub_log_max_prod_pi_le_of_moments`).
* For the upper bound, the penalties vanish on `[t j, ∞)`, so that `Z` is at most the partition
  function of the penalties, for every value of the rows.

## Main results

* `ProbabilityTheory.integral_sq_log_integral_exp_penalty_le`: the second moment of the free energy
  of the penalties is of the order `n ^ 2`.
* `ProbabilityTheory.exists_forall_abs_integral_log_integral_exp_penalty_sub_le`: its mean depends
  on the laws of the entries only to the order `o(n)`.
* `ProbabilityTheory.exists_forall_le_integral_log_max_halfspaces_of_measureReal_le`: the transfer
  of a lower bound of `Z`.
* `ProbabilityTheory.exists_forall_integral_log_max_halfspaces_le_of_integral_log_le`: the transfer
  of an upper bound of the free energy of the penalties.
* `ProbabilityTheory.exists_forall_measureReal_abs_log_max_halfspaces_sub_integral_le_of_moments`
  and `..._le_exp_of_hasSubgaussianMGF`: the truncated logarithm is close to its mean, with a small
  error probability for three moments, and with an exponentially small one for sub-Gaussian entries.
-/

public section

open MeasureTheory Set
open scoped NNReal Matrix

namespace ProbabilityTheory

/-- The law of a standard Gaussian vector. -/
local notation "γ[" ι "]" => Measure.pi fun _ : ι => gaussianReal 0 1

section Penalty

variable {ι J : Type*} [Fintype ι] [Fintype J] {u : J → ℝ → ℝ} {L : ℝ}

/-- The mean absolute value of a linear form of a standard Gaussian vector. -/
private theorem integrable_abs_and_integral_abs_le (c : ℝ) (x : ι → ℝ) :
    Integrable (fun σ : ι → ℝ => |c * (σ ⬝ᵥ x)|) γ[ι] ∧
      ∫ σ, |c * (σ ⬝ᵥ x)| ∂γ[ι] ≤ |c| * √(x ⬝ᵥ x) := by
  have hm : Measurable fun σ : ι → ℝ => x ⬝ᵥ σ := measurable_const.dotProduct measurable_id
  have hlaw := map_dotProduct_pi_gaussianReal x
  have h2 : MemLp (fun σ : ι → ℝ => x ⬝ᵥ σ) 2 γ[ι] :=
    (memLp_map_measure_iff aestronglyMeasurable_id hm.aemeasurable).1
      (by rw [hlaw]; exact memLp_id_gaussianReal 2)
  have hsq : ∫ σ, (x ⬝ᵥ σ) ^ 2 ∂γ[ι] = x ⬝ᵥ x := by
    have h := integral_map (μ := γ[ι]) hm.aemeasurable (f := fun z : ℝ => z ^ 2)
      (by fun_prop)
    rw [← h, hlaw]
    have h3 := variance_id_gaussianReal (μ := 0) (v := (x ⬝ᵥ x).toNNReal)
    rw [variance_eq_sub (memLp_id_gaussianReal 2)] at h3
    have h4 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    simpa [integral_id_gaussianReal, h4] using h3
  simp only [abs_mul, dotProduct_comm _ x]
  refine ⟨(h2.integrable one_le_two).abs.const_mul _, ?_⟩
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (abs_nonneg c)
  exact (sq_integral_abs_le_integral_sq h2.integrable_sq).trans_eq hsq

/-- The Boltzmann factor of measurable nonpositive penalties is integrable. -/
private theorem integrable_exp_penalty (hu : ∀ j, Measurable (u j)) (hu0 : ∀ j y, u j y ≤ 0)
    (c : ℝ) (x : J → ι → ℝ) :
    Integrable (fun σ : ι → ℝ => Real.exp (∑ j, u j (c * (σ ⬝ᵥ x j)))) γ[ι] :=
  integrable_exp_of_ae_le (Finset.measurable_fun_sum _ fun j _ => (hu j).comp
    ((measurable_id.dotProduct measurable_const).const_mul c)).aemeasurable
    (.of_forall fun _ => Finset.sum_nonpos fun j _ => hu0 j _)

/-- The free energy of the penalties is measurable, nonpositive, and not smaller than the mean of
the penalties. -/
private theorem measurable_and_log_integral_exp_penalty_bounds (hu : ∀ j, Measurable (u j))
    (hu0 : ∀ j y, u j y ≤ 0) (hL : 0 ≤ L) (hgrow : ∀ j y, -L * (1 + |y|) ≤ u j y) (c : ℝ) :
    (Measurable fun x : J → ι → ℝ =>
        Real.log (∫ σ, Real.exp (∑ j, u j (c * (σ ⬝ᵥ x j))) ∂γ[ι])) ∧
      ∀ x : J → ι → ℝ, |Real.log (∫ σ, Real.exp (∑ j, u j (c * (σ ⬝ᵥ x j))) ∂γ[ι])| ≤
          L * ∑ j, (1 + |c| * √(x j ⬝ᵥ x j)) := by
  have hm : Measurable fun z : (J → ι → ℝ) × (ι → ℝ) => ∑ j, u j (c * (z.2 ⬝ᵥ z.1 j)) :=
    Finset.measurable_fun_sum _ fun j _ => (hu j).comp
      ((measurable_snd.dotProduct ((measurable_pi_apply j).comp measurable_fst)).const_mul c)
  refine ⟨hm.exp.stronglyMeasurable.integral_prod_right'.measurable.log, fun x => ?_⟩
  have hmx : Measurable fun σ : ι → ℝ => ∑ j, u j (c * (σ ⬝ᵥ x j)) := by
    fun_prop
  have hE0 (σ : ι → ℝ) : ∑ j, u j (c * (σ ⬝ᵥ x j)) ≤ 0 := Finset.sum_nonpos fun j _ => hu0 j _
  have hexp := integrable_exp_penalty hu hu0 c x
  have hpos := integral_exp_pos hexp
  have hint (j : J) := integrable_abs_and_integral_abs_le c (x j)
  have hG1 (j : J) : Integrable (fun σ : ι → ℝ => L * (1 + |c * (σ ⬝ᵥ x j)|)) γ[ι] :=
    ((integrable_const _).add (hint j).1).const_mul L
  have hG : Integrable (fun σ : ι → ℝ => ∑ j, L * (1 + |c * (σ ⬝ᵥ x j)|)) γ[ι] :=
    integrable_finsetSum _ fun j _ => hG1 j
  have hle (σ : ι → ℝ) : -∑ j, L * (1 + |c * (σ ⬝ᵥ x j)|) ≤ ∑ j, u j (c * (σ ⬝ᵥ x j)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ => by rw [← neg_mul]; exact hgrow j _
  have hE : Integrable (fun σ : ι → ℝ => ∑ j, u j (c * (σ ⬝ᵥ x j))) γ[ι] :=
    hG.mono' hmx.aestronglyMeasurable (.of_forall fun σ => by
      rw [Real.norm_eq_abs, abs_of_nonpos (hE0 σ)]; linarith [hle σ])
  have hjensen := TauCeti.exp_mul_integral_le_mgf (t := 1) hE (by simpa only [one_mul] using hexp)
  simp only [mgf, one_mul] at hjensen
  have hlow := (Real.le_log_iff_exp_le hpos).2 hjensen
  have hup : Real.log (∫ σ, Real.exp (∑ j, u j (c * (σ ⬝ᵥ x j))) ∂γ[ι]) ≤ 0 := by
    refine Real.log_nonpos hpos.le ((integral_mono hexp (integrable_const 1) fun σ =>
      Real.exp_le_one_iff.2 (hE0 σ)).trans_eq (by simp))
  rw [abs_of_nonpos hup]
  have h1 := integral_mono hG.neg hE hle
  have h2 : ∫ σ, ∑ j, L * (1 + |c * (σ ⬝ᵥ x j)|) ∂γ[ι] ≤ L * ∑ j, (1 + |c| * √(x j ⬝ᵥ x j)) := by
    rw [integral_finsetSum _ fun j _ => hG1 j, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [integral_const_mul, integral_const_add_of_isProbabilityMeasure _ _ _ (hint j).1]
    exact mul_le_mul_of_nonneg_left (add_le_add_right (hint j).2 _) hL
  simp only [Pi.neg_apply, integral_neg] at h1
  linarith

/-- The mean squared norm of a row with entries of second moment `1`. -/
private theorem integrable_dotProduct_self_and_integral_eq {μ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i, MemLp (fun x => x) 2 (μ i))
    (hμ2 : ∀ i, ∫ x, x ^ 2 ∂μ i = 1) :
    Integrable (fun y : ι → ℝ => y ⬝ᵥ y) (Measure.pi μ) ∧
      ∫ y, y ⬝ᵥ y ∂Measure.pi μ = Fintype.card ι := by
  have hi (i : ι) : Integrable (fun y : ι → ℝ => y i * y i) (Measure.pi μ) := by
    simpa only [sq] using integrable_comp_eval (μ := μ) (hμ i).integrable_sq
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  simp only [dotProduct]
  rw [integral_finsetSum _ fun i _ => hi i]
  simp only [← sq]
  rw [Finset.sum_congr rfl fun i _ => (integral_comp_eval (μ := μ)
    (hμ i).integrable_sq.aestronglyMeasurable).trans (hμ2 i)]
  simp

/-- **The second moment of the free energy of penalties.** Let the entries of the rows have second
moment `1`, and let the penalties satisfy `-L (1 + |y|) ≤ u j y ≤ 0`. Then the free energy of the
penalties is square-integrable, and its second moment is at most `(2 L |J|) ^ 2`. The entries need
not be centred. -/
theorem integral_sq_log_integral_exp_penalty_le [Nonempty ι] {μ : J → ι → Measure ℝ}
    [∀ j i, IsProbabilityMeasure (μ j i)] (hμ : ∀ j i, MemLp (fun x => x) 2 (μ j i))
    (hμ2 : ∀ j i, ∫ x, x ^ 2 ∂μ j i = 1) (hu : ∀ j, Measurable (u j)) (hu0 : ∀ j y, u j y ≤ 0)
    (hL : 0 ≤ L) (hgrow : ∀ j y, -L * (1 + |y|) ≤ u j y) :
    MemLp (fun x : J → ι → ℝ => Real.log (∫ σ, Real.exp
        (∑ j, u j ((√(Fintype.card ι))⁻¹ * (σ ⬝ᵥ x j))) ∂γ[ι])) 2
          (Measure.pi fun j => Measure.pi (μ j)) ∧
      ∫ x, Real.log (∫ σ, Real.exp (∑ j, u j ((√(Fintype.card ι))⁻¹ * (σ ⬝ᵥ x j))) ∂γ[ι]) ^ 2
        ∂(Measure.pi fun j => Measure.pi (μ j)) ≤ (2 * L * Fintype.card J) ^ 2 := by
  set c : ℝ := (√(Fintype.card ι))⁻¹ with hc
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hc2 : c ^ 2 * Fintype.card ι = 1 := by
    rw [hc, inv_pow, Real.sq_sqrt hn.le, inv_mul_cancel₀ hn.ne']
  obtain ⟨hm, hle⟩ := measurable_and_log_integral_exp_penalty_bounds (ι := ι) hu hu0 hL hgrow c
  have hrow (j : J) := integrable_dotProduct_self_and_integral_eq (hμ j) (hμ2 j)
  have hx (j : J) : Integrable (fun x : J → ι → ℝ => c ^ 2 * (x j ⬝ᵥ x j))
      (Measure.pi fun j => Measure.pi (μ j)) :=
    (integrable_comp_eval (μ := fun j => Measure.pi (μ j)) (hrow j).1).const_mul _
  have hx1 (j : J) : Integrable (fun x : J → ι → ℝ => 2 * (1 + c ^ 2 * (x j ⬝ᵥ x j)))
      (Measure.pi fun j => Measure.pi (μ j)) := ((integrable_const _).add (hx j)).const_mul 2
  have hB : Integrable (fun x : J → ι → ℝ => L ^ 2 * (Fintype.card J *
      ∑ j, 2 * (1 + c ^ 2 * (x j ⬝ᵥ x j)))) (Measure.pi fun j => Measure.pi (μ j)) :=
    ((integrable_finsetSum _ fun j _ => hx1 j).const_mul _).const_mul _
  have hsq (x : J → ι → ℝ) :
      Real.log (∫ σ, Real.exp (∑ j, u j (c * (σ ⬝ᵥ x j))) ∂γ[ι]) ^ 2 ≤
        L ^ 2 * (Fintype.card J * ∑ j, 2 * (1 + c ^ 2 * (x j ⬝ᵥ x j))) := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (hle x) 2).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq.trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _)))
        (sq_nonneg _)
    have h1 : (|c| * √(x j ⬝ᵥ x j)) ^ 2 = c ^ 2 * (x j ⬝ᵥ x j) := by
      have h2 : 0 ≤ x j ⬝ᵥ x j := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      rw [mul_pow, sq_abs, Real.sq_sqrt h2]
    nlinarith [sq_nonneg (1 - |c| * √(x j ⬝ᵥ x j))]
  have hint := hB.mono' (hm.pow_const 2).aestronglyMeasurable (.of_forall fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq x)
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hint,
    (integral_mono hint hB hsq).trans_eq ?_⟩
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ => hx1 j]
  have h1 (j : J) : ∫ x : J → ι → ℝ, 2 * (1 + c ^ 2 * (x j ⬝ᵥ x j))
      ∂(Measure.pi fun j => Measure.pi (μ j)) = 4 := by
    have h2 : ∫ x : J → ι → ℝ, c ^ 2 * (x j ⬝ᵥ x j)
        ∂(Measure.pi fun j => Measure.pi (μ j)) = 1 := by
      rw [integral_const_mul, integral_comp_eval (μ := fun j => Measure.pi (μ j))
        (hrow j).1.aestronglyMeasurable, (hrow j).2, hc2]
    rw [integral_const_mul, integral_const_add_of_isProbabilityMeasure _ _ _ (hx j), h2]
    norm_num
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The mean free energy of penalties as an integral over a matrix of entries. -/
private theorem integral_log_penalty_eq_integral_curry (μ : J → ι → Measure ℝ)
    [∀ j i, IsProbabilityMeasure (μ j i)] (u : J → ℝ → ℝ) (c : ℝ) :
    ∫ x, Real.log (∫ σ, Real.exp (∑ j, u j (c * (σ ⬝ᵥ x j))) ∂γ[ι])
        ∂(Measure.pi fun j => Measure.pi (μ j)) =
      ∫ x, Real.log (∫ σ, Real.exp (∑ j, u j (c * ∑ i, x (j, i) * σ i)) ∂γ[ι])
        ∂(Measure.pi fun k : J × ι => μ k.1 k.2) := by
  rw [← (measurePreserving_curry_symm μ).integral_comp']
  have e (x : J → ι → ℝ) (σ : ι → ℝ) (j : J) :
      ∑ i, (MeasurableEquiv.curry J ι ℝ).symm x (j, i) * σ i = σ ⬝ᵥ x j :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp only [e]

/-- **The mean free energy of smooth concave penalties depends little on the laws of the entries.**
For at most `α n` rows with independent entries of mean `0`, variance `1` and third absolute moments
at most `m`, and for penalties `u j ≤ 0` that are concave with three derivatives of at most `D`, the
mean free energies for two families of laws differ by at most `η n`, for all large `n`. -/
theorem exists_forall_abs_integral_log_integral_exp_penalty_sub_le {η : ℝ} (m α D : ℝ)
    (hη : 0 < η) : ∃ n₀ : ℕ, ∀ {ι : Type*} [Fintype ι] {J : Type*} [Fintype J]
      {μ ν : J → ι → Measure ℝ} [∀ j i, IsProbabilityMeasure (μ j i)]
      [∀ j i, IsProbabilityMeasure (ν j i)] {u u₁ u₂ u₃ : J → ℝ → ℝ},
      n₀ ≤ Fintype.card ι → (Fintype.card J : ℝ) ≤ α * Fintype.card ι →
      (∀ j i, Integrable (fun x => |x| ^ 3) (μ j i)) → (∀ j i, ∫ x, x ∂μ j i = 0) →
      (∀ j i, ∫ x, x ^ 2 ∂μ j i = 1) → (∀ j i, ∫ x, |x| ^ 3 ∂μ j i ≤ m) →
      (∀ j i, Integrable (fun x => |x| ^ 3) (ν j i)) → (∀ j i, ∫ x, x ∂ν j i = 0) →
      (∀ j i, ∫ x, x ^ 2 ∂ν j i = 1) → (∀ j i, ∫ x, |x| ^ 3 ∂ν j i ≤ m) →
      (∀ j, ConcaveOn ℝ univ (u j)) → (∀ j y, u j y ≤ 0) →
      (∀ j y, HasDerivAt (u j) (u₁ j y) y) → (∀ j y, HasDerivAt (u₁ j) (u₂ j y) y) →
      (∀ j y, HasDerivAt (u₂ j) (u₃ j y) y) → (∀ j y, |u₁ j y| ≤ D) → (∀ j y, |u₂ j y| ≤ D) →
      (∀ j y, |u₃ j y| ≤ D) →
      |(∫ x, Real.log (∫ σ, Real.exp (∑ j, u j ((√(Fintype.card ι))⁻¹ * (σ ⬝ᵥ x j))) ∂γ[ι])
          ∂(Measure.pi fun j => Measure.pi (μ j))) -
        ∫ x, Real.log (∫ σ, Real.exp (∑ j, u j ((√(Fintype.card ι))⁻¹ * (σ ⬝ᵥ x j))) ∂γ[ι])
          ∂(Measure.pi fun j => Measure.pi (ν j))| ≤ η * Fintype.card ι := by
  obtain ⟨K, hK, hKu⟩ := exists_abs_integral_log_integral_exp_concave_sub_le (v := 1) one_ne_zero
  set M : ℝ := max m 0
  set E : ℝ := max D 1
  set A : ℝ := max α 0
  set B : ℝ := K * E ^ 6 * M * A * (1 + 19 * (1 + M) * (E * √A) ^ 3) with hB
  have hM : 0 ≤ M := le_max_right _ _
  have hA : 0 ≤ A := le_max_right _ _
  have hE : 1 ≤ E := le_max_right _ _
  have hE0 : 0 ≤ E := zero_le_one.trans hE
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge ((B / η) ^ 2 + 1)
  refine ⟨n₀, ?_⟩
  intro ι _ J _ μ ν _ _ u u₁ u₂ u₃ hn hJ hμ hμ1 hμ2 hμ3 hν hν1 hν2 hν3 huc hu0 hd₁ hd₂ hd₃ hD₁ hD₂
    hD₃
  set n : ℝ := (Fintype.card ι : ℝ) with hndef
  have hnB : (B / η) ^ 2 + 1 ≤ n := hn₀.trans (Nat.cast_le.2 hn)
  have hn0 : 0 < n := by nlinarith [sq_nonneg (B / η)]
  have hsn : 0 < √n := Real.sqrt_pos.2 hn0
  have hJA : (Fintype.card J : ℝ) ≤ A * n :=
    hJ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn0.le)
  rw [integral_log_penalty_eq_integral_curry μ, integral_log_penalty_eq_integral_curry ν]
  refine (hKu (M := M) (A := 0) (D := E) (√n)⁻¹
    (fun k => memLp_three_of_integrable_abs_pow_three (hμ k.1 k.2))
    (fun k => memLp_three_of_integrable_abs_pow_three (hν k.1 k.2)) (fun k => hμ1 k.1 k.2)
    (fun k => hν1 k.1 k.2) (fun k => (hμ2 k.1 k.2).trans (hν2 k.1 k.2).symm)
    (fun k => (hν2 k.1 k.2).le) (fun k => (hμ3 k.1 k.2).trans (le_max_left _ _))
    (fun k => (hν3 k.1 k.2).trans (le_max_left _ _)) huc hd₁ hd₂ hd₃ hE hu0
    (fun j y => (hD₁ j y).trans (le_max_left _ _)) (fun j y => (hD₂ j y).trans (le_max_left _ _))
    fun j y => (hD₃ j y).trans (le_max_left _ _)).trans ?_
  have hl : |(√n)⁻¹| = (√n)⁻¹ := abs_of_pos (inv_pos.2 hsn)
  have h1 : E * (√n)⁻¹ * √(Fintype.card J) ≤ E * √A := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ hsn).2 ?_) hE0
    rw [mul_comm, ← Real.sqrt_mul hA]
    exact Real.sqrt_le_sqrt hJA
  simp only [abs_zero, hl, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [zero_pow three_ne_zero, add_zero]
  have h2 : B ≤ η * √n := by
    rw [← div_le_iff₀' hη]
    exact Real.le_sqrt_of_sq_le (by linarith)
  calc _ ≤ K * E ^ 6 * M * (√n)⁻¹ ^ 3 * (A * n) * (n * (1 + 19 * (1 + M) * (E * √A) ^ 3)) := by
        gcongr
    _ = B * √n := by
        have h3 (r : ℝ) (hr : 0 < r) : r⁻¹ ^ 3 * (r * r) * (r * r) = r := by field_simp
        replace h3 := h3 _ hsn
        rw [Real.mul_self_sqrt hn0.le] at h3
        rw [hB]
        linear_combination (K * E ^ 6 * M * A * (1 + 19 * (1 + M) * (E * √A) ^ 3)) * h3
    _ ≤ η * √n * √n := mul_le_mul_of_nonneg_right h2 hsn.le
    _ = η * n := by rw [mul_assoc, Real.mul_self_sqrt hn0.le]

end Penalty

/-- The Gaussian measure of an intersection of half-spaces is the integral of the product of the
indicators. -/
private theorem measureReal_setOf_forall_le_eq {ι J : Type*} [Fintype ι] [Fintype J] (t : J → ℝ)
    (c : ℝ) (x : J → ι → ℝ) :
    (γ[ι]).real {σ | ∀ j, t j ≤ c * (σ ⬝ᵥ x j)} =
      ∫ σ, 1 * ∏ j, (Ici (t j)).indicator 1 (c * (σ ⬝ᵥ x j)) ∂γ[ι] := by
  have hm : MeasurableSet {σ : ι → ℝ | ∀ j, t j ≤ c * (σ ⬝ᵥ x j)} := by
    rw [ofPred_forall]
    exact .iInter fun j => measurableSet_le measurable_const
      ((measurable_id.dotProduct measurable_const).const_mul c)
  rw [← integral_indicator_one hm]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [one_mul]
  by_cases h : ∀ j, t j ≤ c * (σ ⬝ᵥ x j)
  · rw [indicator_of_mem (show σ ∈ {σ : ι → ℝ | ∀ j, t j ≤ c * (σ ⬝ᵥ x j)} from h)]
    exact (Finset.prod_eq_one fun j _ => indicator_of_mem (mem_Ici.2 (h j)) _).symm
  · rw [indicator_of_notMem (show σ ∉ {σ : ι → ℝ | ∀ j, t j ≤ c * (σ ⬝ᵥ x j)} from h)]
    obtain ⟨j, hj⟩ := not_forall.1 h
    exact (Finset.prod_eq_zero (Finset.mem_univ j)
      (indicator_of_notMem (fun h => hj (mem_Ici.1 h)) _)).symm

/-- The measure of the intersection of the half-spaces is a measurable function of the rows. -/
private theorem measurable_measureReal_halfspaces {ι J : Type*} [Fintype ι] [Finite J]
    (t : J → ℝ) (c : ℝ) :
    Measurable fun x : J → ι → ℝ => (γ[ι]).real {σ | ∀ j, t j ≤ c * (σ ⬝ᵥ x j)} := by
  have := Fintype.ofFinite J
  simp only [measureReal_setOf_forall_le_eq]
  have hm : Measurable fun z : (J → ι → ℝ) × (ι → ℝ) =>
      1 * ∏ j, (Ici (t j)).indicator (1 : ℝ → ℝ) (c * (z.2 ⬝ᵥ z.1 j)) :=
    (Finset.measurable_fun_prod _ fun j _ => (measurable_one.indicator measurableSet_Ici).comp
      ((measurable_snd.dotProduct ((measurable_pi_apply j).comp measurable_fst)).const_mul
        c)).const_mul 1
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- The truncated logarithm of the measure of the intersection of the half-spaces is integrable. -/
private theorem integrable_log_max_halfspaces {ι J : Type*} [Fintype ι] [Finite J]
    (P : Measure (J → ι → ℝ)) [IsFiniteMeasure P] {a : ℝ} (ha : 0 ≤ a) (t : J → ℝ) (c : ℝ) :
    Integrable (fun x : J → ι → ℝ => Real.log (max (Real.exp (-a))
      ((γ[ι]).real {σ | ∀ j, t j ≤ c * (σ ⬝ᵥ x j)}))) P := by
  have := Fintype.ofFinite J
  simp only [measureReal_setOf_forall_le_eq]
  exact integrable_log_max_integral_mul_prod (Ω := fun _ => ι → ℝ) (W := fun _ => 1)
    (g := fun j σ y => (Ici (t j)).indicator 1 (c * (σ ⬝ᵥ y))) (Real.exp_pos _)
    (Real.exp_le_one_iff.2 (neg_nonpos.2 ha)) measurable_const (fun _ => zero_le_one)
    (fun _ => le_rfl) (fun j => (measurable_one.indicator measurableSet_Ici).comp
      ((measurable_fst.dotProduct measurable_snd).const_mul c))
    (fun _ _ _ => indicator_nonneg (fun _ _ => zero_le_one) _)
    fun _ _ _ => indicator_le_self' (fun _ _ => zero_le_one) _

/-- If the penalties `u j ≤ 0` vanish on `[t j, ∞)`, then the measure of the intersection of the
half-spaces is at most the partition function of the penalties. -/
private theorem measureReal_setOf_forall_le_le {ι J : Type*} [Fintype ι] [Fintype J] {t : J → ℝ}
    {u : J → ℝ → ℝ} (hu : ∀ j, Measurable (u j)) (hu0 : ∀ j y, u j y ≤ 0)
    (hut : ∀ j y, t j ≤ y → u j y = 0) (c : ℝ) (x : J → ι → ℝ) :
    (γ[ι]).real {σ | ∀ j, t j ≤ c * (σ ⬝ᵥ x j)} ≤
        ∫ σ, Real.exp (∑ j, u j (c * (σ ⬝ᵥ x j))) ∂γ[ι] ∧
      0 < ∫ σ, Real.exp (∑ j, u j (c * (σ ⬝ᵥ x j))) ∂γ[ι] := by
  have hexp := integrable_exp_penalty hu hu0 c x
  refine ⟨?_, integral_exp_pos hexp⟩
  rw [measureReal_setOf_forall_le_eq]
  refine integral_mono_of_nonneg (.of_forall fun σ => mul_nonneg zero_le_one
    (Finset.prod_nonneg fun j _ => indicator_nonneg (fun _ _ => zero_le_one) _)) hexp
      (.of_forall fun σ => ?_)
  simp only [one_mul]
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun j _ => indicator_nonneg (fun _ _ => zero_le_one) _) fun j _ =>
    indicator_apply_le' (fun h => ?_) fun _ => (Real.exp_pos _).le
  rw [hut j _ h, Real.exp_zero, Pi.one_apply]

/-- The free energy of the penalties `u j` is at most the logarithm for larger weights `w j`. -/
private theorem log_penalty_le_log_max {ι J : Type*} [Fintype ι] [Fintype J] {u w : J → ℝ → ℝ}
    (hu : ∀ j, Measurable (u j)) (hu0 : ∀ j y, u j y ≤ 0) (huw : ∀ j y, Real.exp (u j y) ≤ w j y)
    (hw : ∀ j, Measurable (w j)) (hw1 : ∀ j y, w j y ≤ 1) (b c : ℝ) (x : J → ι → ℝ) :
    Real.log (∫ σ, Real.exp (∑ j, u j (c * (σ ⬝ᵥ x j))) ∂γ[ι]) ≤
      Real.log (max b (∫ σ, 1 * ∏ j, w j (c * (σ ⬝ᵥ x j)) ∂γ[ι])) := by
  have hw0 (j : J) (y : ℝ) : 0 ≤ w j y := (Real.exp_pos _).le.trans (huw j y)
  have hwi : Integrable (fun σ : ι → ℝ => ∏ j, w j (c * (σ ⬝ᵥ x j))) γ[ι] :=
    .of_bound (Finset.measurable_fun_prod _ fun j _ => (hw j).comp
      ((measurable_id.dotProduct measurable_const).const_mul c)).aestronglyMeasurable 1
      (.of_forall fun σ => (Real.norm_of_nonneg (Finset.prod_nonneg fun j _ => hw0 j _)).trans_le
        (Finset.prod_le_one₀ (fun j _ => hw0 j _) fun j _ => hw1 j _))
  simp only [one_mul]
  refine Real.log_le_log (integral_exp_pos (integrable_exp_penalty hu hu0 c x))
    ((integral_mono (integrable_exp_penalty hu hu0 c x) hwi fun σ => ?_).trans (le_max_right _ _))
  simp only [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) fun j _ => huw j _

/-- The logarithm of the measure of the half-spaces, truncated at `exp (-a)`, is at most `V + V²/a`
for the free energy `V` of penalties `u j ≤ 0` that vanish on `[t j, ∞)`. -/
private theorem log_max_halfspaces_le_add {ι J : Type*} [Fintype ι] [Fintype J] {t : J → ℝ}
    {u : J → ℝ → ℝ} (hu : ∀ j, Measurable (u j)) (hu0 : ∀ j y, u j y ≤ 0)
    (hut : ∀ j y, t j ≤ y → u j y = 0) {a V : ℝ} (ha : 0 < a) (c : ℝ) (x : J → ι → ℝ)
    (hV : V = Real.log (∫ σ, Real.exp (∑ j, u j (c * (σ ⬝ᵥ x j))) ∂γ[ι])) :
    Real.log (max (Real.exp (-a)) ((γ[ι]).real {σ | ∀ j, t j ≤ c * (σ ⬝ᵥ x j)})) ≤
      V + a⁻¹ * V ^ 2 := by
  obtain ⟨h1, h2⟩ := measureReal_setOf_forall_le_le hu hu0 hut c x
  refine (Real.log_le_iff_le_exp (lt_max_of_lt_left (Real.exp_pos _))).2 (max_le ?_ ?_)
  · refine Real.exp_le_exp.2 ?_
    have h3 : V + a⁻¹ * V ^ 2 + a = a⁻¹ * (V ^ 2 + V * a + a ^ 2) := by
      field_simp
      ring
    have h4 : 0 ≤ a⁻¹ * (V ^ 2 + V * a + a ^ 2) :=
      mul_nonneg (inv_pos.2 ha).le (by nlinarith [sq_nonneg (V + a), sq_nonneg V])
    linarith
  · refine h1.trans ((Real.exp_log h2).symm.le.trans (Real.exp_le_exp.2 ?_))
    rw [hV]
    exact le_add_of_nonneg_right (by positivity)

/-- **The transfer of an upper bound between two families of laws.** Let the concave penalties
`u j ≤ 0` vanish on `[t j, ∞)`, and let their mean free energy for the laws `ν` of the entries be at
most `f n`. For all large `β` and `n` and all other laws `μ` of the entries, the mean logarithm of
the Gaussian measure of the intersection of the half-spaces with the thresholds `t j`, truncated at
`exp (-β n)`, is at most `(f + η) n`. The entries are independent with mean `0`, variance `1` and
third absolute moments at most `m`. The bounds for `β` and `n` depend only on `m`, `α`, `η` and the
bound `D` for the penalties and their derivatives. -/
theorem exists_forall_integral_log_max_halfspaces_le_of_integral_log_le {η : ℝ} (m α D : ℝ)
    (hη : 0 < η) : ∃ (β₀ : ℝ) (n₀ : ℕ), 0 ≤ β₀ ∧ ∀ {ι : Type*} [Fintype ι] {J : Type*} [Fintype J]
      {μ ν : J → ι → Measure ℝ} [∀ j i, IsProbabilityMeasure (μ j i)]
      [∀ j i, IsProbabilityMeasure (ν j i)] {t : J → ℝ} {u u₁ u₂ u₃ : J → ℝ → ℝ} {f β : ℝ},
      β₀ ≤ β → n₀ ≤ Fintype.card ι → (Fintype.card J : ℝ) ≤ α * Fintype.card ι →
      (∀ j i, Integrable (fun x => |x| ^ 3) (μ j i)) → (∀ j i, ∫ x, x ∂μ j i = 0) →
      (∀ j i, ∫ x, x ^ 2 ∂μ j i = 1) → (∀ j i, ∫ x, |x| ^ 3 ∂μ j i ≤ m) →
      (∀ j i, Integrable (fun x => |x| ^ 3) (ν j i)) → (∀ j i, ∫ x, x ∂ν j i = 0) →
      (∀ j i, ∫ x, x ^ 2 ∂ν j i = 1) → (∀ j i, ∫ x, |x| ^ 3 ∂ν j i ≤ m) →
      (∀ j, ConcaveOn ℝ univ (u j)) → (∀ j y, u j y ≤ 0) → (∀ j y, -D * (1 + |y|) ≤ u j y) →
      (∀ j y, t j ≤ y → u j y = 0) →
      (∀ j y, HasDerivAt (u j) (u₁ j y) y) → (∀ j y, HasDerivAt (u₁ j) (u₂ j y) y) →
      (∀ j y, HasDerivAt (u₂ j) (u₃ j y) y) → (∀ j y, |u₁ j y| ≤ D) → (∀ j y, |u₂ j y| ≤ D) →
      (∀ j y, |u₃ j y| ≤ D) →
      ∫ x, Real.log (∫ σ, Real.exp (∑ j, u j ((√(Fintype.card ι))⁻¹ * (σ ⬝ᵥ x j))) ∂γ[ι])
          ∂(Measure.pi fun j => Measure.pi (ν j)) ≤ Fintype.card ι * f →
      ∫ x, Real.log (max (Real.exp (-(β * Fintype.card ι)))
          ((γ[ι]).real {σ | ∀ j, t j ≤ (√(Fintype.card ι))⁻¹ * (σ ⬝ᵥ x j)}))
          ∂(Measure.pi fun j => Measure.pi (μ j)) ≤ Fintype.card ι * (f + η) := by
  obtain ⟨n₀, hun⟩ := exists_forall_abs_integral_log_integral_exp_penalty_sub_le m α D (half_pos hη)
  refine ⟨8 * D ^ 2 * α ^ 2 / η + 1, max n₀ 1, by positivity, ?_⟩
  intro ι _ J _ μ ν _ _ t u u₁ u₂ u₃ f β hβ hn hJ hμ hμ1 hμ2 hμ3 hν hν1 hν2 hν3 huc hu0 hgrow hut
    hd₁ hd₂ hd₃ hD₁ hD₂ hD₃ hf
  have hι : Nonempty ι := Fintype.card_pos_iff.1 (le_trans (le_max_right _ _) hn)
  set n : ℝ := (Fintype.card ι : ℝ) with hndef
  have hn0 : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  have hum (j : J) : Measurable (u j) :=
    (continuous_iff_continuousAt.2 fun y => (hd₁ j y).continuousAt).measurable
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  rcases isEmpty_or_nonempty J with hJe | ⟨⟨j₀⟩⟩
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, Real.exp_zero, integral_const, probReal_univ,
      one_smul, Real.log_one] at hf
    simp only [IsEmpty.forall_iff, ofPred_true, probReal_univ]
    rw [max_eq_right (Real.exp_le_one_iff.2 (by nlinarith))]
    simp only [Real.log_one, integral_const, smul_zero]
    nlinarith
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD₁ j₀ 0)
  obtain ⟨hV2, hVle⟩ := integral_sq_log_integral_exp_penalty_le (μ := μ) (L := D)
    (fun j i => (memLp_three_of_integrable_abs_pow_three (hμ j i)).mono_exponent
      (by norm_num)) hμ2 hum hu0 hD0 hgrow
  set V : (J → ι → ℝ) → ℝ := fun x =>
    Real.log (∫ σ, Real.exp (∑ j, u j ((√n)⁻¹ * (σ ⬝ᵥ x j))) ∂γ[ι]) with hV
  have hVi := hV2.integrable one_le_two
  have h1 := integral_mono (integrable_log_max_halfspaces _ (mul_pos hβ0 hn0).le t (√n)⁻¹)
    (hVi.add (hV2.integrable_sq.const_mul (β * n)⁻¹)) fun x =>
      log_max_halfspaces_le_add hum hu0 hut (mul_pos hβ0 hn0) (√n)⁻¹ x rfl
  rw [integral_add' hVi (hV2.integrable_sq.const_mul _), integral_const_mul] at h1
  have h2 := (abs_le.1 (hun (le_trans (le_max_left _ _) hn) hJ hμ hμ1 hμ2 hμ3 hν hν1 hν2 hν3 huc hu0
    hd₁ hd₂ hd₃ hD₁ hD₂ hD₃)).2
  have h3 : (β * n)⁻¹ * ∫ x, V x ^ 2 ∂(Measure.pi fun j => Measure.pi (μ j)) ≤ η / 2 * n := by
    rw [inv_mul_le_iff₀ (mul_pos hβ0 hn0)]
    have h4 : (2 * D * Fintype.card J) ^ 2 ≤ (2 * D * (α * n)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hJ (by positivity)) 2
    have h5 : 8 * D ^ 2 * α ^ 2 ≤ β * η := (div_le_iff₀ hη).1 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right h5 (sq_nonneg n)]
  linarith


/-- A steep smooth concave penalty for each threshold `t j ≤ τ`: it vanishes on `[t j + δ, ∞)`, its
exponential is at most `ε` on `(-∞, t j]`, and its bounds do not depend on the thresholds. -/
private theorem exists_forall_penalty_of_le {δ ε : ℝ} (τ : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (u u₁ u₂ u₃ : ℝ → ℝ) (D L : ℝ), 0 ≤ L ∧ (∀ y, u y ≤ 0) ∧ (∀ y, δ ≤ y → u y = 0) ∧
      (∀ y ≤ 0, Real.exp (u y) ≤ ε) ∧ (∀ t ≤ τ, ∀ y, -L * (1 + |y|) ≤ u (y - t)) ∧
      (∀ t, ConcaveOn ℝ univ fun y => u (y - t)) ∧
      (∀ t y, HasDerivAt (fun y => u (y - t)) (u₁ (y - t)) y) ∧
      (∀ t y, HasDerivAt (fun y => u₁ (y - t)) (u₂ (y - t)) y) ∧
      (∀ t y, HasDerivAt (fun y => u₂ (y - t)) (u₃ (y - t)) y) ∧
      (∀ y, |u₁ y| ≤ D) ∧ (∀ y, |u₂ y| ≤ D) ∧ ∀ y, |u₃ y| ≤ D := by
  obtain ⟨u, D, hs, huc, hu0, huδ, huε, -, hD⟩ :=
    exists_contDiff_concaveOn_nonpos_eq_zero_of_ge δ (lt_min hε hδ) 3
  have hmono := huc.monotone_of_forall_ge_eq huδ
  have hder (k : ℕ) (t y : ℝ) : HasDerivAt (fun y => iteratedDeriv k u (y - t))
      (iteratedDeriv (k + 1) u (y - t)) y := by
    have h := ((contDiff_infty.1 hs (k + 1)).differentiable_iteratedDeriv k
      (by exact_mod_cast k.lt_succ_self) (y - t)).hasDerivAt
    rw [← iteratedDeriv_succ] at h
    exact h.comp_sub_const y t
  have hud : Differentiable ℝ u := hs.differentiable (by simp)
  obtain ⟨L, hDL, hL⟩ := exists_ge_neg_mul_one_add_abs_of_abs_deriv_le hud
    (by simpa only [iteratedDeriv_one] using hD 1 le_rfl (by norm_num))
  have hL0 : 0 ≤ L := ((abs_nonneg _).trans (hD 1 le_rfl (by norm_num) 0)).trans hDL
  refine ⟨u, iteratedDeriv 1 u, iteratedDeriv 2 u, iteratedDeriv 3 u, D, L * (1 + |τ|),
    by positivity, hu0, huδ, fun y hy => ?_, fun t ht y => ?_, fun t => ?_,
    by simpa only [iteratedDeriv_zero] using hder 0, hder 1, hder 2, hD 1 le_rfl (by norm_num),
    hD 2 (by norm_num) (by norm_num), hD 3 (by norm_num) le_rfl⟩
  · exact (Real.exp_le_exp.2 (hmono (hy.trans (sub_nonneg.2 (min_le_right _ _))))).trans
      (huε.trans (min_le_left _ _))
  · refine le_trans ?_ ((hL (y - τ)).trans (hmono (sub_le_sub_left ht y)))
    rw [neg_mul, neg_mul, neg_le_neg_iff, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hL0
    nlinarith [abs_sub y τ, abs_nonneg y, abs_nonneg τ]
  · simpa only [Function.comp_def, neg_add_eq_sub, preimage_univ] using huc.translate_right (-t)

/-- The mean free energy of penalties, from a lower bound that holds outside an event of small
probability. -/
private theorem mul_sub_le_integral_of_measureReal_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → ℝ} {B : Set Ω} {a A F p : ℝ}
    (hV : MemLp V 2 P) (hVA : ∫ x, V x ^ 2 ∂P ≤ A) (hB : MeasurableSet B) (hBp : P.real B ≤ p)
    (ha : 0 < a) (hF : F ≤ 0) (hle : ∀ x ∉ B, F ≤ V x) :
    F - ((2 * a)⁻¹ * A + a / 2 * p) ≤ ∫ x, V x ∂P := by
  have hpt (x : Ω) : F - ((2 * a)⁻¹ * V x ^ 2 + B.indicator (fun _ => a / 2) x) ≤ V x := by
    have h0 : 0 ≤ (2 * a)⁻¹ * V x ^ 2 := by positivity
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      have h1 : V x + (2 * a)⁻¹ * V x ^ 2 + a / 2 = (2 * a)⁻¹ * (V x + a) ^ 2 := by
        field_simp
        ring
      have h2 : 0 ≤ (2 * a)⁻¹ * (V x + a) ^ 2 := by positivity
      linarith
    · rw [indicator_of_notMem hx]
      linarith [hle x hx]
  have hi1 := hV.integrable_sq.const_mul (2 * a)⁻¹
  have hi2 : Integrable (B.indicator fun _ => a / 2) P := (integrable_const _).indicator hB
  have e : ∫ x, ((2 * a)⁻¹ * V x ^ 2 + B.indicator (fun _ => a / 2) x) ∂P =
      (2 * a)⁻¹ * ∫ x, V x ^ 2 ∂P + P.real B * (a / 2) := by
    rw [integral_add hi1 hi2, integral_const_mul, integral_indicator_const _ hB, smul_eq_mul]
  have h := (integral_const_sub_of_isProbabilityMeasure P F _ (hi1.fun_add hi2)).symm.trans_le
    (integral_mono ((integrable_const F).sub (hi1.add hi2)) (hV.integrable one_le_two) hpt)
  rw [e] at h
  have h1 := mul_le_mul_of_nonneg_left hVA (inv_pos.2 (by positivity : 0 < 2 * a)).le
  have h2 := mul_le_mul_of_nonneg_right hBp (half_pos ha).le
  linarith

/-- The first step of the lower bound: the mean free energy of penalties that vanish on
`[t j + δ, ∞)`, from a bound of the measure of the half-spaces with the thresholds `t j + δ`. -/
private theorem exists_forall_mul_sub_le_integral_log_penalty {L η : ℝ} (α : ℝ) (hL : 0 ≤ L)
    (hη : 0 < η) : ∃ p₀ > 0, ∀ {ι : Type*} [Fintype ι] [Nonempty ι] {J : Type*} [Fintype J]
      {ν : J → ι → Measure ℝ} [∀ j i, IsProbabilityMeasure (ν j i)] {t : J → ℝ} {u : J → ℝ → ℝ}
      {f : ℝ}, (Fintype.card J : ℝ) ≤ α * Fintype.card ι →
      (∀ j i, MemLp (fun x => x) 2 (ν j i)) → (∀ j i, ∫ x, x ^ 2 ∂ν j i = 1) →
      (∀ j, Measurable (u j)) → (∀ j y, u j y ≤ 0) → (∀ j y, -L * (1 + |y|) ≤ u j y) →
      (∀ j y, t j ≤ y → u j y = 0) →
      (Measure.pi fun j => Measure.pi (ν j)).real {x | (γ[ι]).real
          {σ | ∀ j, t j ≤ (√(Fintype.card ι))⁻¹ * (σ ⬝ᵥ x j)} <
        Real.exp (Fintype.card ι * f)} ≤ p₀ →
      Fintype.card ι * f - Fintype.card ι * η ≤
        ∫ x, Real.log (∫ σ, Real.exp (∑ j, u j ((√(Fintype.card ι))⁻¹ * (σ ⬝ᵥ x j))) ∂γ[ι])
          ∂(Measure.pi fun j => Measure.pi (ν j)) := by
  set A : ℝ := (2 * L * α) ^ 2 / η + 1 with hA
  have hA0 : 0 < A := by positivity
  refine ⟨min (1 / 2) (η / A), by positivity, ?_⟩
  intro ι _ _ J _ ν _ t u f hJ hν hν2 hum hu0 hgrow hut hf
  set n : ℝ := (Fintype.card ι : ℝ) with hndef
  have hn0 : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  -- a set of probability one is not small, so the rate `f` is not positive
  have hf0 : n * f ≤ 0 := by
    by_contra h
    refine absurd (hf.trans (min_le_left _ _)) (not_le.2 ?_)
    rw [show {x : J → ι → ℝ | (γ[ι]).real {σ | ∀ j, t j ≤ (√n)⁻¹ * (σ ⬝ᵥ x j)} <
      Real.exp (n * f)} = univ from eq_univ_of_forall fun x =>
        measureReal_le_one.trans_lt (Real.one_lt_exp_iff.2 (not_le.1 h)), probReal_univ]
    norm_num
  obtain ⟨hV2, hVle⟩ := integral_sq_log_integral_exp_penalty_le hν hν2 hum hu0 hL hgrow
  refine le_trans ?_ (mul_sub_le_integral_of_measureReal_le (a := A * n) hV2 hVle
    (measurableSet_lt (measurable_measureReal_halfspaces _ _) measurable_const)
    (hf.trans (min_le_right _ _)) (by positivity) hf0 fun x hx => ?_)
  · have h1 : (2 * L * Fintype.card J) ^ 2 ≤ (2 * L * (α * n)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hJ (by positivity)) 2
    have h2 : (2 * (A * n))⁻¹ * (2 * L * Fintype.card J) ^ 2 ≤ n * (η / 2) := by
      rw [inv_mul_le_iff₀ (by positivity)]
      have h3 : (2 * L * α) ^ 2 ≤ A * η := by
        rw [← div_le_iff₀ hη]
        exact (lt_add_one _).le
      nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg n)]
    have h4 : A * n / 2 * (η / A) = n * (η / 2) := by field_simp
    linarith
  · obtain ⟨h1, h2⟩ := measureReal_setOf_forall_le_le hum hu0 hut (√n)⁻¹ x
    exact (Real.le_log_iff_exp_le h2).2 ((not_lt.1 hx).trans h1)

/-- The last step of the lower bound: the return from steep penalties to the half-spaces, for one
family of laws of the entries. -/
private theorem exists_forall_integral_log_penalty_sub_le {β η : ℝ} (τ m α : ℝ) (hβ : 0 ≤ β)
    (hη : 0 < η) : ∃ ε > 0, ∃ n₀ : ℕ, ∀ {ι : Type*} [Fintype ι] {J : Type*} [Fintype J]
      {μ : J → ι → Measure ℝ} [∀ j i, IsProbabilityMeasure (μ j i)] {t : J → ℝ} {u : J → ℝ → ℝ},
      n₀ ≤ Fintype.card ι → (Fintype.card J : ℝ) ≤ α * Fintype.card ι →
      (∀ j i, Integrable (fun x => |x| ^ 3) (μ j i)) → (∀ j i, ∫ x, x ∂μ j i = 0) →
      (∀ j i, ∫ x, x ^ 2 ∂μ j i = 1) → (∀ j i, ∫ x, |x| ^ 3 ∂μ j i ≤ m) →
      (∀ j, Measurable (u j)) → (∀ j y, u j y ≤ 0) → (∀ j, ∀ y ≤ t j, Real.exp (u j y) ≤ ε) →
      (∀ j, t j ≤ τ) →
      Integrable (fun x => Real.log (∫ σ, Real.exp
        (∑ j, u j ((√(Fintype.card ι))⁻¹ * (σ ⬝ᵥ x j))) ∂γ[ι]))
          (Measure.pi fun j => Measure.pi (μ j)) →
      ∫ x, Real.log (∫ σ, Real.exp (∑ j, u j ((√(Fintype.card ι))⁻¹ * (σ ⬝ᵥ x j))) ∂γ[ι])
          ∂(Measure.pi fun j => Measure.pi (μ j)) - Fintype.card ι * η ≤
        ∫ x, Real.log (max (Real.exp (-(β * Fintype.card ι)))
          ((γ[ι]).real {σ | ∀ j, t j ≤ (√(Fintype.card ι))⁻¹ * (σ ⬝ᵥ x j)}))
          ∂(Measure.pi fun j => Measure.pi (μ j)) := by
  have hα1 : 0 < max α 1 := lt_max_of_lt_right one_pos
  obtain ⟨ε, hε, n₁, hrep⟩ := exists_forall_integral_log_max_sub_log_max_prod_pi_le_of_moments
    (s := 1 / 4) (η := η / max α 1) 2 (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹.toNNReal τ m β
    (by norm_num) (by positivity)
  refine ⟨ε, hε, n₁, ?_⟩
  intro ι _ J _ μ _ t u hn hJ hμ hμ1 hμ2 hμ3 hum hu0 huε ht hVi
  set n : ℝ := (Fintype.card ι : ℝ) with hndef
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hgauss := integral_exp_mul_sq_gaussianReal_le_two (l := 1 / 4) (v := 1) (by norm_num)
  set w : J → ℝ → ℝ := fun j y => max (Real.exp (u j y)) ((Ici (t j)).indicator 1 y) with hw
  have hwm (j : J) : Measurable (w j) :=
    (hum j).exp.max (measurable_one.indicator measurableSet_Ici)
  have hw0 (j : J) (y : ℝ) : 0 ≤ w j y := (Real.exp_pos _).le.trans (le_max_left _ _)
  have hw1 (j : J) (y : ℝ) : w j y ≤ 1 := max_le (Real.exp_le_one_iff.2 (hu0 j y))
    (indicator_le_self' (fun _ _ => zero_le_one) _)
  have h := hrep (π := fun _ : ι => gaussianReal 0 1) (μ := μ) (b := Real.exp (-(β * n)))
    (W := fun _ => 1) (w := w) (w' := fun j => (Ici (t j)).indicator 1) hn
    (fun _ => gaussianReal_le_smul_volume 0 one_ne_zero) (fun _ => hgauss.1) (fun _ => hgauss.2)
    (Real.exp_pos _) (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hβ hn0)))
    (by rw [Real.log_exp, neg_neg]) hμ hμ1 hμ2 hμ3 hwm
    (fun _ => measurable_one.indicator measurableSet_Ici)
    (fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _) (fun _ _ => le_max_right _ _) hw1
    (fun j y hy => indicator_of_mem (mem_Ici.2 ((ht j).trans hy)) _) (fun j y => ?_)
    measurable_const (fun _ => zero_le_one) fun _ => le_rfl
  · have hi1 : Integrable (fun x : J → ι → ℝ => Real.log (max (Real.exp (-(β * n)))
        (∫ σ, 1 * ∏ j, w j ((√n)⁻¹ * (σ ⬝ᵥ x j)) ∂γ[ι]))) (Measure.pi fun j => Measure.pi (μ j)) :=
      integrable_log_max_integral_mul_prod (Ω := fun _ => ι → ℝ) (W := fun _ => 1)
        (g := fun j σ y => w j ((√n)⁻¹ * (σ ⬝ᵥ y))) (Real.exp_pos _)
        (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hβ hn0))) measurable_const
        (fun _ => zero_le_one) (fun _ => le_rfl)
        (fun j => (hwm j).comp ((measurable_fst.dotProduct measurable_snd).const_mul _))
        (fun _ _ _ => hw0 _ _) fun _ _ _ => hw1 _ _
    have hi2 := integrable_log_max_halfspaces (Measure.pi fun j => Measure.pi (μ j))
      (mul_nonneg hβ hn0) t (√n)⁻¹
    simp only [← measureReal_setOf_forall_le_eq] at h
    rw [integral_sub hi1 hi2] at h
    have h1 := integral_mono hVi hi1 fun x => log_penalty_le_log_max hum hu0
      (fun j y => le_max_left _ _) hwm hw1 (Real.exp (-(β * n))) (√n)⁻¹ x
    have h2 : (Fintype.card J : ℝ) * (η / max α 1) ≤ n * η := by
      rw [mul_div_assoc', div_le_iff₀ hα1]
      nlinarith [mul_le_mul_of_nonneg_right (hJ.trans (mul_le_mul_of_nonneg_right
        (le_max_left α 1) hn0)) hη.le]
    linarith
  · rcases le_or_gt (t j) y with hy | hy
    · rw [indicator_of_mem (mem_Ici.2 hy), Pi.one_apply]
      linarith [hw1 j y]
    · rw [indicator_of_notMem (notMem_Ici.2 hy), zero_add]
      exact max_le (huε j y hy.le) (by rw [indicator_of_notMem (notMem_Ici.2 hy)]; exact hε.le)

/-- **The transfer of a lower bound between two families of laws.** For the laws `ν` of the entries,
let the Gaussian measure of the intersection of the half-spaces with the thresholds `t j + δ` be at
least `exp (f n)`, outside an event of probability at most `p₀`. For all large `n` and all other
laws `μ` of the entries, the mean logarithm of the Gaussian measure of the intersection of the
half-spaces with the thresholds `t j ≤ τ`, truncated at `exp (-β n)`, is at least `(f - η) n`. The
entries are independent with mean `0`, variance `1` and third absolute moments at most `m`. The
numbers `p₀ > 0` and `n₀` depend only on `τ`, `m`, `α`, `β`, `δ` and `η`. -/
theorem exists_forall_le_integral_log_max_halfspaces_of_measureReal_le {β δ η : ℝ} (τ m α : ℝ)
    (hβ : 0 ≤ β) (hδ : 0 < δ) (hη : 0 < η) : ∃ p₀ > 0, ∃ n₀ : ℕ, ∀ {ι : Type*} [Fintype ι]
      {J : Type*} [Fintype J] {μ ν : J → ι → Measure ℝ} [∀ j i, IsProbabilityMeasure (μ j i)]
      [∀ j i, IsProbabilityMeasure (ν j i)] {t : J → ℝ} {f : ℝ},
      n₀ ≤ Fintype.card ι → (Fintype.card J : ℝ) ≤ α * Fintype.card ι →
      (∀ j i, Integrable (fun x => |x| ^ 3) (μ j i)) → (∀ j i, ∫ x, x ∂μ j i = 0) →
      (∀ j i, ∫ x, x ^ 2 ∂μ j i = 1) → (∀ j i, ∫ x, |x| ^ 3 ∂μ j i ≤ m) →
      (∀ j i, Integrable (fun x => |x| ^ 3) (ν j i)) → (∀ j i, ∫ x, x ∂ν j i = 0) →
      (∀ j i, ∫ x, x ^ 2 ∂ν j i = 1) → (∀ j i, ∫ x, |x| ^ 3 ∂ν j i ≤ m) → (∀ j, t j ≤ τ) →
      (Measure.pi fun j => Measure.pi (ν j)).real {x | (γ[ι]).real
          {σ | ∀ j, t j + δ ≤ (√(Fintype.card ι))⁻¹ * (σ ⬝ᵥ x j)} <
        Real.exp (Fintype.card ι * f)} ≤ p₀ →
      Fintype.card ι * (f - η) ≤ ∫ x, Real.log (max (Real.exp (-(β * Fintype.card ι)))
          ((γ[ι]).real {σ | ∀ j, t j ≤ (√(Fintype.card ι))⁻¹ * (σ ⬝ᵥ x j)}))
          ∂(Measure.pi fun j => Measure.pi (μ j)) := by
  obtain ⟨ε, hε, n₁, hback⟩ := exists_forall_integral_log_penalty_sub_le τ m α hβ
    (show 0 < η / 3 by positivity)
  obtain ⟨u, u₁, u₂, u₃, D, L, hL, hu0, huδ, huε, hgrow, huc, hd₁, hd₂, hd₃, hD₁, hD₂, hD₃⟩ :=
    exists_forall_penalty_of_le τ hδ hε
  obtain ⟨n₂, hun⟩ := exists_forall_abs_integral_log_integral_exp_penalty_sub_le m α D
    (show 0 < η / 3 by positivity)
  obtain ⟨p₀, hp₀, hpen⟩ := exists_forall_mul_sub_le_integral_log_penalty α hL
    (show 0 < η / 3 by positivity)
  refine ⟨p₀, hp₀, max (max n₁ n₂) 1, ?_⟩
  intro ι _ J _ μ ν _ _ t f hn hJ hμ hμ1 hμ2 hμ3 hν hν1 hν2 hν3 ht hf
  have hn1 : n₁ ≤ Fintype.card ι := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : n₂ ≤ Fintype.card ι := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hι : Nonempty ι := Fintype.card_pos_iff.1 (le_trans (le_max_right _ _) hn)
  have hL2 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable (fun x => |x| ^ 3) μ) :
      MemLp (fun x => x) 2 μ :=
    (memLp_three_of_integrable_abs_pow_three hμ).mono_exponent (by norm_num)
  have hum (j : J) : Measurable fun y => u (y - t j) :=
    (continuous_iff_continuousAt.2 fun y => (hd₁ (t j) y).continuousAt).measurable
  have h1 := hpen (ν := ν) (u := fun j y => u (y - t j)) hJ (fun j i => hL2 (hν j i)) hν2 hum
    (fun j y => hu0 _) (fun j => hgrow (t j) (ht j))
    (fun j y hy => huδ _ (le_sub_iff_add_le'.2 hy)) hf
  have h2 := (abs_le.1 (hun (μ := μ) (ν := ν) (u := fun j y => u (y - t j)) hn2 hJ hμ hμ1 hμ2 hμ3
    hν hν1 hν2 hν3 (fun j => huc _) (fun j y => hu0 _) (fun j => hd₁ _) (fun j => hd₂ _)
    (fun j => hd₃ _) (fun j y => hD₁ _) (fun j y => hD₂ _) fun j y => hD₃ _)).1
  have h3 := hback (u := fun j y => u (y - t j)) hn1 hJ hμ hμ1 hμ2 hμ3 hum (fun j y => hu0 _)
    (fun j y hy => huε _ (sub_nonpos.2 hy)) ht
    ((integral_sq_log_integral_exp_penalty_le (fun j i => hL2 (hμ j i)) hμ2 hum
      (fun j y => hu0 _) hL fun j => hgrow (t j) (ht j)).1.integrable one_le_two)
  linarith

/-- **Concentration of the Gaussian measure of an intersection of random half-spaces.** For at most
`α n` rows with independent entries of mean `0`, variance `1` and third absolute moments at most
`m`, and for thresholds `t j ≤ τ`, the logarithm of the measure, truncated at `exp (-β n)`, differs
from its mean by at least `η n` with a probability of at most `p`, for all large `n`. -/
theorem exists_forall_measureReal_abs_log_max_halfspaces_sub_integral_le_of_moments {β η p : ℝ}
    (τ m α : ℝ) (hβ : 0 ≤ β) (hη : 0 < η) (hp : 0 < p) : ∃ n₀ : ℕ, ∀ {ι : Type*} [Fintype ι]
      {J : Type*} [Fintype J] {μ : J → ι → Measure ℝ} [∀ j i, IsProbabilityMeasure (μ j i)]
      {t : J → ℝ} {X : (J → ι → ℝ) → ℝ},
      n₀ ≤ Fintype.card ι → (Fintype.card J : ℝ) ≤ α * Fintype.card ι →
      (∀ j i, Integrable (fun x => |x| ^ 3) (μ j i)) → (∀ j i, ∫ x, x ∂μ j i = 0) →
      (∀ j i, ∫ x, x ^ 2 ∂μ j i = 1) → (∀ j i, ∫ x, |x| ^ 3 ∂μ j i ≤ m) → (∀ j, t j ≤ τ) →
      (∀ x, X x = Real.log (max (Real.exp (-(β * Fintype.card ι)))
        ((γ[ι]).real {σ | ∀ j, t j ≤ (√(Fintype.card ι))⁻¹ * (σ ⬝ᵥ x j)}))) →
      (Measure.pi fun j => Measure.pi (μ j)).real {x | η * Fintype.card ι ≤
        |X x - ∫ y, X y ∂Measure.pi fun j => Measure.pi (μ j)|} ≤ p := by
  obtain ⟨n₀, h⟩ := exists_forall_measureReal_abs_log_max_prod_pi_sub_integral_le_of_moments
    (s := 1 / 4) 2 (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹.toNNReal τ m β α (by norm_num) hη hp
  refine ⟨n₀, ?_⟩
  intro ι _ J _ μ _ t X hn hJ hμ hμ1 hμ2 hμ3 ht hX
  have hgauss := integral_exp_mul_sq_gaussianReal_le_two (l := 1 / 4) (v := 1) (by norm_num)
  simp only [measureReal_setOf_forall_le_eq] at hX
  exact h (W := fun _ => 1) (w := fun j => (Ici (t j)).indicator 1) hn hJ
    (fun _ => gaussianReal_le_smul_volume 0 one_ne_zero) (fun _ => hgauss.1) (fun _ => hgauss.2)
    (Real.exp_pos _) (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
    (by rw [Real.log_exp, neg_neg]) hμ hμ1 hμ2 hμ3
    (fun _ => measurable_one.indicator measurableSet_Ici)
    (fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _)
    (fun _ _ => indicator_le_self' (fun _ _ => zero_le_one) _)
    (fun j y hy => indicator_of_mem (mem_Ici.2 ((ht j).trans hy)) _)
    measurable_const (fun _ => zero_le_one) (fun _ => le_rfl) hX

/-- **Exponential concentration of the Gaussian measure of an intersection of random half-spaces.**
For at most `α n` rows with independent sub-Gaussian entries of variance proxy `V`, with second
moments at least `v > 0`, and for thresholds `t j ≤ τ`, the logarithm of the measure, truncated at
`exp (-β n)`, differs from its mean by at least `η n` with a probability of at most `2 exp (-c n)`.
-/
theorem exists_forall_measureReal_abs_log_max_halfspaces_sub_integral_le_exp_of_hasSubgaussianMGF
    {v β η : ℝ} (V : ℝ≥0) (τ α : ℝ) (hv : 0 < v) (hβ : 0 ≤ β) (hη : 0 < η) : ∃ c : ℝ, 0 < c ∧
      ∀ {ι : Type*} [Fintype ι] {J : Type*} [Fintype J] {μ : J → ι → Measure ℝ}
      [∀ j i, IsProbabilityMeasure (μ j i)] {t : J → ℝ} {X : (J → ι → ℝ) → ℝ},
      (Fintype.card J : ℝ) ≤ α * Fintype.card ι → (∀ j i, HasSubgaussianMGF id V (μ j i)) →
      (∀ j i, v ≤ ∫ x, x ^ 2 ∂μ j i) → (∀ j, t j ≤ τ) →
      (∀ x, X x = Real.log (max (Real.exp (-(β * Fintype.card ι)))
        ((γ[ι]).real {σ | ∀ j, t j ≤ (√(Fintype.card ι))⁻¹ * (σ ⬝ᵥ x j)}))) →
      (Measure.pi fun j => Measure.pi (μ j)).real {x | η * Fintype.card ι ≤
        |X x - ∫ y, X y ∂Measure.pi fun j => Measure.pi (μ j)|} ≤
          2 * Real.exp (-(c * Fintype.card ι)) := by
  obtain ⟨c, hc, h⟩ :=
    exists_forall_measureReal_abs_log_max_prod_pi_sub_integral_le_exp_of_hasSubgaussianMGF
      (s := 1 / 4) 2 (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹.toNNReal V τ α (by norm_num) hv hβ hη
  refine ⟨c, hc, ?_⟩
  intro ι _ J _ μ _ t X hJ hμ hμ2 ht hX
  have hgauss := integral_exp_mul_sq_gaussianReal_le_two (l := 1 / 4) (v := 1) (by norm_num)
  simp only [measureReal_setOf_forall_le_eq] at hX
  exact h (W := fun _ => 1) (w := fun j => (Ici (t j)).indicator 1) hJ
    (fun _ => gaussianReal_le_smul_volume 0 one_ne_zero) (fun _ => hgauss.1) (fun _ => hgauss.2)
    (Real.exp_pos _) (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
    (by rw [Real.log_exp, neg_neg]) hμ hμ2
    (fun _ => measurable_one.indicator measurableSet_Ici)
    (fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _)
    (fun _ _ => indicator_le_self' (fun _ _ => zero_le_one) _)
    (fun j y hy => indicator_of_mem (mem_Ici.2 ((ht j).trans hy)) _)
    measurable_const (fun _ => zero_le_one) (fun _ => le_rfl) hX

end ProbabilityTheory

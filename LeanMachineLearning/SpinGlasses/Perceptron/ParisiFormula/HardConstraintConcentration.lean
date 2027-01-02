/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.ForMathlib.Probability.Gibbs.SeparatedHalfspaceConcentration
import LeanMachineLearning.ForMathlib.Probability.Moments.SignSum.SignSumTail
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeightFreeEnergyLimit
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HardConstraint
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HardConstraintPatternLaw
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HardConstraintThreshold
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Exponential concentration of the number of solutions of the Ising perceptron

Let `C` be a measurable set that contains a half-line `[τ, ∞)`, and let `0 ≤ κ < log 2`. The
logarithm of the fraction of the configurations `σ ∈ {-1, 1}^N` with
`N^(-1/2) ∑ i, σ i x a i ∈ C` for all patterns `x a` with independent sub-Gaussian entries,
truncated at `-κ N`, is within `η N`
of its mean except with an exponentially small probability. With the convergence in mean this gives
an exponential bound for the distance to the limit, at every density.

This is the case of the uniform measure on the cube of the concentration for a separated reference
measure (`ProbabilityTheory.exists_forall_measureReal_abs_log_max_integral_sub_le_exp`): the signs
that nearly agree with given ones have a mass of at most `exp (-δ N)`, for every `δ < log 2`.

## Main results

* `SpinGlasses.exists_forall_measureReal_abs_log_max_ncard_sub_integral_le_exp`: concentration
  around the mean.
* `SpinGlasses.exists_forall_eventually_measureReal_le_abs_log_max_ncard_sub_le_exp`: the distance
  to the limit, for Gaussian patterns.
* `SpinGlasses.exists_forall_eventually_measureReal_abs_log_max_ncard_le_exp_of_subgaussian`:
  the same for sub-Gaussian patterns of variance `1`, such as random signs.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses, Volume II*, (9.107): an exponential inequality
  for small densities, with an explicit dependence on the deviation.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix NNReal

namespace SpinGlasses

variable {C : Set ℝ} {M : ℕ → ℕ} {α τ κ η : ℝ}

/-- The truncated logarithm of the fraction of the solutions. -/
local macro "𝓧[" κ:term ", " C:term ", " N:term ", " x:term "]" : term =>
  `(Real.log (max (Real.exp (-($κ * ($N : ℕ))))
    (({σ : Fin $N → ℤˣ | ∀ a, patternField[$N, σ, $x a] ∈ $C}.ncard : ℝ) / 2 ^ $N)))

/-- The uniform measure on the discrete cube is separated: the signs divided by `√N` that nearly
agree with given ones on a large set of coordinates have an exponentially small mass. -/
private theorem exists_forall_measureReal_uniformOn_sum_sub_sq_le {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ < Real.log 2) : ∃ θ ρ : ℝ, 0 < θ ∧ 0 < ρ ∧ ∀ (N : ℕ) (t : Fin N → ℤˣ)
      (I : Finset (Fin N)), (1 - ρ) * N ≤ I.card →
        (uniformOn Set.univ).real {s : Fin N → ℤˣ | ∑ i ∈ I, ((√(N : ℝ))⁻¹ * ((s i : ℤ) : ℝ) -
          (√(N : ℝ))⁻¹ * ((t i : ℤ) : ℝ)) ^ 2 ≤ θ} ≤ Real.exp (-(δ * N)) := by
  obtain ⟨c, hc, H⟩ := exists_lt_one_forall_measureReal_uniformOn_le_sum_units_mul_le hδ0 hδ
  refine ⟨1 - c, (1 - c) / 4, sub_pos.2 hc.2, div_pos (sub_pos.2 hc.2) four_pos,
    fun N t I hI => ?_⟩
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hsub : {s : Fin N → ℤˣ | ∑ i ∈ I, ((√(N : ℝ))⁻¹ * ((s i : ℤ) : ℝ) -
      (√(N : ℝ))⁻¹ * ((t i : ℤ) : ℝ)) ^ 2 ≤ 1 - c} ⊆
      {s | c * N ≤ ∑ i, ((s i : ℤ) : ℝ) * ((t i : ℤ) : ℝ)} := fun s hs => by
    have hsq (u : ℤˣ) : ((u : ℤ) : ℝ) ^ 2 = 1 := by
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    have hle (i : Fin N) : 1 - ((s i : ℤ) : ℝ) * ((t i : ℤ) : ℝ) ≤ 2 := by
      have := hsq (s i)
      have := hsq (t i)
      nlinarith [sq_nonneg (((s i : ℤ) : ℝ) + ((t i : ℤ) : ℝ))]
    have hI' : ∑ i ∈ I, (1 - ((s i : ℤ) : ℝ) * ((t i : ℤ) : ℝ)) ≤ (1 - c) * N / 2 := by
      have e (i : Fin N) : ((√(N : ℝ))⁻¹ * ((s i : ℤ) : ℝ) -
          (√(N : ℝ))⁻¹ * ((t i : ℤ) : ℝ)) ^ 2 =
          2 * (1 - ((s i : ℤ) : ℝ) * ((t i : ℤ) : ℝ)) / N := by
        rw [← mul_sub, mul_pow, inv_pow, Real.sq_sqrt hN'.le, sub_sq, hsq, hsq]
        ring
      have h := hs.out
      simp only [e, ← Finset.sum_div, ← Finset.mul_sum] at h
      rw [div_le_iff₀ hN'] at h
      linarith
    have hJ : ∑ i ∈ Iᶜ, (1 - ((s i : ℤ) : ℝ) * ((t i : ℤ) : ℝ)) ≤ (1 - c) * N / 2 := by
      refine (Finset.sum_le_card_nsmul _ _ 2 fun i _ => hle i).trans ?_
      rw [nsmul_eq_mul, Finset.card_compl, Fintype.card_fin,
        Nat.cast_sub (I.card_le_univ.trans_eq (Fintype.card_fin N))]
      linarith
    have h := add_le_add hI' hJ
    rw [Finset.sum_add_sum_compl, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_one] at h
    change c * N ≤ _
    linarith
  have h := H (Fin N) (fun i => ((t i : ℤ) : ℝ)) fun i => by
    rcases Int.units_eq_one_or (t i) with h | h <;> simp [h]
  rw [Fintype.card_fin] at h
  exact (measureReal_mono hsub).trans h

/-- **The truncated number of solutions concentrates exponentially around its mean**, at every
density. Let the entries of the patterns be independent sub-Gaussian variables with variance proxy
`V` and second moments at least `v > 0`, for example standard Gaussians or random signs. Their laws
may differ. For `0 ≤ κ < log 2` and `M ≤ α N`, the logarithm of the fraction of the solutions,
truncated at `-κ N`, differs from its mean by at least `η N` with probability at most
`2 exp (-c N)`. The number `c > 0` depends only on `κ`, `τ`, `α`, `η`, `v` and `V`. -/
theorem exists_forall_measureReal_abs_log_max_ncard_sub_integral_le_exp (τ α : ℝ) (V : ℝ≥0) {v : ℝ}
    (hv : 0 < v) (hκ0 : 0 ≤ κ) (hκ : κ < Real.log 2) (hη : 0 < η) : ∃ c : ℝ, 0 < c ∧
      ∀ (N M : ℕ) (C : Set ℝ) (μ : Fin M → Fin N → Measure ℝ) [∀ a i, IsProbabilityMeasure (μ a i)],
      (∀ a i, HasSubgaussianMGF id V (μ a i)) → (∀ a i, v ≤ ∫ y, y ^ 2 ∂μ a i) →
      (M : ℝ) ≤ α * N → MeasurableSet C → Ici τ ⊆ C →
      (Measure.pi fun a => Measure.pi (μ a)).real {x | η * N ≤ |𝓧[κ, C, N, x] -
        ∫ y, 𝓧[κ, C, N, y] ∂Measure.pi fun a => Measure.pi (μ a)|}
          ≤ 2 * Real.exp (-(c * N)) := by
  obtain ⟨δ, h1, h2⟩ := exists_between hκ
  obtain ⟨θ, ρ, hθ, hρ, H⟩ := exists_forall_measureReal_uniformOn_sum_sub_sq_le (hκ0.trans h1.le) h2
  obtain ⟨c, hc, h⟩ := exists_forall_measureReal_abs_log_max_integral_sub_le_exp τ α 1 V hv hθ hρ
    hκ0 h1 hη
  refine ⟨c, hc, fun N M C μ _ hsub hvar hM hC hCτ => ?_⟩
  obtain ⟨hw, -, hhi⟩ := indicator_weight_properties hC hCτ
  have habs (σ : Fin N → ℤˣ) (i : Fin N) : |(√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)| ≤ 1 / √(N : ℝ) := by
    rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h, abs_of_nonneg, Real.sqrt_nonneg]
  have key := h (T := Fin N → ℤˣ) (ν := uniformOn Set.univ) (ι := Fin N) (J := Fin M)
    (a := fun σ i => (√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)) (μ := μ) (w := fun _ => C.indicator 1)
    (X := fun x => 𝓧[κ, C, N, x]) (by simpa using hM) (measurable_of_finite _)
    (by simpa using habs) (by simpa using H N) hsub hvar (fun _ => hw)
    (fun _ => indicator_nonneg fun _ _ => zero_le_one) (fun _ => hhi)
    (fun _ y hy => indicator_of_mem (hCτ hy) _) fun x => by
      rw [ncard_patternField_mem_div_eq_integral, Fintype.card_fin]
  simpa using key

/-- If the truncated logarithms of the fraction of the solutions, divided by `N`, converge in mean
to `L`, then the distance to `L` is exponentially unlikely to be large, for sub-Gaussian
patterns. -/
private theorem exists_forall_eventually_measureReal_le_abs_sub_le_exp {V : ℝ≥0} {v L : ℝ}
    {μ : ∀ N : ℕ, ℕ → Fin N → Measure ℝ} [∀ N a i, IsProbabilityMeasure (μ N a i)] (hv : 0 < v)
    (hsub : ∀ N a i, HasSubgaussianMGF id V (μ N a i)) (hvar : ∀ N a i, v ≤ ∫ y, y ^ 2 ∂μ N a i)
    (hC : MeasurableSet C) (hCτ : Ici τ ⊆ C) (hκ0 : 0 ≤ κ) (hκ : κ < Real.log 2)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (hlim : Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * 𝓧[κ, C, N, x] - L|
      ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a))) atTop (𝓝 0)) (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, (Measure.pi fun a : Fin (M N) => Measure.pi (μ N a)).real
      {x | η ≤ |(N : ℝ)⁻¹ * 𝓧[κ, C, N, x] - L|} ≤ 2 * Real.exp (-(c * N)) := by
  obtain ⟨c, hc, h⟩ := exists_forall_measureReal_abs_log_max_ncard_sub_integral_le_exp τ (α + 1) V
    hv hκ0 hκ (half_pos hη)
  refine ⟨c, hc, ?_⟩
  filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hη)), eventually_gt_atTop 0,
    hM.eventually (ge_mem_nhds (lt_add_one α))] with N hN hN0 hMN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  set P := Measure.pi fun a : Fin (M N) => Measure.pi (μ N a) with hP
  have hint : Integrable (fun x => (N : ℝ)⁻¹ * 𝓧[κ, C, N, x]) P :=
    (integrable_log_max_ncard_patternField_mem (neg_nonpos.2 (mul_nonneg hκ0 N.cast_nonneg)) hC
      P).const_mul _
  have hmean : |∫ x, (N : ℝ)⁻¹ * 𝓧[κ, C, N, x] ∂P - L| < η / 2 := by
    refine lt_of_le_of_lt ?_ hN
    have e := integral_sub hint (integrable_const (μ := P) L)
    rw [integral_const, probReal_univ, one_smul] at e
    rw [← e]
    exact abs_integral_le_integral_abs
  refine (measureReal_mono fun x hx => ?_).trans (h N (M N) C (fun a => μ N a)
    (fun a => hsub N a) (fun a => hvar N a) ((div_le_iff₀ hN').1 hMN) hC hCτ)
  rw [integral_const_mul] at hmean
  have htri := abs_sub_le ((N : ℝ)⁻¹ * 𝓧[κ, C, N, x]) ((N : ℝ)⁻¹ * ∫ y, 𝓧[κ, C, N, y] ∂P) L
  have h2 : η / 2 ≤ |(N : ℝ)⁻¹ * (𝓧[κ, C, N, x] - ∫ y, 𝓧[κ, C, N, y] ∂P)| := by
    rw [mul_sub]
    have : η ≤ |(N : ℝ)⁻¹ * 𝓧[κ, C, N, x] - L| := hx
    linarith
  rwa [abs_mul, abs_inv, Nat.abs_cast, le_inv_mul_iff₀ hN', mul_comm] at h2

/-- **An exponential bound for the distance to the limit**, at every density, for Gaussian
patterns: if `M N / N → α`, then `N⁻¹` times the truncated logarithm of the fraction of the
solutions differs from `max (-κ) 𝒫_C(α)` by at least `η` with probability at most `2 exp (-c N)`,
for some `c > 0` and all large `N`. -/
theorem exists_forall_eventually_measureReal_le_abs_log_max_ncard_sub_le_exp
    (hC : MeasurableSet C) (hCτ : Ici τ ⊆ C) (hκ0 : 0 ≤ κ) (hκ : κ < Real.log 2)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (hη : 0 < η) : ∃ c : ℝ, 0 < c ∧
      ∀ᶠ N : ℕ in atTop, patternLaw[M N, N].real {x | η ≤ |(N : ℝ)⁻¹ * 𝓧[κ, C, N, x] -
        (max ((-κ : ℝ) : EReal) (perceptronWeightParisiValue (C.indicator 1) α)).toReal|}
          ≤ 2 * Real.exp (-(c * N)) :=
  exists_forall_eventually_measureReal_le_abs_sub_le_exp (μ := fun _ _ _ => gaussianReal 0 1)
    (V := 1) one_pos (fun _ _ _ => hasSubgaussianMGF_id_gaussianReal 1)
    (fun _ _ _ => integral_sq_gaussianReal_zero_one.ge) hC hCτ hκ0 hκ hM
    (tendsto_integral_abs_log_max_ncard_sub hC hCτ hκ0 hκ hM) hη

/-- **The same bound for independent sub-Gaussian patterns of variance `1`**, for example random
signs, if the boundary of `C` is a null set for the Gaussian law. The limit is that of Gaussian
patterns. -/
theorem exists_forall_eventually_measureReal_abs_log_max_ncard_le_exp_of_subgaussian
    {V : ℝ≥0} {μ : ∀ N : ℕ, ℕ → Fin N → Measure ℝ} [∀ N a i, IsProbabilityMeasure (μ N a i)]
    (hsub : ∀ N a i, HasSubgaussianMGF id V (μ N a i)) (hvar : ∀ N a i, ∫ y, y ^ 2 ∂μ N a i = 1)
    (hC : MeasurableSet C) (hCτ : Ici τ ⊆ C) (hC0 : gaussianReal 0 1 (frontier C) = 0)
    (hκ0 : 0 ≤ κ) (hκ : κ < Real.log 2)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (hη : 0 < η) : ∃ c : ℝ, 0 < c ∧
      ∀ᶠ N : ℕ in atTop, (Measure.pi fun a : Fin (M N) => Measure.pi (μ N a)).real
        {x | η ≤ |(N : ℝ)⁻¹ * 𝓧[κ, C, N, x] -
          (max ((-κ : ℝ) : EReal) (perceptronWeightParisiValue (C.indicator 1) α)).toReal|}
            ≤ 2 * Real.exp (-(c * N)) := by
  have h3 (N : ℕ) (a : ℕ) (i : Fin N) :
      Integrable (fun x => |x| ^ 3) (μ N a i) ∧ ∫ x, |x| ^ 3 ∂μ N a i ≤ 12 * Real.exp (V / 2) := by
    have hexp (t : ℝ) : Integrable (fun x => Real.exp (t * x)) (μ N a i) :=
      (hsub N a i).integrable_exp_mul t
    have hle (x : ℝ) : |x| ^ 3 ≤ 6 * (Real.exp (1 * x) + Real.exp (-1 * x)) := by
      have h := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) 3
      have h' : Real.exp |x| ≤ Real.exp (1 * x) + Real.exp (-1 * x) := by
        rw [one_mul, neg_one_mul]
        rcases abs_cases x with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
        · exact le_add_of_nonneg_right (Real.exp_pos _).le
        · exact le_add_of_nonneg_left (Real.exp_pos _).le
      norm_num [Nat.factorial] at h h' ⊢
      linarith
    have hi := ((hexp 1).add (hexp (-1))).const_mul 6
    have h3 : Integrable (fun x => |x| ^ 3) (μ N a i) :=
      hi.mono' (by fun_prop) (.of_forall fun x => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact hle x)
    refine ⟨h3, (integral_mono h3 hi hle).trans ?_⟩
    have hb (t : ℝ) (ht : t ^ 2 = 1) : ∫ x, Real.exp (t * x) ∂μ N a i ≤ Real.exp (V / 2) := by
      simpa [mgf, ht] using (hsub N a i).mgf_le t
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add (hexp 1) (hexp (-1))]
    linarith [hb 1 (one_pow 2), hb (-1) (neg_one_sq)]
  exact exists_forall_eventually_measureReal_le_abs_sub_le_exp one_pos hsub
    (fun N a i => (hvar N a i).ge) hC hCτ hκ0 hκ hM
    (tendsto_integral_abs_log_max_ncard_sub_of_moments (fun N a i => (h3 N a i).1)
      (fun N a i => (h3 N a i).2) (fun N a i => (hsub N a i).integral_eq_zero) hvar hC hCτ hC0
      hκ0 hκ hM) hη

end SpinGlasses

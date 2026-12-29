/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IndependentEnergyConcentration
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternLawUniversality
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricFormula
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreeEnergyLimit
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.GaussianFields
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# An upper bound for the number of solutions of the Ising perceptron

Let `C` be a set of real numbers. A configuration `σ` in `{-1, 1}^N` is a solution for the patterns
`x a` if all fields `N^{-1/2} σ · x a` are in `C`. For the half-line `C = [τ, ∞)` the solutions are
the points of the discrete cube in an intersection of `M` random half-spaces.

If `f` is nonnegative on `C`, then every solution contributes at least `1` to the partition function
`∑ σ, exp (∑ a, f (field a))`. So the Parisi formula for the activation `f` bounds the number of
solutions: with `α N` or more patterns, it is at most `exp (N a)` for every
`a > 𝒫_f(α) + log 2`, outside an event whose probability is exponentially small in `N`. If the
value `𝒫_f(α) + log 2` is negative, there is no solution. All values of `α` are allowed, and `f` is
free: a natural choice is `f = 0` on `C` and `f = -β` elsewhere, with a large penalty `β`.

The value `𝒫_f(α) + log 2` is at most the replica-symmetric value `perceptronRSFunctional f α r s`,
for every `r ≥ 0` and `s = 𝔼 tanh² (z √r)`. Talagrand's replica-symmetric value (9.108) is
relative to the number `2^N` of all configurations, so it is the replica-symmetric value here minus
`log 2`, for `exp f = 1_[τ, ∞)`; there `𝔼 log ch(z √q)` is a misprint for `𝔼 log ch(z √r)`.

## Main results

* `SpinGlasses.exists_forall_measureReal_exp_le_ncard_patternField_mem_le`: the bound of the number
  of solutions for Gaussian patterns and a bounded function `f`.
* `SpinGlasses.exists_forall_measureReal_exp_le_ncard_patternField_mem_le_of_moments`: the same for
  patterns with independent entries of mean `0`, variance `1` and a finite third moment, if `f` is
  continuous at almost every point.
* `SpinGlasses.tendsto_measureReal_exp_le_ncard_patternField_mem`: for Gaussian patterns and `f` of
  linear growth the probability tends to `0`.
* `SpinGlasses.exists_forall_measureReal_exists_patternField_mem_le_of_lt_neg_log_two`: no solution
  if the variational value is less than `-log 2`.
* `SpinGlasses.exists_forall_measureReal_exists_patternField_mem_le`: no solution if the
  replica-symmetric value is negative.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. II, Section 9.6.
* OpenAI, *The free energy of the Ising random perceptron*, 2026, Theorems 2.3 and 8.5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped NNReal

namespace SpinGlasses

variable {f : ℝ → ℝ} {C : Set ℝ} {α a K : ℝ}

/-- **The number of solutions is at most the partition function,** if `f` is nonnegative on `C`. -/
theorem ncard_patternField_mem_le (hC : ∀ y ∈ C, 0 ≤ f y) {N M : ℕ} (x : Fin M → Fin N → ℝ) :
    ({σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C}.ncard : ℝ) ≤
      Real.exp (perceptronFreeEnergy f x + N * Real.log 2) := by
  classical
  rw [← log_sum_exp_eq_perceptronFreeEnergy_add, Real.exp_log
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty), Set.ncard_eq_toFinset_card']
  simp only [inv_sqrt_mul_sum_eq_patternField]
  calc (({σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C}.toFinset.card : ℕ) : ℝ)
      = ∑ σ ∈ {σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C}.toFinset, (1 : ℝ) := by simp
    _ ≤ ∑ σ ∈ {σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C}.toFinset,
          Real.exp (∑ a, f patternField[N, σ, x a]) :=
        Finset.sum_le_sum fun σ hσ => Real.one_le_exp
          (Finset.sum_nonneg fun a _ => hC _ ((Set.mem_toFinset.1 hσ) a))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => (Real.exp_pos _).le

/-- **More patterns have fewer solutions:** the probability of at least `c` solutions is
nonincreasing in the number of patterns, for independent patterns with any laws `ν b`. -/
theorem measureReal_le_ncard_patternField_mem_anti {N m M : ℕ} (hm : m ≤ M)
    (ν : ℕ → Measure (Fin N → ℝ)) [∀ b, IsProbabilityMeasure (ν b)] (C : Set ℝ) (c : ℝ) :
    (Measure.pi fun b : Fin M => ν b).real
        {x | c ≤ ({σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C}.ncard : ℝ)} ≤
      (Measure.pi fun b : Fin m => ν b).real
        {x | c ≤ ({σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C}.ncard : ℝ)} := by
  have h : MeasurePreserving (fun (x : Fin M → Fin N → ℝ) b => x (Fin.castLE hm b))
      (Measure.pi fun b : Fin M => ν b) (Measure.pi fun b : Fin m => ν b) :=
    ⟨by fun_prop, Measure.pi_map_comp_of_injective _ (Fin.castLE_injective hm)⟩
  refine ENNReal.toReal_mono (measure_ne_top _ _) (le_trans (measure_mono fun x hx => ?_)
    ((Measure.le_map_apply h.measurable.aemeasurable _).trans_eq (by rw [h.map_eq])))
  refine le_trans (Set.mem_ofPred.1 hx) (Nat.cast_le.2 (Set.ncard_le_ncard (fun σ hσ b => ?_)
    (Set.toFinite _)))
  exact hσ (Fin.castLE hm b)

/-- **The free energy of a bounded activation function is sub-Gaussian** for independent patterns
with any laws: it is a function of `M` independent patterns, and one pattern changes it by at most
`2 K`. The statement holds for every number `v ≥ M K ^ 2`, so that `v` may be chosen positive. -/
theorem hasSubgaussianMGF_perceptronFreeEnergy_sub_integral {N M : ℕ}
    (ν : Fin M → Measure (Fin N → ℝ)) [∀ a, IsProbabilityMeasure (ν a)] (hf : Measurable f)
    (hK : ∀ y, |f y| ≤ K)
    {v : ℝ≥0} (hv : M * K ^ 2 ≤ v) :
    HasSubgaussianMGF (fun x => perceptronFreeEnergy f x -
      ∫ y, perceptronFreeEnergy f y ∂Measure.pi ν) v
      (Measure.pi ν) := by
  have h := hasSubgaussianMGF_log_sum_exp_add_sum_sub_integral (μ := ν)
    (C := fun _ => K) (g := fun _ (σ : Fin N → ℤˣ) x => f patternField[N, σ, x]) (v := v)
    (fun _ σ => hf.comp (by fun_prop)) (fun _ _ _ => hK _) (fun _ => -Real.log (2 ^ N))
    (by simpa using hv)
  simpa only [perceptronFreeEnergy_eq_log_sum_exp] using h

/-- **Exponential concentration of the free energy** for a bounded activation function and
independent patterns with any laws. -/
theorem measureReal_le_perceptronFreeEnergy_sub_integral_le {N M : ℕ}
    (ν : Fin M → Measure (Fin N → ℝ)) [∀ a, IsProbabilityMeasure (ν a)] (hf : Measurable f)
    (hK : ∀ y, |f y| ≤ K)
    {ε v : ℝ} (hε : 0 ≤ ε) (hv : M * K ^ 2 ≤ v) :
    (Measure.pi ν).real {x | ε ≤ perceptronFreeEnergy f x -
        ∫ y, perceptronFreeEnergy f y ∂Measure.pi ν} ≤
      Real.exp (-ε ^ 2 / (2 * v)) := by
  lift v to ℝ≥0 using le_trans (by positivity) hv
  exact (hasSubgaussianMGF_perceptronFreeEnergy_sub_integral ν hf hK hv).measure_ge_le hε

/-- **The number of solutions, from the limit of the mean free energy.** Let the patterns be
independent with the laws `P N b` in dimension `N`, and let the mean free energy per spin with
`⌈α N⌉` patterns have a limit smaller than `a - log 2`. Then the probability that `M ≥ α N` patterns
have at least `exp (N a)` solutions is exponentially small in `N`, uniformly in `M`. -/
theorem exists_forall_measureReal_exp_le_ncard_le_of_tendsto {P : ∀ N : ℕ, ℕ → Measure (Fin N → ℝ)}
    [∀ N b, IsProbabilityMeasure (P N b)] (hf : Measurable f) (hK : ∀ y, |f y| ≤ K)
    (hC : ∀ y ∈ C, 0 ≤ f y) (hα : 0 ≤ α) {L : ℝ} (hL : L + Real.log 2 < a)
    (hlim : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f x
      ∂(Measure.pi fun b : Fin ⌈α * N⌉₊ => P N b)) atTop (𝓝 L)) :
    ∃ A > 0, ∀ N M : ℕ, α * N ≤ M → (Measure.pi fun b : Fin M => P N b).real
      {x | Real.exp (N * a) ≤
        ({σ : Fin N → ℤˣ | ∀ b, patternField[N, σ, x b] ∈ C}.ncard : ℝ)} ≤
          A * Real.exp (-(N / A)) := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  set δ : ℝ := (a - Real.log 2 - L) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set c : ℝ := δ ^ 2 / (2 * ((α + 1) * (K + 1) ^ 2)) with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((hlim.eventually_lt_const (lt_add_of_pos_right L hδ0)).and
    (eventually_ge_atTop 1))
  refine ⟨Real.exp N₀ + c⁻¹, by positivity, fun N M hM => ?_⟩
  have hA1 : 1 ≤ Real.exp N₀ + c⁻¹ :=
    (Real.one_le_exp N₀.cast_nonneg).trans (le_add_of_nonneg_right (inv_pos.2 hc0).le)
  rcases lt_or_ge N N₀ with hN | hN
  · -- for small `N` the right-hand side is at least `1`
    refine measureReal_le_one.trans ?_
    calc (1 : ℝ) = Real.exp N₀ * Real.exp (-N₀) := by rw [← Real.exp_add]; simp
      _ ≤ _ := by
        gcongr
        · exact le_add_of_nonneg_right (inv_pos.2 hc0).le
        · exact (div_le_self N.cast_nonneg hA1).trans (Nat.cast_le.2 hN.le)
  · obtain ⟨hlt, hN1⟩ := hN₀ N hN
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN1
    have hm : (⌈α * N⌉₊ : ℝ) ≤ (α + 1) * N := by
      have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ α * N)).le
      have : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN1
      linarith
    calc _ ≤ _ := measureReal_le_ncard_patternField_mem_anti (Nat.ceil_le.2 hM) (P N) C _
      _ ≤ (Measure.pi fun b : Fin ⌈α * N⌉₊ => P N b).real {x | N * δ ≤ perceptronFreeEnergy f x -
            ∫ y, perceptronFreeEnergy f y ∂Measure.pi fun b : Fin ⌈α * N⌉₊ => P N b} := by
        refine measureReal_mono fun x hx => ?_
        have h1 := Real.exp_le_exp.1 ((Set.mem_ofPred.1 hx).trans (ncard_patternField_mem_le hC x))
        rw [inv_mul_lt_iff₀ hN0] at hlt
        have h2 : (N : ℝ) * a = N * L + N * Real.log 2 + 2 * (N * δ) := by rw [hδ]; ring
        simp only [Set.mem_ofPred]
        linarith
      _ ≤ Real.exp (-(N * δ) ^ 2 / (2 * ((α + 1) * N * (K + 1) ^ 2))) :=
        measureReal_le_perceptronFreeEnergy_sub_integral_le (fun b : Fin ⌈α * N⌉₊ => P N b)
          hf hK (by positivity)
        (by
          gcongr
          linarith)
      _ = Real.exp (-(N / c⁻¹)) := by rw [hc]; congr 1; field_simp
      _ ≤ 1 * Real.exp (-(N / (Real.exp N₀ + c⁻¹))) := by
        rw [one_mul]
        gcongr
        exact le_add_of_nonneg_left (Real.exp_pos _).le
      _ ≤ _ := by gcongr

/-- **The number of solutions of the Ising perceptron with Gaussian patterns.** Let `f` be bounded,
measurable and nonnegative on `C`, and let `a > 𝒫_f(α) + log 2`. The probability that `M ≥ α N`
patterns have at least `exp (N a)` solutions is exponentially small in `N`, uniformly in `M`. -/
theorem exists_forall_measureReal_exp_le_ncard_patternField_mem_le (hf : Measurable f)
    (hK : ∀ y, |f y| ≤ K) (hC : ∀ y ∈ C, 0 ≤ f y) (hα : 0 ≤ α)
    (ha : perceptronParisiValue f α + Real.log 2 < a) :
    ∃ A > 0, ∀ N M : ℕ, α * N ≤ M → patternLaw[M, N].real
      {x | Real.exp (N * a) ≤
        ({σ : Fin N → ℤˣ | ∀ b, patternField[N, σ, x b] ∈ C}.ncard : ℝ)} ≤
          A * Real.exp (-(N / A)) :=
  exists_forall_measureReal_exp_le_ncard_le_of_tendsto
    (P := fun N _ => Measure.pi fun _ : Fin N => gaussianReal 0 1) hf hK hC hα ha
    (tendsto_integral_perceptronFreeEnergy hf (isBigO_one_add_abs_of_forall_abs_le hK) hα
      (tendsto_natCeil_mul_natCast_div hα))

/-- **The number of solutions for general patterns,** for example with random signs: the entries of
the patterns are independent with mean `0`, variance `1` and third absolute moments at most `m`, and
`f` is continuous at almost every point. The bound is the same as for Gaussian patterns. -/
theorem exists_forall_measureReal_exp_le_ncard_patternField_mem_le_of_moments {m : ℝ}
    {μ : ∀ N : ℕ, ℕ → Fin N → Measure ℝ} [∀ N a i, IsProbabilityMeasure (μ N a i)]
    (h3 : ∀ N a i, Integrable (fun x => |x| ^ 3) (μ N a i))
    (hm : ∀ N a i, ∫ x, |x| ^ 3 ∂μ N a i ≤ m)
    (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hf : Measurable f) (hK : ∀ y, |f y| ≤ K)
    (hc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt f x) (hC : ∀ y ∈ C, 0 ≤ f y) (hα : 0 ≤ α)
    (ha : perceptronParisiValue f α + Real.log 2 < a) :
    ∃ A > 0, ∀ N M : ℕ, α * N ≤ M →
      (Measure.pi fun b : Fin M => Measure.pi (μ N b)).real
        {x | Real.exp (N * a) ≤
          ({σ : Fin N → ℤˣ | ∀ b, patternField[N, σ, x b] ∈ C}.ncard : ℝ)} ≤
            A * Real.exp (-(N / A)) :=
  exists_forall_measureReal_exp_le_ncard_le_of_tendsto
    (P := fun N b => Measure.pi (μ N b)) hf hK hC hα ha
    (tendsto_integral_perceptronFreeEnergy_of_moments h3 hm h1 h2 hf hK hc hα
      (tendsto_natCeil_mul_natCast_div hα))

/-- **The number of solutions for functions of linear growth.** For Gaussian patterns the function
`f` need not be bounded. The probability of `exp (N a)` solutions tends to `0`, here without a
rate, for every sequence `M N` of numbers of patterns with `M N ≥ α N` eventually. -/
theorem tendsto_measureReal_exp_le_ncard_patternField_mem {M : ℕ → ℕ} (hf : Measurable f)
    (hfO : f =O[⊤] fun x => 1 + |x|) (hC : ∀ y ∈ C, 0 ≤ f y) (hα : 0 ≤ α)
    (hM : ∀ᶠ N : ℕ in atTop, α * N ≤ M N) (ha : perceptronParisiValue f α + Real.log 2 < a) :
    Tendsto (fun N : ℕ => patternLaw[M N, N].real {x | Real.exp (N * a) ≤
      ({σ : Fin N → ℤˣ | ∀ b, patternField[N, σ, x b] ∈ C}.ncard : ℝ)}) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_
    (tendsto_measureReal_perceptronFreeEnergy_sub hf hfO hα (tendsto_natCeil_mul_natCast_div hα)
      (sub_pos.2 ha))
  filter_upwards [hM, eventually_gt_atTop 0] with N hN hN0
  refine (measureReal_le_ncard_patternField_mem_anti (Nat.ceil_le.2 hN)
    (fun _ => Measure.pi fun _ : Fin N => gaussianReal 0 1) C _).trans
    (measureReal_mono fun x hx => ?_)
  have h1 := Real.exp_le_exp.1 ((Set.mem_ofPred.1 hx).trans (ncard_patternField_mem_le hC x))
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have h2 : a ≤ (N : ℝ)⁻¹ * perceptronFreeEnergy f x + Real.log 2 := by
    refine le_of_mul_le_mul_left (h1.trans_eq ?_) hN'
    field_simp
  rw [Set.mem_ofPred]
  refine le_trans ?_ (le_abs_self _)
  linarith

/-! ### No solution -/

/-- There is a solution if and only if the number of solutions is at least `exp (N 0)`. -/
theorem exists_patternField_mem_iff {N M : ℕ} (x : Fin M → Fin N → ℝ) (C : Set ℝ) :
    (∃ σ : Fin N → ℤˣ, ∀ b, patternField[N, σ, x b] ∈ C) ↔ Real.exp (N * 0) ≤
      ({σ : Fin N → ℤˣ | ∀ b, patternField[N, σ, x b] ∈ C}.ncard : ℝ) := by
  rw [mul_zero, Real.exp_zero, Nat.one_le_cast]
  exact (Set.ncard_pos (s := {σ : Fin N → ℤˣ | ∀ b, patternField[N, σ, x b] ∈ C})).symm

/-- **No solution if the variational value is less than `-log 2`.** Let `f` be bounded, measurable
and nonnegative on `C`. If `𝒫_f(α) < -log 2`, then the probability that `M ≥ α N` Gaussian patterns
have a solution is exponentially small in `N`, uniformly in `M`. -/
theorem exists_forall_measureReal_exists_patternField_mem_le_of_lt_neg_log_two (hf : Measurable f)
    (hK : ∀ y, |f y| ≤ K) (hC : ∀ y ∈ C, 0 ≤ f y) (hα : 0 ≤ α)
    (hlt : perceptronParisiValue f α < -Real.log 2) :
    ∃ A > 0, ∀ N M : ℕ, α * N ≤ M → patternLaw[M, N].real
      {x | ∃ σ : Fin N → ℤˣ, ∀ b, patternField[N, σ, x b] ∈ C} ≤ A * Real.exp (-(N / A)) := by
  simp only [exists_patternField_mem_iff]
  exact exists_forall_measureReal_exp_le_ncard_patternField_mem_le hf hK hC hα (by linarith)

/-- **An upper bound of the capacity.** Let `f` be bounded, measurable and nonnegative on `C`, for
example `f = 0` on `C` and `f = -β` elsewhere. If the replica-symmetric value of `f` at the density
`α` is negative for some `r ≥ 0` and `s = 𝔼 tanh² (z √r)`, then the probability that `M ≥ α N`
Gaussian patterns have a solution is exponentially small in `N`, uniformly in `M`. The second
replica-symmetric equation is not needed, and `α` need not be small. -/
theorem exists_forall_measureReal_exists_patternField_mem_le (hf : Measurable f)
    (hK : ∀ y, |f y| ≤ K) (hC : ∀ y ∈ C, 0 ≤ f y) (hα : 0 ≤ α) {r s : ℝ} (hr : 0 ≤ r)
    (hs : s = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1)
    (hneg : perceptronRSFunctional f α r s < 0) :
    ∃ A > 0, ∀ N M : ℕ, α * N ≤ M → patternLaw[M, N].real
      {x | ∃ σ : Fin N → ℤˣ, ∀ b, patternField[N, σ, x b] ∈ C} ≤ A * Real.exp (-(N / A)) := by
  obtain ⟨hi, he⟩ := integrable_and_integrable_exp_of_isBigO hf
    (isBigO_one_add_abs_of_forall_abs_le hK)
  exact exists_forall_measureReal_exists_patternField_mem_le_of_lt_neg_log_two hf hK hC hα (by
    linarith [perceptronParisiValue_le_perceptronRSFunctional_sub_log_two hf hi he hα hr hs])

/-- **An upper bound of the capacity for general patterns,** for example with random signs: as in
`exists_forall_measureReal_exists_patternField_mem_le`, if `f` is continuous at almost every
point. -/
theorem exists_forall_measureReal_exists_patternField_mem_le_of_moments {m : ℝ}
    {μ : ∀ N : ℕ, ℕ → Fin N → Measure ℝ} [∀ N a i, IsProbabilityMeasure (μ N a i)]
    (h3 : ∀ N a i, Integrable (fun x => |x| ^ 3) (μ N a i))
    (hm : ∀ N a i, ∫ x, |x| ^ 3 ∂μ N a i ≤ m)
    (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hf : Measurable f) (hK : ∀ y, |f y| ≤ K)
    (hc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt f x) (hC : ∀ y ∈ C, 0 ≤ f y) (hα : 0 ≤ α)
    {r s : ℝ} (hr : 0 ≤ r) (hs : s = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1)
    (hneg : perceptronRSFunctional f α r s < 0) :
    ∃ A > 0, ∀ N M : ℕ, α * N ≤ M →
      (Measure.pi fun b : Fin M => Measure.pi (μ N b)).real
        {x | ∃ σ : Fin N → ℤˣ, ∀ b, patternField[N, σ, x b] ∈ C} ≤ A * Real.exp (-(N / A)) := by
  obtain ⟨hi, he⟩ := integrable_and_integrable_exp_of_isBigO hf
    (isBigO_one_add_abs_of_forall_abs_le hK)
  simp only [exists_patternField_mem_iff]
  exact exists_forall_measureReal_exp_le_ncard_patternField_mem_le_of_moments h3 hm h1 h2 hf hK hc
    hC hα <| by
      linarith [perceptronParisiValue_le_perceptronRSFunctional_sub_log_two hf hi he hα hr hs]

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianTrigonometric
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternLimit

/-!
# Concentration of the overlap for activation functions of linear growth

This file relates constant minimizers of the variational problem of the Ising perceptron to the
concentration of the overlap `R₁₂` of two replicas, for activation functions of linear growth. No
smoothness and no compact support are necessary. The Gibbs measure contains extra patterns with the
weak activation functions `ε a sin` and `ε b cos`. Their number is a positive fraction of the number
of spins, and `ε → 0` after `N → ∞`.

For standard Gaussian variables `X`, `Y` with the covariance `r` we have
`𝔼 sin X sin Y = e⁻¹ sinh r` and `𝔼 cos X cos Y = e⁻¹ cosh r`. So the two types of weak patterns
give the limits of the means of `sinh R₁₂` and `cosh R₁₂`. These two numbers decide whether the
overlap concentrates at `c`, because `(R - c)² ≤ 2 (cosh c cosh R - sinh c sinh R - 1)`.

## Main results

* `SpinGlasses.tendsto_integral_sq_overlap_sub_weak_patterns`: if all minimizers are equal to the
  constant `c` almost everywhere, then `𝔼⟨(R₁₂ - c)²⟩ → 0`.
* `SpinGlasses.exists_seq_tendsto_integral_sq_overlap_sub_weak_patterns`: the same for a sequence
  `ε = e N → 0`.
* `SpinGlasses.isMinimizer_const_of_tendsto_integral_sq_overlap_sub_weak_patterns`: if the overlap
  concentrates at `c`, then the constant path `c` is a minimizer.
* `SpinGlasses.tendsto_integral_sq_overlap_sub_weak_patterns_iff`: the equivalence, if the minimizer
  is unique almost everywhere.

The case of one activation function is in `WeakPatternCriterion.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Function Asymptotics

namespace SpinGlasses

open scoped IsingPerturbation

/-- The square of a difference in terms of hyperbolic functions. -/
private theorem sq_sub_le_cosh_sinh (x c : ℝ) :
    (x - c) ^ 2 ≤ -2 + 2 * Real.cosh c * Real.cosh x + -(2 * Real.sinh c) * Real.sinh x := by
  have h := Real.one_add_sq_div_two_le_cosh (x - c)
  rw [Real.cosh_sub] at h
  linarith

variable {Θ : Type*} [Finite Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ] {ν : Measure Θ}
  [IsProbabilityMeasure ν] {f u K : Θ → ℝ → ℝ} {B α a b c : ℝ} {M : ℕ → ℕ} {i j : Θ}

omit [Finite Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ] in
/-- The overlap functions of the types `i` and `j` with the weak functions `a sin` and `b cos`. -/
private theorem exists_overlapFunction_sin_cos (hi : u i = fun x => a * Real.sin x)
    (hj : u j = fun x => b * Real.cos x) (h0 : ∀ θ, θ ≠ i → θ ≠ j → u θ = 0) (hb : b ≠ 0) :
    ∃ K : Θ → ℝ → ℝ, (∀ θ, Continuous (K θ)) ∧ (∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r) ∧
      (∀ r, K i r = a ^ 2 * Real.exp (-1) * Real.sinh r) ∧
      ∀ r, K j r = b ^ 2 * Real.exp (-1) * Real.cosh r := by
  have key (r : ℝ) (hr : r ∈ Icc (-1 : ℝ) 1) :
      (∫ z : ℝ × ℝ, (a * Real.sin z.1) * (a * Real.sin (r * z.1 + √(1 - r ^ 2) * z.2))
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = a ^ 2 * Real.exp (-1) * Real.sinh r) ∧
      ∫ z : ℝ × ℝ, (b * Real.cos z.1) * (b * Real.cos (r * z.1 + √(1 - r ^ 2) * z.2))
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = b ^ 2 * Real.exp (-1) * Real.cosh r := by
    obtain ⟨h1, h2, h3, h4⟩ := hasGaussianLaw_prodMk_mul_add_sqrt_mul hr
    have h5 : ∫ z : ℝ × ℝ, z.1 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = 0 := by
      simpa using integral_fun_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1) fun x : ℝ => x
    have h6 : Var[fun z : ℝ × ℝ => z.1; (gaussianReal 0 1).prod (gaussianReal 0 1)] = 1 := by
      have h := (measurePreserving_fst (μ := gaussianReal 0 1)
        (ν := gaussianReal 0 1)).variance_fun_comp (f := fun x : ℝ => x) (by fun_prop)
      simpa using h
    obtain ⟨h7, h8⟩ := h1.integral_cos_mul_cos_and_integral_sin_mul_sin h5 h2
    rw [h6, h3, h4, show -(1 + 1 : ℝ) / 2 = -1 by norm_num] at h7 h8
    simp only [mul_mul_mul_comm a, mul_mul_mul_comm b, integral_const_mul, h7, h8]
    constructor <;> ring
  have hij : i ≠ j := fun hij => hb (by
    have h := congrFun (hi.symm.trans (hij ▸ hj)) 0
    simpa using h.symm)
  have hex (θ : Θ) : ∃ k : ℝ → ℝ, Continuous k ∧ (∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = k r) ∧
      (θ = i → ∀ r, k r = a ^ 2 * Real.exp (-1) * Real.sinh r) ∧
      (θ = j → ∀ r, k r = b ^ 2 * Real.exp (-1) * Real.cosh r) := by
    by_cases h1 : θ = i
    · exact ⟨fun r => a ^ 2 * Real.exp (-1) * Real.sinh r, by fun_prop, fun r hr => by
        rw [h1, hi]; exact (key r hr).1, fun _ _ => rfl, fun h => (hij (h1.symm.trans h)).elim⟩
    by_cases h2 : θ = j
    · exact ⟨fun r => b ^ 2 * Real.exp (-1) * Real.cosh r, by fun_prop, fun r hr => by
        rw [h2, hj]; exact (key r hr).2, fun h => (h1 h).elim, fun _ _ => rfl⟩
    · exact ⟨fun _ => 0, continuous_const, fun r _ => by simp [h0 θ h1 h2],
        fun h => (h1 h).elim, fun h => (h2 h).elim⟩
  choose K hKc hK hKi hKj using hex
  exact ⟨K, hKc, hK, hKi i rfl, hKj j rfl⟩

omit [Finite Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ] in
/-- The weak functions are measurable and have a common bound. -/
private theorem measurable_and_abs_le_sin_cos (hi : u i = fun x => a * Real.sin x)
    (hj : u j = fun x => b * Real.cos x) (h0 : ∀ θ, θ ≠ i → θ ≠ j → u θ = 0) :
    (∀ θ, Measurable (u θ)) ∧ ∀ θ x, |u θ x| ≤ |a| + |b| := by
  refine ⟨fun θ => ?_, fun θ x => ?_⟩ <;> by_cases h1 : θ = i
  · rw [h1, hi]; fun_prop
  · by_cases h2 : θ = j
    · rw [h2, hj]; fun_prop
    · rw [h0 θ h1 h2]; exact measurable_zero
  · rw [h1, hi, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one x)).trans
      (le_add_of_nonneg_right (abs_nonneg _))
  · by_cases h2 : θ = j
    · rw [h2, hj, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one x)).trans
        (le_add_of_nonneg_left (abs_nonneg _))
    · rw [h0 θ h1 h2, Pi.zero_apply, abs_zero]
      positivity

/-- **The overlap concentrates if all minimizers are equal to one constant.** Let the activation
functions `f θ` have linear growth. Let `i` and `j` be two types of positive probability with
`f i = f j = 0`, which get the weak activation functions `ε a sin` and `ε b cos`. If every minimizer
of the variational problem for `f` is equal to `c` almost everywhere, then `𝔼⟨(R₁₂ - c)²⟩ → 0`,
first for `N → ∞` and then for `ε → 0`. -/
theorem tendsto_integral_sq_overlap_sub_weak_patterns
    (hf : ∀ θ, f θ ∈ measurableLinearGrowth) (hfi : f i = 0) (hfj : f j = 0)
    (hi : u i = fun x => a * Real.sin x) (hj : u j = fun x => b * Real.cos x)
    (h0 : ∀ θ, θ ≠ i → θ ≠ j → u θ = 0) (ha : a ≠ 0) (hb : b ≠ 0) (hνi : ν.real {i} ≠ 0)
    (hνj : ν.real {j} ≠ 0) (hα : 0 < α) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (h : ∀ p, IsMonotonePath 1 p →
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p =
        randomPerceptronParisiValue ν f α → ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 1), p r = c) :
    Tendsto (fun q : ℝ × ℕ => ∫ x, ∫ σ, ∫ σ', (overlap[q.2, σ, σ'] - c) ^ 2
        ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]
        ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * u θ x, x]
        ∂(Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2])) ((𝓝[≠] 0).curry atTop)
      (𝓝 0) := by
  obtain ⟨K, hKc, hK, hKi, hKj⟩ := exists_overlapFunction_sin_cos hi hj h0 hb
  obtain ⟨hu, hB⟩ := measurable_and_abs_le_sin_cos hi hj h0
  have hfu (θ : Θ) : f θ = 0 ∨ u θ = 0 := by
    by_cases h1 : θ = i
    · exact .inl (h1 ▸ hfi)
    · by_cases h2 : θ = j
      exacts [.inl (h2 ▸ hfj), .inr (h0 θ h1 h2)]
  have hm (ε : ℝ) : Measurable (uncurry fun θ x => f θ x + ε * u θ x) :=
    measurable_from_prod_countable_right fun θ => (hf θ).1.add ((hu θ).const_mul ε)
  have hp {k : ℝ → ℝ} (p : ℝ → ℝ) (hp : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 1), p r = c) :
      ∫ r in (0 : ℝ)..1, k (p r) = k c := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact (integral_congr_ae (hp.mono fun r h => by rw [h])).trans
      (by simp : ∫ _ in Ioo (0 : ℝ) 1, k c = k c)
  have hsinh := tendsto_integral_overlap_weak_patterns_of_forall_eq hf hfu hu hB hKc hK hα hM hνi
    fun p hpm hpP => hp (k := K i) p (h p hpm hpP)
  have hcosh := tendsto_integral_overlap_weak_patterns_of_forall_eq hf hfu hu hB hKc hK hα hM hνj
    fun p hpm hpP => hp (k := K j) p (h p hpm hpP)
  simp only [hKi, integral_const_mul] at hsinh
  simp only [hKj, integral_const_mul] at hcosh
  have hA : a ^ 2 * Real.exp (-1) ≠ 0 := by positivity
  have hB' : b ^ 2 * Real.exp (-1) ≠ 0 := by positivity
  have h1 := hsinh.const_mul (a ^ 2 * Real.exp (-1))⁻¹
  have h2 := hcosh.const_mul (b ^ 2 * Real.exp (-1))⁻¹
  simp only [inv_mul_cancel_left₀ hA] at h1
  simp only [inv_mul_cancel_left₀ hB'] at h2
  have h3 := ((h2.const_mul (2 * Real.cosh c)).const_add (-2)).add
    (h1.const_mul (-(2 * Real.sinh c)))
  rw [show -2 + 2 * Real.cosh c * Real.cosh c + -(2 * Real.sinh c) * Real.sinh c = 0 by
    linarith [Real.cosh_sq c, sq (Real.cosh c), sq (Real.sinh c)]] at h3
  exact squeeze_zero (fun q => integral_nonneg fun x => integral_nonneg fun σ =>
    integral_nonneg fun σ' => sq_nonneg _) (fun q => integral_typedGibbs_le_add (hm q.1)
      (fun σ σ' => sq_sub_le_cosh_sinh _ c) (M q.2)) h3

/-- **A diagonal sequence of strengths.** In the situation of
`tendsto_integral_sq_overlap_sub_weak_patterns` there are strengths `e N > 0` with `e N → 0` such
that the overlap for `N` spins and the activation functions `f + e N u` concentrates at `c`. So the
weak patterns change the energy by `o(N)`. The rate of `e N` is not given. -/
theorem exists_seq_tendsto_integral_sq_overlap_sub_weak_patterns
    (hf : ∀ θ, f θ ∈ measurableLinearGrowth) (hfi : f i = 0) (hfj : f j = 0)
    (hi : u i = fun x => a * Real.sin x) (hj : u j = fun x => b * Real.cos x)
    (h0 : ∀ θ, θ ≠ i → θ ≠ j → u θ = 0) (ha : a ≠ 0) (hb : b ≠ 0) (hνi : ν.real {i} ≠ 0)
    (hνj : ν.real {j} ≠ 0) (hα : 0 < α) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (h : ∀ p, IsMonotonePath 1 p →
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p =
        randomPerceptronParisiValue ν f α → ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 1), p r = c) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝[>] 0) ∧
      Tendsto (fun N => ∫ x, ∫ σ, ∫ σ', (overlap[N, σ, σ'] - c) ^ 2
        ∂typedGibbs[N, fun θ x => f θ x + e N * u θ x, x]
        ∂typedGibbs[N, fun θ x => f θ x + e N * u θ x, x]
        ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) := by
  have h1 : (𝓝[>] (0 : ℝ)).curry (atTop : Filter ℕ) ≤ (𝓝[≠] 0).curry atTop := fun s hs =>
    (mem_curry_iff.1 hs).filter_mono (nhdsWithin_mono 0 fun _ hx => ne_of_gt (mem_Ioi.1 hx))
  exact Tendsto.exists_seq_tendsto_of_curry (F := fun ε N => ∫ x, ∫ σ, ∫ σ',
    (overlap[N, σ, σ'] - c) ^ 2 ∂typedGibbs[N, fun θ x => f θ x + ε * u θ x, x]
      ∂typedGibbs[N, fun θ x => f θ x + ε * u θ x, x]
      ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N]))
    ((tendsto_integral_sq_overlap_sub_weak_patterns hf hfi hfj hi hj h0 ha hb hνi hνj hα hM
      h).mono_left h1)

/-- A continuous function on `[-1, 1]` differs from its value at `c` by at most `η + C (x - c)²`. -/
private theorem exists_forall_abs_sub_le_add_mul_sq {g : ℝ → ℝ} (hg : Continuous g) (c : ℝ) {η : ℝ}
    (hη : 0 < η) : ∃ C, 0 ≤ C ∧ ∀ x ∈ Icc (-1 : ℝ) 1, |g x - g c| ≤ η + C * (x - c) ^ 2 := by
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1 : ℝ) 1)
    (hg.sub continuous_const : Continuous fun x => g x - g c).continuousOn
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by norm_num))
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 (hg.continuousAt (x := c)) η hη
  refine ⟨A / δ ^ 2, by positivity, fun x hx => ?_⟩
  rcases lt_or_ge |x - c| δ with h1 | h1
  · have h2 := (h (by rwa [Real.dist_eq])).le
    rw [Real.dist_eq] at h2
    exact h2.trans (le_add_of_nonneg_right (by positivity))
  · have h2 : δ ^ 2 ≤ (x - c) ^ 2 := by
      rw [← sq_abs (x - c)]
      exact pow_le_pow_left₀ hδ.le h1 2
    have h3 : A ≤ A / δ ^ 2 * (x - c) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left h2 hA0
    exact (hA x hx).trans (h3.trans (le_add_of_nonneg_left hη.le))

omit [Finite Θ] [MeasurableSingletonClass Θ] in
/-- **If the overlap concentrates at `c`, then the means of continuous functions of the overlap
converge** to their values at `c`. The activation functions may depend on the index. -/
theorem tendsto_integral_comp_overlap_of_tendsto_integral_sq_sub {ι : Type*} {l : Filter ι}
    {N m : ι → ℕ} {F : ι → Θ → ℝ → ℝ} (hF : ∀ n, Measurable (uncurry (F n))) {g : ℝ → ℝ}
    (hg : Continuous g)
    (h : Tendsto (fun n => ∫ x, ∫ σ, ∫ σ', (overlap[N n, σ, σ'] - c) ^ 2 ∂typedGibbs[N n, F n, x]
      ∂typedGibbs[N n, F n, x] ∂(Measure.pi fun _ : Fin (m n) => typedPatternLaw[ν, N n])) l
        (𝓝 0)) :
    Tendsto (fun n => ∫ x, ∫ σ, ∫ σ', g overlap[N n, σ, σ'] ∂typedGibbs[N n, F n, x]
      ∂typedGibbs[N n, F n, x] ∂(Measure.pi fun _ : Fin (m n) => typedPatternLaw[ν, N n])) l
        (𝓝 (g c)) := by
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  obtain ⟨C, hC, hb⟩ := exists_forall_abs_sub_le_add_mul_sq hg c (half_pos hη)
  have h1 : Tendsto (fun n => C * ∫ x, ∫ σ, ∫ σ', (overlap[N n, σ, σ'] - c) ^ 2
      ∂typedGibbs[N n, F n, x] ∂typedGibbs[N n, F n, x]
        ∂(Measure.pi fun _ : Fin (m n) => typedPatternLaw[ν, N n])) l (𝓝 0) := by
    simpa using h.const_mul C
  filter_upwards [h1.eventually_lt_const (half_pos hη)] with n hn
  have h2 := integral_typedGibbs_le_add (ν := ν) (hF n) (N := N n)
    (κ := fun σ σ' => g overlap[N n, σ, σ']) (κ₁ := fun σ σ' => (overlap[N n, σ, σ'] - c) ^ 2)
    (κ₂ := fun _ _ => 0) (a := g c + η / 2) (b := C) (c := 0) (fun σ σ' => by
      have := (abs_le.1 (hb _ (overlap_mem_Icc σ σ'))).2
      linarith) (m n)
  have h3 := integral_typedGibbs_le_add (ν := ν) (hF n) (N := N n)
    (κ := fun _ _ => g c - η / 2) (κ₁ := fun σ σ' => (overlap[N n, σ, σ'] - c) ^ 2)
    (κ₂ := fun σ σ' => g overlap[N n, σ, σ']) (a := 0) (b := C) (c := 1) (fun σ σ' => by
      have := (abs_le.1 (hb _ (overlap_mem_Icc σ σ'))).1
      linarith) (m n)
  simp only [integral_const, probReal_univ, one_smul, zero_mul, add_zero, one_mul] at h2 h3
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- A path with the same means of `sinh` and `cosh` as the constant `c` is equal to `c`. -/
private theorem IsMonotonePath.ae_eq_of_integral_sinh_cosh {T : ℝ} {p : ℝ → ℝ}
    (hp : IsMonotonePath T p) (h1 : ∫ r in (0 : ℝ)..1, Real.sinh (p r) = Real.sinh c)
    (h2 : ∫ r in (0 : ℝ)..1, Real.cosh (p r) = Real.cosh c) :
    ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 1), p r = c := by
  have hi {g : ℝ → ℝ} (hg : Continuous g) :
      Integrable (fun r => g (p r)) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hg.continuousOn
    exact .of_bound (hg.measurable.comp_aemeasurable hp.aemeasurable).aestronglyMeasurable C
      ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => hC _ (hp.mem_Icc r hr))
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h1 h2
  have h3 := integral_mono (hi (g := fun x => (x - c) ^ 2) (by fun_prop))
    (hi (g := fun x => -2 + 2 * Real.cosh c * Real.cosh x + -(2 * Real.sinh c) * Real.sinh x)
      (by fun_prop)) fun r => sq_sub_le_cosh_sinh (p r) c
  have h4 : ∫ r in Ioo (0 : ℝ) 1, (-2 + 2 * Real.cosh c * Real.cosh (p r) +
      -(2 * Real.sinh c) * Real.sinh (p r)) = 0 := by
    have i1 := (hi (g := Real.cosh) Real.continuous_cosh).const_mul (2 * Real.cosh c)
    have i2 : Integrable (fun r => -2 + 2 * Real.cosh c * Real.cosh (p r))
        (volume.restrict (Ioo (0 : ℝ) 1)) := (integrable_const (-2 : ℝ)).add i1
    rw [integral_add i2 ((hi (g := Real.sinh) Real.continuous_sinh).const_mul _),
      integral_add (integrable_const _) i1, integral_const_mul, integral_const_mul]
    rw [h1, h2]
    simp only [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Ioo, sub_zero,
      max_eq_left zero_le_one, one_smul]
    linarith [Real.cosh_sq c, sq (Real.cosh c), sq (Real.sinh c)]
  have h5 := (integral_eq_zero_iff_of_nonneg (fun r => sq_nonneg (p r - c))
    (hi (g := fun x => (x - c) ^ 2) (by fun_prop))).1
      ((h3.trans_eq h4).antisymm (integral_nonneg fun r => sq_nonneg _))
  exact h5.mono fun r hr => sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hr)

/-- **If the overlap concentrates at `c`, then the constant path `c` is a minimizer.** Let `i` and
`j` be types of positive probability with `f i = f j = 0`, and let `u i = sin`, `u j = cos`. Suppose
that `𝔼⟨(R₁₂ - c)²⟩ → 0`, first for `N → ∞` and then for `ε → 0`, for the activation functions
`f θ + ε v θ u θ` and all strengths `v θ ∈ (0, 1]`. Then `c ∈ [0, 1]`, and the constant path `c` is
a minimizer of the variational problem for `f`. The minimizer need not be unique. -/
theorem isMinimizer_const_of_tendsto_integral_sq_overlap_sub_weak_patterns
    (hf : ∀ θ, f θ ∈ measurableLinearGrowth) (hfi : f i = 0) (hfj : f j = 0)
    (hi : u i = Real.sin) (hj : u j = Real.cos) (h0 : ∀ θ, θ ≠ i → θ ≠ j → u θ = 0)
    (hνi : ν.real {i} ≠ 0) (hνj : ν.real {j} ≠ 0) (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (h : ∀ v : Θ → ℝ, (∀ θ, v θ ∈ Ioc 0 1) →
      Tendsto (fun q : ℝ × ℕ => ∫ x, ∫ σ, ∫ σ', (overlap[q.2, σ, σ'] - c) ^ 2
        ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * (v θ * u θ x), x]
        ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * (v θ * u θ x), x]
        ∂(Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2])) ((𝓝[≠] 0).curry atTop)
      (𝓝 0)) :
    c ∈ Icc 0 1 ∧ ((α * ∫ θ, monotonePathRecursion (f θ) 1 (fun _ => c) ∂ν : ℝ) : EReal) +
      isingEntropy (fun _ => c) = randomPerceptronParisiValue ν f α := by
  have hi' : u i = fun x => 1 * Real.sin x := by simpa using hi
  have hj' : u j = fun x => 1 * Real.cos x := by simpa using hj
  obtain ⟨K, hKc, hK, hKi, hKj⟩ := exists_overlapFunction_sin_cos hi' hj' h0 one_ne_zero
  obtain ⟨hu, hB⟩ := measurable_and_abs_le_sin_cos hi' hj' h0
  have hfu (θ : Θ) : f θ = 0 ∨ u θ = 0 := by
    by_cases h1 : θ = i
    · exact .inl (h1 ▸ hfi)
    · by_cases h2 : θ = j
      exacts [.inl (h2 ▸ hfj), .inr (h0 θ h1 h2)]
  obtain ⟨p, hp, hpP, hpK⟩ := exists_isMinimizer_forall_integral_eq_of_tendsto (ν := ν)
    (k := fun θ => K θ c) hf hfu hu hB hKc hK hα hM fun v hv θ =>
      tendsto_integral_comp_overlap_of_tendsto_integral_sq_sub (N := fun q : ℝ × ℕ => q.2)
        (m := fun q => M q.2) (F := fun q θ x => f θ x + q.1 * (v θ * u θ x))
        (fun q => measurable_from_prod_countable_right fun θ =>
          (hf θ).1.add (((hu θ).const_mul (v θ)).const_mul q.1)) (hKc θ) (h v hv)
  have he : (1 : ℝ) ^ 2 * Real.exp (-1) ≠ 0 := by positivity
  have h1 := hpK i hνi
  have h2 := hpK j hνj
  simp only [hKi, hKj, intervalIntegral.integral_const_mul] at h1 h2
  have h3 := hp.ae_eq_of_integral_sinh_cosh (mul_left_cancel₀ he h1) (mul_left_cancel₀ he h2)
  have : NeBot (ae (volume.restrict (Ioo (0 : ℝ) 1))) := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero]
    simp
  obtain ⟨r, h4, h5⟩ := (h3.and (ae_restrict_mem measurableSet_Ioo)).exists
  have hc : c ∈ Icc (0 : ℝ) 1 := h4 ▸ hp.mem_Icc r h5
  refine ⟨hc, ?_⟩
  have hV := (isPathContinuous_integral_monotonePathRecursion_of_finite (ν := ν) hf 1).const_mul α
  rw [← hpP, hV.congr_ae hp ⟨monotoneOn_const, fun _ _ => hc⟩ h3, isingEntropy_congr_ae h3]

/-- **The overlap concentrates at `c` if and only if the constant path `c` is a minimizer,** if the
minimizer is unique almost everywhere. The activation functions `f θ` have linear growth, and the
concentration is for all strengths `v θ ∈ (0, 1]` of the weak patterns, first for `N → ∞` and then
for `ε → 0`. -/
theorem tendsto_integral_sq_overlap_sub_weak_patterns_iff
    (hf : ∀ θ, f θ ∈ measurableLinearGrowth) (hfi : f i = 0) (hfj : f j = 0)
    (hi : u i = Real.sin) (hj : u j = Real.cos) (h0 : ∀ θ, θ ≠ i → θ ≠ j → u θ = 0)
    (hνi : ν.real {i} ≠ 0) (hνj : ν.real {j} ≠ 0) (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (huniq : ∀ p p', IsMonotonePath 1 p → IsMonotonePath 1 p' →
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p =
        randomPerceptronParisiValue ν f α →
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 p' ∂ν : ℝ) : EReal) + isingEntropy p' =
        randomPerceptronParisiValue ν f α → p =ᵐ[volume.restrict (Ioo 0 1)] p') :
    (∀ v : Θ → ℝ, (∀ θ, v θ ∈ Ioc 0 1) →
      Tendsto (fun q : ℝ × ℕ => ∫ x, ∫ σ, ∫ σ', (overlap[q.2, σ, σ'] - c) ^ 2
        ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * (v θ * u θ x), x]
        ∂typedGibbs[q.2, fun θ x => f θ x + q.1 * (v θ * u θ x), x]
        ∂(Measure.pi fun _ : Fin (M q.2) => typedPatternLaw[ν, q.2])) ((𝓝[≠] 0).curry atTop)
      (𝓝 0)) ↔
    c ∈ Icc 0 1 ∧ ((α * ∫ θ, monotonePathRecursion (f θ) 1 (fun _ => c) ∂ν : ℝ) : EReal) +
      isingEntropy (fun _ => c) = randomPerceptronParisiValue ν f α := by
  refine ⟨isMinimizer_const_of_tendsto_integral_sq_overlap_sub_weak_patterns hf hfi hfj hi hj h0 hνi
    hνj hα hM, fun ⟨hc, hP⟩ v hv => ?_⟩
  exact tendsto_integral_sq_overlap_sub_weak_patterns (u := fun θ x => v θ * u θ x) hf hfi hfj
    (by simp only [hi]) (by simp only [hj]) (fun θ h1 h2 => by funext x; simp [h0 θ h1 h2])
    (hv i).1.ne' (hv j).1.ne' hνi hνj hα hM fun p hp hpP =>
      huniq p _ hp ⟨monotoneOn_const, fun _ _ => hc⟩ hpP hP

end SpinGlasses

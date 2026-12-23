/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.HalfspaceFactorReplacement
public import LeanMachineLearning.ForMathlib.Probability.Moments.SignSumTail
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CapacityUpperBound
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreeEnergyLimit

/-!
# Hard constraints in the Ising perceptron

Let `C` be a measurable set that contains a half-line `[τ, ∞)`. A solution is a configuration
`σ ∈ {-1, 1}^N` with `N^(-1/2) ∑ i, σ i x a i ∈ C` for all Gaussian patterns `x a`, `a < M`. This
file shows that the logarithm of the fraction of the solutions, truncated at `-N / 112` and divided
by `N`, converges in mean if `M / N → α` and `6144 (3 + τ² / 2) α < 1 / 112`. The limit is the limit
of the variational values for the soft constraints `f ≤ 0` that are zero on `C`. The comparison of
hard and soft constraints is uniform in `N`; it uses the bound of the negative moments of the
partition function in `HalfspaceMassNegativeMoment.lean`. The truncation is needed because there are
no solutions with a positive probability.

## Main results

* `SpinGlasses.integral_max_perceptronFreeEnergy_sub_log_max_le`: soft and hard constraints, for
  every `N`.
* `SpinGlasses.neg_mul_le_perceptronParisiValue_of_nonpos`: a lower bound of the variational value
  that depends on `f` through `τ` only.
* `SpinGlasses.exists_tendsto_integral_abs_log_max_ncard_sub`: existence of the limit.
* `SpinGlasses.tendsto_measureReal_ncard_div_notMem_Icc`: the number of solutions, in probability.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses, Volume II*, Chapter 9.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

variable {f : ℝ → ℝ} {C : Set ℝ} {N M : ℕ} {α τ : ℝ}

/-- The fields of all configurations in one standard Gaussian pattern are a Gaussian process. -/
theorem isGaussianProcess_patternField (N : ℕ) :
    IsGaussianProcess (fun (σ : Fin N → ℤˣ) (x : Fin N → ℝ) => patternField[N, σ, x])
      (Measure.pi fun _ : Fin N => gaussianReal 0 1) := by
  simpa only [Measure.infinitePi_eq_pi, dotProduct, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    using (isGaussianProcess_pi_gaussianReal (α := Fin N)).sum_clm_comp
      (fun (σ : Fin N → ℤˣ) k => ContinuousLinearMap.lsmul ℝ ℝ ((√(N : ℝ))⁻¹ * ((σ k : ℤ) : ℝ)))
      (fun _ k => k)

/-- The covariance of the fields of two configurations in one pattern is their overlap. -/
theorem integral_patternField_mul_patternField (σ σ' : Fin N → ℤˣ) :
    ∫ x, patternField[N, σ, x] * patternField[N, σ', x]
      ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) = overlap[N, σ, σ'] := by
  rw [integral_dotProduct_mul_dotProduct_pi_gaussianReal, dotProduct, dotProduct, Finset.mul_sum,
    ← Real.sqrt_inv]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (inv_nonneg.2 (Nat.cast_nonneg _))]

/-- **Two independent uniform configurations rarely have a large overlap:** the overlap is at least
`t` with probability at most `exp (-N t² / 2)`. -/
theorem measureReal_prod_uniformOn_le_overlap_le (hN : N ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    ((uniformOn (Set.univ : Set (Fin N → ℤˣ))).prod (uniformOn Set.univ)).real
        {q : (Fin N → ℤˣ) × (Fin N → ℤˣ) | t ≤ overlap[N, q.1, q.2]}
            ≤ Real.exp (-(N * t ^ 2 / 2)) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  rw [← integral_indicator_one .of_discrete, integral_prod _ .of_finite]
  refine (integral_mono .of_finite (integrable_const (Real.exp (-(N * t ^ 2 / 2)))) fun σ =>
    ?_).trans_eq (by simp)
  refine (integral_indicator_one (.of_discrete : MeasurableSet
    {σ' : Fin N → ℤˣ | t ≤ overlap[N, σ, σ']})).trans_le ?_
  have h := measureReal_uniformOn_le_sum_units_mul_le (fun i => ((σ i : ℤ) : ℝ))
    (s := N * t) (v := N) (by positivity) hN0 (by simp)
  refine (measureReal_mono fun σ' hσ' => ?_).trans (h.trans_eq ?_)
  · simp only [Set.mem_ofPred_eq, dotProduct] at hσ' ⊢
    rw [le_inv_mul_iff₀ hN0] at hσ'
    simpa only [mul_comm] using hσ'
  · congr 1
    field_simp

/-- The condition on the covariances for the discrete cube, with the level `exp (-N / 112)`. -/
theorem measureReal_prod_uniformOn_lt_integral_patternField_le (hN : N ≠ 0) :
    ((uniformOn (Set.univ : Set (Fin N → ℤˣ))).prod (uniformOn Set.univ)).real
        {q : (Fin N → ℤˣ) × (Fin N → ℤˣ) | 1 / 2 <
          ∫ x, patternField[N, q.1, x] * patternField[N, q.2, x]
            ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1)} ≤
      Real.exp (-(N / 112 : ℝ)) ^ 14 := by
  simp only [integral_patternField_mul_patternField]
  refine (measureReal_mono fun q hq => (Set.mem_ofPred.1 hq).le).trans
    ((measureReal_prod_uniformOn_le_overlap_le hN (t := 1 / 2) (by norm_num)).trans_eq ?_)
  rw [← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- The fields are jointly measurable in the configuration and the pattern. -/
theorem measurable_patternField_uncurry (N : ℕ) :
    Measurable fun z : (Fin N → ℤˣ) × (Fin N → ℝ) => patternField[N, z.1, z.2] :=
  measurable_from_prod_countable_right fun σ => by fun_prop

/-- The field of a configuration in a Gaussian pattern has second moment one. -/
theorem integral_patternField_sq (hN : N ≠ 0) (σ : Fin N → ℤˣ) :
    ∫ x, patternField[N, σ, x] ^ 2 ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) = 1 := by
  simp_rw [sq]
  rw [integral_patternField_mul_patternField]
  exact inv_mul_units_dotProduct_self (by simp) (Nat.cast_ne_zero.2 hN) σ

/-- **The partition function is an integral of a product of functions of the fields** with respect
to the uniform measure of the cube. -/
theorem exp_perceptronFreeEnergy_eq_integral (f : ℝ → ℝ) (x : Fin M → Fin N → ℝ) :
    Real.exp (perceptronFreeEnergy f x) =
      ∫ σ, ∏ a, Real.exp (f patternField[N, σ, x a]) ∂uniformOn (Set.univ : Set (Fin N → ℤˣ)) := by
  rw [perceptronFreeEnergy_def, Real.exp_log (mul_pos (by positivity)
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)),
    TauCeti.Probability.integral_uniformOn_univ]
  simp [Real.exp_sum]

/-- **The fraction of the solutions is an integral of a product of indicators** with respect to the
uniform measure of the cube. -/
theorem ncard_patternField_mem_div_eq_integral (C : Set ℝ) (x : Fin M → Fin N → ℝ) :
    ({σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C}.ncard : ℝ) / 2 ^ N =
      ∫ σ, ∏ a, C.indicator 1 patternField[N, σ, x a]
        ∂uniformOn (Set.univ : Set (Fin N → ℤˣ)) := by
  classical
  rw [TauCeti.Probability.integral_uniformOn_univ, Set.ncard_eq_toFinset_card', div_eq_inv_mul]
  simp only [Set.indicator_apply, Pi.one_apply, Finset.prod_boole]
  simp [Set.toFinset_ofPred]

/-- The logarithm of the truncated partition function is the maximum of the free energy and
`-N / 112`. -/
theorem log_max_exp_perceptronFreeEnergy (f : ℝ → ℝ) (x : Fin M → Fin N → ℝ) :
    Real.log (max (Real.exp (-(N / 112 : ℝ))) (Real.exp (perceptronFreeEnergy f x))) =
      max (-(N / 112 : ℝ)) (perceptronFreeEnergy f x) := by
  rw [← Real.exp_monotone.map_max, Real.log_exp]

/-- **A lower bound for the mean of the truncated free energy,** uniform in the size of the system
and with a constant which depends on `f` only through the point `τ` above which `f` is zero. -/
theorem neg_mul_le_integral_max_perceptronFreeEnergy (hN : N ≠ 0) (hf : Measurable f)
    (hf0 : ∀ y, f y ≤ 0) (hfτ : ∀ y, τ ≤ y → f y = 0) (M : ℕ) :
    -(6144 * (3 + τ ^ 2 / 2) * M) ≤
      ∫ x, max (-(N / 112 : ℝ)) (perceptronFreeEnergy f x) ∂patternLaw[M, N] := by
  have h := (isGaussianProcess_patternField N).neg_mul_le_integral_log_max_integral_prod
    (ν := uniformOn (Set.univ : Set (Fin N → ℤˣ))) (w := fun y => Real.exp (f y))
    (measurable_patternField_uncurry N) (fun σ => integral_dotProduct_pi_gaussianReal _)
    (integral_patternField_sq hN) (Real.exp_pos _)
    (Real.exp_le_one_iff.2 (by simp only [Left.neg_nonpos_iff]; positivity))
    (measureReal_prod_uniformOn_lt_integral_patternField_le hN) hf.exp
    (fun y => (Real.exp_pos _).le) (fun y => Real.exp_le_one_iff.2 (hf0 y))
    (fun y hy => by rw [hfτ y hy, Real.exp_zero]) M
  simpa only [← exp_perceptronFreeEnergy_eq_integral, log_max_exp_perceptronFreeEnergy] using h

/-- **Soft and hard constraints, uniformly in the size of the system.** Let `f ≤ 0` be zero on a
set `C`, which contains a half-line `[τ, ∞)`. The truncated free energy of `f` is at least the
logarithm of the truncated fraction of the solutions for `C`, and the mean difference is at most
`M K (𝔼 (exp f(g) - 1_C(g))) ^ (1 / 12288)`, where `K` depends on `τ` only. -/
theorem integral_max_perceptronFreeEnergy_sub_log_max_le (hN : N ≠ 0) (hf : Measurable f)
    (hf0 : ∀ y, f y ≤ 0) (hfC : ∀ y ∈ C, f y = 0) (hC : MeasurableSet C) (hCτ : Set.Ici τ ⊆ C)
    (M : ℕ) :
    ∫ x, (max (-(N / 112 : ℝ)) (perceptronFreeEnergy f x)
        - Real.log (max (Real.exp (-(N / 112 : ℝ)))
        (({σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C}.ncard : ℝ) / 2 ^ N)))
        ∂patternLaw[M, N] ≤
      M * (12288 * √(2 * Real.exp (2 + τ ^ 2 / 2)) *
        (∫ y, (Real.exp (f y) - C.indicator 1 y) ∂gaussianReal 0 1) ^ (1 / 12288 : ℝ)) := by
  have h := (isGaussianProcess_patternField N).integral_log_max_sub_log_max_prod_le (τ := τ)
    (ν := uniformOn (Set.univ : Set (Fin N → ℤˣ))) (w := fun y => Real.exp (f y))
    (w' := C.indicator 1) (W := fun _ => 1)
    (measurable_patternField_uncurry N) (fun σ => integral_dotProduct_pi_gaussianReal _)
    (integral_patternField_sq hN) (Real.exp_pos (-(N / 112 : ℝ)))
    (Real.exp_le_one_iff.2 (by simp only [Left.neg_nonpos_iff]; positivity))
    (measureReal_prod_uniformOn_lt_integral_patternField_le hN) hf.exp
    (measurable_one.indicator hC) (Set.indicator_nonneg fun _ _ => zero_le_one)
    (fun y => ?_) (fun y => Real.exp_le_one_iff.2 (hf0 y))
    (fun y hy => Set.indicator_of_mem (hCτ hy) _) M measurable_const (fun _ => zero_le_one)
    (fun _ => le_rfl)
  · simpa only [one_mul, ← exp_perceptronFreeEnergy_eq_integral, log_max_exp_perceptronFreeEnergy,
      ← ncard_patternField_mem_div_eq_integral] using h
  · by_cases hy : y ∈ C
    · simp [hy, hfC y hy]
    · simp [hy, (Real.exp_pos _).le]

/-- The fraction of the solutions is a measurable function of the patterns. -/
theorem measurable_ncard_patternField_mem_div (hC : MeasurableSet C) (N M : ℕ) :
    Measurable fun x : Fin M → Fin N → ℝ =>
      ({σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C}.ncard : ℝ) / 2 ^ N := by
  have h := measurable_integral_mul_prod_comp (ν := uniformOn (Set.univ : Set (Fin N → ℤˣ)))
    (u := fun σ x => patternField[N, σ, x])
    (W := fun _ => 1) (measurable_patternField_uncurry N) measurable_const
    (measurable_one.indicator hC : Measurable (C.indicator (1 : ℝ → ℝ))) M
  simpa only [one_mul, ← ncard_patternField_mem_div_eq_integral] using h

/-- **The truncated free energy per spin converges in mean** to the variational value, if the
variational value is at least `-1 / 112`. -/
theorem tendsto_integral_abs_max_perceptronFreeEnergy_sub {M : ℕ → ℕ} (hf : Measurable f)
    (hfO : f =O[⊤] fun x => 1 + |x|) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * max (-(N / 112 : ℝ)) (perceptronFreeEnergy f x) -
      max (-(1 / 112)) (perceptronParisiValue f α)| ∂patternLaw[M N, N]) atTop (𝓝 0) := by
  have hL (N : ℕ) (hN : N ≠ 0) : MemLp (fun x => (N : ℝ)⁻¹ * perceptronFreeEnergy f x -
      perceptronParisiValue f α) 2 patternLaw[M N, N] :=
    ((variance_perceptronFreeEnergy_le hN hf (integrable_exp_abs_of_isBigO hf hfO)
      (M N)).1.const_mul (N : ℝ)⁻¹).sub (memLp_const _)
  refine squeeze_zero' (.of_forall fun N => integral_nonneg fun x => abs_nonneg _) ?_
    (tendsto_integral_abs_of_tendsto_integral_sq
      ((eventually_ne_atTop 0).mono fun N hN => hL N hN)
      (tendsto_integral_sq_perceptronFreeEnergy_sub hf hfO hα hM))
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  refine integral_mono_of_nonneg (.of_forall fun x => abs_nonneg _)
    ((hL N hN).integrable one_le_two).abs (.of_forall fun x => ?_)
  have h1 : (N : ℝ)⁻¹ * max (-(N / 112 : ℝ)) (perceptronFreeEnergy f x) =
      max (-(1 / 112)) ((N : ℝ)⁻¹ * perceptronFreeEnergy f x) := by
    rw [mul_max_of_nonneg _ _ (inv_nonneg.2 hN0.le)]
    congr 1
    field_simp
  simp only [h1]
  exact (abs_max_sub_max_le_max _ _ _ _).trans (by simp)

/-- The truncated free energy is integrable. -/
theorem integrable_max_perceptronFreeEnergy (hf : Measurable f) (hf0 : ∀ y, f y ≤ 0) (N M : ℕ) :
    Integrable (fun x => max (-(N / 112 : ℝ)) (perceptronFreeEnergy f x)) patternLaw[M, N] := by
  refine .of_bound (measurable_const.max
    (measurable_perceptronFreeEnergy hf)).aestronglyMeasurable (N / 112) (.of_forall fun x => ?_)
  have h : perceptronFreeEnergy f x ≤ 0 := by
    rw [← Real.exp_le_one_iff, exp_perceptronFreeEnergy_eq_integral]
    exact (integral_mem_Icc_of_forall_mem_Icc
      (fun σ => Finset.prod_nonneg fun a _ => (Real.exp_pos _).le) fun σ =>
        Finset.prod_le_one₀ (fun a _ => (Real.exp_pos _).le)
          fun a _ => Real.exp_le_one_iff.2 (hf0 _)).2
  have hN : (0 : ℝ) ≤ N / 112 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonpos (max_le (neg_nonpos.2 hN) h)]
  exact neg_le.1 (le_max_left _ _)

/-- **A lower bound for the variational value at a small density.** Let `f ≤ 0` have linear growth
and be zero on `[τ, ∞)`. If `6144 (3 + τ² / 2) α < 1 / 112`, then the variational value is at least
`-6144 (3 + τ² / 2) α`. The bound depends on `f` only through `τ`. -/
theorem neg_mul_le_perceptronParisiValue_of_nonpos (hf : Measurable f)
    (hfO : f =O[⊤] fun x => 1 + |x|)
    (hf0 : ∀ y, f y ≤ 0) (hfτ : ∀ y, τ ≤ y → f y = 0) (hα : 0 ≤ α)
    (hατ : 6144 * (3 + τ ^ 2 / 2) * α < 1 / 112) :
    -(6144 * (3 + τ ^ 2 / 2) * α) ≤ perceptronParisiValue f α := by
  have hM : Tendsto (fun N : ℕ => (⌈α * N⌉₊ : ℝ) / N) atTop (𝓝 α) :=
    (tendsto_nat_ceil_mul_div_atTop hα).comp tendsto_natCast_atTop_atTop
  have h := tendsto_integral_abs_max_perceptronFreeEnergy_sub hf hfO hα hM
  have hle : -(6144 * (3 + τ ^ 2 / 2) * α) ≤ max (-(1 / 112)) (perceptronParisiValue f α) := by
    refine (le_of_tendsto_of_tendsto (hM.const_mul (6144 * (3 + τ ^ 2 / 2))).neg
      (h.const_add (max (-(1 / 112)) (perceptronParisiValue f α))) ?_).trans_eq (add_zero _)
    filter_upwards [eventually_ne_atTop 0] with N hN
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
    have hi := (integrable_max_perceptronFreeEnergy hf hf0 N ⌈α * N⌉₊).const_mul (N : ℝ)⁻¹
    have h1 := mul_le_mul_of_nonneg_left
      (neg_mul_le_integral_max_perceptronFreeEnergy hN hf hf0 hfτ ⌈α * N⌉₊) (inv_nonneg.2 hN0.le)
    have h2 := (le_abs_self _).trans (abs_integral_le_integral_abs (μ := patternLaw[⌈α * N⌉₊, N])
      (f := fun x => (N : ℝ)⁻¹ * max (-(N / 112 : ℝ)) (perceptronFreeEnergy f x) -
        max (-(1 / 112)) (perceptronParisiValue f α)))
    rw [integral_sub hi (integrable_const _), integral_const_mul, integral_const, probReal_univ,
      one_smul] at h2
    calc _ = (N : ℝ)⁻¹ * -(6144 * (3 + τ ^ 2 / 2) * ⌈α * N⌉₊) := by ring
      _ ≤ _ := h1.trans (by linarith)
  rcases le_max_iff.1 hle with h1 | h1
  · linarith
  · exact h1

/-- The logarithm of the truncated fraction of the solutions is integrable. -/
theorem integrable_log_max_ncard_patternField_mem (hC : MeasurableSet C) (N M : ℕ) :
    Integrable (fun x => Real.log (max (Real.exp (-(N / 112 : ℝ)))
      (({σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C}.ncard : ℝ) / 2 ^ N)))
      patternLaw[M, N] := by
  refine .of_bound (Real.measurable_log.comp (measurable_const.max
    (measurable_ncard_patternField_mem_div hC N M))).aestronglyMeasurable _
    (.of_forall fun x => abs_log_max_le (Real.exp_pos _)
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) ?_)
  rw [ncard_patternField_mem_div_eq_integral]
  exact (integral_mem_Icc_of_forall_mem_Icc
    (fun σ => Finset.prod_nonneg fun a _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    fun σ => Finset.prod_le_one₀ (fun a _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      fun a _ => Set.indicator_le_self' (fun _ _ => zero_le_one) _).2

/-- The logarithm of the truncated fraction of the solutions for `C` is at most the truncated free
energy of a function which is nonnegative on `C`. -/
theorem log_max_ncard_le_max_perceptronFreeEnergy (hfC : ∀ y ∈ C, 0 ≤ f y)
    (x : Fin M → Fin N → ℝ) :
    Real.log (max (Real.exp (-(N / 112 : ℝ)))
        (({σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C}.ncard : ℝ) / 2 ^ N)) ≤
      max (-(N / 112 : ℝ)) (perceptronFreeEnergy f x) := by
  rw [← log_max_exp_perceptronFreeEnergy]
  refine Real.log_le_log (lt_max_of_lt_left (Real.exp_pos _)) (max_le_max le_rfl ?_)
  rw [div_le_iff₀ (by positivity)]
  refine (ncard_patternField_mem_le hfC x).trans_eq ?_
  rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log two_pos]

/-- **The variational value of a soft constraint against the number of solutions.** Let `f ≤ 0` have
linear growth and be zero on a measurable set `C ⊇ [τ, ∞)`, and let `α` be small. If `M N / N`
converges to `α`, then for all large `N` the logarithm of the fraction of the solutions, truncated
at `-N / 112` and divided by `N`, is close in mean to the variational value of `f`. The bound is a
small power of the Gaussian mean of `exp f - 1_C`. -/
theorem eventually_integral_abs_log_max_ncard_sub_perceptronParisiValue_le {M : ℕ → ℕ}
    (hf : Measurable f) (hfO : f =O[⊤] fun x => 1 + |x|) (hf0 : ∀ y, f y ≤ 0)
    (hfC : ∀ y ∈ C, f y = 0) (hC : MeasurableSet C) (hCτ : Set.Ici τ ⊆ C) (hα : 0 ≤ α)
    (hατ : 6144 * (3 + τ ^ 2 / 2) * α < 1 / 112)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∫ x, |(N : ℝ)⁻¹ * Real.log (max (Real.exp (-(N / 112 : ℝ)))
        (({σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C}.ncard : ℝ) / 2 ^ N)) -
          perceptronParisiValue f α| ∂patternLaw[M N, N] ≤
      α * (12288 * √(2 * Real.exp (2 + τ ^ 2 / 2)) *
        (∫ y, (Real.exp (f y) - C.indicator 1 y) ∂gaussianReal 0 1) ^ (1 / 12288 : ℝ)) + δ := by
  set K := 12288 * √(2 * Real.exp (2 + τ ^ 2 / 2)) *
    (∫ y, (Real.exp (f y) - C.indicator 1 y) ∂gaussianReal 0 1) ^ (1 / 12288 : ℝ)
  have hP := neg_mul_le_perceptronParisiValue_of_nonpos hf hfO hf0
    (fun y hy => hfC y (hCτ hy)) hα hατ
  have h1 := tendsto_integral_abs_max_perceptronFreeEnergy_sub hf hfO hα hM
  rw [max_eq_right (by linarith)] at h1
  have h2 := (hM.mul_const K).add h1
  rw [add_zero] at h2
  filter_upwards [h2.eventually_le_const (lt_add_of_pos_right (α * K) hδ), eventually_ne_atTop 0]
    with N hN hN0
  refine le_trans ?_ hN
  have hN1 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  have hFi := (integrable_max_perceptronFreeEnergy hf hf0 N (M N)).const_mul (N : ℝ)⁻¹
  have hSi := (integrable_log_max_ncard_patternField_mem hC N (M N)).const_mul (N : ℝ)⁻¹
  have h3 := mul_le_mul_of_nonneg_left (integral_max_perceptronFreeEnergy_sub_log_max_le (τ := τ)
    hN0 hf hf0 hfC hC hCτ (M N)) hN1
  rw [← integral_const_mul] at h3
  have h4 := add_le_add_left h3 (∫ x, |(N : ℝ)⁻¹ * max (-(N / 112 : ℝ)) (perceptronFreeEnergy f x) -
    perceptronParisiValue f α| ∂patternLaw[M N, N])
  simp only [mul_sub] at h4
  have hAi := (hFi.sub (integrable_const (perceptronParisiValue f α))).abs
  refine le_trans ?_ (h4.trans_eq (by ring))
  refine (integral_mono (hSi.sub (integrable_const _)).abs ((hFi.sub hSi).add hAi)
    fun x => ?_).trans_eq (integral_add (hFi.sub hSi) hAi)
  have h5 := mul_le_mul_of_nonneg_left
    (log_max_ncard_le_max_perceptronFreeEnergy (fun y hy => (hfC y hy).ge) x) hN1
  refine (abs_sub_le _ ((N : ℝ)⁻¹ * max (-(N / 112 : ℝ)) (perceptronFreeEnergy f x)) _).trans
    (add_le_add_left ?_ _)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h5)]
  exact le_rfl

/-- The variational values of two soft versions of the same hard constraint are close, if both are
close to the hard constraint in the Gaussian mean. -/
theorem abs_perceptronParisiValue_sub_le_of_soft_constraints {g : ℝ → ℝ}
    (hC : MeasurableSet C) (hCτ : Set.Ici τ ⊆ C) (hα : 0 ≤ α)
    (hατ : 6144 * (3 + τ ^ 2 / 2) * α < 1 / 112) (hf : Measurable f)
    (hfO : f =O[⊤] fun x => 1 + |x|) (hf0 : ∀ y, f y ≤ 0) (hfC : ∀ y ∈ C, f y = 0)
    (hg : Measurable g) (hgO : g =O[⊤] fun x => 1 + |x|) (hg0 : ∀ y, g y ≤ 0)
    (hgC : ∀ y ∈ C, g y = 0) :
    |perceptronParisiValue f α - perceptronParisiValue g α| ≤
      α * (12288 * √(2 * Real.exp (2 + τ ^ 2 / 2)) *
        (∫ y, (Real.exp (f y) - C.indicator 1 y) ∂gaussianReal 0 1) ^ (1 / 12288 : ℝ)) +
      α * (12288 * √(2 * Real.exp (2 + τ ^ 2 / 2)) *
        (∫ y, (Real.exp (g y) - C.indicator 1 y) ∂gaussianReal 0 1) ^ (1 / 12288 : ℝ)) := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hM : Tendsto (fun N : ℕ => (⌈α * N⌉₊ : ℝ) / N) atTop (𝓝 α) :=
    (tendsto_nat_ceil_mul_div_atTop hα).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, h1, h2⟩ := ((eventually_integral_abs_log_max_ncard_sub_perceptronParisiValue_le
    hf hfO hf0 hfC hC hCτ hα hατ hM (half_pos hδ)).and
      (eventually_integral_abs_log_max_ncard_sub_perceptronParisiValue_le
        hg hgO hg0 hgC hC hCτ hα hατ hM (half_pos hδ))).exists
  have hi := (integrable_log_max_ncard_patternField_mem hC N ⌈α * N⌉₊).const_mul (N : ℝ)⁻¹
  have hif := (hi.sub (integrable_const (perceptronParisiValue f α))).abs
  have hig := (hi.sub (integrable_const (perceptronParisiValue g α))).abs
  have h3 := (integral_mono (integrable_const
    |perceptronParisiValue f α - perceptronParisiValue g α|) (hif.add hig) fun x => by
      rw [Pi.add_apply, Pi.sub_apply, Pi.sub_apply, abs_sub_comm (_ * _)]
      exact abs_sub_le _ _ _).trans_eq (integral_add hif hig)
  rw [integral_const, probReal_univ, one_smul] at h3
  refine h3.trans ((add_le_add h1 h2).trans_eq ?_)
  ring

/-- **Soft versions of a hard constraint.** For a measurable set `C` there are bounded functions
`F n ≤ 0`, which are zero on `C`, such that the Gaussian mean of `exp (F n) - 1_C` tends to zero:
the penalty is `n` on the complement of `C`. The same holds for a positive power of the mean. -/
theorem exists_soft_constraints_tendsto (hC : MeasurableSet C) {p : ℝ} (hp : 0 < p) :
    ∃ F : ℕ → ℝ → ℝ, (∀ n, Measurable (F n)) ∧ (∀ n, F n =O[⊤] fun x => 1 + |x|) ∧
      (∀ n y, F n y ≤ 0) ∧ (∀ n, ∀ y ∈ C, F n y = 0) ∧
      Tendsto (fun n => (∫ y, (Real.exp (F n y) - C.indicator 1 y) ∂gaussianReal 0 1) ^ p) atTop
        (𝓝 0) := by
  have h (n : ℕ) (y : ℝ) : Real.exp (Cᶜ.indicator (fun _ => -(n : ℝ)) y) - C.indicator 1 y =
      Cᶜ.indicator (fun _ => Real.exp (-(n : ℝ))) y := by
    by_cases hy : y ∈ C <;> simp [hy]
  refine ⟨fun n => Cᶜ.indicator fun _ => -(n : ℝ), fun n => measurable_const.indicator hC.compl,
    fun n => isBigO_one_add_abs_of_forall_abs_le (C := n) fun y => ?_,
    fun n => Set.indicator_nonpos fun _ _ => neg_nonpos.2 (Nat.cast_nonneg n),
    fun n y hy => Set.indicator_of_notMem (Set.notMem_compl_iff.2 hy) _, ?_⟩
  · by_cases hy : y ∈ C <;> simp [hy]
  · simp only [h, integral_indicator_const _ hC.compl, smul_eq_mul]
    have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul ((gaussianReal 0 1).real Cᶜ)
    rw [mul_zero] at h1
    simpa only [Function.comp_def, Real.zero_rpow hp.ne'] using h1.rpow_const (p := p) (.inr hp.le)

/-- The variational value of a function `f ≤ 0` is at most zero. -/
theorem perceptronParisiValue_nonpos (hf : Measurable f) (hfO : f =O[⊤] fun x => 1 + |x|)
    (hf0 : ∀ y, f y ≤ 0) (hα : 0 ≤ α) : perceptronParisiValue f α ≤ 0 := by
  refine (perceptronParisiValue_le hf hfO hα).trans (mul_nonpos_of_nonneg_of_nonpos hα
    (Real.log_nonpos (integral_nonneg fun y => (Real.exp_pos _).le) ?_))
  exact (integral_mem_Icc_of_forall_mem_Icc (fun y => (Real.exp_pos _).le)
    fun y => Real.exp_le_one_iff.2 (hf0 y)).2

/-- If the mean distance of random variables and a number tends to zero, then the means converge
to the number. -/
private theorem tendsto_integral_of_tendsto_integral_abs_sub {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {X : ∀ N, Ω N → ℝ} (hX : ∀ N, Integrable (X N) (P N)) {c : ℝ}
    (h : Tendsto (fun N => ∫ ω, |X N ω - c| ∂P N) atTop (𝓝 0)) :
    Tendsto (fun N => ∫ ω, X N ω ∂P N) atTop (𝓝 c) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun N => norm_nonneg _)
    (fun N => ?_) h)
  have h1 := abs_integral_le_integral_abs (μ := P N) (f := fun ω => X N ω - c)
  rwa [integral_sub (hX N) (integrable_const c), integral_const, probReal_univ, one_smul] at h1

/-- If the variational values of soft versions of a hard constraint converge to `ℓ`, then the
logarithm of the truncated fraction of the solutions, divided by `N`, converges to `ℓ` in mean. -/
theorem tendsto_integral_abs_log_max_ncard_sub_of_tendsto {F : ℕ → ℝ → ℝ} {ℓ : ℝ} {M : ℕ → ℕ}
    (hC : MeasurableSet C) (hCτ : Set.Ici τ ⊆ C) (hα : 0 ≤ α)
    (hατ : 6144 * (3 + τ ^ 2 / 2) * α < 1 / 112) (hFm : ∀ n, Measurable (F n))
    (hFO : ∀ n, F n =O[⊤] fun x => 1 + |x|) (hF0 : ∀ n y, F n y ≤ 0)
    (hFC : ∀ n, ∀ y ∈ C, F n y = 0)
    (hFe : Tendsto (fun n => α * (12288 * √(2 * Real.exp (2 + τ ^ 2 / 2)) *
      (∫ y, (Real.exp (F n y) - C.indicator 1 y) ∂gaussianReal 0 1) ^ (1 / 12288 : ℝ))) atTop (𝓝 0))
    (hℓ : Tendsto (fun n => perceptronParisiValue (F n) α) atTop (𝓝 ℓ))
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log (max (Real.exp (-(N / 112 : ℝ)))
      (({σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C}.ncard : ℝ) / 2 ^ N)) - ℓ|
        ∂patternLaw[M N, N]) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun N =>
    ha.trans_le (integral_nonneg fun x => abs_nonneg _), fun a ha => ?_⟩
  have ha4 : 0 < a / 4 := by linarith [Set.mem_Ioi.1 ha]
  obtain ⟨n, hn1, hn2⟩ := ((hFe.eventually_lt_const ha4).and
    (Metric.tendsto_nhds.1 hℓ (a / 4) ha4)).exists
  filter_upwards [eventually_integral_abs_log_max_ncard_sub_perceptronParisiValue_le (hFm n)
    (hFO n) (hF0 n) (hFC n) hC hCτ hα hατ hM ha4] with N hN
  have hi := (integrable_log_max_ncard_patternField_mem hC N (M N)).const_mul (N : ℝ)⁻¹
  have hin := (hi.sub (integrable_const (perceptronParisiValue (F n) α))).abs
  have h3 := (integral_mono (hi.sub (integrable_const ℓ)).abs (hin.add (integrable_const
    |perceptronParisiValue (F n) α - ℓ|)) fun x => abs_sub_le _ _ _).trans_eq
      (integral_add hin (integrable_const _))
  rw [integral_const, probReal_univ, one_smul] at h3
  rw [Real.dist_eq] at hn2
  exact h3.trans_lt ((add_lt_add_of_le_of_lt (hN.trans (add_le_add_left hn1.le _)) hn2).trans
    (by linarith))

/-- **The number of solutions at a small density has an exponential rate.** Let `C` be a measurable
set which contains a half-line `[τ, ∞)`, and let `6144 (3 + τ² / 2) α < 1 / 112`. There is a number
`ℓ ≤ 0` such that `N⁻¹ log (max (exp (-N / 112)) (|solutions| / 2 ^ N))` converges to `ℓ` in mean
for every sequence with `M N / N → α`. The number `ℓ` is the limit of the variational values for
soft constraints, with an explicit rate: if `f ≤ 0` has linear growth and is zero on `C`, then
`0 ≤ 𝒫_f(α) - ℓ ≤ α K (𝔼 (exp f(g) - 1_C(g))) ^ (1 / 12288)`, and `K` depends on `τ` only. -/
theorem exists_tendsto_integral_abs_log_max_ncard_sub (hC : MeasurableSet C)
    (hCτ : Set.Ici τ ⊆ C) (hα : 0 ≤ α) (hατ : 6144 * (3 + τ ^ 2 / 2) * α < 1 / 112) :
    ∃ ℓ ∈ Set.Icc (-(6144 * (3 + τ ^ 2 / 2) * α)) 0,
      (∀ f : ℝ → ℝ, Measurable f → (f =O[⊤] fun x => 1 + |x|) → (∀ y, f y ≤ 0) →
        (∀ y ∈ C, f y = 0) → perceptronParisiValue f α - ℓ ∈ Set.Icc 0
          (α * (12288 * √(2 * Real.exp (2 + τ ^ 2 / 2)) * (∫ y, (Real.exp (f y) - C.indicator 1 y)
            ∂gaussianReal 0 1) ^ (1 / 12288 : ℝ)))) ∧
      ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
        Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log (max (Real.exp (-(N / 112 : ℝ)))
          (({σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C}.ncard : ℝ) / 2 ^ N)) - ℓ|
            ∂patternLaw[M N, N]) atTop (𝓝 0) := by
  obtain ⟨F, hFm, hFO, hF0, hFC, hFe⟩ := exists_soft_constraints_tendsto hC (p := 1 / 12288)
    (by norm_num)
  have hFe := (hFe.const_mul (12288 * √(2 * Real.exp (2 + τ ^ 2 / 2)))).const_mul α
  rw [mul_zero, mul_zero] at hFe
  have hd (f : ℝ → ℝ) (hf : Measurable f) (hfO : f =O[⊤] fun x => 1 + |x|) (hf0 : ∀ y, f y ≤ 0)
      (hfC : ∀ y ∈ C, f y = 0) (n : ℕ) := abs_perceptronParisiValue_sub_le_of_soft_constraints hC
    hCτ hα hατ hf hfO hf0 hfC (hFm n) (hFO n) (hF0 n) (hFC n)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, Tendsto (fun n => perceptronParisiValue (F n) α) atTop (𝓝 ℓ) := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hFe.eventually_lt_const (half_pos hε))
    refine ⟨n₀, fun n hn => (hd (F n) (hFm n) (hFO n) (hF0 n) (hFC n) n₀).trans_lt ?_⟩
    linarith [hn₀ n hn, hn₀ n₀ le_rfl]
  have hdist (f : ℝ → ℝ) (hf : Measurable f) (hfO : f =O[⊤] fun x => 1 + |x|)
      (hf0 : ∀ y, f y ≤ 0) (hfC : ∀ y ∈ C, f y = 0) :=
    le_of_tendsto_of_tendsto' (hℓ.const_sub (perceptronParisiValue f α)).abs
      (hFe.const_add _) (hd f hf hfO hf0 hfC)
  simp only [add_zero] at hdist
  have hconv (M : ℕ → ℕ) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :=
    tendsto_integral_abs_log_max_ncard_sub_of_tendsto hC hCτ hα hατ hFm hFO hF0 hFC hFe hℓ hM
  refine ⟨ℓ, ⟨ge_of_tendsto' hℓ fun n => neg_mul_le_perceptronParisiValue_of_nonpos (hFm n) (hFO n)
    (hF0 n) (fun y hy => hFC n y (hCτ hy)) hα hατ, le_of_tendsto' hℓ fun n =>
      perceptronParisiValue_nonpos (hFm n) (hFO n) (hF0 n) hα⟩, fun f hf hfO hf0 hfC =>
        ⟨sub_nonneg.2 ?_, (le_abs_self _).trans (hdist f hf hfO hf0 hfC)⟩, hconv⟩
  have hM : Tendsto (fun N : ℕ => (⌈α * N⌉₊ : ℝ) / N) atTop (𝓝 α) :=
    (tendsto_nat_ceil_mul_div_atTop hα).comp tendsto_natCast_atTop_atTop
  have h1 := tendsto_integral_abs_max_perceptronFreeEnergy_sub hf hfO hα hM
  rw [max_eq_right ((neg_le_neg hατ.le).trans (neg_mul_le_perceptronParisiValue_of_nonpos hf hfO
    hf0 (fun y hy => hfC y (hCτ hy)) hα hατ))] at h1
  refine le_of_tendsto_of_tendsto' (tendsto_integral_of_tendsto_integral_abs_sub
    (fun N => (integrable_log_max_ncard_patternField_mem hC N _).const_mul _) (hconv _ hM))
    (tendsto_integral_of_tendsto_integral_abs_sub
      (fun N => (integrable_max_perceptronFreeEnergy hf hf0 N _).const_mul _) h1) fun N => ?_
  exact integral_mono ((integrable_log_max_ncard_patternField_mem hC N _).const_mul _)
    ((integrable_max_perceptronFreeEnergy hf hf0 N _).const_mul _) fun x =>
      mul_le_mul_of_nonneg_left (log_max_ncard_le_max_perceptronFreeEnergy
        (fun y hy => (hfC y hy).ge) x) (by positivity)

/-- **From the truncated logarithm to the number of solutions.** If the truncated logarithm of the
fraction of the solutions, divided by `N`, converges in mean to a number `ℓ > -1 / 112`, then with a
probability that tends to one the fraction of the solutions is between `exp (N (ℓ - ε))` and
`exp (N (ℓ + ε))`. In particular, solutions exist with a probability that tends to one. -/
theorem tendsto_measureReal_ncard_div_notMem_Icc {ℓ ε : ℝ} {M : ℕ → ℕ} (hC : MeasurableSet C)
    (hℓ : -(1 / 112) < ℓ) (hε : 0 < ε)
    (h : Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log (max (Real.exp (-(N / 112 : ℝ)))
      (({σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C}.ncard : ℝ) / 2 ^ N)) - ℓ|
        ∂patternLaw[M N, N]) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => patternLaw[M N, N].real {x |
      ({σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C}.ncard : ℝ) / 2 ^ N ∉
        Set.Icc (Real.exp (N * (ℓ - ε))) (Real.exp (N * (ℓ + ε)))}) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min hε (sub_pos.2 hℓ))
  obtain ⟨hδε, hδℓ⟩ := lt_min_iff.1 hδ'
  refine squeeze_zero' (.of_forall fun N => measureReal_nonneg) ?_
    (by simpa only [mul_zero] using h.const_mul δ⁻¹)
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hi := (((integrable_log_max_ncard_patternField_mem hC N (M N)).const_mul
    (N : ℝ)⁻¹).sub (integrable_const ℓ)).abs
  have hM := mul_meas_ge_le_integral_of_nonneg (.of_forall fun x => abs_nonneg _) hi δ
  rw [← div_eq_inv_mul, le_div_iff₀' hδ]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono fun x hx => ?_) hδ.le).trans hM
  by_contra hlt
  refine hx ?_
  rw [Set.mem_ofPred_eq, not_le, Pi.sub_apply, abs_lt, ← div_eq_inv_mul, lt_sub_iff_add_lt,
    sub_lt_iff_lt_add, lt_div_iff₀ hN', div_lt_iff₀ hN'] at hlt
  generalize ({σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C}.ncard : ℝ) / 2 ^ N = p at hlt ⊢
  have hpos := (Real.exp_pos (-(N / 112 : ℝ))).trans_le (le_max_left _ p)
  rw [Real.lt_log_iff_exp_lt hpos, Real.log_lt_iff_lt_exp hpos] at hlt
  obtain ⟨h1, h2⟩ := hlt
  have hp : max (Real.exp (-(N / 112 : ℝ))) p = p := by
    refine max_eq_right (((lt_max_iff.1 h1).resolve_left fun h3 => ?_).trans' ?_).le
    · have := mul_pos hN' (sub_pos.2 hδℓ)
      linarith [Real.exp_lt_exp.1 h3]
    · refine Real.exp_lt_exp.2 ?_
      linarith [mul_pos hN' (sub_pos.2 hδℓ)]
  rw [hp] at h1 h2
  exact ⟨(Real.exp_le_exp.2 (by linarith [mul_pos hN' (sub_pos.2 hδε)])).trans h1.le,
    h2.le.trans (Real.exp_le_exp.2 (by linarith [mul_pos hN' (sub_pos.2 hδε)]))⟩

end SpinGlasses

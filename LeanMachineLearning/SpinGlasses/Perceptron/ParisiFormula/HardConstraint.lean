/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.IndependentLinearForms
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.HalfspaceFactorReplacement
public import LeanMachineLearning.ForMathlib.Probability.Moments.SignSum.SignSumTail
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CapacityUpperBound
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreeEnergyLimit

/-!
# Hard constraints in the Ising perceptron

Let `C` be a measurable set that contains a half-line `[τ, ∞)`. A solution is a configuration
`σ ∈ {-1, 1}^N` with `N^(-1/2) ∑ i, σ i x a i ∈ C` for all Gaussian patterns `x a`, `a < M`. This
file compares the hard constraint `C` with soft constraints `f ≤ 0` that are zero on `C`, uniformly
in `N`. It uses the bound of the negative moments of the partition function in
`HalfspaceMassNegativeMoment.lean`. The logarithms are truncated, because there are no solutions
with a positive probability. The limit of the number of solutions is in
`HardConstraintThreshold.lean`, and for small densities in `HardConstraintSmallDensity.lean`.

## Main results

* `SpinGlasses.integral_max_perceptronFreeEnergy_sub_log_max_le`: soft and hard constraints, for
  every `N`.
* `SpinGlasses.tendsto_integral_abs_max_perceptronFreeEnergy_sub`: the limit of the truncated free
  energy.
* `SpinGlasses.neg_mul_le_perceptronParisiValue_of_nonpos`: a lower bound of the variational value
  that depends on `f` through `τ` only.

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
      (Measure.pi fun _ : Fin N => gaussianReal 0 1) :=
  isGaussianProcess_dotProduct_pi_gaussianReal _

/-- The covariance of the fields of two configurations in one pattern is their overlap. -/
theorem integral_patternField_mul_patternField (σ σ' : Fin N → ℤˣ) :
    ∫ x, patternField[N, σ, x] * patternField[N, σ', x]
      ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) = overlap[N, σ, σ'] := by
  rw [integral_dotProduct_mul_dotProduct_pi_gaussianReal, dotProduct, dotProduct, Finset.mul_sum,
    ← Real.sqrt_inv]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (inv_nonneg.2 (Nat.cast_nonneg _))]

/-- **A uniform configuration rarely has a large overlap with a given one:** the overlap is at least
`t` with probability at most `exp (-N t² / 2)`. -/
theorem measureReal_uniformOn_le_overlap_le (hN : N ≠ 0) {t : ℝ} (ht : 0 ≤ t) (σ : Fin N → ℤˣ) :
    (uniformOn (Set.univ : Set (Fin N → ℤˣ))).real {σ' | t ≤ overlap[N, σ, σ']} ≤
      Real.exp (-(N * t ^ 2 / 2)) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have h := measureReal_uniformOn_le_sum_units_mul_le (fun i => ((σ i : ℤ) : ℝ))
    (s := N * t) (v := N) (by positivity) hN0 (by simp)
  refine (measureReal_mono fun σ' hσ' => ?_).trans (h.trans_eq ?_)
  · simp only [Set.mem_ofPred_eq, dotProduct] at hσ' ⊢
    rw [le_inv_mul_iff₀ hN0] at hσ'
    simpa only [mul_comm] using hσ'
  · congr 1
    field_simp

/-- **Two independent uniform configurations rarely have a large overlap:** the overlap is at least
`t` with probability at most `exp (-N t² / 2)`. -/
theorem measureReal_prod_uniformOn_le_overlap_le (hN : N ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    ((uniformOn (Set.univ : Set (Fin N → ℤˣ))).prod (uniformOn Set.univ)).real
        {q : (Fin N → ℤˣ) × (Fin N → ℤˣ) | t ≤ overlap[N, q.1, q.2]}
            ≤ Real.exp (-(N * t ^ 2 / 2)) := by
  rw [← integral_indicator_one .of_discrete, integral_prod _ .of_finite]
  refine (integral_mono .of_finite (integrable_const (Real.exp (-(N * t ^ 2 / 2)))) fun σ =>
    ?_).trans_eq (by simp)
  exact (integral_indicator_one (.of_discrete : MeasurableSet
    {σ' : Fin N → ℤˣ | t ≤ overlap[N, σ, σ']})).trans_le
      (measureReal_uniformOn_le_overlap_le hN ht σ)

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

/-- The logarithm of the partition function, truncated at `exp b`, is the maximum of the free energy
and `b`. -/
theorem log_max_exp_perceptronFreeEnergy (b : ℝ) (f : ℝ → ℝ) (x : Fin M → Fin N → ℝ) :
    Real.log (max (Real.exp b) (Real.exp (perceptronFreeEnergy f x))) =
      max b (perceptronFreeEnergy f x) := by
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
    (c := 1 / 2) (by norm_num) (by norm_num) (p := 1 / 6144) (by norm_num)
    (measureReal_prod_uniformOn_lt_integral_patternField_le hN) hf.exp
    (fun y => (Real.exp_pos _).le) (fun y => Real.exp_le_one_iff.2 (hf0 y))
    (fun y hy => by rw [hfτ y hy, Real.exp_zero]) M
  rw [show (1 / 6144 : ℝ)⁻¹ = 6144 by norm_num] at h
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
    (c := 1 / 2) (by norm_num) (by norm_num) (m := 1 / 12288) (by norm_num)
    (measureReal_prod_uniformOn_lt_integral_patternField_le hN) hf.exp
    (measurable_one.indicator hC) (Set.indicator_nonneg fun _ _ => zero_le_one)
    (fun y => ?_) (fun y => Real.exp_le_one_iff.2 (hf0 y))
    (fun y hy => Set.indicator_of_mem (hCτ hy) _) M measurable_const (fun _ => zero_le_one)
    (fun _ => le_rfl)
  · rw [show (1 / 12288 : ℝ)⁻¹ = 12288 by norm_num] at h
    simpa only [one_mul, ← exp_perceptronFreeEnergy_eq_integral, log_max_exp_perceptronFreeEnergy,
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

/-- **Mean-square convergence of the free energy per spin gives convergence in mean of the truncated
free energy.** The patterns may have any laws `Q N`. The truncation levels `b N` satisfy
`b N / N = κ`. -/
theorem tendsto_integral_abs_max_perceptronFreeEnergy_sub_of_sq {M : ℕ → ℕ}
    {Q : ∀ N, Measure (Fin (M N) → Fin N → ℝ)} [∀ N, IsProbabilityMeasure (Q N)] {b : ℕ → ℝ}
    {κ p : ℝ} (hb : ∀ N : ℕ, N ≠ 0 → (N : ℝ)⁻¹ * b N = κ)
    (hf : ∀ N : ℕ, N ≠ 0 → MemLp (fun x => perceptronFreeEnergy f x) 2 (Q N))
    (h : Tendsto (fun N : ℕ => ∫ x, ((N : ℝ)⁻¹ * perceptronFreeEnergy f x - p) ^ 2 ∂Q N) atTop
      (𝓝 0)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * max (b N) (perceptronFreeEnergy f x) - max κ p| ∂Q N)
      atTop (𝓝 0) := by
  have hL (N : ℕ) (hN : N ≠ 0) :
      MemLp (fun x => (N : ℝ)⁻¹ * perceptronFreeEnergy f x - p) 2 (Q N) :=
    ((hf N hN).const_mul (N : ℝ)⁻¹).sub (memLp_const _)
  refine squeeze_zero' (.of_forall fun N => integral_nonneg fun x => abs_nonneg _) ?_
    (tendsto_integral_abs_of_tendsto_integral_sq
      ((eventually_ne_atTop 0).mono fun N hN => hL N hN) h)
  filter_upwards [eventually_ne_atTop 0] with N hN
  refine integral_mono_of_nonneg (.of_forall fun x => abs_nonneg _)
    ((hL N hN).integrable one_le_two).abs (.of_forall fun x => ?_)
  have h1 : (N : ℝ)⁻¹ * max (b N) (perceptronFreeEnergy f x) =
      max κ ((N : ℝ)⁻¹ * perceptronFreeEnergy f x) := by
    rw [mul_max_of_nonneg _ _ (by positivity), hb N hN]
  simp only [h1]
  exact (abs_max_sub_max_le_max _ _ _ _).trans (by simp)

/-- **The truncated free energy per spin converges in mean** to the truncated variational value. The
truncation levels `b N` satisfy `b N / N = κ`. -/
theorem tendsto_integral_abs_max_perceptronFreeEnergy_sub {M : ℕ → ℕ} {b : ℕ → ℝ} {κ : ℝ}
    (hb : ∀ N : ℕ, N ≠ 0 → (N : ℝ)⁻¹ * b N = κ) (hf : Measurable f)
    (hfO : f =O[⊤] fun x => 1 + |x|) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * max (b N) (perceptronFreeEnergy f x) -
      max κ (perceptronParisiValue f α)| ∂patternLaw[M N, N]) atTop (𝓝 0) :=
  tendsto_integral_abs_max_perceptronFreeEnergy_sub_of_sq hb
    (fun N hN => (variance_perceptronFreeEnergy_le hN hf (integrable_exp_abs_of_isBigO hf hfO)
      (M N)).1) (tendsto_integral_sq_perceptronFreeEnergy_sub hf hfO hα hM)

/-- The truncated free energy is integrable, for any law `Q` of the patterns. -/
theorem integrable_max_perceptronFreeEnergy {b : ℝ} (hb : b ≤ 0) (hf : Measurable f)
    (hf0 : ∀ y, f y ≤ 0) (Q : Measure (Fin M → Fin N → ℝ)) [IsProbabilityMeasure Q] :
    Integrable (fun x => max b (perceptronFreeEnergy f x)) Q := by
  refine .of_bound (measurable_const.max
    (measurable_perceptronFreeEnergy hf)).aestronglyMeasurable (-b) (.of_forall fun x => ?_)
  have h : perceptronFreeEnergy f x ≤ 0 := by
    rw [← Real.exp_le_one_iff, exp_perceptronFreeEnergy_eq_integral]
    exact (integral_mem_Icc_of_forall_mem_Icc
      (fun σ => Finset.prod_nonneg fun a _ => (Real.exp_pos _).le) fun σ =>
        Finset.prod_le_one₀ (fun a _ => (Real.exp_pos _).le)
          fun a _ => Real.exp_le_one_iff.2 (hf0 _)).2
  rw [Real.norm_eq_abs, abs_of_nonpos (max_le hb h)]
  exact neg_le_neg (le_max_left _ _)

/-- The truncation level `-N / 112` is not positive. -/
private theorem neg_natCast_div_nonpos (N : ℕ) : -(N / 112 : ℝ) ≤ 0 :=
  neg_nonpos.2 (by positivity)

/-- The truncation level `-N / 112`, divided by `N`. -/
private theorem inv_mul_neg_div_eq (N : ℕ) (hN : N ≠ 0) :
    (N : ℝ)⁻¹ * -(N / 112) = -(1 / 112) := by
  field_simp

/-- **A lower bound for the variational value at a small density.** Let `f ≤ 0` have linear growth
and be zero on `[τ, ∞)`. If `6144 (3 + τ² / 2) α < 1 / 112`, then the variational value is at least
`-6144 (3 + τ² / 2) α`. The bound depends on `f` only through `τ`. -/
theorem neg_mul_le_perceptronParisiValue_of_nonpos (hf : Measurable f)
    (hfO : f =O[⊤] fun x => 1 + |x|)
    (hf0 : ∀ y, f y ≤ 0) (hfτ : ∀ y, τ ≤ y → f y = 0) (hα : 0 ≤ α)
    (hατ : 6144 * (3 + τ ^ 2 / 2) * α < 1 / 112) :
    -(6144 * (3 + τ ^ 2 / 2) * α) ≤ perceptronParisiValue f α := by
  have hM := tendsto_natCeil_mul_natCast_div hα
  have h := tendsto_integral_abs_max_perceptronFreeEnergy_sub inv_mul_neg_div_eq hf hfO hα hM
  have hle : -(6144 * (3 + τ ^ 2 / 2) * α) ≤ max (-(1 / 112)) (perceptronParisiValue f α) := by
    refine (le_of_tendsto_of_tendsto (hM.const_mul (6144 * (3 + τ ^ 2 / 2))).neg
      (h.const_add (max (-(1 / 112)) (perceptronParisiValue f α))) ?_).trans_eq (add_zero _)
    filter_upwards [eventually_ne_atTop 0] with N hN
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
    have hi := (integrable_max_perceptronFreeEnergy (neg_natCast_div_nonpos N) hf hf0
      patternLaw[⌈α * N⌉₊, N]).const_mul (N : ℝ)⁻¹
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

/-- The logarithm of the truncated fraction of the solutions is integrable, for any law `Q` of the
patterns. -/
theorem integrable_log_max_ncard_patternField_mem {b : ℝ} (hb : b ≤ 0) (hC : MeasurableSet C)
    (Q : Measure (Fin M → Fin N → ℝ)) [IsProbabilityMeasure Q] :
    Integrable (fun x => Real.log (max (Real.exp b)
      (({σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C}.ncard : ℝ) / 2 ^ N))) Q := by
  refine .of_bound (Real.measurable_log.comp (measurable_const.max
    (measurable_ncard_patternField_mem_div hC N M))).aestronglyMeasurable _
    (.of_forall fun x => abs_log_max_le (Real.exp_pos _)
      (Real.exp_le_one_iff.2 hb) ?_)
  rw [ncard_patternField_mem_div_eq_integral]
  exact (integral_mem_Icc_of_forall_mem_Icc
    (fun σ => Finset.prod_nonneg fun a _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    fun σ => Finset.prod_le_one₀ (fun a _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      fun a _ => Set.indicator_le_self' (fun _ _ => zero_le_one) _).2

/-- The logarithm of the truncated fraction of the solutions for `C` is at most the truncated free
energy of a function which is nonnegative on `C`. -/
theorem log_max_ncard_le_max_perceptronFreeEnergy (b : ℝ) (hfC : ∀ y ∈ C, 0 ≤ f y)
    (x : Fin M → Fin N → ℝ) :
    Real.log (max (Real.exp b)
        (({σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C}.ncard : ℝ) / 2 ^ N)) ≤
      max b (perceptronFreeEnergy f x) := by
  rw [← log_max_exp_perceptronFreeEnergy]
  refine Real.log_le_log (lt_max_of_lt_left (Real.exp_pos _)) (max_le_max le_rfl ?_)
  rw [div_le_iff₀ (by positivity)]
  refine (ncard_patternField_mem_le hfC x).trans_eq ?_
  rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log two_pos]

/-- The variational value of a function `f ≤ 0` is at most zero. -/
theorem perceptronParisiValue_nonpos (hf : Measurable f) (hfO : f =O[⊤] fun x => 1 + |x|)
    (hf0 : ∀ y, f y ≤ 0) (hα : 0 ≤ α) : perceptronParisiValue f α ≤ 0 := by
  refine (perceptronParisiValue_le hf hfO hα).trans (mul_nonpos_of_nonneg_of_nonpos hα
    (Real.log_nonpos (integral_nonneg fun y => (Real.exp_pos _).le) ?_))
  exact (integral_mem_Icc_of_forall_mem_Icc (fun y => (Real.exp_pos _).le)
    fun y => Real.exp_le_one_iff.2 (hf0 y)).2

end SpinGlasses

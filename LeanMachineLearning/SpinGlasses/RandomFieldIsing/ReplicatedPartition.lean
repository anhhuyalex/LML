/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExpSumReplicas
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogCoshShift
public import LeanMachineLearning.ForMathlib.Probability.Moments.ReplicaTrick
public import LeanMachineLearning.SpinGlasses.RandomFieldIsing.SelfAveraging
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianPiExp
public import LeanMachineLearning.SpinGlasses.Basic
public import LeanMachineLearning.SpinGlasses.Gibbs.GibbsMeasureNested

/-!
# The replicated partition sum of the random field Ising model

Krzakala--Zdeborová, Section 2.2.1. For the random field Ising model with i.i.d. fields
`h i ∼ μ`, the notes compute `𝔼 Z ^ n` for integer `n` (the number of replicas) and use the
replica trick `𝔼 log Z = lim_{n → 0} (𝔼 Z ^ n - 1) / n`.

* `SpinGlasses.sum_exp_replicas_eq_prod`: for fixed fields and replica multipliers `y a`,
  `∑_{σ¹, …, σⁿ} exp (∑ₐ ∑ᵢ (y a + h i) σᵃᵢ) = ∏ᵢ ∏ₐ 2 cosh (y a + h i)`; this is the step
  "(c) the sum of products is a product of sums".
* `SpinGlasses.integral_sum_exp_replicas_eq_pow`: averaging over i.i.d. fields turns the product
  over sites into an `N`-th power, `(𝔼 ∏ₐ 2 cosh (y a + β h)) ^ N` (step "(d)").
* `SpinGlasses.tendsto_integral_rfimPartition_rpow_sub_one_div`: the replica trick for
  `rfimPartition`, with the exchange of limit and expectation justified.
* `SpinGlasses.tendsto_inv_mul_log_integral_two_mul_cosh_rpow`: `n⁻¹ log 𝔼 (2 cosh (β h + y)) ^ n`
  tends to `𝔼 log (2 cosh (β h + y))` as `n → 0+` (the final step "(d)" of Section 2.2.2).

The delta functions and the contour integrals of steps (a) and (b) are not formalized; the
Hubbard--Stratonovich identity `exp (β S² / (2 N)) = 𝔼 exp (√(β / N) g S)`, `g ∼ N(0, 1)`, makes
them exact (see `SpinGlasses.rfimPartition_pow_eq_integral_prod`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace SpinGlasses

/-- **Summing over `n` replicas** (Krzakala--Zdeborová, Section 2.2.1, step (c)): the sum over all
`n` replicas of `N` Ising spins of `exp (∑ₐ ∑ᵢ (y a + h i) σᵃᵢ)` is the product over sites and
replicas of `2 cosh (y a + h i)`. -/
theorem sum_exp_replicas_eq_prod {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ]
    [DecidableEq ι] (y : κ → ℝ) (h : ι → ℝ) :
    ∑ s : κ → ι → ℤˣ, Real.exp (∑ a, ∑ i, (y a + h i) * ((s a i : ℤ) : ℝ)) =
      ∏ i, ∏ a, 2 * Real.cosh (y a + h i) := by
  rw [Real.sum_exp_sum_sum_eq_prod_prod_sum (fun a i (τ : ℤˣ) => (y a + h i) * ((τ : ℤ) : ℝ))]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun a _ => ?_
  rw [← sum_units_int_exp_mul]
  simp [mul_comm]

/-- **Averaging the replicated sum over independent fields** (Krzakala--Zdeborová,
Section 2.2.1, step (d)): the product over sites becomes a product of one-site averages,
`𝔼 ∑_{σ¹, …, σⁿ} exp (∑ₐ ∑ᵢ (y a + β hᵢ) σᵃᵢ) = ∏ᵢ 𝔼 ∏ₐ 2 cosh (y a + β hᵢ)`; for identically
distributed fields this is the `N`-th power `(𝔼 ∏ₐ 2 cosh (y a + β h)) ^ N`
(`SpinGlasses.integral_sum_exp_replicas_eq_pow`). The replicas and the sites may be indexed by any
finite types. -/
theorem integral_sum_exp_replicas_eq_prod_integral {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (β : ℝ) (y : κ → ℝ) :
    ∫ h : ι → ℝ, ∑ s : κ → ι → ℤˣ,
        Real.exp (∑ a, ∑ i, (y a + β * h i) * ((s a i : ℤ) : ℝ)) ∂(Measure.pi μ) =
      ∏ i, ∫ x, ∏ a, 2 * Real.cosh (y a + β * x) ∂(μ i) := by
  rw [← integral_fintype_prod_eq_prod (fun i x => ∏ a, 2 * Real.cosh (y a + β * x))]
  exact integral_congr_ae
    (Eventually.of_forall fun h => sum_exp_replicas_eq_prod y fun i => β * h i)

/-- **Averaging the replicated sum over i.i.d. fields**: the `N`-th power form of
`SpinGlasses.integral_sum_exp_replicas_eq_prod_integral`,
`𝔼 ∑_{σ¹, …, σⁿ} exp (∑ₐ ∑ᵢ (y a + β hᵢ) σᵃᵢ) = (𝔼 ∏ₐ 2 cosh (y a + β h)) ^ N`. -/
theorem integral_sum_exp_replicas_eq_pow {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ]
    [DecidableEq ι] (μ : Measure ℝ) [IsProbabilityMeasure μ] (β : ℝ) (y : κ → ℝ) :
    ∫ h : ι → ℝ, ∑ s : κ → ι → ℤˣ,
        Real.exp (∑ a, ∑ i, (y a + β * h i) * ((s a i : ℤ) : ℝ)) ∂(Measure.pi fun _ => μ) =
      (∫ x, ∏ a, 2 * Real.cosh (y a + β * x) ∂μ) ^ Fintype.card ι := by
  rw [integral_sum_exp_replicas_eq_prod_integral (fun _ => μ), Finset.prod_const,
    Finset.card_univ]


/-- The exponent of the Gibbs weight of `rfimPartition` is bounded by `|β| N / 2 + |β| ∑ |hᵢ|`. -/
private theorem abs_rfim_exponent_le {N : ℕ} (β : ℝ) (σ : Fin N → ℤˣ) (h : Fin N → ℝ) :
    |β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + ∑ i, β * ((σ i : ℤ) : ℝ) * h i| ≤
      |β| * N / 2 + |β| * ∑ i, |h i| := by
  have h1 : |β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2| ≤ |β| * N / 2 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
      rw [abs_mul, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < 2 * N)]
      have := abs_sum_units_cast_le σ
      rw [Fintype.card_fin] at this
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : |∑ i, ((σ i : ℤ) : ℝ)| ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      nlinarith [abs_nonneg β, mul_le_mul_of_nonneg_left h2 (abs_nonneg β)]
  have h2 : |∑ i, β * ((σ i : ℤ) : ℝ) * h i| ≤ |β| * ∑ i, |h i| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul, abs_mul, abs_units_cast_eq_one, mul_one]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- **The replica trick for the random field Ising model** (Krzakala--Zdeborová, Section 2.2):
for independent fields with a common exponential moment, `(𝔼 Z ^ n - 1) / n → 𝔼 log Z` as `n → 0`. The
exchange of the limit and the expectation, which the notes call "by no means evident", holds
because `Z ^ n` is integrable for all real `n` near `0`. -/
theorem tendsto_integral_rfimPartition_rpow_sub_one_div {N : ℕ} (β : ℝ) {μ : Fin N → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∃ ε : ℝ, 0 < ε ∧ ∀ i, Integrable (fun x => Real.exp (ε * |x|)) (μ i)) :
    Tendsto (fun t : ℝ => ((∫ h : Fin N → ℝ, rfimPartition β h ^ t ∂(Measure.pi μ)) - 1) / t)
      (𝓝[≠] 0) (𝓝 (∫ h : Fin N → ℝ, Real.log (rfimPartition β h) ∂(Measure.pi μ))) := by
  have : Nonempty (Fin N → ℤˣ) := ⟨fun _ => 1⟩
  exact tendsto_integral_sum_exp_rpow_sub_one_div (μ := μ)
    (f := fun (σ : Fin N → ℤˣ) (h : Fin N → ℝ) =>
      β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + ∑ i, β * ((σ i : ℤ) : ℝ) * h i)
    (fun σ => by fun_prop) (fun σ h => abs_rfim_exponent_le β σ h) hμ

/-- **The last step of the replica computation**: for a field law `μ` with an exponential moment
`𝔼 exp (ε |h|) < ∞`, `n⁻¹ log 𝔼 (2 cosh (β h + y)) ^ n → 𝔼 log (2 cosh (β h + y))` as `n → 0+`
(Krzakala--Zdeborová, Section 2.2.2, step (d)). -/
theorem tendsto_inv_mul_log_integral_two_mul_cosh_rpow {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∃ ε : ℝ, 0 < ε ∧ Integrable (fun x => Real.exp (ε * |x|)) μ) (β y : ℝ) :
    Tendsto (fun t : ℝ => Real.log (∫ x, (2 * Real.cosh (β * x + y)) ^ t ∂μ) / t) (𝓝[>] 0)
      (𝓝 (∫ x, Real.log (2 * Real.cosh (β * x + y)) ∂μ)) := by
  have hpos : ∀ x : ℝ, 0 < 2 * Real.cosh (β * x + y) := fun x => by
    have := Real.cosh_pos (β * x + y)
    positivity
  have hmeas : Measurable fun x : ℝ => Real.log (2 * Real.cosh (β * x + y)) :=
    (Real.continuous_log_two_mul_cosh.comp
      (by fun_prop : Continuous fun x : ℝ => β * x + y)).measurable
  obtain ⟨ε, hε, hμε⟩ := hμ
  refine tendsto_log_integral_rpow_div_zero_pos (Eventually.of_forall hpos)
    (mem_interior_integrableExpSet_of_ball (ε := ε / (|β| + 1)) (by positivity) fun t ht => ?_)
  have htε : |t| * |β| ≤ ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, lt_div_iff₀ (by positivity)] at ht
    nlinarith [abs_nonneg t, abs_nonneg β]
  have hexp : Integrable (fun x : ℝ => Real.exp (|t| * |β| * |x|)) μ := hμε.mono'
    (by fun_prop : Continuous fun x : ℝ => Real.exp (|t| * |β| * |x|)).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right htε (abs_nonneg x)))
  refine (hexp.const_mul (Real.exp (|t| * (Real.log 2 + |y|)))).mono'
    (Real.measurable_exp.comp (measurable_const.mul hmeas)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := Real.abs_log_two_mul_cosh_le (β * x + y)
  have h2 : |β * x + y| ≤ |β| * |x| + |y| := by simpa only [abs_mul] using abs_add_le (β * x) y
  calc t * Real.log (2 * Real.cosh (β * x + y)) ≤ |t * Real.log (2 * Real.cosh (β * x + y))| :=
        le_abs_self _
    _ = |t| * |Real.log (2 * Real.cosh (β * x + y))| := abs_mul _ _
    _ ≤ |t| * (Real.log 2 + (|β| * |x| + |y|)) :=
        mul_le_mul_of_nonneg_left (h1.trans (by linarith)) (abs_nonneg t)
    _ = |t| * (Real.log 2 + |y|) + |t| * |β| * |x| := by ring

/-- **Hubbard--Stratonovich form of the replicated partition sum** (the exact version of steps
(a) and (b) of Krzakala--Zdeborová, Section 2.2.1, for `β ≥ 0`): with `n` independent standard
Gaussians `g a`,
`Z_N(β, h) ^ n = 𝔼_g ∏ᵢ ∏ₐ 2 cosh (√(β / N) g a + β hᵢ)`. -/
theorem rfimPartition_pow_eq_integral_prod {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) (n : ℕ)
    (h : Fin N → ℝ) :
    rfimPartition β h ^ n =
      ∫ g : Fin n → ℝ, ∏ i, ∏ a, 2 * Real.cosh (Real.sqrt (β / N) * g a + β * h i)
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  set q := Real.sqrt (β / N) with hqdef
  have hq : ∀ S : ℝ, Real.exp (β / (2 * N) * S ^ 2) =
      ∫ x, Real.exp (q * S * x) ∂(gaussianReal 0 1) := fun S => by
    rw [integral_exp_mul_gaussianReal_zero_one]
    congr 1
    have : q ^ 2 = β / N := Real.sq_sqrt (div_nonneg hβ (Nat.cast_nonneg N))
    rw [mul_pow, this]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · field_simp
  let K : (Fin N → ℤˣ) → ℝ := fun σ => Real.exp (∑ i, β * ((σ i : ℤ) : ℝ) * h i)
  let S : (Fin N → ℤˣ) → ℝ := fun σ => ∑ i, ((σ i : ℤ) : ℝ)
  let F : (Fin n → Fin N → ℤˣ) → (Fin n → ℝ) → ℝ := fun s g =>
    ∏ a, (Real.exp (q * S (s a) * g a) * K (s a))
  have e1 : rfimPartition β h ^ n =
      ∑ s : Fin n → Fin N → ℤˣ, ∏ a, (Real.exp (β / (2 * N) * S (s a) ^ 2) * K (s a)) := by
    rw [← Fin.prod_const, rfimPartition]
    simp_rw [S, K, ← Real.exp_add]
    rw [Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin N → ℤˣ)))
      (fun _ σ => Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
        ∑ i, β * ((σ i : ℤ) : ℝ) * h i)), Fintype.piFinset_univ]
  have hint : ∀ (c k : ℝ), Integrable (fun x : ℝ => Real.exp (c * x) * k) (gaussianReal 0 1) :=
    fun c k => (integrable_exp_mul_gaussianReal c).mul_const k
  have e2 : ∀ s : Fin n → Fin N → ℤˣ, ∏ a, (Real.exp (β / (2 * N) * S (s a) ^ 2) * K (s a)) =
      ∫ g, F s g ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := fun s => by
    have := integral_fintype_prod_eq_prod (𝕜 := ℝ) (ι := Fin n)
      (fun a x => Real.exp (q * S (s a) * x) * K (s a)) (μ := fun _ => gaussianReal 0 1)
    simp_rw [integral_mul_const, ← hq] at this
    exact this.symm
  have e3 : ∀ g : Fin n → ℝ, ∑ s : Fin n → Fin N → ℤˣ, F s g =
      ∏ i, ∏ a, 2 * Real.cosh (q * g a + β * h i) := fun g => by
    rw [← sum_exp_replicas_eq_prod (fun a => q * g a) fun i => β * h i]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [F, K, S, ← Real.exp_add, ← Real.exp_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1]
  simp_rw [e2]
  rw [← integral_finsetSum _ fun s _ => Integrable.fintype_prod fun a => hint _ _]
  exact integral_congr_ae (Eventually.of_forall e3)

end SpinGlasses

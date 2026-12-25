/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.ConvergenceInDistributionAddConst
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
public import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
public import TauCeti.Probability.CentralLimitTheorem.Lindeberg
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting

/-!
# Weighted sums of a function of slightly shifted Gaussians

For independent standard Gaussians `Zᵢ`, a function `g ∈ L⁴(γ)`, weights `wₙᵢ` and shifts `tₙᵢ`
that are uniformly small with `∑ wₙᵢ² → s`, `∑ wₙᵢ tₙᵢ → b` and `∑ |wₙᵢ| tₙᵢ² → 0`,
`∑ᵢ wₙᵢ (g (Zᵢ + tₙᵢ) - E g (Z))` tends in distribution to `N (b E [Z g (Z)], s Var g (Z))`.
The shifts move only the mean, through the first Hermite coefficient of `g`; no differentiability
is needed.

## Main results

* `ProbabilityTheory.abs_integral_comp_add_sub_gaussianReal_le`: the second order bound
  `|E g (Z + t) - E g (Z) - t E [Z g (Z)]| ≤ ‖g‖₂ √(e^{t²} - 1 - t²)`.
* `ProbabilityTheory.tendstoInDistribution_sum_mul_comp_add_gaussianReal`.
-/

public section

open Filter MeasureTheory Real Set
open scoped Topology NNReal RealInnerProductSpace

namespace ProbabilityTheory

local notation "γ" => gaussianReal 0 1

/-- The **Cameron–Martin formula** on the line. -/
theorem integral_comp_add_gaussianReal_eq (g : ℝ → ℝ) (t : ℝ) :
    ∫ z, g (z + t) ∂γ = ∫ z, exp (t * z - t ^ 2 / 2) * g z ∂γ := by
  have h := TauCeti.Probability.integral_comp_add_right_stdGaussian g t
  rw [TauCeti.Probability.stdGaussian_real] at h
  simpa only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, smul_eq_mul] using h

private lemma memLp_exp_mul_sub (t : ℝ) : MemLp (fun z => exp (t * z - t ^ 2 / 2)) 2 γ := by
  refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
  refine ((integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (2 * t)).mul_const
    (exp (-t ^ 2))).congr (.of_forall fun z => ?_)
  simp only [← exp_add, ← exp_natCast_mul]
  congr 1
  push_cast
  ring

private lemma integral_exp_mul_gaussianReal_zero_one (a : ℝ) :
    ∫ z, exp (a * z) ∂γ = exp (a ^ 2 / 2) := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) a
  simpa only [mgf, id, zero_mul, zero_add, NNReal.coe_one, one_mul] using h

private lemma integral_sq_exp_mul_sub (t : ℝ) :
    ∫ z, exp (t * z - t ^ 2 / 2) ^ 2 ∂γ = exp (t ^ 2) := by
  have h (z : ℝ) : exp (t * z - t ^ 2 / 2) ^ 2 = exp (2 * t * z) * exp (-t ^ 2) := by
    simp only [← exp_add, ← exp_natCast_mul]
    congr 1
    push_cast
    ring
  simp only [h]
  rw [integral_mul_const, integral_exp_mul_gaussianReal_zero_one, ← exp_add]
  congr 1
  ring

/-- The `L²` distance between the Cameron–Martin density and its linearisation. -/
private lemma integral_sq_exp_mul_sub_one_sub (t : ℝ) :
    ∫ z, (exp (t * z - t ^ 2 / 2) - (1 + t * z)) ^ 2 ∂γ = exp (t ^ 2) - 1 - t ^ 2 := by
  have hid : MemLp (fun z : ℝ => z) 2 γ := memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  have hlin : MemLp (fun z => 1 + t * z) 2 γ := (memLp_const 1).add (hid.const_mul t)
  have hsq (z : ℝ) : (1 + t * z) ^ 2 = 1 + 2 * t * z + t ^ 2 * z ^ 2 := by ring
  have h0 : ∫ z, z ∂γ = 0 := integral_id_gaussianReal
  have h2 : ∫ z, z ^ 2 ∂γ = 1 := integral_sq_gaussianReal_zero_one
  have hi1 : Integrable (fun z => 2 * t * z) γ := (hid.integrable one_le_two).const_mul _
  have hi2 : Integrable (fun z => t ^ 2 * z ^ 2) γ := hid.integrable_sq.const_mul _
  have hB : ∫ z, (1 + t * z) ^ 2 ∂γ = 1 + t ^ 2 := by
    simp only [hsq]
    have hi3 : Integrable (fun z => 1 + 2 * t * z) γ := (integrable_const (1 : ℝ)).add hi1
    rw [integral_add hi3 hi2,
      integral_add (integrable_const 1) hi1,
      integral_const_mul, integral_const_mul, h0, h2]
    simp
  have hC : ∫ z, exp (t * z - t ^ 2 / 2) * (1 + t * z) ∂γ = 1 + t ^ 2 := by
    rw [← integral_comp_add_gaussianReal_eq (fun z => 1 + t * z) t]
    have h (z : ℝ) : 1 + t * (z + t) = (1 + t ^ 2) + t * z := by ring
    simp only [h]
    rw [integral_add (integrable_const _) ((hid.integrable one_le_two).const_mul t),
      integral_const_mul, h0]
    simp
  have hA := (memLp_exp_mul_sub t).integrable_sq
  have hAB : Integrable (fun z => 2 * (exp (t * z - t ^ 2 / 2) * (1 + t * z))) γ :=
    ((memLp_exp_mul_sub t).integrable_mul hlin).const_mul 2
  have h (z : ℝ) : (exp (t * z - t ^ 2 / 2) - (1 + t * z)) ^ 2 = exp (t * z - t ^ 2 / 2) ^ 2
      - 2 * (exp (t * z - t ^ 2 / 2) * (1 + t * z)) + (1 + t * z) ^ 2 := by ring
  simp only [h]
  rw [integral_add (hA.sub' hAB) hlin.integrable_sq, integral_sub hA hAB, integral_const_mul,
    integral_sq_exp_mul_sub, hB, hC]
  ring

/-- **The shifted Gaussian mean to second order**, for square integrable `g`. -/
theorem abs_integral_comp_add_sub_gaussianReal_le {g : ℝ → ℝ} (hg : MemLp g 2 γ) (t : ℝ) :
    |∫ z, g (z + t) ∂γ - ∫ z, g z ∂γ - t * ∫ z, z * g z ∂γ| ≤
      √(∫ z, g z ^ 2 ∂γ) * √(exp (t ^ 2) - 1 - t ^ 2) := by
  have hid : MemLp (fun z : ℝ => z) 2 γ := memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  have hD : MemLp (fun z => exp (t * z - t ^ 2 / 2) - (1 + t * z)) 2 γ :=
    (memLp_exp_mul_sub t).sub ((memLp_const 1).add (hid.const_mul t))
  have h1 : Integrable (fun z => exp (t * z - t ^ 2 / 2) * g z) γ :=
    (memLp_exp_mul_sub t).integrable_mul hg
  have h2 : Integrable (fun z => t * (z * g z)) γ := (hid.integrable_mul hg).const_mul t
  have h3 := hg.integrable one_le_two
  have heq : ∫ z, g (z + t) ∂γ - ∫ z, g z ∂γ - t * ∫ z, z * g z ∂γ =
      ∫ z, g z * (exp (t * z - t ^ 2 / 2) - (1 + t * z)) ∂γ := by
    have h (z : ℝ) : g z * (exp (t * z - t ^ 2 / 2) - (1 + t * z)) =
        exp (t * z - t ^ 2 / 2) * g z - g z - t * (z * g z) := by ring
    simp only [h]
    rw [integral_sub (h1.sub' h3) h2, integral_sub h1 h3, integral_const_mul,
      integral_comp_add_gaussianReal_eq]
  rw [heq, ← integral_sq_exp_mul_sub_one_sub t,
    ← sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
  exact abs_le_sqrt (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hg hD)

/-- The shifted Gaussian mean tends to the Gaussian mean. -/
theorem tendsto_integral_comp_add_gaussianReal {g : ℝ → ℝ} (hg : MemLp g 2 γ) :
    Tendsto (fun t => ∫ z, g (z + t) ∂γ) (𝓝 0) (𝓝 (∫ z, g z ∂γ)) := by
  have hb : Tendsto (fun t : ℝ => √(∫ z, g z ^ 2 ∂γ) * √(exp (t ^ 2) - 1 - t ^ 2)) (𝓝 0)
      (𝓝 0) := by
    have h : Continuous fun t : ℝ => √(∫ z, g z ^ 2 ∂γ) * √(exp (t ^ 2) - 1 - t ^ 2) := by
      fun_prop
    simpa using h.tendsto 0
  have h0 := squeeze_zero_norm (fun t => (Real.norm_eq_abs _).trans_le
    (abs_integral_comp_add_sub_gaussianReal_le hg t)) hb
  have h1 : Tendsto (fun t : ℝ => t * ∫ z, z * g z ∂γ) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const (∫ z, z * g z ∂γ)
  have h := (h0.add h1).add_const (∫ z, g z ∂γ)
  rw [add_zero, zero_add] at h
  exact h.congr fun t => by ring

/-- Square integrability survives a shift of the argument when `g` is in `L⁴`. -/
theorem memLp_comp_add_gaussianReal {g : ℝ → ℝ} (hgm : Measurable g) (hg : MemLp g 4 γ)
    (t : ℝ) : MemLp (fun z => g (z + t)) 2 γ := by
  refine (memLp_two_iff_integrable_sq
    (hgm.comp (measurable_add_const t)).aestronglyMeasurable).2 ?_
  have hg2 : MemLp (fun z => g z ^ 2) 2 γ := by
    refine (memLp_two_iff_integrable_sq (hgm.pow_const 2).aestronglyMeasurable).2 ?_
    refine (hg.integrable_norm_pow (p := 4) (by norm_num)).congr (.of_forall fun z => ?_)
    simp only [Real.norm_eq_abs, ← pow_mul]
    exact (show Even 4 by decide).pow_abs _
  have h : Integrable (fun z => g z ^ 2) (Measure.map (· + t) γ) := by
    rw [gaussianReal_map_add_const, gaussianReal_of_var_ne_zero _ one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (.of_forall fun _ => gaussianPDF_lt_top)]
    have h := (memLp_exp_mul_sub t).integrable_mul hg2
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (.of_forall fun _ => gaussianPDF_lt_top)] at h
    refine h.congr (.of_forall fun z => ?_)
    simp only [toReal_gaussianPDF, smul_eq_mul, Pi.mul_apply, gaussianPDFReal, ← mul_assoc,
      zero_add, sub_zero]
    congr 1
    rw [mul_assoc, ← exp_add]
    congr 3
    push_cast
    ring
  exact h.comp_measurable (measurable_add_const t)

/-- The tails of `g (Z + t)²` are small uniformly in the shift `|t| ≤ 1`. -/
private lemma integral_indicator_sq_comp_add_le {g : ℝ → ℝ} (hgm : Measurable g)
    (hg : MemLp g 4 γ) {t : ℝ} (ht : |t| ≤ 1) (K : ℝ) :
    ∫ z, {x | K ≤ |g x|}.indicator (fun x => g x ^ 2) (z + t) ∂γ ≤
      exp (1 / 2) * √(∫ z, {x | K ≤ |g x|}.indicator (fun x => g x ^ 4) z ∂γ) := by
  have hS : MeasurableSet {x | K ≤ |g x|} := measurableSet_le measurable_const (by fun_prop)
  set F := {x | K ≤ |g x|}.indicator (fun x => g x ^ 2) with hF
  have hsq (z : ℝ) : F z ^ 2 = {x | K ≤ |g x|}.indicator (fun x => g x ^ 4) z := by
    by_cases h : z ∈ {x | K ≤ |g x|}
    · simp only [hF, indicator_of_mem h, ← pow_mul]
    · simp [hF, indicator_of_notMem h]
  have hF2 : MemLp F 2 γ := by
    refine (memLp_two_iff_integrable_sq
      ((hgm.pow_const 2).indicator hS).aestronglyMeasurable).2 ?_
    have h4 : Integrable (fun z => g z ^ 4) γ := by
      refine (hg.integrable_norm_pow (p := 4) (by norm_num)).congr (.of_forall fun z => ?_)
      exact (show Even 4 by decide).pow_abs _
    exact (h4.indicator hS).congr (.of_forall fun z => (hsq z).symm)
  rw [integral_comp_add_gaussianReal_eq]
  refine (le_abs_self _).trans ((abs_le_sqrt
    (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (memLp_exp_mul_sub t) hF2)).trans ?_)
  rw [integral_sq_exp_mul_sub, sqrt_mul (exp_pos _).le, ← exp_half]
  simp only [hsq]
  gcongr
  exact (sq_le_one_iff_abs_le_one t).2 ht

private lemma tendsto_integral_indicator_pow_four {g : ℝ → ℝ} (hgm : Measurable g)
    (hg : MemLp g 4 γ) :
    Tendsto (fun K => ∫ z, {x | K ≤ |g x|}.indicator (fun x => g x ^ 4) z ∂γ) atTop (𝓝 0) := by
  have h4 : Integrable (fun z => g z ^ 4) γ := by
    refine (hg.integrable_norm_pow (p := 4) (by norm_num)).congr (.of_forall fun z => ?_)
    exact (show Even 4 by decide).pow_abs _
  have h := tendsto_integral_filter_of_dominated_convergence (l := atTop) (μ := γ)
    (F := fun K z => {x | K ≤ |g x|}.indicator (fun x => g x ^ 4) z) (f := fun _ => (0 : ℝ))
    (fun z => g z ^ 4)
    (.of_forall fun K => ((hgm.pow_const 4).indicator
      (measurableSet_le measurable_const (by fun_prop))).aestronglyMeasurable)
    (.of_forall fun K => .of_forall fun z => ?_) h4 (.of_forall fun z => ?_)
  · simpa using h
  · refine (norm_indicator_le_norm_self _ _).trans_eq ?_
    exact Real.norm_of_nonneg ((show Even 4 by decide).pow_nonneg _)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop |g z|] with K hK
    exact (indicator_of_notMem (s := {x | K ≤ |g x|}) hK.not_ge _).symm

variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {w t : (n : ℕ) → ι n → ℝ} {g : ℝ → ℝ} {s b : ℝ}

/-- A weighted sum of uniformly small errors is small if the total weight is bounded. -/
private lemma tendsto_sum_mul_of_forall_eventually {a e : (n : ℕ) → ι n → ℝ} {A : ℝ}
    (ha0 : ∀ n i, 0 ≤ a n i) (ha : Tendsto (fun n => ∑ i, a n i) atTop (𝓝 A))
    (he : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i, |e n i| ≤ ε) :
    Tendsto (fun n => ∑ i, a n i * e n i) atTop (𝓝 0) := by
  have hA : 0 ≤ A := ge_of_tendsto' ha fun n => Finset.sum_nonneg fun i _ => ha0 n i
  refine NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_
  have hA1 : 0 < A + 1 := by linarith
  filter_upwards [he (ε / (A + 1 + 1)) (by positivity),
    ha.eventually (gt_mem_nhds (lt_add_one A))] with n hn hs
  calc ‖∑ i, a n i * e n i‖ ≤ ∑ i, a n i * (ε / (A + 1 + 1)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, Real.norm_of_nonneg (ha0 n i)]
        exact mul_le_mul_of_nonneg_left (hn i) (ha0 n i)
    _ = (∑ i, a n i) * (ε / (A + 1 + 1)) := (Finset.sum_mul _ _ _).symm
    _ ≤ (A + 1) * (ε / (A + 1 + 1)) := by
        exact mul_le_mul_of_nonneg_right hs.le (by positivity)
    _ < ε := by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith

/-- The mean of the sum: only the first Hermite coefficient of `g` survives. -/
private lemma tendsto_sum_mul_shifted_mean (hg : MemLp g 2 γ)
    (ht : ∀ δ > 0, ∀ᶠ n in atTop, ∀ i, |t n i| ≤ δ)
    (hb : Tendsto (fun n => ∑ i, w n i * t n i) atTop (𝓝 b))
    (hr : Tendsto (fun n => ∑ i, |w n i| * t n i ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ i, w n i * (∫ x, g (x + t n i) ∂γ - ∫ x, g x ∂γ)) atTop
      (𝓝 (b * ∫ x, x * g x ∂γ)) := by
  set c := ∫ x, x * g x ∂γ with hc
  set N := √(∫ x, g x ^ 2 ∂γ) with hN
  have hrem : Tendsto (fun n => ∑ i, w n i *
      (∫ x, g (x + t n i) ∂γ - ∫ x, g x ∂γ - t n i * c)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n => N * ∑ i, |w n i| * t n i ^ 2) ?_
      (by simpa using hr.const_mul N)
    filter_upwards [ht 1 one_pos] with n hn
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (abs_integral_comp_add_sub_gaussianReal_le hg (t n i)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
    have h1 : |t n i ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact (sq_le_one_iff_abs_le_one _).2 (hn i)
    refine (sqrt_le_left (sq_nonneg _)).2 ?_
    exact (le_abs_self _).trans (abs_exp_sub_one_sub_id_le h1)
  have h := (hb.mul_const c).add hrem
  rw [add_zero] at h
  refine h.congr fun n => ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- One summand of Lindeberg's sum is controlled by the tail of `g⁴`. -/
private lemma integral_indicator_centred_sq_le (hgm : Measurable g) (hg : MemLp g 4 γ)
    {ε u a m C K : ℝ} (hε : 0 < ε) (hu : |u| ≤ 1) (hmi : |m| ≤ C) (hC0 : 0 < C) (hK0 : 0 < K)
    (ha : |a| ≤ ε / (2 * (K + C))) :
    ∫ x, {x | ε ≤ |a * (g (x + u) - m)|}.indicator (fun x => (a * (g (x + u) - m)) ^ 2) x ∂γ ≤
      a ^ 2 * (4 * (exp (1 / 2) *
        √(∫ z, {x | K ≤ |g x|}.indicator (fun x => g x ^ 4) z ∂γ))) := by
  have hi : Integrable (fun x => {x | K ≤ |g x|}.indicator (fun x => g x ^ 2) (x + u)) γ := by
    refine (memLp_comp_add_gaussianReal hgm hg u).integrable_sq.mono'
      (((hgm.pow_const 2).indicator (measurableSet_le measurable_const
        (by fun_prop : Measurable fun x => |g x|))).comp
        (measurable_add_const _)).aestronglyMeasurable (.of_forall fun x => ?_)
    exact (norm_indicator_le_norm_self _ _).trans_eq (Real.norm_of_nonneg (sq_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (integral_indicator_sq_comp_add_le hgm hg (hu) K)
    (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg (a)))
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun x => indicator_nonneg
    (fun _ _ => sq_nonneg _) _) ((hi.const_mul 4).const_mul _) (.of_forall fun x => ?_)
  by_cases hx : x ∈ {x | ε ≤ |a * (g (x + u) - m)|}
  swap
  · rw [indicator_of_notMem hx]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num)
      (indicator_nonneg (fun _ _ => sq_nonneg _) _))
  rw [indicator_of_mem hx]
  rw [mem_ofPred_eq, abs_mul] at hx
  have hbig : 2 * (K + C) ≤ |g (x + u) - m| := by
    by_contra h
    have h1 := mul_le_mul_of_nonneg_right (ha) (abs_nonneg (g (x + u) - m))
    have h2 : ε / (2 * (K + C)) * |g (x + u) - m| < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      exact mul_lt_mul_of_pos_left (not_le.1 h) hε
    exact absurd (hx.trans h1) (not_le.2 h2)
  have htri := abs_sub (g (x + u)) (m)
  have hK' : K ≤ |g (x + u)| := by linarith
  have h2 : |g (x + u) - m| ≤ |2 * g (x + u)| := by
    rw [abs_mul, abs_two]
    linarith
  beta_reduce
  rw [indicator_of_mem (show x + u ∈ {x | K ≤ |g x|} from hK'), mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact (sq_le_sq.2 h2).trans_eq (by ring)

/-- Lindeberg's condition for the centred summands. -/
private lemma tendsto_sum_integral_indicator_shifted (hgm : Measurable g) (hg : MemLp g 4 γ)
    (hw : ∀ δ > 0, ∀ᶠ n in atTop, ∀ i, |w n i| ≤ δ)
    (ht : ∀ δ > 0, ∀ᶠ n in atTop, ∀ i, |t n i| ≤ δ)
    (hs : Tendsto (fun n => ∑ i, w n i ^ 2) atTop (𝓝 s)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => ∑ i, ∫ x, {x | ε ≤ |w n i * (g (x + t n i) -
        ∫ y, g (y + t n i) ∂γ)|}.indicator
        (fun x => (w n i * (g (x + t n i) - ∫ y, g (y + t n i) ∂γ)) ^ 2) x ∂γ) atTop (𝓝 0) := by
  have hg2 : MemLp g 2 γ := hg.mono_exponent (by norm_num)
  set m := fun u => ∫ y, g (y + u) ∂γ with hm
  obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff.1
    ((tendsto_integral_comp_add_gaussianReal hg2).eventually
      (Metric.closedBall_mem_nhds _ one_pos))
  set C := |∫ y, g y ∂γ| + 1 with hC
  have hmC {u : ℝ} (hu : |u| ≤ r / 2) : |m u| ≤ C := by
    have h := hr (y := u) (by rw [Real.dist_0_eq_abs]; linarith)
    rw [Real.dist_eq] at h
    have h' := abs_sub_abs_le_abs_sub (m u) (∫ y, g y ∂γ)
    simp only [hm, hC] at h h' ⊢
    linarith
  refine NormedAddGroup.tendsto_nhds_zero.2 fun η hη => ?_
  have hs0 : 0 ≤ s := ge_of_tendsto' hs fun n => Finset.sum_nonneg fun i _ => sq_nonneg _
  set B := 4 * exp (1 / 2) * (s + 1) with hB
  have hB0 : 0 < B := by positivity
  have htail : Tendsto (fun K => B *
      √(∫ z, {x | K ≤ |g x|}.indicator (fun x => g x ^ 4) z ∂γ)) atTop (𝓝 0) := by
    simpa using ((tendsto_integral_indicator_pow_four hgm hg).sqrt).const_mul B
  obtain ⟨K, hKη, hK0⟩ := ((htail.eventually (gt_mem_nhds hη)).and
    (eventually_gt_atTop (0 : ℝ))).exists
  have hC0 : 0 < C := by positivity
  filter_upwards [hw (ε / (2 * (K + C))) (by positivity),
    ht (min 1 (r / 2)) (lt_min one_pos (by positivity)),
    hs.eventually (gt_mem_nhds (lt_add_one s))] with n hwn htn hsn
  have key (i : ι n) := integral_indicator_centred_sq_le hgm hg hε ((htn i).trans (min_le_left _ _))
    (hmC ((htn i).trans (min_le_right _ _))) hC0 hK0 (hwn i)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => integral_nonneg fun x =>
    indicator_nonneg (fun _ _ => sq_nonneg _) _)]
  refine (Finset.sum_le_sum fun i _ => key i).trans_lt (lt_of_le_of_lt ?_ hKη)
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right hsn.le (by positivity)).trans_eq ?_
  rw [hB]
  ring

/-- The variance of the centred sum. -/
private lemma tendsto_sum_variance_shifted (hgm : Measurable g) (hg : MemLp g 4 γ)
    (ht : ∀ δ > 0, ∀ᶠ n in atTop, ∀ i, |t n i| ≤ δ)
    (hs : Tendsto (fun n => ∑ i, w n i ^ 2) atTop (𝓝 s)) :
    Tendsto (fun n => ∑ i, w n i ^ 2 * Var[fun x => g (x + t n i); γ]) atTop
      (𝓝 (s * Var[g; γ])) := by
  have hg2 : MemLp g 2 γ := hg.mono_exponent (by norm_num)
  have hsq : MemLp (fun z => g z ^ 2) 2 γ := by
    refine (memLp_two_iff_integrable_sq (hgm.pow_const 2).aestronglyMeasurable).2 ?_
    refine (hg.integrable_norm_pow (p := 4) (by norm_num)).congr (.of_forall fun z => ?_)
    simp only [Real.norm_eq_abs, ← pow_mul]
    exact (show Even 4 by decide).pow_abs _
  have hV : Tendsto (fun u => Var[fun x => g (x + u); γ]) (𝓝 0) (𝓝 Var[g; γ]) := by
    have h := (tendsto_integral_comp_add_gaussianReal hsq).sub
      ((tendsto_integral_comp_add_gaussianReal hg2).pow 2)
    rw [variance_eq_sub hg2]
    refine h.congr fun u => ?_
    rw [variance_eq_sub (memLp_comp_add_gaussianReal hgm hg u)]
    rfl
  have he : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i,
      |Var[fun x => g (x + t n i); γ] - Var[g; γ]| ≤ ε := by
    intro ε hε
    obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff.1
      (hV.eventually (Metric.closedBall_mem_nhds _ hε))
    filter_upwards [ht (r / 2) (by positivity)] with n hn i
    have h := hr (y := t n i) (by rw [Real.dist_0_eq_abs]; linarith [hn i])
    rwa [Real.dist_eq] at h
  have h := (tendsto_sum_mul_of_forall_eventually (fun n i => sq_nonneg (w n i)) hs he).add
    (hs.mul_const Var[g; γ])
  rw [zero_add] at h
  refine h.congr fun n => ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Central limit theorem for a function of slightly shifted Gaussians.** -/
theorem tendstoInDistribution_sum_mul_comp_add_gaussianReal (hgm : Measurable g)
    (hg : MemLp g 4 γ) (hw : ∀ δ > 0, ∀ᶠ n in atTop, ∀ i, |w n i| ≤ δ)
    (ht : ∀ δ > 0, ∀ᶠ n in atTop, ∀ i, |t n i| ≤ δ)
    (hs : Tendsto (fun n => ∑ i, w n i ^ 2) atTop (𝓝 s))
    (hb : Tendsto (fun n => ∑ i, w n i * t n i) atTop (𝓝 b))
    (hr : Tendsto (fun n => ∑ i, |w n i| * t n i ^ 2) atTop (𝓝 0)) :
    TendstoInDistribution (fun n z => ∑ i, w n i * (g (z i + t n i) - ∫ x, g x ∂γ)) atTop id
      (fun n => Measure.pi fun _ : ι n => γ)
      (gaussianReal (b * ∫ x, x * g x ∂γ) (s * Var[g; γ]).toNNReal) := by
  set c := b * ∫ x, x * g x ∂γ with hc
  set v := (s * Var[g; γ]).toNNReal with hv
  set X : (n : ℕ) → ι n → (ι n → ℝ) → ℝ := fun n i z =>
    w n i * (g (z i + t n i) - ∫ y, g (y + t n i) ∂γ) with hX
  have hs0 : 0 ≤ s := ge_of_tendsto' hs fun n => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hmem (n : ℕ) (i : ι n) :
      MemLp (fun x => w n i * (g (x + t n i) - ∫ y, g (y + t n i) ∂γ)) 2 γ :=
    ((memLp_comp_add_gaussianReal hgm hg _).sub (memLp_const _)).const_mul _
  have hev (n : ℕ) (i : ι n) :=
    measurePreserving_eval (fun _ : ι n => γ) i
  have hY : HasLaw (fun x => x - c) (gaussianReal 0 v) (gaussianReal c v) :=
    ⟨by fun_prop, by rw [gaussianReal_map_sub_const, sub_self]⟩
  have hclt : TendstoInDistribution (fun n z => ∑ i, X n i z) atTop (fun x => x - c)
      (fun n => Measure.pi fun _ : ι n => γ) (gaussianReal c v) := by
    refine HasLaw.tendstoInDistribution_sum_of_lindeberg (X := X) hY (fun n => ?_)
      (fun n i => (hmem n i).comp_measurePreserving (hev n i)) (fun n i => ?_) ?_ (fun ε hε => ?_)
    · exact iIndepFun_pi (X := fun i x => w n i * (g (x + t n i) - ∫ y, g (y + t n i) ∂γ))
        fun i => (hmem n i).aestronglyMeasurable.aemeasurable
    · have hi := (memLp_comp_add_gaussianReal hgm hg (t n i)).integrable one_le_two
      refine (integral_comp_eval (μ := fun _ : ι n => γ) (i := i)
        (hmem n i).aestronglyMeasurable).trans ?_
      rw [integral_const_mul, integral_sub hi (integrable_const _)]
      simp
    · have h := tendsto_sum_variance_shifted hgm hg ht hs
      rw [hv, Real.coe_toNNReal _ (mul_nonneg hs0 (variance_nonneg _ _))]
      refine h.congr fun n => Finset.sum_congr rfl fun i _ => ?_
      refine Eq.symm (((hev n i).variance_fun_comp
        (hmem n i).aestronglyMeasurable.aemeasurable).trans ?_)
      rw [variance_const_mul, variance_sub_const
        (memLp_comp_add_gaussianReal hgm hg (t n i)).aestronglyMeasurable]
    · refine (tendsto_sum_integral_indicator_shifted hgm hg hw ht hs hε).congr fun n =>
        Finset.sum_congr rfl fun i _ => Eq.symm ?_
      have hS : MeasurableSet {x : ℝ | ε ≤ |w n i * (g (x + t n i) -
          ∫ y, g (y + t n i) ∂γ)|} := measurableSet_le measurable_const (by fun_prop)
      exact integral_comp_eval (μ := fun _ : ι n => γ) (i := i)
        ((hmem n i).integrable_sq.indicator hS).aestronglyMeasurable
  have h := hclt.add_tendsto_const
    (tendsto_sum_mul_shifted_mean (hg.mono_exponent (by norm_num)) ht hb hr)
  have hlim : (fun x : ℝ => x - c + c) = id := funext fun x => sub_add_cancel x c
  beta_reduce at h
  rw [hlim] at h
  have e (n : ℕ) : (fun z : ι n → ℝ => ∑ i, X n i z +
      ∑ i, w n i * (∫ x, g (x + t n i) ∂γ - ∫ x, g x ∂γ)) =
      fun z => ∑ i, w n i * (g (z i + t n i) - ∫ x, g x ∂γ) := by
    funext z
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [hX]; ring
  convert h using 2 with n
  exact (e n).symm

end ProbabilityTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.InnerPowMoments
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianGram
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The covariance map of a function of a Gaussian pair

For a centred Gaussian pair `(X, Y)` with variances `q` and covariance `c ∈ [0, q]`, the map
`c ↦ E f(X) f(Y)` is written through a common Gaussian part as
`gaussianCovMap f q c = E_z (E_a f (√c z + √(q - c) a))²`. It is increasing, its derivative is the
covariance map of `f'`, hence it is convex, and it is a contraction of `[0, q]` exactly when
`E f'(√q Z)² ≤ 1`.

## Main results

* `ProbabilityTheory.integral_mul_multivariateGaussian_eq_gaussianCovMap`: the probabilistic
  meaning.
* `ProbabilityTheory.monotoneOn_gaussianCovMap`, `ProbabilityTheory.convexOn_gaussianCovMap`.
* `ProbabilityTheory.hasDerivWithinAt_gaussianCovMap`: the left derivative is the covariance map of
  the derivative.
* `ProbabilityTheory.lipschitzOnWith_one_gaussianCovMap_iff`: the contraction criterion.

## References

* E. Bolthausen, *An iterative construction of solutions of the TAP equations for the
  Sherrington-Kirkpatrick model*, Comm. Math. Phys. 325 (2014).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal Matrix

namespace ProbabilityTheory

local notation "γ" => gaussianReal 0 1

/-- The covariance map of `f` at total variance `q`: the mean of `f X * f Y` for a centred Gaussian
pair with variances `q` and covariance `c`, written through the common part of `X` and `Y`. -/
noncomputable def gaussianCovMap (f : ℝ → ℝ) (q c : ℝ) : ℝ :=
  ∫ z, (∫ a, f (√c * z + √(q - c) * a) ∂γ) ^ 2 ∂γ

theorem gaussianCovMap_def (f : ℝ → ℝ) (q c : ℝ) :
    gaussianCovMap f q c = ∫ z, (∫ a, f (√c * z + √(q - c) * a) ∂γ) ^ 2 ∂γ := (rfl)

/-- At full covariance the two variables coincide. -/
theorem gaussianCovMap_self (f : ℝ → ℝ) (q : ℝ) :
    gaussianCovMap f q q = ∫ z, f (√q * z) ^ 2 ∂γ := by
  simp [gaussianCovMap_def]

/-- Two independent Gaussian increments add up to one. -/
theorem integral_integral_comp_add_mul_gaussianReal {g : ℝ → ℝ} (hg : Measurable g) {M : ℝ}
    (hM : ∀ x, |g x| ≤ M) {a b c : ℝ} (h : c ^ 2 = a ^ 2 + b ^ 2) (x : ℝ) :
    ∫ y, ∫ z, g (x + a * y + b * z) ∂γ ∂γ = ∫ w, g (x + c * w) ∂γ := by
  have hlaw (d : ℝ) : HasLaw (fun y => d * y) (gaussianReal 0 (.mk (d ^ 2) (sq_nonneg d))) γ := by
    have h1 := gaussianReal_const_mul (HasLaw.id (μ := γ)) d
    rwa [mul_zero, mul_one] at h1
  have hmap : (Measure.prod γ γ).map (fun p => a * p.1 + b * p.2) =
      Measure.map (fun w => c * w) γ := by
    rw [map_prod_add_gaussianReal (hlaw a) (hlaw b), (hlaw c).map_eq, add_zero]
    congr 1
    exact NNReal.eq h.symm
  have hgx : Measurable fun s => g (x + s) := hg.comp (measurable_const_add x)
  have hint : Integrable (fun p : ℝ × ℝ => g (x + a * p.1 + b * p.2)) (Measure.prod γ γ) :=
    .of_bound (hg.comp (by fun_prop)).aestronglyMeasurable M (ae_of_all _ fun _ => hM _)
  rw [← integral_prod _ hint]
  simp only [add_assoc]
  rw [← integral_map (φ := fun p : ℝ × ℝ => a * p.1 + b * p.2) (by fun_prop)
      hgx.aestronglyMeasurable, hmap, integral_map (by fun_prop) hgx.aestronglyMeasurable]

section

variable {f : ℝ → ℝ} {M q : ℝ}

/-- The smoothed function is measurable and bounded. -/
private theorem measurable_smooth (hf : Measurable f) (s : ℝ) :
    Measurable fun x => ∫ a, f (x + s * a) ∂γ :=
  (hf.comp (by fun_prop : Measurable fun p : ℝ × ℝ => p.1 + s * p.2)).stronglyMeasurable
    |>.integral_prod_right'.measurable

private theorem abs_smooth_le (hM : ∀ x, |f x| ≤ M) (s x : ℝ) :
    |∫ a, f (x + s * a) ∂γ| ≤ M := by
  simpa using norm_integral_le_of_norm_le_const (μ := γ) (f := fun a => f (x + s * a))
    (C := M) (ae_of_all _ fun a => hM _)

/-- Smoothing the common part: the covariance map at total variance `q` is the one at total
variance `d` of the function smoothed by the variance `q - d`. -/
theorem gaussianCovMap_eq_smooth (hf : Measurable f) (hM : ∀ x, |f x| ≤ M) {c d : ℝ}
    (hcd : c ≤ d) (hdq : d ≤ q) :
    gaussianCovMap f q c = gaussianCovMap (fun x => ∫ a, f (x + √(q - d) * a) ∂γ) d c := by
  have h : √(q - c) ^ 2 = √(d - c) ^ 2 + √(q - d) ^ 2 := by
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    ring
  simp only [gaussianCovMap_def]
  simp only [← integral_integral_comp_add_mul_gaussianReal hf hM h]

/-- **The covariance map is increasing.** -/
theorem monotoneOn_gaussianCovMap (hf : Measurable f) (hM : ∀ x, |f x| ≤ M) :
    MonotoneOn (gaussianCovMap f q) (Icc 0 q) := by
  intro c hc d hd hcd
  set φ := fun x => ∫ a, f (x + √(q - d) * a) ∂γ with hφ
  have hφm : Measurable φ := measurable_smooth hf _
  have hφM : ∀ x, |φ x| ≤ M := abs_smooth_le hM _
  have h : √d ^ 2 = √c ^ 2 + √(d - c) ^ 2 := by
    rw [Real.sq_sqrt hd.1, Real.sq_sqrt hc.1, Real.sq_sqrt (by linarith)]
    ring
  have hsq : Measurable fun x => φ x ^ 2 := hφm.pow_const 2
  have hsqM (x : ℝ) : |φ x ^ 2| ≤ M ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hφM x) 2
  have hR : gaussianCovMap f q d = ∫ z, ∫ b, φ (√c * z + √(d - c) * b) ^ 2 ∂γ ∂γ := by
    rw [gaussianCovMap_eq_smooth hf hM le_rfl hd.2, gaussianCovMap_self]
    have h2 := integral_integral_comp_add_mul_gaussianReal hsq hsqM h 0
    simp only [zero_add] at h2
    exact h2.symm
  rw [hR, gaussianCovMap_eq_smooth hf hM hcd hd.2, ← hφ, gaussianCovMap_def]
  have hin (z : ℝ) : MemLp (fun b => φ (√c * z + √(d - c) * b)) 2 γ :=
    .of_bound (hφm.comp (by fun_prop)).aestronglyMeasurable M (ae_of_all _ fun _ => hφM _)
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ?_ (ae_of_all _ fun z => ?_)
  · refine .of_bound ?_ (M ^ 2) (ae_of_all _ fun z => ?_)
    · exact ((hsq.comp (by fun_prop : Measurable fun p : ℝ × ℝ =>
        √c * p.1 + √(d - c) * p.2)).stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    · simpa using norm_integral_le_of_norm_le_const (μ := γ)
        (f := fun b => φ (√c * z + √(d - c) * b) ^ 2) (C := M ^ 2) (ae_of_all _ fun b => hsqM _)
  · have h3 := variance_nonneg (fun b => φ (√c * z + √(d - c) * b)) γ
    rw [variance_eq_sub (hin z)] at h3
    exact sub_nonneg.1 h3

/-- The defect from the diagonal value is the mean conditional variance. -/
theorem gaussianCovMap_self_sub (hf : Measurable f) (hM : ∀ x, |f x| ≤ M) {c : ℝ} (hc : 0 ≤ c)
    (hcq : c ≤ q) :
    gaussianCovMap f q q - gaussianCovMap f q c =
      ∫ z, (∫ p, (f (√c * z + √(q - c) * p.1) - f (√c * z + √(q - c) * p.2)) ^ 2 / 2
        ∂Measure.prod γ γ) ∂γ := by
  have h : √q ^ 2 = √c ^ 2 + √(q - c) ^ 2 := by
    rw [Real.sq_sqrt (hc.trans hcq), Real.sq_sqrt hc, Real.sq_sqrt (by linarith)]
    ring
  have hsqM (x : ℝ) : |f x ^ 2| ≤ M ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2
  have h2 := integral_integral_comp_add_mul_gaussianReal (hf.pow_const 2) hsqM h 0
  simp only [zero_add] at h2
  have hin (z : ℝ) : MemLp (fun a => f (√c * z + √(q - c) * a)) 2 γ :=
    .of_bound (hf.comp (by fun_prop)).aestronglyMeasurable M (ae_of_all _ fun _ => hM _)
  have hvar (z : ℝ) : ∫ p, (f (√c * z + √(q - c) * p.1) - f (√c * z + √(q - c) * p.2)) ^ 2 / 2
        ∂Measure.prod γ γ = (∫ a, f (√c * z + √(q - c) * a) ^ 2 ∂γ) -
      (∫ a, f (√c * z + √(q - c) * a) ∂γ) ^ 2 := by
    set g := fun a => f (√c * z + √(q - c) * a)
    have hg : Integrable g γ := (hin z).integrable one_le_two
    have i1 : Integrable (fun p : ℝ × ℝ => g p.1 ^ 2 / 2) (Measure.prod γ γ) :=
      ((hin z).integrable_sq.comp_fst _).div_const 2
    have i2 : Integrable (fun p : ℝ × ℝ => g p.2 ^ 2 / 2) (Measure.prod γ γ) :=
      ((hin z).integrable_sq.comp_snd _).div_const 2
    have i3 : Integrable (fun p : ℝ × ℝ => g p.1 * g p.2) (Measure.prod γ γ) := hg.mul_prod hg
    have e (p : ℝ × ℝ) : (g p.1 - g p.2) ^ 2 / 2 =
        g p.1 ^ 2 / 2 + g p.2 ^ 2 / 2 - g p.1 * g p.2 := by ring
    have i12 : Integrable (fun p : ℝ × ℝ => g p.1 ^ 2 / 2 + g p.2 ^ 2 / 2) (Measure.prod γ γ) :=
      i1.add i2
    rw [integral_congr_ae (ae_of_all _ e), integral_sub i12 i3, integral_add i1 i2,
      integral_fun_fst (fun a => g a ^ 2 / 2), integral_fun_snd (fun a => g a ^ 2 / 2),
      integral_prod_mul, integral_div]
    simp only [probReal_univ, one_smul]
    ring
  have i1 : Integrable (fun z => ∫ a, f (√c * z + √(q - c) * a) ^ 2 ∂γ) γ := by
    refine .of_bound ?_ (M ^ 2) (ae_of_all _ fun z => ?_)
    · exact (((hf.pow_const 2).comp (by fun_prop : Measurable fun p : ℝ × ℝ =>
        √c * p.1 + √(q - c) * p.2)).stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    · simpa using norm_integral_le_of_norm_le_const (μ := γ)
        (f := fun a => f (√c * z + √(q - c) * a) ^ 2) (C := M ^ 2) (ae_of_all _ fun a => hsqM _)
  have i2 : Integrable (fun z => (∫ a, f (√c * z + √(q - c) * a) ∂γ) ^ 2) γ := by
    refine .of_bound ?_ (M ^ 2) (ae_of_all _ fun z => ?_)
    · exact (((hf.comp (by fun_prop : Measurable fun p : ℝ × ℝ =>
        √c * p.1 + √(q - c) * p.2)).stronglyMeasurable.integral_prod_right').measurable.pow_const
          2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      simpa using norm_integral_le_of_norm_le_const (μ := γ)
        (f := fun a => f (√c * z + √(q - c) * a)) (C := M) (ae_of_all _ fun a => hM _)
  simp only [hvar]
  rw [integral_sub i1 i2, h2, gaussianCovMap_self, gaussianCovMap_def]

private theorem integrable_sq_sub_prod_gaussianReal :
    Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (Measure.prod γ γ) :=
  have h2 : MemLp (fun x : ℝ => x) 2 γ := memLp_id_gaussianReal 2
  ((h2.comp_fst γ).sub (h2.comp_snd γ)).integrable_sq

/-- The second moment of the difference of two independent standard Gaussians is two. -/
private theorem integral_sq_sub_prod_gaussianReal :
    ∫ p, (p.1 - p.2) ^ 2 ∂Measure.prod γ γ = 2 := by
  have h2 : MemLp (fun x : ℝ => x) 2 γ := memLp_id_gaussianReal 2
  have hi : Integrable (fun x : ℝ => x) γ := h2.integrable one_le_two
  have i1 : Integrable (fun p : ℝ × ℝ => p.1 ^ 2) (Measure.prod γ γ) := h2.integrable_sq.comp_fst _
  have i2 : Integrable (fun p : ℝ × ℝ => p.2 ^ 2) (Measure.prod γ γ) := h2.integrable_sq.comp_snd _
  have i3 : Integrable (fun p : ℝ × ℝ => 2 * (p.1 * p.2)) (Measure.prod γ γ) :=
    (hi.mul_prod hi).const_mul 2
  have e (p : ℝ × ℝ) : (p.1 - p.2) ^ 2 = p.1 ^ 2 + p.2 ^ 2 - 2 * (p.1 * p.2) := by ring
  have i12 : Integrable (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) (Measure.prod γ γ) := i1.add i2
  rw [integral_congr_ae (ae_of_all _ e), integral_sub i12 i3, integral_add i1 i2,
    integral_fun_fst (fun x => x ^ 2), integral_fun_snd (fun x => x ^ 2), integral_const_mul,
    integral_prod_mul (fun x => x) (fun x => x), integral_sq_gaussianReal_zero_one,
    integral_id_gaussianReal]
  simp only [probReal_univ, one_smul]
  norm_num

private theorem tendsto_sqrt_sub_nhdsNE (q : ℝ) :
    Tendsto (fun c => √(q - c)) (𝓝[<] q) (𝓝[≠] 0) := by
  have h : Continuous fun c => √(q - c) := by fun_prop
  refine tendsto_nhdsWithin_iff.2 ⟨by simpa using (h.tendsto q).mono_left nhdsWithin_le_nhds, ?_⟩
  exact eventually_nhdsWithin_of_forall fun c hc => (Real.sqrt_pos.2 (sub_pos.2 (mem_Iio.1 hc))).ne'

/-- A difference quotient of a continuously differentiable function at two points close to each
other converges to the derivative. -/
private theorem tendsto_sub_div_of_contDiff (hf : ContDiff ℝ 1 f) {ι : Type*} {l : Filter ι}
    {x s : ι → ℝ} {x₀ a b : ℝ} (hx : Tendsto x l (𝓝 x₀)) (hs' : Tendsto s l (𝓝[≠] 0)) :
    Tendsto (fun i => (f (x i + s i * a) - f (x i + s i * b)) / s i) l
      (𝓝 (deriv f x₀ * (a - b))) := by
  obtain ⟨hs, hs0⟩ := tendsto_nhdsWithin_iff.1 hs'
  have hd : HasStrictDerivAt f (deriv f x₀) x₀ := hf.contDiffAt.hasStrictDerivAt
    ((hf.differentiable one_ne_zero) x₀).hasDerivAt one_ne_zero
  have hp : Tendsto (fun i => (x i + s i * a, x i + s i * b)) l (𝓝 (x₀, x₀)) := by
    have h (d : ℝ) : Tendsto (fun i => x i + s i * d) l (𝓝 x₀) := by
      simpa using hx.add (hs.mul_const d)
    exact (h a).prodMk_nhds (h b)
  have ho := (hd.hasStrictFDerivAt.isLittleO.comp_tendsto hp)
  have hO : (fun i => (x i + s i * a) - (x i + s i * b)) =O[l] s := by
    refine Asymptotics.IsBigO.of_bound |a - b| (Eventually.of_forall fun i => ?_)
    rw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul, mul_comm, Real.norm_eq_abs (a - b)]
  have h0 := (ho.trans_isBigO hO).tendsto_div_nhds_zero
  have h1 := h0.add_const (deriv f x₀ * (a - b))
  rw [zero_add] at h1
  refine h1.congr' (hs0.mono fun i (hi : s i ≠ 0) => ?_)
  simp only [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  field_simp
  ring

/-- Half the squared difference quotient of a Lipschitz function, in two directions. -/
private theorem norm_sq_slope_le {L : ℝ≥0} (hf : LipschitzWith L f) (x s a b : ℝ) :
    ‖((f (x + s * a) - f (x + s * b)) / s) ^ 2 / 2‖ ≤ (L : ℝ) ^ 2 * (a - b) ^ 2 / 2 := by
  have h1 : |(f (x + s * a) - f (x + s * b)) / s| ≤ L * |a - b| := by
    rw [abs_div]
    refine div_le_of_le_mul₀ (abs_nonneg _) (by positivity) ?_
    have := hf.dist_le_mul (x + s * a) (x + s * b)
    rw [Real.dist_eq, Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul] at this
    exact this.trans_eq (by ring)
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, mul_pow, sq_abs] at h2
  rw [Real.norm_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right h2 zero_le_two

/-- The difference quotient of the covariance map at the diagonal. -/
private theorem tendsto_slope_gaussianCovMap_self (hf : ContDiff ℝ 1 f) (hM : ∀ x, |f x| ≤ M)
    {L : ℝ≥0} (hL : ∀ x, |deriv f x| ≤ L) (hq : 0 < q) :
    Tendsto (fun c => (gaussianCovMap f q q - gaussianCovMap f q c) / (q - c)) (𝓝[<] q)
      (𝓝 (∫ z, deriv f (√q * z) ^ 2 ∂γ)) := by
  have hfm : Measurable f := hf.continuous.measurable
  have hLip : LipschitzWith L f :=
    lipschitzWith_of_nnNorm_deriv_le (hf.differentiable one_ne_zero) fun x => by
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact hL x
  set ρ := Measure.prod γ γ
  set F := fun (c z : ℝ) (p : ℝ × ℝ) =>
    ((f (√c * z + √(q - c) * p.1) - f (√c * z + √(q - c) * p.2)) / √(q - c)) ^ 2 / 2 with hF
  have hbound (c z : ℝ) (p : ℝ × ℝ) : ‖F c z p‖ ≤ (L : ℝ) ^ 2 * (p.1 - p.2) ^ 2 / 2 :=
    norm_sq_slope_le hLip (√c * z) (√(q - c)) p.1 p.2
  have hρ : Integrable (fun p : ℝ × ℝ => (L : ℝ) ^ 2 * (p.1 - p.2) ^ 2 / 2) ρ :=
    (integrable_sq_sub_prod_gaussianReal.const_mul _).div_const 2
  have hFm (c : ℝ) : Measurable fun w : ℝ × (ℝ × ℝ) => F c w.1 w.2 := by
    simp only [hF]
    fun_prop
  have hinner (z : ℝ) : Tendsto (fun c => ∫ p, F c z p ∂ρ) (𝓝[<] q)
      (𝓝 (∫ p, deriv f (√q * z) ^ 2 * (p.1 - p.2) ^ 2 / 2 ∂ρ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun c =>
      ((hFm c).comp measurable_prodMk_left).aestronglyMeasurable)
      (Eventually.of_forall fun c => ae_of_all _ (hbound c z)) hρ (ae_of_all _ fun p => ?_)
    have hx : Tendsto (fun c => √c * z) (𝓝[<] q) (𝓝 (√q * z)) :=
      ((Real.continuous_sqrt.tendsto q).mul_const z).mono_left nhdsWithin_le_nhds
    have h := ((tendsto_sub_div_of_contDiff hf (a := p.1) (b := p.2) hx
      (tendsto_sqrt_sub_nhdsNE q)).pow 2).div_const 2
    rwa [mul_pow] at h
  have hval (z : ℝ) : ∫ p, deriv f (√q * z) ^ 2 * (p.1 - p.2) ^ 2 / 2 ∂ρ =
      deriv f (√q * z) ^ 2 := by
    rw [integral_div, integral_const_mul, integral_sq_sub_prod_gaussianReal]
    ring
  have houter : Tendsto (fun c => ∫ z, (∫ p, F c z p ∂ρ) ∂γ) (𝓝[<] q)
      (𝓝 (∫ z, deriv f (√q * z) ^ 2 ∂γ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => ∫ p, (L : ℝ) ^ 2 * (p.1 - p.2) ^ 2 / 2 ∂ρ)
      (Eventually.of_forall fun c =>
        ((hFm c).stronglyMeasurable.integral_prod_right').aestronglyMeasurable)
      (Eventually.of_forall fun c => ae_of_all _ fun z =>
        norm_integral_le_of_norm_le hρ (ae_of_all _ (hbound c z)))
      (integrable_const _) (ae_of_all _ fun z => ?_)
    simpa only [hval] using hinner z
  refine houter.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hq] with c hc
  rw [gaussianCovMap_self_sub hfm hM hc.1.le hc.2.le, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  rw [← integral_div]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [hF, div_pow, Real.sq_sqrt (sub_pos.2 hc.2).le]
  ring

/-- The derivative of the smoothed function is the smoothed derivative. -/
private theorem hasDerivAt_smooth (hf : ContDiff ℝ 1 f) (hM : ∀ x, |f x| ≤ M) {L : ℝ}
    (hL : ∀ x, |deriv f x| ≤ L) (s x : ℝ) :
    HasDerivAt (fun x => ∫ a, f (x + s * a) ∂γ) (∫ a, deriv f (x + s * a) ∂γ) x := by
  have hfm : Measurable f := hf.continuous.measurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => L) (s := univ)
    (F := fun x a => f (x + s * a)) (F' := fun x a => deriv f (x + s * a)) univ_mem
    (Eventually.of_forall fun y => (hfm.comp (by fun_prop)).aestronglyMeasurable)
    (.of_bound (hfm.comp (by fun_prop)).aestronglyMeasurable M (ae_of_all _ fun a => hM _))
    ((measurable_deriv f).comp (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun a y _ => hL _) (integrable_const L)
    (ae_of_all _ fun a y _ => ?_)).2
  exact ((hf.differentiable one_ne_zero) _).hasDerivAt.comp_add_const y (s * a)

/-- **The derivative of the covariance map is the covariance map of the derivative.** -/
theorem hasDerivWithinAt_gaussianCovMap (hf : ContDiff ℝ 1 f) (hM : ∀ x, |f x| ≤ M) {L : ℝ≥0}
    (hL : ∀ x, |deriv f x| ≤ L) {d : ℝ} (hd : 0 < d) (hdq : d ≤ q) :
    HasDerivWithinAt (gaussianCovMap f q) (gaussianCovMap (deriv f) q d) (Iic d) d := by
  have hfm : Measurable f := hf.continuous.measurable
  set φ := fun x => ∫ a, f (x + √(q - d) * a) ∂γ with hφ
  have hφd := hasDerivAt_smooth hf hM hL (√(q - d))
  have hderiv : deriv φ = fun x => ∫ a, deriv f (x + √(q - d) * a) ∂γ :=
    funext fun x => (hφd x).deriv
  have hφc : ContDiff ℝ 1 φ := by
    refine contDiff_one_iff_deriv.2 ⟨fun x => (hφd x).differentiableAt, ?_⟩
    rw [hderiv]
    refine continuous_of_dominated (bound := fun _ => (L : ℝ))
      (fun x => ((measurable_deriv f).comp (by fun_prop)).aestronglyMeasurable)
      (fun x => ae_of_all _ fun a => hL _) (integrable_const _) (ae_of_all _ fun a => ?_)
    exact (hf.continuous_deriv le_rfl).comp (by fun_prop)
  have hφ' (x : ℝ) : |deriv φ x| ≤ L := by
    rw [hderiv]
    exact abs_smooth_le hL _ _
  have h := tendsto_slope_gaussianCovMap_self hφc (abs_smooth_le hM _) hφ' hd
  have hval : ∫ z, deriv φ (√d * z) ^ 2 ∂γ = gaussianCovMap (deriv f) q d := by
    rw [hderiv, gaussianCovMap_def]
  rw [hasDerivWithinAt_iff_tendsto_slope, Iic_sdiff_right, ← hval]
  refine h.congr' (eventually_nhdsWithin_of_forall fun c hc => ?_)
  have hcd : c ≤ d := (mem_Iio.1 hc).le
  rw [slope_comm, slope_def_field, gaussianCovMap_eq_smooth hfm hM le_rfl hdq,
    gaussianCovMap_eq_smooth hfm hM hcd hdq]

/-- The covariance map is continuous. -/
theorem continuous_gaussianCovMap (hf : Continuous f) (hM : ∀ x, |f x| ≤ M) (q : ℝ) :
    Continuous (gaussianCovMap f q) := by
  have hin : Continuous fun w : ℝ × ℝ => ∫ a, f (√w.1 * w.2 + √(q - w.1) * a) ∂γ :=
    continuous_of_dominated (bound := fun _ => M)
      (fun w => (hf.comp (by fun_prop)).aestronglyMeasurable) (fun w => ae_of_all _ fun a => hM _)
      (integrable_const _) (ae_of_all _ fun a => hf.comp (by fun_prop))
  refine continuous_of_dominated (bound := fun _ => M ^ 2)
    (fun c => ((hin.comp (Continuous.prodMk_right c)).pow 2).aestronglyMeasurable)
    (fun c => ae_of_all _ fun z => ?_) (integrable_const _)
    (ae_of_all _ fun z => (hin.comp (Continuous.prodMk_left z)).pow 2)
  rw [Real.norm_eq_abs, abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  simpa using norm_integral_le_of_norm_le_const (μ := γ)
    (f := fun a => f (√c * z + √(q - c) * a)) (C := M) (ae_of_all _ fun a => hM _)

/-- The increments of the covariance map are integrals of the covariance map of the derivative. -/
theorem gaussianCovMap_sub_eq_integral (hf : ContDiff ℝ 1 f) (hM : ∀ x, |f x| ≤ M) {L : ℝ≥0}
    (hL : ∀ x, |deriv f x| ≤ L) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ q) :
    gaussianCovMap f q y - gaussianCovMap f q x =
      ∫ c in x..y, gaussianCovMap (deriv f) q c := by
  have hG := continuous_gaussianCovMap hf.continuous hM q
  have hG' := continuous_gaussianCovMap (hf.continuous_deriv le_rfl) hL q
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (a := -y) (b := -x)
    (f := fun t => gaussianCovMap f q (-t)) (f' := fun t => -gaussianCovMap (deriv f) q (-t))
    (neg_le_neg hxy) (hG.comp continuous_neg).continuousOn (fun t ht => ?_)
    ((hG'.comp continuous_neg).neg.intervalIntegrable _ _)
  · rw [intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_neg (fun c => gaussianCovMap (deriv f) q c)] at h
    simp only [neg_neg] at h
    linarith
  have h1 : 0 < -t := by linarith [ht.2]
  have h2 := hasDerivWithinAt_gaussianCovMap hf hM hL h1 (by linarith [ht.1] : -t ≤ q)
  have h3 := h2.comp t (hasDerivAt_neg t).hasDerivWithinAt (s := Ioi t)
    fun u (hu : t < u) => mem_Iic.2 (neg_le_neg hu.le)
  exact h3.congr_deriv (mul_neg_one _)

/-- **The covariance map is convex** on `[0, q]`. -/
theorem convexOn_gaussianCovMap (hf : ContDiff ℝ 1 f) (hM : ∀ x, |f x| ≤ M) {L : ℝ≥0}
    (hL : ∀ x, |deriv f x| ≤ L) : ConvexOn ℝ (Icc 0 q) (gaussianCovMap f q) := by
  refine convexOn_of_slope_mono_adjacent (convex_Icc 0 q) fun {x y z} hx hz hxy hyz => ?_
  have hmono := monotoneOn_gaussianCovMap (q := q) (measurable_deriv f) hL
  have hG' := continuous_gaussianCovMap (hf.continuous_deriv le_rfl) hL q
  have hy : y ∈ Icc 0 q := ⟨hx.1.trans hxy.le, hyz.le.trans hz.2⟩
  have h1 : gaussianCovMap f q y - gaussianCovMap f q x ≤
      (y - x) * gaussianCovMap (deriv f) q y := by
    rw [gaussianCovMap_sub_eq_integral hf hM hL hx.1 hxy.le hy.2]
    refine (intervalIntegral.integral_mono_on hxy.le (hG'.intervalIntegrable _ _)
      intervalIntegrable_const fun c hc => hmono ⟨hx.1.trans hc.1, hc.2.trans hy.2⟩ hy hc.2).trans
      (by simp)
  have h2 : (z - y) * gaussianCovMap (deriv f) q y ≤
      gaussianCovMap f q z - gaussianCovMap f q y := by
    rw [gaussianCovMap_sub_eq_integral hf hM hL hy.1 hyz.le hz.2]
    refine le_trans (by simp) (intervalIntegral.integral_mono_on hyz.le intervalIntegrable_const
      (hG'.intervalIntegrable _ _) fun c hc => hmono hy ⟨hy.1.trans hc.1, hc.2.trans hz.2⟩ hc.1)
  rw [div_le_div_iff₀ (sub_pos.2 hxy) (sub_pos.2 hyz)]
  calc (gaussianCovMap f q y - gaussianCovMap f q x) * (z - y)
      ≤ (y - x) * gaussianCovMap (deriv f) q y * (z - y) :=
        mul_le_mul_of_nonneg_right h1 (sub_pos.2 hyz).le
    _ = (z - y) * gaussianCovMap (deriv f) q y * (y - x) := by ring
    _ ≤ (gaussianCovMap f q z - gaussianCovMap f q y) * (y - x) :=
        mul_le_mul_of_nonneg_right h2 (sub_pos.2 hxy).le

/-- **The contraction criterion**: the covariance map is nonexpansive on `[0, q]` if and only if
`E f'(√q Z)² ≤ 1`. -/
theorem lipschitzOnWith_one_gaussianCovMap_iff (hf : ContDiff ℝ 1 f) (hM : ∀ x, |f x| ≤ M)
    {L : ℝ≥0} (hL : ∀ x, |deriv f x| ≤ L) (hq : 0 < q) :
    LipschitzOnWith 1 (gaussianCovMap f q) (Icc 0 q) ↔
      ∫ z, deriv f (√q * z) ^ 2 ∂γ ≤ 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine le_of_tendsto (tendsto_slope_gaussianCovMap_self hf hM hL hq) ?_
    filter_upwards [Ioo_mem_nhdsLT hq] with c hc
    have h1 := h.dist_le_mul q ⟨hq.le, le_rfl⟩ c ⟨hc.1.le, hc.2.le⟩
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
      abs_of_pos (sub_pos.2 hc.2)] at h1
    exact (div_le_one (sub_pos.2 hc.2)).2 ((le_abs_self _).trans h1)
  have hmono := monotoneOn_gaussianCovMap (q := q) (measurable_deriv f) hL
  have hG' := continuous_gaussianCovMap (hf.continuous_deriv le_rfl) hL q
  have key {x y : ℝ} (hx : x ∈ Icc 0 q) (hy : y ∈ Icc 0 q) (hxy : x ≤ y) :
      |gaussianCovMap f q y - gaussianCovMap f q x| ≤ y - x := by
    have hm := monotoneOn_gaussianCovMap (q := q) hf.continuous.measurable hM hx hy hxy
    rw [abs_of_nonneg (sub_nonneg.2 hm), gaussianCovMap_sub_eq_integral hf hM hL hx.1 hxy hy.2]
    refine (intervalIntegral.integral_mono_on hxy (hG'.intervalIntegrable _ _)
      intervalIntegrable_const fun c hc => (?_ : _ ≤ (1 : ℝ))).trans (by simp)
    refine (hmono ⟨hx.1.trans hc.1, hc.2.trans hy.2⟩ ⟨hq.le, le_rfl⟩ (hc.2.trans hy.2)).trans ?_
    rwa [gaussianCovMap_self]
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  rcases le_total x y with hxy | hxy
  · rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (sub_nonneg.2 hxy)]
    exact key hx hy hxy
  · rw [abs_of_nonneg (sub_nonneg.2 hxy)]
    exact key hy hx hxy

/-- **The covariance map is the mean of `f X * f Y`** for a centred Gaussian pair with variances
`q` and covariance `c`. -/
theorem integral_mul_multivariateGaussian_eq_gaussianCovMap (hf : Measurable f)
    (hM : ∀ x, |f x| ≤ M) {c : ℝ} (hc : 0 ≤ c) (hcq : c ≤ q) :
    ∫ x, f (x 0) * f (x 1) ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) !![q, c; c, q] =
      gaussianCovMap f q c := by
  set a : Fin 2 → Unit ⊕ Fin 2 → ℝ := fun r =>
    Sum.elim (fun _ => √c) (Pi.single r (√(q - c))) with ha
  have hS : (!![q, c; c, q] : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of fun r s => a r ⬝ᵥ a s := by
    have h1 := Real.mul_self_sqrt hc
    have h2 := Real.mul_self_sqrt (sub_nonneg.2 hcq)
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [ha, dotProduct, Fintype.sum_sum_type, Pi.single_apply, h1, h2]
  have hm : Measurable fun ξ : Unit ⊕ Fin 2 → ℝ => WithLp.toLp 2 fun r => a r ⬝ᵥ ξ :=
    (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun r => by
      unfold dotProduct
      fun_prop)
  have hF : Measurable fun x : EuclideanSpace ℝ (Fin 2) => f (x 0) * f (x 1) :=
    (hf.comp (PiLp.continuous_apply 2 _ 0).measurable).mul
      (hf.comp (PiLp.continuous_apply 2 _ 1).measurable)
  rw [hS, ← map_toLp_dotProduct_pi_gaussianReal, integral_map hm.aemeasurable
    hF.aestronglyMeasurable]
  have e1 := (measurePreserving_sumPiEquivProdPi_symm
    fun _ : Unit ⊕ Fin 2 => gaussianReal 0 1)
  have e2 := ((measurePreserving_funUnique γ Unit).symm _).prod
    ((measurePreserving_finTwoArrow γ).symm _)
  have e := e1.comp e2
  have hcoord (z : ℝ) (p : ℝ × ℝ) (r : Fin 2) :
      a r ⬝ᵥ (Sum.elim (fun _ => z) ![p.1, p.2]) = √c * z + √(q - c) * ![p.1, p.2] r := by
    fin_cases r <;>
      simp [ha, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hint : Integrable (fun w : ℝ × ℝ × ℝ =>
      f (√c * w.1 + √(q - c) * w.2.1) * f (√c * w.1 + √(q - c) * w.2.2))
      (Measure.prod γ (Measure.prod γ γ)) := by
    refine .of_bound ((hf.comp (by fun_prop)).mul
      (hf.comp (by fun_prop))).aestronglyMeasurable (M * M) (ae_of_all _ fun w => ?_)
    rw [norm_mul]
    exact mul_le_mul (hM _) (hM _) (norm_nonneg _) ((abs_nonneg _).trans (hM 0))
  rw [← e.map_eq]
  refine (integral_map e.measurable.aemeasurable (hF.comp hm).aestronglyMeasurable).trans ?_
  have heq (w : ℝ × ℝ × ℝ) : (MeasurableEquiv.sumPiEquivProdPi fun _ : Unit ⊕ Fin 2 => ℝ).symm
      (Prod.map (MeasurableEquiv.funUnique Unit ℝ).symm MeasurableEquiv.finTwoArrow.symm w) =
      Sum.elim (fun _ => w.1) ![w.2.1, w.2.2] := by
    funext i
    rcases i with i | i
    · rfl
    · fin_cases i <;> rfl
  simp only [Function.comp_apply, heq, hcoord]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [integral_prod _ hint, gaussianCovMap_def]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  rw [sq, ← integral_prod_mul (fun x => f (√c * z + √(q - c) * x))
    fun x => f (√c * z + √(q - c) * x)]

end

end ProbabilityTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Bridge.Standard
public import TauCeti.Statistics.Asymptotic.EmpiricalProcess.Donsker
public import TauCeti.Statistics.Samples.EmpiricalCdf
import LeanMachineLearning.ForMathlib.Combinatorics.VCDimBoxes
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteApproximationOuterConvergence
import LeanMachineLearning.ForMathlib.Probability.Moments.CombinatorialUniformLaw
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.Real.Sqrt
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Moments.Covariance.Basic

/-!
# Donsker's theorem for the empirical distribution function

Let `F` be the distribution function of a probability measure on `ℝ`, and let `F_n` be the empirical
distribution function of `n` independent points. The process `√n (F_n - F)` converges weakly, in the
space of bounded functions on `ℝ`, to `b ∘ F`, where `b` is the standard Brownian bridge. Moreover
the expectations of all Lipschitz functionals converge, bounded or not. The expectations are outer
expectations, so no measurability of the functional or of the process is assumed.

The proof has two parts. The empirical process of a class of square-integrable functions converges
to the Brownian bridge law of the class as soon as both are approximated, uniformly and in mean, by
their values at finitely many functions. For the half-lines the approximation of the empirical
process follows from the bound for the small sets of a VC class, applied to the intervals, and the
approximation of the limit follows from the uniform continuity of the paths of the bridge.

## Main results

* `ProbabilityTheory.tendsto_outerIntegral_empiricalProcess_of_approx` and
  `ProbabilityTheory.tendstoInOuterDistribution_empiricalProcess_of_approx`: convergence of the
  empirical process of a class of functions with finite approximations.
* `ProbabilityTheory.exists_integrable_bound_empiricalProcess_indicator_Iic`: asymptotic
  equicontinuity of the empirical distribution function.
* `ProbabilityTheory.isBrownianBridgeLaw_indicator_Iic`: the law of `b ∘ F` is the Brownian bridge
  law of the half-lines.
* `ProbabilityTheory.tendsto_outerIntegral_empiricalProcess_indicator_Iic`: convergence for
  Lipschitz functionals.
* `ProbabilityTheory.tendstoInOuterDistribution_empiricalProcess_indicator_Iic` and
  `ProbabilityTheory.isDonsker_indicator_Iic`: Donsker's theorem.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.11.
-/

public section

open Filter MeasureTheory Set TauCeti Topology
open scoped ENNReal NNReal unitInterval

namespace ProbabilityTheory

section General

variable {X T : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
  {f : T → X → ℝ}

/-- The empirical process at one function has the variance of the function as its second moment. -/
theorem eLpNorm_empiricalProcess_le
    (hbdd : ∀ x, BddAbove (range fun t => |f t x - ∫ y, f t y ∂P|)) (t : T) (hf : MemLp (f t) 2 P)
    (n : ℕ) :
    eLpNorm (fun x => empiricalProcess P f n x t) 2 (Measure.pi fun _ : Fin n => P) ≤
      ENNReal.ofReal √Var[f t; P] := by
  have hg : MemLp (fun x => f t x - ∫ y, f t y ∂P) 2 P := hf.sub (memLp_const _)
  let Z (x : Fin n → X) : ℝ := (∑ i, fun x : Fin n → X => f t (x i) - ∫ y, f t y ∂P) x
  have hterm (i : Fin n) : MemLp (fun x : Fin n → X => f t (x i) - ∫ y, f t y ∂P) 2
      (Measure.pi fun _ : Fin n => P) :=
    hg.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => P) i)
  have hZ : MemLp Z 2 (Measure.pi fun _ : Fin n => P) := memLp_finsetSum' _ fun i _ => hterm i
  have hZ0 : ∫ x, Z x ∂(Measure.pi fun _ : Fin n => P) = 0 := by
    simp only [Z, Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hterm i).integrable one_le_two]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : ∫ y, (f t y - ∫ y, f t y ∂P) ∂P = 0 := by
      rw [integral_sub (hf.integrable one_le_two) (integrable_const _)]
      simp
    exact (integral_comp_eval (μ := fun _ : Fin n => P) (f := fun y => f t y - ∫ y, f t y ∂P)
      (i := i) hg.aestronglyMeasurable).trans h1
  have hvar : ∫ x, Z x ^ 2 ∂(Measure.pi fun _ : Fin n => P) = n * Var[f t; P] := by
    rw [← variance_of_integral_eq_zero hZ.aemeasurable hZ0]
    refine (variance_sum_pi fun _ => hg).trans ?_
    simp [variance_sub_const hf.aestronglyMeasurable]
  have heq : (fun x => empiricalProcess P f n x t) = fun x => (√n)⁻¹ * Z x := by
    funext x
    rw [empiricalProcess_apply hbdd, Real.sqrt_mul_inv_mul_sum_sub]
    simp [Z]
  rw [heq, (hZ.const_mul _).eLpNorm_two_eq_ofReal_sqrt_integral]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  simp only [Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [integral_const_mul, hvar, ← mul_assoc]
  exact mul_le_of_le_one_left (variance_nonneg _ _) (inv_mul_le_one)

variable {L : Measure (BoundedFn T)}

/-- **Lipschitz functionals of an empirical process.** Let `L` be the Brownian bridge law of a class
of square-integrable functions. If the empirical process and `L` are approximated, uniformly over
the class and in mean, by their values at finitely many functions, then the outer expectations of
every Lipschitz functional of the empirical process converge to its integral under `L`. -/
theorem tendsto_outerIntegral_empiricalProcess_of_approx (hL : IsBrownianBridgeLaw P f L)
    (hbdd : ∀ x, BddAbove (range fun t => |f t x - ∫ y, f t y ∂P|)) (hfm : ∀ t, Measurable (f t))
    (hf : ∀ t, MemLp (f t) 2 P)
    (happrox : ∀ ε > 0, ∃ (m : ℕ) (t : Fin m → T) (p : T → Fin m),
      (∀ᶠ n in atTop, ∃ D : (Fin n → X) → ℝ, Measurable D ∧
        Integrable D (Measure.pi fun _ : Fin n => P) ∧
        ∫ x, D x ∂(Measure.pi fun _ : Fin n => P) ≤ ε ∧
        ∀ x s, |empiricalProcess P f n x s - empiricalProcess P f n x (t (p s))| ≤ D x) ∧
      ∃ D : BoundedFn T → ℝ, Integrable D L ∧ ∫ y, D y ∂L ≤ ε ∧
        ∀ᵐ y ∂L, ∀ s, |y s - y (t (p s))| ≤ D y)
    {H : BoundedFn T → ℝ} {K : ℝ≥0} (hH : LipschitzWith K H) :
    Tendsto (fun n => outerIntegral (Measure.pi fun _ : Fin n => P)
      fun x => H (empiricalProcess P f n x)) atTop (𝓝 (∫ y, H y ∂L)) := by
  have := hL.isProbabilityMeasure
  refine tendsto_outerIntegral_comp_of_marginal (fun n s => ?_) (fun m t => ?_)
    (fun s => ⟨Real.toNNReal √Var[f s; P], .of_forall fun n =>
      eLpNorm_empiricalProcess_le hbdd s (hf s) n⟩) happrox hH
  · simp only [empiricalProcess_apply hbdd]
    have := hfm s
    fun_prop
  · rw [hL.map_marginal]
    exact tendstoInOuterDistribution_marginal_empiricalProcess hbdd hf t

/-- **A class with finite approximations is a Donsker class.** Under the hypotheses of
`ProbabilityTheory.tendsto_outerIntegral_empiricalProcess_of_approx`, the empirical process
converges weakly to `L`. -/
theorem tendstoInOuterDistribution_empiricalProcess_of_approx (hL : IsBrownianBridgeLaw P f L)
    (hbdd : ∀ x, BddAbove (range fun t => |f t x - ∫ y, f t y ∂P|)) (hfm : ∀ t, Measurable (f t))
    (hf : ∀ t, MemLp (f t) 2 P)
    (happrox : ∀ ε > 0, ∃ (m : ℕ) (t : Fin m → T) (p : T → Fin m),
      (∀ᶠ n in atTop, ∃ D : (Fin n → X) → ℝ, Measurable D ∧
        Integrable D (Measure.pi fun _ : Fin n => P) ∧
        ∫ x, D x ∂(Measure.pi fun _ : Fin n => P) ≤ ε ∧
        ∀ x s, |empiricalProcess P f n x s - empiricalProcess P f n x (t (p s))| ≤ D x) ∧
      ∃ D : BoundedFn T → ℝ, Integrable D L ∧ ∫ y, D y ∂L ≤ ε ∧
        ∀ᵐ y ∂L, ∀ s, |y s - y (t (p s))| ≤ D y) :
    TendstoInOuterDistribution (empiricalProcess P f) atTop L
      (fun n => Measure.pi fun _ : Fin n => P) :=
  have := hL.isProbabilityMeasure
  tendstoInOuterDistribution_iff_forall_lipschitz.2 fun _ ⟨_, hK⟩ =>
    tendsto_outerIntegral_empiricalProcess_of_approx hL hbdd hfm hf happrox hK

end General

section ContinuousPaths

variable {T K : Type*}

/-- A function with totally bounded range is approximated by its values at finitely many points. -/
private lemma exists_finite_approx [PseudoMetricSpace K] {φ : T → K}
    (hφ : TotallyBounded (range φ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (t : Fin m → T) (p : T → Fin m), ∀ s, dist (φ s) (φ (t (p s))) < δ := by
  obtain ⟨u, hu, hfin, hcov⟩ := Metric.finite_approx_of_totallyBounded hφ δ hδ
  have hs (s : T) : ∃ y : hfin.toFinset, dist (φ s) y < δ := by
    obtain ⟨y, hy, hsy⟩ := mem_iUnion₂.1 (hcov (mem_range_self s))
    exact ⟨⟨y, hfin.mem_toFinset.2 hy⟩, hsy⟩
  choose y hy using hs
  choose t ht using fun y : hfin.toFinset => hu (hfin.mem_toFinset.1 y.property)
  refine ⟨_, fun j => t (hfin.toFinset.equivFin.symm j), fun s => hfin.toFinset.equivFin (y s),
    fun s => ?_⟩
  simp only [Equiv.symm_apply_apply, ht]
  exact hy s

variable [PseudoMetricSpace K] [CompactSpace K]

private lemma memℓp_continuousMap_comp (φ : T → K) (b : C(K, ℝ)) : Memℓp (fun s => b (φ s)) ∞ :=
  memℓp_infty ⟨‖b‖, forall_mem_range.2 fun s => b.norm_coe_le_norm (φ s)⟩

/-- The values of the bounded function `s ↦ b (φ s)` for a continuous function `b` on a compact
space. -/
theorem ofCoeffs_continuousMap_comp_apply (φ : T → K) (b : C(K, ℝ)) (s : T) :
    (lp.ofCoeffs ∞ fun s => b (φ s) : BoundedFn T) s = b (φ s) :=
  lp.ofCoeffs_apply (memℓp_continuousMap_comp φ b) s

/-- The composition of a continuous function on a compact space with a map `φ : T → K` depends in a
Lipschitz way on the function, as an element of `ℓ^∞(T)`. -/
theorem lipschitzWith_ofCoeffs_continuousMap_comp (φ : T → K) :
    LipschitzWith 1 fun b : C(K, ℝ) => (lp.ofCoeffs ∞ fun s => b (φ s) : BoundedFn T) :=
  lipschitzWith_ofCoeffs (memℓp_continuousMap_comp φ) fun b b' s => by
    rw [NNReal.coe_one, one_mul]
    exact ContinuousMap.dist_apply_le_dist (f := b) (g := b') (φ s)

private lemma norm_ofCoeffs_comp_sub_le (φ ψ : T → K) (b : C(K, ℝ)) :
    ‖(lp.ofCoeffs ∞ fun s => b (φ s) : BoundedFn T) - lp.ofCoeffs ∞ fun s => b (ψ s)‖ ≤
      2 * ‖b‖ := by
  refine lp.norm_le_of_forall_le (by positivity) fun s => ?_
  rw [FunLike.coe_sub, Pi.sub_apply, ofCoeffs_continuousMap_comp_apply φ,
    ofCoeffs_continuousMap_comp_apply ψ]
  exact (norm_sub_le _ _).trans (by
    linarith [b.norm_coe_le_norm (φ s), b.norm_coe_le_norm (ψ s)])

/-- A random continuous function on a compact space, evaluated along `φ`, is in mean uniformly close
to the same function evaluated along `φ ∘ q k`, if `φ ∘ q k` converges uniformly to `φ`. -/
private lemma tendsto_integral_norm_ofCoeffs_comp_sub [MeasurableSpace C(K, ℝ)]
    [BorelSpace C(K, ℝ)] (φ : T → K) {ν : Measure C(K, ℝ)} (hν : Integrable (fun b => ‖b‖) ν)
    {q : ℕ → T → T} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hq : ∀ k s, dist (φ s) (φ (q k s)) < δ k) :
    Tendsto (fun k => ∫ b, ‖(lp.ofCoeffs ∞ fun s => b (φ s) : BoundedFn T) -
      lp.ofCoeffs ∞ fun s => b (φ (q k s))‖ ∂ν) atTop (𝓝 0) := by
  have hc (φ : T → K) := (lipschitzWith_ofCoeffs_continuousMap_comp φ).continuous
  rw [← integral_zero C(K, ℝ) ℝ (μ := ν)]
  refine tendsto_integral_of_dominated_convergence (fun b => 2 * ‖b‖)
    (fun k => ((hc φ).sub (hc (φ ∘ q k))).norm.measurable.aestronglyMeasurable) (hν.const_mul 2)
    (fun k => .of_forall fun b => ?_) (.of_forall fun b => Metric.tendsto_nhds.2 fun η hη => ?_)
  · rw [norm_norm]
    exact norm_ofCoeffs_comp_sub_le φ _ b
  · obtain ⟨r, hr, hbr⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous b.continuous) (η / 2) (by positivity)
    filter_upwards [hδ.eventually_lt_const hr] with k hk
    rw [dist_zero_right, norm_norm]
    refine (lp.norm_le_of_forall_le (by positivity) fun s => ?_).trans_lt (half_lt_self hη)
    rw [FunLike.coe_sub, Pi.sub_apply, ← dist_eq_norm]
    rw [ofCoeffs_continuousMap_comp_apply φ, ofCoeffs_continuousMap_comp_apply fun s => φ (q k s)]
    exact (hbr ((hq k s).trans hk)).le

/-- The law of a random continuous function on a compact space, evaluated along `φ`, is approximated
uniformly and in mean by the values at finitely many points. -/
private lemma eventually_exists_integrable_bound_map [MeasurableSpace C(K, ℝ)]
    [BorelSpace C(K, ℝ)] (φ : T → K) {ν : Measure C(K, ℝ)} (hν : Integrable (fun b => ‖b‖) ν)
    {q : ℕ → T → T} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hq : ∀ k s, dist (φ s) (φ (q k s)) < δ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ D : BoundedFn T → ℝ,
      Integrable D (ν.map fun b => lp.ofCoeffs ∞ fun s => b (φ s)) ∧
      ∫ y, D y ∂(ν.map fun b => lp.ofCoeffs ∞ fun s => b (φ s)) ≤ ε ∧
      ∀ y s, |y s - y (q k s)| ≤ D y := by
  have hc (φ : T → K) := (lipschitzWith_ofCoeffs_continuousMap_comp φ).continuous
  have ha := ofCoeffs_continuousMap_comp_apply φ
  filter_upwards [(tendsto_integral_norm_ofCoeffs_comp_sub φ hν hδ hq).eventually_le_const hε]
    with k hk
  have hmem (y : BoundedFn T) : Memℓp (fun s => y (q k s)) ∞ :=
    memℓp_infty ⟨‖y‖, forall_mem_range.2 fun s => lp.infty_abs_apply_le_norm y (q k s)⟩
  have hR : Continuous fun y : BoundedFn T => (lp.ofCoeffs ∞ fun s => y (q k s) : BoundedFn T) :=
    (lipschitzWith_ofCoeffs (K := 1) hmem fun y y' s => by
      rw [NNReal.coe_one, one_mul, dist_eq_norm]
      exact lp.infty_abs_apply_sub_le_norm y y' (q k s)).continuous
  have hD : Continuous fun y : BoundedFn T => ‖y - lp.ofCoeffs ∞ fun s => y (q k s)‖ :=
    (continuous_id.sub hR).norm
  refine ⟨_, (integrable_map_measure hD.measurable.aestronglyMeasurable
    (hc φ).measurable.aemeasurable).2 ?_, ?_, fun y s => ?_⟩
  · refine (hν.const_mul 2).mono' (hD.comp (hc φ)).measurable.aestronglyMeasurable
      (.of_forall fun b => ?_)
    simp only [Function.comp_apply, norm_norm, ha]
    exact norm_ofCoeffs_comp_sub_le φ _ b
  · rw [integral_map (hc φ).measurable.aemeasurable hD.measurable.aestronglyMeasurable]
    simpa only [ha] using hk
  · have h := lp.infty_abs_apply_le_norm (y - lp.ofCoeffs ∞ fun s => y (q k s)) s
    rwa [FunLike.coe_sub, Pi.sub_apply, lp.ofCoeffs_apply (hmem y)] at h

end ContinuousPaths

section HalfLines

variable {P : Measure ℝ} [IsProbabilityMeasure P]

private lemma bddAbove_abs_indicator_Iic_sub (x : ℝ) : BddAbove
    (range fun t => |(Iic t).indicator (1 : ℝ → ℝ) x - ∫ y, (Iic t).indicator 1 y ∂P|) := by
  refine ⟨1, forall_mem_range.2 fun t => ?_⟩
  rw [integral_indicator_one measurableSet_Iic]
  exact abs_sub_le_of_nonneg_of_le (indicator_nonneg (fun _ _ => zero_le_one) _)
    (indicator_le_self' (fun _ _ => zero_le_one) x) measureReal_nonneg measureReal_le_one

/-- The empirical process of the half-lines is `√n (F_n - F)`, where `F` is the distribution
function and `F_n` is the empirical distribution function. -/
theorem empiricalProcess_indicator_Iic_apply (n : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    empiricalProcess P (fun t => (Iic t).indicator (1 : ℝ → ℝ)) n x t =
      √n * (empiricalCdf x t - cdf P t) := by
  rw [empiricalProcess_apply bddAbove_abs_indicator_Iic_sub,
    integral_indicator_one measurableSet_Iic, ← cdf_eq_real]
  simp only [empiricalCdf_eq_finiteMean, finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul]

/-- The deviation of the frequency of an interval from its probability is an increment of
`F_n - F`. -/
private lemma sum_indicator_Ioc_div_sub (n : ℕ) (x : Fin n → ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∑ i, (Ioc a b).indicator (1 : ℝ → ℝ) (x i)) / n - P.real (Ioc a b) =
      (empiricalCdf x b - cdf P b) - (empiricalCdf x a - cdf P a) := by
  have hind (y : ℝ) : (Ioc a b).indicator (1 : ℝ → ℝ) y =
      (Iic b).indicator 1 y - (Iic a).indicator 1 y := by
    rw [← Iic_sdiff_Iic, indicator_sdiff (Iic_subset_Iic.2 hab), Pi.sub_apply]
  have hreal : P.real (Ioc a b) = cdf P b - cdf P a := by
    rw [← Iic_sdiff_Iic, measureReal_sdiff (Iic_subset_Iic.2 hab) measurableSet_Iic, cdf_eq_real,
      cdf_eq_real]
  simp only [hind, hreal, Finset.sum_sub_distrib, empiricalCdf_eq_finiteMean,
    finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul]
  ring

/-- A bound for the increments of a right-continuous function `V` between rational points at which
the increment of a right-continuous function `F` is less than `δ` holds between all points. -/
private lemma abs_sub_le_of_forall_rat {F V : ℝ → ℝ} (hF : ∀ t, ContinuousWithinAt F (Ici t) t)
    (hV : ∀ t, ContinuousWithinAt V (Ici t) t) {δ c : ℝ}
    (h : ∀ p q : ℚ, p < q → F q - F p < δ → |V q - V p| ≤ c) {s t : ℝ} (hst : s < t)
    (hlt : F t - F s < δ) : |V t - V s| ≤ c := by
  have hseq (r : ℝ) : ∃ u : ℕ → ℚ, (∀ j, r < u j) ∧ Tendsto (fun j => (u j : ℝ)) atTop (𝓝 r) := by
    obtain ⟨u, -, hu, hlim⟩ := Rat.denseRange_cast.exists_seq_strictAnti_tendsto
      (Rat.cast_mono (K := ℝ)) r
    exact ⟨u, hu, hlim⟩
  have hcomp {G : ℝ → ℝ} (hG : ∀ t, ContinuousWithinAt G (Ici t) t) {r : ℝ} {u : ℕ → ℚ}
      (hu : ∀ j, r < u j) (hlim : Tendsto (fun j => (u j : ℝ)) atTop (𝓝 r)) :
      Tendsto (fun j => G (u j)) atTop (𝓝 (G r)) :=
    (hG r).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall fun j => (hu j).le⟩)
  obtain ⟨u, hu, hulim⟩ := hseq s
  obtain ⟨v, hv, hvlim⟩ := hseq t
  refine le_of_tendsto ((hcomp hV hv hvlim).sub (hcomp hV hu hulim)).abs ?_
  filter_upwards [hulim.eventually_lt_const hst,
    ((hcomp hF hv hvlim).sub (hcomp hF hu hulim)).eventually_lt_const hlt] with j hj hj'
  exact h _ _ (by exact_mod_cast hj.trans (hv j)) hj'

/-- **Asymptotic equicontinuity of the empirical distribution function** (van Handel,
Problem 7.11(c)): the largest difference of the values of `√n (F_n - F)` at two points at which the
values of `F` differ by less than `δ` has a bound with expectation of order
`(δ + n ^ (-1/2)) ^ (1/4)`.
-/
theorem exists_integrable_bound_empiricalProcess_indicator_Iic {δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    (hn : 0 < n) :
    ∃ D : (Fin n → ℝ) → ℝ, Measurable D ∧ Integrable D (Measure.pi fun _ : Fin n => P) ∧
      ∫ x, D x ∂(Measure.pi fun _ : Fin n => P) ≤ 270 * √3 * √√(δ + 216 * √(3 / n)) ∧
      ∀ x s t, |cdf P s - cdf P t| < δ →
        |empiricalProcess P (fun t => (Iic t).indicator (1 : ℝ → ℝ)) n x s -
          empiricalProcess P (fun t => (Iic t).indicator (1 : ℝ → ℝ)) n x t| ≤ D x := by
  have : NeZero n := ⟨hn.ne'⟩
  let C : Set (Set ℝ) := (range fun p : ℚ × ℚ => Ioc (p.1 : ℝ) p.2) ∩ {A | P.real A < δ}
  have hC : C.Countable := (countable_range _).mono inter_subset_left
  have hne : C.Nonempty := ⟨∅, ⟨(0, 0), by simp⟩, by simpa using hδ⟩
  have hm (A) (hA : A ∈ C) : MeasurableSet A := by
    obtain ⟨⟨p, rfl⟩, -⟩ := hA
    exact measurableSet_Ioc
  have hvc : C.vcDimSet ≤ (2 : ℕ) := vcDimSet_le_two_of_ordConnected fun A hA => by
    obtain ⟨⟨p, rfl⟩, -⟩ := hA
    exact ordConnected_Ioc
  have hE := integral_iSup_abs_average_indicator_sub_le_of_measureReal_le (ι := Fin n) P hC hne hm
    hvc fun A hA => hA.2.le
  rw [Fintype.card_fin, show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num] at hE
  -- the deviation of the frequency of an interval
  let q (A : C) (x : Fin n → ℝ) : ℝ :=
    |(∑ i, A.val.indicator (1 : ℝ → ℝ) (x i)) / n - P.real A.val|
  have hDm : Measurable fun x => ⨆ A, q A x := by
    simpa using measurable_iSup_abs_average_indicator_sub (ι := Fin n) P hC hm
  have hDi : Integrable (fun x => ⨆ A, q A x) (Measure.pi fun _ : Fin n => P) := by
    simpa using integrable_iSup_abs_average_indicator_sub (ι := Fin n) P hC hm _
  refine ⟨fun x => √n * ⨆ A, q A x, hDm.const_mul _, hDi.const_mul _, ?_, fun x s t hst => ?_⟩
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hE (Real.sqrt_nonneg _)).trans_eq ?_
    have h3 : √n * √(3 / n) = √3 := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ (by exact_mod_cast hn.ne')]
    linear_combination (270 * √√(δ + 216 * √(3 / n))) * h3
  · have hmain {a b : ℝ} (hab : a < b) (hlt : cdf P b - cdf P a < δ) :
        |(empiricalCdf x b - cdf P b) - (empiricalCdf x a - cdf P a)| ≤ ⨆ A, q A x := by
      refine abs_sub_le_of_forall_rat (V := fun t => empiricalCdf x t - cdf P t)
        (cdf P).right_continuous
        (fun t => (continuousWithinAt_Ici_empiricalCdf x t).sub ((cdf P).right_continuous t))
        (fun p r hpr hpr' => ?_) hab hlt
      have hpr0 : (p : ℝ) ≤ r := by exact_mod_cast hpr.le
      have hA : Ioc (p : ℝ) r ∈ C := ⟨⟨(p, r), rfl⟩, by
        have h1 := measureReal_sdiff (μ := P) (Iic_subset_Iic.2 hpr0) measurableSet_Iic
        simp only [Iic_sdiff_Iic, ← cdf_eq_real] at h1
        rwa [mem_ofPred_eq, h1]⟩
      rw [← sum_indicator_Ioc_div_sub n x hpr0]
      exact le_ciSup (f := fun A => q A x) ⟨1, forall_mem_range.2 fun A => by
        simpa using abs_average_indicator_sub_le_one P A.val x⟩ ⟨_, hA⟩
    simp only [empiricalProcess_indicator_Iic_apply, ← mul_sub, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    rcases lt_trichotomy s t with h | rfl | h
    · rw [abs_sub_comm]
      exact hmain h (by linarith [(abs_lt.1 hst).1])
    · rw [sub_self, abs_zero]
      exact Real.iSup_nonneg fun A => abs_nonneg _
    · exact hmain h (abs_lt.1 hst).2

/-- **The limit in Donsker's theorem.** The Brownian bridge law of the class of half-lines is the
law of `t ↦ b (F t)`, where `b` is the standard Brownian bridge on `[0, 1]` and `F` is the
distribution function. -/
theorem isBrownianBridgeLaw_indicator_Iic (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsBrownianBridgeLaw P (fun t => (Iic t).indicator (1 : ℝ → ℝ))
      (standardBrownianBridgeMeasure.map fun b =>
        lp.ofCoeffs ∞ fun t => b ⟨cdf P t, cdf_nonneg P t, cdf_le_one P t⟩) := by
  let φ (t : ℝ) : I := ⟨cdf P t, cdf_nonneg P t, cdf_le_one P t⟩
  have hc := (lipschitzWith_ofCoeffs_continuousMap_comp φ).continuous
  refine ⟨(Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).2 inferInstance, ?_,
    fun m t => ?_⟩
  · simpa using (isTightMeasureSet_singleton (μ := standardBrownianBridgeMeasure)).map hc
  · rw [Measure.map_map (BoundedFn.marginal t).continuous.measurable hc.measurable]
    have hfun : (BoundedFn.marginal t : BoundedFn ℝ → _) ∘ (fun b : C(I, ℝ) =>
        lp.ofCoeffs ∞ fun t => b (φ t)) = fun b => WithLp.toLp 2 fun i => b (φ (t i)) := by
      funext b
      simp only [Function.comp_apply, BoundedFn.marginal_apply,
        ofCoeffs_continuousMap_comp_apply φ b]
    refine (congrArg (Measure.map · _) hfun).trans ?_
    rw [map_toLp_standardBrownianBridgeMeasure fun i => φ (t i)]
    congr 1
    ext i j
    rw [Matrix.of_apply, Matrix.of_apply, covariance_indicator_one
      measurableSet_Iic.nullMeasurableSet measurableSet_Iic.nullMeasurableSet]
    simp only [Iic_inter_Iic, ← cdf_eq_real]
    exact congrArg (· - _) ((monotone_cdf P).map_min).symm

/-- The empirical process of the half-lines and its limit are approximated by their values at
finitely many points. -/
private lemma exists_finite_approx_empiricalProcess_indicator_Iic {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (t : Fin m → ℝ) (p : ℝ → Fin m),
      (∀ᶠ n in atTop, ∃ D : (Fin n → ℝ) → ℝ, Measurable D ∧
        Integrable D (Measure.pi fun _ : Fin n => P) ∧
        ∫ x, D x ∂(Measure.pi fun _ : Fin n => P) ≤ ε ∧
        ∀ x s, |empiricalProcess P (fun t => (Iic t).indicator (1 : ℝ → ℝ)) n x s -
          empiricalProcess P (fun t => (Iic t).indicator (1 : ℝ → ℝ)) n x (t (p s))| ≤ D x) ∧
      ∃ D : BoundedFn ℝ → ℝ, Integrable D (standardBrownianBridgeMeasure.map fun b =>
          lp.ofCoeffs ∞ fun t => b ⟨cdf P t, cdf_nonneg P t, cdf_le_one P t⟩) ∧
        ∫ y, D y ∂(standardBrownianBridgeMeasure.map fun b =>
          lp.ofCoeffs ∞ fun t => b ⟨cdf P t, cdf_nonneg P t, cdf_le_one P t⟩) ≤ ε ∧
        ∀ᵐ y ∂(standardBrownianBridgeMeasure.map fun b =>
          lp.ofCoeffs ∞ fun t => b ⟨cdf P t, cdf_nonneg P t, cdf_le_one P t⟩),
          ∀ s, |y s - y (t (p s))| ≤ D y := by
  let φ (t : ℝ) : I := ⟨cdf P t, cdf_nonneg P t, cdf_le_one P t⟩
  have hδ (k : ℕ) : (0 : ℝ) < 1 / (k + 1) := by positivity
  choose m t p htp using fun k : ℕ =>
    exists_finite_approx (φ := φ) (isCompact_univ.totallyBounded.subset (subset_univ _)) (hδ k)
  have hν : Integrable (fun b => ‖b‖) standardBrownianBridgeMeasure :=
    (IsGaussian.memLp_two_id.integrable one_le_two).norm
  have hlim : Tendsto (fun k : ℕ => 270 * √3 * √√(1 / ((k : ℝ) + 1) + 216 * √0)) atTop
      (𝓝 (270 * √3 * √√(0 + 216 * √0))) :=
    (((tendsto_one_div_add_atTop_nhds_zero_nat.add_const _).sqrt).sqrt).const_mul _
  obtain ⟨k, hk, D, hDi, hDε, hD⟩ := ((hlim.eventually_lt_const (by simpa using hε)).and
    (eventually_exists_integrable_bound_map φ hν tendsto_one_div_add_atTop_nhds_zero_nat
      (q := fun k s => t k (p k s)) htp hε)).exists
  refine ⟨m k, t k, p k, ?_, D, hDi, hDε, .of_forall hD⟩
  have hlim' : Tendsto (fun n : ℕ => 270 * √3 * √√(1 / ((k : ℝ) + 1) + 216 * √(3 / n))) atTop
      (𝓝 (270 * √3 * √√(1 / ((k : ℝ) + 1) + 216 * √0))) :=
    ((tendsto_const_div_atTop_nhds_zero_nat 3).sqrt.const_mul _).const_add _
      |>.sqrt.sqrt.const_mul _
  filter_upwards [hlim'.eventually_lt_const hk, eventually_gt_atTop 0] with n hn hn0
  obtain ⟨D', hm', hi', hle', hD'⟩ := exists_integrable_bound_empiricalProcess_indicator_Iic
    (P := P) (hδ k) hn0
  exact ⟨D', hm', hi', hle'.trans hn.le, fun x s => hD' x _ _ (htp k s)⟩

/-- **Donsker's theorem for Lipschitz functionals** (van Handel, Problem 7.11(e)). For every
Lipschitz functional `H` on the bounded functions on `ℝ`, bounded or not, the outer expectation of
`H (√n (F_n - F))` converges to the expectation of `H (b ∘ F)` for the standard Brownian bridge
`b`. -/
theorem tendsto_outerIntegral_empiricalProcess_indicator_Iic (P : Measure ℝ)
    [IsProbabilityMeasure P] {H : BoundedFn ℝ → ℝ} {K : ℝ≥0} (hH : LipschitzWith K H) :
    Tendsto (fun n => outerIntegral (Measure.pi fun _ : Fin n => P) fun x =>
        H (empiricalProcess P (fun t => (Iic t).indicator (1 : ℝ → ℝ)) n x)) atTop
      (𝓝 (∫ b, H (lp.ofCoeffs ∞ fun t => b ⟨cdf P t, cdf_nonneg P t, cdf_le_one P t⟩)
        ∂standardBrownianBridgeMeasure)) := by
  have h := tendsto_outerIntegral_empiricalProcess_of_approx (isBrownianBridgeLaw_indicator_Iic P)
    bddAbove_abs_indicator_Iic_sub (fun t => measurable_one.indicator measurableSet_Iic)
    (fun t => (memLp_const (1 : ℝ)).indicator measurableSet_Iic.nullMeasurableSet)
    (fun ε hε => exists_finite_approx_empiricalProcess_indicator_Iic hε) hH
  rwa [integral_map (lipschitzWith_ofCoeffs_continuousMap_comp fun t : ℝ =>
    (⟨cdf P t, cdf_nonneg P t, cdf_le_one P t⟩ : I)).continuous.measurable.aemeasurable
      hH.continuous.measurable.aestronglyMeasurable] at h

/-- **Donsker's theorem** (van Handel, Problem 7.11(e)). The process `√n (F_n - F)` converges weakly
in the space of bounded functions on `ℝ` to `b ∘ F`, where `b` is the standard Brownian bridge. -/
theorem tendstoInOuterDistribution_empiricalProcess_indicator_Iic (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    TendstoInOuterDistribution (empiricalProcess P fun t => (Iic t).indicator (1 : ℝ → ℝ)) atTop
      (standardBrownianBridgeMeasure.map fun b =>
        lp.ofCoeffs ∞ fun t => b ⟨cdf P t, cdf_nonneg P t, cdf_le_one P t⟩)
      (fun n => Measure.pi fun _ : Fin n => P) :=
  tendstoInOuterDistribution_empiricalProcess_of_approx (isBrownianBridgeLaw_indicator_Iic P)
    bddAbove_abs_indicator_Iic_sub (fun _ => measurable_one.indicator measurableSet_Iic)
    (fun _ => (memLp_const (1 : ℝ)).indicator measurableSet_Iic.nullMeasurableSet)
    fun _ hε => exists_finite_approx_empiricalProcess_indicator_Iic hε

/-- The half-lines are a Donsker class for every probability measure on `ℝ`. -/
theorem isDonsker_indicator_Iic (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsDonsker P fun t => (Iic t).indicator (1 : ℝ → ℝ) :=
  have h := isBrownianBridgeLaw_indicator_Iic P
  ⟨bddAbove_abs_indicator_Iic_sub, _, h.isProbabilityMeasure, h.isTightMeasureSet,
    tendstoInOuterDistribution_empiricalProcess_indicator_Iic P⟩

end HalfLines

end ProbabilityTheory

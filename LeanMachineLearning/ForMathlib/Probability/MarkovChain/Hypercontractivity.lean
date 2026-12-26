/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import TauCeti.Probability.MarkovChain.HeatSemigroup
public import TauCeti.Probability.MarkovChain.LogSobolev.Basic
public import TauCeti.Probability.MarkovChain.LogSobolev.Hypercontractivity
import LeanMachineLearning.ForMathlib.Analysis.Calculus.GronwallDecay
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpNormInterpolation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Hypercontractivity and variance decay for finite Markov chains

For a Markov kernel `κ` on a finite state space with invariant probability measure `π`, this file
studies the continuous time semigroup `H_t = exp (t (P - 1))`. A Poincaré inequality with
constant `λ` makes the variance of `H_t f` decay like `exp (-2 λ t)` and gives the identity
`Var f = 2 ∫₀^∞ E (H_t f) dt`. For a reversible chain, the logarithmic Sobolev inequality
`c Ent (g²) ≤ E g` is equivalent to the hypercontractive bounds
`‖H_t f‖_{1 + (p - 1) exp (4 c t)} ≤ ‖f‖_p` (Gross).

## Main results

* `ProbabilityTheory.Kernel.Invariant.variance_heatSemigroup_mulVec_le`: decay of the variance.
* `ProbabilityTheory.Kernel.Invariant.integral_two_mul_dirichletForm_heatSemigroup_mulVec`: the
  variance is the time integral of twice the Dirichlet form.
* `ProbabilityTheory.Kernel.IsReversible.sq_lpNorm_two_heatSemigroup_mulVec_le`: decay of a mean
  zero function with a hypercontractive gain.
* `ProbabilityTheory.Kernel.IsReversible.lpNorm_heatSemigroup_mulVec_le`: Gross's theorem, from
  the logarithmic Sobolev inequality to hypercontractivity.
* `ProbabilityTheory.Kernel.IsReversible.mul_entropy_sq_le_dirichletForm_of_forall_lpNorm_le`:
  the converse, from hypercontractivity at `p = 2` to the logarithmic Sobolev inequality.
* `ProbabilityTheory.Kernel.four_mul_mul_entropy_le_dirichletBilinForm_log`: the logarithmic
  Sobolev inequality implies the modified logarithmic Sobolev inequality.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Theorem 2.18,
  Corollary 2.30, Theorem 8.9 and Lemma 8.12.
* L. Gross, *Logarithmic Sobolev inequalities*, American Journal of Mathematics 97 (1975),
  1061–1083.
-/

public section

open Filter Finset Matrix MeasureTheory Set
open Real (exp log exp_zero exp_pos exp_neg le_log_one_add_of_nonneg log_div log_pow log_le_log
  tendsto_exp_neg_atTop_nhds_zero one_rpow sqrt_pos sqrt_le_sqrt sq_sqrt)
open scoped ENNReal Topology

namespace ProbabilityTheory

/-- For a mean zero function, the variance is the square of the `L²` norm. -/
theorem variance_eq_sq_lpNorm_two_of_integral_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {g : Ω → ℝ} (hgm : AEStronglyMeasurable g μ) (hg : ∫ x, g x ∂μ = 0) :
    Var[g; μ] = lpNorm g 2 μ ^ 2 := by
  rw [sq_lpNorm_two_eq_integral_norm_sq hgm, variance_of_integral_eq_zero hgm.aemeasurable hg]
  simp only [Real.norm_eq_abs, sq_abs]

namespace Kernel

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S}

omit [IsMarkovKernel κ] in
/-- The semigroup of a chain with invariant measure `π` preserves the integral against `π`. -/
theorem Invariant.integral_heatSemigroup_mulVec [IsFiniteMeasure π] (hπ : κ.Invariant π) (t : ℝ)
    (f : S → ℝ) : ∫ x, (κ.heatSemigroup t *ᵥ f) x ∂π = ∫ x, f x ∂π := by
  simp only [integral_fintype Integrable.of_finite, smul_eq_mul]
  change (fun x => π.real {x}) ⬝ᵥ (κ.heatSemigroup t *ᵥ f) = (fun x => π.real {x}) ⬝ᵥ f
  rw [dotProduct_mulVec, hπ.vecMul_heatSemigroup]

/-- The derivative of the variance along the semigroup is `-2 E (H_t f)`. -/
theorem Invariant.hasDerivAt_variance_heatSemigroup_mulVec [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (f : S → ℝ) (t : ℝ) :
    HasDerivAt (fun s => Var[κ.heatSemigroup s *ᵥ f; π])
      (-2 * κ.dirichletForm π (κ.heatSemigroup t *ᵥ f)) t := by
  have h (s : ℝ) : Var[κ.heatSemigroup s *ᵥ f; π] =
      ∑ x, π.real {x} * (κ.heatSemigroup s *ᵥ f) x ^ 2 - (∫ x, f x ∂π) ^ 2 := by
    rw [variance_eq_sub (MemLp.of_discrete), hπ.integral_heatSemigroup_mulVec,
      integral_fintype Integrable.of_finite]
    simp only [Pi.pow_apply, smul_eq_mul]
  simp only [h]
  exact (hπ.hasDerivAt_sum_measureReal_mul_heatSemigroup_mulVec_sq f t).sub_const _

/-- **Exponential decay of the variance** (van Handel, Theorem 2.18): a Poincaré inequality with
constant `lam` gives `Var (H_t f) ≤ exp (-2 lam t) Var f`. -/
theorem Invariant.variance_heatSemigroup_mulVec_le [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    {lam : ℝ} (h : ∀ g : S → ℝ, lam * Var[g; π] ≤ κ.dirichletForm π g) (f : S → ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    Var[κ.heatSemigroup t *ᵥ f; π] ≤ exp (-(2 * lam * t)) * Var[f; π] := by
  have h' := gronwall_exponential_decay_Icc (E := fun s => Var[κ.heatSemigroup s *ᵥ f; π])
    (c := 2 * lam) (a := 0) (b := t)
    (fun s _ => (hπ.hasDerivAt_variance_heatSemigroup_mulVec f
      s).continuousAt.continuousWithinAt)
    (fun s _ => hπ.hasDerivAt_variance_heatSemigroup_mulVec f s)
    (fun s _ => by linear_combination 2 * h (κ.heatSemigroup s *ᵥ f)) (right_mem_Icc.2 ht)
  simp only [heatSemigroup_zero, one_mulVec, sub_zero, neg_mul] at h'
  rwa [mul_comm] at h'

/-- **The variance as a time integral** (van Handel, Corollary 2.30): under a Poincaré inequality
with a positive constant, `Var f = ∫₀^∞ 2 E (H_t f) dt`. -/
theorem Invariant.integral_two_mul_dirichletForm_heatSemigroup_mulVec [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) {lam : ℝ} (hlam : 0 < lam)
    (h : ∀ g : S → ℝ, lam * Var[g; π] ≤ κ.dirichletForm π g) (f : S → ℝ) :
    IntegrableOn (fun t => 2 * κ.dirichletForm π (κ.heatSemigroup t *ᵥ f)) (Ioi 0) ∧
      ∫ t in Ioi 0, 2 * κ.dirichletForm π (κ.heatSemigroup t *ᵥ f) = Var[f; π] := by
  have hlim : Tendsto (fun t => Var[κ.heatSemigroup t *ᵥ f; π]) atTop (𝓝 0) := by
    have he : Tendsto (fun t => exp (-(2 * lam * t)) * Var[f; π]) atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (mul_pos two_pos hlam))).mul_const (Var[f; π])
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
      (.of_forall fun t => variance_nonneg _ _) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact hπ.variance_heatSemigroup_mulVec_le h f ht
  have hderiv (t : ℝ) := hπ.hasDerivAt_variance_heatSemigroup_mulVec f t
  have hneg (t : ℝ) : -2 * κ.dirichletForm π (κ.heatSemigroup t *ᵥ f) ≤ 0 := by
    linarith only [κ.dirichletForm_nonneg π (κ.heatSemigroup t *ᵥ f)]
  have hint := integrableOn_Ioi_deriv_of_nonpos' (a := (0 : ℝ))
    (fun t _ => hderiv t) (fun t _ => hneg t) hlim
  have heq := integral_Ioi_of_hasDerivAt_of_nonpos' (a := (0 : ℝ))
    (fun t _ => hderiv t) (fun t _ => hneg t) hlim
  simp only [heatSemigroup_zero, one_mulVec, zero_sub] at heq
  refine ⟨?_, ?_⟩
  · exact hint.neg.congr_fun (fun t _ => by simp [neg_mul]) measurableSet_Ioi
  · simp only [neg_mul, integral_neg, neg_inj] at heq
    exact heq

/-- Gross's theorem for a function bounded below by a positive constant. -/
private theorem IsReversible.lpNorm_heatSemigroup_mulVec_le_of_pos [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) {c p t : ℝ} (hc : c ≤ κ.logSobolevConstant π) (hp : 1 ≤ p)
    (ht : 0 ≤ t) {f : S → ℝ} {m : ℝ} (hm : 0 < m) (hf : ∀ x, m ≤ f x) :
    lpNorm (κ.heatSemigroup t *ᵥ f) (ENNReal.ofReal (1 + (p - 1) * exp (4 * c * t))) π ≤
      lpNorm f (ENNReal.ofReal p) π := by
  set q : ℝ → ℝ := fun s => 1 + (p - 1) * exp (4 * c * s) with hq
  set g : ℝ → S → ℝ := fun s => κ.heatSemigroup s *ᵥ f with hg
  have hq1 (s : ℝ) : 1 ≤ q s :=
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hp) (exp_pos _).le)
  have hgpos (s : ℝ) (hs : 0 ≤ s) (x : S) : 0 < g s x := by
    have h : (κ.heatSemigroup s *ᵥ fun _ => m) x ≤ g s x :=
      sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (hf y) (κ.heatSemigroup_apply_nonneg hs x y)
    rw [κ.heatSemigroup_mulVec_const] at h
    exact hm.trans_le h
  have hderiv (s : ℝ) (hs : 0 ≤ s) : ∃ d ≤ 0,
      HasDerivAt (fun r => lpNorm (g r) (ENNReal.ofReal (q r)) π) d s := by
    refine hrev.exists_hasDerivAt_lpNorm_ofReal_nonpos hc (q' := 4 * c * (q s - 1)) (g := g)
      (fun x => ?_) ?_ rfl (hgpos s hs) (hq1 s)
    · exact hasDerivAt_pi.1 (κ.hasDerivAt_heatSemigroup_mulVec f s) x
    · have he : HasDerivAt (fun r => exp (4 * c * r)) (exp (4 * c * s) * (4 * c)) s := by
        simpa using ((hasDerivAt_id s).const_mul (4 * c)).exp
      refine ((he.const_mul (p - 1)).const_add 1).congr_deriv ?_
      simp only [hq]
      ring
  choose! d hd0 hd using hderiv
  have hanti : AntitoneOn (fun r => lpNorm (g r) (ENNReal.ofReal (q r)) π) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := d) (convex_Ici 0)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt) (fun s hs => ?_) fun s hs => ?_
    · exact (hd s (interior_subset hs)).hasDerivWithinAt
    · exact hd0 s (interior_subset hs)
  have h := hanti self_mem_Ici ht ht
  simpa [hg, hq] using h

omit [IsMarkovKernel κ] in
/-- When the measure is a point mass, the semigroup does not change any `Lᵖ` norm. -/
private theorem Invariant.lpNorm_heatSemigroup_mulVec_of_compl_singleton_null
    [IsProbabilityMeasure π] (hπ : κ.Invariant π) {a : S} (ha : π {a}ᶜ = 0) {q p : ℝ≥0∞}
    (hq : q ≠ 0) (hp : p ≠ 0) (t : ℝ) (f : S → ℝ) :
    lpNorm (κ.heatSemigroup t *ᵥ f) q π = lpNorm f p π := by
  have hae (g : S → ℝ) : g =ᵐ[π] fun _ => g a := by
    refine measure_mono_null (fun x hx => ?_) ha
    exact fun h => hx (congrArg g h)
  have hHa : (κ.heatSemigroup t *ᵥ f) a = f a := by
    have h := hπ.integral_heatSemigroup_mulVec t f
    rw [integral_congr_ae (hae _), integral_congr_ae (hae f), integral_const, integral_const] at h
    rwa [probReal_univ, one_smul, one_smul] at h
  have hconst (g : S → ℝ) {r : ℝ≥0∞} (hr : r ≠ 0) : lpNorm g r π = ‖g a‖ := by
    have h : lpNorm g r π = lpNorm (fun _ => g a) r π := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_congr_ae (hae g)]
    rw [h, lpNorm_const hr (IsProbabilityMeasure.ne_zero π), probReal_univ]
    rw [one_rpow, mul_one]
  rw [hconst _ hq, hconst _ hp, hHa]

/-- **Gross's theorem** (van Handel, Theorem 8.9): for a reversible chain satisfying the
logarithmic Sobolev inequality `c Ent (g²) ≤ E g`,
`‖H_t f‖_{1 + (p - 1) exp (4 c t)} ≤ ‖f‖_p` for all `f`, `p ≥ 1` and `t ≥ 0`. -/
theorem IsReversible.lpNorm_heatSemigroup_mulVec_le [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) {c : ℝ}
    (hc : ∀ g : S → ℝ, c * π.entropy (fun x => g x ^ 2) ≤ κ.dirichletForm π g)
    {p t : ℝ} (hp : 1 ≤ p) (ht : 0 ≤ t) (f : S → ℝ) :
    lpNorm (κ.heatSemigroup t *ᵥ f) (ENNReal.ofReal (1 + (p - 1) * exp (4 * c * t))) π ≤
      lpNorm f (ENNReal.ofReal p) π := by
  set q := ENNReal.ofReal (1 + (p - 1) * exp (4 * c * t)) with hq
  by_cases hdeg : ∃ g : S → ℝ, π.entropy (fun x => g x ^ 2) ≠ 0
  swap
  · have hac : ∃ a, π {a}ᶜ = 0 := by
      by_contra h
      push Not at h
      refine hdeg (π.exists_entropy_sq_ne_zero_of_forall_measureReal_singleton_lt_one fun a => ?_)
      refine lt_of_le_of_ne measureReal_le_one fun ha => h a ?_
      have h1 : π {a} = 1 := by
        rw [← ofReal_measureReal (measure_ne_top π _), ha, ENNReal.ofReal_one]
      exact (prob_compl_eq_zero_iff (measurableSet_singleton a)).2 h1
    obtain ⟨a, ha⟩ := hac
    have hq0 : q ≠ 0 :=
      (ENNReal.ofReal_pos.2 (add_pos_of_pos_of_nonneg one_pos
        (mul_nonneg (sub_nonneg.2 hp) (exp_pos _).le))).ne'
    have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
    exact (hrev.invariant.lpNorm_heatSemigroup_mulVec_of_compl_singleton_null ha hq0 hp0 t f).le
  have hcα : c ≤ κ.logSobolevConstant π :=
    κ.le_logSobolevConstant_of_mul_entropy_sq_le_dirichletForm π hdeg hc
  have hq1 : 1 ≤ q := by
    rw [hq, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hp) (exp_pos _).le))
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set F : S → ℝ := (fun x => ‖f x‖) + fun _ => ε with hF
  have hFε (x : S) : ε ≤ F x := le_add_of_nonneg_left (norm_nonneg (f x))
  have hbound (x : S) : ‖(κ.heatSemigroup t *ᵥ f) x‖ ≤ (κ.heatSemigroup t *ᵥ F) x := by
    refine (κ.abs_heatSemigroup_mulVec_le ht f x).trans (sum_le_sum fun y _ => ?_)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε.le)
      (κ.heatSemigroup_apply_nonneg ht x y)
  refine (lpNorm_mono_real MemLp.of_discrete hbound).trans ?_
  refine (hrev.lpNorm_heatSemigroup_mulVec_le_of_pos hcα hp ht hε hFε).trans ?_
  refine (lpNorm_add_le MemLp.of_discrete hp1).trans (add_le_add ?_ ?_)
  · exact (lpNorm_norm MeasureTheory.AEStronglyMeasurable.of_discrete _).le
  · rw [lpNorm_const (one_pos.trans_le hp1).ne' (IsProbabilityMeasure.ne_zero π), probReal_univ,
      one_rpow]
    rw [mul_one, Real.norm_of_nonneg hε.le]

/-- **Decay of the `L²` norm** of a mean zero function under a Poincaré inequality. -/
theorem Invariant.sq_lpNorm_two_heatSemigroup_mulVec_le [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) {lam : ℝ} (h : ∀ g : S → ℝ, lam * Var[g; π] ≤ κ.dirichletForm π g)
    {f : S → ℝ} (hf : ∫ x, f x ∂π = 0) {t : ℝ} (ht : 0 ≤ t) :
    lpNorm (κ.heatSemigroup t *ᵥ f) 2 π ^ 2 ≤ exp (-(2 * lam * t)) * lpNorm f 2 π ^ 2 := by
  have h2 (g : S → ℝ) (hg : ∫ x, g x ∂π = 0) : Var[g; π] = lpNorm g 2 π ^ 2 :=
    variance_eq_sq_lpNorm_two_of_integral_eq_zero
      MeasureTheory.AEStronglyMeasurable.of_discrete hg
  rw [← h2 f hf, ← h2 _ ((hπ.integral_heatSemigroup_mulVec t f).trans hf)]
  exact hπ.variance_heatSemigroup_mulVec_le h f ht

/-- **Decay with a hypercontractive gain**: with a Poincaré constant `lam` and a logarithmic
Sobolev constant `c`, a mean zero function satisfies
`‖H_t f‖₂² ≤ exp (-lam t) ‖f‖²_{1 + exp (-2 c t)}`. -/
theorem IsReversible.sq_lpNorm_two_heatSemigroup_mulVec_le [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) {lam c : ℝ}
    (hgap : ∀ g : S → ℝ, lam * Var[g; π] ≤ κ.dirichletForm π g)
    (hLS : ∀ g : S → ℝ, c * π.entropy (fun x => g x ^ 2) ≤ κ.dirichletForm π g) {f : S → ℝ}
    (hf : ∫ x, f x ∂π = 0) {t : ℝ} (ht : 0 ≤ t) :
    lpNorm (κ.heatSemigroup t *ᵥ f) 2 π ^ 2 ≤
      exp (-(lam * t)) * lpNorm f (ENNReal.ofReal (1 + exp (-(2 * c * t)))) π ^ 2 := by
  have ht2 : 0 ≤ t / 2 := by linarith
  have hπ := hrev.invariant
  -- The second half of the time interval: the spectral gap.
  have hdecay := hπ.sq_lpNorm_two_heatSemigroup_mulVec_le hgap
    (f := κ.heatSemigroup (t / 2) *ᵥ f) ((hπ.integral_heatSemigroup_mulVec _ f).trans hf) ht2
  rw [mulVec_mulVec, ← κ.heatSemigroup_add, add_halves,
    show 2 * lam * (t / 2) = lam * t by ring] at hdecay
  -- The first half: hypercontractivity.
  have hhyper := hrev.lpNorm_heatSemigroup_mulVec_le hLS
    (p := 1 + exp (-(2 * c * t))) (t := t / 2) (le_add_of_nonneg_right (exp_pos _).le) ht2 f
  have e : 1 + (1 + exp (-(2 * c * t)) - 1) * exp (4 * c * (t / 2)) = 2 := by
    rw [add_sub_cancel_left, show 4 * c * (t / 2) = 2 * c * t by ring, ← Real.exp_add]
    rw [neg_add_cancel, Real.exp_zero]
    norm_num
  rw [e, ENNReal.ofReal_ofNat] at hhyper
  exact hdecay.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ lpNorm_nonneg hhyper 2) (exp_pos _).le)

omit [IsMarkovKernel κ] in
/-- The square of the `L²` norm of `H_t f` depends continuously on the time. -/
theorem continuous_sq_lpNorm_two_heatSemigroup_mulVec [IsFiniteMeasure π] (f : S → ℝ) :
    Continuous fun t => lpNorm (κ.heatSemigroup t *ᵥ f) 2 π ^ 2 := by
  simp only [sq_lpNorm_two_eq_integral_norm_sq MeasureTheory.AEStronglyMeasurable.of_discrete,
    integral_fintype Integrable.of_finite, smul_eq_mul]
  refine continuous_finsetSum _ fun x _ => continuous_const.mul (Continuous.pow ?_ 2)
  refine continuous_norm.comp (continuous_iff_continuousAt.2 fun t => ?_)
  exact (hasDerivAt_pi.1 (κ.hasDerivAt_heatSemigroup_mulVec f t) x).continuousAt

/-- **The converse of Gross's theorem** (van Handel, Theorem 8.9): if
`‖H_t f‖_{1 + exp (4 c t)} ≤ ‖f‖₂` for every `t ≥ 0`, then `c Ent (f²) ≤ E f`, here for a
positive `f`. -/
theorem IsReversible.mul_entropy_sq_le_dirichletForm_of_lpNorm_le [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) {c : ℝ} {f : S → ℝ} (hf : ∀ x, 0 < f x)
    (h : ∀ t, 0 ≤ t →
      lpNorm (κ.heatSemigroup t *ᵥ f) (ENNReal.ofReal (1 + exp (4 * c * t))) π ≤ lpNorm f 2 π) :
    c * π.entropy (fun x => f x ^ 2) ≤ κ.dirichletForm π f := by
  set g : ℝ → S → ℝ := fun s => κ.heatSemigroup s *ᵥ f with hg
  set q : ℝ → ℝ := fun s => 1 + exp (4 * c * s) with hq
  set N : ℝ → ℝ := fun s => lpNorm (g s) (ENNReal.ofReal (q s)) π with hN
  have hg0 : g 0 = f := by simp [hg]
  have hq0 : q 0 = 2 := by
    simp only [hq, mul_zero, exp_zero]
    norm_num
  have hqd : HasDerivAt q (4 * c) 0 := by
    have he : HasDerivAt (fun r => exp (4 * c * r)) (4 * c) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (4 * c)).exp
    exact he.const_add 1
  have hd := hrev.hasDerivAt_lpNorm_ofReal_of_eq_two (g := g) (q := q) (t := 0)
    (fun x => hasDerivAt_pi.1 (κ.hasDerivAt_heatSemigroup_mulVec f 0) x) hqd (hg0 ▸ hf) hq0
  rw [hg0, mul_div_cancel_left₀ c four_ne_zero] at hd
  have hN0 : N 0 = lpNorm f 2 π := by
    simp only [hN, hg0, hq0, ENNReal.ofReal_ofNat]
  have hNpos : 0 < lpNorm f 2 π := by
    refine lpNorm_nonneg.lt_of_ne' fun h0 => ?_
    rw [lpNorm_eq_zero MemLp.of_discrete two_ne_zero] at h0
    obtain ⟨x, hx⟩ := (ae_neBot.2 (IsProbabilityMeasure.ne_zero π)).nonempty_of_mem h0
    exact (hf x).ne' hx
  have hslope : (lpNorm f 2 π)⁻¹ *
      (c * π.entropy (fun x => f x ^ 2) - κ.dirichletForm π f) ≤ 0 := by
    refine le_of_tendsto (hd.tendsto_slope.mono_left
      (nhdsWithin_mono 0 fun x (hx : x ∈ Ioi (0 : ℝ)) => ne_of_gt hx)) ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    change slope N 0 s ≤ 0
    rw [slope_def_field, sub_zero, hN0]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (h s hs.le)) hs.le
  exact sub_nonpos.1 (nonpos_of_mul_nonpos_right hslope (inv_pos.2 hNpos))

/-- **The converse of Gross's theorem** for all functions: if `‖H_t f‖_{1 + exp (4 c t)} ≤ ‖f‖₂`
for every positive `f` and every `t ≥ 0`, then `c Ent (g²) ≤ E g` for every `g`. -/
theorem IsReversible.mul_entropy_sq_le_dirichletForm_of_forall_lpNorm_le [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) {c : ℝ}
    (h : ∀ f : S → ℝ, (∀ x, 0 < f x) → ∀ t, 0 ≤ t →
      lpNorm (κ.heatSemigroup t *ᵥ f) (ENNReal.ofReal (1 + exp (4 * c * t))) π ≤ lpNorm f 2 π)
    (g : S → ℝ) : c * π.entropy (fun x => g x ^ 2) ≤ κ.dirichletForm π g := by
  -- Apply the positive case to `|g| + ε`.
  have key (ε : ℝ) (hε : 0 < ε) :
      c * π.entropy (fun x => (|g x| + ε) ^ 2) ≤ κ.dirichletForm π g := by
    have hpos (x : S) : 0 < |g x| + ε := add_pos_of_nonneg_of_pos (abs_nonneg _) hε
    refine (hrev.mul_entropy_sq_le_dirichletForm_of_lpNorm_le (f := fun x => |g x| + ε) hpos
      (h _ hpos)).trans ?_
    rw [dirichletForm_def, dirichletForm_def]
    refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => sum_le_sum fun y _ => ?_)
      zero_le_two
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
      measureReal_nonneg
    rw [add_sub_add_right_eq_sub]
    exact sq_le_sq.2 (abs_abs_sub_abs_le_abs_sub _ _)
  have hcont : Continuous fun ε : ℝ => c * π.entropy (fun x => (|g x| + ε) ^ 2) := by
    have hsq (x : S) : Continuous fun ε : ℝ => (|g x| + ε) ^ 2 :=
      (continuous_const.add continuous_id).pow 2
    simp only [MeasureTheory.Measure.entropy_def, integral_fintype Integrable.of_finite,
        smul_eq_mul]
    refine continuous_const.mul (Continuous.sub ?_ ?_)
    · exact continuous_finsetSum _ fun x _ =>
        continuous_const.mul (Real.continuous_mul_log.comp (hsq x))
    · exact Real.continuous_mul_log.comp
        (continuous_finsetSum _ fun x _ => continuous_const.mul (hsq x))
  have hlim : Tendsto (fun ε : ℝ => c * π.entropy (fun x => (|g x| + ε) ^ 2)) (𝓝[>] 0)
      (𝓝 (c * π.entropy (fun x => g x ^ 2))) := by
    have h0 := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [add_zero, sq_abs] using h0
  exact le_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε => key ε hε)

omit [DecidableEq S] [MeasurableSingletonClass S] [IsMarkovKernel κ] in
/-- **The logarithmic Sobolev inequality implies the modified one** (van Handel, Lemma 8.12):
if `c Ent (g²) ≤ E g` for all `g`, then `4 c Ent f ≤ E (f, log f)` for positive `f`.
Reversibility is not needed. -/
theorem four_mul_mul_entropy_le_dirichletBilinForm_log {c : ℝ}
    (hc : ∀ g : S → ℝ, c * π.entropy (fun x => g x ^ 2) ≤ κ.dirichletForm π g) {f : S → ℝ}
    (hf : ∀ x, 0 < f x) :
    4 * c * π.entropy f ≤ κ.dirichletBilinForm π f (fun x => log (f x)) := by
  have key {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      4 * (Real.sqrt a - Real.sqrt b) ^ 2 ≤ (a - b) * (log a - log b) := by
    wlog hab : b ≤ a generalizing a b
    · linear_combination this hb ha (le_of_not_ge hab)
    set x := Real.sqrt a with hx
    set y := Real.sqrt b with hy
    have hx0 : 0 < x := sqrt_pos.2 ha
    have hy0 : 0 < y := sqrt_pos.2 hb
    have hxy : y ≤ x := sqrt_le_sqrt hab
    have h := le_log_one_add_of_nonneg (sub_nonneg.2 ((one_le_div hy0).2 hxy))
    rw [add_sub_cancel, log_div hx0.ne' hy0.ne'] at h
    have e : 2 * (x / y - 1) / (x / y - 1 + 2) = 2 * (x - y) / (x + y) := by
      field_simp
      ring
    rw [e, div_le_iff₀ (add_pos hx0 hy0)] at h
    have ha2 : a = x ^ 2 := (sq_sqrt ha.le).symm
    have hb2 : b = y ^ 2 := (sq_sqrt hb.le).symm
    rw [ha2, hb2, log_pow, log_pow]
    have h2 := mul_le_mul_of_nonneg_left h (mul_nonneg zero_le_two (sub_nonneg.2 hxy))
    push_cast
    linear_combination h2
  have hsqrt : (fun x => Real.sqrt (f x) ^ 2) = f := funext fun x => sq_sqrt (hf x).le
  have h1 := hc fun x => Real.sqrt (f x)
  rw [hsqrt] at h1
  have h2 : 4 * κ.dirichletForm π (fun x => Real.sqrt (f x)) ≤
      κ.dirichletBilinForm π f (fun x => log (f x)) := by
    rw [dirichletForm_def, dirichletBilinForm_apply, ← mul_div_assoc, mul_sum]
    refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) zero_le_two
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (key (hf x) (hf y))
        (measureReal_nonneg : 0 ≤ π.real {x}))
      (measureReal_nonneg : 0 ≤ (κ x).real {y})
    linear_combination h
  linear_combination h2 + 4 * h1

end Kernel

end ProbabilityTheory

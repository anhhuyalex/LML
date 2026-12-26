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
import LeanMachineLearning.ForMathlib.Analysis.Calculus.FunctionalInequalityDecay
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSubLogMean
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
`Var f = 2 ∫₀^∞ E (H_t f) dt`; the decay conversely gives the Poincaré inequality.
For a reversible chain, the logarithmic Sobolev inequality
`c Ent (g²) ≤ E g` gives the hypercontractive bounds
`‖H_t f‖_{1 + (p - 1) exp (4 c t)} ≤ ‖f‖_p` (Gross). Without reversibility it gives
`‖H_t f‖_{p exp (2 c t)} ≤ ‖f‖_p` for `p ≥ 2`, and either bound at `p = 2` gives the logarithmic
Sobolev inequality back.

## Main results

* `ProbabilityTheory.Kernel.Invariant.variance_heatSemigroup_mulVec_le`: decay of the variance.
* `ProbabilityTheory.Kernel.Invariant.forall_mul_variance_le_iff_variance_heatSemigroup_mulVec_le`:
  the Poincaré inequality is equivalent to the decay of the variance.
* `ProbabilityTheory.Kernel.Invariant.integral_two_mul_dirichletForm_heatSemigroup_mulVec`: the
  variance is the time integral of twice the Dirichlet form.
* `ProbabilityTheory.Kernel.IsReversible.sq_lpNorm_two_heatSemigroup_mulVec_le`: decay of a mean
  zero function with a hypercontractive gain.
* `ProbabilityTheory.Kernel.IsReversible.lpNorm_heatSemigroup_mulVec_le`: Gross's theorem, from
  the logarithmic Sobolev inequality to hypercontractivity.
* `ProbabilityTheory.Kernel.Invariant.two_div_mul_dirichletForm_rpow_le`: the Stroock-Varopoulos
  inequality without reversibility.
* `ProbabilityTheory.Kernel.Invariant.lpNorm_heatSemigroup_mulVec_le`: hypercontractivity without
  reversibility.
* `ProbabilityTheory.Kernel.Invariant.mul_entropy_sq_le_dirichletForm_of_forall_lpNorm_le`:
  the converse, from hypercontractivity at `p = 2` to the logarithmic Sobolev inequality.
* `ProbabilityTheory.Kernel.four_mul_mul_entropy_le_dirichletBilinForm_log`: the logarithmic
  Sobolev inequality implies the modified logarithmic Sobolev inequality.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Theorem 2.18,
  Corollary 2.30, Theorem 8.9 and Lemma 8.12.
* P. Diaconis and L. Saloff-Coste, *Logarithmic Sobolev inequalities for finite Markov chains*,
  Annals of Applied Probability 6 (1996), Theorem 3.5.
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

/-- For `t ≥ 0` the semigroup preserves positivity. -/
theorem heatSemigroup_mulVec_pos {t : ℝ} (ht : 0 ≤ t) {g : S → ℝ} (hg : ∀ x, 0 < g x) (x : S) :
    0 < (κ.heatSemigroup t *ᵥ g) x := by
  obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := κ.heatSemigroup t x)
    (by
      rw [κ.sum_heatSemigroup_apply]
      exact one_ne_zero)
  exact sum_pos' (fun z _ => mul_nonneg (κ.heatSemigroup_apply_nonneg ht x z) (hg z).le)
    ⟨y, mem_univ y, mul_pos ((κ.heatSemigroup_apply_nonneg ht x y).lt_of_ne' hy) (hg y)⟩

/-- **Exponential decay of the variance** (van Handel, Theorem 2.18): a Poincaré inequality with
constant `lam` gives `Var (H_t f) ≤ exp (-2 lam t) Var f`. -/
theorem Invariant.variance_heatSemigroup_mulVec_le [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    {lam : ℝ} (h : ∀ g : S → ℝ, lam * Var[g; π] ≤ κ.dirichletForm π g) (f : S → ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    Var[κ.heatSemigroup t *ᵥ f; π] ≤ exp (-(2 * lam * t)) * Var[f; π] :=
  apply_flow_le_exp_mul_of_mul_le (T := fun s g => κ.heatSemigroup s *ᵥ g) (x := f)
    (Φ := fun g => Var[g; π]) (I := fun g => 2 * κ.dirichletForm π g)
    (by simp only [heatSemigroup_zero, one_mulVec])
    (fun u _ => (hπ.hasDerivAt_variance_heatSemigroup_mulVec f u).hasDerivWithinAt.congr_deriv
      (neg_mul _ _))
    (fun u _ => by linear_combination 2 * h (κ.heatSemigroup u *ᵥ f)) ht

/-- **Poincaré inequality and decay of the variance** (van Handel, Theorem 2.18):
`a Var f ≤ 2 E f` for all `f` if and only if `Var (H_t f) ≤ exp (-a t) Var f` for all `f` and
`t ≥ 0`. Reversibility is not needed. -/
theorem Invariant.forall_mul_variance_le_iff_variance_heatSemigroup_mulVec_le
    [IsProbabilityMeasure π] (hπ : κ.Invariant π) {a : ℝ} :
    (∀ f : S → ℝ, a * Var[f; π] ≤ 2 * κ.dirichletForm π f) ↔
      ∀ f : S → ℝ, ∀ t, 0 ≤ t → Var[κ.heatSemigroup t *ᵥ f; π] ≤ exp (-(a * t)) * Var[f; π] := by
  have h := forall_mul_le_iff_forall_apply_flow_le_exp_mul
    (T := fun t f => κ.heatSemigroup t *ᵥ f) (s := univ) (Φ := fun f => Var[f; π])
    (I := fun f => 2 * κ.dirichletForm π f) (a := a) (fun _ _ => mapsTo_univ _ _)
    (fun f _ => by simp only [heatSemigroup_zero, one_mulVec])
    (fun f _ t _ =>
      (hπ.hasDerivAt_variance_heatSemigroup_mulVec f t).hasDerivWithinAt.congr_deriv (neg_mul _ _))
  simpa only [mem_univ, forall_const] using h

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
  have hgpos (s : ℝ) (hs : 0 ≤ s) (x : S) : 0 < g s x :=
    heatSemigroup_mulVec_pos hs (fun y => hm.trans_le (hf y)) x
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

omit [IsMarkovKernel κ] in
/-- A bound `‖H_t F‖_q ≤ ‖F‖_p` for functions `F` bounded below by a positive constant holds for
all functions. -/
private theorem lpNorm_heatSemigroup_mulVec_le_of_forall_pos [IsProbabilityMeasure π]
    {p q : ℝ≥0∞} (hp : 1 ≤ p) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ (F : S → ℝ) (m : ℝ), 0 < m → (∀ x, m ≤ F x) →
      lpNorm (κ.heatSemigroup t *ᵥ F) q π ≤ lpNorm F p π) (f : S → ℝ) :
    lpNorm (κ.heatSemigroup t *ᵥ f) q π ≤ lpNorm f p π := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set F : S → ℝ := (fun x => ‖f x‖) + fun _ => ε with hF
  have hFε (x : S) : ε ≤ F x := le_add_of_nonneg_left (norm_nonneg (f x))
  have hbound (x : S) : ‖(κ.heatSemigroup t *ᵥ f) x‖ ≤ (κ.heatSemigroup t *ᵥ F) x := by
    refine (κ.abs_heatSemigroup_mulVec_le ht f x).trans (sum_le_sum fun y _ => ?_)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε.le)
      (κ.heatSemigroup_apply_nonneg ht x y)
  refine (lpNorm_mono_real MemLp.of_discrete hbound).trans ((h F ε hε hFε).trans ?_)
  refine (lpNorm_add_le MemLp.of_discrete hp).trans (add_le_add ?_ ?_)
  · exact (lpNorm_norm MeasureTheory.AEStronglyMeasurable.of_discrete _).le
  · rw [lpNorm_const (one_pos.trans_le hp).ne' (IsProbabilityMeasure.ne_zero π), probReal_univ,
      one_rpow]
    rw [mul_one, Real.norm_of_nonneg hε.le]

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
  exact lpNorm_heatSemigroup_mulVec_le_of_forall_pos hp1 ht
    (fun _ _ hm hF => hrev.lpNorm_heatSemigroup_mulVec_le_of_pos hcα hp ht hm hF) f

/-- `(2 / q) a^{q/2} (a^{q/2} - b^{q/2}) ≤ a^{q-1} (a - b)` for `a, b ≥ 0` and `q ≥ 2`. -/
private lemma two_div_mul_rpow_mul_sub_le {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 2 ≤ q) :
    2 / q * (a ^ (q / 2) * (a ^ (q / 2) - b ^ (q / 2))) ≤ a ^ (q - 1) * (a - b) := by
  have hq0 : 0 < q := two_pos.trans_le hq
  rcases ha.eq_or_lt with rfl | ha
  · rw [Real.zero_rpow (by positivity), Real.zero_rpow (by linarith)]
    simp
  set r := b / a with hr
  have hr0 : 0 ≤ r := div_nonneg hb ha.le
  have hbr : b = a * r := by rw [hr, mul_div_cancel₀ _ ha.ne']
  have hB := one_add_mul_self_le_rpow_one_add (s := r - 1) (by linarith) (p := q / 2)
    (by linarith)
  rw [add_sub_cancel] at hB
  have h1 : a ^ (q / 2) * a ^ (q / 2) = a ^ q := by rw [← Real.rpow_add ha, add_halves]
  have h2 : a ^ (q - 1) * a = a ^ q := by
    rw [← Real.rpow_add_one ha.ne', sub_add_cancel]
  have e1 : a ^ (q / 2) * (a ^ (q / 2) - b ^ (q / 2)) = a ^ q * (1 - r ^ (q / 2)) := by
    rw [hbr, Real.mul_rpow ha.le hr0]
    linear_combination (1 - r ^ (q / 2)) * h1
  have e2 : a ^ (q - 1) * (a - b) = a ^ q * (1 - r) := by
    rw [hbr]
    linear_combination (1 - r) * h2
  rw [e1, e2, div_mul_eq_mul_div, div_le_iff₀ hq0]
  have h3 := mul_le_mul_of_nonneg_left (a := a ^ q)
    (show 2 * (1 - r ^ (q / 2)) ≤ (1 - r) * q by linear_combination 2 * hB) (by positivity)
  linear_combination h3

omit [DecidableEq S] in
/-- **The Stroock-Varopoulos inequality without reversibility**: for an invariant measure,
`g ≥ 0` and `q ≥ 2`, `(2 / q) E (g^{q/2}) ≤ ⟨g^{q-1}, g - P g⟩_π`. -/
theorem Invariant.two_div_mul_dirichletForm_rpow_le [IsFiniteMeasure π] (hπ : κ.Invariant π)
    {g : S → ℝ} (hg : ∀ x, 0 ≤ g x) {q : ℝ} (hq : 2 ≤ q) :
    2 / q * κ.dirichletForm π (fun x => g x ^ (q / 2)) ≤
      ∑ x, π.real {x} * g x ^ (q - 1) * (g x - (κ.transitionMatrix *ᵥ g) x) := by
  set u : S → ℝ := fun x => g x ^ (q / 2) with hu
  have hP (v : S → ℝ) (x : S) :
      v x - (κ.transitionMatrix *ᵥ v) x = ∑ y, (κ x).real {y} * (v x - v y) := by
    simp only [Matrix.mulVec, dotProduct, transitionMatrix_apply, mul_sub, sum_sub_distrib,
      ← sum_mul, sum_measureReal_singleton, coe_univ, probReal_univ, one_mul]
  have hE : κ.dirichletForm π u =
      ∑ x, π.real {x} * u x * (u x - (κ.transitionMatrix *ᵥ u) x) := by
    have hsym : ∑ x, (κ.transitionMatrix *ᵥ u) x * u x * π.real {x} =
        ∑ x, u x * (κ.transitionMatrix *ᵥ u) x * π.real {x} :=
      sum_congr rfl fun x _ => by ring
    rw [← dirichletBilinForm_self, hπ.dirichletBilinForm_eq_sum_sub_sum_mulVec, hsym]
    rw [add_self_div_two, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [hE, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have h : 2 / q * (u x * (u x - (κ.transitionMatrix *ᵥ u) x)) ≤
      g x ^ (q - 1) * (g x - (κ.transitionMatrix *ᵥ g) x) := by
    rw [hP u, hP g, mul_sum]
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun y _ => ?_
    have h := mul_le_mul_of_nonneg_left (two_div_mul_rpow_mul_sub_le (hg x) (hg y) hq)
      (measureReal_nonneg : 0 ≤ (κ x).real {y})
    simp only [hu]
    linear_combination h
  have h' := mul_le_mul_of_nonneg_left h (measureReal_nonneg : 0 ≤ π.real {x})
  linear_combination h'

/-- The `q s`-norm of `H_s f` has a nonpositive derivative for the exponents `q s = p e^{2cs}`,
without reversibility. -/
private theorem Invariant.exists_hasDerivAt_lpNorm_heatSemigroup_nonpos [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) {c p s : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ g : S → ℝ, c * π.entropy (fun x => g x ^ 2) ≤ κ.dirichletForm π g) (hp : 2 ≤ p)
    (hs : 0 ≤ s) {f : S → ℝ} (hpos : ∀ x, 0 < (κ.heatSemigroup s *ᵥ f) x) :
    ∃ d ≤ 0, HasDerivAt (fun r => lpNorm (κ.heatSemigroup r *ᵥ f)
      (ENNReal.ofReal (p * exp (2 * c * r))) π) d s := by
  set q : ℝ → ℝ := fun r => p * exp (2 * c * r) with hq
  have hq2 : 2 ≤ q s :=
    hp.trans (le_mul_of_one_le_right (two_pos.le.trans hp) (Real.one_le_exp (by positivity)))
  have hq0 : 0 < q s := two_pos.trans_le hq2
  have hqd : HasDerivAt q (2 * c * q s) s := by
    have he : HasDerivAt (fun r => exp (2 * c * r)) (exp (2 * c * s) * (2 * c)) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 * c)).exp
    refine (he.const_mul p).congr_deriv ?_
    simp only [hq]
    ring
  refine ⟨_, ?_, MeasureTheory.hasDerivAt_lpNorm_ofReal (μ := π)
    (g := fun r => κ.heatSemigroup r *ᵥ f)
    (fun x => hasDerivAt_pi.1 (κ.hasDerivAt_heatSemigroup_mulVec f s) x) hqd hpos hq0⟩
  refine mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg lpNorm_nonneg _) ?_
  set v : S → ℝ := κ.heatSemigroup s *ᵥ f with hv
  have hsv := hπ.two_div_mul_dirichletForm_rpow_le (fun x => (hpos x).le) hq2
  have hsq : (fun x => (v x ^ (q s / 2)) ^ 2) = fun x => v x ^ q s := by
    funext x
    rw [← Real.rpow_mul_natCast (hpos x).le]
    norm_num
  have hls := hc fun x => v x ^ (q s / 2)
  rw [hsq] at hls
  have hsum : ∑ x, π.real {x} * v x ^ (q s - 1) * (κ.transitionMatrix *ᵥ v - v) x =
      -∑ x, π.real {x} * v x ^ (q s - 1) * (v x - (κ.transitionMatrix *ᵥ v) x) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun x _ => by rw [Pi.sub_apply]; ring
  have he : 2 * c * q s / q s ^ 2 = 2 / q s * c := by field_simp
  have hmul := mul_le_mul_of_nonneg_left hls (div_nonneg two_pos.le hq0.le)
  rw [hsum, he, mul_assoc]
  linarith only [hsv, hmul]

/-- Hypercontractivity without reversibility for a function bounded below by a positive
constant. -/
private theorem Invariant.lpNorm_heatSemigroup_mulVec_le_of_pos [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) {c p t : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ g : S → ℝ, c * π.entropy (fun x => g x ^ 2) ≤ κ.dirichletForm π g) (hp : 2 ≤ p)
    (ht : 0 ≤ t) {f : S → ℝ} {m : ℝ} (hm : 0 < m) (hf : ∀ x, m ≤ f x) :
    lpNorm (κ.heatSemigroup t *ᵥ f) (ENNReal.ofReal (p * exp (2 * c * t))) π ≤
      lpNorm f (ENNReal.ofReal p) π := by
  choose! d hd0 hd using fun s (hs : (0 : ℝ) ≤ s) =>
    hπ.exists_hasDerivAt_lpNorm_heatSemigroup_nonpos hc0 hc hp hs
      (heatSemigroup_mulVec_pos hs fun y => hm.trans_le (hf y))
  have hanti : AntitoneOn (fun r => lpNorm (κ.heatSemigroup r *ᵥ f)
      (ENNReal.ofReal (p * exp (2 * c * r))) π) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := d) (convex_Ici 0)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt) (fun s hs => ?_) fun s hs => ?_
    · exact (hd s (interior_subset hs)).hasDerivWithinAt
    · exact hd0 s (interior_subset hs)
  have h := hanti self_mem_Ici ht ht
  simpa using h

/-- **Hypercontractivity without reversibility**: for a chain with invariant measure satisfying the
logarithmic Sobolev inequality `c Ent (g²) ≤ E g` with `c ≥ 0`,
`‖H_t f‖_{p exp (2 c t)} ≤ ‖f‖_p` for all `f`, `p ≥ 2` and `t ≥ 0`. -/
theorem Invariant.lpNorm_heatSemigroup_mulVec_le [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    {c p t : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ g : S → ℝ, c * π.entropy (fun x => g x ^ 2) ≤ κ.dirichletForm π g) (hp : 2 ≤ p)
    (ht : 0 ≤ t) (f : S → ℝ) :
    lpNorm (κ.heatSemigroup t *ᵥ f) (ENNReal.ofReal (p * exp (2 * c * t))) π ≤
      lpNorm f (ENNReal.ofReal p) π := by
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_two.trans hp)
  exact lpNorm_heatSemigroup_mulVec_le_of_forall_pos hp1 ht
    (fun _ _ hm hF => hπ.lpNorm_heatSemigroup_mulVec_le_of_pos hc0 hc hp ht hm hF) f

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

/-- **The converse of Gross's theorem** (van Handel, Theorem 8.9): let `q` be a path of exponents
with `q 0 = 2` and `q' 0 = 4 c`, and `π` invariant (reversibility is not needed). If
`‖H_t f‖_{q t} ≤ ‖f‖₂` for all small `t > 0`, then `c Ent (f²) ≤ E f`, here for a positive `f`. -/
theorem Invariant.mul_entropy_sq_le_dirichletForm_of_lpNorm_le [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) {c : ℝ} {q : ℝ → ℝ} (hq0 : q 0 = 2) (hqd : HasDerivAt q (4 * c) 0)
    {f : S → ℝ} (hf : ∀ x, 0 < f x)
    (h : ∀ᶠ t in 𝓝[>] 0, lpNorm (κ.heatSemigroup t *ᵥ f) (ENNReal.ofReal (q t)) π ≤
      lpNorm f 2 π) :
    c * π.entropy (fun x => f x ^ 2) ≤ κ.dirichletForm π f := by
  set g : ℝ → S → ℝ := fun s => κ.heatSemigroup s *ᵥ f with hg
  set N : ℝ → ℝ := fun s => lpNorm (g s) (ENNReal.ofReal (q s)) π with hN
  have hg0 : g 0 = f := by simp [hg]
  have hd : HasDerivAt N ((lpNorm f 2 π)⁻¹ *
      (c * π.entropy (fun x => f x ^ 2) - κ.dirichletForm π f)) 0 := by
    refine (MeasureTheory.hasDerivAt_lpNorm_ofReal (μ := π) (g := g) (q := q) (t := 0)
      (fun x => hasDerivAt_pi.1 (κ.hasDerivAt_heatSemigroup_mulVec f 0) x) hqd (hg0 ▸ hf)
      (hq0 ▸ two_pos)).congr_deriv ?_
    have hsym : ∑ x, (κ.transitionMatrix *ᵥ f) x * f x * π.real {x} =
        ∑ x, f x * (κ.transitionMatrix *ᵥ f) x * π.real {x} :=
      sum_congr rfl fun x _ => by ring
    have hsum : ∑ x, π.real {x} * f x ^ (2 - 1 : ℝ) * ((κ.transitionMatrix *ᵥ f) x - f x) =
        -κ.dirichletForm π f := by
      rw [← dirichletBilinForm_self, hπ.dirichletBilinForm_eq_sum_sub_sum_mulVec, hsym]
      rw [add_self_div_two, ← sum_sub_distrib, ← sum_neg_distrib]
      refine sum_congr rfl fun x _ => ?_
      norm_num
      ring
    rw [heatSemigroup_zero, one_mulVec, hg0, hq0]
    simp only [Pi.sub_apply]
    rw [hsum, ENNReal.ofReal_ofNat]
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    simp only [Real.rpow_two]
    ring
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
    filter_upwards [self_mem_nhdsWithin, h] with s (hs : 0 < s) hle
    change slope N 0 s ≤ 0
    rw [slope_def_field, sub_zero, hN0]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hle) hs.le
  exact sub_nonpos.1 (nonpos_of_mul_nonpos_right hslope (inv_pos.2 hNpos))

/-- **The converse of Gross's theorem** for all functions: if `‖H_t f‖_{q t} ≤ ‖f‖₂` for every
positive `f` and all small `t > 0`, where `q 0 = 2` and `q' 0 = 4 c`, then `c Ent (g²) ≤ E g` for
every `g`. -/
theorem Invariant.mul_entropy_sq_le_dirichletForm_of_forall_lpNorm_le [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) {c : ℝ} {q : ℝ → ℝ} (hq0 : q 0 = 2) (hqd : HasDerivAt q (4 * c) 0)
    (h : ∀ f : S → ℝ, (∀ x, 0 < f x) → ∀ᶠ t in 𝓝[>] 0,
      lpNorm (κ.heatSemigroup t *ᵥ f) (ENNReal.ofReal (q t)) π ≤ lpNorm f 2 π)
    (g : S → ℝ) : c * π.entropy (fun x => g x ^ 2) ≤ κ.dirichletForm π g := by
  -- Apply the positive case to `|g| + ε`.
  have key (ε : ℝ) (hε : 0 < ε) :
      c * π.entropy (fun x => (|g x| + ε) ^ 2) ≤ κ.dirichletForm π g := by
    have hpos (x : S) : 0 < |g x| + ε := add_pos_of_nonneg_of_pos (abs_nonneg _) hε
    refine (hπ.mul_entropy_sq_le_dirichletForm_of_lpNorm_le hq0 hqd (f := fun x => |g x| + ε)
      hpos (h _ hpos)).trans ?_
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
      (mul_le_mul_of_nonneg_right (Real.four_mul_sq_sqrt_sub_sqrt_le (hf x) (hf y))
        (measureReal_nonneg : 0 ≤ π.real {x}))
      (measureReal_nonneg : 0 ≤ (κ x).real {y})
    linear_combination h
  linear_combination h2 + 4 * h1

end Kernel

end ProbabilityTheory

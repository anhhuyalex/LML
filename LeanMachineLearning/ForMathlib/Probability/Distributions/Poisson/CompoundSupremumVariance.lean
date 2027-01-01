/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.SublinearJensen
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.CompoundMecke
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.CompoundPoincare
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Moments
import LeanMachineLearning.ForMathlib.Probability.Moments.CountableSupremum
import LeanMachineLearning.ForMathlib.Probability.Moments.EVarianceLowerSemicontinuity
import LeanMachineLearning.ForMathlib.Probability.Moments.SublinearRandomSum
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.CompoundPoisson.Moments
import TauCeti.Probability.Distributions.Poisson.SizeBias
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.ConvolutionPower

/-!
# Variance of the largest coordinate of a compound Poisson sum

Let `Z` be the largest coordinate of a sum of a Poisson number of independent random vectors with
the same law (the supremum of the **Kac process**).

* `ProbabilityTheory.variance_compoundPoissonMeasure_le_of_sublinear`,
  `ProbabilityTheory.variance_ciSup_compoundPoissonMeasure_le`: for centered jumps bounded by `b`,
  `Var Z ≤ r σ² + 2 b 𝔼 Z`. The first form is for a sublinear functional on a Banach space.
* `ProbabilityTheory.memLp_and_variance_iSup_sum_range_le`: the same bound for the supremum of the
  random sums of countably many functions.
* `ProbabilityTheory.evariance_ciSup_compoundPoissonMeasure_le`: for all jumps,
  `Var Z ≤ 𝔼 max_t ∑_i x_i(t)² + r max_t 𝔼 x(t)²`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercises 13.35 and 13.36.
-/

public section

open MeasureTheory Finset TauCeti.Probability
open scoped NNReal ENNReal MeasureTheory

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {ν : Measure E}
  [IsProbabilityMeasure ν] {Φ : E → ℝ}

omit [CompleteSpace E] in
/-- **The mean of a sublinear functional of `n` jumps, divided by `n`, is nonincreasing**, in terms
of the convolution powers of the jump law. -/
theorem natCast_mul_integral_convolutionPower_succ_le (hΦc : Continuous Φ)
    (hsmul : ∀ c : ℝ, 0 < c → ∀ x, Φ (c • x) = c * Φ x) (hadd : ∀ x y, Φ (x + y) ≤ Φ x + Φ y)
    (hν : Integrable id ν) (n : ℕ) :
    n * ∫ v, Φ v ∂ν.convolutionPower (n + 1) ≤ (n + 1) * ∫ v, Φ v ∂ν.convolutionPower n := by
  have hev (i : ℕ) := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i)
  have h := (iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ x ↦ x)
    (by fun_prop)).natCast_mul_integral_comp_sum_range_succ_le hΦc hsmul hadd
    (fun i j ↦ (hev i).hasLaw.identDistrib (hev j).hasLaw)
    ((hev 0).integrable_comp_of_integrable hν) n
  have hlaw (k : ℕ) : ∫ x, Φ (∑ i ∈ range k, x i) ∂Measure.infinitePi (fun _ : ℕ ↦ ν) =
      ∫ v, Φ v ∂ν.convolutionPower k := by
    have hk := Measure.hasLaw_finset_sum_infinitePi_convolutionPower ν (range k)
    rw [card_range] at hk
    exact hk.integral_comp hΦc.aestronglyMeasurable
  simpa only [hlaw] using h

omit [CompleteSpace E] in
/-- **The mean increase of a sublinear functional when one more jump is added**, times the rate, is
at most the mean of the functional. This is the Chen–Stein identity for the number of jumps. -/
theorem rate_mul_integral_sub_le_integral_compoundPoissonMeasure (hΦc : Continuous Φ)
    (hsmul : ∀ c : ℝ, 0 < c → ∀ x, Φ (c • x) = c * Φ x) (hadd : ∀ x y, Φ (x + y) ≤ Φ x + Φ y)
    (hν : Integrable id ν) (r : ℝ≥0) :
    r * ∫ z, (∫ y, Φ (z + y) ∂ν - Φ z) ∂compoundPoissonMeasure r ν ≤
      ∫ v, Φ v ∂compoundPoissonMeasure r ν := by
  have hQ := integrable_id_compoundPoissonMeasure hν r
  have hΦQ : Integrable Φ (compoundPoissonMeasure r ν) := hQ.comp_of_sublinear hΦc hsmul
  have hΦ2 : Integrable (fun z ↦ ∫ y, Φ (z + y) ∂ν) (compoundPoissonMeasure r ν) :=
    (((hQ.comp_fst ν).add (hν.comp_snd (compoundPoissonMeasure r ν))).comp_of_sublinear
      hΦc hsmul).integral_prod_left
  have hD : Integrable (fun z ↦ ∫ y, Φ (z + y) ∂ν - Φ z) (compoundPoissonMeasure r ν) :=
    hΦ2.sub hΦQ
  have hK : AEMeasurable ν.convolutionPower (poissonMeasure r) :=
    Measurable.of_discrete.aemeasurable
  have hi (n : ℕ) : Integrable id (ν.convolutionPower n) :=
    memLp_one_iff_integrable.1 (ν.memLp_id_convolutionPower (memLp_one_iff_integrable.2 hν) n)
  set a : ℕ → ℝ := fun n ↦ ∫ v, Φ v ∂ν.convolutionPower n with ha
  have hstep (n : ℕ) : ∫ z, (∫ y, Φ (z + y) ∂ν - Φ z) ∂ν.convolutionPower n = a (n + 1) - a n := by
    have h1 : Integrable Φ (ν.convolutionPower n ∗ ν) := by
      rw [← Measure.convolutionPower_succ]
      exact (hi (n + 1)).comp_of_sublinear hΦc hsmul
    have h2 : Integrable (fun z ↦ ∫ y, Φ (z + y) ∂ν) (ν.convolutionPower n) :=
      (((hi n).comp_fst ν).add (hν.comp_snd (ν.convolutionPower n))).comp_of_sublinear
        hΦc hsmul |>.integral_prod_left
    have h3 : Integrable Φ (ν.convolutionPower n) := (hi n).comp_of_sublinear hΦc hsmul
    rw [integral_sub h2 h3, ← integral_conv h1,
      ← Measure.convolutionPower_succ]
  rw [compoundPoissonMeasure_def] at hD hΦQ ⊢
  have hDi := Measure.integrable_integral_bind hK hD
  have hai := Measure.integrable_integral_bind hK hΦQ
  rw [Measure.integral_bind hK hD, Measure.integral_bind hK hΦQ]
  simp only [hstep] at hDi ⊢
  have hbias := integral_natCast_smul_poissonMeasure r fun n ↦ a n - a (n - 1)
  have hint := integrable_smul_poissonMeasure (r := r) (f := fun n ↦ a n - a (n - 1)) hDi
  simp only [Nat.add_sub_cancel, smul_eq_mul] at hbias hint
  rw [← hbias]
  refine integral_mono hint hai fun n ↦ ?_
  rcases n with _ | n
  · simp [map_zero_of_sublinear hsmul, integral_dirac]
  have h := natCast_mul_integral_convolutionPower_succ_le hΦc hsmul hadd hν n
  simp only [Nat.add_sub_cancel]
  push_cast
  linarith

omit [SecondCountableTopology E] in
/-- The mean square increase of a sublinear functional `Φ` from `z` to `z + y`, for a centered `y`:
a supporting functional `g` at `z` is subtracted from the increase, and the rest is nonnegative. -/
private theorem lintegral_sq_sub_le_of_sublinear (hΦc : Continuous Φ)
    (hsmul : ∀ c : ℝ, 0 < c → ∀ x, Φ (c • x) = c * Φ x) (hadd : ∀ x y, Φ (x + y) ≤ Φ x + Φ y)
    (hν : Integrable id ν) (h0 : ∫ x, x ∂ν = 0) {b σ2 : ℝ}
    (hb : ∀ᵐ x ∂ν, Φ x ≤ b ∧ Φ (-x) ≤ b) {z : E} {g : E →L[ℝ] ℝ} (hgz : g z = Φ z)
    (hg : ∀ x, g x ≤ Φ x) (hgσ : ∫ x, g x ^ 2 ∂ν ≤ σ2) :
    0 ≤ σ2 + 2 * b * (∫ y, Φ (z + y) ∂ν - Φ z) ∧
      ∫⁻ y, ENNReal.ofReal ((Φ (z + y) - Φ z) ^ 2) ∂ν ≤
        ENNReal.ofReal (σ2 + 2 * b * (∫ y, Φ (z + y) ∂ν - Φ z)) := by
  have hgb : ∀ᵐ x ∂ν, |g x| ≤ b := by
    filter_upwards [hb] with x hx
    exact abs_le.2 ⟨by linarith [hg (-x), hx.2, map_neg g x], (hg x).trans hx.1⟩
  have hg2 : Integrable (fun x ↦ g x ^ 2) ν :=
    (MemLp.of_bound (by fun_prop) b hgb).integrable_sq
  have hzi : Integrable (fun y ↦ Φ (z + y)) ν :=
    ((integrable_const z).add hν).comp_of_sublinear hΦc hsmul
  have hν' : Integrable (fun x ↦ x) ν := hν
  have hgi : Integrable g ν := g.integrable_comp hν
  have hdi : Integrable (fun y ↦ Φ (z + y) - Φ z) ν := hzi.sub (integrable_const _)
  have hri : Integrable (fun y ↦ 2 * b * (Φ (z + y) - Φ z - g y)) ν := (hdi.sub hgi).const_mul _
  have hmi : Integrable (fun y ↦ g y ^ 2 + 2 * b * (Φ (z + y) - Φ z - g y)) ν := hg2.add hri
  have hle : ∀ᵐ y ∂ν, (Φ (z + y) - Φ z) ^ 2 ≤ g y ^ 2 + 2 * b * (Φ (z + y) - Φ z - g y) := by
    filter_upwards [hb, hgb] with y hy hgy
    have h1 : 0 ≤ Φ (z + y) - Φ z - g y := by linarith [hg (z + y), map_add g z y]
    have h2 : Φ (z + y) - Φ z + g y ≤ 2 * b := by linarith [hadd z y, (abs_le.1 hgy).2]
    linarith [mul_le_mul_of_nonneg_left h2 h1]
  have hmean : ∫ y, (g y ^ 2 + 2 * b * (Φ (z + y) - Φ z - g y)) ∂ν =
      ∫ y, g y ^ 2 ∂ν + 2 * b * (∫ y, Φ (z + y) ∂ν - Φ z) := by
    have hg0 : ∫ y, g y ∂ν = 0 := by rw [g.integral_comp_comm hν', h0, map_zero]
    have hd : ∫ y, (Φ (z + y) - Φ z - g y) ∂ν = ∫ y, Φ (z + y) ∂ν - Φ z := by
      rw [integral_sub hdi hgi, integral_sub hzi (integrable_const _), hg0]
      simp
    rw [integral_add hg2 hri, integral_const_mul, hd]
  have hnn : 0 ≤ᵐ[ν] fun y ↦ g y ^ 2 + 2 * b * (Φ (z + y) - Φ z - g y) :=
    hle.mono fun y hy ↦ (sq_nonneg _).trans hy
  refine ⟨(integral_nonneg_of_ae hnn).trans (hmean.trans_le (by gcongr)), ?_⟩
  calc _ ≤ ∫⁻ y, ENNReal.ofReal (g y ^ 2 + 2 * b * (Φ (z + y) - Φ z - g y)) ∂ν :=
        lintegral_mono_ae (hle.mono fun y hy ↦ ENNReal.ofReal_le_ofReal hy)
    _ = ENNReal.ofReal (∫ y, g y ^ 2 ∂ν + 2 * b * (∫ y, Φ (z + y) ∂ν - Φ z)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hmi hnn, hmean]
    _ ≤ _ := by gcongr

/-- **Variance of a sublinear functional of a compound Poisson sum.** Let the jumps be centered with
`Φ ≤ b` at `x` and `-x`, and let every point have a supporting functional `g ≤ Φ` with
`𝔼 g(x) ^ 2 ≤ σ2`. Then the variance of `Φ` is at most `r σ2 + 2 b 𝔼 Φ`. -/
theorem variance_compoundPoissonMeasure_le_of_sublinear (hΦc : Continuous Φ)
    (hsmul : ∀ c : ℝ, 0 < c → ∀ x, Φ (c • x) = c * Φ x) (hadd : ∀ x y, Φ (x + y) ≤ Φ x + Φ y)
    (hν : Integrable id ν) (h0 : ∫ x, x ∂ν = 0) {b σ2 : ℝ} (hb : ∀ᵐ x ∂ν, Φ x ≤ b ∧ Φ (-x) ≤ b)
    (hσ : ∀ v, ∃ g : E →L[ℝ] ℝ, g v = Φ v ∧ (∀ x, g x ≤ Φ x) ∧ ∫ x, g x ^ 2 ∂ν ≤ σ2) (r : ℝ≥0) :
    Var[Φ; compoundPoissonMeasure r ν] ≤
      r * σ2 + 2 * b * ∫ v, Φ v ∂compoundPoissonMeasure r ν := by
  have hQ := integrable_id_compoundPoissonMeasure hν r
  have hΦQ : Integrable Φ (compoundPoissonMeasure r ν) := hQ.comp_of_sublinear hΦc hsmul
  have hΦ2 : Integrable (fun z ↦ ∫ y, Φ (z + y) ∂ν) (compoundPoissonMeasure r ν) :=
    (((hQ.comp_fst ν).add (hν.comp_snd (compoundPoissonMeasure r ν))).comp_of_sublinear
      hΦc hsmul).integral_prod_left
  have hb0 : 0 ≤ b := by
    obtain ⟨x, hx1, hx2⟩ := hb.exists
    have := hadd x (-x)
    rw [add_neg_cancel, map_zero_of_sublinear hsmul] at this
    linarith
  have hstep (z : E) := let ⟨_, hgz, hg, hgσ⟩ := hσ z
    lintegral_sq_sub_le_of_sublinear hΦc hsmul hadd hν h0 hb hgz hg hgσ
  have hDi : Integrable (fun z ↦ 2 * b * (∫ y, Φ (z + y) ∂ν - Φ z)) (compoundPoissonMeasure r ν) :=
    (hΦ2.sub hΦQ).const_mul _
  have hσi : Integrable (fun z ↦ σ2 + 2 * b * (∫ y, Φ (z + y) ∂ν - Φ z))
      (compoundPoissonMeasure r ν) := (integrable_const _).add hDi
  have hmean : ∫ z, (σ2 + 2 * b * (∫ y, Φ (z + y) ∂ν - Φ z)) ∂compoundPoissonMeasure r ν =
      σ2 + 2 * b * ∫ z, (∫ y, Φ (z + y) ∂ν - Φ z) ∂compoundPoissonMeasure r ν := by
    rw [integral_add (integrable_const _) hDi, integral_const_mul]
    simp
  have hnn : 0 ≤ ∫ z, (σ2 + 2 * b * (∫ y, Φ (z + y) ∂ν - Φ z)) ∂compoundPoissonMeasure r ν :=
    integral_nonneg fun z ↦ (hstep z).1
  have hrate := mul_le_mul_of_nonneg_left
    (rate_mul_integral_sub_le_integral_compoundPoissonMeasure hΦc hsmul hadd hν r)
    (by positivity : 0 ≤ 2 * b)
  have hvar : Var[Φ; compoundPoissonMeasure r ν] ≤
      r * ∫ z, (σ2 + 2 * b * (∫ y, Φ (z + y) ∂ν - Φ z)) ∂compoundPoissonMeasure r ν := by
    refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg r.coe_nonneg hnn) ?_
    refine (evariance_compoundPoissonMeasure_le r hΦc.measurable).trans ?_
    rw [ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ofReal_integral_eq_lintegral_ofReal hσi (ae_of_all _ fun z ↦ (hstep z).1)]
    gcongr with z
    exact (hstep z).2
  rw [hmean] at hvar
  linarith

/-- **Variance of the largest coordinate of a compound Poisson sum with bounded centered jumps**: it
is at most `r σ2 + 2 b 𝔼 max`, where `σ2` bounds the variance of each coordinate of a jump. -/
theorem variance_ciSup_compoundPoissonMeasure_le {T : Type*} [Finite T] [Nonempty T]
    {ν : Measure (T → ℝ)} [IsProbabilityMeasure ν] {b σ2 : ℝ} (hb : ∀ t, ∀ᵐ x ∂ν, |x t| ≤ b)
    (h0 : ∀ t, ∫ x, x t ∂ν = 0) (hσ : ∀ t, ∫ x, x t ^ 2 ∂ν ≤ σ2) (r : ℝ≥0) :
    Var[fun v ↦ ⨆ t, v t; compoundPoissonMeasure r ν] ≤
      r * σ2 + 2 * b * ∫ v, ⨆ t, v t ∂compoundPoissonMeasure r ν := by
  have := Fintype.ofFinite T
  have hbdd (v : T → ℝ) : BddAbove (Set.range v) := (Set.finite_range v).bddAbove
  have hadd (x y : T → ℝ) : ⨆ t, (x + y) t ≤ (⨆ t, x t) + ⨆ t, y t :=
    ciSup_le fun t ↦ add_le_add (le_ciSup (hbdd x) t) (le_ciSup (hbdd y) t)
  have hsmul (c : ℝ) (hc : 0 < c) (x : T → ℝ) : ⨆ t, (c • x) t = c * ⨆ t, x t :=
    (Real.mul_iSup_of_nonneg hc.le x).symm
  have hb' : ∀ᵐ x ∂ν, ∀ t, |x t| ≤ b := ae_all_iff.2 hb
  have hi (t : T) : Integrable (fun x : T → ℝ ↦ x t) ν :=
    .of_bound (measurable_pi_apply t).aestronglyMeasurable b (hb t)
  have hν : Integrable id ν := .of_eval hi
  refine variance_compoundPoissonMeasure_le_of_sublinear (continuous_of_sublinear hsmul hadd)
    hsmul hadd hν ?_ ?_ ?_ r
  · ext t
    rw [eval_integral hi]
    exact h0 t
  · filter_upwards [hb'] with x hx
    exact ⟨ciSup_le fun t ↦ (abs_le.1 (hx t)).2,
      ciSup_le fun t ↦ by linarith [(abs_le.1 (hx t)).1, Pi.neg_apply x t]⟩
  · intro v
    obtain ⟨t, ht⟩ := exists_eq_ciSup_of_finite (f := v)
    exact ⟨ContinuousLinearMap.proj t, ht, fun x ↦ le_ciSup (hbdd x) t, hσ t⟩

section CountableIndex

variable {X T : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {f : T → X → ℝ}
  {b σ2 : ℝ}

/-- A sum of a random number of terms is measurable. -/
private theorem measurable_sum_range_comp {g : X → ℝ} (hg : Measurable g) :
    Measurable fun p : ℕ × (ℕ → X) ↦ ∑ j ∈ range p.1, g (p.2 j) :=
  measurable_from_prod_countable_right fun n ↦
    show Measurable fun x : ℕ → X ↦ ∑ j ∈ range n, g (x j) by fun_prop

/-- The sums of a random number of bounded terms are at most a multiple of the number. -/
private theorem ae_abs_sum_range_le [Countable T] (hb : ∀ t, ∀ᵐ x ∂ν, |f t x| ≤ b)
    (ρ : Measure ℕ) :
    ∀ᵐ p ∂ρ.prod (Measure.infinitePi fun _ : ℕ ↦ ν),
      ∀ t, |∑ j ∈ range p.1, f t (p.2 j)| ≤ b * p.1 := by
  have h : ∀ᵐ x ∂Measure.infinitePi fun _ : ℕ ↦ ν, ∀ j t, |f t (x j)| ≤ b :=
    ae_all_iff.2 fun j ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) j)
      |>.quasiMeasurePreserving.ae (ae_all_iff.2 hb)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h] with p hp t
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ ↦ hp j t).trans_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

/-- The variance of the supremum of a random sum, for a finite index set. -/
private theorem variance_iSup_sum_range_le_of_finite [Finite T] [Nonempty T]
    (hf : ∀ t, Measurable (f t)) (hb : ∀ t, ∀ᵐ x ∂ν, |f t x| ≤ b) (h0 : ∀ t, ∫ x, f t x ∂ν = 0)
    (hσ : ∀ t, ∫ x, f t x ^ 2 ∂ν ≤ σ2) (r : ℝ≥0) :
    Var[fun p : ℕ × (ℕ → X) ↦ ⨆ t, ∑ j ∈ range p.1, f t (p.2 j);
      (poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ ν)] ≤
      r * σ2 + 2 * b * ∫ p : ℕ × (ℕ → X), ⨆ t, ∑ j ∈ range p.1, f t (p.2 j)
        ∂(poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ ν) := by
  have hg : Measurable fun x t ↦ f t x := .of_eval hf
  have := (Measure.isProbabilityMeasure_map_iff (μ := ν) hg.aemeasurable).2 inferInstance
  have hX := hasLaw_sum_range_comp_compoundPoissonMeasure ν hg r
  have hm : Measurable fun v : T → ℝ ↦ ⨆ t, v t := by fun_prop
  have hev (t : T) : Measurable fun x : T → ℝ ↦ x t := measurable_pi_apply t
  have h := variance_ciSup_compoundPoissonMeasure_le (ν := ν.map fun x t ↦ f t x) (b := b)
    (σ2 := σ2) (fun t ↦ (ae_map_iff hg.aemeasurable (measurableSet_le (by fun_prop)
      measurable_const)).2 (hb t))
    (fun t ↦ by
      rw [integral_map hg.aemeasurable (hev t).aestronglyMeasurable]
      exact h0 t)
    (fun t ↦ by
      rw [integral_map hg.aemeasurable ((hev t).pow_const 2).aestronglyMeasurable]
      exact hσ t) r
  rw [← hX.variance_fun_comp hm.aemeasurable, ← hX.integral_comp hm.aestronglyMeasurable] at h
  simpa only [Function.comp_def, Finset.sum_apply] using h

/-- **Variance of the supremum of the Kac process** for a countable index set: let `N ~ Po(r)` and
let `x j` be independent points of law `ν`. For functions `f t` with mean `0`, second moment at most
`σ2` and `|f t| ≤ b`, the supremum `Z` of `∑ j < N, f t (x j)` is square integrable, and its
variance is at most `r σ2 + 2 b 𝔼 Z`. -/
theorem memLp_and_variance_iSup_sum_range_le [Countable T] [Nonempty T]
    (hf : ∀ t, Measurable (f t)) (hb : ∀ t, ∀ᵐ x ∂ν, |f t x| ≤ b) (h0 : ∀ t, ∫ x, f t x ∂ν = 0)
    (hσ : ∀ t, ∫ x, f t x ^ 2 ∂ν ≤ σ2) (r : ℝ≥0) :
    MemLp (fun p : ℕ × (ℕ → X) ↦ ⨆ t, ∑ j ∈ range p.1, f t (p.2 j)) 2
        ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ ν)) ∧
      Var[fun p : ℕ × (ℕ → X) ↦ ⨆ t, ∑ j ∈ range p.1, f t (p.2 j);
        (poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ ν)] ≤
      r * σ2 + 2 * b * ∫ p : ℕ × (ℕ → X), ⨆ t, ∑ j ∈ range p.1, f t (p.2 j)
        ∂(poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ ν) := by
  set P := (poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ ν)
  obtain ⟨e, he⟩ := exists_surjective_nat T
  let F (n : ℕ) (p : ℕ × (ℕ → X)) : ℝ := ∑ j ∈ range p.1, f (e n) (p.2 j)
  have hFm (n : ℕ) : AEMeasurable (F n) P := (measurable_sum_range_comp (hf _)).aemeasurable
  have hsup (p : ℕ × (ℕ → X)) : ⨆ t, ∑ j ∈ range p.1, f t (p.2 j) = ⨆ n, F n p :=
    (he.iSup_comp fun t ↦ ∑ j ∈ range p.1, f t (p.2 j)).symm
  simp only [hsup]
  have hB : MemLp (fun p : ℕ × (ℕ → X) ↦ b * (p.1 : ℝ)) 2 P :=
    ((memLp_natCast_poissonMeasure r).comp_fst _).const_mul b
  have hle : ∀ᵐ p ∂P, ∀ n, |F n p| ≤ b * p.1 :=
    (ae_abs_sum_range_le hb (poissonMeasure r)).mono fun p hp n ↦ hp (e n)
  have hmean := tendsto_integral_iSup_fin_succ hFm ((hB.integrable one_le_two).mono'
    (hFm 0).aestronglyMeasurable (hle.mono fun p hp ↦ hp 0)) (hB.integrable one_le_two)
      (hle.mono fun p hp n ↦ (abs_le.1 (hp n)).2)
  refine memLp_two_and_variance_le_of_ae_tendsto_of_tendsto (.of_forall fun k ↦ ⟨?_, ?_⟩)
    (hle.mono fun p hp ↦ tendsto_iSup_fin_succ
      ⟨_, Set.forall_mem_range.2 fun n ↦ (abs_le.1 (hp n)).2⟩)
    ((hmean.const_mul (2 * b)).const_add (r * σ2))
  · refine hB.mono' (AEMeasurable.iSup fun j : Fin (k + 1) ↦ hFm j).aestronglyMeasurable
      (hle.mono fun p hp ↦ abs_le.2 ⟨(abs_le.1 (hp 0)).1.trans (le_ciSup
        (f := fun j : Fin (k + 1) ↦ F j p) (Set.finite_range _).bddAbove 0), ?_⟩)
    exact ciSup_le fun j ↦ (abs_le.1 (hp j)).2
  · exact variance_iSup_sum_range_le_of_finite (T := Fin (k + 1)) (f := fun j ↦ f (e j))
      (fun j ↦ hf _) (fun j ↦ hb _) (fun j ↦ h0 _) (fun j ↦ hσ _) r

end CountableIndex

variable {T : Type*} [Finite T]

/-- The squared decreases of the largest coordinate of a sum when one term is removed have a sum at
most the largest coordinate of the sum of the squares. -/
theorem sum_sq_max_ciSup_sub_erase_le [Nonempty T] (x : ℕ → T → ℝ) (s : Finset ℕ) :
    ∑ i ∈ s, ENNReal.ofReal (max ((⨆ t, (∑ j ∈ s, x j) t) -
      ⨆ t, (∑ j ∈ s.erase i, x j) t) 0 ^ 2) ≤ ⨆ t, ∑ i ∈ s, ‖x i t‖ₑ ^ 2 := by
  obtain ⟨t, ht⟩ := exists_eq_ciSup_of_finite (f := fun t ↦ (∑ j ∈ s, x j) t)
  refine (sum_le_sum fun i hi ↦ ?_).trans (le_iSup (fun t ↦ ∑ i ∈ s, ‖x i t‖ₑ ^ 2) t)
  rw [← ht, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  have h1 := le_ciSup (Set.finite_range fun t ↦ (∑ j ∈ s.erase i, x j) t).bddAbove t
  have h2 : (∑ j ∈ s, x j) t = (∑ j ∈ s.erase i, x j) t + x i t := by
    rw [← sum_erase_add _ _ hi, Pi.add_apply]
  refine ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (norm_nonneg _)) 2)
  rw [Real.norm_eq_abs]
  linarith [le_abs_self (x i t)]

/-- **Variance of the largest coordinate of a compound Poisson sum**: it is at most the mean of the
largest coordinate of the sum of the squared jumps, plus the rate times the largest second moment of
a coordinate of a jump. The jumps need not be centered or bounded. -/
theorem evariance_ciSup_compoundPoissonMeasure_le (ν : Measure (T → ℝ)) [IsProbabilityMeasure ν]
    (r : ℝ≥0) :
    evariance (fun v ↦ ⨆ t, v t) (compoundPoissonMeasure r ν) ≤
      ∫⁻ n, ∫⁻ x, ⨆ t, ∑ i ∈ range n, ‖x i t‖ₑ ^ 2
          ∂Measure.infinitePi (fun _ : ℕ ↦ ν) ∂poissonMeasure r +
        r * ⨆ t, ∫⁻ y, ‖y t‖ₑ ^ 2 ∂ν := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simp [evariance]
  have hm : Measurable fun v : T → ℝ ↦ ⨆ t, v t := by fun_prop
  refine (evariance_compoundPoissonMeasure_le_lintegral_sum_erase_add hm r).trans ?_
  gcongr with n x
  · exact sum_sq_max_ciSup_sub_erase_le x _
  refine lintegral_le_const (ae_of_all _ fun z ↦ ?_)
  obtain ⟨t, ht⟩ := exists_eq_ciSup_of_finite (f := z)
  refine (lintegral_mono fun y ↦ ?_).trans (le_iSup (fun t ↦ ∫⁻ y, ‖y t‖ₑ ^ 2 ∂ν) t)
  rw [← ht, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  have h1 := le_ciSup (Set.finite_range (z + y)).bddAbove t
  refine ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (norm_nonneg _)) 2)
  rw [Real.norm_eq_abs]
  linarith [neg_abs_le (y t), Pi.add_apply z y t]

end ProbabilityTheory

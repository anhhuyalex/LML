/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.LogBoundedDeriv
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelBlocks
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExp
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelSignal
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelVariance
import LeanMachineLearning.ForMathlib.Probability.Kernel.Composition.PiWithDensity
import LeanMachineLearning.ForMathlib.Probability.Moments.LipschitzVariance
import LeanMachineLearning.ForMathlib.Probability.Moments.VarianceCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# The variance of the free entropy of a generalized linear model

Let the density of the channel satisfy `m y ≤ f y s ≤ M y`, let its first two derivatives be at most
`C y * f y s`, and let the coordinates of the signal be bounded. Then the log-partition function of
the interpolating model is square integrable, and its variance is at most a constant times the
number `n` of coordinates, if the number of observations is of order `n` and the entries of the
matrix have the variance `φ ^ 2` of order `1 / n`.

The proof uses the law of total variance. Given the signal and the side channel, the observations
are independent, and their contribution is bounded by the inequality of Efron and Stein. The
conditional mean is a Lipschitz function of every coordinate of the side channel and of the signal.
The side channel is the signal plus independent Gaussian noise, so the same inequality bounds its
variance.

## Main results

* `ProbabilityTheory.measurePreserving_glmSignalLaw`: the side channel is the signal plus
  independent Gaussian noise.
* `ProbabilityTheory.memLp_and_variance_glmSignalLaw_le`: the variance of a Lipschitz function of
  the side channel and the signal.
* `ProbabilityTheory.memLp_and_variance_log_glmPartition_le`: the log-partition function is square
  integrable, with a variance of order `n`.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Appendix E.1: the concentration of the free entropy. The proof here is different.
-/

public section

open MeasureTheory Real Set Function

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] {μ : Measure ℝ} [IsProbabilityMeasure μ] {B : ℝ}

/-- **The side channel is the signal plus independent Gaussian noise.** If `z'` is standard Gaussian
and independent of the signal `x`, then `(z' + d * x, x)` has the law `glmSignalLaw`. -/
theorem measurePreserving_glmSignalLaw (d : ℝ) :
    MeasurePreserving (fun p : (ι → ℝ) × (ι → ℝ) => (fun i => p.1 i + d * p.2 i, p.2))
      ((Measure.pi fun _ => gaussianReal 0 1).prod (Measure.pi fun _ => μ))
      (glmSignalLaw ι μ d) := by
  have hm : Measurable fun p : (ι → ℝ) × (ι → ℝ) => ((fun i => p.1 i + d * p.2 i, p.2) :
    (ι → ℝ) × (ι → ℝ)) := by fun_prop
  refine ⟨hm, Measure.ext_of_lintegral _ fun g hg => ?_⟩
  have hD : Measurable fun r : (ι → ℝ) × (ι → ℝ) =>
      ENNReal.ofReal (exp (∑ i, d * r.1 i * r.2 i - d ^ 2 * (∑ i, r.2 i ^ 2) / 2)) := by fun_prop
  have hg2 : Measurable fun p : (ι → ℝ) × (ι → ℝ) => g (fun i => p.1 i + d * p.2 i, p.2) :=
    hg.comp hm
  rw [lintegral_map hg hm, glmSignalLaw_def, lintegral_withDensity_eq_lintegral_mul _ hD hg]
  rw [lintegral_prod_symm _ hg2.aemeasurable, lintegral_prod_symm _ (hD.mul hg).aemeasurable]
  refine lintegral_congr fun x => ?_
  have h := TauCeti.Probability.map_add_right_pi_gaussianReal_eq_withDensity (fun _ : ι => 0)
    (fun _ => 1) (a := fun i => d * x i) fun _ h => absurd h one_ne_zero
  have hx : Measurable fun z : ι → ℝ => g (z, x) := hg.comp measurable_prodMk_right
  have h2 := congrArg (fun m => ∫⁻ z, g (z, x) ∂m) h
  rw [lintegral_map hx (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hx]
    at h2
  refine h2.trans (lintegral_congr fun z => ?_)
  simp only [Pi.mul_apply]
  congr 4
  simp only [NNReal.coe_one, div_one, sub_zero, mul_one, Finset.sum_sub_distrib, mul_pow,
    Finset.mul_sum, Finset.sum_div, mul_right_comm]

/-- The law of the side channel and the signal is a probability measure. -/
theorem isProbabilityMeasure_glmSignalLaw (d : ℝ) : IsProbabilityMeasure (glmSignalLaw ι μ d) := by
  rw [← (measurePreserving_glmSignalLaw d).map_eq]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurePreserving_glmSignalLaw d).aemeasurable).2 inferInstance

/-- The bound of the variance before the change of variables, for a signal that is transformed by a
Lipschitz function `g` with values in `[-B, B]`. -/
private theorem memLp_and_variance_comp_add_mul_le [DecidableEq ι] (hid : MemLp (id : ℝ → ℝ) 2 μ)
    {g : ℝ → ℝ} (hgm : Measurable g) (hgB : ∀ x, |g x| ≤ B)
    (hgl : ∀ x y, |g x - g y| ≤ |x - y|)
    {H : (ι → ℝ) × (ι → ℝ) → ℝ} (hH : Measurable H) {a b : ℝ} (hb0 : 0 ≤ b) (d : ℝ)
    (ha : ∀ i z x y, |H (z, x) - H (update z i y, x)| ≤ a * |z i - y|)
    (hb : ∀ i z x y, (∀ j, |x j| ≤ B) → |y| ≤ B →
      |H (z, x) - H (z, update x i y)| ≤ b * |x i - y|) :
    MemLp (fun p : (ι → ℝ) × (ι → ℝ) => H (fun i => p.1 i + d * g (p.2 i), fun i => g (p.2 i))) 2
      ((Measure.pi fun _ => gaussianReal 0 1).prod (Measure.pi fun _ => μ)) ∧
    Var[fun p : (ι → ℝ) × (ι → ℝ) => H (fun i => p.1 i + d * g (p.2 i), fun i => g (p.2 i));
      (Measure.pi fun _ => gaussianReal 0 1).prod (Measure.pi fun _ => μ)] ≤
      Fintype.card ι * (a ^ 2 + (a * |d| + b) ^ 2 * Var[id; μ]) := by
  have ha0 (i : ι) : 0 ≤ a := by
    simpa using (abs_nonneg _).trans (ha i 0 0 1)
  have hP (i : ι ⊕ ι) : IsProbabilityMeasure
      (Sum.elim (fun _ : ι => gaussianReal 0 1) (fun _ : ι => μ) i) := by
    rcases i with i | i <;> (simp only [Sum.elim_inl, Sum.elim_inr]; infer_instance)
  have key := memLp_and_variance_prod_pi_le_of_abs_sub_le (X := fun _ : ι ⊕ ι => ℝ)
    (P := Sum.elim (fun _ : ι => gaussianReal 0 1) (fun _ : ι => μ))
    (f := fun p => H (fun i => p.1 i + d * g (p.2 i), fun i => g (p.2 i))) (hH.comp (by fun_prop))
    (ψ := Sum.elim (fun _ x => a * x) (fun _ x => (a * |d| + b) * x))
    (by rintro (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop)
    (by
      rintro (i | i)
      · exact (memLp_id_gaussianReal 2).const_mul a
      · exact hid.const_mul _)
    (fun i x z y => by
      have e : (fun k => update x i y k + d * g (z k)) =
          update (fun k => x k + d * g (z k)) i (y + d * g (z i)) :=
        funext fun k => apply_update (fun k t => t + d * g (z k)) x i y k
      have h := ha i (fun k => x k + d * g (z k)) (fun k => g (z k)) (y + d * g (z i))
      simp only [e, Sum.elim_inl, ← mul_sub, abs_mul, abs_of_nonneg (ha0 i)]
      simpa only [add_sub_add_right_eq_sub] using h)
    (fun i x z y => by
      have e : (fun k => x k + d * g (update z i y k)) =
          update (fun k => x k + d * g (z k)) i (x i + d * g y) :=
        funext fun k => apply_update (fun k t => x k + d * g t) z i y k
      have e2 : (fun k => g (update z i y k)) = update (fun k => g (z k)) i (g y) :=
        funext fun k => apply_update (fun _ => g) z i y k
      have h1 := ha i (fun k => x k + d * g (z k)) (fun k => g (z k)) (x i + d * g y)
      have h2 := hb i (update (fun k => x k + d * g (z k)) i (x i + d * g y))
        (fun k => g (z k)) (g y) (fun k => hgB _) (hgB y)
      rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul] at h1
      have hc : 0 ≤ a * |d| + b := add_nonneg (mul_nonneg (ha0 i) (abs_nonneg d)) hb0
      simp only [e, e2, Sum.elim_inr, ← mul_sub, abs_mul, abs_of_nonneg hc]
      calc _ ≤ a * (|d| * |g (z i) - g y|) + b * |g (z i) - g y| :=
            (abs_sub_le _ _ _).trans (add_le_add h1 h2)
        _ = (a * |d| + b) * |g (z i) - g y| := by ring
        _ ≤ (a * |d| + b) * |z i - y| := mul_le_mul_of_nonneg_left (hgl _ _) hc)
  refine ⟨key.1, key.2.trans_eq ?_⟩
  have hV (c : ℝ) (ρ : Measure ℝ) : Var[fun x => c * x; ρ] = c ^ 2 * Var[id; ρ] :=
    variance_const_mul c id ρ
  simp only [Sum.elim_inl, Sum.elim_inr, hV, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    variance_id_gaussianReal, NNReal.coe_one, mul_one, mul_add]

/-- **The variance of a Lipschitz function of the signal and the side channel.** If `H (z, x)`
changes by at most `a * |z i - y|` when the coordinate `i` of the side channel is replaced by `y`,
and by at most `b * |x i - y|` when the coordinate `i` of the signal is replaced, for signals with
coordinates in `[-B, B]`, then `H` is square integrable under `glmSignalLaw`, and its variance is at
most `|ι| * (a ^ 2 + (a * |d| + b) ^ 2 * Var μ)`. -/
theorem memLp_and_variance_glmSignalLaw_le [DecidableEq ι] (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    {H : (ι → ℝ) × (ι → ℝ) → ℝ} (hH : Measurable H) {a b : ℝ} (hb0 : 0 ≤ b) (d : ℝ)
    (ha : ∀ i z x y, |H (z, x) - H (update z i y, x)| ≤ a * |z i - y|)
    (hb : ∀ i z x y, (∀ j, |x j| ≤ B) → |y| ≤ B →
      |H (z, x) - H (z, update x i y)| ≤ b * |x i - y|) :
    MemLp H 2 (glmSignalLaw ι μ d) ∧ Var[H; glmSignalLaw ι μ d] ≤
      Fintype.card ι * (a ^ 2 + (a * |d| + b) ^ 2 * Var[id; μ]) := by
  obtain ⟨x₀, hx₀⟩ := hB.exists
  have hB0 : -B ≤ B := by linarith [(abs_nonneg x₀).trans hx₀]
  -- the coordinates of the signal, cut off at `B`
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ x, g x = projIcc (-B) B hB0 x := ⟨_, fun _ => rfl⟩
  have hgm : Measurable g := by
    rw [funext hg]
    exact (continuous_subtypeVal.comp continuous_projIcc).measurable
  have hgB (x : ℝ) : |g x| ≤ B := by
    rw [hg]
    exact abs_le.2 (projIcc (-B) B hB0 x).property
  have hgl (x y : ℝ) : |g x - g y| ≤ |x - y| := by
    simpa [hg, Subtype.dist_eq, Real.dist_eq] using (LipschitzWith.projIcc hB0).dist_le_mul x y
  have hgi {x : ℝ} (hx : |x| ≤ B) : g x = x := by rw [hg, projIcc_of_mem hB0 (abs_le.1 hx)]
  have key := memLp_and_variance_comp_add_mul_le (ι := ι) (μ := μ) (.of_bound (by fun_prop) B hB)
    hgm hgB hgl hH hb0 d ha hb
  have hT := measurePreserving_glmSignalLaw (ι := ι) (μ := μ) d
  -- the cut-off does not change `H` almost everywhere
  have hx : ∀ᵐ p ∂(Measure.pi fun _ : ι => gaussianReal 0 1).prod (Measure.pi fun _ : ι => μ),
      ∀ i, |p.2 i| ≤ B :=
    Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.2 fun i =>
      (measurePreserving_eval (fun _ : ι => μ) i).quasiMeasurePreserving.ae hB)
  have hae : (fun p : (ι → ℝ) × (ι → ℝ) => H (fun i => p.1 i + d * g (p.2 i), fun i => g (p.2 i)))
      =ᵐ[(Measure.pi fun _ : ι => gaussianReal 0 1).prod (Measure.pi fun _ : ι => μ)]
      H ∘ fun p => (fun i => p.1 i + d * p.2 i, p.2) :=
    hx.mono fun p hp => by simp only [hgi (hp _), comp_apply]
  rw [← hT.map_eq, memLp_map_measure_iff hH.aestronglyMeasurable hT.measurable.aemeasurable,
    variance_map hH.aemeasurable hT.measurable.aemeasurable]
  exact ⟨(memLp_congr_ae hae).1 key.1, (variance_congr hae).symm.trans_le key.2⟩

variable {κ Y : Type*} [Fintype κ] [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν]
  {f : Y → ℝ → ℝ} {C m M : Y → ℝ}

local notation "β[" ι "," ν "]" => Measure.prod
  (Measure.prod (Measure.pi fun _ : ι => gaussianReal 0 1) (gaussianReal 0 1))
  (Measure.prod (gaussianReal 0 1) ν)

local notation "q[" f "," φ "," c "," σ "," x "]" =>
  fun t : ((ι → ℝ) × ℝ) × (ℝ × Y) => ENNReal.ofReal
  (f (Prod.snd (Prod.snd t)) (∑ i, φ * Prod.fst (Prod.fst t) i * x i + c * Prod.snd (Prod.fst t) +
    σ * Prod.fst (Prod.snd t)))

omit [MeasurableSpace Y] in
/-- **Changing one coordinate of the side channel** from `z i` to `y` changes the log-partition
function by at most `|d| * B * |z i - y|`. -/
theorem abs_log_glmPartition_update_sideChannel_sub_le [DecidableEq ι] (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (hfc : ∀ y, Continuous (f y)) (hm : ∀ y, 0 < m y)
    (hf : ∀ y s, f y s ∈ Icc (m y) (M y)) (φ c d σ : ℝ) (b : κ → ((ι → ℝ) × ℝ) × (ℝ × Y))
    (z : ι → ℝ) (i : ι) (y : ℝ) :
    |log (glmPartition μ (glmProductLikelihood f fun k => (b k).2.2) (glmParam φ c d σ
        (Sum.elim (fun p : κ × ι => (b p.1).1.1 p.2) (Sum.elim (fun k => (b k).1.2) z)))) -
      log (glmPartition μ (glmProductLikelihood f fun k => (b k).2.2) (glmParam φ c d σ
        (Sum.elim (fun p : κ × ι => (b p.1).1.1 p.2)
          (Sum.elim (fun k => (b k).1.2) (update z i y)))))| ≤ |d| * B * |z i - y| := by
  have hf0 (y : Y) (s : ℝ) : 0 < f y s := (hm y).trans_le (hf y s).1
  have hi (z : ι → ℝ) := integrable_comp_glmStatistic (μ := μ)
    (h := glmProductLikelihood f fun k => (b k).2.2) hB
    (by simp only [funext (glmProductLikelihood_def f _)]; fun_prop)
    (Finset.prod_nonneg fun k _ => (hm (b k).2.2).le)
    (Finset.prod_nonneg fun k _ => (hm (b k).2.2).le.trans ((hf _ 0).1.trans (hf _ 0).2))
    (glmProductLikelihood_mem_Icc hm hf _) (glmParam φ c d σ
      (Sum.elim (fun p : κ × ι => (b p.1).1.1 p.2) (Sum.elim (fun k => (b k).1.2) z)))
  simp only [glmProductLikelihood_blocks_eq hf0] at hi
  rw [glmPartition_blocks_eq hf0, glmPartition_blocks_eq hf0]
  refine abs_log_integral_exp_sub_le (hi z) (hi _) ?_
  filter_upwards [ae_forall_abs_eval_fst_le hB] with ξ hξ
  have h : ∑ k, (d * z k * ξ.1 k - d * update z i y k * ξ.1 k) = d * (z i - y) * ξ.1 i :=
    (Finset.sum_eq_single i (fun k _ hk => by rw [update_of_ne hk, sub_self]) (by simp)).trans
      (by rw [update_self]; ring)
  rw [Finset.sum_sub_distrib] at h
  calc _ = |d * (z i - y) * ξ.1 i| := by
        rw [← h]
        congr 1
        ring
    _ = |d| * |ξ.1 i| * |z i - y| := by rw [abs_mul, abs_mul, mul_right_comm]
    _ ≤ |d| * B * |z i - y| := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hξ i) (abs_nonneg d)) (abs_nonneg _)

omit [SigmaFinite ν] in
/-- The log-partition function is measurable in the Gaussian parameters and the observations. -/
theorem measurable_log_glmPartition (hfm : Measurable (Function.uncurry f)) (φ c d σ : ℝ) :
    Measurable fun p : ((κ × ι) ⊕ κ ⊕ ι → ℝ) × (κ → Y) =>
      log (glmPartition μ (glmProductLikelihood f p.2) (glmParam φ c d σ p.1)) := by
  have h1 : Measurable fun p : (((κ × ι) ⊕ κ ⊕ ι → ℝ) × (κ → Y)) × ((ι → ℝ) × (κ → ℝ)) =>
      ((p.1.1, p.2), p.1.2) := by fun_prop
  simp only [glmPartition_def]
  exact ((measurable_glmProductLikelihood_glmStatistic hfm φ c d σ).comp
    h1).stronglyMeasurable.integral_prod_right'.measurable.log

omit [SigmaFinite ν] in
/-- The log-partition function is measurable in the side channel and the blocks. -/
private theorem measurable_log_glmPartition_blocks (hfm : Measurable (Function.uncurry f))
    (φ c d σ : ℝ) :
    Measurable fun p : ((ι → ℝ) × (ι → ℝ)) × (κ → ((ι → ℝ) × ℝ) × (ℝ × Y)) =>
      log (glmPartition μ (glmProductLikelihood f fun k => (p.2 k).2.2) (glmParam φ c d σ
        (Sum.elim (fun q : κ × ι => (p.2 q.1).1.1 q.2)
          (Sum.elim (fun k => (p.2 k).1.2) p.1.1)))) :=
  (measurable_log_glmPartition hfm φ c d σ).comp ((Measurable.of_eval (by
    rintro (q | k | i) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop)).prodMk
      (by fun_prop : Measurable fun p : ((ι → ℝ) × (ι → ℝ)) ×
        (κ → ((ι → ℝ) × ℝ) × (ℝ × Y)) => fun k => (p.2 k).2.2))

/-- The bound of the variance for the law of the signal, the side channel and the blocks. -/
private theorem memLp_and_variance_log_glmPartition_compProd_le (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (hfm : Measurable (Function.uncurry f)) (hmm : Measurable m) (hMm : Measurable M)
    (H : ∀ y, HasLogBoundedDerivs (f y) (C y)) (hm : ∀ y, 0 < m y)
    (hf : ∀ y s, f y s ∈ Icc (m y) (M y)) (h1 : ∀ s, ∫ y, f y s ∂ν = 1)
    (hi2 : Integrable (fun y => M y * (|log (m y)| + |log (M y)|) ^ 2) ν)
    (hi0 : Integrable (fun y => M y * (|log (m y)| + |log (M y)|)) ν)
    (hi : Integrable (fun y => C y * M y * (|log (m y)| + |log (M y)| + C y)) ν) (φ c d σ : ℝ)
    {η : Kernel ((ι → ℝ) × (ι → ℝ)) (κ → ((ι → ℝ) × ℝ) × (ℝ × Y))}
    (hη : ∀ r, η r = Measure.pi fun _ => β[ι,ν].withDensity q[f,φ,c,σ,r.2]) :
    MemLp (fun p : ((ι → ℝ) × (ι → ℝ)) × (κ → ((ι → ℝ) × ℝ) × (ℝ × Y)) =>
      log (glmPartition μ (glmProductLikelihood f fun k => (p.2 k).2.2) (glmParam φ c d σ
        (Sum.elim (fun q : κ × ι => (p.2 q.1).1.1 q.2)
          (Sum.elim (fun k => (p.2 k).1.2) p.1.1))))) 2 (glmSignalLaw ι μ d ⊗ₘ η) ∧
    Var[fun p : ((ι → ℝ) × (ι → ℝ)) × (κ → ((ι → ℝ) × ℝ) × (ℝ × Y)) =>
      log (glmPartition μ (glmProductLikelihood f fun k => (p.2 k).2.2) (glmParam φ c d σ
        (Sum.elim (fun q : κ × ι => (p.2 q.1).1.1 q.2)
          (Sum.elim (fun k => (p.2 k).1.2) p.1.1)))); glmSignalLaw ι μ d ⊗ₘ η] ≤
      Fintype.card κ * ∫ y, M y * (|log (m y)| + |log (M y)|) ^ 2 ∂ν +
      Fintype.card ι * ((|d| * B) ^ 2 + (|d| * B * |d| + Fintype.card κ * (φ ^ 2 * B *
        ∫ y, C y * M y * (|log (m y)| + |log (M y)| + C y) ∂ν)) ^ 2 * Var[id; μ]) := by
  classical
  have hf0 (y : Y) (s : ℝ) : 0 ≤ f y s := (hm y).le.trans (hf y s).1
  have hP (r : (ι → ℝ) × (ι → ℝ)) := isProbabilityMeasure_glmBlock hfm hf0 h1 φ c σ r.2
  have hηM : IsMarkovKernel η := ⟨fun r => by rw [hη]; infer_instance⟩
  have hS := isProbabilityMeasure_glmSignalLaw (ι := ι) (μ := μ) d
  obtain ⟨x₀, hx₀⟩ := hB.exists
  have hB0 : 0 ≤ B := (abs_nonneg x₀).trans hx₀
  have hJ : 0 ≤ ∫ y, C y * M y * (|log (m y)| + |log (M y)| + C y) ∂ν :=
    integral_nonneg fun y => mul_nonneg (mul_nonneg (H y).nonneg ((hf0 y 0).trans (hf y 0).2))
      (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (H y).nonneg)
  obtain ⟨G, hG⟩ : ∃ G : (ι → ℝ) → (κ → ((ι → ℝ) × ℝ) × (ℝ × Y)) → ℝ, ∀ z b, G z b =
      log (glmPartition μ (glmProductLikelihood f fun k => (b k).2.2) (glmParam φ c d σ
        (Sum.elim (fun q : κ × ι => (b q.1).1.1 q.2) (Sum.elim (fun k => (b k).1.2) z)))) :=
    ⟨_, fun _ _ => rfl⟩
  have hv (r : (ι → ℝ) × (ι → ℝ)) := memLp_and_variance_log_glmPartition_signal_le (κ := κ)
    hB hfm hmm hMm hm hf h1 hi2 φ c d σ r.2 r.1
  have hs (x z : ι → ℝ) (i : ι) (a : ℝ) (h₁ : |x i| ≤ B) (h₂ : |a| ≤ B) :=
    abs_integral_log_glmPartition_update_sub_le (κ := κ) hB hfm hmm hMm H hm hf h1 hi2 hi0 hi
      φ c d σ x z i h₁ h₂
  have hz := abs_log_glmPartition_update_sideChannel_sub_le (κ := κ) (ι := ι) hB
    (fun y => (H y).contDiff.continuous) hm hf φ c d σ
  have hGm : Measurable fun p : ((ι → ℝ) × (ι → ℝ)) × (κ → ((ι → ℝ) × ℝ) × (ℝ × Y)) =>
      G p.1.1 p.2 := by
    simp only [hG]
    exact measurable_log_glmPartition_blocks hfm φ c d σ
  simp only [← hG, ← hη, update_eq_self] at hv hs hz ⊢
  clear hG
  have key := memLp_and_variance_glmSignalLaw_le (ι := ι) hB
    (H := fun r => ∫ b, G r.1 b ∂η r)
      (StronglyMeasurable.integral_kernel_prod_right' hGm.stronglyMeasurable).measurable
    (a := |d| * B) (b := Fintype.card κ * (φ ^ 2 * B *
        ∫ y, C y * M y * (|log (m y)| + |log (M y)| + C y) ∂ν)) (by positivity) d
    (fun i z x y => by
      have h2 : ∫ b, G z b ∂η (z, x) - ∫ b, G (update z i y) b ∂η (update z i y, x) =
          ∫ b, (G z b - G (update z i y) b) ∂η (z, x) := by
        rw [integral_sub ((hv (z, x)).1.integrable one_le_two)
          ((hη (update z i y, x)).trans (hη (z, x)).symm ▸
            (hv (update z i y, x)).1.integrable one_le_two),
          (hη (update z i y, x)).trans (hη (z, x)).symm]
      rw [h2, ← Real.norm_eq_abs]
      exact norm_integral_le_of_ae_norm_le (.of_forall fun b => hz b z i y))
    (fun i z x y hx hy => by
      have h2 := hs x z i y (hx i) hy
      rw [← hη (z, x), ← hη (z, update x i y), abs_sub_comm, abs_sub_comm y] at h2
      exact h2.trans_eq (by ring))
  have hL : MemLp (fun p : ((ι → ℝ) × (ι → ℝ)) × (κ → ((ι → ℝ) × ℝ) × (ℝ × Y)) =>
      G p.1.1 p.2) 2 (glmSignalLaw ι μ d ⊗ₘ η) :=
    memLp_two_compProd_of_ae_variance_le hGm.aestronglyMeasurable (.of_forall hv) key.1
  exact ⟨hL, (variance_compProd_le_add_of_ae_variance_le hL
    (.of_forall fun r => (hv r).2)).trans (add_le_add_right key.2 _)⟩

/-- **The variance of the log-partition function of a generalized linear model.** The density of the
channel is between `m` and `M`, its first two derivatives are at most `C * f`, and the coordinates
of the signal are at most `B` in absolute value. Under the joint law of the model, the log-partition
function is square integrable. Its variance is at most the number of observations times
`∫ M * (|log m| + |log M|) ^ 2` plus the number of coordinates times
`(|d| * B) ^ 2 + (d ^ 2 * B + |κ| * φ ^ 2 * B * ∫ C * M * (|log m| + |log M| + C)) ^ 2 * Var μ`. -/
theorem memLp_and_variance_log_glmPartition_le (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (hfm : Measurable (Function.uncurry f)) (hmm : Measurable m) (hMm : Measurable M)
    (H : ∀ y, HasLogBoundedDerivs (f y) (C y)) (hm : ∀ y, 0 < m y)
    (hf : ∀ y s, f y s ∈ Icc (m y) (M y)) (h1 : ∀ s, ∫ y, f y s ∂ν = 1)
    (hi2 : Integrable (fun y => M y * (|log (m y)| + |log (M y)|) ^ 2) ν)
    (hi0 : Integrable (fun y => M y * (|log (m y)| + |log (M y)|)) ν)
    (hi : Integrable (fun y => C y * M y * (|log (m y)| + |log (M y)| + C y)) ν) (φ c d σ : ℝ) :
    MemLp (fun z : (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y) =>
      log (glmPartition μ (glmProductLikelihood f z.2) (glmParam φ c d σ z.1.1))) 2
      (glmJointLaw ν f μ φ c d σ) ∧
    Var[fun z : (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y) =>
      log (glmPartition μ (glmProductLikelihood f z.2) (glmParam φ c d σ z.1.1));
      glmJointLaw ν f μ φ c d σ] ≤
      Fintype.card κ * ∫ y, M y * (|log (m y)| + |log (M y)|) ^ 2 ∂ν +
      Fintype.card ι * ((|d| * B) ^ 2 + (|d| * B * |d| + Fintype.card κ * (φ ^ 2 * B *
        ∫ y, C y * M y * (|log (m y)| + |log (M y)| + C y) ∂ν)) ^ 2 * Var[id; μ]) := by
  have hf0 (y : Y) (s : ℝ) : 0 ≤ f y s := (hm y).le.trans (hf y s).1
  have hP (r : (ι → ℝ) × (ι → ℝ)) := isProbabilityMeasure_glmBlock hfm hf0 h1 φ c σ r.2
  have hβ : SigmaFinite β[ι,ν] := inferInstance
  obtain ⟨η, hη⟩ : ∃ η : Kernel ((ι → ℝ) × (ι → ℝ)) (κ → ((ι → ℝ) × ℝ) × (ℝ × Y)),
      ∀ r, η r = Measure.pi fun _ => β[ι,ν].withDensity q[f,φ,c,σ,r.2] := by
    have hq := measurable_blockDensity (ι := ι) hfm φ c σ
    generalize β[ι,ν] = ρ at hβ hP ⊢
    have hs (_ : κ) (r : (ι → ℝ) × (ι → ℝ)) : SigmaFinite (ρ.withDensity q[f,φ,c,σ,r.2]) := by
      have := hP r
      infer_instance
    exact exists_kernel_pi_withDensity (fun _ => ρ) fun _ => hq
  have hηM : IsMarkovKernel η := ⟨fun r => by rw [hη]; infer_instance⟩
  have hT := measurePreserving_glmBlocks (μ := μ) hfm hf0 h1 φ c d σ hη
  have key := memLp_and_variance_log_glmPartition_compProd_le hB hfm hmm hMm H hm hf h1 hi2 hi0 hi
    φ c d σ hη
  obtain ⟨L, hL⟩ : ∃ L : ((κ × ι) ⊕ κ ⊕ ι → ℝ) × (κ → Y) → ℝ, ∀ p, L p =
      log (glmPartition μ (glmProductLikelihood f p.2) (glmParam φ c d σ p.1)) := ⟨_, fun _ => rfl⟩
  have hLm : Measurable L := by
    rw [funext hL]
    exact measurable_log_glmPartition hfm φ c d σ
  have hk (g : (κ × ι) ⊕ κ ⊕ ι → ℝ) (y : κ → Y) := (hL (g, y)).symm
  simp only [hk] at key ⊢
  clear hk hL
  have hF : Measurable fun z : (((κ × ι) ⊕ κ ⊕ ι → ℝ) × ((ι → ℝ) × (κ → ℝ))) × (κ → Y) =>
      L (z.1.1, z.2) := hLm.comp (by fun_prop)
  rw [← hT.map_eq, memLp_map_measure_iff hF.aestronglyMeasurable hT.measurable.aemeasurable,
    variance_map hF.aemeasurable hT.measurable.aemeasurable]
  exact key

end ProbabilityTheory

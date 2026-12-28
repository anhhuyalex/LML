/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.SplitDifference
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogSumExpConcentration
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.LogSumExp
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted

/-!
# The free energies of the level sets of a statistic

Let `g` be a Gaussian field on a finite set `S` and `f : S → κ` a statistic with few values, such as
the overlap of two spin configurations. The free energy of the whole set is, up to an error of the
order `log |κ|`, the largest free energy of a level set of `f`. So a bound for the free energy of
every level set, with a gain `b k` on the level `k`, controls the Gibbs average of `b ∘ f`.

## Main declarations

* `ProbabilityTheory.integral_log_sum_exp_add_comp_le_of_forall_level`: the mean free energy with
  the reward `b ∘ f`.
* `ProbabilityTheory.integral_integral_tilted_le_integral_log_sum_exp_sub`: the mean Gibbs average
  of a random reward is at most the increase of the mean free energy, for every random energy.
* `ProbabilityTheory.integral_tilted_real_setOf_le_le_exp`: an exponential bound for the mean Gibbs
  probability that a reward is large.
* `ProbabilityTheory.integral_integral_tilted_comp_le_of_forall_level`: the mean Gibbs average of
  `b ∘ f`.
* `ProbabilityTheory.integrable_real_pi_count_tilted`: the Gibbs probability of a set of replicas is
  integrable in the disorder;
  `ProbabilityTheory.integral_real_pi_count_tilted_le_one`: its mean is at most `1`.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- The Gibbs probability of a set of replicas of a finite system is integrable in the disorder. -/
theorem integrable_real_pi_count_tilted {Ω α R : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [Finite α] [Nonempty α] [Fintype R] [MeasurableSpace α]
    [MeasurableSingletonClass α] {f : Ω → α → ℝ} (hf : ∀ a, Measurable fun ω => f ω a)
    (s : Set (R → α)) :
    Integrable (fun ω => (Measure.pi fun _ : R => Measure.count.tilted (f ω)).real s) μ := by
  have key := integrable_integral_pi_count_tilted_of_bound (μ := μ) (R := R) f hf
    (fun _ => s.indicator 1) (fun _ => measurable_const) 1 fun _ σ => by
      by_cases h : σ ∈ s <;> simp [h]
  simpa only [integral_indicator_one (Set.toFinite s).measurableSet] using key

/-- The mean Gibbs probability of a set of replicas is at most `1`. -/
theorem integral_real_pi_count_tilted_le_one {Ω α R : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Finite α] [Nonempty α] [Fintype R] [MeasurableSpace α]
    [MeasurableSingletonClass α] {f : Ω → α → ℝ} (s : Set (R → α)) :
    ∫ ω, (Measure.pi fun _ : R => Measure.count.tilted (f ω)).real s ∂μ ≤ 1 := by
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg)
    (integrable_const (1 : ℝ)) (ae_of_all _ fun ω => ?_)).trans_eq (by simp)
  have (_ : R) := isProbabilityMeasure_tilted (μ := (Measure.count : Measure α)) (f := f ω)
    .of_finite
  exact measureReal_le_one

variable {Ω S κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Fintype S] [Nonempty S]
  [Fintype κ] {g : S → Ω → ℝ} {v B θ : ℝ}

/-- **A reward which depends only on a statistic costs the logarithm of the number of levels.**
Let `g` be a Gaussian field on a finite set `S`, with second moments at most `v`, let `d` be a
deterministic energy, and let `f : S → κ` be a statistic. Suppose that on every level set of `f` the
mean free energy plus the reward `b k` is at most `B`. Then, for `0 < θ ≤ 1`,
`𝔼 log ∑ₛ exp (g(s) + d(s) + b (f s)) ≤ B + log |κ| / θ + v θ`.

The proof uses that the free energy of each level set is sub-Gaussian with variance proxy `v`. -/
theorem integral_log_sum_exp_add_comp_le_of_forall_level [DecidableEq κ]
    (hg : HasGaussianLaw (fun ω s => g s ω) P) (hv : ∀ s, ∫ ω, g s ω ^ 2 ∂P ≤ v) (d : S → ℝ)
    (f : S → κ) (b : κ → ℝ)
    (hB : ∀ k ∈ Set.range f, ∫ ω, Real.log (∑ s with f s = k, Real.exp (g s ω + d s)) ∂P + b k ≤ B)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∫ ω, Real.log (∑ s, Real.exp (g s ω + d s + b (f s))) ∂P ≤
      B + Real.log (Fintype.card κ) / θ + v * θ := by
  have hP := hg.isProbabilityMeasure
  have hv0 : 0 ≤ v := (integral_nonneg fun _ => sq_nonneg _).trans (hv (Classical.arbitrary S))
  have hne (k : Set.range f) : Nonempty {s // f s = k} := by
    obtain ⟨_, s, rfl⟩ := k; exact ⟨s, rfl⟩
  let Y : Set.range f → Ω → ℝ := fun k ω =>
    Real.log (∑ s : {s // f s = k}, Real.exp (g s ω + (d s + b k)))
  have hlaw (k : Set.range f) : HasGaussianLaw (fun ω (s : {s // f s = k}) => g s ω) P :=
    hg.map_fun (ContinuousLinearMap.pi fun s : {s // f s = k} =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) s)
  have hi (k : Set.range f) :
      Integrable (fun ω => Real.log (∑ s : {s // f s = k}, Real.exp (g s ω + d s))) P :=
    integrable_log_sum_exp fun s => ((hlaw k).eval s).integrable.add (integrable_const _)
  have hYeq (k : Set.range f) (ω : Ω) : Y k ω =
      Real.log (∑ s : {s // f s = k}, Real.exp (g s ω + d s)) + b k := by
    simp only [Y, ← add_assoc, Real.exp_add _ (b k), ← Finset.sum_mul]
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have hmean (k : Set.range f) : ∫ ω, Y k ω ∂P ≤ B := by
    simp only [hYeq]
    rw [integral_add (hi k) (integrable_const _), integral_const, probReal_univ, one_smul]
    refine le_trans (le_of_eq ?_) (hB k k.property)
    congr 2 with ω
    exact congrArg _ (Finset.sum_subtype _ (by simp) fun s => Real.exp (g s ω + d s)).symm
  have : Nonempty (Set.range f) := ⟨⟨_, Classical.arbitrary S, rfl⟩⟩
  have key := integral_log_sum_exp_le_of_hasSubgaussianMGF_sub_integral (P := P) (Y := Y)
    (fun k => hasSubgaussianMGF_log_sum_exp (hlaw k) (fun s => hv s) _) hmean hθ hθ1
  have hsum (ω : Ω) : ∑ k, Real.exp (Y k ω) = ∑ s, Real.exp (g s ω + d s + b (f s)) := by
    rw [← Fintype.sum_fiberwise (Set.rangeFactorization f)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.exp_log (by positivity)]
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun s => by
      simp [Set.rangeFactorization, Subtype.ext_iff]) _ _ fun s => ?_
    obtain ⟨s, hs⟩ := s
    simp only [Equiv.subtypeEquivRight_apply_coe, hs, add_assoc]
  simp only [hsum] at key
  refine key.trans ?_
  rw [add_assoc]
  have hcard : (Fintype.card (Set.range f) : ℝ) ≤ Fintype.card κ :=
    Nat.cast_le.2 (Fintype.card_subtype_le _)
  have h1 := Real.log_le_log (Nat.cast_pos.2 Fintype.card_pos) hcard
  have h2 := div_le_div_of_nonneg_right h1 hθ.le
  push_cast [Real.coe_toNNReal v hv0]
  linarith

/-- **Gibbs averages and a reward in the free energy.** Let `E s` and `b s` be random energies on a
finite set. The mean Gibbs average of `b` in the system with the energy `E` is at most the increase
of the mean free energy when `b` is added to the energy. This is Jensen's inequality. No
distributional assumption is needed, and `P` need not be finite. -/
theorem integral_integral_tilted_le_integral_log_sum_exp_sub [MeasurableSpace S]
    [MeasurableSingletonClass S] {E b : Ω → S → ℝ} (hE : ∀ s, AEMeasurable (fun ω => E ω s) P)
    (hZ : Integrable (fun ω => Real.log (∑ s, Real.exp (E ω s))) P)
    (hb : ∀ s, Integrable (fun ω => b ω s) P) :
    ∫ ω, ∫ s, b ω s ∂Measure.count.tilted (E ω) ∂P ≤
      ∫ ω, Real.log (∑ s, Real.exp (E ω s + b ω s)) ∂P -
        ∫ ω, Real.log (∑ s, Real.exp (E ω s)) ∂P := by
  have i1 := integrable_log_sum_exp_add_of_integrable hE hZ hb
  rw [← integral_sub i1 hZ]
  refine integral_mono_ae ?_ (i1.sub hZ) (.of_forall fun ω => ?_)
  · have hm (s : S) : AEMeasurable (fun ω => Real.exp (E ω s)) P := (hE s).exp
    refine (integrable_finsetSum Finset.univ fun s _ => (hb s).abs).mono' ?_
      (.of_forall fun ω => ?_)
    · simp only [integral_count_tilted_smul, smul_eq_mul]
      exact (Finset.aemeasurable_fun_sum _ fun s _ => ((hm s).div
        (Finset.aemeasurable_fun_sum _ fun s _ => hm s)).mul
          (hb s).aemeasurable).aestronglyMeasurable
    · have := isProbabilityMeasure_tilted (μ := (Measure.count : Measure S)) (f := E ω) .of_finite
      simpa using norm_integral_le_of_norm_le_const (μ := (Measure.count : Measure S).tilted (E ω))
        (f := b ω) (C := ∑ s, |b ω s|) (.of_forall fun s =>
          Finset.single_le_sum (f := fun s => |b ω s|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ s))
  · simpa only [integral_count] using
      integral_tilted_le_log_integral_exp_add_sub_log_integral_exp (μ := Measure.count)
        (e := E ω) (a := b ω) .of_finite .of_finite .of_finite

/-- **Exponential bounds for Gibbs probabilities.** Let `g` be a Gaussian field on a finite set with
second moments at most `v`, let `d` be a deterministic energy, and let `b` be any function. If the
reward `b` increases the mean free energy by at most `Δ`, then for `0 ≤ l ≤ 1`
`𝔼 ⟨1{b ≥ x}⟩ ≤ exp (- l (x - Δ) + 4 v l²)`.

A probability is at most every power `l ≤ 1` of the bound of Markov's inequality. This bound is the
exponential of a difference of two free energies, and both are sub-Gaussian with the parameter
`2 v`. So no bound for the number of values of `b` is needed. -/
theorem integral_tilted_real_setOf_le_le_exp [MeasurableSpace S] [MeasurableSingletonClass S]
    (hg : HasGaussianLaw (fun ω s => g s ω) P) (hv : ∀ s, ∫ ω, g s ω ^ 2 ∂P ≤ v) (d b : S → ℝ)
    {Δ : ℝ} (hΔ : ∫ ω, Real.log (∑ s, Real.exp (g s ω + d s + b s)) ∂P -
      ∫ ω, Real.log (∑ s, Real.exp (g s ω + d s)) ∂P ≤ Δ) (x : ℝ) {l : ℝ} (hl : 0 ≤ l)
    (hl1 : l ≤ 1) :
    ∫ ω, (Measure.count.tilted fun s => g s ω + d s).real {s | x ≤ b s} ∂P ≤
      Real.exp (-(l * (x - Δ)) + 4 * v * l ^ 2) := by
  have hP := hg.isProbabilityMeasure
  have hv0 : 0 ≤ v := (integral_nonneg fun _ => sq_nonneg _).trans (hv (Classical.arbitrary S))
  set F : Ω → ℝ := fun ω => Real.log (∑ s, Real.exp (g s ω + (d s + b s))) with hF
  set G : Ω → ℝ := fun ω => Real.log (∑ s, Real.exp (g s ω + d s)) with hG
  have hsub := (hasSubgaussianMGF_log_sum_exp hg hv fun s => d s + b s).add
    (hasSubgaussianMGF_log_sum_exp hg hv d).neg
  have hc : (((NNReal.sqrt (2 * v.toNNReal) + NNReal.sqrt (2 * v.toNNReal)) ^ 2 : NNReal) : ℝ) =
      8 * v := by
    rw [← two_mul, mul_pow, NNReal.sq_sqrt]
    push_cast [Real.coe_toNNReal v hv0]
    ring
  have hmgf := hsub.mgf_le l
  rw [hc, mgf] at hmgf
  set m := ∫ ω, F ω ∂P - ∫ ω, G ω ∂P with hm
  have hΔ' : m ≤ Δ := by simpa only [hm, hF, hG, add_assoc] using hΔ
  have hpt (ω : Ω) : (Measure.count.tilted fun s => g s ω + d s).real {s | x ≤ b s} ≤
      Real.exp (-(l * (x - m))) * Real.exp (l * ((F ω - ∫ ω, F ω ∂P) + -(G ω - ∫ ω, G ω ∂P))) := by
    have := isProbabilityMeasure_tilted (μ := (Measure.count : Measure S))
      (f := fun s => g s ω + d s) .of_finite
    have h1 : (Measure.count.tilted fun s => g s ω + d s).real {s | x ≤ b s} ≤
        Real.exp (F ω - G ω - x) := by
      have h2 := mul_meas_ge_le_integral_of_nonneg (μ := Measure.count.tilted fun s => g s ω + d s)
        (f := fun s => Real.exp (b s)) (ae_of_all _ fun _ => (Real.exp_pos _).le) .of_finite
        (Real.exp x)
      simp only [Real.exp_le_exp] at h2
      have h3 : ∫ s, Real.exp (b s) ∂Measure.count.tilted (fun s => g s ω + d s) =
          Real.exp (F ω - G ω) := by
        rw [Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity),
          integral_exp_tilted]
        simp only [integral_count, Pi.add_apply, add_assoc]
      rw [h3] at h2
      rw [Real.exp_sub _ x, le_div_iff₀' (Real.exp_pos _)]
      exact h2
    rw [← Real.exp_add]
    have e : -(l * (x - m)) + l * ((F ω - ∫ ω, F ω ∂P) + -(G ω - ∫ ω, G ω ∂P)) =
        l * (F ω - G ω - x) := by rw [hm]; ring
    rw [e]
    rcases le_total 0 (F ω - G ω - x) with h | h
    · exact measureReal_le_one.trans (Real.one_le_exp (mul_nonneg hl h))
    · exact h1.trans (Real.exp_le_exp.2 (by nlinarith))
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg)
    ((hsub.integrable_exp_mul l).const_mul _) (ae_of_all _ hpt)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left hΔ' hl
  linarith

/-- **Gibbs averages from the free energies of level sets.** In the setting of
`ProbabilityTheory.integral_log_sum_exp_add_comp_le_of_forall_level`, the mean Gibbs average of the
reward is at most the gap between `B` and the mean free energy, up to the same error:
`𝔼 ⟨b ∘ f⟩ ≤ B - 𝔼 log ∑ₛ exp (g(s) + d(s)) + log |κ| / θ + v θ`.

With `b k = K (r k - q) ^ 2` this turns a free energy bound for each value `r k` of an overlap into
the concentration of the overlap at `q`. -/
theorem integral_integral_tilted_comp_le_of_forall_level [DecidableEq κ] [MeasurableSpace S]
    [MeasurableSingletonClass S]
    (hg : HasGaussianLaw (fun ω s => g s ω) P) (hv : ∀ s, ∫ ω, g s ω ^ 2 ∂P ≤ v) (d : S → ℝ)
    (f : S → κ) (b : κ → ℝ)
    (hB : ∀ k ∈ Set.range f, ∫ ω, Real.log (∑ s with f s = k, Real.exp (g s ω + d s)) ∂P + b k ≤ B)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∫ ω, ∫ s, b (f s) ∂Measure.count.tilted (fun s => g s ω + d s) ∂P ≤
      B - ∫ ω, Real.log (∑ s, Real.exp (g s ω + d s)) ∂P +
        Real.log (Fintype.card κ) / θ + v * θ := by
  have h1 := integral_log_sum_exp_add_comp_le_of_forall_level hg hv d f b hB hθ hθ1
  have hP := hg.isProbabilityMeasure
  have hE (s : S) : Integrable (fun ω => g s ω + d s) P :=
    (hg.eval s).integrable.add (integrable_const _)
  have h2 := integral_integral_tilted_le_integral_log_sum_exp_sub (fun s => (hE s).aemeasurable)
    (integrable_log_sum_exp hE) (b := fun _ s => b (f s)) fun s => integrable_const _
  linarith

end ProbabilityTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteTilted
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.SplitDifference
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianLogSumExpConcentration
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.LogSumExp

/-!
# The free energies of the level sets of a statistic

Let `g` be a Gaussian field on a finite set `S` and `f : S → κ` a statistic with few values, such as
the overlap of two spin configurations. The free energy of the whole set is, up to an error of the
order `log |κ|`, the largest free energy of a level set of `f`. So a bound for the free energy of
every level set, with a gain `b k` on the level `k`, controls the Gibbs average of `b ∘ f`.

## Main declarations

* `ProbabilityTheory.integral_log_sum_exp_add_comp_le_of_forall_level`: the mean free energy with
  the reward `b ∘ f`.
* `ProbabilityTheory.integral_integral_tilted_comp_le_of_forall_level`: the mean Gibbs average of
  `b ∘ f`.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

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
  classical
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
  have hP := hg.isProbabilityMeasure
  have h1 := integral_log_sum_exp_add_comp_le_of_forall_level hg hv d f b hB hθ hθ1
  have i1 : Integrable (fun ω => Real.log (∑ s, Real.exp (g s ω + d s + b (f s)))) P :=
    integrable_log_sum_exp fun s => ((hg.eval s).integrable.add (integrable_const _)).add
      (integrable_const _)
  have i2 : Integrable (fun ω => Real.log (∑ s, Real.exp (g s ω + d s))) P :=
    integrable_log_sum_exp fun s => (hg.eval s).integrable.add (integrable_const _)
  have h2 : ∫ ω, ∫ s, b (f s) ∂Measure.count.tilted (fun s => g s ω + d s) ∂P ≤
      ∫ ω, (Real.log (∑ s, Real.exp (g s ω + d s + b (f s))) -
        Real.log (∑ s, Real.exp (g s ω + d s))) ∂P := by
    refine integral_mono_ae ?_ (i1.sub i2) (.of_forall fun ω => ?_)
    · have hm (s : S) : AEMeasurable (fun ω => Real.exp (g s ω + d s)) P :=
        ((hg.eval s).aemeasurable.add_const _).exp
      refine .of_bound (C := ∑ s, |b (f s)|) ?_ (.of_forall fun ω => ?_)
      · simp only [integral_count_tilted_smul, smul_eq_mul]
        exact (Finset.aemeasurable_fun_sum _ fun s _ => ((hm s).div
          (Finset.aemeasurable_fun_sum _ fun s _ => hm s)).mul_const _).aestronglyMeasurable
      · have := isProbabilityMeasure_tilted (μ := (Measure.count : Measure S))
          (f := fun s => g s ω + d s) .of_finite
        simpa using norm_integral_le_of_norm_le_const
          (μ := (Measure.count : Measure S).tilted fun s => g s ω + d s)
          (f := fun s => b (f s)) (C := ∑ s, |b (f s)|) (.of_forall fun s =>
            Finset.single_le_sum (f := fun s => |b (f s)|) (fun _ _ => abs_nonneg _)
              (Finset.mem_univ s))
    · simpa only [integral_count] using
        integral_tilted_le_log_integral_exp_add_sub_log_integral_exp (μ := Measure.count)
          (e := fun s => g s ω + d s) (a := fun s => b (f s)) .of_finite .of_finite .of_finite
  rw [integral_sub i1 i2] at h2
  linarith

end ProbabilityTheory

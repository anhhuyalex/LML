/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannel
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pratt
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedAverageContinuity
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SignalChannel

/-!
# Posterior averages of integrable functions in a separable Gaussian channel

The observations are `Y_k = a_k u_k(ξ) + z_k`, with a signal `ξ ∼ ν` and independent standard
Gaussian noise. For a given observation the likelihood is bounded in the signal, whatever the
features `u_k` are. So a function `g` of the signal that is integrable for the prior is integrable
for every posterior law, and the facts below need no bound of the features.

If `g` is square-integrable, then the second moment of its posterior average `⟨g⟩` is a continuous
function of the strengths, of the features and of `g`. The proof is Pratt's lemma with the
dominating functions `⟨g²⟩`, whose means are `E g²` by the Nishimori identity.

## Main results

* `ProbabilityTheory.integrable_separablePosterior_of_integrable`: integrability for the posterior.
* `ProbabilityTheory.integrable_and_integral_integral_separablePosterior`: the mean of a posterior
  average is the mean for the prior.
* `ProbabilityTheory.memLp_two_integral_separablePosterior`: the posterior average of a
  square-integrable function is square-integrable.
* `ProbabilityTheory.tendsto_integral_sq_integral_separablePosterior`: convergence of the second
  moments of posterior averages.

## References

* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Chapter 7, for the Nishimori
  identity.
* J. W. Pratt, *On interchanging limits and integrals*, Ann. Math. Statist. 31 (1960).
-/

public section

open MeasureTheory Real Filter
open scoped Topology

namespace ProbabilityTheory

/-- The log-likelihood of a Gaussian channel is at most half the squared norm of the observation. -/
theorem sum_mul_sub_sq_div_two_le {K : Type*} (s : Finset K) (y w : K → ℝ) :
    ∑ k ∈ s, (y k * w k - w k ^ 2 / 2) ≤ ∑ k ∈ s, y k ^ 2 / 2 :=
  Finset.sum_le_sum fun k _ => by linarith only [sq_nonneg (y k - w k)]

variable {α K : Type*} [MeasurableSpace α] [Fintype K] {ν : Measure α} {u : K → α → ℝ} {g : α → ℝ}

/-- A function that is integrable for the prior is integrable for every posterior law of a separable
channel. -/
theorem integrable_separablePosterior_of_integrable [IsFiniteMeasure ν]
    (hu : ∀ k, Measurable (u k)) (hg : Integrable g ν) (a : K → ℝ) (ξ : α) (z : K → ℝ) :
    Integrable g (separablePosterior ν a u ξ z) := by
  have hm : Measurable fun x =>
      ∑ k, ((a k * u k ξ + z k) * (a k * u k x) - (a k * u k x) ^ 2 / 2) := by fun_prop
  have hb (x : α) : ‖exp (∑ k, ((a k * u k ξ + z k) * (a k * u k x) - (a k * u k x) ^ 2 / 2))‖ ≤
      exp (∑ k, (a k * u k ξ + z k) ^ 2 / 2) := by
    rw [norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.2 (sum_mul_sub_sq_div_two_le _ _ _)
  rw [separablePosterior_def]
  exact (integrable_tilted_iff (.of_bound hm.exp.aestronglyMeasurable _ (ae_of_all _ hb)) _).2
    (hg.bdd_smul _ hm.exp.aestronglyMeasurable (ae_of_all _ hb))

variable [IsProbabilityMeasure ν]

/-- The square of the posterior average of a square-integrable function `g` is at most the posterior
average of `g²`. -/
theorem sq_integral_separablePosterior_le (hu : ∀ k, Measurable (u k)) (hg : MemLp g 2 ν)
    (a : K → ℝ) (ξ : α) (z : K → ℝ) :
    (∫ x, g x ∂separablePosterior ν a u ξ z) ^ 2 ≤ ∫ x, g x ^ 2 ∂separablePosterior ν a u ξ z :=
  have := isProbabilityMeasure_separablePosterior (ν := ν) hu a ξ z
  sq_integral_le_integral_sq (integrable_separablePosterior_of_integrable hu hg.integrable_sq a ξ z)

section Nishimori

variable [StandardBorelSpace α] [Nonempty α]

/-- **The mean of a posterior average is the mean for the prior**, for a function `g` that is
integrable for the prior. -/
theorem integrable_and_integral_integral_separablePosterior (hu : ∀ k, Measurable (u k))
    (hgm : Measurable g) (hg : Integrable g ν) (a : K → ℝ) :
    Integrable (fun p : α × (K → ℝ) => ∫ x, g x ∂separablePosterior ν a u p.1 p.2)
        (ν.prod (Measure.pi fun _ : K => gaussianReal 0 1)) ∧
      ∫ p, (∫ x, g x ∂separablePosterior ν a u p.1 p.2)
        ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1) = ∫ x, g x ∂ν := by
  have h := integrable_and_integral_tilted_gaussianSignal_eq (ν := ν)
    (measurable_separableSignal hu a) (F := fun x _ => g x) (hgm.comp measurable_fst)
    (hg.comp_fst _)
  refine ⟨h.1, h.2.symm.trans ?_⟩
  rw [integral_fun_fst, probReal_univ, one_smul]

/-- **The posterior average of a square-integrable function is square-integrable.** -/
theorem memLp_two_integral_separablePosterior (hu : ∀ k, Measurable (u k)) (hgm : Measurable g)
    (hg : MemLp g 2 ν) (a : K → ℝ) :
    MemLp (fun p : α × (K → ℝ) => ∫ x, g x ∂separablePosterior ν a u p.1 p.2) 2
      (ν.prod (Measure.pi fun _ : K => gaussianReal 0 1)) := by
  have hm : Measurable fun p : α × (K → ℝ) => ∫ x, g x ∂separablePosterior ν a u p.1 p.2 :=
    measurable_integral_separablePosterior_joint hu a (G := fun _ x => g x)
      (hgm.comp measurable_snd)
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
    ((integrable_and_integral_integral_separablePosterior hu (hgm.pow_const 2)
      hg.integrable_sq a).1.mono' (hm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun p => ?_))
  rw [norm_of_nonneg (sq_nonneg _)]
  exact sq_integral_separablePosterior_le hu hg a p.1 p.2

end Nishimori

section Continuity

variable {T : Type*} {l : Filter T} [l.IsCountablyGenerated] {a : T → K → ℝ} {a₀ : K → ℝ}
  {v : T → K → α → ℝ} {f : T → α → ℝ}

/-- **Convergence of posterior averages** for a fixed signal `ξ` and a fixed noise `z`. The
strengths `a i`, the features `v i` and the functions `f i` converge pointwise, and the functions
`f i` have an integrable bound `b`. No bound of the features is needed. -/
theorem tendsto_integral_separablePosterior (hv : ∀ i k, Measurable (v i k))
    (hf : ∀ i, Measurable (f i)) {b : α → ℝ} (hb : Integrable b ν) (hfb : ∀ i x, |f i x| ≤ b x)
    (ha : ∀ k, Tendsto (fun i => a i k) l (𝓝 (a₀ k)))
    (hvu : ∀ k x, Tendsto (fun i => v i k x) l (𝓝 (u k x)))
    (hfg : ∀ x, Tendsto (fun i => f i x) l (𝓝 (g x))) (ξ : α) (z : K → ℝ) :
    Tendsto (fun i => ∫ x, f i x ∂separablePosterior ν (a i) (v i) ξ z) l
      (𝓝 (∫ x, g x ∂separablePosterior ν a₀ u ξ z)) := by
  set C := ∑ k, (a₀ k * u k ξ + z k) ^ 2 / 2 + 1
  have hC : ∀ᶠ i in l, ∑ k, (a i k * v i k ξ + z k) ^ 2 / 2 ≤ C :=
    (tendsto_finsetSum _ fun k _ => ((((ha k).mul (hvu k ξ)).add_const _).pow 2).div_const 2)
      |>.eventually_le_const (lt_add_one _)
  have hE : ∀ᶠ i in l, ∀ x, exp (∑ k, ((a i k * v i k ξ + z k) * (a i k * v i k x) -
      (a i k * v i k x) ^ 2 / 2)) ≤ exp C :=
    hC.mono fun i hi x => exp_le_exp.2 ((sum_mul_sub_sq_div_two_le _ _ _).trans hi)
  simp only [separablePosterior_def]
  refine tendsto_integral_tilted_of_dominated (g := fun _ => exp C) (h := fun x => exp C * b x)
    (.of_forall fun i => ?_) (.of_forall fun i => (hf i).aestronglyMeasurable)
    (integrable_const _) (hb.const_mul _) (hE.mono fun i hi => ae_of_all _ hi)
    (hE.mono fun i hi => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_) (ae_of_all _ hfg)
  · have hm : Measurable fun x => ∑ k, ((a i k * v i k ξ + z k) * (a i k * v i k x) -
      (a i k * v i k x) ^ 2 / 2) := by fun_prop
    exact hm.exp.aestronglyMeasurable
  · exact mul_le_mul (hi x) (hfb i x) (norm_nonneg _) (exp_pos _).le
  · exact tendsto_finsetSum _ fun k _ => ((((ha k).mul (hvu k ξ)).add_const _).mul
      ((ha k).mul (hvu k x))).sub ((((ha k).mul (hvu k x)).pow 2).div_const 2)

/-- **Convergence of the second moments of posterior averages.** The strengths `a i`, the features
`v i` and the functions `f i` converge pointwise to `a₀`, `u` and `g`. The function `g` is
square-integrable and `|f i| ≤ |g|`. Then `E ⟨f i⟩²` converges to `E ⟨g⟩²`. -/
theorem tendsto_integral_sq_integral_separablePosterior [StandardBorelSpace α] [Nonempty α]
    (hu : ∀ k, Measurable (u k)) (hv : ∀ i k, Measurable (v i k)) (hf : ∀ i, Measurable (f i))
    (hgm : Measurable g) (hg : MemLp g 2 ν) (hfb : ∀ i x, |f i x| ≤ |g x|)
    (ha : ∀ k, Tendsto (fun i => a i k) l (𝓝 (a₀ k)))
    (hvu : ∀ k x, Tendsto (fun i => v i k x) l (𝓝 (u k x)))
    (hfg : ∀ x, Tendsto (fun i => f i x) l (𝓝 (g x))) :
    Tendsto (fun i => ∫ p, (∫ x, f i x ∂separablePosterior ν (a i) (v i) p.1 p.2) ^ 2
        ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1)) l
      (𝓝 (∫ p, (∫ x, g x ∂separablePosterior ν a₀ u p.1 p.2) ^ 2
        ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1))) := by
  have hg1 : Integrable (fun x => |g x|) ν := (hg.integrable one_le_two).abs
  have hsq (i : T) (x : α) : |f i x ^ 2| ≤ g x ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.2 (hfb i x)
  have hfL (i : T) : MemLp (f i) 2 ν :=
    hg.mono (hf i).aestronglyMeasurable (ae_of_all _ (hfb i))
  have hmean (i : T) := integrable_and_integral_integral_separablePosterior (hv i)
    ((hf i).pow_const 2) (hfL i).integrable_sq (a i)
  have hmean₀ := integrable_and_integral_integral_separablePosterior hu (hgm.pow_const 2)
    hg.integrable_sq a₀
  have hlim (p : α × (K → ℝ)) := tendsto_integral_separablePosterior hv hf hg1 hfb ha hvu hfg
    p.1 p.2
  have hlim₂ (p : α × (K → ℝ)) := tendsto_integral_separablePosterior hv
    (fun i => (hf i).pow_const 2) hg.integrable_sq hsq ha hvu (fun x => (hfg x).pow 2) p.1 p.2
  have hmeans : Tendsto (fun i => ∫ x, f i x ^ 2 ∂ν) l (𝓝 (∫ x, g x ^ 2 ∂ν)) :=
    tendsto_integral_filter_of_dominated_convergence (fun x => g x ^ 2)
      (.of_forall fun i => ((hf i).pow_const 2).aestronglyMeasurable)
      (.of_forall fun i => ae_of_all _ (hsq i)) hg.integrable_sq
      (ae_of_all _ fun x => (hfg x).pow 2)
  have hm (i : T) := ((memLp_two_integral_separablePosterior (hv i) (hf i) (hfL i)
    (a i)).aestronglyMeasurable.pow 2)
  have hle (i : T) (p : α × (K → ℝ)) :
      ‖(∫ x, f i x ∂separablePosterior ν (a i) (v i) p.1 p.2) ^ 2‖ ≤
        ∫ x, f i x ^ 2 ∂separablePosterior ν (a i) (v i) p.1 p.2 := by
    rw [norm_of_nonneg (sq_nonneg _)]
    exact sq_integral_separablePosterior_le (hv i) (hfL i) (a i) p.1 p.2
  refine tendsto_integral_of_norm_le_of_tendsto_integral (.of_forall hm)
    (.of_forall fun i => (hmean i).1) hmean₀.1 (.of_forall fun i => ae_of_all _ (hle i))
    (ae_of_all _ fun p => (hlim p).pow 2) (ae_of_all _ hlim₂) ?_
  rw [hmean₀.2]
  exact hmeans.congr fun i => (hmean i).2.symm

end Continuity

end ProbabilityTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.JointlyConvexBregman
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PhiEntropy.Basic
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic
import LeanMachineLearning.ForMathlib.Analysis.Convex.Bregman.Segment
import LeanMachineLearning.ForMathlib.Analysis.Convex.JointlyConvexBregmanReal
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PhiEntropy.Semicontinuity
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.CompoundPhiEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Function.StronglyMeasurable.ContinuousOn

/-!
# `Φ`-Sobolev inequalities for unbounded functions under Poisson laws

Let `X` have the compound Poisson law with rate `r` and jump law `μ`, and let `Y` be an independent
jump with the law `μ`. Let `Φ` be a function on `[0, ∞)` with a jointly convex Bregman divergence
`D` and with `Φ' → ∞`. For `f > 0` the inequality is
`H_Φ(f(X)) ≤ r 𝔼 D(f(X + Y), f(X))`, where `H_Φ` is the `Φ`-entropy.
If the right-hand side is finite, then `f(X)` and `Φ(f(X))` are integrable. The function `f` may
also take the value `0` if `Φ` is continuously differentiable up to `0`.

The inequality for a function with values in a compact part of `(0, ∞)` is in
`Poisson/CompoundPhiEntropy.lean`. Truncation does not increase the divergences, and the
`Φ`-entropy is lower semicontinuous.

## Main results

* `HasJointlyConvexBregman.integrable_and_phiEntropy_compoundPoissonMeasure_le`: the inequality for
  a positive function.
* `HasJointlyConvexBregman.integrable_and_phiEntropy_compoundPoissonMeasure_le_of_nonneg`: the
  inequality for a nonnegative function.
* `ProbabilityTheory.integrable_and_phiEntropy_rpow_poissonMeasure_le`: the case of the Poisson law
  and `Φ x = x ^ p` with `1 < p ≤ 2`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 14.6.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology TauCeti TauCeti.Probability
open scoped NNReal ENNReal

namespace HasJointlyConvexBregman

variable {E : Type*} [MeasurableSpace E] [AddCommMonoid E] [MeasurableAdd₂ E]
  {μ : Measure E} [IsProbabilityMeasure μ] {Φ : ℝ → ℝ} {f : E → ℝ}

/-- **The `Φ`-Sobolev inequality for compound Poisson laws** and a positive function. If the
right-hand side is finite, then the `Φ`-entropy is finite. -/
theorem integrable_and_phiEntropy_compoundPoissonMeasure_le
    (h : HasJointlyConvexBregman Φ (Set.Ici 0)) (hsup : Tendsto (deriv Φ) atTop atTop)
    (hf : Measurable f) (hf0 : ∀ x, 0 < f x) {r : ℝ≥0}
    (hi : Integrable (fun p : E × E ↦ bregmanDiv Φ (f (p.1 + p.2)) (f p.1))
      ((compoundPoissonMeasure r μ).prod μ)) :
    Integrable f (compoundPoissonMeasure r μ) ∧
      Integrable (fun x ↦ Φ (f x)) (compoundPoissonMeasure r μ) ∧
      phiEntropy Φ (compoundPoissonMeasure r μ) f ≤
        r * ∫ p : E × E, bregmanDiv Φ (f (p.1 + p.2)) (f p.1)
          ∂(compoundPoissonMeasure r μ).prod μ := by
  have hint : interior (Set.Ici (0 : ℝ)) = Set.Ioi 0 := interior_Ici
  have hconv : ConvexOn ℝ (Set.Ioi 0) Φ :=
    h.convexOn.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
  have hdiff (x : ℝ) (hx : x ∈ Set.Ioi (0 : ℝ)) : DifferentiableAt ℝ Φ x :=
    h.differentiableAt (hint ▸ hx)
  have hD0 (p : E × E) : 0 ≤ bregmanDiv Φ (f (p.1 + p.2)) (f p.1) :=
    hconv.bregmanDiv_nonneg (hf0 _) (hf0 _) (hdiff _ (hf0 _))
  -- The truncations of `f` to `[1 / (n + 1), n + 1]`.
  set F : ℕ → E → ℝ := fun n x ↦ max (1 / (n + 1)) (min (n + 1) (f x))
  have hl (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := by positivity
  have hle (n : ℕ) : 1 / (n + 1 : ℝ) ≤ n + 1 :=
    ((div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])).trans
      (by linarith [n.cast_nonneg (α := ℝ)])
  have hFK (n : ℕ) (x : E) : F n x ∈ Set.Icc (1 / (n + 1 : ℝ)) (n + 1) :=
    ⟨le_max_left _ _, max_le (hle n) (min_le_left _ _)⟩
  have hK (n : ℕ) : Set.Icc (1 / (n + 1 : ℝ)) (n + 1) ⊆ Set.Ioi 0 := fun x hx ↦
    (hl n).trans_le hx.1
  have hFm (n : ℕ) : Measurable (F n) := by fun_prop
  have hFi (n : ℕ) : Integrable (F n) (compoundPoissonMeasure r μ) :=
    .of_mem_Icc _ _ (hFm n).aemeasurable (ae_of_all _ (hFK n))
  have hFl (n : ℕ) : Integrable (fun x ↦ Φ (F n x)) (compoundPoissonMeasure r μ) :=
    (h.continuousOn.mono ((hK n).trans Set.Ioi_subset_Ici_self)).integrable_comp_of_isCompact
      isCompact_Icc (hFm n).aestronglyMeasurable (ae_of_all _ (hFK n))
  refine integrable_and_phiEntropy_le_of_tendsto (F := F) h.convexOn h.continuousOn hdiff hsup
    (fun n ↦ ae_of_all _ fun x ↦ (hK n (hFK n x)).le) hFi hFl (ae_of_all _ fun x ↦ ?_) fun n ↦ ?_
  · have h1 : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ ↦ min (n + 1 : ℝ) (f x)) atTop (𝓝 (f x)) :=
      tendsto_const_nhds.congr' ((h1.eventually_ge_atTop (f x)).mono fun n hn ↦
        (min_eq_right hn).symm)
    simpa [F, max_eq_right (hf0 x).le] using tendsto_one_div_add_atTop_nhds_zero_nat.max h2
  have key := h.ofReal_phiEntropy_compoundPoissonMeasure_le (μ := μ)
    (hFm n).stronglyMeasurable isCompact_Icc (hint ▸ hK n) (hFK n) r
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg r.coe_nonneg (integral_nonneg hD0)),
    ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hD0)]
  rw [lintegral_prod _ hi.1.aemeasurable.ennreal_ofReal]
  exact key.trans (mul_le_mul_right (lintegral_mono fun x ↦ lintegral_mono fun y ↦
    ENNReal.ofReal_le_ofReal (hconv.bregmanDiv_max_min_le hdiff (hl n)
      ((hl n).trans_le (hle n)) (hle n) (hf0 _) (hf0 _))) _)

/-- **The `Φ`-Sobolev inequality for compound Poisson laws** and a nonnegative function, for a
function `Φ` which is continuously differentiable up to `0`. -/
theorem integrable_and_phiEntropy_compoundPoissonMeasure_le_of_nonneg
    (h : HasJointlyConvexBregman Φ (Set.Ici 0)) (hsup : Tendsto (deriv Φ) atTop atTop)
    (hd : DifferentiableAt ℝ Φ 0) (hc : ContinuousWithinAt (deriv Φ) (Set.Ici 0) 0)
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) {r : ℝ≥0}
    (hi : Integrable (fun p : E × E ↦ bregmanDiv Φ (f (p.1 + p.2)) (f p.1))
      ((compoundPoissonMeasure r μ).prod μ)) :
    Integrable f (compoundPoissonMeasure r μ) ∧
      Integrable (fun x ↦ Φ (f x)) (compoundPoissonMeasure r μ) ∧
      phiEntropy Φ (compoundPoissonMeasure r μ) f ≤
        r * ∫ p : E × E, bregmanDiv Φ (f (p.1 + p.2)) (f p.1)
          ∂(compoundPoissonMeasure r μ).prod μ := by
  have hint : interior (Set.Ici (0 : ℝ)) = Set.Ioi 0 := interior_Ici
  have hε (k : ℕ) : (0 : ℝ) < 1 / (k + 1) := by positivity
  have hF (k : ℕ) (x : E) : 0 < f x + 1 / (k + 1) := add_pos_of_nonneg_of_pos (hf0 x) (hε k)
  have hle (k : ℕ) (p : E × E) : bregmanDiv Φ (f (p.1 + p.2) + 1 / (k + 1)) (f p.1 + 1 / (k + 1)) ≤
      bregmanDiv Φ (f (p.1 + p.2)) (f p.1) :=
    h.bregmanDiv_add_le_of_nonneg hd hc (hf0 _) (hf0 _) (hε k)
  have hi' (k : ℕ) : Integrable (fun p : E × E ↦
      bregmanDiv Φ (f (p.1 + p.2) + 1 / (k + 1)) (f p.1 + 1 / (k + 1)))
      ((compoundPoissonMeasure r μ).prod μ) := by
    have hm : StronglyMeasurable fun p : E × E ↦ (f (p.1 + p.2) + 1 / (k + 1 : ℝ),
        f p.1 + 1 / (k + 1 : ℝ)) := Measurable.stronglyMeasurable (by fun_prop)
    refine hi.mono' (h.continuousOn_bregmanDiv.comp_stronglyMeasurable hm
      fun p ↦ ⟨(hF k _).le, hint ▸ hF k _⟩).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (h.bregmanDiv_nonneg (hF k _).le (hint ▸ hF k _))]
    exact hle k p
  have key (k : ℕ) := h.integrable_and_phiEntropy_compoundPoissonMeasure_le (μ := μ) hsup
    (f := fun x ↦ f x + 1 / (k + 1)) (by fun_prop) (hF k) (hi' k)
  refine integrable_and_phiEntropy_le_of_tendsto h.convexOn h.continuousOn
    (fun x hx ↦ h.differentiableAt (hint ▸ hx)) hsup (fun k ↦ ae_of_all _ fun x ↦ (hF k x).le)
    (fun k ↦ (key k).1) (fun k ↦ (key k).2.1) (ae_of_all _ fun x ↦ ?_)
    fun k ↦ (key k).2.2.trans ?_
  · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (f x)
  · exact mul_le_mul_of_nonneg_left (integral_mono (hi' k) hi (hle k)) r.coe_nonneg

end HasJointlyConvexBregman

namespace ProbabilityTheory

/-- The mean over the pairs of a Poisson variable and a jump of size one. -/
theorem measurePreserving_prodMk_one_poissonMeasure (r : ℝ≥0) :
    MeasurePreserving (fun n : ℕ ↦ (n, 1)) (poissonMeasure r)
      ((compoundPoissonMeasure r (.dirac 1)).prod (.dirac 1)) :=
  ⟨by fun_prop, by rw [Measure.prod_dirac, compoundPoissonMeasure_dirac_one]⟩

/-- **The `Φ`-Sobolev inequality for the Poisson law** and `Φ x = x ^ p` with `1 < p ≤ 2`
(Boucheron, Lugosi and Massart, Exercise 14.6, there with `p = 2 / r` and `1 < r < 2`): with
`D f n = f (n + 1) - f n`,
`E f(X) ^ p - (E f(X)) ^ p ≤ r E [D (f ^ p)(X) - p f(X) ^ (p - 1) D f(X)]`.
If the right-hand side is finite, then `f(X) ^ p` is integrable. -/
theorem integrable_and_phiEntropy_rpow_poissonMeasure_le {f : ℕ → ℝ} {r : ℝ≥0} {p : ℝ}
    (h1 : 1 < p) (h2 : p ≤ 2) (hf0 : ∀ n, 0 ≤ f n)
    (hi : Integrable (fun n ↦ f (n + 1) ^ p - f n ^ p - p * f n ^ (p - 1) * (f (n + 1) - f n))
      (poissonMeasure r)) :
    Integrable f (poissonMeasure r) ∧ Integrable (fun n ↦ f n ^ p) (poissonMeasure r) ∧
      phiEntropy (fun x ↦ x ^ p) (poissonMeasure r) f ≤
        r * ∫ n, (f (n + 1) ^ p - f n ^ p - p * f n ^ (p - 1) * (f (n + 1) - f n))
          ∂poissonMeasure r := by
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * x ^ (p - 1)) x :=
    Real.hasDerivAt_rpow_const (.inr h1.le)
  have hder : deriv (fun x : ℝ ↦ x ^ p) = fun x ↦ p * x ^ (p - 1) := funext fun x ↦ (hd x).deriv
  have hm := measurePreserving_prodMk_one_poissonMeasure r
  have he : MeasurableEmbedding fun n : ℕ ↦ (n, 1) :=
    .of_measurable_inverse (g := Prod.fst) (by fun_prop) .of_discrete measurable_fst fun _ ↦ rfl
  have key := (hasJointlyConvexBregman_rpow h1.le h2)
    |>.integrable_and_phiEntropy_compoundPoissonMeasure_le_of_nonneg (μ := .dirac 1) (f := f)
    (r := r) (hder ▸ (tendsto_rpow_atTop (sub_pos.2 h1)).const_mul_atTop (one_pos.trans h1))
    (hd 0).differentiableAt (hder ▸ (continuous_const.mul
      (Real.continuous_rpow_const (sub_pos.2 h1).le)).continuousWithinAt) .of_discrete hf0
  simp only [(hd _).bregmanDiv_eq] at key
  have h3 := key ((hm.integrable_comp_emb he).1 hi)
  rwa [← hm.integral_comp he, compoundPoissonMeasure_dirac_one] at h3

end ProbabilityTheory

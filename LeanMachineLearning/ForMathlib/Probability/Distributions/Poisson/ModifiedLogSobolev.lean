/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Entropy.Basic
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import LeanMachineLearning.ForMathlib.Analysis.Convex.Bregman.Segment
import LeanMachineLearning.ForMathlib.Analysis.Convex.JointlyConvexBregman
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.EntropySemicontinuity
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PhiEntropy.Basic
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.CompoundPhiEntropy

/-!
# Modified logarithmic Sobolev inequalities for Poisson laws

Let `X` have the compound Poisson law with rate `r` and jump law `μ`, let `Y` be an independent jump
with the law `μ`, and let `f > 0`. L. Wu's inequality is
`Ent f(X) ≤ r 𝔼 [f(X + Y) (log f(X + Y) - log f(X)) - (f(X + Y) - f(X))]`.
The integrand is the Bregman divergence of `x log x` from `f(X)` to `f(X + Y)`. If the right-hand
side is finite, then `f(X)` and `f(X) log f(X)` are integrable.

For the Poisson law, with the discrete derivative `D f n = f (n + 1) - f n`, the integrand is at
most `D f · D (log f)` and at most `(D f)² / f`.

## Main results

* `ProbabilityTheory.integrable_and_entropy_compoundPoissonMeasure_le`: Wu's inequality.
* `ProbabilityTheory.integrable_and_entropy_poissonMeasure_le`: the case of the Poisson law.
* `ProbabilityTheory.integrable_and_entropy_poissonMeasure_le_integral_mul`,
  `ProbabilityTheory.integrable_and_entropy_poissonMeasure_le_integral_sq_div`: the two weaker
  forms.

## References

* L. Wu, *A new modified logarithmic Sobolev inequality for Poisson point processes and several
  applications*, Probability Theory and Related Fields 118 (2000), 427–438.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 6.17.
-/

public section

open MeasureTheory Filter Topology Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-- The Bregman divergence of `x log x`. -/
private theorem bregmanDiv_mul_log (x : ℝ) {y : ℝ} (hy : 0 < y) :
    bregmanDiv (fun x ↦ x * log x) x y = x * (log x - log y) - (x - y) := by
  rw [(hasDerivAt_mul_log hy.ne').bregmanDiv_eq]
  ring

section Compound

variable {E : Type*} [MeasurableSpace E] [AddCommMonoid E] [MeasurableAdd₂ E]
  {μ : Measure E} [IsProbabilityMeasure μ] {f : E → ℝ}

/-- **Wu's modified logarithmic Sobolev inequality for compound Poisson laws.** If the right-hand
side is finite, then the entropy is finite. -/
theorem integrable_and_entropy_compoundPoissonMeasure_le (hf : Measurable f) (hf0 : ∀ x, 0 < f x)
    {r : ℝ≥0} (hi : Integrable (fun p : E × E ↦ f (p.1 + p.2) * (log (f (p.1 + p.2)) -
      log (f p.1)) - (f (p.1 + p.2) - f p.1)) ((compoundPoissonMeasure r μ).prod μ)) :
    Integrable f (compoundPoissonMeasure r μ) ∧
      Integrable (fun x ↦ f x * log (f x)) (compoundPoissonMeasure r μ) ∧
      (compoundPoissonMeasure r μ).entropy f ≤
        r * ∫ p : E × E, (f (p.1 + p.2) * (log (f (p.1 + p.2)) - log (f p.1)) -
          (f (p.1 + p.2) - f p.1)) ∂(compoundPoissonMeasure r μ).prod μ := by
  have hconv : ConvexOn ℝ (Set.Ioi 0) fun x : ℝ ↦ x * log x :=
    convexOn_mul_log.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
  have hdiff (x : ℝ) (hx : x ∈ Set.Ioi (0 : ℝ)) : DifferentiableAt ℝ (fun x ↦ x * log x) x :=
    (hasDerivAt_mul_log (ne_of_gt hx)).differentiableAt
  have hD0 (p : E × E) : 0 ≤ f (p.1 + p.2) * (log (f (p.1 + p.2)) - log (f p.1)) -
      (f (p.1 + p.2) - f p.1) := by
    rw [← bregmanDiv_mul_log _ (hf0 _)]
    exact hconv.bregmanDiv_nonneg (hf0 _) (hf0 _) (hdiff _ (hf0 _))
  -- The truncations of `f` to `[1 / (n + 1), n + 1]`.
  set F : ℕ → E → ℝ := fun n x ↦ max (1 / (n + 1)) (min (n + 1) (f x))
  have hl (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := by positivity
  have hle (n : ℕ) : 1 / (n + 1 : ℝ) ≤ n + 1 :=
    ((div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])).trans
      (by linarith [n.cast_nonneg (α := ℝ)])
  have hFK (n : ℕ) (x : E) : F n x ∈ Set.Icc (1 / (n + 1 : ℝ)) (n + 1) :=
    ⟨le_max_left _ _, max_le (hle n) (min_le_left _ _)⟩
  have hF0 (n : ℕ) (x : E) : 0 < F n x := (hl n).trans_le (hFK n x).1
  have hFm (n : ℕ) : Measurable (F n) := by fun_prop
  have hFi (n : ℕ) : Integrable (F n) (compoundPoissonMeasure r μ) :=
    .of_mem_Icc _ _ (hFm n).aemeasurable (ae_of_all _ (hFK n))
  have hFl (n : ℕ) : Integrable (fun x ↦ F n x * log (F n x)) (compoundPoissonMeasure r μ) :=
    integrable_comp_of_ae_mem_isCompact isCompact_Icc (hFm n).aestronglyMeasurable
      (ae_of_all _ (hFK n)) continuous_mul_log
  refine Measure.integrable_and_entropy_le_of_tendsto (F := F)
    (fun n ↦ ae_of_all _ fun x ↦ (hF0 n x).le) hFi hFl (ae_of_all _ fun x ↦ ?_) fun n ↦ ?_
  · have h1 : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ ↦ min (n + 1 : ℝ) (f x)) atTop (𝓝 (f x)) :=
      tendsto_const_nhds.congr' ((h1.eventually_ge_atTop (f x)).mono fun n hn ↦
        (min_eq_right hn).symm)
    simpa [F, max_eq_right (hf0 x).le] using tendsto_one_div_add_atTop_nhds_zero_nat.max h2
  have key := hasJointlyConvexBregman_mul_log.ofReal_phiEntropy_compoundPoissonMeasure_le (μ := μ)
    (hFm n).stronglyMeasurable (K := Set.Icc (1 / (n + 1 : ℝ)) (n + 1)) isCompact_Icc
    (by rw [interior_Ici]; exact fun x hx ↦ (hl n).trans_le hx.1) (hFK n) r
  rw [phiEntropy_mul_log] at key
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg r.coe_nonneg (integral_nonneg hD0)),
    ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hD0)]
  rw [lintegral_prod _ hi.1.aemeasurable.ennreal_ofReal]
  refine key.trans (mul_le_mul_right (lintegral_mono fun x ↦ lintegral_mono fun y ↦
    ENNReal.ofReal_le_ofReal ?_) _)
  rw [← bregmanDiv_mul_log _ (hf0 _)]
  exact hconv.bregmanDiv_max_min_le hdiff (hl n) (hl n |>.trans_le (hle n)) (hle n) (hf0 _) (hf0 _)

end Compound

variable {f : ℕ → ℝ} {r : ℝ≥0}

/-- **Wu's modified logarithmic Sobolev inequality for the Poisson law.** -/
theorem integrable_and_entropy_poissonMeasure_le (hf0 : ∀ n, 0 < f n)
    (hi : Integrable (fun n ↦ f (n + 1) * (log (f (n + 1)) - log (f n)) - (f (n + 1) - f n))
      (poissonMeasure r)) :
    Integrable f (poissonMeasure r) ∧ Integrable (fun n ↦ f n * log (f n)) (poissonMeasure r) ∧
      (poissonMeasure r).entropy f ≤ r * ∫ n, (f (n + 1) * (log (f (n + 1)) - log (f n)) -
        (f (n + 1) - f n)) ∂poissonMeasure r := by
  have hm : MeasurePreserving (fun n : ℕ ↦ (n, 1)) (poissonMeasure r)
      ((poissonMeasure r).prod (.dirac 1)) := ⟨by fun_prop, by rw [Measure.prod_dirac]⟩
  have h2 := integrable_and_entropy_compoundPoissonMeasure_le (μ := .dirac 1) (f := f)
    .of_discrete hf0 (r := r)
  rw [compoundPoissonMeasure_dirac_one] at h2
  have he : MeasurableEmbedding fun n : ℕ ↦ (n, 1) :=
    .of_measurable_inverse (g := Prod.fst) (by fun_prop) .of_discrete measurable_fst fun _ ↦ rfl
  have h3 := h2 ((hm.integrable_comp_emb he).1 hi)
  rwa [← hm.integral_comp he] at h3

/-- A bound for the integrand in Wu's inequality gives a weaker inequality. -/
private theorem integrable_and_entropy_poissonMeasure_le_of_le {g : ℕ → ℝ} (hf0 : ∀ n, 0 < f n)
    (hg : ∀ n, f (n + 1) * (log (f (n + 1)) - log (f n)) - (f (n + 1) - f n) ≤ g n)
    (hi : Integrable g (poissonMeasure r)) :
    Integrable f (poissonMeasure r) ∧ Integrable (fun n ↦ f n * log (f n)) (poissonMeasure r) ∧
      (poissonMeasure r).entropy f ≤ r * ∫ n, g n ∂poissonMeasure r := by
  have hD (n : ℕ) : 0 ≤ f (n + 1) * (log (f (n + 1)) - log (f n)) - (f (n + 1) - f n) := by
    rw [← bregmanDiv_mul_log _ (hf0 _)]
    exact convexOn_mul_log.bregmanDiv_nonneg (hf0 _).le (hf0 _).le
      (hasDerivAt_mul_log (hf0 _).ne').differentiableAt
  have hi' := hi.mono' (f := fun n ↦ f (n + 1) * (log (f (n + 1)) - log (f n)) -
    (f (n + 1) - f n)) .of_discrete (ae_of_all _ fun n ↦ by
      rw [norm_of_nonneg (hD n)]
      exact hg n)
  obtain ⟨h1, h2, h3⟩ := integrable_and_entropy_poissonMeasure_le hf0 hi'
  exact ⟨h1, h2, h3.trans (mul_le_mul_of_nonneg_left (integral_mono hi' hi hg) r.coe_nonneg)⟩

/-- **The Poisson logarithmic Sobolev inequality** (Boucheron, Lugosi and Massart, Theorem 6.17,
first inequality): `Ent f(X) ≤ r 𝔼 [D f(X) D (log f)(X)]` with `D f n = f (n + 1) - f n`. -/
theorem integrable_and_entropy_poissonMeasure_le_integral_mul (hf0 : ∀ n, 0 < f n)
    (hi : Integrable (fun n ↦ (f (n + 1) - f n) * (log (f (n + 1)) - log (f n)))
      (poissonMeasure r)) :
    Integrable f (poissonMeasure r) ∧ Integrable (fun n ↦ f n * log (f n)) (poissonMeasure r) ∧
      (poissonMeasure r).entropy f ≤
        r * ∫ n, (f (n + 1) - f n) * (log (f (n + 1)) - log (f n)) ∂poissonMeasure r := by
  refine integrable_and_entropy_poissonMeasure_le_of_le hf0 (fun n ↦ ?_) hi
  have h := log_le_sub_one_of_pos (div_pos (hf0 (n + 1)) (hf0 n))
  rw [log_div (hf0 _).ne' (hf0 _).ne', ← sub_nonneg] at h
  have h1 := mul_nonneg (hf0 n).le h
  have h2 : f n * (f (n + 1) / f n) = f (n + 1) := mul_div_cancel₀ _ (hf0 n).ne'
  linarith

/-- The second Poisson logarithmic Sobolev inequality for a positive function. -/
private theorem integrable_and_entropy_poissonMeasure_le_integral_sq_div_of_pos (hf0 : ∀ n, 0 < f n)
    (hi : Integrable (fun n ↦ (f (n + 1) - f n) ^ 2 / f n) (poissonMeasure r)) :
    Integrable f (poissonMeasure r) ∧ Integrable (fun n ↦ f n * log (f n)) (poissonMeasure r) ∧
      (poissonMeasure r).entropy f ≤
        r * ∫ n, (f (n + 1) - f n) ^ 2 / f n ∂poissonMeasure r := by
  refine integrable_and_entropy_poissonMeasure_le_of_le hf0 (fun n ↦ ?_) hi
  have h := log_le_sub_one_of_pos (div_pos (hf0 (n + 1)) (hf0 n))
  rw [log_div (hf0 _).ne' (hf0 _).ne'] at h
  have h1 := mul_le_mul_of_nonneg_left h (hf0 (n + 1)).le
  have h2 : f (n + 1) * (f (n + 1) / f n - 1) - (f (n + 1) - f n) =
      (f (n + 1) - f n) ^ 2 / f n := by
    have := (hf0 n).ne'
    field_simp
  linarith

/-- **The Poisson logarithmic Sobolev inequality** (Boucheron, Lugosi and Massart, Theorem 6.17,
second inequality): `Ent f(X) ≤ r 𝔼 [(D f(X))² / f(X)]` with `D f n = f (n + 1) - f n`. The function
may be `0`, as long as it stays `0` after that. Without this condition the quotient `x / 0 = 0`
would hide the increment of `f` from `0` to a positive value. -/
theorem integrable_and_entropy_poissonMeasure_le_integral_sq_div (hf0 : ∀ n, 0 ≤ f n)
    (hf : ∀ n, f n = 0 → f (n + 1) = 0)
    (hi : Integrable (fun n ↦ (f (n + 1) - f n) ^ 2 / f n) (poissonMeasure r)) :
    Integrable f (poissonMeasure r) ∧ Integrable (fun n ↦ f n * log (f n)) (poissonMeasure r) ∧
      (poissonMeasure r).entropy f ≤
        r * ∫ n, (f (n + 1) - f n) ^ 2 / f n ∂poissonMeasure r := by
  have hε (k : ℕ) : (0 : ℝ) < 1 / (k + 1) := by positivity
  have hle (k n : ℕ) : (f (n + 1) + 1 / (k + 1) - (f n + 1 / (k + 1))) ^ 2 / (f n + 1 / (k + 1)) ≤
      (f (n + 1) - f n) ^ 2 / f n := by
    rw [add_sub_add_right_eq_sub]
    rcases (hf0 n).eq_or_lt with h | h
    · simp [hf n h.symm, ← h]
    · exact div_le_div_of_nonneg_left (sq_nonneg _) h (le_add_of_nonneg_right (hε k).le)
  have hi' (k : ℕ) := hi.mono' (g := fun n ↦ (f (n + 1) - f n) ^ 2 / f n) (f := fun n ↦
    (f (n + 1) + 1 / (k + 1) - (f n + 1 / (k + 1))) ^ 2 / (f n + 1 / (k + 1))) .of_discrete
    (ae_of_all _ fun n ↦ by
      rw [norm_of_nonneg (div_nonneg (sq_nonneg _) (add_nonneg (hf0 n) (hε k).le))]
      exact hle k n)
  have key (k : ℕ) := integrable_and_entropy_poissonMeasure_le_integral_sq_div_of_pos
    (f := fun n ↦ f n + 1 / (k + 1)) (fun n ↦ add_pos_of_nonneg_of_pos (hf0 n) (hε k)) (hi' k)
  refine Measure.integrable_and_entropy_le_of_tendsto
    (fun k ↦ ae_of_all _ fun n ↦ add_nonneg (hf0 n) (hε k).le) (fun k ↦ (key k).1)
    (fun k ↦ (key k).2.1) (ae_of_all _ fun n ↦ ?_) fun k ↦ (key k).2.2.trans ?_
  · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (f n)
  · exact mul_le_mul_of_nonneg_left (integral_mono (hi' k) hi (hle k)) r.coe_nonneg

end ProbabilityTheory

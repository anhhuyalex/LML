/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.Basic
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeWishartLimit
import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp
import TauCeti.Algebra.Order.Group.MinMax
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.EmpiricalGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSEFiniteMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.PriorComparison
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannelMutualInfo
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannelProduct
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeWishartFormula

/-!
# The spiked Wishart model with priors of finite second moment

Let `Y = √(lam / n) u v^T + Z` be the `m × n` observation of the spiked Wishart model. The adaptive
interpolation method gives the limit of the free entropy per `n` for bounded priors. This file
removes the bound: finite second moments of the two priors are enough.

The entries of `u` and `v` are replaced by their truncations to `[-L, L]`. The free entropy of a
Gaussian channel changes by at most the `L²` norm of the signal times the `L²` distance of the two
signals (`ProbabilityTheory.abs_separableFreeEntropy_sub_le`). So the error per `n` is at most a
constant times `m / n` times the `L²` distance of the priors and their truncations, for every size
of the matrix. The replica-symmetric formula changes by an error of the same form. Both errors tend
to zero as `L → ∞`.

## Main results

* `ProbabilityTheory.abs_freeEntropy_sub_spikeWishart_le`: the error of the formula for two priors
  is at most the error for their images under contractions, plus the `L²` distances.
* `ProbabilityTheory.tendsto_freeEntropy_sub_spikeWishart`: the free entropy minus the formula at
  the aspect ratio `m / n` tends to zero, for bounded aspect ratios.
* `ProbabilityTheory.tendsto_freeEntropy_spikeWishart`: the limit for `m / n → α`.
* `ProbabilityTheory.tendsto_gaussianChannelMutualInfo_spikeWishart`: the limit of the mutual
  information.

## References

* L. Miolane, *Fundamental limits of low-rank matrix estimation: the non-symmetric case*,
  arXiv:1702.00473, Theorem 1.
-/

public section

open MeasureTheory Real Set Filter
open scoped Topology

namespace ProbabilityTheory

variable {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {lam : ℝ}

section Contraction

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {g₁ g₂ : ℝ → ℝ}

/-- A contraction of a square-integrable variable is square-integrable. -/
private theorem memLp_two_of_abs_le {μ : Measure ℝ} {g : ℝ → ℝ} (hg : Measurable g)
    (hgx : ∀ x, |g x| ≤ |x|) (h : Integrable (fun x => x ^ 2) μ) : MemLp g 2 μ :=
  ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 h).mono hg.aestronglyMeasurable
    (ae_of_all _ hgx)

/-- The product of two independent coordinates has a second moment. -/
theorem memLp_two_mul_prod_pi (h₁ : Integrable (fun x => x ^ 2) μ₁)
    (h₂ : Integrable (fun x => x ^ 2) μ₂) (p : ι₁ × ι₂) :
    MemLp (fun x : (ι₁ → ℝ) × (ι₂ → ℝ) => x.1 p.1 * x.2 p.2) 2
      ((Measure.pi fun _ : ι₁ => μ₁).prod (Measure.pi fun _ : ι₂ => μ₂)) := by
  refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
  simp only [mul_pow]
  exact ((measurePreserving_eval (fun _ : ι₁ => μ₁) p.1).integrable_comp_of_integrable
    h₁).mul_prod ((measurePreserving_eval (fun _ : ι₂ => μ₂) p.2).integrable_comp_of_integrable h₂)

/-- The mean squared error of one entry of the signal. -/
private theorem integral_sq_mul_sub_mul_le (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hgx₁ : ∀ x, |g₁ x| ≤ |x|) (hgx₂ : ∀ x, |g₂ x| ≤ |x|) (h₁ : Integrable (fun x => x ^ 2) μ₁)
    (h₂ : Integrable (fun x => x ^ 2) μ₂) (p : ι₁ × ι₂) :
    ∫ x, (x.1 p.1 * x.2 p.2 - g₁ (x.1 p.1) * g₂ (x.2 p.2)) ^ 2
      ∂(Measure.pi fun _ : ι₁ => μ₁).prod (Measure.pi fun _ : ι₂ => μ₂) ≤
      2 * ((∫ x, (x - g₁ x) ^ 2 ∂μ₁) * (∫ x, x ^ 2 ∂μ₂) +
        (∫ x, x ^ 2 ∂μ₁) * ∫ x, (x - g₂ x) ^ 2 ∂μ₂) := by
  have hd₁ : Integrable (fun x => (x - g₁ x) ^ 2) μ₁ :=
    (((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 h₁).sub
      (memLp_two_of_abs_le hg₁ hgx₁ h₁)).integrable_sq
  have hd₂ : Integrable (fun x => (x - g₂ x) ^ 2) μ₂ :=
    (((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 h₂).sub
      (memLp_two_of_abs_le hg₂ hgx₂ h₂)).integrable_sq
  have hE : MeasurePreserving (fun x : (ι₁ → ℝ) × (ι₂ → ℝ) => (x.1 p.1, x.2 p.2))
      ((Measure.pi fun _ : ι₁ => μ₁).prod (Measure.pi fun _ : ι₂ => μ₂)) (μ₁.prod μ₂) :=
    (measurePreserving_eval (fun _ : ι₁ => μ₁) p.1).prod
      (measurePreserving_eval (fun _ : ι₂ => μ₂) p.2)
  rw [hE.integral_comp_of_aestronglyMeasurable
    (g := fun y : ℝ × ℝ => (y.1 * y.2 - g₁ y.1 * g₂ y.2) ^ 2) (by fun_prop)]
  rw [← integral_prod_mul (fun x => (x - g₁ x) ^ 2) fun x => x ^ 2,
    ← integral_prod_mul (fun x => x ^ 2) fun x => (x - g₂ x) ^ 2,
    ← integral_add (hd₁.mul_prod h₂) (h₁.mul_prod hd₂), ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (((hd₁.mul_prod h₂).add (h₁.mul_prod hd₂)).const_mul 2) (ae_of_all _ fun y => ?_)
  have h := mul_le_mul_of_nonneg_right (sq_le_sq.2 (hgx₁ y.1)) (sq_nonneg (y.2 - g₂ y.2))
  have h' := sq_nonneg ((y.1 - g₁ y.1) * y.2 - g₁ y.1 * (y.2 - g₂ y.2))
  dsimp only [Pi.add_apply]
  linarith

/-- **Contractions of the two priors change the free entropy little**, for every size of the
matrix. -/
private theorem abs_separableFreeEntropy_sub_map_le (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hgx₁ : ∀ x, |g₁ x| ≤ |x|) (hgx₂ : ∀ x, |g₂ x| ≤ |x|) (h₁ : Integrable (fun x => x ^ 2) μ₁)
    (h₂ : Integrable (fun x => x ^ 2) μ₂) {c : ℝ} (hc : 0 ≤ c) :
    |separableFreeEntropy ((Measure.pi fun _ : ι₁ => μ₁).prod (Measure.pi fun _ : ι₂ => μ₂))
        (fun _ => √c) (fun (p : ι₁ × ι₂) x => x.1 p.1 * x.2 p.2) -
      separableFreeEntropy ((Measure.pi fun _ : ι₁ => μ₁.map g₁).prod
        (Measure.pi fun _ : ι₂ => μ₂.map g₂)) (fun _ => √c)
        (fun (p : ι₁ × ι₂) x => x.1 p.1 * x.2 p.2)| ≤
      c * (Fintype.card ι₁ * Fintype.card ι₂) * (√((∫ x, x ^ 2 ∂μ₁) * ∫ x, x ^ 2 ∂μ₂) *
        √(2 * ((∫ x, (x - g₁ x) ^ 2 ∂μ₁) * (∫ x, x ^ 2 ∂μ₂) +
          (∫ x, x ^ 2 ∂μ₁) * ∫ x, (x - g₂ x) ^ 2 ∂μ₂))) := by
  have : IsProbabilityMeasure (μ₁.map g₁) :=
    (Measure.isProbabilityMeasure_map_iff hg₁.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (μ₂.map g₂) :=
    (Measure.isProbabilityMeasure_map_iff hg₂.aemeasurable).2 inferInstance
  have hT := (measurePreserving_pi (fun _ : ι₁ => μ₁) (fun _ => μ₁.map g₁) fun _ =>
    hg₁.measurePreserving μ₁).prod (measurePreserving_pi (fun _ : ι₂ => μ₂) (fun _ => μ₂.map g₂)
      fun _ => hg₂.measurePreserving μ₂)
  have hb (p : ι₁ × ι₂) (x : (ι₁ → ℝ) × (ι₂ → ℝ)) :
      |g₁ (x.1 p.1) * g₂ (x.2 p.2)| ≤ |x.1 p.1 * x.2 p.2| := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (hgx₁ _) (hgx₂ _) (abs_nonneg _) (abs_nonneg _)
  have hL := memLp_two_mul_prod_pi (ι₁ := ι₁) (ι₂ := ι₂) h₁ h₂
  have hL' (p : ι₁ × ι₂) : MemLp (fun x : (ι₁ → ℝ) × (ι₂ → ℝ) => g₁ (x.1 p.1) * g₂ (x.2 p.2)) 2
      ((Measure.pi fun _ : ι₁ => μ₁).prod (Measure.pi fun _ : ι₂ => μ₂)) :=
    (hL p).mono (by fun_prop) (ae_of_all _ (hb p))
  have hn : 0 ≤ c * (Fintype.card ι₁ * Fintype.card ι₂) := by positivity
  rw [← separableFreeEntropy_comp_of_measurePreserving hT (fun p => by fun_prop) _]
  refine (abs_separableFreeEntropy_sub_le
    (u := fun (p : ι₁ × ι₂) (x : (ι₁ → ℝ) × (ι₂ → ℝ)) => x.1 p.1 * x.2 p.2)
    (u' := fun p x => g₁ (x.1 p.1) * g₂ (x.2 p.2)) (fun p => by fun_prop) (fun p => by fun_prop)
    hL hL' (fun _ => √c)
    (M := c * (Fintype.card ι₁ * Fintype.card ι₂) * ((∫ x, x ^ 2 ∂μ₁) * ∫ x, x ^ 2 ∂μ₂))
    (D := c * (Fintype.card ι₁ * Fintype.card ι₂) * (2 * ((∫ x, (x - g₁ x) ^ 2 ∂μ₁) *
      (∫ x, x ^ 2 ∂μ₂) + (∫ x, x ^ 2 ∂μ₁) * ∫ x, (x - g₂ x) ^ 2 ∂μ₂))) ?_ ?_ ?_).trans_eq ?_
  · refine (Finset.sum_le_card_nsmul _ _ _ fun p _ => mul_le_mul_of_nonneg_left
      (integral_sq_mul_prod_pi p.1 p.2).le (sq_nonneg _)).trans_eq ?_
    simp only [sq_sqrt hc, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
    ring
  · refine (Finset.sum_le_card_nsmul _ _ _ fun p _ => mul_le_mul_of_nonneg_left
      ((integral_mono (hL' p).integrable_sq (hL p).integrable_sq fun x =>
        sq_le_sq.2 (hb p x)).trans_eq (integral_sq_mul_prod_pi p.1 p.2))
          (sq_nonneg _)).trans_eq ?_
    simp only [sq_sqrt hc, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
    ring
  · refine (Finset.sum_le_card_nsmul _ _ _ fun p _ => mul_le_mul_of_nonneg_left
      (integral_sq_mul_sub_mul_le hg₁ hg₂ hgx₁ hgx₂ h₁ h₂ p) (sq_nonneg _)).trans_eq ?_
    simp only [sq_sqrt hc, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
    ring
  · rw [sqrt_mul hn, sqrt_mul hn, mul_mul_mul_comm, mul_self_sqrt hn]

/-- **Contractions of the two priors change the replica-symmetric formula little.** -/
private theorem abs_spikeWishartRSFreeEntropy_sub_map_le (hg₁ : Measurable g₁)
    (hg₂ : Measurable g₂) (hgx₁ : ∀ x, |g₁ x| ≤ |x|) (hgx₂ : ∀ x, |g₂ x| ≤ |x|)
    (h₁ : Integrable (fun x => x ^ 2) μ₁) (h₂ : Integrable (fun x => x ^ 2) μ₂) (hlam : 0 ≤ lam)
    {α : ℝ} (hα : 0 ≤ α) :
    |spikeWishartRSFreeEntropy μ₁ μ₂ lam α -
      spikeWishartRSFreeEntropy (μ₁.map g₁) (μ₂.map g₂) lam α| ≤
      lam * α * ((∫ x, x ^ 2 ∂μ₂) * (√(∫ x, x ^ 2 ∂μ₁) * √(∫ x, (x - g₁ x) ^ 2 ∂μ₁)) +
        (∫ x, x ^ 2 ∂μ₁) * (√(∫ x, x ^ 2 ∂μ₂) * √(∫ x, (x - g₂ x) ^ 2 ∂μ₂))) := by
  have hP {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ} (hg : Measurable g) :
      IsProbabilityMeasure (μ.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  have := hP (μ := μ₁) hg₁
  have := hP (μ := μ₂) hg₂
  -- the second moments of the images, and the free entropies of the scalar channels
  have hI {μ : Measure ℝ} {g : ℝ → ℝ} (hg : Measurable g) (hgx : ∀ x, |g x| ≤ |x|)
      (h : Integrable (fun x => x ^ 2) μ) : Integrable (fun x => x ^ 2) (μ.map g) :=
    (integrable_map_measure (by fun_prop) hg.aemeasurable).2
      (memLp_two_of_abs_le hg hgx h).integrable_sq
  have hle {μ : Measure ℝ} {g : ℝ → ℝ} (hg : Measurable g) (hgx : ∀ x, |g x| ≤ |x|)
      (h : Integrable (fun x => x ^ 2) μ) : ∫ x, x ^ 2 ∂μ.map g ≤ ∫ x, x ^ 2 ∂μ := by
    rw [integral_map hg.aemeasurable (by fun_prop)]
    exact integral_mono (memLp_two_of_abs_le hg hgx h).integrable_sq h
      fun x => sq_le_sq.2 (hgx x)
  have hψ {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ} (hg : Measurable g)
      (hgx : ∀ x, |g x| ≤ |x|) (h : Integrable (fun x => x ^ 2) μ) {s S : ℝ} (hs : s ∈ Icc 0 S) :
      |scalarChannelFreeEntropy μ s - scalarChannelFreeEntropy (μ.map g) s| ≤
        S * (√(∫ x, x ^ 2 ∂μ) * √(∫ x, (x - g x) ^ 2 ∂μ)) := by
    have hL := memLp_two_of_abs_le hg hgx h
    have h' := abs_scalarChannelFreeEntropy_map_sub_le (ν := μ) measurable_id hg
      ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 h) hL hs.1 le_rfl
      (integral_mono hL.integrable_sq h fun x => sq_le_sq.2 (hgx x)) le_rfl
    rw [Measure.map_id] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right hs.2 (by positivity))
  have hρ₁ : 0 ≤ ∫ x, x ^ 2 ∂μ₁ := integral_nonneg fun _ => sq_nonneg _
  have hla := mul_nonneg hlam hα
  have e₁ (q : ℝ) (hq : q ∈ Icc 0 (∫ x, x ^ 2 ∂μ₂)) := hψ hg₁ hgx₁ h₁
    (⟨mul_nonneg hlam hq.1, mul_le_mul_of_nonneg_left hq.2 hlam⟩ :
      lam * q ∈ Icc 0 (lam * ∫ x, x ^ 2 ∂μ₂))
  have e₂ (t : ℝ) (ht : t ∈ Icc 0 (lam * α * ∫ x, x ^ 2 ∂μ₁)) := hψ hg₂ hgx₂ h₂ ht
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · have h := spikeWishartRSFreeEntropy_le_add h₁ h₂ (hI hg₁ hgx₁ h₁) (hI hg₂ hgx₂ h₂) hlam hα
      (fun q hq => sub_le_iff_le_add'.1 ((le_abs_self _).trans (e₁ q hq)))
      fun t ht => sub_le_iff_le_add'.1 ((le_abs_self _).trans (e₂ t ⟨ht.1, ht.2.trans
        (mul_le_mul_of_nonneg_left (hle hg₁ hgx₁ h₁) hla)⟩))
    linarith
  · have h := spikeWishartRSFreeEntropy_le_add (hI hg₁ hgx₁ h₁) (hI hg₂ hgx₂ h₂) h₁ h₂ hlam hα
      (fun q hq => sub_le_iff_le_add'.1 ((le_abs_self _).trans ((abs_sub_comm _ _).trans_le
        (e₁ q ⟨hq.1, hq.2.trans (hle hg₂ hgx₂ h₂)⟩))))
      fun t ht => sub_le_iff_le_add'.1 ((le_abs_self _).trans ((abs_sub_comm _ _).trans_le
        (e₂ t ht)))
    linarith

/-- **The error of the formula for two priors and for their images under contractions.** Let `g₁`,
`g₂` be measurable with `|g x| ≤ |x|`. Then the distance between the free entropy per column and the
replica-symmetric formula for the priors `μ₁`, `μ₂` is at most the distance for the images of the
priors, plus `lam` times the aspect ratio times a quantity that tends to zero as `g₁` and `g₂` tend
to the identity in `L²`. -/
theorem abs_freeEntropy_sub_spikeWishart_le [Nonempty ι₂] (hg₁ : Measurable g₁)
    (hg₂ : Measurable g₂) (hgx₁ : ∀ x, |g₁ x| ≤ |x|) (hgx₂ : ∀ x, |g₂ x| ≤ |x|)
    (h₁ : Integrable (fun x => x ^ 2) μ₁) (h₂ : Integrable (fun x => x ^ 2) μ₂) (hlam : 0 ≤ lam) :
    |separableFreeEntropy ((Measure.pi fun _ : ι₁ => μ₁).prod (Measure.pi fun _ : ι₂ => μ₂))
        (fun _ => 1) (fun k x => spikeWishartSignal lam x k) / Fintype.card ι₂ -
      spikeWishartRSFreeEntropy μ₁ μ₂ lam (Fintype.card ι₁ / Fintype.card ι₂)| ≤
    |separableFreeEntropy ((Measure.pi fun _ : ι₁ => μ₁.map g₁).prod
          (Measure.pi fun _ : ι₂ => μ₂.map g₂))
        (fun _ => 1) (fun k x => spikeWishartSignal lam x k) / Fintype.card ι₂ -
      spikeWishartRSFreeEntropy (μ₁.map g₁) (μ₂.map g₂) lam (Fintype.card ι₁ / Fintype.card ι₂)| +
    lam * (Fintype.card ι₁ / Fintype.card ι₂) * (√((∫ x, x ^ 2 ∂μ₁) * ∫ x, x ^ 2 ∂μ₂) *
        √(2 * ((∫ x, (x - g₁ x) ^ 2 ∂μ₁) * (∫ x, x ^ 2 ∂μ₂) +
          (∫ x, x ^ 2 ∂μ₁) * ∫ x, (x - g₂ x) ^ 2 ∂μ₂)) +
      ((∫ x, x ^ 2 ∂μ₂) * (√(∫ x, x ^ 2 ∂μ₁) * √(∫ x, (x - g₁ x) ^ 2 ∂μ₁)) +
        (∫ x, x ^ 2 ∂μ₁) * (√(∫ x, x ^ 2 ∂μ₂) * √(∫ x, (x - g₂ x) ^ 2 ∂μ₂)))) := by
  have hn : (0 : ℝ) < Fintype.card ι₂ := Nat.cast_pos.2 Fintype.card_pos
  have hsig (ν : Measure ((ι₁ → ℝ) × (ι₂ → ℝ))) :
      separableFreeEntropy ν (fun _ => 1) (fun k x => spikeWishartSignal lam x k) =
        separableFreeEntropy ν (fun _ => √(lam / Fintype.card ι₂))
          fun (k : ι₁ × ι₂) x => x.1 k.1 * x.2 k.2 :=
    separableFreeEntropy_congr_mul ν fun k x => by rw [spikeWishartSignal_def, one_mul, mul_assoc]
  simp only [hsig]
  have hF := div_le_div_of_nonneg_right (abs_separableFreeEntropy_sub_map_le (ι₁ := ι₁) (ι₂ := ι₂)
    hg₁ hg₂ hgx₁ hgx₂ h₁ h₂ (div_nonneg hlam hn.le)) hn.le
  have hRS := abs_spikeWishartRSFreeEntropy_sub_map_le hg₁ hg₂ hgx₁ hgx₂ h₁ h₂ hlam
    (α := Fintype.card ι₁ / Fintype.card ι₂) (by positivity)
  rw [← abs_of_pos hn, ← abs_div, abs_of_pos hn, sub_div] at hF
  have hcoef (a : ℝ) : lam / Fintype.card ι₂ * (Fintype.card ι₁ * Fintype.card ι₂) * a /
      Fintype.card ι₂ = lam * (Fintype.card ι₁ / Fintype.card ι₂) * a := by field_simp
  rw [hcoef] at hF
  have h1 := abs_le.1 hF
  have h2 := abs_le.1 hRS
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith [neg_abs_le (separableFreeEntropy ((Measure.pi fun _ : ι₁ => μ₁.map g₁).prod
      (Measure.pi fun _ : ι₂ => μ₂.map g₂)) (fun _ => √(lam / Fintype.card ι₂))
        (fun (k : ι₁ × ι₂) x => x.1 k.1 * x.2 k.2) / Fintype.card ι₂ - spikeWishartRSFreeEntropy
          (μ₁.map g₁) (μ₂.map g₂) lam (Fintype.card ι₁ / Fintype.card ι₂))]
  · linarith [le_abs_self (separableFreeEntropy ((Measure.pi fun _ : ι₁ => μ₁.map g₁).prod
      (Measure.pi fun _ : ι₂ => μ₂.map g₂)) (fun _ => √(lam / Fintype.card ι₂))
        (fun (k : ι₁ × ι₂) x => x.1 k.1 * x.2 k.2) / Fintype.card ι₂ - spikeWishartRSFreeEntropy
          (μ₁.map g₁) (μ₂.map g₂) lam (Fintype.card ι₁ / Fintype.card ι₂))]

end Contraction

variable {κ : Type*} {l : Filter κ} {ι₁ ι₂ : κ → Type*} [∀ i, Fintype (ι₁ i)]
  [∀ i, Fintype (ι₂ i)]

/-- **The free entropy of the spiked Wishart model.** Let `ι₁ i` and `ι₂ i` be finite index sets
with `|ι₁ i| → ∞` and bounded aspect ratio `|ι₁ i| / |ι₂ i|`. For priors with finite second moments
the free entropy per `|ι₂ i|` minus the replica-symmetric formula at this aspect ratio tends to
zero. -/
theorem tendsto_freeEntropy_sub_spikeWishart [∀ i, Nonempty (ι₂ i)]
    (h₁ : Integrable (fun x => x ^ 2) μ₁) (h₂ : Integrable (fun x => x ^ 2) μ₂) (hlam : 0 ≤ lam)
    {A : ℝ} (hA : ∀ᶠ i in l, (Fintype.card (ι₁ i) : ℝ) / Fintype.card (ι₂ i) ≤ A)
    (hcard : Tendsto (fun i => Fintype.card (ι₁ i)) l atTop) :
    Tendsto (fun i => separableFreeEntropy
        ((Measure.pi fun _ : ι₁ i => μ₁).prod (Measure.pi fun _ : ι₂ i => μ₂)) (fun _ => 1)
        (fun k x => spikeWishartSignal lam x k) / Fintype.card (ι₂ i) -
      spikeWishartRSFreeEntropy μ₁ μ₂ lam (Fintype.card (ι₁ i) / Fintype.card (ι₂ i))) l
      (𝓝 0) := by
  have t₁ := tendsto_integral_sq_sub_truncation h₁
  have t₂ := tendsto_integral_sq_sub_truncation h₂
  have herr := ((((((t₁.mul_const (∫ x, x ^ 2 ∂μ₂)).add (t₂.const_mul (∫ x, x ^ 2 ∂μ₁))).const_mul
    2).sqrt).const_mul (√((∫ x, x ^ 2 ∂μ₁) * ∫ x, x ^ 2 ∂μ₂))).add
    (((t₁.sqrt.const_mul (√(∫ x, x ^ 2 ∂μ₁))).const_mul (∫ x, x ^ 2 ∂μ₂)).add
      ((t₂.sqrt.const_mul (√(∫ x, x ^ 2 ∂μ₂))).const_mul (∫ x, x ^ 2 ∂μ₁)))).const_mul (lam * A)
  simp only [zero_mul, mul_zero, add_zero, sqrt_zero] at herr
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨L, hL0, hL⟩ := ((eventually_ge_atTop 0).and
    (herr.eventually_lt_const (half_pos hε))).exists
  have hg : Measurable fun x : ℝ => max (-L) (min L x) := by fun_prop
  have hgx (x : ℝ) : |max (-L) (min L x)| ≤ |x| := TauCeti.abs_max_min_le_abs hL0 x
  have hP (μ : Measure ℝ) [IsProbabilityMeasure μ] :
      IsProbabilityMeasure (μ.map fun x => max (-L) (min L x)) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  have hb (μ : Measure ℝ) : ∀ᵐ x ∂μ.map (fun x => max (-L) (min L x)), |x| ≤ L :=
    (ae_map_iff hg.aemeasurable (measurableSet_le (by fun_prop) (by fun_prop))).2
      (ae_of_all _ fun x => abs_max_neg_min_left_le hL0 x)
  have := hP μ₁
  have := hP μ₂
  filter_upwards [hA, Metric.tendsto_nhds.1 (tendsto_freeEntropy_sub_spikeWishart_of_ae_abs_le
    (hb μ₁) (hb μ₂) hlam hA hcard) _ (half_pos hε)] with i hi h
  rw [Real.dist_eq, sub_zero] at h ⊢
  refine ((abs_freeEntropy_sub_spikeWishart_le hg hg hgx hgx h₁ h₂ hlam).trans_lt
    (add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi hlam)
      (by positivity)))).trans ?_
  linarith only [hL]

/-- **The limit of the free entropy of the spiked Wishart model.** For priors with finite
second moments and index sets with `|ι₁ i| → ∞` and `|ι₁ i| / |ι₂ i| → α`, the free entropy per
`|ι₂ i|` tends to `sup_{q₂} inf_{q₁} (ψ₂(lam α q₁) + α ψ₁(lam q₂) - lam α q₁ q₂ / 2)`. -/
theorem tendsto_freeEntropy_spikeWishart [∀ i, Nonempty (ι₂ i)]
    (h₁ : Integrable (fun x => x ^ 2) μ₁) (h₂ : Integrable (fun x => x ^ 2) μ₂) (hlam : 0 ≤ lam)
    {α : ℝ} (hα : Tendsto (fun i => (Fintype.card (ι₁ i) : ℝ) / Fintype.card (ι₂ i)) l (𝓝 α))
    (hcard : Tendsto (fun i => Fintype.card (ι₁ i)) l atTop) :
    Tendsto (fun i => separableFreeEntropy
        ((Measure.pi fun _ : ι₁ i => μ₁).prod (Measure.pi fun _ : ι₂ i => μ₂)) (fun _ => 1)
        (fun k x => spikeWishartSignal lam x k) / Fintype.card (ι₂ i)) l
      (𝓝 (spikeWishartRSFreeEntropy μ₁ μ₂ lam α)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  obtain ⟨C, hC⟩ := exists_forall_abs_spikeWishartRSFreeEntropy_sub_le h₁ h₂ hlam
  have hα0 : 0 ≤ α := ge_of_tendsto' hα fun i => by positivity
  have h1 := tendsto_freeEntropy_sub_spikeWishart h₁ h₂ hlam
    (hα.eventually_le_const (lt_add_one α)) hcard
  have h2 : Tendsto (fun i => spikeWishartRSFreeEntropy μ₁ μ₂ lam
      (Fintype.card (ι₁ i) / Fintype.card (ι₂ i))) l (𝓝 (spikeWishartRSFreeEntropy μ₁ μ₂ lam α)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun i => hC _ (by positivity) α hα0)
      (by simpa using ((hα.sub_const α).abs.const_mul C)))
  simpa using h1.add h2

/-- The second moment of one entry of the rank-one signal. -/
private theorem integral_sq_spikeWishartSignal {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (p : ι₁ × ι₂) : ∫ x, spikeWishartSignal 1 x p ^ 2
      ∂(Measure.pi fun _ : ι₁ => μ₁).prod (Measure.pi fun _ : ι₂ => μ₂) =
        (∫ x, x ^ 2 ∂μ₁) * (∫ x, x ^ 2 ∂μ₂) / Fintype.card ι₂ := by
  simp only [spikeWishartSignal_def, mul_assoc, mul_pow (√_)]
  rw [integral_const_mul, integral_sq_mul_prod_pi, sq_sqrt (by positivity), one_div_mul_eq_div]

/-- The rank-one signal of priors with finite second moments has second moments. -/
private theorem memLp_two_spikeWishartSignal {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (h₁ : Integrable (fun x => x ^ 2) μ₁) (h₂ : Integrable (fun x => x ^ 2) μ₂) (p : ι₁ × ι₂) :
    MemLp (fun x => spikeWishartSignal 1 x p) 2
      ((Measure.pi fun _ : ι₁ => μ₁).prod (Measure.pi fun _ : ι₂ => μ₂)) := by
  simp only [spikeWishartSignal_def, mul_assoc]
  exact (memLp_two_mul_prod_pi h₁ h₂ p).const_mul _

/-- **The limit of the mutual information of the spiked Wishart model.** Let the priors have finite
second moments. The mutual information between the rank-one signal and the observation, per
`|ι₂ i|`, tends to `lam α E[u²] E[v²] / 2` minus the limit of the free entropy. -/
theorem tendsto_gaussianChannelMutualInfo_spikeWishart [∀ i, Nonempty (ι₂ i)]
    [∀ i, DecidableEq (ι₁ i)] [∀ i, DecidableEq (ι₂ i)] (h₁ : Integrable (fun x => x ^ 2) μ₁)
    (h₂ : Integrable (fun x => x ^ 2) μ₂) (hlam : 0 < lam) {α : ℝ}
    (hα : Tendsto (fun i => (Fintype.card (ι₁ i) : ℝ) / Fintype.card (ι₂ i)) l (𝓝 α))
    (hcard : Tendsto (fun i => Fintype.card (ι₁ i)) l atTop) :
    Tendsto (fun i => gaussianChannelMutualInfo
        (((Measure.pi fun _ : ι₁ i => μ₁).prod (Measure.pi fun _ : ι₂ i => μ₂)).map
          fun x => WithLp.toLp 2 (spikeWishartSignal 1 x)) lam / Fintype.card (ι₂ i)) l
      (𝓝 (lam * α * (∫ x, x ^ 2 ∂μ₁) * (∫ x, x ^ 2 ∂μ₂) / 2 -
        spikeWishartRSFreeEntropy μ₁ μ₂ lam α)) := by
  refine (((((hα.const_mul lam).mul_const _).mul_const _).div_const 2).sub
    (tendsto_freeEntropy_spikeWishart h₁ h₂ hlam.le hα hcard)).congr fun i => Eq.symm ?_
  have hn : (Fintype.card (ι₂ i) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine (congrArg (· / _) (gaussianChannelMutualInfo_map_toLp
    (fun p => by simp only [spikeWishartSignal_def]; fun_prop)
    (memLp_two_spikeWishartSignal h₁ h₂) hlam)).trans ?_
  simp only [integral_sq_spikeWishartSignal, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
  rw [sub_div, separableFreeEntropy_congr_mul _ (a' := fun _ => 1)
    (u' := fun k x => spikeWishartSignal lam x k) fun k x => by
      rw [spikeWishartSignal_def, spikeWishartSignal_def, div_eq_mul_one_div lam,
        sqrt_mul hlam.le]
      ring]
  congr 1
  field_simp

end ProbabilityTheory

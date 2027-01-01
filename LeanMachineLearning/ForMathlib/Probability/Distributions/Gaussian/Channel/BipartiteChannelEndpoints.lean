/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannelEndpoints
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.BipartiteChannel
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannelProduct
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeEndpoints
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSE
import TauCeti.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableIMMSE

/-!
# The end points of the interpolation of the bipartite Gaussian channel

For i.i.d. bounded priors the bipartite channel is a spiked Wishart model at `(t, a, b) = (0, 0, 0)`
and a family of independent scalar channels at `t = 1`. In between, small changes of the ratios `a`
and `b` of the side channels change the free entropy little.

## Main results

* `ProbabilityTheory.bipartiteFreeEntropy_sub_mem_Icc`: monotonicity and the Lipschitz bound in the
  ratios of the side channels.
* `ProbabilityTheory.bipartiteFreeEntropy_zero`: the spiked Wishart model.
* `ProbabilityTheory.bipartiteFreeEntropy_one`: the scalar channels.
-/

@[expose] public section

open MeasureTheory Real Set

namespace ProbabilityTheory

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- The free entropy of the bipartite channel is nondecreasing and Lipschitz in the
signal-to-noise ratios of the two side channels. -/
theorem bipartiteFreeEntropy_sub_mem_Icc {α : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    [Nonempty α] {ν : Measure α} [IsProbabilityMeasure ν] {v₁ : ι₁ → α → ℝ} {v₂ : ι₂ → α → ℝ}
    {B lam : ℝ} (hv₁ : ∀ j, Measurable (v₁ j)) (hv₂ : ∀ i, Measurable (v₂ i)) (hB : 1 ≤ B)
    (hb₁ : ∀ j x, |v₁ j x| ≤ B) (hb₂ : ∀ i x, |v₂ i x| ≤ B) (hlam : 0 ≤ lam) {t a b a' b' : ℝ}
    (ht : t ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (haa : a ≤ a') (hbb : b ≤ b') :
    bipartiteFreeEntropy ν v₁ v₂ lam (t, a', b') - bipartiteFreeEntropy ν v₁ v₂ lam (t, a, b) ∈
      Icc 0 (Fintype.card ι₁ / Fintype.card ι₂ * ((lam * (a' - a) + (b' - b)) * B ^ 4 / 2)) := by
  have hub := abs_bipartiteFeature_le hB hb₁ hb₂
  have hm := measurable_bipartiteFeature hv₁ hv₂
  have h2 (k) : MemLp (bipartiteFeature v₁ v₂ k) 2 ν :=
    .of_bound (hm k).aestronglyMeasurable (B ^ 2) (ae_of_all _ (hub k))
  have hsq (k) : ∫ x, bipartiteFeature v₁ v₂ k x ^ 2 ∂ν ≤ (B ^ 2) ^ 2 :=
    (integral_mono (h2 k).integrable_sq (integrable_const _) fun x =>
      sq_le_sq' (abs_le.1 (hub k x)).1 (abs_le.1 (hub k x)).2).trans_eq (by simp)
  have hle (k) : bipartiteRatio ι₁ ι₂ lam (t, a, b) k ≤ bipartiteRatio ι₁ ι₂ lam (t, a', b') k := by
    rcases k with (p | i) | j <;> simp only [bipartiteRatio_def, Sum.elim_inl, Sum.elim_inr]
    exacts [le_rfl, mul_le_mul_of_nonneg_left haa (by positivity), hbb]
  have h := separableFreeEntropy_sqrt_sub_mem_Icc (ν := ν) hm h2
    (t := bipartiteRatio ι₁ ι₂ lam (t, a, b)) (fun k => ?_) hle
  · simp only [bipartiteFreeEntropy_def, ← sub_div]
    refine ⟨div_nonneg h.1 (Nat.cast_nonneg _), (div_le_div_of_nonneg_right (h.2.trans
      (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hsq k)
        (div_nonneg (sub_nonneg.2 (hle k)) zero_le_two))) (Nat.cast_nonneg _)).trans_eq ?_⟩
    simp only [bipartiteRatio_def, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sub_self,
      zero_mul, zero_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_zero,
      zero_add]
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card ι₂)).eq_or_lt' with h0 | h0
    · simp [h0]
    · field_simp
  · have := sub_nonneg.2 ht
    rcases k with (p | i) | j <;> simp only [bipartiteRatio_def, Sum.elim_inl, Sum.elim_inr] <;>
      positivity

variable {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {f : ℝ → ℝ}

/-- The product prior on `ι₁ ⊕ ι₂` as a product of two product priors. -/
private theorem measurePreserving_sumElim : MeasurePreserving
    (fun x : ι₁ ⊕ ι₂ → ℝ => (fun j => x (.inl j), fun i => x (.inr i)))
    (Measure.pi (Sum.elim (fun _ : ι₁ => μ₁) fun _ : ι₂ => μ₂))
    ((Measure.pi fun _ : ι₁ => μ₁).prod (Measure.pi fun _ : ι₂ => μ₂)) := by
  have (k : ι₁ ⊕ ι₂) : IsProbabilityMeasure (Sum.elim (fun _ => μ₁) (fun _ => μ₂) k) := by
    cases k <;> simpa using ‹_›
  exact measurePreserving_sumPiEquivProdPi (X := fun _ => ℝ)
    (Sum.elim (fun _ : ι₁ => μ₁) fun _ : ι₂ => μ₂)

/-- **The start of the interpolation is the spiked Wishart model.** The features `f` may be
replaced by the coordinates if `f` is the identity on the support of the priors. -/
theorem bipartiteFreeEntropy_zero (hf : Measurable f) (hμ₁ : ∀ᵐ x ∂μ₁, f x = x)
    (hμ₂ : ∀ᵐ x ∂μ₂, f x = x) (lam : ℝ) :
    bipartiteFreeEntropy (Measure.pi (Sum.elim (fun _ : ι₁ => μ₁) fun _ : ι₂ => μ₂))
        (fun j x => f (x (.inl j))) (fun i x => f (x (.inr i))) lam (0, 0, 0) =
      separableFreeEntropy ((Measure.pi fun _ : ι₁ => μ₁).prod (Measure.pi fun _ : ι₂ => μ₂))
        (fun _ : ι₁ × ι₂ => √(lam / Fintype.card ι₂)) (fun p x => x.1 p.1 * x.2 p.2) /
          Fintype.card ι₂ := by
  have (k : ι₁ ⊕ ι₂) : IsProbabilityMeasure (Sum.elim (fun _ => μ₁) (fun _ => μ₂) k) := by
    cases k <;> simpa using ‹_›
  have hv₁ (j : ι₁) : Measurable fun x : ι₁ ⊕ ι₂ → ℝ => f (x (.inl j)) :=
    hf.comp (measurable_pi_apply _)
  have hv₂ (i : ι₂) : Measurable fun x : ι₁ ⊕ ι₂ → ℝ => f (x (.inr i)) :=
    hf.comp (measurable_pi_apply _)
  have hae : ∀ᵐ x ∂Measure.pi (Sum.elim (fun _ : ι₁ => μ₁) fun _ : ι₂ => μ₂), ∀ k, f (x k) = x k :=
    Measure.ae_pi_of_ae (p := fun _ x => f x = x) fun k => by cases k <;> assumption
  have hT := measurePreserving_sumElim (ι₁ := ι₁) (ι₂ := ι₂) (μ₁ := μ₁) (μ₂ := μ₂)
  -- The side observations have strength zero, so only the products remain.
  have h0 := separableFreeEntropy_congr_mul
    (Measure.pi (Sum.elim (fun _ : ι₁ => μ₁) fun _ : ι₂ => μ₂))
    (a := fun k => √(bipartiteRatio ι₁ ι₂ lam (0, 0, 0) k))
    (a' := Sum.elim (Sum.elim (fun _ => √(lam / Fintype.card ι₂)) fun _ => 0) fun _ => 0)
    (u := bipartiteFeature (fun j x => f (x (.inl j))) fun i x => f (x (.inr i)))
    (u' := bipartiteFeature (fun j x => f (x (.inl j))) fun i x => f (x (.inr i)))
    fun k x => by rcases k with (p | i) | j <;> simp [bipartiteRatio_def]
  have h1 := separableFreeEntropy_congr_ae (hae.mono fun x hx (p : ι₁ × ι₂) =>
    show f (x (.inl p.1)) * f (x (.inr p.2)) = x (.inl p.1) * x (.inr p.2) by rw [hx, hx])
    fun _ => √(lam / Fintype.card ι₂)
  rw [bipartiteFeature_def, separableFreeEntropy_elim_zero_right fun k => by
      rcases k with p | i
      exacts [(hv₁ p.1).mul (hv₂ p.2), hv₂ i],
    separableFreeEntropy_elim_zero_right (u₁ := fun (p : ι₁ × ι₂) (x : ι₁ ⊕ ι₂ → ℝ) =>
      f (x (.inl p.1)) * f (x (.inr p.2))) fun p => (hv₁ p.1).mul (hv₂ p.2), h1] at h0
  rw [bipartiteFreeEntropy_def, bipartiteFeature_def, h0]
  exact congrArg (· / _) (separableFreeEntropy_comp_of_measurePreserving hT
    (u := fun (p : ι₁ × ι₂) x => x.1 p.1 * x.2 p.2) (fun p => by fun_prop) _)

/-- The free entropy of `|ι|` independent scalar channels, for a feature `f` that is the identity on
the support of the prior. -/
private theorem separableFreeEntropy_comp_eval_eq_mul {ι : Type*} [Fintype ι]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {R s : ℝ} (hfb : ∀ x, |f x| ≤ R)
    (hμ : ∀ᵐ x ∂μ, f x = x) (hs : 0 ≤ s) :
    separableFreeEntropy (Measure.pi fun _ : ι => μ) (fun _ => √s) (fun i x => f (x i)) =
      Fintype.card ι * scalarChannelFreeEntropy μ s := by
  rw [separableFreeEntropy_congr_ae (u' := fun i x => x i)
      (Measure.ae_pi_of_ae (p := fun _ x => f x = x) fun _ => hμ),
    separableFreeEntropy_site_eq_mul (.of_bound aestronglyMeasurable_id R
      (hμ.mono fun x hx => (congrArg _ hx).symm.trans_le (hfb x))) hs]

/-- **The end of the interpolation are independent scalar channels.** -/
theorem bipartiteFreeEntropy_one [Nonempty ι₁] [Nonempty ι₂] {R : ℝ} (hf : Measurable f)
    (hfb : ∀ x, |f x| ≤ R) (hμ₁ : ∀ᵐ x ∂μ₁, f x = x) (hμ₂ : ∀ᵐ x ∂μ₂, f x = x) {lam a b : ℝ}
    (hlam : 0 ≤ lam) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    bipartiteFreeEntropy (Measure.pi (Sum.elim (fun _ : ι₁ => μ₁) fun _ : ι₂ => μ₂))
        (fun j x => f (x (.inl j))) (fun i x => f (x (.inr i))) lam (1, a, b) =
      scalarChannelFreeEntropy μ₂ (lam * (Fintype.card ι₁ / Fintype.card ι₂) * a) +
        Fintype.card ι₁ / Fintype.card ι₂ * scalarChannelFreeEntropy μ₁ b := by
  have hn : (Fintype.card ι₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hT := (Measure.measurePreserving_swap.comp (measurePreserving_sumElim (ι₁ := ι₁)
    (ι₂ := ι₂) (μ₁ := μ₁) (μ₂ := μ₂)))
  have hm₂ (k : ι₁ × ι₂ ⊕ ι₂) : Measurable (Sum.elim (fun _ _ => 0) (fun i x => f (x i)) k :
      (ι₂ → ℝ) → ℝ) := by
    rcases k with p | i
    exacts [measurable_const, hf.comp (measurable_pi_apply i)]
  have hm₁ (j : ι₁) : Measurable fun x : ι₁ → ℝ => f (x j) := hf.comp (measurable_pi_apply j)
  have h := separableFreeEntropy_comp_of_measurePreserving hT
    (u := Sum.elim (fun (k : ι₁ × ι₂ ⊕ ι₂) x => Sum.elim (fun _ _ => 0) (fun i x => f (x i)) k x.1)
      fun j x => f (x.2 j)) (fun k => ?_)
    (Sum.elim (Sum.elim (fun _ => 0) fun _ =>
      √(lam * (Fintype.card ι₁ / Fintype.card ι₂) * a)) fun _ => √b)
  · rw [separableFreeEntropy_prod hm₂ hm₁ (fun k => ?_)
      (fun j => .of_bound (hm₁ j).aestronglyMeasurable R (ae_of_all _ fun x => hfb _)),
      separableFreeEntropy_elim_zero_left (u₂ := fun i (x : ι₂ → ℝ) => f (x i))
        fun i => hf.comp (measurable_pi_apply i),
      separableFreeEntropy_comp_eval_eq_mul hfb hμ₂ (by positivity),
      separableFreeEntropy_comp_eval_eq_mul hfb hμ₁ hb] at h
    · rw [bipartiteFreeEntropy_def, separableFreeEntropy_congr_mul _ fun k x => ?_, h]
      · field_simp
      · rcases k with (p | i) | j <;> simp [bipartiteRatio_def, bipartiteFeature_def]
    · rcases k with p | i
      exacts [.zero, .of_bound (hm₂ (.inr i)).aestronglyMeasurable R (ae_of_all _ fun x => hfb _)]
  · rcases k with k | j
    exacts [(hm₂ k).comp measurable_fst, (hm₁ j).comp measurable_snd]

end ProbabilityTheory

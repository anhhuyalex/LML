/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.Combinatorics.SetFamily.VCDimSet
import LeanMachineLearning.ForMathlib.Combinatorics.VCDimCovering
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.SubgraphSymmDiff
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Covering numbers of a class of functions with an envelope and a finite pseudodimension

Let `F` be a class of real functions whose subgraphs `{(x, t) | t < f x}` have VC dimension at most
`d`, and let `e` be an envelope: `|f| ≤ e` almost everywhere for each `f ∈ F`. Then, for
`1 ≤ p < ∞`, the class has an `ε ‖e‖_p`-net in `L^p(μ)`, whose size depends on `p`, `d` and `ε`
only. The measure `μ` is arbitrary, and nothing is assumed about `‖e‖_p`.

The subgraphs differ only inside `B = {(x, t) | |t| ≤ e x}`. Let `ν` be the product of the measure
with density `e ^ (p - 1)` and Lebesgue measure, conditioned on `B`. Since
`|f - g| ^ p ≤ (2 e) ^ (p - 1) |f - g|`, the `p`-th power of the distance of `f` and `g` is at most
`2 ^ p ‖e‖_p ^ p` times the `ν`-measure of the symmetric difference of their subgraphs. So the
bound for classes of sets applies. For classes which are bounded by a constant, and for `p ≥ 2`,
`FunctionClass.exists_finset_cover_of_shatters_card_le` needs only the combinatorial dimension at a
scale proportional to `ε`, but has a larger exponent.

## Main results

* `FunctionClass.exists_finset_eLpNorm_sub_le_of_vcDimSet_subgraph_le`: the covering bound.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.12(a).
* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*, Springer
  (1996), Theorem 2.6.7.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 13.13.
-/

public section

open Finset MeasureTheory Real
open scoped ENNReal symmDiff

namespace FunctionClass

variable {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} {e : X → ℝ} {q : ℝ}

/-- The mass of the region below the envelope. -/
private lemma withDensity_prod_volume_abs_le (he : AEMeasurable e μ) (hq : 1 ≤ q) :
    (μ.withDensity fun x ↦ ‖e x‖ₑ ^ (q - 1)).prod volume {p : X × ℝ | |p.2| ≤ |e p.1|} =
      2 * ∫⁻ x, ‖e x‖ₑ ^ q ∂μ := by
  have hw : AEMeasurable (fun x ↦ ‖e x‖ₑ ^ (q - 1)) μ := he.eNorm.pow_const _
  have he' := he.mono_ac (withDensity_absolutelyContinuous μ fun x ↦ ‖e x‖ₑ ^ (q - 1))
  have he'' : AEMeasurable (fun p : X × ℝ ↦ |e p.1|)
      ((μ.withDensity fun x ↦ ‖e x‖ₑ ^ (q - 1)).prod volume) :=
    continuous_abs.measurable.comp_aemeasurable he'.comp_fst
  have hB : NullMeasurableSet {p : X × ℝ | |p.2| ≤ |e p.1|}
      ((μ.withDensity fun x ↦ ‖e x‖ₑ ^ (q - 1)).prod volume) :=
    nullMeasurableSet_le (continuous_abs.measurable.comp measurable_snd).aemeasurable he''
  rw [Measure.prod_apply₀ hB]
  have h (x : X) : volume (Prod.mk x ⁻¹' {p : X × ℝ | |p.2| ≤ |e p.1|}) = 2 * ‖e x‖ₑ := by
    have h1 : Prod.mk x ⁻¹' {p : X × ℝ | |p.2| ≤ |e p.1|} = Set.Icc (-|e x|) |e x| := by
      ext t
      simp [abs_le]
    rw [h1, Real.volume_Icc, sub_neg_eq_add, ← two_mul, ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_ofNat, Real.eNorm_eq_ofReal_abs]
  simp only [h]
  rw [lintegral_withDensity_eq_lintegral_mul₀ hw (he.eNorm.const_mul 2),
    ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine lintegral_congr fun x ↦ ?_
  rw [Pi.mul_apply, ENNReal.rpow_eq_mul_rpow_sub_one _ hq]
  ring

/-- The symmetric difference of the subgraphs of two functions with the envelope `e` is, up to a
null set, below the envelope. -/
private lemma symmDiff_subgraph_ae_le (w : X → ℝ≥0∞) {f g : X → ℝ}
    (hf : ∀ᵐ x ∂μ, |f x| ≤ e x) (hg : ∀ᵐ x ∂μ, |g x| ≤ e x) :
    ∀ᵐ p ∂(μ.withDensity w).prod volume,
      p ∈ {p : X × ℝ | p.2 < f p.1} ∆ {p | p.2 < g p.1} → p ∈ {p : X × ℝ | |p.2| ≤ |e p.1|} := by
  have h := (withDensity_absolutelyContinuous μ w).ae_le (hf.and hg)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with p ⟨hp1, hp2⟩ hp
  have h1 := abs_le.1 hp1
  have h2 := abs_le.1 hp2
  refine le_trans ?_ (le_abs_self _)
  rcases hp with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp only [Set.mem_ofPred_eq, not_lt] at h3 h4 <;>
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The weighted distance of two functions with the envelope `e` is the mass of the part of the
symmetric difference of their subgraphs below the envelope. -/
private lemma lintegral_mul_enorm_sub_eq {w : X → ℝ≥0∞} (hw : AEMeasurable w μ)
    {f g : X → ℝ} (hfm : AEMeasurable f μ) (hgm : AEMeasurable g μ)
    (hf : ∀ᵐ x ∂μ, |f x| ≤ e x) (hg : ∀ᵐ x ∂μ, |g x| ≤ e x) :
    ∫⁻ x, w x * ‖f x - g x‖ₑ ∂μ =
      ((μ.withDensity w).prod volume).restrict {p : X × ℝ | |p.2| ≤ |e p.1|}
        ({p | p.2 < f p.1} ∆ {p | p.2 < g p.1}) := by
  have hac := withDensity_absolutelyContinuous μ w
  have hD := (hfm.mono_ac hac).nullMeasurableSet_subgraph.symmDiff
    (hgm.mono_ac hac).nullMeasurableSet_subgraph
  rw [Measure.restrict_apply₀ (hD.mono_ac Measure.restrict_le_self.absolutelyContinuous),
    ← Measure.withDensity_prod_volume_symmDiff_subgraph hw hfm hgm]
  refine measure_congr ((symmDiff_subgraph_ae_le w hf hg).mono fun p hp ↦ ?_)
  exact ⟨fun h ↦ ⟨h, hp h⟩, fun h ↦ h.1⟩

/-- The distance in `L^q` is bounded by a weighted distance in `L¹`. -/
private lemma lintegral_enorm_sub_rpow_le (hq : 1 ≤ q) {f g : X → ℝ}
    (hf : ∀ᵐ x ∂μ, |f x| ≤ e x) (hg : ∀ᵐ x ∂μ, |g x| ≤ e x) :
    ∫⁻ x, ‖f x - g x‖ₑ ^ q ∂μ ≤ 2 ^ (q - 1) * ∫⁻ x, ‖e x‖ₑ ^ (q - 1) * ‖f x - g x‖ₑ ∂μ := by
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono_ae ?_
  filter_upwards [hf, hg] with x hx hx'
  have h1 : ‖f x - g x‖ₑ ≤ 2 * ‖e x‖ₑ := by
    have h2 (y : ℝ) (hy : |y| ≤ e x) : ‖y‖ₑ ≤ ‖e x‖ₑ := by
      simpa only [Real.eNorm_eq_ofReal_abs] using
        ENNReal.ofReal_le_ofReal (hy.trans (le_abs_self _))
    exact eNorm_sub_le.trans ((add_le_add (h2 _ hx) (h2 _ hx')).trans_eq (two_mul _).symm)
  calc ‖f x - g x‖ₑ ^ q = ‖f x - g x‖ₑ ^ (q - 1) * ‖f x - g x‖ₑ :=
        by rw [ENNReal.rpow_eq_mul_rpow_sub_one _ hq, mul_comm]
    _ ≤ (2 * ‖e x‖ₑ) ^ (q - 1) * ‖f x - g x‖ₑ := by gcongr
    _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.2 hq), mul_assoc]

/-- The covering bound if the envelope has a finite and positive norm. -/
private lemma exists_finset_lintegral_le {F : Set (X → ℝ)} {d : ℕ} (hq : 1 ≤ q)
    (hd : ((fun f : X → ℝ ↦ {p : X × ℝ | p.2 < f p.1}) '' F).vcDimSet ≤ d)
    (hm : ∀ f ∈ F, AEMeasurable f μ) (he : AEMeasurable e μ)
    (hbound : ∀ f ∈ F, ∀ᵐ x ∂μ, |f x| ≤ e x) {ε δ : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) (hδ : 0 < δ)
    (h0 : ∫⁻ x, ‖e x‖ₑ ^ q ∂μ ≠ 0) (htop : ∫⁻ x, ‖e x‖ₑ ^ q ∂μ ≠ ∞) :
    ∃ G : Finset (X → ℝ), (G : Set (X → ℝ)) ⊆ F ∧
      log #G ≤ (2 + δ) * d * log (2 * √(1 + 2 / δ) / (ε / 2) ^ (q / 2)) ∧
      ∀ f ∈ F, ∃ g ∈ G,
        ∫⁻ x, ‖f x - g x‖ₑ ^ q ∂μ ≤ ENNReal.ofReal ε ^ q * ∫⁻ x, ‖e x‖ₑ ^ q ∂μ := by
  classical
  set I := ∫⁻ x, ‖e x‖ₑ ^ q ∂μ
  set w : X → ℝ≥0∞ := fun x ↦ ‖e x‖ₑ ^ (q - 1)
  set M := (μ.withDensity w).prod (volume : Measure ℝ)
  set B : Set (X × ℝ) := {p | |p.2| ≤ |e p.1|}
  set A : (X → ℝ) → Set (X × ℝ) := fun f ↦ {p | p.2 < f p.1}
  have hMB : M B = 2 * I := withDensity_prod_volume_abs_le he hq
  have hI0 : 2 * I ≠ 0 := mul_ne_zero two_ne_zero h0
  have hI : 2 * I ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top htop
  have hac := withDensity_absolutelyContinuous μ w
  let ν : Measure (X × ℝ) := (2 * I)⁻¹ • M.restrict B
  have hν : IsProbabilityMeasure ν := ⟨by
    simp [ν, hMB, ENNReal.inv_mul_cancel hI0 hI]⟩
  have hmA (f : X → ℝ) (hf : f ∈ F) : NullMeasurableSet (A f) M :=
    ((hm f hf).mono_ac hac).nullMeasurableSet_subgraph
  have hνM : ν ≪ M := Measure.smul_absolutelyContinuous.trans
    Measure.restrict_le_self.absolutelyContinuous
  obtain ⟨G, hG, hcard, hcov⟩ := Set.exists_finset_cover_of_vcDimSet_le (μ := ν) (C := A '' F)
    (by rintro _ ⟨f, hf, rfl⟩; exact (hmA f hf).mono_ac hνM) hd
    (ε := (ε / 2) ^ (q / 2)) (by positivity)
    ((rpow_le_one (by positivity) (by linarith) (by positivity)).trans one_le_two) hδ
  choose! s hsF hs using fun C (hC : C ∈ A '' F) ↦ hC
  refine ⟨G.image s, ?_, ?_, fun f hf ↦ ?_⟩
  · rw [coe_image]
    exact Set.image_subset_iff.2 fun C hC ↦ hsF C (hG hC)
  · refine le_of_eq_of_le ?_ hcard
    rw [card_image_of_injOn fun C hC D hD h ↦ by rw [← hs C (hG hC), h, hs D (hG hD)]]
  obtain ⟨C, hC, hlt⟩ := hcov _ (Set.mem_image_of_mem A hf)
  have hgF := hsF C (hG hC)
  refine ⟨s C, mem_image_of_mem s hC, ?_⟩
  rw [← hs C (hG hC)] at hlt
  have h1 : ∫⁻ x, w x * ‖f x - s C x‖ₑ ∂μ = 2 * I * ν (A f ∆ A (s C)) := by
    rw [lintegral_mul_enorm_sub_eq (he.eNorm.pow_const _) (hm f hf) (hm _ hgF) (hbound f hf)
      (hbound _ hgF), smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hI0 hI, one_mul]
  have h3 : ν (A f ∆ A (s C)) ≤ ENNReal.ofReal (ε / 2) ^ q := by
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_toReal (measure_ne_top ν _)]
    refine ENNReal.ofReal_le_ofReal (hlt.le.trans_eq ?_)
    rw [← rpow_natCast, ← rpow_mul (by positivity), Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero]
  calc _ ≤ 2 ^ (q - 1) * (2 * I * ENNReal.ofReal (ε / 2) ^ q) :=
        (lintegral_enorm_sub_rpow_le hq (hbound f hf) (hbound _ hgF)).trans (by rw [h1]; gcongr)
    _ = (2 * ENNReal.ofReal (ε / 2)) ^ q * I := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
        rw [ENNReal.rpow_eq_mul_rpow_sub_one 2 hq]
        ring
    _ = _ := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two,
          mul_div_cancel₀ _ two_ne_zero]

/-- **Covering numbers of a class with a finite pseudodimension and an envelope** (van der Vaart and
Wellner, Theorem 2.6.7; Boucheron, Lugosi and Massart, Exercise 13.13, for `p = 2`). Let the
subgraphs of the functions `f ∈ F` have VC dimension at most `d`, and let `|f| ≤ e` almost
everywhere for each `f ∈ F`. For `1 ≤ p < ∞`, `0 < ε ≤ 2` and `δ > 0`, at most
`(2 √(1 + 2 / δ) (2 / ε) ^ (p / 2)) ^ ((2 + δ) d)` functions of the class form an `ε ‖e‖_p`-net of
the class in `L^p(μ)`. -/
theorem exists_finset_eLpNorm_sub_le_of_vcDimSet_subgraph_le {F : Set (X → ℝ)} {d : ℕ}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hd : ((fun f : X → ℝ ↦ {p : X × ℝ | p.2 < f p.1}) '' F).vcDimSet ≤ d)
    (hm : ∀ f ∈ F, AEMeasurable f μ) (he : AEMeasurable e μ)
    (hbound : ∀ f ∈ F, ∀ᵐ x ∂μ, |f x| ≤ e x) {ε δ : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) (hδ : 0 < δ) :
    ∃ G : Finset (X → ℝ), (G : Set (X → ℝ)) ⊆ F ∧
      log #G ≤ (2 + δ) * d * log (2 * √(1 + 2 / δ) / (ε / 2) ^ (p.toReal / 2)) ∧
      ∀ f ∈ F, ∃ g ∈ G, eLpNorm (f - g) p μ ≤ ENNReal.ofReal ε * eLpNorm e p μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp_top hp
  have hq0 : 0 < p.toReal := by positivity
  by_cases h : ∫⁻ x, ‖e x‖ₑ ^ p.toReal ∂μ ≠ 0 ∧ ∫⁻ x, ‖e x‖ₑ ^ p.toReal ∂μ ≠ ∞
  · obtain ⟨G, hG, hcard, hcov⟩ := exists_finset_lintegral_le hq hd hm he hbound hε hε2 hδ h.1 h.2
    refine ⟨G, hG, hcard, fun f hf ↦ (hcov f hf).imp fun g hg ↦ ⟨hg.1, ?_⟩⟩
    have h1 := ENNReal.rpow_le_rpow hg.2 (one_div_nonneg.2 hq0.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hq0.ne', ENNReal.rpow_one] at h1
    rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top he.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
        ((hm f hf).sub (hm g (hG hg.1))).aestronglyMeasurable]
  -- If the norm of the envelope is zero or infinite, then one function is a net.
  have hlog : 0 ≤ (2 + δ) * d * log (2 * √(1 + 2 / δ) / (ε / 2) ^ (p.toReal / 2)) := by
    have h1 := one_le_sqrt.2 (le_add_of_nonneg_right (a := (1 : ℝ)) (by positivity : 0 ≤ 2 / δ))
    have h2 : (ε / 2) ^ (p.toReal / 2) ≤ 1 := rpow_le_one (by positivity) (by linarith)
      (by positivity)
    exact mul_nonneg (by positivity) (log_nonneg ((one_le_div (by positivity)).2 (by linarith)))
  rcases F.eq_empty_or_nonempty with rfl | ⟨g, hg⟩
  · exact ⟨∅, by simp, by simpa using hlog, by simp⟩
  refine ⟨{g}, by simpa using hg, by simpa using hlog, fun f hf ↦ ⟨g, mem_singleton_self g, ?_⟩⟩
  rcases not_and_or.1 h with h1 | h1 <;> rw [not_not] at h1
  · have h2 : e =ᵐ[μ] 0 := by
      refine ((lintegral_eq_zero_iff' (he.eNorm.pow_const _)).1 h1).mono fun x hx ↦ ?_
      simpa [ENNReal.rpow_eq_zero_iff, hq0, hq0.not_gt] using hx
    have h3 : f - g =ᵐ[μ] 0 := by
      filter_upwards [h2, hbound f hf, hbound g hg] with x hx hfx hgx
      rw [hx, Pi.zero_apply] at hfx hgx
      simp [abs_nonpos_iff.1 hfx, abs_nonpos_iff.1 hgx]
    rw [eLpNorm_congr_ae h3, eLpNorm_zero]
    exact zero_le
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top he.aestronglyMeasurable, h1,
      ENNReal.top_rpow_of_pos (by positivity), ENNReal.mul_top (by simpa using hε)]
    exact le_top

end FunctionClass

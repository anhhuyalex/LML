/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.UniformOn
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableISup
import LeanMachineLearning.ForMathlib.Probability.Concentration.SupLinearForm
import LeanMachineLearning.ForMathlib.Probability.Kernel.Composition.SelfNormalizedMean
import LeanMachineLearning.ForMathlib.Probability.UniformOn
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi.SwapCoords
import TauCeti.Probability.Moments.SubGaussian.ExponentialMoments
import TauCeti.Statistics.Learning.Risk.Basic

/-!
# Self-normalized deviations of the supremum of an empirical process

Let `Z = ⨆ t, ∑ i, f t i (z i)` for independent `z i`, let `z'` be an independent copy of `z`, and
let `V` be the mean over `z'` of `⨆ t, ∑ i, (f t i (z i) - f t i (z' i)) ^ 2`. Then
`(Z - 𝔼 Z) / √V` has Gaussian tails: neither the variables nor the variance proxy need a bound.

If the two samples are exchanged at a random set of indices, then the difference of the two suprema
is a difference of two suprema of affine forms in random signs. So it is sub-Gaussian with the
variance proxy `4 ⨆ t, ∑ i, (f t i (z i) - f t i (z' i)) ^ 2`, given the two samples.

## Main results

* `ProbabilityTheory.hasSubgaussianMGF_iSup_sum_ite_sub`: the exchange of two families of vectors.
* `ProbabilityTheory.measureReal_mul_sqrt_le_abs_iSup_sum_sub_integral_le`: the tail bound.
* `ProbabilityTheory.measureReal_two_mul_sqrt_le_abs_iSup_sum_sub_integral_le`: the bound
  `√2 exp (-x / 4)` for the deviation `2 √(x V)`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 12.3, there with the bound `4 exp (-x / 4)` for each tail.
* D. Panchenko, *Symmetrization approach to concentration inequalities for empirical processes*,
  Ann. Probab. 31 (2003).
-/

public section

open MeasureTheory Real Set TauCeti
open scoped NNReal ENNReal

namespace ProbabilityTheory

variable {T ι : Type*} [Fintype ι]

/-- The supremum of affine forms in random signs is sub-Gaussian about its mean. -/
private theorem hasSubgaussianMGF_iSup_add_sum_labelSign (r : T → ℝ) (b : T → ι → ℝ) {w : ℝ≥0}
    (hb : ∀ t, ∑ i, (2 * b t i) ^ 2 ≤ (w : ℝ)) :
    HasSubgaussianMGF (fun σ : ι → Bool ↦ (⨆ t, (r t + ∑ i, labelSign (σ i) * b t i)) -
      ∫ σ, ⨆ t, (r t + ∑ i, labelSign (σ i) * b t i)
        ∂Measure.pi fun _ : ι ↦ uniformOn (univ : Set Bool)) w
      (Measure.pi fun _ : ι ↦ uniformOn (univ : Set Bool)) := by
  have hm : Measurable labelSign := measurable_of_finite _
  have hmap : (Measure.pi fun _ : ι ↦ uniformOn (univ : Set Bool)).map
      (fun σ i ↦ labelSign (σ i)) =
        Measure.pi fun _ : ι ↦ (uniformOn (univ : Set Bool)).map labelSign :=
    Measure.pi_map_pi fun _ ↦ hm.aemeasurable
  have hbox : ∀ᵐ x ∂(uniformOn (univ : Set Bool)).map labelSign, x ∈ Icc (-1 : ℝ) 1 := by
    refine (ae_map_iff hm.aemeasurable (p := fun x ↦ x ∈ Icc (-1 : ℝ) 1) measurableSet_Icc).2 ?_
    exact ae_of_all _ fun σ ↦ abs_le.1 (abs_labelSign σ).le
  have hnorm (t : T) : ‖WithLp.toLp 2 (b t)‖ ≤ (NNReal.sqrt w / 2 : ℝ≥0) := by
    rw [EuclideanSpace.norm_eq, NNReal.coe_div, Real.coe_sqrt, NNReal.coe_ofNat,
      le_div_iff₀ two_pos]
    refine le_sqrt_of_sq_le ((hb t).trans' (le_of_eq ?_))
    rw [mul_pow, sq_sqrt (by positivity), Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_eq_abs, sq_abs]; ring
  have h := hasSubgaussianMGF_iSup_add_inner_sub_integral_pi (w := 2) (fun _ : ι ↦ hbox)
    (fun _ ↦ by norm_num) r hnorm
  rw [← hmap] at h
  have hmeas : Measurable fun (σ : ι → Bool) i ↦ labelSign (σ i) := measurable_of_finite _
  have h2 := HasSubgaussianMGF.of_map hmeas.aemeasurable h
  rw [integral_map hmeas.aemeasurable] at h2
  · convert h2 using 1
    · ext σ
      simp [PiLp.inner_apply]
    · rw [mul_div_cancel₀ _ two_ne_zero, NNReal.sq_sqrt]
  · set m := ∫ y : ι → ℝ, ⨆ t, (r t + inner ℝ (WithLp.toLp 2 (b t)) (WithLp.toLp 2 y))
      ∂(Measure.pi fun _ : ι ↦ uniformOn (univ : Set Bool)).map fun σ i ↦ labelSign (σ i)
    simpa only [sub_add_cancel] using (h.aemeasurable.add_const m).aestronglyMeasurable

/-- **Exchanging two families of vectors at random.** Exchange `u t i` and `v t i` for a uniformly
random set of indices `i`, the same for all `t`. The difference of the suprema of the two sums is
sub-Gaussian with variance proxy `4 w`, where `w` is a bound for the sums of
`(u t i - v t i) ^ 2`. -/
theorem hasSubgaussianMGF_iSup_sum_ite_sub (u v : T → ι → ℝ) {w : ℝ≥0}
    (hw : ∀ t, ∑ i, (u t i - v t i) ^ 2 ≤ (w : ℝ)) :
    HasSubgaussianMGF (fun σ : ι → Bool ↦ (⨆ t, ∑ i, if σ i then u t i else v t i) -
      ⨆ t, ∑ i, if σ i then v t i else u t i) (4 * w)
      (Measure.pi fun _ : ι ↦ uniformOn (univ : Set Bool)) := by
  classical
  set Q := Measure.pi fun _ : ι ↦ uniformOn (univ : Set Bool) with hQ
  set r : T → ℝ := fun t ↦ ∑ i, (u t i + v t i) / 2 with hr
  set b : T → ι → ℝ := fun t i ↦ (u t i - v t i) / 2 with hb
  set G : (ι → Bool) → ℝ := fun σ ↦ ⨆ t, (r t + ∑ i, labelSign (σ i) * b t i) with hG
  have h1 (σ : ι → Bool) : (⨆ t, ∑ i, if σ i then u t i else v t i) = G σ := by
    simp only [hG, hr, hb, ← Finset.sum_add_distrib]
    refine iSup_congr fun t ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    cases σ i <;> simp [labelSign_true, labelSign_false] <;> ring
  have h2 (σ : ι → Bool) : (⨆ t, ∑ i, if σ i then v t i else u t i) = G fun i ↦ !σ i := by
    rw [← h1]
    exact iSup_congr fun t ↦ Finset.sum_congr rfl fun i _ ↦ by cases σ i <;> simp
  have hg := hasSubgaussianMGF_iSup_add_sum_labelSign r b (w := w) fun t ↦ by
    simpa only [hb, mul_div_cancel₀ _ (two_ne_zero' ℝ)] using hw t
  have hnot : Q.map (fun σ i ↦ !σ i) = Q :=
    (measurePreserving_pi_uniformOn_univ_equiv
      (Equiv.piCongrRight fun _ : ι ↦ Bool.involutive_not.toPerm)).map_eq
  have hnotm : Measurable fun (σ : ι → Bool) i ↦ !σ i := measurable_of_finite _
  have hg' : HasSubgaussianMGF (fun σ ↦ (G fun i ↦ !σ i) - ∫ σ, G σ ∂Q) w Q := by
    refine HasSubgaussianMGF.of_map (X := fun σ ↦ G σ - ∫ σ, G σ ∂Q) hnotm.aemeasurable ?_
    rwa [hnot]
  have h := hg.add hg'.neg
  convert h using 1
  · ext σ
    rw [h1, h2]
    simp only [Pi.neg_apply]
    ring
  · rw [← two_mul, mul_pow, NNReal.sq_sqrt]
    norm_num

/-- The sum of the squared differences, bounded by the envelopes. -/
private theorem sum_sub_sq_le {a b A B : ι → ℝ} (ha : ∀ i, |a i| ≤ A i) (hb : ∀ i, |b i| ≤ B i) :
    ∑ i, (a i - b i) ^ 2 ≤ ∑ i, (A i + B i) ^ 2 := by
  refine Finset.sum_le_sum fun i _ ↦ sq_le_sq' ?_ ?_ <;>
    linarith only [abs_le.1 (ha i), abs_le.1 (hb i)]

variable {Z : Type*} [MeasurableSpace Z] {f : T → ι → Z → ℝ} {F : ι → Z → ℝ}
  (μ : ι → Measure Z) [∀ i, IsProbabilityMeasure (μ i)]

/-- The mean of a function of two samples is the mean of its averages over random exchanges. -/
private theorem lintegral_lintegral_swapCoords {h : (ι → Z) × (ι → Z) → ℝ≥0∞} (hh : Measurable h)
    (Q : Measure (ι → Bool)) [IsProbabilityMeasure Q] :
    ∫⁻ p, ∫⁻ σ, h (swapCoords σ p) ∂Q ∂(Measure.pi μ).prod (Measure.pi μ) =
      ∫⁻ p, h p ∂(Measure.pi μ).prod (Measure.pi μ) := by
  have hm : Measurable fun q : ((ι → Z) × (ι → Z)) × (ι → Bool) ↦ h (swapCoords q.2 q.1) :=
    measurable_from_prod_countable_left fun σ ↦ hh.comp (measurable_swapCoords σ)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have h1 (σ : ι → Bool) : ∫⁻ p, h (swapCoords σ p) ∂(Measure.pi μ).prod (Measure.pi μ) =
      ∫⁻ p, h p ∂(Measure.pi μ).prod (Measure.pi μ) := by
    simpa only [coe_swapCoordsEquiv] using
      (measurePreserving_swapCoordsEquiv μ σ).lintegral_comp hh
  simp [h1]

variable [Countable T]

/-- The mean of the exponential of the self-normalized square of the difference of the suprema for
two samples. -/
private theorem integrable_and_integral_exp_sq_div_le (hfm : ∀ t i, Measurable (f t i))
    (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ F i x) {c : ℝ} (hc : 0 ≤ c) (hc8 : 8 * c < 1) :
    Integrable (fun p : (ι → Z) × (ι → Z) ↦
        exp (c * (((⨆ t, ∑ i, f t i (p.1 i)) - ⨆ t, ∑ i, f t i (p.2 i)) ^ 2 /
          ⨆ t, ∑ i, (f t i (p.1 i) - f t i (p.2 i)) ^ 2)))
        ((Measure.pi μ).prod (Measure.pi μ)) ∧
      ∫ p, exp (c * (((⨆ t, ∑ i, f t i (p.1 i)) - ⨆ t, ∑ i, f t i (p.2 i)) ^ 2 /
          ⨆ t, ∑ i, (f t i (p.1 i) - f t i (p.2 i)) ^ 2))
        ∂(Measure.pi μ).prod (Measure.pi μ) ≤ (1 - 8 * c) ^ (-1 / 2 : ℝ) := by
  set H : (ι → Z) × (ι → Z) → ℝ := fun p ↦
    exp (c * (((⨆ t, ∑ i, f t i (p.1 i)) - ⨆ t, ∑ i, f t i (p.2 i)) ^ 2 /
      ⨆ t, ∑ i, (f t i (p.1 i) - f t i (p.2 i)) ^ 2)) with hH
  have hHm : Measurable H := by fun_prop
  have hK : (1 : ℝ) ≤ (1 - 8 * c) ^ (-1 / 2 : ℝ) :=
    one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith) (by norm_num)
  have hae := Measure.ae_pi_of_ae hf
  have hle : ∫⁻ p, ENNReal.ofReal (H p) ∂(Measure.pi μ).prod (Measure.pi μ) ≤
      ENNReal.ofReal ((1 - 8 * c) ^ (-1 / 2 : ℝ)) := by
    rw [← lintegral_lintegral_swapCoords μ hHm.ennreal_ofReal
      (Measure.pi fun _ : ι ↦ uniformOn (univ : Set Bool))]
    refine (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal ((1 - 8 * c) ^ (-1 / 2 : ℝ))) ?_).trans
      (by simp)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae,
      Measure.quasiMeasurePreserving_snd.ae hae] with p hp1 hp2
    set w : ℝ := ⨆ t, ∑ i, (f t i (p.1 i) - f t i (p.2 i)) ^ 2 with hw
    have hw0 : 0 ≤ w := Real.iSup_nonneg fun t ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hwt (t : T) : ∑ i, (f t i (p.1 i) - f t i (p.2 i)) ^ 2 ≤ w := by
      exact le_ciSup (f := fun t ↦ ∑ i, (f t i (p.1 i) - f t i (p.2 i)) ^ 2)
        ⟨_, forall_mem_range.2 fun t ↦ sum_sub_sq_le (fun i ↦ hp1 i t) fun i ↦ hp2 i t⟩ t
    have hsub := hasSubgaussianMGF_iSup_sum_ite_sub (fun t i ↦ f t i (p.1 i))
      (fun t i ↦ f t i (p.2 i)) (w := w.toNNReal) (by simpa only [coe_toNNReal w hw0] using hwt)
    have hswap (σ : ι → Bool) : H (swapCoords σ p) =
        exp (c / w * ((⨆ t, ∑ i, if σ i then f t i (p.1 i) else f t i (p.2 i)) -
          ⨆ t, ∑ i, if σ i then f t i (p.2 i) else f t i (p.1 i)) ^ 2) := by
      have h1 : ⨆ t, ∑ i, (f t i ((swapCoords σ p).1 i) - f t i ((swapCoords σ p).2 i)) ^ 2 = w :=
        iSup_congr fun t ↦ Finset.sum_congr rfl fun i _ ↦ by
          cases h : σ i <;> simp [h, sub_sq_comm]
      rw [hH]
      beta_reduce
      rw [h1, div_mul_eq_mul_div, mul_div_assoc]
      simp only [swapCoords_fst, swapCoords_snd, apply_ite]
    have hs : 2 * ((4 * w.toNNReal : ℝ≥0) : ℝ) * (c / w) ≤ 8 * c := by
      rw [NNReal.coe_mul, coe_toNNReal w hw0, NNReal.coe_ofNat]
      rcases hw0.eq_or_lt with h0 | h0
      · rw [← h0]
        simpa using hc
      · exact le_of_eq (by field_simp; ring)
    simp only [hswap]
    rw [← ofReal_integral_eq_lintegral_ofReal (hsub.integrable_exp_mul_sq (hs.trans_lt hc8))
      (ae_of_all _ fun _ ↦ (exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ((hsub.integral_exp_mul_sq_le (div_nonneg hc hw0)
      (hs.trans_lt hc8)).trans ?_)
    exact rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
  have hint : Integrable H ((Measure.pi μ).prod (Measure.pi μ)) :=
    ⟨hHm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun _ ↦ (exp_pos _).le)).2 (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, (ENNReal.ofReal_le_ofReal_iff (zero_le_one.trans hK)).1 ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (exp_pos _).le)]

/-- The supremum of the sums and the variance proxy of two samples are integrable. -/
private theorem integrable_iSup_sum_and_iSup_sum_sub_sq (hfm : ∀ t i, Measurable (f t i))
    (hF : ∀ i, MemLp (F i) 2 (μ i)) (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ F i x) :
    Integrable (fun z : ι → Z ↦ ⨆ t, ∑ i, f t i (z i)) (Measure.pi μ) ∧
      Integrable (fun p : (ι → Z) × (ι → Z) ↦ ⨆ t, ∑ i, (f t i (p.1 i) - f t i (p.2 i)) ^ 2)
        ((Measure.pi μ).prod (Measure.pi μ)) := by
  have hae := Measure.ae_pi_of_ae hf
  have hFp (i : ι) : MemLp (fun z : ι → Z ↦ F i (z i)) 2 (Measure.pi μ) :=
    (hF i).comp_measurePreserving (measurePreserving_eval μ i)
  constructor
  · refine integrable_iSup_of_abs_le (B := fun z ↦ ∑ i, F i (z i))
      (fun t ↦ Measurable.aemeasurable (by have := hfm t; fun_prop))
      (integrable_finsetSum _ fun i _ ↦ (hFp i).integrable one_le_two) ?_
    filter_upwards [hae] with z hz t
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hz i t)
  · refine integrable_iSup_of_abs_le (B := fun p ↦ ∑ i, (F i (p.1 i) + F i (p.2 i)) ^ 2)
      (fun t ↦ Measurable.aemeasurable (by have := hfm t; fun_prop))
      (integrable_finsetSum _ fun i _ ↦ (((hFp i).comp_measurePreserving
        measurePreserving_fst).add ((hFp i).comp_measurePreserving
          measurePreserving_snd)).integrable_sq) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae,
      Measure.quasiMeasurePreserving_snd.ae hae] with p hp1 hp2 t
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    exact sum_sub_sq_le (fun i ↦ hp1 i t) fun i ↦ hp2 i t

/-- **Self-normalized deviations of the supremum of an empirical process**: the constant `c < 1/8`
in the exponent is free. The set excludes the points at which the supremum equals its mean: there
the variance proxy can vanish. -/
theorem measureReal_mul_sqrt_le_abs_iSup_sum_sub_integral_le (hfm : ∀ t i, Measurable (f t i))
    (hF : ∀ i, MemLp (F i) 2 (μ i)) (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ F i x) {c s : ℝ}
    (hc : 0 < c) (hc8 : 8 * c < 1) (hs : 0 ≤ s) :
    (Measure.pi μ).real {z | (⨆ t, ∑ i, f t i (z i)) ≠
        ∫ z, (⨆ t, ∑ i, f t i (z i)) ∂Measure.pi μ ∧
      s * √(∫ z', (⨆ t, ∑ i, (f t i (z i) - f t i (z' i)) ^ 2) ∂Measure.pi μ) ≤
        |(⨆ t, ∑ i, f t i (z i)) - ∫ z, (⨆ t, ∑ i, f t i (z i)) ∂Measure.pi μ|} ≤
      exp (-(c * s ^ 2)) * (1 - 8 * c) ^ (-1 / 2 : ℝ) := by
  set Z₀ : (ι → Z) → ℝ := fun z ↦ ⨆ t, ∑ i, f t i (z i) with hZ₀
  set V : (ι → Z) × (ι → Z) → ℝ := fun p ↦ ⨆ t, ∑ i, (f t i (p.1 i) - f t i (p.2 i)) ^ 2 with hV
  have hae := Measure.ae_pi_of_ae hf
  obtain ⟨hZi, hVi⟩ := integrable_iSup_sum_and_iSup_sum_sub_sq μ hfm hF hf
  have hV0 (p) : 0 ≤ V p := Real.iSup_nonneg fun t ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hDV : ∀ᵐ p ∂(Measure.pi μ).prod (Measure.pi μ),
      (Z₀ p.1 - Z₀ p.2) ^ 2 ≤ V p * ((Z₀ p.1 - Z₀ p.2) ^ 2 / V p) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae,
      Measure.quasiMeasurePreserving_snd.ae hae] with p hp1 hp2
    rcases (hV0 p).eq_or_lt with h0 | h0
    · have hz (t : T) (i : ι) : f t i (p.1 i) = f t i (p.2 i) := by
        have h3 : ∑ i, (f t i (p.1 i) - f t i (p.2 i)) ^ 2 ≤ 0 :=
          (le_ciSup ⟨_, forall_mem_range.2 fun t ↦
            sum_sub_sq_le (fun i ↦ hp1 i t) fun i ↦ hp2 i t⟩ t).trans_eq h0.symm
        have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).1
          (h3.antisymm (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)) i (Finset.mem_univ i)
        exact sub_eq_zero.1 (sq_eq_zero_iff.1 h4)
      simp [hZ₀, hz]
    · exact (mul_div_cancel₀ _ h0.ne').ge
  obtain ⟨hE, hEle⟩ := integrable_and_integral_exp_sq_div_le μ hfm hf hc.le hc8
  rw [← Measure.compProd_const] at hVi hDV hE hEle
  have h := measureReal_mul_sqrt_integral_le_abs_integral_le (D := fun p ↦ Z₀ p.1 - Z₀ p.2) hVi
    (ae_of_all _ hV0) (U := fun p ↦ (Z₀ p.1 - Z₀ p.2) ^ 2 / V p)
    (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun p ↦ div_nonneg (sq_nonneg _) (hV0 p)) hDV hc hE hs
  have hsec (z : ι → Z) : ∫ z', (Z₀ z - Z₀ z') ∂Measure.pi μ =
      Z₀ z - ∫ z', Z₀ z' ∂Measure.pi μ := by
    rw [integral_sub (integrable_const _) hZi, integral_const, probReal_univ, one_smul]
  simp only [Kernel.const_apply, hsec, sub_ne_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left hEle (exp_pos _).le)

/-- **Self-normalized deviations of the supremum of an empirical process** (Boucheron, Lugosi and
Massart, Theorem 12.3), for both tails together: `|Z - 𝔼 Z| ≥ 2 √(x V)` and `Z ≠ 𝔼 Z` with
probability at most `√2 exp (-x / 4)`, where `V` is the mean over an independent copy `z'` of
`⨆ t, ∑ i, (f t i (z i) - f t i (z' i)) ^ 2`. -/
theorem measureReal_two_mul_sqrt_le_abs_iSup_sum_sub_integral_le
    (hfm : ∀ t i, Measurable (f t i)) (hF : ∀ i, MemLp (F i) 2 (μ i))
    (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ F i x) {x : ℝ} (hx : 0 ≤ x) :
    (Measure.pi μ).real {z | (⨆ t, ∑ i, f t i (z i)) ≠
        ∫ z, (⨆ t, ∑ i, f t i (z i)) ∂Measure.pi μ ∧
      2 * √(x * ∫ z', (⨆ t, ∑ i, (f t i (z i) - f t i (z' i)) ^ 2) ∂Measure.pi μ) ≤
        |(⨆ t, ∑ i, f t i (z i)) - ∫ z, (⨆ t, ∑ i, f t i (z i)) ∂Measure.pi μ|} ≤
      √2 * exp (-x / 4) := by
  have h := measureReal_mul_sqrt_le_abs_iSup_sum_sub_integral_le μ hfm hF hf (c := 1 / 16)
    (s := 2 * √x) (by norm_num) (by norm_num) (by positivity)
  have h2 : (1 - 8 * (1 / 16) : ℝ) ^ (-1 / 2 : ℝ) = √2 := by
    rw [sqrt_eq_rpow, show (1 - 8 * (1 / 16) : ℝ) = 2⁻¹ by norm_num, inv_rpow zero_le_two,
      ← rpow_neg zero_le_two]
    norm_num
  rw [h2, mul_pow, sq_sqrt hx, mul_comm (exp _)] at h
  simp only [sqrt_mul hx, ← mul_assoc]
  refine h.trans_eq ?_
  congr 2
  ring

end ProbabilityTheory

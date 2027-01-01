/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.LogBoundedDeriv
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelBlocks
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralBounds
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.LogBoundedAverage
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiMixture
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiReplacement
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelVariance
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SlopeChange
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Changing one coordinate of the signal in a generalized linear model

Fix the noise of the side channel and consider the mean of the log-partition function as a function
of the signal. A change of one coordinate changes the law of every observation. The change in one
observation is of order `φ ^ 2`, where `φ` is the standard deviation of the entries of the matrix.
With `φ ^ 2` of order `1 / n` and a number of observations of order `n`, the mean of the
log-partition function changes by a bounded amount.

The density of an observation changes at first order in `φ`. But this term is linear in the entry of
the matrix, and Gaussian integration by parts turns it into terms with another factor `φ`.

## Main results

* `ProbabilityTheory.abs_integral_glmBlock_update_sub_le`: the change of the mean of a function of
  one observation.
* `ProbabilityTheory.exists_measure_glmPartition_update_eq`: the partition function as a function of
  one observation is an average of its density under a fixed finite measure.
* `ProbabilityTheory.abs_integral_log_glmPartition_update_sub_le`: the change of the mean of the
  log-partition function.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Appendix E.1, for the concentration of the free entropy. No source found for this argument.
-/

public section

open MeasureTheory Real Set Function

namespace ProbabilityTheory

variable {ι Y : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Y] {ν : Measure Y}
  [SigmaFinite ν] {f : Y → ℝ → ℝ} {C M ℓ K : Y → ℝ}

local notation "β[" ι "," ν "]" => Measure.prod
  (Measure.prod (Measure.pi fun _ : ι => gaussianReal 0 1) (gaussianReal 0 1))
  (Measure.prod (gaussianReal 0 1) ν)

local notation "q[" f "," φ "," c "," σ "," x "]" =>
  fun t : ((ι → ℝ) × ℝ) × (ℝ × Y) => ENNReal.ofReal
  (f (Prod.snd (Prod.snd t)) (∑ i, φ * Prod.fst (Prod.fst t) i * x i + c * Prod.snd (Prod.fst t) +
    σ * Prod.fst (Prod.snd t)))

/-- Resampling the entry `i` of the row of the matrix preserves the reference law of a block. -/
private theorem measurePreserving_update_block (i : ι) :
    MeasurePreserving (fun p : (((ι → ℝ) × ℝ) × ℝ) × (ℝ × Y) =>
      (((update p.1.1.1 i p.2.1, p.1.1.2), (p.1.2, p.2.2)) : ((ι → ℝ) × ℝ) × (ℝ × Y)))
      ((((Measure.pi fun _ : ι => gaussianReal 0 1).prod (gaussianReal 0 1)).prod
        (gaussianReal 0 1)).prod ((gaussianReal 0 1).prod ν)) β[ι,ν] := by
  have h1 : MeasurePreserving (fun p : (ι → ℝ) × ℝ => update p.1 i p.2)
      ((Measure.pi fun _ : ι => gaussianReal 0 1).prod (gaussianReal 0 1))
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
    refine ⟨measurable_update', ?_⟩
    rw [map_update_prod_pi (fun _ : ι => gaussianReal 0 1) i (gaussianReal 0 1)]
    exact congrArg Measure.pi (update_eq_self i _)
  have h2 : MeasurePreserving (fun p : ((ι → ℝ) × ℝ) × ℝ => ((p.1.1, p.2), p.1.2))
      (((Measure.pi fun _ : ι => gaussianReal 0 1).prod (gaussianReal 0 1)).prod (gaussianReal 0 1))
      (((Measure.pi fun _ : ι => gaussianReal 0 1).prod (gaussianReal 0 1)).prod
        (gaussianReal 0 1)) :=
    ((measurePreserving_prodAssoc _ _ _).symm _).comp
      (((MeasurePreserving.id _).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc _ _ _))
  exact (((h1.prod (.id _)).comp h2).prod (.id _)).comp (measurePreserving_prodProdProdComm ..)

/-- The input of the channel as a function of the entry `i` of the row. -/
private theorem sum_update_mul_update (g x : ι → ℝ) (i : ι) (φ u a : ℝ) :
    ∑ j, φ * update g i u j * update x i a j =
      φ * a * u + ∑ j ∈ Finset.univ.erase i, φ * g j * x j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), update_self, update_self]
  refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun j hj => ?_)
  rw [update_of_ne (Finset.ne_of_mem_erase hj), update_of_ne (Finset.ne_of_mem_erase hj)]

/-- An average under the law of one block, where the entry `i` of the row and the observed value are
integrated first. -/
private theorem integral_glmBlock_eq (hfm : Measurable (Function.uncurry f))
    (hf : ∀ y s, 0 ≤ f y s) {G : ((ι → ℝ) × ℝ) × (ℝ × Y) → ℝ} (x : ι → ℝ) (i : ι) (φ c σ a : ℝ)
    (hG : Integrable G (β[ι,ν].withDensity q[f,φ,c,σ,update x i a])) :
    Integrable (fun s : ((ι → ℝ) × ℝ) × ℝ => ∫ u, ∫ y, f y (φ * a * u +
        (∑ j ∈ Finset.univ.erase i, φ * s.1.1 j * x j + c * s.1.2 + σ * s.2)) •
          G ((update s.1.1 i u, s.1.2), (s.2, y)) ∂ν ∂gaussianReal 0 1)
      (((Measure.pi fun _ : ι => gaussianReal 0 1).prod (gaussianReal 0 1)).prod
        (gaussianReal 0 1)) ∧
    ∫ t, G t ∂β[ι,ν].withDensity q[f,φ,c,σ,update x i a] =
      ∫ s, ∫ u, ∫ y, f y (φ * a * u +
        (∑ j ∈ Finset.univ.erase i, φ * s.1.1 j * x j + c * s.1.2 + σ * s.2)) •
          G ((update s.1.1 i u, s.1.2), (s.2, y)) ∂ν ∂gaussianReal 0 1
        ∂((Measure.pi fun _ : ι => gaussianReal 0 1).prod (gaussianReal 0 1)).prod
          (gaussianReal 0 1) := by
  have hm : Measurable fun t : ((ι → ℝ) × ℝ) × (ℝ × Y) => q[f,φ,c,σ,update x i a] t := by
    have h : Measurable fun t : ((ι → ℝ) × ℝ) × (ℝ × Y) =>
        (t.2.2, ∑ j, φ * t.1.1 j * update x i a j + c * t.1.2 + σ * t.2.1) := by fun_prop
    exact (hfm.comp h).ennreal_ofReal
  have hT := measurePreserving_update_block (ν := ν) i
  have hlt : ∀ᵐ t ∂β[ι,ν], q[f,φ,c,σ,update x i a] t < ⊤ :=
    .of_forall fun _ => ENNReal.ofReal_lt_top
  have hI := (integrable_withDensity_iff_integrable_smul' hm hlt).1 hG
  rw [integral_withDensity_eq_integral_toReal_smul hm hlt]
  simp only [ENNReal.toReal_ofReal (hf _ _)] at hI ⊢
  have hI3 := hT.map_eq ▸ integral_map hT.measurable.aemeasurable
    (hT.map_eq.symm ▸ hI.aestronglyMeasurable)
  have hI2 := hT.integrable_comp_of_integrable hI
  simp only [Function.comp_def, sum_update_mul_update, add_assoc] at hI2 hI3
  simp only [add_assoc]
  have hae := hI2.prod_right_ae.mono fun s hs => integral_prod _ hs
  rw [hI3, integral_prod _ hI2]
  exact ⟨hI2.integral_prod_left.congr hae, integral_congr_ae hae⟩

/-- **Changing one coordinate of the signal changes the average over one block at second order.**
The function `G` of a block stays within `ℓ y` of a constant `m₀`, where `y` is the observed value,
and its derivative in the entry `i` of the row is at most `K y`. The derivatives of the channel are
at most `C * f`, and `f ≤ M`. If the coordinate `i` of the signal changes from `a` to `b`, then the
average of `G` under the law of the block changes by at most
`∫ (A * C * M * ℓ + C * M * K) * |φ * b - φ * a|`, where `|φ * a|, |φ * b| ≤ A`. -/
theorem abs_integral_glmBlock_update_sub_le (hfm : Measurable (Function.uncurry f))
    (H : ∀ y, HasLogBoundedDerivs (f y) (C y)) (hM : ∀ y s, f y s ≤ M y)
    (h1 : ∀ s, ∫ y, f y s ∂ν = 1) {G : ((ι → ℝ) × ℝ) × (ℝ × Y) → ℝ} (hGm : Measurable G) (m₀ : ℝ)
    (hℓ : ∀ t, |G t - m₀| ≤ ℓ t.2.2) (i : ι)
    (hGd : ∀ t : ((ι → ℝ) × ℝ) × (ℝ × Y),
      Differentiable ℝ fun u => G ((update t.1.1 i u, t.1.2), t.2))
    (hK : ∀ (t : ((ι → ℝ) × ℝ) × (ℝ × Y)) (u : ℝ),
      |deriv (fun u => G ((update t.1.1 i u, t.1.2), t.2)) u| ≤ K t.2.2) {A : ℝ}
    (hi0 : Integrable (fun y => M y * ℓ y) ν)
    (hi : Integrable (fun y => A * (C y * M y) * ℓ y + C y * M y * K y) ν) (φ c σ : ℝ)
    (x : ι → ℝ) {a b : ℝ} (ha : |φ * a| ≤ A) (hb : |φ * b| ≤ A)
    (hGa : Integrable G (β[ι,ν].withDensity q[f,φ,c,σ,update x i a]))
    (hGb : Integrable G (β[ι,ν].withDensity q[f,φ,c,σ,update x i b])) :
    |(∫ t, G t ∂β[ι,ν].withDensity q[f,φ,c,σ,update x i b]) -
        ∫ t, G t ∂β[ι,ν].withDensity q[f,φ,c,σ,update x i a]| ≤
      (∫ y, A * (C y * M y) * ℓ y + C y * M y * K y ∂ν) * |φ * b - φ * a| := by
  have hf (y : Y) (s : ℝ) := ((H y).pos s).le
  have ea := integral_glmBlock_eq hfm hf x i φ c σ a hGa
  have eb := integral_glmBlock_eq hfm hf x i φ c σ b hGb
  rw [ea.2, eb.2, ← integral_sub eb.1 ea.1, ← Real.norm_eq_abs]
  refine norm_integral_le_of_ae_norm_le (.of_forall fun s => ?_)
  have hm : Measurable fun z : ℝ × Y =>
      ((update s.1.1 i z.1, s.1.2), (s.2, z.2)) :=
    (((measurable_update s.1.1).comp measurable_fst).prodMk measurable_const).prodMk
      (measurable_const.prodMk measurable_snd)
  have key := norm_integral_channel_sub_le 1 hfm H hM h1
    (G := fun y u => G ((update s.1.1 i u, s.1.2), (s.2, y))) (hGm.comp hm).aestronglyMeasurable
    (fun y u => (hGd (s.1, (s.2, y)) u).hasDerivAt) m₀ (fun y u => hℓ _)
    (fun y u => hK (s.1, (s.2, y)) u) hi0 hi ha hb
    (∑ j ∈ Finset.univ.erase i, φ * s.1.1 j * x j + c * s.1.2 + σ * s.2)
  simpa only [NNReal.coe_one, one_mul] using key

section Partition

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {μ : Measure ℝ} [IsProbabilityMeasure μ] {B : ℝ}
  {m : Y → ℝ}

local notation "𝒫" => Measure.prod (Measure.pi fun _ : ι => μ)
  (Measure.pi fun _ : κ => gaussianReal 0 1)

omit [DecidableEq ι] [MeasurableSpace Y] in
/-- **The partition function as a function of one block.** If all blocks except the block `k` are
fixed, then the partition function is the average of the density of the observation `k` under a
finite measure on the hidden variables which does not depend on the block `k`. -/
theorem exists_measure_glmPartition_update_eq (hB : ∀ᵐ x ∂μ, |x| ≤ B) (hfc : ∀ y, Continuous (f y))
    (hm : ∀ y, 0 < m y) (hf : ∀ y s, f y s ∈ Icc (m y) (M y)) (φ c d σ : ℝ) (z : ι → ℝ)
    (b : κ → ((ι → ℝ) × ℝ) × (ℝ × Y)) (k : κ) :
    ∃ η : Measure ((ι → ℝ) × (κ → ℝ)), IsFiniteMeasure η ∧ NeZero η ∧ η ≪ 𝒫 ∧
      ∀ t : ((ι → ℝ) × ℝ) × (ℝ × Y),
        glmPartition μ (glmProductLikelihood f fun j => (update b k t j).2.2) (glmParam φ c d σ
          (Sum.elim (fun p : κ × ι => (update b k t p.1).1.1 p.2)
            (Sum.elim (fun j => (update b k t j).1.2) z))) =
          ∫ ξ, f t.2.2 (∑ i, φ * t.1.1 i * ξ.1 i + c * t.1.2 + σ * ξ.2 k) ∂η := by
  set h : (κ → ℝ) × ℝ → ℝ := fun u => (∏ j ∈ Finset.univ.erase k, f (b j).2.2 (u.1 j)) * exp u.2
  set p := glmParam φ c d σ (Sum.elim (fun p : κ × ι => (b p.1).1.1 p.2)
    (Sum.elim (fun j => (b j).1.2) z))
  have hpos (u : (κ → ℝ) × ℝ) : 0 < h u :=
    mul_pos (Finset.prod_pos fun j _ => (hm _).trans_le (hf _ _).1) (exp_pos _)
  have hhc : Continuous h := by fun_prop
  have hi : Integrable (fun ξ => h (glmStatistic ξ.1 ξ.2 p)) 𝒫 :=
    integrable_comp_glmStatistic hB hhc (Finset.prod_nonneg fun j _ => (hm (b j).2.2).le)
      (Finset.prod_nonneg fun j _ => (hm (b j).2.2).le.trans ((hf _ 0).1.trans (hf _ 0).2))
      (fun u => ⟨mul_le_mul_of_nonneg_right
          (Finset.prod_le_prod₀ (fun _ _ => (hm _).le) fun _ _ => (hf _ _).1) (exp_pos _).le,
        mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀
          (fun _ _ => (hm _).le.trans (hf _ _).1) fun _ _ => (hf _ _).2) (exp_pos _).le⟩) p
  have hw : Measurable fun ξ : (ι → ℝ) × (κ → ℝ) => h (glmStatistic ξ.1 ξ.2 p) :=
    (hhc.comp (continuous_clm_apply.1 continuous_glmStatistic p)).measurable
  refine ⟨Measure.withDensity 𝒫 fun ξ => ENNReal.ofReal (h (glmStatistic ξ.1 ξ.2 p)),
    isFiniteMeasure_withDensity_ofReal hi.2, ⟨fun h0 => ?_⟩,
    withDensity_absolutelyContinuous _ _, fun t => ?_⟩
  · rw [withDensity_eq_zero_iff hw.ennreal_ofReal.aemeasurable] at h0
    obtain ⟨ξ, hξ⟩ := h0.exists
    exact (ENNReal.ofReal_pos.2 (hpos _)).ne' hξ
  · rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top), glmPartition_def]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    beta_reduce
    rw [ENNReal.toReal_ofReal (hpos _).le, smul_eq_mul, glmProductLikelihood_def,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    have he : ∏ j ∈ Finset.univ.erase k, f (update b k t j).2.2 ((glmStatistic ξ.1 ξ.2
        (glmParam φ c d σ (Sum.elim (fun p : κ × ι => (update b k t p.1).1.1 p.2)
          (Sum.elim (fun j => (update b k t j).1.2) z)))).1 j) =
        ∏ j ∈ Finset.univ.erase k, f (b j).2.2 ((glmStatistic ξ.1 ξ.2 p).1 j) :=
      Finset.prod_congr rfl fun j hj => by
        simp only [p, glmStatistic_apply, glmParam_def, Sum.elim_inl, Sum.elim_inr,
          update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [he]
    simp only [h, p, glmStatistic_apply, glmParam_def, Sum.elim_inl, Sum.elim_inr, update_self]
    ring

omit [Fintype κ] [DecidableEq κ] in
/-- The change of the mean of the log-partition function if the signal changes in one coordinate in
one block. All other blocks are contained in the measure `η` on the hidden variables. -/
private theorem abs_integral_glmBlock_log_average_sub_le (hfm : Measurable (Function.uncurry f))
    (H : ∀ y, HasLogBoundedDerivs (f y) (C y)) (hm : ∀ y, 0 < m y)
    (hf : ∀ y s, f y s ∈ Icc (m y) (M y)) (h1 : ∀ s, ∫ y, f y s ∂ν = 1)
    (hi0 : Integrable (fun y => M y * (|log (m y)| + |log (M y)|)) ν)
    (hi : Integrable (fun y => C y * M y * (|log (m y)| + |log (M y)| + C y)) ν) (φ c σ : ℝ)
    (x : ι → ℝ) (i : ι) {η : Measure ((ι → ℝ) × (κ → ℝ))} [IsFiniteMeasure η] [NeZero η] (k : κ)
    (hηB : ∀ᵐ ξ ∂η, |ξ.1 i| ≤ B) {a₁ a₂ : ℝ} (ha₁ : |a₁| ≤ B) (ha₂ : |a₂| ≤ B)
    (hG : ∀ a ∈ ({a₁, a₂} : Set ℝ), Integrable (fun t : ((ι → ℝ) × ℝ) × (ℝ × Y) => log
      (∫ ξ, f t.2.2 (∑ i, φ * t.1.1 i * ξ.1 i + c * t.1.2 + σ * ξ.2 k) ∂η))
        (β[ι,ν].withDensity q[f,φ,c,σ,update x i a])) :
    |(∫ t, log (∫ ξ, f t.2.2 (∑ i, φ * t.1.1 i * ξ.1 i + c * t.1.2 + σ * ξ.2 k) ∂η)
        ∂β[ι,ν].withDensity q[f,φ,c,σ,update x i a₂]) -
      ∫ t, log (∫ ξ, f t.2.2 (∑ i, φ * t.1.1 i * ξ.1 i + c * t.1.2 + σ * ξ.2 k) ∂η)
        ∂β[ι,ν].withDensity q[f,φ,c,σ,update x i a₁]| ≤
      φ ^ 2 * B * |a₂ - a₁| * ∫ y, C y * M y * (|log (m y)| + |log (M y)| + C y) ∂ν := by
  have hj : Measurable fun p : (((ι → ℝ) × ℝ) × (ℝ × Y)) × ((ι → ℝ) × (κ → ℝ)) =>
      f p.1.2.2 (∑ i, φ * p.1.1.1 i * p.2.1 i + c * p.1.1.2 + σ * p.2.2 k) :=
    hfm.comp (by fun_prop : Measurable fun p : (((ι → ℝ) × ℝ) × (ℝ × Y)) × ((ι → ℝ) × (κ → ℝ)) =>
      (p.1.2.2, ∑ i, φ * p.1.1.1 i * p.2.1 i + c * p.1.1.2 + σ * p.2.2 k))
  have hs (t : ((ι → ℝ) × ℝ) × (ℝ × Y)) : Measurable fun ξ : (ι → ℝ) × (κ → ℝ) =>
      f t.2.2 (∑ i, φ * t.1.1 i * ξ.1 i + c * t.1.2 + σ * ξ.2 k) := hj.comp measurable_prodMk_left
  have hb (t : ((ι → ℝ) × ℝ) × (ℝ × Y)) := log_integral_sub_log_measureReal_univ_mem_Icc (G := η)
    (hs t).aemeasurable (hm _) (.of_forall fun ξ => hf _ _)
  -- the dependence on the entry `i` of the row
  have hd (t : ((ι → ℝ) × ℝ) × (ℝ × Y)) :=
    (H t.2.2).differentiable_log_integral_comp_mul_add_and_abs_deriv_le (P := η) (A := |φ| * B)
      (a := fun ξ => φ * ξ.1 i)
      (r := fun ξ => ∑ j ∈ Finset.univ.erase i, φ * t.1.1 j * ξ.1 j + c * t.1.2 + σ * ξ.2 k)
      (hηB.mono fun ξ hξ => (abs_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left hξ (abs_nonneg φ)))
      fun u => .of_mem_Icc _ _ (((H t.2.2).differentiable.continuous.measurable.comp
        (by fun_prop : Measurable fun ξ : (ι → ℝ) × (κ → ℝ) => u * (φ * ξ.1 i) +
          (∑ j ∈ Finset.univ.erase i, φ * t.1.1 j * ξ.1 j + c * t.1.2 + σ * ξ.2 k))).aemeasurable)
        (.of_forall fun ξ => hf _ _)
  have he (t : ((ι → ℝ) × ℝ) × (ℝ × Y)) (u : ℝ) (ξ : (ι → ℝ) × (κ → ℝ)) :
      ∑ j, φ * update t.1.1 i u j * ξ.1 j + c * t.1.2 + σ * ξ.2 k = u * (φ * ξ.1 i) +
        (∑ j ∈ Finset.univ.erase i, φ * t.1.1 j * ξ.1 j + c * t.1.2 + σ * ξ.2 k) := by
    have h := sum_update_mul_update t.1.1 ξ.1 i φ u (ξ.1 i)
    rw [update_eq_self] at h
    rw [h]
    ring
  have hint (y : Y) : |φ| * B * (C y * M y) * (|log (m y)| + |log (M y)|) +
      C y * M y * (|φ| * B * C y) =
        |φ| * B * (C y * M y * (|log (m y)| + |log (M y)| + C y)) := by ring
  have hφ {a : ℝ} (ha : |a| ≤ B) : |φ * a| ≤ |φ| * B :=
    (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left ha (abs_nonneg φ))
  have key := abs_integral_glmBlock_update_sub_le (ν := ν) hfm H (fun y s => (hf y s).2) h1
    (G := fun t => log (∫ ξ, f t.2.2 (∑ i, φ * t.1.1 i * ξ.1 i + c * t.1.2 + σ * ξ.2 k) ∂η))
    hj.stronglyMeasurable.integral_prod_right'.measurable.log (log (η.real univ))
    (ℓ := fun y => |log (m y)| + |log (M y)|) (K := fun y => |φ| * B * C y)
    (fun t => (abs_le_max_abs_abs (hb t).1 (hb t).2).trans
      (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))) i
    (fun t => by simpa only [he] using (hd t).1) (fun t u => by simpa only [he] using (hd t).2 u)
    hi0 (by simpa only [hint] using hi.const_mul _) φ c σ x (hφ ha₁) (hφ ha₂)
    (hG a₁ (by simp)) (hG a₂ (by simp))
  refine key.trans_eq ?_
  simp only [hint]
  rw [integral_const_mul, ← mul_sub, abs_mul, ← sq_abs φ]
  ring

omit [DecidableEq κ] in
/-- **Changing one coordinate of the signal changes the mean of the log-partition function by a
bounded amount.** The side channel `z` is fixed, and the blocks are independent with the law given
by the signal. If the coordinate `i` of the signal changes from `a₁` to `a₂`, both at most `B` in
absolute value, then the mean of the log-partition function changes by at most
`|κ| * φ ^ 2 * B * |a₂ - a₁| * ∫ C * M * (|log m| + |log M| + C)`. For `φ ^ 2` of order `1 / |ι|`
and `|κ|` of order `|ι|` this is a constant. -/
theorem abs_integral_log_glmPartition_update_sub_le (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (hfm : Measurable (Function.uncurry f)) (hmm : Measurable m) (hMm : Measurable M)
    (H : ∀ y, HasLogBoundedDerivs (f y) (C y)) (hm : ∀ y, 0 < m y)
    (hf : ∀ y s, f y s ∈ Icc (m y) (M y)) (h1 : ∀ s, ∫ y, f y s ∂ν = 1)
    (hi2 : Integrable (fun y => M y * (|log (m y)| + |log (M y)|) ^ 2) ν)
    (hi0 : Integrable (fun y => M y * (|log (m y)| + |log (M y)|)) ν)
    (hi : Integrable (fun y => C y * M y * (|log (m y)| + |log (M y)| + C y)) ν) (φ c d σ : ℝ)
    (x z : ι → ℝ) (i : ι) {a₁ a₂ : ℝ} (ha₁ : |a₁| ≤ B) (ha₂ : |a₂| ≤ B) :
    |(∫ b, log (glmPartition μ (glmProductLikelihood f fun k => (b k).2.2) (glmParam φ c d σ
        (Sum.elim (fun p : κ × ι => (b p.1).1.1 p.2) (Sum.elim (fun k => (b k).1.2) z))))
          ∂Measure.pi fun _ : κ => β[ι,ν].withDensity q[f,φ,c,σ,update x i a₂]) -
      ∫ b, log (glmPartition μ (glmProductLikelihood f fun k => (b k).2.2) (glmParam φ c d σ
        (Sum.elim (fun p : κ × ι => (b p.1).1.1 p.2) (Sum.elim (fun k => (b k).1.2) z))))
          ∂Measure.pi fun _ : κ => β[ι,ν].withDensity q[f,φ,c,σ,update x i a₁]| ≤
      Fintype.card κ * (φ ^ 2 * B * |a₂ - a₁| *
        ∫ y, C y * M y * (|log (m y)| + |log (M y)| + C y) ∂ν) := by
  classical
  have hM0 (y : Y) : 0 ≤ M y := (hm y).le.trans ((hf y 0).1.trans (hf y 0).2)
  have hfM (y : Y) (s : ℝ) := (hf y s).2
  have hP (a : ℝ) := isProbabilityMeasure_glmBlock (ι := ι) hfm
    (fun y s => (hm y).le.trans (hf y s).1) h1 φ c σ (update x i a)
  have hQ (a : ℝ) := (memLp_two_and_integral_sq_glmBlock_le (ι := ι) hfm hM0 hfM hMm
    (by fun_prop : Measurable fun y => |log (m y)| + |log (M y)|) hi2 φ c σ (update x i a)).1
  have hPs (s : Finset κ) := isProbabilityMeasure_piecewise
    (μ := fun _ : κ => β[ι,ν].withDensity q[f,φ,c,σ,update x i a₂])
    (ν := fun _ : κ => β[ι,ν].withDensity q[f,φ,c,σ,update x i a₁]) s
  have key := norm_integral_pi_sub_integral_pi_le_sum
    (μ := fun _ : κ => β[ι,ν].withDensity q[f,φ,c,σ,update x i a₂])
    (ν := fun _ : κ => β[ι,ν].withDensity q[f,φ,c,σ,update x i a₁])
    (f := fun b => log (glmPartition μ (glmProductLikelihood f fun k => (b k).2.2)
      (glmParam φ c d σ (Sum.elim (fun p : κ × ι => (b p.1).1.1 p.2)
        (Sum.elim (fun k => (b k).1.2) z)))))
    (B := fun _ _ => φ ^ 2 * B * |a₂ - a₁| *
      ∫ y, C y * M y * (|log (m y)| + |log (M y)| + C y) ∂ν)
    (K := fun _ => φ ^ 2 * B * |a₂ - a₁| *
      ∫ y, C y * M y * (|log (m y)| + |log (M y)| + C y) ∂ν)
    (fun s => (memLp_two_log_glmPartition_blocks hB hfm hm hf (fun k => by
      by_cases hk : k ∈ s
      · rw [Finset.piecewise_eq_of_mem _ _ _ hk]
        exact hQ a₂
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hk]
        exact hQ a₁) φ c d σ z).integrable one_le_two)
    (fun _ _ => integrable_const _) (fun _ _ => by simp) fun k b hb₂ hb₁ => ?_
  · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.norm_eq_abs] using key
  obtain ⟨η, _, _, hηac, hη⟩ := exists_measure_glmPartition_update_eq hB
    (fun y => (H y).differentiable.continuous) hm hf φ c d σ z b k
  simp only [hη] at hb₁ hb₂ ⊢
  refine abs_integral_glmBlock_log_average_sub_le hfm H hm hf h1 hi0 hi φ c σ x i k
    (hηac.ae_le ((ae_forall_abs_eval_fst_le hB).mono fun ξ hξ => hξ i)) ha₁ ha₂ ?_
  rintro a (rfl | rfl)
  exacts [hb₁, hb₂]

end Partition

end ProbabilityTheory

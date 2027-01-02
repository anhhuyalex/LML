/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelOverlapLaw
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelOptimalOverlap
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherLogLikelihood
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelOverlapConvergence
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelPredictionOverlap
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
import LeanMachineLearning.ForMathlib.Probability.Moments.SignSum.SignSumTail
import LeanMachineLearning.ForMathlib.Probability.Bayes.TwoSampleDensity
import LeanMachineLearning.ForMathlib.Probability.UniformOn
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherIntegrableUpperBound
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherOverlapLimit
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherIntegrableFormula
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# The optimal overlap with the teacher if the student knows the channel

Let the energy of the Ising perceptron with a teacher be the logarithm of the probability density of
the labels. The Parisi formula with a teacher is a supremum over the overlaps `s` with the teacher,
and it is equal to the replica-symmetric formula of a generalized linear model
(`TeacherLogLikelihood.lean`). This file shows that the supremum is attained at the optimal overlap
`q` of the replica-symmetric formula, if `q` is unique and smaller than one.

The Gibbs measure is the posterior law. So the overlap of a configuration with the teacher has the
same law as the overlap of the signal and a sample of the posterior law, for every size. The
absolute value of this overlap converges to `q`, and its mean is not negative. If the variational
value at `q` were smaller than the limit of the free energy, then the overlaps near `q` would have
an exponentially small mass. Then the overlap would be close to `-q`, or far from both `q` and `-q`,
and both are impossible.

## Main results

* `SpinGlasses.integral_integral_gibbs_overlap_teacher_eq`: the mean Gibbs average of a function of
  the overlap does not depend on the teacher.
* `SpinGlasses.integral_integral_gibbs_overlap_eq_integral_glmOverlapLaw`: the law of the overlap
  with the teacher is the law of the overlap in the generalized linear model.
* `SpinGlasses.teacherParisiValue_log_density_eq_glmRSFreeEntropy`: the variational value at `q` is
  the replica-symmetric free entropy.

## References

* No source found for the statements about the Parisi formula. The overlap in generalized linear
  models is studied in J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal
  errors and phase transitions in high-dimensional generalized linear models*, PNAS (2019),
  arXiv:1708.03395.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open Set (Ioo Icc)
open Function (uncurry)
open scoped Matrix
open TauCeti.Probability (rademacherMeasure)

namespace SpinGlasses

open scoped IsingPerturbation

section Gauge

variable {Θ : Type*} [MeasurableSpace Θ] {η : Measure Θ} [IsProbabilityMeasure η]
  {f : Θ → ℝ → ℝ → ℝ} {N M : ℕ}

/-- **The mean Gibbs average of a function of the overlap does not depend on the teacher** `τ`. The
energy `f` of a pattern is any measurable function of its type and of the two fields. -/
theorem integral_integral_gibbs_overlap_teacher_eq
    (hf : Measurable fun q : Θ × ℝ × ℝ => f q.1 q.2.1 q.2.2) (G : ℝ → ℝ) (τ τ' : Fin N → ℤˣ) :
    ∫ x, ∫ σ, G overlap[N, τ, σ]
        ∂Measure.count.tilted (fun σ => ∑ a, teacherEnergy[N, f, τ] σ (x a))
        ∂Measure.pi (fun _ : Fin M => typedPatternLaw[η, N]) =
      ∫ x, ∫ σ, G overlap[N, τ', σ]
        ∂Measure.count.tilted (fun σ => ∑ a, teacherEnergy[N, f, τ'] σ (x a))
        ∂Measure.pi (fun _ : Fin M => typedPatternLaw[η, N]) := by
  have h := measurePreserving_signs_mul_patterns (M := M) (ν := η) (μ := gaussianReal 0 1)
    (τ * τ'⁻¹)
  have hm : Measurable fun x : Fin M → Θ × (Fin N → ℝ) => ∫ σ, G overlap[N, τ', σ]
      ∂Measure.count.tilted (fun σ => ∑ a, teacherEnergy[N, f, τ'] σ (x a)) := by
    simp only [integral_count_tilted_smul]
    have h1 (σ : Fin N → ℤˣ) : Measurable fun x : Fin M → Θ × (Fin N → ℝ) =>
        Real.exp (∑ a, teacherEnergy[N, f, τ'] σ (x a)) :=
      (Finset.measurable_fun_sum _ fun a _ =>
        (measurable_teacherEnergy hf τ' σ).comp (measurable_pi_apply a)).exp
    exact Finset.measurable_fun_sum _ fun σ _ =>
      ((h1 σ).div (Finset.measurable_fun_sum _ fun σ _ => h1 σ)).smul_const _
  rw [← h.integral_comp_of_aestronglyMeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hR (σ : Fin N → ℤˣ) : overlap[N, τ, τ * τ'⁻¹ * σ] = overlap[N, τ', σ] := by
    rw [← overlap_mul_mul (τ * τ'⁻¹) τ', inv_mul_cancel_right]
  refine (integral_count_tilted_equiv (Equiv.mulLeft (τ * τ'⁻¹)) _ _).trans ?_
  have h2 (y : Fin N → ℝ) :
      patternField[N, τ, y] = patternField[N, τ', fun i => (((τ * τ'⁻¹) i : ℤ) : ℝ) * y i] := by
    rw [← patternField_mul, inv_mul_cancel_right]
  simp only [Equiv.coe_mulLeft, hR, h2, patternField_mul _ (τ * τ'⁻¹)]

end Gauge

variable {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y] {η : Measure Θ} {ν : Measure Y}
  {p : Y → ℝ → ℝ} {g : Θ → ℝ → Y} {C : ℝ}

/-- An integral over independent random signs is a mean over the configurations. -/
private theorem integral_pi_rademacherMeasure_eq {N : ℕ} {F : (Fin N → ℝ) → ℝ} (hF : Measurable F) :
    ∫ x, F x ∂(Measure.pi fun _ : Fin N => rademacherMeasure) =
      (2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, F fun i => ((σ i : ℤ) : ℝ) := by
  rw [← measurePreserving_coe_uniformOn_pi_rademacherMeasure.integral_comp_of_aestronglyMeasurable
    hF.aestronglyMeasurable, TauCeti.Probability.integral_uniformOn_univ]
  simp

/-- The mean of `F` over two samples of the posterior law, if the prior is the law of independent
random signs: one sample is a uniform configuration `τ`, and the other is a sample of the Gibbs
measure. -/
private theorem integral_twoSampleDensity_mul_pi_rademacherMeasure_eq {N : ℕ} {Ω : Type*}
    {L : Ω → (Fin N → ℝ) → ℝ} {ω : Ω} (hL : Measurable (L ω))
    {F : (Fin N → ℝ) × (Fin N → ℝ) → ℝ} (hF : Measurable F) :
    ∫ v, twoSampleDensity (Measure.pi fun _ : Fin N => rademacherMeasure) L (ω, v) * F v
        ∂(Measure.pi fun _ => rademacherMeasure).prod (Measure.pi fun _ => rademacherMeasure) =
      (2 ^ N)⁻¹ * ∑ τ : Fin N → ℤˣ, L ω (fun i => ((τ i : ℤ) : ℝ)) * ∑ σ : Fin N → ℤˣ,
        L ω (fun i => ((σ i : ℤ) : ℝ)) / (∑ σ : Fin N → ℤˣ, L ω fun i => ((σ i : ℤ) : ℝ)) *
          F (fun i => ((τ i : ℤ) : ℝ), fun i => ((σ i : ℤ) : ℝ)) := by
  have h := measurePreserving_coe_uniformOn_pi_rademacherMeasure (κ := Fin N)
  have hm : Measurable fun v : (Fin N → ℝ) × (Fin N → ℝ) =>
      twoSampleDensity (Measure.pi fun _ : Fin N => rademacherMeasure) L (ω, v) * F v := by
    simp only [twoSampleDensity_def]
    fun_prop
  rw [← (h.prod h).integral_comp_of_aestronglyMeasurable hm.aestronglyMeasurable,
    integral_prod _ .of_finite]
  simp only [TauCeti.Probability.integral_uniformOn_univ, twoSampleDensity_def, Prod.map_apply,
    integral_pi_rademacherMeasure_eq hL, smul_eq_mul, Fintype.card_pi,
    Fintype.card_units_int, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat]
  generalize ∑ σ : Fin N → ℤˣ, L ω (fun i => ((σ i : ℤ) : ℝ)) = S
  refine congrArg _ (Finset.sum_congr rfl fun τ _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  field_simp

/-- The law of the overlap in the generalized linear model with random signs as prior, as a mean
over the teachers `τ` of sums over the configurations `σ`. -/
private theorem integral_glmOverlapLaw_rademacherMeasure_eq [SigmaFinite ν] {D m K : Y → ℝ}
    (hp : IsRegularOutputChannel ν p D m K) {G : ℝ → ℝ} (hG : Measurable G) {R : ℝ}
    (hR : ∀ t, |G t| ≤ R) {N M : ℕ}
    {L : (Fin N → ℤˣ) → (Fin M → Fin N → ℝ) × (Fin M → Y) → ℝ}
    (hL : ∀ σ q, L σ q = ∏ a, p (q.2 a) patternField[N, σ, q.1 a]) :
    ∫ t, G t ∂glmOverlapLaw (Fin M) (Fin N) rademacherMeasure ν p (√(N : ℝ))⁻¹ 0 0 0 =
      ∫ q, (2 ^ N)⁻¹ * ∑ τ, L τ q * ∑ σ, L σ q / (∑ σ, L σ q) * G overlap[N, τ, σ]
        ∂(Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1).prod
          (Measure.pi fun _ => ν) := by
  have hpm := hp.measurable_density
  have hB : ∀ᵐ x ∂rademacherMeasure, |x| ≤ 1 :=
    TauCeti.Probability.ae_abs_le_one_rademacherMeasure
  have := isProbabilityMeasure_glmOverlapLaw (μ := rademacherMeasure) (κ := Fin M) (ι := Fin N)
    hp.measurable_density (fun y s => (hp.density_pos y s).le) hp.integral_eq_one (√(N : ℝ))⁻¹ 0 0 0
  rw [integral_glmOverlapLaw hp.measurable_density hp.density_pos hG.stronglyMeasurable
    (.of_bound hG.aestronglyMeasurable R (.of_forall hR))]
  have hFm : Measurable fun v : (Fin N → ℝ) × (Fin N → ℝ) =>
      G ((Fintype.card (Fin N) : ℝ)⁻¹ * ∑ i, v.1 i * v.2 i) := hG.comp (by fun_prop)
  obtain ⟨h4, h5⟩ := hp.integrable_and_integral_tilted_glmJointLaw_design_eq (κ := Fin M) hB hFm
    fun v => hR _
  have h6 := h4.mul_bdd (c := R) (hFm.comp measurable_snd).aestronglyMeasurable
    (.of_forall fun q => hR _)
  simp only [Fintype.card_fin] at h5 h6 ⊢
  refine h5.trans ((integral_prod _ h6).trans (Eq.trans ?_ (integral_prod_swap _)))
  refine integral_congr_ae (.of_forall fun q => ?_)
  have h7 (σ : Fin N → ℤˣ) : ∏ j, p (q.1 j) ((√(N : ℝ))⁻¹ * ∑ i, q.2 j i * ((σ i : ℤ) : ℝ)) =
      L σ q.swap := by
    simp only [hL, dotProduct, Finset.mul_sum, mul_assoc, mul_comm (q.2 _ _), Prod.fst_swap,
      Prod.snd_swap]
  refine (integral_twoSampleDensity_mul_pi_rademacherMeasure_eq (ω := q)
    (F := fun v => G ((N : ℝ)⁻¹ * ∑ i, v.1 i * v.2 i))
    (Finset.measurable_fun_prod _ fun j _ => (hpm.of_uncurry_left (x := q.1 j)).comp
      (by fun_prop)) (by simpa only [Fintype.card_fin] using hFm)).trans ?_
  simp only [h7]
  simp only [dotProduct]

/-- **The overlap with the teacher and the overlap of the posterior law.** The labels have the
density `p` with respect to `ν`, where `p` is a regular channel with a bounded logarithm, and the
energy is the logarithm of the density. For every teacher `τ`, the mean Gibbs average of a bounded
function of the overlap with `τ` is its mean for the overlap of the signal and a sample of the
posterior law of the generalized linear model with random signs as prior. -/
theorem integral_integral_gibbs_overlap_eq_integral_glmOverlapLaw [IsProbabilityMeasure η]
    [IsFiniteMeasure ν] {D m K : Y → ℝ} (hp : IsRegularOutputChannel ν p D m K)
    (hC : ∀ y s, |Real.log (p y s)| ≤ C) (hg : Measurable (uncurry g))
    (hgp : ∀ s, η.map (g · s) = ν.withDensity fun y => ENNReal.ofReal (p y s)) {G : ℝ → ℝ}
    (hG : Measurable G) {R : ℝ} (hR : ∀ t, |G t| ≤ R) {N M : ℕ} (τ : Fin N → ℤˣ) :
    ∫ x, ∫ σ, G overlap[N, τ, σ] ∂Measure.count.tilted (fun σ =>
        ∑ a, teacherEnergy[N, fun θ z y => Real.log (p (g θ z) y), τ] σ (x a))
        ∂Measure.pi (fun _ : Fin M => typedPatternLaw[η, N]) =
      ∫ t, G t ∂glmOverlapLaw (Fin M) (Fin N) rademacherMeasure ν p (√(N : ℝ))⁻¹ 0 0 0 := by
  have hpm := hp.measurable_density
  have hp0 := hp.density_pos
  have hB : ∀ᵐ x ∂rademacherMeasure, |x| ≤ 1 :=
    TauCeti.Probability.ae_abs_le_one_rademacherMeasure
  obtain ⟨L, hL⟩ : ∃ L : (Fin N → ℤˣ) → (Fin M → Fin N → ℝ) × (Fin M → Y) → ℝ,
      ∀ σ q, L σ q = ∏ a, p (q.2 a) patternField[N, σ, q.1 a] := ⟨_, fun _ _ => rfl⟩
  have hL0 (σ q) : 0 < L σ q := hL σ q ▸ Finset.prod_pos fun a _ => hp0 _ _
  have hLm (σ) : Measurable (L σ) := by
    rw [funext (hL σ)]
    exact measurable_prod_density_patternField hpm σ
  obtain ⟨H, hH⟩ : ∃ H : (Fin N → ℤˣ) → (Fin M → Fin N → ℝ) × (Fin M → Y) → ℝ, ∀ τ q, H τ q =
      ∫ σ, G overlap[N, τ, σ] ∂Measure.count.tilted (fun σ => Real.log (L σ q)) :=
    ⟨_, fun _ _ => rfl⟩
  have hH' (τ q) : H τ q = ∑ σ, L σ q / (∑ σ, L σ q) * G overlap[N, τ, σ] := by
    simp only [hH, integral_count_tilted_smul, Real.exp_log (hL0 _ _), smul_eq_mul]
  have hHm (τ) : Measurable (H τ) := by
    rw [funext (hH' τ)]
    exact Finset.measurable_fun_sum _ fun σ _ =>
      ((hLm σ).div (Finset.measurable_fun_sum _ fun σ _ => hLm σ)).mul_const _
  have hHb (τ q) : |H τ q| ≤ R := by
    have : IsProbabilityMeasure (Measure.count.tilted fun σ => Real.log (L σ q)) :=
      isProbabilityMeasure_tilted .of_finite
    rw [hH]
    have h := norm_integral_le_of_norm_le_const (C := R) (f := fun σ => G overlap[N, τ, σ])
      (μ := Measure.count.tilted fun σ => Real.log (L σ q)) (.of_forall fun σ => hR _)
    rwa [probReal_univ, mul_one] at h
  obtain ⟨h2, h3⟩ := integrable_and_eq_integral_of_forall_teacher (M := M) hpm hp0 hC hg hgp hHm hHb
    fun τ' => by
      refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_))
        (integral_integral_gibbs_overlap_teacher_eq (M := M) (η := η)
          (f := fun θ z y => Real.log (p (g θ z) y)) ((hpm.comp
            (f := fun q : Θ × ℝ × ℝ => (g q.1 q.2.1, q.2.2)) (by fun_prop)).log) G τ' τ)
      simp only [hH, hL, Real.log_prod fun a _ => (hp0 _ _).ne']
  rw [h3, integral_glmOverlapLaw_rademacherMeasure_eq hp hG hR hL]
  simp only [hH', hL]

/-- A probability measure on `[-1, 1]` with a nonnegative mean cannot be concentrated near `-q`
only: it has some mass near `q`, or far from both `q` and `-q`. -/
private theorem half_le_measureReal_closedBall_add {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (h1 : ∀ᵐ x ∂ρ, |x| ≤ 1) (h0 : 0 ≤ ∫ x, x ∂ρ) {q δ : ℝ} (hδ1 : δ ≤ 1)
    (hq : q = 0 ∨ 2 * δ ≤ q) :
    δ / 2 ≤ ρ.real (Metric.closedBall q δ) + ρ.real {x | δ ≤ |(|x| - q)|} := by
  have hF : MeasurableSet {x : ℝ | δ ≤ |(|x| - q)|} := measurableSet_le (by fun_prop) (by fun_prop)
  rcases hq with rfl | hq
  · have h := measureReal_union_le (μ := ρ) (Metric.closedBall 0 δ) {x | δ ≤ |(|x| - 0)|}
    have h2 : Metric.closedBall 0 δ ∪ {x : ℝ | δ ≤ |(|x| - 0)|} = Set.univ :=
      Set.eq_univ_of_forall fun x => by simpa using le_total |x| δ
    rw [h2, probReal_univ] at h
    linarith
  have hi : Integrable (fun x : ℝ => x) ρ := .of_bound (by fun_prop) 1 h1
  have hK := (integrable_const (μ := ρ) (1 : ℝ)).indicator
    (Metric.isClosed_closedBall (x := q) (ε := δ)).measurableSet
  have hK' := (integrable_const (μ := ρ) (1 : ℝ)).indicator hF
  have h2 := (integrable_const (μ := ρ) (-δ)).add (hK.const_mul 2)
  have h := integral_mono_ae hi (h2.add (hK'.const_mul 2)) (h1.mono fun x hx => ?_)
  · rw [integral_add' h2 (hK'.const_mul 2),
      integral_add' (integrable_const _) (hK.const_mul 2)] at h
    simp only [integral_const_mul, integral_indicator_const _ hF, integral_const, probReal_univ,
      integral_indicator_const _ (Metric.isClosed_closedBall (x := q) (ε := δ)).measurableSet,
      smul_eq_mul, mul_one, one_mul] at h
    linarith
  · have hx := abs_le.1 hx
    simp only [Pi.add_apply]
    by_cases h3 : x ∈ Metric.closedBall q δ <;> by_cases h4 : x ∈ {x : ℝ | δ ≤ |(|x| - q)|}
    · rw [Set.indicator_of_mem h3, Set.indicator_of_mem h4]
      linarith
    · rw [Set.indicator_of_mem h3, Set.indicator_of_notMem h4]
      linarith
    · rw [Set.indicator_of_notMem h3, Set.indicator_of_mem h4]
      linarith
    · rw [Set.indicator_of_notMem h3, Set.indicator_of_notMem h4]
      rw [Metric.mem_closedBall, Real.dist_eq] at h3
      rw [Set.mem_ofPred_eq, not_le] at h4
      rcases abs_cases x with h5 | h5
      · exact absurd (h5.1 ▸ h4).le h3
      · rw [h5.1] at h4
        linarith [(abs_lt.1 h4).1]

variable {D m K : Y → ℝ} {α q : ℝ}

/-- Suppose that the variational values at the overlaps in `[q - e, q + e]` are at most `b`, which
is smaller than the limit of the free energy. Then the mass of this interval for the overlap of the
posterior law tends to zero. -/
private theorem tendsto_measureReal_closedBall_glmOverlapLaw [IsProbabilityMeasure η]
    [IsFiniteMeasure ν] (hp : IsRegularOutputChannel ν p D m K)
    (hC : ∀ y s, |Real.log (p y s)| ≤ C) (hg : Measurable (uncurry g))
    (hgp : ∀ s, η.map (g · s) = ν.withDensity fun y => ENNReal.ofReal (p y s)) (hα : 0 < α)
    {e b : ℝ} (he : Metric.closedBall q e ⊆ Ioo (-1) 1)
    (hb : ∀ t ∈ Metric.closedBall q e,
      teacherParisiValue η (fun θ z y => Real.log (p (g θ z) y)) α t ≤ b)
    (hbV : b < glmRSFreeEntropy rademacherMeasure ν p α) :
    Tendsto (fun N : ℕ => (glmOverlapLaw (Fin ⌊α * (N : ℝ)⌋₊) (Fin N) rademacherMeasure ν p
      (√(N : ℝ))⁻¹ 0 0 0).real (Metric.closedBall q e)) atTop (𝓝 0) := by
  have hpm := hp.measurable_density
  rw [← max_iSup_teacherParisiValue_log_density_eq_glmRSFreeEntropy hpm hp.density_pos hC hg hgp
    hα] at hbV
  obtain ⟨d, hd0, hd⟩ := exists_pos_eventually_integral_gibbs_overlap_mem_le_exp (ν := η)
    (C := C.toNNReal) (f := fun θ z y => Real.log (p (g θ z) y))
    ((hpm.comp (f := fun q : Θ × ℝ × ℝ => (g q.1 q.2.1, q.2.2)) (by fun_prop)).log)
    (fun _ _ _ => (hC _ _).trans (Real.le_coe_toNNReal C)) hα
    ((tendsto_nat_floor_mul_div_atTop hα.le).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    Metric.isClosed_closedBall he (I := fun _ => Metric.closedBall q e)
    (tendsto_smallSets_iff.2 fun t ht => .of_forall fun _ => subset_of_mem_nhdsSet ht) hb hbV
  have h9 : Tendsto (fun N : ℕ => Real.exp (-(d * N))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hd0)
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) (hd.mono fun N hN => ?_) h9
  have h10 := integral_integral_gibbs_overlap_eq_integral_glmOverlapLaw (M := ⌊α * (N : ℝ)⌋₊) hp hC
    hg hgp (G := (Metric.closedBall q e).indicator fun _ => 1)
    (measurable_const.indicator Metric.isClosed_closedBall.measurableSet) (R := 1)
    (fun t => by by_cases h : t ∈ Metric.closedBall q e <;> simp [h]) (1 : Fin N → ℤˣ)
  rw [integral_indicator_const _ Metric.isClosed_closedBall.measurableSet, smul_eq_mul,
    mul_one] at h10
  refine (h10.symm.trans (integral_congr_ae (.of_forall fun x => ?_))).trans_le (hN 1)
  exact (integral_indicator_const (1 : ℝ) (MeasurableSet.of_discrete
    (s := {σ : Fin N → ℤˣ | overlap[N, (1 : Fin N → ℤˣ), σ] ∈ Metric.closedBall q e}))).trans
      (by rw [smul_eq_mul, mul_one])

/-- **The best overlap with the teacher is the optimal overlap of the replica-symmetric formula.**
The labels have the density `p` with respect to `ν`, where `p` is a regular channel with a bounded
logarithm, and the energy is the logarithm of the density. Let `q < 1` be the only optimal overlap
of the generalized linear model, and suppose that the channel is informative: the laws of the label
for some two fields `s₁` and `s₂` are different. Then the variational value at the overlap `q` with
the teacher is the replica-symmetric free entropy. So the supremum over the overlaps with the
teacher is attained at `q`. -/
theorem teacherParisiValue_log_density_eq_glmRSFreeEntropy [IsProbabilityMeasure η]
    [IsFiniteMeasure ν] (hp : IsRegularOutputChannel ν p D m K)
    (hC : ∀ y s, |Real.log (p y s)| ≤ C) (hg : Measurable (uncurry g))
    (hgp : ∀ s, η.map (g · s) = ν.withDensity fun y => ENNReal.ofReal (p y s)) (hα : 0 < α)
    (hq : ∀ r, IsOptimalGLMOverlap rademacherMeasure ν p α 0 r → r = q) (hq1 : q < 1)
    {s₁ s₂ : ℝ} (hs : ¬ (fun y => p y s₁) =ᵐ[ν] fun y => p y s₂) :
    teacherParisiValue η (fun θ z y => Real.log (p (g θ z) y)) α q =
      glmRSFreeEntropy rademacherMeasure ν p α := by
  have hB : ∀ᵐ x ∂rademacherMeasure, |x| ≤ 1 :=
    TauCeti.Probability.ae_abs_le_one_rademacherMeasure
  have hfm : Measurable fun x : Θ × ℝ × ℝ => Real.log (p (g x.1 x.2.1) x.2.2) :=
    (hp.measurable_density.comp (f := fun q : Θ × ℝ × ℝ => (g q.1 q.2.1, q.2.2)) (by fun_prop)).log
  have h2 : Integrable (fun x : ℝ => x ^ 2) rademacherMeasure :=
    TauCeti.integrable_pow_of_ae_abs_le hB 2
  obtain ⟨r, hr⟩ := hp.exists_isOptimalGLMOverlap h2 hα.le le_rfl
  have hq0 : 0 ≤ q := hq r hr ▸ (hr.mem_Icc h2 le_rfl).1
  have hq' : q ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hq1⟩
  refine le_antisymm ?_ (not_lt.1 fun hlt => ?_)
  · rw [← max_iSup_teacherParisiValue_log_density_eq_glmRSFreeEntropy hp.measurable_density
      hp.density_pos hC hg hgp hα]
    refine le_max_of_le_left (le_ciSup (f := fun s : Ioo (-1 : ℝ) 1 => teacherParisiValue η
      (fun θ z y => Real.log (p (g θ z) y)) α s) ?_ ⟨q, hq'⟩)
    exact ⟨_, Set.forall_mem_range.2 fun s => (coe_teacherParisiValue_and_mem_Icc (ν := η) (α := α)
      (C := C.toNNReal) hfm (fun _ _ _ => (hC _ _).trans (Real.le_coe_toNNReal C)) s.property).2.2⟩
  obtain ⟨b, hb1, hb2⟩ := exists_between hlt
  have hcont := continuousAt_teacherParisiValue_of_abs_le (ν := η)
    (f := fun θ z y => Real.log (p (g θ z) y)) hfm (fun _ _ _ => hC _ _) hq' hα
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hcont.eventually (gt_mem_nhds hb1)).and (isOpen_Ioo.mem_nhds hq'))
  obtain ⟨e, he0, heε, he1, hqe⟩ : ∃ e > 0, e ≤ ε ∧ e ≤ 1 ∧ (q = 0 ∨ 2 * e ≤ q) := by
    rcases hq0.eq_or_lt with h | h
    · exact ⟨min ε 1, by positivity, min_le_left _ _, min_le_right _ _, .inl h.symm⟩
    · exact ⟨min ε (q / 2), by positivity, min_le_left _ _, (min_le_right _ _).trans (by linarith),
        .inr (by linarith [min_le_right ε (q / 2)])⟩
  replace hball := (Metric.closedBall_subset_closedBall heε).trans hball
  have h6 : Tendsto (fun N : ℕ => N + 1) atTop atTop := tendsto_add_atTop_nat 1
  have h11 := hp.tendsto_measureReal_le_abs_abs_sub_glmOverlapLaw hB (l := atTop)
    (κ := fun N : ℕ => Fin ⌊α * (N + 1 : ℕ)⌋₊) (ι := fun N : ℕ => Fin (N + 1)) hα
    (by simpa only [Fintype.card_fin, Function.comp_def] using
      ((tendsto_nat_floor_mul_div_atTop hα.le).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).comp h6)
    (by simpa only [Fintype.card_fin] using h6) hq hs he0
  simp only [Fintype.card_fin] at h11
  have h12 := ((tendsto_measureReal_closedBall_glmOverlapLaw hp hC hg hgp hα
    (fun t ht => (hball ht).2) (fun t ht => (hball ht).1.le) hb2).comp h6).add h11
  rw [add_zero] at h12
  refine (half_pos he0).not_ge (ge_of_tendsto' h12 fun N => ?_)
  have := isProbabilityMeasure_glmOverlapLaw (μ := rademacherMeasure)
    (κ := Fin ⌊α * ((N + 1 : ℕ) : ℝ)⌋₊)
    (ι := Fin (N + 1))
    hp.measurable_density (fun y s => (hp.density_pos y s).le) hp.integral_eq_one
    (√((N + 1 : ℕ) : ℝ))⁻¹ 0 0 0
  refine half_le_measureReal_closedBall_add ((ae_abs_le_glmOverlapLaw hB _ _ _ _).mono
    fun x hx => by simpa using hx) ?_ he1 hqe
  simpa only [pow_one] using (hp.integral_pow_glmOverlapLaw_nonneg_and_mono hB
    (√((N + 1 : ℕ) : ℝ))⁻¹ 0 0 (d := 0) (e := 0) (by simp) 1).1

end SpinGlasses

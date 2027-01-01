/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModel
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherParisiFormula
public import TauCeti.Probability.Distributions.Rademacher.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelMeasurableChannel
import LeanMachineLearning.ForMathlib.Probability.Moments.SignSum.SignSumTail
import LeanMachineLearning.ForMathlib.Probability.UniformOn
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# The Parisi formula with a teacher is replica symmetric if the student knows the channel

The labels of the Ising perceptron are drawn from a channel: for the field `z` of the teacher, the
label has the density `p · z` with respect to a finite measure `ν`. Let the energy of a
configuration for one pattern be the logarithm of the density of its label. Then the partition
function is the likelihood of a generalized linear model whose prior is the law of a random sign,
and the Gibbs measure is the posterior. So the mean free energy is the free entropy of this model,
for all numbers of spins and patterns.

Both sides have a limit. The limit of the free energy is the supremum over the overlaps with the
teacher of a variational value, which is an infimum over all monotone paths
(`TeacherParisiFormula.lean`). The limit of the free entropy is the replica-symmetric formula, which
has one real parameter for the overlap (`GeneralizedLinearModelMeasurableChannel.lean`). Therefore
the two are equal. The proof does not analyze the minimizing path.

The labels are written as `g θ z` with independent noise `θ`. For a label in a standard Borel space
there is such a function for every channel, with a uniform variable `θ` in the unit interval, by
Mathlib's `ProbabilityTheory.Kernel.exists_measurable_map_eq_unitInterval`.

## Main results

* `SpinGlasses.integral_isingPatternFreeEnergy_log_density_eq_glmFreeEntropy`: the equality for
  finite numbers of spins and patterns.
* `SpinGlasses.max_iSup_teacherParisiValue_log_density_eq_glmRSFreeEntropy`: the equality of the two
  formulas.
* `SpinGlasses.iSup_teacherParisiValue_log_density_eq_glmRSFreeEntropy`: the case of densities that
  are continuous in the field, where the overlaps `1` and `-1` need no separate term.

## References

* No source found for the equality of the two formulas. Replica symmetry for a student who knows the
  channel is expected in physics, see L. Zdeborová and F. Krzakala, *Statistical physics of
  inference: thresholds and algorithms*, Advances in Physics (2016), arXiv:1511.02476.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open Set (Ioo Icc)
open Function (uncurry)
open scoped Matrix
open TauCeti.Probability (rademacherMeasure)

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y] {η : Measure Θ} {ν : Measure Y}
  {p : Y → ℝ → ℝ} {g : Θ → ℝ → Y} {N M : ℕ} {C : ℝ}

omit [MeasurableSpace Y] in
/-- The likelihood of a generalized linear model with random signs as prior, as a mean over the
configurations. -/
private theorem glmLikelihood_rademacherMeasure_eq (Φ : Fin M → Fin N → ℝ) (y : Fin M → Y)
    (hpm : ∀ y, Measurable (p y)) :
    glmLikelihood rademacherMeasure p (.of Φ) y =
      (2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ, ∏ a, p (y a) patternField[N, σ, Φ a] := by
  have h1 : Measurable fun x : Fin N → ℝ =>
      ∏ k, p (y k) ((√(Fintype.card (Fin N)))⁻¹ * ∑ i, Matrix.of Φ k i * x i) :=
    Finset.measurable_fun_prod _ fun k _ => (hpm _).comp (by fun_prop)
  rw [glmLikelihood_def,
    ← measurePreserving_coe_uniformOn_pi_rademacherMeasure.integral_comp_of_aestronglyMeasurable
      h1.aestronglyMeasurable, TauCeti.Probability.integral_uniformOn_univ]
  simp only [Fintype.card_pi, Fintype.card_units_int, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, smul_eq_mul, dotProduct, Finset.mul_sum,
    Matrix.of_apply]
  simp only [mul_assoc, mul_comm]

omit [MeasurableSpace Y] in
/-- The logarithm of the likelihood is at most the number of observations times the bound of the
logarithm of the density. -/
private theorem abs_log_glmLikelihood_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpm : ∀ y, Measurable (p y)) (hp0 : ∀ y s, 0 < p y s) (hC : ∀ y s, |Real.log (p y s)| ≤ C)
    (Φ : Fin M → Fin N → ℝ) (y : Fin M → Y) :
    |Real.log (glmLikelihood μ p (.of Φ) y)| ≤ M * C := by
  have h1 (s : Fin M → ℝ) : ∏ a, p (y a) (s a) = Real.exp (∑ a, Real.log (p (y a) (s a))) := by
    simp only [Real.exp_sum, Real.exp_log (hp0 _ _)]
  simp only [glmLikelihood_def, h1]
  refine abs_log_integral_exp_le_of_ae_abs_le (Finset.measurable_fun_sum _ fun a _ =>
    ((hpm _).comp (by fun_prop)).log).aemeasurable (.of_forall fun x => ?_)
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ C fun a _ =>
    hC _ _).trans_eq (by simp))

/-- The likelihood is a measurable function of the design and the observations. -/
private theorem measurable_glmLikelihood_rademacherMeasure (hpm : Measurable (uncurry p)) :
    Measurable fun q : (Fin M → Fin N → ℝ) × (Fin M → Y) =>
      glmLikelihood rademacherMeasure p (.of q.1) q.2 := by
  simp only [glmLikelihood_rademacherMeasure_eq _ _ fun y => hpm.of_uncurry_left (x := y)]
  refine (Finset.measurable_fun_sum _ fun σ _ => Finset.measurable_fun_prod _ fun a _ =>
    hpm.comp (f := fun q : (Fin M → Fin N → ℝ) × (Fin M → Y) =>
      (q.2 a, patternField[N, σ, q.1 a])) ?_).const_mul _
  simp only [dotProduct]
  fun_prop

/-- The product of the densities of the labels is a measurable function of the patterns and the
labels. -/
theorem measurable_prod_density_patternField (hpm : Measurable (uncurry p)) (σ : Fin N → ℤˣ) :
    Measurable fun q : (Fin M → Fin N → ℝ) × (Fin M → Y) =>
      ∏ a, p (q.2 a) patternField[N, σ, q.1 a] := by
  refine Finset.measurable_fun_prod _ fun a _ => hpm.comp
    (f := fun q : (Fin M → Fin N → ℝ) × (Fin M → Y) => (q.2 a, patternField[N, σ, q.1 a])) ?_
  simp only [dotProduct]
  fun_prop

/-- **The joint law of the patterns and their labels for the teacher** `τ`. A bounded function `H`
of the patterns and the labels has the mean `∫ (∏ a, p (y a) (z a)) * H`, where `z a` is the field
of the teacher, and the integral is over independent Gaussian patterns and the reference measure of
the labels. -/
theorem integrable_and_integral_comp_teacher_labels_eq [IsProbabilityMeasure η] [IsFiniteMeasure ν]
    (hpm : Measurable (uncurry p)) (hp0 : ∀ y s, 0 < p y s) (hC : ∀ y s, |Real.log (p y s)| ≤ C)
    (hg : Measurable (uncurry g))
    (hgp : ∀ s, η.map (g · s) = ν.withDensity fun y => ENNReal.ofReal (p y s))
    {H : (Fin M → Fin N → ℝ) × (Fin M → Y) → ℝ} (hHm : Measurable H) {R : ℝ}
    (hHb : ∀ q, |H q| ≤ R) (τ : Fin N → ℤˣ) :
    Integrable (fun q : (Fin M → Fin N → ℝ) × (Fin M → Y) =>
      (∏ a, p (q.2 a) patternField[N, τ, q.1 a]) * H q)
      ((Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1).prod (Measure.pi fun _ => ν)) ∧
    ∫ x, H (fun a => (x a).2, fun a => g (x a).1 patternField[N, τ, (x a).2])
      ∂Measure.pi (fun _ : Fin M => typedPatternLaw[η, N]) =
    ∫ q, (∏ a, p (q.2 a) patternField[N, τ, q.1 a]) * H q
      ∂(Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1).prod (Measure.pi fun _ => ν) := by
  have hi : Integrable (fun q : (Fin M → Fin N → ℝ) × (Fin M → Y) =>
      (∏ a, p (q.2 a) patternField[N, τ, q.1 a]) * H q)
      ((Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1).prod
        (Measure.pi fun _ => ν)) := by
    refine .of_bound ((measurable_prod_density_patternField hpm τ).mul hHm).aestronglyMeasurable
      (Real.exp C ^ M * R) (.of_forall fun q => ?_)
    rw [norm_mul, Real.norm_of_nonneg (Finset.prod_nonneg fun a _ => (hp0 _ _).le)]
    exact mul_le_mul ((Finset.prod_le_prod₀ (fun a _ => (hp0 _ _).le) fun a _ =>
      (Real.log_le_iff_le_exp (hp0 _ _)).1 (abs_le.1 (hC (q.2 a) _)).2).trans_eq (by simp))
        (hHb q) (norm_nonneg _) (by positivity)
  have h3 : Measurable fun q : (Fin M → Θ) × (Fin M → Fin N → ℝ) =>
      H (q.2, fun a => g (q.1 a) patternField[N, τ, q.2 a]) := by
    refine hHm.comp (measurable_snd.prodMk (.of_eval fun a => hg.comp
      (f := fun q : (Fin M → Θ) × (Fin M → Fin N → ℝ) =>
        (q.1 a, patternField[N, τ, q.2 a])) ?_))
    simp only [dotProduct]
    fun_prop
  refine ⟨hi, ((measurePreserving_arrowProdEquivProdArrow Θ (Fin N → ℝ) (Fin M) (fun _ => η)
    fun _ => Measure.pi fun _ => gaussianReal 0 1).integral_comp_of_aestronglyMeasurable
      h3.aestronglyMeasurable).trans ?_⟩
  rw [integral_prod_symm _ (.of_bound h3.aestronglyMeasurable R (.of_forall fun q => hHb _)),
    integral_prod _ hi]
  refine integral_congr_ae (.of_forall fun Φ => ?_)
  have h4 (a : Fin M) : MeasurePreserving (fun θ => g θ patternField[N, τ, Φ a]) η
      (ν.withDensity fun y => ENNReal.ofReal (p y patternField[N, τ, Φ a])) :=
    ⟨hg.comp measurable_prodMk_right, hgp _⟩
  have h5 (a : Fin M) := (h4 a).sigmaFinite
  refine ((measurePreserving_pi _ _ h4).integral_comp_of_aestronglyMeasurable
    (g := fun y => H (Φ, y)) (hHm.comp measurable_prodMk_left).aestronglyMeasurable).trans ?_
  have h7 (a : Fin M) : Measurable fun y => p y patternField[N, τ, Φ a] :=
    hpm.comp measurable_prodMk_right
  rw [TauCeti.pi_withDensity _ fun a => (h7 a).ennreal_ofReal]
  simp only [← ENNReal.ofReal_prod_of_nonneg fun a _ => (hp0 _ _).le]
  exact TauCeti.MeasureTheory.integral_withDensity_ofReal
    (Finset.measurable_fun_prod _ fun a _ => (h7 a).comp (measurable_pi_apply a)).aemeasurable
    (.of_forall fun y => Finset.prod_nonneg fun a _ => (hp0 _ _).le) _

/-- **The mean over the teachers.** Let `H τ` be bounded functions of the patterns and the labels.
If the mean of `H τ` for the labels of the teacher `τ` is the same number `c` for all `τ`, then `c`
is the integral of the mean over `τ` of the densities of the labels times `H τ`. -/
theorem integrable_and_eq_integral_of_forall_teacher [IsProbabilityMeasure η] [IsFiniteMeasure ν]
    (hpm : Measurable (uncurry p)) (hp0 : ∀ y s, 0 < p y s) (hC : ∀ y s, |Real.log (p y s)| ≤ C)
    (hg : Measurable (uncurry g))
    (hgp : ∀ s, η.map (g · s) = ν.withDensity fun y => ENNReal.ofReal (p y s))
    {H : (Fin N → ℤˣ) → (Fin M → Fin N → ℝ) × (Fin M → Y) → ℝ} (hHm : ∀ τ, Measurable (H τ))
    {R : ℝ} (hHb : ∀ τ q, |H τ q| ≤ R) {c : ℝ}
    (hc : ∀ τ, ∫ x, H τ (fun a => (x a).2, fun a => g (x a).1 patternField[N, τ, (x a).2])
      ∂Measure.pi (fun _ : Fin M => typedPatternLaw[η, N]) = c) :
    Integrable (fun q : (Fin M → Fin N → ℝ) × (Fin M → Y) => (2 ^ N)⁻¹ *
      ∑ τ : Fin N → ℤˣ, (∏ a, p (q.2 a) patternField[N, τ, q.1 a]) * H τ q)
      ((Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1).prod (Measure.pi fun _ => ν)) ∧
    c = ∫ q : (Fin M → Fin N → ℝ) × (Fin M → Y), (2 ^ N)⁻¹ *
      ∑ τ : Fin N → ℤˣ, (∏ a, p (q.2 a) patternField[N, τ, q.1 a]) * H τ q
      ∂(Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1).prod (Measure.pi fun _ => ν) := by
  have h (τ : Fin N → ℤˣ) :=
    integrable_and_integral_comp_teacher_labels_eq hpm hp0 hC hg hgp (hHm τ) (hHb τ) τ
  refine ⟨(integrable_finsetSum _ fun τ _ => (h τ).1).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun τ _ => (h τ).1,
    Finset.sum_congr rfl fun τ _ => (h τ).2.symm.trans (hc τ)]
  simp

/-- **The perceptron whose energy is the log-likelihood of the labels is a generalized linear
model.** The labels `g θ z` of a pattern with the field `z` of the teacher have the density `p · z`
with respect to `ν`. The energy of a configuration is the logarithm of the probability density of
the labels. Then the mean free energy is the free entropy of the generalized linear model with
random signs as prior. -/
theorem integral_isingPatternFreeEnergy_log_density_eq_glmFreeEntropy [IsProbabilityMeasure η]
    [IsFiniteMeasure ν] (hpm : Measurable (uncurry p)) (hp0 : ∀ y s, 0 < p y s)
    (hC : ∀ y s, |Real.log (p y s)| ≤ C) (hg : Measurable (uncurry g))
    (hgp : ∀ s, η.map (g · s) = ν.withDensity fun y => ENNReal.ofReal (p y s))
    (τ : Fin N → ℤˣ) :
    ∫ x, isingPatternFreeEnergy teacherEnergy[N, fun θ z y => Real.log (p (g θ z) y), τ] x
        ∂Measure.pi (fun _ : Fin M => typedPatternLaw[η, N]) =
      glmFreeEntropy (Fin M) (Fin N) rademacherMeasure ν p := by
  have hpy (y : Y) : Measurable (p y) := hpm.of_uncurry_left
  have h1 (τ' : Fin N → ℤˣ) (x : Fin M → Θ × (Fin N → ℝ)) :
      isingPatternFreeEnergy teacherEnergy[N, fun θ z y => Real.log (p (g θ z) y), τ'] x =
        Real.log (glmLikelihood rademacherMeasure p (.of fun a => (x a).2)
          fun a => g (x a).1 patternField[N, τ', (x a).2]) := by
    rw [isingPatternFreeEnergy_def, glmLikelihood_rademacherMeasure_eq _ _ hpy]
    simp only [Real.exp_sum, Real.exp_log (hp0 _ _)]
  obtain ⟨h2, h3⟩ := integrable_and_eq_integral_of_forall_teacher (M := M) hpm hp0 hC hg hgp
    (H := fun _ q => Real.log (glmLikelihood rademacherMeasure p (.of q.1) q.2))
    (fun _ => (measurable_glmLikelihood_rademacherMeasure hpm).log)
    (fun _ q => abs_log_glmLikelihood_le hpy hp0 hC q.1 q.2) fun τ' => by
      have h4 := (identDistrib_isingPatternFreeEnergy_teacher (M := M) (ν := η)
        (μ := gaussianReal 0 1) (f := fun θ z y => Real.log (p (g θ z) y)) ((hpm.comp
          (f := fun q : Θ × ℝ × ℝ => (g q.1 q.2.1, q.2.2)) (by fun_prop)).log) τ' τ).integral_eq
      exact (integral_congr_ae (.of_forall fun x => (h1 τ' x).symm)).trans h4
  simp only [← Finset.sum_mul, ← mul_assoc, ← glmLikelihood_rademacherMeasure_eq _ _ hpy] at h2 h3
  rw [h3, glmFreeEntropy_def]
  exact integral_prod _ h2

section Limit

variable {α : ℝ}

/-- **Replica symmetry when the student knows the channel.** The labels have the density `p` with
respect to `ν`, and the energy is the logarithm of this density. Then the largest of three numbers
is the replica-symmetric free entropy of the generalized linear model. The first number is the
supremum of the variational values over the overlaps `s ∈ (-1, 1)` with the teacher. The other two
are the values of the configurations `τ` and `-τ`, where `τ` is the teacher. -/
theorem max_iSup_teacherParisiValue_log_density_eq_glmRSFreeEntropy [IsProbabilityMeasure η]
    [IsFiniteMeasure ν] (hpm : Measurable (uncurry p)) (hp0 : ∀ y s, 0 < p y s)
    (hC : ∀ y s, |Real.log (p y s)| ≤ C) (hg : Measurable (uncurry g))
    (hgp : ∀ s, η.map (g · s) = ν.withDensity fun y => ENNReal.ofReal (p y s)) (hα : 0 < α) :
    max (⨆ s : Ioo (-1 : ℝ) 1, teacherParisiValue η (fun θ z y => Real.log (p (g θ z) y)) α s)
        (max (α * ∫ θ, Real.log (p (g θ.1 θ.2) θ.2) ∂η.prod (gaussianReal 0 1) - Real.log 2)
          (α * ∫ θ, Real.log (p (g θ.1 θ.2) (-θ.2)) ∂η.prod (gaussianReal 0 1) - Real.log 2)) =
      glmRSFreeEntropy rademacherMeasure ν p α := by
  have hM := (tendsto_nat_floor_mul_div_atTop hα.le).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h1 (s : ℝ) : ∫ y, p y s ∂ν = 1 := by
    have h2 : IsProbabilityMeasure (ν.withDensity fun y => ENNReal.ofReal (p y s)) :=
      hgp s ▸ (Measure.isProbabilityMeasure_map_iff
        (hg.comp measurable_prodMk_right).aemeasurable).2 inferInstance
    have h3 := TauCeti.MeasureTheory.integral_withDensity_ofReal (μ := ν) (g := fun _ => (1 : ℝ))
      (hpm.comp (measurable_prodMk_right (y := s))).aemeasurable
      (.of_forall fun y => (hp0 y s).le)
    simpa using h3.symm
  have h2 : Integrable (fun x : ℝ => x ^ 2) rademacherMeasure :=
    .of_bound (by fun_prop) 1 (TauCeti.Probability.ae_abs_le_one_rademacherMeasure.mono fun x hx =>
      (Real.norm_of_nonneg (sq_nonneg x)).trans_le ((sq_le_one_iff_abs_le_one x).2 hx))
  have h3 := tendsto_integral_isingPatternFreeEnergy_teacher (ν := η) (C := C.toNNReal)
    (f := fun θ z y => Real.log (p (g θ z) y)) ((hpm.comp
      (f := fun q : Θ × ℝ × ℝ => (g q.1 q.2.1, q.2.2)) (by fun_prop)).log)
    (fun θ z y => (hC _ _).trans (Real.le_coe_toNNReal C)) hα hM fun _ _ => 1
  simp only [integral_isingPatternFreeEnergy_log_density_eq_glmFreeEntropy hpm hp0 hC hg hgp] at h3
  have h6 : Tendsto (fun N : ℕ => N + 1) atTop atTop := tendsto_add_atTop_nat 1
  have h5 : Tendsto (fun N : ℕ => (⌊α * (N + 1 : ℕ)⌋₊ : ℝ) / (N + 1 : ℕ)) atTop (𝓝 α) := hM.comp h6
  have h4 := tendsto_glmFreeEntropy_of_measurable (l := atTop)
    (κ := fun N : ℕ => Fin ⌊α * (N + 1 : ℕ)⌋₊) (ι := fun N : ℕ => Fin (N + 1)) (K := Real.exp C)
    hpm
    (fun y s => ⟨(hp0 y s).le, (Real.log_le_iff_le_exp (hp0 y s)).1 (abs_le.1 (hC y s)).2⟩) h1 h2
    (a := α) (by simpa only [Fintype.card_fin] using h5)
    (by simpa only [Fintype.card_fin] using h6)
  simp only [Fintype.card_fin] at h4
  exact tendsto_nhds_unique (h3.comp (tendsto_add_atTop_nat 1)) h4

/-- **Replica symmetry when the student knows the channel, for continuous densities.** If the
density `p y` of the labels is continuous in the field, then the supremum over the overlaps
`s ∈ (-1, 1)` with the teacher of the variational value, which is an infimum over all monotone
paths, is the replica-symmetric free entropy of the generalized linear model. -/
theorem iSup_teacherParisiValue_log_density_eq_glmRSFreeEntropy [IsProbabilityMeasure η]
    [IsFiniteMeasure ν] (hpm : Measurable (uncurry p)) (hpc : ∀ y, Continuous (p y))
    (hp0 : ∀ y s, 0 < p y s) (hC : ∀ y s, |Real.log (p y s)| ≤ C) (hg : Measurable (uncurry g))
    (hgp : ∀ s, η.map (g · s) = ν.withDensity fun y => ENNReal.ofReal (p y s)) (hα : 0 < α) :
    ⨆ s : Ioo (-1 : ℝ) 1, teacherParisiValue η (fun θ z y => Real.log (p (g θ z) y)) α s =
      glmRSFreeEntropy rademacherMeasure ν p α := by
  have h1 {s₀ : ℝ} (hs₀ : s₀ ^ 2 = 1) := mul_integral_sub_log_two_le_iSup_teacherParisiValue
    (ν := η) (C := C.toNNReal) (f := fun θ z y => Real.log (p (g θ z) y)) ((hpm.comp
      (f := fun q : Θ × ℝ × ℝ => (g q.1 q.2.1, q.2.2)) (by fun_prop)).log)
    (fun θ z y => (hC _ _).trans (Real.le_coe_toNNReal C)) hα.le hs₀
    (.of_forall fun θ => ((hpc _).log fun s => (hp0 _ s).ne').continuousAt)
  have h2 := h1 (one_pow 2)
  have h3 := h1 (s₀ := -1) (by norm_num)
  simp only [one_mul, neg_mul] at h2 h3
  rw [← max_iSup_teacherParisiValue_log_density_eq_glmRSFreeEntropy hpm hp0 hC hg hgp hα,
    max_eq_left (max_le h2 h3)]

end Limit

end SpinGlasses

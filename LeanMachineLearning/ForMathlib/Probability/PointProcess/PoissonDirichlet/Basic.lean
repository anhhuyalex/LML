/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.GiryMonad
import LeanMachineLearning.ForMathlib.Analysis.RpowTsum
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ExtOfIoi
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.NthLargestAtom
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.RestrictPartition
import LeanMachineLearning.ForMathlib.Probability.PointProcess.Poisson.CharFun
import LeanMachineLearning.ForMathlib.Probability.PointProcess.Poisson.Partition
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.PoissonDirichlet.Intensity
import LeanMachineLearning.ForMathlib.Probability.PointProcess.Poisson.AlmostSurePoints
import LeanMachineLearning.ForMathlib.Probability.PointProcess.Poisson.BlockSampling

/-!
# The Poisson–Dirichlet intensity

The intensity of the Poisson point process used to construct `PD(ζ)` is
`ζ x ^ (-1 - ζ) dx` on the positive half-line. The counting measure itself is represented by
the existing `ProbabilityTheory.poissonCountingMeasure`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open TauCeti.Probability (zetaIntensity ae_pos_zetaIntensity zetaIntensity_Iic_zero
  zetaIntensity_Ioi zetaIntensity_univ setLIntegral_Ioi_rpow_zetaIntensity
  setLIntegral_Ioo_rpow_zetaIntensity)
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- **The tails determine the intensity.** A measure on `(0, ∞)` with mass `c s ^ (-ζ)` above every
`s > 0` is `c` times the intensity `ζ x ^ (-1 - ζ) dx`. -/
theorem eq_smul_zetaIntensity_of_Ioi {ζ : ℝ} (hζ : 0 < ζ) {c : ℝ≥0∞} (hc : c ≠ ∞)
    {μ : Measure ℝ} (h0 : ∀ᵐ x ∂μ, 0 < x)
    (h : ∀ s, 0 < s → μ (Ioi s) = c * ENNReal.ofReal (s ^ (-ζ))) :
    μ = c • zetaIntensity ζ := by
  refine Measure.ext_of_Ioi_of_lt (a := 0) (by simpa [ae_iff, Iic] using h0)
    (by simp [zetaIntensity_Iic_zero]) (fun s hs => ?_) fun s hs => ?_
  · exact h s hs ▸ ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top
  · rw [h s hs, smul_apply, zetaIntensity_Ioi hζ hs, smul_eq_mul]

/-- The mass of the intensity of the points above one, raised to the power `a`:
`∫_{[1,∞)} x ^ a ζ x ^ (-1-ζ) dx = ζ / (ζ - a)` for `a < ζ`. This is
`TauCeti.Probability.setLIntegral_Ioi_rpow_zetaIntensity` at `t = 1`, written with an indicator. -/
private theorem lintegral_indicator_Ici_rpow_zetaIntensity {ζ a : ℝ} (haζ : a < ζ) :
    ∫⁻ x, (Ici (1 : ℝ)).indicator (fun x => ENNReal.ofReal x ^ a) x ∂zetaIntensity ζ =
      ENNReal.ofReal (ζ / (ζ - a)) := by
  rw [lintegral_indicator measurableSet_Ici, ← setLIntegral_congr (Ioi_ae_eq_Ici (a := (1 : ℝ))),
    setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 1 < x) =>
      ENNReal.ofReal_rpow_of_pos (zero_lt_one.trans hx),
    setLIntegral_Ioi_rpow_zetaIntensity haζ zero_lt_one, Real.one_rpow, mul_one]

/-- The first moment of the points of the intensity below one. -/
private theorem setLIntegral_Ioo_ofReal_zetaIntensity {ζ : ℝ} (hζ1 : ζ < 1) :
    ∫⁻ x in Ioo 0 1, ENNReal.ofReal x ∂zetaIntensity ζ = ENNReal.ofReal (ζ / (1 - ζ)) := by
  simpa using setLIntegral_Ioo_rpow_zetaIntensity hζ1 zero_le_one

/-- Expected small-point mass from Campbell's identity. The result assumes only Campbell's
formula, so it applies to any construction of the Poisson counting measure. -/
theorem expected_poisson_sum_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ζ : ℝ} (hζ1 : ζ < 1)
    {M : Ω → Measure ℝ}
    (hCamp : ∀ f : ℝ → ℝ≥0∞, Measurable f →
      ∫⁻ ω, ∫⁻ x, f x ∂(M ω) ∂P = ∫⁻ x, f x ∂(zetaIntensity ζ)) :
    ∫⁻ ω, ∫⁻ x in Ioo 0 1, ENNReal.ofReal x ∂(M ω) ∂P =
      ENNReal.ofReal (ζ / (1 - ζ)) := by
  simp only [← lintegral_indicator measurableSet_Ioo]
  exact (hCamp _ (ENNReal.measurable_ofReal.indicator measurableSet_Ioo)).trans
    (by
      rw [lintegral_indicator measurableSet_Ioo, setLIntegral_Ioo_ofReal_zetaIntensity hζ1])

/-- The fractional-moment argument only uses Campbell for the small-mass and
large-mass test functions. In particular it does not require Campbell at zero. The parameter `ζ`
enters only through the values of the two tests; the exponent needs `0 < a ≤ 1`. -/
theorem lintegral_poisson_sum_rpow_le_of_two_tests {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ζ a : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1)
    {M : Ω → Measure ℝ} (hMm : AEMeasurable M P)
    (hatom : ∀ ω, ∃ (N : ι → ℕ) (X : ι → ℕ → ℝ), M ω = poissonCountingMeasure N X)
    (hsmall : ∫⁻ ω, ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal x ∂(M ω) ∂P =
      ENNReal.ofReal (ζ / (1 - ζ)))
    (hlarge : ∫⁻ ω, ∫⁻ x,
        ((Ici (1 : ℝ)).indicator fun y => ENNReal.ofReal y ^ a) x ∂(M ω) ∂P =
      ENNReal.ofReal (ζ / (ζ - a))) :
    ∫⁻ ω, (∫⁻ x in Ioi 0, ENNReal.ofReal x ∂(M ω)) ^ a ∂P ≤
      1 + ENNReal.ofReal (ζ / (1 - ζ)) + ENNReal.ofReal (ζ / (ζ - a)) := by
  set g₂ : ℝ → ℝ≥0∞ := (Ici (1 : ℝ)).indicator fun x => ENNReal.ofReal x ^ a with hg₂
  have hg₂m : Measurable g₂ := (ENNReal.measurable_ofReal.pow_const a).indicator measurableSet_Ici
  have hA : AEMeasurable (fun ω => ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal x ∂(M ω)) P :=
    (Measure.measurable_lintegral_restrict measurableSet_Ioo
      ENNReal.measurable_ofReal).comp_aemeasurable hMm
  have hB : AEMeasurable (fun ω => ∫⁻ x, g₂ x ∂(M ω)) P :=
    (Measure.measurable_lintegral hg₂m).comp_aemeasurable hMm
  have hpt : ∀ ω, (∫⁻ x in Ioi 0, ENNReal.ofReal x ∂(M ω)) ^ a ≤
      1 + ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal x ∂(M ω) + ∫⁻ x, g₂ x ∂(M ω) := by
    intro ω
    rw [← Ioo_union_Ici_eq_Ioi zero_lt_one, lintegral_union measurableSet_Ici
      ((Iio_disjoint_Ici le_rfl).mono_left Ioo_subset_Iio_self)]
    refine (ENNReal.rpow_add_le_add_rpow _ _ ha0.le ha1).trans ?_
    refine add_le_add (ENNReal.rpow_le_one_add ha0.le ha1) ?_
    obtain ⟨N, X, hω⟩ := hatom ω
    rw [hω, ← lintegral_indicator measurableSet_Ici,
      lintegral_poissonCountingMeasure_eq_tsum N X
        (ENNReal.measurable_ofReal.indicator measurableSet_Ici),
      lintegral_poissonCountingMeasure_eq_tsum N X hg₂m]
    refine (ENNReal.rpow_tsum_le_tsum_rpow _ ha0 ha1).trans (le_of_eq (tsum_congr fun q => ?_))
    by_cases h : X q.val.1 q.val.2 ∈ Ici (1 : ℝ)
    · simp [hg₂, indicator_of_mem h]
    · simp [hg₂, indicator_of_notMem h, ENNReal.zero_rpow_of_pos ha0]
  calc ∫⁻ ω, (∫⁻ x in Ioi 0, ENNReal.ofReal x ∂(M ω)) ^ a ∂P
      ≤ ∫⁻ ω, (1 + ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal x ∂(M ω) + ∫⁻ x, g₂ x ∂(M ω)) ∂P :=
        lintegral_mono hpt
    _ = 1 + ENNReal.ofReal (ζ / (1 - ζ)) + ENNReal.ofReal (ζ / (ζ - a)) := by
        rw [lintegral_add_right' _ hB, lintegral_add_right' _ hA, hsmall, hlarge]
        simp only [lintegral_const, measure_univ, mul_one]

/-- **Lemma 2.1, quantitative form (Panchenko, Eq. (2.15)).** For `0 < a < ζ < 1`, the `a`-th moment
of the total mass `∑_{x ∈ Π} x` of the `ζ`-Poisson process is at most
`1 + ζ / (1 - ζ) + ζ / (ζ - a)`. It is stated in `ℝ≥0∞`, so it also shows that the total mass is
finite almost surely (see `ae_lintegral_poisson_lt_top`), unlike a real-valued statement, which
would be vacuous on the event `∑ x = ∞` where `ENNReal.toReal ∞ = 0`.

The process enters only through Campbell's formula and through the fact that each `M ω` is a
counting measure `poissonCountingMeasure N X` (the subadditivity `(∑ xᵢ) ^ a ≤ ∑ xᵢ ^ a` is an
atomic statement and fails for diffuse measures). -/
theorem lintegral_poisson_sum_rpow_le {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ζ a : ℝ} (ha0 : 0 < a) (haζ : a < ζ) (hζ1 : ζ < 1)
    {M : Ω → Measure ℝ} (hMm : AEMeasurable M P)
    (hatom : ∀ ω, ∃ (N : ι → ℕ) (X : ι → ℕ → ℝ), M ω = poissonCountingMeasure N X)
    (hCamp : ∀ f : ℝ → ℝ≥0∞, Measurable f →
      ∫⁻ ω, ∫⁻ x, f x ∂(M ω) ∂P = ∫⁻ x, f x ∂(zetaIntensity ζ)) :
    ∫⁻ ω, (∫⁻ x in Ioi 0, ENNReal.ofReal x ∂(M ω)) ^ a ∂P ≤
      1 + ENNReal.ofReal (ζ / (1 - ζ)) + ENNReal.ofReal (ζ / (ζ - a)) := by
  have hζ0 : 0 < ζ := ha0.trans haζ
  have hsmall := expected_poisson_sum_lt_one hζ1 hCamp
  have hg : Measurable ((Ici (1 : ℝ)).indicator fun y => ENNReal.ofReal y ^ a) :=
    (ENNReal.measurable_ofReal.pow_const a).indicator measurableSet_Ici
  have hlarge := (hCamp _ hg).trans (lintegral_indicator_Ici_rpow_zetaIntensity haζ)
  exact lintegral_poisson_sum_rpow_le_of_two_tests ha0 (by linarith) hMm hatom hsmall hlarge

variable {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ζ : ℝ}
  {M : Ω → Measure ℝ}

omit [IsProbabilityMeasure P] in
/-- The `a`-th power of the total mass `∑_{x ∈ Π} x` is measurable in the sample point. -/
theorem aemeasurable_lintegral_poisson_sum_rpow (hMm : AEMeasurable M P) (a : ℝ) :
    AEMeasurable (fun ω => (∫⁻ x in Ioi 0, ENNReal.ofReal x ∂(M ω)) ^ a) P :=
  ((Measure.measurable_lintegral_restrict measurableSet_Ioi
    ENNReal.measurable_ofReal).comp_aemeasurable hMm).pow_const a

/-- **The total mass `∑_{x ∈ Π} x` of the `ζ`-Poisson process is finite almost surely.** This is a
consequence of Lemma 2.1 (any `a ∈ (0, ζ)` works): the `a`-th moment of the total mass is finite,
so the total mass is. -/
theorem ae_lintegral_poisson_lt_top (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hMm : AEMeasurable M P)
    (hatom : ∀ ω, ∃ (N : ι → ℕ) (X : ι → ℕ → ℝ), M ω = poissonCountingMeasure N X)
    (hCamp : ∀ f : ℝ → ℝ≥0∞, Measurable f →
      ∫⁻ ω, ∫⁻ x, f x ∂(M ω) ∂P = ∫⁻ x, f x ∂(zetaIntensity ζ)) :
    ∀ᵐ ω ∂P, ∫⁻ x in Ioi 0, ENNReal.ofReal x ∂(M ω) < ∞ := by
  have ha0 : 0 < ζ / 2 := by positivity
  have hbound := lintegral_poisson_sum_rpow_le ha0 (by linarith : ζ / 2 < ζ) hζ1 hMm hatom hCamp
  have hm := aemeasurable_lintegral_poisson_sum_rpow hMm (ζ / 2)
  have hfin : ∫⁻ ω, (∫⁻ x in Ioi 0, ENNReal.ofReal x ∂(M ω)) ^ (ζ / 2) ∂P ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) hbound
  filter_upwards [ae_lt_top' hm hfin] with ω hω
  exact (ENNReal.rpow_lt_top_iff_of_pos ha0).1 hω

/-- **Lemma 2.1, real form.** `𝔼 (∑_{x ∈ Π} x) ^ a < ∞` for `0 < a < ζ < 1`: the total mass has an
integrable `a`-th power. Finiteness of the mass itself is `ae_lintegral_poisson_lt_top`. -/
theorem integrable_poisson_sum_rpow {a : ℝ} (ha0 : 0 < a) (haζ : a < ζ) (hζ1 : ζ < 1)
    (hMm : AEMeasurable M P)
    (hatom : ∀ ω, ∃ (N : ι → ℕ) (X : ι → ℕ → ℝ), M ω = poissonCountingMeasure N X)
    (hCamp : ∀ f : ℝ → ℝ≥0∞, Measurable f →
      ∫⁻ ω, ∫⁻ x, f x ∂(M ω) ∂P = ∫⁻ x, f x ∂(zetaIntensity ζ)) :
    Integrable (fun ω => (∫⁻ x in Ioi 0, ENNReal.ofReal x ∂(M ω)).toReal ^ a) P := by
  have hbound := lintegral_poisson_sum_rpow_le ha0 haζ hζ1 hMm hatom hCamp
  have hm := aemeasurable_lintegral_poisson_sum_rpow hMm a
  have := integrable_toReal_of_lintegral_ne_top hm
    (ne_top_of_le_ne_top (by simp) hbound)
  simpa only [ENNReal.toReal_rpow] using this

/-- **Lemma 2.1 (Panchenko, Eq. (2.15)).** For `0 < a < ζ < 1`,
`𝔼 (∑_{x ∈ Π} x) ^ a ≤ 1 + ζ / (1 - ζ) + ζ / (ζ - a)`. -/
theorem integral_poisson_sum_rpow_le {a : ℝ} (ha0 : 0 < a) (haζ : a < ζ) (hζ1 : ζ < 1)
    (hMm : AEMeasurable M P)
    (hatom : ∀ ω, ∃ (N : ι → ℕ) (X : ι → ℕ → ℝ), M ω = poissonCountingMeasure N X)
    (hCamp : ∀ f : ℝ → ℝ≥0∞, Measurable f →
      ∫⁻ ω, ∫⁻ x, f x ∂(M ω) ∂P = ∫⁻ x, f x ∂(zetaIntensity ζ)) :
    ∫ ω, (∫⁻ x in Ioi 0, ENNReal.ofReal x ∂(M ω)).toReal ^ a ∂P ≤
      1 + ζ / (1 - ζ) + ζ / (ζ - a) := by
  have hζ0 : 0 < ζ := ha0.trans haζ
  have hbound := lintegral_poisson_sum_rpow_le ha0 haζ hζ1 hMm hatom hCamp
  have hm := aemeasurable_lintegral_poisson_sum_rpow hMm a
  have hfin : ∫⁻ ω, (∫⁻ x in Ioi 0, ENNReal.ofReal x ∂(M ω)) ^ a ∂P ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) hbound
  have hae : ∀ᵐ ω ∂P, (∫⁻ x in Ioi 0, ENNReal.ofReal x ∂(M ω)) ^ a < ∞ := ae_lt_top' hm hfin
  simp_rw [ENNReal.toReal_rpow]
  rw [integral_toReal hm hae]
  have h1 : 0 ≤ ζ / (1 - ζ) := div_nonneg hζ0.le (by linarith)
  have h2 : 0 ≤ ζ / (ζ - a) := div_nonneg hζ0.le (by linarith)
  calc (∫⁻ ω, (∫⁻ x in Ioi 0, ENNReal.ofReal x ∂(M ω)) ^ a ∂P).toReal
      ≤ (1 + ENNReal.ofReal (ζ / (1 - ζ)) + ENNReal.ofReal (ζ / (ζ - a))).toReal :=
        ENNReal.toReal_mono (by simp) hbound
    _ = 1 + ζ / (1 - ζ) + ζ / (ζ - a) := by
        rw [ENNReal.toReal_add (by simp) ENNReal.ofReal_ne_top,
          ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top]
        simp only [ENNReal.toReal_one, ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2]

section BlockModel

/-! ### The `ζ`-Poisson process built from independent blocks

Below, `M ω = poissonCountingMeasure (Nₙ ω) (Xₙₗ ω)` is the counting measure of independent blocks
`Bₙ = (Nₙ, (Xₙₗ)ₗ) ~ Po(rₙ) ⊗ νₙ^{⊗ℕ}` whose intensity `∑ₙ rₙ νₙ` is `zetaIntensity ζ`. -/

variable [Countable ι] (ν : ι → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)] (r : ι → ℝ≥0)
  {B : ι → Ω → ℕ × (ℕ → ℝ)}

omit [IsProbabilityMeasure P] in
/-- Campbell's formula for the ζ-Poisson counting measure. -/
theorem lintegral_lintegral_zeta_of_blocks
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    (hμ : zetaIntensity ζ = Measure.sum fun n => (r n : ℝ≥0∞) • ν n)
    (hM : ∀ ω, M ω = poissonCountingMeasure (fun n => (B n ω).1) (fun n l => (B n ω).2 l))
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ x, f x ∂(M ω) ∂P = ∫⁻ x, f x ∂(zetaIntensity ζ) := by
  simp_rw [hM]
  rw [lintegral_poissonCountingMeasure ν r hlaw hf, ← hμ]

/-- **Lemma 2.1 for the block construction** (Panchenko, Eq. (2.15)). -/
theorem integral_poisson_sum_rpow_le_of_blocks {a : ℝ} (ha0 : 0 < a) (haζ : a < ζ) (hζ1 : ζ < 1)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    (hμ : zetaIntensity ζ = Measure.sum fun n => (r n : ℝ≥0∞) • ν n)
    (hM : ∀ ω, M ω = poissonCountingMeasure (fun n => (B n ω).1) (fun n l => (B n ω).2 l)) :
    Integrable (fun ω => (∫⁻ x in Ioi 0, ENNReal.ofReal x ∂(M ω)).toReal ^ a) P ∧
      ∫ ω, (∫⁻ x in Ioi 0, ENNReal.ofReal x ∂(M ω)).toReal ^ a ∂P ≤
        1 + ζ / (1 - ζ) + ζ / (ζ - a) := by
  have hMm : AEMeasurable M P := funext hM ▸ aemeasurable_poissonCountingMeasure_of_hasLaw hlaw
  have hatom : ∀ ω, ∃ (N : ι → ℕ) (X : ι → ℕ → ℝ), M ω = poissonCountingMeasure N X :=
    fun ω => ⟨_, _, hM ω⟩
  have hCamp := fun f (hf : Measurable f) => lintegral_lintegral_zeta_of_blocks ν r hlaw hμ hM hf
  exact ⟨integrable_poisson_sum_rpow ha0 haζ hζ1 hMm hatom hCamp,
    integral_poisson_sum_rpow_le ha0 haζ hζ1 hMm hatom hCamp⟩

/-- The total mass `∑_{x ∈ Π} x` of the block construction is finite almost surely. -/
theorem ae_lintegral_poisson_lt_top_of_blocks (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    (hμ : zetaIntensity ζ = Measure.sum fun n => (r n : ℝ≥0∞) • ν n)
    (hM : ∀ ω, M ω = poissonCountingMeasure (fun n => (B n ω).1) (fun n l => (B n ω).2 l)) :
    ∀ᵐ ω ∂P, ∫⁻ x in Ioi 0, ENNReal.ofReal x ∂(M ω) < ∞ :=
  ae_lintegral_poisson_lt_top hζ0 hζ1
    (funext hM ▸ aemeasurable_poissonCountingMeasure_of_hasLaw hlaw)
    (fun ω => ⟨_, _, hM ω⟩) fun _ hf => lintegral_lintegral_zeta_of_blocks ν r hlaw hμ hM hf

omit [IsProbabilityMeasure P] ν r in
/-- The function `min(|x|, 1)` is integrable for the intensity `ζ x ^ (-1 - ζ) dx`, if
`0 < ζ < 1`. -/
theorem integrable_min_norm_one_zetaIntensity (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    Integrable (fun x : ℝ => min ‖x‖ 1) (zetaIntensity ζ) := by
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => le_min (norm_nonneg _) zero_le_one)]
  calc ∫⁻ x, ENNReal.ofReal (min ‖x‖ 1) ∂zetaIntensity ζ
      ≤ ∫⁻ x, ((Ioo (0 : ℝ) 1).indicator ENNReal.ofReal x + (Ici (1 : ℝ)).indicator
          (fun x => ENNReal.ofReal x ^ (0 : ℝ)) x) ∂zetaIntensity ζ := by
        refine lintegral_mono_ae ((ae_pos_zetaIntensity ζ).mono fun x hx => ?_)
        rcases lt_or_ge x 1 with h | h
        · simp [indicator, hx, h, abs_of_pos hx, not_le.2 h]
        · simp [indicator, h, not_lt.2 h]
    _ = ENNReal.ofReal (ζ / (1 - ζ)) + ENNReal.ofReal (ζ / (ζ - 0)) := by
        rw [lintegral_add_left (ENNReal.measurable_ofReal.indicator measurableSet_Ioo),
          lintegral_indicator measurableSet_Ioo, setLIntegral_Ioo_ofReal_zetaIntensity hζ1,
          lintegral_indicator_Ici_rpow_zetaIntensity hζ0]
    _ < ∞ := by simp

omit [IsProbabilityMeasure P] ν r in
/-- **The points of the `ζ`-Poisson process.** Let a Poisson process on any space `S` be built from
independent blocks, and let `f` map its intensity to `ζ x ^ (-1 - ζ) dx`, where `0 < ζ < 1`. For
example, `f` can be the identity of `ℝ`, or the projection of points with marks to their first
coordinate. Then almost surely there are infinitely many points, and the values of `f` at the points
are positive, summable and pairwise distinct. -/
theorem ae_zetaPoissonBlocks {S : Type*} [MeasurableSpace S] (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    {ν : ι → Measure S} [∀ n, IsProbabilityMeasure (ν n)] {r : ι → ℝ≥0}
    {B : ι → Ω → ℕ × (ℕ → S)} (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    {f : S → ℝ} (hf : Measurable f)
    (hμ : (Measure.sum fun n => (r n : ℝ≥0∞) • ν n).map f = zetaIntensity ζ) :
    ∀ᵐ ω ∂P, Infinite {q : ι × ℕ // q.2 < (B q.1 ω).1} ∧
      (∀ q : {q : ι × ℕ // q.2 < (B q.1 ω).1}, 0 < f ((B q.val.1 ω).2 q.val.2)) ∧
      Summable (fun q : {q : ι × ℕ // q.2 < (B q.1 ω).1} => f ((B q.val.1 ω).2 q.val.2)) ∧
      Function.Injective
        fun q : {q : ι × ℕ // q.2 < (B q.1 ω).1} => f ((B q.val.1 ω).2 q.val.2) := by
  have htop : (Measure.sum fun n => (r n : ℝ≥0∞) • ν n) univ = ∞ := by
    rw [← preimage_univ (f := f), ← Measure.map_apply hf MeasurableSet.univ, hμ]
    exact zetaIntensity_univ hζ0
  filter_upwards [ae_infinite_poissonBlocks hB hlaw htop,
    ae_forall_poissonBlocks hlaw (ae_of_ae_map hf.aemeasurable (hμ ▸ ae_pos_zetaIntensity ζ)),
    ae_summable_norm_poissonBlocks hlaw hf.stronglyMeasurable
      ((hμ ▸ integrable_min_norm_one_zetaIntensity hζ0 hζ1).comp_measurable hf),
    ae_injective_poissonBlocks hB hlaw hf (hμ ▸ inferInstance)] with ω h1 h2 h3 h4
  exact ⟨h1, h2, h3.of_norm, h4⟩

end BlockModel

end ProbabilityTheory

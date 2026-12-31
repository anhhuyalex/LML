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
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- The intensity `ζ x ^ (-1 - ζ) dx` on the positive half-line. -/
noncomputable def zetaPoissonMeasure (ζ : ℝ) : Measure ℝ :=
  volume.withDensity fun x =>
    if 0 < x then ENNReal.ofReal (ζ * x ^ (-1 - ζ)) else 0

/-- The defining formula of `zetaPoissonMeasure`, for rewriting. -/
theorem zetaPoissonMeasure_def (ζ : ℝ) :
    zetaPoissonMeasure ζ =
      volume.withDensity fun x =>
      if 0 < x then ENNReal.ofReal (ζ * x ^ (-1 - ζ)) else 0 := rfl

instance nullSingletonClass_zetaPoissonMeasure (ζ : ℝ) :
    NullSingletonClass (zetaPoissonMeasure ζ) := by
  simp only [zetaPoissonMeasure_def]
  infer_instance

instance sigmaFinite_zetaPoissonMeasure (ζ : ℝ) :
    SigmaFinite (zetaPoissonMeasure ζ) := by
  simp only [zetaPoissonMeasure_def]
  exact SigmaFinite.withDensity_of_ne_top' (fun x => by
    split_ifs <;> simp)

/-- The ζ-Poisson intensity does not charge the nonpositive half-line. -/
theorem zetaPoissonMeasure_Iic_zero (ζ : ℝ) : zetaPoissonMeasure ζ (Iic 0) = 0 := by
  rw [zetaPoissonMeasure, withDensity_apply _ measurableSet_Iic]
  rw [setLIntegral_congr_fun measurableSet_Iic (g := fun _ => 0)
    fun x hx => by simp [not_lt.2 (mem_Iic.1 hx)]]
  simp

/-- The intensity is carried by the positive reals. -/
theorem ae_pos_zetaPoissonMeasure (ζ : ℝ) : ∀ᵐ x ∂zetaPoissonMeasure ζ, 0 < x := by
  rw [ae_iff]
  simpa [Iic] using zetaPoissonMeasure_Iic_zero ζ

/-- The `a`-th moment of the power-law density above one,
`∫_{(1,∞)} ζ x ^ (a - 1 - ζ) dx = ζ / (ζ - a)` for `a < ζ`. -/
theorem integral_Ioi_zeta_rpow_add {ζ a : ℝ} (haζ : a < ζ) :
    ∫ x in Ioi (1 : ℝ), ζ * x ^ (a - 1 - ζ) = ζ / (ζ - a) := by
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : a - 1 - ζ < -1)
    (by norm_num : (0 : ℝ) < 1)]
  have h2 : ζ - a ≠ 0 := by linarith
  have h3 : a - ζ ≠ 0 := by linarith
  rw [show a - 1 - ζ + 1 = a - ζ by ring, Real.one_rpow]
  field_simp
  ring

/-- The power-law density has unit mass above one. -/
theorem integral_Ioi_zeta_rpow {ζ : ℝ} (hζ : 0 < ζ) :
    ∫ x in Ioi (1 : ℝ), ζ * x ^ (-1 - ζ) = 1 := by
  simpa [zero_sub, div_self hζ.ne'] using integral_Ioi_zeta_rpow_add (a := 0) hζ

/-- The first moment of points below one, evaluated at the intensity measure. -/
theorem integral_Ioo_zeta_rpow {ζ : ℝ} (hζ1 : ζ < 1) :
    ∫ x in Ioo (0 : ℝ) 1, ζ * x ^ (-ζ) = ζ / (1 - ζ) := by
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [integral_rpow (Or.inl (by linarith : -1 < -ζ))]
  simp only [Real.one_rpow, Real.zero_rpow (by linarith : -ζ + 1 ≠ 0)]
  ring

/-- The mass of the intensity above `s > 0` is `s ^ (-ζ)`. -/
theorem zetaPoissonMeasure_Ioi {ζ s : ℝ} (hζ : 0 < ζ) (hs : 0 < s) :
    zetaPoissonMeasure ζ (Ioi s) = ENNReal.ofReal (s ^ (-ζ)) := by
  rw [zetaPoissonMeasure, withDensity_apply _ measurableSet_Ioi]
  have heq : (∫⁻ x in Ioi s,
      if 0 < x then ENNReal.ofReal (ζ * x ^ (-1 - ζ)) else 0) =
      ∫⁻ x in Ioi s, ENNReal.ofReal (ζ * x ^ (-1 - ζ)) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp [lt_trans hs (mem_Ioi.mp hx)]
  rw [heq]
  have hf : IntegrableOn (fun x : ℝ => ζ * x ^ (-1 - ζ)) (Ioi s) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - ζ < -1) hs).const_mul ζ
  rw [← ofReal_integral_eq_lintegral_ofReal hf]
  · congr 1
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -1 - ζ < -1) hs,
      show -1 - ζ + 1 = -ζ by ring]
    field_simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg hζ.le (Real.rpow_nonneg (le_of_lt (lt_trans hs (mem_Ioi.mp hx))) _)

/-- For `ζ ≤ 0` the density is not positive, and the intensity is zero. -/
theorem zetaPoissonMeasure_of_nonpos {ζ : ℝ} (hζ : ζ ≤ 0) : zetaPoissonMeasure ζ = 0 := by
  rw [zetaPoissonMeasure_def]
  convert withDensity_zero (μ := (volume : Measure ℝ)) using 2
  funext x
  split_ifs with hx
  · exact ENNReal.ofReal_eq_zero.2 (mul_nonpos_of_nonpos_of_nonneg hζ (Real.rpow_nonneg hx.le _))
  · rfl

/-- **The tails determine the intensity.** A measure on `(0, ∞)` with mass `c s ^ (-ζ)` above every
`s > 0` is `c` times the intensity `ζ x ^ (-1 - ζ) dx`. -/
theorem eq_smul_zetaPoissonMeasure_of_Ioi {ζ : ℝ} (hζ : 0 < ζ) {c : ℝ≥0∞} (hc : c ≠ ∞)
    {μ : Measure ℝ} (h0 : ∀ᵐ x ∂μ, 0 < x)
    (h : ∀ s, 0 < s → μ (Ioi s) = c * ENNReal.ofReal (s ^ (-ζ))) :
    μ = c • zetaPoissonMeasure ζ := by
  refine Measure.ext_of_Ioi_of_lt (a := 0) (by simpa [ae_iff, Iic] using h0)
    (by simp [zetaPoissonMeasure_Iic_zero]) (fun s hs => ?_) fun s hs => ?_
  · exact h s hs ▸ ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top
  · rw [h s hs, smul_apply, zetaPoissonMeasure_Ioi hζ hs, smul_eq_mul]

/-- The mass of the intensity above one is exactly one. -/
theorem zetaPoissonMeasure_Ioi_one {ζ : ℝ} (hζ : 0 < ζ) :
    zetaPoissonMeasure ζ (Ioi 1) = 1 := by
  simp [zetaPoissonMeasure_Ioi hζ zero_lt_one]

/-- The `ζ`-intensity as an integral against Lebesgue measure on the positive half-line. -/
theorem lintegral_zetaPoissonMeasure (ζ : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂zetaPoissonMeasure ζ =
      ∫⁻ x in Ioi 0, ENNReal.ofReal (ζ * x ^ (-1 - ζ)) * f x := by
  have hd : Measurable (fun x : ℝ => if 0 < x then ENNReal.ofReal (ζ * x ^ (-1 - ζ)) else 0) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).ite measurableSet_Ioi measurable_const
  rw [zetaPoissonMeasure, lintegral_withDensity_eq_lintegral_mul _ hd hf,
    ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun x => ?_
  by_cases hx : 0 < x <;> simp [hx, indicator]

/-- The `b`-th moment of the intensity over a set `A` of positive reals,
`∫_A x ^ b ζ x ^ (-1 - ζ) dx`, written with the exponents combined. -/
theorem lintegral_zetaPoissonMeasure_indicator_rpow {ζ b : ℝ} (hζ : 0 ≤ ζ) (hb : 0 ≤ b)
    {A : Set ℝ} (hA : MeasurableSet A) (hA0 : A ⊆ Ioi 0) :
    ∫⁻ x, A.indicator (fun x => ENNReal.ofReal x ^ b) x ∂zetaPoissonMeasure ζ =
      ∫⁻ x in A, ENNReal.ofReal (ζ * x ^ (b - 1 - ζ)) := by
  have hm : Measurable (A.indicator fun x => ENNReal.ofReal x ^ b) :=
    (ENNReal.measurable_ofReal.pow_const b).indicator hA
  rw [lintegral_zetaPoissonMeasure ζ hm]
  have h1 : ∀ x ∈ Ioi (0 : ℝ), ENNReal.ofReal (ζ * x ^ (-1 - ζ)) *
      A.indicator (fun x => ENNReal.ofReal x ^ b) x =
      A.indicator (fun x => ENNReal.ofReal (ζ * x ^ (b - 1 - ζ))) x := by
    intro x hx
    by_cases h : x ∈ A
    · have hx0 : 0 < x := hx
      simp only [indicator_of_mem h]
      rw [ENNReal.ofReal_rpow_of_nonneg hx.le hb, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_assoc, ← Real.rpow_add hx]
      ring_nf
    · simp [indicator_of_notMem h]
  rw [setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_indicator hA,
    Measure.restrict_restrict hA, inter_eq_left.2 hA0]

/-- The mass of the intensity of the points above one, raised to the power `a`:
`∫_{[1,∞)} x ^ a ζ x ^ (-1-ζ) dx = ζ / (ζ - a)` for `0 ≤ a < ζ`. -/
theorem lintegral_zetaPoissonMeasure_Ici_rpow {ζ a : ℝ} (ha : 0 ≤ a)
    (haζ : a < ζ) :
    ∫⁻ x, (Ici (1 : ℝ)).indicator (fun x => ENNReal.ofReal x ^ a) x ∂zetaPoissonMeasure ζ =
      ENNReal.ofReal (ζ / (ζ - a)) := by
  have hζ : 0 < ζ := by linarith
  rw [lintegral_zetaPoissonMeasure_indicator_rpow hζ.le ha measurableSet_Ici
      fun x (hx : 1 ≤ x) => lt_of_lt_of_le zero_lt_one hx,
    ← setLIntegral_congr (Ioi_ae_eq_Ici (a := (1 : ℝ)))]
  have hint : IntegrableOn (fun x : ℝ => ζ * x ^ (a - 1 - ζ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : a - 1 - ζ < -1)
      (by norm_num : (0 : ℝ) < 1)).const_mul ζ
  rw [← ofReal_integral_eq_lintegral_ofReal hint, integral_Ioi_zeta_rpow_add haζ]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact mul_nonneg hζ.le (Real.rpow_nonneg (lt_trans zero_lt_one hx).le _)

/-- Small-mass first moment of the `ζ`-Poisson intensity: `∫_{(0,1)} x dμ_ζ = ζ / (1 - ζ)`. -/
theorem lintegral_zetaPoissonMeasure_Ioo_one {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    (∫⁻ x, (Ioo (0 : ℝ) 1).indicator ENNReal.ofReal x ∂zetaPoissonMeasure ζ) =
      ENNReal.ofReal (ζ / (1 - ζ)) := by
  have hf : (Ioo (0 : ℝ) 1).indicator ENNReal.ofReal =
      (Ioo (0 : ℝ) 1).indicator fun x => ENNReal.ofReal x ^ (1 : ℝ) := by
    simp only [ENNReal.rpow_one]
  rw [hf, lintegral_zetaPoissonMeasure_indicator_rpow hζ0.le zero_le_one measurableSet_Ioo
    Ioo_subset_Ioi_self, show (1 : ℝ) - 1 - ζ = -ζ by ring]
  have hi : IntegrableOn (fun x : ℝ => ζ * x ^ (-ζ)) (Ioo 0 1) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).2
      (by linarith : -1 < -ζ)).const_mul ζ
  rw [← ofReal_integral_eq_lintegral_ofReal hi, integral_Ioo_zeta_rpow hζ1]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact mul_nonneg hζ0.le (Real.rpow_nonneg hx.1.le _)

/-- Expected small-point mass from Campbell's identity. The result assumes only Campbell's
formula, so it applies to any construction of the Poisson counting measure. -/
theorem expected_poisson_sum_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    {M : Ω → Measure ℝ}
    (hCamp : ∀ f : ℝ → ℝ≥0∞, Measurable f →
      ∫⁻ ω, ∫⁻ x, f x ∂(M ω) ∂P = ∫⁻ x, f x ∂(zetaPoissonMeasure ζ)) :
    ∫⁻ ω, ∫⁻ x in Ioo 0 1, ENNReal.ofReal x ∂(M ω) ∂P =
      ENNReal.ofReal (ζ / (1 - ζ)) := by
  simp only [← lintegral_indicator measurableSet_Ioo]
  exact (hCamp _ (ENNReal.measurable_ofReal.indicator measurableSet_Ioo)).trans
    (lintegral_zetaPoissonMeasure_Ioo_one hζ0 hζ1)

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
      ∫⁻ ω, ∫⁻ x, f x ∂(M ω) ∂P = ∫⁻ x, f x ∂(zetaPoissonMeasure ζ)) :
    ∫⁻ ω, (∫⁻ x in Ioi 0, ENNReal.ofReal x ∂(M ω)) ^ a ∂P ≤
      1 + ENNReal.ofReal (ζ / (1 - ζ)) + ENNReal.ofReal (ζ / (ζ - a)) := by
  have hζ0 : 0 < ζ := ha0.trans haζ
  have hsmall := expected_poisson_sum_lt_one hζ0 hζ1 hCamp
  have hg : Measurable ((Ici (1 : ℝ)).indicator fun y => ENNReal.ofReal y ^ a) :=
    (ENNReal.measurable_ofReal.pow_const a).indicator measurableSet_Ici
  have hlarge := (hCamp _ hg).trans (lintegral_zetaPoissonMeasure_Ici_rpow
    ha0.le haζ)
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
      ∫⁻ ω, ∫⁻ x, f x ∂(M ω) ∂P = ∫⁻ x, f x ∂(zetaPoissonMeasure ζ)) :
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
      ∫⁻ ω, ∫⁻ x, f x ∂(M ω) ∂P = ∫⁻ x, f x ∂(zetaPoissonMeasure ζ)) :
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
      ∫⁻ ω, ∫⁻ x, f x ∂(M ω) ∂P = ∫⁻ x, f x ∂(zetaPoissonMeasure ζ)) :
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

/-- The intensity `ζ x ^ (-1 - ζ) dx` has infinite mass near `0`: the process has infinitely many
points. -/
theorem zetaPoissonMeasure_Ioi_zero {ζ : ℝ} (hζ : 0 < ζ) :
    zetaPoissonMeasure ζ (Ioi 0) = ∞ := by
  by_contra hne
  have h1 : zetaPoissonMeasure ζ (Ioi 0) =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (ζ * x ^ (-1 - ζ)) := by
    rw [zetaPoissonMeasure, withDensity_apply _ measurableSet_Ioi]
    exact setLIntegral_congr_fun measurableSet_Ioi fun x hx => by simp [mem_Ioi.1 hx]
  rw [h1] at hne
  have hm : AEStronglyMeasurable (fun x : ℝ => ζ * x ^ (-1 - ζ)) (volume.restrict (Ioi 0)) :=
    (by fun_prop : Measurable fun x : ℝ => ζ * x ^ (-1 - ζ)).aestronglyMeasurable
  have hint : Integrable (fun x : ℝ => ζ * x ^ (-1 - ζ)) (volume.restrict (Ioi 0)) :=
    (lintegral_ofReal_ne_top_iff_integrable hm
      ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun x hx =>
        mul_nonneg hζ.le (Real.rpow_nonneg (le_of_lt hx) _)))).1 hne
  have hIoo : IntegrableOn (fun x : ℝ => x ^ (-1 - ζ)) (Ioo 0 1) := by
    have h2 : IntegrableOn (fun x : ℝ => ζ * x ^ (-1 - ζ)) (Ioo 0 1) :=
      hint.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
    have h3 := h2.const_mul ζ⁻¹
    simp only [← mul_assoc, inv_mul_cancel₀ hζ.ne', one_mul] at h3
    exact h3
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).1 hIoo
  linarith

section BlockModel

/-! ### The `ζ`-Poisson process built from independent blocks

Below, `M ω = poissonCountingMeasure (Nₙ ω) (Xₙₗ ω)` is the counting measure of independent blocks
`Bₙ = (Nₙ, (Xₙₗ)ₗ) ~ Po(rₙ) ⊗ νₙ^{⊗ℕ}` whose intensity `∑ₙ rₙ νₙ` is `zetaPoissonMeasure ζ`. -/

variable [Countable ι] (ν : ι → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)] (r : ι → ℝ≥0)
  {B : ι → Ω → ℕ × (ℕ → ℝ)}

omit [IsProbabilityMeasure P] in
/-- Campbell's formula for the ζ-Poisson counting measure. -/
theorem lintegral_lintegral_zeta_of_blocks
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    (hμ : zetaPoissonMeasure ζ = Measure.sum fun n => (r n : ℝ≥0∞) • ν n)
    (hM : ∀ ω, M ω = poissonCountingMeasure (fun n => (B n ω).1) (fun n l => (B n ω).2 l))
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ x, f x ∂(M ω) ∂P = ∫⁻ x, f x ∂(zetaPoissonMeasure ζ) := by
  simp_rw [hM]
  rw [lintegral_poissonCountingMeasure ν r hlaw hf, ← hμ]

/-- **Lemma 2.1 for the block construction** (Panchenko, Eq. (2.15)). -/
theorem integral_poisson_sum_rpow_le_of_blocks {a : ℝ} (ha0 : 0 < a) (haζ : a < ζ) (hζ1 : ζ < 1)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    (hμ : zetaPoissonMeasure ζ = Measure.sum fun n => (r n : ℝ≥0∞) • ν n)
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
    (hμ : zetaPoissonMeasure ζ = Measure.sum fun n => (r n : ℝ≥0∞) • ν n)
    (hM : ∀ ω, M ω = poissonCountingMeasure (fun n => (B n ω).1) (fun n l => (B n ω).2 l)) :
    ∀ᵐ ω ∂P, ∫⁻ x in Ioi 0, ENNReal.ofReal x ∂(M ω) < ∞ :=
  ae_lintegral_poisson_lt_top hζ0 hζ1
    (funext hM ▸ aemeasurable_poissonCountingMeasure_of_hasLaw hlaw)
    (fun ω => ⟨_, _, hM ω⟩) fun _ hf => lintegral_lintegral_zeta_of_blocks ν r hlaw hμ hM hf

omit [IsProbabilityMeasure P] ν r in
/-- The function `min(|x|, 1)` is integrable for the intensity `ζ x ^ (-1 - ζ) dx`, if
`0 < ζ < 1`. -/
theorem integrable_min_norm_one_zetaPoissonMeasure (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    Integrable (fun x : ℝ => min ‖x‖ 1) (zetaPoissonMeasure ζ) := by
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => le_min (norm_nonneg _) zero_le_one)]
  calc ∫⁻ x, ENNReal.ofReal (min ‖x‖ 1) ∂zetaPoissonMeasure ζ
      ≤ ∫⁻ x, ((Ioo (0 : ℝ) 1).indicator ENNReal.ofReal x + (Ici (1 : ℝ)).indicator
          (fun x => ENNReal.ofReal x ^ (0 : ℝ)) x) ∂zetaPoissonMeasure ζ := by
        refine lintegral_mono_ae ((ae_pos_zetaPoissonMeasure ζ).mono fun x hx => ?_)
        rcases lt_or_ge x 1 with h | h
        · simp [indicator, hx, h, abs_of_pos hx, not_le.2 h]
        · simp [indicator, h, not_lt.2 h]
    _ = ENNReal.ofReal (ζ / (1 - ζ)) + ENNReal.ofReal (ζ / (ζ - 0)) := by
        rw [lintegral_add_left (ENNReal.measurable_ofReal.indicator measurableSet_Ioo),
          lintegral_zetaPoissonMeasure_Ioo_one hζ0 hζ1,
          lintegral_zetaPoissonMeasure_Ici_rpow le_rfl hζ0]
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
    (hμ : (Measure.sum fun n => (r n : ℝ≥0∞) • ν n).map f = zetaPoissonMeasure ζ) :
    ∀ᵐ ω ∂P, Infinite {q : ι × ℕ // q.2 < (B q.1 ω).1} ∧
      (∀ q : {q : ι × ℕ // q.2 < (B q.1 ω).1}, 0 < f ((B q.val.1 ω).2 q.val.2)) ∧
      Summable (fun q : {q : ι × ℕ // q.2 < (B q.1 ω).1} => f ((B q.val.1 ω).2 q.val.2)) ∧
      Function.Injective
        fun q : {q : ι × ℕ // q.2 < (B q.1 ω).1} => f ((B q.val.1 ω).2 q.val.2) := by
  have htop : (Measure.sum fun n => (r n : ℝ≥0∞) • ν n) univ = ∞ := by
    rw [← preimage_univ (f := f), ← Measure.map_apply hf MeasurableSet.univ, hμ]
    exact top_le_iff.1 (zetaPoissonMeasure_Ioi_zero hζ0 ▸ measure_mono (subset_univ _))
  filter_upwards [ae_infinite_poissonBlocks hB hlaw htop,
    ae_forall_poissonBlocks hlaw (ae_of_ae_map hf.aemeasurable (hμ ▸ ae_pos_zetaPoissonMeasure ζ)),
    ae_summable_norm_poissonBlocks hlaw hf.stronglyMeasurable
      ((hμ ▸ integrable_min_norm_one_zetaPoissonMeasure hζ0 hζ1).comp_measurable hf),
    ae_injective_poissonBlocks hB hlaw hf (hμ ▸ inferInstance)] with ω h1 h2 h3 h4
  exact ⟨h1, h2, h3.of_norm, h4⟩

end BlockModel

end ProbabilityTheory

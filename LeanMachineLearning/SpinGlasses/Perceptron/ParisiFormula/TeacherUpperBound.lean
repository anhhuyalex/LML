/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.IndependentEnergyConcentration
import LeanMachineLearning.ForMathlib.Topology.SelectionsOnCompact
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherFieldUpperBound
public import TauCeti.Probability.ProductMeasure
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.ExpSq
import TauCeti.Probability.Distributions.Gaussian.Symmetry
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EnrichedModel
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldPathExtension
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MagnetizationFieldFunctional
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherLabels
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AffineCompositionInMean
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FixedOverlapWeights

/-!
# The upper bound for the free energy with labels given by a teacher

The energy of a configuration `σ` for the pattern `(θ, y)` is
`f θ (N^{-1/2} τ · y) (N^{-1/2} σ · y)`, where `τ` is the teacher. `TeacherFieldUpperBound.lean`
bounds the free energy of the configurations with a given overlap with the teacher. Here these
bounds are combined to a bound for all configurations.

* One pattern changes every free energy by at most a constant. So the free energies at the at most
  `N + 1` overlaps are close to their means at the same time, and the mean of the total free energy
  is close to the largest mean at one overlap.
* The bounds at one overlap are uniform, because the overlaps lie in the compact set `[-1, 1]`.
* The bounds at one overlap are known for the limits `s₀ ∈ (-1, 1)`. For the limits `1` and `-1` the
  number of configurations is not exponentially large, and the free energy is bounded by the mean
  energy of one configuration. The mean energy is a function `m(s)` of the overlap. It is
  continuous in `(-1, 1)`, but not at `1` and `-1`: for `f θ z y = -1` if `y = z`, and `0` if
  `y ≠ z`, it is `0` in `(-1, 1)` and `-1` at `1`. For `|s| < 1` the bound at the overlap `s`
  is also a bound for the mean energy, so only the two values `m(1)` and `m(-1)` enter the result.

## Main results

* `SpinGlasses.eventually_integral_log_sum_exp_mem_resampled_le`: from the free energies at fixed
  overlaps to the configurations with an overlap in a set.
* `SpinGlasses.eventually_integral_isingPatternFreeEnergy_resampled_le`: from the free energies at
  fixed overlaps to the total free energy.
* `SpinGlasses.eventually_integral_isingPatternFreeEnergy_teacher_le`: the upper bound for all
  configurations.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Topology Set
open scoped Finset Matrix NNReal ENNReal

namespace SpinGlasses

open scoped IsingPerturbation

/-- Every number in `[-1, 1]` is the limit of magnetizations per spin. -/
theorem exists_tendsto_overlap_one {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (-1 : ℝ) 1) :
    ∃ s : ℕ → ℝ, (∀ N, ∃ σ : Fin N → ℤˣ, overlap[N, (1 : Fin N → ℤˣ), σ] = s N) ∧
      Tendsto s atTop (𝓝 s₀) := by
  have hp0 : 0 ≤ (1 + s₀) / 2 := by linarith [hs₀.1]
  have hp1 : (1 + s₀) / 2 ≤ 1 := by linarith [hs₀.2]
  let j (N : ℕ) : ℕ := ⌊(1 + s₀) / 2 * N⌋₊
  have hj (N : ℕ) : j N ≤ N := Nat.floor_le_of_le (mul_le_of_le_one_left N.cast_nonneg hp1)
  let σ (N : ℕ) (i : Fin N) : ℤˣ := if (i : ℕ) < j N then 1 else -1
  have hcard (N : ℕ) : #{i | σ N i = 1} = j N := by
    have h (i : Fin N) : σ N i = 1 ↔ (i : ℕ) < j N := by
      by_cases hi : (i : ℕ) < j N <;> simp [σ, hi]
    simp only [h, Fin.card_filter_val_lt, min_eq_right (hj N)]
  refine ⟨fun N => overlap[N, (1 : Fin N → ℤˣ), σ N], fun N => ⟨σ N, rfl⟩, ?_⟩
  have hlim : Tendsto (fun N : ℕ => 2 * ((j N : ℝ) / N) - 1) atTop
      (𝓝 (2 * ((1 + s₀) / 2) - 1)) :=
    (((tendsto_nat_floor_mul_div_atTop hp0).comp tendsto_natCast_atTop_atTop).const_mul 2).sub_const
      1
  rw [show 2 * ((1 + s₀) / 2) - 1 = s₀ by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  rw [overlap_one_eq_card hN, hcard]

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]

/-- The energy with an independent field of the teacher is a measurable function of the pattern. -/
theorem measurable_resampledEnergy {f : Θ → ℝ → ℝ → ℝ}
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) {N : ℕ} (τ σ : Fin N → ℤˣ) :
    Measurable (resampledEnergy[N, f, τ] σ) :=
  hf.comp (by fun_prop : Measurable fun y : (Θ × ℝ) × (Fin N → ℝ) => (y.1.1, y.1.2,
    overlap[N, τ, σ] * y.1.2 +
      (patternField[N, σ, y.2] - overlap[N, τ, σ] * patternField[N, τ, y.2])))

omit [IsProbabilityMeasure ν] in
/-- **The law of the type and the field of a configuration** with the overlap `s` with the teacher:
the type, the field `z` of the teacher and the field of `σ` have the joint law of `θ`, `z` and
`s z + √(1 - s²) y` for independent `θ` and standard Gaussian `z` and `y`. -/
theorem identDistrib_resampledField {N : ℕ} (hN : N ≠ 0) (τ σ : Fin N → ℤˣ) :
    IdentDistrib (fun y : (Θ × ℝ) × (Fin N → ℝ) => (y.1, overlap[N, τ, σ] * y.1.2 +
        (patternField[N, σ, y.2] - overlap[N, τ, σ] * patternField[N, τ, y.2])))
      (fun y : (Θ × ℝ) × ℝ => (y.1, overlap[N, τ, σ] * y.1.2 + √(1 - overlap[N, τ, σ] ^ 2) * y.2))
      typedPatternLaw[ν.prod (gaussianReal 0 1), N]
      ((ν.prod (gaussianReal 0 1)).prod (gaussianReal 0 1)) := by
  set s := overlap[N, τ, σ] with hs
  have hself (ρ : Fin N → ℤˣ) : overlap[N, ρ, ρ] = 1 :=
    inv_mul_units_dotProduct_self (by simp) (by positivity) ρ
  have hs' : overlap[N, σ, τ] = s := by rw [dotProduct_comm]
  have h1 : 0 ≤ 1 - s ^ 2 := by
    have := abs_inv_mul_units_dotProduct_le_one (c := (N : ℝ)) (by simp) τ σ
    linarith [(sq_le_one_iff_abs_le_one s).2 this]
  let w : Fin N → ℝ := (fun j => (√(N : ℝ))⁻¹ * ((σ j : ℤ) : ℝ)) -
      s • fun j => (√(N : ℝ))⁻¹ * ((τ j : ℤ) : ℝ)
  have hw : w ⬝ᵥ w = 1 - s ^ 2 := by
    simp only [w, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      patternField_inv_sqrt_mul, hself, hs', ← hs]
    ring
  have hlaw : Measure.map (fun y => w ⬝ᵥ y) (Measure.pi fun _ : Fin N => gaussianReal 0 1) =
      Measure.map (fun y => √(1 - s ^ 2) * y) (gaussianReal 0 1) := by
    simp only [map_dotProduct_pi_gaussianReal, hw, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp [Real.sq_sqrt h1, h1]
  -- the residual field is independent of the type and of the field of the teacher
  have h2 : IdentDistrib (Prod.map id fun y : Fin N → ℝ => w ⬝ᵥ y)
      (Prod.map id fun y : ℝ => √(1 - s ^ 2) * y) typedPatternLaw[ν.prod (gaussianReal 0 1), N]
        ((ν.prod (gaussianReal 0 1)).prod (gaussianReal 0 1)) := by
    refine ⟨by fun_prop, by fun_prop, ?_⟩
    rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop),
      ← Measure.map_prod_map _ _ measurable_id (by fun_prop), hlaw]
  have h3 := h2.comp (by fun_prop : Measurable fun p : (Θ × ℝ) × ℝ => (p.1, s * p.1.2 + p.2))
  simpa only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, w, sub_dotProduct,
    smul_dotProduct, smul_eq_mul] using h3

omit [IsProbabilityMeasure ν] in
/-- **The law of the energy of a configuration** is a function of its overlap `s` with the teacher:
it is the law of `f θ z (s z + √(1 - s²) y)` for independent `θ` and standard Gaussian `z` and
`y`. -/
theorem identDistrib_resampledEnergy {f : Θ → ℝ → ℝ → ℝ}
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) {N : ℕ} (hN : N ≠ 0)
    (τ σ : Fin N → ℤˣ) :
    IdentDistrib (resampledEnergy[N, f, τ] σ) (fun y : (Θ × ℝ) × ℝ =>
        f y.1.1 y.1.2 (overlap[N, τ, σ] * y.1.2 + √(1 - overlap[N, τ, σ] ^ 2) * y.2))
      typedPatternLaw[ν.prod (gaussianReal 0 1), N]
      ((ν.prod (gaussianReal 0 1)).prod (gaussianReal 0 1)) :=
  (identDistrib_resampledField (ν := ν) hN τ σ).comp
    (hf.comp (by fun_prop : Measurable fun p : (Θ × ℝ) × ℝ => (p.1.1, p.1.2, p.2)))

/-- **The mean energy of a configuration** is a function of its overlap `s` with the teacher: it is
the mean of `f θ z (s z + √(1 - s²) y)` for independent `θ` and standard Gaussian `z` and `y`. -/
theorem integral_resampledEnergy {f : Θ → ℝ → ℝ → ℝ}
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) {C : ℝ}
    (hC : ∀ θ z y, |f θ z y| ≤ C) {N : ℕ} (hN : N ≠ 0) (τ σ : Fin N → ℤˣ) :
    ∫ y, resampledEnergy[N, f, τ] σ y ∂typedPatternLaw[ν.prod (gaussianReal 0 1), N] =
      ∫ θ, ∫ y, f θ.1 θ.2 (overlap[N, τ, σ] * θ.2 + √(1 - overlap[N, τ, σ] ^ 2) * y)
        ∂gaussianReal 0 1 ∂ν.prod (gaussianReal 0 1) :=
  (identDistrib_resampledEnergy hf hN τ σ).integral_eq.trans (integral_prod _ (.of_bound
    (hf.comp (by fun_prop : Measurable fun y : (Θ × ℝ) × ℝ => (y.1.1, y.1.2,
      overlap[N, τ, σ] * y.1.2 + √(1 - overlap[N, τ, σ] ^ 2) * y.2))).aestronglyMeasurable C
        (ae_of_all _ fun _ => hC _ _ _)))

/-- The mean free energy of the configurations with the overlap `s` with the teacher `1`. The weight
`2^{-N}` is a part of the energy. -/
local notation "sliceMean[" ν ", " N ", " M ", " f ", " s "]" =>
  ∫ x, Real.log (∑ σ with overlap[N, (1 : Fin N → ℤˣ), σ] = s, Real.exp (-Real.log (2 ^ N) +
    ∑ a : Fin M, resampledEnergy[N, f, (1 : Fin N → ℤˣ)] σ (x a)))
      ∂Measure.pi fun _ : Fin M => typedPatternLaw[Measure.prod ν (gaussianReal 0 1), N]

/-- The mean energy of a configuration with the overlap `s` with the teacher. -/
local notation "meanEnergy[" ν ", " f ", " s "]" =>
  ∫ θ, ∫ y, f (Prod.fst θ) (Prod.snd θ) (s * Prod.snd θ + √(1 - s ^ 2) * y) ∂gaussianReal 0 1
    ∂Measure.prod ν (gaussianReal 0 1)

variable {f : Θ → ℝ → ℝ → ℝ} {C : ℝ≥0}

omit [IsProbabilityMeasure ν] in
/-- The energy at the overlap `s` is a measurable function of the type `(θ, z)` and of the residual
field. -/
theorem measurable_uncurry_overlap (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (s : ℝ) : Measurable (uncurry fun (θ : Θ × ℝ) y => f θ.1 θ.2 (s * θ.2 + √(1 - s ^ 2) * y)) :=
  hf.comp (by fun_prop : Measurable fun p : (Θ × ℝ) × ℝ =>
    (p.1.1, p.1.2, s * p.1.2 + √(1 - s ^ 2) * p.2))

omit [MeasurableSpace Θ] in
private theorem norm_integral_comp_add_mul_le (hC : ∀ θ z y, |f θ z y| ≤ C) (θ : Θ × ℝ) (s : ℝ) :
    ‖∫ y, f θ.1 θ.2 (s * θ.2 + √(1 - s ^ 2) * y) ∂gaussianReal 0 1‖ ≤ C := by
  simpa using norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
    (f := fun y => f θ.1 θ.2 (s * θ.2 + √(1 - s ^ 2) * y)) (ae_of_all _ fun y => hC _ _ _)

/-- The mean energy is bounded by the bound of the energy. -/
theorem abs_meanEnergy_le (hC : ∀ θ z y, |f θ z y| ≤ C) (s : ℝ) : |meanEnergy[ν, f, s]| ≤ C := by
  simpa using norm_integral_le_of_norm_le_const (μ := ν.prod (gaussianReal 0 1))
    (ae_of_all _ fun θ => norm_integral_comp_add_mul_le hC θ s)

/-- The mean energy converges if the mean over the residual field converges for almost all types. -/
private theorem tendsto_meanEnergy_of_ae {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (hC : ∀ θ z y, |f θ z y| ≤ C) {s : ι → ℝ} {g : Θ × ℝ → ℝ}
    (h : ∀ᵐ θ ∂ν.prod (gaussianReal 0 1), Tendsto (fun i => ∫ y, f θ.1 θ.2
      (s i * θ.2 + √(1 - s i ^ 2) * y) ∂gaussianReal 0 1) l (𝓝 (g θ))) :
    Tendsto (fun i => meanEnergy[ν, f, s i]) l (𝓝 (∫ θ, g θ ∂ν.prod (gaussianReal 0 1))) :=
  tendsto_integral_filter_of_dominated_convergence (fun _ => (C : ℝ))
    (.of_forall fun i => (measurable_uncurry_overlap hf (s i)).stronglyMeasurable
      |>.integral_prod_right'.aestronglyMeasurable)
    (.of_forall fun i => ae_of_all _ fun θ => norm_integral_comp_add_mul_le hC θ (s i))
    (integrable_const _) h

/-- The mean energy is a continuous function of the overlap in `(-1, 1)`. It need not be continuous
at `1` and `-1`. -/
theorem tendsto_meanEnergy (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (hC : ∀ θ z y, |f θ z y| ≤ C) {s : ℕ → ℝ} {s₀ : ℝ} (hs₀ : s₀ ^ 2 < 1)
    (hs : Tendsto s atTop (𝓝 s₀)) :
    Tendsto (fun N => meanEnergy[ν, f, s N]) atTop (𝓝 meanEnergy[ν, f, s₀]) :=
  tendsto_meanEnergy_of_ae hf hC (ae_of_all _ fun θ => tendsto_integral_comp_add_mul_gaussianReal
    (hs.mul_const θ.2) (tendsto_const_nhds.sub (hs.pow 2)).sqrt
      (Real.sqrt_pos.2 (by linarith)).ne'
      (hf.comp (by fun_prop : Measurable fun x : ℝ => (θ.1, θ.2, x))) (hC _ _))

/-- **The field at overlaps that converge to `1` or `-1`.** Let `g` be bounded and measurable, and
let `g` be continuous at `s₀ z`, where `s₀ = ± 1`. Then the mean of `g (s z + √(1 - s²) y)` over a
standard Gaussian variable `y` converges to `g (s₀ z)` as `s → s₀`. -/
theorem tendsto_integral_comp_overlap_of_continuousAt {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {g : ℝ → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ y, |g y| ≤ B)
    {s : ι → ℝ} {s₀ : ℝ} (hs₀ : s₀ ^ 2 = 1) (hs : Tendsto s l (𝓝 s₀)) {z : ℝ}
    (hc : ContinuousAt g (s₀ * z)) :
    Tendsto (fun i => ∫ y, g (s i * z + √(1 - s i ^ 2) * y) ∂gaussianReal 0 1) l
      (𝓝 (g (s₀ * z))) := by
  have h (y : ℝ) : Tendsto (fun i => s i * z + √(1 - s i ^ 2) * y) l (𝓝 (s₀ * z)) := by
    simpa [hs₀] using (hs.mul_const z).add
      ((tendsto_const_nhds (x := (1 : ℝ)).sub (hs.pow 2)).sqrt.mul_const y)
  simpa using tendsto_integral_filter_of_dominated_convergence (μ := gaussianReal 0 1) (l := l)
    (F := fun i y => g (s i * z + √(1 - s i ^ 2) * y)) (f := fun _ => g (s₀ * z)) (fun _ => B)
    (.of_forall fun i => (hg.comp (by fun_prop)).aestronglyMeasurable)
    (.of_forall fun i => ae_of_all _ fun y => hB _) (integrable_const _)
    (ae_of_all _ fun y => hc.tendsto.comp (h y))

/-- **The mean energy at overlaps that converge to `1` or `-1`.** If `f θ z` is continuous at
`s₀ z` for almost all `(θ, z)`, where `s₀ = ± 1`, then the mean energy converges to the mean of
`f θ z (s₀ z)`. -/
theorem tendsto_meanEnergy_of_continuousAt {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hC : ∀ θ z y, |f θ z y| ≤ C)
    {s : ι → ℝ} {s₀ : ℝ} (hs₀ : s₀ ^ 2 = 1) (hs : Tendsto s l (𝓝 s₀))
    (hc : ∀ᵐ θ ∂ν.prod (gaussianReal 0 1), ContinuousAt (f θ.1 θ.2) (s₀ * θ.2)) :
    Tendsto (fun i => meanEnergy[ν, f, s i]) l
      (𝓝 (∫ θ, f θ.1 θ.2 (s₀ * θ.2) ∂ν.prod (gaussianReal 0 1))) :=
  tendsto_meanEnergy_of_ae hf hC (hc.mono fun θ hθ => tendsto_integral_comp_overlap_of_continuousAt
    (hf.comp (by fun_prop : Measurable fun x : ℝ => (θ.1, θ.2, x))) (hC _ _) hs₀ hs hθ)

/-- **Bounds for the free energy at a fixed overlap by the mean energy.** The mean free energy of
the `n` configurations with the overlap `s` lies between `-N log 2 + M m(s)` and
`-N log 2 + M m(s) + log n / t + M C² t / 2`, where `m(s)` is the mean energy of one pattern. -/
theorem sliceMean_mem_Icc (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (hC : ∀ θ z y, |f θ z y| ≤ C) {N : ℕ} (hN : N ≠ 0) (M : ℕ) {s : ℝ}
    (hs : ∃ σ : Fin N → ℤˣ, overlap[N, (1 : Fin N → ℤˣ), σ] = s) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t ≤ 1) :
    sliceMean[ν, N, M, f, s] ∈ Icc (-(N * Real.log 2) + M * meanEnergy[ν, f, s])
      (-(N * Real.log 2) + M * meanEnergy[ν, f, s] +
        (Real.log #{σ : Fin N → ℤˣ | overlap[N, (1 : Fin N → ℤˣ), σ] = s} / t +
          M * C ^ 2 * t / 2)) := by
  obtain ⟨σ₀, hσ₀⟩ := hs
  let A := Finset.univ.filter fun σ : Fin N → ℤˣ => overlap[N, (1 : Fin N → ℤˣ), σ] = s
  have hA (σ : A) : overlap[N, (1 : Fin N → ℤˣ), σ.val] = s := (Finset.mem_filter.1 σ.property).2
  have : Nonempty A := ⟨⟨σ₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hσ₀⟩⟩⟩
  have hU (_ : Fin M) (σ : A) := measurable_resampledEnergy hf (1 : Fin N → ℤˣ) σ.val
  have hm (σ : A) : -Real.log (2 ^ N) + ∑ _a : Fin M, ∫ y, resampledEnergy[N, f, (1 : Fin N → ℤˣ)]
      σ.val y ∂typedPatternLaw[ν.prod (gaussianReal 0 1), N] =
        -(N * Real.log 2) + M * meanEnergy[ν, f, s] := by
    rw [integral_resampledEnergy hf hC hN, hA σ]
    simp
  have hlow := add_sum_integral_le_integral_log_sum_exp
    (μ := fun _ : Fin M => typedPatternLaw[ν.prod (gaussianReal 0 1), N]) (C := fun _ => (C : ℝ))
    hU (fun _ _ _ => hC _ _ _) (fun _ : A => -Real.log (2 ^ N)) ⟨σ₀, by simpa [A] using hσ₀⟩
  have hup := integral_log_sum_exp_sum_le_of_forall_integral
    (μ := fun _ : Fin M => typedPatternLaw[ν.prod (gaussianReal 0 1), N]) (C := fun _ => (C : ℝ))
    (v := M * C ^ 2) hU (fun _ _ _ => hC _ _ _) (fun _ : A => -Real.log (2 ^ N)) (by simp)
    (fun σ => (hm σ).le) ht0 ht1
  rw [hm] at hlow
  have hcoe (x : Fin M → (Θ × ℝ) × (Fin N → ℝ)) := Finset.sum_coe_sort A fun σ =>
    Real.exp (-Real.log (2 ^ N) + ∑ a : Fin M, resampledEnergy[N, f, (1 : Fin N → ℤˣ)] σ (x a))
  simp only [hcoe] at hlow hup
  rw [Fintype.card_coe] at hup
  push_cast at hup
  exact ⟨hlow, hup⟩

/-- **The mean energy is bounded by the free energy at a fixed overlap.** -/
theorem mul_meanEnergy_sub_log_two_le (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
    (hC : ∀ θ z y, |f θ z y| ≤ C) {α : ℝ} {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {s₀ : ℝ} (hs₀ : s₀ ^ 2 < 1) {B : ℝ}
    (hB : ∀ s : ℕ → ℝ, (∀ᶠ N in atTop, ∃ σ : Fin N → ℤˣ, overlap[N, (1 : Fin N → ℤˣ), σ] = s N) →
      Tendsto s atTop (𝓝 s₀) → ∀ η > 0, ∀ᶠ N : ℕ in atTop,
        (N : ℝ)⁻¹ * sliceMean[ν, N, M N, f, s N] ≤ B + η) :
    α * meanEnergy[ν, f, s₀] - Real.log 2 ≤ B := by
  obtain ⟨s, hs, hlim⟩ := exists_tendsto_overlap_one (abs_le.1 ((sq_lt_one_iff_abs_lt_one s₀).1
    hs₀).le)
  refine le_of_forall_pos_le_add fun η hη => ?_
  refine le_of_tendsto ((hM.mul (tendsto_meanEnergy (ν := ν) hf hC hs₀ hlim)).sub_const _) ?_
  filter_upwards [hB s (.of_forall hs) hlim η hη, eventually_ne_atTop 0] with N hN hN0
  have hN1 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
  have h := mul_le_mul_of_nonneg_left (sliceMean_mem_Icc (ν := ν) hf hC hN0 (M N) (hs N)
    zero_lt_one le_rfl).1 (inv_pos.2 hN1).le
  refine le_trans (le_of_eq ?_) (h.trans hN)
  field_simp
  ring

/-- Terms `x N / t` and `c N t / 2` are small for a suitable `t`, if `x N → 0` and `c N → c`. -/
private theorem exists_eventually_div_add_mul_div_lt {x c : ℕ → ℝ} {c₀ η : ℝ}
    (hx : Tendsto x atTop (𝓝 0)) (hc : Tendsto c atTop (𝓝 c₀)) (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ᶠ N in atTop, x N / t + c N * t / 2 < η := by
  have h : Tendsto (fun t : ℝ => c₀ * t / 2) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => c₀ * t / 2) (𝓝 0) (𝓝 (c₀ * 0 / 2)) :=
      (tendsto_id.const_mul c₀).div_const 2
    simpa using this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0, ht1⟩ := ((h.eventually (gt_mem_nhds hη)).and
    (Ioc_mem_nhdsGT zero_lt_one)).exists
  refine ⟨t, ht0, ht1, ?_⟩
  have h2 := (hx.div_const t).add ((hc.mul_const t).div_const 2)
  rw [zero_div, zero_add] at h2
  exact h2.eventually (gt_mem_nhds ht)

/-- **The free energy at overlaps close to `1` or `-1`.** The number of configurations is not
exponentially large. So the free energy is bounded by the mean energy of one configuration. -/
theorem eventually_inv_mul_sliceMean_le_of_sq_eq_one
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hC : ∀ θ z y, |f θ z y| ≤ C) {α : ℝ}
    {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {B : ℝ}
    (hB : ∀ s ∈ Icc (-1 : ℝ) 1, α * meanEnergy[ν, f, s] - Real.log 2 ≤ B) {s : ℕ → ℝ} {s₀ : ℝ}
    (hs₀ : s₀ ^ 2 = 1) (hlims : Tendsto s atTop (𝓝 s₀))
    (hs : ∀ᶠ N in atTop, ∃ σ : Fin N → ℤˣ, overlap[N, (1 : Fin N → ℤˣ), σ] = s N) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ)⁻¹ * sliceMean[ν, N, M N, f, s N] ≤ B + η := by
  have hE : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * Real.log
      #{σ : Fin N → ℤˣ | overlap[N, (1 : Fin N → ℤˣ), σ] = s N}) atTop (𝓝 0) := by
    have h := tendsto_inv_mul_log_card_filter_overlap_one hlims hs
    rcases eq_or_eq_neg_of_sq_eq_sq s₀ 1 (by rw [hs₀, one_pow]) with rfl | rfl <;> simpa using h
  obtain ⟨t, ht0, ht1, ht⟩ := exists_eventually_div_add_mul_div_lt hE (hM.mul_const ((C : ℝ) ^ 2))
    (half_pos hη)
  have hdiff : Tendsto (fun N : ℕ => |(M N : ℝ) / N - α| * C) atTop (𝓝 0) := by
    simpa using ((hM.sub_const α).abs).mul_const (C : ℝ)
  filter_upwards [ht, hs, eventually_ne_atTop 0, hdiff.eventually (gt_mem_nhds (half_pos hη))]
    with N hN hsN hN0 hdN
  have hN1 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
  have h := mul_le_mul_of_nonneg_left (sliceMean_mem_Icc (ν := ν) hf hC hN0 (M N) hsN ht0 ht1).2
    (inv_pos.2 hN1).le
  have hmem : s N ∈ Icc (-1 : ℝ) 1 := by
    obtain ⟨σ, hσ⟩ := hsN
    rw [← hσ]
    exact abs_le.1 (abs_inv_mul_units_dotProduct_le_one (by simp) (1 : Fin N → ℤˣ) σ)
  have hm : ((M N : ℝ) / N - α) * meanEnergy[ν, f, s N] ≤ |(M N : ℝ) / N - α| * C := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_meanEnergy_le hC _) (abs_nonneg _)
  refine h.trans ?_
  calc _ = α * meanEnergy[ν, f, s N] - Real.log 2 + ((M N : ℝ) / N - α) * meanEnergy[ν, f, s N] +
        ((N : ℝ)⁻¹ * Real.log #{σ : Fin N → ℤˣ | overlap[N, (1 : Fin N → ℤˣ), σ] = s N} / t +
          (M N : ℝ) / N * C ^ 2 * t / 2) := by
        field_simp
        ring
    _ ≤ B + η := by linarith [hB (s N) hmem]

/-- **From the free energies at fixed overlaps to a set of overlaps.** Let `K ⊆ [-1, 1]` be closed,
and let the sets `I N` be eventually in every neighbourhood of `K`, for example `I N = K`. Suppose
that the free energy per spin at overlaps that converge to a number in `K` is eventually at most
`B + η` for every `η > 0`. Then the same holds for the free energy of all configurations with an
overlap in `I N`, if there is one. -/
theorem eventually_integral_log_sum_exp_mem_resampled_le
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hC : ∀ θ z y, |f θ z y| ≤ C) {α : ℝ}
    {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {K : Set ℝ}
    (hK : IsClosed K) (hK1 : K ⊆ Icc (-1) 1) {I : ℕ → Set ℝ} [∀ N, DecidablePred (· ∈ I N)]
    (hI : Tendsto I atTop (𝓝ˢ K).smallSets) {B : ℝ}
    (hB : ∀ s₀ ∈ K, ∀ s : ℕ → ℝ,
      (∀ᶠ N in atTop, ∃ σ : Fin N → ℤˣ, overlap[N, (1 : Fin N → ℤˣ), σ] = s N) →
      Tendsto s atTop (𝓝 s₀) → ∀ η > 0, ∀ᶠ N : ℕ in atTop,
        (N : ℝ)⁻¹ * sliceMean[ν, N, M N, f, s N] ≤ B + η) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, (∃ σ : Fin N → ℤˣ, overlap[N, (1 : Fin N → ℤˣ), σ] ∈ I N) →
      (N : ℝ)⁻¹ * ∫ x, Real.log (∑ σ : {σ : Fin N → ℤˣ // overlap[N, (1 : Fin N → ℤˣ), σ] ∈ I N},
        Real.exp (-Real.log (2 ^ N) +
          ∑ a : Fin (M N), resampledEnergy[N, f, (1 : Fin N → ℤˣ)] σ.val (x a)))
            ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν.prod (gaussianReal 0 1), N]) ≤
              B + η := by
  have hall := (isCompact_Icc.of_isClosed_subset hK hK1).eventually_forall_mem_of_forall_tendsto hI
    (W := fun N => Set.range fun σ : Fin N → ℤˣ => overlap[N, (1 : Fin N → ℤˣ), σ])
    (P := fun N s => (N : ℝ)⁻¹ * sliceMean[ν, N, M N, f, s] ≤ B + η / 2) (fun a ha => by
      obtain ⟨s, hs, hlim⟩ := exists_tendsto_overlap_one (hK1 ha)
      exact ⟨s, .of_forall hs, hlim⟩) fun a ha s hs hlim => hB a ha s hs hlim _ (half_pos hη)
  have hlog : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * Real.log (N + 1)) atTop (𝓝 0) := by
    refine ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).congr fun N => ?_
    simp [div_eq_inv_mul]
  obtain ⟨t, ht0, ht1, ht⟩ := exists_eventually_div_add_mul_div_lt hlog
    (hM.mul_const ((C : ℝ) ^ 2)) (half_pos hη)
  filter_upwards [hall, ht, eventually_ne_atTop 0] with N hN htN hN0 ⟨σ₀, hσ₀⟩
  have hN1 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
  have : Nonempty {σ : Fin N → ℤˣ // overlap[N, (1 : Fin N → ℤˣ), σ] ∈ I N} := ⟨⟨σ₀, hσ₀⟩⟩
  have hmain := integral_log_sum_exp_add_sum_le_of_forall_fiber
    (S := {σ : Fin N → ℤˣ // overlap[N, (1 : Fin N → ℤˣ), σ] ∈ I N})
    (μ := fun _ : Fin (M N) => typedPatternLaw[ν.prod (gaussianReal 0 1), N])
    (C := fun _ => (C : ℝ)) (v := M N * C ^ 2)
    (fun _ σ => measurable_resampledEnergy hf (1 : Fin N → ℤˣ) σ.val) (fun _ _ _ => hC _ _ _)
    (fun _ => -Real.log (2 ^ N)) (by simp) (fun σ => overlap[N, (1 : Fin N → ℤˣ), σ.val])
    (B := N * (B + η / 2)) (fun s hs => ?_) ht0 ht1
  · rw [inv_mul_le_iff₀ hN1]
    refine hmain.trans ?_
    have hcard : Real.log (((Finset.univ : Finset {σ : Fin N → ℤˣ //
        overlap[N, (1 : Fin N → ℤˣ), σ] ∈ I N}).image fun σ =>
          overlap[N, (1 : Fin N → ℤˣ), σ.val]).card : ℝ) ≤ Real.log (N + 1) := by
      refine Real.log_le_log (Nat.cast_pos.2 (Finset.univ_nonempty.image _).card_pos) ?_
      refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun s hs => ?_))
        (by exact_mod_cast card_image_overlap_le (1 : Fin N → ℤˣ))
      obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hs
      exact Finset.mem_image_of_mem _ (Finset.mem_univ σ.val)
    have h1 := div_le_div_of_nonneg_right hcard ht0.le
    have h2 := mul_le_mul_of_nonneg_left htN.le hN1.le
    have h3 : (N : ℝ) * ((N : ℝ)⁻¹ * Real.log (N + 1) / t + (M N : ℝ) / N * C ^ 2 * t / 2) =
        Real.log (N + 1) / t + M N * C ^ 2 * t / 2 := by field_simp
    push_cast
    linarith
  · obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hs
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun x => congrArg Real.log ?_)))
      ((inv_mul_le_iff₀ hN1).1 (hN _ σ.property ⟨σ.val, rfl⟩))
    refine Finset.sum_nbij Subtype.val (fun ρ hρ => ?_) Subtype.val_injective.injOn (fun ρ hρ => ?_)
      fun _ _ => rfl
    · simpa using hρ
    · have hρ' : overlap[N, (1 : Fin N → ℤˣ), ρ] = overlap[N, (1 : Fin N → ℤˣ), σ.val] := by
        simpa using hρ
      exact ⟨⟨ρ, hρ' ▸ σ.property⟩, by simpa using hρ', rfl⟩

/-- **From the free energies at fixed overlaps to the total free energy.** Suppose that the free
energy per spin at overlaps that converge to a number in `(-1, 1)` is eventually at most `B + η`
for every `η > 0`, and that `α 𝔼 f θ z (± z) - log 2 ≤ B`. Then the mean free energy per spin of all
configurations is eventually at most `B + η`, for every `η > 0`. -/
theorem eventually_integral_isingPatternFreeEnergy_resampled_le
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hC : ∀ θ z y, |f θ z y| ≤ C) {α : ℝ}
    {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {B : ℝ}
    (hB : ∀ s₀ : ℝ, s₀ ^ 2 < 1 → ∀ s : ℕ → ℝ,
      (∀ᶠ N in atTop, ∃ σ : Fin N → ℤˣ, overlap[N, (1 : Fin N → ℤˣ), σ] = s N) →
      Tendsto s atTop (𝓝 s₀) → ∀ η > 0, ∀ᶠ N : ℕ in atTop,
        (N : ℝ)⁻¹ * sliceMean[ν, N, M N, f, s N] ≤ B + η)
    (hB1 : α * ∫ θ, f θ.1 θ.2 θ.2 ∂ν.prod (gaussianReal 0 1) - Real.log 2 ≤ B)
    (hB2 : α * ∫ θ, f θ.1 θ.2 (-θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2 ≤ B) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy
      resampledEnergy[N, f, (1 : Fin N → ℤˣ)] x
        ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν.prod (gaussianReal 0 1), N]) ≤
          B + η := by
  have hmean (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) : α * meanEnergy[ν, f, s] - Real.log 2 ≤ B := by
    rcases ((sq_le_one_iff_abs_le_one s).2 (abs_le.2 hs)).lt_or_eq with h | h
    · exact mul_meanEnergy_sub_log_two_le hf hC hM h (hB s h)
    · rcases eq_or_eq_neg_of_sq_eq_sq s 1 (by rw [h, one_pow]) with rfl | rfl
      · simpa using hB1
      · simpa using hB2
  have hmem (N : ℕ) (σ : Fin N → ℤˣ) : overlap[N, (1 : Fin N → ℤˣ), σ] ∈ Icc (-1 : ℝ) 1 :=
    abs_le.1 (abs_inv_mul_units_dotProduct_le_one (by simp) (1 : Fin N → ℤˣ) σ)
  have hI : Tendsto (fun _ : ℕ => Icc (-1 : ℝ) 1) atTop (𝓝ˢ (Icc (-1 : ℝ) 1)).smallSets :=
    tendsto_smallSets_iff.2 fun _ ht => .of_forall fun _ => subset_of_mem_nhdsSet ht
  have h := eventually_integral_log_sum_exp_mem_resampled_le (ν := ν) (B := B) hf hC hM
    isClosed_Icc subset_rfl hI (fun a ha s hs hlim η hη => ?_) hη
  · filter_upwards [h] with N hN
    simp only [isingPatternFreeEnergy_eq_log_sum_exp]
    refine le_trans (le_of_eq (congrArg _ (integral_congr_ae (ae_of_all _ fun x =>
      congrArg Real.log ?_)))) (hN ⟨1, hmem N 1⟩)
    exact (Fintype.sum_equiv (Equiv.subtypeUnivEquiv (hmem N)) _ _ fun _ => rfl).symm
  · rcases ((sq_le_one_iff_abs_le_one a).2 (abs_le.2 ha)).lt_or_eq with h | h
    · exact hB a h s hs hlim _ hη
    · exact eventually_inv_mul_sliceMean_le_of_sq_eq_one hf hC hM hmean h hlim hs hη

/-- The mean free energy at a fixed overlap, for the first patterns of an infinite sequence. -/
theorem integral_log_sum_overlap_one_eq_sliceMean
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (N M : ℕ) (s : ℝ) :
    ∫ x, Real.log ((2 ^ N)⁻¹ * ∑ σ with overlap[N, (1 : Fin N → ℤˣ), σ] = s,
        Real.exp (∑ a : Fin M, resampledEnergy[N, f, (1 : Fin N → ℤˣ)] σ (x a)))
      ∂patternSeqLaw[typedPatternLaw[ν.prod (gaussianReal 0 1), N]] = sliceMean[ν, N, M, f, s] := by
  have hU (σ : Fin N → ℤˣ) := measurable_resampledEnergy hf (1 : Fin N → ℤˣ) σ
  have hm : Measurable fun x : Fin M → (Θ × ℝ) × (Fin N → ℝ) => Real.log
      (∑ σ with overlap[N, (1 : Fin N → ℤˣ), σ] = s, Real.exp (-Real.log (2 ^ N) +
        ∑ a : Fin M, resampledEnergy[N, f, (1 : Fin N → ℤˣ)] σ (x a))) :=
    (Finset.measurable_sum _ fun σ _ => ((Finset.measurable_sum _ fun a _ =>
      (hU σ).comp (measurable_pi_apply a)).const_add _).exp).log
  have hmp := TauCeti.measurePreserving_infinitePi_pi_comp_of_injective
    (fun _ : ℕ => typedPatternLaw[ν.prod (gaussianReal 0 1), N]) (Fin.val_injective (n := M))
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hm.aestronglyMeasurable]
  simp only [Real.exp_add, Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < 2 ^ N),
    ← Finset.mul_sum]

/-- **The upper bound for the free energy with labels given by a teacher.** The energy of `σ` for
the pattern `(θ, y)` is `f θ (N^{-1/2} τ · y) (N^{-1/2} σ · y)`, where `τ` is the teacher, and
`M N / N → α > 0`. Suppose that the number `B` has these two properties.

* For every overlap `s₀ ∈ (-1, 1)` and every `ε > 0` there are a step path `q ≥ s₀²` and a bound
  `S` for the field functional at the magnetization `s₀`, as in
  `eventually_integral_log_sum_overlap_one_le_cascade_stepPath`, with
  `α 𝔼 V_{θ, z}(q) + S ≤ B + ε`.
* The value `α 𝔼 f θ z (± z) - log 2` of the configurations `± τ` is at most `B`.

Then for every `η > 0`, eventually the mean free energy per spin is at most `B + η`, for all
teachers. -/
theorem eventually_integral_isingPatternFreeEnergy_teacher_le
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hC : ∀ θ z y, |f θ z y| ≤ C) {α : ℝ}
    (hα : 0 < α) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {B : ℝ}
    (hB : ∀ s₀ : ℝ, s₀ ^ 2 < 1 → ∀ ε > 0, ∃ (r : ℕ) (ζ : ℕ → ℝ) (q : Fin (r + 1) → ℝ) (S : ℝ),
      (∀ p < r, 0 < ζ p) ∧ (∀ p < r, ζ p < 1) ∧ StrictMonoOn ζ (Set.Iio r) ∧ s₀ ^ 2 ≤ q 0 ∧
      Monotone q ∧ q (Fin.last r) < 1 ∧
      (∀ h : Fin (r + 1) → ℝ, 0 ≤ h 0 → Monotone h →
        magnetizationFieldFunctional (r + 1) cascadePartition[r, ζ] (extendFieldPath h) s₀ +
          (2 : ℝ)⁻¹ * ∑ i : Fin (r + 1), ((if i.val + 1 ≤ r then ζ i.val else 1) -
            (if i.val = 0 then 0 else if i.val ≤ r then ζ (i.val - 1) else 1)) * q i * h i ≤ S) ∧
      α * ∫ θ, stepPathRecursion (fun y => f θ.1 θ.2 (s₀ * θ.2 + √(1 - s₀ ^ 2) * y)) 1 (r + 1)
          cascadePartition[r, ζ] (extendFieldPath fun i => (q i - s₀ ^ 2) / (1 - s₀ ^ 2))
            ∂ν.prod (gaussianReal 0 1) + S ≤ B + ε)
    (hB1 : α * ∫ θ, f θ.1 θ.2 θ.2 ∂ν.prod (gaussianReal 0 1) - Real.log 2 ≤ B)
    (hB2 : α * ∫ θ, f θ.1 θ.2 (-θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2 ≤ B) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ τ : Fin N → ℤˣ, (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy
      teacherEnergy[N, f, τ] x ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N]) ≤
        B + η := by
  have hmain := eventually_integral_isingPatternFreeEnergy_resampled_le (ν := ν) hf hC hM
    (fun s₀ hs₀ s hs hlim ε hε => ?_) hB1 hB2 hη
  · filter_upwards [hmain, eventually_ne_atTop 0] with N hN hN0 τ
    rwa [(identDistrib_isingPatternFreeEnergy_teacher hf τ (1 : Fin N → ℤˣ)).integral_eq,
      ← (identDistrib_isingPatternFreeEnergy_resampled hN0 hf (1 : Fin N → ℤˣ)).integral_eq]
  · obtain ⟨r, ζ, q, S, hζ0, hζ1, hmono, q0, hqm, hql, hS, hle⟩ := hB s₀ hs₀ _ (half_pos hε)
    filter_upwards [eventually_integral_log_sum_overlap_one_le_cascade_stepPath (ν := ν) hζ0 hζ1
      hmono hs₀ hlim hs q0 hqm hql hf hC hS hα hM (half_pos hε)] with N hN
    rw [integral_log_sum_overlap_one_eq_sliceMean hf] at hN
    linarith

end SpinGlasses

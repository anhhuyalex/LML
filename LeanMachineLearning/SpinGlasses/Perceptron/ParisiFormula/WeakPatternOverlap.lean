/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IndependentEnergyDerivative
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HardConstraint
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFormula
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternRecursion
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFreeEnergy
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternValue
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# The overlap of two replicas and the derivative of the free energy in weak patterns

Consider the Ising perceptron with random activation functions `f θ + ε u θ`, where `u θ` is bounded
and `f θ = 0` or `u θ = 0` for almost every type. So the patterns of some types have the weak
activation function `ε u θ`, and the other types do not change. The derivative of the mean free
energy in the strength of the weak patterns is given up to `O(ε²)` by the mean of a function of the
overlap of two replicas: if `u θ` is multiplied by `1 + t s θ / ε`, then the derivative at `t = 0`
is

`(M + 1) (c₁ + ε (c₂ - 𝔼⟨∑ θ, ν θ s θ K θ (R₁₂)⟩) + O(ε²))`

for `M + 1` patterns. Here the Gibbs average is for `M` patterns, `K θ r` is the mean of
`u θ X u θ Y` for standard Gaussian variables with the covariance `r`, and `c₁`, `c₂` are the means
of `s θ u θ (G)` and `s θ u θ (G)²`.

## Main results

* `SpinGlasses.exists_hasDerivAt_integral_isingPatternFreeEnergy_weak`: the derivative.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Function Asymptotics

namespace SpinGlasses

open scoped IsingPerturbation

/-- The Gibbs measure of the configurations for the patterns `x a` and the activation functions
`f θ`. -/
scoped notation "typedGibbs[" N ", " f ", " x "]" =>
  Measure.tilted (Measure.count : Measure (Fin N → ℤˣ)) fun σ => ∑ a, typedEnergy[N, f] σ (x a)

/-- The Gibbs measure is a measurable function of the patterns. -/
theorem measurable_typedGibbs_patterns {Θ : Type*} [MeasurableSpace Θ] {F : Θ → ℝ → ℝ}
    (hF : Measurable (uncurry F)) (N m : ℕ) :
    Measurable fun x : Fin m → Θ × (Fin N → ℝ) => typedGibbs[N, F, x] :=
  measurable_count_tilted _ fun σ => Finset.measurable_fun_sum _ fun a _ =>
    (measurable_typedEnergy hF σ).comp (measurable_pi_apply a)

/-- The Gibbs measure does not change if a function of the type is added to the activation
functions. -/
theorem typedGibbs_add_type {Θ : Type*} {N m : ℕ} (F : Θ → ℝ → ℝ) (g : Θ → ℝ)
    (x : Fin m → Θ × (Fin N → ℝ)) :
    typedGibbs[N, fun θ x => F θ x + g θ, x] = typedGibbs[N, F, x] := by
  rw [← Measure.tilted_add_const _ (fun σ => ∑ a, typedEnergy[N, F] σ (x a)) (∑ a, g (x a).1)]
  simp only [Finset.sum_add_distrib]

variable {N : ℕ} {B : ℝ}

/-- The Gibbs average of a function of two replicas is an integrable function of the patterns. -/
theorem integrable_integral_integral_typedGibbs {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    [IsProbabilityMeasure ν] {f : Θ → ℝ → ℝ} (hf : Measurable (uncurry f))
    (κ : (Fin N → ℤˣ) → (Fin N → ℤˣ) → ℝ) (M : ℕ) :
    Integrable (fun x => ∫ σ, ∫ σ', κ σ σ' ∂typedGibbs[N, f, x] ∂typedGibbs[N, f, x])
      (Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) := by
  have hE (σ : Fin N → ℤˣ) : Measurable fun x : Fin M → Θ × (Fin N → ℝ) =>
      ∑ a, typedEnergy[N, f] σ (x a) :=
    Finset.measurable_fun_sum _ fun a _ => (measurable_typedEnergy hf σ).comp
      (measurable_pi_apply a)
  obtain ⟨C, hC⟩ := (Set.finite_range fun z : (Fin N → ℤˣ) × (Fin N → ℤˣ) =>
    ‖κ z.1 z.2‖).bddAbove
  refine .of_bound (measurable_integral_count_tilted_dep _ hE _ fun σ =>
    measurable_integral_count_tilted _ hE _).aestronglyMeasurable C (ae_of_all _ fun x => ?_)
  refine (norm_integral_le_of_ae_norm_le (ae_of_all _ fun σ =>
    (norm_integral_le_of_ae_norm_le (ae_of_all _ fun σ' =>
      hC ⟨(σ, σ'), rfl⟩))))

/-- A pointwise affine bound between functions of two replicas is a bound of the means. -/
theorem integral_typedGibbs_le_add {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    [IsProbabilityMeasure ν] {f : Θ → ℝ → ℝ} (hf : Measurable (uncurry f))
    {κ κ₁ κ₂ : (Fin N → ℤˣ) → (Fin N → ℤˣ) → ℝ} {a b c : ℝ}
    (h : ∀ σ σ', κ σ σ' ≤ a + b * κ₁ σ σ' + c * κ₂ σ σ') (M : ℕ) :
    ∫ x, ∫ σ, ∫ σ', κ σ σ' ∂typedGibbs[N, f, x] ∂typedGibbs[N, f, x]
        ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) ≤
      a + b * (∫ x, ∫ σ, ∫ σ', κ₁ σ σ' ∂typedGibbs[N, f, x] ∂typedGibbs[N, f, x]
        ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N])) +
      c * (∫ x, ∫ σ, ∫ σ', κ₂ σ σ' ∂typedGibbs[N, f, x] ∂typedGibbs[N, f, x]
        ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N])) := by
  have hi := fun κ => integrable_integral_integral_typedGibbs (N := N) (ν := ν) hf κ M
  have h1 := (hi κ₁).const_mul b
  have h2 : Integrable (fun x => a + b * ∫ σ, ∫ σ', κ₁ σ σ' ∂typedGibbs[N, f, x]
      ∂typedGibbs[N, f, x]) (Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) :=
    (integrable_const a).add h1
  refine (integral_mono (hi κ) (h2.add ((hi κ₂).const_mul c)) fun x => ?_).trans_eq ?_
  · refine (integral_mono .of_finite .of_finite fun σ => integral_mono .of_finite
      .of_finite (h σ)).trans_eq ?_
    simp only [integral_add (Integrable.of_finite) (Integrable.of_finite), integral_const_mul,
      integral_const, probReal_univ, one_smul, Pi.add_apply]
  · rw [integral_add' h2 ((hi κ₂).const_mul c), integral_add (integrable_const a) h1,
      integral_const_mul, integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]

/-- **The mean of a weak function of the field of a fresh pattern** under the tilted measure, for
one type and any probability measure on the configurations. -/
theorem abs_integral_integral_tilted_weak_patternField_sub_le {f u K : ℝ → ℝ} (hN : N ≠ 0)
    (hfu : f = 0 ∨ u = 0) (hu : Measurable u) (hB : ∀ x, |u x| ≤ B)
    (hK : ∀ r ∈ Icc (-1 : ℝ) 1, ∫ z : ℝ × ℝ, u z.1 * u (r * z.1 + √(1 - r ^ 2) * z.2)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K r)
    (G : Measure (Fin N → ℤˣ)) [IsProbabilityMeasure G] (ε : ℝ) :
    |∫ y, ∫ σ, u patternField[N, σ, y] ∂(G.tilted fun σ => f patternField[N, σ, y] +
        ε * u patternField[N, σ, y]) ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) -
      ((∫ y, u y ∂gaussianReal 0 1) + ε * ((∫ y, u y ^ 2 ∂gaussianReal 0 1) -
        ∫ σ, ∫ σ', K overlap[N, σ, σ'] ∂G ∂G))| ≤ B ^ 3 * ε ^ 2 := by
  have hg0 (σ : Fin N → ℤˣ) :
      ∫ x, patternField[N, σ, x] ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) = 0 := by
    rw [integral_comp_patternField hN (F := fun y => y) (by fun_prop), integral_id_gaussianReal]
  have key {u : ℝ → ℝ} {B : ℝ} (hu : Measurable u) (hB : ∀ x, |u x| ≤ B)
      (hK : ∀ r ∈ Icc (-1 : ℝ) 1, ∫ z : ℝ × ℝ, u z.1 * u (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K r) :=
    abs_integral_integral_tilted_const_mul_sub_le (G := G) hu hB hK
      (measurable_patternField_uncurry N) (isGaussianProcess_patternField N) hg0
      integral_patternField_mul_patternField
      fun σ => inv_mul_units_dotProduct_self (by simp) (Nat.cast_ne_zero.2 hN) σ
  rcases hfu with rfl | rfl
  · simpa only [Pi.zero_apply, zero_add] using key hu hB hK ε
  · have h := key (B := 0) hu (by simp) hK 1
    have hI : ∫ σ, ∫ σ', K overlap[N, σ, σ'] ∂G ∂G = 0 := by simpa using h
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    rw [hI]
    simp only [Pi.zero_apply, integral_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero, mul_zero, add_zero, abs_zero]
    positivity

/-- A uniform bound for `F - (a + ε (b - J))` is a bound for the means. -/
private theorem abs_integral_sub_affine_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F J : Ω → ℝ} (hF : Integrable F P) (hJ : Integrable J P)
    (a b ε : ℝ) {C : ℝ} (h : ∀ ω, |F ω - (a + ε * (b - J ω))| ≤ C) :
    |∫ ω, F ω ∂P - (a + ε * (b - ∫ ω, J ω ∂P))| ≤ C := by
  have h1 : Integrable (fun ω => b - J ω) P := (integrable_const b).sub hJ
  have h2 : Integrable (fun ω => a + ε * (b - J ω)) P :=
    (integrable_const a).add (h1.const_mul ε)
  have e : ∫ ω, F ω ∂P - (a + ε * (b - ∫ ω, J ω ∂P)) = ∫ ω, F ω - (a + ε * (b - J ω)) ∂P := by
    rw [integral_sub hF h2, integral_add (integrable_const a) (h1.const_mul ε),
      integral_const_mul ε, integral_sub (integrable_const b) hJ]
    simp only [integral_const, probReal_univ, one_smul]
  rw [e, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_ae_norm_le (ae_of_all _ h))

/-- A mean over a parameter can be interchanged with the means over two points of a finite space. -/
private theorem integral_integral_integral_swap {S T : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace T] {μ : Measure T} (G : Measure S)
    [IsFiniteMeasure G] {κ : T → S → S → ℝ} (h : ∀ σ σ', Integrable (fun t => κ t σ σ') μ) :
    ∫ σ, ∫ σ', ∫ t, κ t σ σ' ∂μ ∂G ∂G = ∫ t, ∫ σ, ∫ σ', κ t σ σ' ∂G ∂G ∂μ := by
  have := Fintype.ofFinite S
  simp only [integral_fintype (μ := G) .of_finite, smul_eq_mul]
  rw [integral_finsetSum _ fun σ _ => (integrable_finsetSum _ fun σ' _ =>
    (h σ σ').const_mul _).const_mul _]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_const_mul, integral_finsetSum _ fun σ' _ => (h σ σ').const_mul _]
  simp only [integral_const_mul]

/-- The mean over two points of a finite space is an integrable function of a parameter. -/
private theorem integrable_integral_integral {S T : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace T] {μ : Measure T} (G : Measure S)
    [IsFiniteMeasure G] {κ : T → S → S → ℝ} (h : ∀ σ σ', Integrable (fun t => κ t σ σ') μ) :
    Integrable (fun t => ∫ σ, ∫ σ', κ t σ σ' ∂G ∂G) μ := by
  have := Fintype.ofFinite S
  simp only [integral_fintype (μ := G) .of_finite, smul_eq_mul]
  exact integrable_finsetSum _ fun σ _ => (integrable_finsetSum _ fun σ' _ =>
    (h σ σ').const_mul _).const_mul _

/-- The Gibbs average of a function of two replicas and of a parameter `t` is an integrable function
of the pair of the patterns and the parameter. -/
theorem integrable_uncurry_integral_integral_typedGibbs {Θ : Type*} [MeasurableSpace Θ]
    {ν : Measure Θ} [IsProbabilityMeasure ν] {f : Θ → ℝ → ℝ} (hf : Measurable (uncurry f))
    {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {κ : T → (Fin N → ℤˣ) → (Fin N → ℤˣ) → ℝ} (hκ : ∀ σ σ', Integrable (fun t => κ t σ σ') μ)
    (M : ℕ) : Integrable (uncurry fun (x : Fin M → Θ × (Fin N → ℝ)) t =>
      ∫ σ, ∫ σ', κ t σ σ' ∂typedGibbs[N, f, x] ∂typedGibbs[N, f, x])
      ((Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]).prod μ) := by
  -- the mean over the replicas is a finite sum of products
  have h (τ τ' : Fin N → ℤˣ) : Integrable (fun x : Fin M → Θ × (Fin N → ℝ) =>
      typedGibbs[N, f, x].real {τ} * typedGibbs[N, f, x].real {τ'})
      (Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) := by
    refine (integrable_integral_integral_typedGibbs (ν := ν) hf
      (fun σ σ' => ({τ} : Set (Fin N → ℤˣ)).indicator 1 σ *
        ({τ'} : Set (Fin N → ℤˣ)).indicator 1 σ') M).congr (ae_of_all _ fun x => ?_)
    simp only [integral_const_mul, integral_mul_const]
    rw [integral_indicator_one (measurableSet_singleton _),
      integral_indicator_one (measurableSet_singleton _)]
  refine (integrable_finsetSum Finset.univ fun τ _ => integrable_finsetSum Finset.univ fun τ' _ =>
    (h τ τ').mul_prod (hκ τ τ')).congr (ae_of_all _ fun z => ?_)
  simp only [uncurry, integral_fintype (μ := typedGibbs[N, f, z.1]) .of_finite, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

/-- A mean over a parameter can be interchanged with the mean over the patterns and the replicas. -/
theorem integral_typedGibbs_integral_eq {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    [IsProbabilityMeasure ν] {f : Θ → ℝ → ℝ} (hf : Measurable (uncurry f)) {T : Type*}
    [MeasurableSpace T] (μ : Measure T) [SFinite μ] {κ : T → (Fin N → ℤˣ) → (Fin N → ℤˣ) → ℝ}
    (hκ : ∀ σ σ', Integrable (fun t => κ t σ σ') μ) (M : ℕ) :
    ∫ x, ∫ σ, ∫ σ', ∫ t, κ t σ σ' ∂μ ∂typedGibbs[N, f, x] ∂typedGibbs[N, f, x]
        ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) =
      ∫ t, ∫ x, ∫ σ, ∫ σ', κ t σ σ' ∂typedGibbs[N, f, x] ∂typedGibbs[N, f, x]
        ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) ∂μ := by
  simp only [fun x : Fin M → Θ × (Fin N → ℝ) =>
    integral_integral_integral_swap typedGibbs[N, f, x] hκ]
  exact integral_integral_swap (integrable_uncurry_integral_integral_typedGibbs hf hκ M)

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {f u K : Θ → ℝ → ℝ} {s : Θ → ℝ}

/-- The overlap function at a fixed overlap is an integrable function of the type, also after a
multiplication by a bounded function. -/
theorem integrable_mul_overlapFunction (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r)
    (hsm : Measurable s) (hs : ∀ θ, |s θ| ≤ 1) {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) :
    Integrable (fun θ => s θ * K θ r) ν :=
  .of_bound (hsm.mul (measurable_overlapFunction hu hK measurable_id measurable_const
    fun _ => hr)).aestronglyMeasurable (B ^ 2) (ae_of_all _ fun θ => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hs θ)).trans
        (abs_overlapFunction_le (hB θ) (hK θ) hr))

/-- The mean of a weak function of the field of a fresh pattern with a random type. -/
theorem abs_integral_integral_tilted_weak_typedEnergy_sub_le (hN : N ≠ 0)
    (hf : Measurable (uncurry f)) (hfu : ∀ᵐ θ ∂ν, f θ = 0 ∨ u θ = 0) (hu : Measurable (uncurry u))
    (hB : ∀ θ x, |u θ x| ≤ B) (hsm : Measurable s) (hs : ∀ θ, |s θ| ≤ 1)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r)
    (G : Measure (Fin N → ℤˣ)) [IsProbabilityMeasure G] (ε : ℝ) :
    |∫ y, ∫ σ, typedEnergy[N, fun θ x => s θ * u θ x] σ y
        ∂(G.tilted fun σ => typedEnergy[N, fun θ x => f θ x + ε * u θ x] σ y)
          ∂typedPatternLaw[ν, N] -
      ((∫ θ, s θ * ∫ y, u θ y ∂gaussianReal 0 1 ∂ν) +
        ε * ((∫ θ, s θ * ∫ y, u θ y ^ 2 ∂gaussianReal 0 1 ∂ν) -
          ∫ σ, ∫ σ', ∫ θ, s θ * K θ overlap[N, σ, σ'] ∂ν ∂G ∂G))| ≤ B ^ 3 * ε ^ 2 := by
  have hb (θ : Θ) (y : Fin N → ℝ) : ‖∫ σ, s θ * u θ patternField[N, σ, y] ∂(G.tilted fun σ =>
      f θ patternField[N, σ, y] + ε * u θ patternField[N, σ, y])‖ ≤ B := by
    have := isProbabilityMeasure_tilted (μ := G) (f := fun σ : Fin N → ℤˣ =>
      f θ patternField[N, σ, y] + ε * u θ patternField[N, σ, y]) .of_finite
    exact abs_integral_le_of_forall_abs_le _ fun σ => (abs_mul _ _).trans_le
      ((mul_le_of_le_one_left (abs_nonneg _) (hs θ)).trans (hB θ _))
  have hm : Measurable fun z : Θ × (Fin N → ℝ) =>
      ∫ σ, s z.1 * u z.1 patternField[N, σ, z.2] ∂(G.tilted fun σ =>
        f z.1 patternField[N, σ, z.2] + ε * u z.1 patternField[N, σ, z.2]) :=
    measurable_integral_tilted_dep
      (measurable_from_prod_countable_left fun σ => measurable_typedEnergy
        (f := fun θ x => f θ x + ε * u θ x)
        (hf.add (hu.const_mul ε)) σ)
      (measurable_from_prod_countable_left fun σ => measurable_typedEnergy
        (f := fun θ x => s θ * u θ x)
        ((hsm.comp measurable_fst).mul hu) σ)
  have hKi (σ σ' : Fin N → ℤˣ) : Integrable (fun θ => s θ * K θ overlap[N, σ, σ']) ν :=
    integrable_mul_overlapFunction hu hB hK hsm hs (overlap_mem_Icc σ σ')
  have hswap : ∫ σ, ∫ σ', ∫ θ, s θ * K θ overlap[N, σ, σ'] ∂ν ∂G ∂G =
      ∫ θ, s θ * ∫ σ, ∫ σ', K θ overlap[N, σ, σ'] ∂G ∂G ∂ν := by
    simp only [← integral_const_mul]
    exact integral_integral_integral_swap G hKi
  have hmi := Integrable.of_bound (μ := typedPatternLaw[ν, N]) hm.aestronglyMeasurable B
    (ae_of_all _ fun z => hb _ _)
  have hsi {g : Θ → ℝ} (hg : Integrable g ν) : Integrable (fun θ => s θ * g θ) ν :=
    hg.bdd_mul (c := 1) hsm.aestronglyMeasurable (ae_of_all _ hs)
  have h1 : Integrable (fun θ => s θ * ∫ y, u θ y ∂gaussianReal 0 1) ν :=
    hsi (by simpa only [pow_one] using integrable_integral_pow hu hB 1)
  have h2 := hsi (integrable_integral_pow (ν := ν) hu hB 2)
  have h3 : Integrable (fun θ => s θ * ∫ σ, ∫ σ', K θ overlap[N, σ, σ'] ∂G ∂G) ν := by
    simpa only [integral_const_mul] using integrable_integral_integral G hKi
  have h4 : Integrable (fun θ => ε * (s θ * (∫ y, u θ y ^ 2 ∂gaussianReal 0 1) -
      s θ * ∫ σ, ∫ σ', K θ overlap[N, σ, σ'] ∂G ∂G)) ν := (h2.sub h3).const_mul ε
  have h5 : Integrable (fun θ => s θ * (∫ y, u θ y ∂gaussianReal 0 1) +
      ε * (s θ * (∫ y, u θ y ^ 2 ∂gaussianReal 0 1) -
        s θ * ∫ σ, ∫ σ', K θ overlap[N, σ, σ'] ∂G ∂G)) ν := h1.add h4
  rw [integral_prod _ hmi, hswap, ← integral_sub h2 h3, ← integral_const_mul]
  rw [← integral_add h1 h4, ← integral_sub hmi.integral_prod_left h5]
  refine norm_integral_le_of_ae_norm_le (E := ℝ) (hfu.mono fun θ hθ => ?_)
  have h := abs_integral_integral_tilted_weak_patternField_sub_le hN hθ hu.of_uncurry_left
    (hB θ) (hK θ) G ε
  have h' := (abs_mul (s θ) _).trans_le ((mul_le_of_le_one_left (abs_nonneg _) (hs θ)).trans h)
  refine (congrArg abs ?_).trans_le h'
  simp only [integral_const_mul]
  ring

/-- **The mean of a weak function of the field of a fresh pattern** under the Gibbs measure of `M`
patterns with random types. -/
theorem abs_integral_integral_integral_tilted_weak_sub_le (hN : N ≠ 0)
    (hf : Measurable (uncurry f)) (hfu : ∀ᵐ θ ∂ν, f θ = 0 ∨ u θ = 0) (hu : Measurable (uncurry u))
    (hB : ∀ θ x, |u θ x| ≤ B) (hsm : Measurable s) (hs : ∀ θ, |s θ| ≤ 1)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r) (M : ℕ) (ε : ℝ) :
    |∫ x, ∫ y, ∫ σ, typedEnergy[N, fun θ x => s θ * u θ x] σ y
        ∂(typedGibbs[N, fun θ x => f θ x + ε * u θ x, x].tilted fun σ =>
          typedEnergy[N, fun θ x => f θ x + ε * u θ x] σ y)
          ∂typedPatternLaw[ν, N] ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) -
      ((∫ θ, s θ * ∫ y, u θ y ∂gaussianReal 0 1 ∂ν) +
        ε * ((∫ θ, s θ * ∫ y, u θ y ^ 2 ∂gaussianReal 0 1 ∂ν) -
          ∫ x, ∫ σ, ∫ σ', ∫ θ, s θ * K θ overlap[N, σ, σ'] ∂ν
            ∂typedGibbs[N, fun θ x => f θ x + ε * u θ x, x]
            ∂typedGibbs[N, fun θ x => f θ x + ε * u θ x, x]
            ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N])))| ≤ B ^ 3 * ε ^ 2 := by
  have hh := measurable_typedEnergy (f := fun θ x => f θ x + ε * u θ x)
    (hf.add (hu.const_mul ε)) (N := N)
  have hv := measurable_typedEnergy (f := fun θ x => s θ * u θ x)
    ((hsm.comp measurable_fst).mul hu) (N := N)
  have hE (σ : Fin N → ℤˣ) : Measurable fun x : Fin M → Θ × (Fin N → ℝ) =>
      ∑ a, typedEnergy[N, fun θ x => f θ x + ε * u θ x] σ (x a) :=
    Finset.measurable_fun_sum _ fun a _ => (hh σ).comp (measurable_pi_apply a)
  have hm : Measurable fun z : (Fin M → Θ × (Fin N → ℝ)) × (Θ × (Fin N → ℝ)) =>
      ∫ σ, typedEnergy[N, fun θ x => s θ * u θ x] σ z.2
        ∂(typedGibbs[N, fun θ x => f θ x + ε * u θ x, z.1].tilted fun σ =>
          typedEnergy[N, fun θ x => f θ x + ε * u θ x] σ z.2) := by
    simp only [tilted_tilted (μ := (Measure.count : Measure (Fin N → ℤˣ))) .of_finite]
    exact measurable_integral_count_tilted_dep _ (fun σ => ((hE σ).comp measurable_fst).add
      ((hh σ).comp measurable_snd)) _ fun σ => (hv σ).comp measurable_snd
  have hi : Integrable (fun x => ∫ y, ∫ σ, typedEnergy[N, fun θ x => s θ * u θ x] σ y
      ∂(typedGibbs[N, fun θ x => f θ x + ε * u θ x, x].tilted fun σ =>
        typedEnergy[N, fun θ x => f θ x + ε * u θ x] σ y) ∂typedPatternLaw[ν, N])
      (Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) := by
    refine .of_bound hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable B
      (ae_of_all _ fun x => ?_)
    refine (norm_integral_le_of_ae_norm_le (C := B) (ae_of_all _ fun y => ?_))
    have := isProbabilityMeasure_tilted (μ := typedGibbs[N, fun θ x => f θ x + ε * u θ x, x])
      (f := fun σ => typedEnergy[N, fun θ x => f θ x + ε * u θ x] σ y) .of_finite
    refine (norm_integral_le_of_ae_norm_le (C := B) (ae_of_all _ fun σ => ?_))
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hs _)).trans (hB _ _)
  exact abs_integral_sub_affine_integral_le hi (integrable_integral_integral_typedGibbs
    (f := fun θ x => f θ x + ε * u θ x) (hf.add (hu.const_mul ε))
    (fun σ σ' => ∫ θ, s θ * K θ overlap[N, σ, σ'] ∂ν) M)
        _ _ _ fun x =>
    abs_integral_integral_tilted_weak_typedEnergy_sub_le hN hf hfu hu hB hsm hs hK _ ε

/-- The mean free energy as the mean of `log ∑ exp`. -/
theorem integral_isingPatternFreeEnergy_eq_add {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {U : (Fin N → ℤˣ) → X → ℝ} (hU : ∀ σ, Integrable (U σ) μ) (M : ℕ) :
    ∫ x, isingPatternFreeEnergy U x ∂(Measure.pi fun _ : Fin M => μ) =
      Real.log (2 ^ N)⁻¹ + ∫ x, Real.log (∑ σ, Real.exp (∑ a, U σ (x a)))
        ∂(Measure.pi fun _ : Fin M => μ) := by
  have h (x : Fin M → X) : isingPatternFreeEnergy U x = Real.log (2 ^ N)⁻¹ +
      Real.log (∑ σ, Real.exp (∑ a, U σ (x a))) := by
    rw [isingPatternFreeEnergy_def, Real.log_mul (by positivity)
      (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne']
  simp only [h]
  rw [integral_add (integrable_const _) (integrable_log_sum_exp fun σ => integrable_finsetSum _
    fun a _ => integrable_comp_eval (μ := fun _ : Fin M => μ) (i := a) (hU σ)), integral_const,
    probReal_univ, one_smul]

/-- The energy of a pattern is integrable, if `f θ (G)` is integrable over the pair `(θ, G)`. -/
theorem integrable_typedEnergy (hN : N ≠ 0)
    (hf : Integrable (uncurry f) (ν.prod (gaussianReal 0 1))) (σ : Fin N → ℤˣ) :
    Integrable (typedEnergy[N, f] σ) typedPatternLaw[ν, N] :=
  ((MeasurePreserving.id ν).prod (measurePreserving_patternField hN
    σ)).integrable_comp_of_integrable hf

/-- **The mean free energy is convex** in the coefficient `t` of a direction `v` for the activation
functions, if `f θ (G)` and `v θ (G)` are integrable over the pair `(θ, G)`. -/
theorem convexOn_integral_isingPatternFreeEnergy_add_mul (hN : N ≠ 0) {v : Θ → ℝ → ℝ}
    (hf : Integrable (uncurry f) (ν.prod (gaussianReal 0 1)))
    (hv : Integrable (uncurry v) (ν.prod (gaussianReal 0 1))) (M : ℕ) :
    ConvexOn ℝ univ fun t => ∫ x, isingPatternFreeEnergy typedEnergy[N, fun θ x =>
      f θ x + t * v θ x] x ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) := by
  have h1 := integrable_typedEnergy (ν := ν) hN hf
  have h2 := integrable_typedEnergy (ν := ν) hN hv
  simp only [fun t => integral_isingPatternFreeEnergy_eq_add (μ := typedPatternLaw[ν, N])
    (U := typedEnergy[N, fun θ x => f θ x + t * v θ x])
    (fun σ => (h1 σ).add ((h2 σ).const_mul t)) M]
  exact (convexOn_const _ convex_univ).add (convexOn_integral_log_sum_exp_iid h1 h2 M)

/-- **The derivative of the mean free energy** in a bounded direction `v` for the activation
functions, if `f θ (G)` is integrable over the pair `(θ, G)`. -/
theorem hasDerivAt_integral_isingPatternFreeEnergy_add_mul (hN : N ≠ 0) {v : Θ → ℝ → ℝ}
    (hfm : Measurable (uncurry f)) (hf : Integrable (uncurry f) (ν.prod (gaussianReal 0 1)))
    (hv : Measurable (uncurry v)) (hB : ∀ θ x, |v θ x| ≤ B) (M : ℕ) :
    HasDerivAt (fun t => ∫ x, isingPatternFreeEnergy typedEnergy[N, fun θ x => f θ x + t * v θ x] x
        ∂(Measure.pi fun _ : Fin (M + 1) => typedPatternLaw[ν, N]))
      ((M + 1 : ℝ) * ∫ x, ∫ y, ∫ σ, typedEnergy[N, v] σ y
        ∂(typedGibbs[N, f, x].tilted fun σ => typedEnergy[N, f] σ y)
          ∂typedPatternLaw[ν, N] ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N])) 0 := by
  have h1 := integrable_typedEnergy (ν := ν) hN hf
  have h2 := integrable_typedEnergy (ν := ν) hN (f := v)
    (.of_bound hv.aestronglyMeasurable B (ae_of_all _ fun _ => hB _ _))
  simp only [fun t => integral_isingPatternFreeEnergy_eq_add (μ := typedPatternLaw[ν, N])
    (U := typedEnergy[N, fun θ x => f θ x + t * v θ x])
    (fun σ => (h1 σ).add ((h2 σ).const_mul t)) (M + 1)]
  exact (hasDerivAt_integral_log_sum_exp_iid (measurable_typedEnergy hfm) h1
    (measurable_typedEnergy hv) (fun _ _ => hB _ _) M).const_add _

/-- **The derivative of the mean free energy in the strength of the weak patterns.** The derivative
at `t = 0` for `M + 1` patterns is `(M + 1) D`, where `D` is given up to `B³ ε²` by the mean of a
function of the overlap of two replicas for `M` patterns. -/
theorem exists_hasDerivAt_integral_isingPatternFreeEnergy_weak (hN : N ≠ 0)
    (hfm : Measurable (uncurry f)) (hf : Integrable (uncurry f) (ν.prod (gaussianReal 0 1)))
    (hfu : ∀ᵐ θ ∂ν, f θ = 0 ∨ u θ = 0) (hu : Measurable (uncurry u)) (hB : ∀ θ x, |u θ x| ≤ B)
    (hsm : Measurable s) (hs : ∀ θ, |s θ| ≤ 1)
    (hK : ∀ θ, ∀ r ∈ Icc (-1 : ℝ) 1,
      ∫ z : ℝ × ℝ, u θ z.1 * u θ (r * z.1 + √(1 - r ^ 2) * z.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = K θ r) (M : ℕ) (ε : ℝ) :
    ∃ D, HasDerivAt (fun t => ∫ x, isingPatternFreeEnergy typedEnergy[N, fun θ x =>
        f θ x + ε * u θ x + t * (s θ * u θ x)] x
          ∂(Measure.pi fun _ : Fin (M + 1) => typedPatternLaw[ν, N])) ((M + 1 : ℝ) * D) 0 ∧
      |D - ((∫ θ, s θ * ∫ y, u θ y ∂gaussianReal 0 1 ∂ν) +
        ε * ((∫ θ, s θ * ∫ y, u θ y ^ 2 ∂gaussianReal 0 1 ∂ν) -
          ∫ x, ∫ σ, ∫ σ', ∫ θ, s θ * K θ overlap[N, σ, σ'] ∂ν
            ∂typedGibbs[N, fun θ x => f θ x + ε * u θ x, x]
            ∂typedGibbs[N, fun θ x => f θ x + ε * u θ x, x]
            ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N])))| ≤ B ^ 3 * ε ^ 2 :=
  ⟨_, hasDerivAt_integral_isingPatternFreeEnergy_add_mul hN (f := fun θ x => f θ x + ε * u θ x)
    (v := fun θ x => s θ * u θ x) (B := B) (hfm.add (hu.const_mul ε))
    (hf.add ((Integrable.of_bound hu.aestronglyMeasurable B
      (ae_of_all _ fun _ => hB _ _)).const_mul ε))
    ((hsm.comp measurable_fst).mul hu) (fun θ x => (abs_mul _ _).trans_le
      ((mul_le_of_le_one_left (abs_nonneg _) (hs θ)).trans (hB θ x))) M,
    abs_integral_integral_integral_tilted_weak_sub_le hN hfm hfu hu hB hsm hs hK M ε⟩

end SpinGlasses

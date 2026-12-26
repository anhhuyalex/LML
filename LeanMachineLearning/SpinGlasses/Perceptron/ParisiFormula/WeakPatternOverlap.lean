/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IndependentEnergyDerivative
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HardConstraint
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFormula
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeakPatternRecursion

/-!
# The overlap of two replicas and the derivative of the free energy in weak patterns

Consider the Ising perceptron with random activation functions `f θ + ε u θ`, where `u θ` is bounded
and `f θ = 0` or `u θ = 0` for each type. So the patterns of some types have the weak activation
function `ε u θ`, and the other types do not change. The derivative of the mean free energy in the
strength of the weak patterns is given up to `O(ε²)` by the mean of a function of the overlap of two
replicas: if `u θ` is multiplied by `1 + t s θ / ε`, then the derivative at `t = 0` is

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
  refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun σ =>
    (norm_integral_le_of_norm_le_const (ae_of_all _ fun σ' =>
      hC ⟨(σ, σ'), rfl⟩)).trans_eq (by rw [probReal_univ, mul_one]))).trans_eq
        (by rw [probReal_univ, mul_one])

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
  exact (norm_integral_le_of_norm_le_const (ae_of_all _ h)).trans_eq
    (by rw [probReal_univ, mul_one])

/-- A mean over finitely many types can be interchanged with the mean over the patterns and the
replicas. -/
theorem integral_typedGibbs_integral_eq {T : Type*} [MeasurableSpace T] {ν : Measure T}
    [IsProbabilityMeasure ν] {f : T → ℝ → ℝ} (hf : Measurable (uncurry f)) {Θ : Type*} [Finite Θ]
    [MeasurableSpace Θ] [MeasurableSingletonClass Θ] (μ : Measure Θ) [IsFiniteMeasure μ]
    (κ : Θ → (Fin N → ℤˣ) → (Fin N → ℤˣ) → ℝ) (M : ℕ) :
    ∫ x, ∫ σ, ∫ σ', ∫ θ, κ θ σ σ' ∂μ ∂typedGibbs[N, f, x] ∂typedGibbs[N, f, x]
        ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) =
      ∫ θ, ∫ x, ∫ σ, ∫ σ', κ θ σ σ' ∂typedGibbs[N, f, x] ∂typedGibbs[N, f, x]
        ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) ∂μ := by
  have := Fintype.ofFinite Θ
  simp only [integral_fintype (μ := μ) .of_finite,
    integral_finsetSum _ fun _ _ => Integrable.of_finite, smul_eq_mul, integral_const_mul]
  rw [integral_finsetSum _ fun θ _ =>
    (integrable_integral_integral_typedGibbs hf (κ θ) M).const_mul (μ.real {θ})]
  simp only [integral_const_mul]

variable {Θ : Type*} [Finite Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ] {ν : Measure Θ}
  [IsProbabilityMeasure ν] {f u K : Θ → ℝ → ℝ} {s : Θ → ℝ}

/-- The mean of a weak function of the field of a fresh pattern with a random type. -/
theorem abs_integral_integral_tilted_weak_typedEnergy_sub_le (hN : N ≠ 0)
    (hf : ∀ θ, Measurable (f θ)) (hfu : ∀ θ, f θ = 0 ∨ u θ = 0) (hu : ∀ θ, Measurable (u θ))
    (hB : ∀ θ x, |u θ x| ≤ B) (hs : ∀ θ, |s θ| ≤ 1)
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
    simpa using norm_integral_le_of_norm_le_const (μ := G.tilted fun σ : Fin N → ℤˣ =>
      f θ patternField[N, σ, y] + ε * u θ patternField[N, σ, y])
      (f := fun σ => s θ * u θ patternField[N, σ, y]) (C := B) (ae_of_all _ fun σ => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hs θ)).trans (hB θ _))
  have hm : Measurable fun z : Θ × (Fin N → ℝ) =>
      ∫ σ, s z.1 * u z.1 patternField[N, σ, z.2] ∂(G.tilted fun σ =>
        f z.1 patternField[N, σ, z.2] + ε * u z.1 patternField[N, σ, z.2]) :=
    measurable_integral_tilted_dep
      (measurable_from_prod_countable_left fun σ => measurable_typedEnergy
        (f := fun θ x => f θ x + ε * u θ x)
        (measurable_from_prod_countable_right fun θ => (hf θ).add ((hu θ).const_mul ε)) σ)
      (measurable_from_prod_countable_left fun σ => measurable_typedEnergy
        (f := fun θ x => s θ * u θ x)
        (measurable_from_prod_countable_right fun θ => (hu θ).const_mul (s θ)) σ)
  have hswap : ∫ σ, ∫ σ', ∫ θ, s θ * K θ overlap[N, σ, σ'] ∂ν ∂G ∂G =
      ∫ θ, s θ * ∫ σ, ∫ σ', K θ overlap[N, σ, σ'] ∂G ∂G ∂ν := by
    simp only [← integral_const_mul]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun σ => ?_)) (integral_integral_swap (μ := G)
      (f := fun (σ : Fin N → ℤˣ) θ => ∫ σ', s θ * K θ overlap[N, σ, σ'] ∂G) (ν := ν)
      .of_finite)
    exact integral_integral_swap (μ := G) (ν := ν)
      (f := fun (σ' : Fin N → ℤˣ) θ => s θ * K θ overlap[N, σ, σ']) .of_finite
  rw [integral_prod _ (Integrable.of_bound (μ := typedPatternLaw[ν, N]) hm.aestronglyMeasurable B
      (ae_of_all _ fun z => hb _ _)), hswap, ← integral_sub .of_finite .of_finite,
    ← integral_const_mul]
  rw [← integral_add .of_finite .of_finite, ← integral_sub .of_finite .of_finite,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (μ := ν) (C := B ^ 3 * ε ^ 2) (ae_of_all _ fun θ =>
    ?_)).trans_eq (by rw [probReal_univ, mul_one])
  have h := abs_integral_integral_tilted_weak_patternField_sub_le hN (hfu θ) (hu θ) (hB θ) (hK θ) G
    ε
  have h' := (abs_mul (s θ) _).trans_le ((mul_le_of_le_one_left (abs_nonneg _) (hs θ)).trans h)
  refine (congrArg abs ?_).trans_le h'
  simp only [integral_const_mul]
  ring

/-- **The mean of a weak function of the field of a fresh pattern** under the Gibbs measure of `M`
patterns with random types. -/
theorem abs_integral_integral_integral_tilted_weak_sub_le (hN : N ≠ 0)
    (hf : ∀ θ, Measurable (f θ)) (hfu : ∀ θ, f θ = 0 ∨ u θ = 0) (hu : ∀ θ, Measurable (u θ))
    (hB : ∀ θ x, |u θ x| ≤ B) (hs : ∀ θ, |s θ| ≤ 1)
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
    (measurable_from_prod_countable_right fun θ => (hf θ).add ((hu θ).const_mul ε)) (N := N)
  have hv := measurable_typedEnergy (f := fun θ x => s θ * u θ x)
    (measurable_from_prod_countable_right fun θ => (hu θ).const_mul (s θ)) (N := N)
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
    refine (norm_integral_le_of_norm_le_const (C := B) (ae_of_all _ fun y => ?_)).trans_eq
      (by rw [probReal_univ, mul_one])
    have := isProbabilityMeasure_tilted (μ := typedGibbs[N, fun θ x => f θ x + ε * u θ x, x])
      (f := fun σ => typedEnergy[N, fun θ x => f θ x + ε * u θ x] σ y) .of_finite
    refine (norm_integral_le_of_norm_le_const (C := B) (ae_of_all _ fun σ => ?_)).trans_eq
      (by rw [probReal_univ, mul_one])
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hs _)).trans (hB _ _)
  exact abs_integral_sub_affine_integral_le hi (integrable_integral_integral_typedGibbs
    (f := fun θ x => f θ x + ε * u θ x) (measurable_from_prod_countable_right fun θ =>
      (hf θ).add ((hu θ).const_mul ε)) (fun σ σ' => ∫ θ, s θ * K θ overlap[N, σ, σ'] ∂ν) M)
        _ _ _ fun x =>
    abs_integral_integral_tilted_weak_typedEnergy_sub_le hN hf hfu hu hB hs hK _ ε

/-- Finitely many activation functions of linear growth have the integrability conditions. -/
theorem IsIntegrableActivation.of_finite
    (hf : ∀ θ, f θ ∈ measurableLinearGrowth) : IsIntegrableActivation ν f := by
  choose C hC using fun θ => isBigO_top.1 (hf θ).2
  refine .of_abs_le_add_mul_abs (measurable_from_prod_countable_right fun θ => (hf θ).1) (k := C)
    (L := C) .of_finite .of_discrete fun θ y => (hC θ y).trans_eq ?_
  rw [Real.norm_of_nonneg (by positivity), mul_add, mul_one]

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

/-- The energy of a pattern with finitely many types is integrable for linear growth. -/
theorem integrable_typedEnergy_of_finite (hN : N ≠ 0) (hf : ∀ θ, f θ ∈ measurableLinearGrowth)
    (σ : Fin N → ℤˣ) : Integrable (typedEnergy[N, f] σ) typedPatternLaw[ν, N] :=
  ((MeasurePreserving.id ν).prod (measurePreserving_patternField hN
    σ)).integrable_comp_of_integrable (IsIntegrableActivation.of_finite hf).integrable

/-- **The mean free energy is convex** in the coefficient `t` of a direction `v` for the activation
functions, for finitely many types and linear growth. -/
theorem convexOn_integral_isingPatternFreeEnergy_add_mul (hN : N ≠ 0) {v : Θ → ℝ → ℝ}
    (hf : ∀ θ, f θ ∈ measurableLinearGrowth) (hv : ∀ θ, v θ ∈ measurableLinearGrowth) (M : ℕ) :
    ConvexOn ℝ univ fun t => ∫ x, isingPatternFreeEnergy typedEnergy[N, fun θ x =>
      f θ x + t * v θ x] x ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) := by
  have h1 := integrable_typedEnergy_of_finite (ν := ν) hN hf
  have h2 := integrable_typedEnergy_of_finite (ν := ν) hN hv
  simp only [fun t => integral_isingPatternFreeEnergy_eq_add (μ := typedPatternLaw[ν, N])
    (U := typedEnergy[N, fun θ x => f θ x + t * v θ x])
    (fun σ => (h1 σ).add ((h2 σ).const_mul t)) M]
  exact (convexOn_const _ convex_univ).add (convexOn_integral_log_sum_exp_iid h1 h2 M)

/-- **The derivative of the mean free energy** in a bounded direction `v` for the activation
functions, for finitely many types and linear growth. -/
theorem hasDerivAt_integral_isingPatternFreeEnergy_add_mul (hN : N ≠ 0) {v : Θ → ℝ → ℝ}
    (hf : ∀ θ, f θ ∈ measurableLinearGrowth) (hv : ∀ θ, Measurable (v θ))
    (hB : ∀ θ x, |v θ x| ≤ B) (M : ℕ) :
    HasDerivAt (fun t => ∫ x, isingPatternFreeEnergy typedEnergy[N, fun θ x => f θ x + t * v θ x] x
        ∂(Measure.pi fun _ : Fin (M + 1) => typedPatternLaw[ν, N]))
      ((M + 1 : ℝ) * ∫ x, ∫ y, ∫ σ, typedEnergy[N, v] σ y
        ∂(typedGibbs[N, f, x].tilted fun σ => typedEnergy[N, f] σ y)
          ∂typedPatternLaw[ν, N] ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N])) 0 := by
  have h1 := integrable_typedEnergy_of_finite (ν := ν) hN hf
  have h2 := integrable_typedEnergy_of_finite (ν := ν) hN (f := v) fun θ =>
    ⟨hv θ, isBigO_one_add_abs_of_forall_abs_le (hB θ)⟩
  simp only [fun t => integral_isingPatternFreeEnergy_eq_add (μ := typedPatternLaw[ν, N])
    (U := typedEnergy[N, fun θ x => f θ x + t * v θ x])
    (fun σ => (h1 σ).add ((h2 σ).const_mul t)) (M + 1)]
  exact (hasDerivAt_integral_log_sum_exp_iid (measurable_typedEnergy (f := f)
    (measurable_from_prod_countable_right fun θ => (hf θ).1)) h1 (measurable_typedEnergy (f := v)
      (measurable_from_prod_countable_right hv)) (fun _ _ => hB _ _) M).const_add _

/-- **The derivative of the mean free energy in the strength of the weak patterns.** The derivative
at `t = 0` for `M + 1` patterns is `(M + 1) D`, where `D` is given up to `B³ ε²` by the mean of a
function of the overlap of two replicas for `M` patterns. -/
theorem exists_hasDerivAt_integral_isingPatternFreeEnergy_weak (hN : N ≠ 0)
    (hf : ∀ θ, f θ ∈ measurableLinearGrowth) (hfu : ∀ θ, f θ = 0 ∨ u θ = 0)
    (hu : ∀ θ, Measurable (u θ)) (hB : ∀ θ x, |u θ x| ≤ B) (hs : ∀ θ, |s θ| ≤ 1)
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
    (v := fun θ x => s θ * u θ x) (B := B) (fun θ => add_mem (hf θ) (Submodule.smul_mem _ ε
      (mem_measurableLinearGrowth.2 ⟨hu θ, isBigO_one_add_abs_of_forall_abs_le (hB θ)⟩)))
    (fun θ => (hu θ).const_mul (s θ)) (fun θ x => (abs_mul _ _).trans_le
      ((mul_le_of_le_one_left (abs_nonneg _) (hs θ)).trans (hB θ x))) M,
    abs_integral_integral_integral_tilted_weak_sub_le hN (fun θ => (hf θ).1) hfu hu hB hs hK M ε⟩

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.DerivUpdate
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiFinMul
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Portmanteau
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.SingleReplica
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.LinearFieldStein
public import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy

/-!
# Gaussian integration by parts in the patterns of the perceptron

The field `b(σ) = N^{-1/2} σ · x` of a pattern `x` is linear in its `N` standard Gaussian
coordinates, with coefficients `N^{-1/2} σ_i` whose squares sum to `1` and whose products over two
configurations sum to the overlap. The general identity
`ProbabilityTheory.integral_integral_tilted_field_mul_deriv_eq` therefore gives, for the Gibbs
measure of `u(b(σ)) + H(σ)` with `H` independent of the pattern,
`𝔼⟨b u'(b)⟩ = 𝔼⟨u''(b) + u'(b)²⟩ - 𝔼⟨R₁₂ u'(b(σ¹)) u'(b(σ²))⟩`.

This is the last step of the proof of Proposition 6.2 of OpenAI's paper: summed over the patterns
and divided by `N`, it is the exact finite-size identity `𝔼⟨C_N(σ¹) + B_N(σ¹, σ¹)⟩ =
𝔼⟨R₁₂ B_N(σ¹, σ²)⟩` behind (6.14).

## Main declarations

* `SpinGlasses.integral_patternField_mul_deriv_eq`: the identity for one pattern.
* `SpinGlasses.integral_patternCorrection_add_patternCovariance_eq`: the sum over the patterns,
  `𝔼⟨C_N(σ¹) + B_N(σ¹, σ¹)⟩ = 𝔼⟨R₁₂ B_N(σ¹, σ²)⟩`.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, proof of Proposition 6.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Filter
open scoped Matrix Topology

namespace SpinGlasses

open scoped IsingPerturbation

/-- The two sums of the pattern identity: the squares of the coefficients `N^{-1/2} σ_i` sum to
`1`, and the sum of the squared Gibbs averages of `N^{-1/2} σ_i v(σ)` is the two-replica average of
`R₁₂ v(σ¹) v(σ²)`. -/
private theorem sum_sq_integral_mul_eq_integral_overlap {N : ℕ} (hN : N ≠ 0)
    (G : Measure (Fin N → ℤˣ)) [IsProbabilityMeasure G] (v : (Fin N → ℤˣ) → ℝ) :
    (∀ σ : Fin N → ℤˣ, ∑ i, ((√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)) ^ 2 = 1) ∧
      ∑ i, (∫ σ, (√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ) * v σ ∂G) ^ 2 =
        ∫ τ : Fin 2 → Fin N → ℤˣ, overlap[N, τ 0, τ 1] * v (τ 0) * v (τ 1)
          ∂Measure.pi fun _ => G := by
  have hsq : (√(N : ℝ))⁻¹ * (√(N : ℝ))⁻¹ = (N : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  refine ⟨fun σ => ?_, ?_⟩
  · rw [← inv_mul_units_dotProduct_self (c := (N : ℝ)) (by simp) (Nat.cast_ne_zero.2 hN) σ,
      dotProduct, Finset.mul_sum, ← hsq]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hov (τ : Fin 2 → Fin N → ℤˣ) : overlap[N, τ 0, τ 1] * v (τ 0) * v (τ 1) =
      ∑ i, (√(N : ℝ))⁻¹ * ((τ 0 i : ℤ) : ℝ) * v (τ 0) *
        ((√(N : ℝ))⁻¹ * ((τ 1 i : ℤ) : ℝ) * v (τ 1)) := by
    rw [dotProduct, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← hsq]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hov]
  rw [integral_finsetSum _ fun i _ => Integrable.of_finite]
  exact Finset.sum_congr rfl fun i _ => by rw [sq, ← integral_pi_fin_two_mul_fun]

/-- The coordinates of a standard Gaussian pattern are integrable. -/
private theorem integrable_patternLaw_prod_coord {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] {N M : ℕ} (a : Fin M) (i : Fin N) :
    Integrable (fun ω : (Fin M → Fin N → ℝ) × Ω => ω.1 a i) (patternLaw[M, N].prod Q) :=
  (integrable_comp_eval (μ := fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1)
    (i := a) (f := fun y : Fin N → ℝ => y i) (integrable_comp_eval
      (μ := fun _ : Fin N => gaussianReal 0 1) (i := i) (f := id)
        IsGaussian.integrable_id)).comp_fst Q

/-- The coefficients `N^{-1/2} σ_i` of the pattern field are at most `N^{-1/2}` in absolute
value. -/
private theorem abs_inv_sqrt_mul_units_le (N : ℕ) (s : ℤˣ) :
    |(√(N : ℝ))⁻¹ * ((s : ℤ) : ℝ)| ≤ (√(N : ℝ))⁻¹ := by
  rw [abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
  rcases Int.units_eq_one_or s with h | h <;> simp [h]

/-- The perceptron energy `∑ b, u(b_b(σ)) + H(q, σ)` is jointly measurable in the disorder and the
configuration. -/
private theorem measurable_patternEnergy {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ}
    {H : Ω → (Fin N → ℤˣ) → ℝ} (hH : ∀ σ, Measurable fun q => H q σ) {u : ℝ → ℝ}
    (hu : Continuous u) :
    Measurable (uncurry fun (ω : (Fin M → Fin N → ℝ) × Ω) (σ : Fin N → ℤˣ) =>
      ∑ b, u patternField[N, σ, ω.1 b] + H ω.2 σ) :=
  measurable_from_prod_countable_left fun σ => (Finset.measurable_fun_sum _ fun b _ =>
    hu.measurable.comp (by fun_prop)).add ((hH σ).comp measurable_snd)

/-- The two-replica Gibbs average of `R₁₂ v(b_a(σ¹)) v(b_a(σ²))`, for a bounded measurable `v`, is
integrable in the disorder. -/
private theorem integrable_integral_overlap_mul_patternField {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {N M : ℕ} {H : Ω → (Fin N → ℤˣ) → ℝ}
    (hH : ∀ σ, Measurable fun q => H q σ) {u v : ℝ → ℝ} (hu : Continuous u) (hv : Measurable v)
    {D : ℝ} (hvb : ∀ x, |v x| ≤ D) (a : Fin M) :
    Integrable (fun ω => ∫ τ : Fin 2 → Fin N → ℤˣ, overlap[N, τ 0, τ 1] *
      v patternField[N, τ 0, ω.1 a] * v patternField[N, τ 1, ω.1 a] ∂Measure.pi fun _ =>
        Measure.count.tilted (fun σ => ∑ b, u patternField[N, σ, ω.1 b] + H ω.2 σ))
      (patternLaw[M, N].prod Q) :=
  integrable_integral_pi_count_tilted_of_bound _
    (fun σ => (measurable_patternEnergy (M := M) hH hu).of_uncurry_right) _ (fun τ => by fun_prop)
    (1 * D * D) fun ω τ => by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (abs_inv_mul_units_dotProduct_le_one (by simp) _ _)
        (hvb _) (abs_nonneg _) zero_le_one) (hvb _) (abs_nonneg _)
        (mul_nonneg zero_le_one ((abs_nonneg _).trans (hvb 0)))

/-- **Gaussian integration by parts in one pattern** (OpenAI, proof of Proposition 6.2). Let the
energy of a configuration `σ ∈ {±1}^N` be `∑ b, u(b_b(σ)) + H(q, σ)`, where
`b_b(σ) = N^{-1/2} σ · x_b` is the field of the standard Gaussian pattern `x_b ∈ ℝ^N`, and `H`
depends only on a variable `q ∼ Q` independent of the patterns (the perturbation, for example).
If `u` is bounded above and `u'`, `u''` are bounded, then for every pattern `a`
`𝔼⟨b_a u'(b_a)⟩ = 𝔼⟨u''(b_a) + u'(b_a)²⟩ - 𝔼⟨R₁₂ u'(b_a(σ¹)) u'(b_a(σ²))⟩`.
The paper takes `u = f ∈ C_c^∞`; summed over the patterns this is the identity behind (6.14). -/
theorem integral_patternField_mul_deriv_eq {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {N M : ℕ} (hN : N ≠ 0) {H : Ω → (Fin N → ℤˣ) → ℝ}
    (hH : ∀ σ, Measurable fun q => H q σ) {u u' u'' : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x) (hu' : ∀ x, HasDerivAt u' (u'' x) x) {B D₁ D₂ : ℝ}
    (huB : ∀ x, u x ≤ B) (hu'b : ∀ x, |u' x| ≤ D₁) (hu''b : ∀ x, |u'' x| ≤ D₂) (a : Fin M) :
    ∫ ω, ∫ σ, patternField[N, σ, ω.1 a] * u' patternField[N, σ, ω.1 a]
        ∂Measure.count.tilted (fun σ => ∑ b, u patternField[N, σ, ω.1 b] + H ω.2 σ)
        ∂(patternLaw[M, N].prod Q) =
      ∫ ω, ((∫ σ, u'' patternField[N, σ, ω.1 a] + u' patternField[N, σ, ω.1 a] ^ 2
          ∂Measure.count.tilted (fun σ => ∑ b, u patternField[N, σ, ω.1 b] + H ω.2 σ)) -
        ∫ τ : Fin 2 → Fin N → ℤˣ, overlap[N, τ 0, τ 1] * u' patternField[N, τ 0, ω.1 a] *
          u' patternField[N, τ 1, ω.1 a] ∂Measure.pi fun _ =>
            Measure.count.tilted (fun σ => ∑ b, u patternField[N, σ, ω.1 b] + H ω.2 σ))
        ∂(patternLaw[M, N].prod Q) := by
  have hu'm := (stronglyMeasurable_of_forall_hasDerivAt hu).measurable
  have hu''m := (stronglyMeasurable_of_forall_hasDerivAt hu').measurable
  have huc : Continuous u := continuous_iff_continuousAt.2 fun x => (hu x).continuousAt
  -- along a coordinate of the pattern `a`, only the term `u(b_a)` of the energy moves
  have hEd (i : Fin N) (x : Fin M → Fin N → ℝ) (σ : Fin N → ℤˣ) (h r : ℝ) :
      HasDerivAt (fun q => ∑ b, u patternField[N, σ, update x a (update (x a) i q) b] + h)
        ((√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ) * u' patternField[N, σ, update (x a) i r]) r := by
    have hb (b : Fin M) :
        HasDerivAt (fun q => u patternField[N, σ, update x a (update (x a) i q) b])
        (if b = a then (√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ) * u' patternField[N, σ, update (x a) i r]
          else 0) r := by
      by_cases hba : b = a
      · subst hba
        simp only [update_self, ↓reduceIte]
        have h := (hu _).comp r (hasDerivAt_dotProduct_update
          (fun i : Fin N => (√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)) (x b) i r)
        rw [mul_comm] at h
        exact h
      · simp only [update_of_ne hba, hba, ↓reduceIte]
        exact hasDerivAt_const _ _
    simpa [Finset.sum_ite_eq'] using
      (HasDerivAt.fun_sum (u := Finset.univ) fun b _ => hb b).add_const h
  have key := integral_integral_tilted_field_mul_deriv_eq (μ := Measure.count)
    (P := patternLaw[M, N].prod Q) (c := fun i ω => ω.1 a i)
    (upd := fun i ω r => (update ω.1 a (update (ω.1 a) i r), ω.2))
    (fun i => IsStdGaussianCoord.prod_left (IsStdGaussianCoord.pi (j := a)
      (μ := fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1)
      (IsStdGaussianCoord.pi (μ := fun _ : Fin N => gaussianReal 0 1) (j := i)
        isStdGaussianCoord_gaussianReal)))
    (fun i => integrable_patternLaw_prod_coord Q a i)
    (fun i ω => by simp)
    (E := fun ω σ => ∑ b, u patternField[N, σ, ω.1 b] + H ω.2 σ)
    (S := fun ω σ => patternField[N, σ, ω.1 a])
    (measurable_patternEnergy hH huc)
    (measurable_from_prod_countable_left fun σ => by fun_prop)
    (fun i ω => ⟨M * B + ∑ σ, |H ω.2 σ|, fun r σ => add_le_add
      ((Finset.sum_le_sum fun b _ => huB _).trans (by simp))
      ((le_abs_self _).trans (Finset.single_le_sum (f := fun σ => |H ω.2 σ|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ σ)))⟩)
    (w := fun i σ => (√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)) (fun i => measurable_of_finite _)
    (W := (√(N : ℝ))⁻¹) (fun i σ => abs_inv_sqrt_mul_units_le N (σ i))
    (fun ω σ => by simp only [dotProduct, mul_comm])
    hu'm hu''m hu'b hu''b hu'
    (fun i ω σ r => by simpa only [update_self] using hasDerivAt_dotProduct_update _ _ i r)
    (fun i ω σ r => by simpa only [update_self] using hEd i ω.1 σ (H ω.2 σ) r)
  rw [key]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  obtain ⟨hw2, hov⟩ := sum_sq_integral_mul_eq_integral_overlap hN
    (Measure.count.tilted fun σ => ∑ b, u patternField[N, σ, ω.1 b] + H ω.2 σ)
    fun σ => u' patternField[N, σ, ω.1 a]
  simp only [hw2, one_mul, hov]

/-- **The finite-size identity behind (6.14)** (OpenAI, proof of Proposition 6.2). For the Gibbs
measure of `∑ a, u(b_a(σ)) + H(q, σ)` as in `integral_patternField_mul_deriv_eq`, let
`B_N(σ, σ') = N⁻¹ ∑ a, u'(b_a(σ)) u'(b_a(σ'))` and
`C_N(σ) = N⁻¹ ∑ a, (u''(b_a(σ)) - b_a(σ) u'(b_a(σ)))` (the paper's (6.4) and (6.5), with
`u = f`). Then `𝔼⟨C_N(σ¹) + B_N(σ¹, σ¹)⟩ = 𝔼⟨R₁₂ B_N(σ¹, σ²)⟩`: sum the one-pattern identity over
the patterns. -/
theorem integral_patternCorrection_add_patternCovariance_eq {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {N M : ℕ} (hN : N ≠ 0) {H : Ω → (Fin N → ℤˣ) → ℝ}
    (hH : ∀ σ, Measurable fun q => H q σ) {u u' u'' : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x) (hu' : ∀ x, HasDerivAt u' (u'' x) x) {B D₁ D₂ : ℝ}
    (huB : ∀ x, u x ≤ B) (hu'b : ∀ x, |u' x| ≤ D₁) (hu''b : ∀ x, |u'' x| ≤ D₂) :
    ∫ ω, ∫ σ, ((N : ℝ)⁻¹ * ∑ a, (u'' patternField[N, σ, ω.1 a] -
        patternField[N, σ, ω.1 a] * u' patternField[N, σ, ω.1 a]) +
        (N : ℝ)⁻¹ * ∑ a, u' patternField[N, σ, ω.1 a] * u' patternField[N, σ, ω.1 a])
        ∂Measure.count.tilted (fun σ => ∑ b, u patternField[N, σ, ω.1 b] + H ω.2 σ)
        ∂(patternLaw[M, N].prod Q) =
      ∫ ω, ∫ τ : Fin 2 → Fin N → ℤˣ, overlap[N, τ 0, τ 1] * ((N : ℝ)⁻¹ *
        ∑ a, u' patternField[N, τ 0, ω.1 a] * u' patternField[N, τ 1, ω.1 a]) ∂Measure.pi fun _ =>
          Measure.count.tilted (fun σ => ∑ b, u patternField[N, σ, ω.1 b] + H ω.2 σ)
        ∂(patternLaw[M, N].prod Q) := by
  have hu'm := (stronglyMeasurable_of_forall_hasDerivAt hu).measurable
  have hu''m := (stronglyMeasurable_of_forall_hasDerivAt hu').measurable
  have huc := continuous_iff_continuousAt.2 fun x => (hu x).continuousAt
  have hE := measurable_patternEnergy (M := M) hH huc
  -- the three Gibbs averages of one pattern are integrable in the disorder
  have hA (a : Fin M) := integrable_integral_tilted_of_abs_le (μ := Measure.count)
    (P := patternLaw[M, N].prod Q) (E := fun ω σ => ∑ b, u patternField[N, σ, ω.1 b] + H ω.2 σ)
    hE (Y := fun (ω : (Fin M → Fin N → ℝ) × Ω) (σ : Fin N → ℤˣ) => u'' patternField[N, σ, ω.1 a] +
      u' patternField[N, σ, ω.1 a] ^ 2) (measurable_from_prod_countable_left fun σ => by fun_prop)
    (M := D₂ + D₁ ^ 2) fun ω σ => (abs_add_le _ _).trans (add_le_add (hu''b _) (by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hu'b _) 2))
  have hL (a : Fin M) := integrable_integral_tilted_field_mul (μ := Measure.count)
    (P := patternLaw[M, N].prod Q) (c := fun i ω => ω.1 a i)
    (fun i => integrable_patternLaw_prod_coord Q a i) hE
    (S := fun ω σ => patternField[N, σ, ω.1 a]) (Y := fun ω σ => u' patternField[N, σ, ω.1 a])
    (measurable_from_prod_countable_left fun σ => by fun_prop) (C := D₁) (fun _ _ => hu'b _)
    (w := fun i σ => (√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)) (fun i => measurable_of_finite _)
    (W := (√(N : ℝ))⁻¹) (fun i σ => abs_inv_sqrt_mul_units_le N (σ i))
    (fun ω σ => by simp only [dotProduct, mul_comm])
  have hY (a : Fin M) := integrable_integral_overlap_mul_patternField (Q := Q) hH huc hu'm hu'b a
  -- both sides are `N⁻¹` times a sum over the patterns of Gibbs averages
  have hLHS (ω : (Fin M → Fin N → ℝ) × Ω) :
      ∫ σ, ((N : ℝ)⁻¹ * ∑ a, (u'' patternField[N, σ, ω.1 a] -
        patternField[N, σ, ω.1 a] * u' patternField[N, σ, ω.1 a]) +
        (N : ℝ)⁻¹ * ∑ a, u' patternField[N, σ, ω.1 a] * u' patternField[N, σ, ω.1 a])
        ∂Measure.count.tilted (fun σ => ∑ b, u patternField[N, σ, ω.1 b] + H ω.2 σ) =
      (N : ℝ)⁻¹ * ∑ a, ((∫ σ, u'' patternField[N, σ, ω.1 a] + u' patternField[N, σ, ω.1 a] ^ 2
        ∂Measure.count.tilted (fun σ => ∑ b, u patternField[N, σ, ω.1 b] + H ω.2 σ)) -
        ∫ σ, patternField[N, σ, ω.1 a] * u' patternField[N, σ, ω.1 a]
        ∂Measure.count.tilted (fun σ => ∑ b, u patternField[N, σ, ω.1 b] + H ω.2 σ)) := by
    have h (σ : Fin N → ℤˣ) : (N : ℝ)⁻¹ * ∑ a, (u'' patternField[N, σ, ω.1 a] -
        patternField[N, σ, ω.1 a] * u' patternField[N, σ, ω.1 a]) +
        (N : ℝ)⁻¹ * ∑ a, u' patternField[N, σ, ω.1 a] * u' patternField[N, σ, ω.1 a] =
        (N : ℝ)⁻¹ * ∑ a, ((u'' patternField[N, σ, ω.1 a] + u' patternField[N, σ, ω.1 a] ^ 2) -
          patternField[N, σ, ω.1 a] * u' patternField[N, σ, ω.1 a]) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun a _ => by ring)
    simp_rw [h]
    rw [integral_const_mul, integral_finsetSum _ fun a _ => Integrable.of_finite]
    exact congrArg _ (Finset.sum_congr rfl fun a _ =>
      integral_sub Integrable.of_finite Integrable.of_finite)
  have hRHS (ω : (Fin M → Fin N → ℝ) × Ω) :
      ∫ τ : Fin 2 → Fin N → ℤˣ, overlap[N, τ 0, τ 1] * ((N : ℝ)⁻¹ *
        ∑ a, u' patternField[N, τ 0, ω.1 a] * u' patternField[N, τ 1, ω.1 a]) ∂(Measure.pi fun _ =>
          Measure.count.tilted (fun σ => ∑ b, u patternField[N, σ, ω.1 b] + H ω.2 σ)) =
      (N : ℝ)⁻¹ * ∑ a, ∫ τ : Fin 2 → Fin N → ℤˣ, overlap[N, τ 0, τ 1] *
        u' patternField[N, τ 0, ω.1 a] * u' patternField[N, τ 1, ω.1 a] ∂Measure.pi fun _ =>
          Measure.count.tilted (fun σ => ∑ b, u patternField[N, σ, ω.1 b] + H ω.2 σ) := by
    have h (τ : Fin 2 → Fin N → ℤˣ) : overlap[N, τ 0, τ 1] * ((N : ℝ)⁻¹ *
        ∑ a, u' patternField[N, τ 0, ω.1 a] * u' patternField[N, τ 1, ω.1 a]) =
        (N : ℝ)⁻¹ * ∑ a, overlap[N, τ 0, τ 1] * u' patternField[N, τ 0, ω.1 a] *
          u' patternField[N, τ 1, ω.1 a] := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    simp_rw [h]
    rw [integral_const_mul, integral_finsetSum _ fun a _ => Integrable.of_finite]
  have hsum := integral_finsetSum (μ := patternLaw[M, N].prod Q) Finset.univ fun a _ =>
    (hA a).sub (hL a)
  simp only [Pi.sub_apply] at hsum
  rw [integral_congr_ae (ae_of_all _ hLHS), integral_congr_ae (ae_of_all _ hRHS),
    integral_const_mul, integral_const_mul, hsum, integral_finsetSum _ fun a _ => hY a]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  rw [integral_sub (hA a) (hL a), integral_patternField_mul_deriv_eq hN hH hu hu' huB hu'b hu''b a,
    integral_sub (hA a) (hY a)]
  ring

/-- The sampled arrays of Proposition 6.2 of the paper for the patterns `x` and the replicas `σ`:
the two-replica array of the overlaps `R(σᵏ, σᵏ')` and of the empirical covariances
`B_N(σᵏ, σᵏ') = N⁻¹ ∑_a u'(b_a(σᵏ)) u'(b_a(σᵏ'))`, and the one-replica array of the corrections
`C_N(σᵏ) = N⁻¹ ∑_a (u''(b_a(σᵏ)) - b_a(σᵏ) u'(b_a(σᵏ)))`, with `u = f` in the paper. -/
scoped notation "patternArray[" N ", " u' ", " u'' ", " x ", " σ "]" =>
  (((fun k k' => (overlap[N, σ k, σ k'], ((N : ℕ) : ℝ)⁻¹ *
      ∑ a, u' patternField[N, σ k, x a] * u' patternField[N, σ k', x a])),
    fun k => ((N : ℕ) : ℝ)⁻¹ * ∑ a, (u'' patternField[N, σ k, x a] -
      patternField[N, σ k, x a] * u' patternField[N, σ k, x a])) : (ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))

/-- The empirical covariance of two configurations is at most `N⁻¹ M D₁²` in absolute value. -/
private theorem abs_patternCovariance_le {N M : ℕ} {u' : ℝ → ℝ} {D₁ : ℝ}
    (hu'b : ∀ x, |u' x| ≤ D₁) (w₁ w₂ : Fin M → ℝ) :
    |(N : ℝ)⁻¹ * ∑ a, u' (w₁ a) * u' (w₂ a)| ≤ (N : ℝ)⁻¹ * M * (D₁ * D₁) := by
  simpa using Finset.abs_mul_sum_le_mul_card_mul_of_abs_le (c := (N : ℝ)⁻¹) (by positivity)
    Finset.univ (fun a => u' (w₁ a) * u' (w₂ a)) fun a _ => by
      rw [abs_mul]
      exact mul_le_mul (hu'b _) (hu'b _) (abs_nonneg _) ((abs_nonneg _).trans (hu'b 0))

/-- The one-replica observable `C_N(σ) + B_N(σ, σ)` is at most `N⁻¹ M (D₂ + D₃) + N⁻¹ M D₁²` in
absolute value. -/
private theorem abs_patternCorrection_add_le {N M : ℕ} {u' u'' : ℝ → ℝ} {D₁ D₂ D₃ : ℝ}
    (hu'b : ∀ x, |u' x| ≤ D₁) (hu''b : ∀ x, |u'' x| ≤ D₂) (hxu' : ∀ x, |x * u' x| ≤ D₃)
    (w : Fin M → ℝ) :
    |(N : ℝ)⁻¹ * ∑ a, (u'' (w a) - w a * u' (w a)) + (N : ℝ)⁻¹ * ∑ a, u' (w a) * u' (w a)| ≤
      (N : ℝ)⁻¹ * M * (D₂ + D₃) + (N : ℝ)⁻¹ * M * (D₁ * D₁) := by
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_patternCovariance_le hu'b w w))
  simpa using Finset.abs_mul_sum_le_mul_card_mul_of_abs_le (c := (N : ℝ)⁻¹) (by positivity)
    Finset.univ (fun a => u'' (w a) - w a * u' (w a)) fun a _ =>
      (abs_sub _ _).trans (add_le_add (hu''b _) (hxu' _))

/-- The two-replica observable `R₁₂ B_N(σ¹, σ²)` is at most `N⁻¹ M D₁²` in absolute value. -/
private theorem abs_overlap_mul_patternCovariance_le {N M : ℕ} {u' : ℝ → ℝ} {D₁ : ℝ}
    (hu'b : ∀ x, |u' x| ≤ D₁) (x : Fin M → Fin N → ℝ) (σ τ : Fin N → ℤˣ) :
    |overlap[N, σ, τ] * ((N : ℝ)⁻¹ * ∑ a, u' patternField[N, σ, x a] *
      u' patternField[N, τ, x a])| ≤ (N : ℝ)⁻¹ * M * (D₁ * D₁) := by
  rw [abs_mul]
  exact (mul_le_mul (abs_inv_mul_units_dotProduct_le_one (by simp) _ _)
    (abs_patternCovariance_le hu'b _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- The sampled arrays are jointly measurable in the patterns and the replicas. -/
private theorem measurable_patternArray {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ}
    {u' u'' : ℝ → ℝ} (hu'm : Measurable u') (hu''m : Measurable u'') :
    Measurable (uncurry fun (ω : (Fin M → Fin N → ℝ) × Ω) (σ : ℕ → Fin N → ℤˣ) =>
      patternArray[N, u', u'', ω.1, σ]) := by
  fun_prop

/-- **The exact identity behind (6.14), for the law of the sampled arrays.** Let `Λ` be the law of
the arrays `patternArray` of the perceptron with the energy `∑_b u(b_b(σ)) + H(q, σ)` and
infinitely many replicas. Then `𝔼[C₁ + B₁₁] = 𝔼[R₁₂ B₁₂]` under `Λ`: this is
`integral_patternCorrection_add_patternCovariance_eq`, read on the arrays. Besides its
hypotheses, `x u'(x)` is bounded, which holds when `u'` has compact support. -/
theorem integral_patternArray_correction_add_covariance_eq {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {N M : ℕ} (hN : N ≠ 0) {H : Ω → (Fin N → ℤˣ) → ℝ}
    (hH : ∀ σ, Measurable fun q => H q σ) {u u' u'' : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x) (hu' : ∀ x, HasDerivAt u' (u'' x) x) {B D₁ D₂ D₃ : ℝ}
    (huB : ∀ x, u x ≤ B) (hu'b : ∀ x, |u' x| ≤ D₁) (hu''b : ∀ x, |u'' x| ≤ D₂)
    (hxu' : ∀ x, |x * u' x| ≤ D₃) :
    ∫ X, (X.2 0 + (X.1 0 0).2) ∂((patternLaw[M, N].prod Q).bind fun ω =>
      (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin N → ℤˣ =>
        ∑ b, u patternField[N, σ, ω.1 b] + H ω.2 σ).map fun σ =>
          patternArray[N, u', u'', ω.1, σ]) =
      ∫ X, (X.1 0 1).1 * (X.1 0 1).2 ∂((patternLaw[M, N].prod Q).bind fun ω =>
        (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin N → ℤˣ =>
          ∑ b, u patternField[N, σ, ω.1 b] + H ω.2 σ).map fun σ =>
            patternArray[N, u', u'', ω.1, σ]) := by
  have hu'm := (stronglyMeasurable_of_forall_hasDerivAt hu).measurable
  have hu''m := (stronglyMeasurable_of_forall_hasDerivAt hu').measurable
  have huc := continuous_iff_continuousAt.2 fun x => (hu x).continuousAt
  have hG := Measure.count.measurable_tilted (measurable_patternEnergy (M := M) hH huc)
  have hΦ := measurable_patternArray (Ω := Ω) (N := N) (M := M) hu'm hu''m
  rw [Measure.integral_bind_map_infinitePi_comp hG (S := Fin 2) (e := Fin.val) Fin.val_injective
      hΦ (h := fun X : (ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ) => X.2 0 + (X.1 0 0).2)
      (by fun_prop : Measurable _).stronglyMeasurable
      (g := fun ω τ => (N : ℝ)⁻¹ * ∑ a, (u'' patternField[N, τ 0, ω.1 a] -
          patternField[N, τ 0, ω.1 a] * u' patternField[N, τ 0, ω.1 a]) +
        (N : ℝ)⁻¹ * ∑ a, u' patternField[N, τ 0, ω.1 a] * u' patternField[N, τ 0, ω.1 a])
      (by fun_prop : Measurable _).stronglyMeasurable (fun _ _ => rfl)
      fun ω τ => abs_patternCorrection_add_le hu'b hu''b hxu' _,
    Measure.integral_bind_map_infinitePi_comp hG (S := Fin 2) (e := Fin.val) Fin.val_injective
      hΦ (h := fun X : (ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ) => (X.1 0 1).1 * (X.1 0 1).2)
      (by fun_prop : Measurable _).stronglyMeasurable
      (g := fun ω τ => overlap[N, τ 0, τ 1] * ((N : ℝ)⁻¹ *
        ∑ a, u' patternField[N, τ 0, ω.1 a] * u' patternField[N, τ 1, ω.1 a]))
      (by fun_prop : Measurable _).stronglyMeasurable (fun _ _ => rfl)
      fun ω τ => abs_overlap_mul_patternCovariance_le hu'b _ _ _,
    ← integral_patternCorrection_add_patternCovariance_eq hN hH hu hu' huB hu'b hu''b]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  exact integral_comp_eval (X := fun _ : Fin 2 => Fin N → ℤˣ) (μ := fun _ => _) (i := 0)
    (f := fun σ : Fin N → ℤˣ => (N : ℝ)⁻¹ * ∑ a, (u'' patternField[N, σ, ω.1 a] -
          patternField[N, σ, ω.1 a] * u' patternField[N, σ, ω.1 a]) +
        (N : ℝ)⁻¹ * ∑ a, u' patternField[N, σ, ω.1 a] * u' patternField[N, σ, ω.1 a])
    (by fun_prop : Measurable _).aestronglyMeasurable

/-- **The identity behind (6.14) in the array limit.** Along a filter, let `Λ i` be the laws of the
sampled arrays of perceptrons with `N i` spins and `M i` patterns, with `M i / N i` eventually
bounded, and let `Λ i → Λ'` weakly. Then `𝔼[C₁ + B₁₁] = 𝔼[R₁₂ B₁₂]` under `Λ'`. This is the
hypothesis on `C + B_d` of `ProbabilityTheory.ae_eq_of_moments_and_add_eq_integral`. -/
theorem integral_patternArray_correction_add_covariance_eq_of_tendsto {ι : Type*}
    {l : Filter ι} [l.NeBot] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {Q : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (Q i)] {N M : ι → ℕ} (hN : ∀ᶠ i in l, N i ≠ 0)
    {H : ∀ i, Ω i → (Fin (N i) → ℤˣ) → ℝ} (hH : ∀ i σ, Measurable fun q => H i q σ)
    {u u' u'' : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (u' x) x) (hu' : ∀ x, HasDerivAt u' (u'' x) x)
    {B D₁ D₂ D₃ : ℝ} (huB : ∀ x, u x ≤ B) (hu'b : ∀ x, |u' x| ≤ D₁) (hu''b : ∀ x, |u'' x| ≤ D₂)
    (hxu' : ∀ x, |x * u' x| ≤ D₃) {A : ℝ} (hMN : ∀ᶠ i in l, (M i : ℝ) / N i ≤ A)
    {Λ : ι → ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}
    {Λ' : ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}
    (hΛ : ∀ i, (Λ i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
      (patternLaw[M i, N i].prod (Q i)).bind fun ω =>
        (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
          ∑ b, u patternField[N i, σ, ω.1 b] + H i ω.2 σ).map fun σ =>
            patternArray[N i, u', u'', ω.1, σ])
    (hlim : Tendsto Λ l (𝓝 Λ')) :
    ∫ X, (X.2 0 + (X.1 0 0).2) ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
      ∫ X, (X.1 0 1).1 * (X.1 0 1).2 ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) := by
  have hu'm := (stronglyMeasurable_of_forall_hasDerivAt hu).measurable
  have hu''m := (stronglyMeasurable_of_forall_hasDerivAt hu').measurable
  have huc := continuous_iff_continuousAt.2 fun x => (hu x).continuousAt
  have hD₁ : 0 ≤ D₁ * D₁ := mul_self_nonneg _
  have hD₂₃ : 0 ≤ D₂ + D₃ := add_nonneg ((abs_nonneg _).trans (hu''b 0))
    ((abs_nonneg _).trans (hxu' 0))
  -- `N⁻¹ M c ≤ A c` for `c ≥ 0`, eventually
  have hle {c : ℝ} (hc : 0 ≤ c) : ∀ᶠ i in l, ((N i : ℝ))⁻¹ * M i * c ≤ A * c :=
    hMN.mono fun i hi => mul_le_mul_of_nonneg_right (by rwa [inv_mul_eq_div]) hc
  -- almost sure bounds of the two observables under `Λ i`, from bounds at every sample
  have hae (i : ι) {g : (ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ) → ℝ} (hg : Continuous g) {K : ℝ}
      (hK : ∀ (ω : (Fin (M i) → Fin (N i) → ℝ) × Ω i) (σ : ℕ → Fin (N i) → ℤˣ),
        |g patternArray[N i, u', u'', ω.1, σ]| ≤ K) :
      ∀ᵐ X ∂(Λ i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))), |g X| ≤ K := by
    rw [hΛ i]
    exact (Measure.ae_bind_map_iff
      (Measure.measurable_infinitePi_const (Measure.count.measurable_tilted
        (measurable_patternEnergy (M := M i) (hH i) huc)))
      (measurable_patternArray hu'm hu''m) (measurableSet_le hg.abs.measurable
        measurable_const)).2 (.of_forall fun ω => .of_forall (hK ω))
  refine ProbabilityMeasure.integral_eq_of_tendsto_integral_sub hlim (by fun_prop) (by fun_prop)
    ((hle hD₂₃).and (hle hD₁) |>.mono fun i hi => (hae i (by fun_prop) fun ω σ =>
      abs_patternCorrection_add_le hu'b hu''b hxu' _).mono fun X hX =>
        hX.trans (add_le_add hi.1 hi.2))
    ((hle hD₁).mono fun i hi => (hae i (by fun_prop) fun ω σ =>
      abs_overlap_mul_patternCovariance_le hu'b _ _ _).mono fun X hX => hX.trans hi) ?_
  refine tendsto_const_nhds.congr' (hN.mono fun i hNi => ?_)
  dsimp only
  rw [hΛ i, integral_patternArray_correction_add_covariance_eq hNi (hH i) hu hu' huB hu'b
    hu''b hxu', sub_self]

end SpinGlasses

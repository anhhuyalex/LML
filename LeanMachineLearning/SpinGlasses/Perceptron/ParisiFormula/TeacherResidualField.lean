/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.IndependentLinearForms
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.TypedGaussianField
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherLabels
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFreeEnergy
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSnoc
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.PiMulVec
import LeanMachineLearning.SpinGlasses.Basic

/-!
# The part of the pattern fields that is independent of the teacher

Let `R(σ)` be the overlap of the configuration `σ` with the teacher `τ`. For a Gaussian pattern `y`,
the field of `σ` is `R(σ) z + √(1 - R(σ)²) g(σ)`, where `z` is the field of the teacher and `g` is
a centered Gaussian field that is independent of `z`. The covariance of `g(σ)` and `g(σ')` is

`(R(σ, σ') - R(σ) R(σ')) / (√(1 - R(σ)²) √(1 - R(σ')²))`.

So `g(σ)` has the variance `1` for every `σ` with `|R(σ)| < 1`, and not only for the configurations
with one fixed value of the overlap. With the label noise and `z` as the type, the patterns are a
Gaussian field with an independent random type.

## Main results

* `SpinGlasses.residualField_dotProduct`: the covariance of `g`.
* `SpinGlasses.sqrt_mul_residualField`: the decomposition of the field of `σ`.
* `SpinGlasses.isTypedGaussianField_residualField`: the field `g` with the independent type.
* `SpinGlasses.tendsto_residual_covariance_sub`: the covariance is asymptotically a function of the
  overlap, if the overlap with the teacher converges in probability.
* `SpinGlasses.sqrt_mul_residualField_snoc`: one more spin rotates the field `g`.
* `SpinGlasses.residualField_snoc`: the angle of this rotation, as a function of the overlap with
  the teacher and of the new spin.
* `SpinGlasses.exists_measurePreserving_residualField_snoc`: the new Gaussian variable in the
  rotation is independent of the old fields. The version for all patterns with their types is
  `SpinGlasses.exists_measurePreserving_typed_residualField_snoc`.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, treats patterns without a teacher.
  The decomposition is not in that paper.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

/-- The part of the field of `σ` that is orthogonal to the field of the teacher `τ`, with the
variance `1`, if the overlap of `σ` and `τ` is `s`. -/
scoped notation "residualField[" N ", " τ ", " s ", " σ ", " y "]" =>
  ((√(1 - s ^ 2))⁻¹ • ((fun i : Fin N => (√((N : ℕ) : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)) -
    s • fun i => (√((N : ℕ) : ℝ))⁻¹ * ((τ i : ℤ) : ℝ))) ⬝ᵥ y

variable {N : ℕ}

/-- The covariance of the residual fields of two configurations with the overlaps `s` and `s'` with
the teacher. -/
theorem residualField_dotProduct (hN : N ≠ 0) {τ σ σ' : Fin N → ℤˣ} {s s' : ℝ}
    (hσ : overlap[N, τ, σ] = s) (hσ' : overlap[N, τ, σ'] = s') :
    residualField[N, τ, s, σ, (√(1 - s' ^ 2))⁻¹ • ((fun i : Fin N => (√(N : ℝ))⁻¹ *
      ((σ' i : ℤ) : ℝ)) - s' • fun i => (√(N : ℝ))⁻¹ * ((τ i : ℤ) : ℝ))] =
      (overlap[N, σ, σ'] - s * s') / (√(1 - s ^ 2) * √(1 - s' ^ 2)) := by
  have hself : overlap[N, τ, τ] = 1 := inv_mul_units_dotProduct_self (by simp) (by positivity) τ
  have h1 : overlap[N, σ, τ] = s := by rw [dotProduct_comm, hσ]
  simp only [smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub,
    patternField_inv_sqrt_mul, h1, hσ', hself, smul_eq_mul]
  rw [div_eq_mul_inv, mul_inv]
  ring

/-- **The decomposition of the field of `σ`** in the energy `resampledEnergy`: it is
`s z + √(1 - s²) g(σ)`, where `s` is the overlap with the teacher. -/
theorem sqrt_mul_residualField {s : ℝ} (hs : s ^ 2 < 1) (τ σ : Fin N → ℤˣ) (y : Fin N → ℝ) :
    √(1 - s ^ 2) * residualField[N, τ, s, σ, y] =
      patternField[N, σ, y] - s * patternField[N, τ, y] := by
  have hne : √(1 - s ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  simp only [smul_dotProduct, sub_dotProduct, smul_eq_mul, mul_inv_cancel_left₀ hne]

variable {Θ S : Type*} [MeasurableSpace Θ]

/-- **The residual fields are a Gaussian field with an independent type.** The type is any random
variable that is independent of the pattern `y`. In the application it is the pair of the label
noise and the field of the teacher. -/
theorem isTypedGaussianField_residualField (hN : N ≠ 0) (τ : Fin N → ℤˣ) (ν : Measure Θ)
    [IsProbabilityMeasure ν] (spin : S → Fin N → ℤˣ) :
    IsTypedGaussianField typedPatternLaw[ν, N] ν Prod.fst
      (fun x y => residualField[N, τ, overlap[N, τ, spin x], spin x, y.2])
      fun x x' => (overlap[N, spin x, spin x'] - overlap[N, τ, spin x] * overlap[N, τ, spin x']) /
        (√(1 - overlap[N, τ, spin x] ^ 2) * √(1 - overlap[N, τ, spin x'] ^ 2)) :=
  isTypedGaussianField_prod
    (g := fun x y => residualField[N, τ, overlap[N, τ, spin x], spin x, y]) (fun x => by fun_prop)
    (isGaussianProcess_dotProduct_pi_gaussianReal _)
    (fun x => integral_dotProduct_pi_gaussianReal _) fun x x' =>
      (integral_dotProduct_mul_dotProduct_pi_gaussianReal _ _).trans
        (residualField_dotProduct hN rfl rfl)

/-- The residual field has the variance `1` for every configuration that is not `τ` or `-τ`. -/
theorem residual_covariance_self (hN : N ≠ 0) {s : ℝ} (hs : s ^ 2 < 1) (σ : Fin N → ℤˣ) :
    (overlap[N, σ, σ] - s * s) / (√(1 - s ^ 2) * √(1 - s ^ 2)) = 1 := by
  rw [inv_mul_units_dotProduct_self (by simp) (Nat.cast_ne_zero.2 hN),
    Real.mul_self_sqrt (by linarith), ← sq, div_self (by linarith)]

/-- **The covariance of the residual fields is asymptotically a function of the overlap** if the
overlaps `a` and `b` with the teacher converge to a number `m` with `|m| < 1`. The overlap `r` of
the two configurations need not converge. The limit is along any filter. In the application this is
convergence in probability for samples from the Gibbs measures. -/
theorem tendsto_residual_covariance_sub {X : Type*} {L : Filter X} {r a b : X → ℝ} {m C : ℝ}
    (hm : m ^ 2 < 1) (hr : ∀ᶠ x in L, |r x| ≤ C) (ha : Tendsto a L (𝓝 m))
    (hb : Tendsto b L (𝓝 m)) :
    Tendsto (fun x => (r x - a x * b x) / (√(1 - a x ^ 2) * √(1 - b x ^ 2)) -
      (r x - m ^ 2) / (1 - m ^ 2)) L (𝓝 0) := by
  have hd : 0 < 1 - m ^ 2 := by linarith
  have h1 : Tendsto (fun x => √(1 - a x ^ 2) * √(1 - b x ^ 2)) L (𝓝 (1 - m ^ 2)) := by
    simpa only [Real.mul_self_sqrt hd.le] using
      ((ha.pow 2).const_sub 1).sqrt.mul ((hb.pow 2).const_sub 1).sqrt
  have h0 : Tendsto (fun x => a x * b x) L (𝓝 (m ^ 2)) := by simpa only [sq] using ha.mul hb
  have h2 : Tendsto (fun x => (√(1 - a x ^ 2) * √(1 - b x ^ 2))⁻¹ - (1 - m ^ 2)⁻¹) L (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.2 (h1.inv₀ hd.ne')
  have h3 : Tendsto (fun x => a x * b x / (√(1 - a x ^ 2) * √(1 - b x ^ 2)) -
      m ^ 2 / (1 - m ^ 2)) L (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.2 (h0.div h1 hd.ne')
  have h4 := (h2.zero_mul_isBoundedUnder_le ⟨C, Filter.eventually_map.2 hr⟩).sub h3
  rw [sub_zero] at h4
  exact h4.congr fun x => by ring

/-! ### One more spin -/

/-- The field after one more spin `z`, without angles. -/
private theorem patternField_snoc_eq_sqrt_mul (hN : N ≠ 0) (σ : Fin N → ℤˣ) (z : ℤˣ)
    (x : Fin (N + 1) → ℝ) :
    patternField[N + 1, Fin.snoc (α := fun _ => ℤˣ) σ z, x] =
      √(N / (N + 1)) * (patternField[N, σ, fun i => x i.castSucc] +
        ((z : ℤ) : ℝ) * x (Fin.last N) / √N) := by
  have h2 : √(N : ℝ) ≠ 0 := by positivity
  have h3 : √((N : ℝ) + 1) ≠ 0 := by positivity
  rw [Real.sqrt_div N.cast_nonneg, Nat.cast_add_one]
  simp only [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, mul_add,
    Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by field_simp
  · field_simp

/-- **One more spin rotates the residual field.** Let `σ` have the overlap `s` with `τ`, and let `z`
and `z₀` be the new spins of `σ` and of the teacher. The new overlap is
`s' = (N s + z z₀) / (N + 1)`, and the new field `g'` satisfies
`√(1 - s'²) g' = √(N / (N + 1)) (√(1 - s²) g + (z z₀ - s) / √(N + 1) · ξ)`. Here
`ξ = √(N / (N + 1)) z₀ y_{N + 1} - (N + 1)^{-1/2} N^{-1/2} τ · y` does not depend on `σ` and `z`. It
is a standard Gaussian variable that is independent of all the fields `g`. -/
theorem sqrt_mul_residualField_snoc (hN : N ≠ 0) {τ σ : Fin N → ℤˣ} (z₀ z : ℤˣ) {s s' : ℝ}
    (hs : s ^ 2 < 1) (hs' : s' ^ 2 < 1)
    (hss : (N + 1) * s' = N * s + ((z : ℤ) : ℝ) * ((z₀ : ℤ) : ℝ)) (x : Fin (N + 1) → ℝ) :
    √(1 - s' ^ 2) * residualField[N + 1, (Fin.snoc (α := fun _ => ℤˣ) τ z₀), s',
        (Fin.snoc (α := fun _ => ℤˣ) σ z), x] =
      √(N / (N + 1)) * (√(1 - s ^ 2) * residualField[N, τ, s, σ, fun i => x i.castSucc] +
        (((z : ℤ) : ℝ) * ((z₀ : ℤ) : ℝ) - s) / √(N + 1) * (√(N / (N + 1)) * ((z₀ : ℤ) : ℝ) *
          x (Fin.last N) - (√(N + 1))⁻¹ * patternField[N, τ, fun i => x i.castSucc])) := by
  have h2 : √(N : ℝ) ≠ 0 := by positivity
  have h3 : √((N : ℝ) + 1) ≠ 0 := by positivity
  have h4 : √(N : ℝ) ^ 2 = N := Real.sq_sqrt N.cast_nonneg
  have h5 : √((N : ℝ) + 1) ^ 2 = N + 1 := Real.sq_sqrt (by positivity)
  have hz : ((z₀ : ℤ) : ℝ) * ((z₀ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or z₀ with h | h <;> simp [h]
  have hs1 : s' = (N * s + ((z : ℤ) : ℝ) * ((z₀ : ℤ) : ℝ)) / (N + 1) := by
    rw [← hss]; field_simp
  rw [sqrt_mul_residualField hs', sqrt_mul_residualField hs, patternField_snoc_eq_sqrt_mul hN,
    patternField_snoc_eq_sqrt_mul hN]
  generalize patternField[N, σ, fun i => x i.castSucc] = a
  generalize patternField[N, τ, fun i => x i.castSucc] = b
  generalize x (Fin.last N) = w
  generalize ((z : ℤ) : ℝ) = e at *
  generalize ((z₀ : ℤ) : ℝ) = e₀ at *
  rw [mul_left_comm s', ← mul_sub]
  congr 1
  rw [Real.sqrt_div N.cast_nonneg, hs1]
  have h6 : ((N : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  rw [h5]
  linear_combination -(w * (N + 1) ^ 2 * e) * hz - w * (N + 1) * (e * e₀ ^ 2 - s * e₀) * h4

/-- The variance of the field that is orthogonal to the teacher, after one more spin. Here `s` is
the old overlap with the teacher, `s'` is the new one, and `e = ±1` is the product of the new
spins. -/
theorem one_sub_sq_overlap_snoc {n s s' e : ℝ} (hn : 0 < n) (hs : s ^ 2 < 1) (he : e ^ 2 = 1)
    (hss : (n + 1) * s' = n * s + e) :
    1 - s' ^ 2 = n / (n + 1) * (1 - s ^ 2) *
      (1 + ((1 - e * s) / (√(n + 1) * √(1 - s ^ 2))) ^ 2) := by
  have h1 : 0 < 1 - s ^ 2 := by linarith
  have h2 : 0 < n + 1 := by linarith
  have hs1 : s' = (n * s + e) / (n + 1) := by rw [← hss]; field_simp
  simp only [div_pow, mul_pow, Real.sq_sqrt h2.le, Real.sq_sqrt h1.le, hs1]
  field_simp
  linear_combination (-(n + 1) - n * s ^ 2 + n) * he

/-- **The residual field after one more spin is a rotation** by the angle `arctan w` with
`w = (1 - e s) / √((N + 1) (1 - s²))`. Here `s` is the overlap of `σ` with the teacher `τ`, and
`e = z z₀` is the product of the new spins. The angle depends on `σ` and on `z`, and it is positive.
The new Gaussian variable is the one of `sqrt_mul_residualField_snoc`, multiplied by `e`. -/
theorem residualField_snoc (hN : N ≠ 0) {τ σ : Fin N → ℤˣ} (z₀ z : ℤˣ) {s s' w : ℝ}
    (hs : s ^ 2 < 1) (hss : (N + 1) * s' = N * s + ((z : ℤ) : ℝ) * ((z₀ : ℤ) : ℝ))
    (hw : w = (1 - ((z : ℤ) : ℝ) * ((z₀ : ℤ) : ℝ) * s) / (√(N + 1) * √(1 - s ^ 2)))
    (x : Fin (N + 1) → ℝ) :
    residualField[N + 1, (Fin.snoc (α := fun _ => ℤˣ) τ z₀), s',
        (Fin.snoc (α := fun _ => ℤˣ) σ z), x] =
      Real.cos (Real.arctan w) * residualField[N, τ, s, σ, fun i => x i.castSucc] +
        Real.sin (Real.arctan w) * (((z : ℤ) : ℝ) * ((z₀ : ℤ) : ℝ) *
          (√(N / (N + 1)) * ((z₀ : ℤ) : ℝ) * x (Fin.last N) -
            (√(N + 1))⁻¹ * patternField[N, τ, fun i => x i.castSucc])) := by
  have hn : (0 : ℝ) < N := by positivity
  have hsq (z : ℤˣ) : ((z : ℤ) : ℝ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or z with h | h <;> simp [h]
  have he : (((z : ℤ) : ℝ) * ((z₀ : ℤ) : ℝ)) ^ 2 = 1 := by rw [mul_pow, hsq, hsq, one_mul]
  have hd : 0 < √(1 - s ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hk : 0 < √((N : ℝ) / (N + 1)) := by positivity
  have hv := one_sub_sq_overlap_snoc hn hs he hss
  rw [← hw] at hv
  have h1 : 0 < √(1 + w ^ 2) := by positivity
  have hs' : s' ^ 2 < 1 := by
    have : 0 < (N : ℝ) / (N + 1) * (1 - s ^ 2) * (1 + w ^ 2) :=
      mul_pos (mul_pos (by positivity) (by linarith)) (by positivity)
    linarith
  have hr : √(1 - s' ^ 2) = √((N : ℝ) / (N + 1)) * √(1 - s ^ 2) * √(1 + w ^ 2) := by
    rw [hv, Real.sqrt_mul (mul_nonneg (by positivity) (by linarith)),
      Real.sqrt_mul (by positivity)]
  have hwd : (((z : ℤ) : ℝ) * ((z₀ : ℤ) : ℝ) - s) / √(N + 1) =
      √(1 - s ^ 2) * (w * (((z : ℤ) : ℝ) * ((z₀ : ℤ) : ℝ))) := by
    rw [hw]
    field_simp
    linear_combination s * he
  have key := sqrt_mul_residualField_snoc hN (τ := τ) (σ := σ) z₀ z hs hs' hss x
  rw [hwd] at key
  refine mul_left_cancel₀ (Real.sqrt_pos.2 (sub_pos.2 hs')).ne' (key.trans ?_)
  rw [hr, Real.cos_arctan, Real.sin_arctan]
  field_simp

/-- **The law of the residual fields after one more spin.** Let `x` be a standard Gaussian vector in
`ℝ^N` and `t` an independent standard Gaussian variable. There is a standard Gaussian vector
`T (x, t)` in `ℝ^(N + 1)` whose residual fields, for all configurations with one more spin, are the
rotations of the residual fields of `x` with the new variable `t`. -/
theorem exists_measurePreserving_residualField_snoc (hN : N ≠ 0) (τ : Fin N → ℤˣ) (z₀ : ℤˣ) :
    ∃ T : (Fin N → ℝ) × ℝ → Fin (N + 1) → ℝ,
      MeasurePreserving T ((Measure.pi fun _ => gaussianReal 0 1).prod (gaussianReal 0 1))
        (Measure.pi fun _ => gaussianReal 0 1) ∧
      ∀ p (σ : Fin N → ℤˣ) (z : ℤˣ) (s s' w : ℝ), overlap[N, τ, σ] = s → s ^ 2 < 1 →
        (N + 1) * s' = N * s + ((z : ℤ) : ℝ) * ((z₀ : ℤ) : ℝ) →
        w = (1 - ((z : ℤ) : ℝ) * ((z₀ : ℤ) : ℝ) * s) / (√(N + 1) * √(1 - s ^ 2)) →
        residualField[N + 1, (Fin.snoc (α := fun _ => ℤˣ) τ z₀), s',
            (Fin.snoc (α := fun _ => ℤˣ) σ z), T p] =
          Real.cos (Real.arctan w) * residualField[N, τ, s, σ, p.1] +
            Real.sin (Real.arctan w) * (((z : ℤ) : ℝ) * ((z₀ : ℤ) : ℝ) * p.2) := by
  have hn : (0 : ℝ) < N := by positivity
  have hz : ((z₀ : ℤ) : ℝ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or z₀ with h | h <;> simp [h]
  have hself : overlap[N, τ, τ] = 1 := inv_mul_units_dotProduct_self (by simp) (by positivity) τ
  set e : Fin N → ℝ := fun i => (√(N : ℝ))⁻¹ * ((τ i : ℤ) : ℝ) with he
  have he1 : e ⬝ᵥ e = 1 := (patternField_inv_sqrt_mul τ τ).trans hself
  -- the rotation of the field of the teacher
  set c := √((N : ℝ) / (N + 1))
  set d := (√((N : ℝ) + 1))⁻¹
  have hcd : c ^ 2 + (-d) ^ 2 = 1 := by
    rw [neg_sq, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
  have hs : MeasurePreserving (((z₀ : ℤ) : ℝ) * ·) (gaussianReal 0 1) (gaussianReal 0 1) := by
    rcases Int.units_eq_one_or z₀ with h | h
    · simp only [h, Units.val_one, Int.cast_one, one_mul]
      exact .id _
    · simpa [h] using Measure.measurePreserving_neg (gaussianReal 0 1)
  refine ⟨_, (measurePreserving_finSuccProd (gaussianReal 0 1) N).symm.comp
    (measurePreserving_add_smul_prod he1 (((MeasurePreserving.id _).prod hs).comp
      (IsGaussian.measurePreserving_rotation (μ := gaussianReal 0 1) (by simp) hcd))),
    fun p σ z s s' w hσ hs1 hss hw => ?_⟩
  have hσe : (fun i => (√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)) ⬝ᵥ e = s := by
    rw [he, patternField_inv_sqrt_mul, dotProduct_comm, hσ]
  rw [residualField_snoc hN z₀ z hs1 hss hw]
  simp only [Function.comp_apply, Prod.map_apply, id_eq, MeasurableEquiv.finSuccProd_symm_apply,
    Fin.snoc_castSucc, Fin.snoc_last, ← he]
  congr 2
  · simp only [smul_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_smul, hσe, he1,
      smul_eq_mul]
    ring
  · congr 1
    simp only [dotProduct_add, dotProduct_smul, he1, smul_eq_mul]
    linear_combination (c * (d * (e ⬝ᵥ p.1) + c * p.2)) * hz + p.2 * hcd

/-- **The residual fields of all patterns after one more spin.** The patterns have independent types
with the law `ν`. The types do not change, and the new Gaussian variables `t` are independent of the
types and of the old patterns. -/
theorem exists_measurePreserving_typed_residualField_snoc (hN : N ≠ 0) (τ : Fin N → ℤˣ) (z₀ : ℤˣ)
    (ν : Measure Θ) [IsProbabilityMeasure ν] (M : ℕ) :
    ∃ T : (Fin M → Θ × (Fin N → ℝ)) × (Fin M → ℝ) → Fin M → Θ × (Fin (N + 1) → ℝ),
      MeasurePreserving T ((Measure.pi fun _ => typedPatternLaw[ν, N]).prod
        (Measure.pi fun _ => gaussianReal 0 1)) (Measure.pi fun _ => typedPatternLaw[ν, N + 1]) ∧
      ∀ p a, (T p a).1 = (p.1 a).1 ∧
        ∀ (σ : Fin N → ℤˣ) (z : ℤˣ) (s s' w : ℝ), overlap[N, τ, σ] = s → s ^ 2 < 1 →
          (N + 1) * s' = N * s + ((z : ℤ) : ℝ) * ((z₀ : ℤ) : ℝ) →
          w = (1 - ((z : ℤ) : ℝ) * ((z₀ : ℤ) : ℝ) * s) / (√(N + 1) * √(1 - s ^ 2)) →
          residualField[N + 1, (Fin.snoc (α := fun _ => ℤˣ) τ z₀), s',
              (Fin.snoc (α := fun _ => ℤˣ) σ z), (T p a).2] =
            Real.cos (Real.arctan w) * residualField[N, τ, s, σ, (p.1 a).2] +
              Real.sin (Real.arctan w) * (((z : ℤ) : ℝ) * ((z₀ : ℤ) : ℝ) * p.2 a) := by
  obtain ⟨T, hT, h⟩ := exists_measurePreserving_residualField_snoc hN τ z₀
  have h1 := (measurePreserving_pi (fun _ : Fin M => typedPatternLaw[ν, N].prod (gaussianReal 0 1))
    (fun _ : Fin M => typedPatternLaw[ν, N + 1]) fun _ =>
      ((MeasurePreserving.id ν).prod hT).comp (measurePreserving_prodAssoc _ _ _)).comp
        (measurePreserving_arrowProdEquivProdArrow (Θ × (Fin N → ℝ)) ℝ (Fin M)
          (fun _ => typedPatternLaw[ν, N]) fun _ => gaussianReal 0 1).symm
  exact ⟨_, h1, fun p a => ⟨rfl, fun σ z s s' w hσ hs hss hw =>
    h ((p.1 a).2, p.2 a) σ z s s' w hσ hs hss hw⟩⟩

/-- **The distance of the overlap to `±1` in units of spins does not decrease** when a spin is
added. So the sets `{σ | κ ≤ N (1 - |R(σ)|)}`, for a fixed number `κ`, contain with `σ` every
configuration that has one more spin. -/
theorem mul_one_sub_abs_overlap_le_snoc {n s s' e : ℝ} (hn : 0 ≤ n) (he : e ^ 2 = 1)
    (hss : (n + 1) * s' = n * s + e) : n * (1 - |s|) ≤ (n + 1) * (1 - |s'|) := by
  have h1 : |e| = 1 := by rw [← sq_eq_sq₀ (abs_nonneg e) one_pos.le, sq_abs, he, one_pow]
  have h2 : (n + 1) * |s'| ≤ n * |s| + 1 := by
    rw [← abs_of_nonneg (by linarith : 0 ≤ n + 1), ← abs_mul, hss, ← h1]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hn])
  linarith

/-- The angles of the rotation in `residualField_snoc` are of the order `N^{-1/2}`, uniformly for
the overlaps with `|s| ≤ ρ < 1`. -/
theorem sq_rotation_slope_le {n s e ρ : ℝ} (hn : 0 < n) (he : e ^ 2 = 1) (hs : |s| ≤ ρ)
    (hρ : ρ < 1) : ((1 - e * s) / (√(n + 1) * √(1 - s ^ 2))) ^ 2 ≤ 2 / ((1 - ρ) * n) := by
  have h1 : |e| = 1 := by rw [← sq_eq_sq₀ (abs_nonneg e) one_pos.le, sq_abs, he, one_pow]
  have h2 : |e * s| = |s| := by rw [abs_mul, h1, one_mul]
  have h3 := abs_le.1 h2.le
  have h4 : 1 - s ^ 2 = (1 - e * s) * (1 + e * s) := by linear_combination s ^ 2 * he
  have h5 : 0 < 1 - e * s := by linarith
  have h6 : 1 - ρ ≤ 1 + e * s := by linarith
  have h7 : 0 < 1 - ρ := by linarith
  have h8 : 0 < 1 + e * s := h7.trans_le h6
  rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)]
  rw [h4, Real.sq_sqrt (by positivity)]
  rw [show (1 - e * s) ^ 2 / ((n + 1) * ((1 - e * s) * (1 + e * s))) =
    (1 - e * s) / ((n + 1) * (1 + e * s)) by field_simp]
  refine div_le_div₀ (by norm_num) (by linarith) (by positivity) ?_
  rw [mul_comm (1 - ρ)]
  exact mul_le_mul (by linarith) h6 h7.le (by linarith)

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedProdRight
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEquivariance
import LeanMachineLearning.ForMathlib.Probability.Gibbs.RidgeDisorder
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Matrix.GaussianMatrixNormMoment
import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.GaussianConcaveTilt
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.OverlapNotation
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.Convexity
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ExpMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.ExpSq
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.StdGaussianRadial
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Concentration of the overlaps for random constraints and on the interpolation path

The Gibbs measure has the energy
`∑ k, u k (p N^{-1/2} (g A x) k + (C x) k + β v k) + h ⟨g₀, A x⟩ - q x` on a Euclidean space, where
`σ = A x` are the spins, `g, v, g₀` are independent standard Gaussian disorder, the potentials
`u k` are nonpositive and concave with a bounded Lipschitz derivative, and `q` is a strongly convex
confinement. The self-overlap `‖σ‖² / N` and the overlap `⟨σ¹, σ²⟩ / N` have fluctuations of order
`1 / N` around their means over the disorder and the Gibbs measure
(`exists_integral_constraint_overlaps_sub_sq_le`). The proof is the general theorem
`ProbabilityTheory.integral_integral_ridge_sub_sq_le` on random log-concave measures and a bound for
the third moment of the squared operator norm of the Gaussian matrix.

There are two special cases.

* The Shcherbina--Tirozzi model: `A = id`, `C = 0`, `p = 1`, `β = 0`, `q = κ ‖·‖²`
  (`exists_integral_shcherbinaTirozzi_overlaps_sub_sq_le`).
* The interpolation path. Each constraint has a further Gaussian variable `ξ k` which is integrated
  in the partition function. The vector `(σ, ξ)` has a log-concave law, because the Gaussian weight
  of `ξ` is a part of the confinement. The overlaps are functions of the first part `σ`
  (`exists_integral_path_overlaps_sub_sq_le`, and with the parameters of the path
  `exists_integral_path_overlaps_sub_sq_le_of_time`).

The constants are chosen before the size and before the coefficients `p`, `β`, `γ` of the three
Gaussian parts of a constraint. No derivative in these coefficients is used, so the bounds on the
path are uniform up to its ends.
-/

public section

open MeasureTheory ProbabilityTheory Module Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator SpinGlasses.ConstraintOverlaps
  SpinGlasses.DisorderNotation

namespace SpinGlasses

variable {N M : ℕ}

/-- The disorder as one Euclidean vector: the matrix of the constraints, one additional Gaussian
variable of each constraint, and the external field. -/
local notation "Vec[" N ", " M "]" => EuclideanSpace ℝ ((Fin M × Fin N) ⊕ (Fin M ⊕ Fin N))

/-- The three parts of the vector of the disorder. -/
local notation "parts[" ω "]" => (fun k i => WithLp.ofLp ω (Sum.inl (k, i)),
  fun k => WithLp.ofLp ω (Sum.inr (Sum.inl k)), fun i => WithLp.ofLp ω (Sum.inr (Sum.inr i)))

/-- A standard Gaussian vector gives the three independent parts of the disorder. -/
private theorem exists_measurePreserving_parts (N M : ℕ) :
    ∃ e : Vec[N, M] ≃ᵐ (Fin M → Fin N → ℝ) × (Fin M → ℝ) × (Fin N → ℝ),
      (∀ ω, e ω = parts[ω]) ∧ MeasurePreserving e (stdGaussian Vec[N, M]) pathLaw[N, M] := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 _).symm (stdGaussian Vec[N, M])
      (Measure.pi fun _ => gaussianReal 0 1) :=
    TauCeti.Probability.measurePreserving_ofLp_stdGaussian
  have h2 := measurePreserving_sumPiEquivProdPi
    (X := fun _ : (Fin M × Fin N) ⊕ (Fin M ⊕ Fin N) => ℝ) fun _ => gaussianReal 0 1
  have h3 := (measurePreserving_curry_symm (X := ℝ)
    (fun (_ : Fin M) (_ : Fin N) => gaussianReal 0 1)).symm
    (MeasurableEquiv.curry (Fin M) (Fin N) ℝ).symm
  have h4 := measurePreserving_sumPiEquivProdPi (X := fun _ : Fin M ⊕ Fin N => ℝ)
    fun _ => gaussianReal 0 1
  exact ⟨((MeasurableEquiv.toLp 2 _).symm.trans (MeasurableEquiv.sumPiEquivProdPi _)).trans
    ((MeasurableEquiv.curry (Fin M) (Fin N) ℝ).prodCongr (MeasurableEquiv.sumPiEquivProdPi _)),
    fun ω => rfl, (h3.prod h4).comp (h2.comp h1)⟩

/-- The third moment of a normalized sum of squares. -/
private theorem integral_sum_sq_div_pow_three_le (hN : 0 < N) {n : ℕ} (hn : n ≤ 10 * N) :
    Integrable (fun x : Fin n → ℝ => ((N : ℝ)⁻¹ * ∑ i, x i ^ 2) ^ 3)
        (Measure.pi fun _ => gaussianReal 0 1) ∧
      ∫ x : Fin n → ℝ, ((N : ℝ)⁻¹ * ∑ i, x i ^ 2) ^ 3 ∂(Measure.pi fun _ => gaussianReal 0 1) ≤
        2 ^ 36 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith only [hN1]
  have hn' : (n : ℝ) ≤ 10 * N := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := integrable_exp_mul_sum_sq_pi_gaussianReal_and_le (ι := Fin n)
    (t := 1 / 4) (by norm_num) le_rfl
  obtain ⟨h3, h4⟩ := integral_pow_le_of_integral_exp_le
    (.of_forall fun x => mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _))
    h1 h2 3
  have e (x : Fin n → ℝ) : ((N : ℝ)⁻¹ * ∑ i, x i ^ 2) ^ 3 =
      (4 * (N : ℝ)⁻¹) ^ 3 * (1 / 4 * ∑ i, x i ^ 2) ^ 3 := by ring
  simp only [e]
  refine ⟨h3.const_mul _, ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
  have h5 : (2 * (1 / 4) * (Fintype.card (Fin n) : ℝ)) ^ 3 ≤ (5 * N) ^ 3 := by
    rw [Fintype.card_fin]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hn']) 3
  have h6 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ hN1
  have h7 : (4 * (N : ℝ)⁻¹) ^ 3 * (2 ^ 3 * ((3 : ℕ) ^ 3 + (5 * N) ^ 3) * (N : ℝ) ^ 0) ≤
      (4 * (N : ℝ)⁻¹) ^ 3 * (2 ^ 3 * (152 * (N : ℝ) ^ 3)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    push_cast
    linarith only [h6]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl h5)
    (by positivity)) (by positivity)).trans ((le_of_eq (by ring)).trans (h7.trans ?_))
  have h8 : (4 * (N : ℝ)⁻¹) ^ 3 * (2 ^ 3 * (152 * (N : ℝ) ^ 3)) = 77824 := by
    field_simp
    norm_num
  rw [h8]
  norm_num

/-- The third moment of the normalized squared norm of the matrix of the constraints. -/
private theorem integral_opNorm_sq_div_pow_three_le (hN : 0 < N) (hM : M ≤ 10 * N) :
    Integrable (fun g : Fin M → Fin N → ℝ => ((N : ℝ)⁻¹ * ‖Matrix.of g‖ ^ 2) ^ 3)
        (Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1) ∧
      ∫ g : Fin M → Fin N → ℝ, ((N : ℝ)⁻¹ * ‖Matrix.of g‖ ^ 2) ^ 3
          ∂(Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1) ≤ 2 ^ 36 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith only [hN1]
  have hM' : (M : ℝ) ≤ 10 * N := by exact_mod_cast hM
  obtain ⟨h3, h4⟩ := integral_l2_opNorm_sq_pow_gaussian_le (ι := Fin N) (κ := Fin M) 3
  have e (g : Fin M → Fin N → ℝ) : ((N : ℝ)⁻¹ * ‖Matrix.of g‖ ^ 2) ^ 3 =
      (64 * (N : ℝ)⁻¹) ^ 3 * (1 / 64 * ‖Matrix.of g‖ ^ 2) ^ 3 := by ring
  simp only [e]
  refine ⟨h3.const_mul _, ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
  have h5 : (1 + 2 * ((Fintype.card (Fin N) : ℝ) + Fintype.card (Fin M))) ^ 3 ≤ (23 * N) ^ 3 := by
    rw [Fintype.card_fin, Fintype.card_fin]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hM', hN1]) 3
  have h6 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ hN1
  have h7 : ((3 : ℕ) : ℝ) ^ 3 + (1 + 2 * ((Fintype.card (Fin N) : ℝ) + Fintype.card (Fin M))) ^ 3 ≤
      12194 * (N : ℝ) ^ 3 := by
    push_cast at h5 ⊢
    linarith only [h5, h6]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h7 (by positivity))
    (by positivity)).trans ?_
  have h8 : (64 * (N : ℝ)⁻¹) ^ 3 * (2 ^ 3 * (12194 * (N : ℝ) ^ 3)) = 64 ^ 3 * 2 ^ 3 * 12194 := by
    field_simp
  rw [h8]
  norm_num

/-- A crude bound for the third power of a sum of four terms. -/
private theorem one_add_pow_three_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (1 + x + y + z) ^ 3 ≤ 16 * (1 + x ^ 3 + y ^ 3 + z ^ 3) := by
  have y1 := add_pow_le zero_le_one hx 3
  have y2 := add_pow_le hy hz 3
  have y3 := add_pow_le (add_nonneg zero_le_one hx) (add_nonneg hy hz) 3
  rw [← add_assoc] at y3
  simp only [Nat.add_one_sub_one, one_pow] at y1 y2 y3 ⊢
  linarith only [y1, y2, y3]

/-- The third moment of the function `P` in the general theorem on ridge potentials. -/
private theorem integral_disorder_pow_three_le (hN : 0 < N) (hM : M ≤ 10 * N) {c : ℝ}
    (hc : 0 ≤ c) {P : (Fin M → Fin N → ℝ) × (Fin M → ℝ) × (Fin N → ℝ) → ℝ}
    (hP : ∀ d, P d = 1 + c * ((N : ℝ)⁻¹ * ∑ i, d.2.2 i ^ 2) +
      c * ((N : ℝ)⁻¹ * ∑ k, d.2.1 k ^ 2) + (N : ℝ)⁻¹ * ‖Matrix.of d.1‖ ^ 2) :
    Integrable (fun d => P d ^ 3) pathLaw[N, M] ∧
      ∫ d, P d ^ 3 ∂pathLaw[N, M] ≤ 2 ^ 42 * (1 + c ^ 3) := by
  obtain ⟨a1, a2⟩ := integral_opNorm_sq_div_pow_three_le hN hM
  obtain ⟨b1, b2⟩ := integral_sum_sq_div_pow_three_le hN hM
  obtain ⟨c1, c2⟩ := integral_sum_sq_div_pow_three_le hN (n := N) (by omega)
  have pa := measurePreserving_fst (μ := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
    gaussianReal 0 1) (ν := Measure.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)
      (Measure.pi fun _ : Fin N => gaussianReal 0 1))
  have ps := measurePreserving_snd (μ := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
    gaussianReal 0 1) (ν := Measure.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)
      (Measure.pi fun _ : Fin N => gaussianReal 0 1))
  have pb := measurePreserving_fst.comp ps
  have pc := measurePreserving_snd.comp ps
  have A1 := pa.integrable_comp_of_integrable a1
  have B1 := pb.integrable_comp_of_integrable b1
  have C1 := pc.integrable_comp_of_integrable c1
  have A2 := (pa.integral_comp_of_aestronglyMeasurable a1.aestronglyMeasurable).trans_le a2
  have B2 := (pb.integral_comp_of_aestronglyMeasurable b1.aestronglyMeasurable).trans_le b2
  have C2 := (pc.integral_comp_of_aestronglyMeasurable c1.aestronglyMeasurable).trans_le c2
  simp only [Function.comp_def] at A1 A2 B1 B2 C1 C2
  have I2 := (integrable_const (1 : ℝ)).add (C1.const_mul (c ^ 3))
  have I3 := I2.add (B1.const_mul (c ^ 3))
  have hI := I3.add A1
  simp only [Pi.add_def] at I2 I3 hI
  have hle (d : (Fin M → Fin N → ℝ) × (Fin M → ℝ) × (Fin N → ℝ)) : P d ^ 3 ≤
      16 * (1 + c ^ 3 * ((N : ℝ)⁻¹ * ∑ i, d.2.2 i ^ 2) ^ 3 +
        c ^ 3 * ((N : ℝ)⁻¹ * ∑ k, d.2.1 k ^ 2) ^ 3 + ((N : ℝ)⁻¹ * ‖Matrix.of d.1‖ ^ 2) ^ 3) := by
    rw [hP]
    refine (one_add_pow_three_le (by positivity) (by positivity) (by positivity)).trans_eq ?_
    simp only [mul_pow c]
  have hP0 (d) : 0 ≤ P d := by rw [hP]; positivity
  have hPm : Measurable P := by
    have : Continuous P := by rw [funext hP]; fun_prop
    exact this.measurable
  have hPi : Integrable (fun d => P d ^ 3) pathLaw[N, M] :=
    (hI.const_mul 16).mono' (hPm.pow_const 3).aestronglyMeasurable (.of_forall fun d => by
      rw [Real.norm_of_nonneg (pow_nonneg (hP0 d) 3)]
      exact hle d)
  refine ⟨hPi, (integral_mono hPi (hI.const_mul 16) hle).trans ?_⟩
  simp only [integral_const_mul, integral_add I3 A1, integral_add I2 (B1.const_mul _),
    integral_add (integrable_const _) (C1.const_mul _)]
  have hc3 : 0 ≤ c ^ 3 := by positivity
  have h1 := mul_le_mul_of_nonneg_left B2 hc3
  have h2 := mul_le_mul_of_nonneg_left C2 hc3
  simp only [integral_const, probReal_univ, one_smul]
  linarith only [h1, h2, A2, hc3]

/-! ### The disorder as a linear map -/

/-- The part of the constraints which is linear in the matrix. -/
private theorem exists_constraint_map (N M : ℕ) (p : ℝ) (hp : |p| ≤ 1) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : E →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    ∃ B : Vec[N, M] →ₗ[ℝ] E →L[ℝ] EuclideanSpace ℝ (Fin M),
      (∀ ω x k, B ω x k = p * ∑ i, ω (Sum.inl (k, i)) * S x i) ∧
      (∀ ω x, ‖B ω x‖ ≤ ‖ω‖ * ‖S x‖) ∧
      ∀ ω, ‖B ω‖ ≤ ‖Matrix.of fun k i => ω (Sum.inl (k, i))‖ * ‖S‖ := by
  let L : Vec[N, M] → E →ₗ[ℝ] EuclideanSpace ℝ (Fin M) := fun ω =>
    p • (Matrix.toEuclideanLin (Matrix.of fun k i => ω (Sum.inl (k, i))) ∘ₗ S.toLinearMap)
  have hL (ω x k) : L ω x k = p * ∑ i, ω (Sum.inl (k, i)) * S x i := by
    simp only [L, LinearMap.smul_apply, LinearMap.comp_apply, PiLp.smul_apply, smul_eq_mul]
    rfl
  let B : Vec[N, M] →ₗ[ℝ] E →L[ℝ] EuclideanSpace ℝ (Fin M) :=
    { toFun := fun ω => (L ω).toContinuousLinearMap
      map_add' := fun ω ω' => by
        ext x k
        simp only [LinearMap.coe_toContinuousLinearMap', add_apply, hL,
          PiLp.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := fun t ω => by
        ext x k
        simp only [LinearMap.coe_toContinuousLinearMap', smul_apply, RingHom.id_apply, hL,
          PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring }
  have hp2 : p ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one p).2 hp
  have hB (ω x k) : B ω x k = p * ∑ i, ω (Sum.inl (k, i)) * S x i := hL ω x k
  refine ⟨B, hB, fun ω x => ?_, fun ω => ?_⟩
  · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h0 : ‖ω‖ ^ 2 = ∑ k, ∑ i, ω (Sum.inl (k, i)) ^ 2 + ∑ j, ω (Sum.inr j) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_prod_type]
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, h0]
    have h1 (k : Fin M) : B ω x k ^ 2 ≤ (∑ i, ω (Sum.inl (k, i)) ^ 2) * ‖S x‖ ^ 2 := by
      rw [hB, mul_pow, EuclideanSpace.real_norm_sq_eq]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ω (Sum.inl (k, i))) (S x)
      exact (mul_le_of_le_one_left (sq_nonneg _) hp2).trans h2
    refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ => sq_nonneg _)) (sq_nonneg _)
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    have e : B ω x = p • Matrix.toEuclideanLin (Matrix.of fun k i => ω (Sum.inl (k, i))) (S x) :=
      rfl
    rw [e, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact (mul_le_of_le_one_left (norm_nonneg _) hp).trans
      ((Matrix.l2_opNorm_mulVec (Matrix.of fun k i => ω (Sum.inl (k, i))) (S x)).trans
        (mul_le_mul_of_nonneg_left (S.le_opNorm x) (norm_nonneg _)))

/-- The additional Gaussian variables of the constraints and the external field as linear maps. -/
private theorem exists_field_maps (N M : ℕ) (β h : ℝ) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E →L[ℝ] EuclideanSpace ℝ (Fin N)) (hA : ∀ x, ‖A x‖ ≤ ‖x‖) :
    ∃ (b : Vec[N, M] →ₗ[ℝ] EuclideanSpace ℝ (Fin M)) (α : Vec[N, M] →ₗ[ℝ] E),
      (∀ ω k, b ω k = β * ω (Sum.inr (Sum.inl k))) ∧
      (∀ ω x, ⟪α ω, x⟫ = h * ∑ i, ω (Sum.inr (Sum.inr i)) * A x i) ∧
      (∀ ω, ‖b ω‖ ^ 2 = β ^ 2 * ∑ k, ω (Sum.inr (Sum.inl k)) ^ 2) ∧
      (∀ ω, ‖α ω‖ ^ 2 ≤ h ^ 2 * ∑ i, ω (Sum.inr (Sum.inr i)) ^ 2) := by
  let b : Vec[N, M] →ₗ[ℝ] EuclideanSpace ℝ (Fin M) :=
    { toFun := fun ω => β • WithLp.toLp 2 fun k => ω (Sum.inr (Sum.inl k))
      map_add' := fun ω ω' => by ext k; simp [mul_add]
      map_smul' := fun t ω => by ext k; simp [mul_left_comm] }
  let w : Vec[N, M] →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    { toFun := fun ω => h • WithLp.toLp 2 fun i => ω (Sum.inr (Sum.inr i))
      map_add' := fun ω ω' => by ext k; simp [mul_add]
      map_smul' := fun t ω => by ext k; simp [mul_left_comm] }
  have hA1 : ‖ContinuousLinearMap.adjoint A‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact A.opNorm_le_bound zero_le_one fun x => by simpa only [one_mul] using hA x
  have hb (ω k) : b ω k = β * ω (Sum.inr (Sum.inl k)) := rfl
  have hw (ω i) : w ω i = h * ω (Sum.inr (Sum.inr i)) := rfl
  refine ⟨b, (ContinuousLinearMap.adjoint A).toLinearMap ∘ₗ w, hb, fun ω x => ?_, fun ω => ?_,
    fun ω => ?_⟩
  · simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      hw, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [EuclideanSpace.real_norm_sq_eq, hb, mul_pow, Finset.mul_sum]
  · rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    have h1 : ‖ContinuousLinearMap.adjoint A (w ω)‖ ≤ ‖w ω‖ :=
      ((ContinuousLinearMap.adjoint A).le_of_opNorm_le hA1 _).trans_eq (one_mul _)
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq ?_
    simp only [EuclideanSpace.real_norm_sq_eq, hw, mul_pow, Finset.mul_sum]

/-- The three parts of the energy as linear maps of the disorder, with the bounds for them. -/
private theorem exists_disorder_maps (hN : 0 < N) {p β h β₀ h₀ : ℝ} (hp : |p| ≤ 1)
    (hβ : |β| ≤ β₀) (hh : |h| ≤ h₀) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E →L[ℝ] EuclideanSpace ℝ (Fin N)) (hA : ∀ x, ‖A x‖ ≤ ‖x‖) :
    ∃ (B : Vec[N, M] →ₗ[ℝ] E →L[ℝ] EuclideanSpace ℝ (Fin M))
      (b : Vec[N, M] →ₗ[ℝ] EuclideanSpace ℝ (Fin M)) (α : Vec[N, M] →ₗ[ℝ] E),
      (∀ ω x k, B ω x k = (√N)⁻¹ * p * ∑ i, ω (Sum.inl (k, i)) * A x i) ∧
      (∀ ω k, b ω k = β * ω (Sum.inr (Sum.inl k))) ∧
      (∀ ω x, ⟪α ω, x⟫ = h * ∑ i, ω (Sum.inr (Sum.inr i)) * A x i) ∧
      (∀ ω x, ‖B ω x‖ ≤ ‖ω‖ * ‖((√N)⁻¹ • A) x‖) ∧ (∀ ω, ‖b ω‖ ≤ β₀ * ‖ω‖) ∧
      (∀ ω, ‖α ω‖ ≤ h₀ * ‖ω‖) ∧
      (∀ ω, ‖B ω‖ ^ 2 ≤ (N : ℝ)⁻¹ * ‖Matrix.of fun k i => ω (Sum.inl (k, i))‖ ^ 2) ∧
      (∀ ω, ‖b ω‖ ^ 2 ≤ β₀ ^ 2 * ∑ k, ω (Sum.inr (Sum.inl k)) ^ 2) ∧
      (∀ ω, ‖α ω‖ ^ 2 ≤ h₀ ^ 2 * ∑ i, ω (Sum.inr (Sum.inr i)) ^ 2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have ha0 : 0 ≤ (√N : ℝ)⁻¹ := by positivity
  have hSn : ‖(√N : ℝ)⁻¹ • A‖ ≤ (√N)⁻¹ := ContinuousLinearMap.opNorm_le_bound _ ha0 fun x => by
    rw [smul_apply, norm_smul, Real.norm_of_nonneg ha0]
    exact mul_le_mul_of_nonneg_left (hA x) ha0
  obtain ⟨B, B1, B2, B3⟩ := exists_constraint_map N M p hp ((√N : ℝ)⁻¹ • A)
  obtain ⟨b, α, b1, α1, b2, α2⟩ := exists_field_maps N M β h A hA
  have hβ2 : β ^ 2 ≤ β₀ ^ 2 := by
    rw [← sq_abs β]; exact pow_le_pow_left₀ (abs_nonneg _) hβ 2
  have hh2 : h ^ 2 ≤ h₀ ^ 2 := by
    rw [← sq_abs h]; exact pow_le_pow_left₀ (abs_nonneg _) hh 2
  have hb2 (ω) : ‖b ω‖ ^ 2 ≤ β₀ ^ 2 * ∑ k, ω (Sum.inr (Sum.inl k)) ^ 2 := (b2 ω).trans_le
    (mul_le_mul_of_nonneg_right hβ2 (Finset.sum_nonneg fun j _ => sq_nonneg _))
  have hα2 (ω) : ‖α ω‖ ^ 2 ≤ h₀ ^ 2 * ∑ i, ω (Sum.inr (Sum.inr i)) ^ 2 := (α2 ω).trans
    (mul_le_mul_of_nonneg_right hh2 (Finset.sum_nonneg fun j _ => sq_nonneg _))
  have hω (ω : Vec[N, M]) : (∑ k, ω (Sum.inr (Sum.inl k)) ^ 2 ≤ ‖ω‖ ^ 2) ∧
      ∑ i, ω (Sum.inr (Sum.inr i)) ^ 2 ≤ ‖ω‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have x1 : 0 ≤ ∑ j, ω (Sum.inl j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have x2 : 0 ≤ ∑ k, ω (Sum.inr (Sum.inl k)) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have x3 : 0 ≤ ∑ i, ω (Sum.inr (Sum.inr i)) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    exact ⟨by linarith only [x1, x3], by linarith only [x1, x2]⟩
  refine ⟨B, b, α, fun ω x k => ?_, b1, α1, B2, fun ω => ?_, fun ω => ?_, fun ω => ?_, hb2, hα2⟩
  · rw [B1]
    simp only [smul_apply, PiLp.smul_apply, smul_eq_mul, mul_left_comm _ (√N : ℝ)⁻¹,
      ← Finset.mul_sum]
    ring
  · refine le_of_sq_le_sq ((hb2 ω).trans ?_)
      (mul_nonneg ((abs_nonneg _).trans hβ) (norm_nonneg _))
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (hω ω).1 (sq_nonneg _)
  · refine le_of_sq_le_sq ((hα2 ω).trans ?_)
      (mul_nonneg ((abs_nonneg _).trans hh) (norm_nonneg _))
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (hω ω).2 (sq_nonneg _)
  · have e : (N : ℝ)⁻¹ = (√N : ℝ)⁻¹ ^ 2 := by rw [inv_pow, Real.sq_sqrt hN0.le]
    rw [e, ← mul_pow, mul_comm (√N : ℝ)⁻¹]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((B3 ω).trans (mul_le_mul_of_nonneg_left hSn (norm_nonneg _))) 2

/-- The third moment of the function `P`, for the linear maps of the disorder. -/
private theorem integral_one_add_norm_sq_pow_three_le (hN : 0 < N) (hM : M ≤ 10 * N) {β₀ h₀ : ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : Vec[N, M] →ₗ[ℝ] E →L[ℝ] EuclideanSpace ℝ (Fin M)}
    {b : Vec[N, M] →ₗ[ℝ] EuclideanSpace ℝ (Fin M)} {α : Vec[N, M] →ₗ[ℝ] E}
    (hB : ∀ ω, ‖B ω‖ ^ 2 ≤ (N : ℝ)⁻¹ * ‖Matrix.of fun k i => ω (Sum.inl (k, i))‖ ^ 2)
    (hb : ∀ ω, ‖b ω‖ ^ 2 ≤ β₀ ^ 2 * ∑ k, ω (Sum.inr (Sum.inl k)) ^ 2)
    (hα : ∀ ω, ‖α ω‖ ^ 2 ≤ h₀ ^ 2 * ∑ i, ω (Sum.inr (Sum.inr i)) ^ 2)
    {P : Vec[N, M] → ℝ}
    (hP : ∀ ω, P ω = 1 + (√N : ℝ)⁻¹ ^ 2 * ‖α ω‖ ^ 2 + (√N : ℝ)⁻¹ ^ 2 * ‖b ω‖ ^ 2 + ‖B ω‖ ^ 2) :
    Integrable (fun ω => P ω ^ 3) (stdGaussian Vec[N, M]) ∧
      ∫ ω, P ω ^ 3 ∂stdGaussian Vec[N, M] ≤ 2 ^ 42 * (1 + (h₀ ^ 2 + β₀ ^ 2) ^ 3) := by
  have ha2 : (√N : ℝ)⁻¹ ^ 2 = (N : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  obtain ⟨e, he, hmp⟩ := exists_measurePreserving_parts N M
  obtain ⟨hPi, hPle⟩ := integral_disorder_pow_three_le hN hM (c := h₀ ^ 2 + β₀ ^ 2) (by positivity)
    fun _ => rfl
  have hP0 (ω) : 0 ≤ P ω := by rw [hP]; positivity
  have hPc : Continuous P := by
    have x1 := B.continuous_of_finiteDimensional
    have x2 := b.continuous_of_finiteDimensional
    have x3 := α.continuous_of_finiteDimensional
    rw [funext hP]
    fun_prop
  have hP1 (ω) : P ω ^ 3 ≤ (fun d : (Fin M → Fin N → ℝ) × (Fin M → ℝ) × (Fin N → ℝ) =>
      (1 + (h₀ ^ 2 + β₀ ^ 2) * ((N : ℝ)⁻¹ * ∑ i, d.2.2 i ^ 2) +
        (h₀ ^ 2 + β₀ ^ 2) * ((N : ℝ)⁻¹ * ∑ k, d.2.1 k ^ 2) +
          (N : ℝ)⁻¹ * ‖Matrix.of d.1‖ ^ 2) ^ 3) (e ω) := by
    refine pow_le_pow_left₀ (hP0 ω) ?_ 3
    simp only [hP, he, ha2]
    have hN1 : 0 ≤ (N : ℝ)⁻¹ := by positivity
    have y0 {s : ℝ} (hs : 0 ≤ s) : 0 ≤ h₀ ^ 2 * ((N : ℝ)⁻¹ * s) ∧ 0 ≤ β₀ ^ 2 * ((N : ℝ)⁻¹ * s) :=
      ⟨by positivity, by positivity⟩
    have y1 := y0 (Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) =>
      sq_nonneg (ω (Sum.inr (Sum.inl k))))
    have y2 := y0 (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      sq_nonneg (ω (Sum.inr (Sum.inr i))))
    have y3 := mul_le_mul_of_nonneg_left (hb ω) hN1
    have y4 := mul_le_mul_of_nonneg_left (hα ω) hN1
    linarith only [hB ω, y1.1, y2.2, y3, y4]
  have hPi' := (hmp.integrable_comp_emb e.measurableEmbedding).2 hPi
  have hP3 : Integrable (fun ω => P ω ^ 3) (stdGaussian Vec[N, M]) :=
    hPi'.mono' (by fun_prop) (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (pow_nonneg (hP0 ω) 3)]
      exact hP1 ω)
  exact ⟨hP3, (integral_mono hP3 hPi' hP1).trans ((hmp.integral_comp' _).trans_le hPle)⟩

/-- The bounds for the potentials with a larger constant. -/
private theorem potential_bounds_mono {ι : Type*} {u : ι → ℝ → ℝ} {D δ : ℝ} (hD : D ≤ δ)
    (hub : ∀ k x, -D * (1 + |x|) ≤ u k x) (huδ : ∀ k x, |deriv (u k) x| ≤ D)
    (hul : ∀ k x y, |deriv (u k) x - deriv (u k) y| ≤ D * |x - y|) :
    (∀ k x, -δ * (1 + |x|) ≤ u k x) ∧ (∀ k x, |deriv (u k) x| ≤ δ) ∧
      ∀ k x y, |deriv (u k) x - deriv (u k) y| ≤ δ * |x - y| :=
  ⟨fun k x => (mul_le_mul_of_nonneg_right (neg_le_neg hD) (by positivity)).trans (hub k x),
    fun k x => (huδ k x).trans hD,
    fun k x y => (hul k x y).trans (mul_le_mul_of_nonneg_right hD (abs_nonneg _))⟩

/-- The dimension of the state and the number of constraints, divided by the size. -/
private theorem size_bounds (hN : 0 < N) (hM : M ≤ 10 * N) {n lam : ℝ} (hn : n ≤ lam * N) :
    (√N : ℝ)⁻¹ ^ 2 * n ≤ max lam 10 ∧
      (√N : ℝ)⁻¹ ^ 2 * Fintype.card (Fin M) ≤ max lam 10 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hM' : (M : ℝ) ≤ 10 * N := by exact_mod_cast hM
  simp only [inv_pow, Real.sq_sqrt hN0.le, inv_mul_le_iff₀ hN0, Fintype.card_fin, mul_comm (N : ℝ)]
  exact ⟨hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hN0.le),
    hM'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hN0.le)⟩

/-- The final constant. -/
private theorem rescale_bound {κ₀ C I J : ℝ} (hκ₀ : 0 < κ₀) (hC : 0 ≤ C) (h : I ≤ J) :
    2 * (√N : ℝ)⁻¹ ^ 2 / κ₀ * (C * I) ≤ 2 / κ₀ * (C * J) / N := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hC) (by positivity)).trans_eq ?_
  rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

/-- The normalized overlaps as quadratic observables of the state. -/
private theorem scaled_map_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : E →L[ℝ] EuclideanSpace ℝ (Fin N)} (hA : ∀ x, ‖A x‖ ≤ ‖x‖) :
    (∀ x, ‖((√N : ℝ)⁻¹ • A) x‖ ≤ (√N : ℝ)⁻¹ * ‖x‖) ∧
      (∀ x, ‖((√N : ℝ)⁻¹ • A) x‖ ^ 2 = (N : ℝ)⁻¹ * ‖A x‖ ^ 2) ∧
      ∀ x y, ⟪((√N : ℝ)⁻¹ • A) x, ((√N : ℝ)⁻¹ • A) y⟫ = (N : ℝ)⁻¹ * ⟪A x, A y⟫ := by
  have ha0 : 0 ≤ (√N : ℝ)⁻¹ := by positivity
  have ha2 : (√N : ℝ)⁻¹ ^ 2 = (N : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hS (x : E) : ‖((√N : ℝ)⁻¹ • A) x‖ = (√N : ℝ)⁻¹ * ‖A x‖ := by
    rw [smul_apply, norm_smul, Real.norm_of_nonneg ha0]
  refine ⟨fun x => (hS x).trans_le (mul_le_mul_of_nonneg_left (hA x) ha0),
    fun x => by rw [hS, mul_pow, ha2], fun x y => ?_⟩
  simp only [smul_apply, real_inner_smul_left, real_inner_smul_right, ← ha2]
  ring

/-- A bound for the fluctuations around the mean of `m`, in new coordinates of the disorder. -/
private theorem fluctuation_bound_of_equiv {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {Q : Measure X} {e : Ω ≃ᵐ X} (hmp : MeasurePreserving e P Q) {m : X → ℝ}
    {f : ℝ → X → ℝ} {K₀ K : ℝ} (hK : K₀ ≤ K)
    (h : Integrable (fun ω => f (∫ ω, m (e ω) ∂P) (e ω)) P ∧
      ∫ ω, f (∫ ω, m (e ω) ∂P) (e ω) ∂P ≤ K₀) :
    Integrable (f (∫ d, m d ∂Q)) Q ∧ ∫ d, f (∫ d, m d ∂Q) d ∂Q ≤ K := by
  rw [hmp.integral_comp' m] at h
  exact ⟨(hmp.integrable_comp_emb e.measurableEmbedding).1 h.1,
    (hmp.integral_comp' _).symm.trans_le (h.2.trans hK)⟩

/-- **The overlaps are nearly constant for a log-concave Gibbs measure with random constraints.**
The state `x` is a vector of a Euclidean space, and the spins are a linear function `A x` with
`‖A x‖ ≤ ‖x‖`. The energy is
`∑ k, u k (p N^{-1/2} (g A x) k + (C x) k + β v k) + h ⟨g₀, A x⟩ - q x`. The constraints contain
the Gaussian matrix `g` with a coefficient `|p| ≤ 1`, a further linear function `C x` of the state,
and an independent Gaussian variable `v k`. The confinement `q` is between `κ ‖x‖²` and
`lam κ ‖x‖²`, and `q - κ ‖·‖²` is convex. The constant depends only on `κ₀, h₀, D, β₀, lam`. In
particular it is uniform in the coefficients `p`, `β` and in `C`. -/
theorem exists_integral_constraint_overlaps_sub_sq_le.{v} (κ₀ h₀ D β₀ lam : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (N M : ℕ) (κ h p β : ℝ)
      (A : E →L[ℝ] EuclideanSpace ℝ (Fin N)) (C : E →L[ℝ] EuclideanSpace ℝ (Fin M))
      (q : E → ℝ) (u : Fin M → ℝ → ℝ)
      (G : (Fin M → Fin N → ℝ) × (Fin M → ℝ) × (Fin N → ℝ) → Measure E) (ρ r : ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → |p| ≤ 1 → |β| ≤ β₀ → M ≤ 10 * N → 0 < N → finrank ℝ E ≤ lam * N →
      (∀ x, ‖A x‖ ≤ ‖x‖) → ‖C‖ ^ 2 ≤ lam →
      (∀ x, κ * ‖x‖ ^ 2 ≤ q x) → (∀ x, q x ≤ lam * κ * ‖x‖ ^ 2) →
      ConcaveOn ℝ Set.univ (fun x => κ * ‖x‖ ^ 2 - q x) → Measurable q →
      (∀ k, ConcaveOn ℝ Set.univ (u k)) → (∀ k x, u k x ≤ 0) →
      (∀ k x, -D * (1 + |x|) ≤ u k x) → (∀ k, Differentiable ℝ (u k)) →
      (∀ k x, |deriv (u k) x| ≤ D) → (∀ k x y, |deriv (u k) x - deriv (u k) y| ≤ D * |x - y|) →
      (∀ d, G d = (volume : Measure E).tilted fun x =>
        (∑ k, u k ((√N)⁻¹ * p * ∑ i, d.1 k i * A x i + C x k + β * d.2.1 k)) +
          h * ∑ i, d.2.2 i * A x i - q x) →
      ρ = ∫ d, ∫ x, (N : ℝ)⁻¹ * ‖A x‖ ^ 2 ∂G d ∂pathLaw[N, M] →
      r = ∫ d, ∫ x, (N : ℝ)⁻¹ * ⟪A x.1, A x.2⟫ ∂(G d).prod (G d) ∂pathLaw[N, M] →
      (Integrable (fun d => ∫ x, ((N : ℝ)⁻¹ * ‖A x‖ ^ 2 - ρ) ^ 2 ∂G d) pathLaw[N, M] ∧
        ∫ d, ∫ x, ((N : ℝ)⁻¹ * ‖A x‖ ^ 2 - ρ) ^ 2 ∂G d ∂pathLaw[N, M] ≤ K / N) ∧
      (Integrable (fun d => ∫ x, ((N : ℝ)⁻¹ * ⟪A x.1, A x.2⟫ - r) ^ 2 ∂(G d).prod (G d))
          pathLaw[N, M] ∧
        ∫ d, ∫ x, ((N : ℝ)⁻¹ * ⟪A x.1, A x.2⟫ - r) ^ 2 ∂(G d).prod (G d) ∂pathLaw[N, M] ≤
          K / N) := by
  set δ := |D|
  set lam' := max lam 10
  set C₁ := 2 / κ₀ * (lam' ^ 2 / 2 + 1 / (2 * κ₀) + δ * (2 * lam' + 2 +
      2 * (1 + lam') * lam' / κ₀)) with hC₁
  set C₂ := 3 / (2 * κ₀) * (4 * δ ^ 2 * (1 + lam') * (C₁ + β₀ ^ 2) + δ ^ 2 * lam' + h₀ ^ 2)
    with hC₂
  have hl0 : 0 < lam' := lt_of_lt_of_le (by norm_num) (le_max_right lam 10)
  have hδ : 0 ≤ δ := abs_nonneg D
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hC₂0 : 0 ≤ C₂ := by positivity
  set c := h₀ ^ 2 + β₀ ^ 2
  refine ⟨2 / κ₀ * ((1 + 2 * C₂) * C₁ * (2 ^ 42 * (1 + c ^ 3))), by positivity, ?_⟩
  intro E _ _ _ _ _ N M κ h p β A C q u G ρ r hκ hh hp hβ hM hN hE hA hC hq hqϑ hqc hqm hu hu0 hub
    hud huδ hul hG hρ hr
  subst hρ hr
  obtain ⟨hub', huδ', hul'⟩ := potential_bounds_mono (le_abs_self D) hub huδ hul
  obtain ⟨hS1, hSS, hSI⟩ := scaled_map_bounds hA
  obtain ⟨B, b, α, B1, b1, α1, B2, hb, hα, hB3, hb3, hα3⟩ :=
    exists_disorder_maps (M := M) hN hp hβ hh A hA
  obtain ⟨hP3, hP4⟩ := integral_one_add_norm_sq_pow_three_le hN hM hB3 hb3 hα3 fun _ => rfl
  obtain ⟨e, he, hmp⟩ := exists_measurePreserving_parts N M
  have hlam : lam ≤ lam' := le_max_left _ _
  have hκ1 := hκ₀.trans_le hκ
  have hsize := size_bounds hN hM hE
  have key := integral_integral_ridge_sub_sq_le (u := u) (B := B) (T := C) (b := b) (α := α)
    (q := q) (S := (√N : ℝ)⁻¹ • A) (δ := δ) (κ := κ) (ϑ := lam') (a := (√N : ℝ)⁻¹) (β := β₀)
    (γ := h₀) hκ₀ hκ hδ (by positivity) hu hu0 hub' hud huδ' hul' hq
    (fun x => (hqϑ x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hlam hκ1.le) (sq_nonneg _))) hqc hqm hS1 B2 hb hα hl0.le le_rfl
    hsize.1 hsize.2 (hC.trans hlam) hC₁ hC₂ (fun ω => rfl) hP3 (fun ω => rfl) rfl rfl rfl
  have hGe (ω) : (volume : Measure E).tilted (fun x =>
      (∑ k, u k ((B ω x + C x + b ω) k)) + ⟪α ω, x⟫ - q x) = G (e ω) := by
    simp only [hG, he, PiLp.add_apply, α1, B1, b1]
  simp only [hGe, hSS, hSI] at key
  have hK := rescale_bound (N := N) hκ₀ (show 0 ≤ (1 + 2 * C₂) * C₁ by positivity) hP4
  exact ⟨fluctuation_bound_of_equiv hmp hK (m := fun d => ∫ x, (N : ℝ)⁻¹ * ‖A x‖ ^ 2 ∂G d)
      (f := fun c d => ∫ x, ((N : ℝ)⁻¹ * ‖A x‖ ^ 2 - c) ^ 2 ∂G d) key.1,
    fluctuation_bound_of_equiv hmp hK
      (m := fun d => ∫ x, (N : ℝ)⁻¹ * ⟪A x.1, A x.2⟫ ∂(G d).prod (G d))
      (f := fun c d => ∫ x, ((N : ℝ)⁻¹ * ⟪A x.1, A x.2⟫ - c) ^ 2 ∂(G d).prod (G d)) key.2⟩

/-! ### The Shcherbina--Tirozzi model -/

/-- A part of the disorder which does not occur can be left out. -/
private theorem integral_forget {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (η : Measure γ) [SFinite μ]
    [IsProbabilityMeasure ν] [SFinite η] (f : α × γ → ℝ) :
    ∫ d, f (d.1, d.2.2) ∂μ.prod (ν.prod η) = ∫ d, f d ∂μ.prod η ∧
      (Integrable (fun d : α × β × γ => f (d.1, d.2.2)) (μ.prod (ν.prod η)) ↔
        Integrable f (μ.prod η)) := by
  let ψ : β × α × γ ≃ᵐ α × β × γ :=
    (MeasurableEquiv.prodAssoc.symm.trans
      (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl γ))).trans MeasurableEquiv.prodAssoc
  have hψ : MeasurePreserving ψ (ν.prod (μ.prod η)) (μ.prod (ν.prod η)) :=
    (measurePreserving_prodAssoc μ ν η).comp
      (((Measure.measurePreserving_swap (μ := ν) (ν := μ)).prod (MeasurePreserving.id η)).comp
        ((measurePreserving_prodAssoc ν μ η).symm _))
  constructor
  · rw [← hψ.integral_comp' fun d => f (d.1, d.2.2)]
    exact (integral_fun_snd f).trans (by rw [probReal_univ, one_smul])
  · rw [← hψ.integrable_comp_emb ψ.measurableEmbedding]
    exact Integrable.comp_snd_iff (f := f) (IsProbabilityMeasure.ne_zero ν)

/-- **The overlaps of the Shcherbina--Tirozzi model are nearly constant**, at every positive size.
This is the case `A = id`, `C = 0`, `p = 1`, `β = 0`, `q = κ ‖·‖²` of
`exists_integral_constraint_overlaps_sub_sq_le`. -/
theorem exists_integral_shcherbinaTirozzi_overlaps_sub_sq_le (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) (κ h : ℝ) (u : Fin M → ℝ → ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → M ≤ 10 * N → 0 < N → (∀ k, ConcaveOn ℝ Set.univ (u k)) →
      (∀ k x, u k x ≤ 0) → (∀ k x, -D * (1 + |x|) ≤ u k x) → (∀ k, Differentiable ℝ (u k)) →
      (∀ k x, |deriv (u k) x| ≤ D) → (∀ k x y, |deriv (u k) x - deriv (u k) y| ≤ D * |x - y|) →
      (Integrable (fun d : Dis[N, M] => ∫ σ : ℝ^N,
          ((N : ℝ)⁻¹ * ‖σ‖ ^ 2 - selfOverlap[N, M, κ, h, u]) ^ 2 ∂gibbs[κ, h, u, d]) law[N, M] ∧
        ∫ d : Dis[N, M], ∫ σ : ℝ^N,
          ((N : ℝ)⁻¹ * ‖σ‖ ^ 2 - selfOverlap[N, M, κ, h, u]) ^ 2 ∂gibbs[κ, h, u, d]
            ∂law[N, M] ≤ K / N) ∧
      (Integrable (fun d : Dis[N, M] => ∫ p : ℝ^N × ℝ^N,
          ((N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - overlap[N, M, κ, h, u]) ^ 2
            ∂(Measure.prod gibbs[κ, h, u, d] gibbs[κ, h, u, d])) law[N, M] ∧
        ∫ d : Dis[N, M], ∫ p : ℝ^N × ℝ^N,
          ((N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - overlap[N, M, κ, h, u]) ^ 2
            ∂(Measure.prod gibbs[κ, h, u, d] gibbs[κ, h, u, d]) ∂law[N, M] ≤ K / N) := by
  obtain ⟨K, hK, H⟩ := exists_integral_constraint_overlaps_sub_sq_le κ₀ h₀ D 0 1 hκ₀
  refine ⟨K, hK, ?_⟩
  intro N M κ h u hκ hh hM hN huc hu0 hub hud huδ hul
  let G (d : Dis[N, M]) : Measure (ℝ^N) := gibbs[κ, h, u, d]
  have key := H (EuclideanSpace ℝ (Fin N)) N M κ h 1 0 (.id ℝ _) 0 (fun x => κ * ‖x‖ ^ 2) u
    (fun d => G (d.1, d.2.2)) _ _ hκ hh
    (by norm_num) (by norm_num) hM hN (by simp) (fun x => le_rfl) (by simp) (fun x => le_rfl)
    (fun x => by rw [one_mul]) (by simpa only [sub_self] using concaveOn_const 0 convex_univ)
    (by fun_prop) huc hu0 hub hud huδ hul (fun d => ?_) rfl rfl
  swap
  · simp only [G, shcherbinaTirozziHamiltonian, mul_one, zero_mul, add_zero,
      ContinuousLinearMap.id_apply, zero_apply, PiLp.zero_apply]
    congr 1
    funext x
    ring
  have t (f : (Fin M → Fin N → ℝ) × (Fin N → ℝ) → ℝ) := integral_forget
    (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1)
    (Measure.pi fun _ : Fin M => gaussianReal 0 1) (Measure.pi fun _ : Fin N => gaussianReal 0 1) f
  simp only [ContinuousLinearMap.id_apply] at key
  rw [(t fun d => ∫ x, (N : ℝ)⁻¹ * ‖x‖ ^ 2 ∂G d).1,
    (t fun d => ∫ p, (N : ℝ)⁻¹ * ⟪p.1, p.2⟫ ∂(G d).prod (G d)).1] at key
  exact ⟨⟨(t _).2.1 key.1.1, (t _).1.symm.trans_le key.1.2⟩,
    ⟨(t _).2.1 key.2.1, (t _).1.symm.trans_le key.2.2⟩⟩

/-! ### The interpolation path -/

/-- The state of the path as one vector. The map is measure preserving, and the two parts are
linear maps whose squared norms add up. -/
private theorem exists_state_equiv (N M : ℕ) :
    ∃ (Ψ : EuclideanSpace ℝ (Fin N ⊕ Fin M) ≃ᵐ EuclideanSpace ℝ (Fin N) × (Fin M → ℝ))
      (A : EuclideanSpace ℝ (Fin N ⊕ Fin M) →L[ℝ] EuclideanSpace ℝ (Fin N))
      (W : EuclideanSpace ℝ (Fin N ⊕ Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M)),
      MeasurePreserving Ψ volume (volume.prod volume) ∧ (∀ x, (Ψ x).1 = A x) ∧
        (∀ x k, (Ψ x).2 k = W x k) ∧ (∀ x, ‖x‖ ^ 2 = ‖A x‖ ^ 2 + ‖W x‖ ^ 2) ∧
        (∀ x, ‖A x‖ ≤ ‖x‖) ∧ ‖W‖ ^ 2 ≤ 1 := by
  let A : EuclideanSpace ℝ (Fin N ⊕ Fin M) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    { toFun := fun x => WithLp.toLp 2 fun i => x (Sum.inl i)
      map_add' := fun x y => rfl
      map_smul' := fun t x => rfl }
  let W : EuclideanSpace ℝ (Fin N ⊕ Fin M) →ₗ[ℝ] EuclideanSpace ℝ (Fin M) :=
    { toFun := fun x => WithLp.toLp 2 fun k => x (Sum.inr k)
      map_add' := fun x y => rfl
      map_smul' := fun t x => rfl }
  have h1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin N ⊕ Fin M))
  have h2 := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin N ⊕ Fin M => ℝ)
  have h3 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin N)).symm
  have hn (x) : ‖x‖ ^ 2 = ‖A.toContinuousLinearMap x‖ ^ 2 + ‖W.toContinuousLinearMap x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
    congr 1
    · exact (EuclideanSpace.real_norm_sq_eq (A x)).symm
    · exact (EuclideanSpace.real_norm_sq_eq (W x)).symm
  have hW : ‖W.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]
      exact le_of_sq_le_sq (by linarith only [hn x, sq_nonneg ‖A.toContinuousLinearMap x‖])
        (norm_nonneg _)
  exact ⟨((MeasurableEquiv.toLp 2 _).symm.trans (MeasurableEquiv.sumPiEquivProdPi _)).trans
    ((MeasurableEquiv.toLp 2 _).prodCongr (MeasurableEquiv.refl _)), A.toContinuousLinearMap,
    W.toContinuousLinearMap, (h3.prod (MeasurePreserving.id _)).comp (h2.comp h1), fun x => rfl,
    fun x k => rfl, hn, fun x => le_of_sq_le_sq
      (by linarith only [hn x, sq_nonneg ‖W.toContinuousLinearMap x‖]) (norm_nonneg _),
    pow_le_one₀ (norm_nonneg _) hW⟩

/-- The Gibbs measure with a Gaussian reference measure for the second part of the state is a Gibbs
measure for Lebesgue measure, in the coordinates of a measure-preserving map. -/
private theorem measurePreserving_tilted_prod_gaussian {α X : Type*} [MeasurableSpace α]
    [MeasurableSpace X] {μ : Measure α} {ν : Measure X}
    (Ψ : X ≃ᵐ α × (Fin M → ℝ)) (hΨ : MeasurePreserving Ψ ν (μ.prod volume))
    {f : α × (Fin M → ℝ) → ℝ} {e : X → ℝ}
    (he : ∀ x, e x = f (Ψ x) - 1 / 2 * ∑ k, (Ψ x).2 k ^ 2) :
    MeasurePreserving Ψ (ν.tilted e)
      ((μ.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted f) := by
  refine ⟨Ψ.measurable, ?_⟩
  have h1 := pi_gaussianReal_zero_eq_volume_tilted (J := Fin M) (w := 1) one_ne_zero
  have hi : Integrable (fun y : Fin M → ℝ => Real.exp (-(∑ j, y j ^ 2) / (2 * (1 : NNReal)))) := by
    by_contra h
    rw [tilted_of_not_integrable h] at h1
    exact IsProbabilityMeasure.ne_zero (Measure.pi fun _ : Fin M => gaussianReal 0 1) h1
  rw [map_tilted_measurableEquiv Ψ hΨ, h1, Measure.prod_tilted_right_tilted μ (by fun_prop) hi]
  congr 1
  funext p
  simp only [Function.comp_apply, he, MeasurableEquiv.apply_symm_apply, NNReal.coe_one]
  ring

/-- The Gibbs measure of the path in the coordinates of one vector. -/
private theorem measurePreserving_path_gibbs {κ h p β γ : ℝ} {u : Fin M → ℝ → ℝ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] {ν : Measure E}
    {Ψ : E ≃ᵐ EuclideanSpace ℝ (Fin N) × (Fin M → ℝ)}
    {A : E →L[ℝ] EuclideanSpace ℝ (Fin N)} {W : E →L[ℝ] EuclideanSpace ℝ (Fin M)}
    (hΨ : MeasurePreserving Ψ ν (volume.prod volume)) (hΨA : ∀ x, (Ψ x).1 = A x)
    (hΨW : ∀ x k, (Ψ x).2 k = W x k) (hud : ∀ k, Differentiable ℝ (u k))
    (d : (Fin M → Fin N → ℝ) × (Fin M → ℝ) × (Fin N → ℝ)) :
    MeasurePreserving Ψ
      (ν.tilted fun x =>
        (∑ k, u k ((√N)⁻¹ * p * ∑ i, d.1 k i * A x i + (γ • W) x k + β * d.2.1 k)) +
          h * ∑ i, d.2.2 i * A x i - (κ * ‖A x‖ ^ 2 + 1 / 2 * ‖W x‖ ^ 2))
      (((volume : Measure (EuclideanSpace ℝ (Fin N))).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted fun x =>
          (∑ k, u k ((√N)⁻¹ * p * ∑ i, d.1 k i * x.1 i + γ * x.2 k + β * d.2.1 k)) +
            h * ∑ i, d.2.2 i * x.1 i - κ * ‖x.1‖ ^ 2) := by
  have x1 (k : Fin M) := (hud k).continuous
  refine measurePreserving_tilted_prod_gaussian Ψ hΨ fun x => ?_
  simp only [hΨA, hΨW, smul_apply, PiLp.smul_apply, smul_eq_mul]
  rw [EuclideanSpace.real_norm_sq_eq (W x)]
  ring

/-- Averages of functions of the first part of the state, for one and for two replicas. -/
private theorem integral_fst_comp {X α β : Type*} [MeasurableSpace X] [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure X} {ν : Measure (α × β)} [SFinite μ]
    {Ψ : X ≃ᵐ α × β} (hΨ : MeasurePreserving Ψ μ ν) {A : X → α} (hA : ∀ x, (Ψ x).1 = A x) :
    (∀ f : α → ℝ, ∫ x, f (A x) ∂μ = ∫ x, f x.1 ∂ν) ∧
      ∀ f : α → α → ℝ, ∫ x, f (A x.1) (A x.2) ∂μ.prod μ = ∫ x, f x.1.1 x.2.1 ∂ν.prod ν := by
  have := hΨ.sfinite
  refine ⟨fun f => ?_, fun f => ?_⟩
  · simpa only [hA] using hΨ.integral_comp' fun x => f x.1
  · have h := MeasurePreserving.integral_comp' (f := Ψ.prodCongr Ψ) (hΨ.prod hΨ)
      fun x => f x.1.1 x.2.1
    have h2 (x) : Ψ.prodCongr Ψ x = (Ψ x.1, Ψ x.2) := rfl
    simpa only [h2, hA] using h

/-- The confinement `κ ‖A x‖² + ‖W x‖² / 2` compared with `κ' ‖x‖²`, where `κ' = min κ (1 / 2)`. -/
private theorem confinement_bounds {E F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {A : E →L[ℝ] F} {W : E →L[ℝ] F'} (hn : ∀ x, ‖x‖ ^ 2 = ‖A x‖ ^ 2 + ‖W x‖ ^ 2)
    {κ κ' κ₁ κ₂ ϑ : ℝ} (hκ'1 : κ' ≤ κ) (hκ'2 : κ' ≤ 1 / 2) (hκ1 : κ ≤ κ₁) (hκ₂ : κ₂ ≤ κ')
    (hϑ0 : 0 ≤ ϑ) (hϑ : |κ₁| + 1 / 2 ≤ ϑ * κ₂) :
    (∀ x, κ' * ‖x‖ ^ 2 ≤ κ * ‖A x‖ ^ 2 + 1 / 2 * ‖W x‖ ^ 2) ∧
      (∀ x, κ * ‖A x‖ ^ 2 + 1 / 2 * ‖W x‖ ^ 2 ≤ ϑ * κ' * ‖x‖ ^ 2) ∧
      ConcaveOn ℝ Set.univ fun x => κ' * ‖x‖ ^ 2 - (κ * ‖A x‖ ^ 2 + 1 / 2 * ‖W x‖ ^ 2) := by
  refine ⟨fun x => ?_, fun x => ?_, ?_⟩
  · have x1 := mul_le_mul_of_nonneg_right hκ'1 (sq_nonneg ‖A x‖)
    have x2 := mul_le_mul_of_nonneg_right hκ'2 (sq_nonneg ‖W x‖)
    rw [hn]
    linarith only [x1, x2]
  · have x1 := mul_le_mul_of_nonneg_right (hϑ.trans (mul_le_mul_of_nonneg_left hκ₂ hϑ0))
      (sq_nonneg ‖x‖)
    have x2 := mul_le_mul_of_nonneg_right (hκ1.trans (le_abs_self κ₁)) (sq_nonneg ‖A x‖)
    have x3 : 0 ≤ |κ₁| * ‖W x‖ ^ 2 := by positivity
    refine le_trans ?_ x1
    rw [hn]
    linarith only [x2, x3, sq_nonneg ‖A x‖]
  · have hA : ConvexOn ℝ Set.univ fun x => ‖A x‖ ^ 2 :=
      ((convexOn_norm convex_univ).comp_linearMap A.toLinearMap).pow (fun x _ => norm_nonneg _) 2
    have hW : ConvexOn ℝ Set.univ fun x => ‖W x‖ ^ 2 :=
      ((convexOn_norm convex_univ).comp_linearMap W.toLinearMap).pow (fun x _ => norm_nonneg _) 2
    have x1 := (hA.smul (sub_nonneg.2 hκ'1)).add (hW.smul (sub_nonneg.2 hκ'2))
    refine x1.neg.congr fun x _ => ?_
    simp only [Pi.neg_apply, Pi.add_apply, smul_eq_mul]
    rw [hn]
    ring

/-- **The overlaps are nearly constant on the interpolation path.** The state is `(σ, ξ)`, where
`ξ` are the Gaussian variables of the constraints which are integrated in the partition function.
The constraint `k` is `u k (p N^{-1/2} ∑ i, g k i σ i + β v k + γ ξ k)`. The constant depends only
on `κ₀, κ₁, h₀, D, ρ₁`. It is chosen before the size and before all coefficients, and there is no
condition such as `γ ≠ 0`. -/
theorem exists_integral_path_overlaps_sub_sq_le (κ₀ κ₁ h₀ D ρ₁ : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) (κ h p β γ : ℝ) (u : Fin M → ℝ → ℝ)
      (G : (Fin M → Fin N → ℝ) × (Fin M → ℝ) × (Fin N → ℝ) →
        Measure (EuclideanSpace ℝ (Fin N) × (Fin M → ℝ))) (ρ q : ℝ),
      κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ → |p| ≤ 1 → |β| ≤ ρ₁ → |γ| ≤ ρ₁ → M ≤ 10 * N → 0 < N →
      (∀ k, ConcaveOn ℝ Set.univ (u k)) → (∀ k x, u k x ≤ 0) →
      (∀ k x, -D * (1 + |x|) ≤ u k x) → (∀ k, Differentiable ℝ (u k)) →
      (∀ k x, |deriv (u k) x| ≤ D) → (∀ k x y, |deriv (u k) x - deriv (u k) y| ≤ D * |x - y|) →
      (∀ d, G d = ((volume : Measure (EuclideanSpace ℝ (Fin N))).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted fun x =>
            (∑ k, u k ((√N)⁻¹ * p * ∑ i, d.1 k i * x.1 i + γ * x.2 k + β * d.2.1 k)) +
              h * ∑ i, d.2.2 i * x.1 i - κ * ‖x.1‖ ^ 2) →
      ρ = ∫ d, ∫ x, (N : ℝ)⁻¹ * ‖x.1‖ ^ 2 ∂G d ∂pathLaw[N, M] →
      q = ∫ d, ∫ x, (N : ℝ)⁻¹ * ⟪x.1.1, x.2.1⟫ ∂(G d).prod (G d) ∂pathLaw[N, M] →
      (Integrable (fun d => ∫ x, ((N : ℝ)⁻¹ * ‖x.1‖ ^ 2 - ρ) ^ 2 ∂G d) pathLaw[N, M] ∧
        ∫ d, ∫ x, ((N : ℝ)⁻¹ * ‖x.1‖ ^ 2 - ρ) ^ 2 ∂G d ∂pathLaw[N, M] ≤ K / N) ∧
      (Integrable (fun d => ∫ x, ((N : ℝ)⁻¹ * ⟪x.1.1, x.2.1⟫ - q) ^ 2 ∂(G d).prod (G d))
          pathLaw[N, M] ∧
        ∫ d, ∫ x, ((N : ℝ)⁻¹ * ⟪x.1.1, x.2.1⟫ - q) ^ 2 ∂(G d).prod (G d) ∂pathLaw[N, M] ≤
          K / N) := by
  set κ₂ := min κ₀ (1 / 2)
  have hκ₂ : 0 < κ₂ := lt_min hκ₀ (by norm_num)
  set ϑ := (|κ₁| + 1 / 2) / κ₂
  have hϑ : 0 ≤ ϑ := by positivity
  obtain ⟨K, hK, H⟩ := exists_integral_constraint_overlaps_sub_sq_le κ₂ h₀ D ρ₁
    (11 + ρ₁ ^ 2 + ϑ) hκ₂
  refine ⟨K, hK, ?_⟩
  intro N M κ h p β γ u G ρ q hκ hκ1 hh hp hβ hγ hM hN huc hu0 hub hud huδ hul hGe hρ hq
  obtain rfl := funext hGe
  subst hρ hq
  obtain ⟨Ψ, A, W, hΨ, hΨA, hΨW, hn, hA, hW⟩ := exists_state_equiv N M
  set κ' := min κ (1 / 2)
  have hκ' : κ₂ ≤ κ' := min_le_min hκ le_rfl
  have hγ2 : γ ^ 2 ≤ ρ₁ ^ 2 := by
    rw [← sq_abs γ]; exact pow_le_pow_left₀ (abs_nonneg _) hγ 2
  have hϑ1 : |κ₁| + 1 / 2 ≤ (11 + ρ₁ ^ 2 + ϑ) * κ₂ := by
    have e : |κ₁| + 1 / 2 = ϑ * κ₂ := (div_mul_cancel₀ _ hκ₂.ne').symm
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hκ₂.le
  obtain ⟨q1, q2, q3⟩ := confinement_bounds hn (min_le_left _ _) (min_le_right _ _) hκ1 hκ'
    (by positivity) hϑ1
  have key := H (EuclideanSpace ℝ (Fin N ⊕ Fin M)) N M κ' h p β A (γ • W)
    (fun x => κ * ‖A x‖ ^ 2 + 1 / 2 * ‖W x‖ ^ 2) u _ _ _ hκ' hh hp hβ hM hN
    (by
      have x1 : (M : ℝ) ≤ 10 * N := by exact_mod_cast hM
      have x2 : 0 ≤ (ρ₁ ^ 2 + ϑ) * N := by positivity
      simp only [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
      linarith only [x1, x2]) hA
    (by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      linarith only [mul_le_of_le_one_right (sq_nonneg γ) hW, hγ2, hϑ])
    q1 q2 q3 (by fun_prop) huc hu0 hub hud huδ hul (fun d => rfl) rfl rfl
  have hG (d) := measurePreserving_path_gibbs (κ := κ) (h := h) (p := p) (β := β) (γ := γ) hΨ hΨA
    hΨW hud d
  have i1 (d) := (integral_fst_comp (hG d) hΨA).1
  have i2 (d) := (integral_fst_comp (hG d) hΨA).2
  have j1 (d) (c : ℝ) := i1 d fun y => ((N : ℝ)⁻¹ * ‖y‖ ^ 2 - c) ^ 2
  have j2 (d) (c : ℝ) := i2 d fun y z => ((N : ℝ)⁻¹ * ⟪y, z⟫ - c) ^ 2
  simp only [i1 _ fun y => (N : ℝ)⁻¹ * ‖y‖ ^ 2, i2 _ fun y z => (N : ℝ)⁻¹ * ⟪y, z⟫, j1, j2] at key
  exact key

/-- **The interpolation path with its own parameters.** At the time `t` the constraint `k` is
`u k (√((1 - t) / N) ∑ i, g k i σ i + √Q v k + √(t ρ - Q) ξ k)`, and the Gaussian field on the spins
has the variance `h² + r`: this is the variance of the sum of the external field `h g₀` and the
side field `√r z`. One constant is valid for all `t ∈ [0, 1]`, `0 ≤ Q ≤ t ρ` and `0 ≤ r ≤ r₁` and
for every size `N ≥ 1`. The square roots enter only as bounded coefficients, so nothing
degenerates at `t = 1`, `Q = 0` or `Q = t ρ`. -/
theorem exists_integral_path_overlaps_sub_sq_le_of_time (κ₀ κ₁ h₀ D ρ₁ r₁ : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) (κ h t ρ Q r : ℝ) (u : Fin M → ℝ → ℝ)
      (G : (Fin M → Fin N → ℝ) × (Fin M → ℝ) × (Fin N → ℝ) →
        Measure (EuclideanSpace ℝ (Fin N) × (Fin M → ℝ))) (R q : ℝ),
      κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ → 0 ≤ t → t ≤ 1 → 0 ≤ Q → Q ≤ t * ρ → 0 ≤ ρ → ρ ≤ ρ₁ →
      r ≤ r₁ →
      M ≤ 10 * N → 0 < N →
      (∀ k, ConcaveOn ℝ Set.univ (u k)) → (∀ k x, u k x ≤ 0) →
      (∀ k x, -D * (1 + |x|) ≤ u k x) → (∀ k, Differentiable ℝ (u k)) →
      (∀ k x, |deriv (u k) x| ≤ D) → (∀ k x y, |deriv (u k) x - deriv (u k) y| ≤ D * |x - y|) →
      (∀ d, G d = ((volume : Measure (EuclideanSpace ℝ (Fin N))).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted fun x =>
            (∑ k, u k ((√N)⁻¹ * √(1 - t) * ∑ i, d.1 k i * x.1 i + √(t * ρ - Q) * x.2 k +
              √Q * d.2.1 k)) + √(h ^ 2 + r) * ∑ i, d.2.2 i * x.1 i - κ * ‖x.1‖ ^ 2) →
      R = ∫ d, ∫ x, (N : ℝ)⁻¹ * ‖x.1‖ ^ 2 ∂G d ∂pathLaw[N, M] →
      q = ∫ d, ∫ x, (N : ℝ)⁻¹ * ⟪x.1.1, x.2.1⟫ ∂(G d).prod (G d) ∂pathLaw[N, M] →
      (Integrable (fun d => ∫ x, ((N : ℝ)⁻¹ * ‖x.1‖ ^ 2 - R) ^ 2 ∂G d) pathLaw[N, M] ∧
        ∫ d, ∫ x, ((N : ℝ)⁻¹ * ‖x.1‖ ^ 2 - R) ^ 2 ∂G d ∂pathLaw[N, M] ≤ K / N) ∧
      (Integrable (fun d => ∫ x, ((N : ℝ)⁻¹ * ⟪x.1.1, x.2.1⟫ - q) ^ 2 ∂(G d).prod (G d))
          pathLaw[N, M] ∧
        ∫ d, ∫ x, ((N : ℝ)⁻¹ * ⟪x.1.1, x.2.1⟫ - q) ^ 2 ∂(G d).prod (G d) ∂pathLaw[N, M] ≤
          K / N) := by
  obtain ⟨K, hK, H⟩ := exists_integral_path_overlaps_sub_sq_le κ₀ κ₁ (√(h₀ ^ 2 + r₁)) D (√ρ₁) hκ₀
  refine ⟨K, hK, ?_⟩
  intro N M κ h t ρ Q r u G R q hκ hκ1 hh ht0 ht1 hQ hQρ hρ0 hρ hr hM hN
  have h1 : t * ρ ≤ ρ₁ := (mul_le_of_le_one_left hρ0 ht1).trans hρ
  have hh2 : h ^ 2 ≤ h₀ ^ 2 := by
    rw [← sq_abs h]; exact pow_le_pow_left₀ (abs_nonneg _) hh 2
  exact H N M κ (√(h ^ 2 + r)) (√(1 - t)) (√Q) (√(t * ρ - Q)) u G R q hκ hκ1
    (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (add_le_add hh2 hr))
    (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.2 (by linarith only [ht0]))
    (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (hQρ.trans h1))
    (by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (by linarith only [h1, hQ]))
    hM hN

end SpinGlasses

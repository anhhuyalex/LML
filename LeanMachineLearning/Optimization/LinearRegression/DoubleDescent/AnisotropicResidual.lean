/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.DeterministicEquivalent
public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.FeatureResidual

/-!
# The distance to the span of anisotropic Gaussian features

Features `F = diag(√s) G` in dimension `d`, with `G` a `d × r` standard Gaussian matrix,
`0 < s₀ ≤ sᵢ ≤ s₁` and `r / d → ρ ∈ (0, 1)`. Let `κ > 0` solve `∑ᵢ sᵢ / (sᵢ + κ) = r`. For any
`H` with `‖H Hᵀ‖ ≤ h`, the part of `tr (H Hᵀ)` not explained by the span of the features is
`κ ∑ᵢ (H Hᵀ)ᵢᵢ / (sᵢ + κ)` to leading order. By the spectral theorem and the rotation invariance
of `G`, features `M G` with any `s₀ ≤ M Mᵀ ≤ s₁` follow, with the basis-free limit
`κ tr (H Hᵀ (M Mᵀ + κ)⁻¹)`.

Combined with the residual theorem, this gives the limiting risk of ridgeless regression on such
features when the target has covariance `H Hᵀ / d`.

## Main results

* `LinearRegression.DoubleDescent.tendsto_measure_trace_residual_deviation`: the distance, for a
  diagonal feature covariance.
* `LinearRegression.DoubleDescent.tendsto_measure_trace_residual_deviation_of_covariance`: the
  distance, for any feature covariance.
* `LinearRegression.DoubleDescent.tendsto_measure_anisotropicRisk_deviation`: the risk.

## References

* J. A. Zavatone-Veth, *Statistical mechanics of learning in neural networks*, PhD thesis,
  equations (12.22) and (12.23): the limit of the ridgeless risk with structured feature
  covariances, derived there by the replica method. The proof here is by the deterministic
  equivalent of J. W. Silverstein and Z. D. Bai (1995) and a comparison of the least squares
  residual with the ridge residual.
-/

public section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace LinearRegression.DoubleDescent

local notation "γ[" a ", " b "]" => Measure.pi fun _ : Fin a => Measure.pi fun _ : Fin b =>
  gaussianReal 0 1

/-- The features `diag(√s) G`. -/
local notation "𝐅[" s ", " G "]" => (diagonal (fun i => √(s i)) * Matrix.of G)

section Scalar

variable {ι : Type*} [Fintype ι] {s a : ι → ℝ} {s0 s1 r κ ν lam h : ℝ}

/-- The effective regularization is bounded below away from the interpolation point. -/
private lemma le_effective (hs0 : 0 < s0) (hs : ∀ i, s0 ≤ s i) (hr : 0 < r) (hκ0 : 0 < κ)
    (hκ : ∑ i, s i / (s i + κ) = r) : s0 * (Fintype.card ι - r) / r ≤ κ := by
  have h : (Fintype.card ι : ℝ) * (s0 / (s0 + κ)) ≤ r := by
    rw [← hκ, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i _ => ?_
    have := hs i
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith
  rw [mul_div_assoc', div_le_iff₀ (by positivity)] at h
  rw [div_le_iff₀ hr]
  nlinarith

/-- With `r / d` below `ρ' < 1`, the effective regularization is at least `s₀ (1 - ρ') / ρ'`. -/
private lemma le_effective_of_ratio {ρ' : ℝ} (hs0 : 0 < s0) (hs : ∀ i, s0 ≤ s i) (hr : 0 < r)
    (hρ' : 0 < ρ') (hratio : r < ρ' * Fintype.card ι) (hκ0 : 0 < κ)
    (hκ : ∑ i, s i / (s i + κ) = r) : s0 * (1 - ρ') / ρ' ≤ κ := by
  refine le_trans ?_ (le_effective hs0 hs hr hκ0 hκ)
  rw [div_le_div_iff₀ hρ' hr, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linear_combination hratio.le) hs0.le

/-- The solution `ν` of the ridge equation is within `O(λ)` above the ridgeless one `κ`. -/
private lemma sub_effective_mem (hs0 : 0 < s0) (hs : ∀ i, s i ∈ Set.Icc s0 s1) (hr : 0 < r)
    (hκ0 : 0 < κ) (hκ : ∑ i, s i / (s i + κ) = r) (hν : 0 < ν) (hlam : 0 < lam)
    (hνeq : ν - lam = ν * (∑ i, s i / (s i + ν)) / r) :
    ν - κ ∈ Set.Icc 0 (lam * (1 + s1 / κ)) := by
  have hs' (i) : 0 < s i := hs0.trans_le (hs i).1
  set T := ∑ i, s i / (s i + ν) with hT
  have hlamT : lam * r = ν * (r - T) := by
    have := hνeq
    field_simp at this
    linear_combination -this
  have hTr : T < r := by
    have : 0 < ν * (r - T) := hlamT ▸ mul_pos hlam hr
    exact sub_pos.1 (pos_of_mul_pos_right this hν.le)
  have hκν : κ < ν := by
    by_contra hc
    refine hTr.not_ge (hκ ▸ Finset.sum_le_sum fun i _ => ?_)
    have := hs' i
    exact div_le_div_of_nonneg_left this.le (by positivity) (by linarith [not_lt.1 hc])
  have hne : Nonempty ι := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hκ
    exact hr.ne hκ
  have hs1 : 0 < s1 := let ⟨i⟩ := hne; (hs' i).trans_le (hs i).2
  have hTle : T ≤ (s1 + κ) / (s1 + ν) * r := by
    rw [← hκ, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := hs' i
    have h2 := (hs i).2
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ s i * (s i + ν) * (s1 - s i) * (ν - κ) :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    nlinarith
  refine ⟨by linarith, ?_⟩
  have h1 : ν * (ν - κ) ≤ lam * (s1 + ν) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hTle
    have : ν * (ν - κ) * r ≤ lam * (s1 + ν) * r := by
      have := mul_le_mul_of_nonneg_left hTle hν.le
      linear_combination this - (s1 + ν) * hlamT
    exact le_of_mul_le_mul_right this hr
  have h2 : ν - κ ≤ lam * (1 + s1 / ν) := by
    refine le_of_mul_le_mul_left (h1.trans_eq ?_) hν
    field_simp
    ring
  exact h2.trans (by gcongr)

/-- The deterministic equivalent moves by at most `h (ν - κ) / s₀` between `κ` and `ν`. -/
private lemma abs_equivalent_sub_le (hs0 : 0 < s0) (hs : ∀ i, s0 ≤ s i) (ha0 : ∀ i, 0 ≤ a i)
    (ha : ∀ i, a i ≤ h) (hh : 0 ≤ h) (hκ0 : 0 < κ) (hκν : κ ≤ ν) :
    |ν * (∑ i, a i / (s i + ν)) / Fintype.card ι -
      κ * (∑ i, a i / (s i + κ)) / Fintype.card ι| ≤ h * (ν - κ) / s0 := by
  have hν : 0 < ν := hκ0.trans_le hκν
  have hb : 0 ≤ h * (ν - κ) / s0 := div_nonneg (mul_nonneg hh (by linarith)) hs0.le
  have hterm (i) : |ν * (a i / (s i + ν)) - κ * (a i / (s i + κ))| ≤ h * (ν - κ) / s0 := by
    have hsi : 0 < s i := hs0.trans_le (hs i)
    have e : ν * (a i / (s i + ν)) - κ * (a i / (s i + κ)) =
        a i * (ν - κ) * (s i / ((s i + ν) * (s i + κ))) := by
      field_simp
      ring
    have h1 : s i / ((s i + ν) * (s i + κ)) ≤ 1 / s0 := by
      rw [div_le_div_iff₀ (by positivity) hs0]
      have := hs i
      nlinarith [mul_pos hν hκ0, mul_le_mul_of_nonneg_left this hsi.le]
    have h2 : 0 ≤ a i * (ν - κ) := mul_nonneg (ha0 i) (by linarith)
    rw [e, abs_of_nonneg (mul_nonneg h2 (by positivity))]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (ha i) (by linarith)) h1 (by positivity)
      (mul_nonneg hh (by linarith))).trans_eq (by ring)
  simp only [← sub_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, abs_div,
    Nat.abs_cast]
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) hb ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hterm i).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

end Scalar

section Matrices

variable {d r : ℕ} {s : Fin d → ℝ} {s0 s1 h lam : ℝ}

private lemma inv_diagonal_add_smul_one (hs : ∀ i, 0 ≤ s i) {ν : ℝ} (hν : 0 < ν) :
    (diagonal s + ν • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = diagonal fun i => (s i + ν)⁻¹ := by
  refine inv_eq_right_inv ?_
  rw [smul_one_eq_diagonal, diagonal_add, diagonal_mul_diagonal, ← diagonal_one]
  exact congrArg _ (funext fun i => mul_inv_cancel₀ (by have := hs i; positivity))

private lemma trace_mul_inv_diagonal (hs : ∀ i, 0 ≤ s i) {ν : ℝ} (hν : 0 < ν)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    (A * (diagonal s + ν • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹).trace =
      ∑ i, A i i / (s i + ν) := by
  rw [inv_diagonal_add_smul_one hs hν]
  exact Finset.sum_congr rfl fun i _ => by rw [diag_apply, mul_diagonal, div_eq_mul_inv]

private lemma diagonal_sqrt_mul_transpose (hs : ∀ i, 0 ≤ s i) :
    diagonal (fun i => √(s i)) * (diagonal fun i => √(s i))ᵀ = diagonal s := by
  rw [diagonal_transpose, diagonal_mul_diagonal]
  exact congrArg _ (funext fun i => Real.mul_self_sqrt (hs i))

private lemma isUnit_det_gram_scaled (hs : ∀ i, 0 < s i) {G : Fin d → Fin r → ℝ}
    (hG : IsUnit ((Matrix.of G)ᵀ * Matrix.of G).det) :
    IsUnit ((𝐅[s, G])ᵀ * 𝐅[s, G]).det := by
  rw [isUnit_det_gram_iff_injective] at hG ⊢
  have hD : Function.Injective (diagonal fun i => √(s i)).mulVec := by
    refine mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 ?_)
    rw [det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun i _ => (Real.sqrt_pos.2 (hs i)).ne'
  intro v w hvw
  simp only [← mulVec_mulVec] at hvw
  exact hG (hD hvw)

/-- The inverse Gram trace of the features is at most that of the Gaussian matrix over `s₀`. -/
private lemma trace_inv_gram_scaled_le (hs0 : 0 < s0) (hs : ∀ i, s0 ≤ s i)
    {G : Fin d → Fin r → ℝ} (hG : IsUnit ((Matrix.of G)ᵀ * Matrix.of G).det) :
    (((𝐅[s, G])ᵀ * 𝐅[s, G])⁻¹).trace ≤ (((Matrix.of G)ᵀ * Matrix.of G)⁻¹).trace / s0 := by
  set W := Matrix.of G with hW
  have hpsd : (Wᵀ * W).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self W
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hpd : (s0 • (Wᵀ * W)).PosDef :=
    (hpsd.posDef_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hG)).smul hs0
  have hE : ((𝐅[s, G])ᵀ * 𝐅[s, G] - s0 • (Wᵀ * W)).PosSemidef := by
    have e : (𝐅[s, G])ᵀ * 𝐅[s, G] - s0 • (Wᵀ * W) =
        Wᵀ * diagonal (fun i => s i - s0) * W := by
      have h1 : (diagonal fun i => √(s i))ᵀ * (diagonal fun i => √(s i)) = diagonal s := by
        rw [diagonal_transpose, ← diagonal_sqrt_mul_transpose fun i => hs0.le.trans (hs i),
          diagonal_transpose]
      have h2 : (diagonal fun i => s i - s0) = diagonal s - s0 • 1 := by
        rw [smul_one_eq_diagonal, diagonal_sub]
      rw [h2, transpose_mul, ← hW, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc _ _ W, h1, Matrix.mul_sub, Matrix.sub_mul]
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← Matrix.mul_assoc]
    rw [e]
    have h := (PosSemidef.diagonal (d := fun i => s i - s0)
      fun i => sub_nonneg.2 (hs i)).conjTranspose_mul_mul_same W
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have h := (hpd.inv_sub_inv_posSemidef hE).trace_nonneg
  rw [add_sub_cancel, trace_sub, sub_nonneg] at h
  have e : (s0 • (Wᵀ * W))⁻¹ = s0⁻¹ • (Wᵀ * W)⁻¹ := by
    refine inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs0.ne']
    rw [one_smul, mul_nonsing_inv _ hG]
  rwa [e, trace_smul, smul_eq_mul, inv_mul_eq_div] at h

/-- The ridge residual is within `h λ (r / d) tr (Fᵀ F)⁻¹` of the least squares residual. -/
private lemma abs_ridge_sub_residual_le (hd : 0 < d) (hr : 0 < r) (hrd : r ≤ d)
    (F : Matrix (Fin d) (Fin r) ℝ) (hF : IsUnit (Fᵀ * F).det) {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.PosSemidef) (hCh : (h • (1 : Matrix (Fin d) (Fin d) ℝ) - C).PosSemidef)
    (hh : 0 ≤ h) (hlam : 0 < lam) :
    |(C * (1 - gramProjector F)).trace / d -
      (C * ((r * lam) • (F * Fᵀ + (r * lam) • 1)⁻¹)).trace / d| ≤
      h * lam * ((Fᵀ * F)⁻¹).trace := by
  have ht : (0 : ℝ) < r * lam := mul_pos (Nat.cast_pos.2 hr) hlam
  have hmem := trace_mul_smul_inv_sub_trace_mul_one_sub_gramProjector_mem_Icc F hF hC hCh ht
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hrd' : (r : ℝ) ≤ d := Nat.cast_le.2 hrd
  have htr : 0 ≤ ((Fᵀ * F)⁻¹).trace := by
    have h := Matrix.posSemidef_conjTranspose_mul_self F
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact h.inv.trace_nonneg
  rw [abs_sub_comm, ← sub_div, abs_of_nonneg (div_nonneg hmem.1 hd'.le), div_le_iff₀ hd']
  refine hmem.2.trans ?_
  have : h * (r * lam) * ((Fᵀ * F)⁻¹).trace = h * lam * ((Fᵀ * F)⁻¹).trace * r := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left hrd' (mul_nonneg (mul_nonneg hh hlam.le) htr)

end Matrices

/-- The trace of a positive semidefinite matrix against a ridge resolvent. -/
private lemma trace_mul_resolvent_mem_Icc {d n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.PosSemidef) (x : Fin n → Fin d → ℝ) :
    (C * ((n : ℝ)⁻¹ • ∑ i, vecMulVec (x i) (x i) + lam • 1)⁻¹).trace ∈
      Set.Icc 0 (C.trace / lam) := by
  have hS : ((n : ℝ)⁻¹ • ∑ i, vecMulVec (x i) (x i)).PosSemidef :=
    posSemidef_smul_sum_vecMulVec (inv_nonneg.2 (Nat.cast_nonneg _)) _
  have h1 : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := PosDef.one.smul hlam
  have h2 := hC.trace_mul_nonneg (h1.inv_sub_inv_posSemidef hS)
  have e : (lam • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = lam⁻¹ • 1 := by
    refine inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hlam.ne']
    rw [one_smul, Matrix.one_mul]
  simp only [e, add_comm (lam • (1 : Matrix (Fin d) (Fin d) ℝ)), Matrix.mul_sub, trace_sub,
    Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul, inv_mul_eq_div, sub_nonneg] at h2
  exact ⟨hC.trace_mul_nonneg (PosDef.posSemidef_add hS h1).inv.posSemidef, h2⟩

/-- A mean square error of the resolvent trace gives a bound on the deviation probability. -/
private lemma measure_resolvent_sq_le {d n : ℕ} {lam c η : ℝ} (hlam : 0 < lam) (hη : 0 < η)
    {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.PosSemidef) (B : Matrix (Fin d) (Fin d) ℝ)
    (μ : Measure (Fin n → Fin d → ℝ)) [IsProbabilityMeasure μ]
    {Y : (Fin n → Fin d → ℝ) → ℝ} (hY : ∀ z, Y z = (C * ((n : ℝ)⁻¹ •
      ∑ i, vecMulVec (B *ᵥ z i) (B *ᵥ z i) + lam • 1)⁻¹).trace / d - c) :
    μ {z | η ≤ Y z ^ 2} ≤ ENNReal.ofReal ((∫ z, Y z ^ 2 ∂μ) / η) := by
  have hYm : Measurable Y := by
    have (i : Fin n) : Continuous fun z : Fin n → Fin d → ℝ => B *ᵥ z i :=
      continuous_const.matrix_mulVec (continuous_apply (A := fun _ => Fin d → ℝ) i)
    have hsum : Continuous fun z : Fin n → Fin d → ℝ => ∑ i, vecMulVec (B *ᵥ z i) (B *ᵥ z i) :=
      continuous_finsetSum _ fun i _ => (this i).matrix_vecMulVec (this i)
    have hZ := ((hsum.const_smul ((n : ℝ)⁻¹)).add
      (continuous_const (y := lam • (1 : Matrix (Fin d) (Fin d) ℝ)))).measurable
    rw [funext hY]
    exact ((((measurable_const.matrix_mul
      (TauCeti.measurable_matrix_inv.comp hZ)).matrix_trace).div_const _).sub measurable_const)
  have hsq : Integrable (fun z => Y z ^ 2) μ := by
    refine Integrable.of_bound (hYm.pow_const 2).aestronglyMeasurable
      ((C.trace / lam / d + |c|) ^ 2) (ae_of_all _ fun z => ?_)
    have h := trace_mul_resolvent_mem_Icc hlam hC fun i => B *ᵥ z i
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, hY]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add ?_ le_rfl)) 2
    rw [abs_of_nonneg (div_nonneg h.1 (Nat.cast_nonneg _))]
    exact div_le_div_of_nonneg_right h.2 (Nat.cast_nonneg _)
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun z => sq_nonneg (Y z)) hsq η
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' hη).2 h)

/-- Transposing a Gaussian matrix: an event of `Gᵀ` is no likelier than the event itself. -/
private lemma measure_setOf_transpose_le {d n : ℕ} (s : Set (Fin n → Fin d → ℝ)) :
    γ[d, n] ((fun W : Fin d → Fin n → ℝ => fun i j => W j i) ⁻¹' s) ≤ γ[n, d] s := by
  have hm : Measurable fun W : Fin d → Fin n → ℝ => fun (i : Fin n) (j : Fin d) => W j i :=
    Measurable.of_eval fun i => Measurable.of_eval fun j =>
      (measurable_pi_apply i).comp (measurable_pi_apply j)
  refine (Measure.le_map_apply hm.aemeasurable s).trans_eq ?_
  rw [map_gaussianMatrix_transpose (Fin d) (Fin n)]

/-- The ridge resolvent of the features is the sample covariance resolvent of `zᵢ = Gᵀ eᵢ`. -/
private lemma ridge_eq_smul_resolvent {d n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam)
    (B : Matrix (Fin d) (Fin d) ℝ) (G : Fin d → Fin n → ℝ) :
    (n * lam) • ((B * Matrix.of G) * (B * Matrix.of G)ᵀ + (n * lam) • 1)⁻¹ =
      lam • ((n : ℝ)⁻¹ • ∑ i, vecMulVec (B *ᵥ fun j => G j i) (B *ᵥ fun j => G j i) +
        lam • 1)⁻¹ := by
  set F := B * Matrix.of G with hF
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsum : ∑ i, vecMulVec (B *ᵥ fun j => G j i) (B *ᵥ fun j => G j i) = F * Fᵀ := by
    ext a b
    rw [Matrix.sum_apply, Matrix.mul_apply]
    rfl
  have hpd : (F * Fᵀ + (n * lam) • 1).PosDef := by
    have h := Matrix.posSemidef_self_mul_conjTranspose F
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact PosDef.posSemidef_add h (PosDef.one.smul (mul_pos hn' hlam))
  have e : ((n : ℝ)⁻¹ • (F * Fᵀ) + lam • 1)⁻¹ = (n : ℝ) • (F * Fᵀ + (n * lam) • 1)⁻¹ := by
    refine inv_eq_right_inv ?_
    have h1 : (n : ℝ)⁻¹ • (F * Fᵀ) + lam • 1 = (n : ℝ)⁻¹ • (F * Fᵀ + (n * lam) • 1) := by
      rw [smul_add, smul_smul, inv_mul_cancel_left₀ hn'.ne']
    rw [h1, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [inv_mul_cancel₀ hn'.ne', one_smul,
      mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hpd.isUnit)]
  rw [hsum, e, smul_smul, mul_comm (n : ℝ)]

/-- The ridge residual of the features concentrates on its deterministic equivalent. -/
private lemma tendsto_measure_ridge_residual {d r : ℕ → ℕ} {ρ s1 h lam : ℝ} (hρ : 0 < ρ)
    (hr0 : ∀ k, 0 < r k) (hr : Tendsto r atTop atTop)
    (hratio : Tendsto (fun k => (r k : ℝ) / (d k : ℝ)) atTop (𝓝 ρ)) (s : ∀ k, Fin (d k) → ℝ)
    (hs : ∀ k i, s k i ∈ Set.Icc 0 s1) (hs1 : 0 ≤ s1) {C : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℝ}
    (hC : ∀ k, (C k).PosSemidef) (hCh : ∀ k, ‖C k‖ ≤ h) (hlam : 0 < lam) (ν : ℕ → ℝ)
    (hν : ∀ k, 0 < ν k)
    (hνeq : ∀ k, ν k - lam = ν k * (∑ i, s k i / (s k i + ν k)) / r k) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun k => γ[d k, r k] {G | η ≤
      |(C k * ((r k * lam) • (𝐅[s k, G] * (𝐅[s k, G])ᵀ + (r k * lam) • 1)⁻¹)).trace / d k -
        ν k * (∑ i, C k i i / (s k i + ν k)) / d k|}) atTop (𝓝 0) := by
  set B : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℝ := fun k => diagonal fun i => √(s k i) with hB
  have hBB (k) : B k * (B k)ᵀ = diagonal (s k) :=
    diagonal_sqrt_mul_transpose fun i => (hs k i).1
  set R : ∀ k, (Fin (r k) → Fin (d k) → ℝ) → Matrix (Fin (d k)) (Fin (d k)) ℝ := fun k z =>
    ((r k : ℝ)⁻¹ • ∑ i, vecMulVec (B k *ᵥ z i) (B k *ᵥ z i) + lam • 1)⁻¹ with hR
  set c : ℕ → ℝ := fun k => ν k / lam * (∑ i, C k i i / (s k i + ν k)) / d k with hc
  set Y : ∀ k, (Fin (r k) → Fin (d k) → ℝ) → ℝ := fun k z =>
    (C k * R k z).trace / d k - c k with hY
  have hint : Tendsto (fun k => ∫ z, Y k z ^ 2 ∂γ[r k, d k]) atTop (𝓝 0) := by
    have h := tendsto_integral_sq_trace_resolvent_sub_of_independent_entries
      (d := fun k => Fin (d k)) (τ := fun k => Fin (d k)) (ι := fun k => Fin (r k)) (B := B)
      (ρ := fun _ _ _ => gaussianReal 0 1) (κ := 0) (s := s1) (lam := lam) (a := h) (α := ρ⁻¹)
      (ν := ν) (A := C)
      (fun _ _ _ => by simp) (fun _ _ _ => integral_sq_gaussianReal_zero_one)
      (fun _ _ _ => memLp_id_gaussianReal' 4 (by simp)) le_rfl
      (fun _ _ _ => by rw [integral_pow_four_gaussianReal_zero_one, add_zero])
      (fun k => by
        rw [hBB, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hs1]
        exact fun i => by rw [Real.norm_of_nonneg (hs k i).1]; exact (hs k i).2)
      hlam hν (fun k => by
        rw [hBB, trace_mul_inv_diagonal (fun i => (hs k i).1) (hν k), Fintype.card_fin]
        simpa only [diagonal_apply_eq] using hνeq k)
      hCh (inv_pos.2 hρ) (by simpa using hr) (by
        simp only [Fintype.card_fin]
        exact (hratio.inv₀ hρ.ne').congr fun k => inv_div _ _)
    refine h.congr fun k => ?_
    simp only [hBB, Fintype.card_fin, trace_mul_inv_diagonal (fun i => (hs k i).1) (hν k)]
    rfl
  have hmarkov : Tendsto (fun k => γ[r k, d k] {z | (η / lam) ^ 2 ≤ Y k z ^ 2}) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k => ENNReal.ofReal ((∫ z, Y k z ^ 2 ∂γ[r k, d k]) / (η / lam) ^ 2))
        atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (hint.div_const ((η / lam) ^ 2))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
      fun k => measure_resolvent_sq_le hlam (by positivity) (hC k) (B k) _ fun _ => rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmarkov
    (fun _ => zero_le) fun k => ?_
  refine le_trans (measure_mono fun G hG => ?_) (measure_setOf_transpose_le _)
  have hres := ridge_eq_smul_resolvent (hr0 k) hlam (B k) G
  have e : (C k * ((r k * lam) • (𝐅[s k, G] * (𝐅[s k, G])ᵀ + (r k * lam) • 1)⁻¹)).trace / d k -
      ν k * (∑ i, C k i i / (s k i + ν k)) / d k = lam * Y k (fun i j => G j i) := by
    rw [hres, Matrix.mul_smul, trace_smul, smul_eq_mul]
    simp only [hY, hc]
    rw [mul_sub, mul_div_assoc]
    congr 1
    field_simp
  simp only [Set.mem_ofPred_eq, Set.preimage_ofPred_eq] at hG ⊢
  rw [e, abs_mul, abs_of_pos hlam, ← div_le_iff₀' hlam] at hG
  exact (pow_le_pow_left₀ (by positivity) hG 2).trans_eq (sq_abs _)

/-- Off the two bad events, the least squares residual is close to its deterministic
equivalent. -/
private lemma abs_residual_sub_lt {d r : ℕ} {s : Fin d → ℝ} {s0 s1 h lam κ ν ρ a ε : ℝ}
    (hd : 0 < d) (hr : 0 < r) (hrd : r ≤ d) (hs0 : 0 < s0) (hs : ∀ i, s i ∈ Set.Icc s0 s1)
    {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.PosSemidef)
    (hCh : (h • (1 : Matrix (Fin d) (Fin d) ℝ) - C).PosSemidef) (hh : 0 ≤ h) (hlam : 0 < lam)
    {κm : ℝ} (hκm : 0 < κm) (hκm' : κm ≤ κ) (hκ : ∑ i, s i / (s i + κ) = r) (hν : 0 < ν)
    (hνeq : ν - lam = ν * (∑ i, s i / (s i + ν)) / r)
    (hsmall : lam * (h * (1 + s1 / κm) / s0 + h * (ρ / (1 - ρ) + 1) / s0 + 1) = ε / 4)
    (hak : |κ * (∑ i, C i i / (s i + κ)) / d - a| < ε / 4)
    {G : Fin d → Fin r → ℝ} (hG : IsUnit ((Matrix.of G)ᵀ * Matrix.of G).det)
    (htr : (((Matrix.of G)ᵀ * Matrix.of G)⁻¹).trace ≤ ρ / (1 - ρ) + 1)
    (hridge : |(C * ((r * lam) • (𝐅[s, G] * (𝐅[s, G])ᵀ + (r * lam) • 1)⁻¹)).trace / d -
      ν * (∑ i, C i i / (s i + ν)) / d| < ε / 4) :
    |(C * (1 - gramProjector 𝐅[s, G])).trace / d - a| < ε := by
  have hκ0 : 0 < κ := hκm.trans_le hκm'
  have hs' (i) : s0 ≤ s i := (hs i).1
  have hrk : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hνκ := sub_effective_mem hs0 hs hrk hκ0 hκ hν hlam hνeq
  have hf : |ν * (∑ i, C i i / (s i + ν)) / d - κ * (∑ i, C i i / (s i + κ)) / d| ≤
      lam * (h * (1 + s1 / κm) / s0) := by
    have h1 := abs_equivalent_sub_le (a := fun i => C i i) hs0 hs' (fun i => hC.diag_nonneg)
      (fun i => by
        have := hCh.diag_nonneg (i := i)
        simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul,
          mul_one] at this
        linarith) hh hκ0 (sub_nonneg.1 hνκ.1)
    rw [Fintype.card_fin] at h1
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hs1 : 0 ≤ s1 := hs0.le.trans ((hs ⟨0, hd⟩).1.trans (hs ⟨0, hd⟩).2)
    have h3 : ν - κ ≤ lam * (1 + s1 / κm) := hνκ.2.trans (by gcongr)
    refine h1.trans ?_
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hh) hs0.le).trans_eq ?_
    ring
  have hF := isUnit_det_gram_scaled (fun i => hs0.trans_le (hs' i)) hG
  have h1 := abs_ridge_sub_residual_le hd hr hrd _ hF hC hCh hh hlam
  have h2 : h * lam * (((𝐅[s, G])ᵀ * 𝐅[s, G])⁻¹).trace ≤ lam * (h * (ρ / (1 - ρ) + 1) / s0) := by
    have h3 := trace_inv_gram_scaled_le hs0 hs' hG
    refine (mul_le_mul_of_nonneg_left (h3.trans (div_le_div_of_nonneg_right htr hs0.le))
      (mul_nonneg hh hlam.le)).trans_eq ?_
    ring
  have t1 := abs_sub_le ((C * (1 - gramProjector 𝐅[s, G])).trace / d)
    ((C * ((r * lam) • (𝐅[s, G] * (𝐅[s, G])ᵀ + (r * lam) • 1)⁻¹)).trace / d) a
  have t2 := abs_sub_le
    ((C * ((r * lam) • (𝐅[s, G] * (𝐅[s, G])ᵀ + (r * lam) • 1)⁻¹)).trace / d)
    (ν * (∑ i, C i i / (s i + ν)) / d) a
  have t3 := abs_sub_le (ν * (∑ i, C i i / (s i + ν)) / d)
    (κ * (∑ i, C i i / (s i + κ)) / d) a
  have e : lam * (h * (1 + s1 / κm) / s0) + lam * (h * (ρ / (1 - ρ) + 1) / s0) + lam =
      ε / 4 := by linear_combination hsmall
  have hε : 0 < ε / 4 := (abs_nonneg _).trans_lt hak
  linarith only [t1, t2, t3, h1, h2, hf, hridge, hak, e, hlam, hε]

/-- The ridge equation of a positive diagonal spectrum has a positive solution. -/
private lemma exists_effective {d r : ℕ} {s : Fin d → ℝ} (hs : ∀ i, 0 ≤ s i) (hr : 0 < r)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ ν : ℝ, 0 < ν ∧ ν - lam = ν * (∑ i, s i / (s i + ν)) / r := by
  obtain ⟨ν, ⟨hν, heq⟩, -⟩ := (PosSemidef.diagonal hs).existsUnique_ridge_selfConsistent
    (Nat.cast_pos.2 hr) hlam
  rw [trace_mul_inv_diagonal hs hν] at heq
  exact ⟨ν, hν, by simpa only [diagonal_apply_eq] using heq⟩

/-- **The distance to the span of anisotropic Gaussian features.** For `0 < s₀ ≤ sᵢ ≤ s₁`,
`r / d → ρ ∈ (0, 1)`, `‖H Hᵀ‖ ≤ h` and `κ` solving `∑ᵢ sᵢ / (sᵢ + κ) = r`, the normalised
trace `tr (Hᵀ (1 - P) H) / d`, with `P` the projector onto the span of `diag(√s) G`, converges in
probability to the limit of `κ ∑ᵢ (H Hᵀ)ᵢᵢ / (sᵢ + κ) / d`. -/
theorem tendsto_measure_trace_residual_deviation {d r : ℕ → ℕ} {ρ a h s0 s1 : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (hr0 : ∀ k, 0 < r k) (hrd : ∀ k, r k ≤ d k) (hr : Tendsto r atTop atTop)
    (hratio : Tendsto (fun k => (r k : ℝ) / (d k : ℝ)) atTop (𝓝 ρ)) (s : ∀ k, Fin (d k) → ℝ)
    (hs0 : 0 < s0) (hs : ∀ k i, s k i ∈ Set.Icc s0 s1)
    (H : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℝ) (hH : ∀ k, ‖H k * (H k)ᵀ‖ ≤ h) (κ : ℕ → ℝ)
    (hκ0 : ∀ k, 0 < κ k) (hκ : ∀ k, ∑ i, s k i / (s k i + κ k) = r k)
    (ha : Tendsto (fun k => κ k * (∑ i, (H k * (H k)ᵀ) i i / (s k i + κ k)) / d k) atTop (𝓝 a))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => γ[d k, r k] {G | ε ≤
      |((H k)ᵀ * (1 - gramProjector 𝐅[s k, G]) * H k).trace / d k - a|}) atTop (𝓝 0) := by
  set C : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℝ := fun k => H k * (H k)ᵀ with hCdef
  have hC (k) : (C k).PosSemidef := by
    have h := Matrix.posSemidef_self_mul_conjTranspose (H k)
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hCh (k) := posSemidef_smul_one_sub_of_norm_le (hC k).isHermitian (hH k)
  have hh : 0 ≤ h := (norm_nonneg _).trans (hH 0)
  have hdk (k) : 0 < d k := (hr0 k).trans_le (hrd k)
  have hs1 : 0 < s1 := (hs0.trans_le (hs 0 ⟨0, hdk 0⟩).1).trans_le (hs 0 ⟨0, hdk 0⟩).2
  set ρ' : ℝ := (1 + ρ) / 2 with hρ'
  have hρ'0 : 0 < ρ' := by rw [hρ']; linarith
  set κm : ℝ := s0 * (1 - ρ') / ρ' with hκm
  have hκm0 : 0 < κm := div_pos (mul_pos hs0 (by rw [hρ']; linarith)) hρ'0
  set c : ℝ := h * (1 + s1 / κm) / s0 + h * (ρ / (1 - ρ) + 1) / s0 + 1 with hc
  have hc0 : 0 < c := by
    have : 0 < 1 - ρ := by linarith
    positivity
  set lam : ℝ := ε / (4 * c) with hlamdef
  have hlam : 0 < lam := by positivity
  have hsmall : lam * c = ε / 4 := by rw [hlamdef]; field_simp
  choose ν hν hνeq using fun k =>
    exists_effective (fun i => hs0.le.trans (hs k i).1) (hr0 k) hlam
  have hridge := tendsto_measure_ridge_residual hρ hr0 hr hratio s
    (fun k i => ⟨hs0.le.trans (hs k i).1, (hs k i).2⟩) hs1.le hC hH hlam ν hν hνeq
    (η := ε / 4) (by positivity)
  have htrace := tendsto_measure_trace_inv_gram_deviation hρ1 hr0 hrd
    (tendsto_atTop_mono hrd hr) hratio one_pos
  have hsum := htrace.add hridge
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hratio.eventually (gt_mem_nhds (show ρ < ρ' by rw [hρ']; linarith)),
    ha.eventually (Metric.ball_mem_nhds a (by positivity : 0 < ε / 4))] with k hk hak
  rw [Real.dist_eq] at hak
  have hrk : (0 : ℝ) < r k := Nat.cast_pos.2 (hr0 k)
  have hdk' : (0 : ℝ) < d k := Nat.cast_pos.2 (hdk k)
  have hκk : κm ≤ κ k := le_effective_of_ratio hs0 (fun i => (hs k i).1) hrk hρ'0
    (by rw [Fintype.card_fin]; exact (div_lt_iff₀ hdk').1 hk) (hκ0 k) (hκ k)
  refine le_trans ?_ (measure_union_le _ _)
  refine measure_mono_ae ?_
  filter_upwards [ae_isUnit_det_gram_gaussianMatrix (r k) (d k) (hrd k)] with G hG hmem
  by_contra hc
  rw [Set.mem_union, not_or] at hc
  obtain ⟨hbad, hridge'⟩ := hc
  simp only [Set.mem_ofPred_eq, not_le] at hbad hridge'
  have hmem' : ε ≤ |((H k)ᵀ * (1 - gramProjector 𝐅[s k, G]) * H k).trace / d k - a| := hmem
  rw [trace_mul_cycle] at hmem'
  exact hmem'.not_gt <| abs_residual_sub_lt (hdk k) (hr0 k) (hrd k) hs0 (hs k) (hC k) (hCh k)
    hh hlam hκm0 hκk (hκ k) (hν k) (hνeq k) hsmall hak hG (by linarith [(abs_lt.1 hbad).2])
    hridge'

section Covariance

variable {d r : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {s0 s1 : ℝ}

/-- A feature matrix in spectral form: `M = U diag(√s) V` with `U`, `V` orthogonal and `s` the
spectrum of `M Mᵀ`. -/
private lemma exists_spectral_factor (hs0 : 0 < s0)
    (hM0 : (M * Mᵀ - s0 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) (hM1 : ‖M * Mᵀ‖ ≤ s1) :
    ∃ (U V : Matrix (Fin d) (Fin d) ℝ) (s : Fin d → ℝ), Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
      (∀ i, s i ∈ Set.Icc s0 s1) ∧ M * Mᵀ = U * diagonal s * Uᵀ ∧
      M = U * diagonal (fun i => √(s i)) * V := by
  have hA : (M * Mᵀ).IsHermitian := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact isHermitian_mul_conjTranspose_self M
  set U : Matrix (Fin d) (Fin d) ℝ := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) with hU
  set s := hA.eigenvalues
  have hUU : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  have hUU' : U * Uᵀ = 1 := mul_eq_one_comm.1 hUU
  have hspec : M * Mᵀ = U * diagonal s * Uᵀ := by
    have h := hA.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at h
  have hdiag : Uᵀ * (M * Mᵀ) * U = diagonal s := by
    simp only [hspec, Matrix.mul_assoc, hUU, Matrix.mul_one]
    simp only [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hconj (B : Matrix (Fin d) (Fin d) ℝ) (hB : B.PosSemidef) (i) : 0 ≤ (Uᵀ * B * U) i i := by
    have h := hB.conjTranspose_mul_mul_same U
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact h.diag_nonneg
  have hs (i) : s i ∈ Set.Icc s0 s1 := by
    have h0 := hconj _ hM0 i
    have h1 := hconj _ (posSemidef_smul_one_sub_of_norm_le hA hM1) i
    simp only [Matrix.mul_sub, Matrix.sub_mul, hdiag, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hUU] at h0 h1
    simp only [Matrix.sub_apply, Matrix.smul_apply, diagonal_apply_eq, one_apply_eq, smul_eq_mul,
      mul_one, sub_nonneg] at h0 h1
    exact ⟨h0, h1⟩
  have hs' (i) : 0 < s i := hs0.trans_le (hs i).1
  set V := diagonal (fun i => (√(s i))⁻¹) * Uᵀ * M with hV
  have hVV : V * Vᵀ = 1 := by
    have e : V * Vᵀ = diagonal (fun i => (√(s i))⁻¹) * (Uᵀ * (M * Mᵀ) * U) *
        diagonal (fun i => (√(s i))⁻¹) := by
      simp only [hV, transpose_mul, diagonal_transpose, transpose_transpose, Matrix.mul_assoc]
    simp only [e, hdiag, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg _ (funext fun i => ?_)
    have h := Real.sqrt_pos.2 (hs' i)
    field_simp
    rw [Real.sq_sqrt (hs' i).le]
  refine ⟨U, V, s, hUU, mul_eq_one_comm.1 hVV, hs, hspec, ?_⟩
  have h1 : diagonal (fun i => √(s i)) * diagonal (fun i => (√(s i))⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg _ (funext fun i => mul_inv_cancel₀ (Real.sqrt_pos.2 (hs' i)).ne')
  simp only [hV, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc (diagonal _), h1, Matrix.one_mul, ← Matrix.mul_assoc, hUU',
    Matrix.one_mul]

/-- The trace against the resolvent of `U diag(s) Uᵀ` in the eigenbasis. -/
private lemma trace_mul_inv_conj {U : Matrix (Fin d) (Fin d) ℝ} {s : Fin d → ℝ} (hU : Uᵀ * U = 1)
    (hs : ∀ i, 0 ≤ s i) {ν : ℝ} (hν : 0 < ν) (A : Matrix (Fin d) (Fin d) ℝ) :
    (A * (U * diagonal s * Uᵀ + ν • 1)⁻¹).trace = ∑ i, (Uᵀ * A * U) i i / (s i + ν) := by
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.1 hU
  set D := diagonal s + ν • (1 : Matrix (Fin d) (Fin d) ℝ) with hD
  have hDu : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det _).1
    (PosDef.posSemidef_add (PosSemidef.diagonal hs) (PosDef.one.smul hν)).isUnit
  have e : U * diagonal s * Uᵀ + ν • 1 = U * D * Uᵀ := by
    simp only [hD, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      hU']
  have einv : (U * D * Uᵀ)⁻¹ = U * D⁻¹ * Uᵀ := by
    refine inv_eq_right_inv ?_
    simp only [Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul, ← Matrix.mul_assoc D,
      mul_nonsing_inv _ hDu, Matrix.one_mul, hU']
  rw [e, einv, ← trace_mul_inv_diagonal hs hν, ← hD]
  simp only [← Matrix.mul_assoc]
  rw [trace_mul_comm]
  simp only [← Matrix.mul_assoc]

/-- Rotating the features away: the residual of `M G` is that of `diag(√s) V G` against the
rotated target. -/
private lemma trace_residual_rotate {U V : Matrix (Fin d) (Fin d) ℝ} {s : Fin d → ℝ}
    (hU : Uᵀ * U = 1) (H : Matrix (Fin d) (Fin d) ℝ) (G : Matrix (Fin d) (Fin r) ℝ) :
    (Hᵀ * (1 - gramProjector (U * diagonal (fun i => √(s i)) * V * G)) * H).trace =
      ((Uᵀ * H)ᵀ * (1 - gramProjector (diagonal (fun i => √(s i)) * (V * G))) *
        (Uᵀ * H)).trace := by
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.1 hU
  have e : U * diagonal (fun i => √(s i)) * V * G = U * (diagonal (fun i => √(s i)) * (V * G)) := by
    simp only [Matrix.mul_assoc]
  rw [e, gramProjector_orthonormal_mul U hU]
  set P := gramProjector (diagonal (fun i => √(s i)) * (V * G))
  have h : Uᵀᵀ * (1 - P) * Uᵀ = 1 - U * P * Uᵀ := by
    simp only [transpose_transpose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU']
  rw [← h, transpose_mul]
  simp only [Matrix.mul_assoc]

/-- A feature matrix with `M Mᵀ ≥ s₀ > 0` keeps a Gaussian matrix of full column rank. -/
private lemma ae_isUnit_det_gram_mul_gaussian (hs0 : 0 < s0)
    (hM0 : (M * Mᵀ - s0 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) (hrd : r ≤ d) :
    ∀ᵐ G ∂γ[d, r], IsUnit ((M * Matrix.of G)ᵀ * (M * Matrix.of G)).det := by
  have hpd : (M * Mᵀ).PosDef := by
    have h := PosDef.posSemidef_add hM0 (PosDef.one.smul (n := Fin d) hs0)
    rwa [sub_add_cancel] at h
  have hMu : IsUnit M := by
    have h := (Matrix.isUnit_iff_isUnit_det _).1 hpd.isUnit
    rw [det_mul, det_transpose] at h
    exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_left h)
  filter_upwards [ae_isUnit_det_gram_gaussianMatrix r d hrd] with G hG
  rw [isUnit_det_gram_iff_injective] at hG ⊢
  intro v w hvw
  simp only [← mulVec_mulVec] at hvw
  exact hG (mulVec_injective_iff_isUnit.2 hMu hvw)

end Covariance

/-- **The distance to the span of Gaussian features of any covariance.** For features `M G` with
`s₀ ≤ M Mᵀ ≤ s₁` and `κ` solving `tr (M Mᵀ (M Mᵀ + κ)⁻¹) = r`, the normalised trace
`tr (Hᵀ (1 - P) H) / d` converges in probability to the limit of
`κ tr (H Hᵀ (M Mᵀ + κ)⁻¹) / d`. -/
theorem tendsto_measure_trace_residual_deviation_of_covariance {d r : ℕ → ℕ} {ρ a h s0 s1 : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hr0 : ∀ k, 0 < r k) (hrd : ∀ k, r k ≤ d k)
    (hr : Tendsto r atTop atTop)
    (hratio : Tendsto (fun k => (r k : ℝ) / (d k : ℝ)) atTop (𝓝 ρ)) (hs0 : 0 < s0)
    (M H : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (hM0 : ∀ k, (M k * (M k)ᵀ - s0 • (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)).PosSemidef)
    (hM1 : ∀ k, ‖M k * (M k)ᵀ‖ ≤ s1) (hH : ∀ k, ‖H k * (H k)ᵀ‖ ≤ h) (κ : ℕ → ℝ)
    (hκ0 : ∀ k, 0 < κ k)
    (hκ : ∀ k, (M k * (M k)ᵀ * (M k * (M k)ᵀ + κ k • 1)⁻¹).trace = r k)
    (ha : Tendsto (fun k => κ k * (H k * (H k)ᵀ * (M k * (M k)ᵀ + κ k • 1)⁻¹).trace / d k)
      atTop (𝓝 a)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => γ[d k, r k] {G | ε ≤
      |((H k)ᵀ * (1 - gramProjector (M k * Matrix.of G)) * H k).trace / d k - a|})
      atTop (𝓝 0) := by
  choose U V s hU hV hs hspec hfac using fun k => exists_spectral_factor hs0 (hM0 k) (hM1 k)
  have hs' (k i) : 0 ≤ s k i := hs0.le.trans (hs k i).1
  have hH' (k) : ‖(U k)ᵀ * H k * ((U k)ᵀ * H k)ᵀ‖ ≤ h := by
    have hUu : (U k)ᵀ ∈ unitaryGroup (Fin (d k)) ℝ := by
      rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
        transpose_transpose]
      exact mul_eq_one_comm.1 (hU k)
    have hUu' : U k ∈ unitaryGroup (Fin (d k)) ℝ := by
      rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      exact hU k
    have e : (U k)ᵀ * H k * ((U k)ᵀ * H k)ᵀ = (U k)ᵀ * (H k * (H k)ᵀ) * U k := by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [e, CStarRing.norm_mul_mem_unitary _ hUu', CStarRing.norm_mem_unitary_mul _ hUu]
    exact hH k
  have hkappa (k) : ∑ i, s k i / (s k i + κ k) = r k := by
    have e : (U k)ᵀ * (U k * diagonal (s k) * (U k)ᵀ) * U k = diagonal (s k) := by
      simp only [Matrix.mul_assoc, hU k, Matrix.mul_one]
      simp only [← Matrix.mul_assoc, hU k, Matrix.one_mul]
    rw [← hκ k, hspec k, trace_mul_inv_conj (hU k) (hs' k) (hκ0 k), e]
    simp only [diagonal_apply_eq]
  have ha' : Tendsto (fun k => κ k * (∑ i, ((U k)ᵀ * H k * ((U k)ᵀ * H k)ᵀ) i i /
      (s k i + κ k)) / d k) atTop (𝓝 a) := by
    refine ha.congr fun k => ?_
    rw [hspec k, trace_mul_inv_conj (hU k) (hs' k) (hκ0 k)]
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have h := tendsto_measure_trace_residual_deviation hρ hρ1 hr0 hrd hr hratio s hs0 hs
    (fun k => (U k)ᵀ * H k) hH' κ hκ0 hkappa ha' hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun k => ?_
  have hm : Measurable fun W : Fin (d k) → Fin (r k) → ℝ => fun i j => (V k * Matrix.of W) i j :=
    (continuous_const.matrix_mul continuous_id : Continuous fun W : Fin (d k) → Fin (r k) → ℝ =>
      V k * Matrix.of W).measurable
  have hmap := map_gaussianMatrix_orthogonal_mul (κ := Fin (r k)) (V k) (hV k)
  refine le_trans (measure_mono fun G hG => ?_) ((Measure.le_map_apply hm.aemeasurable _).trans_eq
    (by rw [hmap]))
  simp only [Set.mem_ofPred_eq, Set.preimage_ofPred_eq] at hG ⊢
  rwa [hfac k, trace_residual_rotate (hU k)] at hG

/-- The residual of the random target `H g / √d` is a quadratic form in `g`. -/
private lemma residual_eq_quadForm {d r : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (F : Matrix (Fin d) (Fin r) ℝ) (g : Fin d → ℝ) :
    ((1 - gramProjector F) *ᵥ ((√d)⁻¹ • H *ᵥ g)) ⬝ᵥ
        ((1 - gramProjector F) *ᵥ ((√d)⁻¹ • H *ᵥ g)) =
      g ⬝ᵥ ((Hᵀ * (1 - gramProjector F) * H) *ᵥ g) / d := by
  have hP := (isOrthogonalProjection_gramProjector F).one_sub
  have h := (isStarProjection_matrix_real_iff _).1 hP
  have e (v : Fin d → ℝ) : ((1 - gramProjector F) *ᵥ v) ⬝ᵥ ((1 - gramProjector F) *ᵥ v) =
      v ⬝ᵥ ((1 - gramProjector F) *ᵥ v) := by
    rw [← Matrix.dotProduct_transpose_mulVec, h.1, Matrix.mulVec_mulVec, h.2]
  have hc : (√(d : ℝ))⁻¹ * (√(d : ℝ))⁻¹ = (d : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  rw [e, mulVec_smul, smul_dotProduct, dotProduct_smul]
  rw [smul_smul, hc, smul_eq_mul, inv_mul_eq_div]
  congr 1
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec g, vecMul_transpose]

/-- The quadratic form of the residual concentrates, uniformly in the features. -/
private lemma measure_residual_quadForm_le {d r : ℕ} (hd : 0 < d)
    {H : Matrix (Fin d) (Fin d) ℝ} {h η : ℝ} (hH : ‖H * Hᵀ‖ ≤ h)
    (F : Matrix (Fin d) (Fin r) ℝ) (hη : 0 < η) :
    (Measure.pi fun _ : Fin d => gaussianReal 0 1)
        {g | η ≤ |g ⬝ᵥ ((Hᵀ * (1 - gramProjector F) * H) *ᵥ g) / d -
          (Hᵀ * (1 - gramProjector F) * H).trace / d|} ≤
      ENNReal.ofReal (2 * h ^ 2 / η ^ 2 / d) := by
  set Q := Hᵀ * (1 - gramProjector F) * H with hQ
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hQh : ‖Q‖ ≤ h := by
    have h1 : ‖H‖ * ‖H‖ ≤ h := by
      rw [← CStarRing.norm_self_mul_star, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial]
      exact hH
    have h2 : ‖Hᵀ‖ = ‖H‖ := by
      rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
    refine le_trans ?_ h1
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (norm_mul_le _ _).trans ?_
    rw [h2]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (isOrthogonalProjection_gramProjector F).one_sub.norm_le
  have hF : ∑ i, ∑ j, Q i j ^ 2 ≤ d * h ^ 2 := by
    refine (sum_sq_apply_le_card_mul_sq_norm Q).trans ?_
    rw [Fintype.card_fin]
    gcongr
  have hset : {g : Fin d → ℝ | η ≤ |g ⬝ᵥ (Q *ᵥ g) / d - Q.trace / d|} =
      {g | d * η ≤ |g ⬝ᵥ (Q *ᵥ g) - Q.trace|} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← sub_div, abs_div, Nat.abs_cast,
      le_div_iff₀' hd']
  rw [hset]
  refine (measure_abs_quadForm_sub_trace_ge_le_pi (fun _ => by simp)
    (fun _ => integral_sq_gaussianReal_zero_one) (fun _ => memLp_id_gaussianReal' 4 (by simp))
    le_rfl (fun _ => by rw [integral_pow_four_gaussianReal_zero_one, add_zero]) Q
    (mul_pos hd' hη)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [add_zero]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hF zero_le_two)
    (sq_nonneg _)).trans_eq ?_
  field_simp

/-- The distance from the random target to the span of the features converges. -/
private lemma tendsto_measure_random_residual_deviation {d r : ℕ → ℕ} {a h : ℝ}
    (hd : ∀ k, 0 < d k) (hdtop : Tendsto d atTop atTop)
    (F : ∀ k, (Fin (d k) → Fin (r k) → ℝ) → Matrix (Fin (d k)) (Fin (r k)) ℝ)
    (hF : ∀ k, Measurable (F k)) (H : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (hH : ∀ k, ‖H k * (H k)ᵀ‖ ≤ h)
    (hQ : ∀ η, 0 < η → Tendsto (fun k => γ[d k, r k] {G | η ≤
      |((H k)ᵀ * (1 - gramProjector (F k G)) * H k).trace / d k - a|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => ((Measure.pi fun _ : Fin (d k) => gaussianReal 0 1).prod γ[d k, r k])
      {ω | ε ≤ |((1 - gramProjector (F k ω.2)) *ᵥ ((√(d k))⁻¹ • H k *ᵥ ω.1)) ⬝ᵥ
        ((1 - gramProjector (F k ω.2)) *ᵥ ((√(d k))⁻¹ • H k *ᵥ ω.1)) - a|}) atTop (𝓝 0) := by
  have hbound : Tendsto (fun k => γ[d k, r k] {G | ε / 2 ≤
      |((H k)ᵀ * (1 - gramProjector (F k G)) * H k).trace / d k - a|} +
      ENNReal.ofReal (2 * h ^ 2 / (ε / 2) ^ 2 / d k)) atTop (𝓝 0) := by
    have h0 := ENNReal.tendsto_ofReal
      ((tendsto_const_div_atTop_nhds_zero_nat (2 * h ^ 2 / (ε / 2) ^ 2)).comp hdtop)
    rw [ENNReal.ofReal_zero] at h0
    simpa using (hQ (ε / 2) (by positivity)).add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun _ => zero_le) fun k => ?_
  set γd := Measure.pi fun _ : Fin (d k) => gaussianReal 0 1
  set E : Set ((Fin (d k) → Fin (r k) → ℝ) × (Fin (d k) → ℝ)) :=
    {z | ε / 2 ≤ |z.2 ⬝ᵥ (((H k)ᵀ * (1 - gramProjector (F k z.1)) * H k) *ᵥ z.2) / d k -
      ((H k)ᵀ * (1 - gramProjector (F k z.1)) * H k).trace / d k|} with hE
  have hEm : MeasurableSet E := by
    have hFz : Measurable fun z : (Fin (d k) → Fin (r k) → ℝ) × (Fin (d k) → ℝ) => F k z.1 :=
      (hF k).comp measurable_fst
    have hinv := TauCeti.measurable_matrix_inv.comp
      (hFz.matrix_transpose.matrix_mul hFz)
    have hP := (hFz.matrix_mul hinv).matrix_mul hFz.matrix_transpose
    have hcont : Continuous fun P : Matrix (Fin (d k)) (Fin (d k)) ℝ =>
        (H k)ᵀ * (1 - P) * H k :=
      (continuous_const.matrix_mul (continuous_const.sub continuous_id)).matrix_mul
        continuous_const
    have hQm := hcont.measurable.comp hP
    have hv := hQm.matrix_mulVec (measurable_snd (α := Fin (d k) → Fin (r k) → ℝ)
      (β := Fin (d k) → ℝ))
    have hform := Finset.measurable_sum (Finset.univ : Finset (Fin (d k))) fun i _ =>
      ((measurable_pi_apply i).comp measurable_snd).mul ((measurable_pi_apply i).comp hv)
    exact measurableSet_le measurable_const (continuous_abs.measurable.comp
      ((hform.div_const _).sub (hQm.matrix_trace.div_const _)))
  have hsec : (γd.prod γ[d k, r k]) {ω | ω.swap ∈ E} ≤
      ENNReal.ofReal (2 * h ^ 2 / (ε / 2) ^ 2 / d k) :=
    (measure_prod_swap_le _ _ _).trans (measure_prod_le_of_ae_section_le _ _ hEm
      (ae_of_all _ fun G => measure_residual_quadForm_le (hd k) (hH k) (F k G) (by positivity)))
  refine le_trans (measure_mono (t := Prod.snd ⁻¹' {G | ε / 2 ≤
      |((H k)ᵀ * (1 - gramProjector (F k G)) * H k).trace / d k - a|} ∪ {ω | ω.swap ∈ E})
    fun ω hω => ?_) ((measure_union_le _ _).trans (add_le_add ?_ hsec))
  · by_contra hc
    rw [Set.mem_union, not_or] at hc
    simp only [hE, Set.mem_preimage, Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap,
      not_le] at hc hω
    rw [residual_eq_quadForm] at hω
    exact hω.not_gt ((abs_sub_le _ _ a).trans_lt (by linarith [hc.1, hc.2]))
  · exact (measurePreserving_snd.measure_preimage_le _)

/-- **Ridgeless regression on Gaussian features of any covariance** (the limit of Zavatone-Veth,
equations (12.22)–(12.23), second case, for a random target). The target is `H g / √d` with `g`
standard Gaussian, the features are `M G`, `n = r k` of them, with `mm k` samples. If
`n / mm → δ < 1`, `n / d → ρ < 1`, `κ` solves `tr (M Mᵀ (M Mᵀ + κ)⁻¹) = n` and
`κ tr (H Hᵀ (M Mᵀ + κ)⁻¹) / d → a`, then the risk converges in probability to
`a / (1 - δ) + σ² δ / (1 - δ)`. -/
theorem tendsto_measure_anisotropicRisk_deviation {mm d r : ℕ → ℕ} {δ ρ a h s0 s1 : ℝ}
    (σ_sq : ℝ) (hδ1 : δ < 1) (hnm : ∀ k, r k ≤ mm k)
    (hδ : Tendsto (fun k => (r k : ℝ) / (mm k : ℝ)) atTop (𝓝 δ)) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hr0 : ∀ k, 0 < r k) (hrd : ∀ k, r k ≤ d k) (hr : Tendsto r atTop atTop)
    (hratio : Tendsto (fun k => (r k : ℝ) / (d k : ℝ)) atTop (𝓝 ρ)) (hs0 : 0 < s0)
    (M H : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (hM0 : ∀ k, (M k * (M k)ᵀ - s0 • (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ)).PosSemidef)
    (hM1 : ∀ k, ‖M k * (M k)ᵀ‖ ≤ s1) (hH : ∀ k, ‖H k * (H k)ᵀ‖ ≤ h) (κ : ℕ → ℝ)
    (hκ0 : ∀ k, 0 < κ k)
    (hκ : ∀ k, (M k * (M k)ᵀ * (M k * (M k)ᵀ + κ k • 1)⁻¹).trace = r k)
    (ha : Tendsto (fun k => κ k * (H k * (H k)ᵀ * (M k * (M k)ᵀ + κ k • 1)⁻¹).trace / d k)
      atTop (𝓝 a)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (γ[mm k, d k].prod
        ((Measure.pi fun _ : Fin (d k) => gaussianReal 0 1).prod γ[d k, r k]))
      {x | ε ≤ |conditionalRisk σ_sq ((√(d k))⁻¹ • H k *ᵥ x.2.1) (Matrix.of x.1)
          (M k * Matrix.of x.2.2) - (a / (1 - δ) + σ_sq * (δ / (1 - δ)))|}) atTop (𝓝 0) := by
  have hF (k) : Measurable fun G : Fin (d k) → Fin (r k) → ℝ => M k * Matrix.of G :=
    (continuous_const.matrix_mul continuous_id : Continuous fun G : Fin (d k) → Fin (r k) → ℝ =>
      M k * Matrix.of G).measurable
  have hres := fun η (hη : 0 < η) => tendsto_measure_random_residual_deviation
    (a := a) (fun k => (hr0 k).trans_le (hrd k)) (tendsto_atTop_mono hrd hr)
    (fun k G => M k * Matrix.of G) hF H hH
    (fun η hη => tendsto_measure_trace_residual_deviation_of_covariance hρ hρ1 hr0 hrd hr hratio
      hs0 M H hM0 hM1 hH κ hκ0 hκ ha hη) hη
  refine tendsto_measure_risk_deviation_of_residual (mm := mm) (nn := r) (n0 := d) σ_sq hδ1 hr0
    hnm hrd hr hδ
    (fun k => (Measure.pi fun _ : Fin (d k) => gaussianReal 0 1).prod γ[d k, r k])
    (fun k ω => (√(d k))⁻¹ • H k *ᵥ ω.1) (fun k ω => M k * Matrix.of ω.2)
    (fun k => (by fun_prop : Continuous fun ω : (Fin (d k) → ℝ) × (Fin (d k) → Fin (r k) → ℝ) =>
      (√(d k))⁻¹ • H k *ᵥ ω.1).measurable)
    (fun k => (hF k).comp measurable_snd) (fun k => ?_) hres hε
  exact (Measure.quasiMeasurePreserving_snd
    (μ := Measure.pi fun _ : Fin (d k) => gaussianReal 0 1) (ν := γ[d k, r k])).ae
    (ae_isUnit_det_gram_mul_gaussian hs0 (hM0 k) (hrd k))

end LinearRegression.DoubleDescent

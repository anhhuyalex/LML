/-
Copyright (c) 2027 Anh H. Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh H. Nguyen
-/
module

public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.BiasProjector
public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.FitErrorConcentration
public import
  LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.GramSmallestSingularValue
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProdRealSection
public import
  LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ProductScaleZeroTemperature
public import TauCeti.Analysis.Matrix.MeasurableSpace
public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.MatrixOps
public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.ExpSq
public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.RandomMatrixFoundations

/-!
# The evidence scale of Gaussian data with a linear teacher

Let `Z` be a `p × n` standard Gaussian matrix, `X = Z / √n`, `y = X β + η ξ` with standard Gaussian
noise `ξ`, `‖β‖² / n → q` and `n / p → α > 1`. Then `s = yᵀ (X Xᵀ)⁻¹ y / p`, the only statistic of
the data entering the large-width network variance, tends in probability to
`q + η² α / (α - 1)`.

## Main results

* `LinearRegression.DoubleDescent.tendsto_measure_evidenceScale_deviation`: the limit.
* `LinearRegression.DoubleDescent.tendsto_measure_networkVariance_deviation`: hence the factor
  multiplying the residual covariance in the zero-temperature variance of a deep linear network
  tends in probability to the root of `R = ∏ ℓ, (1 + (σ / R - 1) / a ℓ)`.

## References

* J. A. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural
  networks*, PhD thesis, Harvard University, 2024, Proposition 13.1.1: the thesis obtains this value
  inside its replica computation.
-/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace LinearRegression.DoubleDescent

/-- Standard Gaussian `n × p` matrices. -/
local notation "γ[" n ", " p "]" =>
  (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p => gaussianReal 0 1)

/-- The standard Gaussian law of the noise. -/
local notation "N[" p "]" => (Measure.pi fun _ : Fin p => gaussianReal 0 1)

/-- A large error of the signal term forces a large error of the projector residual. -/
private lemma le_of_signal_deviation {n p : ℕ} (hp : 0 < p) (hn : 0 < n) (β : Fin n → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) {α q ε r : ℝ} (hα : 0 < α) (hr : (n : ℝ) / p < α + 1)
    (hm : |(n : ℝ) / p * (((√(n : ℝ))⁻¹ • β) ⬝ᵥ ((√(n : ℝ))⁻¹ • β) - (1 - (p : ℝ) / n) *
      (((√(n : ℝ))⁻¹ • β) ⬝ᵥ ((√(n : ℝ))⁻¹ • β))) - q| < ε / 2)
    (hW : ε ≤ |β ⬝ᵥ (P *ᵥ β) / p - q|)
    (hr' : r = ((√(n : ℝ))⁻¹ • β) ⬝ᵥ ((√(n : ℝ))⁻¹ • β) -
      ((√(n : ℝ))⁻¹ • β) ⬝ᵥ (P *ᵥ ((√(n : ℝ))⁻¹ • β))) :
    ε / (2 * (α + 1)) ≤ |r - (1 - (p : ℝ) / n) *
      (((√(n : ℝ))⁻¹ • β) ⬝ᵥ ((√(n : ℝ))⁻¹ • β))| := by
  set θ := (√(n : ℝ))⁻¹ • β with hθ
  have h2 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hT : β ⬝ᵥ (P *ᵥ β) / p = (n : ℝ) / p * (θ ⬝ᵥ (P *ᵥ θ)) := by
    have hβθ : β = √(n : ℝ) • θ := by
      rw [hθ, smul_inv_smul₀]
      exact Real.sqrt_ne_zero'.2 (by exact_mod_cast hn)
    conv_lhs => rw [hβθ]
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← mul_assoc (√(n : ℝ)), Real.mul_self_sqrt (Nat.cast_nonneg _)]
    ring
  by_contra hnot
  rw [not_le, hr'] at hnot
  have hn0 : (0 : ℝ) ≤ (n : ℝ) / p := by positivity
  have key : |(n : ℝ) / p * (θ ⬝ᵥ θ - θ ⬝ᵥ (P *ᵥ θ) - (1 - (p : ℝ) / n) * (θ ⬝ᵥ θ))| ≤
      ε / 2 := by
    rw [abs_mul, abs_of_nonneg hn0]
    refine (mul_le_mul hr.le hnot.le (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  rw [hT] at hW
  have := abs_sub_le ((n : ℝ) / p * (θ ⬝ᵥ (P *ᵥ θ)))
    ((n : ℝ) / p * (θ ⬝ᵥ θ - (1 - (p : ℝ) / n) * (θ ⬝ᵥ θ))) q
  have e : (n : ℝ) / p * (θ ⬝ᵥ (P *ᵥ θ)) -
      (n : ℝ) / p * (θ ⬝ᵥ θ - (1 - (p : ℝ) / n) * (θ ⬝ᵥ θ)) =
      -((n : ℝ) / p * (θ ⬝ᵥ θ - θ ⬝ᵥ (P *ᵥ θ) - (1 - (p : ℝ) / n) * (θ ⬝ᵥ θ))) := by ring
  rw [e, abs_neg] at this
  linarith

/-- The signal term `βᵀ P β / p`, with `P` the projector onto the column space of `W`. -/
private lemma tendsto_measureReal_signal_deviation {n p : ℕ → ℕ} {α q ε : ℝ} (hα : 0 < α)
    (hpn : ∀ k, p k ≤ n k) (hp : Tendsto p atTop atTop)
    (hratio : Tendsto (fun k => (n k : ℝ) / p k) atTop (𝓝 α)) (β : ∀ k, Fin (n k) → ℝ)
    (hβ : Tendsto (fun k => β k ⬝ᵥ β k / n k) atTop (𝓝 q)) (hε : 0 < ε) :
    Tendsto (fun k => γ[n k, p k].real {W |
      ε ≤ |β k ⬝ᵥ ((Matrix.of W).gramProjector *ᵥ β k) / p k - q|}) atTop (𝓝 0) := by
  have hp0 : ∀ᶠ k in atTop, 0 < p k := hp.eventually_gt_atTop 0
  set θ : ∀ k, Fin (n k) → ℝ := fun k => (√(n k : ℝ))⁻¹ • β k with hθ
  have hθθ (k : ℕ) : θ k ⬝ᵥ θ k = β k ⬝ᵥ β k / n k := by
    simp only [hθ, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _), inv_mul_eq_div]
  obtain ⟨M, hM⟩ := hβ.bddAbove_range
  have hM' (k : ℕ) : θ k ⬝ᵥ θ k ≤ max M 1 :=
    (hθθ k).trans_le ((hM ⟨k, rfl⟩).trans (le_max_left _ _))
  -- the ratio `n / p` and the mean of the signal term
  have hmean : Tendsto (fun k => (n k : ℝ) / p k *
      (θ k ⬝ᵥ θ k - (1 - (p k : ℝ) / n k) * (θ k ⬝ᵥ θ k))) atTop (𝓝 q) := by
    refine hβ.congr' (hp0.mono fun k hk => ?_)
    have h1 : (p k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have h2 : (n k : ℝ) ≠ 0 := by exact_mod_cast (hk.trans_le (hpn k)).ne'
    dsimp only
    rw [hθθ]
    field_simp
    ring
  have hδ : (0 : ℝ) < ε / (2 * (α + 1)) := by positivity
  have hres := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_measure_resid_deviation n p hpn hp (M := max M 1)
      (lt_max_of_lt_right one_pos) hδ θ hM')
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ (by simpa using hres)
  filter_upwards [hp0, hratio.eventually_lt_const (lt_add_one α),
    (Metric.tendsto_nhds.1 hmean) (ε / 2) (half_pos hε)] with k hk hr hm
  refine measureReal_mono (fun W hW => ?_) (measure_ne_top _ _)
  simp only [Set.mem_ofPred_eq] at hW ⊢
  exact le_of_signal_deviation hk (hk.trans_le (hpn k)) (β k) (Matrix.of W).gramProjector hα hr
    (by simpa only [hθ, Real.dist_eq] using hm) hW
    (dotProduct_one_sub_gramProjector_mulVec_self (Matrix.of W) _)

/-- The squared norm of `(Aᵀ A)⁻¹ Aᵀ b` is at most `‖(Aᵀ A)⁻¹‖ ‖b‖²`. -/
private lemma dotProduct_self_inv_gram_mulVec_le {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (hA : IsUnit (Aᵀ * A).det) (b : Fin n → ℝ) :
    ((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ b)) ⬝ᵥ ((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ b)) ≤ ‖(Aᵀ * A)⁻¹‖ * (b ⬝ᵥ b) := by
  set B : Matrix (Fin p) (Fin n) ℝ := (Aᵀ * A)⁻¹ * Aᵀ with hB
  have hsymm : ((Aᵀ * A)⁻¹)ᵀ = (Aᵀ * A)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_mul, transpose_transpose]
  have hBB : B * Bᴴ = (Aᵀ * A)⁻¹ := by
    rw [hB, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose, hsymm,
      Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, mul_nonsing_inv _ hA, Matrix.mul_one]
  have hnorm : ‖B‖ ^ 2 = ‖(Aᵀ * A)⁻¹‖ := by
    have h := l2_opNorm_conjTranspose_mul_self Bᴴ
    rw [conjTranspose_conjTranspose, l2_opNorm_conjTranspose] at h
    rw [← hBB, h, sq]
  have h := l2_opNorm_mulVec B (WithLp.toLp 2 b)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, hnorm, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h2
  rw [mulVec_mulVec]
  simpa only [dotProduct, ← sq, hB] using h2

/-- A centred Gaussian linear functional of the noise, by Chebyshev's inequality. -/
private lemma measure_le_abs_const_mul_dotProduct_le {p : ℕ} (v : Fin p → ℝ) (c : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    N[p] {ξ | ε ≤ |c * (ξ ⬝ᵥ v)|} ≤ ENNReal.ofReal (c ^ 2 * (v ⬝ᵥ v) / ε ^ 2) := by
  have hv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hlaw : (N[p]).map (fun ξ => c * (ξ ⬝ᵥ v)) =
      gaussianReal 0 (⟨c ^ 2, sq_nonneg c⟩ * (v ⬝ᵥ v).toNNReal) := by
    have hd : Measurable fun ξ : Fin p → ℝ => v ⬝ᵥ ξ := by
      unfold dotProduct
      fun_prop
    have e : (fun ξ : Fin p → ℝ => c * (ξ ⬝ᵥ v)) = (c * ·) ∘ fun ξ => v ⬝ᵥ ξ := by
      funext ξ
      simp [dotProduct_comm]
    rw [e, ← Measure.map_map (by fun_prop) hd, map_dotProduct_pi_gaussianReal,
      gaussianReal_map_const_mul, mul_zero]
    rfl
  have hm : Measurable fun ξ : Fin p → ℝ => c * (ξ ⬝ᵥ v) := by
    unfold dotProduct
    fun_prop
  have hset : MeasurableSet {y : ℝ | ε ≤ |y|} :=
    measurableSet_le measurable_const (by fun_prop)
  have h := meas_ge_le_variance_div_sq (μ := gaussianReal 0
    (⟨c ^ 2, sq_nonneg c⟩ * (v ⬝ᵥ v).toNNReal)) (X := id) (memLp_id_gaussianReal 2) hε
  simp only [id_eq, integral_id_gaussianReal, sub_zero, variance_id_gaussianReal] at h
  rw [← hlaw, Measure.map_apply hm hset] at h
  refine h.trans_eq ?_
  exact congrArg (fun t => ENNReal.ofReal (c ^ 2 * t / ε ^ 2)) (Real.coe_toNNReal _ hv)

/-- The cross term for a fixed design with `‖(Aᵀ A)⁻¹‖ ≤ C / n`. -/
private lemma measureReal_cross_section_le {n p : ℕ} (η : ℝ) (hp : 0 < p) (hn : 0 < n)
    (A : Matrix (Fin n) (Fin p) ℝ) (hA : IsUnit (Aᵀ * A).det) {C ε : ℝ}
    (hbound : ‖(Aᵀ * A)⁻¹‖ ≤ C / n) (hC : 0 < C) (β : Fin n → ℝ) (hε : 0 < ε) :
    (N[p]).real {ξ | ε ≤ |2 * η * √(n : ℝ) / p * (ξ ⬝ᵥ ((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ β)))|} ≤
      4 * η ^ 2 * C / ε ^ 2 * (β ⬝ᵥ β / n * ((n : ℝ) / p) * ((p : ℝ))⁻¹) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hpk : (0 : ℝ) < p := by exact_mod_cast hp
  have hββ : 0 ≤ β ⬝ᵥ β := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  set v := (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ β) with hv
  refine ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((measure_le_abs_const_mul_dotProduct_le v _ hε).trans (ENNReal.ofReal_le_ofReal ?_))
  have hvv : v ⬝ᵥ v ≤ C / n * (β ⬝ᵥ β) :=
    (dotProduct_self_inv_gram_mulVec_le _ hA _).trans (mul_le_mul_of_nonneg_right hbound hββ)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvv (sq_nonneg _))
    (sq_nonneg _)).trans_eq ?_
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hn0.le]
  field_simp
  ring

/-- The noise–signal cross term tends to zero in probability. -/
private lemma tendsto_measureReal_cross {n p : ℕ → ℕ} {α q ε : ℝ} (η : ℝ) (hα : 1 < α)
    (hpn : ∀ k, p k ≤ n k) (hp0 : ∀ k, 0 < p k) (hp : Tendsto p atTop atTop)
    (hratio : Tendsto (fun k => (n k : ℝ) / p k) atTop (𝓝 α)) (β : ∀ k, Fin (n k) → ℝ)
    (hβ : Tendsto (fun k => β k ⬝ᵥ β k / n k) atTop (𝓝 q)) (hε : 0 < ε) :
    Tendsto (fun k => (γ[n k, p k].prod N[p k]).real {x |
      ε ≤ |2 * η * √(n k : ℝ) / p k * (x.2 ⬝ᵥ (((Matrix.of x.1)ᵀ * Matrix.of x.1)⁻¹ *ᵥ
        ((Matrix.of x.1)ᵀ *ᵥ β k)))|}) atTop (𝓝 0) := by
  have hn : Tendsto n atTop atTop := tendsto_atTop_mono hpn hp
  have hinv : Tendsto (fun k => (p k : ℝ) / n k) atTop (𝓝 α⁻¹) :=
    (hratio.inv₀ (by linarith)).congr fun k => inv_div _ _
  obtain ⟨C, hC, hbad⟩ := exists_tendsto_measure_norm_inv_gram (inv_lt_one_of_one_lt₀ hα)
    (.of_forall hpn) hn hinv
  set K : ℕ → ℝ := fun k => 4 * η ^ 2 * C / ε ^ 2 *
    (β k ⬝ᵥ β k / n k * ((n k : ℝ) / p k) * ((p k : ℝ))⁻¹) with hK
  have hK0 : Tendsto K atTop (𝓝 0) := by
    have := (hβ.mul hratio).mul
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hp))
    simpa [hK, Function.comp_def] using this.const_mul (4 * η ^ 2 * C / ε ^ 2)
  have hbad' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hbad
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun k => ?_)
    (by simpa [Function.comp_def, measureReal_def] using hbad'.add hK0)
  have hn0 : (0 : ℝ) < n k := by exact_mod_cast (hp0 k).trans_le (hpn k)
  have hpk : (0 : ℝ) < p k := by exact_mod_cast hp0 k
  have hKk : 0 ≤ K k := by
    have : 0 ≤ β k ⬝ᵥ β k := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    positivity
  set bad : Set (Fin (n k) → Fin (p k) → ℝ) :=
    {W | C / (n k : ℝ) < ‖((Matrix.of W)ᵀ * Matrix.of W)⁻¹‖} with hbadk
  set sing : Set (Fin (n k) → Fin (p k) → ℝ) :=
    {W | ¬ IsUnit ((Matrix.of W)ᵀ * Matrix.of W).det} with hsing
  have hsing0 : γ[n k, p k].real sing = 0 := by
    rw [measureReal_def, ae_iff.1 (ae_isUnit_det_gram_gaussianMatrix (p k) (n k) (hpn k)),
      ENNReal.toReal_zero]
  have hmeas : MeasurableSet {x : (Fin (n k) → Fin (p k) → ℝ) × (Fin (p k) → ℝ) |
      ε ≤ |2 * η * √(n k : ℝ) / p k * (x.2 ⬝ᵥ (((Matrix.of x.1)ᵀ * Matrix.of x.1)⁻¹ *ᵥ
        ((Matrix.of x.1)ᵀ *ᵥ β k)))|} := by
    have hA : Measurable fun x : (Fin (n k) → Fin (p k) → ℝ) × (Fin (p k) → ℝ) =>
        (Matrix.of x.1 : Matrix (Fin (n k)) (Fin (p k)) ℝ) :=
      Measurable.of_eval_matrix _ fun i j => by
        simp only [of_apply]
        fun_prop
    refine measurableSet_le measurable_const (Measurable.norm (measurable_const.mul
      (Measurable.dotProduct measurable_snd (Measurable.matrix_mulVec
        (TauCeti.measurable_matrix_inv.comp (Measurable.matrix_mul
          (Measurable.matrix_transpose hA) hA))
        (Measurable.matrix_mulVec (Measurable.matrix_transpose hA) measurable_const)))))
  refine (measureReal_prod_le_add hmeas.nullMeasurableSet (bad ∪ sing) hKk fun W hWE => ?_).trans
    (add_le_add ((measureReal_union_le _ _).trans (by rw [hsing0, add_zero]; exact le_rfl)) le_rfl)
  rw [Set.mem_union, not_or] at hWE
  obtain ⟨hWbad, hW⟩ := hWE
  simp only [hsing, Set.mem_ofPred_eq, not_not] at hW
  exact measureReal_cross_section_le η (hp0 k) ((hp0 k).trans_le (hpn k)) (Matrix.of W) hW
    (not_lt.1 hWbad) hC (β k) hε

/-- Sandwich bound for `n ξᵀ (Wᵀ W)⁻¹ ξ / p`. -/
private lemma measureReal_noise_le {n p : ℕ} (hp : 0 < p) (hpn : p ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) :
    (γ[n, p].prod N[p]).real {x |
      ¬ ((n : ℝ) / ((n - p + 1 : ℕ) : ℝ) * ((1 - δ) / (1 + δ)) ≤
          (n : ℝ) / p * (x.2 ⬝ᵥ (((Matrix.of x.1)ᵀ * Matrix.of x.1)⁻¹ *ᵥ x.2)) ∧
        (n : ℝ) / p * (x.2 ⬝ᵥ (((Matrix.of x.1)ᵀ * Matrix.of x.1)⁻¹ *ᵥ x.2)) ≤
          (n : ℝ) / ((n - p + 1 : ℕ) : ℝ) * ((1 + δ) / (1 - δ)))} ≤
      60 / (δ ^ 4 * ((n - p + 1 : ℕ) : ℝ) ^ 2) + 60 / (δ ^ 4 * (p : ℝ) ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have hν : n - (m + 1) + 1 = n - m := by omega
  rw [hν]
  have h := measure_quadForm_inv_gram_deviation_le (p := n) (q := m) hpn hδ hδ1
  have hpos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - m)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (measure_mono ?_) h)
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx ⊢
  refine fun hgood => hx ?_
  obtain ⟨h1, h2⟩ := hgood
  have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hnm : (0 : ℝ) ≤ (n : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
  have h1δ : 0 < 1 - δ := by linarith
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 hnm)
    field_simp
  · refine (mul_le_mul_of_nonneg_left h2 hnm).trans_eq ?_
    field_simp

/-- The factors `(1 ∓ δ) / (1 ± δ)` change `r` by little for small `δ`. -/
private lemma exists_sandwich_tolerance (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ r - ε < r * ((1 - δ) / (1 + δ)) ∧
      r * ((1 + δ) / (1 - δ)) < r + ε := by
  have hc1 : ContinuousAt (fun δ : ℝ => r * ((1 - δ) / (1 + δ))) 0 :=
    continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
  have hc2 : ContinuousAt (fun δ : ℝ => r * ((1 + δ) / (1 - δ))) 0 :=
    continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
  have h1 := hc1.eventually_const_lt (u := r - ε) (by simpa using hε)
  have h2 := hc2.eventually_lt_const (u := r + ε) (by simpa using hε)
  have h3 : ∀ᶠ δ : ℝ in 𝓝 0, δ < 1 := eventually_lt_nhds one_pos
  obtain ⟨δ, ⟨⟨a, b⟩, c⟩, d⟩ := ((((h1.and h2).and h3).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact ⟨δ, d, c, a, b⟩

/-- `n / (n - p + 1) → α / (α - 1)`, and `n - p + 1 → ∞`. -/
private lemma tendsto_div_sub_add_one {n p : ℕ → ℕ} {α : ℝ} (hα : 1 < α) (hpn : ∀ k, p k ≤ n k)
    (hp0 : ∀ k, 0 < p k) (hp : Tendsto p atTop atTop)
    (hratio : Tendsto (fun k => (n k : ℝ) / p k) atTop (𝓝 α)) :
    Tendsto (fun k => (n k : ℝ) / ((n k - p k + 1 : ℕ) : ℝ)) atTop (𝓝 (α / (α - 1))) ∧
      Tendsto (fun k => ((n k - p k + 1 : ℕ) : ℝ)) atTop atTop := by
  have hα0 : α ≠ 0 := by positivity
  have hα1 : α - 1 ≠ 0 := by linarith
  set ν : ℕ → ℝ := fun k => ((n k - p k + 1 : ℕ) : ℝ) with hν
  have hνn : Tendsto (fun k => ν k / n k) atTop (𝓝 (1 - α⁻¹)) := by
    have h1 : Tendsto (fun k => (p k : ℝ) / n k) atTop (𝓝 α⁻¹) :=
      (hratio.inv₀ hα0).congr fun k => inv_div _ _
    have h2 : Tendsto (fun k => ((n k : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono hpn hp))
    have h := (h1.const_sub 1).add h2
    rw [add_zero] at h
    refine h.congr fun k => ?_
    have hn0 : (n k : ℝ) ≠ 0 := by exact_mod_cast ((hp0 k).trans_le (hpn k)).ne'
    simp only [hν, Nat.cast_add, Nat.cast_sub (hpn k), Nat.cast_one]
    field_simp
  have h1α : 1 - α⁻¹ ≠ 0 := by
    rw [sub_ne_zero, ne_comm, Ne, inv_eq_one]
    linarith
  have hnν : Tendsto (fun k => (n k : ℝ) / ν k) atTop (𝓝 (α / (α - 1))) := by
    have h := hνn.inv₀ h1α
    rw [show (1 - α⁻¹)⁻¹ = α / (α - 1) by field_simp] at h
    exact h.congr fun k => inv_div _ _
  have hνtop : Tendsto ν atTop atTop := by
    refine Filter.Tendsto.atTop_mul_pos (C := 1 - α⁻¹) ?_
      (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono hpn hp)) hνn |>.congr fun k => ?_
    · exact sub_pos.2 (inv_lt_one_of_one_lt₀ hα)
    · have hn0 : (n k : ℝ) ≠ 0 := by exact_mod_cast ((hp0 k).trans_le (hpn k)).ne'
      simp only [Function.comp_apply]
      field_simp
  exact ⟨hnν, hνtop⟩

/-- The noise term tends to `η² α / (α - 1)` in probability. -/
private lemma tendsto_measureReal_noise_deviation {n p : ℕ → ℕ} {α ε : ℝ} (η : ℝ) (hα : 1 < α)
    (hpn : ∀ k, p k ≤ n k) (hp0 : ∀ k, 0 < p k) (hp : Tendsto p atTop atTop)
    (hratio : Tendsto (fun k => (n k : ℝ) / p k) atTop (𝓝 α)) (hε : 0 < ε) :
    Tendsto (fun k => (γ[n k, p k].prod N[p k]).real {x |
      ε ≤ |η ^ 2 * ((n k : ℝ) / p k *
        (x.2 ⬝ᵥ (((Matrix.of x.1)ᵀ * Matrix.of x.1)⁻¹ *ᵥ x.2))) - η ^ 2 * (α / (α - 1))|})
      atTop (𝓝 0) := by
  have hα1 : α - 1 ≠ 0 := by linarith
  set ν : ℕ → ℝ := fun k => ((n k - p k + 1 : ℕ) : ℝ) with hν
  have hpR : Tendsto (fun k => (p k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hp
  obtain ⟨hnν, hνtop⟩ := tendsto_div_sub_add_one hα hpn hp0 hp hratio
  -- choose the tolerance of the sandwich
  set ε' : ℝ := ε / (η ^ 2 + 1) with hε'
  have hε'0 : 0 < ε' := by positivity
  set r := α / (α - 1) with hr
  have hr0 : 0 < r := div_pos (by linarith) (by linarith)
  obtain ⟨δ, hδ0, hδ1, hlo, hhi⟩ := exists_sandwich_tolerance r (half_pos hε'0)
  have hbound : Tendsto (fun k => 60 / (δ ^ 4 * ν k ^ 2) + 60 / (δ ^ 4 * (p k : ℝ) ^ 2))
      atTop (𝓝 0) := by
    have h (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) :
        Tendsto (fun k => 60 / (δ ^ 4 * f k ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (((tendsto_pow_atTop two_ne_zero).comp hf).const_mul_atTop
        (pow_pos hδ0 4))
    simpa using (h ν hνtop).add (h _ hpR)
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hbound
  have hlim1 := (hnν.mul_const ((1 - δ) / (1 + δ))).eventually_const_lt hlo
  have hlim2 := (hnν.mul_const ((1 + δ) / (1 - δ))).eventually_lt_const hhi
  filter_upwards [hlim1, hlim2] with k h1 h2
  refine le_trans (measureReal_mono (fun x hx => ?_) (measure_ne_top _ _))
    (measureReal_noise_le (hp0 k) (hpn k) hδ0 hδ1)
  simp only [Set.mem_ofPred_eq] at hx ⊢
  refine fun ⟨a, b⟩ => absurd hx (not_le.2 ?_)
  set Q := (n k : ℝ) / p k * (x.2 ⬝ᵥ (((Matrix.of x.1)ᵀ * Matrix.of x.1)⁻¹ *ᵥ x.2)) with hQ
  have hQr : |Q - r| ≤ ε' / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg η)]
  refine lt_of_le_of_lt (mul_le_mul (le_add_of_nonneg_right zero_le_one) hQr (abs_nonneg _)
    (by positivity)) ?_
  rw [hε']
  field_simp
  linarith

/-- The evidence scale splits into signal, cross and noise terms. -/
private lemma teacher_scale_decomposition {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (hA : IsUnit (Aᵀ * A).det) (b : Fin n → ℝ) (ξ : Fin p → ℝ) (η : ℝ) (hn : (0 : ℝ) < n)
    (hp : (0 : ℝ) < p) :
    (((√(n : ℝ))⁻¹ • Aᵀ) *ᵥ b + η • ξ) ⬝ᵥ
        ((((√(n : ℝ))⁻¹ • Aᵀ) * ((√(n : ℝ))⁻¹ • Aᵀ)ᵀ)⁻¹ *ᵥ
          (((√(n : ℝ))⁻¹ • Aᵀ) *ᵥ b + η • ξ)) / p =
      b ⬝ᵥ (A.gramProjector *ᵥ b) / p +
        2 * η * √(n : ℝ) / p * (ξ ⬝ᵥ ((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ b))) +
        η ^ 2 * ((n : ℝ) / p * (ξ ⬝ᵥ ((Aᵀ * A)⁻¹ *ᵥ ξ))) := by
  have hc : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 hn
  have hc2 : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn.le
  set G := Aᵀ * A with hG
  have hsymm : (G⁻¹)ᵀ = G⁻¹ := by rw [transpose_nonsing_inv, hG, transpose_mul,
    transpose_transpose]
  have hinv : (((√(n : ℝ))⁻¹ • Aᵀ) * ((√(n : ℝ))⁻¹ • Aᵀ)ᵀ)⁻¹ = (n : ℝ) • G⁻¹ := by
    have e : ((√(n : ℝ))⁻¹ • Aᵀ) * ((√(n : ℝ))⁻¹ • Aᵀ)ᵀ = (n : ℝ)⁻¹ • G := by
      rw [transpose_smul, transpose_transpose, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        ← mul_inv, hc2]
    refine inv_eq_right_inv ?_
    rw [e, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hn.ne', one_smul,
      mul_nonsing_inv _ hA]
  have hP : b ⬝ᵥ (A.gramProjector *ᵥ b) = (Aᵀ *ᵥ b) ⬝ᵥ (G⁻¹ *ᵥ (Aᵀ *ᵥ b)) := by
    rw [gramProjector_def, ← hG, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose]
  have hsw : (Aᵀ *ᵥ b) ⬝ᵥ (G⁻¹ *ᵥ ξ) = ξ ⬝ᵥ (G⁻¹ *ᵥ (Aᵀ *ᵥ b)) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsymm, dotProduct_comm]
  rw [hinv, hP, smul_mulVec, smul_mulVec, mulVec_add, mulVec_smul, mulVec_smul]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hsw]
  have hn' : (n : ℝ) = √(n : ℝ) ^ 2 := by rw [sq, hc2]
  set c := √(n : ℝ) with hcd
  rw [hn']
  field_simp
  ring

/-- **The evidence scale of a noisy linear teacher** converges in probability. The design is
`X = Wᵀ / √n` with `W` an `n × p` Gaussian matrix and the targets are `y = X β + η ξ`. -/
theorem tendsto_measure_evidenceScale_deviation {n p : ℕ → ℕ} {α q η ε : ℝ} (hα : 1 < α)
    (hpn : ∀ k, p k ≤ n k) (hp0 : ∀ k, 0 < p k) (hp : Tendsto p atTop atTop)
    (hratio : Tendsto (fun k => (n k : ℝ) / p k) atTop (𝓝 α)) (β : ∀ k, Fin (n k) → ℝ)
    (hβ : Tendsto (fun k => β k ⬝ᵥ β k / n k) atTop (𝓝 q)) (hε : 0 < ε) :
    Tendsto (fun k => (γ[n k, p k].prod N[p k]).real {x |
      ε ≤ |(((√(n k : ℝ))⁻¹ • (Matrix.of x.1)ᵀ) *ᵥ β k + η • x.2) ⬝ᵥ
            ((((√(n k : ℝ))⁻¹ • (Matrix.of x.1)ᵀ) *
                ((√(n k : ℝ))⁻¹ • (Matrix.of x.1)ᵀ)ᵀ)⁻¹ *ᵥ
              (((√(n k : ℝ))⁻¹ • (Matrix.of x.1)ᵀ) *ᵥ β k + η • x.2)) / p k -
          (q + η ^ 2 * (α / (α - 1)))|}) atTop (𝓝 0) := by
  have hε3 : 0 < ε / 3 := by positivity
  have h1 := tendsto_measureReal_signal_deviation (by linarith : 0 < α) hpn hp hratio β hβ hε3
  have h2 := tendsto_measureReal_cross η hα hpn hp0 hp hratio β hβ hε3
  have h3 := tendsto_measureReal_noise_deviation η hα hpn hp0 hp hratio hε3
  have hsum := (h1.add h2).add h3
  simp only [add_zero] at hsum
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun k => ?_) hsum
  set S1 : Set (Fin (n k) → Fin (p k) → ℝ) :=
    {W | ε / 3 ≤ |β k ⬝ᵥ ((Matrix.of W).gramProjector *ᵥ β k) / p k - q|} with hS1
  have hfst : (γ[n k, p k].prod N[p k]).real (Prod.fst ⁻¹' S1) = γ[n k, p k].real S1 := by
    rw [measureReal_def, measureReal_def, ← Set.prod_univ, Measure.prod_prod, measure_univ,
      mul_one]
  rw [← hfst]
  have hae : ∀ᵐ x ∂γ[n k, p k].prod N[p k], IsUnit ((Matrix.of x.1)ᵀ * Matrix.of x.1).det :=
    Measure.quasiMeasurePreserving_fst.ae
      (ae_isUnit_det_gram_gaussianMatrix (p k) (n k) (hpn k))
  have hn0 : (0 : ℝ) < n k := by exact_mod_cast (hp0 k).trans_le (hpn k)
  have hpk : (0 : ℝ) < p k := by exact_mod_cast hp0 k
  refine le_trans ?_ (add_le_add (add_le_add (le_refl _) (le_refl _)) (le_refl _))
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  filter_upwards [hae] with x hx hmem
  change ε ≤ |_| at hmem
  rw [teacher_scale_decomposition (Matrix.of x.1) hx (β k) x.2 η hn0 hpk] at hmem
  by_contra hnot
  simp only [Set.mem_union, Set.mem_preimage, hS1, Set.mem_ofPred_eq, not_or, not_le] at hnot
  obtain ⟨⟨a, b⟩, c⟩ := hnot
  refine absurd hmem (not_le.2 ?_)
  refine lt_of_le_of_lt (le_of_eq (congrArg abs (by ring : _ =
    (β k ⬝ᵥ ((Matrix.of x.1).gramProjector *ᵥ β k) / p k - q) +
      (2 * η * √(n k : ℝ) / p k * (x.2 ⬝ᵥ (((Matrix.of x.1)ᵀ * Matrix.of x.1)⁻¹ *ᵥ
        ((Matrix.of x.1)ᵀ *ᵥ β k)))) +
      (η ^ 2 * ((n k : ℝ) / p k * (x.2 ⬝ᵥ (((Matrix.of x.1)ᵀ * Matrix.of x.1)⁻¹ *ᵥ x.2))) -
        η ^ 2 * (α / (α - 1)))))) ?_
  refine lt_of_le_of_lt (abs_add_three _ _ _) ?_
  linarith

/-- The evidence-weighted mean converges uniformly near the limit of the evidence scale. -/
private lemma exists_eventually_abs_evidenceMean_sub_lt {κ : Type*} [Fintype κ] {p : ℕ → ℕ}
    {w : ℕ → κ → ℕ} {a : κ → ℝ} {σ R ε : ℝ} (hp : Tendsto p atTop atTop) (hp0 : ∀ k, 0 < p k)
    (hw : ∀ k ℓ, 0 < w k ℓ) (ha : ∀ ℓ, Tendsto (fun k => (w k ℓ : ℝ) / p k) atTop (𝓝 (a ℓ)))
    (ha0 : ∀ ℓ, 0 < a ℓ) (hσ : 0 ≤ σ) (hpos : ∀ ℓ, 0 < 1 + (σ / R - 1) / a ℓ)
    (hR : R = ∏ ℓ, (1 + (σ / R - 1) / a ℓ)) (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ k in atTop, ∀ s : ℝ, 0 ≤ s → |s - σ| < δ →
      |(∫ x, (∏ ℓ, x ℓ) * ((∏ ℓ, x ℓ) ^ (-((p k : ℝ) / 2)) *
            Real.exp (-((p k : ℝ) * s / (2 * ∏ ℓ, x ℓ))))
          ∂(Measure.pi fun ℓ => gammaMeasure ((w k ℓ : ℝ) / 2) ((w k ℓ : ℝ) / 2))) /
        (∫ x, (∏ ℓ, x ℓ) ^ (-((p k : ℝ) / 2)) * Real.exp (-((p k : ℝ) * s / (2 * ∏ ℓ, x ℓ)))
          ∂(Measure.pi fun ℓ => gammaMeasure ((w k ℓ : ℝ) / 2) ((w k ℓ : ℝ) / 2))) - R| < ε := by
  by_contra h
  push Not at h
  have hfreq (m : ℕ) := h (1 / ((m : ℝ) + 1)) (by positivity)
  obtain ⟨φ, hφ, hbad⟩ := extraction_forall_of_frequently hfreq
  choose s hs0 hsσ hsbad using hbad
  have hs : Tendsto s atTop (𝓝 σ) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun m => (hsσ m).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hφt := hφ.tendsto_atTop
  have hlim := tendsto_evidenceMean_of_widths (l := atTop) (P := fun m => p (φ m))
    (w := fun m => w (φ m)) (s := s) (α := a)
    (tendsto_natCast_atTop_atTop.comp (hp.comp hφt)) (fun m => hp0 _) (fun m => hw _) hs0
    (fun ℓ => (ha ℓ).comp hφt) hs ha0 hσ hpos hR
  obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.1 hlim ε hε).exists
  exact (hsbad m).not_gt (by rwa [Real.dist_eq] at hm)

/-- **The network variance for Gaussian data and a noisy linear teacher** (Zavatone-Veth,
Proposition 13.1.1 for unstructured weights): with `p` examples in dimension `n`, `n / p → α > 1`,
and widths `w ℓ / p → a ℓ`, the factor of
`ProbabilityTheory.tendsto_posteriorSecondMoment_deepLinear` multiplying the residual covariance
tends in probability to the root of `R = ∏ ℓ, (1 + (σ / R - 1) / a ℓ)`, where
`σ = q + η² α / (α - 1)`. -/
theorem tendsto_measure_networkVariance_deviation {κ : Type*} [Fintype κ] {n p : ℕ → ℕ}
    {w : ℕ → κ → ℕ} {α q η R ε : ℝ} {a : κ → ℝ} (hα : 1 < α) (hpn : ∀ k, p k ≤ n k)
    (hp0 : ∀ k, 0 < p k) (hp : Tendsto p atTop atTop)
    (hratio : Tendsto (fun k => (n k : ℝ) / p k) atTop (𝓝 α)) (β : ∀ k, Fin (n k) → ℝ)
    (hβ : Tendsto (fun k => β k ⬝ᵥ β k / n k) atTop (𝓝 q)) (hw : ∀ k ℓ, 0 < w k ℓ)
    (ha : ∀ ℓ, Tendsto (fun k => (w k ℓ : ℝ) / p k) atTop (𝓝 (a ℓ))) (ha0 : ∀ ℓ, 0 < a ℓ)
    (hpos : ∀ ℓ, 0 < 1 + ((q + η ^ 2 * (α / (α - 1))) / R - 1) / a ℓ)
    (hR : R = ∏ ℓ, (1 + ((q + η ^ 2 * (α / (α - 1))) / R - 1) / a ℓ)) (hε : 0 < ε) :
    let X := fun (k : ℕ) (W : Fin (n k) → Fin (p k) → ℝ) =>
      (√(n k : ℝ))⁻¹ • (Matrix.of W)ᵀ
    let s := fun (k : ℕ) (x : (Fin (n k) → Fin (p k) → ℝ) × (Fin (p k) → ℝ)) =>
      (X k x.1 *ᵥ β k + η • x.2) ⬝ᵥ ((X k x.1 * (X k x.1)ᵀ)⁻¹ *ᵥ (X k x.1 *ᵥ β k + η • x.2)) /
        p k
    let Γ := fun k => Measure.pi fun ℓ => gammaMeasure ((w k ℓ : ℝ) / 2) ((w k ℓ : ℝ) / 2)
    let ω := fun (k : ℕ) (t r : ℝ) =>
      r ^ (-((p k : ℝ) / 2)) * Real.exp (-((p k : ℝ) * t / (2 * r)))
    Tendsto (fun k => (γ[n k, p k].prod N[p k]).real {x |
      ε ≤ |(∫ z, (∏ ℓ, z ℓ) * ω k (s k x) (∏ ℓ, z ℓ) ∂Γ k) /
        (∫ z, ω k (s k x) (∏ ℓ, z ℓ) ∂Γ k) - R|}) atTop (𝓝 0) := by
  intro X s Γ ω
  have hq : 0 ≤ q := ge_of_tendsto' hβ fun k =>
    div_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Nat.cast_nonneg _)
  have hσ : 0 ≤ q + η ^ 2 * (α / (α - 1)) :=
    add_nonneg hq (mul_nonneg (sq_nonneg _) (div_nonneg (by linarith) (by linarith)))
  obtain ⟨δ, hδ, h⟩ := exists_eventually_abs_evidenceMean_sub_lt hp hp0 hw ha ha0 hσ hpos hR hε
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_
    (tendsto_measure_evidenceScale_deviation (η := η) hα hpn hp0 hp hratio β hβ hδ)
  filter_upwards [h] with k hk
  refine measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)
  simp only [Set.mem_ofPred_eq] at hx ⊢
  by_contra hnot
  rw [not_le] at hnot
  have hs : 0 ≤ s k x := by
    refine div_nonneg ?_ (Nat.cast_nonneg _)
    have h := (posSemidef_self_mul_conjTranspose (X k x.1)).inv.dotProduct_mulVec_nonneg
      (X k x.1 *ᵥ β k + η • x.2)
    rwa [conjTranspose_eq_transpose_of_trivial, star_trivial] at h
  exact absurd hx (not_le.2 (hk (s k x) hs hnot))

end LinearRegression.DoubleDescent

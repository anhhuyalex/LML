/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.Optimization.NTK.Training.TwoLayer.NeuronSum
public import LeanMachineLearning.Optimization.NTK.Initialization.FullNTK
public import LeanMachineLearning.Optimization.NTK.Training.TwoLayer.Packing
import LeanMachineLearning.Optimization.NTK.Foundations.IIDAverage
import LeanMachineLearning.Optimization.NTK.Foundations.MatrixUtil
import LeanMachineLearning.Optimization.NTK.Shallow.Kernel
import LeanMachineLearning.Optimization.NTK.Training.GradientFlow.KernelStability

/-!
# Two-layer network: finite-width NTK concentration

Chebyshev concentration of the empirical NTK matrix under `𝒩(0,1)^{n×d} ⊗ 𝒩(0, I_n)`, convergence in
probability in Frobenius norm, the Rayleigh lower bound transferred from the limiting matrix, and
the initial spectral-gap failure bound.

## Main results and proof outline

- `chebyshev_entrywise_empiricalNTKMatrix` : finite-width entrywise Chebyshev concentration
  under `𝒩(0,1)^{n×d} ⊗ 𝒩(0, I_n)`.
- `chebyshev_matrix_empiricalNTKMatrix` : finite-width matrix Frobenius norm Chebyshev
  concentration under `𝒩(0,1)^{n×d} ⊗ 𝒩(0, I_n)`.
- `tendsto_initMeasure_empiricalNTKMatrix_ge_eps` : finite-width convergence in probability of
  the empirical NTK matrix in Frobenius norm under `𝒩(0,1)^{n×d} ⊗ 𝒩(0, I_n)`.
- `initial_empiricalNTKMatrix_rayleigh_lower_bound_of_frobenius_le` : Rayleigh lower bound
  transfer from `limitingFullNTKMatrix` under Frobenius distance `λ_min / 2`.
- `chebyshev_matrix_empiricalNTKMatrix_spectral_gap_failure` : finite-width initial spectral-gap
  failure concentration bound under `𝒩(0,1)^{n×d} ⊗ 𝒩(0, I_n)`.
- `tendsto_initMeasure_initial_spectral_gap_failure` : spectral-gap failure measure tends to zero
  as width `n → ∞`.

See `LeanMachineLearning.Optimization.NTK.Training.TwoLayer` for the overview of the whole
development.
-/

namespace NTK

open ConvexOpt MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace Matrix Matrix.Norms.Frobenius

attribute [local instance]
  Matrix.frobeniusNormedAddCommGroup
  Matrix.frobeniusNormedSpace

@[expose] public section

/-! ### Finite-Width NTK Concentration and Transport to `𝒩(0,1)^{n×d} ⊗ 𝒩(0, I_n)` -/

section FiniteWidthNTKConcentration

/-- Evaluation of `empiricalNTKMatrix` on parameters unpacked from the product measure
via `arrowProdEquivProdArrow` matches the single-neuron average summand. -/
private lemma empiricalNTKMatrix_packed_arrowProd_eq_summand {m d : ℕ} (hd : 0 < d)
    (φ : ℝ → ℝ) (hφ_diff : Differentiable ℝ φ)
    (X : Fin m → Fin d → ℝ) (n : ℕ)
    (ω : Fin n → (Fin d → ℝ) × ℝ) (α β : Fin m) :
    empiricalNTKMatrix (netFromParams φ n d)
      (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j)
      (packParams (MeasurableEquiv.arrowProdEquivProdArrow (Fin d → ℝ) ℝ (Fin n) ω).1
                  (MeasurableEquiv.arrowProdEquivProdArrow (Fin d → ℝ) ℝ (Fin n) ω).2) α β =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (φ ((ω i).1 ⬝ᵥ (fun k => (Real.sqrt (d : ℝ))⁻¹ * X α k)) *
           φ ((ω i).1 ⬝ᵥ (fun k => (Real.sqrt (d : ℝ))⁻¹ * X β k)) +
         (ω i).2 ^ 2 *
           deriv φ ((ω i).1 ⬝ᵥ (fun k => (Real.sqrt (d : ℝ))⁻¹ * X α k)) *
           deriv φ ((ω i).1 ⬝ᵥ (fun k => (Real.sqrt (d : ℝ))⁻¹ * X β k)) *
           ((fun k => (Real.sqrt (d : ℝ))⁻¹ * X α k) ⬝ᵥ
             (fun k => (Real.sqrt (d : ℝ))⁻¹ * X β k))) := by
  have h := empiricalNTKMatrix_netFromParams_scaled_dataset_eq_neuron_sum φ n d m hd X
    (packParams (MeasurableEquiv.arrowProdEquivProdArrow (Fin d → ℝ) ℝ (Fin n) ω).1
                (MeasurableEquiv.arrowProdEquivProdArrow (Fin d → ℝ) ℝ (Fin n) ω).2)
    (fun _ _ => hφ_diff.differentiableAt) α β
  simp_rw [packParams_weight_row, packParams_apply_idxA] at h
  rw [h]
  have h_prod : (d : ℝ)⁻¹ * (X α ⬝ᵥ X β) =
      (fun k => (Real.sqrt (d : ℝ))⁻¹ * X α k) ⬝ᵥ (fun k => (Real.sqrt (d : ℝ))⁻¹ * X β k) :=
    (dotProduct_scaled_dataset d hd (X α) (X β)).symm
  rw [h_prod]
  have h_w (i : Fin n) :
      (Real.sqrt (d : ℝ))⁻¹ *
        ((MeasurableEquiv.arrowProdEquivProdArrow (Fin d → ℝ) ℝ (Fin n) ω).1 i ⬝ᵥ X α) =
      (ω i).1 ⬝ᵥ (fun k => (Real.sqrt (d : ℝ))⁻¹ * X α k) := by
    rw [dotProduct_mul_right]
    rfl
  have h_w' (i : Fin n) :
      (Real.sqrt (d : ℝ))⁻¹ *
        ((MeasurableEquiv.arrowProdEquivProdArrow (Fin d → ℝ) ℝ (Fin n) ω).1 i ⬝ᵥ X β) =
      (ω i).1 ⬝ᵥ (fun k => (Real.sqrt (d : ℝ))⁻¹ * X β k) := by
    rw [dotProduct_mul_right]
    rfl
  have h_a (i : Fin n) :
      (MeasurableEquiv.arrowProdEquivProdArrow (Fin d → ℝ) ℝ (Fin n) ω).2 i =
      (ω i).2 := rfl
  simp_rw [h_w, h_w', h_a]

/-- Finite-width entrywise Chebyshev concentration of the empirical NTK matrix under
the joint initialization measure `𝒩(0,1)^{n×d} ⊗ 𝒩(0, I_n)`. -/
theorem chebyshev_entrywise_empiricalNTKMatrix
    {m d : ℕ} (hd : 0 < d) (φ : ℝ → ℝ) (hφ_diff : Differentiable ℝ φ)
    (X : Fin m → Fin d → ℝ)
    (hφ_L2 : ∀ α β : Fin m, MemLp (fun w =>
      φ (w ⬝ᵥ (fun k => (Real.sqrt (d : ℝ))⁻¹ * X α k)) *
        φ (w ⬝ᵥ (fun k => (Real.sqrt (d : ℝ))⁻¹ * X β
            k))) 2 (Measure.pi fun _ : Fin d => gaussianReal 0 1))
    (hdφ_L2 : ∀ α β : Fin m, MemLp (fun w =>
      deriv φ (w ⬝ᵥ (fun k => (Real.sqrt (d : ℝ))⁻¹ * X α k)) *
        deriv φ (w ⬝ᵥ (fun k => (Real.sqrt (d : ℝ))⁻¹ * X β
            k))) 2 (Measure.pi fun _ : Fin d => gaussianReal 0 1))
    (n : ℕ) (hn : 0 < n) (α β : Fin m) {c : ℝ} (hc : 0 < c) :
    ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1).prod (Measure.pi fun
        _ : Fin n => gaussianReal 0 1))
      {p | c ≤ |empiricalNTKMatrix (netFromParams φ n d) (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j)
        (packParams p.1 p.2) α β - limitingFullNTKMatrix φ X α β|} ≤
      ENNReal.ofReal (fullNTKSummandSecondMoment d φ X α β / ((n : ℝ) * c ^ 2)) := by
  rw [← (measurePreserving_arrowProd_singleNeuronMeasure n d).measure_preimage_equiv]
  set Y := fun u : (Fin d → ℝ) × ℝ =>
    φ (u.1 ⬝ᵥ (fun k => (Real.sqrt (d : ℝ))⁻¹ * X α k)) *
       φ (u.1 ⬝ᵥ (fun k => (Real.sqrt (d : ℝ))⁻¹ * X β k)) +
     u.2 ^ 2 * deriv φ (u.1 ⬝ᵥ (fun k => (Real.sqrt (d : ℝ))⁻¹ * X α k)) *
       deriv φ (u.1 ⬝ᵥ (fun k => (Real.sqrt (d : ℝ))⁻¹ * X β k)) *
       ((fun k => (Real.sqrt (d : ℝ))⁻¹ * X α k) ⬝ᵥ (fun k => (Real.sqrt (d : ℝ))⁻¹ * X β k))
  have h_cheb := chebyshev_average_pi_le_second_moment ((Measure.pi fun _ : Fin d =>
    gaussianReal 0 1).prod (gaussianReal 0 1)) hn Y
    (memLp_two_fullNTK_summand φ _ _ (hφ_L2 α β) (hdφ_L2 α β)) hc
  have h_int : ∫ x, Y x ∂((Measure.pi fun _ : Fin d => gaussianReal 0 1).prod
      (gaussianReal 0 1)) = limitingFullNTKMatrix φ X α β :=
    integral_fullNTK_summand_scaled_dataset_eq_limiting hd φ X
      (fun a b => (hφ_L2 a b).integrable (by norm_num))
      (fun a b => (hdφ_L2 a b).integrable (by norm_num)) α β
  rw [h_int] at h_cheb
  refine (measure_mono fun ω hω => ?_).trans h_cheb
  rwa [Set.mem_preimage, Set.mem_ofPred_eq,
    empiricalNTKMatrix_packed_arrowProd_eq_summand hd φ hφ_diff X n ω α β] at hω

/-- If a matrix has Frobenius norm at least `ε`, at least one entry has absolute value at
least `ε / m`. Kept private to `NTK.Training.TwoLayer.Concentration` until a second caller appears.
-/ private lemma exists_entry_ge_of_frobenius_ge {m : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin m) ℝ) {ε : ℝ} (hε : 0 < ε) (hA : ε ≤ ‖A‖) :
    ∃ p : Fin m × Fin m, ε / (m : ℝ) ≤ |A p.1 p.2| := by
  by_contra! h_all
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have h_ne : Nonempty (Fin m) := Fin.pos_iff_nonempty.1 hm
  have h_lt : ‖A‖ ^ 2 < ε ^ 2 := by
    rw [matrix_frobenius_norm_sq]
    calc ∑ i, ∑ j, A i j ^ 2 < ∑ _i : Fin m, ∑ _j : Fin m, (ε / (m : ℝ)) ^ 2 :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.2 h_ne) fun i _ =>
            Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.2 h_ne) fun j _ =>
              sq_lt_sq.2 (by rw [abs_of_pos (div_pos hε hm_pos)]; exact h_all (i, j))
      _ = ε ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  exact absurd (pow_le_pow_left₀ hε.le hA 2) (not_le.2 h_lt)

/-- Finite-width matrix Chebyshev concentration of the empirical NTK in Frobenius norm
under the joint initialization measure `𝒩(0,1)^{n×d} ⊗ 𝒩(0, I_n)`. -/
theorem chebyshev_matrix_empiricalNTKMatrix
    {m d : ℕ} (hm : 0 < m) (hd : 0 < d) (φ : ℝ → ℝ) (hφ_diff : Differentiable ℝ φ)
    (X : Fin m → Fin d → ℝ)
    (hφ_L2 : ∀ α β : Fin m, MemLp (fun w =>
      φ (w ⬝ᵥ (fun k => (Real.sqrt (d : ℝ))⁻¹ * X α k)) *
        φ (w ⬝ᵥ (fun k => (Real.sqrt (d : ℝ))⁻¹ * X β
            k))) 2 (Measure.pi fun _ : Fin d => gaussianReal 0 1))
    (hdφ_L2 : ∀ α β : Fin m, MemLp (fun w =>
      deriv φ (w ⬝ᵥ (fun k => (Real.sqrt (d : ℝ))⁻¹ * X α k)) *
        deriv φ (w ⬝ᵥ (fun k => (Real.sqrt (d : ℝ))⁻¹ * X β
            k))) 2 (Measure.pi fun _ : Fin d => gaussianReal 0 1))
    (n : ℕ) (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1).prod (Measure.pi fun
        _ : Fin n => gaussianReal 0 1))
      {p | ε ≤ ‖empiricalNTKMatrix (netFromParams φ n d) (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j)
        (packParams p.1 p.2) - limitingFullNTKMatrix φ X‖} ≤
      ENNReal.ofReal (((m : ℝ) ^ 2 *
        ∑ p : Fin m × Fin m, fullNTKSummandSecondMoment d φ X p.1 p.2) /
        ((n : ℝ) * ε ^ 2)) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  calc _ ≤ ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin n => gaussianReal 0 1)) (⋃ p : Fin m × Fin m, {pt | ε / m ≤
          |empiricalNTKMatrix (netFromParams φ n d) (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j)
            (packParams pt.1 pt.2) p.1 p.2 - limitingFullNTKMatrix φ X p.1 p.2|}) :=
        measure_mono fun pt hpt =>
          Set.mem_iUnion.2 (exists_entry_ge_of_frobenius_ge hm _ hε hpt)
    _ ≤ ∑ p : Fin m × Fin m, ENNReal.ofReal
          (fullNTKSummandSecondMoment d φ X p.1 p.2 / ((n : ℝ) * (ε / (m : ℝ)) ^ 2)) :=
        (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun p _ =>
          chebyshev_entrywise_empiricalNTKMatrix hd φ hφ_diff X hφ_L2 hdφ_L2 n hn
            p.1 p.2 (by positivity))
    _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun p _ =>
          div_nonneg (fullNTKSummandSecondMoment_nonneg d φ X p.1 p.2) (by positivity),
          ← Finset.sum_div]
        congr 1
        field_simp

/-- Qualitative finite-width convergence in probability of the empirical NTK matrix to
`limitingFullNTKMatrix` under the varying initialization measure `𝒩(0,1)^{n×d} ⊗ 𝒩(0, I_n)`. -/
theorem tendsto_initMeasure_empiricalNTKMatrix_ge_eps
    {m d : ℕ} (hm : 0 < m) (hd : 0 < d) (φ : ℝ → ℝ) (hφ_diff : Differentiable ℝ φ)
    (X : Fin m → Fin d → ℝ)
    (hφ_L2 : ∀ α β : Fin m, MemLp (fun w =>
      φ (w ⬝ᵥ (fun k => (Real.sqrt (d : ℝ))⁻¹ * X α k)) *
        φ (w ⬝ᵥ (fun k => (Real.sqrt (d : ℝ))⁻¹ * X β
            k))) 2 (Measure.pi fun _ : Fin d => gaussianReal 0 1))
    (hdφ_L2 : ∀ α β : Fin m, MemLp (fun w =>
      deriv φ (w ⬝ᵥ (fun k => (Real.sqrt (d : ℝ))⁻¹ * X α k)) *
        deriv φ (w ⬝ᵥ (fun k => (Real.sqrt (d : ℝ))⁻¹ * X β
            k))) 2 (Measure.pi fun _ : Fin d => gaussianReal 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ => ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n => gaussianReal 0 1))
        {p | ε ≤
          ‖empiricalNTKMatrix (netFromParams φ n d) (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j)
            (packParams p.1 p.2) - limitingFullNTKMatrix φ X‖})
      Filter.atTop
      (nhds 0) := by
  let C := (m : ℝ) ^ 2 * ∑ p : Fin m × Fin m, fullNTKSummandSecondMoment d φ X p.1 p.2
  have h_le : ∀ n : ℕ, 0 < n →
      ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1).prod (Measure.pi
          fun _ : Fin n => gaussianReal 0 1))
        {p | ε ≤
          ‖empiricalNTKMatrix (netFromParams φ n d) (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j)
            (packParams p.1 p.2) - limitingFullNTKMatrix φ X‖} ≤
        ENNReal.ofReal (C / ((n : ℝ) * ε ^ 2)) := fun n hn =>
    chebyshev_matrix_empiricalNTKMatrix hm hd φ hφ_diff X hφ_L2 hdφ_L2 n hn hε
  have h_real : Filter.Tendsto (fun n : ℕ => C / ((n : ℝ) * ε ^ 2)) Filter.atTop (nhds 0) := by
    have h_const : (fun n : ℕ => C / ((n : ℝ) * ε ^ 2)) =
        (fun n : ℕ => (C / ε ^ 2) * (n : ℝ)⁻¹) := by
      ext n
      ring
    rw [h_const]
    have h_inv : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h_mul := Filter.Tendsto.const_mul (C / ε ^ 2) h_inv
    rw [mul_zero] at h_mul
    exact h_mul
  have h_lim : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (C / ((n : ℝ) * ε ^ 2))) Filter.atTop
      (nhds 0) := by
    simpa using ENNReal.tendsto_ofReal h_real
  have h_le_eventually : ∀ᶠ n in Filter.atTop,
      ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1).prod (Measure.pi
          fun _ : Fin n => gaussianReal 0 1))
        {p | ε ≤
          ‖empiricalNTKMatrix (netFromParams φ n d) (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j)
            (packParams p.1 p.2) - limitingFullNTKMatrix φ X‖} ≤
        ENNReal.ofReal (C / ((n : ℝ) * ε ^ 2)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact h_le n (Nat.zero_lt_one.trans_le hn)
  have h_bot : ∀ᶠ n in Filter.atTop, 0 ≤
      ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1).prod (Measure.pi
          fun _ : Fin n => gaussianReal 0 1))
        {p | ε ≤
          ‖empiricalNTKMatrix (netFromParams φ n d) (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j)
            (packParams p.1 p.2) - limitingFullNTKMatrix φ X‖} := by
    filter_upwards with n
    exact bot_le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_lim h_bot h_le_eventually



/-- If the empirical NTK at initialization is within Frobenius distance `lambda_inf / 2` of
`limitingFullNTKMatrix φ X`, it satisfies the Rayleigh quotient lower bound
`(lambda_inf / 2) ‖v‖²`. -/
theorem initial_empiricalNTKMatrix_rayleigh_lower_bound_of_frobenius_le
    {m d : ℕ} (φ : ℝ → ℝ) (X : Fin m → Fin d → ℝ)
    (n : ℕ) (p : (Fin n → Fin d → ℝ) × (Fin n → ℝ))
    (lambda_inf : ℝ)
    (hK_gap : (limitingFullNTKMatrix φ X - lambda_inf • 1).PosSemidef)
    (h_dist : ‖empiricalNTKMatrix (netFromParams φ n d) (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j)
      (packParams p.1 p.2) - limitingFullNTKMatrix φ X‖ ≤ lambda_inf / 2)
    (v : EuclideanSpace ℝ (Fin m)) :
    (lambda_inf / 2) * ‖v‖ ^ 2 ≤
      v.ofLp ⬝ᵥ (empiricalNTKMatrix (netFromParams φ n d) (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j)
        (packParams p.1 p.2) *ᵥ v.ofLp) := by
  have h_rr₀ := rayleigh_lower_bound_of_sub_smul_posSemidef (limitingFullNTKMatrix φ X)
    lambda_inf hK_gap
  have h_bound := rayleigh_quotient_lower_bound_of_matrix_dist
    (empiricalNTKMatrix (netFromParams φ n d) (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j)
      (packParams p.1 p.2))
    (limitingFullNTKMatrix φ X) lambda_inf (lambda_inf / 2) h_rr₀ h_dist v
  have heq : lambda_inf - lambda_inf / 2 = lambda_inf / 2 := by ring
  rwa [heq] at h_bound

/-- Finite-width probability bound for initial empirical NTK spectral gap failure under
`𝒩(0,1)^{n×d} ⊗ 𝒩(0, I_n)`.
By Chebyshev's inequality and Rayleigh perturbation, the probability that the empirical NTK fails to
satisfy the spectral lower bound `(lambda_inf / 2) ‖v‖²` decays as `O(1 / n)`. -/
theorem chebyshev_matrix_empiricalNTKMatrix_spectral_gap_failure
    {m d : ℕ} (hm : 0 < m) (hd : 0 < d) (φ : ℝ → ℝ) (hφ_diff : Differentiable ℝ φ)
    (X : Fin m → Fin d → ℝ)
    (hφ_L2 : ∀ α β : Fin m, MemLp (fun w =>
      φ (w ⬝ᵥ (fun k => (Real.sqrt (d : ℝ))⁻¹ * X α k)) *
        φ (w ⬝ᵥ (fun k => (Real.sqrt (d : ℝ))⁻¹ * X β
            k))) 2 (Measure.pi fun _ : Fin d => gaussianReal 0 1))
    (hdφ_L2 : ∀ α β : Fin m, MemLp (fun w =>
      deriv φ (w ⬝ᵥ (fun k => (Real.sqrt (d : ℝ))⁻¹ * X α k)) *
        deriv φ (w ⬝ᵥ (fun k => (Real.sqrt (d : ℝ))⁻¹ * X β
            k))) 2 (Measure.pi fun _ : Fin d => gaussianReal 0 1))
    (lambda_inf : ℝ) (hlambda_inf : 0 < lambda_inf)
    (hK_gap : (limitingFullNTKMatrix φ X - lambda_inf • 1).PosSemidef)
    (n : ℕ) (hn : 0 < n) :
    ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1).prod (Measure.pi fun
        _ : Fin n => gaussianReal 0 1))
      {p : (Fin n → Fin d → ℝ) × (Fin n → ℝ) | ¬ ∀ v : EuclideanSpace ℝ (Fin m),
        (lambda_inf / 2) * ‖v‖ ^ 2 ≤
          v.ofLp ⬝ᵥ (empiricalNTKMatrix (netFromParams φ n d)
            (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (packParams p.1 p.2) *ᵥ v.ofLp)} ≤
      ENNReal.ofReal (((m : ℝ) ^ 2 *
        ∑ p : Fin m × Fin m, fullNTKSummandSecondMoment d φ X p.1 p.2) /
        ((n : ℝ) * (lambda_inf / 2) ^ 2)) := by
  have h_sub : {p : (Fin n → Fin d → ℝ) × (Fin n → ℝ) | ¬ ∀ v : EuclideanSpace ℝ (Fin m),
      (lambda_inf / 2) * ‖v‖ ^ 2 ≤
        v.ofLp ⬝ᵥ (empiricalNTKMatrix (netFromParams φ n d)
          (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (packParams p.1 p.2) *ᵥ v.ofLp)} ⊆
      {p : (Fin n → Fin d → ℝ) × (Fin n → ℝ) | lambda_inf / 2 ≤
        ‖empiricalNTKMatrix (netFromParams φ n d) (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j)
          (packParams p.1 p.2) - limitingFullNTKMatrix φ X‖} := by
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp ⊢
    by_contra! h_lt
    exact hp (initial_empiricalNTKMatrix_rayleigh_lower_bound_of_frobenius_le
      φ X n p lambda_inf hK_gap h_lt.le)
  have h_failure_le_tail : ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d =>
      gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1))
      {p : (Fin n → Fin d → ℝ) × (Fin n → ℝ) | ¬ ∀ v : EuclideanSpace ℝ (Fin m),
        (lambda_inf / 2) * ‖v‖ ^ 2 ≤
          v.ofLp ⬝ᵥ (empiricalNTKMatrix (netFromParams φ n d)
            (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (packParams p.1 p.2) *ᵥ v.ofLp)} ≤
      ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1).prod (Measure.pi
          fun _ : Fin n => gaussianReal 0 1))
        {p : (Fin n → Fin d → ℝ) × (Fin n → ℝ) | lambda_inf / 2 ≤
          ‖empiricalNTKMatrix (netFromParams φ n d) (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j)
            (packParams p.1 p.2) - limitingFullNTKMatrix φ X‖} :=
    measure_mono h_sub
  have h_eps_pos : 0 < lambda_inf / 2 := half_pos hlambda_inf
  exact h_failure_le_tail.trans (chebyshev_matrix_empiricalNTKMatrix hm hd φ hφ_diff X
    hφ_L2 hdφ_L2 n hn h_eps_pos)

/-- Spectral-gap failure measure tends to zero:
the measure of the set where the empirical NTK fails the Rayleigh lower bound
`(lambda_inf / 2) ‖v‖²` tends to 0 as width `n → ∞`. -/
theorem tendsto_initMeasure_initial_spectral_gap_failure
    {m d : ℕ} (hm : 0 < m) (hd : 0 < d) (φ : ℝ → ℝ) (hφ_diff : Differentiable ℝ φ)
    (X : Fin m → Fin d → ℝ)
    (hφ_L2 : ∀ α β : Fin m, MemLp (fun w =>
      φ (w ⬝ᵥ (fun k => (Real.sqrt (d : ℝ))⁻¹ * X α k)) *
        φ (w ⬝ᵥ (fun k => (Real.sqrt (d : ℝ))⁻¹ * X β
            k))) 2 (Measure.pi fun _ : Fin d => gaussianReal 0 1))
    (hdφ_L2 : ∀ α β : Fin m, MemLp (fun w =>
      deriv φ (w ⬝ᵥ (fun k => (Real.sqrt (d : ℝ))⁻¹ * X α k)) *
        deriv φ (w ⬝ᵥ (fun k => (Real.sqrt (d : ℝ))⁻¹ * X β
            k))) 2 (Measure.pi fun _ : Fin d => gaussianReal 0 1))
    (lambda_inf : ℝ) (hlambda_inf : 0 < lambda_inf)
    (hK_gap : (limitingFullNTKMatrix φ X - lambda_inf • 1).PosSemidef) :
    Filter.Tendsto
      (fun n : ℕ => ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n => gaussianReal 0 1))
        {p : (Fin n → Fin d → ℝ) × (Fin n → ℝ) | ¬ ∀ v : EuclideanSpace ℝ (Fin m),
          (lambda_inf / 2) * ‖v‖ ^ 2 ≤
            v.ofLp ⬝ᵥ (empiricalNTKMatrix (netFromParams φ n d)
              (fun α j => (Real.sqrt (d : ℝ))⁻¹ * X α j) (packParams p.1 p.2) *ᵥ v.ofLp)})
      Filter.atTop
      (nhds 0) := by
  have h_eps_pos : 0 < lambda_inf / 2 := half_pos hlambda_inf
  have h_tail := tendsto_initMeasure_empiricalNTKMatrix_ge_eps hm hd φ hφ_diff X
    hφ_L2 hdφ_L2 (hε := h_eps_pos)
  apply Filter.Tendsto.squeeze' tendsto_const_nhds h_tail
  · filter_upwards with n
    exact bot_le
  · filter_upwards with n
    exact measure_mono (fun p hp => by
      simp only [Set.mem_ofPred_eq] at hp ⊢
      by_contra! h_lt
      exact hp (initial_empiricalNTKMatrix_rayleigh_lower_bound_of_frobenius_le
        φ X n p lambda_inf hK_gap h_lt.le))

end FiniteWidthNTKConcentration

end

end NTK

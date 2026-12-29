/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.OrthogonalDiagonalization
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Deviation
import LeanMachineLearning.ForMathlib.Topology.Instances.ENNReal.Lemmas
import LeanMachineLearning.ForMathlib.Topology.Order.Sandwich
import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.RandomMatrixFoundations
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.StdGaussianRadial
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.MatrixOps
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.StdGaussianChiSqTails
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# The trace of the inverse Gram matrix of a Gaussian matrix

Milestone 7d of the double-descent plan ([Bach, 2024]; [Hastie et al., 2022]; [Belkin et al.,
2019]). For `W` a `p × m` matrix with i.i.d. standard normal entries, written
`Measure.pi fun _ : Fin p => Measure.pi fun _ : Fin m => gaussianReal 0 1`, the diagonal entries
of `(Wᵀ W)⁻¹` are exact inverse chi-squared variables (`map_inv_gram_diag_gaussianMatrix`), so:

* `integral_trace_inv_gram_gaussianMatrix`: `E Tr ((Wᵀ W)⁻¹) = m / (p - m - 1)` for `m + 1 < p`
  (Lemma 3.2, Part 1: the inverse-Wishart mean, via `E [1/χ²_ν] = 1/(ν-2)`);
* `measureReal_inv_gram_diag_deviation_le`, `measure_trace_inv_gram_deviation_le`: a
  non-asymptotic tail bound `ℙ (Tr ∉ [m / (ν (1+ε)), m / (ν (1-ε))]) ≤ 60 m / (ε⁴ ν²)`,
  `ν = p - m + 1`, from the fourth-moment Markov bound of `StdGaussianChiSqTails.lean` and a
  union bound over the `m` diagonal entries (no covariance estimate between entries is needed);
  it is the unit-weight case of `measureReal_weighted_diag_inv_gram_deviation_le`;
* `measure_trace_mul_inv_gram_deviation_le`: the same sandwich for `Tr (C (Wᵀ W)⁻¹)` with an
  arbitrary PSD weight `C` (sandwich `Tr C / (ν (1 ± ε))`), by diagonalizing `C` and rotating `W`
  (`Matrix.exists_trace_mul_eq_sum_eigenvalues`, `map_gaussianMatrix_mul_orthonormal`);
* `tendsto_measure_trace_inv_gram_deviation`: **convergence in probability**
  `Tr ((Wᵀ W)⁻¹) → ρ / (1 - ρ)` along `m_k / p_k → ρ < 1` (Lemma 3.2, Part 2), stated for a sequence
  of product measures (no infinite probability space).
-/

@[expose]
public section

namespace LinearRegression.DoubleDescent

open MeasureTheory ProbabilityTheory Matrix

private theorem measurable_inv_gram_entry {p q : ℕ} (j k : Fin q) :
    Measurable fun W : Fin p → Fin q → ℝ => ((Matrix.of W)ᵀ * Matrix.of W)⁻¹ j k := by
  have hW : Measurable fun W : Fin p → Fin q → ℝ => (Matrix.of W : Matrix (Fin p) (Fin q) ℝ) :=
    Measurable.of_eval_matrix _ fun i k => (measurable_pi_apply k).comp (measurable_pi_apply i)
  exact (TauCeti.measurable_matrix_inv.comp
    (Measurable.matrix_mul (Measurable.matrix_transpose hW) hW)).eval_matrix (i := j) (j := k)

/-- **Mean of a diagonal entry of the inverse Gram matrix.** For a `p × (q+1)` Gaussian matrix
with `q + 2 < p`, `E ((Wᵀ W)⁻¹)ⱼⱼ = 1 / (p - q - 2)`, since `((Wᵀ W)⁻¹)ⱼⱼ ~ 1 / χ²_(p-q)` and
`E [1/χ²_ν] = 1/(ν-2)` (`integral_inv_norm_sq_stdGaussian`). -/
theorem integral_inv_gram_diag_gaussianMatrix {p q : ℕ} (hqp : q + 2 < p) (j : Fin (q + 1)) :
    ∫ W, ((Matrix.of W)ᵀ * Matrix.of W)⁻¹ j j
        ∂(Measure.pi fun _ : Fin p => Measure.pi fun _ : Fin (q + 1) => gaussianReal 0 1) =
      1 / (((p - q : ℕ) : ℝ) - 2) := by
  have hmeas := measurable_inv_gram_entry (p := p) j j
  have hlaw := map_inv_gram_diag_gaussianMatrix (by omega : q + 1 ≤ p) j
  have hpos : Nontrivial (EuclideanSpace ℝ (Fin (p - q))) := by
    have : NeZero (p - q) := ⟨by omega⟩
    infer_instance
  have h1 : ∫ W, ((Matrix.of W)ᵀ * Matrix.of W)⁻¹ j j ∂(Measure.pi fun _ : Fin p =>
      Measure.pi fun _ : Fin (q + 1) => gaussianReal 0 1) =
      ∫ y, y ∂((Measure.pi fun _ : Fin p => Measure.pi fun _ : Fin (q + 1) =>
        gaussianReal 0 1).map (fun W => ((Matrix.of W)ᵀ * Matrix.of W)⁻¹ j j)) :=
    (integral_map hmeas.aemeasurable aestronglyMeasurable_id).symm
  have h2 : ∫ y, y ∂((stdGaussian (EuclideanSpace ℝ (Fin (p - q)))).map
      (fun x => (‖x‖ ^ 2)⁻¹)) = ∫ x, (‖x‖ ^ 2)⁻¹ ∂(stdGaussian (EuclideanSpace ℝ (Fin (p - q)))) :=
    integral_map (by fun_prop) aestronglyMeasurable_id
  rw [h1, hlaw, h2]
  have := integral_inv_norm_sq_stdGaussian (E := EuclideanSpace ℝ (Fin (p - q))) (by
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    have : ((p - q : ℕ) : ℝ) = p - q := by rw [Nat.cast_sub (by omega)]
    have h2 : (q + 2 : ℝ) < p := by exact_mod_cast hqp
    linarith)
  simpa [finrank_euclideanSpace] using this


private theorem integrable_inv_gram_diag_gaussianMatrix {p q : ℕ} (hqp : q + 2 < p)
    (j : Fin (q + 1)) :
    Integrable (fun W : Fin p → Fin (q + 1) → ℝ => ((Matrix.of W)ᵀ * Matrix.of W)⁻¹ j j)
      (Measure.pi fun _ : Fin p => Measure.pi fun _ : Fin (q + 1) => gaussianReal 0 1) := by
  have hmeas := measurable_inv_gram_entry (p := p) j j
  have hlaw := map_inv_gram_diag_gaussianMatrix (by omega : q + 1 ≤ p) j
  have : NeZero (p - q) := ⟨by omega⟩
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin (p - q)) => (‖x‖ ^ 2)⁻¹)
      (stdGaussian (EuclideanSpace ℝ (Fin (p - q)))) := by
    simpa using integrable_inv_norm_sq_pow_stdGaussian (E := EuclideanSpace ℝ (Fin (p - q)))
      (j := 1) (by
        simp only [finrank_euclideanSpace, Fintype.card_fin]
        have : ((p - q : ℕ) : ℝ) = p - q := by rw [Nat.cast_sub (by omega)]
        have h2 : (q + 2 : ℝ) < p := by exact_mod_cast hqp
        push_cast
        linarith)
  have hid : ∀ ν : Measure ℝ, AEStronglyMeasurable (fun y : ℝ => y) ν := fun ν =>
    measurable_id'.aestronglyMeasurable
  have h1 : Integrable (fun y : ℝ => y) ((Measure.pi fun _ : Fin p =>
      Measure.pi fun _ : Fin (q + 1) => gaussianReal 0 1).map
        (fun W : Fin p → Fin (q + 1) → ℝ => ((Matrix.of W)ᵀ * Matrix.of W)⁻¹ j j)) := by
    rw [hlaw]
    exact (integrable_map_measure (hid _) (by fun_prop)).mpr hint
  exact (integrable_map_measure (hid _) hmeas.aemeasurable).mp h1

/-- **Mean of the trace of the inverse Gram matrix** (the exact inverse-Wishart mean). For a
`p × q` Gaussian matrix with `q + 1 < p`, `E Tr ((Wᵀ W)⁻¹) = q / (p - q - 1)`. -/
theorem integral_trace_inv_gram_gaussianMatrix {p q : ℕ} (hqp : q + 1 < p) :
    ∫ W, ((Matrix.of W)ᵀ * Matrix.of W)⁻¹.trace
        ∂(Measure.pi fun _ : Fin p => Measure.pi fun _ : Fin q => gaussianReal 0 1) =
      (q : ℝ) / ((p : ℝ) - q - 1) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have hsum : ∀ W : Fin p → Fin (q' + 1) → ℝ,
      ((Matrix.of W)ᵀ * Matrix.of W)⁻¹.trace = ∑ j, ((Matrix.of W)ᵀ * Matrix.of W)⁻¹ j j :=
    fun W => rfl
  simp_rw [hsum]
  rw [integral_finsetSum _ fun j _ => integrable_inv_gram_diag_gaussianMatrix hqp j]
  simp_rw [integral_inv_gram_diag_gaussianMatrix hqp]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : ((p - q' : ℕ) : ℝ) = p - q' := by rw [Nat.cast_sub (by omega)]
  have h2 : ((p : ℝ) - ((q' + 1 : ℕ) : ℝ) - 1) = ((p - q' : ℕ) : ℝ) - 2 := by
    rw [h1]; push_cast; ring
  rw [h2]
  push_cast
  ring


/-- **Tail bound for one diagonal entry.** For a `p × (q+1)` Gaussian matrix with `q + 1 ≤ p`,
`ν = p - q` and `ε > 0`, the probability that `1 / ((Wᵀ W)⁻¹)ⱼⱼ` deviates from `ν` by at least
`ε ν` is at most `60 / (ε⁴ ν²)` (`measureReal_norm_sq_sub_ge_le`). -/
theorem measureReal_inv_gram_diag_deviation_le {p q : ℕ} (hqp : q + 1 ≤ p) (j : Fin (q + 1))
    {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin p => Measure.pi fun _ : Fin (q + 1) => gaussianReal 0 1).real
        {W | ε * ((p - q : ℕ) : ℝ) ≤
          |(((Matrix.of W)ᵀ * Matrix.of W)⁻¹ j j)⁻¹ - ((p - q : ℕ) : ℝ)|} ≤
      60 / (ε ^ 4 * ((p - q : ℕ) : ℝ) ^ 2) := by
  have hmeas := measurable_inv_gram_entry (p := p) j j
  have hlaw := map_inv_gram_diag_gaussianMatrix hqp j
  have hlaw' : (Measure.pi fun _ : Fin p => Measure.pi fun _ : Fin (q + 1) =>
      gaussianReal 0 1).map (fun W => (((Matrix.of W)ᵀ * Matrix.of W)⁻¹ j j)⁻¹) =
      (stdGaussian (EuclideanSpace ℝ (Fin (p - q)))).map (fun x => ‖x‖ ^ 2) := by
    have e : (fun W : Fin p → Fin (q + 1) → ℝ => (((Matrix.of W)ᵀ * Matrix.of W)⁻¹ j j)⁻¹) =
        (fun y : ℝ => y⁻¹) ∘ (fun W => ((Matrix.of W)ᵀ * Matrix.of W)⁻¹ j j) := rfl
    rw [e, ← Measure.map_map (by fun_prop) hmeas, hlaw, Measure.map_map (by fun_prop)
      (by fun_prop)]
    congr 1
    funext x
    simp
  have h := measure_dev_le_of_map_norm_sq (f := fun W : Fin p → Fin (q + 1) → ℝ =>
    (((Matrix.of W)ᵀ * Matrix.of W)⁻¹ j j)⁻¹) hmeas.inv (k := p - q) (by omega) hlaw' hε
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h


/-- **Non-asymptotic concentration of a nonnegatively weighted sum of the diagonal of `(Wᵀ W)⁻¹`.**
For a `p × (q+1)` Gaussian matrix with `q + 1 ≤ p`, `ν = p - q`, weights `wⱼ ≥ 0` and `0 < ε < 1`,
`ℙ (∑ⱼ wⱼ ((Wᵀ W)⁻¹)ⱼⱼ ∉ [∑ w / (ν (1+ε)), ∑ w / (ν (1-ε))]) ≤ 60 (q+1) / (ε⁴ ν²)`.

Proof: every `1 / ((Wᵀ W)⁻¹)ⱼⱼ` is a `χ²_ν` variable (`map_inv_gram_diag_gaussianMatrix`), it lies
in `ν (1 ± ε)` except with probability `60 / (ε⁴ ν²)`
(`measureReal_inv_gram_diag_deviation_le`), and a union bound over the `q+1` columns avoids any
covariance estimate. On the good event every term, hence the weighted sum, is sandwiched. -/
theorem measureReal_weighted_diag_inv_gram_deviation_le {p q : ℕ} (hqp : q + 1 ≤ p)
    (w : Fin (q + 1) → ℝ) (hw : ∀ j, 0 ≤ w j) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    (Measure.pi fun _ : Fin p => Measure.pi fun _ : Fin (q + 1) => gaussianReal 0 1).real
        {W | ¬ ((∑ j, w j) / (((p - q : ℕ) : ℝ) * (1 + ε)) ≤
            ∑ j, w j * ((Matrix.of W)ᵀ * Matrix.of W)⁻¹ j j ∧
          ∑ j, w j * ((Matrix.of W)ᵀ * Matrix.of W)⁻¹ j j ≤
            (∑ j, w j) / (((p - q : ℕ) : ℝ) * (1 - ε)))} ≤
      ((q + 1 : ℕ) : ℝ) * (60 / (ε ^ 4 * ((p - q : ℕ) : ℝ) ^ 2)) := by
  set μ := Measure.pi fun _ : Fin p => Measure.pi fun _ : Fin (q + 1) => gaussianReal 0 1 with hμ
  set ν : ℝ := ((p - q : ℕ) : ℝ) with hνdef
  have hν : 0 < ν := by
    have : 0 < p - q := by omega
    rw [hνdef]; exact_mod_cast this
  set E : Fin (q + 1) → Set (Fin p → Fin (q + 1) → ℝ) := fun j =>
    {W | ε * ν ≤ |(((Matrix.of W)ᵀ * Matrix.of W)⁻¹ j j)⁻¹ - ν|} with hE
  have hsub : {W : Fin p → Fin (q + 1) → ℝ | ¬ ((∑ j, w j) / (ν * (1 + ε)) ≤
        ∑ j, w j * ((Matrix.of W)ᵀ * Matrix.of W)⁻¹ j j ∧
      ∑ j, w j * ((Matrix.of W)ᵀ * Matrix.of W)⁻¹ j j ≤ (∑ j, w j) / (ν * (1 - ε)))} ⊆
      ⋃ j, E j := by
    intro W hW
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists, hE, Set.mem_ofPred_eq, not_le] at hnot hW
    apply hW
    set M := (Matrix.of W)ᵀ * Matrix.of W with hM
    have hX : ∀ j, ν * (1 - ε) < (M⁻¹ j j)⁻¹ ∧ (M⁻¹ j j)⁻¹ < ν * (1 + ε) := fun j => by
      have := abs_lt.mp (hnot j)
      constructor <;> nlinarith [this.1, this.2]
    have hpos : ∀ j, 0 < (M⁻¹ j j)⁻¹ := fun j =>
      lt_trans (mul_pos hν (by linarith)) (hX j).1
    have hD : ∀ j, M⁻¹ j j = ((M⁻¹ j j)⁻¹)⁻¹ := fun j => (inv_inv _).symm
    constructor
    · calc (∑ j, w j) / (ν * (1 + ε)) = ∑ j, w j * (1 / (ν * (1 + ε))) := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ j, w j * M⁻¹ j j := Finset.sum_le_sum fun j _ => by
            refine mul_le_mul_of_nonneg_left ?_ (hw j)
            rw [hD j, one_div]
            exact inv_anti₀ (hpos j) (hX j).2.le
    · calc ∑ j, w j * M⁻¹ j j ≤ ∑ j, w j * (1 / (ν * (1 - ε))) :=
            Finset.sum_le_sum fun j _ => by
              refine mul_le_mul_of_nonneg_left ?_ (hw j)
              rw [hD j, one_div]
              exact inv_anti₀ (mul_pos hν (by linarith)) (hX j).1.le
        _ = (∑ j, w j) / (ν * (1 - ε)) := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
  calc μ.real {W | _} ≤ μ.real (⋃ j, E j) := measureReal_mono hsub
    _ ≤ ∑ j, μ.real (E j) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : Fin (q + 1), 60 / (ε ^ 4 * ν ^ 2) :=
        Finset.sum_le_sum fun j _ => measureReal_inv_gram_diag_deviation_le hqp j hε
    _ = _ := by simp


/-- **Non-asymptotic concentration of `Tr ((Wᵀ W)⁻¹)`.** For a `p × (q+1)` Gaussian matrix with
`q + 1 ≤ p`, `ν = p - q` and `0 < ε < 1`,
`ℙ (Tr ((Wᵀ W)⁻¹) ∉ [(q+1) / (ν (1+ε)), (q+1) / (ν (1-ε))]) ≤ 60 (q+1) / (ε⁴ ν²)`: the case of
unit weights of `measureReal_weighted_diag_inv_gram_deviation_le`. -/
theorem measureReal_trace_inv_gram_deviation_le {p q : ℕ} (hqp : q + 1 ≤ p) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) :
    (Measure.pi fun _ : Fin p => Measure.pi fun _ : Fin (q + 1) => gaussianReal 0 1).real
        {W | ¬ (((q + 1 : ℕ) : ℝ) / (((p - q : ℕ) : ℝ) * (1 + ε)) ≤
            ((Matrix.of W)ᵀ * Matrix.of W)⁻¹.trace ∧
          ((Matrix.of W)ᵀ * Matrix.of W)⁻¹.trace ≤
            ((q + 1 : ℕ) : ℝ) / (((p - q : ℕ) : ℝ) * (1 - ε)))} ≤
      ((q + 1 : ℕ) : ℝ) * (60 / (ε ^ 4 * ((p - q : ℕ) : ℝ) ^ 2)) := by
  simpa [Matrix.trace] using
    measureReal_weighted_diag_inv_gram_deviation_le hqp (fun _ => 1) (fun _ => zero_le_one) hε hε1


/-- **Concentration of `Tr (C (Wᵀ W)⁻¹)` for a PSD weight `C`.** For a `p × (q+1)` Gaussian matrix
with `q + 1 ≤ p`, `ν = p - q` and `0 < ε < 1`, the trace `Tr (C (Wᵀ W)⁻¹)` lies in
`[Tr C / (ν (1+ε)), Tr C / (ν (1-ε))]` except with probability at most `60 (q+1) / (ε⁴ ν²)`,
whatever the PSD matrix `C`. Diagonalize `C = U diag(w) Uᵀ`; orthogonal invariance
(`map_gaussianMatrix_mul_orthonormal`) turns `Uᵀ (Wᵀ W)⁻¹ U` into the inverse Gram matrix of
another Gaussian matrix, and the weighted diagonal bound applies. -/
theorem measure_trace_mul_inv_gram_deviation_le {p q : ℕ} (hqp : q + 1 ≤ p)
    (C : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (hC : C.PosSemidef) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1) :
    (Measure.pi fun _ : Fin p => Measure.pi fun _ : Fin (q + 1) => gaussianReal 0 1)
        {W | ¬ (C.trace / (((p - q : ℕ) : ℝ) * (1 + ε)) ≤
            (C * ((Matrix.of W)ᵀ * Matrix.of W)⁻¹).trace ∧
          (C * ((Matrix.of W)ᵀ * Matrix.of W)⁻¹).trace ≤
            C.trace / (((p - q : ℕ) : ℝ) * (1 - ε)))} ≤
      ENNReal.ofReal (((q + 1 : ℕ) : ℝ) * (60 / (ε ^ 4 * ((p - q : ℕ) : ℝ) ^ 2))) := by
  obtain ⟨U, w, hU, hw, hwsum, htr⟩ := exists_trace_mul_eq_sum_eigenvalues C hC
  set E : Set (Fin p → Fin (q + 1) → ℝ) :=
    {W | ¬ ((∑ j, w j) / (((p - q : ℕ) : ℝ) * (1 + ε)) ≤
        ∑ j, w j * ((Matrix.of W)ᵀ * Matrix.of W)⁻¹ j j ∧
      ∑ j, w j * ((Matrix.of W)ᵀ * Matrix.of W)⁻¹ j j ≤
        (∑ j, w j) / (((p - q : ℕ) : ℝ) * (1 - ε)))} with hE
  have hreal := measureReal_weighted_diag_inv_gram_deviation_le hqp w hw hε hε1
  refine le_trans (measure_mono ?_) (le_trans
    (measure_preimage_mul_orthonormal_le (ρ := Fin p) U hU E) ?_)
  swap
  · rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hreal
  intro W hW
  have hinv : ((Matrix.of fun i k => (Matrix.of W * U) i k)ᵀ *
      (Matrix.of fun i k => (Matrix.of W * U) i k))⁻¹ =
      Uᵀ * ((Matrix.of W)ᵀ * Matrix.of W)⁻¹ * U := by
    have h1 : (Matrix.of W * U)ᵀ * (Matrix.of W * U) =
        Uᵀ * ((Matrix.of W)ᵀ * Matrix.of W) * U := by
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    have hfW : (Matrix.of fun i k => (Matrix.of W * U) i k : Matrix (Fin p) (Fin (q + 1)) ℝ) =
        Matrix.of W * U := rfl
    rw [hfW, h1]
    exact inv_transpose_mul_mul_orthogonal _ U hU
  simp only [Set.mem_ofPred_eq, hE] at hW ⊢
  rw [hinv, hwsum, ← htr]
  exact hW


/-- `measureReal_trace_inv_gram_deviation_le` for `m ≥ 1` columns, with `ν = p - m + 1`. -/
theorem measure_trace_inv_gram_deviation_le {p m : ℕ} (hm : 0 < m) (hmp : m ≤ p) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) :
    (Measure.pi fun _ : Fin p => Measure.pi fun _ : Fin m => gaussianReal 0 1)
        {W | ¬ ((m : ℝ) / (((p - m + 1 : ℕ) : ℝ) * (1 + ε)) ≤
            ((Matrix.of W)ᵀ * Matrix.of W)⁻¹.trace ∧
          ((Matrix.of W)ᵀ * Matrix.of W)⁻¹.trace ≤ (m : ℝ) / (((p - m + 1 : ℕ) : ℝ) * (1 - ε)))} ≤
      ENNReal.ofReal ((m : ℝ) * (60 / (ε ^ 4 * ((p - m + 1 : ℕ) : ℝ) ^ 2))) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have h := measureReal_trace_inv_gram_deviation_le (p := p) (q := q) hmp hε hε1
  have e : p - (q + 1) + 1 = p - q := by omega
  rw [e]
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal h


open Filter Topology in
/-- **Limits of the degrees of freedom.** If `m_k ≤ p_k`, `p_k → ∞` and `m_k / p_k → ρ < 1`, then
`ν_k = p_k - m_k + 1` satisfies `ν_k → ∞` and `m_k / ν_k → ρ / (1 - ρ)`. -/
theorem tendsto_natCast_div_sub_add_one {ι : Type*} {l : Filter ι} {pp mm : ι → ℕ} {ρ : ℝ}
    (hρ1 : ρ < 1) (hmp : ∀ k, mm k ≤ pp k) (hp : Tendsto pp l atTop)
    (hr : Tendsto (fun k => (mm k : ℝ) / (pp k : ℝ)) l (𝓝 ρ)) :
    Tendsto (fun k => ((pp k - mm k + 1 : ℕ) : ℝ)) l atTop ∧
      Tendsto (fun k => (mm k : ℝ) / ((pp k - mm k + 1 : ℕ) : ℝ)) l (𝓝 (ρ / (1 - ρ))) := by
  have hpR : Tendsto (fun k => (pp k : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hp
  have hρ : 0 < 1 - ρ := by linarith
  have hratio : Tendsto (fun k => ((pp k - mm k + 1 : ℕ) : ℝ) / pp k) l (𝓝 (1 - ρ)) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ)).sub hr).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hpR)
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hpR.eventually_ne_atTop 0] with k hk
    rw [Nat.cast_add, Nat.cast_sub (hmp k), Nat.cast_one]
    field_simp
  constructor
  · refine (hratio.pos_mul_atTop hρ hpR).congr' ?_
    filter_upwards [hpR.eventually_ne_atTop 0] with k hk
    exact div_mul_cancel₀ _ hk
  · refine (hr.div hratio hρ.ne').congr' ?_
    filter_upwards [hpR.eventually_ne_atTop 0] with k hk
    exact div_div_div_cancel_right₀ hk _ _

open Filter Topology in
/-- **Convergence in probability of `Tr ((Wᵀ W)⁻¹)`** (Lemma 3.2, Part 2 of the notes). Let `W_k`
be `p_k × m_k` Gaussian matrices with `1 ≤ m_k ≤ p_k`, `p_k → ∞` and `m_k / p_k → ρ < 1`. Then for
every `ε > 0`, `ℙ (|Tr ((W_kᵀ W_k)⁻¹) - ρ / (1 - ρ)| ≥ ε) → 0`.

Proof: with `ν_k = p_k - m_k + 1`, `Tr ≈ m_k / ν_k → ρ / (1 - ρ)` on the event of
`measure_trace_inv_gram_deviation_le`, whose complement has probability at most
`60 m_k / (t⁴ ν_k²) → 0` for a fixed small `t` (`exists_pos_lt_sandwich`). -/
theorem tendsto_measure_trace_inv_gram_deviation {pp mm : ℕ → ℕ} {ρ : ℝ} (hρ1 : ρ < 1)
    (hm : ∀ k, 0 < mm k) (hmp : ∀ k, mm k ≤ pp k) (hp : Tendsto pp atTop atTop)
    (hr : Tendsto (fun k => (mm k : ℝ) / (pp k : ℝ)) atTop (𝓝 ρ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (Measure.pi fun _ : Fin (pp k) => Measure.pi fun _ : Fin (mm k) =>
        gaussianReal 0 1) {W | ε ≤ |((Matrix.of W)ᵀ * Matrix.of W)⁻¹.trace - ρ / (1 - ρ)|})
      atTop (𝓝 0) := by
  obtain ⟨hνtop, hck⟩ := tendsto_natCast_div_sub_add_one hρ1 hmp hp hr
  set c : ℝ := ρ / (1 - ρ) with hc
  obtain ⟨t, ht0, ht1, hlo, hhi⟩ := exists_pos_lt_sandwich (F := fun t => c / (1 + t))
    (G := fun t => c / (1 - t)) (L := c) (continuousAt_const.div (by fun_prop) (by norm_num))
    (continuousAt_const.div (by fun_prop) (by norm_num)) (by simp) (by simp) hε one_pos
  refine tendsto_measure_abs_sub_ge_of_sandwich _ (hck.div_const (1 + t)) (hck.div_const (1 - t))
    hlo hhi (ENNReal.tendsto_ofReal_mul_div_mul_sq hνtop hck 60 (t ^ 4)) (.of_forall fun k => ?_)
  simp only [div_div]
  exact measure_trace_inv_gram_deviation_le (hm k) (hmp k) ht0 ht1

end LinearRegression.DoubleDescent

end

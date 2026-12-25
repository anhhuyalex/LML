/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.NTK.Training.TwoLayer.Packing

/-!
# Two-layer network: Lipschitz bounds on the output Jacobian

Jacobian Lipschitz bound: the output Jacobian of the packed network is `O(1/√n)`-Lipschitz given a
bound `R` on the
readout weights (`outputJacobian_netFromParams_frobenius_sub_le`), and the second-order Taylor
bound for the training outputs (second-order Taylor bound).

## Main results and proof outline

- `empiricalNTKMatrix_netFromParams_apply`:
  Two-block decomposition of the empirical NTK matrix.
- `outputJacobian_netFromParams_frobenius_sub_le` : The output Jacobian
  is `O(1/√n)`-Lipschitz, given a bound `R` on the readout weights.
- `norm_trainingOutputs_netFromParams_sub_linearization_le` : Second-order Taylor
  bound `(K / (2 √n)) ‖θ - θ₀‖²` for the packed network (hidden and readout weights trained).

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

/-! ### Local Lipschitz Bound on the Output Jacobian -/

/-- The squared norm of a parameter difference splits into an input-weight part and a readout part.
-/
lemma norm_sq_sub_unpack (n d : ℕ) (θ₁ θ₂ : EuclideanSpace ℝ (Fin (n * d + n))) :
    ‖θ₁ - θ₂‖ ^ 2 =
      (∑ i : Fin n, ∑ j : Fin d, (θ₁ (paramIndexEquiv n d (Sum.inl (i, j))) -
          θ₂ (paramIndexEquiv n d (Sum.inl (i, j)))) ^ 2) +
      ∑ i : Fin n, (θ₁ (paramIndexEquiv n d (Sum.inr i)) - θ₂ (paramIndexEquiv n d (Sum.inr i))) ^ 2
          := by
  rw [EuclideanSpace.real_norm_sq_eq, ← Equiv.sum_comp (paramIndexEquiv n d),
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [PiLp.sub_apply]

/-- Cauchy–Schwarz for a difference: `(x ⬝ᵥ z - y ⬝ᵥ z)² ≤ ‖x - y‖² ‖z‖²`. -/
lemma dotProduct_sub_sq_le (d : ℕ) (x y z : Fin d → ℝ) :
    (x ⬝ᵥ z - y ⬝ᵥ z) ^ 2 ≤ (∑ j : Fin d, (x j - y j) ^ 2) * (∑ j : Fin d, z j ^ 2) := by
  rw [← sub_dotProduct]
  exact sq_dotProduct_le (x - y) z

/-- The squared Frobenius distance between the output Jacobians at two parameters is the sum, over
data points and neurons, of the squared differences of the input-weight and readout gradient
blocks. -/
lemma outputJacobian_sub_frobenius_norm_sq (φ : ℝ → ℝ) (n d m : ℕ)
    (X : Fin m → Fin d → ℝ) (θ₁ θ₂ : EuclideanSpace ℝ (Fin (n * d + n)))
    (hφ₁ : ∀ α : Fin m, ∀ i : Fin n, DifferentiableAt ℝ φ
        ((fun j => θ₁ (paramIndexEquiv n d (Sum.inl (i, j)))) ⬝ᵥ X α))
    (hφ₂ : ∀ α : Fin m, ∀ i : Fin n, DifferentiableAt ℝ φ
        ((fun j => θ₂ (paramIndexEquiv n d (Sum.inl (i, j)))) ⬝ᵥ X α)) :
    ‖outputJacobian (netFromParams φ n d) X θ₁ -
        outputJacobian (netFromParams φ n d) X θ₂‖ ^ 2 =
      (∑ α : Fin m, ∑ i : Fin n, ∑ j : Fin d,
        (gradW φ n d (X α) θ₁ i j - gradW φ n d (X α) θ₂ i j) ^ 2) +
      ∑ α : Fin m, ∑ i : Fin n,
        (gradA φ n d (X α) θ₁ i - gradA φ n d (X α) θ₂ i) ^ 2 := by
  rw [matrix_frobenius_norm_sq]
  simp_rw [Matrix.sub_apply]
  simp_rw [← Equiv.sum_comp (paramIndexEquiv n d)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro α _
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [outputJacobian_netFromParams_apply_W φ n d m X θ₁ hφ₁ α i j]
    rw [outputJacobian_netFromParams_apply_W φ n d m X θ₂ hφ₂ α i j]
  · apply Finset.sum_congr rfl
    intro i _
    rw [outputJacobian_netFromParams_apply_a φ n d m X θ₁ hφ₁ α i]
    rw [outputJacobian_netFromParams_apply_a φ n d m X θ₂ hφ₂ α i]

/-- Lipschitz bound for the gradient block of a single neuron: the squared gradient difference is at
most `n⁻¹ (2 R² C₂² Sx² + 3 C₁² Sx)` times the squared parameter difference of that neuron,
where `Sx = ‖x‖²`. -/
lemma grad_single_neuron_sub_le (φ : ℝ → ℝ) (n d : ℕ) (x : Fin d → ℝ)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin (n * d + n))) (i : Fin n)
    (C₁ C₂ R : ℝ)
    (hφ_lip : ∀ u v, |φ u - φ v| ≤ C₁ * |u - v|)
    (hderiv_bound : ∀ z, |deriv φ z| ≤ C₁)
    (hderiv_lip : ∀ u v, |deriv φ u - deriv φ v| ≤ C₂ * |u - v|)
    (ha₁ : |θ₁ (paramIndexEquiv n d (Sum.inr i))| ≤ R) :
    let Sx := ∑ j : Fin d, x j ^ 2
    let Wdiff := ∑ j : Fin d, (θ₁ (paramIndexEquiv n d (Sum.inl (i, j))) -
        θ₂ (paramIndexEquiv n d (Sum.inl (i, j)))) ^ 2
    let Adiff := (θ₁ (paramIndexEquiv n d (Sum.inr i)) - θ₂ (paramIndexEquiv n d (Sum.inr i))) ^ 2
    (∑ j : Fin d, (gradW φ n d x θ₁ i j - gradW φ n d x θ₂ i j) ^ 2) +
      (gradA φ n d x θ₁ i - gradA φ n d x θ₂ i) ^ 2 ≤
        (n : ℝ)⁻¹ * (2 * R ^ 2 * C₂ ^ 2 * Sx ^ 2 + 3 * C₁ ^ 2 * Sx) * (Wdiff + Adiff) := by
  intro Sx Wdiff Adiff
  set a₁ := θ₁ (paramIndexEquiv n d (Sum.inr i))
  set a₂ := θ₂ (paramIndexEquiv n d (Sum.inr i))
  set u₁ := (fun j => θ₁ (paramIndexEquiv n d (Sum.inl (i, j)))) ⬝ᵥ x
  set u₂ := (fun j => θ₂ (paramIndexEquiv n d (Sum.inl (i, j)))) ⬝ᵥ x
  have hSx : 0 ≤ Sx := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hWdiff : 0 ≤ Wdiff := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hAdiff : 0 ≤ Adiff := sq_nonneg _
  have hroot : ((n : ℝ)⁻¹.sqrt) ^ 2 = (n : ℝ)⁻¹ := Real.sq_sqrt (by positivity)
  have hu : (u₁ - u₂) ^ 2 ≤ Wdiff * Sx := dotProduct_sub_sq_le d _ _ x
  have hlip {f : ℝ → ℝ} {C : ℝ} (hf : ∀ u v, |f u - f v| ≤ C * |u - v|) :
      (f u₁ - f u₂) ^ 2 ≤ C ^ 2 * (Wdiff * Sx) := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hf u₁ u₂) 2
    rw [sq_abs, mul_pow, sq_abs] at h
    exact h.trans (by gcongr)
  have ha : a₁ ^ 2 ≤ R ^ 2 := sq_le_sq.2 (ha₁.trans (le_abs_self R))
  have hd₂ : deriv φ u₂ ^ 2 ≤ C₁ ^ 2 := sq_le_sq.2 ((hderiv_bound u₂).trans (le_abs_self C₁))
  have hD : (a₁ * deriv φ u₁ - a₂ * deriv φ u₂) ^ 2 ≤
      2 * (R ^ 2 * (C₂ ^ 2 * (Wdiff * Sx)) + Adiff * C₁ ^ 2) :=
    calc (a₁ * deriv φ u₁ - a₂ * deriv φ u₂) ^ 2
        = (a₁ * (deriv φ u₁ - deriv φ u₂) + (a₁ - a₂) * deriv φ u₂) ^ 2 := by ring
      _ ≤ 2 * (a₁ ^ 2 * (deriv φ u₁ - deriv φ u₂) ^ 2 + Adiff * deriv φ u₂ ^ 2) := by
          rw [← mul_pow, ← mul_pow]
          exact add_sq_le
      _ ≤ _ := by
          gcongr
          exact hlip hderiv_lip
  have hW : ∑ j : Fin d, (gradW φ n d x θ₁ i j - gradW φ n d x θ₂ i j) ^ 2 =
      (n : ℝ)⁻¹ * ((a₁ * deriv φ u₁ - a₂ * deriv φ u₂) ^ 2 * Sx) := by
    rw [← hroot, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [gradW, a₁, a₂, u₁, u₂]; ring
  have hA : (gradA φ n d x θ₁ i - gradA φ n d x θ₂ i) ^ 2 = (n : ℝ)⁻¹ * (φ u₁ - φ u₂) ^ 2 := by
    rw [← hroot]
    simp only [gradA, u₁, u₂]
    ring
  have hrest : 0 ≤ (n : ℝ)⁻¹ * (2 * R ^ 2 * C₂ ^ 2 * Sx ^ 2 * Adiff + 2 * C₁ ^ 2 * Sx * Wdiff +
      C₁ ^ 2 * Sx * Adiff) := by positivity
  calc _ ≤ (n : ℝ)⁻¹ * (2 * (R ^ 2 * (C₂ ^ 2 * (Wdiff * Sx)) + Adiff * C₁ ^ 2) * Sx) +
        (n : ℝ)⁻¹ * (C₁ ^ 2 * (Wdiff * Sx)) := by
        rw [hW, hA]
        gcongr
        exact hlip hφ_lip
    _ ≤ _ := le_of_sub_nonneg (hrest.trans_eq (by ring))

/-- Lipschitz bound for the full gradient: summing the single-neuron bounds gives `‖∇f(θ₁) -
∇f(θ₂)‖² ≤ n⁻¹ (2 R² C₂² Sx² + 3 C₁² Sx) ‖θ₁ - θ₂‖²`. -/
lemma grad_sum_neurons_sub_le (φ : ℝ → ℝ) (n d : ℕ) (x : Fin d → ℝ)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin (n * d + n)))
    (C₁ C₂ R : ℝ)
    (hφ_lip : ∀ u v, |φ u - φ v| ≤ C₁ * |u - v|)
    (hderiv_bound : ∀ z, |deriv φ z| ≤ C₁)
    (hderiv_lip : ∀ u v, |deriv φ u - deriv φ v| ≤ C₂ * |u - v|)
    (ha₁ : ∀ i : Fin n, |θ₁ (paramIndexEquiv n d (Sum.inr i))| ≤ R) :
    let Sx := ∑ j : Fin d, x j ^ 2
    (∑ i : Fin n, ∑ j : Fin d, (gradW φ n d x θ₁ i j - gradW φ n d x θ₂ i j) ^ 2) +
      ∑ i : Fin n, (gradA φ n d x θ₁ i - gradA φ n d x θ₂ i) ^ 2 ≤
        (n : ℝ)⁻¹ * (2 * R ^ 2 * C₂ ^ 2 * Sx ^ 2 + 3 * C₁ ^ 2 * Sx) * ‖θ₁ - θ₂‖ ^ 2 := by
  dsimp only
  let Sx := ∑ j : Fin d, x j ^ 2
  have h_single : ∀ i : Fin n,
      (∑ j : Fin d, (gradW φ n d x θ₁ i j - gradW φ n d x θ₂ i j) ^ 2) +
        (gradA φ n d x θ₁ i - gradA φ n d x θ₂ i) ^ 2 ≤
          (n : ℝ)⁻¹ * (2 * R ^ 2 * C₂ ^ 2 * Sx ^ 2 + 3 * C₁ ^ 2 * Sx) *
            ((∑ j : Fin d, (θ₁ (paramIndexEquiv n d (Sum.inl (i, j))) -
                θ₂ (paramIndexEquiv n d (Sum.inl (i, j)))) ^ 2) +
             (θ₁ (paramIndexEquiv n d (Sum.inr i)) - θ₂ (paramIndexEquiv n d (Sum.inr i))) ^ 2) :=
                 by
    intro i
    exact grad_single_neuron_sub_le φ n d x θ₁ θ₂ i C₁ C₂ R
      hφ_lip hderiv_bound hderiv_lip (ha₁ i)
  rw [← Finset.sum_add_distrib]
  calc
    (∑ i : Fin n, ((∑ j : Fin d, (gradW φ n d x θ₁ i j - gradW φ n d x θ₂ i j) ^ 2) +
        (gradA φ n d x θ₁ i - gradA φ n d x θ₂ i) ^ 2))
      ≤ ∑ i : Fin n, (n : ℝ)⁻¹ * (2 * R ^ 2 * C₂ ^ 2 * Sx ^ 2 + 3 * C₁ ^ 2 * Sx) *
          ((∑ j : Fin d, (θ₁ (paramIndexEquiv n d (Sum.inl (i, j))) -
              θ₂ (paramIndexEquiv n d (Sum.inl (i, j)))) ^ 2) +
           (θ₁ (paramIndexEquiv n d (Sum.inr i)) - θ₂ (paramIndexEquiv n d (Sum.inr i))) ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        exact h_single i
    _ = (n : ℝ)⁻¹ * (2 * R ^ 2 * C₂ ^ 2 * Sx ^ 2 + 3 * C₁ ^ 2 * Sx) *
        ∑ i : Fin n, ((∑ j : Fin d, (θ₁ (paramIndexEquiv n d (Sum.inl (i, j))) -
            θ₂ (paramIndexEquiv n d (Sum.inl (i, j)))) ^ 2) +
           (θ₁ (paramIndexEquiv n d (Sum.inr i)) - θ₂ (paramIndexEquiv n d (Sum.inr i))) ^ 2) := by
      rw [← Finset.mul_sum]
    _ = (n : ℝ)⁻¹ * (2 * R ^ 2 * C₂ ^ 2 * Sx ^ 2 + 3 * C₁ ^ 2 * Sx) * ‖θ₁ - θ₂‖ ^ 2 := by
      rw [Finset.sum_add_distrib]
      rw [← norm_sq_sub_unpack n d θ₁ θ₂]

/-- Local Lipschitz bound on the output Jacobian of `netFromParams` in Frobenius norm.
For parameters `θ₁, θ₂` whose readout weights are bounded by `R`, the Frobenius difference
`‖J(θ₁) - J(θ₂)‖` is bounded by `(K / √n) * ‖θ₁ - θ₂‖`, where `K` is width-independent.
The `1 / √n` scaling rate is explicit. -/
theorem outputJacobian_netFromParams_frobenius_sub_le
    (φ : ℝ → ℝ) (n d m : ℕ) (hn : 0 < n) (X : Fin m → Fin d → ℝ)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin (n * d + n)))
    (C₁ C₂ R : ℝ)
    (hφ_lip : ∀ u v, |φ u - φ v| ≤ C₁ * |u - v|)
    (hderiv_bound : ∀ z, |deriv φ z| ≤ C₁)
    (hderiv_lip : ∀ u v, |deriv φ u - deriv φ v| ≤ C₂ * |u - v|)
    (hφ₁ : ∀ α : Fin m, ∀ i : Fin n, DifferentiableAt ℝ φ
        ((fun j => θ₁ (paramIndexEquiv n d (Sum.inl (i, j)))) ⬝ᵥ X α))
    (hφ₂ : ∀ α : Fin m, ∀ i : Fin n, DifferentiableAt ℝ φ
        ((fun j => θ₂ (paramIndexEquiv n d (Sum.inl (i, j)))) ⬝ᵥ X α))
    (ha₁ : ∀ i : Fin n, |θ₁ (paramIndexEquiv n d (Sum.inr i))| ≤ R) :
    let K := Real.sqrt (∑ α : Fin m, (2 * R ^ 2 * C₂ ^ 2 * (∑ j : Fin d, X α j ^ 2) ^ 2 +
      3 * C₁ ^ 2 * (∑ j : Fin d, X α j ^ 2)))
    ‖outputJacobian (netFromParams φ n d) X θ₁ -
      outputJacobian (netFromParams φ n d) X θ₂‖ ≤
        (K / Real.sqrt (n : ℝ)) * ‖θ₁ - θ₂‖ := by
  dsimp only
  have h0 : 0 ≤ ∑ α : Fin m, (2 * R ^ 2 * C₂ ^ 2 * (∑ j : Fin d, X α j ^ 2) ^ 2 +
      3 * C₁ ^ 2 * (∑ j : Fin d, X α j ^ 2)) := by positivity
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [outputJacobian_sub_frobenius_norm_sq φ n d m X θ₁ θ₂ hφ₁ hφ₂, ← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum fun α _ => grad_sum_neurons_sub_le φ n d (X α) θ₁ θ₂ C₁ C₂ R
    hφ_lip hderiv_bound hderiv_lip ha₁).trans_eq ?_
  have hK : (Real.sqrt (∑ α : Fin m, (2 * R ^ 2 * C₂ ^ 2 * (∑ j : Fin d, X α j ^ 2) ^ 2 +
      3 * C₁ ^ 2 * (∑ j : Fin d, X α j ^ 2))) / Real.sqrt (n : ℝ)) ^ 2 =
      (n : ℝ)⁻¹ * ∑ α : Fin m, (2 * R ^ 2 * C₂ ^ 2 * (∑ j : Fin d, X α j ^ 2) ^ 2 +
        3 * C₁ ^ 2 * (∑ j : Fin d, X α j ^ 2)) := by
    rw [div_pow, Real.sq_sqrt h0, Real.sq_sqrt n.cast_nonneg, div_eq_inv_mul]
  rw [← Finset.sum_mul, ← Finset.mul_sum, mul_pow, hK]

/-- **Second-order Taylor bound for the packed two-layer network.** The network `netFromParams`
trains both the hidden weights and the readout weights, so its linearization at `θ₀` involves the
mixed hidden/readout derivative; the remainder is nevertheless controlled by the Jacobian Lipschitz
bound `outputJacobian_netFromParams_frobenius_sub_le`, which needs a bound `R` only on the readout
weights of the *base point* `θ₀`, not of `θ`. For every `θ`,
`‖f(θ) - f(θ₀) - J(θ₀) (θ - θ₀)‖ ≤ (K / (2 √n)) ‖θ - θ₀‖²`, where `f` and `J` are the training
outputs and the output Jacobian on the dataset `X`, and `K` is the constant of the Jacobian bound.
For a single test input use `m = 1`. -/
theorem norm_trainingOutputs_netFromParams_sub_linearization_le
    (φ : ℝ → ℝ) (hφ : Differentiable ℝ φ) (n d m : ℕ) (hn : 0 < n) (X : Fin m → Fin d → ℝ)
    (θ₀ θ : EuclideanSpace ℝ (Fin (n * d + n)))
    (C₁ C₂ R : ℝ)
    (hφ_lip : ∀ u v, |φ u - φ v| ≤ C₁ * |u - v|)
    (hderiv_bound : ∀ z, |deriv φ z| ≤ C₁)
    (hderiv_lip : ∀ u v, |deriv φ u - deriv φ v| ≤ C₂ * |u - v|)
    (ha : ∀ i : Fin n, |θ₀ (paramIndexEquiv n d (Sum.inr i))| ≤ R) :
    ‖WithLp.toLp 2 (fun α => netFromParams φ n d (X α) θ) -
        WithLp.toLp 2 (fun α => netFromParams φ n d (X α) θ₀) -
        WithLp.toLp 2 (outputJacobian (netFromParams φ n d) X θ₀ *ᵥ (θ - θ₀).ofLp)‖ ≤
      (Real.sqrt (∑ α : Fin m, (2 * R ^ 2 * C₂ ^ 2 * (∑ j : Fin d, X α j ^ 2) ^ 2 +
        3 * C₁ ^ 2 * (∑ j : Fin d, X α j ^ 2))) / Real.sqrt (n : ℝ)) / 2 * ‖θ - θ₀‖ ^ 2 :=
  norm_trainingOutputs_sub_linearization_le (netFromParams φ n d) X θ₀ ‖θ - θ₀‖ _
    (fun z _ β => (hasFDerivAt_netFromParams φ n d (X β) z
      fun _ => hφ.differentiableAt).differentiableAt)
    (fun z _ => by
      rw [norm_sub_rev (outputJacobian _ X z), norm_sub_rev z θ₀]
      exact outputJacobian_netFromParams_frobenius_sub_le φ n d m hn X θ₀ z C₁ C₂ R
        hφ_lip hderiv_bound hderiv_lip (fun _ _ => hφ.differentiableAt)
        (fun _ _ => hφ.differentiableAt) ha)
    le_rfl

/-- **Second-order Taylor bound at a single input.** The scalar form of
`norm_trainingOutputs_netFromParams_sub_linearization_le`, valid at any (training or test) input
`x`: `|f(x; θ) - f(x; θ₀) - ⟪∇f(x; θ₀), θ - θ₀⟫| ≤ (K_x / (2 √n)) ‖θ - θ₀‖²`, where
`K_x² = 2 R² C₂² ‖x‖⁴ + 3 C₁² ‖x‖²` and `R` bounds the readout weights of `θ₀`. -/
theorem abs_netFromParams_sub_linearization_le
    (φ : ℝ → ℝ) (hφ : Differentiable ℝ φ) (n d : ℕ) (hn : 0 < n) (x : Fin d → ℝ)
    (θ₀ θ : EuclideanSpace ℝ (Fin (n * d + n)))
    (C₁ C₂ R : ℝ)
    (hφ_lip : ∀ u v, |φ u - φ v| ≤ C₁ * |u - v|)
    (hderiv_bound : ∀ z, |deriv φ z| ≤ C₁)
    (hderiv_lip : ∀ u v, |deriv φ u - deriv φ v| ≤ C₂ * |u - v|)
    (ha : ∀ i : Fin n, |θ₀ (paramIndexEquiv n d (Sum.inr i))| ≤ R) :
    |netFromParams φ n d x θ - netFromParams φ n d x θ₀ -
        ⟪gradParams φ n d x θ₀, θ - θ₀⟫| ≤
      (Real.sqrt (2 * R ^ 2 * C₂ ^ 2 * (∑ j : Fin d, x j ^ 2) ^ 2 +
        3 * C₁ ^ 2 * (∑ j : Fin d, x j ^ 2)) / Real.sqrt (n : ℝ)) / 2 * ‖θ - θ₀‖ ^ 2 := by
  have h := norm_trainingOutputs_netFromParams_sub_linearization_le φ hφ n d 1 hn (fun _ => x)
    θ₀ θ C₁ C₂ R hφ_lip hderiv_bound hderiv_lip ha
  have hcoord : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |v 0| := fun v => by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  rw [hcoord] at h
  simp only [PiLp.sub_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton] at h
  convert h using 2
  simp only [outputJacobian, Matrix.mulVec_apply, dotProduct, tangentFeature, PiLp.inner_apply]
  rw [gradient_netFromParams φ n d x θ₀ (fun _ => hφ _)]
  simp [mul_comm]

/-- **Lipschitz bound for the tangent feature at one input.** The packed gradient at an input `x`
is `(K_x / √n)`-Lipschitz relative to a base point `θ₀` whose readout weights are bounded by `R`,
`K_x² = 2 R² C₂² ‖x‖⁴ + 3 C₁² ‖x‖²`. This is `outputJacobian_netFromParams_frobenius_sub_le` for
the one-point dataset `{x}`, whose Jacobian is the row `∇f(x; θ)`. -/
theorem norm_gradParams_sub_le
    (φ : ℝ → ℝ) (hφ : Differentiable ℝ φ) (n d : ℕ) (hn : 0 < n) (x : Fin d → ℝ)
    (θ₀ θ : EuclideanSpace ℝ (Fin (n * d + n)))
    (C₁ C₂ R : ℝ)
    (hφ_lip : ∀ u v, |φ u - φ v| ≤ C₁ * |u - v|)
    (hderiv_bound : ∀ z, |deriv φ z| ≤ C₁)
    (hderiv_lip : ∀ u v, |deriv φ u - deriv φ v| ≤ C₂ * |u - v|)
    (ha : ∀ i : Fin n, |θ₀ (paramIndexEquiv n d (Sum.inr i))| ≤ R) :
    ‖gradParams φ n d x θ - gradParams φ n d x θ₀‖ ≤
      (Real.sqrt (2 * R ^ 2 * C₂ ^ 2 * (∑ j : Fin d, x j ^ 2) ^ 2 +
        3 * C₁ ^ 2 * (∑ j : Fin d, x j ^ 2)) / Real.sqrt (n : ℝ)) * ‖θ - θ₀‖ := by
  have h := outputJacobian_netFromParams_frobenius_sub_le φ n d 1 hn (fun _ => x) θ₀ θ C₁ C₂ R
    hφ_lip hderiv_bound hderiv_lip (fun _ _ => hφ.differentiableAt)
    (fun _ _ => hφ.differentiableAt) ha
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  rw [norm_sub_rev θ₀ θ] at h
  have hEq : ‖outputJacobian (netFromParams φ n d) (fun _ : Fin 1 => x) θ₀ -
      outputJacobian (netFromParams φ n d) (fun _ : Fin 1 => x) θ‖ =
      ‖gradParams φ n d x θ - gradParams φ n d x θ₀‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [matrix_frobenius_norm_sq, EuclideanSpace.real_norm_sq_eq]
    simp only [outputJacobian, Matrix.sub_apply, Matrix.of_apply, Finset.univ_unique,
      Finset.sum_singleton, tangentFeature_netFromParams_of_differentiable φ hφ, PiLp.sub_apply]
    exact Finset.sum_congr rfl fun j _ => by ring
  exact hEq ▸ h

/-- The empirical NTK Gram matrix of `netFromParams` decomposes into the sum of the
input-weight Gram matrix and the readout Gram matrix (empirical covariance). -/
theorem empiricalNTKMatrix_netFromParams_apply (φ : ℝ → ℝ) (n d m : ℕ)
    (X : Fin m → Fin d → ℝ) (θ : EuclideanSpace ℝ (Fin (n * d + n)))
    (hφ : ∀ α : Fin m, ∀ i : Fin n, DifferentiableAt ℝ φ
        ((fun j => θ (paramIndexEquiv n d (Sum.inl (i, j)))) ⬝ᵥ X α))
    (α β : Fin m) :
    empiricalNTKMatrix (netFromParams φ n d) X θ α β =
      (∑ i : Fin n, gradW φ n d (X α) θ i ⬝ᵥ gradW φ n d (X β) θ i) +
      ∑ i : Fin n, gradA φ n d (X α) θ i * gradA φ n d (X β) θ i := by
  rw [empiricalNTKMatrix_apply]
  rw [tangentFeature_netFromParams φ n d (X α) θ (hφ α)]
  rw [tangentFeature_netFromParams φ n d (X β) θ (hφ β)]
  exact inner_packParams_packParams _ _ _ _

end

end NTK

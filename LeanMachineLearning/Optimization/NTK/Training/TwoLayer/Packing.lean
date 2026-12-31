/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.Optimization.NTK.Training.GradientFlow
public import LeanMachineLearning.Optimization.NTK.Initialization.Setup
public import LeanMachineLearning.Optimization.NTK.Shallow.DatasetNTK

/-!
# Two-layer network: parameter packing, gradients and the Jacobian norm

Bridges the curried `(W, a)` representation to the flat parameter vector `θ` expected by
`tangentFeature`, `outputJacobian` and `empiricalNTKMatrix`: `packParams`, `netFromParams`, `gradW`,
`gradA`, the Fréchet derivative and gradient of the packed network, the forward-gradient-flow
coordinate equations, and the Frobenius-norm concentration of the output Jacobian at initialization.

## Main results and proof outline

* `Packing` : `packParams`, `netFromParams`, gradients, coordinate equations, Jacobian norm
  concentration.
- `packParams W a`: Pack weights `W` and readout `a` into a flat parameter vector `θ`.
- Weight and readout coordinates are selected directly with `paramIndexEquiv`.
- `netFromParams φ n d x θ`: Single-output network evaluation from flat parameter `θ`.
- `gradW φ n d x θ`: Gradient block for `W`, evaluated at `(x, θ)`.
- `gradA φ n d x θ`: Gradient block for `a`, evaluated at `(x, θ)`.
- `gradParams φ n d x θ`: Packed gradient vector of `netFromParams`.
- `unpackW_packParams`, `unpackA_packParams`: Left inverse equations.
- `packParams_unpack`: Right inverse equation for the explicit coordinate projections.
- `inner_packParams`: Inner product `⟪packParams W a, v⟫` in terms of components.
- `inner_packParams_packParams`: Inner product `⟪packParams W₁ a₁, packParams W₂ a₂⟫`.
- `hasFDerivAt_netFromParams`: Fréchet derivative of `netFromParams` with respect to `θ`.
- `hasGradientAt_netFromParams`: Gradient of `netFromParams`.
- `tangentFeature_netFromParams`: Closed form for `tangentFeature (netFromParams φ n d) x θ`.
- `unpackW_tangentFeature`, `unpackA_tangentFeature`: Component-wise tangent feature equations.
- `outputJacobian_netFromParams_apply_W`, `outputJacobian_netFromParams_apply_a`:
  Row evaluations of the output Jacobian delegating to `gradW` / `gradA`.
- `forwardGF_readout_hasDerivAt`, `forwardGF_inputWeight_hasDerivAt`:
  Coordinate equations `∂_t a_i`, `∂_t W_{ij}` of the forward gradient flow.
- `outputJacobian_netFromParams_frobenius_norm_concentration` : The
  output Jacobian's Frobenius norm is `O(1)` (width-independent) with probability `≥ 1 - δ`.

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

/-- Canonical bijection between the disjoint union `(Fin n × Fin d) ⊕ Fin n` and the packed
index type `Fin (n * d + n)`. The left summand indexes `W_{i, j}` and the right summand
indexes `a_i`. -/
def paramIndexEquiv (n d : ℕ) : (Fin n × Fin d) ⊕ Fin n ≃ Fin (n * d + n) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin n))).trans finSumFinEquiv

/-- The inverse of `paramIndexEquiv` sends the index of weight `W i j` back to `Sum.inl (i, j)`.

This is kept as an explicit rewrite lemma rather than a simp rule, since it is an instance of
`Equiv.symm_apply_apply`. -/
lemma paramIndexEquiv_symm_idxW {n d : ℕ} (i : Fin n) (j : Fin d) :
    (paramIndexEquiv n d).symm (paramIndexEquiv n d (Sum.inl (i, j))) = Sum.inl (i, j) :=
  (paramIndexEquiv n d).symm_apply_apply (Sum.inl (i, j))

/-- The inverse of `paramIndexEquiv` sends the index of readout `a i` back to `Sum.inr i`.

This is kept as an explicit rewrite lemma rather than a simp rule, since it is an instance of
`Equiv.symm_apply_apply`. -/
lemma paramIndexEquiv_symm_idxA {n d : ℕ} (i : Fin n) :
    (paramIndexEquiv n d).symm (paramIndexEquiv n d (Sum.inr i)) = Sum.inr i :=
  (paramIndexEquiv n d).symm_apply_apply (Sum.inr i)

/-- Pack input weights `W` and readout weights `a` into a single flat vector in
`EuclideanSpace ℝ (Fin (n * d + n))`. -/
noncomputable def packParams {n d : ℕ} (W : Fin n → Fin d → ℝ) (a : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin (n * d + n)) :=
  WithLp.toLp 2 (fun k => match (paramIndexEquiv n d).symm k with
    | Sum.inl (i, j) => W i j
    | Sum.inr i => a i)

/-- The packed parameter vector has entry `W i j` at `paramIndexEquiv n d (Sum.inl (i, j))`. -/
lemma packParams_apply_idxW {n d : ℕ} (W : Fin n → Fin d → ℝ) (a : Fin n → ℝ)
    (i : Fin n) (j : Fin d) :
    packParams W a (paramIndexEquiv n d (Sum.inl (i, j))) = W i j := by
  dsimp [packParams]
  rw [paramIndexEquiv_symm_idxW]

/-- The packed parameter vector has entry `a i` at `paramIndexEquiv n d (Sum.inr i)`. -/
lemma packParams_apply_idxA {n d : ℕ} (W : Fin n → Fin d → ℝ) (a : Fin n → ℝ)
    (i : Fin n) :
    packParams W a (paramIndexEquiv n d (Sum.inr i)) = a i := by
  dsimp [packParams]
  rw [paramIndexEquiv_symm_idxA]

/-- The hidden-weight row recovered from `packParams`; this function equality rewrites dot
products directly. -/
lemma packParams_weight_row {n d : ℕ} (W : Fin n → Fin d → ℝ) (a : Fin n → ℝ) (i : Fin n) :
    (fun j => packParams W a (paramIndexEquiv n d (Sum.inl (i, j)))) = W i := by
  ext j
  exact packParams_apply_idxW W a i j

/-- Unpacking the weights of a packed parameter vector returns `W`. -/
lemma unpackW_packParams {n d : ℕ} (W : Fin n → Fin d → ℝ) (a : Fin n → ℝ) :
    (fun i j => packParams W a (paramIndexEquiv n d (Sum.inl (i, j)))) = W := by
  ext i j
  exact packParams_apply_idxW W a i j

/-- Unpacking the readout of a packed parameter vector returns `a`. -/
lemma unpackA_packParams {n d : ℕ} (W : Fin n → Fin d → ℝ) (a : Fin n → ℝ) :
    (fun i => packParams W a (paramIndexEquiv n d (Sum.inr i))) = a := by
  ext i
  exact packParams_apply_idxA W a i

/-- Packing the unpacked weights and readout of `θ` returns `θ`. -/
@[simp]
lemma packParams_unpack {n d : ℕ} (θ : EuclideanSpace ℝ (Fin (n * d + n))) :
    packParams (fun i j => θ (paramIndexEquiv n d (Sum.inl (i, j))) )
      (fun i => θ (paramIndexEquiv n d (Sum.inr i))) = θ := by
  ext k
  dsimp [packParams]
  cases h : (paramIndexEquiv n d).symm k with
  | inl p =>
    rcases p with ⟨i, j⟩
    have h_k : k = paramIndexEquiv n d (Sum.inl (i, j)) := by
      rw [← (paramIndexEquiv n d).apply_symm_apply k, h]
    rw [h_k]
  | inr i =>
    have h_k : k = paramIndexEquiv n d (Sum.inr i) := by
      rw [← (paramIndexEquiv n d).apply_symm_apply k, h]
    rw [h_k]

/-- Packing hidden and readout weights into the parameter vector is continuous: it is a coordinate
rearrangement. -/
lemma continuous_packParams {n d : ℕ} :
    Continuous (fun p : (Fin n → Fin d → ℝ) × (Fin n → ℝ) => packParams p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  rcases h : (paramIndexEquiv n d).symm k with ⟨i, j⟩ | i
  · exact (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
  · exact (continuous_apply i).comp continuous_snd

/-- The continuous linear map `θ ↦ (fun j => θ (paramIndexEquiv n d (Sum.inl (i, j)))) ⬝ᵥ x`.
    Internal helper. -/
private noncomputable def dotW_CLM {n d : ℕ} (i : Fin n) (x : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin (n * d + n)) →L[ℝ] ℝ :=
  ∑ j : Fin d, (x j) • EuclideanSpace.proj (paramIndexEquiv n d (Sum.inl (i, j)))

private lemma dotW_CLM_apply {n d : ℕ} (i : Fin n) (x : Fin d → ℝ)
    (θ : EuclideanSpace ℝ (Fin (n * d + n))) :
    dotW_CLM i x θ = (fun j => θ (paramIndexEquiv n d (Sum.inl (i, j)))) ⬝ᵥ x := by
  simp only [dotW_CLM, sum_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The inner product `⟪packParams W a, v⟫` expressed as a sum over the
two coordinate blocks. -/
lemma inner_packParams {n d : ℕ} (W : Fin n → Fin d → ℝ) (a : Fin n → ℝ)
    (v : EuclideanSpace ℝ (Fin (n * d + n))) :
    ⟪packParams W a, v⟫ =
      (∑ i : Fin n, ∑ j : Fin d, W i j * v (paramIndexEquiv n d (Sum.inl (i, j)))) +
      ∑ i : Fin n, a i * v (paramIndexEquiv n d (Sum.inr i)) := by
  rw [PiLp.inner_apply, ← Equiv.sum_comp (paramIndexEquiv n d), Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  simp only [packParams_apply_idxW, packParams_apply_idxA, RCLike.inner_apply', conj_trivial]

/-- Inner product of two packed parameter vectors decomposes into weight-matrix
inner products plus readout-vector inner product. -/
lemma inner_packParams_packParams {n d : ℕ}
    (W₁ W₂ : Fin n → Fin d → ℝ) (a₁ a₂ : Fin n → ℝ) :
    ⟪packParams W₁ a₁, packParams W₂ a₂⟫ =
      (∑ i : Fin n, W₁ i ⬝ᵥ W₂ i) + ∑ i : Fin n, a₁ i * a₂ i := by
  rw [inner_packParams]
  simp_rw [packParams_apply_idxW, packParams_apply_idxA]
  rfl

/-- Single-output evaluation of a two-layer network from a packed parameter vector `θ`. -/
noncomputable def netFromParams (φ : ℝ → ℝ) (n d : ℕ) (x : Fin d → ℝ)
    (θ : EuclideanSpace ℝ (Fin (n * d + n))) : ℝ :=
  evalSingle φ (fun i j => θ (paramIndexEquiv n d (Sum.inl (i, j))))
    (fun i => θ (paramIndexEquiv n d (Sum.inr i))) x

/-- The defining formula of `netFromParams`, for rewriting. -/
theorem netFromParams_def (φ : ℝ → ℝ) (n d : ℕ) (x : Fin d → ℝ)
    (θ : EuclideanSpace ℝ (Fin (n * d + n))) :
    netFromParams φ n d x θ =
      evalSingle φ (fun i j => θ (paramIndexEquiv n d (Sum.inl (i, j))))
      (fun i => θ (paramIndexEquiv n d (Sum.inr i))) x := rfl

/-- The packed-parameter network is `n^{-1/2} ∑_i a_i φ(w_i ⬝ x)`. -/
lemma netFromParams_eq_normalized_sum (φ : ℝ → ℝ) (n d : ℕ) (x : Fin d → ℝ)
    (θ : EuclideanSpace ℝ (Fin (n * d + n))) :
    netFromParams φ n d x θ = (n : ℝ)⁻¹.sqrt * ∑ i : Fin n, θ (paramIndexEquiv n d (Sum.inr i)) *
        φ ((fun j => θ (paramIndexEquiv n d (Sum.inl (i, j)))) ⬝ᵥ x) :=
  evalSingle_eq_normalized_sum φ (fun i j => θ (paramIndexEquiv n d (Sum.inl (i, j))))
    (fun i => θ (paramIndexEquiv n d (Sum.inr i))) x

/-- Evaluating `netFromParams` on a packed parameter vector `packParams W a` is
equal to `evalSingle φ W a x`. -/
@[simp]
lemma netFromParams_packParams (φ : ℝ → ℝ) (n d : ℕ) (x : Fin d → ℝ)
    (W : Fin n → Fin d → ℝ) (a : Fin n → ℝ) :
    netFromParams φ n d x (packParams W a) = evalSingle φ W a x := by
  simp only [netFromParams_def]
  simp only [unpackW_packParams, unpackA_packParams]

/-- The explicit training-output vector of the packed-parameter network is `evalVector φ W a X`. -/
lemma trainingOutputs_netFromParams_packParams (φ : ℝ → ℝ) (n d m : ℕ)
    (X : Fin m → Fin d → ℝ) (W : Fin n → Fin d → ℝ) (a : Fin n → ℝ) :
    WithLp.toLp 2 (fun α => netFromParams φ n d (X α) (packParams W a)) =
      evalVector φ W a X := by
  simp only [netFromParams_packParams, evalVector]

/-- The training residual of the packed-parameter network is `evalVector φ W a X - y`. -/
@[simp]
lemma trainingResidual_netFromParams_packParams (φ : ℝ → ℝ) (n d m : ℕ)
    (X : Fin m → Fin d → ℝ) (y : EuclideanSpace ℝ (Fin m))
    (W : Fin n → Fin d → ℝ) (a : Fin n → ℝ) :
    trainingResidual (netFromParams φ n d) X y (packParams W a) =
      evalVector φ W a X - y := by
  simp only [trainingResidual, trainingOutputs_netFromParams_packParams]


/-- Gradient block for input weights `W`:
`∂f/∂W_{i, j} = n^{-1/2} a_i φ'(W_i ⬝ᵥ x) x_j`. -/
noncomputable def gradW (φ : ℝ → ℝ) (n d : ℕ) (x : Fin d → ℝ)
    (θ : EuclideanSpace ℝ (Fin (n * d + n))) : Fin n → Fin d → ℝ :=
  fun i j => (n : ℝ)⁻¹.sqrt * θ (paramIndexEquiv n d (Sum.inr i)) *
      deriv φ ((fun j => θ (paramIndexEquiv n d (Sum.inl (i, j)))) ⬝ᵥ x) * x j

/-- Gradient block for readout weights `a`:
`∂f/∂a_i = n^{-1/2} φ(W_i ⬝ᵥ x)`. -/
noncomputable def gradA (φ : ℝ → ℝ) (n d : ℕ) (x : Fin d → ℝ)
    (θ : EuclideanSpace ℝ (Fin (n * d + n))) : Fin n → ℝ :=
  fun i => (n : ℝ)⁻¹.sqrt * φ ((fun j => θ (paramIndexEquiv n d (Sum.inl (i, j)))) ⬝ᵥ x)

/-- The packed gradient vector in `EuclideanSpace ℝ (Fin (n * d + n))`. -/
noncomputable def gradParams (φ : ℝ → ℝ) (n d : ℕ) (x : Fin d → ℝ)
    (θ : EuclideanSpace ℝ (Fin (n * d + n))) :
    EuclideanSpace ℝ (Fin (n * d + n)) :=
  packParams (gradW φ n d x θ) (gradA φ n d x θ)

/-- Fréchet derivative of `netFromParams` with respect to parameters `θ`. -/
theorem hasFDerivAt_netFromParams (φ : ℝ → ℝ) (n d : ℕ) (x : Fin d → ℝ)
    (θ : EuclideanSpace ℝ (Fin (n * d + n)))
    (hφ : ∀ i : Fin n, DifferentiableAt ℝ φ
        ((fun j => θ (paramIndexEquiv n d (Sum.inl (i, j)))) ⬝ᵥ x)) :
    HasFDerivAt (netFromParams φ n d x)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n * d + n)))
        (gradParams φ n d x θ)) θ := by
  have h_comp (i : Fin n) : HasFDerivAt (fun θ =>
      φ ((fun j => θ (paramIndexEquiv n d (Sum.inl (i, j)))) ⬝ᵥ x))
      (deriv φ ((fun j => θ (paramIndexEquiv n d (Sum.inl (i, j)))) ⬝ᵥ x) • dotW_CLM i x) θ := by
    have h_deriv := (hφ i).hasDerivAt
    rw [← dotW_CLM_apply] at h_deriv
    simpa only [Function.comp_def, dotW_CLM_apply] using
      h_deriv.comp_hasFDerivAt θ (dotW_CLM i x).hasFDerivAt
  have h_a (i : Fin n) := (EuclideanSpace.proj (paramIndexEquiv n d (Sum.inr i)) :
    EuclideanSpace ℝ (Fin (n * d + n)) →L[ℝ] ℝ).hasFDerivAt (x := θ)
  have h_sum := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (h_a i).mul (h_comp i)).const_mul (n : ℝ)⁻¹.sqrt
  refine (h_sum.congr_of_eventuallyEq (.of_forall
    (netFromParams_eq_normalized_sum φ n d x))).congr_fderiv ?_
  ext v
  simp only [smul_apply, sum_apply, add_apply, smul_eq_mul, dotW_CLM_apply,
    PiLp.proj_apply, InnerProductSpace.toDual_apply_apply, gradParams, inner_packParams, gradW,
    gradA, dotProduct]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact congrArg₂ _ (Finset.sum_congr rfl fun j _ => by ring) (by ring)

/-- Gradient of `netFromParams` with respect to parameters `θ`. -/
theorem hasGradientAt_netFromParams (φ : ℝ → ℝ) (n d : ℕ) (x : Fin d → ℝ)
    (θ : EuclideanSpace ℝ (Fin (n * d + n)))
    (hφ : ∀ i : Fin n, DifferentiableAt ℝ φ
        ((fun j => θ (paramIndexEquiv n d (Sum.inl (i, j)))) ⬝ᵥ x)) :
    HasGradientAt (netFromParams φ n d x) (gradParams φ n d x θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hasFDerivAt_netFromParams φ n d x θ hφ

/-- Gradient evaluation lemma for `netFromParams`. -/
theorem gradient_netFromParams (φ : ℝ → ℝ) (n d : ℕ) (x : Fin d → ℝ)
    (θ : EuclideanSpace ℝ (Fin (n * d + n)))
    (hφ : ∀ i : Fin n, DifferentiableAt ℝ φ
        ((fun j => θ (paramIndexEquiv n d (Sum.inl (i, j)))) ⬝ᵥ x)) :
    gradient (netFromParams φ n d x) θ = gradParams φ n d x θ :=
  (hasGradientAt_netFromParams φ n d x θ hφ).gradient

/-- Equation lemma for `tangentFeature`:
`tangentFeature (netFromParams φ n d) x θ = packParams (gradW ...) (gradA ...)`. -/
theorem tangentFeature_netFromParams (φ : ℝ → ℝ) (n d : ℕ) (x : Fin d → ℝ)
    (θ : EuclideanSpace ℝ (Fin (n * d + n)))
    (hφ : ∀ i : Fin n, DifferentiableAt ℝ φ
        ((fun j => θ (paramIndexEquiv n d (Sum.inl (i, j)))) ⬝ᵥ x)) :
    tangentFeature (netFromParams φ n d) x θ = gradParams φ n d x θ :=
  gradient_netFromParams φ n d x θ hφ

/-- Equation lemma for `tangentFeature` when `φ` is globally differentiable. -/
theorem tangentFeature_netFromParams_of_differentiable (φ : ℝ → ℝ) (hφ : Differentiable ℝ φ)
    (n d : ℕ) (x : Fin d → ℝ) (θ : EuclideanSpace ℝ (Fin (n * d + n))) :
    tangentFeature (netFromParams φ n d) x θ = gradParams φ n d x θ :=
  tangentFeature_netFromParams φ n d x θ (fun _ => hφ _)

/-- **The shallow linearization is the Taylor model of the packed network.** For differentiable `φ`
and a frozen readout `a`, the first-order linearization `linearization` of the input-weights-only
network (Definition 4.3, with `σ' = deriv φ`) equals the Taylor model
`f(x; θ₀) + ⟪∇f(x; θ₀), θ - θ₀⟫` of `netFromParams` at `θ₀ = packParams W₀ a` along the direction
to `θ = packParams W a`, which has no readout component. -/
theorem linearization_eq_taylor (φ : ℝ → ℝ) (hφ : Differentiable ℝ φ) (n d : ℕ)
    (a : Fin n → ℝ) (x : Fin d → ℝ) (W₀ W : Fin n → Fin d → ℝ) :
    linearization (σ := φ) (σ' := deriv φ) a x W₀ W =
      netFromParams φ n d x (packParams W₀ a) +
        ⟪tangentFeature (netFromParams φ n d) x (packParams W₀ a),
          packParams W a - packParams W₀ a⟫ := by
  have hrow : ∀ i, (fun j => packParams W₀ a (paramIndexEquiv n d (Sum.inl (i, j)))) = W₀ i :=
    fun i => funext fun j => packParams_apply_idxW W₀ a i j
  have hnet : netFromParams φ n d x (packParams W₀ a) = evalSingle φ W₀ a x := by
    simp only [netFromParams, packParams_apply_idxW, packParams_apply_idxA]
  simp only [tangentFeature_netFromParams_of_differentiable φ hφ, gradParams, inner_sub_right,
    inner_packParams_packParams, hnet, linearization]
  have hgW : ∀ i, gradW φ n d x (packParams W₀ a) i =
      fun j => (n : ℝ)⁻¹.sqrt * a i * deriv φ (W₀ i ⬝ᵥ x) * x j := fun i => by
    funext j
    simp only [gradW, packParams_apply_idxA, hrow]
  have hdot : ∀ i, gradW φ n d x (packParams W₀ a) i ⬝ᵥ (W i - W₀ i) =
      (n : ℝ)⁻¹.sqrt * a i * deriv φ (W₀ i ⬝ᵥ x) * ((W i - W₀ i) ⬝ᵥ x) := fun i => by
    rw [hgW i]
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  congr 1
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← dotProduct_sub, hdot i]
  ring

/-- The input-weight block of the tangent feature is `gradW`. -/
lemma unpackW_tangentFeature (φ : ℝ → ℝ) (n d : ℕ) (x : Fin d → ℝ)
    (θ : EuclideanSpace ℝ (Fin (n * d + n)))
    (hφ : ∀ i : Fin n, DifferentiableAt ℝ φ
        ((fun j => θ (paramIndexEquiv n d (Sum.inl (i, j)))) ⬝ᵥ x)) :
    (fun i j => tangentFeature (netFromParams φ n d) x θ
      (paramIndexEquiv n d (Sum.inl (i, j)))) = gradW φ n d x θ := by
  rw [tangentFeature_netFromParams φ n d x θ hφ]
  exact unpackW_packParams _ _

/-- The readout block of the tangent feature is `gradA`. -/
lemma unpackA_tangentFeature (φ : ℝ → ℝ) (n d : ℕ) (x : Fin d → ℝ)
    (θ : EuclideanSpace ℝ (Fin (n * d + n)))
    (hφ : ∀ i : Fin n, DifferentiableAt ℝ φ
        ((fun j => θ (paramIndexEquiv n d (Sum.inl (i, j)))) ⬝ᵥ x)) :
    (fun i => tangentFeature (netFromParams φ n d) x θ
      (paramIndexEquiv n d (Sum.inr i))) = gradA φ n d x θ := by
  rw [tangentFeature_netFromParams φ n d x θ hφ]
  exact unpackA_packParams _ _

/-- Output Jacobian entry for `netFromParams` evaluated at its `(i, j)` weight coordinate. -/
lemma outputJacobian_netFromParams_apply_W (φ : ℝ → ℝ) (n d m : ℕ)
    (X : Fin m → Fin d → ℝ) (θ : EuclideanSpace ℝ (Fin (n * d + n)))
    (hφ : ∀ α : Fin m, ∀ i : Fin n, DifferentiableAt ℝ φ
        ((fun j => θ (paramIndexEquiv n d (Sum.inl (i, j)))) ⬝ᵥ X α))
    (α : Fin m) (i : Fin n) (j : Fin d) :
    outputJacobian (netFromParams φ n d) X θ α (paramIndexEquiv n d (Sum.inl (i, j))) =
      gradW φ n d (X α) θ i j :=
  congrFun (congrFun (unpackW_tangentFeature φ n d (X α) θ (hφ α)) i) j

/-- Output Jacobian entry for `netFromParams` evaluated at its `i`-th readout coordinate. -/
lemma outputJacobian_netFromParams_apply_a (φ : ℝ → ℝ) (n d m : ℕ)
    (X : Fin m → Fin d → ℝ) (θ : EuclideanSpace ℝ (Fin (n * d + n)))
    (hφ : ∀ α : Fin m, ∀ i : Fin n, DifferentiableAt ℝ φ
        ((fun j => θ (paramIndexEquiv n d (Sum.inl (i, j)))) ⬝ᵥ X α))
    (α : Fin m) (i : Fin n) :
    outputJacobian (netFromParams φ n d) X θ α (paramIndexEquiv n d (Sum.inr i)) =
      gradA φ n d (X α) θ i :=
  congrFun (unpackA_tangentFeature φ n d (X α) θ (hφ α)) i

/-- **Readout-weight equation of the training flow.** Along a forward gradient flow of the MSE loss
of a two-layer network, at every positive time
  `∂_t a_i = -(1/m) ∑_α r^α ∂f^α/∂a_i = -(1/(m √n)) ∑_α r^α φ(W_i ⬝ᵥ x^α)`,
where `∂f^α/∂a_i = gradA φ n d (x^α) θ i` (`unpackA_tangentFeature`). -/
theorem forwardGF_readout_hasDerivAt (φ : ℝ → ℝ) (n d m : ℕ) (X : Fin m → Fin d → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {θ₀ : EuclideanSpace ℝ (Fin (n * d + n))}
    {θ : ℝ → EuclideanSpace ℝ (Fin (n * d + n))}
    (hflow : ForwardGFTrajectory (mseLoss (netFromParams φ n d) X y) θ₀ θ) {t : ℝ} (ht : 0 < t)
    (hφ : ∀ α : Fin m, ∀ i : Fin n, DifferentiableAt ℝ φ
      ((fun j => θ t (paramIndexEquiv n d (Sum.inl (i, j)))) ⬝ᵥ X α)) (i : Fin n) :
    HasDerivAt (fun s => θ s (paramIndexEquiv n d (Sum.inr i)))
      (-((m : ℝ)⁻¹ * ∑ α : Fin m, trainingResidual (netFromParams φ n d) X y (θ t) α *
        gradA φ n d (X α) (θ t) i)) t := by
  have h := hasDerivAt_coord_of_forwardGF (netFromParams φ n d) X y hflow ht
    (fun β => (hasFDerivAt_netFromParams φ n d (X β) (θ t) (hφ β)).differentiableAt)
      (paramIndexEquiv n d (Sum.inr i))
  simp only [outputJacobian_netFromParams_apply_a φ n d m X (θ t) hφ] at h
  exact h

/-- **Input-weight equation of the training flow.** Under the hypotheses of
`forwardGF_readout_hasDerivAt`, at every positive time
  `∂_t W_{ij} = -(1/m) ∑_α r^α ∂f^α/∂W_{ij} = -(1/(m √n)) a_i ∑_α r^α φ'(W_i ⬝ᵥ x^α) x^α_j`,
where `∂f^α/∂W_{ij} = gradW φ n d (x^α) θ i j` (`unpackW_tangentFeature`). -/
theorem forwardGF_inputWeight_hasDerivAt (φ : ℝ → ℝ) (n d m : ℕ) (X : Fin m → Fin d → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {θ₀ : EuclideanSpace ℝ (Fin (n * d + n))}
    {θ : ℝ → EuclideanSpace ℝ (Fin (n * d + n))}
    (hflow : ForwardGFTrajectory (mseLoss (netFromParams φ n d) X y) θ₀ θ) {t : ℝ} (ht : 0 < t)
    (hφ : ∀ α : Fin m, ∀ i : Fin n, DifferentiableAt ℝ φ
      ((fun j => θ t (paramIndexEquiv n d (Sum.inl (i, j)))) ⬝ᵥ X α))
    (i : Fin n) (j : Fin d) :
    HasDerivAt (fun s => θ s (paramIndexEquiv n d (Sum.inl (i, j))))
      (-((m : ℝ)⁻¹ * ∑ α : Fin m, trainingResidual (netFromParams φ n d) X y (θ t) α *
        gradW φ n d (X α) (θ t) i j)) t := by
  have h := hasDerivAt_coord_of_forwardGF (netFromParams φ n d) X y hflow ht
    (fun β => (hasFDerivAt_netFromParams φ n d (X β) (θ t) (hφ β)).differentiableAt)
      (paramIndexEquiv n d (Sum.inl (i, j)))
  simp only [outputJacobian_netFromParams_apply_W φ n d m X (θ t) hφ] at h
  exact h

/-- Squared Frobenius norm of an output Jacobian as its coordinate energy. -/
lemma outputJacobian_frobenius_norm_sq_entries (n d m : ℕ) (φ : ℝ → ℝ)
    (X : Fin m → Fin d → ℝ) (θ : EuclideanSpace ℝ (Fin (n * d + n))) :
    ‖outputJacobian (netFromParams φ n d) X θ‖ ^ 2 =
      ∑ α : Fin m, ∑ k : Fin (n * d + n),
        (outputJacobian (netFromParams φ n d) X θ α k) ^ (2 : ℝ) := by
  simp only [matrix_frobenius_norm_sq, Real.rpow_two]

/-- Closed-form decomposition of the squared Frobenius norm of the output Jacobian into the
input-weight and readout blocks. -/
lemma outputJacobian_netFromParams_frobenius_norm_sq_rpow (φ : ℝ → ℝ) (n d m : ℕ)
    (X : Fin m → Fin d → ℝ) (θ : EuclideanSpace ℝ (Fin (n * d + n)))
    (hφ : ∀ α : Fin m, ∀ i : Fin n,
      DifferentiableAt ℝ φ ((fun j => θ (paramIndexEquiv n d (Sum.inl (i, j)))) ⬝ᵥ X α)) :
    ‖outputJacobian (netFromParams φ n d) X θ‖ ^ 2 =
      (∑ α : Fin m, ∑ i : Fin n, ∑ j : Fin d,
        (gradW φ n d (X α) θ i j) ^ (2 : ℝ)) +
      ∑ α : Fin m, ∑ i : Fin n, (gradA φ n d (X α) θ i) ^ (2 : ℝ) := by
  rw [outputJacobian_frobenius_norm_sq_entries]
  simp_rw [← Equiv.sum_comp (paramIndexEquiv n d)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro α hα
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [outputJacobian_netFromParams_apply_W φ n d m X θ hφ α i j]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [outputJacobian_netFromParams_apply_a φ n d m X θ hφ α i]

/-- Natural-power form of `outputJacobian_netFromParams_frobenius_norm_sq_rpow`. -/
lemma outputJacobian_netFromParams_frobenius_norm_sq (φ : ℝ → ℝ) (n d m : ℕ)
    (X : Fin m → Fin d → ℝ) (θ : EuclideanSpace ℝ (Fin (n * d + n)))
    (hφ : ∀ α : Fin m, ∀ i : Fin n,
      DifferentiableAt ℝ φ ((fun j => θ (paramIndexEquiv n d (Sum.inl (i, j)))) ⬝ᵥ X α)) :
    ‖outputJacobian (netFromParams φ n d) X θ‖ ^ 2 =
      (∑ α : Fin m, ∑ i : Fin n, ∑ j : Fin d,
        (gradW φ n d (X α) θ i j) ^ 2) +
      ∑ α : Fin m, ∑ i : Fin n, (gradA φ n d (X α) θ i) ^ 2 := by
  simpa [Real.rpow_two] using
    outputJacobian_netFromParams_frobenius_norm_sq_rpow φ n d m X θ hφ

/-- Energy of a single neuron's gradient block: `∑_j (∂_{w_{ij}} f)² + (∂_{a_i} f)² ≤ n⁻¹ (φ(w_i ⬝
x)² + a_i² C₁² ‖x‖²)`. -/
lemma neuron_block_energy_le {n d : ℕ} (φ : ℝ → ℝ) {C₁ : ℝ} (hC₁ : ∀ z, |deriv φ z| ≤ C₁)
    (θ : EuclideanSpace ℝ (Fin (n * d + n))) (i : Fin n) (x : Fin d → ℝ) :
    (∑ j : Fin d, gradW φ n d x θ i j ^ 2) + gradA φ n d x θ i ^ 2 ≤
      (n : ℝ)⁻¹ * (φ ((fun j => θ (paramIndexEquiv n d (Sum.inl (i, j)))) ⬝ᵥ x) ^ 2 +
          θ (paramIndexEquiv n d (Sum.inr i)) ^ 2 * C₁ ^ 2 * ∑ j : Fin d, x j ^ 2) := by
  set u := (fun j => θ (paramIndexEquiv n d (Sum.inl (i, j)))) ⬝ᵥ x
  set a := θ (paramIndexEquiv n d (Sum.inr i)) with ha
  have hroot : ((n : ℝ)⁻¹.sqrt) ^ 2 = (n : ℝ)⁻¹ := Real.sq_sqrt (by positivity)
  have hd_sq : deriv φ u ^ 2 ≤ C₁ ^ 2 := sq_le_sq.2 ((hC₁ u).trans (le_abs_self C₁))
  have hW : ∑ j : Fin d, gradW φ n d x θ i j ^ 2 =
      (n : ℝ)⁻¹ * (a ^ 2 * deriv φ u ^ 2 * ∑ j : Fin d, x j ^ 2) := by
    simp only [Finset.mul_sum, gradW, mul_pow, hroot, mul_assoc, u, ha]
  have hA : gradA φ n d x θ i ^ 2 = (n : ℝ)⁻¹ * φ u ^ 2 := by simp only [gradA, mul_pow, hroot, u]
  rw [hW, hA, ← mul_add, add_comm]
  gcongr

/-- Pointwise Jacobian bound without any bound on `φ`: only the bounded derivative is used, and the
activation enters through its empirical energy `n⁻¹ ∑_{i,α} φ(W_i ⬝ᵥ x_α)²`. -/
lemma outputJacobian_netFromParams_norm_sq_le_energies
    (φ : ℝ → ℝ) (n d m : ℕ) (X : Fin m → Fin d → ℝ)
    (W : Fin n → Fin d → ℝ) (a : Fin n → ℝ) (C₁ : ℝ) (hC₁ : ∀ z, |deriv φ z| ≤ C₁)
    (hφ : ∀ α i, DifferentiableAt ℝ φ (W i ⬝ᵥ X α)) :
    ‖outputJacobian (netFromParams φ n d) X (packParams W a)‖ ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ α : Fin m, φ (W i ⬝ᵥ X α) ^ 2 +
        (C₁ ^ 2 * ∑ α : Fin m, ∑ j : Fin d, X α j ^ 2) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, a i ^ 2) := by
  have hterm (α : Fin m) (i : Fin n) :
      (∑ j : Fin d, gradW φ n d (X α) (packParams W a) i j ^ 2) +
        gradA φ n d (X α) (packParams W a) i ^ 2 ≤
      (n : ℝ)⁻¹ * (φ (W i ⬝ᵥ X α) ^ 2 + a i ^ 2 * C₁ ^ 2 * ∑ j : Fin d, X α j ^ 2) := by
    simpa only [packParams_weight_row, packParams_apply_idxA] using
      neuron_block_energy_le φ hC₁ (packParams W a) i (X α)
  rw [outputJacobian_netFromParams_frobenius_norm_sq φ n d m X (packParams W a) fun α i => by
    simpa only [packParams_weight_row] using hφ α i]
  simp only [← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun i _ => hterm α i).trans_eq ?_
  have h2 : ∑ α : Fin m, ∑ i : Fin n, a i ^ 2 * C₁ ^ 2 * ∑ j : Fin d, X α j ^ 2 =
      (C₁ ^ 2 * ∑ α : Fin m, ∑ j : Fin d, X α j ^ 2) * ∑ i : Fin n, a i ^ 2 := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  simp only [← Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  rw [h2, Finset.sum_comm]
  ring

/-- If `φ` is bounded, the output Jacobian is bounded in terms of the empirical readout energy
`n⁻¹ ∑ i, a i²`. This is the deterministic form used by the readout concentration argument. -/
lemma outputJacobian_netFromParams_norm_sq_le
    (φ : ℝ → ℝ) (n d m : ℕ) (hn : 0 < n) (X : Fin m → Fin d → ℝ)
    (W : Fin n → Fin d → ℝ) (a : Fin n → ℝ) (C₀ C₁ : ℝ)
    (hC₀ : ∀ z, |φ z| ≤ C₀) (hC₁ : ∀ z, |deriv φ z| ≤ C₁)
    (hφ : ∀ α i, DifferentiableAt ℝ φ (W i ⬝ᵥ X α)) :
    ‖outputJacobian (netFromParams φ n d) X (packParams W a)‖ ^ 2 ≤
      (m : ℝ) * C₀ ^ 2 + (C₁ ^ 2 * ∑ α : Fin m, ∑ j : Fin d, X α j ^ 2) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, a i ^ 2) := by
  refine (outputJacobian_netFromParams_norm_sq_le_energies φ n d m X W a C₁ hC₁ hφ).trans
    (add_le_add_left ?_ _)
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ α : Fin m, φ (W i ⬝ᵥ X α) ^ 2
      ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, ∑ _α : Fin m, C₀ ^ 2 := by
        gcongr (n : ℝ)⁻¹ * ?_
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun α _ =>
          sq_le_sq.2 ((hC₀ _).trans (le_abs_self C₀))
    _ = (m : ℝ) * C₀ ^ 2 := by
        have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
        simp [this]

/-- Under the joint Gaussian initialization, the output Jacobian has the stated Frobenius-norm
bound with probability at least `1 - δ`. The input-weight component of the product measure is
irrelevant after the deterministic bound; only the readout-energy tail remains. -/
theorem outputJacobian_netFromParams_frobenius_norm_concentration
    (φ : ℝ → ℝ) (n d m : ℕ) (hn : 0 < n) (X : Fin m → Fin d → ℝ)
    (C₀ C₁ : ℝ) (hC₀ : ∀ z, |φ z| ≤ C₀) (hC₁ : ∀ z, |deriv φ z| ≤ C₁)
    (hφ : Differentiable ℝ φ) {δ : ℝ} (hδ : 0 < δ) :
    ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1).prod (Measure.pi fun
        _ : Fin n => gaussianReal 0 1)).real {p | ‖outputJacobian (netFromParams φ n d) X
      (packParams p.1 p.2)‖ ≤ Real.sqrt ((m : ℝ) * C₀ ^ 2 +
        (C₁ ^ 2 * ∑ α : Fin m, ∑ j : Fin d, X α j ^ 2) / δ)} ≥ 1 - δ := by
  set K : ℝ := C₁ ^ 2 * ∑ α : Fin m, ∑ j : Fin d, X α j ^ 2
  have htail : ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin n => gaussianReal 0 1)).real
      (Set.univ ×ˢ {a : Fin n → ℝ | (n : ℝ)⁻¹ * ∑ i : Fin n, a i ^ 2 ≤ δ⁻¹}) ≥ 1 - δ := by
    rw [measureReal_prod_prod]
    simpa using prob_gaussianReadout_sum_sq_le n hδ
  refine htail.trans (measureReal_mono fun p hp => Real.le_sqrt_of_sq_le ?_)
  calc ‖outputJacobian (netFromParams φ n d) X (packParams p.1 p.2)‖ ^ 2
      ≤ (m : ℝ) * C₀ ^ 2 + K * ((n : ℝ)⁻¹ * ∑ i : Fin n, p.2 i ^ 2) :=
        outputJacobian_netFromParams_norm_sq_le φ n d m hn X p.1 p.2 C₀ C₁ hC₀ hC₁
          fun _ _ => hφ.differentiableAt
    _ ≤ (m : ℝ) * C₀ ^ 2 + K * δ⁻¹ := by
        gcongr
        exact hp.2
    _ = (m : ℝ) * C₀ ^ 2 + K / δ := by rw [div_eq_mul_inv]

/-- **Jacobian-norm concentration without a bound on `φ`.** Only a bounded derivative,
differentiability and Gaussian
square integrability of `φ(w ⬝ᵥ x_α)` are used (the latter follows from linear growth, which is
implied by a bounded derivative, see `memLp_gaussianRow_comp_of_linear_growth`). With probability
`≥ 1 - δ` the output Jacobian has Frobenius norm at most
`√(2 (∑_α E φ(w ⬝ᵥ x_α)² + 1 + C₁² ∑ ‖x_α‖²) / δ)`, uniformly in the width. -/
theorem outputJacobian_netFromParams_frobenius_norm_concentration_of_L2
    (φ : ℝ → ℝ) (n d m : ℕ) (X : Fin m → Fin d → ℝ) (C₁ : ℝ)
    (hC₁ : ∀ z, |deriv φ z| ≤ C₁) (hφ : Differentiable ℝ φ)
    (hL2 : ∀ α, MemLp (fun w : Fin d → ℝ => φ (w ⬝ᵥ X α)) 2 (Measure.pi fun _ : Fin d =>
        gaussianReal 0 1))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1).prod (Measure.pi fun
        _ : Fin n => gaussianReal 0 1)).real {p | ‖outputJacobian (netFromParams φ n d) X
            (packParams p.1 p.2)‖ ≤
      Real.sqrt (2 * ((∑ α : Fin m, ∫ w, φ (w ⬝ᵥ X α) ^ 2 ∂(Measure.pi fun _ : Fin d => gaussianReal
          0 1)) + 1 +
        C₁ ^ 2 * ∑ α : Fin m, ∑ j : Fin d, X α j ^ 2) / δ)} ≥ 1 - δ := by
  set v : ℝ := ∑ α : Fin m, ∫ w, φ (w ⬝ᵥ X α) ^ 2 ∂(Measure.pi fun _ : Fin d =>
      gaussianReal 0 1) with hv
  set K : ℝ := C₁ ^ 2 * ∑ α : Fin m, ∑ j : Fin d, X α j ^ 2 with hK
  have hv0 : 0 ≤ v := Finset.sum_nonneg fun α _ => integral_nonneg fun w => sq_nonneg _
  have hK0 : 0 ≤ K := by positivity
  set τ : ℝ := 2 * (v + 1) / δ with hτ
  have hτ0 : 0 < τ := by positivity
  have hA := measureReal_gaussianInit_activationEnergy_le (n := n) φ X hL2
    (τ := τ) (δ := δ / 2) hτ0 (by
      rw [hτ]; field_simp; linarith [hv0])
  have hB := prob_gaussianReadout_sum_sq_le n (δ := δ / 2) (by positivity)
  have hprod : ((Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin n => gaussianReal 0 1)).real
      ({W : Fin n → Fin d → ℝ | (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ α : Fin m, φ (W i ⬝ᵥ X α) ^ 2 ≤ τ} ×ˢ
        {a : Fin n → ℝ | (n : ℝ)⁻¹ * ∑ i : Fin n, a i ^ 2 ≤ (δ / 2)⁻¹}) ≥ 1 - δ := by
    rw [measureReal_prod_prod]
    have h0 : 0 ≤ 1 - δ / 2 := by linarith
    calc (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d =>
        gaussianReal 0 1).real _ * (Measure.pi fun _ : Fin n => gaussianReal 0 1).real _
        ≥ (1 - δ / 2) * (1 - δ / 2) := mul_le_mul hA hB h0 measureReal_nonneg
      _ ≥ 1 - δ := by nlinarith [sq_nonneg δ]
  refine hprod.trans (measureReal_mono ?_)
  rintro ⟨W, a⟩ ⟨hW, ha⟩
  simp only [Set.mem_ofPred_eq] at hW ha ⊢
  have hnorm := outputJacobian_netFromParams_norm_sq_le_energies φ n d m X W a C₁ hC₁
    (fun _ _ => hφ.differentiableAt)
  refine Real.le_sqrt_of_sq_le ?_
  calc ‖outputJacobian (netFromParams φ n d) X (packParams W a)‖ ^ 2
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ α : Fin m, φ (W i ⬝ᵥ X α) ^ 2 +
        K * ((n : ℝ)⁻¹ * ∑ i : Fin n, a i ^ 2) := hnorm
    _ ≤ τ + K * (δ / 2)⁻¹ := add_le_add hW (mul_le_mul_of_nonneg_left ha hK0)
    _ = 2 * (v + 1 + K) / δ := by rw [hτ]; field_simp

end

end NTK

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp

/-!
# Resolvent and co-resolvent

For rectangular matrices `U : m × n` and `V : n × m` over a field and `z ≠ 0`, the resolvent of
`U V` is determined by that of `V U`: `(U V - z)⁻¹ = z⁻¹ (U (V U - z)⁻¹ V - 1)`. The
push-through identity, the two trace identities and the Woodbury identities of ridge regression
follow.

## Main results

* `Matrix.inv_mul_sub_smul_one`: the resolvent of `U V`.
* `Matrix.inv_mul_sub_smul_one_mul`: the push-through identity.
* `Matrix.trace_inv_mul_sub_smul_one`, `Matrix.trace_inv_mul_sub_smul_one_sq`: the traces.
* `Matrix.mul_inv_mul_sub_smul_one_mul`, `Matrix.mul_inv_mul_sub_smul_one_sq_mul`: the Woodbury
  identities for `V (U V - z)⁻¹ U` and `V (U V - z)⁻² U`.
* `Matrix.inv_transpose_mul_self_add_mul_transpose_of_svd`: the ridge estimator in terms of a
  singular value decomposition.

## References

* B. Loureiro, lecture notes on the statistical physics of supervised learning, equations (8.8),
  (B.1)–(B.3) and (E.41)–(E.42).
-/

@[expose] public section

namespace Matrix

variable {m n K : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Field K]
  {U : Matrix m n K} {V : Matrix n m K} {z : K}

omit [DecidableEq m] in
/-- `V (U (V U - z)⁻¹) = 1 + z (V U - z)⁻¹`. -/
theorem mul_mul_inv_sub_smul_one (h : IsUnit (V * U - z • 1).det) :
    V * (U * (V * U - z • 1)⁻¹) = 1 + z • (V * U - z • 1)⁻¹ := by
  have := mul_nonsing_inv _ h
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_eq_iff_eq_add] at this
  rw [← Matrix.mul_assoc, this]

/-- **The resolvent of `U V`** through that of `V U`. -/
theorem inv_mul_sub_smul_one (hz : z ≠ 0) (h : IsUnit (V * U - z • 1).det) :
    (U * V - z • 1)⁻¹ = z⁻¹ • (U * (V * U - z • 1)⁻¹ * V - 1) := by
  refine inv_eq_right_inv ?_
  set R := (V * U - z • 1)⁻¹
  have hR : V * (U * R) = 1 + z • R := mul_mul_inv_sub_smul_one h
  have hRV : V * (U * (R * V)) = V + z • (R * V) := by
    calc _ = V * (U * R) * V := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hR, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  have hUV : U * V * (U * R * V) = U * V + z • (U * R * V) := by
    simp only [Matrix.mul_assoc]
    rw [hRV, Matrix.mul_add, Matrix.mul_smul]
  have hz1 : (U * V - z • 1) * (U * R * V - 1) = z • (1 : Matrix m m K) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, hUV, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
    abel
  rw [Matrix.mul_smul, hz1, inv_smul_smul₀ hz]

/-- **The push-through identity.** -/
theorem inv_mul_sub_smul_one_mul (hz : z ≠ 0) (h : IsUnit (V * U - z • 1).det) :
    (U * V - z • 1)⁻¹ * U = U * (V * U - z • 1)⁻¹ := by
  have hRVU : (V * U - z • 1)⁻¹ * (V * U) = 1 + z • (V * U - z • 1)⁻¹ := by
    have := nonsing_inv_mul _ h
    rwa [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, sub_eq_iff_eq_add] at this
  calc
    _ = z⁻¹ • (U * ((V * U - z • 1)⁻¹ * (V * U)) - U) := by
      simp only [inv_mul_sub_smul_one hz h, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_assoc]
    _ = _ := by
      simp only [hRVU, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, add_sub_cancel_left,
        inv_smul_smul₀ hz]

/-- **Woodbury**: `V (U V - z)⁻¹ U = 1 + z (V U - z)⁻¹`. -/
theorem mul_inv_mul_sub_smul_one_mul (hz : z ≠ 0) (h : IsUnit (V * U - z • 1).det) :
    V * (U * V - z • 1)⁻¹ * U = 1 + z • (V * U - z • 1)⁻¹ := by
  rw [Matrix.mul_assoc, inv_mul_sub_smul_one_mul hz h, mul_mul_inv_sub_smul_one h]

/-- **Woodbury**: `V (U V - z)⁻² U = (V U - z)⁻¹ + z (V U - z)⁻²`. -/
theorem mul_inv_mul_sub_smul_one_sq_mul (hz : z ≠ 0) (h : IsUnit (V * U - z • 1).det) :
    V * ((U * V - z • 1)⁻¹ * (U * V - z • 1)⁻¹) * U =
      (V * U - z • 1)⁻¹ + z • ((V * U - z • 1)⁻¹ * (V * U - z • 1)⁻¹) := by
  have hp := inv_mul_sub_smul_one_mul hz h
  set R := (V * U - z • 1)⁻¹
  set S := (U * V - z • 1)⁻¹
  calc V * (S * S) * U = V * (S * (S * U)) := by simp only [Matrix.mul_assoc]
    _ = V * (S * U * R) := by rw [Matrix.mul_assoc S U, hp]
    _ = V * (U * R) * R := by rw [hp, Matrix.mul_assoc V]
    _ = R + z • (R * R) := by
      rw [mul_mul_inv_sub_smul_one h, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]

/-- **The traces of the resolvent and co-resolvent** (B.1). -/
theorem trace_inv_mul_sub_smul_one (hz : z ≠ 0) (h : IsUnit (V * U - z • 1).det) :
    trace (U * V - z • 1)⁻¹ =
      trace (V * U - z • 1)⁻¹ - ((Fintype.card m : K) - Fintype.card n) / z := by
  have hR : trace (U * (V * U - z • 1)⁻¹ * V) =
      Fintype.card n + z * trace (V * U - z • 1)⁻¹ := by
    rw [trace_mul_comm, mul_mul_inv_sub_smul_one h]
    simp only [trace_add, trace_one, trace_smul, smul_eq_mul]
  simp only [inv_mul_sub_smul_one hz h, trace_smul, trace_sub, hR, trace_one, smul_eq_mul]
  field_simp
  ring

/-- **The traces of the squared resolvents**: the correction is `+ (m - n) / z²`. -/
theorem trace_inv_mul_sub_smul_one_sq (hz : z ≠ 0) (h : IsUnit (V * U - z • 1).det) :
    trace ((U * V - z • 1)⁻¹ * (U * V - z • 1)⁻¹) =
      trace ((V * U - z • 1)⁻¹ * (V * U - z • 1)⁻¹) +
        ((Fintype.card m : K) - Fintype.card n) / z ^ 2 := by
  set R := (V * U - z • 1)⁻¹
  have hS := inv_mul_sub_smul_one hz h
  have hmul : (U * V - z • 1)⁻¹ * (U * V - z • 1)⁻¹ =
      z⁻¹ • (U * (R * R) * V - (U * V - z • 1)⁻¹) := by
    nth_rw 2 [hS]
    simp only [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      inv_mul_sub_smul_one_mul hz h, R]
  have htr : trace (U * (R * R) * V) = trace R + z * trace (R * R) := by
    calc _ = trace (V * (U * R) * R) := by
          rw [trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          simp only [R, mul_mul_inv_sub_smul_one h, Matrix.add_mul, Matrix.one_mul,
            Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul]
  simp only [hmul, trace_smul, trace_sub, htr, trace_inv_mul_sub_smul_one hz h, smul_eq_mul]
  field_simp
  ring

omit [DecidableEq m] in
/-- **The ridge estimator through a singular value decomposition** `Φ = U diag(σ) Vᵀ` of the
features (8.8): `(Φᵀ Φ + c)⁻¹ Φᵀ = V diag(σ / (σ² + c)) Uᵀ`. -/
theorem inv_transpose_mul_self_add_mul_transpose_of_svd {r : Type*} [Fintype r] [DecidableEq r]
    {U : Matrix m r K} {V : Matrix n r K} {σ : r → K} {c : K} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hσ : ∀ j, σ j ^ 2 + c ≠ 0)
    (hdet : IsUnit ((U * diagonal σ * Vᵀ)ᵀ * (U * diagonal σ * Vᵀ) + c • 1).det) :
    ((U * diagonal σ * Vᵀ)ᵀ * (U * diagonal σ * Vᵀ) + c • 1)⁻¹ * (U * diagonal σ * Vᵀ)ᵀ =
      V * diagonal (fun j => σ j / (σ j ^ 2 + c)) * Uᵀ := by
  have hT : (U * diagonal σ * Vᵀ)ᵀ = V * diagonal σ * Uᵀ := by
    simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  have hG : (U * diagonal σ * Vᵀ)ᵀ * (U * diagonal σ * Vᵀ) =
      V * diagonal (fun j => σ j ^ 2) * Vᵀ := by
    calc _ = V * (diagonal σ * (Uᵀ * U) * diagonal σ) * Vᵀ := by
          rw [hT]
          simp only [Matrix.mul_assoc]
      _ = _ := by simp only [hU, Matrix.mul_one, diagonal_mul_diagonal, sq]
  have hX : ((U * diagonal σ * Vᵀ)ᵀ * (U * diagonal σ * Vᵀ) + c • 1) *
      (V * diagonal (fun j => σ j / (σ j ^ 2 + c)) * Uᵀ) = (U * diagonal σ * Vᵀ)ᵀ := by
    have hD : diagonal (fun j => σ j ^ 2) * diagonal (fun j => σ j / (σ j ^ 2 + c)) +
        c • diagonal (fun j => σ j / (σ j ^ 2 + c)) = diagonal σ := by
      rw [diagonal_mul_diagonal, ← diagonal_smul, diagonal_add]
      exact congrArg diagonal (funext fun j => by
        rw [Pi.smul_apply, smul_eq_mul, ← add_mul, mul_div_cancel₀ _ (hσ j)])
    rw [hG, hT, ← hD]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul]
  exact (congrArg _ hX.symm).trans (nonsing_inv_mul_cancel_left _ _ hdet)

end Matrix

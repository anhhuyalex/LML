/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPMatrix

/-!
# Block message passing with matrix-valued iterates

Split the coordinates into blocks and let one block be active at each time: the denoisers vanish on
the other ones. The symmetric matrix-valued iteration then computes, on every coordinate outside the
active block, the iteration
`H (k+1) = W f(k, H k) / √n - f(k-1, H (k-1)) B kᵀ`, `B k = n⁻¹ ∑ j, ∇f(k, H k j)`,
where the sums run over the active block and `W` is the symmetrised noise. With two blocks which
take turns this is rectangular approximate message passing, the iteration (4.4)-(4.7) of the second
reference, with its own normalisation `n` and no rescaling of the iterates.

## Main results

* `ProbabilityTheory.ampMemField_block_matrix_succ`: the recursion, for any schedule of the blocks.

## References

* A. Javanmard and A. Montanari, *State evolution for general approximate message passing
  algorithms, with applications to spatial coupling*, Information and Inference 2 (2013), for the
  reduction of rectangular to symmetric message passing.
* B. Loureiro, habilitation thesis, equations (4.4)-(4.7).
* C. Gerbelot and R. Berthier, *Graph-based approximate message passing iterations*, Information
  and Inference 12 (2023).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped RealInnerProductSpace Matrix

namespace ProbabilityTheory

variable {q : ℕ} [NeZero q] {ι J : Type*} [Fintype ι] [DecidableEq J]

/-- The matrix that selects the previous block of iterates, as in the matrix-valued iteration. -/
local notation "𝐐[" q ", " τ "]" => Matrix.of fun (b : Fin q) (j : Fin τ) =>
  ite (q ≤ τ ∧ q * (τ / q - 1) + (b : ℕ) = (j : ℕ)) (1 : ℝ) 0

/-- The denoisers scaled by `√N / √n` turn the normalisations by `N` into normalisations by
`n`. -/
private theorem block_scale {N : ℝ} (hN : 0 < N) {n : ℝ} (hn : 0 ≤ n) :
    (√N)⁻¹ * (√N / √n) = (√n)⁻¹ ∧ N⁻¹ * (√N / √n) * (√N / √n) = n⁻¹ := by
  have hsN : √N ≠ 0 := (Real.sqrt_pos.2 hN).ne'
  refine ⟨by rw [div_eq_mul_inv, inv_mul_cancel_left₀ hsN], ?_⟩
  have h : √N / √n * (√N / √n) = N / n := by
    rw [div_mul_div_comm, Real.mul_self_sqrt hN.le, Real.mul_self_sqrt hn]
  rw [mul_assoc, h, div_eq_mul_inv, inv_mul_cancel_left₀ hN.ne']

/-- **Block message passing inside the symmetric one.** The coordinate `j` belongs to the block
`t j`, and at time `k` only the block `β k` is active. On a coordinate `i` outside it, the iterate
is given by the recursion with the sums over the active block, normalised by `n`. -/
theorem ampMemField_block_matrix_succ (t : ι → J) (β : ℕ → J) {n : ℝ} (hn : 0 ≤ n)
    (f : ℕ → Fin q → ι → (Fin q → ℝ) → ℝ) (f' : ℕ → Fin q → ι → (Fin q → ℝ) → Fin q → ℝ)
    (G : EuclideanSpace ℝ (ι × ι)) (v : EuclideanSpace ℝ ι) (k : ℕ) (a : Fin q) {i : ι}
    (hi : t i ≠ β k) :
    let c := √(Fintype.card ι) / √n
    let g := fun k a j x => c * ite (t j = β k) (f k a j x) 0
    let g' := fun k a j x d => c * ite (t j = β k) (f' k a j x d) 0
    let h := ampMemField 0 (fun τ j x => g (τ / q) (Fin.ofNat q τ) j (𝐐[q, τ] *ᵥ x))
      (fun τ j x => g' (τ / q) (Fin.ofNat q τ) j (𝐐[q, τ] *ᵥ x) ᵥ* 𝐐[q, τ])
      (goeAction G) v
    let H := fun (m : ℕ) (j : ι) (b : Fin q) =>
      ite (m = 0) 0 (h (q * (m - 1) + (b : ℕ) + 1) j)
    h (q * k + (a : ℕ) + 1) i =
      (∑ j, (G (i, j) + G (j, i)) / √2 * ite (t j = β k) (f k a j (H k j)) 0) / √n -
      ite (k = 0) 0 (∑ b : Fin q,
        (n⁻¹ * ∑ j, ite (t j = β k) (f' k a j (H k j) b) 0) *
          ite (t i = β (k - 1)) (f (k - 1) b i (H (k - 1) i)) 0) := by
  intro c g g' h H
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  obtain ⟨hc1, hc2⟩ : (√(Fintype.card ι))⁻¹ * c = (√n)⁻¹ ∧
      (Fintype.card ι : ℝ)⁻¹ * c * c = n⁻¹ := block_scale hN hn
  have hstep := congrArg (fun z : EuclideanSpace ℝ ι => z i)
    (ampMemField_matrix_succ (lam := 0) (g := g) (g' := g') (A := goeAction G) (v := v) k a)
  have hdrive := ampMemDrive_matrix g h k a
  refine hstep.trans ?_
  simp only [Real.sqrt_zero, zero_div, zero_mul, zero_smul, add_zero, PiLp.sub_apply]
  congr 1
  · have hsum : (∑ j, (G (i, j) + G (j, i)) * g k a j (H k j)) / √2 =
        c * ∑ j, (G (i, j) + G (j, i)) / √2 * ite (t j = β k) (f k a j (H k j)) 0 := by
      rw [sum_div, mul_sum]
      exact sum_congr rfl fun j _ => by simp only [g]; ring
    set X : EuclideanSpace ℝ ι := WithLp.toLp 2 fun j => g k a j (H k j) with hX
    have hist : ite (q * k + (a : ℕ) ≤ q * k + (a : ℕ)) (ampMemDrive
        (fun τ j x => g (τ / q) (Fin.ofNat q τ) j (𝐐[q, τ] *ᵥ x)) h (q * k + (a : ℕ))) 0 = X :=
      (ite_eq_left le_rfl).trans hdrive
    have hA := congrArg (fun z : EuclideanSpace ℝ ι =>
      (√(Module.finrank ℝ (EuclideanSpace ℝ ι)))⁻¹ • goeMul G z) hist
    refine (congrArg (fun z : EuclideanSpace ℝ ι => z i) hA).trans ?_
    simp only [hX, PiLp.smul_apply, smul_eq_mul, finrank_euclideanSpace]
    rw [hsum, ← mul_assoc, hc1, inv_mul_eq_div]
  · rcases eq_or_ne k 0 with rfl | hk
    · simp
    simp only [ite_eq_right hk, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun b _ => ?_
    have hx : (g (k - 1) b i fun d => ite (k - 1 = 0) 0
          (h (q * (k - 1 - 1) + (d : ℕ) + 1) i)) =
        c * ite (t i = β (k - 1)) (f (k - 1) b i (H (k - 1) i)) 0 := rfl
    have hB : (∑ j, g' k a j (fun d => ite (k = 0) 0 (h (q * (k - 1) + (d : ℕ) + 1) j)) b) =
        c * ∑ j, ite (t j = β k) (f' k a j (H k j) b) 0 := by
      rw [mul_sum]
    simp only [ite_eq_right hk] at hB
    rw [hx, hB, ← hc2]
    ring

end ProbabilityTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.PerronGrowth
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.TransferMatrix
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingCylinderLimit

/-!
# The largest eigenvalue of the row transfer matrix of the square-lattice Ising model

The symmetric transfer matrix of periodic rows of `2 q` spins has a positive eigenvector, whose
eigenvalue is the exponential of the free energy per row of the infinitely long cylinder, that is
Onsager's product over the antiperiodic momenta.

## Main results

* `Ising.exists_pos_mulVec_rowTransfer`: the largest eigenvalue and its positive eigenvector.

## References

* L. Onsager, *Crystal statistics. I*, Phys. Rev. 65 (1944), 117–149.
* T. D. Schultz, D. C. Mattis, E. H. Lieb, *Two-dimensional Ising model as a soluble problem of
  many fermions*, Rev. Mod. Phys. 36 (1964), 856–871.
-/

public section

open Finset Matrix Filter
open scoped Topology

namespace Ising

/-- **The largest eigenvalue of the row transfer matrix** (Onsager). For periodic rows of `2 q`
spins, the symmetric transfer matrix has an eigenvector with positive entries, and its eigenvalue is
`(2 cosh K₂) ^ (2 q)` times the product over the antiperiodic momenta `θ` of
`(T + √(T² - 4 tanh² K₂)) / 2`, with `T` the trace of the matrix of the momentum `θ`. -/
theorem exists_pos_mulVec_rowTransfer (q : ℕ) (K₁ K₂ : ℝ) :
    let w : (Fin (q + q) → ℤˣ) → ℝ := fun s ↦
      Real.exp (∑ j, K₁ * (s j : ℝ) * (s (finRotate _ j) : ℝ))
    let A : Matrix (Fin (q + q) → ℤˣ) (Fin (q + q) → ℤˣ) ℝ := .of fun s s' ↦
      √(w s) * Real.exp (∑ i, K₂ * (s i : ℝ) * (s' i : ℝ)) * √(w s')
    ∃ u : (Fin (q + q) → ℤˣ) → ℝ, (∀ s, 0 < u s) ∧ A *ᵥ u =
      Real.exp ((q + q : ℕ) * Real.log (2 * Real.cosh K₂) +
        ∑ p : Fin q,
          let θ : ℝ := (2 * (p : ℕ) + 1) * Real.pi / (q + q : ℕ)
          let T := (1 + Real.tanh K₂ ^ 2) * Real.cosh (2 * K₁) -
            (1 - Real.tanh K₂ ^ 2) * Real.sinh (2 * K₁) * Real.cos θ
          Real.log ((T + √(T ^ 2 - 4 * Real.tanh K₂ ^ 2)) / 2)) • u := by
  intro w A
  have hw (s) : 0 < √(w s) := Real.sqrt_pos.2 (Real.exp_pos _)
  obtain ⟨r, hr, u, hu, hAu, hlim⟩ := exists_pos_mulVec_eq_smul_tendsto_log (A := A)
    fun s s' ↦ mul_pos (mul_pos (hw s) (Real.exp_pos _)) (hw s')
  have h := (tendsto_log_sum_exp_cylinder_div K₁ K₂ q).congr fun m : ℕ ↦
    congrArg (fun Z ↦ Real.log Z / (m + 1)) (dotProduct_symmetric_pow_mulVec w
      (fun s ↦ (Real.exp_pos _).le)
      (fun s s' ↦ Real.exp (∑ i, K₂ * (s i : ℝ) * (s' i : ℝ))) m).symm
  refine ⟨u, hu, ?_⟩
  rw [hAu, ← tendsto_nhds_unique (hlim _ hw) h, Real.exp_log hr]

end Ising

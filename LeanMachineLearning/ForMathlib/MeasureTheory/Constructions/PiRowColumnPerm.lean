/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Row and column permutations of an i.i.d. matrix

A random matrix `g : ι → κ → X` with i.i.d. entries of law `μ` has the law
`Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ`. Permuting its rows and its columns does not
change this law (`measurePreserving_pi_pi_comp_perm_perm`), so every expectation is invariant
(`integral_pi_pi_comp_perm_perm`). This is the "by symmetry" step of Talagrand's Chapter 7
(the random assignment problem), where the matrix is the cost matrix.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace X]

/-- **An i.i.d. matrix is exchangeable in its rows and its columns.** Permuting the rows by `e`
and the columns by `f` preserves the law `μ^{ι × κ}` of a matrix with i.i.d. entries. Compare
`measurePreserving_pi_pi_comp_perm`, which permutes the columns only but lets the law depend on
the row. -/
theorem measurePreserving_pi_pi_comp_perm_perm (μ : Measure X) [SigmaFinite μ]
    (e : Equiv.Perm ι) (f : Equiv.Perm κ) :
    MeasurePreserving (fun (g : ι → κ → X) k j => g (e k) (f j))
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ)
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ) := by
  have h := measurePreserving_arrowCongr' (fun _ : ι => Measure.pi fun _ : κ => μ)
    (fun _ => Measure.pi fun _ : κ => μ) e.symm
    (MeasurableEquiv.arrowCongr' f.symm (MeasurableEquiv.refl X)) fun _ =>
      measurePreserving_arrowCongr' (fun _ => μ) (fun _ => μ) f.symm (MeasurableEquiv.refl X)
        fun _ => MeasurePreserving.id μ
  convert h using 1
  ext g k j
  simp [MeasurableEquiv.arrowCongr', Equiv.arrowCongr']

/-- **Expectations of an i.i.d. matrix are invariant under row and column permutations.** -/
theorem integral_pi_pi_comp_perm_perm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) [SigmaFinite μ] (e : Equiv.Perm ι) (f : Equiv.Perm κ)
    (G : (ι → κ → X) → E) :
    ∫ g, G (fun k j => g (e k) (f j)) ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ) =
      ∫ g, G g ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ) := by
  exact (measurePreserving_pi_pi_comp_perm_perm μ e f).integral_comp
    (MeasurableEquiv.arrowCongr' e.symm
      (MeasurableEquiv.arrowCongr' f.symm (MeasurableEquiv.refl X))).measurableEmbedding G

end MeasureTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSumSplit
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiTranspose
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi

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

/-- Restrict an i.i.d. matrix along injections of its row and column indices. The resulting
rectangle has the same i.i.d. law on its new index types. -/
theorem measurePreserving_pi_pi_comp_injective {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
    (μ : Measure X) [IsProbabilityMeasure μ] {e : ι' → ι} {f : κ' → κ}
    (he : Function.Injective e) (hf : Function.Injective f) :
    MeasurePreserving (fun (g : ι → κ → X) (i : ι') (j : κ') => g (e i) (f j))
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ)
      (Measure.pi fun _ : ι' => Measure.pi fun _ : κ' => μ) :=
  (measurePreserving_pi
    (fun _ : ι' => Measure.pi fun _ : κ => μ)
    (fun _ : ι' => Measure.pi fun _ : κ' => μ)
    (fun _ => measurePreserving_pi_comp_injective μ hf)).comp
    (measurePreserving_pi_comp_injective _ he)

/-- In an i.i.d. matrix, any chosen block of columns and a further column are independent.
Unused columns are integrated out. -/
theorem measurePreserving_pi_pi_split_column {κ' : Type*} [Fintype κ']
    (μ : Measure X) [IsProbabilityMeasure μ] {f : κ' → κ} (hf : Function.Injective f)
    {j₀ : κ} (hj₀ : ∀ j, f j ≠ j₀) :
    MeasurePreserving (fun g : ι → κ → X =>
      ((fun (i : ι) (j : κ') => g i (f j)), fun i : ι => g i j₀))
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ)
      ((Measure.pi fun _ : ι => Measure.pi fun _ : κ' => μ).prod (Measure.pi fun _ : ι => μ)) := by
  let P := Measure.pi fun _ : ι => μ
  let a : κ' ⊕ Unit → κ := Sum.elim f (fun _ => j₀)
  have ha : Function.Injective a := by
    intro x y h
    cases x <;> cases y
    · exact congrArg Sum.inl (hf h)
    · exact (hj₀ _ h).elim
    · exact (hj₀ _ h.symm).elim
    · rfl
  have hT := measurePreserving_pi_pi_swap (fun (_ : ι) (_ : κ) => μ)
  have hR := measurePreserving_pi_comp_injective P ha
  have hS := measurePreserving_pi_sum_split (Equiv.refl (κ' ⊕ Unit)) P
  have hB := (measurePreserving_pi_pi_swap (fun (_ : κ') (_ : ι) => μ)).prod
    (measurePreserving_eval (fun _ : Unit => P) ())
  exact hB.comp (hS.comp (hR.comp hT))

/-- Fubini for a block of columns and an independent fresh column. -/
theorem integral_pi_pi_split_column {κ' E : Type*} [Fintype κ']
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure X) [IsProbabilityMeasure μ]
    {f : κ' → κ} (hf : Function.Injective f) {j₀ : κ} (hj₀ : ∀ j, f j ≠ j₀)
    {F : (ι → κ' → X) × (ι → X) → E}
    (hF : Integrable F ((Measure.pi fun _ : ι => Measure.pi fun _ : κ' => μ).prod
      (Measure.pi fun _ : ι => μ))) :
    ∫ g, F (fun i j => g i (f j), fun i => g i j₀)
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ) =
      ∫ b, ∫ c, F (b, c) ∂(Measure.pi fun _ : ι => μ)
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ' => μ) := by
  rw [← integral_prod _ hF]
  exact (measurePreserving_pi_pi_split_column μ hf hj₀).integral_comp_of_aestronglyMeasurable
    hF.aestronglyMeasurable

/-- Resampling an entire column from its independent product law leaves the matrix law
unchanged. -/
theorem measurePreserving_pi_pi_update_column [DecidableEq κ] (μ : Measure X)
    [IsProbabilityMeasure μ] (j : κ) :
    MeasurePreserving
      (fun z : (ι → κ → X) × (ι → X) => fun i => Function.update (z.1 i) j (z.2 i))
      ((Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ).prod (Measure.pi fun _ : ι => μ))
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ) := by
  let P := Measure.pi fun _ : ι => μ
  have hT := measurePreserving_pi_pi_swap (fun (_ : ι) (_ : κ) => μ)
  have hT' := measurePreserving_pi_pi_swap (fun (_ : κ) (_ : ι) => μ)
  have h := hT'.comp ((TauCeti.measurePreserving_update_prod_pi (fun _ : κ => P) j).comp
    (hT.prod (MeasurePreserving.id P)))
  convert h using 1
  funext z i l
  by_cases hl : l = j
  · subst l
    simp [Function.comp_def]
  · simp [Function.comp_def, Function.update_of_ne hl]

end MeasureTheory

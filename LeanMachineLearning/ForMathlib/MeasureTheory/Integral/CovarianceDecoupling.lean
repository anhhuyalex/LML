/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiRowColumnPerm
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiTranspose
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
import Mathlib.Probability.Moments.Variance

/-!
# Products of centred variables with mean zero

In a product space, a function that is centred in one coordinate is orthogonal to every function
that does not depend on this coordinate. We state this for a family of independent coordinates and
for the columns of a matrix with independent entries, and we bound the mean of a product that is
close to a product of mean zero. Together they prove that two random variables which depend on
different rows or columns of a random matrix, up to a small error, are almost uncorrelated
(Talagrand, Lemma 7.5.4).

## Main statements

* `MeasureTheory.integral_sub_integral_mul_eq_zero_of_update`: the orthogonality for one coordinate.
* `MeasureTheory.integral_sub_integral_mul_eq_zero_of_update_column`: the same for one column of a
  matrix with i.i.d. entries.
* `MeasureTheory.integral_pi_pi_eq_integral_update_column`: the mean does not change when one column
  is replaced by an independent copy.
* `MeasureTheory.abs_integral_mul_le_of_integral_mul_eq_zero`: if `E X₀ Y₀ = 0` and all variables
  are bounded by `C`, then `|E X Y| ≤ C (E |X - X₀| + E |Y - Y₀|)`.
-/

@[expose] public section

open Function

namespace MeasureTheory

/-- **A function centred in one coordinate is orthogonal to functions of the other coordinates.**
Let `x` have independent coordinates `x i` of law `μ i`. If `φ x t` and `ψ x` do not depend on the
coordinate `x i`, then `E (φ x (x i) - ∫ φ x t dμ_i(t)) ψ x = 0`. No integrability is needed: by
Lean's conventions both sides are `0` when an integral does not exist. -/
theorem integral_sub_integral_mul_eq_zero_of_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : ι → Type*} [∀ i, MeasurableSpace (E i)] {μ : ∀ i, Measure (E i)}
    [∀ i, IsProbabilityMeasure (μ i)] {i : ι} {φ : (∀ i, E i) → E i → ℝ} {ψ : (∀ i, E i) → ℝ}
    (hφ : ∀ x t, φ (update x i t) = φ x) (hψ : ∀ x t, ψ (update x i t) = ψ x) :
    ∫ x, (φ x (x i) - ∫ t, φ x t ∂μ i) * ψ x ∂(Measure.pi μ) = 0 := by
  by_cases hint : Integrable (fun x => (φ x (x i) - ∫ t, φ x t ∂μ i) * ψ x) (Measure.pi μ)
  · rw [integral_pi_eq_integral_update μ i hint]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hφ, hψ, update_self, integral_mul_const, Pi.zero_apply]
    by_cases h : Integrable (φ x) (μ i)
    · rw [integral_sub h (integrable_const _), integral_const, probReal_univ, one_smul, sub_self,
        zero_mul]
    · simp [integral_undef h]
  · exact integral_undef hint

/-- **A function centred in one column is orthogonal to functions of the other columns.** This is
`integral_sub_integral_mul_eq_zero_of_update` for the column `j` of a matrix with i.i.d. entries. -/
theorem integral_sub_integral_mul_eq_zero_of_update_column {ι κ X : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {j : κ}
    {φ : (ι → κ → X) → (ι → X) → ℝ} {ψ : (ι → κ → X) → ℝ}
    (hφ : ∀ g (c : ι → X), φ (fun i => update (g i) j (c i)) = φ g)
    (hψ : ∀ g (c : ι → X), ψ (fun i => update (g i) j (c i)) = ψ g) :
    ∫ g, (φ g (fun i => g i j) - ∫ c, φ g c ∂(Measure.pi fun _ : ι => μ)) * ψ g
      ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ) = 0 := by
  let T : (κ → ι → X) ≃ᵐ (ι → κ → X) :=
    { toFun := fun g i k => g k i
      invFun := fun g k i => g i k
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun := (measurePreserving_pi_pi_swap fun (_ : κ) (_ : ι) => μ).measurable
      measurable_invFun := (measurePreserving_pi_pi_swap fun (_ : ι) (_ : κ) => μ).measurable }
  have hT : MeasurePreserving T (Measure.pi fun _ : κ => Measure.pi fun _ : ι => μ)
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ) :=
    measurePreserving_pi_pi_swap fun (_ : κ) (_ : ι) => μ
  have hupd : ∀ (g : κ → ι → X) (c : ι → X),
      T (update g j c) = fun i => update (T g i) j (c i) := fun g c => by
    ext i k
    by_cases hk : k = j
    · subst hk; simp [T]
    · simp [T, hk]
  rw [← hT.integral_comp T.measurableEmbedding]
  exact integral_sub_integral_mul_eq_zero_of_update (i := j) (φ := fun g => φ (T g))
    (ψ := fun g => ψ (T g)) (fun g c => by rw [hupd, hφ]) (fun g c => by rw [hupd, hψ])

/-- **Resampling of one column.** The mean of `F a` for a matrix `a` with independent entries of
law `μ` does not change when the column `j` is replaced by an independent copy. -/
theorem integral_pi_pi_eq_integral_update_column {ι κ X : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] (j : κ)
    {F : (ι → κ → X) → ℝ} (hF : Integrable F (Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ)) :
    ∫ a, F a ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ) =
      ∫ a, ∫ c, F (fun i => Function.update (a i) j (c i)) ∂(Measure.pi fun _ : ι => μ)
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ) := by
  have h := measurePreserving_pi_pi_update_column (ι := ι) μ j
  rw [← integral_prod (fun z : (ι → κ → X) × (ι → X) =>
    F fun i => Function.update (z.1 i) j (z.2 i)) (h.integrable_comp_of_integrable hF)]
  conv_lhs => rw [← h.map_eq]
  exact integral_map h.measurable.aemeasurable (by rw [h.map_eq]; exact hF.aestronglyMeasurable)

/-- **The mean of a product that is close to a product of mean zero.** If `E X₀ Y₀ = 0` and `Y` and
`X₀` are bounded by `C`, then `|E X Y| ≤ C (E |X - X₀| + E |Y - Y₀|)`. -/
theorem abs_integral_mul_le_of_integral_mul_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y X₀ Y₀ : Ω → ℝ} {C : ℝ} (hzero : ∫ ω, X₀ ω * Y₀ ω ∂P = 0)
    (hXY : Integrable (fun ω => X ω * Y ω) P) (hXY₀ : Integrable (fun ω => X₀ ω * Y₀ ω) P)
    (hX : Integrable (fun ω => X ω - X₀ ω) P) (hY : Integrable (fun ω => Y ω - Y₀ ω) P)
    (hYC : ∀ ω, |Y ω| ≤ C) (hXC : ∀ ω, |X₀ ω| ≤ C) :
    |∫ ω, X ω * Y ω ∂P| ≤ C * (∫ ω, |X ω - X₀ ω| ∂P + ∫ ω, |Y ω - Y₀ ω| ∂P) := by
  calc |∫ ω, X ω * Y ω ∂P| = |∫ ω, (X ω * Y ω - X₀ ω * Y₀ ω) ∂P| := by
        rw [integral_sub hXY hXY₀, hzero, sub_zero]
    _ ≤ ∫ ω, |X ω * Y ω - X₀ ω * Y₀ ω| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, C * (|X ω - X₀ ω| + |Y ω - Y₀ ω|) ∂P := by
        refine integral_mono (hXY.sub hXY₀).abs ((hX.abs.add hY.abs).const_mul C) fun ω => ?_
        calc |X ω * Y ω - X₀ ω * Y₀ ω|
            = |(X ω - X₀ ω) * Y ω + X₀ ω * (Y ω - Y₀ ω)| := by congr 1; ring
          _ ≤ |X ω - X₀ ω| * |Y ω| + |X₀ ω| * |Y ω - Y₀ ω| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ |X ω - X₀ ω| * C + C * |Y ω - Y₀ ω| := by gcongr; exacts [hYC ω, hXC ω]
          _ = C * (|X ω - X₀ ω| + |Y ω - Y₀ ω|) := by ring
    _ = C * (∫ ω, |X ω - X₀ ω| ∂P + ∫ ω, |Y ω - Y₀ ω| ∂P) := by
        rw [integral_const_mul, integral_add hX.abs hY.abs]

end MeasureTheory

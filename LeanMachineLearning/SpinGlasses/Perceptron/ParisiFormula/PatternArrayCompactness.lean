/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProbabilityMeasureLimit
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternIntegrationByParts
import LeanMachineLearning.ForMathlib.Probability.ReplicaArrayLimit
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Topology.Metrizable.PiCountable

/-!
# Limits of the sampled arrays of the perceptron exist

Proposition 6.2 of the paper concerns the weak limits of the laws of the sampled arrays: the
overlaps, the empirical covariances `B_N` and the corrections `C_N`. When the number of patterns is
at most a constant times the number of spins and the activation functions are bounded, every entry
of these arrays is bounded by a constant, so the arrays lie in one compact product of intervals. By
Prokhorov's theorem every sequence of such laws has a weakly convergent subsequence, and the laws
converge along every ultrafilter.

## Main results

* `SpinGlasses.exists_isCompact_forall_typedArray_mem`: the compact set of the arrays.
* `SpinGlasses.exists_tendsto_subseq_patternArray`: the convergent subsequence.
* `SpinGlasses.exists_tendsto_ultrafilter_typedArray`: the limit along an ultrafilter.
* `SpinGlasses.tendsto_integral_typedCorrection_sub_sq`: if the corrections are constant in the
  limit, they converge in mean square.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function
open scoped Matrix Topology

namespace SpinGlasses

/-- **The sampled arrays lie in one compact set**, if the covariances `q` are in `[-1, 1]`, the
number of patterns is at most `A N i`, and `u'` and `u'' - x u'` are bounded. -/
theorem exists_isCompact_forall_typedArray_mem {Θ ι : Type*} {X S : ι → Type*} {N M : ι → ℕ} {A : ℝ}
    {θ : ∀ i, X i → Θ} {g : ∀ i, S i → X i → ℝ} {q : ∀ i, S i → S i → ℝ}
    (hq : ∀ i s s', |q i s s'| ≤ 1) (hMN : ∀ i, (M i : ℝ) / N i ≤ A) {u' u'' : Θ → ℝ → ℝ}
    {D₁ D₂ : ℝ} (hu'b : ∀ t x, |u' t x| ≤ D₁) (hwb : ∀ t x, |u'' t x - x * u' t x| ≤ D₂) :
    ∃ K : Set ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ)), IsCompact K ∧
      ∀ i (x : Fin (M i) → X i) (σ : ℕ → S i),
        typedArray[N i, q i, θ i, g i, u', u'', x, σ] ∈ K := by
  have hsum (i : ι) {C : ℝ} (hC : 0 ≤ C) {v : Fin (M i) → ℝ} (hv : ∀ a, |v a| ≤ C) :
      |(N i : ℝ)⁻¹ * ∑ a, v a| ≤ A * C :=
    Finset.abs_inv_mul_sum_le_of_div_le (Finset.card_fin _).le (hMN i) hC fun a _ => hv a
  refine ⟨(Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-1) 1 ×ˢ
      Set.Icc (-(A * (D₁ * D₁))) (A * (D₁ * D₁))) ×ˢ
        Set.univ.pi fun _ => Set.Icc (-(A * |D₂|)) (A * |D₂|),
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc.prod isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_Icc), fun i x σ =>
    ⟨fun k _ k' _ => ⟨abs_le.1 (hq i _ _),
      abs_le.1 (hsum i (mul_self_nonneg D₁) fun a => ?_)⟩,
    fun k _ => abs_le.1 (hsum i (abs_nonneg _) fun a => (hwb _ _).trans (le_abs_self _))⟩⟩
  exact abs_mul_le_mul_of_abs_le (hu'b _ _) (hu'b _ _)

/-- **The laws of the sampled arrays have a convergent subsequence.** Consider systems of size `N i`
with `M i ≤ A N i` patterns, whose types may be random, and any independent additional energy `H i`.
If `u'` and `u'' - x u'` are bounded, the laws of the arrays of the covariances of the fields, of
the empirical covariances and of the corrections converge weakly along a subsequence. -/
theorem exists_tendsto_subseq_patternArray {Θ : Type*} [MeasurableSpace Θ] {X S Ω : ℕ → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, Finite (S i)] [∀ i, Nonempty (S i)]
    [∀ i, MeasurableSpace (S i)] [∀ i, DiscreteMeasurableSpace (S i)] [∀ i, MeasurableSpace (Ω i)]
    {κ : ∀ i, Measure (X i)} {ν : ℕ → Measure Θ} {θ : ∀ i, X i → Θ} {g : ∀ i, S i → X i → ℝ}
    {q : ∀ i, S i → S i → ℝ} (hg : ∀ i, IsTypedGaussianField (κ i) (ν i) (θ i) (g i) (q i))
    (hq : ∀ i s s', |q i s s'| ≤ 1) {N M : ℕ → ℕ} {A : ℝ} (hMN : ∀ i, (M i : ℝ) / N i ≤ A)
    {Q : ∀ i, Measure (Ω i)} {H : ∀ i, Ω i → S i → ℝ} (hH : ∀ i s, Measurable fun z => H i z s)
    {u u' u'' : Θ → ℝ → ℝ} (hu : Measurable (uncurry u)) (hu'm : Measurable (uncurry u'))
    (hu''m : Measurable (uncurry u'')) {D₁ D₂ : ℝ} (hu'b : ∀ t x, |u' t x| ≤ D₁)
    (hwb : ∀ t x, |u'' t x - x * u' t x| ≤ D₂)
    {Λ : ℕ → ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}
    (hΛ : ∀ i, (Λ i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
      ((Measure.pi fun _ : Fin (M i) => κ i).prod (Q i)).bind fun ω =>
        (Measure.infinitePi fun _ : ℕ => typedGibbs[u, θ i, g i, H i, ω]).map fun σ =>
          typedArray[N i, q i, θ i, g i, u', u'', ω.1, σ]) :
    ∃ (φ : ℕ → ℕ) (Λ' : ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))), StrictMono φ ∧
      Tendsto (Λ ∘ φ) atTop (𝓝 Λ') := by
  obtain ⟨K, hK, hmem⟩ := exists_isCompact_forall_typedArray_mem (θ := θ) (g := g) hq hMN hu'b hwb
  obtain ⟨φ, Λ', hφ, -, hlim⟩ := ProbabilityMeasure.exists_tendsto_subseq_of_measure_eq_one hK Λ
    fun i => (mem_ae_iff_prob_eq_one hK.isClosed.measurableSet).1 <| by
      rw [hΛ i]
      exact (Measure.ae_bind_map_iff (Measure.measurable_infinitePi_const (measurable_typedGibbs hu
        (hg i).measurable_type (hg i).measurable_field (hH i)))
        (measurable_typedArray (hg i).measurable_type (hg i).measurable_field _ hu'm hu''m _)
        hK.isClosed.measurableSet).2 (.of_forall fun ω => .of_forall (hmem i ω.1))
  exact ⟨φ, Λ', hφ, hlim⟩

section Ultrafilter

variable {Θ ι : Type*} [MeasurableSpace Θ] {S X Ω : ι → Type*} [∀ i, Finite (S i)]
  [∀ i, Nonempty (S i)] [∀ i, MeasurableSpace (S i)] [∀ i, DiscreteMeasurableSpace (S i)]
  [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Ω i)] {N M : ι → ℕ} {κ : ∀ i, Measure (X i)}
  [∀ i, IsProbabilityMeasure (κ i)] {Q : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (Q i)]
  {θ : ∀ i, X i → Θ} {g : ∀ i, S i → X i → ℝ} {q : ∀ i, S i → S i → ℝ} {H : ∀ i, Ω i → S i → ℝ}
  {A D₁ D₂ : ℝ} {u u' u'' : Θ → ℝ → ℝ}

/-- **The laws of the sampled arrays converge along every ultrafilter**, if the covariances are in
`[-1, 1]`, the number of patterns is at most `A N i`, and `u'` and `u'' - x u'` are bounded. -/
theorem exists_tendsto_ultrafilter_typedArray (U : Ultrafilter ι) (hθ : ∀ i, Measurable (θ i))
    (hg : ∀ i s, Measurable (g i s)) (hH : ∀ i s, Measurable fun z => H i z s)
    (hq : ∀ i s s', |q i s s'| ≤ 1) (hMN : ∀ i, (M i : ℝ) / N i ≤ A) (hu : Measurable (uncurry u))
    (hu'm : Measurable (uncurry u')) (hu''m : Measurable (uncurry u''))
    (hu'b : ∀ t x, |u' t x| ≤ D₁) (hwb : ∀ t x, |u'' t x - x * u' t x| ≤ D₂) :
    ∃ (Λ : ι → ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ)))
      (Λ' : ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))),
      (∀ i, (Λ i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
        ((Measure.pi fun _ : Fin (M i) => κ i).prod (Q i)).bind fun ω =>
          (Measure.infinitePi fun _ : ℕ => typedGibbs[u, θ i, g i, H i, ω]).map fun σ =>
            typedArray[N i, q i, θ i, g i, u', u'', ω.1, σ]) ∧ Tendsto Λ U (𝓝 Λ') := by
  have hprob (i) (ω : (Fin (M i) → X i) × Ω i) : IsProbabilityMeasure
      typedGibbs[u, θ i, g i, H i, ω] := isProbabilityMeasure_tilted .of_finite
  have hG (i) := measurable_typedGibbs (I := Fin (M i)) hu (hθ i) (hg i) (hH i)
  have hΦ (i) := measurable_typedArray (Ω := Ω i) (I := Fin (M i)) (hθ i) (hg i) (q i) hu'm hu''m
    (N i)
  obtain ⟨K, hK, hmem⟩ := exists_isCompact_forall_typedArray_mem (θ := θ) (g := g) hq hMN hu'b hwb
  obtain ⟨Λ', h⟩ := Measure.exists_tendsto_ultrafilter_bind_map_infinitePi (U := U) hG hΦ
    (Λ := fun i => ⟨_, Measure.isProbabilityMeasure_bind_map_infinitePi
      (P := (Measure.pi fun _ => κ i).prod (Q i)) (hG i) (hΦ i)⟩) (fun _ => rfl) hK
        (.of_forall fun i ω σ => hmem i ω.1 σ)
  exact ⟨_, Λ', fun _ => rfl, h⟩

/-- **Corrections that are constant in the limit converge in mean square.** If the laws of the
sampled arrays converge and the correction of the first replica is almost surely `c` in the limit,
then the mean Gibbs average of the squared distance of the correction from `c` tends to zero. -/
theorem tendsto_integral_typedCorrection_sub_sq {l : Filter ι} (hθ : ∀ i, Measurable (θ i))
    (hg : ∀ i s, Measurable (g i s)) (hH : ∀ i s, Measurable fun z => H i z s)
    (hMN : ∀ i, (M i : ℝ) / N i ≤ A) (hu : Measurable (uncurry u))
    (hu'm : Measurable (uncurry u')) (hu''m : Measurable (uncurry u''))
    (hwb : ∀ t x, |u'' t x - x * u' t x| ≤ D₂)
    {Λ : ι → ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}
    {Λ' : ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}
    (hΛ : ∀ i, (Λ i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
      ((Measure.pi fun _ : Fin (M i) => κ i).prod (Q i)).bind fun ω =>
        (Measure.infinitePi fun _ : ℕ => typedGibbs[u, θ i, g i, H i, ω]).map fun σ =>
          typedArray[N i, q i, θ i, g i, u', u'', ω.1, σ]) (hlim : Tendsto Λ l (𝓝 Λ')) {c : ℝ}
    (hc : ∀ᵐ X ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))), X.2 0 = c) :
    Tendsto (fun i => ∫ ω, ∫ s, ((N i : ℝ)⁻¹ * ∑ b, (u'' (θ i (ω.1 b)) (g i s (ω.1 b)) -
        g i s (ω.1 b) * u' (θ i (ω.1 b)) (g i s (ω.1 b))) - c) ^ 2
      ∂typedGibbs[u, θ i, g i, H i, ω] ∂((Measure.pi fun _ : Fin (M i) => κ i).prod (Q i))) l
        (𝓝 0) := by
  have hprob (i) (ω : (Fin (M i) → X i) × Ω i) : IsProbabilityMeasure
      typedGibbs[u, θ i, g i, H i, ω] := isProbabilityMeasure_tilted .of_finite
  have hΦ (i) := measurable_typedArray (Ω := Ω i) (I := Fin (M i)) (hθ i) (hg i) (q i) hu'm hu''m
    (N i)
  exact Measure.tendsto_integral_integral_sq_sub_of_ae_eq
    (fun i => measurable_typedGibbs (I := Fin (M i)) hu (hθ i) (hg i) (hH i)) hΦ hΛ hlim
    (g := fun X => X.2 0) (by fun_prop) 0
    (F := fun i ω s => (N i : ℝ)⁻¹ * ∑ b, (u'' (θ i (ω.1 b)) (g i s (ω.1 b)) -
        g i s (ω.1 b) * u' (θ i (ω.1 b)) (g i s (ω.1 b))))
    (fun i => (measurable_pi_apply 0).comp (measurable_snd.comp ((hΦ i).comp (by fun_prop :
      Measurable fun p : ((Fin (M i) → X i) × Ω i) × S i => (p.1, fun _ : ℕ => p.2)))))
    (fun _ _ _ => rfl) (C := A * |D₂|) (.of_forall fun i ω s =>
      Finset.abs_inv_mul_sum_le_of_div_le (Finset.card_fin _).le (hMN i) (abs_nonneg _)
        fun b _ => (hwb _ _).trans (le_abs_self _)) hc

omit [∀ i, IsProbabilityMeasure (κ i)] [∀ i, IsProbabilityMeasure (Q i)] in
/-- The image of the law of the sampled arrays under the map that keeps the covariances `q` and
divides the empirical covariances by `d`. -/
theorem map_typedArray_div (hθ : ∀ i, Measurable (θ i)) (hg : ∀ i s, Measurable (g i s))
    (hH : ∀ i s, Measurable fun z => H i z s) (hu : Measurable (uncurry u))
    (hu'm : Measurable (uncurry u')) (hu''m : Measurable (uncurry u'')) (d : ℝ) (i : ι) :
    (((Measure.pi fun _ : Fin (M i) => κ i).prod (Q i)).bind fun ω =>
      (Measure.infinitePi fun _ : ℕ => typedGibbs[u, θ i, g i, H i, ω]).map fun σ =>
        typedArray[N i, q i, θ i, g i, u', u'', ω.1, σ]).map
          (fun X k k' => ((X.1 k k').1, (X.1 k k').2 / d)) =
      ((Measure.pi fun _ : Fin (M i) => κ i).prod (Q i)).bind fun ω =>
        (Measure.infinitePi fun _ : ℕ => typedGibbs[u, θ i, g i, H i, ω]).map fun σ k k' =>
          (q i (σ k) (σ k'), ((fun b => u' (θ i (ω.1 b)) (g i (σ k) (ω.1 b))) ⬝ᵥ
            fun b => u' (θ i (ω.1 b)) (g i (σ k') (ω.1 b))) / (N i * d)) := by
  have hprob (ω : (Fin (M i) → X i) × Ω i) : IsProbabilityMeasure
      typedGibbs[u, θ i, g i, H i, ω] := isProbabilityMeasure_tilted .of_finite
  have hG := measurable_typedGibbs (I := Fin (M i)) hu (hθ i) (hg i) (hH i)
  have hΦ := measurable_typedArray (Ω := Ω i) (I := Fin (M i)) (hθ i) (hg i) (q i) hu'm hu''m (N i)
  have hΨ : Measurable fun (X : (ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ)) (k k' : ℕ) =>
      ((X.1 k k').1, (X.1 k k').2 / d) := by fun_prop
  rw [Measure.map_bind (Measure.measurable_map_of_measurable_of_measurable_uncurry
    (Measure.measurable_infinitePi_const hG) hΦ).aemeasurable hΨ.aemeasurable]
  refine congrArg _ (funext fun ω => ?_)
  refine (Measure.map_map hΨ (hΦ.comp measurable_prodMk_left)).trans
    (congrArg (fun k => Measure.map k _) (funext fun σ =>
    funext₂ fun k k' => Prod.ext rfl ?_))
  simp only [comp_apply, uncurry, dotProduct]
  rw [← div_div, div_eq_inv_mul (∑ b, _) (N i : ℝ)]

end Ultrafilter

end SpinGlasses

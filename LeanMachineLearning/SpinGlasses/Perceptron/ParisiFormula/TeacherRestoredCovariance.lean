/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RestoredCovarianceImage
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherFreshPattern
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternArrayCompactness
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternIntegrationByParts
import LeanMachineLearning.ForMathlib.Probability.ReplicaArrayLimit
import LeanMachineLearning.SpinGlasses.Basic

/-!
# The restored covariances in the presence of a teacher

Let the energy of a pattern depend on the field of the teacher, which is a part of the type of the
pattern, and on the residual field `g(σ)`. The covariance of the residual fields is
`(R(σ, σ') - s s') / (√(1 - s²) √(1 - s'²))` for the overlaps `s` and `s'` with the teacher. When
these overlaps concentrate at a number `m` with `|m| < 1`, the covariance is asymptotically the
increasing function `(r - m²) / (1 - m²)` of the overlap `r` of the two configurations. So the
empirical covariances of the derivatives of the energies are a nondecreasing function of `r` in the
limit. The correction `c` satisfies the relation that the free energy of a new spin needs:

`c = ∫ r a(r) dμ - a(1) + m² (a(1) - ∫ a(r) dμ)`.

## Main results

* `SpinGlasses.ae_restored_covariance_of_teacher`: the theorem. Its conclusion is the hypothesis on
  the arrays in `SpinGlasses.exists_tendsto_stepPathConjugate_eq_of_teacher_spin`.
* `SpinGlasses.exists_restored_covariance_of_teacher`: the existence of the limits along every
  ultrafilter, and the convergence of the corrections in mean square.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Proposition 6.2, treats patterns
  without a teacher. The version with a teacher is not in that paper.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Topology Set
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

/-- The relation between the correction `c` and the function `a`, after the division of `a` by
`1 - m²`. -/
private theorem correction_eq_of_add_eq {Γ : Measure (ℕ → ℕ → ℝ)} [IsProbabilityMeasure Γ]
    (hΓ : IsGhirlandaGuerraOverlapLaw 1 Γ) {m : ℝ} (hm : m ^ 2 < 1) {a : ℝ → ℝ} (ha : Monotone a)
    {K c : ℝ} (hab : ∀ x, 0 ≤ a x ∧ a x ≤ K)
    (hc : c + a 1 = ∫ x, (x - m ^ 2) / (1 - m ^ 2) * a x ∂Γ.map fun R => R 0 1) :
    c = ∫ R, R 0 1 * (a (R 0 1) / (1 - m ^ 2)) ∂Γ - a 1 / (1 - m ^ 2) +
      m ^ 2 * (a 1 / (1 - m ^ 2) - ∫ R, a (R 0 1) / (1 - m ^ 2) ∂Γ) := by
  have hd : 1 - m ^ 2 ≠ 0 := (sub_pos.2 hm).ne'
  have ham := ha.measurable
  have hai : Integrable (fun R => a (R 0 1)) Γ :=
    .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) K (ae_of_all _ fun R => by
      rw [Real.norm_of_nonneg (hab _).1]; exact (hab _).2)
  have hRi : Integrable (fun R => R 0 1 * a (R 0 1)) Γ :=
    hai.bdd_mul (c := 1) (Measurable.aestronglyMeasurable (by fun_prop))
      (hΓ.ae_apply_zero_one_mem_Icc.mono fun R hR => by
        rw [Real.norm_of_nonneg hR.1]; exact hR.2)
  rw [integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop)] at hc
  have h1 : ∫ R, (R 0 1 - m ^ 2) / (1 - m ^ 2) * a (R 0 1) ∂Γ =
      (∫ R, R 0 1 * a (R 0 1) ∂Γ - m ^ 2 * ∫ R, a (R 0 1) ∂Γ) / (1 - m ^ 2) := by
    rw [← integral_const_mul, ← integral_sub hRi (hai.const_mul _), ← integral_div]
    exact integral_congr_ae (ae_of_all _ fun R => by ring)
  simp only [← mul_div_assoc, integral_div]
  rw [eq_sub_of_add_eq hc, h1]
  field_simp
  ring

/-- **The restored covariances in the presence of a teacher.** Consider finite sets `S i` of
configurations with spins `spin i s ∈ {±1}^(N i)` that are not `±τ i`, where `N i → ∞`. The Gibbs
measures have `M i + 2` patterns with `(M i + 2) / N i → α`. A pattern has a type `t` with the law
`ν`, which contains the field of the teacher, and the energy `u t` at the residual field; `u t`,
`u' t`, `u'' t` and `x u' t x` are bounded uniformly in `t`. The additional energy `H i` is
independent of the patterns. Assume:

* in the systems with `M i` patterns the overlap with the teacher concentrates at `m`, `m² < 1`;
* the laws of the sampled arrays of the overlaps `R`, the empirical covariances `B` and the
  corrections `C` converge to `Λ'`;
* the laws of the overlap arrays in the systems with `M i` patterns converge to a Ghirlanda–Guerra
  overlap law `Γ`.

Then `R` has the law `Γ` under `Λ'`, and there are a nondecreasing function `a` with values in
`[0, α sup |u'|² / (1 - m²)]` and a constant `c` such that almost surely
`B_kk' / (1 - m²) = a(R_kk')` for `k ≠ k'`, `B_kk / (1 - m²) = a(1)` and `C_k = c`. Moreover
`c = ∫ R₁₂ a(R₁₂) dΓ - a(1) + m² (a(1) - ∫ a(R₁₂) dΓ)`. -/
theorem ae_restored_covariance_of_teacher {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ}
    [IsProbabilityMeasure ν] {ι : Type*} {l : Filter ι} [l.NeBot]
    {S Ω : ι → Type} [∀ i, Finite (S i)] [∀ i, Nonempty (S i)] [∀ i, MeasurableSpace (S i)]
    [∀ i, DiscreteMeasurableSpace (S i)] [∀ i, MeasurableSpace (Ω i)] {Q : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (Q i)] {H : ∀ i, Ω i → S i → ℝ} {N M : ι → ℕ}
    (hN : Tendsto N l atTop) (hN0 : ∀ i, N i ≠ 0) {τ : ∀ i, Fin (N i) → ℤˣ}
    {spin : ∀ i, S i → Fin (N i) → ℤˣ} (hspin : ∀ i s, overlap[N i, τ i, spin i s] ^ 2 < 1)
    {m : ℝ} (hm : m ^ 2 < 1) {α : ℝ} (hα : Tendsto (fun i => ((M i + 2 : ℕ) : ℝ) / N i) l (𝓝 α))
    (hH : ∀ i s, Measurable fun z => H i z s) {u u' u'' : Θ → ℝ → ℝ} (hum : Measurable (uncurry u))
    (hu : ∀ t x, HasDerivAt (u t) (u' t x) x) (hu' : ∀ t x, HasDerivAt (u' t) (u'' t x) x)
    (hu''c : ∀ t, Continuous (u'' t)) {B D₁ D₂ D₃ : ℝ} (huB : ∀ t x, |u t x| ≤ B)
    (hu'b : ∀ t x, |u' t x| ≤ D₁) (hu''b : ∀ t x, |u'' t x| ≤ D₂)
    (hxu' : ∀ t x, |x * u' t x| ≤ D₃)
    (hconc : Tendsto (fun i => ∫ ω, ∫ s, (overlap[N i, τ i, spin i s] - m) ^ 2
      ∂typedGibbs[u, Prod.fst, teacherField[N i, τ i, spin i], H i, ω]
      ∂((Measure.pi fun _ : Fin (M i) => typedPatternLaw[ν, N i]).prod (Q i))) l (𝓝 0))
    {Λ : ι → ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}
    {Λ' : ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}
    {Λo : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ i, (Λ i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
      ((Measure.pi fun _ : Fin (M i + 2) => typedPatternLaw[ν, N i]).prod (Q i)).bind fun ω =>
        (Measure.infinitePi fun _ : ℕ =>
          typedGibbs[u, Prod.fst, teacherField[N i, τ i, spin i], H i, ω]).map fun σ =>
            typedArray[N i, (fun s s' => overlap[N i, spin i s, spin i s']), Prod.fst,
              teacherField[N i, τ i, spin i], u', u'', ω.1, σ])
    (hΛo : ∀ i, (Λo i : Measure (ℕ → ℕ → ℝ)) =
      (((Measure.pi fun _ : Fin (M i) => typedPatternLaw[ν, N i]).prod (Q i)).bind fun ω =>
        Measure.infinitePi fun _ : ℕ =>
          typedGibbs[u, Prod.fst, teacherField[N i, τ i, spin i], H i, ω]).map
            fun σ k k' => overlap[N i, spin i (σ k), spin i (σ k')])
    (hlim : Tendsto Λ l (𝓝 Λ')) (hlimo : Tendsto Λo l (𝓝 Γ))
    (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ))) :
    (Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))).map (fun X k k' => (X.1 k k').1) = Γ ∧
      ∃ (a : ℝ → ℝ) (c : ℝ), Monotone a ∧ (∀ x, 0 ≤ a x ∧ a x ≤ α * D₁ ^ 2 / (1 - m ^ 2)) ∧
        c = ∫ R, R 0 1 * a (R 0 1) ∂(Γ : Measure (ℕ → ℕ → ℝ)) - a 1 +
          m ^ 2 * (a 1 - ∫ R, a (R 0 1) ∂(Γ : Measure (ℕ → ℕ → ℝ))) ∧
        ∀ᵐ X ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))), ∀ k,
          (∀ k', k ≠ k' → (X.1 k k').2 / (1 - m ^ 2) = a (X.1 k k').1) ∧
            (X.1 k k).2 / (1 - m ^ 2) = a 1 ∧ X.2 k = c := by
  have hd : 0 < 1 - m ^ 2 := sub_pos.2 hm
  have hg (i : ι) := isTypedGaussianField_residualField (hN0 i) (τ i) ν (spin i)
  have hprob (i) (ω : (Fin (M i) → Θ × (Fin (N i) → ℝ)) × Ω i) : IsProbabilityMeasure
      typedGibbs[u, Prod.fst, teacherField[N i, τ i, spin i], H i, ω] :=
    isProbabilityMeasure_tilted .of_finite
  -- the overlap with the teacher converges along the samples
  have hτ (k : ℕ) : Tendsto (fun x : Σ i, ℕ → S i => overlap[N x.1, τ x.1, spin x.1 (x.2 k)])
      (asymptoticallyLikely l fun i =>
        ((Measure.pi fun _ : Fin (M i) => typedPatternLaw[ν, N i]).prod (Q i)).bind fun ω =>
          Measure.infinitePi fun _ : ℕ =>
            typedGibbs[u, Prod.fst, teacherField[N i, τ i, spin i], H i, ω]) (𝓝 m) :=
    tendsto_asymptoticallyLikely_eval_of_tendsto_integral_sq_sub
      (fun i => measurable_typedGibbs (I := Fin (M i)) hum (hg i).measurable_type
        (hg i).measurable_field (hH i))
      (D := fun i s => overlap[N i, τ i, spin i s]) (fun i => measurable_of_countable _) (K := 1)
      (fun i s => abs_inv_mul_units_dotProduct_le_one (by simp) _ _) hconc k
  obtain ⟨e, he⟩ : ∃ e : ℝ ≃o ℝ, ∀ r, e r = (r - m ^ 2) / (1 - m ^ 2) :=
    ⟨(OrderIso.addRight (-m ^ 2)).trans (OrderIso.mulRight₀ (1 - m ^ 2)⁻¹ (inv_pos.2 hd)),
      fun r => by simp [div_eq_mul_inv, sub_eq_add_neg]⟩
  obtain ⟨hR, a, c, ha, hab, hca, haΛ⟩ := ae_restored_covariance_of_tendsto_sub
    (R := fun i s s' => overlap[N i, spin i s, spin i s'])
    (g := fun i => teacherField[N i, τ i, spin i]) hg
    (.of_forall fun i s => residual_covariance_self (hN0 i) (hspin i s) (spin i s)) hN hα hH hum hu
    hu' hu''c huB hu'b hu''b hxu' e (by rw [he, div_self hd.ne']) (fun k k' => by
      simp only [he]
      exact tendsto_residual_covariance_sub hm (C := 1) (.of_forall fun x =>
        abs_inv_mul_units_dotProduct_le_one (by simp) _ _) (hτ k) (hτ k')) hΛ hΛo hlim hlimo hΓ
  refine ⟨hR, fun r => a r / (1 - m ^ 2), c, fun x y hxy => div_le_div_of_nonneg_right (ha hxy)
    hd.le, fun x => ⟨div_nonneg (hab x).1 hd.le, div_le_div_of_nonneg_right (hab x).2 hd.le⟩,
    correction_eq_of_add_eq hΓ hm ha hab (by simpa only [he] using hca),
    haΛ.mono fun X hX k => ⟨fun k' hk => by rw [(hX k).1 k' hk], by rw [(hX k).2.1], (hX k).2.2⟩⟩

/-- **The limits of the covariances and of the corrections along an ultrafilter.** In the setting
of `ae_restored_covariance_of_teacher` the laws of the arrays of the overlaps `R` and of the
covariances `B / (1 - m²)` in the systems with `M i + 2` patterns converge along every ultrafilter.
In the limit `R` has the law `Γ` and `B / (1 - m²)` is a nondecreasing function `a` of `R`. The
corrections converge in mean square to `c = ∫ R₁₂ a(R₁₂) dΓ - a(1) + m² (a(1) - ∫ a(R₁₂) dΓ)`. -/
theorem exists_restored_covariance_of_teacher {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ}
    [IsProbabilityMeasure ν] {ι : Type*} {U : Ultrafilter ι}
    {S Ω : ι → Type} [∀ i, Finite (S i)] [∀ i, Nonempty (S i)] [∀ i, MeasurableSpace (S i)]
    [∀ i, DiscreteMeasurableSpace (S i)] [∀ i, MeasurableSpace (Ω i)] {Q : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (Q i)] {H : ∀ i, Ω i → S i → ℝ} {N M : ι → ℕ}
    (hN : Tendsto N U atTop) (hN0 : ∀ i, N i ≠ 0) {τ : ∀ i, Fin (N i) → ℤˣ}
    {spin : ∀ i, S i → Fin (N i) → ℤˣ} (hspin : ∀ i s, overlap[N i, τ i, spin i s] ^ 2 < 1)
    {m : ℝ} (hm : m ^ 2 < 1) {α r : ℝ} (hMN : ∀ i, ((M i + 2 : ℕ) : ℝ) / N i ≤ r)
    (hα : Tendsto (fun i => ((M i + 2 : ℕ) : ℝ) / N i) U (𝓝 α))
    (hH : ∀ i s, Measurable fun z => H i z s) {u u' u'' : Θ → ℝ → ℝ} (hum : Measurable (uncurry u))
    (hu : ∀ t x, HasDerivAt (u t) (u' t x) x) (hu' : ∀ t x, HasDerivAt (u' t) (u'' t x) x)
    (hu''c : ∀ t, Continuous (u'' t)) {B D₁ D₂ D₃ : ℝ} (huB : ∀ t x, |u t x| ≤ B)
    (hu'b : ∀ t x, |u' t x| ≤ D₁) (hu''b : ∀ t x, |u'' t x| ≤ D₂)
    (hxu' : ∀ t x, |x * u' t x| ≤ D₃)
    (hconc : Tendsto (fun i => ∫ ω, ∫ s, (overlap[N i, τ i, spin i s] - m) ^ 2
      ∂typedGibbs[u, Prod.fst, teacherField[N i, τ i, spin i], H i, ω]
      ∂((Measure.pi fun _ : Fin (M i) => typedPatternLaw[ν, N i]).prod (Q i))) U (𝓝 0))
    {Λo : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛo : ∀ i, (Λo i : Measure (ℕ → ℕ → ℝ)) =
      (((Measure.pi fun _ : Fin (M i) => typedPatternLaw[ν, N i]).prod (Q i)).bind fun ω =>
        Measure.infinitePi fun _ : ℕ =>
          typedGibbs[u, Prod.fst, teacherField[N i, τ i, spin i], H i, ω]).map
            fun σ k k' => overlap[N i, spin i (σ k), spin i (σ k')])
    (hlimo : Tendsto Λo U (𝓝 Γ))
    (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ))) :
    ∃ (Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)) (Λ' : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ))
      (a : ℝ → ℝ) (c : ℝ),
      (∀ i, (Λ i : Measure (ℕ → ℕ → ℝ × ℝ)) =
        ((Measure.pi fun _ : Fin (M i + 2) => typedPatternLaw[ν, N i]).prod (Q i)).bind fun ω =>
          (Measure.infinitePi fun _ : ℕ =>
            typedGibbs[u, Prod.fst, teacherField[N i, τ i, spin i], H i, ω]).map fun σ k k' =>
              (overlap[N i, spin i (σ k), spin i (σ k')],
                ((fun b => u' (ω.1 b).1 (teacherField[N i, τ i, spin i] (σ k) (ω.1 b))) ⬝ᵥ
                  fun b => u' (ω.1 b).1 (teacherField[N i, τ i, spin i] (σ k') (ω.1 b))) /
                    (N i * (1 - m ^ 2)))) ∧
      Tendsto Λ U (𝓝 Λ') ∧
      (Λ' : Measure (ℕ → ℕ → ℝ × ℝ)).map (fun X k k' => (X k k').1) = Γ ∧
      Monotone a ∧ (∀ x, 0 ≤ a x ∧ a x ≤ α * D₁ ^ 2 / (1 - m ^ 2)) ∧
      c = ∫ R, R 0 1 * a (R 0 1) ∂(Γ : Measure (ℕ → ℕ → ℝ)) - a 1 +
          m ^ 2 * (a 1 - ∫ R, a (R 0 1) ∂(Γ : Measure (ℕ → ℕ → ℝ))) ∧
      (∀ᵐ X ∂(Λ' : Measure (ℕ → ℕ → ℝ × ℝ)), ∀ k,
        (∀ k', k ≠ k' → (X k k').2 = a (X k k').1) ∧ (X k k).2 = a 1) ∧
      Tendsto (fun i => ∫ ω, ∫ s, ((N i : ℝ)⁻¹ * ∑ b, (u'' (ω.1 b).1
          (teacherField[N i, τ i, spin i] s (ω.1 b)) - teacherField[N i, τ i, spin i] s (ω.1 b) *
            u' (ω.1 b).1 (teacherField[N i, τ i, spin i] s (ω.1 b))) - c) ^ 2
        ∂typedGibbs[u, Prod.fst, teacherField[N i, τ i, spin i], H i, ω]
        ∂((Measure.pi fun _ : Fin (M i + 2) => typedPatternLaw[ν, N i]).prod (Q i))) U (𝓝 0) := by
  have hg (i : ι) := isTypedGaussianField_residualField (hN0 i) (τ i) ν (spin i)
  have hu'm := (stronglyMeasurable_uncurry_of_hasDerivAt hum.stronglyMeasurable hu).measurable
  have hu''m := (stronglyMeasurable_uncurry_of_hasDerivAt hu'm.stronglyMeasurable hu').measurable
  have hθm (i) := (hg i).measurable_type
  have hgm (i) := (hg i).measurable_field
  have hb (t x) : |u'' t x - x * u' t x| ≤ D₂ + D₃ :=
    (abs_sub _ _).trans (add_le_add (hu''b t x) (hxu' t x))
  obtain ⟨Λ, Λ', hΛ, hlim⟩ := exists_tendsto_ultrafilter_typedArray (Q := Q)
    (κ := fun i => typedPatternLaw[ν, N i]) U hθm hgm hH
    (q := fun i s s' => overlap[N i, spin i s, spin i s'])
    (fun i s s' => abs_inv_mul_units_dotProduct_le_one (by simp) _ _) hMN hum hu'm hu''m hu'b hb
  obtain ⟨hR, a, c, ha, hab, hc, haΛ⟩ := ae_restored_covariance_of_teacher hN hN0 hspin hm hα hH hum
    hu hu' hu''c huB hu'b hu''b hxu' hconc hΛ hΛo hlim hlimo hΓ
  have hΨ : Continuous fun (X : (ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ)) (k k' : ℕ) =>
      ((X.1 k k').1, (X.1 k k').2 / (1 - m ^ 2)) := by fun_prop
  refine ⟨fun i => (Λ i).map _, Λ'.map _, a, c, fun i => ?_,
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hΨ, ?_, ha, hab,
    hc, ?_, tendsto_integral_typedCorrection_sub_sq
      (q := fun i s s' => overlap[N i, spin i s, spin i s']) hθm hgm hH hMN hum hu'm hu''m hb hΛ
      hlim (haΛ.mono fun X hX => (hX 0).2.2)⟩
  · rw [ProbabilityMeasure.toMeasure_map, hΛ i]
    exact map_typedArray_div (N := N) (M := fun i => M i + 2) (Q := Q)
      (κ := fun i => typedPatternLaw[ν, N i]) (q := fun i s s' => overlap[N i, spin i s, spin i s'])
      hθm hgm hH hum hu'm hu''m (1 - m ^ 2) i
  · rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (by fun_prop) hΨ.measurable]
    exact hR
  · have ham := ha.measurable
    rw [ProbabilityMeasure.toMeasure_map]
    refine (ae_map_iff hΨ.measurable.aemeasurable ?_).2 (haΛ.mono fun X hX k =>
      ⟨fun k' hk => (hX k).1 k' hk, (hX k).2.1⟩)
    simp only [Set.ofPred_forall, Set.ofPred_and]
    exact .iInter fun k => .inter (.iInter fun k' => .iInter fun _ =>
      measurableSet_eq_fun (by fun_prop) (by fun_prop)) (measurableSet_eq_fun (by fun_prop)
        measurable_const)

end SpinGlasses

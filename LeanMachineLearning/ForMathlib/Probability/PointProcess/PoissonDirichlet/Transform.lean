/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProdMapWithDensity
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Transformations of the Poisson–Dirichlet intensity

The power-law intensity is homogeneous under positive dilations. This gives the law of a marked
Poisson process after every point `u` with mark `t` is replaced by the point `u * X t` with the new
mark `Φ t` (Theorem 2.6).

## Main statements

* `ProbabilityTheory.identDistrib_poissonDirichlet_mark_map`: the law of the transformed process for
  an arbitrary s-finite mark law `τ`, without a condition on the moments of `X`. The new mark law is
  the image under `Φ` of the measure with density `X ^ ζ` with respect to `τ`.
* `ProbabilityTheory.identDistrib_poissonDirichlet_marked_transform`: the form of the book, where
  `E X ^ ζ < ∞` and the new mark law is normalized to a probability measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- Multiplying all points of the `ζ`-Poisson intensity by a positive constant multiplies
its mass by the `ζ`-th power of that constant. -/
theorem zetaPoissonMeasure_map_mul {ζ c : ℝ} (hζ : 0 < ζ) (hc : 0 < c) :
    (zetaPoissonMeasure ζ).map (fun u => u * c) =
      ENNReal.ofReal (c ^ ζ) • zetaPoissonMeasure ζ := by
  have hc0 : c ≠ 0 := ne_of_gt hc
  let d : ℝ → ℝ≥0∞ := fun u =>
    if 0 < u then ENNReal.ofReal (ζ * u ^ (-1 - ζ)) else 0
  have hd : Measurable d :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).ite measurableSet_Ioi measurable_const
  have hdi : ∀ u : ℝ, d (u * c⁻¹) * ENNReal.ofReal c⁻¹ =
      ENNReal.ofReal (c ^ ζ) * d u := by
    intro u
    by_cases hu : 0 < u
    · have hui : 0 < u * c⁻¹ := mul_pos hu (inv_pos.mpr hc)
      simp only [d, ite_eq_left hui, ite_eq_left hu]
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ ζ * (u * c⁻¹) ^ (-1 - ζ)),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ c ^ ζ)]
      congr 1
      rw [Real.mul_rpow hu.le (inv_pos.mpr hc).le]
      have hp : (c⁻¹) ^ (-1 - ζ) * c⁻¹ = c ^ ζ := by
        calc
          _ = (c⁻¹) ^ (-ζ) := by
            conv_lhs => rhs; rw [← Real.rpow_one (c⁻¹)]
            rw [← Real.rpow_add (inv_pos.mpr hc)]
            congr 1
            ring
          _ = c ^ ζ := by
            rw [Real.inv_rpow hc.le, ← Real.rpow_neg hc.le]
            congr 1
            ring
      calc
        _ = ζ * u ^ (-1 - ζ) * ((c⁻¹) ^ (-1 - ζ) * c⁻¹) := by ring
        _ = _ := by rw [hp]; ring
    · have hui : ¬ 0 < u * c⁻¹ := not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg
        (le_of_not_gt hu) (inv_pos.mpr hc).le)
      simp [d, hu, hui]
  ext A hA
  have hmeas : Measurable fun u : ℝ => u * c := by fun_prop
  rw [Measure.map_apply hmeas hA, smul_apply, zetaPoissonMeasure,
    withDensity_apply _ (hA.preimage hmeas), withDensity_apply _ hA]
  have heq : ∀ u : ℝ, (A.preimage (fun v => v * c)).indicator d u =
      A.indicator (fun v => d (v * c⁻¹)) (u * c) := by
    intro u
    have hi : u * c * c⁻¹ = u := by field_simp
    by_cases h : u * c ∈ A <;> simp [indicator, h, hi]
  have hmap := Real.map_volume_mul_right hc0
  have hf : Measurable (A.indicator (fun v => d (v * c⁻¹))) :=
    (hd.comp (by fun_prop)).indicator hA
  have hchange : (∫⁻ u, (A.preimage (fun v => v * c)).indicator d u ∂volume) =
      ∫⁻ v, A.indicator (fun w => d (w * c⁻¹)) v
        ∂(Measure.map (fun u : ℝ => u * c) volume) := by
    rw [lintegral_map hf hmeas]
    exact lintegral_congr heq
  rw [← lintegral_indicator (hA.preimage hmeas), ← lintegral_indicator hA]
  change (∫⁻ u, (A.preimage (fun v => v * c)).indicator d u ∂volume) =
    ENNReal.ofReal (c ^ ζ) * ∫⁻ u, A.indicator d u ∂volume
  rw [hchange, hmap, lintegral_smul_measure]
  simp only [abs_inv, abs_of_pos hc]
  change ENNReal.ofReal c⁻¹ * (∫⁻ u, A.indicator (fun v => d (v * c⁻¹)) u ∂volume) = _
  rw [← lintegral_const_mul _ (hd.indicator hA), ← lintegral_const_mul _ hf]
  apply lintegral_congr
  intro u
  by_cases hu : u ∈ A
  · simp only [indicator_of_mem hu]
    rw [mul_comm]
    exact hdi u
  · simp [indicator_of_notMem hu]

/-- The ζ-power size bias of a pair of marks `(X,Y)`, normalized to a probability
measure on the mark space. The normalizing constant is required to be positive and finite. -/
noncomputable def poissonMarkTilt {S : Type*} [MeasurableSpace S] (ζ : ℝ)
    (ν : Measure (ℝ × S)) : Measure S :=
  (∫⁻ p, ENNReal.ofReal p.1 ^ ζ ∂ν)⁻¹ •
    ((ν.withDensity fun p => ENNReal.ofReal p.1 ^ ζ).map Prod.snd)

/-- The normalized ζ-power tilt is a probability measure. -/
theorem poissonMarkTilt_isProbability {S : Type*} [MeasurableSpace S]
    {ζ : ℝ} {ν : Measure (ℝ × S)}
    (hpos : 0 < ∫⁻ p, ENNReal.ofReal p.1 ^ ζ ∂ν)
    (hfin : ∫⁻ p, ENNReal.ofReal p.1 ^ ζ ∂ν < ∞) :
    IsProbabilityMeasure (poissonMarkTilt ζ ν) := by
  constructor
  simp only [poissonMarkTilt]
  rw [smul_apply, Measure.map_apply (by fun_prop : Measurable (Prod.snd : ℝ × S → S))
    MeasurableSet.univ, Set.preimage_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hne : (∫⁻ p, ENNReal.ofReal p.1 ^ ζ ∂ν) ≠ ∞ := hfin.ne
  exact ENNReal.inv_mul_cancel hpos.ne' hne

/-- The map `(u, t) ↦ (u * X t, Φ t)` sends the intensity of independently marked points to the
product of the power-law intensity with the image under `Φ` of the measure with density `X ^ ζ` with
respect to the mark law. The mark law is not normalized, so the `ζ`-moment of `X` may be zero or
infinite. -/
theorem zetaPoissonMeasure_prod_map_mul {T S : Type*} [MeasurableSpace T] [MeasurableSpace S]
    {ζ : ℝ} (hζ : 0 < ζ) (τ : Measure T) [SFinite τ] {X : T → ℝ} (hX : Measurable X)
    (hpos : ∀ᵐ t ∂τ, 0 < X t) {Φ : T → S} (hΦ : Measurable Φ) :
    ((zetaPoissonMeasure ζ).prod τ).map (fun p => (p.1 * X p.2, Φ p.2)) =
      (zetaPoissonMeasure ζ).prod ((τ.withDensity fun t => ENNReal.ofReal (X t) ^ ζ).map Φ) :=
  Measure.prod_map_eq_prod_map_withDensity _ τ (a := fun p => p.1 * X p.2) (by fun_prop)
    (by fun_prop) (hpos.mono fun t ht => by
      rw [zetaPoissonMeasure_map_mul hζ ht, ENNReal.ofReal_rpow_of_pos ht]) hΦ

/-- The `ζ`-moment of an almost surely positive random variable is positive, for every real `ζ` and
every nonzero measure. -/
theorem lintegral_ofReal_rpow_pos {T : Type*} [MeasurableSpace T] {τ : Measure T} [NeZero τ]
    {X : T → ℝ} (hX : AEMeasurable X τ) (hpos : ∀ᵐ t ∂τ, 0 < X t) (ζ : ℝ) :
    0 < ∫⁻ t, ENNReal.ofReal (X t) ^ ζ ∂τ := by
  refine pos_iff_ne_zero.2 fun h => ?_
  rw [lintegral_eq_zero_iff' (hX.ennreal_ofReal.pow_const ζ)] at h
  obtain ⟨t, h1, h2⟩ := (h.and hpos).exists
  exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 h2) ENNReal.ofReal_ne_top).ne' h1

/-- The product intensity after transformation, expressed using the probability-valued
size-biased mark law. This is the identification of the intensity in Theorem 2.6. -/
theorem zetaPoissonMeasure_prod_map_mul_normalized {S : Type*} [MeasurableSpace S]
    {ζ : ℝ} (hζ : 0 < ζ) (ν : Measure (ℝ × S)) [SFinite ν]
    (hν : ∀ᵐ p ∂ν, 0 < p.1)
    (hfin : ∫⁻ p, ENNReal.ofReal p.1 ^ ζ ∂ν < ∞) :
    ((zetaPoissonMeasure ζ).prod ν).map
        (fun p : ℝ × (ℝ × S) => (p.1 * p.2.1, p.2.2)) =
      ((∫⁻ p, ENNReal.ofReal p.1 ^ ζ ∂ν) • zetaPoissonMeasure ζ).prod
        (poissonMarkTilt ζ ν) := by
  rcases eq_zero_or_neZero ν with rfl | _
  · simp
  have hpos := lintegral_ofReal_rpow_pos measurable_fst.aemeasurable hν ζ
  have : IsProbabilityMeasure (poissonMarkTilt ζ ν) :=
    poissonMarkTilt_isProbability hpos hfin
  rw [zetaPoissonMeasure_prod_map_mul hζ ν measurable_fst hν measurable_snd,
    Measure.prod_smul_left]
  simp only [poissonMarkTilt]
  rw [Measure.prod_smul_right, smul_smul, ENNReal.mul_inv_cancel hpos.ne' hfin.ne, one_smul]

/-- **Theorem 2.6 for a general mark map.** Let a Poisson process on `ℝ × T` have the intensity
`μ_ζ ⊗ τ`, and let `X > 0` almost everywhere. The process of the points `(u * X t, Φ t)` has the
law, as a random measure, of every Poisson process with intensity `μ_ζ ⊗ Φ_*(X ^ ζ τ)`. The mark law
`τ` is any s-finite measure, and there is no condition on the moments of `X`. -/
theorem identDistrib_poissonDirichlet_mark_map {ι ι' Ω Ω' T S : Type*} [Countable ι]
    [Countable ι'] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace T] [MeasurableSpace S]
    {P : Measure Ω} {Q : Measure Ω'} {ζ : ℝ} (hζ : 0 < ζ) (τ : Measure T) [SFinite τ]
    {X : T → ℝ} (hX : Measurable X) (hpos : ∀ᵐ t ∂τ, 0 < X t) {Φ : T → S} (hΦ : Measurable Φ)
    {ν : ι → Measure (ℝ × T)} [∀ n, IsProbabilityMeasure (ν n)] {r : ι → ℝ≥0}
    {B : ι → Ω → ℕ × (ℕ → ℝ × T)} (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    (hμ : (zetaPoissonMeasure ζ).prod τ = Measure.sum fun n => (r n : ℝ≥0∞) • ν n)
    {ν' : ι' → Measure (ℝ × S)} [∀ n, IsProbabilityMeasure (ν' n)] {r' : ι' → ℝ≥0}
    {B' : ι' → Ω' → ℕ × (ℕ → ℝ × S)} (hB' : iIndepFun B' Q)
    (hlaw' : ∀ n, HasLaw (B' n) (Po(r' n).prod (Measure.infinitePi fun _ : ℕ => ν' n)) Q)
    (hμ' : (zetaPoissonMeasure ζ).prod ((τ.withDensity fun t => ENNReal.ofReal (X t) ^ ζ).map Φ) =
      Measure.sum fun n => (r' n : ℝ≥0∞) • ν' n) :
    IdentDistrib
      (fun ω => (poissonCountingMeasure (fun n => (B n ω).1) (fun n l => (B n ω).2 l)).map
        fun p : ℝ × T => (p.1 * X p.2, Φ p.2))
      (fun ω => poissonCountingMeasure (fun n => (B' n ω).1) (fun n l => (B' n ω).2 l)) P Q :=
  identDistrib_map_poissonCountingMeasure hB hlaw hB' hlaw' (by fun_prop)
    (by rw [← hμ, zetaPoissonMeasure_prod_map_mul hζ τ hX hpos hΦ, hμ'])

/-- **Theorem 2.6 (Panchenko), equality in law.** Let `μ_ζ ⊗ τ` be the intensity of a Poisson
process of points `(u, (x, y))` with positive marks `x` of finite ζ-moment `m = E X^ζ`.
Then the transformed process `(u, (x, y)) ↦ (u x, y)` has the same law, as a random measure, as
the process with intensity `μ_ζ ⊗ ν_ζ` whose points are scaled by `c = m^{1/ζ}`, where `ν_ζ` is the
size-biased mark law `poissonMarkTilt ζ τ`. The two processes may be built from different block
decompositions (this is where the Equivalence Theorem 2.4 is used). -/
theorem identDistrib_poissonDirichlet_marked_transform {ι ι' Ω Ω' S : Type*} [Countable ι]
    [Countable ι'] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace S]
    {P : Measure Ω} {Q : Measure Ω'}
    {ζ : ℝ} (hζ : 0 < ζ) (τ : Measure (ℝ × S)) [IsProbabilityMeasure τ]
    (hτ : ∀ᵐ p ∂τ, 0 < p.1)
    (hfin : ∫⁻ p, ENNReal.ofReal p.1 ^ ζ ∂τ < ∞)
    (ν : ι → Measure (ℝ × (ℝ × S))) [∀ n, IsProbabilityMeasure (ν n)] (r : ι → ℝ≥0)
    {B : ι → Ω → ℕ × (ℕ → ℝ × (ℝ × S))} (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    (hμ : (zetaPoissonMeasure ζ).prod τ = Measure.sum fun n => (r n : ℝ≥0∞) • ν n)
    (ν' : ι' → Measure (ℝ × S)) [∀ n, IsProbabilityMeasure (ν' n)] (r' : ι' → ℝ≥0)
    {B' : ι' → Ω' → ℕ × (ℕ → ℝ × S)} (hB' : iIndepFun B' Q)
    (hlaw' : ∀ n, HasLaw (B' n) (Po(r' n).prod (Measure.infinitePi fun _ : ℕ => ν' n)) Q)
    (hμ' : (zetaPoissonMeasure ζ).prod (poissonMarkTilt ζ τ) =
      Measure.sum fun n => (r' n : ℝ≥0∞) • ν' n) :
    IdentDistrib
      (fun ω => (poissonCountingMeasure (fun n => (B n ω).1)
        (fun n l => (B n ω).2 l)).map (fun p : ℝ × (ℝ × S) => (p.1 * p.2.1, p.2.2)))
      (fun ω => (poissonCountingMeasure (fun n => (B' n ω).1)
        (fun n l => (B' n ω).2 l)).map
          (fun p : ℝ × S => (p.1 * (∫⁻ q, ENNReal.ofReal q.1 ^ ζ ∂τ).toReal ^ ζ⁻¹, p.2)))
      P Q := by
  have hpos := lintegral_ofReal_rpow_pos measurable_fst.aemeasurable hτ ζ
  set m : ℝ≥0∞ := ∫⁻ q, ENNReal.ofReal q.1 ^ ζ ∂τ
  have hmpos : 0 < m.toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hcpos : 0 < m.toReal ^ ζ⁻¹ := Real.rpow_pos_of_pos hmpos _
  have hG : Measurable (fun p : ℝ × S => (p.1 * m.toReal ^ ζ⁻¹, p.2)) := by fun_prop
  have : ∀ n, IsProbabilityMeasure ((ν' n).map
      (fun p : ℝ × S => (p.1 * m.toReal ^ ζ⁻¹, p.2))) := fun _ => inferInstance
  have : IsProbabilityMeasure (poissonMarkTilt ζ τ) := poissonMarkTilt_isProbability hpos hfin
  obtain ⟨hC, hClaw⟩ := poissonBlocks_map hB' hlaw' hG
  simp only [poissonCountingMeasure_map _ _ hG]
  refine identDistrib_map_poissonCountingMeasure hB hlaw hC hClaw (by fun_prop) ?_
  rw [← hμ, zetaPoissonMeasure_prod_map_mul_normalized hζ τ hτ hfin,
    ← poissonIntensity_map ν' r' hG, ← hμ',
    show (fun p : ℝ × S => (p.1 * m.toReal ^ ζ⁻¹, p.2)) =
      Prod.map (fun u : ℝ => u * m.toReal ^ ζ⁻¹) id from rfl,
    ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id,
    zetaPoissonMeasure_map_mul hζ hcpos, Real.rpow_inv_rpow hmpos.le hζ.ne',
    ENNReal.ofReal_toReal hfin.ne]

end ProbabilityTheory

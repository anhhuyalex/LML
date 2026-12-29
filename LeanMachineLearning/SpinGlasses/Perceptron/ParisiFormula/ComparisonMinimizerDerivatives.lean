/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.DerivSign
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.InfinitePiUpdate
import LeanMachineLearning.ForMathlib.Probability.Kernel.MeasurableLogIntegralExp
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CascadeEnrichedDerivatives
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.GhirlandaGuerraAtMinimizers
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CascadeGhirlandaGuerra
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy

/-!
# First-order conditions at the minimizers of the comparison functional

Let `x = (t, h, v)` minimize `cascadeComparisonFunctional` on the comparison box. This file shows
that the minimizer is not on the faces `t = 0` and `h_r = H` of the box, and writes the signs of the
derivatives in `h` and in `t` in terms of the Gibbs measure at `x`. These are the steps at a fixed
number `N` of spins in the proof of Proposition 5.1 of OpenAI (2026). The limit `N → ∞` is in
`ContactPointUpperBound.lean`.

## Main results

* `SpinGlasses.exists_fieldCap_of_isMinOn`: for a large enough bound `H` for the field, `0 < t` and
  `h_r < H` at every minimizer.
* `SpinGlasses.hasDerivWithinAt_cascadeComparisonFunctional_h`,
  `SpinGlasses.sum_mul_le_integral_overlap_of_isMinOn`: the derivative of the functional in the
  direction of a monotone change of `h`, and the inequality (5.7) at a minimizer.
* `SpinGlasses.integral_enrichedLogPartition_succ_sub_eq_freshPattern`: the one-pattern increment
  in the time derivative (5.8) is the mean log Gibbs average of one fresh pattern.
* `SpinGlasses.hasDerivAt_cascadeComparisonFunctional_t`,
  `SpinGlasses.le_freshPattern_of_isMinOn_t`: the derivative of the functional in `t`, and the
  inequality (5.8) at a minimizer.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 5, Lemmas 5.3 and 5.4,
  (5.7), (5.8), (5.11).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function Filter Topology Set
open scoped Matrix NNReal ENNReal

namespace SpinGlasses

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ρ : Measure 𝒳} [IsProbabilityMeasure ρ]

section FreshPatternIncrement

/-- **One more pattern, at a fixed disorder.** The pattern `n` adds to the log-partition function
the logarithm of the Gibbs average of its Boltzmann factor. -/
theorem enrichedLogPartition_succ_sub {𝒳 : Type*} {r N : ℕ} {V : Type*} [DecidableEq V]
    {L : Finset (Fin r → V)} [Nonempty L] [MeasurableSpace ((Fin N → ℤˣ) × L)]
    [MeasurableSingletonClass ((Fin N → ℤˣ) × L)] (f : (Fin N → ℤˣ) → 𝒳 → ℝ)
    (w : (Fin N → ℤˣ) × L → ℝ)
    (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ) (n : ℕ)
    (ω : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → 𝒳)) :
    enrichedLogPartition f w h b u (n + 1) ω - enrichedLogPartition f w h b u n ω =
      Real.log (∫ x, Real.exp (f x.1 (ω.2 n)) ∂enrichedGibbs[N, f, w, h, b, u, n, ω]) := by
  refine sub_eq_of_eq_add' (Eq.trans (congrArg Real.log (Finset.sum_congr rfl fun x _ =>
    congrArg Real.exp ?_)) (log_sum_exp_add_eq_log_sum_exp_add_log_integral_exp
      (fun x : (Fin N → ℤˣ) × L => enrichedBaseEnergy w h b u ω.1 x + ∑ j ∈ range n, f x.1 (ω.2 j))
      fun x => f x.1 (ω.2 n)))
  rw [Finset.sum_range_succ, add_assoc]

/-- **The one-pattern increment in (5.8) is the mean free energy of one fresh pattern.** Adding the
`n`-th pattern to `enrichedLogPartition` shifts it by `log ⟨exp f(σ, z)⟩`, where `z` is
an independent pattern with the same law, because the Gibbs measure depends only on the
first `n` patterns. -/
theorem integral_enrichedLogPartition_succ_sub_eq_freshPattern {r N : ℕ} {V : Type*}
    [DecidableEq V] {L : Finset (Fin r → V)} [Nonempty L]
    [MeasurableSpace ((Fin N → ℤˣ) × L)] [MeasurableSingletonClass ((Fin N → ℤˣ) × L)]
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    (w : (Fin N → ℤˣ) × L → ℝ) (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ) (n : ℕ) :
    ∫ ω, (enrichedLogPartition f w h b u (n + 1) ω -
        enrichedLogPartition f w h b u n ω) ∂enrichedLaw[N, L, ρ] =
      ∫ ω, ∫ z, Real.log (∫ x, Real.exp (f x.1 z)
          ∂enrichedGibbs[N, f, w, h, b, u, n, ω]) ∂ρ ∂enrichedLaw[N, L, ρ] := by
  simp only [enrichedLogPartition_succ_sub]
  let Φ : (FieldDisorder N L × JointPerturbDisorder N L) → (ℕ → 𝒳) → 𝒳 → ℝ :=
    fun ωd y z => Real.log (∫ x, Real.exp (f x.1 z)
      ∂enrichedGibbs[N, f, w, h, b, u, n, (ωd, y)])
  have hG : Measurable fun ω : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → 𝒳) =>
      enrichedGibbs[N, f, w, h, b, u, n, ω] :=
    (measurable_enrichedGibbs_uncurry (Ω := Unit) (w := fun _ => w)
      hf (fun _ => measurable_const) h b u).comp
        (f := fun ω => ((), (n, ω))) (by fun_prop)
  have hu : Measurable (uncurry fun (x : (Fin N → ℤˣ) × L) y => f x.1 y) :=
    measurable_from_prod_countable_right fun x => hf x.1
  have hb (ω : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → 𝒳)) (z : 𝒳) :
      |Φ ω.1 ω.2 z| ≤ C :=
    abs_log_integral_exp_le_of_ae_abs_le (measurable_of_finite _).aemeasurable
      (ae_of_all _ fun x => hC x.1 z)
  have hmeas_L := (measurable_log_integral_exp_of_measurable_measure hG hu).comp
    (measurable_id.prodMk ((measurable_pi_apply n).comp measurable_snd))
  have hL : Integrable (fun ω : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → 𝒳) =>
      Φ ω.1 ω.2 (ω.2 n)) enrichedLaw[N, L, ρ] :=
    integrable_of_measurable_bound hmeas_L fun ω => hb ω (ω.2 n)
  have hR : Integrable (fun ω : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → 𝒳) =>
      ∫ z, Φ ω.1 ω.2 z ∂ρ) enrichedLaw[N, L, ρ] :=
    integrable_of_measurable_bound (measurable_integral_log_integral_exp hG hu ρ) (M := (C : ℝ))
      fun ω => abs_integral_log_integral_exp_le hu _ (fun x => hC x.1) ρ
  have hupd : ∀ ωd y s z, Φ ωd (update y n s) z = Φ ωd y z := fun ωd y s z => by
    have hsum : ∀ x : (Fin N → ℤˣ) × L,
        ∑ j ∈ range n, f x.1 (update y n s j) =
          ∑ j ∈ range n, f x.1 (y j) := fun x =>
      Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.mem_range.1 hj).ne]
    simp only [Φ, hsum]
  rw [integral_prod _ hL, integral_prod _ hR]
  refine integral_congr_ae (ae_of_all _ fun ωd => ?_)
  exact integral_infinitePi_apply_coord (fun _ => ρ) n (Φ ωd) (hupd ωd)
    (integrable_of_measurable_bound (hmeas_L.comp measurable_prodMk_left) fun y =>
      hb (ωd, y) (y n))

end FreshPatternIncrement

section FaceAndDerivativeBounds

/-- **Upper bound on `cascadeComparisonFunctional` at the test point `(α, 0, 3/2)`** (OpenAI,
proof of Lemma 5.4). -/
theorem cascadeComparisonFunctional_test_le {r N m : ℕ} (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} [Nonempty L] {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1) {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    (q : Fin (r + 1) → ℝ) (S_q V_q δ : ℝ) (enum : Fin m ↪ ℕ × ℕ) (pen : Fin m → ℝ) {α : ℝ}
    (hα : 0 ≤ α) :
    cascadeComparisonFunctional (N := N) ρ ζ L f m₀ b q S_q V_q δ enum pen
        (α, 0, fun _ => (3 / 2 : ℝ)) ≤
      -(N : ℝ)⁻¹ * (∫ n, ∫ x, Real.log (∑ σ, m₀ σ * Real.exp (∑ a : Fin n, f σ (x a)))
          ∂patternSeqLaw[ρ] ∂poissonMeasure (N * α).toNNReal) +
        S_q + α * (V_q + δ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hu : ∀ p : ℕ × ℕ,
      |extend enum (fun _ : Fin m => (3 / 2 : ℝ)) (fun _ => (3 / 2 : ℝ)) p| ≤ 2 :=
    abs_extend_perturbation_le_two enum fun _ => by norm_num
  have hpert := (cascadeTruncatedMeanLogPartition_mem_Icc_of_perturbation (ρ := ρ) (L := L) hN
    hζ0 hζ1 hmono hf hC hm₀ (h := 0) le_rfl monotone_const hb hb0 hu hα).1
  rw [cascadeTruncatedMeanLogPartition_zero_eq_poisson_patternFreeEnergy hζ0 hζ1 hmono f hm₀.1 b α]
    at hpert
  have hmul := mul_le_mul_of_nonneg_left hpert (inv_nonneg.2 hNpos.le)
  simp only [cascadeComparisonFunctional, Pi.zero_apply, mul_zero, sum_const_zero, sub_self,
    zero_pow two_ne_zero, add_zero, sub_zero]
  linarith

/-- **The comparison functional is negative at the test point when the upper bound fails** (OpenAI,
proof of Proposition 5.1). If the mean free energy of `M` patterns per spin is larger than
`α V_q + S_q + η`, the cost of a Poisson number of patterns is at most `η / 4` and `α δ ≤ η / 4`,
then the functional is at most `-η / 2` at `(α, 0, 3/2)`. -/
theorem cascadeComparisonFunctional_test_le_neg_half {r N m M : ℕ} (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} [Nonempty L] {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1) {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    (q : Fin (r + 1) → ℝ) {S_q V_q δ : ℝ} (enum : Fin m ↪ ℕ × ℕ) (pen : Fin m → ℝ) {α η : ℝ}
    (hα : 0 ≤ α) (hviol : α * V_q + S_q + η < (N : ℝ)⁻¹ *
      ∫ y, Real.log (∑ σ, m₀ σ * Real.exp (∑ a : Fin M, f σ (y a))) ∂patternSeqLaw[ρ])
    (herr : (C : ℝ) * (√α / √N + |α - (M : ℝ) / N|) ≤ η / 4) (hδ : α * δ ≤ η / 4) :
    cascadeComparisonFunctional (N := N) ρ ζ L f m₀ b q S_q V_q δ enum pen
      (α, 0, fun _ => (3 / 2 : ℝ)) ≤ -(η / 2) := by
  have h1 := (abs_le.1 (abs_inv_mul_integral_poissonMeasure_log_sum_mul_exp_sub_le
    patternSeqLaw[ρ] (x := fun j y => y j) hN hm₀.1 hf hC (fun j => measurable_pi_apply j) hα M)).2
  linarith [cascadeComparisonFunctional_test_le (ρ := ρ) (L := L) hN hζ0 hζ1 hmono hf hC hm₀ hb hb0
    q S_q V_q δ enum pen hα]

/-- **Existence of the coercive field cap `H`** (OpenAI, Lemma 5.4). For a fixed step path `q`
with `q (Fin.last r) < 1` and a number `S_q`, there is `H > 0` with the following property. Suppose
that the mean log-partition function at `t = 0` without perturbation is at most
`N (S_q - ½ ∫₀¹ h(u) q(u) du) + 𝔼[-log ∑_{β ∈ L} v_β]` for all fields `h`, that the test point
`(α, 0, 3/2)` has value at most `-η / 2`, and that `N⁻¹ (1 + 2 ∑' b²) < min (η / 2) 1`. Then every
minimizer of `cascadeComparisonFunctional` on `comparisonBox[r, m, α, H]` satisfies `0 < t` and
`h (Fin.last r) < H`. The paper has the uniform weights of the spins and the entropy
`S_q = S_I(q)`. -/
theorem exists_fieldCap_of_isMinOn.{u} {r : ℕ} {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {q : Fin (r + 1) → ℝ} (hqm : Monotone q) (hql : q (Fin.last r) < 1)
    (C : ℝ≥0) (S_q V_q δ α η : ℝ) (hη : 0 < η) :
    ∃ H : ℝ, 0 < H ∧ ∀ {𝒳 : Type u} [MeasurableSpace 𝒳] {ρ : Measure 𝒳}
      [IsProbabilityMeasure ρ] {N m : ℕ}, N ≠ 0 → ∀ {L : Finset (Fin r → ℕ)},
      (fun _ : Fin r => (0 : ℕ)) ∈ L →
      (∫ u_c, -Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ)) ≤ 1 →
      ∀ {f : (Fin N → ℤˣ) → 𝒳 → ℝ}, (∀ σ, Measurable (f σ)) → (∀ σ y, |f σ y| ≤ C) →
      ∀ {m₀ : (Fin N → ℤˣ) → ℝ}, ((∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1) →
      ∀ {b : ℕ × ℕ → ℝ}, Summable b → (∀ p, 0 ≤ b p) →
      (∀ h : Fin (r + 1) → ℝ, 0 ≤ h 0 → Monotone h →
        cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b 0 h 0 ≤
          N * (S_q - (2 : ℝ)⁻¹ * ∑ i : Fin (r + 1),
            ((if i.val + 1 ≤ r then ζ i.val else 1) -
              (if i.val = 0 then 0 else if i.val ≤ r then ζ (i.val - 1) else 1)) * q i * h i) +
          ∫ u_c, -Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ)) →
      ∀ (enum : Fin m ↪ ℕ × ℕ) {pen : Fin m → ℝ}, (∀ j, 0 ≤ pen j) →
      (N : ℝ)⁻¹ * (1 + 2 * ∑' p, b p ^ 2) < min (η / 2) 1 →
      cascadeComparisonFunctional (N := N) ρ ζ L f m₀ b q S_q V_q δ enum pen
    (α, 0, fun _ => (3 / 2 : ℝ)) ≤ -(η / 2) →
      ∀ x ∈ comparisonBox[r, m, α, H],
        IsMinOn (cascadeComparisonFunctional (N := N) ρ ζ L f m₀ b q S_q V_q δ enum pen)
    comparisonBox[r, m, α, H] x →
        0 < x.1 ∧ x.2.1 (Fin.last r) < H := by
  set a : ℝ := (1 - cascadePartition[r, ζ] r) * (1 - q (Fin.last r)) / 2
  set G1 : ℝ := ∫ y, |y| ∂gaussianReal 0 1
  set K : ℝ := ∑ p ∈ Ico 1 (r + 1), Real.log 2 / cascadePartition[r, ζ] p +
    α * ((C : ℝ) + |V_q + δ|) + |S_q| + Real.log 2
  have ha : 0 < a := by
    have h1 : 0 < 1 - cascadePartition[r, ζ] r := by
      rcases r.eq_zero_or_pos with rfl | hr
      · simp
      · simp only [Nat.ne_of_gt hr, ↓reduceIte, le_refl]
        linarith [hζ1 (r - 1) (by omega)]
    exact div_pos (mul_pos h1 (sub_pos.2 hql)) two_pos
  have hlim : Tendsto (fun s : ℝ => s * (a * s + -G1) + -K) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_mul_atTop₀
      (tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop ha)))
  obtain ⟨s, hs, hs1⟩ := ((hlim.eventually_ge_atTop 1).and (eventually_ge_atTop 1)).exists
  refine ⟨s ^ 2, by positivity, ?_⟩
  intro 𝒳 _ ρ _ N m hN L h0L hLpen f hf hC m₀ hm₀ b hb hb0 hS enum pen hpen hsmall htest x hx hmin
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hH_val : cascadeComparisonFunctional (N := N) ρ ζ L f m₀ b q S_q V_q δ enum pen x ≤
    -(η / 2) :=
    (hmin ⟨⟨le_trans hx.1.1 hx.1.2, le_rfl⟩, ⟨le_rfl, monotone_const, by positivity⟩,
      fun _ _ => by norm_num⟩).trans htest
  have hpen_le : (N : ℝ)⁻¹ * ((∫ u_c, -Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β))
      ∂cascadeLaw(ζ)) + 2 * ∑' p, b p ^ 2) < min (η / 2) 1 :=
    (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hNpos.le)).trans_lt hsmall
  constructor
  · refine lt_of_le_of_ne hx.1.1 fun ht0 => ?_
    have hface := cascadeComparisonFunctional_zero_t_ge (ρ := ρ) hN hζ0 hζ1 hmono h0L hf hC hm₀ hb
      hb0 (V_q := V_q) (δ := δ) enum hpen hx.2.1.1 hx.2.1.2.1 (fun j => hx.2.2 j (Set.mem_univ _))
      (hS _ hx.2.1.1 hx.2.1.2.1)
    rw [show x = (0, x.2.1, x.2.2) from Prod.ext ht0.symm rfl] at hH_val
    linarith [hface, hH_val, (lt_min_iff.1 hpen_le).1]
  · refine lt_of_le_of_ne hx.2.1.2.2 fun hhH => ?_
    have hface := cascadeComparisonFunctional_top_face_ge (ρ := ρ) hN hζ0 hζ1 hmono h0L hf hC hm₀ hb
      hb0 (fun i => (hqm (Fin.le_last i)).trans hql.le) S_q V_q δ enum hpen hx.1.1 hx.1.2
      hx.2.1.1 hx.2.1.2.1 hhH (fun j => hx.2.2 j (Set.mem_univ _))
    rw [Real.sqrt_sq (zero_le_one.trans hs1)] at hface
    change a * s ^ 2 - s * G1 - ∑ p ∈ Ico 1 (r + 1), Real.log 2 / cascadePartition[r, ζ] p -
      α * ((C : ℝ) + |V_q + δ|) + S_q - Real.log 2 - (N : ℝ)⁻¹ * ((∫ u_c, -Real.log (∑ β ∈ L,
        cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ)) + 2 * ∑' p, b p ^ 2) ≤ _ at hface
    linarith [(lt_min_iff.1 hpen_le).2, neg_abs_le S_q]

/-- The Gibbs average, over two replicas and over all the disorder, of the unnormalized spin overlap
times `lam` at the tree overlap. It appears in the derivative of the comparison functional in the
direction `lam`. -/
local notation "treeWeightedOverlap[" N ", " r ", " ρ ", " ζ "; " f ", " m₀ ", " L ", " b "; " t ",
  " h ", " u "; " lam "]" =>
  ∫ u_c, ∫ d, ∫ τ,
    ((fun i : Fin N => (((Prod.fst (τ 0)) i : ℤ) : ℝ)) ⬝ᵥ
        (fun i => (((Prod.fst (τ 1)) i : ℤ) : ℝ))) *
      lam (Fin.prefixOverlap (r := r) (Subtype.val (Prod.snd (τ 0))) (Subtype.val (Prod.snd (τ 1))))
    ∂(Measure.pi fun _ : Fin 2 =>
        enrichedGibbs[N, f, configWeight[m₀, L, u_c], h, b, u, Prod.fst d, Prod.snd d])
    ∂(Measure.prod (poissonMeasure (Real.toNNReal (N * t))) enrichedLaw[N, L, ρ]) ∂cascadeLaw(ζ)

/-- **The derivative of the comparison functional in the field** (OpenAI, Lemma 5.3): the right
derivative at `a = 0` along the ray `h + a λ`, for `λ` nondecreasing with `0 ≤ λ 0`. -/
theorem hasDerivWithinAt_cascadeComparisonFunctional_h {r N m : ℕ} (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} [Nonempty L] {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1) {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    (q : Fin (r + 1) → ℝ) (S_q V_q δ : ℝ) (enum : Fin m ↪ ℕ × ℕ) (pen : Fin m → ℝ)
    {x : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ)} (ht : 0 ≤ x.1) (h0 : 0 ≤ x.2.1 0)
    (hm : Monotone x.2.1) {K : ℝ} (hu : ∀ p, |extend enum x.2.2 (fun _ => (3 / 2 : ℝ)) p| ≤ K)
    {lam : Fin (r + 1) → ℝ} (hlam0 : 0 ≤ lam 0) (hlam_m : Monotone lam) :
    HasDerivWithinAt (fun a => cascadeComparisonFunctional (N := N) ρ ζ L f m₀ b q S_q V_q δ enum
    pen (x.1, fun i => x.2.1 i + a * lam i, x.2.2))
      (-(N : ℝ)⁻¹ * (-(2 : ℝ)⁻¹ * treeWeightedOverlap[N, r, ρ, ζ; f, m₀, L, b; x.1, x.2.1,
          extend enum x.2.2 fun _ => (3 / 2 : ℝ); lam]) -
        (2 : ℝ)⁻¹ * ∑ i : Fin (r + 1),
          (cascadePartition[r, ζ] (i.val + 1) - cascadePartition[r, ζ] i.val) * q i * lam i)
      (Set.Ici 0) 0 := by
  have hlin : HasDerivWithinAt (fun a : ℝ => ∑ i : Fin (r + 1),
      (cascadePartition[r, ζ] (i.val + 1) - cascadePartition[r, ζ] i.val) *
        q i * (x.2.1 i + a * lam i))
      (∑ i : Fin (r + 1),
        (cascadePartition[r, ζ] (i.val + 1) - cascadePartition[r, ζ] i.val) * q i * lam i)
      (Set.Ici 0) 0 := by
    have h0 := HasDerivWithinAt.fun_sum (u := univ) (s := Set.Ici (0 : ℝ)) (x := (0 : ℝ))
      fun i _ => ((((hasDerivWithinAt_id (0 : ℝ) (Set.Ici (0 : ℝ))).mul_const (lam i)).const_add
        (x.2.1 i)).const_mul
          ((cascadePartition[r, ζ] (i.val + 1) - cascadePartition[r, ζ] i.val) * q i))
    simpa only [id_eq, one_mul] using h0
  have hcomb := (((hasDerivWithinAt_Ici_cascadeTruncatedMeanLogPartition_h (ρ := ρ) (L := L) hN hζ0
    hζ1 hmono hf hC hm₀ h0 hm hlam0 hlam_m hb hb0 hu ht).const_mul (-(N : ℝ)⁻¹)).sub
      (hlin.const_mul (2 : ℝ)⁻¹)).add_const
        (S_q + x.1 * (V_q + δ) + ∑ j', pen j' * (x.2.2 j' - 3 / 2) ^ 2)
  have hassoc : ∀ A S T P : ℝ, A + S + T + P = A + (S + T + P) := fun A S T P => by ring
  exact hcomb.congr (fun _ _ => hassoc _ _ _ _) (hassoc _ _ _ _)

/-- **The spin overlap weighted by the tree overlap, under the overlap-array law.** If `g` has the
value `lam k` at the tree overlap `(k + 1) / (r + 1)`, then the mean of `R₀₁ g(T₀₁)` is `N⁻¹` times
the average of the unnormalized spin overlap of two replicas times `lam` at the tree overlap. -/
theorem integral_overlapArray_mul_comp_tree_eq {r N : ℕ} {ζ : ℕ → ℝ} {L : Finset (Fin r → ℕ)}
    [Nonempty L] {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    (m₀ : (Fin N → ℤˣ) → ℝ) (t : ℝ) (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ) {lam : Fin (r + 1) → ℝ}
    {g : ℝ → ℝ} (hg : Measurable g)
    (hgl : ∀ k : Fin (r + 1), g (((k : ℕ) + 1 : ℝ) / (r + 1)) = lam k)
    {μ : Measure (ℕ → ℕ → ℝ × ℝ)} (hμ : μ =
      cascadeOverlapLaw[N, r, ρ, ζ; f, m₀, L, b; t, h, u]) :
    ∫ B, (B 0 1).1 * g (B 0 1).2 ∂μ =
      (N : ℝ)⁻¹ * treeWeightedOverlap[N, r, ρ, ζ; f, m₀, L, b; t, h, u; lam] := by
  refine (integral_overlapArray_eq_integral_replica_pair hf (measurable_configWeight m₀ L)
    h b u _ hμ (g := fun z => z.1 * g z.2) (measurable_fst.mul (hg.comp measurable_snd))).trans ?_
  rw [integral_prod_enrichedGibbs_replica_eq_integral_integral hf
    (measurable_configWeight m₀ L)]
  simp only [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u_c => integral_congr_ae (ae_of_all _ fun d =>
    integral_congr_ae (ae_of_all _ fun τ => ?_)))
  simp only [hgl]
  ring

/-- **The field-derivative inequality at a minimizer** (OpenAI, (5.7)): if `x` minimizes
`cascadeComparisonFunctional` on `comparisonBox[r, m, α, H]` with `x.2.1 (Fin.last r) < H`, then
for every nondecreasing `λ` with `0 ≤ λ 0`, `∑ (ζ_{i+1} - ζ_i) q_i λ_i` is at most the integral of
`R₀₁ · g(T₀₁)` under the overlap-array law, where `g` is any measurable function equal to `λ k` at
the tree-overlap value `(k + 1) / (r + 1)`. -/
theorem sum_mul_le_integral_overlap_of_isMinOn {r N m : ℕ} (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} [Nonempty L] {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1) {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    (q : Fin (r + 1) → ℝ) (S_q V_q δ : ℝ) (enum : Fin m ↪ ℕ × ℕ) (pen : Fin m → ℝ) {α H : ℝ}
    {x : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ)} (hx : x ∈ comparisonBox[r, m, α, H])
    (hmin : IsMinOn (cascadeComparisonFunctional (N := N) ρ ζ L f m₀ b q S_q V_q δ enum pen)
      comparisonBox[r, m, α, H] x)
    (hhH : x.2.1 (Fin.last r) < H) {lam : Fin (r + 1) → ℝ} (hlam0 : 0 ≤ lam 0)
    (hlam_m : Monotone lam) {g : ℝ → ℝ} (hg : Measurable g)
    (hgl : ∀ k : Fin (r + 1), g (((k : ℕ) + 1 : ℝ) / (r + 1)) = lam k)
    {μ : Measure (ℕ → ℕ → ℝ × ℝ)} (hμ : μ =
      cascadeOverlapLaw[N, r, ρ, ζ; f, m₀, L, b; x.1, x.2.1, extend enum x.2.2 fun _ =>
    (3 / 2 : ℝ)]) :
    ∑ i : Fin (r + 1), (cascadePartition[r, ζ] (i.val + 1) - cascadePartition[r, ζ] i.val) *
        q i * lam i ≤ ∫ B, (B 0 1).1 * g (B 0 1).2 ∂μ := by
  have hder := hasDerivWithinAt_cascadeComparisonFunctional_h (ρ := ρ) (L := L) hN hζ0 hζ1 hmono hf
    hC hm₀ hb hb0 q S_q V_q δ enum pen hx.1.1 hx.2.1.1 hx.2.1.2.1
    (abs_extend_perturbation_le_two enum fun i => hx.2.2 i (Set.mem_univ _)) hlam0 hlam_m
  have hlocal : IsLocalMinOn (fun a => cascadeComparisonFunctional (N := N) ρ ζ L f m₀ b q S_q V_q δ
      enum pen (x.1, fun i => x.2.1 i + a * lam i, x.2.2)) (Set.Ici 0) 0 := by
    have hcont : Tendsto (fun a : ℝ => x.2.1 (Fin.last r) + a * lam (Fin.last r)) (𝓝[≥] 0)
        (𝓝 (x.2.1 (Fin.last r))) := by
      have h := ((by fun_prop : Continuous fun a : ℝ =>
        x.2.1 (Fin.last r) + a * lam (Fin.last r)).tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Set.Ici 0))
      simpa using h
    filter_upwards [hcont.eventually (gt_mem_nhds hhH), self_mem_nhdsWithin] with a haH ha
    have hmem : (x.1, fun i => x.2.1 i + a * lam i, x.2.2) ∈ comparisonBox[r, m, α, H] :=
      ⟨hx.1, ⟨add_nonneg hx.2.1.1 (mul_nonneg ha hlam0),
        hx.2.1.2.1.add (hlam_m.const_mul ha), haH.le⟩, hx.2.2⟩
    simpa using hmin hmem
  have hnonneg := hlocal.hasDerivWithinAt_Ici_nonneg hder
  rw [integral_overlapArray_mul_comp_tree_eq hf m₀ x.1 x.2.1 b _ hg hgl hμ]
  linarith

/-- **(5.7) for the tail directions** `λ = 1{· ≥ j}` (OpenAI, (5.20) before the limit): the tail
sum of `q` from `j` is at most the integral of `R₀₁ · 1{T₀₁ ≥ (j + 1) / (r + 1)}`. -/
theorem sum_tail_le_integral_overlap_of_isMinOn {r N m : ℕ} (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} [Nonempty L] {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1) {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    (q : Fin (r + 1) → ℝ) (S_q V_q δ : ℝ) (enum : Fin m ↪ ℕ × ℕ) (pen : Fin m → ℝ) {α H : ℝ}
    {x : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ)} (hx : x ∈ comparisonBox[r, m, α, H])
    (hmin : IsMinOn (cascadeComparisonFunctional (N := N) ρ ζ L f m₀ b q S_q V_q δ enum pen)
      comparisonBox[r, m, α, H] x)
    (hhH : x.2.1 (Fin.last r) < H) (j : Fin (r + 1))
    {μ : Measure (ℕ → ℕ → ℝ × ℝ)} (hμ : μ =
      cascadeOverlapLaw[N, r, ρ, ζ; f, m₀, L, b; x.1, x.2.1, extend enum x.2.2 fun _ =>
    (3 / 2 : ℝ)]) :
    ∑ i : Fin (r + 1), (cascadePartition[r, ζ] (i.val + 1) - cascadePartition[r, ζ] i.val) *
        q i * (if j ≤ i then 1 else 0) ≤
      ∫ B, (B 0 1).1 * (if ((j.val + 1 : ℕ) : ℝ) / (r + 1 : ℝ) ≤ (B 0 1).2 then 1 else 0) ∂μ :=
  sum_mul_le_integral_overlap_of_isMinOn hN hζ0 hζ1 hmono hf hC hm₀ hb hb0 q S_q V_q δ enum pen hx
    hmin hhH (by split_ifs <;> norm_num) (fun a b hab => by
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (h1.trans hab) h2
      · norm_num
      · exact le_rfl)
    (Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
      measurable_const)
    (fun k => if_congr ((div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < r + 1)).trans
      (by exact_mod_cast (by omega : j.val + 1 ≤ k.val + 1 ↔ j ≤ k))) rfl rfl) hμ

/-- **The mean increment from one more pattern, averaged over all the disorder**, is the mean free
energy of one fresh pattern. The left side is the time derivative (5.8) per spin. -/
theorem integral_cascade_enrichedLogPartition_succ_sub_eq_freshPattern {r N : ℕ} {ζ : ℕ → ℝ}
    {L : Finset (Fin r → ℕ)} [Nonempty L] {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) (m₀ : (Fin N → ℤˣ) → ℝ) (t : ℝ) (h : Fin (r + 1) → ℝ)
    (b u : ℕ × ℕ → ℝ) :
    ∫ u_c, ∫ n, ∫ ω,
        (enrichedLogPartition f configWeight[m₀, L, u_c] h b u (n + 1) ω -
          enrichedLogPartition f configWeight[m₀, L, u_c] h b u n ω)
        ∂enrichedLaw[N, L, ρ] ∂poissonMeasure (N * t).toNNReal ∂cascadeLaw(ζ) =
      ∫ a, ∫ z, Real.log (∫ σ, Real.exp (f σ.1 z)
          ∂enrichedGibbs[N, f, configWeight[m₀, L, a.1], h, b, u, a.2.1, a.2.2]) ∂ρ
        ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ])) := by
  let F : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
      (ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → 𝒳))) → ℝ := fun a =>
    ∫ z, Real.log (∫ σ, Real.exp (f σ.1 z)
      ∂enrichedGibbs[N, f, configWeight[m₀, L, a.1], h, b, u, a.2.1, a.2.2]) ∂ρ
  have hf' : Measurable (uncurry fun (σ : (Fin N → ℤˣ) × L) z => f σ.1 z) :=
    measurable_from_prod_countable_right fun σ => hf σ.1
  have hFm : Measurable F := measurable_integral_log_integral_exp
    (measurable_enrichedGibbs_uncurry (N := N) hf (measurable_configWeight m₀ L) h b u) hf' ρ
  have hFbd : ∀ a, |F a| ≤ C := fun a =>
    abs_integral_log_integral_exp_le hf' _ (fun σ => hC σ.1) ρ
  refine Eq.trans ?_ (integral_prod F (integrable_of_measurable_bound hFm hFbd)).symm
  refine integral_congr_ae (ae_of_all _ fun u_c => ?_)
  dsimp only
  rw [integral_prod (fun q => F (u_c, q))
    (integrable_of_measurable_bound (hFm.comp measurable_prodMk_left) fun q => hFbd (u_c, q))]
  exact integral_congr_ae (ae_of_all _ fun n =>
    integral_enrichedLogPartition_succ_sub_eq_freshPattern hf hC configWeight[m₀, L, u_c] h b
      u n)

/-- **The derivative of the comparison functional in the pattern density** (OpenAI, Lemma 5.3,
(5.8)): it is `V_q + δ` minus the mean free energy of one fresh pattern. -/
theorem hasDerivAt_cascadeComparisonFunctional_t {r N m : ℕ} (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} [Nonempty L] {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1) {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    (q : Fin (r + 1) → ℝ) (S_q V_q δ : ℝ) (enum : Fin m ↪ ℕ × ℕ) (pen : Fin m → ℝ)
    {x : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ)} (ht : 0 < x.1) (h0 : 0 ≤ x.2.1 0)
    (hm : Monotone x.2.1) {K : ℝ} (hu : ∀ p, |extend enum x.2.2 (fun _ => (3 / 2 : ℝ)) p| ≤ K) :
    HasDerivAt (fun s => cascadeComparisonFunctional (N := N) ρ ζ L f m₀ b q S_q V_q δ enum pen
        (s, x.2.1, x.2.2))
      (V_q + δ - ∫ a, ∫ z,
        Real.log (∫ σ, Real.exp (f σ.1 z)
          ∂enrichedGibbs[N, f, configWeight[m₀, L, a.1], x.2.1, b,
            extend enum x.2.2 fun _ => (3 / 2 : ℝ), a.2.1, a.2.2]) ∂ρ
        ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * x.1).toNNReal).prod enrichedLaw[N, L, ρ])))
      x.1 := by
  have hder := hasDerivAt_cascadeTruncatedMeanLogPartition_t (ρ := ρ) (L := L) hN hζ0 hζ1 hmono
    hf hC hm₀ h0 hm hb hb0 hu ht
  rw [integral_cascade_enrichedLogPartition_succ_sub_eq_freshPattern hf hC m₀] at hder
  have h2 := ((hder.const_mul (-(N : ℝ)⁻¹)).add ((hasDerivAt_id x.1).mul_const (V_q + δ))).add_const
    (-(2 : ℝ)⁻¹ * ∑ i : Fin (r + 1),
        (cascadePartition[r, ζ] (i.val + 1) - cascadePartition[r, ζ] i.val) * q i * x.2.1 i +
      S_q + ∑ j, pen j * (x.2.2 j - 3 / 2) ^ 2)
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  · rw [neg_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hN), one_mul, neg_add_eq_sub]
  · simp only [cascadeComparisonFunctional, Pi.add_apply, id_eq, neg_mul, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    ring

/-- **The time-derivative inequality at a minimizer** (OpenAI, (5.8) and the end of the proof of
Proposition 5.1): if `x` minimizes `cascadeComparisonFunctional` on `comparisonBox[r, m, α, H]`
with `0 < x.1`, then `V_q + δ` is at most the mean fresh-pattern free-energy increment. -/
theorem le_freshPattern_of_isMinOn_t {r N m : ℕ} (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} [Nonempty L] {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1) {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    (q : Fin (r + 1) → ℝ) (S_q V_q δ : ℝ) (enum : Fin m ↪ ℕ × ℕ) (pen : Fin m → ℝ) {α H : ℝ}
    {x : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ)} (hx : x ∈ comparisonBox[r, m, α, H])
    (hmin : IsMinOn (cascadeComparisonFunctional (N := N) ρ ζ L f m₀ b q S_q V_q δ enum pen)
      comparisonBox[r, m, α, H] x)
    (ht0 : 0 < x.1) :
    V_q + δ ≤ ∫ a, ∫ z,
        Real.log (∫ σ, Real.exp (f σ.1 z)
          ∂enrichedGibbs[N, f, configWeight[m₀, L, a.1], x.2.1, b,
            extend enum x.2.2 fun _ => (3 / 2 : ℝ), a.2.1, a.2.2]) ∂ρ
        ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * x.1).toNNReal).prod enrichedLaw[N, L, ρ])) := by
  have hder := hasDerivAt_cascadeComparisonFunctional_t (ρ := ρ) (L := L) hN hζ0 hζ1 hmono hf hC hm₀
    hb hb0 q S_q V_q δ enum pen ht0 hx.2.1.1 hx.2.1.2.1
    (abs_extend_perturbation_le_two enum fun i => hx.2.2 i (Set.mem_univ _))
  have hlocal : IsLocalMinOn (fun s => cascadeComparisonFunctional (N := N) ρ ζ L f m₀ b q S_q V_q δ
      enum pen (s, x.2.1, x.2.2)) (Set.Iic x.1) x.1 :=
    Filter.mem_of_superset (Ioc_mem_nhdsLE (sub_lt_self x.1 ht0)) fun s hs =>
      hmin ⟨⟨by linarith [hs.1], hs.2.trans hx.1.2⟩, hx.2.1, hx.2.2⟩
  linarith [hlocal.hasDerivWithinAt_Iic_nonpos hder.hasDerivWithinAt]

end FaceAndDerivativeBounds

end SpinGlasses

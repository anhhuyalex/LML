/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedTilted
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.InfinitePiUpdate
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Portmanteau
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.GhirlandaGuerraAtMinimizers
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.InfimumBelowOne

/-!
# The upper bound for the Ising perceptron (Proposition 5.1)

This file assembles the enriched affine comparison argument of OpenAI Section 5 to prove the upper
bound on the mean free energy per spin of the Ising random perceptron: for every measurable
bounded activation `f`, every `α ≥ 0`, and every sequence of pattern counts `M N` with
`M N / N → α`,

`limsup_{N → ∞} N⁻¹ 𝔼 log (2⁻ᴺ ∑_σ exp (∑_{j < M N} f (N⁻¹/² σ · g_j)))` is at most
`perceptronParisiValue f α`.

## Main results

* `SpinGlasses.integral_enrichedLogPartition_succ_sub_eq_freshPattern`: the one-pattern increment
  in the time derivative (5.8) is the mean log Gibbs average of one fresh Gaussian pattern.
* `SpinGlasses.eventually_integral_perceptronFreeEnergy_le_stepPath`: for every step path `q`
  with `q k < 1` and finite entropy, `N⁻¹ 𝔼 F_N ≤ α V_f(q) + S_I(q) + η` eventually.
* `SpinGlasses.eventually_integral_perceptronFreeEnergy_le`: for every `ε > 0`,
  `N⁻¹ 𝔼 F_N ≤ perceptronParisiValue f α + ε` eventually.
* `SpinGlasses.limsup_integral_perceptronFreeEnergy_le`: the `limsup` form of Proposition 5.1.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 5, Proposition 5.1,
  Lemmas 5.3–5.6, (5.1), (5.7)–(5.9), (5.11), (5.20)–(5.21).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function Filter Topology Set Asymptotics
open scoped Matrix NNReal ENNReal

namespace SpinGlasses

section FreshPatternIncrement

private theorem measurable_log_integral_exp_patternField {N : ℕ} {α Ω : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace Ω]
    {G : Ω → Measure α} [∀ ω, IsProbabilityMeasure (G ω)] (hG : Measurable G)
    {s : α → Fin N → ℤˣ} {f : ℝ → ℝ} (hf : Measurable f) {z : Ω → Fin N → ℝ} (hz : Measurable z) :
    Measurable fun ω => Real.log (∫ x, Real.exp (f patternField[N, s x, z ω]) ∂G ω) := by
  cases nonempty_fintype α
  have heq : (fun ω => ∫ x, Real.exp (f patternField[N, s x, z ω]) ∂G ω) = fun ω =>
      ∑ x : α, (G ω).real {x} * Real.exp (f patternField[N, s x, z ω]) := by
    funext ω; rw [integral_fintype (f := fun x => Real.exp (f patternField[N, s x, z ω]))
      .of_finite]; simp [smul_eq_mul]
  refine Real.measurable_log.comp ?_
  rw [heq]
  refine Finset.measurable_sum _ fun x _ => Measurable.mul ?_ ?_
  · exact ((Measure.measurable_coe (.singleton x)).comp hG).ennreal_toReal
  · exact Real.continuous_exp.measurable.comp (hf.comp (by
      simp only [dotProduct]
      exact Finset.measurable_sum _ fun i _ =>
        measurable_const.mul ((measurable_pi_apply i).comp hz)))

private theorem measurable_integral_log_integral_exp_patternField {N : ℕ} {α Ω : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace Ω]
    {G : Ω → Measure α} [∀ ω, IsProbabilityMeasure (G ω)] (hG : Measurable G)
    {s : α → Fin N → ℤˣ} {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable fun ω => ∫ z, Real.log (∫ x, Real.exp (f patternField[N, s x, z]) ∂G ω)
      ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) := by
  have : ∀ p : Ω × (Fin N → ℝ), IsProbabilityMeasure (G p.1) := fun _ => inferInstance
  exact (measurable_log_integral_exp_patternField (G := fun p : Ω × (Fin N → ℝ) => G p.1)
    (hG.comp measurable_fst) hf measurable_snd).stronglyMeasurable.integral_prod_right.measurable

private theorem abs_log_integral_exp_patternField_le {N : ℕ} {α : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (G : Measure α) [IsProbabilityMeasure G] (s : α → Fin N → ℤˣ) {f : ℝ → ℝ} (hf : Measurable f)
    {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C) (z : Fin N → ℝ) :
    |Real.log (∫ x, Real.exp (f patternField[N, s x, z]) ∂G)| ≤ C :=
  abs_log_integral_exp_le_of_ae_abs_le
    ((hf.comp (measurable_of_finite fun x : α => patternField[N, s x, z])).aemeasurable)
    (ae_of_all _ fun _ => hC _)

/-- **The one-pattern increment in (5.8) is the mean free energy of one fresh pattern.** Adding the
`n`-th pattern to `enrichedLogPartition` shifts it by `log ⟨exp f(N⁻¹/² σ · z)⟩`, where `z` is
replaced by an independent standard Gaussian vector because the Gibbs measure depends only on the
first `n` patterns. -/
theorem integral_enrichedLogPartition_succ_sub_eq_freshPattern {r N : ℕ} {V : Type*}
    [DecidableEq V] {L : Finset (Fin r → V)} [Nonempty L]
    [MeasurableSpace ((Fin N → ℤˣ) × L)] [MeasurableSingletonClass ((Fin N → ℤˣ) × L)]
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C) (w : L → ℝ)
    (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ) (n : ℕ) :
    ∫ ω, (enrichedLogPartition f w h b u (n + 1) ω -
        enrichedLogPartition f w h b u n ω) ∂enrichedLaw[N, L] =
      ∫ ω, ∫ z, Real.log (∫ x, Real.exp (f patternField[N, x.1, z])
          ∂enrichedGibbs[N, f, w, h, b, u, n, ω])
        ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) ∂enrichedLaw[N, L] := by
  have : ∀ ω : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ),
      IsProbabilityMeasure (enrichedGibbs[N, f, w, h, b, u, n, ω] :
        Measure ((Fin N → ℤˣ) × L)) := fun _ => isProbabilityMeasure_tilted .of_finite
  have hpt : ∀ ω : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ),
      enrichedLogPartition f w h b u (n + 1) ω - enrichedLogPartition f w h b u n ω =
        Real.log (∫ x, Real.exp (f patternField[N, x.1, ω.2 n])
          ∂enrichedGibbs[N, f, w, h, b, u, n, ω]) := fun ω => by
    have heq : ∀ x : (Fin N → ℤˣ) × L,
        enrichedBaseEnergy w h b u ω.1 x + ∑ j ∈ range (n + 1), f patternField[N, x.1, ω.2 j] =
        (enrichedBaseEnergy w h b u ω.1 x + ∑ j ∈ range n, f patternField[N, x.1, ω.2 j]) +
          f patternField[N, x.1, ω.2 n] := fun x => by
      rw [Finset.sum_range_succ, add_assoc]
    have hsum := log_sum_exp_add_eq_log_sum_exp_add_log_integral_exp
      (fun x : (Fin N → ℤˣ) × L =>
        enrichedBaseEnergy w h b u ω.1 x + ∑ j ∈ range n, f patternField[N, x.1, ω.2 j])
      (fun x => f patternField[N, x.1, ω.2 n])
    have hlog : Real.log (∑ x : (Fin N → ℤˣ) × L,
        Real.exp (enrichedBaseEnergy w h b u ω.1 x +
          ∑ j ∈ range (n + 1), f patternField[N, x.1, ω.2 j])) =
        Real.log (∑ x : (Fin N → ℤˣ) × L,
          Real.exp ((enrichedBaseEnergy w h b u ω.1 x +
            ∑ j ∈ range n, f patternField[N, x.1, ω.2 j]) + f patternField[N, x.1, ω.2 n])) := by
      congr 1; exact Finset.sum_congr rfl fun x _ => congrArg Real.exp (heq x)
    exact sub_eq_of_eq_add' (hlog.trans hsum)
  simp_rw [hpt]
  let Φ : (FieldDisorder N L × JointPerturbDisorder N L) → (ℕ → Fin N → ℝ) → (Fin N → ℝ) → ℝ :=
    fun ωd y z => Real.log (∫ x, Real.exp (f patternField[N, x.1, z])
      ∂enrichedGibbs[N, f, w, h, b, u, n, (ωd, y)])
  have hG : Measurable fun ω : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ) =>
      enrichedGibbs[N, f, w, h, b, u, n, ω] :=
    (measurable_enrichedGibbs_uncurry (Ω := Unit) (w := fun _ => w)
      hf (fun _ => measurable_const) h b u).comp
        (f := fun ω => ((), (n, ω))) (by fun_prop)
  have hmeas_L := measurable_log_integral_exp_patternField hG (s := Prod.fst) hf
    ((measurable_pi_apply n).comp measurable_snd)
  have hmeas_R := measurable_integral_log_integral_exp_patternField hG (s := Prod.fst) hf
  have hL : Integrable (fun ω : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ) =>
      Φ ω.1 ω.2 (ω.2 n)) enrichedLaw[N, L] :=
    integrable_of_measurable_bound hmeas_L fun ω =>
      abs_log_integral_exp_patternField_le _ Prod.fst hf hC (ω.2 n)
  have hR : Integrable (fun ω : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ) =>
      ∫ z, Φ ω.1 ω.2 z ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1)) enrichedLaw[N, L] :=
    integrable_of_measurable_bound hmeas_R (M := (C : ℝ)) fun ω => by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_forall_norm_le
        (ρ := Measure.pi fun _ : Fin N => gaussianReal 0 1) C.coe_nonneg fun z => by
          rw [Real.norm_eq_abs]
          exact abs_log_integral_exp_patternField_le (α := (Fin N → ℤˣ) × L) _ Prod.fst hf hC z
  have hupd : ∀ ωd y s z, Φ ωd (update y n s) z = Φ ωd y z := fun ωd y s z => by
    have hsum : ∀ x : (Fin N → ℤˣ) × L,
        ∑ j ∈ range n, f patternField[N, x.1, update y n s j] =
          ∑ j ∈ range n, f patternField[N, x.1, y j] := fun x =>
      Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.mem_range.1 hj).ne]
    simp only [Φ, hsum]
  rw [integral_prod _ hL, integral_prod _ hR]
  refine integral_congr_ae (ae_of_all _ fun ωd => ?_)
  exact integral_infinitePi_apply_coord (fun _ => Measure.pi fun _ : Fin N => gaussianReal 0 1) n
    (Φ ωd) (hupd ωd) (integrable_of_measurable_bound (hmeas_L.comp measurable_prodMk_left)
      fun y => abs_log_integral_exp_patternField_le _ Prod.fst hf hC (y n))

end FreshPatternIncrement

section FaceAndDerivativeBounds

/-- **Upper bound on `cascadeComparisonFunctional` at the test point `(α, 0, 3/2)`** (OpenAI,
proof of Lemma 5.4). -/
theorem cascadeComparisonFunctional_test_le {r N m : ℕ} (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} [Nonempty L] {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0}
    (hC : ∀ y, |f y| ≤ C) {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    (q : Fin (r + 1) → ℝ) (S_q V_q δ : ℝ) (enum : Fin m ↪ ℕ × ℕ) (pen : Fin m → ℝ)
    {α : ℝ} (hα : 0 ≤ α) :
    cascadeComparisonFunctional (N := N) ζ L f b q S_q V_q δ enum pen
        (α, 0, fun _ => (3 / 2 : ℝ)) ≤
      -(N : ℝ)⁻¹ * (∫ n, ∫ x, perceptronFreeEnergy f (fun a : Fin n => x a)
          ∂patternSeqLaw[N] ∂poissonMeasure (N * α).toNNReal) +
        S_q + α * (V_q + δ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hu : ∀ p : ℕ × ℕ,
      |extend enum (fun _ : Fin m => (3 / 2 : ℝ)) (fun _ => (3 / 2 : ℝ)) p| ≤ 2 :=
    abs_extend_perturbation_le_two enum fun _ => by norm_num
  have hpert := (cascadeTruncatedMeanLogPartition_mem_Icc_of_perturbation (N := N) (L := L) hN
    hζ0 hζ1 hmono hf hC (h := 0) le_rfl monotone_const hb hb0 hu hα).1
  rw [cascadeTruncatedMeanLogPartition_zero_eq_poisson_perceptronFreeEnergy hζ0 hζ1 hmono f b α]
    at hpert
  have hmul := mul_le_mul_of_nonneg_left hpert (inv_nonneg.2 hNpos.le)
  simp only [cascadeComparisonFunctional, Pi.zero_apply, mul_zero, sum_const_zero, sub_self,
    zero_pow two_ne_zero, add_zero, sub_zero]
  linarith

/-- **Existence of the coercive field cap `H`** (OpenAI, Lemma 5.4). For a fixed step path `q`
with `q (Fin.last r) < 1` and finite entropy, there is `H > 0` such that whenever the test point
`(α, 0, 3/2)` has value at most `-η / 2` and `N⁻¹ (1 + 2 ∑' b²) < min (η / 2) 1`, every minimizer
of `cascadeComparisonFunctional` on `comparisonBox[r, m, α, H]` satisfies `0 < t` and
`h (Fin.last r) < H`. -/
theorem exists_fieldCap_of_isMinOn {r : ℕ} {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {q : Fin (r + 1) → ℝ} (q0 : 0 ≤ q 0) (hqm : Monotone q) (hql : q (Fin.last r) < 1)
    (hS : isingEntropy (stepPath (r + 1) cascadePartition[r, ζ] (extendFieldPath q)) ≠ ⊤)
    (C : ℝ≥0) (V_q δ α η : ℝ) (hη : 0 < η) :
    ∃ H : ℝ, 0 < H ∧ ∀ {N m : ℕ}, N ≠ 0 → ∀ {L : Finset (Fin r → ℕ)},
      (fun _ : Fin r => (0 : ℕ)) ∈ L →
      (∫ u_c, -Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ)) ≤ 1 →
      ∀ {f : ℝ → ℝ}, Measurable f → (∀ y, |f y| ≤ C) →
      ∀ {b : ℕ × ℕ → ℝ}, Summable b → (∀ p, 0 ≤ b p) →
      ∀ (enum : Fin m ↪ ℕ × ℕ) {pen : Fin m → ℝ}, (∀ j, 0 ≤ pen j) →
      (N : ℝ)⁻¹ * (1 + 2 * ∑' p, b p ^ 2) < min (η / 2) 1 →
      cascadeComparisonFunctional (N := N) ζ L f b q
          (isingEntropy (stepPath (r + 1) cascadePartition[r, ζ] (extendFieldPath q))).toReal
          V_q δ enum pen (α, 0, fun _ => (3 / 2 : ℝ)) ≤ -(η / 2) →
      ∀ x ∈ comparisonBox[r, m, α, H],
        IsMinOn (cascadeComparisonFunctional (N := N) ζ L f b q
          (isingEntropy (stepPath (r + 1) cascadePartition[r, ζ] (extendFieldPath q))).toReal
          V_q δ enum pen) comparisonBox[r, m, α, H] x →
        0 < x.1 ∧ x.2.1 (Fin.last r) < H := by
  set S_q := (isingEntropy (stepPath (r + 1) cascadePartition[r, ζ] (extendFieldPath q))).toReal
  set a : ℝ := (1 - cascadePartition[r, ζ] r) * (1 - q (Fin.last r)) / 2
  set G1 : ℝ := ∫ y, |y| ∂gaussianReal 0 1
  set K : ℝ := ∑ p ∈ Ico 1 (r + 1), Real.log 2 / cascadePartition[r, ζ] p +
    α * ((C : ℝ) + |V_q + δ|)
  have ha : 0 < a := by
    have h1 : 0 < 1 - cascadePartition[r, ζ] r := by
      rcases r.eq_zero_or_pos with rfl | hr
      · simp
      · simp only [Nat.ne_of_gt hr, ↓reduceIte, le_refl]
        linarith [hζ1 (r - 1) (by omega)]
    exact div_pos (mul_pos h1 (sub_pos.2 hql)) two_pos
  have hG1 : 0 ≤ G1 := integral_nonneg fun _ => abs_nonneg _
  set sH : ℝ := max 1 ((G1 + |K| + 1) / a)
  refine ⟨sH ^ 2, by positivity, ?_⟩
  intro N m hN L h0L hLpen f hf hC b hb hb0 enum pen hpen hsmall htest x hx hmin
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hH_val : cascadeComparisonFunctional (N := N) ζ L f b q S_q V_q δ enum pen x ≤ -(η / 2) :=
    (hmin ⟨⟨le_trans hx.1.1 hx.1.2, le_rfl⟩, ⟨le_rfl, monotone_const, by positivity⟩,
      fun _ _ => by norm_num⟩).trans htest
  have hpen_le : (N : ℝ)⁻¹ * ((∫ u_c, -Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β))
      ∂cascadeLaw(ζ)) + 2 * ∑' p, b p ^ 2) < min (η / 2) 1 :=
    (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hNpos.le)).trans_lt hsmall
  constructor
  · refine lt_of_le_of_ne hx.1.1 fun ht0 => ?_
    have hface := cascadeComparisonFunctional_isingEntropy_zero_t_ge hN hζ0 hζ1 hmono h0L hf hC
      hb hb0 q0 hqm hS V_q δ enum hpen hx.2.1.1 hx.2.1.2.1 (fun j => hx.2.2 j (Set.mem_univ _))
    rw [show x = (0, x.2.1, x.2.2) from Prod.ext ht0.symm rfl] at hH_val
    linarith [hface, hH_val, (lt_min_iff.1 hpen_le).1]
  · refine lt_of_le_of_ne hx.2.1.2.2 fun hhH => ?_
    have hface := cascadeComparisonFunctional_top_face_ge hN hζ0 hζ1 hmono h0L hf hC hb hb0
      (fun i => (hqm (Fin.le_last i)).trans hql.le) (S_q := S_q)
      (EReal.toReal_nonneg (isingEntropy_nonneg _)) V_q δ enum hpen hx.1.1 hx.1.2
      hx.2.1.1 hx.2.1.2.1 hhH (fun j => hx.2.2 j (Set.mem_univ _))
    have hsH1 : 1 ≤ sH := le_max_left _ _
    have hsHa : G1 + |K| + 1 ≤ a * sH := (div_le_iff₀' ha).1 (le_max_right _ _)
    have htop : 1 ≤ a * sH ^ 2 - √(sH ^ 2) * G1 - K := by
      rw [Real.sqrt_sq (by linarith)]
      have hsq : sH ≤ sH ^ 2 := by nlinarith
      have hK : K ≤ |K| := le_abs_self K
      have h1 : (a * sH - G1) * sH = a * sH ^ 2 - sH * G1 := by ring
      have h2 : |K| + 1 ≤ a * sH - G1 := by linarith
      have h3 : (|K| + 1) * 1 ≤ (a * sH - G1) * sH := by
        exact mul_le_mul h2 hsH1 zero_le_one (by linarith [abs_nonneg K])
      linarith [h1, h3, hK]
    have hface' : a * sH ^ 2 - √(sH ^ 2) * G1 - K -
        (N : ℝ)⁻¹ * ((∫ u_c, -Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ)) +
          2 * ∑' p, b p ^ 2) ≤
        cascadeComparisonFunctional (N := N) ζ L f b q S_q V_q δ enum pen x := by
      change ((1 - cascadePartition[r, ζ] r) * (1 - q (Fin.last r)) / 2) * sH ^ 2 -
          √(sH ^ 2) * (∫ y, |y| ∂gaussianReal 0 1) -
          ∑ p ∈ Ico 1 (r + 1), Real.log 2 / cascadePartition[r, ζ] p -
          α * ((C : ℝ) + |V_q + δ|) -
          (N : ℝ)⁻¹ * ((∫ u_c, -Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ)) +
            2 * ∑' p, b p ^ 2) ≤
          cascadeComparisonFunctional (N := N) ζ L f b q S_q V_q δ enum pen x at hface
      dsimp only [a, G1, K]
      linarith [hface]
    linarith [hface', hH_val, htop, (lt_min_iff.1 hpen_le).2]

/-- **The field-derivative inequality at a minimizer** (OpenAI, (5.7) and (5.20) before the
limit): if `x` minimizes `cascadeComparisonFunctional` on `comparisonBox[r, m, α, H]` with
`x.2.1 (Fin.last r) < H`, then for every `j : Fin (r + 1)`, the tail sum of `q` from `j` is at
most the integral of `R₀₁ · 1{T₀₁ ≥ (j + 1) / (r + 1)}` under the overlap-array law. -/
theorem sum_tail_le_integral_overlap_of_isMinOn {r N m : ℕ} (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} [Nonempty L] {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0}
    (hC : ∀ y, |f y| ≤ C) {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    (q : Fin (r + 1) → ℝ) (S_q V_q δ : ℝ) (enum : Fin m ↪ ℕ × ℕ) (pen : Fin m → ℝ)
    {α H : ℝ} {x : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ)}
    (hx : x ∈ comparisonBox[r, m, α, H])
    (hmin : IsMinOn (cascadeComparisonFunctional (N := N) ζ L f b q S_q V_q δ enum pen)
      comparisonBox[r, m, α, H] x)
    (hhH : x.2.1 (Fin.last r) < H) (j : Fin (r + 1))
    {μ : Measure (ℕ → ℕ → ℝ × ℝ)} (hμ : μ =
      (((cascadeLaw(ζ).prod ((poissonMeasure (N * x.1).toNNReal).prod
        enrichedLaw[N, L])).bind fun q => Measure.infinitePi fun _ : ℕ =>
          enrichedGibbs[N, f, truncatedCascadeWeight L q.1, x.2.1, b,
            extend enum x.2.2 fun _ => (3 / 2 : ℝ), q.2.1, q.2.2]).map
        fun σ l l' => ((N : ℝ)⁻¹ * ((fun i => (((σ l).1 i : ℤ) : ℝ)) ⬝ᵥ
          fun i => (((σ l').1 i : ℤ) : ℝ)),
          ((Fin.prefixOverlap (σ l).2.1 (σ l').2.1 : ℕ) + 1 : ℝ) / (r + 1)))) :
    ∑ i : Fin (r + 1), (cascadePartition[r, ζ] (i.val + 1) - cascadePartition[r, ζ] i.val) *
        q i * (if j ≤ i then 1 else 0) ≤
      ∫ B, (B 0 1).1 * (if ((j.val + 1 : ℕ) : ℝ) / (r + 1 : ℝ) ≤ (B 0 1).2 then 1 else 0) ∂μ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  set lam : Fin (r + 1) → ℝ := fun i => if j ≤ i then 1 else 0
  set u : ℕ × ℕ → ℝ := extend enum x.2.2 fun _ => (3 / 2 : ℝ)
  have hu : ∀ p, |u p| ≤ 2 := abs_extend_perturbation_le_two enum fun i => hx.2.2 i (Set.mem_univ _)
  have hlam0 : 0 ≤ lam 0 := by dsimp [lam]; split_ifs <;> norm_num
  have hlam_m : Monotone lam := fun a b hab => by
    dsimp [lam]; split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hab) h2
    · norm_num
    · exact le_rfl
  set Φ : ℝ → ℝ := fun a =>
    cascadeComparisonFunctional (N := N) ζ L f b q S_q V_q δ enum pen
      (x.1, fun i => x.2.1 i + a * lam i, x.2.2)
  have hlin : HasDerivWithinAt (fun a : ℝ => ∑ i : Fin (r + 1),
      (cascadePartition[r, ζ] (i.val + 1) - cascadePartition[r, ζ] i.val) *
        q i * (x.2.1 i + a * lam i))
      (∑ i : Fin (r + 1),
        (cascadePartition[r, ζ] (i.val + 1) - cascadePartition[r, ζ] i.val) * q i * lam i)
      (Set.Ici 0) 0 := by
    have hsum : HasDerivWithinAt (fun a : ℝ => ∑ i : Fin (r + 1),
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
    exact hsum
  have hder_L := hasDerivWithinAt_Ici_cascadeTruncatedMeanLogPartition_h (N := N) (L := L) hN
    hζ0 hζ1 hmono hf hC hx.2.1.1 hx.2.1.2.1 hlam0 hlam_m hb hb0 hu hx.1.1
  have hder_Φ : HasDerivWithinAt Φ
      (-(N : ℝ)⁻¹ * (-(2 : ℝ)⁻¹ * ∫ u_c, ∫ d, ∫ τ,
        ((fun i : Fin N => (((τ 0).1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => (((τ 1).1 i : ℤ) : ℝ))) *
          lam (Fin.prefixOverlap (τ 0).2.1 (τ 1).2.1)
        ∂(Measure.pi fun _ : Fin 2 =>
            enrichedGibbs[N, f, truncatedCascadeWeight L u_c, x.2.1, b, u, d.1, d.2])
        ∂((poissonMeasure ((N * x.1).toNNReal)).prod enrichedLaw[N, L]) ∂cascadeLaw(ζ)) -
      (2 : ℝ)⁻¹ * ∑ i : Fin (r + 1),
        (cascadePartition[r, ζ] (i.val + 1) - cascadePartition[r, ζ] i.val) * q i * lam i)
      (Set.Ici 0) 0 := by
    have hcomb := ((hder_L.const_mul (-(N : ℝ)⁻¹)).sub (hlin.const_mul (2 : ℝ)⁻¹)).add_const
      (S_q + x.1 * (V_q + δ) + ∑ j', pen j' * (x.2.2 j' - 3 / 2) ^ 2)
    refine hcomb.congr (fun a _ => by
      simp only [Φ, cascadeComparisonFunctional, u, Pi.sub_apply, neg_mul,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]; ring) ?_
    simp only [Φ, cascadeComparisonFunctional, u, Pi.sub_apply, zero_mul, add_zero, neg_mul,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]; ring
  have hnonneg : 0 ≤ -(N : ℝ)⁻¹ * (-(2 : ℝ)⁻¹ * ∫ u_c, ∫ d, ∫ τ,
        ((fun i : Fin N => (((τ 0).1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => (((τ 1).1 i : ℤ) : ℝ))) *
          lam (Fin.prefixOverlap (τ 0).2.1 (τ 1).2.1)
        ∂(Measure.pi fun _ : Fin 2 =>
            enrichedGibbs[N, f, truncatedCascadeWeight L u_c, x.2.1, b, u, d.1, d.2])
        ∂((poissonMeasure ((N * x.1).toNNReal)).prod enrichedLaw[N, L]) ∂cascadeLaw(ζ)) -
      (2 : ℝ)⁻¹ * ∑ i : Fin (r + 1),
        (cascadePartition[r, ζ] (i.val + 1) - cascadePartition[r, ζ] i.val) * q i * lam i := by
    have hst := hasDerivWithinAt_iff_tendsto_slope.1 hder_Φ
    rw [Set.Ici_sdiff_left] at hst
    refine ge_of_tendsto hst ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hhH)] with a ha
    have hmem : (x.1, fun i => x.2.1 i + a * lam i, x.2.2) ∈ comparisonBox[r, m, α, H] :=
      ⟨hx.1, ⟨add_nonneg hx.2.1.1 (mul_nonneg ha.1.le hlam0),
        hx.2.1.2.1.add (hlam_m.const_mul ha.1.le),
        by have hlam1 : lam (Fin.last r) ≤ 1 := by dsimp [lam]; split_ifs <;> norm_num
           have hmul : a * lam (Fin.last r) ≤ a * 1 := mul_le_mul_of_nonneg_left hlam1 ha.1.le
           linarith [ha.2]⟩, hx.2.2⟩
    have hle : Φ 0 ≤ Φ a := by simpa [Φ] using hmin hmem
    rw [slope_def_field, sub_zero]
    exact div_nonneg (sub_nonneg.2 hle) ha.1.le
  have hμ_eq : ∫ B, (B 0 1).1 * (if ((j.val + 1 : ℕ) : ℝ) / (r + 1 : ℝ) ≤ (B 0 1).2 then 1 else 0)
      ∂μ = (N : ℝ)⁻¹ * ∫ u_c, ∫ d, ∫ τ,
        ((fun i : Fin N => (((τ 0).1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => (((τ 1).1 i : ℤ) : ℝ))) *
          lam (Fin.prefixOverlap (τ 0).2.1 (τ 1).2.1)
        ∂(Measure.pi fun _ : Fin 2 =>
            enrichedGibbs[N, f, truncatedCascadeWeight L u_c, x.2.1, b, u, d.1, d.2])
        ∂((poissonMeasure ((N * x.1).toNNReal)).prod enrichedLaw[N, L]) ∂cascadeLaw(ζ) := by
    set P0 := cascadeLaw(ζ).prod ((poissonMeasure (N * x.1).toNNReal).prod enrichedLaw[N, L])
    have : ∀ q' : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
        (ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ))),
        IsProbabilityMeasure (enrichedGibbs[N, f, truncatedCascadeWeight L q'.1,
          x.2.1, b, u, q'.2.1, q'.2.2] : Measure ((Fin N → ℤˣ) × L)) :=
      fun _ => isProbabilityMeasure_tilted .of_finite
    have hGm := measurable_enrichedGibbs_uncurry (N := N) hf (measurable_truncatedCascadeWeight L)
      x.2.1 b u
    let Ψ : ((Fin N → ℤˣ) × L) × ((Fin N → ℤˣ) × L) → ℝ := fun p =>
      ((N : ℝ)⁻¹ * ((fun i => ((p.1.1 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((p.2.1 i : ℤ) : ℝ))) *
        lam (Fin.prefixOverlap p.1.2.1 p.2.2.1)
    have hΨb : ∀ p, |Ψ p| ≤ 1 := fun p => by
      have h1 := abs_inv_mul_units_dotProduct_le_one (by simp : (Fintype.card (Fin N) : ℝ) ≤ N)
        p.1.1 p.2.1
      have h2 : |lam (Fin.prefixOverlap p.1.2.1 p.2.2.1)| ≤ 1 := by
        dsimp [lam]; split_ifs <;> norm_num
      simpa [Ψ, abs_mul] using mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    have h1 := Measure.integral_bind_infinitePi_comp (P := P0) hGm (S := Fin 2)
      (e := Fin.val) Fin.val_injective (g := fun τ => Ψ (τ 0, τ 1))
      (measurable_of_finite _).stronglyMeasurable (C := 1) fun τ => by
        simpa [Real.norm_eq_abs] using hΨb _
    have hcmp : ∀ p : ((Fin N → ℤˣ) × L) × ((Fin N → ℤˣ) × L),
        ((j.val + 1 : ℕ) : ℝ) / (r + 1 : ℝ) ≤
          ((Fin.prefixOverlap p.1.2.1 p.2.2.1 : ℕ) + 1 : ℝ) / (r + 1 : ℝ) ↔
        j ≤ Fin.prefixOverlap p.1.2.1 p.2.2.1 := fun p => by
      rw [div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < r + 1)]
      exact_mod_cast (by omega : j.val + 1 ≤ (Fin.prefixOverlap p.1.2.1 p.2.2.1).val + 1 ↔
        j ≤ Fin.prefixOverlap p.1.2.1 p.2.2.1)
    have hmeas_int : Measurable fun B : ℕ → ℕ → ℝ × ℝ =>
        (B 0 1).1 * (if ((j.val + 1 : ℕ) : ℝ) / (r + 1 : ℝ) ≤ (B 0 1).2 then (1 : ℝ) else 0) :=
      (by fun_prop : Measurable fun B : ℕ → ℕ → ℝ × ℝ => (B 0 1).1).mul
        (Measurable.ite (measurableSet_le measurable_const
          (by fun_prop : Measurable fun B : ℕ → ℕ → ℝ × ℝ => (B 0 1).2))
          measurable_const measurable_const)
    have hmeas_arr : Measurable (fun (σ : ℕ → (Fin N → ℤˣ) × L) (l l' : ℕ) =>
        ((N : ℝ)⁻¹ * ((fun i => (((σ l).1 i : ℤ) : ℝ)) ⬝ᵥ fun i => (((σ l').1 i : ℤ) : ℝ)),
          ((Fin.prefixOverlap (σ l).2.1 (σ l').2.1 : ℕ) + 1 : ℝ) / (r + 1))) :=
      measurable_array_of_uncurry (K := fun a a' : (Fin N → ℤˣ) × L =>
        ((N : ℝ)⁻¹ * ((fun i => ((a.1 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((a'.1 i : ℤ) : ℝ)),
          ((Fin.prefixOverlap a.2.1 a'.2.1 : ℕ) + 1 : ℝ) / (r + 1)))
        (measurable_of_finite _)
    rw [hμ, integral_map (φ := fun (σ : ℕ → (Fin N → ℤˣ) × L) (l l' : ℕ) =>
        ((N : ℝ)⁻¹ * ((fun i => (((σ l).1 i : ℤ) : ℝ)) ⬝ᵥ fun i => (((σ l').1 i : ℤ) : ℝ)),
          ((Fin.prefixOverlap (σ l).2.1 (σ l').2.1 : ℕ) + 1 : ℝ) / (r + 1)))
      hmeas_arr.aemeasurable hmeas_int.aestronglyMeasurable]
    have hrew : (fun σ : ℕ → (Fin N → ℤˣ) × L =>
        ((N : ℝ)⁻¹ * ((fun i => (((σ 0).1 i : ℤ) : ℝ)) ⬝ᵥ fun i => (((σ 1).1 i : ℤ) : ℝ))) *
          (if ((j.val + 1 : ℕ) : ℝ) / (r + 1 : ℝ) ≤
              ((Fin.prefixOverlap (σ 0).2.1 (σ 1).2.1 : ℕ) + 1 : ℝ) / (r + 1 : ℝ)
            then 1 else 0)) = fun σ => Ψ (σ (0 : Fin 2).val, σ (1 : Fin 2).val) := by
      funext σ
      simp only [Ψ, lam, Fin.val_zero, Fin.val_one]
      rw [if_congr (by simpa only [Nat.cast_add, Nat.cast_one] using hcmp (σ 0, σ 1)) rfl rfl]
    rw [hrew, h1]
    have hint_P0 : Integrable (fun q' : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
        (ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ))) =>
        ∫ τ, Ψ (τ 0, τ 1)
          ∂(Measure.pi fun _ : Fin 2 => enrichedGibbs[N, f, truncatedCascadeWeight L q'.1,
            x.2.1, b, u, q'.2.1, q'.2.2])) P0 :=
      integrable_of_measurable_bound
        (measurable_integral_pi_count_tilted (R := Fin 2)
          (fun x' => measurable_enrichedEnergy_uncurry (N := N)
            (Ω := ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞))
            (w := truncatedCascadeWeight L)
            hf (measurable_truncatedCascadeWeight L) x.2.1 b u x')
          (Θ := fun _ τ => Ψ (τ 0, τ 1)) (fun _ => measurable_const))
        fun _ => by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_of_forall_norm_le zero_le_one fun τ => by
            simpa [Real.norm_eq_abs] using hΨb (τ 0, τ 1)
    rw [integral_prod _ hint_P0, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u_c => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun d => ?_)
    exact (integral_congr_ae (ae_of_all _ fun τ => by
      simp only [Ψ]; ring)).trans (integral_const_mul _ _)
  linarith [hnonneg, hμ_eq]

/-- **The time-derivative inequality at a minimizer** (OpenAI, (5.8) and the end of the proof of
Proposition 5.1): if `x` minimizes `cascadeComparisonFunctional` on `comparisonBox[r, m, α, H]`
with `0 < x.1`, then `V_q + δ` is at most the mean fresh-pattern free-energy increment. -/
theorem le_freshPattern_of_isMinOn_t {r N m : ℕ} (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} [Nonempty L] {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0}
    (hC : ∀ y, |f y| ≤ C) {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    (q : Fin (r + 1) → ℝ) (S_q V_q δ : ℝ) (enum : Fin m ↪ ℕ × ℕ) (pen : Fin m → ℝ)
    {α H : ℝ} {x : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ)}
    (hx : x ∈ comparisonBox[r, m, α, H])
    (hmin : IsMinOn (cascadeComparisonFunctional (N := N) ζ L f b q S_q V_q δ enum pen)
      comparisonBox[r, m, α, H] x)
    (ht0 : 0 < x.1) :
    V_q + δ ≤ ∫ a, ∫ z,
        Real.log (∫ σ, Real.exp (f patternField[N, σ.1, z])
          ∂enrichedGibbs[N, f, truncatedCascadeWeight L a.1, x.2.1, b,
            extend enum x.2.2 fun _ => (3 / 2 : ℝ), a.2.1, a.2.2])
        ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1)
        ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * x.1).toNNReal).prod enrichedLaw[N, L])) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  set u : ℕ × ℕ → ℝ := extend enum x.2.2 fun _ => (3 / 2 : ℝ)
  have hu : ∀ p, |u p| ≤ 2 := abs_extend_perturbation_le_two enum fun i => hx.2.2 i (Set.mem_univ _)
  set d := ∫ u_c, ∫ n, ∫ ω,
      (enrichedLogPartition f (truncatedCascadeWeight L u_c) x.2.1 b u (n + 1) ω -
        enrichedLogPartition f (truncatedCascadeWeight L u_c) x.2.1 b u n ω)
      ∂enrichedLaw[N, L] ∂poissonMeasure (N * x.1).toNNReal ∂cascadeLaw(ζ)
  have hder := hasDerivAt_cascadeTruncatedMeanLogPartition_t (N := N) (L := L) hN hζ0 hζ1 hmono
    hf hC hx.2.1.1 hx.2.1.2.1 hb hb0 hu ht0
  set Ψ : ℝ → ℝ := fun s =>
    cascadeComparisonFunctional (N := N) ζ L f b q S_q V_q δ enum pen (s, x.2.1, x.2.2)
  have hder_Ψ : HasDerivAt Ψ (-d + (V_q + δ)) x.1 := by
    have h1 := (hder.const_mul (-(N : ℝ)⁻¹)).add ((hasDerivAt_id x.1).mul_const (V_q + δ))
    have h2 := h1.add_const (-(2 : ℝ)⁻¹ * ∑ i : Fin (r + 1),
        (cascadePartition[r, ζ] (i.val + 1) - cascadePartition[r, ζ] i.val) * q i * x.2.1 i +
      S_q + ∑ j, pen j * (x.2.2 j - 3 / 2) ^ 2)
    have hval : -(N : ℝ)⁻¹ * ((N : ℝ) * d) + 1 * (V_q + δ) = -d + (V_q + δ) := by
      field_simp [hNpos.ne']
    rw [hval] at h2
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun s => by
      simp only [Ψ, cascadeComparisonFunctional, u, Pi.add_apply, id_eq, neg_mul,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]; ring)
  have hnonpos : -d + (V_q + δ) ≤ 0 := by
    refine le_of_tendsto hder_Ψ.tendsto_slope_zero_left ?_
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 ht0)] with s hs
    have hmem : (x.1 + s, x.2.1, x.2.2) ∈ comparisonBox[r, m, α, H] :=
      ⟨⟨by linarith [hs.1], by linarith [hs.2, hx.1.2]⟩, hx.2.1, hx.2.2⟩
    have hle : Ψ x.1 ≤ Ψ (x.1 + s) := hmin hmem
    have hinv : (s)⁻¹ ≤ 0 := inv_nonpos.2 hs.2.le
    have hsub : 0 ≤ Ψ (x.1 + s) - Ψ x.1 := sub_nonneg.2 hle
    change s⁻¹ • (Ψ (x.1 + s) - Ψ x.1) ≤ 0
    rw [smul_eq_mul]
    exact mul_nonpos_of_nonpos_of_nonneg hinv hsub
  have : ∀ a : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
      (ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ))),
      IsProbabilityMeasure (enrichedGibbs[N, f, truncatedCascadeWeight L a.1,
        x.2.1, b, u, a.2.1, a.2.2] : Measure ((Fin N → ℤˣ) × L)) :=
    fun _ => isProbabilityMeasure_tilted .of_finite
  set F : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
      (ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ))) → ℝ := fun a =>
    ∫ z, Real.log (∫ σ, Real.exp (f patternField[N, σ.1, z])
      ∂enrichedGibbs[N, f, truncatedCascadeWeight L a.1, x.2.1, b, u, a.2.1, a.2.2])
    ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1)
  have hFm := measurable_integral_log_integral_exp_patternField
    (measurable_enrichedGibbs_uncurry (N := N) hf (measurable_truncatedCascadeWeight L) x.2.1 b u)
    (s := Prod.fst) hf
  have hFbd : ∀ a, |F a| ≤ C := fun a => by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_forall_norm_le
      (ρ := Measure.pi fun _ : Fin N => gaussianReal 0 1) C.coe_nonneg fun z => by
        rw [Real.norm_eq_abs]
        exact abs_log_integral_exp_patternField_le (α := (Fin N → ℤˣ) × L) _ Prod.fst hf hC z
  have hd_eq : d = ∫ a, F a ∂(cascadeLaw(ζ).prod
      ((poissonMeasure (N * x.1).toNNReal).prod enrichedLaw[N, L])) := by
    rw [integral_prod F (integrable_of_measurable_bound hFm hFbd)]
    refine integral_congr_ae (ae_of_all _ fun u_c => ?_)
    dsimp only
    rw [integral_prod (fun q => F (u_c, q))
      (integrable_of_measurable_bound (hFm.comp measurable_prodMk_left) fun q => hFbd (u_c, q))]
    refine integral_congr_ae (ae_of_all _ fun n => ?_)
    exact integral_enrichedLogPartition_succ_sub_eq_freshPattern hf hC
      (truncatedCascadeWeight L u_c) x.2.1 b u n
  linarith [hnonpos, hd_eq]

end FaceAndDerivativeBounds

section UpperBound

private theorem tail_sum_eq_integral_stepPath {r : ℕ} {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {q : Fin (r + 1) → ℝ} (q0 : 0 ≤ q 0) (hqm : Monotone q) (j : Fin (r + 1)) :
    ∑ i : Fin (r + 1), (cascadePartition[r, ζ] (i.val + 1) - cascadePartition[r, ζ] i.val) *
        q i * (if j ≤ i then 1 else 0) =
      ∫ u in cascadePartition[r, ζ] j.val..1,
        stepPath (r + 1) cascadePartition[r, ζ] (extendFieldPath q) u := by
  have hstep := isStepPath_extendFieldPath hζ0 hζ1 hmono q0 hqm
  have hlast : cascadePartition[r, ζ] (r + 1) = 1 := by simp
  have heq' : ∫ u in cascadePartition[r, ζ] j.val..1,
      stepPath (r + 1) cascadePartition[r, ζ] (extendFieldPath q) u =
      ∑ i ∈ Ico j.val (r + 1), (cascadePartition[r, ζ] (i + 1) - cascadePartition[r, ζ] i) *
        extendFieldPath q (i + 1) := by
    have h1 := hstep.integral_eq_sum
      (c := fun i => extendFieldPath q (i + 1))
      (fun i hi u hu => hstep.stepPath_of_mem_Ico hi hu) (Nat.le_of_lt j.isLt)
    simpa only [hlast] using h1
  rw [heq']
  symm
  calc ∑ i ∈ Ico j.val (r + 1), (cascadePartition[r, ζ] (i + 1) - cascadePartition[r, ζ] i) *
        extendFieldPath q (i + 1)
      = ∑ i ∈ range (r + 1),
          if j.val ≤ i then
            (cascadePartition[r, ζ] (i + 1) - cascadePartition[r, ζ] i) *
              extendFieldPath q (i + 1)
          else 0 := by
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext i; simp [Finset.mem_Ico, Finset.mem_range, and_comm])
          fun _ _ => rfl
    _ = ∑ i : Fin (r + 1), (cascadePartition[r, ζ] (i.val + 1) - cascadePartition[r, ζ] i.val) *
          q i * (if j ≤ i then 1 else 0) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [extendFieldPath_succ]
        by_cases h : j.val ≤ i.val
        · have h' : j ≤ i := h
          rw [ite_eq_left h, ite_eq_left h', mul_one]
        · have h' : ¬ j ≤ i := h
          rw [ite_eq_right h, ite_eq_right h', mul_zero]

private theorem integral_perceptronFreeEnergy_le_mul {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0}
    (hC : ∀ y, |f y| ≤ C) {N : ℕ} (hN : N ≠ 0) (M : ℕ) :
    ∫ x, perceptronFreeEnergy f (fun a : Fin M => x a) ∂patternSeqLaw[N] ∈
      Set.Icc (-(C : ℝ) * M) ((C : ℝ) * M) := by
  have h1 := integral_perceptronFreeEnergy_mem_Icc (N := N) (M := M) hN
    (integrable_of_measurable_bound hf hC)
    (integrable_of_measurable_bound (Real.continuous_exp.measurable.comp hf)
      fun y => (abs_of_pos (Real.exp_pos _)).trans_le (Real.exp_le_exp.2 (abs_le.1 (hC y)).2))
  have hmean : -(C : ℝ) ≤ ∫ y, f y ∂gaussianReal 0 1 :=
    neg_le_of_abs_le (by
      have h := norm_integral_le_of_forall_norm_le (ρ := gaussianReal 0 1) (Y := f)
        C.coe_nonneg (fun y => by simpa [Real.norm_eq_abs] using hC y)
      simpa [Real.norm_eq_abs] using h)
  have hlog : Real.log (∫ y, Real.exp (f y) ∂gaussianReal 0 1) ≤ C :=
    (abs_le.1 (abs_log_integral_exp_le_of_ae_abs_le hf.aemeasurable (ae_of_all _ hC))).2
  have hpref := Measure.measurePreserving_prefixMap (Measure.pi fun _ : Fin N => gaussianReal 0 1) M
  have hrew : ∫ x, perceptronFreeEnergy f (fun a : Fin M => x a) ∂patternSeqLaw[N] =
      ∫ x, perceptronFreeEnergy f x ∂(Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
        gaussianReal 0 1) := by
    rw [← hpref.map_eq, integral_map hpref.measurable.aemeasurable]
    exact (Measurable.aestronglyMeasurable (by
      rw [show perceptronFreeEnergy f = fun x : Fin M → Fin N → ℝ =>
        Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
          Real.exp (∑ a : Fin M, f ((fun i => (√↑N)⁻¹ * ((σ i : ℤ) : ℝ)) ⬝ᵥ x a)))
        from funext (perceptronFreeEnergy_def f)]
      refine Real.measurable_log.comp (measurable_const.mul (Finset.measurable_sum _ fun σ _ =>
        Real.continuous_exp.measurable.comp (Finset.measurable_sum _ fun a _ => hf.comp ?_)))
      simp only [dotProduct]
      exact Finset.measurable_sum _ fun i _ => measurable_const.mul
        ((measurable_pi_apply i).comp (measurable_pi_apply a))))
  rw [hrew]
  exact ⟨by have : (0 : ℝ) ≤ M := Nat.cast_nonneg M; nlinarith [h1.1],
    by have : (0 : ℝ) ≤ M := Nat.cast_nonneg M; nlinarith [h1.2]⟩

/-- **Proposition 5.1 for a step path on a cascade partition** (OpenAI, (5.1)): for every bounded
measurable `f`, every `α > 0`, every sequence `M N` with `M N / N → α`, every step path `q` on a
cascade partition with `q (Fin.last r) < 1` and finite entropy, and every `η > 0`, eventually
`N⁻¹ 𝔼 F_N ≤ α V_f(q) + S_I(q) + η`. -/
theorem eventually_integral_perceptronFreeEnergy_le_cascade_stepPath {r : ℕ} {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {q : Fin (r + 1) → ℝ} (q0 : 0 ≤ q 0) (hqm : Monotone q) (hql : q (Fin.last r) < 1)
    (hS : isingEntropy (stepPath (r + 1) cascadePartition[r, ζ] (extendFieldPath q)) ≠ ⊤)
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C)
    {α : ℝ} (hα : 0 < α) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f (fun a : Fin (M N) => x a) ∂patternSeqLaw[N] ≤
        α * stepPathRecursion f 1 (r + 1) cascadePartition[r, ζ] (extendFieldPath q) +
          (isingEntropy (stepPath (r + 1) cascadePartition[r, ζ] (extendFieldPath q))).toReal +
          η := by
  by_contra hnot
  obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop (not_eventually.1 hnot)
  set S_q := (isingEntropy (stepPath (r + 1) cascadePartition[r, ζ] (extendFieldPath q))).toReal
  set V_q := stepPathRecursion f 1 (r + 1) cascadePartition[r, ζ] (extendFieldPath q)
  set δ := η / (8 * α)
  have hδ : 0 < δ := by positivity
  have hαδ : α * δ = η / 8 := by dsimp [δ]; field_simp [hα.ne']
  obtain ⟨H, hH_pos, hcap⟩ := exists_fieldCap_of_isMinOn hζ0 hζ1 hmono q0 hqm hql hS C V_q δ α η hη
  let a : ℕ → ℝ := fun N => √N * (N : ℝ) ^ (-(1 / 16 : ℝ))
  let s : ℕ → ℝ := fun N => (N : ℝ) ^ (-(1 / 4 : ℝ))
  let b : ℕ → ℕ × ℕ → ℝ := fun N p =>
    if Nat.pair p.1 p.2 ∈ Finset.Icc 1 N then a N * (1 / 2) ^ Nat.pair p.1 p.2 else 0
  let pen : ℕ → ℕ × ℕ → ℝ := fun _ p => (1 / 2) ^ Nat.pair p.1 p.2
  let enum : ∀ N, Fin N ↪ ℕ × ℕ := fun N =>
    ⟨fun i => Nat.unpair (i.val + 1), fun i j hij =>
      Fin.ext (by have := congrArg (fun p => Nat.pair p.1 p.2) hij; simpa using this)⟩
  obtain ⟨hs, ha2, has, hsa⟩ := tendsto_rpow_perturbation_scaling
    (γ := 1 / 16) (β := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨L, hL0, hGG⟩ := exists_ghirlandaGuerra_overlapArray_limit_of_isMinOn_dyadic
    hζ0 hζ1 hmono hf hC (a := a) (s := s) (b := b) (fun _ _ => rfl) (pen := pen) (fun _ _ => rfl)
    enum (fun _ _ => rfl) (fun _ => by positivity)
    ((eventually_gt_atTop 0).mono fun N hN => by
      have : (0 : ℝ) < N := Nat.cast_pos.2 hN; positivity)
    ((eventually_gt_atTop 0).mono fun N hN => by
      have : (0 : ℝ) < N := Nat.cast_pos.2 hN; positivity)
    hs ha2 has hsa (fun _ => q) (fun _ => S_q) (fun _ => V_q) (fun _ => δ) α H
  have hb_sum : ∀ N, Summable (b N) ∧ ∑' p, b N p ^ 2 ≤ 4 / 3 * a N ^ 2 := fun N =>
    summable_and_tsum_sq_le_of_abs_le_pow_pair
      (abs_le_of_eq_ite_pow_pair (by positivity) fun _ => rfl)
  have hb0 : ∀ N p, 0 ≤ b N p := fun N p => by simp only [b]; split_ifs <;> positivity
  have hmin_ex : ∀ N, ∃ x ∈ comparisonBox[r, N, α, H],
      IsMinOn (cascadeComparisonFunctional (N := N) ζ (L N) f (b N) q S_q V_q δ (enum N)
        (pen N ∘ enum N)) comparisonBox[r, N, α, H] x := fun N => by
    rcases eq_or_ne N 0 with rfl | hN
    · refine exists_isMinOn_enriched_box hα.le hH_pos.le ?_
      have hcont : Continuous (cascadeComparisonFunctional (N := 0) ζ (L 0) f (b 0) q S_q V_q δ
          (enum 0) (pen 0 ∘ enum 0)) := by
        have heq : cascadeComparisonFunctional (N := 0) ζ (L 0) f (b 0) q S_q V_q δ
            (enum 0) (pen 0 ∘ enum 0) = fun x =>
            -(2 : ℝ)⁻¹ * ∑ i : Fin (r + 1),
              (cascadePartition[r, ζ] (i.val + 1) - cascadePartition[r, ζ] i.val) *
                q i * x.2.1 i + S_q + x.1 * (V_q + δ) := by
          funext x; simp [cascadeComparisonFunctional]
        rw [heq]
        fun_prop
      exact hcont.continuousOn
    have : Nonempty (L N) := ⟨⟨_, (hL0 N).1⟩⟩
    exact exists_isMinOn_enriched_box hα.le hH_pos.le
      (continuousOn_cascadeComparisonFunctional hN hζ0 hζ1 hmono hf hC (hb_sum N).1 (hb0 N)
        q S_q V_q δ (enum N) (pen N ∘ enum N))
  choose x hx hmin using hmin_ex
  have hμ_prob : ∀ N, IsProbabilityMeasure
      (((cascadeLaw(ζ).prod ((poissonMeasure (N * (x N).1).toNNReal).prod
        enrichedLaw[N, L N])).bind fun q' => Measure.infinitePi fun _ : ℕ =>
          enrichedGibbs[N, f, truncatedCascadeWeight (L N) q'.1, (x N).2.1, b N,
            extend (enum N) (x N).2.2 fun _ => (3 / 2 : ℝ), q'.2.1, q'.2.2]).map
        fun σ l l' => ((N : ℝ)⁻¹ * ((fun i => (((σ l).1 i : ℤ) : ℝ)) ⬝ᵥ
          fun i => (((σ l').1 i : ℤ) : ℝ)),
          ((Fin.prefixOverlap (σ l).2.1 (σ l').2.1 : ℕ) + 1 : ℝ) / (r + 1))) := fun N => by
    have : Nonempty (L N) := ⟨⟨_, (hL0 N).1⟩⟩
    have : ∀ q' : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
        (ℕ × ((FieldDisorder N (L N) × JointPerturbDisorder N (L N)) × (ℕ → Fin N → ℝ))),
        IsProbabilityMeasure (enrichedGibbs[N, f, truncatedCascadeWeight (L N) q'.1,
          (x N).2.1, b N, extend (enum N) (x N).2.2 fun _ => (3 / 2 : ℝ), q'.2.1, q'.2.2] :
          Measure ((Fin N → ℤˣ) × L N)) := fun _ => isProbabilityMeasure_tilted .of_finite
    have hGm := measurable_enrichedGibbs_uncurry (N := N) hf
      (measurable_truncatedCascadeWeight (L N))
      (x N).2.1 (b N) (extend (enum N) (x N).2.2 fun _ => (3 / 2 : ℝ))
    have hprob_b : IsProbabilityMeasure
        ((cascadeLaw(ζ).prod ((poissonMeasure (N * (x N).1).toNNReal).prod
          enrichedLaw[N, L N])).bind fun q' => Measure.infinitePi fun _ : ℕ =>
            enrichedGibbs[N, f, truncatedCascadeWeight (L N) q'.1, (x N).2.1, b N,
              extend (enum N) (x N).2.2 fun _ => (3 / 2 : ℝ), q'.2.1, q'.2.2]) := by
      refine ⟨?_⟩
      rw [Measure.bind_apply .univ (Measure.measurable_infinitePi_const hGm).aemeasurable]
      simp
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_array_of_uncurry (K := fun a a' : (Fin N → ℤˣ) × L N =>
        ((N : ℝ)⁻¹ * ((fun i => ((a.1 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((a'.1 i : ℤ) : ℝ)),
          ((Fin.prefixOverlap a.2.1 a'.2.1 : ℕ) + 1 : ℝ) / (r + 1)))
        (measurable_of_finite _)).aemeasurable).2 hprob_b
  let μ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ) := fun N => ⟨_, hμ_prob N⟩
  have hμ_eq : ∀ N, (μ N : Measure (ℕ → ℕ → ℝ × ℝ)) =
      (((cascadeLaw(ζ).prod ((poissonMeasure (N * (x N).1).toNNReal).prod
        enrichedLaw[N, L N])).bind fun q' => Measure.infinitePi fun _ : ℕ =>
          enrichedGibbs[N, f, truncatedCascadeWeight (L N) q'.1, (x N).2.1, b N,
            extend (enum N) (x N).2.2 fun _ => (3 / 2 : ℝ), q'.2.1, q'.2.2]).map
        fun σ l l' => ((N : ℝ)⁻¹ * ((fun i => (((σ l).1 i : ℤ) : ℝ)) ⬝ᵥ
          fun i => (((σ l').1 i : ℤ) : ℝ)),
          ((Fin.prefixOverlap (σ l).2.1 (σ l').2.1 : ℕ) + 1 : ℝ) / (r + 1))) := fun _ => rfl
  -- extract a weakly convergent subsequence along `φ`
  have hK := isCompact_setOf_posSemidef_pair_diag_mem (T := ℕ)
    (B₁ := fun _ => ({1} : Set ℝ)) (B₂ := fun _ => ({1} : Set ℝ))
    (fun _ => isCompact_singleton) (fun _ => isCompact_singleton)
  let φ' : ℕ → ℕ := fun k => φ (k + 1)
  have hφ'_ne : ∀ k, φ' k ≠ 0 := fun k => Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _)
    (hφ_mono (Nat.zero_lt_succ k)))
  have hoverlap : ∀ N, N ≠ 0 →
      (∀ᵐ A ∂(((cascadeLaw(ζ).prod ((poissonMeasure (N * (x N).1).toNNReal).prod
        enrichedLaw[N, L N])).bind fun q' => Measure.infinitePi fun _ : ℕ =>
          enrichedGibbs[N, f, truncatedCascadeWeight (L N) q'.1, (x N).2.1, b N,
            extend (enum N) (x N).2.2 fun _ => (3 / 2 : ℝ), q'.2.1, q'.2.2]).map
        fun σ l l' => ((N : ℝ)⁻¹ * ((fun i => (((σ l).1 i : ℤ) : ℝ)) ⬝ᵥ
          fun i => (((σ l').1 i : ℤ) : ℝ)),
          ((Fin.prefixOverlap (σ l).2.1 (σ l').2.1 : ℕ) + 1 : ℝ) / (r + 1))),
        (Matrix.of fun l l' => (A l l').1).PosSemidef ∧
        (Matrix.of fun l l' => (A l l').2).PosSemidef ∧
        ∀ l, (A l l).1 ∈ ({1} : Set ℝ) ∧ (A l l).2 ∈ ({1} : Set ℝ)) ∧
      ∀ e : ℕ → ℕ, Injective e →
        ((((cascadeLaw(ζ).prod ((poissonMeasure (N * (x N).1).toNNReal).prod
          enrichedLaw[N, L N])).bind fun q' => Measure.infinitePi fun _ : ℕ =>
            enrichedGibbs[N, f, truncatedCascadeWeight (L N) q'.1, (x N).2.1, b N,
              extend (enum N) (x N).2.2 fun _ => (3 / 2 : ℝ), q'.2.1, q'.2.2]).map
          fun σ l l' => ((N : ℝ)⁻¹ * ((fun i => (((σ l).1 i : ℤ) : ℝ)) ⬝ᵥ
            fun i => (((σ l').1 i : ℤ) : ℝ)),
            ((Fin.prefixOverlap (σ l).2.1 (σ l').2.1 : ℕ) + 1 : ℝ) / (r + 1))).map
          fun A l l' => A (e l) (e l')) = _ := fun N hN => by
    have : Nonempty (L N) := ⟨⟨_, (hL0 N).1⟩⟩
    have : ∀ q' : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
        (ℕ × ((FieldDisorder N (L N) × JointPerturbDisorder N (L N)) × (ℕ → Fin N → ℝ))),
        IsProbabilityMeasure (enrichedGibbs[N, f, truncatedCascadeWeight (L N) q'.1,
          (x N).2.1, b N, extend (enum N) (x N).2.2 fun _ => (3 / 2 : ℝ), q'.2.1, q'.2.2] :
          Measure ((Fin N → ℤˣ) × L N)) := fun _ => isProbabilityMeasure_tilted .of_finite
    exact (overlapArray_ae_mem_and_exchangeable hN
      (measurable_enrichedGibbs_uncurry hf (measurable_truncatedCascadeWeight (L N))
        (x N).2.1 (b N) (extend (enum N) (x N).2.2 fun _ => (3 / 2 : ℝ))) rfl).2
  have hsub := exists_tendsto_exchangeable_arrays hK (fun k => μ (φ' k))
    (fun k => (hoverlap (φ' k) (hφ'_ne k)).1)
    (fun k e he => (hoverlap (φ' k) (hφ'_ne k)).2 e e.injective)
  obtain ⟨ψ, ν, hψ_mono, hν_lim, -, -⟩ := hsub
  let idx : ℕ → ℕ := φ' ∘ ψ
  have hidx_ne : ∀ k, idx k ≠ 0 := fun k => hφ'_ne (ψ k)
  have hidx_top : Tendsto idx atTop atTop :=
    ((hφ_mono.comp (strictMono_id.add_const 1)).comp hψ_mono).tendsto_atTop
  have : (Filter.map idx atTop).NeBot := Filter.map_neBot
  have hν_lim' : Tendsto μ (Filter.map idx atTop) (𝓝 ν) := hν_lim
  obtain ⟨hgg, hT, hexch, hpsd⟩ := hGG x hx hmin μ hμ_eq (Filter.map idx atTop) hidx_top ν hν_lim'
  obtain ⟨p, hp, htail⟩ := exists_isQuantilePath_integral_spin_mul_indicator_eq hζ0 hζ1 hmono
    hgg hT hexch hpsd
  -- face bounds hold for all large `k`
  have hpo_err : Tendsto (fun N : ℕ => (C : ℝ) * (√α / √N + |α - (M N : ℝ) / N|)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => √α / √(N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun N : ℕ => |α - (M N : ℝ) / N|) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := α)).sub hM).abs
    simpa using (h1.add h2).const_mul (C : ℝ)
  have hsmall_ev : ∀ᶠ N : ℕ in atTop,
      (N : ℝ)⁻¹ * (1 + 2 * ∑' p, b N p ^ 2) < min (η / 2) 1 := by
    have h0 : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ + 8 / 3 * (a N ^ 2 / N)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hadd := hinv.add (ha2.const_mul (8 / 3))
      simpa only [add_zero, mul_zero, a] using hadd
    filter_upwards [eventually_gt_atTop 0,
      h0.eventually (gt_mem_nhds (lt_min (half_pos hη) one_pos))] with N hN hlt
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
    calc (N : ℝ)⁻¹ * (1 + 2 * ∑' p, b N p ^ 2)
        ≤ (N : ℝ)⁻¹ * (1 + 2 * (4 / 3 * a N ^ 2)) := by gcongr; exact (hb_sum N).2
      _ = (N : ℝ)⁻¹ + 8 / 3 * (a N ^ 2 / N) := by field_simp [hNpos.ne']; ring
      _ < min (η / 2) 1 := hlt
  have htest_ev : ∀ᶠ k : ℕ in atTop,
      cascadeComparisonFunctional (N := idx k) ζ (L (idx k)) f (b (idx k)) q S_q V_q δ
        (enum (idx k)) (pen (idx k) ∘ enum (idx k)) (α, 0, fun _ => (3 / 2 : ℝ)) ≤ -(η / 2) := by
    filter_upwards [hidx_top (hpo_err.eventually (ge_mem_nhds (by positivity : 0 < η / 4)))]
      with k hpo
    have hN : idx k ≠ 0 := hidx_ne k
    have hNpos : (0 : ℝ) < idx k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
    have : Nonempty (L (idx k)) := ⟨⟨_, (hL0 (idx k)).1⟩⟩
    have hviol : α * V_q + S_q + η <
        (idx k : ℝ)⁻¹ * ∫ y, perceptronFreeEnergy f (fun a : Fin (M (idx k)) => y a)
          ∂patternSeqLaw[idx k] := by
      dsimp only [idx, φ']
      exact lt_of_not_ge (hφ (ψ k + 1))
    have hcp := abs_integral_poissonMeasure_perceptronFreeEnergy_sub_le (N := idx k)
      patternSeqLaw[idx k] (x := fun j y => y j) hf hC (fun j => measurable_pi_apply j)
      ((idx k : ℝ) * α).toNNReal (M (idx k))
    have habs : |(idx k : ℝ) * α - M (idx k)| =
        idx k * |α - (M (idx k) : ℝ) / idx k| := by
      rw [show (idx k : ℝ) * |α - (M (idx k) : ℝ) / idx k| =
        |(idx k : ℝ)| * |α - (M (idx k) : ℝ) / idx k| by rw [abs_of_pos hNpos], ← abs_mul]
      exact congrArg abs (by field_simp [hNpos.ne'])
    have hsq : (idx k : ℝ)⁻¹ * √((idx k : ℝ) * α) = √α / √(idx k : ℝ) := by
      rw [Real.sqrt_mul hNpos.le, ← div_eq_inv_mul,
        div_eq_div_iff hNpos.ne' (Real.sqrt_ne_zero'.2 hNpos)]
      calc √(idx k : ℝ) * √α * √(idx k : ℝ)
          = √α * (√(idx k : ℝ) * √(idx k : ℝ)) := by ring
        _ = √α * idx k := by rw [Real.mul_self_sqrt hNpos.le]
    have hcp' : (idx k : ℝ)⁻¹ * (∫ y, perceptronFreeEnergy f (fun a : Fin (M (idx k)) => y a)
        ∂patternSeqLaw[idx k] - ∫ n, ∫ y, perceptronFreeEnergy f (fun a : Fin n => y a)
          ∂patternSeqLaw[idx k] ∂poissonMeasure ((idx k : ℝ) * α).toNNReal) ≤
        (C : ℝ) * (√α / √(idx k : ℝ) + |α - (M (idx k) : ℝ) / idx k|) := by
      calc _ ≤ (idx k : ℝ)⁻¹ * ((C : ℝ) * (√((idx k : ℝ) * α) +
              |(idx k : ℝ) * α - M (idx k)|)) := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hNpos.le)
            rw [abs_sub_comm] at hcp
            have hnn : (((idx k : ℝ) * α).toNNReal : ℝ) = (idx k : ℝ) * α :=
              Real.coe_toNNReal _ (by positivity)
            simpa only [hnn] using (abs_le.1 hcp).2
        _ = (C : ℝ) * ((idx k : ℝ)⁻¹ * √((idx k : ℝ) * α) +
              (idx k : ℝ)⁻¹ * |(idx k : ℝ) * α - M (idx k)|) := by ring
        _ = (C : ℝ) * (√α / √(idx k : ℝ) + |α - (M (idx k) : ℝ) / idx k|) := by
            rw [hsq, habs, inv_mul_cancel_left₀ hNpos.ne']
    change (C : ℝ) * (√α / √(idx k : ℝ) + |α - (M (idx k) : ℝ) / idx k|) ≤ η / 4 at hpo
    linarith [cascadeComparisonFunctional_test_le (N := idx k) (L := L (idx k)) hN hζ0 hζ1 hmono hf
      hC (hb_sum (idx k)).1 (hb0 (idx k)) q S_q V_q δ (enum (idx k)) (pen (idx k) ∘ enum (idx k))
      hα.le, hviol, hcp', hpo, hαδ]
  have hint_ev : ∀ᶠ k : ℕ in atTop, 0 < (x (idx k)).1 ∧ (x (idx k)).2.1 (Fin.last r) < H := by
    filter_upwards [hidx_top hsmall_ev, htest_ev] with k hsm hte
    exact hcap (hidx_ne k) (hL0 (idx k)).1 ((hL0 (idx k)).2 (hidx_ne k)) hf hC
      (hb_sum (idx k)).1 (hb0 (idx k)) (enum (idx k)) (fun _ => by dsimp [pen]; positivity) hsm hte
      (x (idx k)) (hx (idx k)) (hmin (idx k))
  -- Step 1: pass (5.7) to the limit to get (5.20) and `V_f(p) ≤ V_q`
  have hVp_le : monotonePathRecursion f 1 p ≤ V_q := by
    have hstep := isStepPath_extendFieldPath hζ0 hζ1 hmono q0 hqm
    have hlast_le : extendFieldPath q (r + 1) ≤ 1 := by
      simpa [Fin.last] using (extendFieldPath_succ q (Fin.last r)).trans_le hql.le
    refine monotonePathRecursion_le_stepPathRecursion_of_forall_node hf
      (isBigO_one_add_abs_of_forall_abs_le hC) hstep hlast_le
      hp.isMonotonePath fun j hj => ?_
    rcases hj.eq_or_lt with rfl | hjlt
    · simp
    · let jf : Fin (r + 1) := ⟨j, hjlt⟩
      let Sfin : Finset ℝ := univ.image fun i : Fin (r + 1) => ((i.val + 1 : ℕ) : ℝ) / (r + 1 : ℝ)
      have hconv := (ProbabilityMeasure.tendsto_integral_mul_comp_of_ae_mem_finset hν_lim
        (g₁ := fun B : ℕ → ℕ → ℝ × ℝ => (B 0 1).1) (by fun_prop) (K := 1)
        (.of_forall fun k => by
          have : Nonempty (L (idx k)) := ⟨⟨_, (hL0 (idx k)).1⟩⟩
          change ∀ᵐ B ∂(μ (idx k) : Measure (ℕ → ℕ → ℝ × ℝ)), |(B 0 1).1| ≤ 1
          rw [hμ_eq (idx k)]
          exact (ae_map_iff (measurable_array_of_uncurry
              (K := fun a a' : (Fin (idx k) → ℤˣ) × L (idx k) =>
              ((idx k : ℝ)⁻¹ * ((fun i => ((a.1 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((a'.1 i : ℤ) : ℝ)),
                ((Fin.prefixOverlap a.2.1 a'.2.1 : ℕ) + 1 : ℝ) / (r + 1)))
              (measurable_of_finite _)).aemeasurable
            (measurableSet_le (f := fun B : ℕ → ℕ → ℝ × ℝ => |(B 0 1).1|) (by fun_prop)
              measurable_const)).2
            (ae_of_all _ fun σ : ℕ → (Fin (idx k) → ℤˣ) × L (idx k) =>
              abs_inv_mul_units_dotProduct_le_one (by simp) (σ 0).1 (σ 1).1))
        (g₂ := fun B : ℕ → ℕ → ℝ × ℝ => (B 0 1).2) (by fun_prop) (S := Sfin)
        (.of_forall fun k => by
          have : Nonempty (L (idx k)) := ⟨⟨_, (hL0 (idx k)).1⟩⟩
          change ∀ᵐ B ∂(μ (idx k) : Measure (ℕ → ℕ → ℝ × ℝ)), (B 0 1).2 ∈ (Sfin : Set ℝ)
          rw [hμ_eq (idx k)]
          exact (ae_map_iff (measurable_array_of_uncurry
              (K := fun a a' : (Fin (idx k) → ℤˣ) × L (idx k) =>
              ((idx k : ℝ)⁻¹ * ((fun i => ((a.1 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((a'.1 i : ℤ) : ℝ)),
                ((Fin.prefixOverlap a.2.1 a'.2.1 : ℕ) + 1 : ℝ) / (r + 1)))
              (measurable_of_finite _)).aemeasurable
            (Sfin.finite_toSet.isClosed.measurableSet.preimage
              (by fun_prop : Measurable fun B : ℕ → ℕ → ℝ × ℝ => (B 0 1).2))).2
            (ae_of_all _ fun σ : ℕ → (Fin (idx k) → ℤˣ) × L (idx k) => by
              refine Finset.mem_coe.2 ?_
              simp only [Sfin, Finset.mem_image, Finset.mem_univ, true_and]
              exact ⟨Fin.prefixOverlap (σ 0).2.1 (σ 1).2.1, by push_cast; rfl⟩))
        (fun y => if ((j + 1 : ℕ) : ℝ) / (r + 1 : ℝ) ≤ y then 1 else 0)).2
      have hle_lim : ∑ i : Fin (r + 1),
          (cascadePartition[r, ζ] (i.val + 1) - cascadePartition[r, ζ] i.val) *
            q i * (if jf ≤ i then 1 else 0) ≤
          ∫ B : ℕ → ℕ → ℝ × ℝ,
            (B 0 1).1 * (if ((j + 1 : ℕ) : ℝ) / (r + 1 : ℝ) ≤ (B 0 1).2 then 1 else 0) ∂ν :=
        ge_of_tendsto hconv (hint_ev.mono fun k hk => by
          have : Nonempty (L (idx k)) := ⟨⟨_, (hL0 (idx k)).1⟩⟩
          exact sum_tail_le_integral_overlap_of_isMinOn (hidx_ne k) hζ0 hζ1 hmono hf hC
            (hb_sum (idx k)).1 (hb0 (idx k)) q S_q V_q δ (enum (idx k)) (pen (idx k) ∘ enum (idx k))
            (hx (idx k)) (hmin (idx k)) hk.2 jf (hμ_eq (idx k)))
      rw [tail_sum_eq_integral_stepPath hζ0 hζ1 hmono q0 hqm jf] at hle_lim
      exact hle_lim.trans_eq (htail j hj)
  -- Step 2: pass the `t`-derivative (5.8) to the limit using Lemma 4.8 to get `V_q + δ ≤ V_f(p)`
  have : ∀ k, Nonempty (L (idx k)) := fun k => ⟨⟨_, (hL0 (idx k)).1⟩⟩
  have : ∀ k (a : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
      (ℕ × ((FieldDisorder (idx k) (L (idx k)) × JointPerturbDisorder (idx k) (L (idx k))) ×
        (ℕ → Fin (idx k) → ℝ)))),
      IsProbabilityMeasure (enrichedGibbs[idx k, f, truncatedCascadeWeight (L (idx k)) a.1,
        (x (idx k)).2.1, b (idx k), extend (enum (idx k)) (x (idx k)).2.2 fun _ => (3 / 2 : ℝ),
        a.2.1, a.2.2] : Measure ((Fin (idx k) → ℤˣ) × L (idx k))) :=
    fun _ _ => isProbabilityMeasure_tilted .of_finite
  have hfresh := tendsto_integral_log_integral_exp_monotonePathRecursion hf
    (isBigO_one_add_abs_of_forall_abs_le hC)
    (ι := ℕ) (l := atTop)
    (S := fun k => (Fin (idx k) → ℤˣ) × L (idx k))
    (A := fun k => ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
      (ℕ × ((FieldDisorder (idx k) (L (idx k)) × JointPerturbDisorder (idx k) (L (idx k))) ×
        (ℕ → Fin (idx k) → ℝ))))
    (Ω := fun k => Fin (idx k) → ℝ)
    (q := fun k x y => (idx k : ℝ)⁻¹ * ((fun i => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ
      fun i => ((y.1 i : ℤ) : ℝ)))
    (fun _ => measurable_of_finite _)
    (fun k σ => inv_mul_units_dotProduct_self (by simp) (Nat.cast_ne_zero.2 (hidx_ne k)) σ.1)
    (μ := fun k => cascadeLaw(ζ).prod ((poissonMeasure ((idx k : ℝ) * (x (idx k)).1).toNNReal).prod
      enrichedLaw[idx k, L (idx k)]))
    (G := fun k a => enrichedGibbs[idx k, f, truncatedCascadeWeight (L (idx k)) a.1,
      (x (idx k)).2.1, b (idx k), extend (enum (idx k)) (x (idx k)).2.2 fun _ => (3 / 2 : ℝ),
      a.2.1, a.2.2])
    (fun k => measurable_enrichedGibbs_uncurry hf (measurable_truncatedCascadeWeight (L (idx k)))
      (x (idx k)).2.1 (b (idx k)) (extend (enum (idx k)) (x (idx k)).2.2 fun _ => (3 / 2 : ℝ)))
    (P := fun k => Measure.pi fun _ : Fin (idx k) => gaussianReal 0 1)
    (g := fun k σ z => patternField[idx k, σ.1, z])
    (fun k => measurable_from_prod_countable_right fun σ => by
      simp only [Function.uncurry]; fun_prop)
    (fun k => ⟨fun I => hasGaussianLaw_dotProduct_family
      fun (σ : I) (j : Fin (idx k)) => (√(idx k : ℝ))⁻¹ * ((σ.1.1 j : ℤ) : ℝ)⟩)
    (fun k σ => integral_dotProduct_pi_gaussianReal _)
    (fun k σ τ => by
      rw [integral_dotProduct_mul_dotProduct_pi_gaussianReal]
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)])
    (Λ := fun k => (μ (idx k)).map fun B l l' => (B l l').1)
    (fun k => by
      change (μ (idx k) : Measure (ℕ → ℕ → ℝ × ℝ)).map (fun B l l' => (B l l').1) = _
      rw [hμ_eq (idx k),
        Measure.map_map (by fun_prop)
          (measurable_array_of_uncurry (K := fun a a' : (Fin (idx k) → ℤˣ) × L (idx k) =>
            ((idx k : ℝ)⁻¹ * ((fun i => ((a.1 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((a'.1 i : ℤ) : ℝ)),
              ((Fin.prefixOverlap a.2.1 a'.2.1 : ℕ) + 1 : ℝ) / (r + 1)))
            (measurable_of_finite _))]
      rfl)
    (((ProbabilityMeasure.continuous_map (by fun_prop :
      Continuous fun (B : ℕ → ℕ → ℝ × ℝ) l l' => (B l l').1)).tendsto ν).comp hν_lim)
    (isGhirlandaGuerraOverlapLaw_map_fst hgg hexch
      (hpsd.mono fun B h => ⟨h.1, fun l => (h.2.2 l).1⟩))
    hp
  have hle_Vp : V_q + δ ≤ monotonePathRecursion f 1 p :=
    ge_of_tendsto hfresh (hint_ev.mono fun k hk => by
      have : Nonempty (L (idx k)) := ⟨⟨_, (hL0 (idx k)).1⟩⟩
      exact le_freshPattern_of_isMinOn_t (hidx_ne k) hζ0 hζ1 hmono hf hC
        (hb_sum (idx k)).1 (hb0 (idx k)) q S_q V_q δ (enum (idx k)) (pen (idx k) ∘ enum (idx k))
        (hx (idx k)) (hmin (idx k)) hk.1)
  linarith

/-- **Proposition 5.1 for an arbitrary step path** `q` with `q k < 1` and finite entropy. -/
theorem eventually_integral_perceptronFreeEnergy_le_stepPath {k : ℕ} {ζ q : ℕ → ℝ}
    (hq : IsStepPath k ζ q) (hql : q k < 1) (hS : isingEntropy (stepPath k ζ q) ≠ ⊤)
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C)
    {α : ℝ} (hα : 0 < α) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f (fun a : Fin (M N) => x a) ∂patternSeqLaw[N] ≤
        α * stepPathRecursion f 1 k ζ q + (isingEntropy (stepPath k ζ q)).toReal + η := by
  rcases Nat.exists_eq_succ_of_ne_zero (by have := hq.one_le; omega : k ≠ 0) with ⟨r, rfl⟩
  let ζ' : ℕ → ℝ := fun p => ζ (p + 1)
  let q' : Fin (r + 1) → ℝ := fun i => q (i.val + 1)
  have hζ0 : ∀ p < r, 0 < ζ' p := fun p hp => by
    rw [← hq.weight_zero]
    exact hq.strictMonoOn_weight (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) (by omega)
  have hζ1 : ∀ p < r, ζ' p < 1 := fun p hp => by
    rw [← hq.weight_last]
    exact hq.strictMonoOn_weight (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) (by omega)
  have hmono : StrictMonoOn ζ' (Set.Iio r) := fun a ha b hb hab =>
    hq.strictMonoOn_weight (mem_Iic.2 (by rw [Set.mem_Iio] at ha; omega))
      (mem_Iic.2 (by rw [Set.mem_Iio] at hb; omega)) (by omega)
  have hq0 : 0 ≤ q' 0 := hq.value_nonneg (by omega)
  have hqm : Monotone q' := fun a b hab =>
    hq.monotoneOn_value (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) (by omega)
  have hql' : q' (Fin.last r) < 1 := hql
  have hζ_eq : ∀ i ≤ r + 1, cascadePartition[r, ζ'] i = ζ i := fun i hi => by
    rcases eq_or_ne i 0 with rfl | hi0
    · simpa using hq.weight_zero.symm
    · rcases hi.eq_or_lt with rfl | hilt
      · simpa using hq.weight_last.symm
      · simp [hi0, show i ≤ r by omega, ζ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)]
  have hq_eq : ∀ i ≤ r + 1, extendFieldPath q' i = q i := fun i hi => by
    rcases eq_or_ne i 0 with rfl | hi0
    · simpa [extendFieldPath_zero] using hq.value_zero.symm
    · simp only [extendFieldPath, hi0, ↓reduceIte, hi, ↓reduceDIte, q',
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)]
  have hpath : stepPath (r + 1) cascadePartition[r, ζ'] (extendFieldPath q') =
      stepPath (r + 1) ζ q := by
    funext u
    simp only [stepPath_def]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [show (if i = 0 then (0 : ℝ) else if i ≤ r then ζ' (i - 1) else 1) = ζ i from hζ_eq i hi'.le,
      hq_eq i hi'.le, hq_eq (i + 1) hi']
  have hrec : stepPathRecursion f 1 (r + 1) cascadePartition[r, ζ'] (extendFieldPath q') =
      stepPathRecursion f 1 (r + 1) ζ q := by
    have hst := isStepPath_extendFieldPath hζ0 hζ1 hmono hq0 hqm
    exact stepPathRecursion_eq_of_ae_eq hf (isBigO_one_add_abs_of_forall_abs_le hC) hst hq
      (by rw [hq_eq (r + 1) le_rfl]; exact hql.le) hql.le (ae_of_all _ fun u => congrFun hpath u)
  rw [← hpath, ← hrec]
  exact eventually_integral_perceptronFreeEnergy_le_cascade_stepPath hζ0 hζ1 hmono hq0 hqm hql'
    (hpath ▸ hS) hf hC hα hM hη

/-- **Proposition 5.1 (Upper bound)** (OpenAI, (5.1)): for every bounded measurable activation `f`,
every `α ≥ 0`, every sequence `M N` with `M N / N → α`, and every `ε > 0`, eventually
`N⁻¹ 𝔼 log (2⁻ᴺ ∑_σ exp (∑_{j < M N} f(N⁻¹/² σ · g_j))) ≤ perceptronParisiValue f α + ε`. -/
theorem eventually_integral_perceptronFreeEnergy_le {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0}
    (hC : ∀ y, |f y| ≤ C) {α : ℝ} (hα : 0 ≤ α) {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f (fun a : Fin (M N) => x a) ∂patternSeqLaw[N] ≤
        perceptronParisiValue f α + ε := by
  have hO := isBigO_one_add_abs_of_forall_abs_le hC
  rcases hα.eq_or_lt with rfl | hαpos
  · have hP0 : perceptronParisiValue f 0 = 0 := le_antisymm
      (by simpa using perceptronParisiValue_le hf hO le_rfl)
      (by simpa using neg_mul_le_perceptronParisiValue hf hC le_rfl)
    rw [hP0, zero_add]
    have hlim : Tendsto (fun N : ℕ => (C : ℝ) * ((M N : ℝ) / N)) atTop (𝓝 0) := by
      simpa using hM.const_mul (C : ℝ)
    filter_upwards [eventually_gt_atTop 0, hlim.eventually (ge_mem_nhds hε)] with N hN hle
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
    calc (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f (fun a : Fin (M N) => x a) ∂patternSeqLaw[N]
        ≤ (N : ℝ)⁻¹ * ((C : ℝ) * M N) := mul_le_mul_of_nonneg_left
          (integral_perceptronFreeEnergy_le_mul hf hC hN.ne' (M N)).2 (inv_nonneg.2 hNpos.le)
      _ = (C : ℝ) * ((M N : ℝ) / N) := by ring
      _ ≤ ε := hle
  · have hlt : (⨅ (k : ℕ) (ζ : ℕ → ℝ) (q : ℕ → ℝ) (_ : IsStepPath k ζ q) (_ : q k < 1),
        ((α * stepPathRecursion f 1 k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q)) <
        ((perceptronParisiValue f α + ε / 2 : ℝ) : EReal) := by
      rw [iInf_isStepPath_lt_one_eq hf hO α, ← coe_perceptronParisiValue hf hO hαpos.le]
      exact EReal.coe_lt_coe_iff.2 (by linarith)
    simp only [iInf_lt_iff] at hlt
    obtain ⟨k, ζ, q, hq, hql, hval⟩ := hlt
    have hS : isingEntropy (stepPath k ζ q) ≠ ⊤ := fun htop => by
      rw [htop, EReal.coe_add_top] at hval
      exact not_top_lt hval
    have hvr : α * stepPathRecursion f 1 k ζ q + (isingEntropy (stepPath k ζ q)).toReal <
        perceptronParisiValue f α + ε / 2 := by
      have hcoe : ((α * stepPathRecursion f 1 k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q) =
          ((α * stepPathRecursion f 1 k ζ q + (isingEntropy (stepPath k ζ q)).toReal : ℝ) :
            EReal) := by
        rw [EReal.coe_add, EReal.coe_toReal hS
          (EReal.bot_lt_zero.trans_le (isingEntropy_nonneg _)).ne']
      rw [hcoe] at hval
      exact EReal.coe_lt_coe_iff.1 hval
    filter_upwards [eventually_integral_perceptronFreeEnergy_le_stepPath hq hql hS hf hC hαpos hM
      (half_pos hε)] with N hN
    linarith

/-- **Proposition 5.1 in `limsup` form** (OpenAI, (5.1)):
`limsup_{N → ∞} N⁻¹ 𝔼 F_N ≤ perceptronParisiValue f α`. -/
theorem limsup_integral_perceptronFreeEnergy_le {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0}
    (hC : ∀ y, |f y| ≤ C) {α : ℝ} (hα : 0 ≤ α) {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Filter.limsup (fun N : ℕ =>
      (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f (fun a : Fin (M N) => x a) ∂patternSeqLaw[N]) atTop ≤
      perceptronParisiValue f α := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_eventually_le atTop (x := -((C : ℝ) * (α + 1))) ?_)
    (eventually_integral_perceptronFreeEnergy_le hf hC hα hM hε)
  filter_upwards [eventually_gt_atTop 0,
    hM.eventually (ge_mem_nhds (by linarith : α < α + 1))] with N hN hMN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h1 := (integral_perceptronFreeEnergy_le_mul hf hC hN.ne' (M N)).1
  calc -((C : ℝ) * (α + 1))
      ≤ -((C : ℝ) * ((M N : ℝ) / N)) := neg_le_neg (mul_le_mul_of_nonneg_left hMN C.coe_nonneg)
    _ = (N : ℝ)⁻¹ * (-(C : ℝ) * M N) := by ring
    _ ≤ (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f (fun a : Fin (M N) => x a) ∂patternSeqLaw[N] :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hNpos.le)

end UpperBound

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.DerivSign
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedTilted
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.InfinitePiUpdate
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Portmanteau
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.GhirlandaGuerraAtMinimizers
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue

/-!
# The upper bound for the Ising perceptron (Proposition 5.1)

This file assembles the enriched affine comparison argument of OpenAI Section 5 to prove the upper
bound on the mean free energy per spin of the Ising random perceptron. Each pattern may have its own
random activation function: it consists of a type `θ_j` with the law `ν` and an independent Gaussian
vector `g_j`, and `f` is a jointly measurable bounded family of activation functions. For every
`α ≥ 0`, and every sequence of pattern counts `M N` with `M N / N → α`,

`limsup_{N → ∞} N⁻¹ 𝔼 log (2⁻ᴺ ∑_σ exp (∑_{j < M N} f θ_j (N⁻¹/² σ · g_j)))` is at most
`randomPerceptronParisiValue ν f α`.

The comparison argument itself uses only that the patterns are independent with the same law on an
arbitrary space and have bounded energies. The Gaussian vectors are used once, in the limit of the
mean free energy of one fresh pattern. One activation function is the case of one type.

## Main results

* `SpinGlasses.integral_enrichedLogPartition_succ_sub_eq_freshPattern`: the one-pattern increment
  in the time derivative (5.8) is the mean log Gibbs average of one fresh pattern.
* `SpinGlasses.eventually_integral_isingPatternFreeEnergy_le_stepPath`: for every step path `q`
  with `q k < 1` and finite entropy, `N⁻¹ 𝔼 F_N ≤ α ∫ θ, V_{f θ}(q) ∂ν + S_I(q) + η` eventually.
* `SpinGlasses.eventually_integral_isingPatternFreeEnergy_le`,
  `SpinGlasses.limsup_integral_isingPatternFreeEnergy_le`: the upper bound for patterns with random
  activation functions.
* `SpinGlasses.eventually_integral_perceptronFreeEnergy_le`,
  `SpinGlasses.limsup_integral_perceptronFreeEnergy_le`: Proposition 5.1, for one activation
  function.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 5, Proposition 5.1,
  Lemmas 5.3–5.6, (5.1), (5.7)–(5.9), (5.11), (5.20)–(5.21).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function Filter Topology Set Asymptotics
open scoped Matrix NNReal ENNReal

namespace SpinGlasses

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ρ : Measure 𝒳} [IsProbabilityMeasure ρ]

section FreshPatternIncrement

/-- **The one-pattern increment in (5.8) is the mean free energy of one fresh pattern.** Adding the
`n`-th pattern to `enrichedLogPartition` shifts it by `log ⟨exp f(σ, z)⟩`, where `z` is
an independent pattern with the same law, because the Gibbs measure depends only on the
first `n` patterns. -/
theorem integral_enrichedLogPartition_succ_sub_eq_freshPattern {r N : ℕ} {V : Type*}
    [DecidableEq V] {L : Finset (Fin r → V)} [Nonempty L]
    [MeasurableSpace ((Fin N → ℤˣ) × L)] [MeasurableSingletonClass ((Fin N → ℤˣ) × L)]
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    (w : L → ℝ) (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ) (n : ℕ) :
    ∫ ω, (enrichedLogPartition f w h b u (n + 1) ω -
        enrichedLogPartition f w h b u n ω) ∂enrichedLaw[N, L, ρ] =
      ∫ ω, ∫ z, Real.log (∫ x, Real.exp (f x.1 z)
          ∂enrichedGibbs[N, f, w, h, b, u, n, ω]) ∂ρ ∂enrichedLaw[N, L, ρ] := by
  have hpt : ∀ ω : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → 𝒳),
      enrichedLogPartition f w h b u (n + 1) ω - enrichedLogPartition f w h b u n ω =
        Real.log (∫ x, Real.exp (f x.1 (ω.2 n))
          ∂enrichedGibbs[N, f, w, h, b, u, n, ω]) := fun ω => by
    have heq : ∀ x : (Fin N → ℤˣ) × L,
        enrichedBaseEnergy w h b u ω.1 x + ∑ j ∈ range (n + 1), f x.1 (ω.2 j) =
        (enrichedBaseEnergy w h b u ω.1 x + ∑ j ∈ range n, f x.1 (ω.2 j)) +
          f x.1 (ω.2 n) := fun x => by
      rw [Finset.sum_range_succ, add_assoc]
    have hsum := log_sum_exp_add_eq_log_sum_exp_add_log_integral_exp
      (fun x : (Fin N → ℤˣ) × L =>
        enrichedBaseEnergy w h b u ω.1 x + ∑ j ∈ range n, f x.1 (ω.2 j))
      (fun x => f x.1 (ω.2 n))
    have hlog : Real.log (∑ x : (Fin N → ℤˣ) × L,
        Real.exp (enrichedBaseEnergy w h b u ω.1 x +
          ∑ j ∈ range (n + 1), f x.1 (ω.2 j))) =
        Real.log (∑ x : (Fin N → ℤˣ) × L,
          Real.exp ((enrichedBaseEnergy w h b u ω.1 x +
            ∑ j ∈ range n, f x.1 (ω.2 j)) + f x.1 (ω.2 n))) := by
      congr 1; exact Finset.sum_congr rfl fun x _ => congrArg Real.exp (heq x)
    exact sub_eq_of_eq_add' (hlog.trans hsum)
  simp_rw [hpt]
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
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    (q : Fin (r + 1) → ℝ) (S_q V_q δ : ℝ) (enum : Fin m ↪ ℕ × ℕ) (pen : Fin m → ℝ) {α : ℝ}
    (hα : 0 ≤ α) :
    cascadeComparisonFunctional (N := N) ρ ζ L f b q S_q V_q δ enum pen
        (α, 0, fun _ => (3 / 2 : ℝ)) ≤
      -(N : ℝ)⁻¹ * (∫ n, ∫ x, isingPatternFreeEnergy f (fun a : Fin n => x a)
          ∂patternSeqLaw[ρ] ∂poissonMeasure (N * α).toNNReal) +
        S_q + α * (V_q + δ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hu : ∀ p : ℕ × ℕ,
      |extend enum (fun _ : Fin m => (3 / 2 : ℝ)) (fun _ => (3 / 2 : ℝ)) p| ≤ 2 :=
    abs_extend_perturbation_le_two enum fun _ => by norm_num
  have hpert := (cascadeTruncatedMeanLogPartition_mem_Icc_of_perturbation (ρ := ρ) (L := L) hN
    hζ0 hζ1 hmono hf hC (h := 0) le_rfl monotone_const hb hb0 hu hα).1
  rw [cascadeTruncatedMeanLogPartition_zero_eq_poisson_isingPatternFreeEnergy hζ0 hζ1 hmono f b α]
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
theorem exists_fieldCap_of_isMinOn.{u} {r : ℕ} {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {q : Fin (r + 1) → ℝ} (q0 : 0 ≤ q 0) (hqm : Monotone q) (hql : q (Fin.last r) < 1)
    (hS : isingEntropy (stepPath (r + 1) cascadePartition[r, ζ] (extendFieldPath q)) ≠ ⊤)
    (C : ℝ≥0) (V_q δ α η : ℝ) (hη : 0 < η) :
    ∃ H : ℝ, 0 < H ∧ ∀ {𝒳 : Type u} [MeasurableSpace 𝒳] {ρ : Measure 𝒳}
      [IsProbabilityMeasure ρ] {N m : ℕ}, N ≠ 0 → ∀ {L : Finset (Fin r → ℕ)},
      (fun _ : Fin r => (0 : ℕ)) ∈ L →
      (∫ u_c, -Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ)) ≤ 1 →
      ∀ {f : (Fin N → ℤˣ) → 𝒳 → ℝ}, (∀ σ, Measurable (f σ)) → (∀ σ y, |f σ y| ≤ C) →
      ∀ {b : ℕ × ℕ → ℝ}, Summable b → (∀ p, 0 ≤ b p) →
      ∀ (enum : Fin m ↪ ℕ × ℕ) {pen : Fin m → ℝ}, (∀ j, 0 ≤ pen j) →
      (N : ℝ)⁻¹ * (1 + 2 * ∑' p, b p ^ 2) < min (η / 2) 1 →
      cascadeComparisonFunctional (N := N) ρ ζ L f b q
          (isingEntropy (stepPath (r + 1) cascadePartition[r, ζ] (extendFieldPath q))).toReal
          V_q δ enum pen (α, 0, fun _ => (3 / 2 : ℝ)) ≤ -(η / 2) →
      ∀ x ∈ comparisonBox[r, m, α, H],
        IsMinOn (cascadeComparisonFunctional (N := N) ρ ζ L f b q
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
  intro 𝒳 _ ρ _ N m hN L h0L hLpen f hf hC b hb hb0 enum pen hpen hsmall htest x hx hmin
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hH_val : cascadeComparisonFunctional (N := N) ρ ζ L f b q S_q V_q δ enum pen x ≤ -(η / 2) :=
    (hmin ⟨⟨le_trans hx.1.1 hx.1.2, le_rfl⟩, ⟨le_rfl, monotone_const, by positivity⟩,
      fun _ _ => by norm_num⟩).trans htest
  have hpen_le : (N : ℝ)⁻¹ * ((∫ u_c, -Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β))
      ∂cascadeLaw(ζ)) + 2 * ∑' p, b p ^ 2) < min (η / 2) 1 :=
    (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hNpos.le)).trans_lt hsmall
  constructor
  · refine lt_of_le_of_ne hx.1.1 fun ht0 => ?_
    have hface := cascadeComparisonFunctional_isingEntropy_zero_t_ge (ρ := ρ) hN hζ0 hζ1 hmono h0L
      hf hC
      hb hb0 q0 hqm hS V_q δ enum hpen hx.2.1.1 hx.2.1.2.1 (fun j => hx.2.2 j (Set.mem_univ _))
    rw [show x = (0, x.2.1, x.2.2) from Prod.ext ht0.symm rfl] at hH_val
    linarith [hface, hH_val, (lt_min_iff.1 hpen_le).1]
  · refine lt_of_le_of_ne hx.2.1.2.2 fun hhH => ?_
    have hface := cascadeComparisonFunctional_top_face_ge (ρ := ρ) hN hζ0 hζ1 hmono h0L hf hC hb hb0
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
        cascadeComparisonFunctional (N := N) ρ ζ L f b q S_q V_q δ enum pen x := by
      change ((1 - cascadePartition[r, ζ] r) * (1 - q (Fin.last r)) / 2) * sH ^ 2 -
          √(sH ^ 2) * (∫ y, |y| ∂gaussianReal 0 1) -
          ∑ p ∈ Ico 1 (r + 1), Real.log 2 / cascadePartition[r, ζ] p -
          α * ((C : ℝ) + |V_q + δ|) -
          (N : ℝ)⁻¹ * ((∫ u_c, -Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ)) +
            2 * ∑' p, b p ^ 2) ≤
          cascadeComparisonFunctional (N := N) ρ ζ L f b q S_q V_q δ enum pen x at hface
      dsimp only [a, G1, K]
      linarith [hface]
    linarith [hface', hH_val, htop, (lt_min_iff.1 hpen_le).2]

/-- **The field-derivative inequality at a minimizer** (OpenAI, (5.7)): if `x` minimizes
`cascadeComparisonFunctional` on `comparisonBox[r, m, α, H]` with `x.2.1 (Fin.last r) < H`, then
for every nondecreasing `λ` with `0 ≤ λ 0`, `∑ (ζ_{i+1} - ζ_i) q_i λ_i` is at most the integral of
`R₀₁ · g(T₀₁)` under the overlap-array law, where `g` is any measurable function equal to `λ k` at
the tree-overlap value `(k + 1) / (r + 1)`. -/
theorem sum_mul_le_integral_overlap_of_isMinOn {r N m : ℕ} (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} [Nonempty L] {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    (q : Fin (r + 1) → ℝ) (S_q V_q δ : ℝ) (enum : Fin m ↪ ℕ × ℕ) (pen : Fin m → ℝ) {α H : ℝ}
    {x : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ)} (hx : x ∈ comparisonBox[r, m, α, H])
    (hmin : IsMinOn (cascadeComparisonFunctional (N := N) ρ ζ L f b q S_q V_q δ enum pen)
      comparisonBox[r, m, α, H] x)
    (hhH : x.2.1 (Fin.last r) < H) {lam : Fin (r + 1) → ℝ} (hlam0 : 0 ≤ lam 0)
    (hlam_m : Monotone lam) {g : ℝ → ℝ} (hg : Measurable g)
    (hgl : ∀ k : Fin (r + 1), g (((k : ℕ) + 1 : ℝ) / (r + 1)) = lam k)
    {μ : Measure (ℕ → ℕ → ℝ × ℝ)} (hμ : μ =
      (((cascadeLaw(ζ).prod ((poissonMeasure (N * x.1).toNNReal).prod
        enrichedLaw[N, L, ρ])).bind fun q => Measure.infinitePi fun _ : ℕ =>
          enrichedGibbs[N, f, truncatedCascadeWeight L q.1, x.2.1, b,
            extend enum x.2.2 fun _ => (3 / 2 : ℝ), q.2.1, q.2.2]).map
        enrichedOverlapArray[N, r])) :
    ∑ i : Fin (r + 1), (cascadePartition[r, ζ] (i.val + 1) - cascadePartition[r, ζ] i.val) *
        q i * lam i ≤ ∫ B, (B 0 1).1 * g (B 0 1).2 ∂μ := by
  set u : ℕ × ℕ → ℝ := extend enum x.2.2 fun _ => (3 / 2 : ℝ)
  have hu : ∀ p, |u p| ≤ 2 := abs_extend_perturbation_le_two enum fun i => hx.2.2 i (Set.mem_univ _)
  set Φ : ℝ → ℝ := fun a =>
    cascadeComparisonFunctional (N := N) ρ ζ L f b q S_q V_q δ enum pen
      (x.1, fun i => x.2.1 i + a * lam i, x.2.2)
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
  have hder_L := hasDerivWithinAt_Ici_cascadeTruncatedMeanLogPartition_h (ρ := ρ) (L := L) hN
    hζ0 hζ1 hmono hf hC hx.2.1.1 hx.2.1.2.1 hlam0 hlam_m hb hb0 hu hx.1.1
  have hder_Φ : HasDerivWithinAt Φ
      (-(N : ℝ)⁻¹ * (-(2 : ℝ)⁻¹ * ∫ u_c, ∫ d, ∫ τ,
        ((fun i : Fin N => (((τ 0).1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => (((τ 1).1 i : ℤ) : ℝ))) *
          lam (Fin.prefixOverlap (τ 0).2.val (τ 1).2.val)
        ∂(Measure.pi fun _ : Fin 2 =>
            enrichedGibbs[N, f, truncatedCascadeWeight L u_c, x.2.1, b, u, d.1, d.2])
        ∂((poissonMeasure ((N * x.1).toNNReal)).prod enrichedLaw[N, L, ρ]) ∂cascadeLaw(ζ)) -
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
  have hlocal : IsLocalMinOn Φ (Set.Ici 0) 0 := by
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
    change Φ 0 ≤ Φ a
    simpa [Φ] using hmin hmem
  have hnonneg := hlocal.hasDerivWithinAt_Ici_nonneg hder_Φ
  have hμ_eq : ∫ B, (B 0 1).1 * g (B 0 1).2 ∂μ = (N : ℝ)⁻¹ * ∫ u_c, ∫ d, ∫ τ,
        ((fun i : Fin N => (((τ 0).1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => (((τ 1).1 i : ℤ) : ℝ))) *
          lam (Fin.prefixOverlap (τ 0).2.val (τ 1).2.val)
        ∂(Measure.pi fun _ : Fin 2 =>
            enrichedGibbs[N, f, truncatedCascadeWeight L u_c, x.2.1, b, u, d.1, d.2])
        ∂((poissonMeasure ((N * x.1).toNNReal)).prod enrichedLaw[N, L, ρ]) ∂cascadeLaw(ζ) := by
    refine (integral_overlapArray_eq_integral_replica_pair hf (measurable_truncatedCascadeWeight L)
      x.2.1 b u _ hμ (g := fun z => z.1 * g z.2)
      (measurable_fst.mul (hg.comp measurable_snd))).trans ?_
    rw [integral_prod_enrichedGibbs_replica_eq_integral_integral hf
      (measurable_truncatedCascadeWeight L), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u_c => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun d => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    simp only [hgl]
    ring
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  linarith [hnonneg, hμ_eq]

/-- **(5.7) for the tail directions** `λ = 1{· ≥ j}` (OpenAI, (5.20) before the limit): the tail
sum of `q` from `j` is at most the integral of `R₀₁ · 1{T₀₁ ≥ (j + 1) / (r + 1)}`. -/
theorem sum_tail_le_integral_overlap_of_isMinOn {r N m : ℕ} (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} [Nonempty L] {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    (q : Fin (r + 1) → ℝ) (S_q V_q δ : ℝ) (enum : Fin m ↪ ℕ × ℕ) (pen : Fin m → ℝ) {α H : ℝ}
    {x : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ)} (hx : x ∈ comparisonBox[r, m, α, H])
    (hmin : IsMinOn (cascadeComparisonFunctional (N := N) ρ ζ L f b q S_q V_q δ enum pen)
      comparisonBox[r, m, α, H] x)
    (hhH : x.2.1 (Fin.last r) < H) (j : Fin (r + 1))
    {μ : Measure (ℕ → ℕ → ℝ × ℝ)} (hμ : μ =
      (((cascadeLaw(ζ).prod ((poissonMeasure (N * x.1).toNNReal).prod
        enrichedLaw[N, L, ρ])).bind fun q => Measure.infinitePi fun _ : ℕ =>
          enrichedGibbs[N, f, truncatedCascadeWeight L q.1, x.2.1, b,
            extend enum x.2.2 fun _ => (3 / 2 : ℝ), q.2.1, q.2.2]).map
        enrichedOverlapArray[N, r])) :
    ∑ i : Fin (r + 1), (cascadePartition[r, ζ] (i.val + 1) - cascadePartition[r, ζ] i.val) *
        q i * (if j ≤ i then 1 else 0) ≤
      ∫ B, (B 0 1).1 * (if ((j.val + 1 : ℕ) : ℝ) / (r + 1 : ℝ) ≤ (B 0 1).2 then 1 else 0) ∂μ :=
  sum_mul_le_integral_overlap_of_isMinOn hN hζ0 hζ1 hmono hf hC hb hb0 q S_q V_q δ enum pen hx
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

/-- **The time-derivative inequality at a minimizer** (OpenAI, (5.8) and the end of the proof of
Proposition 5.1): if `x` minimizes `cascadeComparisonFunctional` on `comparisonBox[r, m, α, H]`
with `0 < x.1`, then `V_q + δ` is at most the mean fresh-pattern free-energy increment. -/
theorem le_freshPattern_of_isMinOn_t {r N m : ℕ} (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} [Nonempty L] {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    (q : Fin (r + 1) → ℝ) (S_q V_q δ : ℝ) (enum : Fin m ↪ ℕ × ℕ) (pen : Fin m → ℝ) {α H : ℝ}
    {x : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ)} (hx : x ∈ comparisonBox[r, m, α, H])
    (hmin : IsMinOn (cascadeComparisonFunctional (N := N) ρ ζ L f b q S_q V_q δ enum pen)
      comparisonBox[r, m, α, H] x)
    (ht0 : 0 < x.1) :
    V_q + δ ≤ ∫ a, ∫ z,
        Real.log (∫ σ, Real.exp (f σ.1 z)
          ∂enrichedGibbs[N, f, truncatedCascadeWeight L a.1, x.2.1, b,
            extend enum x.2.2 fun _ => (3 / 2 : ℝ), a.2.1, a.2.2]) ∂ρ
        ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * x.1).toNNReal).prod enrichedLaw[N, L, ρ])) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  set u : ℕ × ℕ → ℝ := extend enum x.2.2 fun _ => (3 / 2 : ℝ)
  have hu : ∀ p, |u p| ≤ 2 := abs_extend_perturbation_le_two enum fun i => hx.2.2 i (Set.mem_univ _)
  set d := ∫ u_c, ∫ n, ∫ ω,
      (enrichedLogPartition f (truncatedCascadeWeight L u_c) x.2.1 b u (n + 1) ω -
        enrichedLogPartition f (truncatedCascadeWeight L u_c) x.2.1 b u n ω)
      ∂enrichedLaw[N, L, ρ] ∂poissonMeasure (N * x.1).toNNReal ∂cascadeLaw(ζ)
  have hder := hasDerivAt_cascadeTruncatedMeanLogPartition_t (ρ := ρ) (L := L) hN hζ0 hζ1 hmono
    hf hC hx.2.1.1 hx.2.1.2.1 hb hb0 hu ht0
  set Ψ : ℝ → ℝ := fun s =>
    cascadeComparisonFunctional (N := N) ρ ζ L f b q S_q V_q δ enum pen (s, x.2.1, x.2.2)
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
  have hlocal : IsLocalMinOn Ψ (Set.Iic x.1) x.1 := by
    refine Filter.mem_of_superset (Ioc_mem_nhdsLE (sub_lt_self x.1 ht0)) fun s hs => ?_
    exact hmin ⟨⟨by linarith [hs.1], hs.2.trans hx.1.2⟩, hx.2.1, hx.2.2⟩
  have hnonpos := hlocal.hasDerivWithinAt_Iic_nonpos hder_Ψ.hasDerivWithinAt
  set F : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
      (ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → 𝒳))) → ℝ := fun a =>
    ∫ z, Real.log (∫ σ, Real.exp (f σ.1 z)
      ∂enrichedGibbs[N, f, truncatedCascadeWeight L a.1, x.2.1, b, u, a.2.1, a.2.2]) ∂ρ
  have hu' : Measurable (uncurry fun (σ : (Fin N → ℤˣ) × L) z => f σ.1 z) :=
    measurable_from_prod_countable_right fun σ => hf σ.1
  have hFm := measurable_integral_log_integral_exp
    (measurable_enrichedGibbs_uncurry (N := N) hf (measurable_truncatedCascadeWeight L) x.2.1 b u)
    hu' ρ
  have hFbd : ∀ a, |F a| ≤ C := fun a =>
    abs_integral_log_integral_exp_le hu' _ (fun σ => hC σ.1) ρ
  have hd_eq : d = ∫ a, F a ∂(cascadeLaw(ζ).prod
      ((poissonMeasure (N * x.1).toNNReal).prod enrichedLaw[N, L, ρ])) := by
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

/-- Under the image of any law of samples, every entry of the overlap array of the enriched model
has a spin overlap in `[-1, 1]` and a leaf overlap on the grid `{(k + 1) / (r + 1) : k ≤ r}`. -/
theorem ae_map_enrichedOverlapArray_mem {r N : ℕ} {V : Type*} [DecidableEq V]
    {L : Finset (Fin r → V)} [MeasurableSpace ((Fin N → ℤˣ) × L)]
    [MeasurableSingletonClass ((Fin N → ℤˣ) × L)] (Q : Measure (ℕ → (Fin N → ℤˣ) × L)) (l l' : ℕ) :
    ∀ᵐ B ∂Q.map enrichedOverlapArray[N, r], |(B l l').1| ≤ 1 ∧
      (B l l').2 ∈ Set.range fun i : Fin (r + 1) => ((i.val + 1 : ℕ) : ℝ) / (r + 1) :=
  ae_map_enrichedOverlapArray_mem_of_forall Q
    (P := {z | |z.1| ≤ 1 ∧ z.2 ∈ Set.range fun i : Fin (r + 1) => ((i.val + 1 : ℕ) : ℝ) / (r + 1)})
    ((measurableSet_le (f := fun z : ℝ × ℝ => |z.1|) (by fun_prop) measurable_const).inter
      ((Set.finite_range _).isClosed.measurableSet.preimage measurable_snd))
    (fun x y => ⟨(abs_enrichedOverlap_le_one x y).1, Fin.prefixOverlap x.2.val y.2.val,
      by push_cast; rfl⟩) l l'

/-- **The comparison functional has a minimizer** on the compact box `comparisonBox[r, m, α, H]`.
For `N = 0` the functional is an explicit affine function of the parameters. -/
theorem exists_isMinOn_cascadeComparisonFunctional {r N m : ℕ} {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} [Nonempty L] {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    (q : Fin (r + 1) → ℝ) (S_q V_q δ : ℝ) (enum : Fin m ↪ ℕ × ℕ) (pen : Fin m → ℝ) {α H : ℝ}
    (hα : 0 ≤ α) (hH : 0 ≤ H) :
    ∃ x ∈ comparisonBox[r, m, α, H],
      IsMinOn (cascadeComparisonFunctional (N := N) ρ ζ L f b q S_q V_q δ enum pen)
        comparisonBox[r, m, α, H] x := by
  refine exists_isMinOn_enriched_box hα hH ?_
  rcases eq_or_ne N 0 with rfl | hN
  · have heq : cascadeComparisonFunctional (N := 0) ρ ζ L f b q S_q V_q δ enum pen = fun x =>
        -(2 : ℝ)⁻¹ * ∑ i : Fin (r + 1),
          (cascadePartition[r, ζ] (i.val + 1) - cascadePartition[r, ζ] i.val) *
            q i * x.2.1 i + S_q + x.1 * (V_q + δ) + ∑ j, pen j * (x.2.2 j - 3 / 2) ^ 2 := by
      funext x; simp [cascadeComparisonFunctional]
    rw [heq]
    exact Continuous.continuousOn (by fun_prop)
  · exact continuousOn_cascadeComparisonFunctional hN hζ0 hζ1 hmono hf hC hb hb0 q S_q V_q δ enum
      pen

/-- **The perturbation has vanishing cost per spin**: if `∑ₚ b_N(p)² ≤ c a_N²` and
`a_N² / N → 0`, then `N⁻¹ (1 + 2 ∑ₚ b_N(p)²) → 0`. -/
theorem tendsto_inv_mul_one_add_two_mul_tsum_sq {ι : Type*} {a : ℕ → ℝ} {b : ℕ → ι → ℝ} {c : ℝ}
    (hb : ∀ N, ∑' p, b N p ^ 2 ≤ c * a N ^ 2)
    (ha : Tendsto (fun N : ℕ => a N ^ 2 / N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * (1 + 2 * ∑' p, b N p ^ 2)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ + 2 * c * (a N ^ 2 / N)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).add
      (ha.const_mul (2 * c))
  refine squeeze_zero (fun N => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) ?_) (fun N => ?_) h0
  · linarith [(tsum_nonneg fun p => sq_nonneg (b N p) : 0 ≤ ∑' p, b N p ^ 2)]
  · calc (N : ℝ)⁻¹ * (1 + 2 * ∑' p, b N p ^ 2) ≤ (N : ℝ)⁻¹ * (1 + 2 * (c * a N ^ 2)) := by
          gcongr; exact hb N
      _ = (N : ℝ)⁻¹ + 2 * c * (a N ^ 2 / N) := by ring

section MinimizerLimits

/-! ### The two limits along a sequence of minimizers

Along any filter, let `x i` minimize the comparison functional with `N i ≠ 0` spins on the box,
and let the laws `μ i` of the overlap arrays at the minimizers converge weakly to `ν`. Passing
(5.7) and (5.8) to the limit gives the two inequalities that contradict each other in the proof of
Proposition 5.1. -/

variable {ι : Type*} {l : Filter ι} {r : ℕ} {N m : ι → ℕ} {ζ : ℕ → ℝ}
  {L : ι → Finset (Fin r → ℕ)} [∀ i, Nonempty (L i)] {𝒳 : ι → Type*} [∀ i, MeasurableSpace (𝒳 i)]
  {ρ : ∀ i, Measure (𝒳 i)} [∀ i, IsProbabilityMeasure (ρ i)]
  {f : ∀ i, (Fin (N i) → ℤˣ) → 𝒳 i → ℝ} {C : ℝ≥0}
  {b : ι → ℕ × ℕ → ℝ} {q : Fin (r + 1) → ℝ} {S_q V_q δ : ℝ} {enum : ∀ i, Fin (m i) ↪ ℕ × ℕ}
  {pen : ∀ i, Fin (m i) → ℝ} {α H : ℝ} {x : ∀ i, ℝ × (Fin (r + 1) → ℝ) × (Fin (m i) → ℝ)}
  {μ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)} {ν : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)}
  {p : ℝ → ℝ}

variable (hN : ∀ i, N i ≠ 0) (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
  (hmono : StrictMonoOn ζ (Set.Iio r)) (hf : ∀ i σ, Measurable (f i σ))
  (hC : ∀ i σ y, |f i σ y| ≤ C)
  (hb : ∀ i, Summable (b i)) (hb0 : ∀ i p, 0 ≤ b i p)
  (hx : ∀ i, x i ∈ comparisonBox[r, m i, α, H])
  (hmin : ∀ i, IsMinOn (cascadeComparisonFunctional (N := N i) (ρ i) ζ (L i) (f i) (b i) q S_q V_q δ
    (enum i) (pen i)) comparisonBox[r, m i, α, H] (x i))
  (hμ : ∀ i, (μ i : Measure (ℕ → ℕ → ℝ × ℝ)) =
    ((cascadeLaw(ζ).prod ((poissonMeasure (N i * (x i).1).toNNReal).prod
      enrichedLaw[N i, L i, ρ i])).bind fun q' => Measure.infinitePi fun _ : ℕ =>
        enrichedGibbs[N i, f i, truncatedCascadeWeight (L i) q'.1, (x i).2.1, b i,
          extend (enum i) (x i).2.2 fun _ => (3 / 2 : ℝ), q'.2.1, q'.2.2]).map
      enrichedOverlapArray[N i, r])
  (hlim : Tendsto μ l (𝓝 ν))
include hN hζ0 hζ1 hmono hf hC hb hb0 hx hmin hμ hlim

/-- **(5.7) in the limit gives the tail order** (OpenAI, (5.20)). If `h_r < H` eventually at the
minimizers and the tail integrals of the limit `ν` are those of a path `p` (the identity of Lemma
5.5), then the tail integrals of the step path `q` at the nodes of its partition are at most those
of `p`. -/
theorem integral_stepPath_le_of_isMinOn_tendsto (q0 : 0 ≤ q 0) (hqm : Monotone q)
    (hH : ∀ᶠ i in l, (x i).2.1 (Fin.last r) < H) [l.NeBot]
    (htail : ∀ j ≤ r + 1, ∫ B : ℕ → ℕ → ℝ × ℝ,
      (B 0 1).1 * (if ((j + 1 : ℕ) : ℝ) / (r + 1 : ℝ) ≤ (B 0 1).2 then 1 else 0) ∂ν =
        ∫ u in cascadePartition[r, ζ] j..1, p u) (j : ℕ) (hj : j ≤ r + 1) :
    ∫ u in cascadePartition[r, ζ] j..1,
      stepPath (r + 1) cascadePartition[r, ζ] (extendFieldPath q) u ≤
        ∫ u in cascadePartition[r, ζ] j..1, p u := by
  rcases hj.eq_or_lt with rfl | hjlt
  · simp
  let jf : Fin (r + 1) := ⟨j, hjlt⟩
  let Sfin : Finset ℝ := univ.image fun i : Fin (r + 1) => ((i.val + 1 : ℕ) : ℝ) / (r + 1 : ℝ)
  have hconv := (ProbabilityMeasure.tendsto_integral_mul_comp_of_ae_mem_finset hlim
    (g₁ := fun B : ℕ → ℕ → ℝ × ℝ => (B 0 1).1) (by fun_prop) (K := 1)
    (.of_forall fun i => by
      simpa [hμ i] using (ae_map_enrichedOverlapArray_mem _ 0 1).mono fun _ h => h.1)
    (g₂ := fun B : ℕ → ℕ → ℝ × ℝ => (B 0 1).2) (by fun_prop) (S := Sfin)
    (.of_forall fun i => by
      simpa [hμ i, Sfin] using (ae_map_enrichedOverlapArray_mem _ 0 1).mono fun _ h => h.2)
    (fun y => if ((j + 1 : ℕ) : ℝ) / (r + 1 : ℝ) ≤ y then 1 else 0)).2
  have hle_lim := ge_of_tendsto hconv (hH.mono fun i hi =>
    sum_tail_le_integral_overlap_of_isMinOn (hN i) hζ0 hζ1 hmono (hf i) (hC i) (hb i) (hb0 i) q S_q
      V_q δ (enum i) (pen i) (hx i) (hmin i) hi jf (hμ i))
  rw [tail_sum_eq_integral_stepPath hζ0 hζ1 hmono q0 hqm jf] at hle_lim
  exact hle_lim.trans_eq (htail j hj)

omit hμ hlim in
/-- **(5.8) in the limit gives `V_q + δ ≤ V(p)`** (OpenAI, end of the proof of Proposition 5.1,
with Lemma 4.8). Let `V(p)` be the limit of the mean free energy of one fresh pattern along the
minimizers. If `t > 0` eventually at the minimizers, then `V_q + δ ≤ V(p)`. -/
theorem le_of_isMinOn_of_tendsto_freshPattern (ht : ∀ᶠ i in l, 0 < (x i).1) [l.NeBot] {V : ℝ}
    (hV : Tendsto (fun i => ∫ a, ∫ z, Real.log (∫ σ, Real.exp (f i σ.1 z)
      ∂enrichedGibbs[N i, f i, truncatedCascadeWeight (L i) a.1, (x i).2.1, b i,
        extend (enum i) (x i).2.2 fun _ => (3 / 2 : ℝ), a.2.1, a.2.2]) ∂ρ i
      ∂(cascadeLaw(ζ).prod ((poissonMeasure (N i * (x i).1).toNNReal).prod
        enrichedLaw[N i, L i, ρ i]))) l (𝓝 V)) : V_q + δ ≤ V :=
  ge_of_tendsto hV (ht.mono fun i hi =>
    le_freshPattern_of_isMinOn_t (hN i) hζ0 hζ1 hmono (hf i) (hC i) (hb i) (hb0 i) q S_q V_q δ
      (enum i) (pen i) (hx i) (hmin i) hi)

end MinimizerLimits

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]

/-- **Proposition 5.1 for a step path on a cascade partition** (OpenAI, (5.1)): for every jointly
measurable and bounded family `f` of activation functions, every `α > 0`, every sequence `M N` with
`M N / N → α`, every step path `q` on a cascade partition with `q (Fin.last r) < 1` and finite
entropy, and every `η > 0`, eventually `N⁻¹ 𝔼 F_N ≤ α V(q) + S_I(q) + η`, where `V(q)` is the mean
of `V_{f θ}(q)` over the types. -/
theorem eventually_integral_isingPatternFreeEnergy_le_cascade_stepPath {r : ℕ} {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {q : Fin (r + 1) → ℝ} (q0 : 0 ≤ q 0) (hqm : Monotone q) (hql : q (Fin.last r) < 1)
    (hS : isingEntropy (stepPath (r + 1) cascadePartition[r, ζ] (extendFieldPath q)) ≠ ⊤)
    {f : Θ → ℝ → ℝ} (hf : Measurable (uncurry f)) {C : ℝ≥0} (hC : ∀ θ y, |f θ y| ≤ C)
    {α : ℝ} (hα : 0 < α) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy typedEnergy[N, f] (fun a : Fin (M N) => x a)
        ∂patternSeqLaw[typedPatternLaw[ν, N]] ≤
        α * ∫ θ, stepPathRecursion (f θ) 1 (r + 1) cascadePartition[r, ζ] (extendFieldPath q) ∂ν +
          (isingEntropy (stepPath (r + 1) cascadePartition[r, ζ] (extendFieldPath q))).toReal +
          η := by
  have hU (N : ℕ) (σ : Fin N → ℤˣ) := measurable_typedEnergy hf σ
  have hUC (N : ℕ) (σ : Fin N → ℤˣ) (y : Θ × (Fin N → ℝ)) : |typedEnergy[N, f] σ y| ≤ C := hC _ _
  by_contra hnot
  obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop (not_eventually.1 hnot)
  set S_q := (isingEntropy (stepPath (r + 1) cascadePartition[r, ζ] (extendFieldPath q))).toReal
  set V_q := ∫ θ, stepPathRecursion (f θ) 1 (r + 1) cascadePartition[r, ζ] (extendFieldPath q) ∂ν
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
    hζ0 hζ1 hmono hU hUC (ρ := fun N => typedPatternLaw[ν, N]) (a := a) (s := s) (b := b)
      (fun _ _ => rfl) (pen := pen) (fun _ _ => rfl)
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
  have hLne : ∀ N, Nonempty (L N) := fun N => ⟨⟨_, (hL0 N).1⟩⟩
  have hmin_ex : ∀ N, ∃ x ∈ comparisonBox[r, N, α, H],
      IsMinOn (cascadeComparisonFunctional (N := N) typedPatternLaw[ν, N] ζ (L N) typedEnergy[N, f]
        (b N) q S_q V_q δ (enum N)
        (pen N ∘ enum N)) comparisonBox[r, N, α, H] x := fun N =>
    exists_isMinOn_cascadeComparisonFunctional hζ0 hζ1 hmono (hU N) (hUC N) (hb_sum N).1 (hb0 N) q
      S_q V_q δ (enum N) (pen N ∘ enum N) hα.le hH_pos.le
  choose x hx hmin using hmin_ex
  let Λ : ℕ → Measure (ℕ → ℕ → ℝ × ℝ) := fun N =>
    ((cascadeLaw(ζ).prod ((poissonMeasure (N * (x N).1).toNNReal).prod
      enrichedLaw[N, L N, typedPatternLaw[ν, N]])).bind fun q' => Measure.infinitePi fun _ : ℕ =>
        enrichedGibbs[N, typedEnergy[N, f], truncatedCascadeWeight (L N) q'.1, (x N).2.1, b N,
          extend (enum N) (x N).2.2 fun _ => (3 / 2 : ℝ), q'.2.1, q'.2.2]).map
      enrichedOverlapArray[N, r]
  have hGm := fun N => measurable_enrichedGibbs_uncurry (N := N) (hU N)
    (measurable_truncatedCascadeWeight (L N))
    (x N).2.1 (b N) (extend (enum N) (x N).2.2 fun _ => (3 / 2 : ℝ))
  have hμ_prob : ∀ N, IsProbabilityMeasure (Λ N) := fun N =>
    (Measure.isProbabilityMeasure_map_iff measurable_enrichedOverlapArray.aemeasurable).2
      (isProbabilityMeasure_bind (Measure.measurable_infinitePi_const (hGm N)).aemeasurable
        (ae_of_all _ fun _ => inferInstance))
  let μ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ) := fun N => ⟨Λ N, hμ_prob N⟩
  have hμ_eq : ∀ N, (μ N : Measure (ℕ → ℕ → ℝ × ℝ)) = Λ N := fun _ => rfl
  -- extract a weakly convergent subsequence along `φ`
  have hK := isCompact_setOf_posSemidef_pair_diag_mem (T := ℕ)
    (B₁ := fun _ => ({1} : Set ℝ)) (B₂ := fun _ => ({1} : Set ℝ))
    (fun _ => isCompact_singleton) (fun _ => isCompact_singleton)
  let φ' : ℕ → ℕ := fun k => φ (k + 1)
  have hφ'_ne : ∀ k, φ' k ≠ 0 := fun k => Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _)
    (hφ_mono (Nat.zero_lt_succ k)))
  have hoverlap : ∀ N, N ≠ 0 →
      (∀ᵐ A ∂Λ N, (Matrix.of fun l l' => (A l l').1).PosSemidef ∧
        (Matrix.of fun l l' => (A l l').2).PosSemidef ∧
        ∀ l, (A l l).1 ∈ ({1} : Set ℝ) ∧ (A l l).2 ∈ ({1} : Set ℝ)) ∧
      ∀ e : ℕ → ℕ, Injective e → (Λ N).map (fun A l l' => A (e l) (e l')) = Λ N := fun N hN =>
    (overlapArray_ae_mem_and_exchangeable hN (hGm N) rfl).2
  have hsub := exists_tendsto_exchangeable_arrays hK (fun k => μ (φ' k))
    (fun k => (hoverlap (φ' k) (hφ'_ne k)).1)
    (fun k e he => (hoverlap (φ' k) (hφ'_ne k)).2 e e.injective)
  obtain ⟨ψ, Γ, hψ_mono, hΓ_lim, -, -⟩ := hsub
  let idx : ℕ → ℕ := φ' ∘ ψ
  have hidx_ne : ∀ k, idx k ≠ 0 := fun k => hφ'_ne (ψ k)
  have hidx_top : Tendsto idx atTop atTop :=
    ((hφ_mono.comp (strictMono_id.add_const 1)).comp hψ_mono).tendsto_atTop
  have : (Filter.map idx atTop).NeBot := Filter.map_neBot
  have hΓ_lim' : Tendsto μ (Filter.map idx atTop) (𝓝 Γ) := hΓ_lim
  obtain ⟨hgg, hT, hexch, hpsd⟩ := hGG x hx hmin μ hμ_eq (Filter.map idx atTop) hidx_top Γ hΓ_lim'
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
      (N : ℝ)⁻¹ * (1 + 2 * ∑' p, b N p ^ 2) < min (η / 2) 1 :=
    (tendsto_inv_mul_one_add_two_mul_tsum_sq (fun N => (hb_sum N).2) ha2).eventually
      (gt_mem_nhds (lt_min (half_pos hη) one_pos))
  have htest_ev : ∀ᶠ k : ℕ in atTop,
      cascadeComparisonFunctional (N := idx k) typedPatternLaw[ν, idx k] ζ (L (idx k))
        typedEnergy[idx k, f] (b (idx k)) q S_q V_q δ (enum (idx k)) (pen (idx k) ∘ enum (idx k))
          (α, 0, fun _ => (3 / 2 : ℝ)) ≤ -(η / 2) := by
    filter_upwards [hidx_top (hpo_err.eventually (ge_mem_nhds (by positivity : 0 < η / 4)))]
      with k hpo
    have hN : idx k ≠ 0 := hidx_ne k
    have hviol : α * V_q + S_q + η <
        (idx k : ℝ)⁻¹ * ∫ y, isingPatternFreeEnergy typedEnergy[idx k, f]
          (fun a : Fin (M (idx k)) => y a) ∂patternSeqLaw[typedPatternLaw[ν, idx k]] := by
      dsimp only [idx, φ']
      exact lt_of_not_ge (hφ (ψ k + 1))
    have hcp' := (abs_le.1 (abs_inv_mul_integral_poissonMeasure_isingPatternFreeEnergy_sub_le
      patternSeqLaw[typedPatternLaw[ν, idx k]] (x := fun j y => y j) hN (hU _) (hUC _)
        (fun j => measurable_pi_apply j) hα.le
      (M (idx k)))).2
    change (C : ℝ) * (√α / √(idx k : ℝ) + |α - (M (idx k) : ℝ) / idx k|) ≤ η / 4 at hpo
    linarith [cascadeComparisonFunctional_test_le (N := idx k) (ρ := typedPatternLaw[ν, idx k])
      (L := L (idx k)) hN hζ0 hζ1 hmono
      (hU _) (hUC _) (hb_sum (idx k)).1 (hb0 (idx k)) q S_q V_q δ (enum (idx k))
        (pen (idx k) ∘ enum (idx k))
      hα.le, hviol, hcp', hpo, hαδ]
  have hint_ev : ∀ᶠ k : ℕ in atTop, 0 < (x (idx k)).1 ∧ (x (idx k)).2.1 (Fin.last r) < H := by
    filter_upwards [hidx_top hsmall_ev, htest_ev] with k hsm hte
    exact hcap (hidx_ne k) (hL0 (idx k)).1 ((hL0 (idx k)).2 (hidx_ne k)) (hU _) (hUC _)
      (hb_sum (idx k)).1 (hb0 (idx k)) (enum (idx k)) (fun _ => by dsimp [pen]; positivity) hsm hte
      (x (idx k)) (hx (idx k)) (hmin (idx k))
  -- (5.7) and (5.8) in the limit give `V_f(p) ≤ V_q` and `V_q + δ ≤ V_f(p)`
  have hlim' : Tendsto (fun k => μ (idx k)) atTop (𝓝 Γ) := hΓ_lim
  have hVp_le : ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν ≤ V_q :=
    integral_monotonePathRecursion_le_of_forall_node hf hC
      (isStepPath_extendFieldPath hζ0 hζ1 hmono q0 hqm)
      (by simpa [Fin.last] using (extendFieldPath_succ q (Fin.last r)).trans_le hql.le)
      hp.isMonotonePath (integral_stepPath_le_of_isMinOn_tendsto (μ := fun k => μ (idx k))
        (x := fun k => x (idx k)) (L := fun k => L (idx k)) (b := fun k => b (idx k))
        (enum := fun k => enum (idx k)) (pen := fun k => pen (idx k) ∘ enum (idx k)) hidx_ne hζ0
        hζ1 hmono (fun k => hU (idx k)) (fun k => hUC (idx k)) (fun k => (hb_sum (idx k)).1)
        (fun k => hb0 (idx k)) (fun k => hx (idx k)) (fun k => hmin (idx k))
        (fun k => hμ_eq (idx k)) hlim' q0 hqm (hint_ev.mono fun _ hk => hk.2) htail)
  have hfresh := tendsto_integral_log_integral_exp_typedField_comp (ν := ν) (l := atTop) hidx_ne hf
    hC (hG := fun k => hGm (idx k)) (fun _ => Prod.fst)
    (Λ := fun k => (μ (idx k)).map fun B l l' => (B l l').1)
    (fun k => by
      change (μ (idx k) : Measure (ℕ → ℕ → ℝ × ℝ)).map (fun B l l' => (B l l').1) = _
      rw [hμ_eq, Measure.map_map (by fun_prop) measurable_enrichedOverlapArray]
      rfl)
    (((ProbabilityMeasure.continuous_map (by fun_prop :
      Continuous fun (B : ℕ → ℕ → ℝ × ℝ) l l' => (B l l').1)).tendsto Γ).comp hlim')
    (isGhirlandaGuerraOverlapLaw_map_fst hgg hexch
      (hpsd.mono fun B h => ⟨h.1, fun l => (h.2.2 l).1⟩)) hp
  have hle_Vp := le_of_isMinOn_of_tendsto_freshPattern (l := atTop)
    (x := fun k => x (idx k)) (L := fun k => L (idx k)) (b := fun k => b (idx k))
    (enum := fun k => enum (idx k)) (pen := fun k => pen (idx k) ∘ enum (idx k)) hidx_ne hζ0 hζ1
    hmono (fun k => hU (idx k)) (fun k => hUC (idx k)) (fun k => (hb_sum (idx k)).1)
    (fun k => hb0 (idx k)) (fun k => hx (idx k)) (fun k => hmin (idx k))
    (hint_ev.mono fun _ hk => hk.1) hfresh
  linarith

/-- **Proposition 5.1 for an arbitrary step path** `q` with `q k < 1` and finite entropy. -/
theorem eventually_integral_isingPatternFreeEnergy_le_stepPath {k : ℕ} {ζ q : ℕ → ℝ}
    (hq : IsStepPath k ζ q) (hql : q k < 1) (hS : isingEntropy (stepPath k ζ q) ≠ ⊤)
    {f : Θ → ℝ → ℝ} (hf : Measurable (uncurry f)) {C : ℝ≥0} (hC : ∀ θ y, |f θ y| ≤ C)
    {α : ℝ} (hα : 0 < α) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy typedEnergy[N, f] (fun a : Fin (M N) => x a)
        ∂patternSeqLaw[typedPatternLaw[ν, N]] ≤
        α * ∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν + (isingEntropy (stepPath k ζ q)).toReal + η :=
          by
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
  have hrec (θ : Θ) : stepPathRecursion (f θ) 1 (r + 1) cascadePartition[r, ζ']
      (extendFieldPath q') = stepPathRecursion (f θ) 1 (r + 1) ζ q := by
    have hst := isStepPath_extendFieldPath hζ0 hζ1 hmono hq0 hqm
    exact stepPathRecursion_eq_of_ae_eq hf.of_uncurry_left
      (isBigO_one_add_abs_of_forall_abs_le (hC θ)) hst hq
      (by rw [hq_eq (r + 1) le_rfl]; exact hql.le) hql.le (ae_of_all _ fun u => congrFun hpath u)
  simp only [← hpath, ← hrec]
  exact eventually_integral_isingPatternFreeEnergy_le_cascade_stepPath hζ0 hζ1 hmono hq0 hqm hql'
    (hpath ▸ hS) hf hC hα hM hη

/-- **Proposition 5.1 (upper bound), for patterns with random activation functions:** for every
jointly measurable and bounded family `f` of activation functions, every law `ν` of the types, every
`α ≥ 0`, every sequence `M N` with `M N / N → α`, and every `ε > 0`, the mean free energy per spin
is eventually at most `randomPerceptronParisiValue ν f α + ε`. -/
theorem eventually_integral_isingPatternFreeEnergy_le {f : Θ → ℝ → ℝ} (hf : Measurable (uncurry f))
    {C : ℝ≥0} (hC : ∀ θ y, |f θ y| ≤ C) {α : ℝ} (hα : 0 ≤ α)
    {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy typedEnergy[N, f] x
        ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N]) ≤
          randomPerceptronParisiValue ν f α + ε := by
  have hseq (N : ℕ) := integral_isingPatternFreeEnergy_infinitePi typedPatternLaw[ν, N] (M N)
    (measurable_typedEnergy hf)
  simp only [← hseq]
  rcases hα.eq_or_lt with rfl | hαpos
  · have hP0 : randomPerceptronParisiValue ν f 0 = 0 := abs_nonpos_iff.1
      ((abs_randomPerceptronParisiValue_le (fun _ => hf.of_uncurry_left) hC le_rfl).trans_eq
        (zero_mul _))
    rw [hP0, zero_add]
    have hlim : Tendsto (fun N : ℕ => (C : ℝ) * ((M N : ℝ) / N)) atTop (𝓝 0) := by
      simpa using hM.const_mul (C : ℝ)
    filter_upwards [hlim.eventually (ge_mem_nhds hε)] with N hle
    refine le_trans ?_ hle
    rw [mul_div_assoc', div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (le_of_abs_le (abs_integral_isingPatternFreeEnergy_le
      _ (fun _ _ => hC _ _) _)) (by positivity)
  · have hlt : (⨅ (k : ℕ) (ζ : ℕ → ℝ) (q : ℕ → ℝ) (_ : IsStepPath k ζ q) (_ : q k < 1),
        ((α * ∫ θ, stepPathRecursion (f θ) 1 k ζ q ∂ν : ℝ) : EReal) +
          isingEntropy (stepPath k ζ q)) <
        ((randomPerceptronParisiValue ν f α + ε / 2 : ℝ) : EReal) := by
      rw [iInf_isStepPath_lt_one_eq_random hf hC α,
        ← coe_randomPerceptronParisiValue (fun _ => hf.of_uncurry_left) hC hαpos.le]
      exact EReal.coe_lt_coe_iff.2 (by linarith)
    simp only [iInf_lt_iff] at hlt
    obtain ⟨k, ζ, q, hq, hql, hval⟩ := hlt
    have hS : isingEntropy (stepPath k ζ q) ≠ ⊤ := fun htop => by
      rw [htop, EReal.coe_add_top] at hval
      exact not_top_lt hval
    rw [← EReal.coe_toReal hS (EReal.bot_lt_zero.trans_le (isingEntropy_nonneg _)).ne',
      ← EReal.coe_add, EReal.coe_lt_coe_iff] at hval
    filter_upwards [eventually_integral_isingPatternFreeEnergy_le_stepPath (ν := ν) hq hql hS hf hC
      hαpos hM (half_pos hε)] with N hN
    linarith

/-- **Proposition 5.1 (upper bound)** (OpenAI, (5.1)): for every bounded measurable activation `f`,
every `α ≥ 0`, every sequence `M N` with `M N / N → α`, and every `ε > 0`, eventually
`N⁻¹ 𝔼 log (2⁻ᴺ ∑_σ exp (∑_{j < M N} f(N⁻¹/² σ · g_j))) ≤ perceptronParisiValue f α + ε`. This is
the case of one type. -/
theorem eventually_integral_perceptronFreeEnergy_le {f : ℝ → ℝ} (hf : Measurable f)
    {C : ℝ≥0} (hC : ∀ x, |f x| ≤ C) {α : ℝ} (hα : 0 ≤ α)
    {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f x ∂patternLaw[M N, N] ≤
        perceptronParisiValue f α + ε := by
  simpa only [integral_isingPatternFreeEnergy_const_eq hf, randomPerceptronParisiValue_const] using
    eventually_integral_isingPatternFreeEnergy_le (ν := Measure.dirac ()) (f := fun _ : Unit => f)
      (hf.comp measurable_snd) (fun _ => hC) hα hM hε

/-- **Proposition 5.1 in `limsup` form** (OpenAI, (5.1)), for patterns with random activation
functions. -/
theorem limsup_integral_isingPatternFreeEnergy_le {f : Θ → ℝ → ℝ} (hf : Measurable (uncurry f))
    {C : ℝ≥0} (hC : ∀ θ y, |f θ y| ≤ C) {α : ℝ} (hα : 0 ≤ α)
    {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Filter.limsup (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy typedEnergy[N, f] x
        ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop ≤
      randomPerceptronParisiValue ν f α := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_eventually_le atTop (x := -((C : ℝ) * (α + 1))) ?_)
    (eventually_integral_isingPatternFreeEnergy_le hf hC hα hM hε)
  filter_upwards [hM.eventually (ge_mem_nhds (lt_add_one α))] with N hMN
  have h1 := neg_le_of_abs_le (abs_integral_isingPatternFreeEnergy_le
    (Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N]) (U := typedEnergy[N, f])
      (fun _ _ => hC _ _) fun x => x)
  calc -((C : ℝ) * (α + 1))
      ≤ -((C : ℝ) * ((M N : ℝ) / N)) := neg_le_neg (mul_le_mul_of_nonneg_left hMN C.coe_nonneg)
    _ = (N : ℝ)⁻¹ * -(C * M N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- **Proposition 5.1 in `limsup` form** (OpenAI, (5.1)):
`limsup_{N → ∞} N⁻¹ 𝔼 F_N ≤ perceptronParisiValue f α`. -/
theorem limsup_integral_perceptronFreeEnergy_le {f : ℝ → ℝ} (hf : Measurable f)
    {C : ℝ≥0} (hC : ∀ x, |f x| ≤ C) {α : ℝ} (hα : 0 ≤ α)
    {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Filter.limsup (fun N : ℕ =>
      (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f x ∂patternLaw[M N, N]) atTop ≤
      perceptronParisiValue f α := by
  simpa only [integral_isingPatternFreeEnergy_const_eq hf, randomPerceptronParisiValue_const] using
    limsup_integral_isingPatternFreeEnergy_le (ν := Measure.dirac ()) (f := fun _ : Unit => f)
      (hf.comp measurable_snd) (fun _ => hC) hα hM

end UpperBound

end SpinGlasses

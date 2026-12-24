/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.TripleProduct
public import LeanMachineLearning.ForMathlib.Topology.Algebra.InfiniteSum.WeightedSquares
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ComparisonBox
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EnrichedModel

/-!
# The mean log-partition function of the enriched model

`enrichedMeanLogPartition ρ f w b t h u` is the mean of the log-partition function of the
finite-leaf enriched model (`EnrichedModel.lean`) with a `Po(N t)` number of patterns, the field
path `h` and the perturbation parameters `u`.

## Main declarations

* `SpinGlasses.abs_enrichedMeanLogPartition_sub_t_le`,
  `SpinGlasses.abs_enrichedMeanLogPartition_sub_hu_le`,
  `SpinGlasses.abs_enrichedMeanLogPartition_sub_le_mul_dist`: it is Lipschitz in `t`, in `(h, u)`,
  and on the comparison box.
* `SpinGlasses.enrichedMeanLogPartition_mem_Icc_of_perturbation`: the perturbation raises it by at
  most `K² ∑ b² / 2`.
* `SpinGlasses.enrichedMeanLogPartition_zero_eq_poisson_isingPatternFreeEnergy`: for `h = 0` and
  `u = 0` it is the mean free energy of the perceptron with a Poisson number of patterns.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function Filter Topology
open scoped Matrix NNReal ENNReal

namespace SpinGlasses

variable {r N : ℕ} {V : Type*} [DecidableEq V]

/-- **Mean enriched log-partition function** with `Po(N t)` patterns, fixed leaf weights `w`,
field path `h`, and perturbation parameters `u`. -/
noncomputable def enrichedMeanLogPartition {𝒳 : Type*} [MeasurableSpace 𝒳] (ρ : Measure 𝒳)
    {L : Finset (Fin r → V)} (f : (Fin N → ℤˣ) → 𝒳 → ℝ) (w : L → ℝ)
    (b : ℕ × ℕ → ℝ) (t : ℝ) (h : Fin (r + 1) → ℝ) (u : ℕ × ℕ → ℝ) : ℝ :=
  ∫ n, ∫ ω, enrichedLogPartition f w h b u n ω
    ∂enrichedLaw[N, L, ρ]
    ∂poissonMeasure (N * t).toNNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ρ : Measure 𝒳} [IsProbabilityMeasure ρ]

/-- **Lipschitz dependence of `enrichedMeanLogPartition` on `t`** (from the Poisson coupling
`Po(a + d) = Po(a) + Po(d)`): for `|f| ≤ C` and `0 ≤ t₁, t₂`, changing `t₁` to `t₂` changes the
mean enriched log-partition function by at most `C * N * |t₁ - t₂|`. -/
theorem abs_enrichedMeanLogPartition_sub_t_le (hN : N ≠ 0) {L : Finset (Fin r → V)} [Nonempty L]
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    (w : L → ℝ) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    |enrichedMeanLogPartition (N := N) ρ f w b t₁ h u -
      enrichedMeanLogPartition (N := N) ρ f w b t₂ h u| ≤ (C : ℝ) * N * |t₁ - t₂| := by
  have hlip := norm_integral_poissonMeasure_sub_integral_poissonMeasure_le_of_norm_succ_sub_le
    (g := fun n : ℕ => ∫ ω, enrichedLogPartition f w h b u n ω
      ∂enrichedLaw[N, L, ρ])
    (norm_integral_enrichedLogPartition_succ_sub_le hN hf hC w h0 hm hb hb0 hu)
    (N * t₁).toNNReal (N * t₂).toNNReal
  rw [Real.norm_eq_abs, Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (by positivity), ← mul_sub, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N)] at hlip
  simpa only [enrichedMeanLogPartition, mul_assoc] using hlip

/-- **Perturbation bound for the finite-leaf enriched model:** turning off the perturbation `u`
changes `enrichedMeanLogPartition` by at most `K² (∑' p, b p ^ 2) / 2` (in fact it raises the mean
log-partition function by an amount in `[0, K² (∑' p, b p ^ 2) / 2]`). -/
theorem enrichedMeanLogPartition_mem_Icc_of_perturbation (hN : N ≠ 0) {L : Finset (Fin r → V)}
    [Nonempty L] {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0}
    (hC : ∀ σ y, |f σ y| ≤ C) (w : L → ℝ) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) (t : ℝ) :
    enrichedMeanLogPartition (N := N) ρ f w b t h u ∈
      Set.Icc (enrichedMeanLogPartition (N := N) ρ f w b t h 0)
        (enrichedMeanLogPartition (N := N) ρ f w b t h 0 + (K ^ 2 * ∑' p, b p ^ 2) / 2) := by
  have hu0 : ∀ p, |(0 : ℕ × ℕ → ℝ) p| ≤ (0 : ℝ) := fun _ => by simp
  have hint_u := integrable_integral_enrichedLogPartition_poissonMeasure (ρ := ρ) hN hf hC w h0
    hm hb hb0 hu (N * t).toNNReal
  have hint_0 := integrable_integral_enrichedLogPartition_poissonMeasure (ρ := ρ) hN hf hC w h0
    hm hb hb0 hu0 (N * t).toNNReal
  have hpoint (n : ℕ) : ∫ ω, enrichedLogPartition f w h b u n ω ∂enrichedLaw[N, L, ρ] ∈
      Set.Icc (∫ ω, enrichedLogPartition f w h b 0 n ω ∂enrichedLaw[N, L, ρ])
        (∫ ω, enrichedLogPartition f w h b 0 n ω ∂enrichedLaw[N, L, ρ] +
          (K ^ 2 * ∑' p, b p ^ 2) / 2) := by
    have hi := integrable_enrichedLogPartition (ρ := ρ) hN hf hC w h0 hm hb hb0 hu0 n
    have hpert := integral_log_sum_exp_perturbation_mem_Icc_of_measurePreserving
      (measurePreserving_prod_right_comm fieldLaw[N, L] perturbLaw[N, L] patternSeqLaw[ρ])
      (c := jointMonomialVec (N := N) (L := L)) (b := b) (y := u) (K := K)
      (H := fun ω₀ x => -Real.log (2 ^ N) + Real.log (w x.2) - N * h (Fin.last r) / 2 +
        hierarchicalFieldVec h x ⬝ᵥ ω₀.1 + ∑ j ∈ Finset.range n, f x.1 (ω₀.2 j))
      (fun x => by simp only [dotProduct]; fun_prop)
      (hi.congr (ae_of_all _ fun ω => enrichedLogPartition_zero_perturbation f w h b n ω)) hb hb0
      (dotProduct_jointMonomialVec_self hN) hu
    simp only [enrichedLogPartition_zero_perturbation,
      enrichedLogPartition_eq_log_sum_exp_add_perturbation (u := u)]
    exact hpert
  constructor
  · exact integral_mono hint_0 hint_u fun n => (hpoint n).1
  · calc enrichedMeanLogPartition (N := N) ρ f w b t h u
        ≤ ∫ n, ((∫ ω, enrichedLogPartition f w h b 0 n ω ∂enrichedLaw[N, L, ρ]) +
            (K ^ 2 * ∑' p, b p ^ 2) / 2) ∂poissonMeasure (N * t).toNNReal :=
          integral_mono hint_u (hint_0.add (integrable_const _)) fun n => (hpoint n).2
      _ = enrichedMeanLogPartition (N := N) ρ f w b t h 0 + (K ^ 2 * ∑' p, b p ^ 2) / 2 := by
          rw [integral_add hint_0 (integrable_const _), integral_const, probReal_univ, one_smul]
          rfl

/-- **The covariances of the enriched field for two parameter choices are close:** changing
`(h, u)` by at most `δh` and `δu` coordinatewise changes the covariance
`(σ · σ') h(α ∧ α') + ∑ p, (b p u p)² (J x p · J y p)` by at most `N δh + 2 K δu ∑ b²`. -/
theorem abs_enrichedCovariance_sub_le {N : ℕ} {L : Finset (Fin r → V)}
    {h₁ h₂ : Fin (r + 1) → ℝ} {b u₁ u₂ : ℕ × ℕ → ℝ} (hb : Summable b) {K : ℝ}
    (hu₁ : ∀ p, |u₁ p| ≤ K) (hu₂ : ∀ p, |u₂ p| ≤ K) {δh δu : ℝ}
    (hδh : ∀ i : Fin (r + 1), |h₁ i - h₂ i| ≤ δh) (hδu : ∀ p : ℕ × ℕ, |u₁ p - u₂ p| ≤ δu)
    (x y : (Fin N → ℤˣ) × L) :
    |(((fun i : Fin N => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ))) *
          h₁ (Fin.prefixOverlap x.2.val y.2.val) +
        ∑' p : ℕ × ℕ, (b p * u₁ p) ^ 2 * (jointMonomialVec x p ⬝ᵥ jointMonomialVec y p)) -
      (((fun i : Fin N => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ))) *
          h₂ (Fin.prefixOverlap x.2.val y.2.val) +
        ∑' p : ℕ × ℕ, (b p * u₂ p) ^ 2 * (jointMonomialVec x p ⬝ᵥ jointMonomialVec y p))| ≤
      N * δh + 2 * K * δu * ∑' p, b p ^ 2 := by
  have hdot_le : |(fun i : Fin N => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ))| ≤ N := by
    simpa [dotProduct] using Int.abs_sum_units_mul_units_le (R := ℝ) x.1 y.1
  rw [add_sub_add_comm, ← mul_sub]
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_tsum_mul_sq_mul_sub_tsum_le (hb.pow two_pos)
    (abs_dotProduct_jointMonomialVec_le_one x y) hu₁ hu₂ hδu))
  rw [abs_mul]
  exact mul_le_mul hdot_le (hδh _) (abs_nonneg _) (Nat.cast_nonneg N)

/-- **Lipschitz dependence of the mean log-partition function with `n` patterns on `(h, u)`:** the
Gaussian covariance comparison, together with the change `-N (h₁_r - h₂_r) / 2` of the deterministic
term. -/
theorem abs_integral_enrichedLogPartition_sub_hu_le (hN : N ≠ 0) {L : Finset (Fin r → V)}
    [Nonempty L] {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ}
    (hC : ∀ σ y, |f σ y| ≤ C) (w : L → ℝ) {h₁ h₂ : Fin (r + 1) → ℝ} (h₁0 : 0 ≤ h₁ 0)
    (hm₁ : Monotone h₁) (h₂0 : 0 ≤ h₂ 0) (hm₂ : Monotone h₂) {b u₁ u₂ : ℕ × ℕ → ℝ}
    (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu₁ : ∀ p, |u₁ p| ≤ K)
    (hu₂ : ∀ p, |u₂ p| ≤ K) {δh δu : ℝ} (hδh : ∀ i : Fin (r + 1), |h₁ i - h₂ i| ≤ δh)
    (hδu : ∀ p : ℕ × ℕ, |u₁ p - u₂ p| ≤ δu) (n : ℕ) :
    |∫ ω, enrichedLogPartition f w h₁ b u₁ n ω ∂enrichedLaw[N, L, ρ] -
      ∫ ω, enrichedLogPartition f w h₂ b u₂ n ω ∂enrichedLaw[N, L, ρ]| ≤
      (3 / 2 : ℝ) * N * δh + 2 * K * δu * ∑' p, b p ^ 2 := by
  obtain ⟨hG₁, h0₁, hcov₁, -⟩ :=
    hasGaussianLaw_enrichedField_add_perturb (L := L) hN h₁0 hm₁ hb hb0 hu₁
  obtain ⟨hG₂, h0₂, hcov₂, -⟩ :=
    hasGaussianLaw_enrichedField_add_perturb (L := L) hN h₂0 hm₂ hb hb0 hu₂
  have hi₁ := integrable_enrichedLogPartition (ρ := ρ) hN hf hC w h₁0 hm₁ hb hb0 hu₁ n
  have hi₂ := integrable_enrichedLogPartition (ρ := ρ) hN hf hC w h₂0 hm₂ hb hb0 hu₂ n
  rw [integral_prod_symm _ hi₁, integral_prod_symm _ hi₂,
    ← integral_sub hi₁.integral_prod_right hi₂.integral_prod_right]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (integrable_const _) (ae_of_all _ fun y => ?_)).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])
  -- The deterministic diagonal shift `-N h_r / 2` is part of the bias.
  let bias : (Fin (r + 1) → ℝ) → (Fin N → ℤˣ) × L → ℝ := fun h x =>
    -Real.log (2 ^ N) + Real.log (w x.2) - N * h (Fin.last r) / 2 +
      ∑ j ∈ Finset.range n, f x.1 (y j)
  have hlog (h : Fin (r + 1) → ℝ) (u : ℕ × ℕ → ℝ)
      (ω₁ : FieldDisorder N L × JointPerturbDisorder N L) :
      enrichedLogPartition f w h b u n (ω₁, y) =
        Real.log (∑ x : (Fin N → ℤˣ) × L, Real.exp (enrichedField[h, b, u] ω₁ x + bias h x)) := by
    refine congrArg Real.log (Finset.sum_congr rfl fun x _ => congrArg Real.exp ?_)
    simp only [enrichedBaseEnergy, bias]
    ring
  simp_rw [hlog]
  refine (abs_integral_log_sum_exp_sub_le_of_covariance_of_bias
    (X := fun x ω => enrichedField[h₂, b, u₂] ω x) (Y := fun x ω => enrichedField[h₁, b, u₁] ω x)
    (ε := N * δh / 2) hG₂ hG₁ h0₂ h0₁
    (fun x y => by rw [hcov₁, hcov₂]; exact abs_enrichedCovariance_sub_le hb hu₁ hu₂ hδh hδu x y)
    fun x => ?_).trans_eq (by ring)
  have : bias h₁ x - bias h₂ x = -(N / 2) * (h₁ (Fin.last r) - h₂ (Fin.last r)) := by
    simp only [bias]; ring
  rw [this, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  linarith [mul_le_mul_of_nonneg_left (hδh (Fin.last r)) (by positivity : (0 : ℝ) ≤ N / 2)]

/-- **Lipschitz dependence of `enrichedMeanLogPartition` on `(h, u)`:** if `0 ≤ h₁ 0, h₂ 0`,
`h₁, h₂` are monotone, and `|u₁ p|, |u₂ p| ≤ K`, then changing `(h₁, u₁)` to `(h₂, u₂)` changes
`enrichedMeanLogPartition` by at most
`N * (3 / 2) * (sup_i |h₁ i - h₂ i|) + 2 * K * ∑' p, b p ^ 2 * |u₁ p - u₂ p|`.
In particular, `enrichedMeanLogPartition` is jointly continuous in `(t, h, u)` on any compact box
`[0, α] × {0 ≤ h 0 ≤ … ≤ h r ≤ H} × [1, 2]^m`. -/
theorem abs_enrichedMeanLogPartition_sub_hu_le (hN : N ≠ 0) {L : Finset (Fin r → V)} [Nonempty L]
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    (w : L → ℝ) {h₁ h₂ : Fin (r + 1) → ℝ} (h₁0 : 0 ≤ h₁ 0) (hm₁ : Monotone h₁)
    (h₂0 : 0 ≤ h₂ 0) (hm₂ : Monotone h₂)
    {b u₁ u₂ : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ}
    (hu₁ : ∀ p, |u₁ p| ≤ K) (hu₂ : ∀ p, |u₂ p| ≤ K)
    {δh δu : ℝ} (hδh : ∀ i : Fin (r + 1), |h₁ i - h₂ i| ≤ δh)
    (hδu : ∀ p : ℕ × ℕ, |u₁ p - u₂ p| ≤ δu) (t : ℝ) :
    |enrichedMeanLogPartition (N := N) ρ f w b t h₁ u₁ -
      enrichedMeanLogPartition (N := N) ρ f w b t h₂ u₂| ≤
      (3 / 2 : ℝ) * N * δh + 2 * K * δu * ∑' p, b p ^ 2 := by
  rw [enrichedMeanLogPartition, enrichedMeanLogPartition,
    ← integral_sub
      (integrable_integral_enrichedLogPartition_poissonMeasure hN hf hC w h₁0 hm₁ hb hb0 hu₁ _)
      (integrable_integral_enrichedLogPartition_poissonMeasure hN hf hC w h₂0 hm₂ hb hb0 hu₂ _)]
  exact (abs_integral_le_integral_abs).trans
    ((integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _)
      (ae_of_all _ (abs_integral_enrichedLogPartition_sub_hu_le hN hf hC w h₁0 hm₁ h₂0 hm₂ hb hb0
        hu₁ hu₂ hδh hδu))).trans_eq (by rw [integral_const, probReal_univ, one_smul]))

/-- **Reduction at `h = 0`, `u = 0` to the Poisson perceptron free energy:**
when `h = 0`, `u = 0`, and `w : L → ℝ` are positive weights summing to `1`, the finite-leaf
enriched mean log-partition function equals the expected Poisson perceptron free energy
`∫ n, ∫ x, isingPatternFreeEnergy f (fun a : Fin n => x a) ∂PX ∂Po(N t)`. -/
theorem enrichedMeanLogPartition_zero_eq_poisson_isingPatternFreeEnergy
    {L : Finset (Fin r → V)} {f : (Fin N → ℤˣ) → 𝒳 → ℝ}
    {w : L → ℝ} (hw : ∀ γ, 0 < w γ) (hwsum : ∑ γ : L, w γ = 1)
    (b : ℕ × ℕ → ℝ) (t : ℝ) :
    enrichedMeanLogPartition (N := N) ρ f w b t 0 0 =
      ∫ n, ∫ x, isingPatternFreeEnergy f (fun a : Fin n => x a)
        ∂patternSeqLaw[ρ]
        ∂poissonMeasure (N * t).toNNReal := by
  set PB := disorderLaw[N, L]
  set PX := patternSeqLaw[ρ]
  have hpoint : ∀ (n : ℕ) (ω₁ : FieldDisorder N L × JointPerturbDisorder N L) (y : ℕ → 𝒳),
      enrichedLogPartition f w 0 b 0 n (ω₁, y) =
        isingPatternFreeEnergy f (fun a : Fin n => y a) := by
    intro n ω₁ y
    rw [enrichedLogPartition,
      isingPatternFreeEnergy_eq_log_sum_exp_sum_range f n (fun j (y : ℕ → 𝒳) => y j) y]
    have hbase : ∀ x : (Fin N → ℤˣ) × L,
        enrichedBaseEnergy w 0 b 0 ω₁ x = -Real.log (2 ^ N) + Real.log (w x.2) := fun x => by
      have hvec : hierarchicalFieldVec (N := N) (L := L) 0 x = 0 := by
        funext idx
        cases idx with
        | mk a i =>
          cases a with
          | none => simp [hierarchicalFieldVec, weightedTreeVec]
          | some p => simp [hierarchicalFieldVec, weightedTreeVec]
      simp [enrichedBaseEnergy, hvec]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hfac : ∀ γ : L,
        Real.exp (enrichedBaseEnergy w 0 b 0 ω₁ (σ, γ) +
          ∑ j ∈ Finset.range n, f σ (y j)) =
        w γ * Real.exp (-Real.log (2 ^ N) +
          ∑ j ∈ Finset.range n, f σ (y j)) := by
      intro γ
      rw [hbase (σ, γ),
        show -Real.log (2 ^ N) + Real.log (w γ) +
          ∑ j ∈ Finset.range n, f σ (y j) =
          Real.log (w γ) + (-Real.log (2 ^ N) +
            ∑ j ∈ Finset.range n, f σ (y j))
          by ring,
        Real.exp_add, Real.exp_log (hw γ)]
    simp_rw [hfac, ← Finset.sum_mul, hwsum, one_mul]
  refine integral_congr_ae (ae_of_all _ fun n => ?_)
  dsimp only
  have hfst := integral_fun_snd (μ := PB) (ν := PX)
    (fun y : ℕ → 𝒳 => isingPatternFreeEnergy f (fun a : Fin n => y a))
  simp only [probReal_univ, one_smul] at hfst
  change ∫ ω, enrichedLogPartition f w 0 b 0 n ω ∂(PB.prod PX) =
    ∫ x, isingPatternFreeEnergy f (fun a : Fin n => x a) ∂PX
  rw [← hfst]
  exact integral_congr_ae (ae_of_all _ fun ⟨ω₁, y⟩ => hpoint n ω₁ y)

/-- **Lipschitz bound for the mean enriched log-partition function on the comparison box**, for
any fixed leaf weights: on `[0, α] × {0 ≤ h_0 ≤ … ≤ h_r ≤ H} × [1, 2]^m`, with the free
perturbation coordinates `enum j` and the others at `3/2`, the Lipschitz constant (for the sup
distance) is `C N + 3/2 N + 4 ∑ b²`. -/
theorem abs_enrichedMeanLogPartition_sub_le_mul_dist (hN : N ≠ 0) {L : Finset (Fin r → V)}
    [Nonempty L] {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0}
    (hC : ∀ σ y, |f σ y| ≤ C) (w : L → ℝ) {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    {m : ℕ} (enum : Fin m ↪ ℕ × ℕ) {α H : ℝ} {x y : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ)}
    (hx : x ∈ comparisonBox[r, m, α, H]) (hy : y ∈ comparisonBox[r, m, α, H]) :
    |enrichedMeanLogPartition (N := N) ρ f w b x.1 x.2.1 (extend enum x.2.2 fun _ => (3 / 2 : ℝ)) -
      enrichedMeanLogPartition (N := N) ρ f w b y.1 y.2.1
        (extend enum y.2.2 fun _ => (3 / 2 : ℝ))| ≤
      ((C : ℝ) * N + (3 / 2 : ℝ) * N + 4 * ∑' p, b p ^ 2) * dist x y := by
  have hxu : ∀ p, |extend enum x.2.2 (fun _ => (3 / 2 : ℝ)) p| ≤ 2 :=
    abs_extend_perturbation_le_two enum fun j => hx.2.2 j (Set.mem_univ j)
  have hyu : ∀ p, |extend enum y.2.2 (fun _ => (3 / 2 : ℝ)) p| ≤ 2 :=
    abs_extend_perturbation_le_two enum fun j => hy.2.2 j (Set.mem_univ j)
  have h1 := abs_enrichedMeanLogPartition_sub_t_le (ρ := ρ) (L := L) hN hf hC w hx.2.1.1 hx.2.1.2.1
    hb hb0 hxu hx.1.1 hy.1.1
  have h2 := abs_enrichedMeanLogPartition_sub_hu_le (ρ := ρ) (L := L) hN hf hC w hx.2.1.1 hx.2.1.2.1
    hy.2.1.1 hy.2.1.2.1 hb hb0 hxu hyu (δh := dist x.2.1 y.2.1)
    (fun i => (Real.dist_eq _ _).symm.le.trans (dist_le_pi_dist _ _ i)) (δu := dist x.2.2 y.2.2)
    (fun p => (Real.dist_eq _ _).symm.le.trans (enum.injective.dist_extend_le _ _ _ p)) y.1
  have htri := abs_sub_le
    (enrichedMeanLogPartition (N := N) ρ f w b x.1 x.2.1 (extend enum x.2.2 fun _ => (3 / 2 : ℝ)))
    (enrichedMeanLogPartition (N := N) ρ f w b y.1 x.2.1 (extend enum x.2.2 fun _ => (3 / 2 : ℝ)))
    (enrichedMeanLogPartition (N := N) ρ f w b y.1 y.2.1 (extend enum y.2.2 fun _ => (3 / 2 : ℝ)))
  have hd1 : |x.1 - y.1| ≤ dist x y := by
    rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
  have hd2 : dist x.2.1 y.2.1 ≤ dist x y := by
    rw [Prod.dist_eq, Prod.dist_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hd3 : dist x.2.2 y.2.2 ≤ dist x y := by
    rw [Prod.dist_eq, Prod.dist_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hsq : 0 ≤ ∑' p, b p ^ 2 := tsum_nonneg fun p => sq_nonneg _
  calc _ ≤ (C : ℝ) * N * |x.1 - y.1| +
          ((3 / 2 : ℝ) * N * dist x.2.1 y.2.1 + 2 * 2 * dist x.2.2 y.2.2 * ∑' p, b p ^ 2) := by
        linarith
    _ ≤ (C : ℝ) * N * dist x y +
          ((3 / 2 : ℝ) * N * dist x y + 2 * 2 * dist x y * ∑' p, b p ^ 2) := by gcongr
    _ = _ := by ring

end SpinGlasses

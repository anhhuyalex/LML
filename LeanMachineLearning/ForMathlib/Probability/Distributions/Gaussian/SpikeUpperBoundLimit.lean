/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostEmpiricalLLN
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ScalarChannelMismatch
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikeBins
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianMomentBound
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.HoeffdingLogSumExp

/-!
# The upper bound for the spike-Wigner free entropy (L5)

This file completes the rigorous upper bound of Krzakala--Zdeborová, Section 8.4, replacing the
source's informal `δ`-function constraint and Laplace step with a finite cover of `[-R², R²]` by
overlap bins, the per-bin Guerra bound (`SpikeBins.lean`), and two sub-Gaussian maximal
inequalities (in the pair noise `ξ` and in the hidden signal `x₀`).

## Main results

* `ProbabilityTheory.abs_integral_log_scalarChannelZ_le`: uniform bound
  `|𝔼_ω log Z(√s a + ω)| ≤ 3 s R² / 2 + √s R` for `|a| ≤ R` and `s ≥ 0`.
* `ProbabilityTheory.exists_signed_interval_partition`: finite measurable partition of
  `[-R², R²]` into bins of radius `ε` with explicit signs `σ b ∈ {±1}` and `σ b * m b ≥ 0`.
* `ProbabilityTheory.integral_log_spikeWignerZ_le_of_eps`: finite-`N` upper bound
  `(1 / N) 𝔼 log Z_B ≤ S + λ ε² / 2 + (explicit error in log K, R, λ, t) / N` for any `S`
  dominating `Φ_den(λ m) - λ m² / 4` on `[0, R²]`.
* `ProbabilityTheory.limsup_integral_log_spikeWignerZ_le`: letting `N → ∞` (with
  `t = 1 / √(N + 1)`) and then `ε → 0` yields `limsup (1 / (N + 1)) 𝔼 log Z_B ≤ S`.

## References

* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Chapter 8, Section 8.4.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Pointwise bound on the scalar channel term -/

/-- **Bound on the expected log-partition function of the scalar channel at a fixed hidden value.**
For a prior supported in `[-R, R]`, `s ≥ 0`, and `|a| ≤ R`,
`|𝔼_ω log Z(√s a + ω)| ≤ 3 s R² / 2 + √s R`. -/
theorem abs_integral_log_scalarChannelZ_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {R s : ℝ}
    (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (hs : 0 ≤ s) {a : ℝ} (ha : |a| ≤ R) :
    |∫ ω, log (scalarChannelZ μ s (√s * a + ω)) ∂gaussianReal 0 1| ≤
      3 * s * R ^ 2 / 2 + √s * R := by
  have hR : 0 ≤ R := (abs_nonneg a).trans ha
  have hpt (ω : ℝ) : |log (scalarChannelZ μ s (√s * a + ω))| ≤
      3 * s * R ^ 2 / 2 + √s * R * |ω| := by
    have hmem := scalarChannelZ_mem_Icc hμ hs (√s * a + ω)
    have hlog : |log (scalarChannelZ μ s (√s * a + ω))| ≤
        √s * R * |√s * a + ω| + s * R ^ 2 / 2 := by
      rw [abs_le]
      constructor
      · have h1 := Real.log_le_log (exp_pos _) hmem.1
        rw [Real.log_exp] at h1; linarith
      · have h2 := Real.log_le_log (scalarChannelZ_pos hμ hs _) hmem.2
        rw [Real.log_exp] at h2; linarith
    have htri : |√s * a + ω| ≤ √s * R + |ω| :=
      (abs_add_le _ _).trans (by
        rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
        gcongr)
    calc |log (scalarChannelZ μ s (√s * a + ω))|
        ≤ √s * R * (√s * R + |ω|) + s * R ^ 2 / 2 := by
          refine hlog.trans ?_; gcongr
      _ = 3 * s * R ^ 2 / 2 + √s * R * |ω| := by
          have : √s * R * (√s * R) = s * R ^ 2 := by
            calc √s * R * (√s * R) = √s ^ 2 * R ^ 2 := by ring
              _ = s * R ^ 2 := by rw [sq_sqrt hs]
          linarith
  have habs_int : Integrable (fun ω : ℝ => |ω|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 2).integrable (by norm_num)).abs
  have hrhs_int : Integrable (fun ω : ℝ => 3 * s * R ^ 2 / 2 + √s * R * |ω|)
      (gaussianReal 0 1) :=
    (integrable_const _).add (habs_int.const_mul _)
  calc |∫ ω, log (scalarChannelZ μ s (√s * a + ω)) ∂gaussianReal 0 1|
      ≤ ∫ ω, |log (scalarChannelZ μ s (√s * a + ω))| ∂gaussianReal 0 1 :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, (3 * s * R ^ 2 / 2 + √s * R * |ω|) ∂gaussianReal 0 1 :=
        integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) hrhs_int (.of_forall hpt)
    _ = 3 * s * R ^ 2 / 2 + √s * R * ∫ ω, |ω| ∂gaussianReal 0 1 := by
        rw [integral_add (integrable_const _) (habs_int.const_mul _),
          integral_const, integral_const_mul]
        simp
    _ ≤ 3 * s * R ^ 2 / 2 + √s * R * 1 := by
        have := integral_abs_gaussianReal_le_one; gcongr
    _ = 3 * s * R ^ 2 / 2 + √s * R := by ring

/-! ### Finite signed partition of the overlap interval -/

/-- Partition of `Icc (-A) A` into finitely many measurable bins of radius `ε`, each carrying a
centre `m b ∈ Icc (-A) A` and a sign `σ b ∈ {1, -1}` with `0 ≤ σ b * m b`. -/
theorem exists_signed_interval_partition {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ (K : ℕ) (_ : 0 < K) (P : Fin K → Set ℝ) (m σ : Fin K → ℝ),
      (∀ b, MeasurableSet (P b)) ∧
      (∀ y ∈ Icc (-A) A, ∃ b, y ∈ P b) ∧
      (∀ b, m b ∈ Icc (-A) A) ∧
      (∀ b, σ b = 1 ∨ σ b = -1) ∧
      (∀ b, 0 ≤ σ b * m b) ∧
      (∀ b, ∀ y ∈ P b, |y - m b| ≤ ε) := by
  have hcomp : IsCompact (Icc (-A) A) := isCompact_Icc
  have : CompactSpace ↥(Icc (-A) A) := isCompact_iff_compactSpace.1 hcomp
  have htb : TotallyBounded (univ : Set ↥(Icc (-A) A)) :=
    isCompact_univ.totallyBounded
  obtain ⟨K, P₀, c₀, hPm, _, hPcov, hPdist⟩ :=
    MeasureTheory.exists_partition_edist_le_of_totallyBounded (Y := ↥(Icc (-A) A))
      htb (ENNReal.ofReal_pos.2 hε)
  have hK : 0 < K := by
    have h0 : (0 : ℝ) ∈ Icc (-A) A := ⟨by linarith, hA⟩
    have : (⟨0, h0⟩ : ↥(Icc (-A) A)) ∈ ⋃ b, P₀ b := by rw [hPcov]; trivial
    obtain ⟨b, _⟩ := mem_iUnion.1 this
    exact Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 b
  let P : Fin K → Set ℝ := fun b => Subtype.val '' P₀ b
  let m : Fin K → ℝ := fun b => (c₀ b).val
  let σ : Fin K → ℝ := fun b => if 0 ≤ m b then 1 else -1
  refine ⟨K, hK, P, m, σ, ?_, ?_, fun b => (c₀ b).property, ?_, ?_, ?_⟩
  · intro b
    exact (MeasurableEmbedding.subtypeVal isClosed_Icc.measurableSet).measurableSet_image.2 (hPm b)
  · intro y hy
    have : (⟨y, hy⟩ : ↥(Icc (-A) A)) ∈ ⋃ b, P₀ b := by rw [hPcov]; trivial
    obtain ⟨b, hb⟩ := mem_iUnion.1 this
    exact ⟨b, ⟨⟨y, hy⟩, hb, rfl⟩⟩
  · intro b; dsimp only [σ]; split_ifs <;> simp
  · intro b; dsimp only [σ]; split_ifs with h <;> linarith
  · intro b y hy
    obtain ⟨z, hz, rfl⟩ := hy
    have hd := hPdist b z hz
    rw [Subtype.edist_eq, edist_dist, Real.dist_eq,
      ENNReal.ofReal_le_ofReal_iff hε.le] at hd
    exact hd

/-- A sign `σ = ±1` with `0 ≤ σ m` gives `σ m = |m|`. -/
private theorem sign_mul_eq_abs {σ m : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : 0 ≤ σ * m) :
    σ * m = |m| := by
  rcases hσ with rfl | rfl
  · rw [one_mul, abs_of_nonneg (by simpa using h)]
  · rw [neg_one_mul, abs_of_nonpos (by linarith)]

/-! ### Finite-`N` upper bound (L5) -/

/-- The scalar-channel expectation `ψ(a) = 𝔼_ω log Z(√s (σ a) + ω)` is measurable in `a`. -/
private theorem measurable_integral_log_scalarChannelZ (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {R s : ℝ} (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (hs : 0 ≤ s) {σ : ℝ} :
    Measurable fun a : ℝ =>
      ∫ ω, log (scalarChannelZ μ s (√s * (σ * a) + ω)) ∂gaussianReal 0 1 := by
  have hcont := continuous_log_scalarChannelZ hμ hs
  have hm : Measurable fun p : ℝ × ℝ => log (scalarChannelZ μ s (√s * (σ * p.1) + p.2)) :=
    hcont.measurable.comp (by fun_prop)
  exact hm.integral_prod_right'

/-- Relating the spike-Wigner expectation `𝔼_{x₀} 𝔼_ξ log Z_B` to the clamped separable channel
at angle `θ = π / 2`. -/
private theorem integral_separableLogZ_spike_clamp_eq {ι : Type*} [Fintype ι] [LinearOrder ι]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {R lam : ℝ}
    (hμ : ∀ᵐ x ∂μ, |x| ≤ R) :
    ∫ x₀, ∫ z, separableLogZ (Measure.pi fun _ : ι => μ) (spikeStrength lam 0 (π / 2))
        (spikeFeature (fun x i => max (-R) (min R (x i)))) x₀ z
        ∂Measure.pi (fun _ : SymPairs ι ⊕ ι => gaussianReal 0 1)
        ∂Measure.pi (fun _ : ι => μ) =
      ∫ x₀, ∫ ξ, log (spikeWignerZ μ lam x₀ ξ)
        ∂Measure.pi (fun _ : SymPairs ι => gaussianReal 0 1)
        ∂Measure.pi (fun _ : ι => μ) := by
  set ν := Measure.pi fun _ : ι => μ
  set v : (ι → ℝ) → ι → ℝ := fun x i => max (-R) (min R (x i))
  have hvm : ∀ i, Measurable fun x : ι → ℝ => v x i := fun i =>
    measurable_const.max (measurable_const.min (measurable_pi_apply i))
  have hae : ∀ᵐ x ∂ν, ∀ i, |x i| ≤ R := by
    rw [ae_all_iff]
    exact fun i => (measurePreserving_eval (fun _ : ι => μ) i).quasiMeasurePreserving.ae hμ
  have hvid : ∀ x i, |x i| ≤ R → v x i = x i := fun x i h => by
    have h' := abs_le.1 h
    dsimp only [v]; rw [min_eq_right h'.2, max_eq_right h'.1]
  have hv_ae : ∀ᵐ x ∂ν, ∀ k, spikeFeature v k x = spikeFeature (fun y (i : ι) => y i) k x := by
    filter_upwards [hae] with x hx k
    rcases k with p | i <;> simp [spikeFeature_def, hvid x _ (hx _)]
  have hπ : spikeStrength (ι := ι) lam 0 (π / 2) =
      Sum.elim (fun _ => √(lam / Fintype.card ι)) fun _ => 0 := by
    simp [spikeStrength_def]
  calc _ = separableFreeEntropy ν (spikeStrength lam 0 (π / 2)) (spikeFeature v) := rfl
    _ = separableFreeEntropy ν (spikeStrength lam 0 (π / 2))
          (spikeFeature fun y (i : ι) => y i) := separableFreeEntropy_congr_ae hv_ae _
    _ = separableFreeEntropy ν (fun _ : SymPairs ι => √(lam / Fintype.card ι))
          (fun p (x : ι → ℝ) => x p.val.1 * x p.val.2) := by
        rw [hπ, spikeFeature_def, separableFreeEntropy_elim_zero_right (fun p => by fun_prop)]
    _ = _ := separableFreeEntropy_pairs_eq μ lam

/-- **Finite-`N` upper bound for the spike-Wigner free entropy (Section 8.4, L5).**
For any prior supported in `[-R, R]`, any `lam ≥ 0`, any `ε > 0`, and any real `S` dominating
`Φ_den(lam m) - lam m² / 4` for all `m ∈ [0, R²]`, there exists a bin count `K > 0` depending only
on `R` and `ε` such that for every nonempty finite linear order `ι` and every `t ∈ (0, 1]`,
`(1 / N) 𝔼 log Z_B ≤ S + λ ε² / 2 + λ R⁴ / (2 N) + 2 log K / (N t) + c t`. -/
theorem exists_card_integral_log_spikeWignerZ_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {R lam ε S : ℝ} (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (hlam : 0 ≤ lam) (hε : 0 < ε)
    (hS : ∀ m ∈ Icc 0 (R ^ 2), scalarChannelFreeEntropy μ (lam * m) - lam * m ^ 2 / 4 ≤ S) :
    ∃ (K : ℕ) (_ : 0 < K),
      ∀ {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {t : ℝ}, 0 < t → t ≤ 1 →
        (∫ x₀, ∫ ξ, log (spikeWignerZ μ lam x₀ ξ)
            ∂Measure.pi (fun _ : SymPairs ι => gaussianReal 0 1)
            ∂Measure.pi (fun _ : ι => μ)) / Fintype.card ι ≤
          S + lam * ε ^ 2 / 2 + lam * R ^ 4 / (2 * Fintype.card ι) +
            2 * Real.log K / (Fintype.card ι * t) +
            (2 * lam * (R * R + R) ^ 2 +
              (3 * lam * R ^ 2 * R ^ 2 / 2 + √(lam * R ^ 2) * R) ^ 2 / 2) * t := by
  have hR : 0 ≤ R := by obtain ⟨x, hx⟩ := hμ.exists; exact (abs_nonneg x).trans hx
  obtain ⟨K, hK, P, m, σ, hPm, hPcov, hm_mem, hσ, hσm, hPdist⟩ :=
    exists_signed_interval_partition (sq_nonneg R) hε
  refine ⟨K, hK, fun {ι} _ _ _ {t} ht0 ht1 => ?_⟩
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  set N : ℝ := (Fintype.card ι : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  set ν := Measure.pi fun _ : ι => μ
  set v : (ι → ℝ) → ι → ℝ := fun x i => max (-R) (min R (x i))
  have hvm : ∀ i, Measurable fun x : ι → ℝ => v x i := fun i =>
    measurable_const.max (measurable_const.min (measurable_pi_apply i))
  have hvb : ∀ x i, |v x i| ≤ R := fun x i => by
    rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hvid : ∀ x i, |x i| ≤ R → v x i = x i := fun x i h => by
    have h' := abs_le.1 h
    dsimp only [v]; rw [min_eq_right h'.2, max_eq_right h'.1]
  have hae : ∀ᵐ x ∂ν, ∀ i, |x i| ≤ R := by
    rw [ae_all_iff]
    exact fun i => (measurePreserving_eval (fun _ : ι => μ) i).quasiMeasurePreserving.ae hμ
  -- Per-bin scalar functions and shifts.
  let s_b : Fin K → ℝ := fun b => lam * (σ b * m b)
  let ψ : Fin K → ℝ → ℝ := fun b a =>
    ∫ ω, log (scalarChannelZ μ (s_b b) (√(s_b b) * (σ b * a) + ω)) ∂gaussianReal 0 1
  let d : Fin K → ℝ := fun b =>
    -lam * N * m b ^ 2 / 4 + lam * N * ε ^ 2 / 2 + lam * R ^ 4 / 2
  set Mψ : ℝ := 3 * (lam * R ^ 2) * R ^ 2 / 2 + √(lam * R ^ 2) * R
  have hsb_mem (b : Fin K) : s_b b ∈ Icc 0 (lam * R ^ 2) := by
    have habs : |m b| ≤ R ^ 2 := abs_le.2 (hm_mem b)
    have hsm := sign_mul_eq_abs (hσ b) (hσm b)
    exact ⟨mul_nonneg hlam (hσm b), by
      simp only [s_b, hsm]; exact mul_le_mul_of_nonneg_left habs hlam⟩
  have hψm (b : Fin K) : Measurable (ψ b) :=
    measurable_integral_log_scalarChannelZ μ hμ (hsb_mem b).1
  have hψabs (b : Fin K) (a : ℝ) (ha : |a| ≤ R) : |ψ b a| ≤ Mψ := by
    have hσa : |σ b * a| ≤ R := by
      rw [abs_mul]; rcases hσ b with h | h <;> simpa [h] using ha
    have h1 := abs_integral_log_scalarChannelZ_le μ hμ (hsb_mem b).1 hσa
    have hsle : s_b b ≤ lam * R ^ 2 := (hsb_mem b).2
    have hsq : √(s_b b) ≤ √(lam * R ^ 2) := Real.sqrt_le_sqrt hsle
    exact h1.trans (add_le_add (by gcongr) (mul_le_mul_of_nonneg_right hsq hR))
  have hψbd (b : Fin K) : ∀ᵐ a ∂μ, ψ b a ∈ Icc (-Mψ) Mψ := by
    filter_upwards [hμ] with a ha
    exact abs_le.1 (hψabs b a ha)
  have hmean_b (b : Fin K) : N * ∫ a, ψ b a ∂μ + d b ≤
      N * S + lam * N * ε ^ 2 / 2 + lam * R ^ 4 / 2 := by
    have hsm_le : σ b * m b ∈ Icc 0 (R ^ 2) := by
      have habs : |m b| ≤ R ^ 2 := abs_le.2 (hm_mem b)
      exact ⟨hσm b, by rw [sign_mul_eq_abs (hσ b) (hσm b)]; exact habs⟩
    have hφ : ∫ a, ψ b a ∂μ ≤ scalarChannelFreeEntropy μ (s_b b) := by
      obtain ⟨C, c, hC, hc, hb⟩ := isExpBdd_log_Z hμ (hsb_mem b).1
      have hfi : Integrable (fun q : ℝ × ℝ =>
          log (scalarChannelZ μ (s_b b) (√(s_b b) * q.1 + q.2)))
          (μ.prod (gaussianReal 0 1)) := by
        simpa only [one_mul] using (integrable_prod_scalarChannel hμ (hsb_mem b).1
          (φ := fun _ => 1) continuous_const (continuous_log_scalarChannelZ hμ (hsb_mem b).1) hc
          (fun y => hb (s_b b) ⟨(hsb_mem b).1, le_rfl⟩ y)).1
      rcases hσ b with h | h
      · have heq : ∫ a, ψ b a ∂μ = scalarChannelFreeEntropy μ (s_b b) := by
          simp only [ψ, h, one_mul]
          rw [scalarChannelFreeEntropy_def, integral_prod _ hfi]
        exact heq.le
      · simp only [ψ, h, neg_one_mul]
        have hfi_neg : Integrable (fun q : ℝ × ℝ =>
            log (scalarChannelZ μ (s_b b) (√(s_b b) * -q.1 + q.2)))
            (μ.prod (gaussianReal 0 1)) := by
          have hmn : MeasurePreserving (fun x : ℝ => -x) μ (μ.map fun x => -x) :=
            ⟨measurable_neg, rfl⟩
          have hfi' : Integrable (fun q : ℝ × ℝ =>
              log (scalarChannelZ μ (s_b b) (√(s_b b) * q.1 + q.2)))
              ((μ.map fun x => -x).prod (gaussianReal 0 1)) := by
            simpa only [one_mul] using (integrable_prod_scalarChannel (ae_abs_le_map_neg hμ)
              (hsb_mem b).1 (φ := fun _ => 1) continuous_const
              (continuous_log_scalarChannelZ hμ (hsb_mem b).1) hc
              (fun y => hb (s_b b) ⟨(hsb_mem b).1, le_rfl⟩ y)).1
          exact (hmn.prod (MeasurePreserving.id _)).integrable_comp_of_integrable hfi'
        rw [← integral_prod _ hfi_neg]
        exact integral_log_scalarChannelZ_neg_le μ hμ (hsb_mem b).1
    have hσ2 : (σ b) ^ 2 = 1 := by rcases hσ b with h | h <;> rw [h] <;> norm_num
    have hmb2 : (σ b * m b) ^ 2 = m b ^ 2 := by rw [mul_pow, hσ2, one_mul]
    have hSval := hS (σ b * m b) hsm_le
    rw [hmb2] at hSval
    calc N * ∫ a, ψ b a ∂μ + d b
        ≤ N * scalarChannelFreeEntropy μ (s_b b) + d b := by
          have := mul_le_mul_of_nonneg_left hφ hNpos.le
          linarith
      _ = N * (scalarChannelFreeEntropy μ (lam * (σ b * m b)) - lam * m b ^ 2 / 4) +
            lam * N * ε ^ 2 / 2 + lam * R ^ 4 / 2 := by
          dsimp only [d, s_b]; ring
      _ ≤ N * S + lam * N * ε ^ 2 / 2 + lam * R ^ 4 / 2 := by
          have := mul_le_mul_of_nonneg_left hSval hNpos.le
          linarith
  -- Pointwise bound at a fixed hidden signal x₀ ∈ [-R, R]^N.
  set V_xi : ℝ :=
    (∑ _k : SymPairs ι ⊕ ι, (√(lam / N) * (R * R + R)) ^ 2) * t
  have hV_xi_le : V_xi ≤ 2 * lam * (R * R + R) ^ 2 * N * t := by
    have hcard : (Fintype.card (SymPairs ι ⊕ ι) : ℝ) ≤ 2 * N ^ 2 := by
      rw [Fintype.card_sum, Nat.cast_add]
      have h1 : (Fintype.card (SymPairs ι) : ℝ) ≤ N ^ 2 := card_symPairs_le_sq
      have h2 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 Fintype.card_pos
      nlinarith
    have hsq : (√(lam / N) * (R * R + R)) ^ 2 = lam / N * (R * R + R) ^ 2 := by
      rw [mul_pow, sq_sqrt (div_nonneg hlam hNpos.le)]
    calc V_xi = (Fintype.card (SymPairs ι ⊕ ι) : ℝ) * (lam / N * (R * R + R) ^ 2) * t := by
          simp [V_xi, hsq]
      _ ≤ (2 * N ^ 2) * (lam / N * (R * R + R) ^ 2) * t := by gcongr
      _ = 2 * lam * (R * R + R) ^ 2 * N * t := by field_simp
  have hpt (x₀ : ι → ℝ) (hx₀ : ∀ i, |x₀ i| ≤ R) :
      ∫ z, separableLogZ ν (spikeStrength lam 0 (π / 2)) (spikeFeature v) x₀ z
          ∂Measure.pi (fun _ : SymPairs ι ⊕ ι => gaussianReal 0 1) ≤
        log (∑ b : Fin K, exp (∑ i : ι, ψ b (x₀ i) + d b)) +
          (Real.log K / t + V_xi) := by
    let S_bin : Fin K → Set (ι → ℝ) := fun b =>
      {x | (∀ i, |x i| ≤ R) ∧ (∑ i, x₀ i * x i) / N ∈ P b}
    have hS_meas (b : Fin K) : MeasurableSet (S_bin b) := by
      have h1 : MeasurableSet {x : ι → ℝ | ∀ i, |x i| ≤ R} := by
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun i => measurableSet_le
          (continuous_abs.measurable.comp (measurable_pi_apply i)) measurable_const
      have hq : Measurable fun x : ι → ℝ => (∑ i, x₀ i * x i) / N :=
        (Finset.measurable_sum Finset.univ fun i _ =>
          (measurable_const (a := x₀ i)).mul (measurable_pi_apply i)).div_const N
      exact h1.inter (hq (hPm b))
    have hbin (b : Fin K) (x : ι → ℝ) (hx : x ∈ S_bin b) :
        |(∑ i, x₀ i * x i) - N * m b| ≤ N * ε := by
      have hd := hPdist b _ hx.2
      calc |(∑ i, x₀ i * x i) - N * m b|
          = N * |(∑ i, x₀ i * x i) / N - m b| := by
            have h : (∑ i, x₀ i * x i) - N * m b = N * ((∑ i, x₀ i * x i) / N - m b) := by
              field_simp
            rw [h, abs_mul, abs_of_pos hNpos]
        _ ≤ N * ε := mul_le_mul_of_nonneg_left hd hNpos.le
    have hcover : ∀ᵐ x ∂ν, ∃ b : Fin K, x ∈ S_bin b := by
      filter_upwards [hae] with x hx
      have hov : (∑ i, x₀ i * x i) / N ∈ Icc (-R ^ 2) (R ^ 2) := by
        rw [Set.mem_Icc, ← abs_le]
        calc |(∑ i, x₀ i * x i) / N|
            = |∑ i, x₀ i * x i| / N := by rw [abs_div, abs_of_pos hNpos]
          _ ≤ (∑ i : ι, |x₀ i * x i|) / N := by
              gcongr; exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ (∑ _i : ι, R ^ 2) / N := by
              gcongr with i
              rw [abs_mul, sq]; exact mul_le_mul (hx₀ i) (hx i) (abs_nonneg _) hR
          _ = R ^ 2 := by simp [N]
      obtain ⟨b, hb⟩ := hPcov _ hov
      exact ⟨b, hx, hb⟩
    have hB (b : Fin K) (_ : ν (S_bin b) ≠ 0) :
        (∑ i : ι, ∫ ω, log (scalarChannelZ μ (s_b b) (√(s_b b) * (σ b * x₀ i) + ω))
          ∂gaussianReal 0 1) - lam * N * m b ^ 2 / 4 + lam * N * ε ^ 2 / 2 + lam * R ^ 4 / 2 ≤
          log (∑ b' : Fin K, exp (∑ i : ι, ψ b' (x₀ i) + d b')) := by
      have heq : (∑ i : ι, ∫ ω, log (scalarChannelZ μ (s_b b) (√(s_b b) * (σ b * x₀ i) + ω))
            ∂gaussianReal 0 1) - lam * N * m b ^ 2 / 4 + lam * N * ε ^ 2 / 2 + lam * R ^ 4 / 2 =
          ∑ i : ι, ψ b (x₀ i) + d b := by dsimp only [ψ, d]; ring
      rw [heq, ← Real.log_exp (∑ i : ι, ψ b (x₀ i) + d b)]
      exact Real.log_le_log (exp_pos _)
        (Finset.single_le_sum (f := fun b' => exp (∑ i : ι, ψ b' (x₀ i) + d b'))
          (fun b' _ => (exp_pos _).le) (Finset.mem_univ b))
    simpa only [Fintype.card_fin] using
      integral_separableLogZ_spike_le_of_bins μ hμ hvm hvb hvid hlam hx₀ S_bin hS_meas m σ hσ
        hσm hbin hcover hB ht0 ht1
  -- Integrate over x₀ and apply Hoeffding log-sum-exp.
  have hA_str (k : SymPairs ι ⊕ ι) :
      |spikeStrength (ι := ι) lam 0 (π / 2) k| ≤ √(lam / N) := by
    rcases k with p | i
    · simp only [spikeStrength_def, Sum.elim_inl, sin_pi_div_two, mul_one]
      exact (abs_of_nonneg (sqrt_nonneg _)).le
    · simp only [spikeStrength_def, Sum.elim_inr, cos_pi_div_two, mul_zero, abs_zero]
      exact sqrt_nonneg _
  have hlhs_int : Integrable (fun x₀ =>
      ∫ z, separableLogZ ν (spikeStrength lam 0 (π / 2)) (spikeFeature v) x₀ z
        ∂Measure.pi (fun _ : SymPairs ι ⊕ ι => gaussianReal 0 1)) ν := by
    exact integrable_integral_separableLogZ (ν := ν) (measurable_spikeFeature hvm)
      (abs_spikeFeature_le hvb hR) _ hA_str
  have hlog_int : Integrable (fun x₀ : ι → ℝ =>
      log (∑ b : Fin K, exp (∑ i : ι, ψ b (x₀ i) + d b))) ν := by
    have hm (b : Fin K) : Measurable fun x₀ : ι → ℝ => ∑ i : ι, ψ b (x₀ i) + d b :=
      (Finset.measurable_sum Finset.univ fun i _ =>
        (hψm b).comp (measurable_pi_apply i)).add measurable_const
    refine (integrable_const (|log K| + N * Mψ + ∑ b : Fin K, |d b|)).mono' ?_ ?_
    · exact (Finset.measurable_sum Finset.univ fun b _ => (hm b).exp).log.aestronglyMeasurable
    · filter_upwards [hae] with x₀ hx₀
      rw [Real.norm_eq_abs]
      set Dmax : ℝ := ∑ b : Fin K, |d b|
      have hterm (b : Fin K) : |∑ i : ι, ψ b (x₀ i) + d b| ≤ N * Mψ + Dmax := by
        have h1 : |∑ i : ι, ψ b (x₀ i)| ≤ N * Mψ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hb (i : ι) : |ψ b (x₀ i)| ≤ Mψ := hψabs b _ (hx₀ i)
          exact (Finset.sum_le_sum fun i _ => hb i).trans_eq (by simp [N])
        have h2 : |d b| ≤ Dmax :=
          Finset.single_le_sum (fun b' _ => abs_nonneg (d b')) (Finset.mem_univ b)
        exact (abs_add_le _ _).trans (add_le_add h1 h2)
      rw [abs_le]
      have hpos : 0 < ∑ b : Fin K, exp (∑ i : ι, ψ b (x₀ i) + d b) :=
        Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty
      constructor
      · have h0 : exp (-(N * Mψ + Dmax)) ≤ ∑ b : Fin K, exp (∑ i : ι, ψ b (x₀ i) + d b) :=
          (exp_le_exp.2 (abs_le.1 (hterm ⟨0, hK⟩)).1).trans
            (Finset.single_le_sum (f := fun b' => exp (∑ i : ι, ψ b' (x₀ i) + d b'))
              (fun b' _ => (exp_pos _).le) (Finset.mem_univ (⟨0, hK⟩ : Fin K)))
        have hl := Real.log_le_log (exp_pos _) h0
        rw [Real.log_exp] at hl; linarith [abs_nonneg (log K)]
      · have h1 : ∑ b : Fin K, exp (∑ i : ι, ψ b (x₀ i) + d b) ≤
            (K : ℝ) * exp (N * Mψ + Dmax) := by
          calc _ ≤ ∑ _b : Fin K, exp (N * Mψ + Dmax) :=
                Finset.sum_le_sum fun b _ => exp_le_exp.2 (abs_le.1 (hterm b)).2
            _ = (K : ℝ) * exp (N * Mψ + Dmax) := by simp
        have hl := Real.log_le_log hpos h1
        rw [Real.log_mul (Nat.cast_ne_zero.2 hK.ne') (exp_pos _).ne', Real.log_exp] at hl
        linarith [le_abs_self (log K)]
  have havg := integral_mono_ae hlhs_int (hlog_int.add (integrable_const _))
    (hae.mono fun x₀ hx₀ => hpt x₀ hx₀)
  simp only [Pi.add_apply] at havg
  rw [integral_add hlog_int (integrable_const _), integral_const, probReal_univ, one_smul] at havg
  have hhoeff := integral_log_sum_exp_sum_comp_le (ι := ι) (κ := Fin K) μ hψm hψbd d hmean_b ht0 ht1
  have hM0 : 0 ≤ Mψ := by positivity
  have hnn : (‖Mψ - (-Mψ)‖₊ / 2 : ℝ≥0) = Mψ.toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal Mψ hM0, sub_neg_eq_add,
      ← two_mul, abs_of_nonneg (by positivity)]
    simp
  rw [hnn, Fintype.card_fin] at hhoeff
  have hhoeff_real :
      ((Fintype.card ι : ℝ≥0) * Mψ.toNNReal ^ 2 : ℝ≥0) * t / 2 = N * Mψ ^ 2 * t / 2 := by
    push_cast
    rw [Real.coe_toNNReal Mψ hM0]
  rw [hhoeff_real] at hhoeff
  rw [← integral_separableLogZ_spike_clamp_eq μ hμ, div_le_iff₀ hNpos]
  calc _ ≤ (N * S + lam * N * ε ^ 2 / 2 + lam * R ^ 4 / 2 +
            (Real.log K / t + N * Mψ ^ 2 * t / 2)) +
          (Real.log K / t + 2 * lam * (R * R + R) ^ 2 * N * t) := by
        linarith [havg, hhoeff, hV_xi_le]
    _ = (S + lam * ε ^ 2 / 2 + lam * R ^ 4 / (2 * N) + 2 * Real.log K / (N * t) +
          (2 * lam * (R * R + R) ^ 2 + Mψ ^ 2 / 2) * t) * N := by
        field_simp; ring
    _ = _ := by simp only [Mψ]; ring

/-- **`limsup` upper bound for the spike-Wigner free entropy (L5).** For any prior supported in
`[-R, R]`, any `lam ≥ 0`, and any `S` dominating `Φ_den(lam m) - lam m² / 4` on `[0, R²]`,
`limsup_{N → ∞} (1 / (N + 1)) 𝔼 log Z_B(Fin (N + 1)) ≤ S`. -/
theorem limsup_integral_log_spikeWignerZ_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {R lam S : ℝ} (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (hlam : 0 ≤ lam)
    (hS : ∀ m ∈ Icc 0 (R ^ 2), scalarChannelFreeEntropy μ (lam * m) - lam * m ^ 2 / 4 ≤ S) :
    limsup (fun N : ℕ =>
      (∫ x₀, ∫ ξ, log (spikeWignerZ μ lam x₀ ξ)
        ∂Measure.pi (fun _ : SymPairs (Fin (N + 1)) => gaussianReal 0 1)
        ∂Measure.pi (fun _ : Fin (N + 1) => μ)) / ((N + 1 : ℕ) : ℝ)) atTop ≤ S := by
  set f : ℕ → ℝ := fun N =>
    (∫ x₀, ∫ ξ, log (spikeWignerZ μ lam x₀ ξ)
      ∂Measure.pi (fun _ : SymPairs (Fin (N + 1)) => gaussianReal 0 1)
      ∂Measure.pi (fun _ : Fin (N + 1) => μ)) / ((N + 1 : ℕ) : ℝ)
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop f :=
    isCoboundedUnder_le_of_eventually_le _ (Eventually.of_forall fun N => by
      have h := scalarChannelFreeEntropy_sub_le_integral_log_spikeWignerZ (ι := Fin (N + 1))
        μ hμ hlam (m := 0) le_rfl
      simpa [f, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using h)
  have heps (ε : ℝ) (hε : 0 < ε) : limsup f atTop ≤ S + lam * ε ^ 2 / 2 := by
    obtain ⟨K, hK, hbound⟩ := exists_card_integral_log_spikeWignerZ_le μ hμ hlam hε hS
    set C : ℝ := 2 * lam * (R * R + R) ^ 2 +
      (3 * lam * R ^ 2 * R ^ 2 / 2 + √(lam * R ^ 2) * R) ^ 2 / 2
    let rhs : ℕ → ℝ := fun N =>
      S + lam * ε ^ 2 / 2 + lam * R ^ 4 / (2 * ((N + 1 : ℕ) : ℝ)) +
        2 * Real.log K / (((N + 1 : ℕ) : ℝ) * (√((N + 1 : ℕ) : ℝ))⁻¹) +
        C * (√((N + 1 : ℕ) : ℝ))⁻¹
    have hle : ∀ N, f N ≤ rhs N := fun N => by
      have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos N)
      have h1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
      have ht0 : 0 < (√((N + 1 : ℕ) : ℝ))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hpos)
      have ht1 : (√((N + 1 : ℕ) : ℝ))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 h1)
      simpa only [f, rhs, Fintype.card_fin, C] using hbound (ι := Fin (N + 1)) ht0 ht1
    have htend : Tendsto rhs atTop (𝓝 (S + lam * ε ^ 2 / 2)) := by
      have hnat : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      have hsqrt : Tendsto (fun N : ℕ => √((N + 1 : ℕ) : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp hnat
      have h1 : Tendsto (fun N : ℕ => lam * R ^ 4 / (2 * ((N + 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (hnat.const_mul_atTop (by norm_num))
      have h2 : Tendsto (fun N : ℕ =>
          2 * Real.log K / (((N + 1 : ℕ) : ℝ) * (√((N + 1 : ℕ) : ℝ))⁻¹)) atTop (𝓝 0) := by
        have heq (N : ℕ) : ((N + 1 : ℕ) : ℝ) * (√((N + 1 : ℕ) : ℝ))⁻¹ = √((N + 1 : ℕ) : ℝ) := by
          have hp : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos N)
          have hsn : √((N + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
          field_simp; exact (Real.sq_sqrt hp.le).symm
        simp_rw [heq]
        exact tendsto_const_nhds.div_atTop hsqrt
      have h3 : Tendsto (fun N : ℕ => C * (√((N + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp hsqrt).const_mul C
      have hsum := ((tendsto_const_nhds (x := S + lam * ε ^ 2 / 2)).add h1).add h2 |>.add h3
      simpa only [rhs, add_zero] using hsum
    exact (limsup_le_limsup (Eventually.of_forall hle) hcobdd htend.isBoundedUnder_le).trans_eq
      htend.limsup_eq
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  by_cases hlam0 : lam = 0
  · linarith [show limsup f atTop ≤ S by simpa [hlam0] using heps 1 one_pos]
  · have hlp : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hlam0)
    have hε : 0 < √(2 * δ / lam) := Real.sqrt_pos.2 (by positivity)
    calc limsup f atTop ≤ S + lam * √(2 * δ / lam) ^ 2 / 2 := heps _ hε
      _ = S + δ := by rw [Real.sq_sqrt (by positivity)]; field_simp

end ProbabilityTheory

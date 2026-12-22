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
    |∫ ω, log (Z[μ, s, (√s * a + ω)]) ∂gaussianReal 0 1| ≤
      3 * s * R ^ 2 / 2 + √s * R := by
  have hR : 0 ≤ R := (abs_nonneg a).trans ha
  have hpt (ω : ℝ) : |log (Z[μ, s, (√s * a + ω)])| ≤
      3 * s * R ^ 2 / 2 + √s * R * |ω| := by
    have hmem := scalarChannelZ_mem_Icc hμ hs (√s * a + ω)
    have hlog : |log (Z[μ, s, (√s * a + ω)])| ≤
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
    calc |log (Z[μ, s, (√s * a + ω)])|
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
  calc |∫ ω, log (Z[μ, s, (√s * a + ω)]) ∂gaussianReal 0 1|
      ≤ ∫ ω, |log (Z[μ, s, (√s * a + ω)])| ∂gaussianReal 0 1 :=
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

/-! ### The scalar term of one bin -/

/-- The scalar-channel expectation `ψ(a) = 𝔼_ω log Z(√s (σ a) + ω)` is measurable in `a`. -/
private theorem measurable_integral_log_scalarChannelZ (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {R s : ℝ} (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (hs : 0 ≤ s) {σ : ℝ} :
    Measurable fun a : ℝ =>
      ∫ ω, log (Z[μ, s, (√s * (σ * a) + ω)]) ∂gaussianReal 0 1 := by
  have hcont := continuous_log_scalarChannelZ hμ hs
  have hm : Measurable fun p : ℝ × ℝ => log (Z[μ, s, (√s * (σ * p.1) + p.2)]) :=
    hcont.measurable.comp (by fun_prop)
  exact hm.integral_prod_right'

/-- **Signed scalar term, mean bound.** For a sign `σ = ±1`, the average over the hidden value of
the expected log-partition function of the scalar channel at the reflected value `σ a` is at most
the scalar free entropy `Φ_den(s)`: equality for `σ = 1`, the mismatch inequality for `σ = -1`. -/
theorem integral_integral_log_scalarChannelZ_signed_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {R s σ : ℝ} (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (hs : 0 ≤ s) (hσ : σ = 1 ∨ σ = -1) :
    ∫ a, ∫ ω, log (Z[μ, s, (√s * (σ * a) + ω)]) ∂gaussianReal 0 1 ∂μ ≤
      scalarChannelFreeEntropy μ s := by
  obtain ⟨C, c, hC, hc, hb⟩ := isExpBdd_log_Z hμ hs
  have hfi : Integrable (fun q : ℝ × ℝ => log (Z[μ, s, (√s * q.1 + q.2)]))
      (μ.prod (gaussianReal 0 1)) := by
    simpa only [one_mul] using (integrable_prod_scalarChannel hμ hs
      (φ := fun _ => 1) continuous_const (continuous_log_scalarChannelZ hμ hs) hc
      (fun y => hb s ⟨hs, le_rfl⟩ y)).1
  rcases hσ with rfl | rfl
  · refine le_of_eq ?_
    simp only [one_mul]
    rw [scalarChannelFreeEntropy_def, integral_prod _ hfi]
  · simp only [neg_one_mul]
    have hmn : MeasurePreserving (fun x : ℝ => -x) μ (μ.map fun x => -x) :=
      ⟨measurable_neg, rfl⟩
    have hfi' : Integrable (fun q : ℝ × ℝ => log (Z[μ, s, (√s * q.1 + q.2)]))
        ((μ.map fun x => -x).prod (gaussianReal 0 1)) := by
      simpa only [one_mul] using (integrable_prod_scalarChannel (ae_abs_le_map_neg hμ) hs
        (φ := fun _ => 1) continuous_const (continuous_log_scalarChannelZ hμ hs) hc
        (fun y => hb s ⟨hs, le_rfl⟩ y)).1
    have hfi_neg : Integrable (fun q : ℝ × ℝ => log (Z[μ, s, (√s * -q.1 + q.2)]))
        (μ.prod (gaussianReal 0 1)) :=
      (hmn.prod (MeasurePreserving.id _)).integrable_comp_of_integrable hfi'
    rw [← integral_prod _ hfi_neg]
    exact integral_log_scalarChannelZ_neg_le μ hμ hs

/-- **Signed scalar term, pointwise bound.** For `|a| ≤ R`, a sign `σ = ±1` and `0 ≤ s ≤ c`,
`|𝔼_ω log Z(√s (σ a) + ω)| ≤ 3 c R² / 2 + √c R`. -/
private theorem abs_integral_log_scalarChannelZ_signed_le (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {R s c σ a : ℝ} (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (hs : 0 ≤ s) (hsc : s ≤ c)
    (hσ : σ = 1 ∨ σ = -1) (ha : |a| ≤ R) :
    |∫ ω, log (Z[μ, s, (√s * (σ * a) + ω)]) ∂gaussianReal 0 1| ≤
      3 * c * R ^ 2 / 2 + √c * R := by
  have hR : 0 ≤ R := (abs_nonneg a).trans ha
  have hσa : |σ * a| ≤ R := by
    rw [abs_mul]; rcases hσ with h | h <;> simpa [h] using ha
  refine (abs_integral_log_scalarChannelZ_le μ hμ hs hσa).trans (add_le_add ?_ ?_)
  · gcongr
  · exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsc) hR

/-! ### The bins of one hidden signal -/

/-- The bin `{x : |x_i| ≤ R, (x₀ · x) / N ∈ P}` of candidates with overlap in `P`. -/
private theorem measurableSet_overlap_bin {ι : Type*} [Fintype ι] (R : ℝ) (x₀ : ι → ℝ)
    {P : Set ℝ} (hP : MeasurableSet P) :
    MeasurableSet {x : ι → ℝ |
      (∀ i, |x i| ≤ R) ∧ (∑ i, x₀ i * x i) / Fintype.card ι ∈ P} := by
  have h1 : MeasurableSet {x : ι → ℝ | ∀ i, |x i| ≤ R} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le
      (continuous_abs.measurable.comp (measurable_pi_apply i)) measurable_const
  have hq : Measurable fun x : ι → ℝ => (∑ i, x₀ i * x i) / Fintype.card ι :=
    (Finset.measurable_sum Finset.univ fun i _ =>
      (measurable_const (a := x₀ i)).mul (measurable_pi_apply i)).div_const _
  exact h1.inter (hq hP)

/-- Candidates in the bin of `P ⊆ [m - ε, m + ε]` have overlap `x₀ · x` within `N ε` of `N m`. -/
private theorem abs_overlap_sub_le_of_mem {ι : Type*} [Fintype ι] [Nonempty ι] (x₀ x : ι → ℝ)
    {P : Set ℝ} {m ε : ℝ} (hP : ∀ y ∈ P, |y - m| ≤ ε)
    (hx : (∑ i, x₀ i * x i) / Fintype.card ι ∈ P) :
    |(∑ i, x₀ i * x i) - Fintype.card ι * m| ≤ Fintype.card ι * ε := by
  have hNpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  calc |(∑ i, x₀ i * x i) - Fintype.card ι * m|
      = Fintype.card ι * |(∑ i, x₀ i * x i) / Fintype.card ι - m| := by
        have h : (∑ i, x₀ i * x i) - Fintype.card ι * m =
            Fintype.card ι * ((∑ i, x₀ i * x i) / Fintype.card ι - m) := by field_simp
        rw [h, abs_mul, abs_of_pos hNpos]
    _ ≤ Fintype.card ι * ε := mul_le_mul_of_nonneg_left (hP _ hx) hNpos.le

/-- The overlap of two points of the cube `[-R, R]^N` lies in `[-R², R²]`. -/
private theorem overlap_mem_Icc {ι : Type*} [Fintype ι] [Nonempty ι] {R : ℝ} (hR : 0 ≤ R)
    {x₀ x : ι → ℝ} (hx₀ : ∀ i, |x₀ i| ≤ R) (hx : ∀ i, |x i| ≤ R) :
    (∑ i, x₀ i * x i) / Fintype.card ι ∈ Icc (-R ^ 2) (R ^ 2) := by
  have hNpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  rw [Set.mem_Icc, ← abs_le]
  calc |(∑ i, x₀ i * x i) / Fintype.card ι|
      = |∑ i, x₀ i * x i| / Fintype.card ι := by rw [abs_div, abs_of_pos hNpos]
    _ ≤ (∑ i : ι, |x₀ i * x i|) / Fintype.card ι := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (∑ _i : ι, R ^ 2) / Fintype.card ι := by
        gcongr with i
        rw [abs_mul, sq]; exact mul_le_mul (hx₀ i) (hx i) (abs_nonneg _) hR
    _ = R ^ 2 := by simp

/-- The hidden-signal-independent constant `2 λ C² N t` bounds the Hoeffding fluctuation term of
the spike strengths at `θ = π / 2`. -/
private theorem sum_sq_spikeStrength_le {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    {lam C t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    (∑ _k : SymPairs ι ⊕ ι, (√(lam / Fintype.card ι) * C) ^ 2) * t ≤
      2 * lam * C ^ 2 * Fintype.card ι * t := by
  have hNpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hcard : (Fintype.card (SymPairs ι ⊕ ι) : ℝ) ≤ 2 * (Fintype.card ι : ℝ) ^ 2 := by
    rw [Fintype.card_sum, Nat.cast_add]
    have h1 : (Fintype.card (SymPairs ι) : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := card_symPairs_le_sq
    have h2 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
    linarith [le_self_pow₀ h2 (two_ne_zero : 2 ≠ 0)]
  have hsq : (√(lam / Fintype.card ι) * C) ^ 2 = lam / Fintype.card ι * C ^ 2 := by
    rw [mul_pow, sq_sqrt (div_nonneg hlam hNpos.le)]
  calc (∑ _k : SymPairs ι ⊕ ι, (√(lam / Fintype.card ι) * C) ^ 2) * t
      = (Fintype.card (SymPairs ι ⊕ ι) : ℝ) * (lam / Fintype.card ι * C ^ 2) * t := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsq]
    _ ≤ (2 * (Fintype.card ι : ℝ) ^ 2) * (lam / Fintype.card ι * C ^ 2) * t := by gcongr
    _ = 2 * lam * C ^ 2 * Fintype.card ι * t := by field_simp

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
  have hae : ∀ᵐ x ∂ν, ∀ i, |x i| ≤ R := Measure.ae_forall_pi_of_ae μ hμ
  have hv_ae : ∀ᵐ x ∂ν, ∀ k, spikeFeature v k x = spikeFeature (fun y (i : ι) => y i) k x := by
    filter_upwards [hae] with x hx k
    rcases k with p | i <;> simp [spikeFeature_def, v, clamp_eq_of_abs_le (hx _)]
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

/-- **Mean bound of one bin.** For a bin with centre `m`, sign `σ` (`0 ≤ σ m`, `|m| ≤ R²`) and
`S` dominating `Φ_den(lam m') - lam m'² / 4` on `[0, R²]`, the mean of the signed scalar term plus
the bin shift is at most `N S + λ N ε² / 2 + λ R⁴ / 2`. -/
private theorem mean_signed_bin_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {R lam ε S N m σ : ℝ} (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (hlam : 0 ≤ lam) (hN : 0 ≤ N)
    (hm : |m| ≤ R ^ 2) (hσ : σ = 1 ∨ σ = -1) (hσm : 0 ≤ σ * m)
    (hS : ∀ m ∈ Icc 0 (R ^ 2), scalarChannelFreeEntropy μ (lam * m) - lam * m ^ 2 / 4 ≤ S) :
    N * ∫ a, ∫ ω, log (Z[μ, (lam * (σ * m)), (√(lam * (σ * m)) * (σ * a) + ω)])
        ∂gaussianReal 0 1 ∂μ +
      (-lam * N * m ^ 2 / 4 + lam * N * ε ^ 2 / 2 + lam * R ^ 4 / 2) ≤
    N * S + lam * N * ε ^ 2 / 2 + lam * R ^ 4 / 2 := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hSval := hS (σ * m) ⟨hσm, by rw [sign_mul_eq_abs hσ hσm]; exact hm⟩
  rw [mul_pow, hσ2, one_mul] at hSval
  have hs : 0 ≤ lam * (σ * m) := mul_nonneg hlam hσm
  have hφ := mul_le_mul_of_nonneg_left
    (integral_integral_log_scalarChannelZ_signed_le μ hμ hs hσ) hN
  have := mul_le_mul_of_nonneg_left hSval hN
  linarith

/-- The expected log-partition function of the clamped spike channel at `θ = π / 2` is integrable
in the hidden signal. -/
private theorem integrable_integral_separableLogZ_spike_clamp {ι : Type*} [Fintype ι]
    [LinearOrder ι] (μ : Measure ℝ) [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 ≤ R)
    {lam : ℝ} :
    Integrable (fun x₀ : ι → ℝ =>
      ∫ z, separableLogZ (Measure.pi fun _ : ι => μ) (spikeStrength lam 0 (π / 2))
        (spikeFeature fun x i => max (-R) (min R (x i))) x₀ z
        ∂Measure.pi (fun _ : SymPairs ι ⊕ ι => gaussianReal 0 1))
      (Measure.pi fun _ : ι => μ) := by
  have hA_str (k : SymPairs ι ⊕ ι) :
      |spikeStrength (ι := ι) lam 0 (π / 2) k| ≤ √(lam / Fintype.card ι) := by
    rcases k with p | i
    · simp only [spikeStrength_def, Sum.elim_inl, sin_pi_div_two, mul_one]
      exact (abs_of_nonneg (sqrt_nonneg _)).le
    · simp only [spikeStrength_def, Sum.elim_inr, cos_pi_div_two, mul_zero, abs_zero]
      exact sqrt_nonneg _
  exact integrable_integral_separableLogZ (measurable_spikeFeature (measurable_clamp_coord R))
    (abs_spikeFeature_le (fun x i => abs_clamp_le hR _) hR) _ hA_str

/-- **Pointwise bound at a fixed hidden signal.** At a hidden signal `x₀ ∈ [-R, R]^N` and for a
cover of `[-R², R²]` by bins `P b` of radius `ε` with centres `m b` and signs `σ b`, the expected
log-partition function of the clamped spike channel at `θ = π / 2` is at most the log-sum-exp of
the per-bin bounds `∑_i ψ b (x₀ i) + d b`, up to `log K / t` and a fluctuation term. -/
private theorem integral_separableLogZ_spike_clamp_le_log_sum_exp {ι : Type*} [Fintype ι]
    [LinearOrder ι] [Nonempty ι] (μ : Measure ℝ) [IsProbabilityMeasure μ] {R lam ε t : ℝ} {K : ℕ}
    (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (hR : 0 ≤ R) (hlam : 0 ≤ lam)
    (ht0 : 0 < t) (ht1 : t ≤ 1) {P : Fin K → Set ℝ} {m σ : Fin K → ℝ}
    (hPm : ∀ b, MeasurableSet (P b)) (hPcov : ∀ y ∈ Icc (-R ^ 2) (R ^ 2), ∃ b, y ∈ P b)
    (hσ : ∀ b, σ b = 1 ∨ σ b = -1) (hσm : ∀ b, 0 ≤ σ b * m b)
    (hPdist : ∀ b, ∀ y ∈ P b, |y - m b| ≤ ε) {x₀ : ι → ℝ} (hx₀ : ∀ i, |x₀ i| ≤ R)
    {ψ : Fin K → ℝ → ℝ} {d : Fin K → ℝ}
    (hψ : ∀ b a, ψ b a = ∫ ω, log (Z[μ, (lam * (σ b * m b)),
      (√(lam * (σ b * m b)) * (σ b * a) + ω)]) ∂gaussianReal 0 1)
    (hd : ∀ b, d b = -lam * Fintype.card ι * m b ^ 2 / 4 + lam * Fintype.card ι * ε ^ 2 / 2 +
      lam * R ^ 4 / 2) :
    ∫ z, separableLogZ (Measure.pi fun _ : ι => μ) (spikeStrength lam 0 (π / 2))
        (spikeFeature fun x i => max (-R) (min R (x i))) x₀ z
        ∂Measure.pi (fun _ : SymPairs ι ⊕ ι => gaussianReal 0 1) ≤
      log (∑ b : Fin K, exp (∑ i : ι, ψ b (x₀ i) + d b)) +
        (Real.log K / t +
          (∑ _k : SymPairs ι ⊕ ι, (√(lam / Fintype.card ι) * (R * R + R)) ^ 2) * t) := by
  set v : (ι → ℝ) → ι → ℝ := fun x i => max (-R) (min R (x i))
  have hvm : ∀ i, Measurable fun x : ι → ℝ => v x i := measurable_clamp_coord R
  have hvb : ∀ x i, |v x i| ≤ R := fun x i => abs_clamp_le hR _
  have hvid : ∀ x i, |x i| ≤ R → v x i = x i := fun x i => clamp_eq_of_abs_le
  have hae : ∀ᵐ x ∂Measure.pi (fun _ : ι => μ), ∀ i, |x i| ≤ R :=
    Measure.ae_forall_pi_of_ae μ hμ
  have hB (b : Fin K) (_ : Measure.pi (fun _ : ι => μ)
      {x | (∀ i, |x i| ≤ R) ∧ (∑ i, x₀ i * x i) / Fintype.card ι ∈ P b} ≠ 0) :
      (∑ i : ι, ∫ ω, log (Z[μ, (lam * (σ b * m b)),
        (√(lam * (σ b * m b)) * (σ b * x₀ i) + ω)]) ∂gaussianReal 0 1) -
        lam * Fintype.card ι * m b ^ 2 / 4 + lam * Fintype.card ι * ε ^ 2 / 2 +
        lam * R ^ 4 / 2 ≤ log (∑ b' : Fin K, exp (∑ i : ι, ψ b' (x₀ i) + d b')) := by
    have heq : (∑ i : ι, ∫ ω, log (Z[μ, (lam * (σ b * m b)),
        (√(lam * (σ b * m b)) * (σ b * x₀ i) + ω)]) ∂gaussianReal 0 1) -
        lam * Fintype.card ι * m b ^ 2 / 4 + lam * Fintype.card ι * ε ^ 2 / 2 + lam * R ^ 4 / 2 =
        ∑ i : ι, ψ b (x₀ i) + d b := by simp only [hψ, hd]; ring
    rw [heq, ← Real.log_exp (∑ i : ι, ψ b (x₀ i) + d b)]
    exact Real.log_le_log (exp_pos _)
      (Finset.single_le_sum (f := fun b' => exp (∑ i : ι, ψ b' (x₀ i) + d b'))
        (fun b' _ => (exp_pos _).le) (Finset.mem_univ b))
  simpa only [Fintype.card_fin] using
    integral_separableLogZ_spike_le_of_bins μ hμ hvm hvb hvid hlam hx₀ _
      (fun b => measurableSet_overlap_bin R x₀ (hPm b)) m σ hσ hσm
      (fun b x hx => abs_overlap_sub_le_of_mem x₀ x (hPdist b) hx.2)
      (by filter_upwards [hae] with x hx
          obtain ⟨b, hb⟩ := hPcov _ (overlap_mem_Icc hR hx₀ hx)
          exact ⟨b, hx, hb⟩) hB ht0 ht1

/-! ### Finite-`N` upper bound (L5) -/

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
  have hae : ∀ᵐ x ∂ν, ∀ i, |x i| ≤ R := Measure.ae_forall_pi_of_ae μ hμ
  -- Per-bin scalar functions and shifts.
  let s_b : Fin K → ℝ := fun b => lam * (σ b * m b)
  let ψ : Fin K → ℝ → ℝ := fun b a =>
    ∫ ω, log (Z[μ, (s_b b), (√(s_b b) * (σ b * a) + ω)]) ∂gaussianReal 0 1
  let d : Fin K → ℝ := fun b =>
    -lam * N * m b ^ 2 / 4 + lam * N * ε ^ 2 / 2 + lam * R ^ 4 / 2
  set Mψ : ℝ := 3 * (lam * R ^ 2) * R ^ 2 / 2 + √(lam * R ^ 2) * R
  have hsb_mem (b : Fin K) : s_b b ∈ Icc 0 (lam * R ^ 2) := by
    have hsm := sign_mul_eq_abs (hσ b) (hσm b)
    exact ⟨mul_nonneg hlam (hσm b), by
      simp only [s_b, hsm]; exact mul_le_mul_of_nonneg_left (abs_le.2 (hm_mem b)) hlam⟩
  have hψm (b : Fin K) : Measurable (ψ b) :=
    measurable_integral_log_scalarChannelZ μ hμ (hsb_mem b).1
  have hψabs (b : Fin K) (a : ℝ) (ha : |a| ≤ R) : |ψ b a| ≤ Mψ :=
    abs_integral_log_scalarChannelZ_signed_le μ hμ (hsb_mem b).1 (hsb_mem b).2 (hσ b) ha
  have hmean_b (b : Fin K) : N * ∫ a, ψ b a ∂μ + d b ≤
      N * S + lam * N * ε ^ 2 / 2 + lam * R ^ 4 / 2 :=
    mean_signed_bin_le μ hμ hlam hNpos.le (abs_le.2 (hm_mem b)) (hσ b) (hσm b) hS
  have hpt (x₀ : ι → ℝ) (hx₀ : ∀ i, |x₀ i| ≤ R) :=
    integral_separableLogZ_spike_clamp_le_log_sum_exp μ hμ hR hlam ht0 ht1 hPm hPcov hσ hσm
      hPdist hx₀ (ψ := ψ) (d := d) (fun b a => rfl) (fun b => rfl)
  have hlhs_int := integrable_integral_separableLogZ_spike_clamp (ι := ι) μ hR (lam := lam)
  have hlog_int := integrable_log_sum_exp_sum_comp (ι := ι) μ hψm
    (fun b => hμ.mono fun a ha => hψabs b a ha) d
  have havg := integral_mono_ae hlhs_int (hlog_int.add (integrable_const _))
    (hae.mono fun x₀ hx₀ => hpt x₀ hx₀)
  simp only [Pi.add_apply] at havg
  rw [integral_add hlog_int (integrable_const _), integral_const, probReal_univ, one_smul] at havg
  have hhoeff := integral_log_sum_exp_sum_comp_le_of_abs_le (ι := ι) (κ := Fin K) μ hψm
    (fun b => hμ.mono fun a ha => hψabs b a ha) d hmean_b ht0 ht1
  rw [Fintype.card_fin] at hhoeff
  have hV := sum_sq_spikeStrength_le (ι := ι) (C := R * R + R) hlam ht0.le
  rw [← integral_separableLogZ_spike_clamp_eq μ hμ, div_le_iff₀ hNpos]
  calc _ ≤ (N * S + lam * N * ε ^ 2 / 2 + lam * R ^ 4 / 2 +
            (Real.log K / t + N * Mψ ^ 2 * t / 2)) +
          (Real.log K / t + 2 * lam * (R * R + R) ^ 2 * N * t) := by
        linarith [havg, hhoeff, hV]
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

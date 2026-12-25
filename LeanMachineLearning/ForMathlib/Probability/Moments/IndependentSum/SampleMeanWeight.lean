/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentAverageFourthMoment
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.QuadraticTaylor
public import LeanMachineLearning.ForMathlib.Analysis.Matrix.GaussianLikelihoodTaylor
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# First order expansion of a reweighted sample mean

For i.i.d. pairs `(Aᵢ, Bᵢ)`, with `Aᵢ` in a Hilbert space, and a weight `h` of the sample mean `Ā`,
`n (E[B̄ h(Ā)] / E[h(Ā)] - E B) → Cov(h'(a) A, B) / h(a)`, where `a = E A`. A matrix valued `A`
covers several datapoints.
With `h` the likelihood of one observation this is the leading finite width correction to a
posterior mean in a wide Bayesian network, Eq. (J.172) of J. Zavatone-Veth, *Statistical mechanics
of Bayesian inference and learning in neural networks* (2024), after Zavatone-Veth, Canatar, Ruben
and Pehlevan (2021), where it is obtained from a formal perturbative expansion.

## Main results

* `ProbabilityTheory.integral_mean_pi`, `ProbabilityTheory.covariance_mean_pi`
* `ProbabilityTheory.exists_abs_integral_mean_mul_comp_mean_sub_le`
* `ProbabilityTheory.tendsto_mul_integral_mean_mul_comp_mean_div_sub`
* `ProbabilityTheory.tendsto_mul_integral_mean_mul_gaussianLikelihood_div_sub`
-/

public section

open MeasureTheory Filter Finset
open scoped Topology Matrix.Norms.Elementwise

namespace ProbabilityTheory

variable {Ω F : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  [NormedAddCommGroup F]

private lemma memLp_mean_pi [NormedSpace ℝ F] {f : Ω → F} {p : ENNReal} (hf : MemLp f p ν)
    (n : ℕ) :
    MemLp (fun y : Fin n → Ω => (n : ℝ)⁻¹ • ∑ i, f (y i)) p (Measure.pi fun _ => ν) :=
  (memLp_finsetSum _ fun i _ =>
    hf.comp_measurePreserving (measurePreserving_eval (fun _ => ν) i)).const_smul _

/-- The mean of an i.i.d. sample mean is the mean of one sample. -/
theorem integral_mean_pi [NormedSpace ℝ F] {f : Ω → F}
    (hf : Integrable f ν) {n : ℕ} (hn : 0 < n) :
    ∫ y : Fin n → Ω, (n : ℝ)⁻¹ • ∑ i, f (y i) ∂Measure.pi (fun _ => ν) = ∫ x, f x ∂ν := by
  have h : ∀ i : Fin n, Integrable (fun y : Fin n → Ω => f (y i)) (Measure.pi fun _ => ν) :=
    fun i => integrable_comp_eval hf
  rw [integral_smul, integral_finsetSum _ fun i _ => h i]
  simp only [integral_comp_eval (μ := fun _ : Fin n => ν) hf.aestronglyMeasurable]
  rw [sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀]
  positivity

/-- The covariance of two i.i.d. sample means is that of one sample divided by the sample size. -/
theorem covariance_mean_pi {f g : Ω → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) {n : ℕ}
    (hn : 0 < n) :
    cov[fun y : Fin n → Ω => (n : ℝ)⁻¹ * ∑ i, f (y i),
        fun y => (n : ℝ)⁻¹ * ∑ i, g (y i); Measure.pi fun _ => ν] = cov[f, g; ν] / n := by
  have hm : ∀ {k : Ω → ℝ}, MemLp k 2 ν → ∀ i : Fin n,
      MemLp (fun y : Fin n → Ω => k (y i)) 2 (Measure.pi fun _ => ν) := fun hk i =>
    hk.comp_measurePreserving (measurePreserving_eval (fun _ => ν) i)
  rw [covariance_const_mul_left, covariance_const_mul_right,
    covariance_fun_sum_fun_sum (hm hf) (hm hg)]
  have hij : ∀ i j : Fin n, cov[fun y : Fin n → Ω => f (y i), fun y => g (y j);
      Measure.pi fun _ => ν] = if i = j then cov[f, g; ν] else 0 := fun i j => by
    split_ifs with h
    · subst h
      have hp := measurePreserving_eval (fun _ : Fin n => ν) i
      conv_rhs => rw [← hp.map_eq]
      rw [covariance_map (by rw [hp.map_eq]; exact hf.aestronglyMeasurable)
        (by rw [hp.map_eq]; exact hg.aestronglyMeasurable) hp.aemeasurable]
      rfl
    · have hi : iIndepFun (fun (k : Fin n) (y : Fin n → Ω) => y k) (Measure.pi fun _ => ν) :=
        iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
      have hp : ∀ k : Fin n, (Measure.pi fun _ : Fin n => ν).map (fun y => y k) = ν := fun k =>
        (measurePreserving_eval (fun _ : Fin n => ν) k).map_eq
      refine IndepFun.covariance_eq_zero ?_ (hm hf i) (hm hg j)
      exact (hi.indepFun h).comp₀ (measurable_pi_apply i).aemeasurable
        (measurable_pi_apply j).aemeasurable
        (by rw [hp]; exact hf.aestronglyMeasurable.aemeasurable)
        (by rw [hp]; exact hg.aestronglyMeasurable.aemeasurable)
  simp only [hij, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

private lemma integral_mean_sub_mul_mean_sub {f g : Ω → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν)
    {n : ℕ} (hn : 0 < n) :
    ∫ y : Fin n → Ω, ((n : ℝ)⁻¹ * ∑ i, f (y i) - ∫ x, f x ∂ν)
        * ((n : ℝ)⁻¹ * ∑ i, g (y i) - ∫ x, g x ∂ν) ∂Measure.pi (fun _ => ν)
      = cov[f, g; ν] / n := by
  have h : ∀ {k : Ω → ℝ}, MemLp k 2 ν →
      ∫ y : Fin n → Ω, (n : ℝ)⁻¹ * ∑ i, k (y i) ∂Measure.pi (fun _ => ν) = ∫ x, k x ∂ν :=
    fun hk => integral_mean_pi (hk.integrable (by norm_num)) hn
  rw [← covariance_mean_pi hf hg hn, covariance]
  simp only [h hf, h hg]

private lemma ae_mean_pi_mem [NormedSpace ℝ F] {f : Ω → F} {s : Set F} (hs : Convex ℝ s)
    (hf : ∀ᵐ x ∂ν, f x ∈ s) {n : ℕ} (hn : 0 < n) :
    ∀ᵐ y ∂Measure.pi (fun _ : Fin n => ν), (n : ℝ)⁻¹ • ∑ i, f (y i) ∈ s := by
  have h : ∀ᵐ y ∂Measure.pi (fun _ : Fin n => ν), ∀ i, f (y i) ∈ s :=
    ae_all_iff.2 fun i =>
      (measurePreserving_eval (fun _ : Fin n => ν) i).quasiMeasurePreserving.ae hf
  filter_upwards [h] with y hy
  rw [smul_sum]
  refine hs.sum_mem (fun _ _ => by positivity) ?_ fun i _ => hy i
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀]
  positivity

/-- The `2k`th central moment of a sample mean in a Hilbert space is of order `n⁻ᵏ`. -/
private lemma integral_norm_mean_sub_pow_le [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {f : Ω → F}
    {k : ℕ} (hk : k ≠ 0) (hf : MemLp f (2 * k) ν) {n : ℕ} (hn : 0 < n) :
    ∫ y : Fin n → Ω, ‖(n : ℝ)⁻¹ • ∑ i, f (y i) - ∫ x, f x ∂ν‖ ^ (2 * k) ∂Measure.pi (fun _ => ν)
      ≤ (4 * k) ^ k * (∫ x, ‖f x - ∫ x, f x ∂ν‖ ^ (2 * k) ∂ν) / (n : ℝ) ^ k := by
  set a := ∫ x, f x ∂ν with ha
  have hg : MemLp (fun x => f x - a) (2 * k) ν := hf.sub (memLp_const a)
  have h1 : (1 : ENNReal) ≤ 2 * k := by exact_mod_cast (show 1 ≤ 2 * k by omega)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hp : ∀ i : Fin n, MeasurePreserving (fun y : Fin n → Ω => y i) (Measure.pi fun _ => ν) ν :=
    fun i => measurePreserving_eval (fun _ => ν) i
  have hind : iIndepFun (fun (i : Fin n) (y : Fin n → Ω) => f (y i) - a)
      (Measure.pi fun _ => ν) :=
    iIndepFun_pi (X := fun _ x => f x - a) fun _ => hg.aestronglyMeasurable.aemeasurable
  have h0 : ∀ i : Fin n, ∫ y : Fin n → Ω, (f (y i) - a) ∂Measure.pi (fun _ => ν) = 0 :=
    fun i => by
      rw [integral_comp_eval (μ := fun _ : Fin n => ν) (f := fun x => f x - a)
        hg.aestronglyMeasurable, integral_sub (hf.integrable h1) (integrable_const a)]
      simp [ha]
  have hM : ∀ i : Fin n, ∫ y : Fin n → Ω, ‖f (y i) - a‖ ^ (2 * k) ∂Measure.pi (fun _ => ν)
      ≤ ∫ x, ‖f x - a‖ ^ (2 * k) ∂ν := fun i => le_of_eq <|
    integral_comp_eval (μ := fun _ : Fin n => ν) (f := fun x => ‖f x - a‖ ^ (2 * k))
      (hg.aestronglyMeasurable.norm.pow _)
  have h := (integral_norm_average_pow_le hk hind h0
    (fun i => by exact_mod_cast hg.comp_measurePreserving (hp i)) hM).2
  have hU : ∀ y : Fin n → Ω, (n : ℝ)⁻¹ • ∑ i, f (y i) - a
      = (n : ℝ)⁻¹ • ∑ i, (f (y i) - a) := fun y => by
    have : (n : ℝ) ≠ 0 := by positivity
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ this]
  simp only [hU]
  rw [Fintype.card_fin] at h
  exact h

/-- Cauchy--Schwarz for a remainder dominated by a square. -/
private lemma abs_integral_mul_le_of_abs_le_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {U V R : α → ℝ} (hV : MemLp V 2 μ) (hU : MemLp U 4 μ)
    (hR : MemLp R 2 μ) {M : ℝ} (hM : 0 ≤ M) (hle : ∀ᵐ y ∂μ, |R y| ≤ M * U y ^ 2) :
    |∫ y, V y * R y ∂μ| ≤ M * (√(∫ y, V y ^ 2 ∂μ) * √(∫ y, U y ^ 4 ∂μ)) := by
  have hUsq : MemLp (fun y => U y ^ 2) 2 μ := by
    refine (memLp_two_iff_integrable_sq (hU.aestronglyMeasurable.pow 2)).2 ?_
    exact (hU.integrable_norm_pow (p := 4) (by norm_num)).congr (.of_forall fun y => by
      simp only [Real.norm_eq_abs, Pi.pow_apply]
      rw [Even.pow_abs ⟨2, rfl⟩, ← pow_mul])
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := V) (g := fun y => U y ^ 2)
    Real.HolderConjugate.two_two (by simpa using hV) (by simpa using hUsq)
  simp only [Real.norm_eq_abs, abs_pow, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow,
    ← pow_mul] at h
  have hVR : Integrable (fun y => V y * R y) μ := hV.integrable_mul hR
  have hi : Integrable (fun y => |V y| * U y ^ 2) μ := hV.norm.integrable_mul hUsq
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono_ae hVR.abs (hi.const_mul M) ?_).trans ?_
  · filter_upwards [hle] with y hy
    rw [abs_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h hM

/-- The quadratic remainder of the weight at a sample mean is square integrable. -/
private lemma memLp_remainder_mean_pi [NormedSpace ℝ F] {A : Ω → F} (hA : MemLp A 4 ν)
    {h : F → ℝ} [MeasurableSpace F] [BorelSpace F]
    (hh : Measurable h) {s : Set F} (hs : Convex ℝ s) (hAs : ∀ᵐ x ∂ν, A x ∈ s) {a : F} {c M : ℝ}
    {L : F →L[ℝ] ℝ} (hT : ∀ t ∈ s, |h t - c - L (t - a)| ≤ M * ‖t - a‖ ^ 2) {n : ℕ}
    (hn : 0 < n) :
    MemLp (fun y : Fin n → Ω => h ((n : ℝ)⁻¹ • ∑ i, A (y i)) - c
        - L ((n : ℝ)⁻¹ • ∑ i, A (y i) - a)) 2 (Measure.pi fun _ => ν) ∧
      ∀ᵐ y ∂Measure.pi (fun _ : Fin n => ν),
        |h ((n : ℝ)⁻¹ • ∑ i, A (y i)) - c - L ((n : ℝ)⁻¹ • ∑ i, A (y i) - a)|
          ≤ |M| * ‖(n : ℝ)⁻¹ • ∑ i, A (y i) - a‖ ^ 2 := by
  have hm := memLp_mean_pi hA n
  have hU : MemLp (fun y : Fin n → Ω => (n : ℝ)⁻¹ • ∑ i, A (y i) - a) 4
      (Measure.pi fun _ => ν) := hm.sub (memLp_const a)
  have hUsq : MemLp (fun y : Fin n → Ω => ‖(n : ℝ)⁻¹ • ∑ i, A (y i) - a‖ ^ 2) 2
      (Measure.pi fun _ => ν) := by
    refine (memLp_two_iff_integrable_sq (hU.aestronglyMeasurable.norm.pow 2)).2 ?_
    exact (hU.integrable_norm_pow (p := 4) (by norm_num)).congr (.of_forall fun y => by
      simp only [Pi.pow_apply]; rw [← pow_mul])
  have hle : ∀ᵐ y ∂Measure.pi (fun _ : Fin n => ν),
      |h ((n : ℝ)⁻¹ • ∑ i, A (y i)) - c - L ((n : ℝ)⁻¹ • ∑ i, A (y i) - a)|
        ≤ |M| * ‖(n : ℝ)⁻¹ • ∑ i, A (y i) - a‖ ^ 2 := by
    filter_upwards [ae_mean_pi_mem hs hAs hn] with y hy
    exact (hT _ hy).trans (mul_le_mul_of_nonneg_right (le_abs_self M) (sq_nonneg _))
  refine ⟨(hUsq.const_mul |M|).mono' ?_ hle, hle⟩
  exact ((hh.comp_aemeasurable hm.aestronglyMeasurable.aemeasurable).aestronglyMeasurable.sub
    aestronglyMeasurable_const).sub (L.continuous.comp_aestronglyMeasurable
      hU.aestronglyMeasurable)

/-- Splitting a centred variable against an affine function plus a remainder. -/
private lemma integral_add_mul_affine_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {U V R : α → ℝ} (hU : MemLp U 2 μ) (hV : MemLp V 2 μ)
    (hR : MemLp R 2 μ) (hV0 : ∫ y, V y ∂μ = 0) (b c : ℝ) :
    (∫ y, (V y + b) * (c + U y + R y) ∂μ) - b * ∫ y, (c + U y + R y) ∂μ
      = (∫ y, V y * U y ∂μ) + ∫ y, V y * R y ∂μ := by
  have hVU : Integrable (fun y => V y * U y) μ := hV.integrable_mul hU
  have hVR : Integrable (fun y => V y * R y) μ := hV.integrable_mul hR
  have hg : Integrable (fun y => c + U y + R y) μ :=
    ((integrable_const c).add (hU.integrable (by norm_num))).add (hR.integrable (by norm_num))
  have i1 : Integrable (fun y => c * V y + V y * U y) μ :=
    ((hV.integrable (by norm_num)).const_mul c).add hVU
  have i2 : Integrable (fun y => c * V y + V y * U y + V y * R y) μ := i1.add hVR
  have h1 : ∀ y, (V y + b) * (c + U y + R y)
      = b * (c + U y + R y) + (c * V y + V y * U y + V y * R y) := fun y => by ring
  simp only [h1]
  rw [integral_add (hg.const_mul b) i2, integral_add i1 hVR,
    integral_add ((hV.integrable (by norm_num)).const_mul c) hVU]
  simp only [integral_const_mul, hV0]
  ring

section Hilbert

variable [InnerProductSpace ℝ F] [CompleteSpace F] [MeasurableSpace F] [BorelSpace F]
  [SecondCountableTopology F]

/-- **First order expansion of a weighted sample mean.** For i.i.d. pairs `(Aᵢ, Bᵢ)`, with `Aᵢ` in
a Hilbert space, means `(a, b)` and a weight `h` with derivative `L` and a quadratic Taylor
remainder at `a`, `E[B̄ h(Ā)] - b E[h(Ā)] = Cov(L A, B) / n + O(n^{-3/2})`. -/
theorem exists_abs_integral_mean_mul_comp_mean_sub_le {A : Ω → F} {B : Ω → ℝ} (hA : MemLp A 4 ν)
    (hB : MemLp B 2 ν) {h : F → ℝ} (hh : Measurable h) {s : Set F} (hs : Convex ℝ s)
    (hAs : ∀ᵐ x ∂ν, A x ∈ s) {L : F →L[ℝ] ℝ} {M : ℝ}
    (hT : ∀ t ∈ s, |h t - h (∫ x, A x ∂ν) - L (t - ∫ x, A x ∂ν)|
      ≤ M * ‖t - ∫ x, A x ∂ν‖ ^ 2) :
    ∃ C, ∀ n : ℕ, 0 < n →
      |(∫ y : Fin n → Ω, ((n : ℝ)⁻¹ * ∑ i, B (y i)) * h ((n : ℝ)⁻¹ • ∑ i, A (y i))
            ∂Measure.pi fun _ => ν)
          - (∫ x, B x ∂ν) * (∫ y : Fin n → Ω, h ((n : ℝ)⁻¹ • ∑ i, A (y i))
            ∂Measure.pi fun _ => ν)
          - cov[fun x => L (A x), B; ν] / n| ≤ C * (√n)⁻¹ ^ 3 := by
  set a := ∫ x, A x ∂ν with ha
  set b := ∫ x, B x ∂ν with hb
  have hLA : MemLp (fun x => L (A x)) 2 ν := L.comp_memLp' (hA.mono_exponent (by norm_num))
  set K := 64 * ∫ x, ‖A x - a‖ ^ 4 ∂ν with hK
  have hK0 : 0 ≤ K := mul_nonneg (by norm_num) (integral_nonneg fun _ => by positivity)
  refine ⟨|M| * (√(cov[B, B; ν]) * √K), fun n hn => ?_⟩
  set μ := Measure.pi fun _ : Fin n => ν with hμ
  set W : (Fin n → Ω) → F := fun y => (n : ℝ)⁻¹ • ∑ i, A (y i) - a with hW
  set U : (Fin n → Ω) → ℝ := fun y => L (W y) with hU
  set V : (Fin n → Ω) → ℝ := fun y => (n : ℝ)⁻¹ * ∑ i, B (y i) - b with hV
  set R : (Fin n → Ω) → ℝ := fun y => h ((n : ℝ)⁻¹ • ∑ i, A (y i)) - h a - L (W y) with hR
  obtain ⟨hR2, hRle⟩ := memLp_remainder_mean_pi hA hh hs hAs hT hn
  have hW4 : MemLp W 4 μ := (memLp_mean_pi hA n).sub (memLp_const a)
  have hU2 : MemLp U 2 μ := L.comp_memLp' (hW4.mono_exponent (by norm_num))
  have hBm : MemLp (fun y : Fin n → Ω => (n : ℝ)⁻¹ * ∑ i, B (y i)) 2 μ := memLp_mean_pi hB n
  have hV2 : MemLp V 2 μ := hBm.sub (memLp_const b)
  have hV0 : ∫ y, V y ∂μ = 0 := by
    simp only [hV]
    rw [integral_sub (hBm.integrable (by norm_num)) (integrable_const b),
      show ∫ y, (n : ℝ)⁻¹ * ∑ i, B (y i) ∂μ = b from
        integral_mean_pi (hB.integrable (by norm_num)) hn]; simp
  have hUm : ∀ y, U y = (n : ℝ)⁻¹ * ∑ i, L (A (y i)) - L a := fun y => by
    simp only [hU, hW, map_sub, map_smul, map_sum, smul_eq_mul]
  have hcov : ∫ y, V y * U y ∂μ = cov[fun x => L (A x), B; ν] / n := by
    rw [covariance_comm, ← integral_mean_sub_mul_mean_sub hB hLA hn,
      L.integral_comp_comm (hA.integrable (by norm_num))]
    simp only [hV, hUm, ← ha, ← hb, ← hμ]
  have key := integral_add_mul_affine_sub hU2 hV2 hR2 hV0 b (h a)
  have h1 : ∀ y, h a + U y + (h ((n : ℝ)⁻¹ • ∑ i, A (y i)) - h a
      - L ((n : ℝ)⁻¹ • ∑ i, A (y i) - a)) = h ((n : ℝ)⁻¹ • ∑ i, A (y i)) := fun y => by
    simp only [hU, hW]; ring
  have h2 : ∀ y, V y + b = (n : ℝ)⁻¹ * ∑ i, B (y i) := fun y => by simp only [hV]; ring
  change _ = _ + ∫ y, V y * R y ∂μ at key
  simp only [h1, h2, hcov] at key
  rw [key, add_sub_cancel_left]
  have hV22 : ∫ y, V y ^ 2 ∂μ = cov[B, B; ν] / n := by
    rw [← integral_mean_sub_mul_mean_sub hB hB hn]
    simp only [sq, hV, ← hb, ← hμ]
  refine (abs_integral_mul_le_of_abs_le_sq (U := fun y => ‖W y‖) hV2 hW4.norm hR2
    (abs_nonneg M) hRle).trans ?_
  have h4 : √(∫ y, ‖W y‖ ^ 4 ∂μ) ≤ √K * (√n)⁻¹ ^ 2 := by
    have h := integral_norm_mean_sub_pow_le two_ne_zero (by exact_mod_cast hA) hn
    norm_num only [← ha, ← hK] at h
    refine (Real.sqrt_le_sqrt h).trans_eq ?_
    rw [Real.sqrt_div hK0, Real.sqrt_sq (Nat.cast_nonneg n), div_eq_mul_inv, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
  have h5 : √(∫ y, V y ^ 2 ∂μ) = √(cov[B, B; ν]) * (√n)⁻¹ := by
    rw [hV22, Real.sqrt_div' _ (Nat.cast_nonneg n), div_eq_mul_inv]
  rw [h5]
  exact (by gcongr : _ ≤ |M| * (√(cov[B, B; ν]) * (√n)⁻¹ * (√K * (√n)⁻¹ ^ 2))).trans_eq (by ring)

/-- The expected weight at a sample mean is `h(a) + O(1/n)`. -/
private lemma exists_abs_integral_comp_mean_sub_le {A : Ω → F} (hA : MemLp A 4 ν) {h : F → ℝ}
    (hh : Measurable h) {s : Set F} (hs : Convex ℝ s) (hAs : ∀ᵐ x ∂ν, A x ∈ s) {L : F →L[ℝ] ℝ}
    {M : ℝ} (hT : ∀ t ∈ s, |h t - h (∫ x, A x ∂ν) - L (t - ∫ x, A x ∂ν)|
      ≤ M * ‖t - ∫ x, A x ∂ν‖ ^ 2) :
    ∃ C, ∀ n : ℕ, 0 < n →
      |(∫ y : Fin n → Ω, h ((n : ℝ)⁻¹ • ∑ i, A (y i)) ∂Measure.pi fun _ => ν)
        - h (∫ x, A x ∂ν)| ≤ C / √n := by
  set a := ∫ x, A x ∂ν with ha
  set K := 4 * ∫ x, ‖A x - a‖ ^ 2 ∂ν with hK
  have hK0 : 0 ≤ K := mul_nonneg (by norm_num) (integral_nonneg fun _ => by positivity)
  refine ⟨‖L‖ * √K + |M| * K, fun n hn => ?_⟩
  set μ := Measure.pi fun _ : Fin n => ν with hμ
  set W : (Fin n → Ω) → F := fun y => (n : ℝ)⁻¹ • ∑ i, A (y i) - a with hW
  obtain ⟨hR2, hRle⟩ := memLp_remainder_mean_pi hA hh hs hAs hT hn
  have hW4 : MemLp W 4 μ := (memLp_mean_pi hA n).sub (memLp_const a)
  have hW2 : MemLp (fun y => ‖W y‖) 2 μ := hW4.norm.mono_exponent (by norm_num)
  have hW1 : Integrable (fun y => ‖W y‖) μ := hW2.integrable (by norm_num)
  have hsq : ∫ y, ‖W y‖ ^ 2 ∂μ ≤ K / n := by
    have h := integral_norm_mean_sub_pow_le (f := A) one_ne_zero
      (by exact_mod_cast hA.mono_exponent (p := 2) (by norm_num)) hn
    norm_num only [← ha, ← hK, pow_one] at h
    exact h
  have hle : ∀ᵐ y ∂μ, |h ((n : ℝ)⁻¹ • ∑ i, A (y i)) - h a| ≤ ‖L‖ * ‖W y‖ + |M| * ‖W y‖ ^ 2 := by
    filter_upwards [hRle] with y hy
    have h1 := L.le_opNorm (W y)
    rw [Real.norm_eq_abs] at h1
    have h2 := abs_add_le (L (W y)) (h ((n : ℝ)⁻¹ • ∑ i, A (y i)) - h a - L (W y))
    rw [add_sub_cancel] at h2
    exact h2.trans (add_le_add h1 hy)
  have hsqi : Integrable (fun y => ‖W y‖ ^ 2) μ := hW2.integrable_sq
  have hbi : Integrable (fun y => ‖L‖ * ‖W y‖ + |M| * ‖W y‖ ^ 2) μ :=
    (hW1.const_mul _).add (hsqi.const_mul _)
  have hhi : Integrable (fun y : Fin n → Ω => h ((n : ℝ)⁻¹ • ∑ i, A (y i)) - h a) μ :=
    hbi.mono' ((hh.comp_aemeasurable (memLp_mean_pi hA n).aestronglyMeasurable.aemeasurable
      ).aestronglyMeasurable.sub aestronglyMeasurable_const) hle
  have h1W : ∫ y, ‖W y‖ ∂μ ≤ √(∫ y, ‖W y‖ ^ 2 ∂μ) := by
    have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := fun _ => (1 : ℝ))
      (g := fun y => ‖W y‖) Real.HolderConjugate.two_two (memLp_const 1) (by simpa using hW2)
    simpa [Real.sqrt_eq_rpow] using h
  have h3 : (∫ y : Fin n → Ω, h ((n : ℝ)⁻¹ • ∑ i, A (y i)) ∂μ) - h a
      = ∫ y : Fin n → Ω, (h ((n : ℝ)⁻¹ • ∑ i, A (y i)) - h a) ∂μ := by
    have hi : Integrable (fun y : Fin n → Ω => h ((n : ℝ)⁻¹ • ∑ i, A (y i))) μ :=
      (hhi.add (integrable_const (h a))).congr (.of_forall fun y => by simp)
    rw [integral_sub hi (integrable_const _)]; simp
  have h4 : ∫ y, ‖W y‖ ∂μ ≤ √K / √n := by
    rw [← Real.sqrt_div hK0]
    exact h1W.trans (Real.sqrt_le_sqrt hsq)
  have h5 : K / n ≤ K / √n := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_le_div_of_nonneg_left hK0 (by positivity)
      (Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩)
  rw [h3]
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae hhi.abs hbi hle).trans ?_)
  rw [integral_add (hW1.const_mul _) (hsqi.const_mul _), integral_const_mul,
    integral_const_mul, add_div, mul_div_assoc, mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left h4 (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hsq.trans h5) (abs_nonneg _))

/-- **The width expansion of a reweighted mean**:
`n (E[B̄ h(Ā)] / E[h(Ā)] - E B) → Cov(L A, B) / h(a)`. -/
theorem tendsto_mul_integral_mean_mul_comp_mean_div_sub {A : Ω → F} {B : Ω → ℝ}
    (hA : MemLp A 4 ν) (hB : MemLp B 2 ν) {h : F → ℝ} (hh : Measurable h) {s : Set F}
    (hs : Convex ℝ s) (hAs : ∀ᵐ x ∂ν, A x ∈ s) {L : F →L[ℝ] ℝ} {M : ℝ}
    (hT : ∀ t ∈ s, |h t - h (∫ x, A x ∂ν) - L (t - ∫ x, A x ∂ν)|
      ≤ M * ‖t - ∫ x, A x ∂ν‖ ^ 2) (h0 : h (∫ x, A x ∂ν) ≠ 0) :
    Tendsto (fun n : ℕ => (n : ℝ) *
        ((∫ y : Fin n → Ω, ((n : ℝ)⁻¹ * ∑ i, B (y i)) * h ((n : ℝ)⁻¹ • ∑ i, A (y i))
              ∂Measure.pi fun _ => ν)
            / (∫ y : Fin n → Ω, h ((n : ℝ)⁻¹ • ∑ i, A (y i)) ∂Measure.pi fun _ => ν)
          - ∫ x, B x ∂ν)) atTop
      (𝓝 (cov[fun x => L (A x), B; ν] / h (∫ x, A x ∂ν))) := by
  set N : ℕ → ℝ := fun n => ∫ y : Fin n → Ω,
    ((n : ℝ)⁻¹ * ∑ i, B (y i)) * h ((n : ℝ)⁻¹ • ∑ i, A (y i)) ∂Measure.pi fun _ => ν with hN
  set Z : ℕ → ℝ := fun n => ∫ y : Fin n → Ω, h ((n : ℝ)⁻¹ • ∑ i, A (y i))
    ∂Measure.pi fun _ => ν with hZ
  have hsqrt : ∀ C : ℝ, Tendsto (fun n : ℕ => C / √n) atTop (𝓝 0) := fun C =>
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hZlim : Tendsto Z atTop (𝓝 (h (∫ x, A x ∂ν))) := by
    obtain ⟨C, hC⟩ := exists_abs_integral_comp_mean_sub_le hA hh hs hAs hT
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      ?_ (hsqrt C))
    filter_upwards [eventually_gt_atTop 0] with n hn using hC n hn
  obtain ⟨C, hC⟩ := exists_abs_integral_mean_mul_comp_mean_sub_le hA hB hh hs hAs hT
  have hnum : Tendsto (fun n : ℕ => (n : ℝ) * (N n - (∫ x, B x ∂ν) * Z n)) atTop
      (𝓝 (cov[fun x => L (A x), B; ν])) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      ?_ (hsqrt C))
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hsq : (n : ℝ) * (√n)⁻¹ ^ 3 = (√n)⁻¹ := by
      have h1 : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
      field_simp
      exact (Real.sq_sqrt hn0.le).symm
    rw [Real.norm_eq_abs, show (n : ℝ) * (N n - (∫ x, B x ∂ν) * Z n)
          - cov[fun x => L (A x), B; ν]
        = n * (N n - (∫ x, B x ∂ν) * Z n - cov[fun x => L (A x), B; ν] / n) by field_simp,
      abs_mul, Nat.abs_cast, div_eq_mul_inv C, ← hsq, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hC n hn) hn0.le
  refine (hnum.div hZlim h0).congr' ?_
  filter_upwards [hZlim.eventually_ne h0] with n hn
  change (n : ℝ) * (N n - (∫ x, B x ∂ν) * Z n) / Z n = n * (N n / Z n - ∫ x, B x ∂ν)
  field_simp

end Hilbert

private lemma measurable_gaussianLikelihood_comp {d α : Type*} [Fintype d] [DecidableEq d]
    [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α] (m : ℕ) (Q : Matrix d d ℝ)
    (c : ℝ) {T : α → Matrix d d ℝ} (hT : Continuous T) :
    Measurable fun v =>
      Real.exp (m / 2 * (-Real.log (T v + c • 1).det - ((T v + c • 1)⁻¹ * Q).trace)) := by
  have hM : Continuous fun v => T v + c • (1 : Matrix d d ℝ) := hT.add continuous_const
  have hdet := hM.matrix_det
  have htr := (hM.matrix_adjugate.matrix_mul (continuous_const (y := Q))).matrix_trace
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]
  exact Real.measurable_exp.comp (((Real.measurable_log.comp hdet.measurable).neg.sub
    (hdet.measurable.inv.mul htr.measurable)).const_mul _)

/-- **The leading finite width correction with a Gaussian likelihood**, Eq. (J.172) for any number
of datapoints: with `Aₖ` positive semidefinite, `Γ = E A + c` and `Ψ = Γ⁻¹ Q Γ⁻¹ - Γ⁻¹`,
`n (E[B̄ h(Ā)] / E[h(Ā)] - E B) → (m / 2) Cov(tr (Ψ A), B)`. -/
theorem tendsto_mul_integral_mean_mul_gaussianLikelihood_div_sub {d : Type*} [Fintype d]
    [DecidableEq d] {A : Ω → Matrix d d ℝ} {B : Ω → ℝ} (hA : ∀ i j, MemLp (fun x => A x i j) 4 ν)
    (hB : MemLp B 2 ν) (hA0 : ∀ᵐ x ∂ν, (A x).PosSemidef) (m : ℕ) (Q : Matrix d d ℝ) {c : ℝ}
    (hc : 0 < c) :
    let h : Matrix d d ℝ → ℝ := fun K =>
      Real.exp (m / 2 * (-Real.log (K + c • 1).det - ((K + c • 1)⁻¹ * Q).trace))
    let a : Matrix d d ℝ := Matrix.of fun i j => ∫ x, A x i j ∂ν
    let Ψ := (a + c • 1)⁻¹ * Q * (a + c • 1)⁻¹ - (a + c • 1)⁻¹
    Tendsto (fun n : ℕ => (n : ℝ) *
        ((∫ y : Fin n → Ω, ((n : ℝ)⁻¹ * ∑ i, B (y i)) * h ((n : ℝ)⁻¹ • ∑ i, A (y i))
              ∂Measure.pi fun _ => ν)
            / (∫ y : Fin n → Ω, h ((n : ℝ)⁻¹ • ∑ i, A (y i)) ∂Measure.pi fun _ => ν)
          - ∫ x, B x ∂ν)) atTop (𝓝 (m / 2 * cov[fun x => (Ψ * A x).trace, B; ν])) := by
  intro h a Ψ
  -- the matrices as vectors of a Euclidean space
  let T : EuclideanSpace ℝ (d × d) →ₗ[ℝ] Matrix d d ℝ :=
    { toFun := fun v => Matrix.of fun i j => v (i, j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  set A' : Ω → EuclideanSpace ℝ (d × d) := fun x => WithLp.toLp 2 fun p => A x p.1 p.2 with hA'
  have hA'4 : MemLp A' 4 ν := MemLp.of_eval_piLp fun p => hA p.1 p.2
  have hTA : ∀ x, T (A' x) = A x := fun x => rfl
  have hTa : T (∫ x, A' x ∂ν) = a := by
    ext i j
    exact eval_integral_piLp (fun p => (hA p.1 p.2).integrable (by norm_num)) (i, j)
  have hmean : ∀ (n : ℕ) (y : Fin n → Ω),
      T ((n : ℝ)⁻¹ • ∑ i, A' (y i)) = (n : ℝ)⁻¹ • ∑ i, A (y i) := fun n y => by
    simp only [map_smul, map_sum, hTA]
  set L : EuclideanSpace ℝ (d × d) →L[ℝ] ℝ := (h a * (m / 2)) •
    LinearMap.toContinuousLinearMap (Matrix.traceLinearMap d ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ Ψ ∘ₗ T)
  have hL : ∀ v, L v = h a * (m / 2) * (Ψ * T v).trace := fun v => rfl
  have hTc : Continuous T := T.continuous_of_finiteDimensional
  have hhm : Measurable fun v => h (T v) := measurable_gaussianLikelihood_comp m Q c hTc
  have hs : Convex ℝ {v | (T v).PosSemidef} := fun x hx y hy s t hs ht _ => by
    simp only [Set.mem_ofPred_eq, map_add, map_smul]
    exact (Matrix.PosSemidef.smul hx hs).add (Matrix.PosSemidef.smul hy ht)
  have ha0 : a.PosSemidef := hTa ▸ hs.integral_mem
    ((isClosed_setOfPred_posSemidef (n := d) (R := ℝ)).preimage hTc) hA0
    (hA'4.integrable (by norm_num))
  obtain ⟨M, hM⟩ := Matrix.exists_abs_gaussianLikelihood_sub_le m Q hc
  have hrem : ∀ t ∈ {v | (T v).PosSemidef}, |h (T t) - h (T (∫ x, A' x ∂ν))
      - L (t - ∫ x, A' x ∂ν)| ≤ |M| * ‖t - ∫ x, A' x ∂ν‖ ^ 2 := fun t ht => by
    have hn : ‖T t - a‖ ≤ ‖t - ∫ x, A' x ∂ν‖ := by
      rw [← hTa, ← map_sub]
      exact (Matrix.norm_le_iff (norm_nonneg _)).2 fun i j =>
        PiLp.norm_apply_le (t - ∫ x, A' x ∂ν) (i, j)
    rw [hL, map_sub, hTa, mul_assoc]
    refine (hM a (T t) ha0 ht).trans ((mul_le_mul_of_nonneg_right (le_abs_self M)
      (sq_nonneg _)).trans ?_)
    gcongr
  have key := tendsto_mul_integral_mean_mul_comp_mean_div_sub hA'4 hB hhm hs hA0 hrem
    (Real.exp_pos _).ne'
  simp only [hmean, hL, hTA, hTa] at key
  refine key.trans_eq (congrArg 𝓝 ?_)
  rw [covariance_const_mul_left, mul_assoc, mul_div_cancel_left₀ _
    (show h a ≠ 0 from (Real.exp_pos _).ne')]

/-- **The zero temperature Gaussian likelihood** (J.174): for a nonzero target, `c = m y² / 2 > 0`,
the `β = ∞` weight `k^(-m/2) exp (-c / k)` of a single datapoint is bounded down to `k = 0`, so the
width expansion holds with no assumption on the small values of the kernel `A`. -/
theorem tendsto_mul_integral_mean_mul_zeroTemperature_sub {A B : Ω → ℝ} (hA : MemLp A 4 ν)
    (hB : MemLp B 2 ν) (hA0 : ∀ᵐ x ∂ν, 0 ≤ A x) (ha : 0 < ∫ x, A x ∂ν) {m c : ℝ} (hm : 0 < m)
    (hc : 0 < c) :
    let h := fun k : ℝ => k ^ (-(m / 2)) * Real.exp (-c / k)
    Tendsto (fun n : ℕ => (n : ℝ) *
        ((∫ y : Fin n → Ω, ((n : ℝ)⁻¹ * ∑ i, B (y i)) * h ((n : ℝ)⁻¹ • ∑ i, A (y i))
              ∂Measure.pi fun _ => ν)
            / (∫ y : Fin n → Ω, h ((n : ℝ)⁻¹ • ∑ i, A (y i)) ∂Measure.pi fun _ => ν)
          - ∫ x, B x ∂ν)) atTop
      (𝓝 ((c / (∫ x, A x ∂ν) - m / 2) / (∫ x, A x ∂ν) * cov[A, B; ν])) := by
  intro h
  set a := ∫ x, A x ∂ν with hadef
  have hbound : ∀ k ∈ Set.Ici (0 : ℝ), ‖h k‖ ≤ (m / 2 / c) ^ (m / 2) := fun k hk => by
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hk) with rfl | hk0
    · simp only [h, Real.zero_rpow (by linarith : -(m / 2) ≠ 0), zero_mul, norm_zero]
      positivity
    have hm2 : 0 < m / 2 := by linarith
    set u := c / k / (m / 2) with hu
    have hu0 : 0 < u := by positivity
    have h1 : u * Real.exp (-u) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      linarith [Real.add_one_le_exp u]
    have h2 : h k = (m / 2 / c) ^ (m / 2) * (u * Real.exp (-u)) ^ (m / 2) := by
      have hku : k⁻¹ = m / 2 / c * u := by rw [hu]; field_simp
      have he : -c / k = -u * (m / 2) := by rw [hu]; field_simp
      simp only [h]
      rw [Real.rpow_neg hk0.le, ← Real.inv_rpow hk0.le, hku, he, Real.exp_mul,
        Real.mul_rpow (by positivity) hu0.le, Real.mul_rpow hu0.le (Real.exp_pos _).le, mul_assoc]
    rw [Real.norm_of_nonneg (by positivity), h2]
    exact mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one (by positivity) h1 hm2.le)
  have hderiv : HasDerivAt h (h a * ((c / a - m / 2) / a)) a := by
    have h1 := Real.hasDerivAt_rpow_const (p := -(m / 2)) (Or.inl ha.ne')
    have h2 := ((hasDerivAt_inv ha.ne').const_mul (-c)).exp
    simp only [← div_eq_mul_inv] at h2
    refine (h1.fun_mul h2).congr_deriv ?_
    simp only [h]
    rw [Real.rpow_sub_one ha.ne']
    field_simp
    ring
  have hsmooth : ContDiffAt ℝ 2 h a :=
    (Real.contDiffAt_rpow_const_of_ne ha.ne').mul
      ((contDiffAt_const.div contDiffAt_id ha.ne').exp)
  obtain ⟨M, hM⟩ := hsmooth.exists_norm_sub_sub_fderiv_le_mul_sq hbound
  have h0 : h a ≠ 0 := (mul_pos (Real.rpow_pos_of_pos ha _) (Real.exp_pos _)).ne'
  have key := tendsto_mul_integral_mean_mul_comp_mean_div_sub (ν := ν) hA hB (h := h)
    (by fun_prop) (convex_Ici 0) (hA0.mono fun x hx => hx) (L := fderiv ℝ h a) (M := M)
    (fun t ht => by simpa [Real.norm_eq_abs, sq_abs, ← hadef] using hM t ht) h0
  have hL : (fun x => fderiv ℝ h a (A x)) = fun x => (h a * ((c / a - m / 2) / a)) * A x := by
    funext x
    rw [hderiv.hasFDerivAt.fderiv]
    simp [mul_comm]
  rw [← hadef, hL, covariance_const_mul_left] at key
  rwa [mul_assoc, mul_div_cancel_left₀ _ h0] at key

private lemma abs_sqrt_sub_taylor_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    |√t - √a - (t - a) / (2 * √a) + (t - a) ^ 2 / (8 * a * √a)|
      ≤ 3 / (8 * √a ^ 5) * (|t - a| * (t - a) ^ 2) := by
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 < r ∧ a = r ^ 2 :=
    ⟨√a, Real.sqrt_pos.2 ha, (Real.sq_sqrt ha.le).symm⟩
  obtain ⟨u, hu, rfl⟩ : ∃ u, 0 ≤ u ∧ t = u ^ 2 :=
    ⟨√t, Real.sqrt_nonneg _, (Real.sq_sqrt ht).symm⟩
  rw [Real.sqrt_sq hr.le, Real.sqrt_sq hu]
  have hur : 0 < u + r := by positivity
  have key : u - r - (u ^ 2 - r ^ 2) / (2 * r) + (u ^ 2 - r ^ 2) ^ 2 / (8 * r ^ 2 * r)
      = (u ^ 2 - r ^ 2) ^ 3 * ((u + 3 * r) / (8 * r ^ 3 * (u + r) ^ 3)) := by
    field_simp
    ring
  have hfac : (u + 3 * r) / (8 * r ^ 3 * (u + r) ^ 3) ≤ 3 / (8 * r ^ 5) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : u + 3 * r ≤ 3 * (u + r) := by linarith
    have h2 : r ^ 2 ≤ (u + r) ^ 2 := by gcongr; linarith
    calc (u + 3 * r) * (8 * r ^ 5) ≤ 3 * (u + r) * (8 * r ^ 3 * (u + r) ^ 2) := by
          rw [show 8 * r ^ 5 = 8 * r ^ 3 * r ^ 2 by ring]; gcongr
      _ = 3 * (8 * r ^ 3 * (u + r) ^ 3) := by ring
  rw [key, abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (u + 3 * r) / _),
    ← sq_abs (u ^ 2 - r ^ 2), ← pow_succ', mul_comm (|u ^ 2 - r ^ 2| ^ 3)]
  exact mul_le_mul_of_nonneg_right hfac (by positivity)

private lemma moments_mean_sub_pi {A : Ω → ℝ} (hA : MemLp A 4 ν) {n : ℕ} (hn : 0 < n) :
    let d := fun y : Fin n → Ω => (n : ℝ)⁻¹ * ∑ i, A (y i) - ∫ x, A x ∂ν
    let μ := Measure.pi fun _ : Fin n => ν
    MemLp d 4 μ ∧ ∫ y, d y ∂μ = 0 ∧ ∫ y, d y ^ 2 ∂μ = Var[A; ν] / n ∧
      ∫ y, d y ^ 4 ∂μ ≤ 64 * (∫ x, ‖A x - ∫ x, A x ∂ν‖ ^ 4 ∂ν) / (n : ℝ) ^ 2 := by
  intro d μ
  set a := ∫ x, A x ∂ν with hadef
  have hd4 : MemLp d 4 μ := (memLp_mean_pi hA n).sub (memLp_const a)
  have hdi : Integrable d μ := hd4.integrable (by norm_num)
  refine ⟨hd4, ?_, ?_, ?_⟩
  · have hm := integral_mean_pi (ν := ν) (f := A) (hA.integrable (by norm_num)) hn
    simp only [smul_eq_mul] at hm
    have hi : Integrable (fun y : Fin n → Ω => (n : ℝ)⁻¹ * ∑ i, A (y i)) μ :=
      (hdi.add (integrable_const a)).congr (.of_forall fun y => by
        simp only [Pi.add_apply, d, ← hadef, sub_add_cancel])
    simp only [d]
    rw [integral_sub hi (integrable_const _), hm, ← hadef]
    simp
  · have hA2 : MemLp A 2 ν := hA.mono_exponent (by norm_num)
    simp only [sq, d, μ]
    rw [integral_mean_sub_mul_mean_sub hA2 hA2 hn, covariance_self hA2.aemeasurable]
  · have h := integral_norm_mean_sub_pow_le (ν := ν) (f := A) (k := 2) two_ne_zero
      (by norm_num; exact hA) hn
    norm_num [Real.norm_eq_abs, Even.pow_abs (show Even 4 by decide), ← hadef] at h
    simpa [Real.norm_eq_abs, Even.pow_abs (show Even 4 by decide), d, μ] using h

private lemma integrable_and_abs_integral_le_of_abs_le_cube {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {d R : α → ℝ} (hd : MemLp d 4 μ)
    (hR : AEStronglyMeasurable R μ) {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ᵐ y ∂μ, |R y| ≤ c * (|d y| * d y ^ 2)) :
    Integrable R μ ∧ |∫ y, R y ∂μ| ≤ c * (√(∫ y, d y ^ 2 ∂μ) * √(∫ y, d y ^ 4 ∂μ)) := by
  have hd2 : MemLp d 2 μ := hd.mono_exponent (by norm_num)
  have hd2sq : MemLp (fun y => d y ^ 2) 2 μ := by
    refine (memLp_two_iff_integrable_sq (hd2.aestronglyMeasurable.pow 2)).2 ?_
    exact (hd.integrable_norm_pow (p := 4) (by norm_num)).congr (.of_forall fun y => by
      simp only [Real.norm_eq_abs, Pi.pow_apply]
      rw [Even.pow_abs ⟨2, rfl⟩, ← pow_mul])
  have hcube : Integrable (fun y => |d y| * d y ^ 2) μ := hd2.abs.integrable_mul hd2sq
  have hRi : Integrable R μ := (hcube.const_mul c).mono' hR hle
  refine ⟨hRi, abs_integral_le_integral_abs.trans
    ((integral_mono_ae hRi.abs (hcube.const_mul _) hle).trans ?_)⟩
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hc
  have h := abs_integral_mul_le_of_abs_le_sq (μ := μ) (U := d) (V := fun y => |d y|)
    (R := fun y => d y ^ 2) hd2.abs hd hd2sq zero_le_one
    (.of_forall fun y => by rw [one_mul, abs_of_nonneg (sq_nonneg _)])
  rw [one_mul] at h
  simp only [sq_abs] at h
  exact (le_abs_self _).trans h

/-- **The second order delta method in expectation.** If `h` has a second order expansion at
`a = E A` with a cubic remainder on a convex set containing the values of `A`, then
`n (E h(Ā) - h a) → h₂ Var A`. -/
theorem tendsto_mul_integral_comp_mean_sub {A : Ω → ℝ} (hA : MemLp A 4 ν) {h : ℝ → ℝ}
    (hh : Measurable h) {s : Set ℝ} (hs : Convex ℝ s) (hAs : ∀ᵐ x ∂ν, A x ∈ s) {h₁ h₂ M : ℝ}
    (hT : ∀ t ∈ s, |h t - h (∫ x, A x ∂ν) - h₁ * (t - ∫ x, A x ∂ν)
        - h₂ * (t - ∫ x, A x ∂ν) ^ 2|
      ≤ M * (|t - ∫ x, A x ∂ν| * (t - ∫ x, A x ∂ν) ^ 2)) :
    Tendsto (fun n : ℕ => (n : ℝ) *
        ((∫ y : Fin n → Ω, h ((n : ℝ)⁻¹ * ∑ i, A (y i)) ∂Measure.pi fun _ => ν)
          - h (∫ x, A x ∂ν))) atTop (𝓝 (h₂ * Var[A; ν])) := by
  set a := ∫ x, A x ∂ν with hadef
  set K := 64 * ∫ x, ‖A x - a‖ ^ 4 ∂ν with hK
  set C := max M 0 * √(Var[A; ν] * K) with hC
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (g := fun n : ℕ => C / √n) ?_
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set μ := Measure.pi fun _ : Fin n => ν with hμ
  set d := fun y : Fin n → Ω => (n : ℝ)⁻¹ * ∑ i, A (y i) - a with hd
  obtain ⟨hd4, hmean0, hsq, h4'⟩ := moments_mean_sub_pi (ν := ν) hA hn
  have hd2 : MemLp d 2 μ := hd4.mono_exponent (by norm_num)
  have hdi : Integrable d μ := hd2.integrable (by norm_num)
  set R := fun y : Fin n → Ω =>
    h ((n : ℝ)⁻¹ * ∑ i, A (y i)) - h a - h₁ * d y - h₂ * d y ^ 2 with hR
  have hRle : ∀ᵐ y ∂μ, |R y| ≤ max M 0 * (|d y| * d y ^ 2) :=
    (ae_mean_pi_mem (f := A) hs hAs hn).mono fun y hy =>
      (hT _ hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hmeas : AEStronglyMeasurable (fun y : Fin n → Ω => h ((n : ℝ)⁻¹ * ∑ i, A (y i))) μ :=
    (hh.comp_aemeasurable (memLp_mean_pi (ν := ν) hA n).aestronglyMeasurable.aemeasurable
      ).aestronglyMeasurable
  have hRm : AEStronglyMeasurable R μ :=
    ((hmeas.sub aestronglyMeasurable_const).sub (hd2.aestronglyMeasurable.const_mul h₁)).sub
      ((hd2.aestronglyMeasurable.aemeasurable.pow_const 2).aestronglyMeasurable.const_mul h₂)
  obtain ⟨hRi, hbound'⟩ := integrable_and_abs_integral_le_of_abs_le_cube hd4 hRm
    (le_max_right M 0) hRle
  rw [hsq] at hbound'
  have hbound : |∫ y, R y ∂μ| ≤ max M 0 * (√(Var[A; ν] / n) * √(K / n ^ 2)) :=
    hbound'.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (hK ▸ h4')) (Real.sqrt_nonneg _)) (le_max_right _ _))
  have hroot : ∫ y, h ((n : ℝ)⁻¹ * ∑ i, A (y i)) ∂μ
      = h a + h₂ * (Var[A; ν] / n) + ∫ y, R y ∂μ := by
    have heq : (fun y => h ((n : ℝ)⁻¹ * ∑ i, A (y i)))
        = fun y => h a + h₁ * d y + h₂ * d y ^ 2 + R y := funext fun y => by
      simp only [hR]; ring
    have h1 : Integrable (fun y => h a + h₁ * d y) μ := (integrable_const _).add (hdi.const_mul _)
    have h2 : Integrable (fun y => h₂ * d y ^ 2) μ := hd2.integrable_sq.const_mul _
    rw [heq, integral_add (h1.fun_add h2) hRi, integral_add h1 h2,
      integral_add (integrable_const _) (hdi.const_mul _), integral_const_mul, integral_const_mul,
      hmean0, hsq]
    simp
  have hfinal : (n : ℝ) * (√(Var[A; ν] / n) * √(K / n ^ 2)) = √(Var[A; ν] * K) / √n := by
    rw [← Real.sqrt_mul (div_nonneg (variance_nonneg _ _) hn0.le),
      show Var[A; ν] / n * (K / n ^ 2) = Var[A; ν] * K / n / n ^ 2 by ring,
      Real.sqrt_div' _ (by positivity), Real.sqrt_div' _ hn0.le, Real.sqrt_sq hn0.le]
    field_simp
  rw [hroot, Real.norm_eq_abs, show (n : ℝ) * (h a + h₂ * (Var[A; ν] / n) + ∫ y, R y ∂μ - h a)
      - h₂ * Var[A; ν] = n * ∫ y, R y ∂μ by field_simp; ring, abs_mul, abs_of_pos hn0]
  refine (mul_le_mul_of_nonneg_left hbound hn0.le).trans_eq ?_
  rw [hC, mul_left_comm, hfinal, mul_div_assoc]

/-- **The mean of the square root of a sample mean** has a first order correction
`-Var A / (8 a^(3/2) n)`. With `A = g` a one dimensional metric this shows that `E √g` and
`√(E g)` differ at order `1 / n`, contrary to (J.175) of the thesis. -/
theorem tendsto_mul_integral_sqrt_mean_sub {A : Ω → ℝ} (hA : MemLp A 4 ν)
    (hA0 : ∀ᵐ x ∂ν, 0 ≤ A x) (ha : 0 < ∫ x, A x ∂ν) :
    Tendsto (fun n : ℕ => (n : ℝ) *
        ((∫ y : Fin n → Ω, √((n : ℝ)⁻¹ * ∑ i, A (y i)) ∂Measure.pi fun _ => ν)
          - √(∫ x, A x ∂ν))) atTop
      (𝓝 (-(Var[A; ν]) / (8 * (∫ x, A x ∂ν) * √(∫ x, A x ∂ν)))) := by
  set a := ∫ x, A x ∂ν with hadef
  refine (tendsto_mul_integral_comp_mean_sub (ν := ν) hA Real.continuous_sqrt.measurable
    (convex_Ici 0) (hA0.mono fun _ h => h) (h₁ := 1 / (2 * √a)) (h₂ := -(1 / (8 * a * √a)))
    (M := 3 / (8 * √a ^ 5)) fun t ht => ?_).trans_eq (congrArg 𝓝 (by ring))
  rw [← hadef]
  convert abs_sqrt_sub_taylor_le ha ht using 2
  ring

end ProbabilityTheory

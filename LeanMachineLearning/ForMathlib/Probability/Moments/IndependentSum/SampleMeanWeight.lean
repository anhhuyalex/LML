/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentAverageFourthMoment
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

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

* `ProbabilityTheory.exists_abs_integral_mean_mul_comp_mean_sub_le`
* `ProbabilityTheory.tendsto_mul_integral_mean_mul_comp_mean_div_sub`
* `ProbabilityTheory.tendsto_mul_integral_mean_mul_gaussianLikelihood_div_sub`
-/

public section

open MeasureTheory Filter Finset
open scoped Topology

namespace ProbabilityTheory

variable {Ω F : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  [NormedAddCommGroup F]

private lemma memLp_mean_pi [NormedSpace ℝ F] {f : Ω → F} {p : ENNReal} (hf : MemLp f p ν)
    (n : ℕ) :
    MemLp (fun y : Fin n → Ω => (n : ℝ)⁻¹ • ∑ i, f (y i)) p (Measure.pi fun _ => ν) :=
  (memLp_finsetSum _ fun i _ =>
    hf.comp_measurePreserving (measurePreserving_eval (fun _ => ν) i)).const_smul _

private lemma integral_mean_pi [NormedSpace ℝ F] [CompleteSpace F] {f : Ω → F}
    (hf : Integrable f ν) {n : ℕ} (hn : 0 < n) :
    ∫ y : Fin n → Ω, (n : ℝ)⁻¹ • ∑ i, f (y i) ∂Measure.pi (fun _ => ν) = ∫ x, f x ∂ν := by
  have h : ∀ i : Fin n, Integrable (fun y : Fin n → Ω => f (y i)) (Measure.pi fun _ => ν) :=
    fun i => integrable_comp_eval hf
  rw [integral_smul, integral_finsetSum _ fun i _ => h i]
  simp only [integral_comp_eval (μ := fun _ : Fin n => ν) hf.aestronglyMeasurable]
  rw [sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀]
  positivity

private lemma covariance_mean_pi {f g : Ω → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) {n : ℕ}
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
    {h : F → ℝ} [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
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

/-- A function whose derivative is `L`-Lipschitz on a convex set has a Taylor remainder of at
most `L (t - a)²` there. -/
private lemma abs_sub_sub_mul_le_of_lipschitz_deriv {h h' : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hd : ∀ k ∈ s, HasDerivAt h (h' k) k) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ s, ∀ y ∈ s, |h' y - h' x| ≤ L * |y - x|) {a t : ℝ} (ha : a ∈ s) (ht : t ∈ s) :
    |h t - h a - h' a * (t - a)| ≤ L * (t - a) ^ 2 := by
  have hsub : Set.uIcc a t ⊆ s := hs.ordConnected.uIcc_subset ha ht
  have := (convex_uIcc a t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun k => h k - h' a * k) (f' := fun k => h' k - h' a) (C := L * |t - a|)
    (fun k hk => (((hd k (hsub hk)).sub ((hasDerivAt_id k).const_mul (h' a))).congr_deriv
      (by ring)).hasDerivWithinAt)
    (fun k hk => (hL a ha k (hsub hk)).trans (mul_le_mul_of_nonneg_left
      (Set.abs_sub_left_of_mem_uIcc hk) hL0))
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  rw [show L * (t - a) ^ 2 = L * |t - a| * |t - a| by rw [mul_assoc, abs_mul_abs_self, sq]]
  refine le_of_eq_of_le (congrArg abs ?_) this
  ring

/-- The Gaussian likelihood weight has a uniformly quadratic Taylor remainder on `[0, ∞)`. -/
private lemma exists_abs_gaussianLikelihood_sub_le (m : ℕ) {q c : ℝ} (hq : 0 ≤ q) (hc : 0 < c) :
    let h : ℝ → ℝ := fun k => Real.exp (m / 2 * (-Real.log (k + c) - q / (k + c)))
    ∃ M, ∀ a ∈ Set.Ici (0 : ℝ), ∀ t ∈ Set.Ici (0 : ℝ),
      |h t - h a - h a * (m / 2 * (q / (a + c) ^ 2 - 1 / (a + c))) * (t - a)|
        ≤ M * (t - a) ^ 2 := by
  intro h
  set g : ℝ → ℝ := fun k => m / 2 * (q / (k + c) ^ 2 - 1 / (k + c)) with hg
  set g' : ℝ → ℝ := fun k => m / 2 * (1 / (k + c) ^ 2 - 2 * q / (k + c) ^ 3) with hg'
  have hd : ∀ k ∈ Set.Ici (0 : ℝ), HasDerivAt h (h k * g k) k := fun k hk => by
    have hk0 : k + c ≠ 0 := (add_pos_of_nonneg_of_pos hk hc).ne'
    have h1 := (hasDerivAt_id k).add_const c
    refine (((h1.log hk0).neg.sub ((hasDerivAt_const k q).div h1 hk0)).const_mul
      (m / 2 : ℝ)).exp.congr_deriv ?_
    simp only [h, hg, id, Pi.sub_apply, Pi.neg_apply, Pi.div_apply]
    ring
  have hdg : ∀ k ∈ Set.Ici (0 : ℝ), HasDerivAt g (g' k) k := fun k hk => by
    have hk0 : k + c ≠ 0 := (add_pos_of_nonneg_of_pos hk hc).ne'
    have h1 := (hasDerivAt_id k).add_const c
    refine ((((hasDerivAt_const k q).div (h1.fun_pow 2) (pow_ne_zero 2 hk0)).sub
      ((hasDerivAt_const k (1 : ℝ)).div h1 hk0)).const_mul (m / 2 : ℝ)).congr_deriv ?_
    simp only [hg', id]
    field_simp
    ring
  set H := Real.exp (m / 2 * -Real.log c)
  set G : ℝ := m / 2 * (q / c ^ 2 + 1 / c)
  set G' : ℝ := m / 2 * (1 / c ^ 2 + 2 * q / c ^ 3)
  have hbd : ∀ k ∈ Set.Ici (0 : ℝ), |h k| ≤ H ∧ |g k| ≤ G ∧ |g' k| ≤ G' := fun k hk => by
    have hk0 : 0 < k + c := add_pos_of_nonneg_of_pos hk hc
    have hck : c ≤ k + c := le_add_of_nonneg_left hk
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by positivity))
      linarith [Real.log_le_log hc hck, show 0 ≤ q / (k + c) by positivity]
    · rw [hg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ m / 2)]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (by positivity)
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      gcongr
    · rw [hg', abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ m / 2)]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (by positivity)
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      gcongr
  have hLip : ∀ x ∈ Set.Ici (0 : ℝ), ∀ y ∈ Set.Ici (0 : ℝ),
      |h y * g y - h x * g x| ≤ (H * G * G + H * G') * |y - x| := fun x hx y hy => by
    refine (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun k => h k * g k) (f' := fun k => h k * g k * g k + h k * g' k)
      (fun k hk => ((hd k hk).mul (hdg k hk)).hasDerivWithinAt) (fun k hk => ?_) hx hy
    obtain ⟨b1, b2, b3⟩ := hbd k hk
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul b1 b2 (abs_nonneg _) (by positivity)) b2 (abs_nonneg _)
        (by positivity)
    · rw [norm_mul]
      exact mul_le_mul b1 b3 (abs_nonneg _) (by positivity)
  refine ⟨H * G * G + H * G', fun a ha t ht => ?_⟩
  exact abs_sub_sub_mul_le_of_lipschitz_deriv (convex_Ici 0) hd (by positivity) hLip ha ht

/-- **The leading finite width correction with a Gaussian likelihood**, Eq. (J.172) for one
datapoint. The weight is `(K + c)^{-m/2} exp(-m q / (2 (K + c)))`: the likelihood of an
`m`-dimensional observation with `q = ‖y‖² / m`, noise variance `c` and prior output variance `K`.
The coefficient is `m Ψ / 2` with `Ψ = q / Γ² - 1 / Γ` and `Γ = E A + c`. -/
theorem tendsto_mul_integral_mean_mul_gaussianLikelihood_div_sub {A B : Ω → ℝ}
    (hA : MemLp A 4 ν) (hB : MemLp B 2 ν) (hA0 : ∀ᵐ x ∂ν, 0 ≤ A x) (m : ℕ) {q c : ℝ}
    (hq : 0 ≤ q) (hc : 0 < c) :
    let h : ℝ → ℝ := fun k => Real.exp (m / 2 * (-Real.log (k + c) - q / (k + c)))
    let Γ := (∫ x, A x ∂ν) + c
    Tendsto (fun n : ℕ => (n : ℝ) *
        ((∫ y : Fin n → Ω, ((n : ℝ)⁻¹ * ∑ i, B (y i)) * h ((n : ℝ)⁻¹ * ∑ i, A (y i))
              ∂Measure.pi fun _ => ν)
            / (∫ y : Fin n → Ω, h ((n : ℝ)⁻¹ * ∑ i, A (y i)) ∂Measure.pi fun _ => ν)
          - ∫ x, B x ∂ν)) atTop (𝓝 (m / 2 * (q / Γ ^ 2 - 1 / Γ) * cov[A, B; ν])) := by
  intro h Γ
  set a := ∫ x, A x ∂ν with ha
  have ha0 : 0 ≤ a := integral_nonneg_of_ae hA0
  obtain ⟨M, hM⟩ := exists_abs_gaussianLikelihood_sub_le m hq hc
  set g : ℝ := m / 2 * (q / (a + c) ^ 2 - 1 / (a + c))
  have key := tendsto_mul_integral_mean_mul_comp_mean_div_sub hA hB (h := h) (by fun_prop)
    (convex_Ici 0) hA0 (L := (h a * g) • ContinuousLinearMap.id ℝ ℝ) (M := M)
    (fun t ht => by
      simpa only [← ha, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        Real.norm_eq_abs, sq_abs] using hM a ha0 t ht) (Real.exp_pos _).ne'
  simp only [smul_eq_mul, smul_apply, ContinuousLinearMap.id_apply] at key
  refine key.trans_eq (congrArg 𝓝 ?_)
  rw [covariance_const_mul_left, ← ha, mul_assoc, mul_div_cancel_left₀ _
    (show h a ≠ 0 from (Real.exp_pos _).ne')]

end ProbabilityTheory

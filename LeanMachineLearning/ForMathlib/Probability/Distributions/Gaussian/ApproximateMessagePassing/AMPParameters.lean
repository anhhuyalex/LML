/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.FDerivProdMeasurable
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPIteration
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# The parameters of approximate message passing

The signal strength and the denoisers of the iteration may depend on the size, provided they
converge. This file states these hypotheses, for denoisers of the last iterate
(`IsAmpParameters`) and for denoisers of the whole history (`IsAmpMemParameters`), and shows that
the first are a special case of the second.

## Main results

* `ProbabilityTheory.IsAmpMemParameters.limit`: the limit parameters inherit the properties.
* `ProbabilityTheory.IsAmpParameters.toMem`: denoisers of the last iterate as denoisers of the
  history.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InnerProductSpace Finset Filter Topology
open scoped RealInnerProductSpace NNReal Matrix

namespace ProbabilityTheory

variable {S : Type*} [MeasurableSpace S]

/-- The hypotheses on the parameters of approximate message passing with side information: the
signal strengths and the denoisers of size `n` converge to `lam`, `f` and `f'`. -/
structure IsAmpParameters (lam : ℝ) (lamSeq : ℕ → ℝ) (f f' : ℕ → S → ℝ → ℝ)
    (g g' : ℕ → ℕ → S → ℝ → ℝ) (B L M : ℕ → ℝ≥0) : Prop where
  lam_tendsto : Tendsto lamSeq atTop (𝓝 lam)
  denoiser_tendsto : ∀ k, TendstoUniformly (fun n (p : ℝ × S) => g n k p.2 p.1)
    (fun p => f k p.2 p.1) atTop
  denoiser'_tendsto : ∀ k, TendstoUniformly (fun n (p : ℝ × S) => g' n k p.2 p.1)
    (fun p => f' k p.2 p.1) atTop
  measurable : ∀ n k, Measurable fun p : ℝ × S => g n k p.2 p.1
  abs_le : ∀ n k s x, |g n k s x| ≤ B k
  hasDerivAt : ∀ n k s x, HasDerivAt (g n k s) (g' n k s x) x
  abs_deriv_le : ∀ n k s x, |g' n k s x| ≤ L k
  lipschitzWith_deriv : ∀ n k s, LipschitzWith (M k) (g' n k s)

/-- Parameters that do not depend on the size. -/
theorem IsAmpParameters.const {lam : ℝ} {f f' : ℕ → S → ℝ → ℝ} {B L M : ℕ → ℝ≥0}
    (hfm : ∀ k, Measurable fun p : ℝ × S => f k p.2 p.1) (hB : ∀ k s x, |f k s x| ≤ B k)
    (hf : ∀ k s x, HasDerivAt (f k s) (f' k s x) x) (hL : ∀ k s x, |f' k s x| ≤ L k)
    (hM : ∀ k s, LipschitzWith (M k) (f' k s)) :
    IsAmpParameters lam (fun _ => lam) f f' (fun _ => f) (fun _ => f') B L M where
  lam_tendsto := tendsto_const_nhds
  denoiser_tendsto _ := Metric.tendstoUniformly_iff.2 fun ε hε =>
    Eventually.of_forall fun _ _ => by rwa [dist_self]
  denoiser'_tendsto _ := Metric.tendstoUniformly_iff.2 fun ε hε =>
    Eventually.of_forall fun _ _ => by rwa [dist_self]
  measurable _ := hfm
  abs_le _ := hB
  hasDerivAt _ := hf
  abs_deriv_le _ := hL
  lipschitzWith_deriv _ := hM

/-- Denoisers multiplied by a convergent sequence of factors. -/
theorem IsAmpParameters.of_mul {lam a : ℝ} {lamSeq aSeq : ℕ → ℝ} {f f' : ℕ → S → ℝ → ℝ}
    {B L M : ℕ → ℝ≥0} (hlam : Tendsto lamSeq atTop (𝓝 lam)) (ha : Tendsto aSeq atTop (𝓝 a))
    (hfm : ∀ k, Measurable fun p : ℝ × S => f k p.2 p.1) (hB : ∀ k s x, |f k s x| ≤ B k)
    (hf : ∀ k s x, HasDerivAt (f k s) (f' k s x) x) (hL : ∀ k s x, |f' k s x| ≤ L k)
    (hM : ∀ k s, LipschitzWith (M k) (f' k s)) :
    ∃ B' L' M' : ℕ → ℝ≥0, IsAmpParameters lam lamSeq (fun k s x => a * f k s x)
      (fun k s x => a * f' k s x) (fun n k s x => aSeq n * f k s x)
      (fun n k s x => aSeq n * f' k s x) B' L' M' := by
  obtain ⟨C, hC⟩ := ha.abs.bddAbove_range
  have hC (n : ℕ) : |aSeq n| ≤ C.toNNReal :=
    (hC ⟨n, rfl⟩).trans (Real.le_coe_toNNReal C)
  have hu (d : ℕ → S → ℝ → ℝ) (D : ℕ → ℝ≥0) (hD : ∀ k s x, |d k s x| ≤ D k) (k : ℕ) :
      TendstoUniformly (fun n (p : ℝ × S) => aSeq n * d k p.2 p.1) (fun p => a * d k p.2 p.1)
        atTop := by
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.1 ha (ε / (D k + 1)) (by positivity)] with n hn p
    rw [dist_comm, Real.dist_eq, ← sub_mul, abs_mul]
    rw [Real.dist_eq] at hn
    refine (mul_le_mul hn.le (hD k _ _) (abs_nonneg _) (by positivity)).trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (lt_add_one _) hε
  have hmul (D : ℕ → ℝ≥0) (n k : ℕ) (y : ℝ) (hy : |y| ≤ D k) :
      |aSeq n * y| ≤ (C.toNNReal * D k : ℝ≥0) := by
    rw [abs_mul, NNReal.coe_mul]
    exact mul_le_mul (hC n) hy (abs_nonneg _) (NNReal.coe_nonneg _)
  refine ⟨fun k => C.toNNReal * B k, fun k => C.toNNReal * L k, fun k => C.toNNReal * M k,
    hlam, hu f B hB, hu f' L hL, fun n k => (hfm k).const_mul _,
    fun n k s x => hmul B n k _ (hB k s x), fun n k s x => (hf k s x).const_mul _,
    fun n k s x => hmul L n k _ (hL k s x), fun n k s => ?_⟩
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_mul, mul_assoc, ← Real.dist_eq]
  exact mul_le_mul (hC n) ((hM k s).dist_le_mul x y) dist_nonneg (NNReal.coe_nonneg _)

/-- The derivatives of the denoisers are measurable. -/
theorem IsAmpParameters.measurable_deriv {lam : ℝ} {lamSeq : ℕ → ℝ} {f f' : ℕ → S → ℝ → ℝ}
    {g g' : ℕ → ℕ → S → ℝ → ℝ} {B L M : ℕ → ℝ≥0}
    (h : IsAmpParameters lam lamSeq f f' g g' B L M) (n k : ℕ) :
    Measurable fun p : ℝ × S => g' n k p.2 p.1 :=
  (measurable_uncurry_of_hasDerivAt (G := g n k) (G' := g' n k)
    ((h.measurable n k).comp measurable_swap) (h.hasDerivAt n k)).comp measurable_swap

/-! ### Denoisers of the whole history -/

/-- The hypotheses on the parameters of approximate message passing with memory: the denoiser at
time `k` is a function of the first `k` iterates, and the signal strengths, the denoisers of size
`n` and their partial derivatives converge to `lam`, `f` and `f'`. -/
structure IsAmpMemParameters (lam : ℝ) (lamSeq : ℕ → ℝ) (f : ∀ k, S → (Fin k → ℝ) → ℝ)
    (f' : ∀ k, S → (Fin k → ℝ) → Fin k → ℝ) (g : ℕ → ∀ k, S → (Fin k → ℝ) → ℝ)
    (g' : ℕ → ∀ k, S → (Fin k → ℝ) → Fin k → ℝ) (B L M : ℕ → ℝ≥0) : Prop where
  lam_tendsto : Tendsto lamSeq atTop (𝓝 lam)
  denoiser_tendsto : ∀ k, TendstoUniformly (fun n (p : (Fin k → ℝ) × S) => g n k p.2 p.1)
    (fun p => f k p.2 p.1) atTop
  denoiser'_tendsto : ∀ k j, TendstoUniformly (fun n (p : (Fin k → ℝ) × S) => g' n k p.2 p.1 j)
    (fun p => f' k p.2 p.1 j) atTop
  measurable : ∀ n k, Measurable fun p : (Fin k → ℝ) × S => g n k p.2 p.1
  abs_le : ∀ n k s x, |g n k s x| ≤ B k
  hasFDerivAt : ∀ n k s x, HasFDerivAt (g n k s)
    (∑ a, g' n k s x a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) a) x
  abs_deriv_le : ∀ n k s x a, |g' n k s x a| ≤ L k
  lipschitzWith_deriv : ∀ n k s, LipschitzWith (M k) (g' n k s)

namespace IsAmpMemParameters

variable {lam : ℝ} {lamSeq : ℕ → ℝ} {f : ∀ k, S → (Fin k → ℝ) → ℝ}
  {f' : ∀ k, S → (Fin k → ℝ) → Fin k → ℝ} {g : ℕ → ∀ k, S → (Fin k → ℝ) → ℝ}
  {g' : ℕ → ∀ k, S → (Fin k → ℝ) → Fin k → ℝ} {B L M : ℕ → ℝ≥0}

/-- The partial derivatives of the denoisers are measurable. -/
theorem measurable_deriv (h : IsAmpMemParameters lam lamSeq f f' g g' B L M) (n k : ℕ)
    (j : Fin k) : Measurable fun p : (Fin k → ℝ) × S => g' n k p.2 p.1 j := by
  have hm : Measurable fun p : (S × (Fin k → ℝ)) × ℝ => (p.1.2 + Pi.single j p.2, p.1.1) := by
    refine Measurable.prodMk (Measurable.add ?_ ?_) (by fun_prop)
    · fun_prop
    · exact (measurable_update (0 : Fin k → ℝ) (a := j)).comp measurable_snd
  have hd (q : S × (Fin k → ℝ)) (t : ℝ) :
      HasDerivAt (fun t => g n k q.1 (q.2 + Pi.single j t)) (g' n k q.1 (q.2 + Pi.single j t) j)
        t := by
    have h1 : HasDerivAt (fun t : ℝ => q.2 + Pi.single j t) (Pi.single j 1) t :=
      ((ContinuousLinearMap.single ℝ (fun _ : Fin k => ℝ) j).hasDerivAt).const_add _
    refine ((h.hasFDerivAt n k q.1 _).comp_hasDerivAt t h1).congr_deriv ?_
    simp [Pi.single_apply]
  have h2 := measurable_uncurry_of_hasDerivAt
    (G := fun (q : S × (Fin k → ℝ)) (t : ℝ) => g n k q.1 (q.2 + Pi.single j t))
    (G' := fun (q : S × (Fin k → ℝ)) (t : ℝ) => g' n k q.1 (q.2 + Pi.single j t) j)
    (by exact (h.measurable n k).comp hm) hd
  have h3 : Measurable fun p : (Fin k → ℝ) × S => ((p.2, p.1), (0 : ℝ)) := by fun_prop
  simpa only [Function.comp_def, Function.uncurry, Pi.single_zero, add_zero] using h2.comp h3

/-- The parameters along a subsequence of the sizes. -/
theorem comp (h : IsAmpMemParameters lam lamSeq f f' g g' B L M) {χ : ℕ → ℕ}
    (hχ : Tendsto χ atTop atTop) : IsAmpMemParameters lam (fun n => lamSeq (χ n)) f f'
      (fun n => g (χ n)) (fun n => g' (χ n)) B L M where
  lam_tendsto := h.lam_tendsto.comp hχ
  denoiser_tendsto k := Metric.tendstoUniformly_iff.2 fun ε hε =>
    hχ.eventually (Metric.tendstoUniformly_iff.1 (h.denoiser_tendsto k) ε hε)
  denoiser'_tendsto k j := Metric.tendstoUniformly_iff.2 fun ε hε =>
    hχ.eventually (Metric.tendstoUniformly_iff.1 (h.denoiser'_tendsto k j) ε hε)
  measurable n := h.measurable (χ n)
  abs_le n := h.abs_le (χ n)
  hasFDerivAt n := h.hasFDerivAt (χ n)
  abs_deriv_le n := h.abs_deriv_le (χ n)
  lipschitzWith_deriv n := h.lipschitzWith_deriv (χ n)

private theorem tendsto_denoiser (h : IsAmpMemParameters lam lamSeq f f' g g' B L M) (k : ℕ)
    (s : S) (x : Fin k → ℝ) : Tendsto (fun n => g n k s x) atTop (𝓝 (f k s x)) :=
  (h.denoiser_tendsto k).tendsto_at (x, s)

private theorem tendsto_deriv (h : IsAmpMemParameters lam lamSeq f f' g g' B L M) (k : ℕ)
    (s : S) (x : Fin k → ℝ) : Tendsto (fun n => g' n k s x) atTop (𝓝 (f' k s x)) :=
  tendsto_pi_nhds.2 fun j => (h.denoiser'_tendsto k j).tendsto_at (x, s)

/-- The limit denoisers are differentiable with the limit partial derivatives. -/
private theorem hasFDerivAt_limit (h : IsAmpMemParameters lam lamSeq f f' g g' B L M) (k : ℕ)
    (s : S) (x : Fin k → ℝ) : HasFDerivAt (f k s)
      (∑ a, f' k s x a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) a) x := by
  set T : (Fin k → ℝ) →L[ℝ] ((Fin k → ℝ) →L[ℝ] ℝ) :=
    ∑ a, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) a).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) a) with hT
  have hTa (c : Fin k → ℝ) : T c =
      ∑ a, c a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) a := by
    simp [hT]
  have hu : TendstoUniformly (fun n => g' n k s) (f' k s) atTop := by
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    have h1 := eventually_all.2 fun j => Metric.tendstoUniformly_iff.1
      (h.denoiser'_tendsto k j) ε hε
    exact h1.mono fun n hn y => (dist_pi_lt_iff hε).2 fun j => hn j (y, s)
  have hu' := T.uniformContinuous.comp_tendstoUniformly hu
  simp only [Function.comp_def, hTa] at hu'
  exact hasFDerivAt_of_tendstoUniformly hu' (fun n y => h.hasFDerivAt n k s y)
    (fun y => h.tendsto_denoiser k s y) x

/-- The limit parameters inherit the properties of the parameters. -/
theorem limit (h : IsAmpMemParameters lam lamSeq f f' g g' B L M) :
    IsAmpMemParameters lam (fun _ => lam) f f' (fun _ => f) (fun _ => f') B L M where
  lam_tendsto := tendsto_const_nhds
  denoiser_tendsto _ := Metric.tendstoUniformly_iff.2 fun ε hε =>
    Eventually.of_forall fun _ _ => by rwa [dist_self]
  denoiser'_tendsto _ _ := Metric.tendstoUniformly_iff.2 fun ε hε =>
    Eventually.of_forall fun _ _ => by rwa [dist_self]
  measurable _ k := measurable_of_tendsto_metrizable (fun n => h.measurable n k)
    (tendsto_pi_nhds.2 fun p => h.tendsto_denoiser k p.2 p.1)
  abs_le _ k s x := le_of_tendsto' (h.tendsto_denoiser k s x).abs fun n => h.abs_le n k s x
  hasFDerivAt _ := h.hasFDerivAt_limit
  abs_deriv_le _ k s x a := le_of_tendsto' ((tendsto_pi_nhds.1 (h.tendsto_deriv k s x) a).abs)
    fun n => h.abs_deriv_le n k s x a
  lipschitzWith_deriv _ k s := LipschitzWith.of_dist_le_mul fun x y =>
    le_of_tendsto' ((h.tendsto_deriv k s x).dist (h.tendsto_deriv k s y)) fun n =>
      (h.lipschitzWith_deriv n k s).dist_le_mul x y

end IsAmpMemParameters

omit [MeasurableSpace S] in
/-- A denoiser of one earlier iterate has, as a denoiser of the history, the partial derivatives
`ampAtDeriv`. -/
private theorem hasFDerivAt_ampAt (p : ∀ k : ℕ, Fin (k + 1)) {f f' : ℕ → S → ℝ → ℝ} {σ : S → ℝ}
    (hf : ∀ k s x, HasDerivAt (f k s) (f' k s x) x) (k : ℕ) (s : S) (x : Fin k → ℝ) :
    HasFDerivAt (ampAt p f σ k s) (∑ a, ampAtDeriv p f' k s x a •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) a) x := by
  beta_reduce
  generalize p k = t
  induction t using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero, Fin.val_zero, Nat.succ_ne_zero, ↓reduceIte, zero_smul,
      sum_const_zero]
    exact hasFDerivAt_const (f k s (σ s)) x
  | succ j =>
    have h := (hf k s (x j)).comp_hasFDerivAt x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j).hasFDerivAt
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left (Fin.val_succ j).symm]
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun y =>
        congrArg (f k s) (Fin.cons_succ (α := fun _ => ℝ) (σ s) y j))
    · intro a _ ha
      have : (a : ℕ) + 1 ≠ j.succ := fun h => ha (Fin.ext (by simpa using h))
      rw [ite_eq_right this, zero_smul]
    · exact fun h => (h (mem_univ _)).elim

/-- The argument read by a denoiser of one earlier iterate is measurable in the history. -/
private theorem measurable_cons_apply {k : ℕ} {σ : S → ℝ} (hσ : Measurable σ) (t : Fin (k + 1)) :
    Measurable fun p : (Fin k → ℝ) × S => Fin.cons (α := fun _ => ℝ) (σ p.2) p.1 t := by
  induction t using Fin.cases with
  | zero => exact hσ.comp measurable_snd
  | succ j =>
    simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp measurable_fst

/-- **Denoisers of one earlier iterate as denoisers of the history.** The initial iterate is the
signal `σ s`. -/
theorem IsAmpParameters.toMem {lam : ℝ} {lamSeq : ℕ → ℝ} {f f' : ℕ → S → ℝ → ℝ}
    {g g' : ℕ → ℕ → S → ℝ → ℝ} {B L M : ℕ → ℝ≥0} (h : IsAmpParameters lam lamSeq f f' g g' B L M)
    {σ : S → ℝ} (hσ : Measurable σ) (p : ∀ k : ℕ, Fin (k + 1)) :
    IsAmpMemParameters lam lamSeq (ampAt p f σ) (ampAtDeriv p f') (fun n => ampAt p (g n) σ)
      (fun n => ampAtDeriv p (g' n)) B L M where
  lam_tendsto := h.lam_tendsto
  denoiser_tendsto k := (h.denoiser_tendsto k).comp fun q : (Fin k → ℝ) × S =>
    (Fin.cons (α := fun _ => ℝ) (σ q.2) q.1 (p k), q.2)
  denoiser'_tendsto k j := by
    by_cases hj : (j : ℕ) + 1 = p k
    · simp only [ite_eq_left hj]
      exact (h.denoiser'_tendsto k).comp fun q : (Fin k → ℝ) × S => (q.1 j, q.2)
    · simp only [ite_eq_right hj]
      exact Metric.tendstoUniformly_iff.2 fun ε hε =>
        Eventually.of_forall fun _ _ => by rwa [dist_self]
  measurable n k :=
    (h.measurable n k).comp ((measurable_cons_apply hσ (p k)).prodMk measurable_snd)
  abs_le n k s _ := h.abs_le n k s _
  hasFDerivAt n := hasFDerivAt_ampAt p (h.hasDerivAt n)
  abs_deriv_le n k s x a := by
    split_ifs
    · exact h.abs_deriv_le _ _ _ _
    · simp
  lipschitzWith_deriv n k s := LipschitzWith.of_dist_le_mul fun x y => by
    refine (dist_pi_le_iff (by positivity)).2 fun a => ?_
    split_ifs
    · exact ((h.lipschitzWith_deriv n k s).dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y a) (M k).coe_nonneg)
    · rw [dist_self]
      positivity

end ProbabilityTheory

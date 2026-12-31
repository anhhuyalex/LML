/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.ExpectedLogProductAverage
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogOneAddScaling
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity.Finset

/-!
# The expected-logarithm inequality of Lemma 6.5.5 at the end point `|b X| = 1`

`expected_log_product_average_combination_nonpos` needs `|b X| < 1` almost surely, to expand the
logarithm in a power series. Talagrand's (6.119) only gives `|b X| ≤ 1`, where the series converges
conditionally. Replacing `b` by `s b`, `s < 1`, and letting `s ↑ 1` removes the strictness
(`tendsto_integral_log_one_add_mul`): the hypotheses become `|b X| ≤ 1`, `1 + b X > 0` and the
integrability of `log (1 + b X)` for the three expansion variables `X`.
-/

@[expose] public section

open MeasureTheory Finset Fintype Real Filter Topology

namespace MeasureTheory

variable {ι S J W : Type*} [Fintype ι] [Nonempty ι] [Fintype S] [Fintype J] [DecidableEq ι]
  [DecidableEq J] [MeasurableSpace W]

/-- The law of `(s b, w)` for `b ~ Qb`. -/
theorem map_mul_left_prod {V : Type*} [MeasurableSpace V] (Qb : Measure ℝ) (Pw : Measure V)
    [SFinite Pw] (s : ℝ) :
    (Qb.map fun b => s * b).prod Pw = (Qb.prod Pw).map fun z : ℝ × V => (s * z.1, z.2) := by
  have h : (fun z : ℝ × V => (s * z.1, z.2)) = Prod.map (fun b : ℝ => s * b) id := rfl
  have hm : Measurable fun b : ℝ => s * b := by fun_prop
  rw [h, ← Measure.map_prod_map Qb Pw hm measurable_id, Measure.map_id]

/-- The condition `E (-b) ^ (n + 1) ≥ 0` is stable under scaling `b` by a nonnegative factor. -/
private theorem integral_neg_pow_map_mul_nonneg {Qb : Measure ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hb : ∀ n : ℕ, 0 ≤ ∫ b, (-b) ^ (n + 1) ∂Qb) (n : ℕ) :
    0 ≤ ∫ b, (-b) ^ (n + 1) ∂Qb.map fun b => s * b := by
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp_rw [← mul_neg, mul_pow, integral_const_mul]
  exact mul_nonneg (pow_nonneg hs _) (hb n)

/-- If `|b X| ≤ 1`, then `|s b X| < 1` for `0 < s < 1`, and `log (1 - |s b X|)` is integrable. -/
private theorem ae_abs_mul_lt_one_and_integrable_log_map_mul {V : Type*} [MeasurableSpace V]
    {Qb : Measure ℝ} [IsFiniteMeasure Qb] {Pw : Measure V} [IsFiniteMeasure Pw] {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) {X : V → ℝ} (hX : Measurable X)
    (hle : ∀ᵐ z ∂Qb.prod Pw, |z.1 * X z.2| ≤ 1) :
    (∀ᵐ z ∂(Qb.map fun b => s * b).prod Pw, |z.1 * X z.2| < 1) ∧
      Integrable (fun z : ℝ × V => log (1 - |z.1 * X z.2|)) ((Qb.map fun b => s * b).prod Pw) := by
  have hT : Measurable fun z : ℝ × V => (s * z.1, z.2) := by fun_prop
  have hgm : Measurable fun z : ℝ × V => log (1 - |z.1 * X z.2|) :=
    Real.measurable_log.comp (measurable_const.sub (by fun_prop :
      Measurable fun z : ℝ × V => |z.1 * X z.2|))
  have hls : ∀ᵐ z ∂Qb.prod Pw, |s * z.1 * X z.2| ≤ s := hle.mono fun z hz => by
    rw [mul_assoc, abs_mul, abs_of_pos hs.1]
    exact mul_le_of_le_one_right hs.1.le hz
  rw [map_mul_left_prod]
  refine ⟨(ae_map_iff hT.aemeasurable (measurableSet_lt (by fun_prop) measurable_const)).2
    (hls.mono fun z hz => hz.trans_lt hs.2),
    (integrable_map_measure hgm.aestronglyMeasurable hT.aemeasurable).2
      ((integrable_const |log (1 - s)|).mono' (hgm.comp hT).aestronglyMeasurable
        (hls.mono fun z hz => ?_))⟩
  have h2 : 0 < 1 - s := sub_pos.2 hs.2
  exact abs_le_abs_of_nonpos
    (Real.log_nonpos (by linarith) (sub_le_self _ (abs_nonneg (s * z.1 * X z.2))))
    (Real.log_le_log h2 (by linarith))

/-- The expected logarithm of `1 + b X` under the law of `s b`. -/
private theorem integral_log_one_add_mul_map_mul {V : Type*} [MeasurableSpace V] (Qb : Measure ℝ)
    (Pw : Measure V) [SFinite Pw] (s : ℝ) {X : V → ℝ} (hX : Measurable X) :
    ∫ z : ℝ × V, log (1 + z.1 * X z.2) ∂(Qb.map fun b => s * b).prod Pw =
      ∫ z : ℝ × V, log (1 + s * (z.1 * X z.2)) ∂Qb.prod Pw := by
  have hgm : Measurable fun z : ℝ × V => log (1 + z.1 * X z.2) :=
    Real.measurable_log.comp (measurable_const.add (by fun_prop :
      Measurable fun z : ℝ × V => z.1 * X z.2))
  rw [map_mul_left_prod, integral_map (by fun_prop) hgm.aestronglyMeasurable]
  simp only [mul_assoc]

/-- **Lemma 6.5.5 without the strict inequality.** The hypotheses of
`expected_log_product_average_combination_nonpos` with `|b X| < 1` and the integrability of
`log (1 - |b X|)` replaced, for the three expansion variables `X`, by `|b X| ≤ 1`, `1 + b X > 0` and
the integrability of `log (1 + b X)`. -/
theorem expected_log_product_average_combination_nonpos_of_abs_le_one (Qb : Measure ℝ)
    [IsProbabilityMeasure Qb] (Q : Measure W) [IsProbabilityMeasure Q] (f : W → S → ℝ)
    (m : W → ℝ) (μ : (ι → S) → ℝ) (j₀ : J) (hμ0 : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (hf : ∀ (k : ℕ) (s : Fin k → S), Integrable (fun w => ∏ l, f w (s l)) Q)
    (hm : ∀ k : ℕ, Integrable (fun w => m w ^ k) Q)
    (hsign : ((∀ w s, 0 ≤ f w s) ∧ ∀ w, 0 ≤ m w) ∨ Even (card J))
    (hfm : ∀ s, Measurable fun w => f w s) (hmm : Measurable m)
    (hb : ∀ n : ℕ, 0 ≤ ∫ b, (-b) ^ (n + 1) ∂Qb)
    (hX1 : ∀ i : J → ι,
      (∀ᵐ z ∂Qb.prod (Measure.pi fun _ : J => Q),
        |z.1 * ∑ σ, μ σ * ∏ j, f (z.2 j) (σ (i j))| ≤ 1 ∧
          0 < 1 + z.1 * ∑ σ, μ σ * ∏ j, f (z.2 j) (σ (i j))) ∧
      Integrable (fun z : ℝ × (J → W) =>
        log (1 + z.1 * ∑ σ, μ σ * ∏ j, f (z.2 j) (σ (i j))))
        (Qb.prod (Measure.pi fun _ : J => Q)))
    (hX2 : ∀ x : ι,
      (∀ᵐ z ∂Qb.prod (Measure.pi fun _ : J => Q),
        |z.1 * ((∑ σ, μ σ * f (z.2 j₀) (σ x)) * ∏ j ∈ univ.erase j₀, m (z.2 j))| ≤ 1 ∧
          0 < 1 + z.1 * ((∑ σ, μ σ * f (z.2 j₀) (σ x)) * ∏ j ∈ univ.erase j₀, m (z.2 j))) ∧
      Integrable (fun z : ℝ × (J → W) =>
        log (1 + z.1 * ((∑ σ, μ σ * f (z.2 j₀) (σ x)) * ∏ j ∈ univ.erase j₀, m (z.2 j))))
        (Qb.prod (Measure.pi fun _ : J => Q)))
    (hX3 : (∀ᵐ z ∂Qb.prod (Measure.pi fun _ : J => Q),
        |z.1 * ∏ j, m (z.2 j)| ≤ 1 ∧ 0 < 1 + z.1 * ∏ j, m (z.2 j)) ∧
      Integrable (fun z : ℝ × (J → W) => log (1 + z.1 * ∏ j, m (z.2 j)))
        (Qb.prod (Measure.pi fun _ : J => Q))) :
    ((card ι : ℝ)⁻¹) ^ card J * ∑ i : J → ι, ∫ z : ℝ × (J → W),
        log (1 + z.1 * ∑ σ, μ σ * ∏ j, f (z.2 j) (σ (i j)))
          ∂Qb.prod (Measure.pi fun _ : J => Q) -
      card J * ((card ι : ℝ)⁻¹ * ∑ x : ι, ∫ z : ℝ × (J → W),
        log (1 + z.1 * ((∑ σ, μ σ * f (z.2 j₀) (σ x)) * ∏ j ∈ univ.erase j₀, m (z.2 j)))
          ∂Qb.prod (Measure.pi fun _ : J => Q)) +
      ((card J : ℝ) - 1) * ∫ z : ℝ × (J → W), log (1 + z.1 * ∏ j, m (z.2 j))
        ∂Qb.prod (Measure.pi fun _ : J => Q) ≤ 0 := by
  set Pw : Measure (J → W) := Measure.pi fun _ : J => Q with hPw
  have hm1 := fun i : J → ι => measurable_sum_mul_prod (ι := ι) μ hfm i
  have hm2 := fun x : ι => measurable_sum_mul_mul_prod_erase μ hfm hmm j₀ x
  have hm3 : Measurable fun w : J → W => ∏ j, m (w j) :=
    Finset.measurable_prod _ fun j _ => hmm.comp (measurable_pi_apply j)
  -- the Abel limits
  have T1 := fun i => tendsto_integral_log_one_add_mul (measurable_fst.mul ((hm1 i).comp
    measurable_snd)) ((hX1 i).1.mono fun z hz => hz.1) ((hX1 i).1.mono fun z hz => hz.2) (hX1 i).2
  have T2 := fun x => tendsto_integral_log_one_add_mul (measurable_fst.mul ((hm2 x).comp
    measurable_snd)) ((hX2 x).1.mono fun z hz => hz.1) ((hX2 x).1.mono fun z hz => hz.2) (hX2 x).2
  have T3 := tendsto_integral_log_one_add_mul (measurable_fst.mul (hm3.comp measurable_snd))
    (hX3.1.mono fun z hz => hz.1) (hX3.1.mono fun z hz => hz.2) hX3.2
  have hlim := (((tendsto_finsetSum (univ : Finset (J → ι)) fun i _ => T1 i).const_mul
    (((card ι : ℝ)⁻¹) ^ card J)).sub
    (((tendsto_finsetSum (univ : Finset ι) fun x _ => T2 x).const_mul ((card ι : ℝ)⁻¹)).const_mul
      (card J : ℝ))).add (T3.const_mul ((card J : ℝ) - 1))
  refine le_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))
    fun s hs => ?_)
  -- for `0 < s < 1` apply the strict version to the law of `s b`
  have hsm : Measurable fun b : ℝ => s * b := by fun_prop
  have : IsProbabilityMeasure (Qb.map fun b => s * b) :=
    ⟨by rw [Measure.map_apply hsm MeasurableSet.univ]; simp⟩
  have hmain := expected_log_product_average_combination_nonpos (Qb.map fun b => s * b) Q f m μ
    j₀ hμ0 hμ1 hf hm hsign hfm hmm
    (integral_neg_pow_map_mul_nonneg hs.1.le hb)
    (fun i => ae_abs_mul_lt_one_and_integrable_log_map_mul hs (hm1 i)
      ((hX1 i).1.mono fun z hz => hz.1))
    (fun x => ae_abs_mul_lt_one_and_integrable_log_map_mul hs (hm2 x)
      ((hX2 x).1.mono fun z hz => hz.1))
    (ae_abs_mul_lt_one_and_integrable_log_map_mul hs hm3 (hX3.1.mono fun z hz => hz.1))
  have c1 := fun i => integral_log_one_add_mul_map_mul Qb Pw s (hm1 i)
  have c2 := fun x => integral_log_one_add_mul_map_mul Qb Pw s (hm2 x)
  have c3 := integral_log_one_add_mul_map_mul Qb Pw s hm3
  rw [← hPw] at hmain
  simp only [c1, c2, c3] at hmain
  exact hmain

end MeasureTheory

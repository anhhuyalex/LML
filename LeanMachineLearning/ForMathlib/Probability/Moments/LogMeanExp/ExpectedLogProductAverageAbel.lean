/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.ExpectedLogProductAverage
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogOneAddScaling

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
  have hcoord : ∀ (j : J) (s : S), Measurable fun w : J → W => f (w j) s := fun j s =>
    (hfm s).comp (measurable_pi_apply j)
  have hmc : ∀ j : J, Measurable fun w : J → W => m (w j) := fun j =>
    hmm.comp (measurable_pi_apply j)
  have hm1 : ∀ i : J → ι, Measurable fun w : J → W => ∑ σ, μ σ * ∏ j, f (w j) (σ (i j)) :=
    fun i => Finset.measurable_sum _ fun σ _ =>
      (Finset.measurable_prod _ fun j _ => hcoord j _).const_mul _
  have hm2 : ∀ x : ι, Measurable fun w : J → W =>
      (∑ σ, μ σ * f (w j₀) (σ x)) * ∏ j ∈ univ.erase j₀, m (w j) := fun x =>
    (Finset.measurable_sum _ fun σ _ => (hcoord j₀ _).const_mul _).mul
      (Finset.measurable_prod _ fun j _ => hmc j)
  have hm3 : Measurable fun w : J → W => ∏ j, m (w j) :=
    Finset.measurable_prod _ fun j _ => hmc j
  -- the Abel limits
  have T1 := fun i : J → ι => tendsto_integral_log_one_add_mul
    (μ := Qb.prod Pw) (X := fun z : ℝ × (J → W) => z.1 * ∑ σ, μ σ * ∏ j, f (z.2 j) (σ (i j)))
    (measurable_fst.mul ((hm1 i).comp measurable_snd))
    ((hX1 i).1.mono fun z hz => hz.1) ((hX1 i).1.mono fun z hz => hz.2) (hX1 i).2
  have T2 := fun x : ι => tendsto_integral_log_one_add_mul
    (μ := Qb.prod Pw) (X := fun z : ℝ × (J → W) =>
      z.1 * ((∑ σ, μ σ * f (z.2 j₀) (σ x)) * ∏ j ∈ univ.erase j₀, m (z.2 j)))
    (measurable_fst.mul ((hm2 x).comp measurable_snd))
    ((hX2 x).1.mono fun z hz => hz.1) ((hX2 x).1.mono fun z hz => hz.2) (hX2 x).2
  have T3 := tendsto_integral_log_one_add_mul
    (μ := Qb.prod Pw) (X := fun z : ℝ × (J → W) => z.1 * ∏ j, m (z.2 j))
    (measurable_fst.mul (hm3.comp measurable_snd))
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
  have hbs : ∀ n : ℕ, 0 ≤ ∫ b, (-b) ^ (n + 1) ∂Qb.map fun b => s * b := fun n => by
    rw [integral_map hsm.aemeasurable (by fun_prop)]
    have : ∀ b : ℝ, (-(s * b)) ^ (n + 1) = s ^ (n + 1) * (-b) ^ (n + 1) := fun b => by
      rw [← mul_pow, mul_neg]
    simp_rw [this, integral_const_mul]
    exact mul_nonneg (pow_nonneg hs.1.le _) (hb n)
  have hT : Measurable fun z : ℝ × (J → W) => (s * z.1, z.2) := by fun_prop
  have hXs : ∀ X : (J → W) → ℝ, Measurable X →
      (∀ᵐ z ∂Qb.prod Pw, |z.1 * X z.2| ≤ 1) →
      (∀ᵐ z ∂(Qb.map fun b => s * b).prod Pw, |z.1 * X z.2| < 1) ∧
        Integrable (fun z : ℝ × (J → W) => log (1 - |z.1 * X z.2|))
          ((Qb.map fun b => s * b).prod Pw) := fun X hX hle => by
    have hlt : ∀ᵐ z ∂Qb.prod Pw, |s * z.1 * X z.2| < 1 := hle.mono fun z hz => by
      have : |s * z.1 * X z.2| = s * |z.1 * X z.2| := by
        rw [mul_assoc, abs_mul, abs_of_pos hs.1]
      rw [this]
      have := mul_le_mul_of_nonneg_left hz hs.1.le
      linarith [hs.2]
    have hgm : Measurable fun z : ℝ × (J → W) => log (1 - |z.1 * X z.2|) :=
      Real.measurable_log.comp (measurable_const.sub (by fun_prop :
        Measurable fun z : ℝ × (J → W) => |z.1 * X z.2|))
    have hbd : ∀ᵐ z ∂Qb.prod Pw,
        ‖log (1 - |(s * z.1, z.2).1 * X (s * z.1, z.2).2|)‖ ≤ |log (1 - s)| := by
      filter_upwards [hle] with z hz
      have habs : |(s * z.1, z.2).1 * X (s * z.1, z.2).2| = s * |z.1 * X z.2| := by
        change |s * z.1 * X z.2| = _
        rw [mul_assoc, abs_mul, abs_of_pos hs.1]
      have h0 : |(s * z.1, z.2).1 * X (s * z.1, z.2).2| ≤ s := by
        rw [habs]; nlinarith [abs_nonneg (z.1 * X z.2), hs.1]
      have h1 : 1 - |(s * z.1, z.2).1 * X (s * z.1, z.2).2| ≤ 1 := by
        linarith [abs_nonneg ((s * z.1, z.2).1 * X (s * z.1, z.2).2)]
      have h2 : 0 < 1 - s := by linarith [hs.2]
      have h3 : log (1 - s) ≤ log (1 - |(s * z.1, z.2).1 * X (s * z.1, z.2).2|) :=
        Real.log_le_log h2 (by linarith)
      have h4 : log (1 - |(s * z.1, z.2).1 * X (s * z.1, z.2).2|) ≤ 0 :=
        Real.log_nonpos (by linarith) h1
      have h5 : log (1 - s) ≤ 0 := Real.log_nonpos h2.le (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonpos h4, abs_of_nonpos h5]
      linarith
    rw [map_mul_left_prod]
    refine ⟨(ae_map_iff hT.aemeasurable (measurableSet_lt (by fun_prop) measurable_const)).2 hlt,
      (integrable_map_measure hgm.aestronglyMeasurable hT.aemeasurable).2 ?_⟩
    exact Integrable.mono' (integrable_const |log (1 - s)|)
      (hgm.comp hT).aestronglyMeasurable hbd
  have hconv : ∀ X : (J → W) → ℝ, Measurable X →
      ∫ z : ℝ × (J → W), log (1 + z.1 * X z.2) ∂(Qb.map fun b => s * b).prod Pw =
        ∫ z : ℝ × (J → W), log (1 + s * (z.1 * X z.2)) ∂Qb.prod Pw := fun X hX => by
    have hgm : Measurable fun z : ℝ × (J → W) => log (1 + z.1 * X z.2) :=
      Real.measurable_log.comp (measurable_const.add (by fun_prop :
        Measurable fun z : ℝ × (J → W) => z.1 * X z.2))
    rw [map_mul_left_prod, integral_map hT.aemeasurable hgm.aestronglyMeasurable]
    simp only [mul_assoc]
  have hmain := expected_log_product_average_combination_nonpos (Qb.map fun b => s * b) Q f m μ
    j₀ hμ0 hμ1 hf hm hsign hfm hmm hbs
    (fun i => hXs _ (hm1 i) ((hX1 i).1.mono fun z hz => hz.1))
    (fun x => hXs _ (hm2 x) ((hX2 x).1.mono fun z hz => hz.1))
    (hXs _ hm3 (hX3.1.mono fun z hz => hz.1))
  have c1 : ∀ i : J → ι, ∫ z : ℝ × (J → W),
      log (1 + z.1 * ∑ σ, μ σ * ∏ j, f (z.2 j) (σ (i j))) ∂(Qb.map fun b => s * b).prod Pw =
        ∫ z : ℝ × (J → W), log (1 + s * (z.1 * ∑ σ, μ σ * ∏ j, f (z.2 j) (σ (i j)))) ∂Qb.prod Pw :=
    fun i => hconv (fun w => ∑ σ, μ σ * ∏ j, f (w j) (σ (i j))) (hm1 i)
  have c2 : ∀ x : ι, ∫ z : ℝ × (J → W),
      log (1 + z.1 * ((∑ σ, μ σ * f (z.2 j₀) (σ x)) * ∏ j ∈ univ.erase j₀, m (z.2 j)))
        ∂(Qb.map fun b => s * b).prod Pw =
      ∫ z : ℝ × (J → W),
        log (1 + s * (z.1 * ((∑ σ, μ σ * f (z.2 j₀) (σ x)) * ∏ j ∈ univ.erase j₀, m (z.2 j))))
          ∂Qb.prod Pw :=
    fun x => hconv (fun w => (∑ σ, μ σ * f (w j₀) (σ x)) * ∏ j ∈ univ.erase j₀, m (w j)) (hm2 x)
  rw [← hPw] at hmain
  rw [hconv _ hm3] at hmain
  simp only [c1, c2] at hmain
  exact hmain

end MeasureTheory

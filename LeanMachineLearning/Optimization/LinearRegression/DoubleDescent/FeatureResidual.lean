/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.DoubleDescentLimits

/-!
# Ridgeless regression on an arbitrary random feature distribution

Least squares on the features `X S`, with `X` Gaussian of `m` samples and `S` an independent
`n₀ × n` matrix of full column rank with **any** law. With `n → ∞`, `n / m → δ < 1`, and the squared
distance from the teacher `θ` to the column space of `S` converging in probability to `a`, the risk
converges in probability to `a / (1 - δ) + σ² δ / (1 - δ)`: the unexplained part of the teacher acts
as extra noise. Only that geometric quantity depends on the features.

## Main results

* `LinearRegression.DoubleDescent.tendsto_measure_risk_deviation_of_residual`
-/

public section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal Topology

namespace LinearRegression.DoubleDescent

local notation "γ[" a ", " b "]" => Measure.pi fun _ : Fin a => Measure.pi fun _ : Fin b =>
  gaussianReal 0 1

/-- The squared distance from `θ` to the column space of `S`. -/
local notation "resid[" θ ", " S "]" =>
  ((1 - gramProjector (Matrix.of S)) *ᵥ θ) ⬝ᵥ ((1 - gramProjector (Matrix.of S)) *ᵥ θ)

/-- The bias of least squares on the features `X S`. -/
local notation "bias[" θ ", " X ", " S "]" =>
  ((Matrix.of S * (((Matrix.of X * Matrix.of S)ᵀ * (Matrix.of X * Matrix.of S))⁻¹ *
      (Matrix.of X * Matrix.of S)ᵀ)) * Matrix.of X - 1) *ᵥ θ ⬝ᵥ
    ((Matrix.of S * (((Matrix.of X * Matrix.of S)ᵀ * (Matrix.of X * Matrix.of S))⁻¹ *
      (Matrix.of X * Matrix.of S)ᵀ)) * Matrix.of X - 1) *ᵥ θ

/-- The bias leaves its sandwich around `resid (1 + n / (m - n + 1))` only if the residual leaves
its limit or the fit error leaves its mean. -/
private lemma measure_bias_sandwich_le {m n n₀ : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    (θ : Fin n₀ → ℝ) (μS : Measure (Fin n₀ → Fin n → ℝ)) [IsProbabilityMeasure μS]
    (hS : ∀ᵐ S ∂μS, IsUnit ((Matrix.of S)ᵀ * Matrix.of S).det) {a η : ℝ} (hη : 0 < η)
    (hη1 : η < 1) (Rb : (Fin m → Fin n₀ → ℝ) × (Fin n₀ → Fin n → ℝ) → ℝ)
    (hRb : ∀ x, Rb x = bias[θ, x.1, x.2]) :
    (γ[m, n₀].prod μS)
        {x | ¬ ((a - η) * (1 + (n : ℝ) * (1 - η) / (((m - n + 1 : ℕ) : ℝ) * (1 + η))) ≤ Rb x ∧
            Rb x ≤
            (a + η) * (1 + (n : ℝ) * (1 + η) / (((m - n + 1 : ℕ) : ℝ) * (1 - η))))} ≤
      μS {S | η ≤ |resid[θ, S] - a|} +
        (ENNReal.ofReal (60 / (η ^ 4 * ((m - n + 1 : ℕ) : ℝ) ^ 2)) +
          ENNReal.ofReal (60 / (η ^ 4 * (n : ℝ) ^ 2))) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have e : m - (q + 1) + 1 = m - q := by omega
  rw [e]
  have h1η : 0 < 1 - η := by linarith
  have hs2 : Measurable fun S : Fin n₀ → Fin (q + 1) → ℝ => resid[θ, S] := by
    have := (measurable_resid (n₀ := n₀) (n := q + 1)).comp
      (measurable_id.prodMk (measurable_const (a := θ)))
    exact this
  have hb : Measurable fun z : (Fin n₀ → Fin (q + 1) → ℝ) × (Fin m → Fin n₀ → ℝ) =>
      Rb z.swap := by
    rw [funext hRb]; exact (measurable_featureBias θ).comp measurable_swap
  have hsec : ∀ᵐ S ∂μS, γ[m, n₀] {X | ¬ (resid[θ, S] *
      (1 + ((q + 1 : ℕ) : ℝ) * (1 - η) / (((m - q : ℕ) : ℝ) * (1 + η))) ≤ Rb (X, S) ∧
        Rb (X, S) ≤ resid[θ, S] *
          (1 + ((q + 1 : ℕ) : ℝ) * (1 + η) / (((m - q : ℕ) : ℝ) * (1 - η))))} ≤
      ENNReal.ofReal (60 / (η ^ 4 * ((m - q : ℕ) : ℝ) ^ 2)) +
        ENNReal.ofReal (60 / (η ^ 4 * ((q + 1 : ℕ) : ℝ) ^ 2)) := by
    filter_upwards [hS] with S hSS
    exact measure_featureBias_deviation_le hnm (Matrix.of S) hSS θ (fun X => Rb (X, S))
      (fun X => hRb (X, S)) hη hη1
  exact (measure_prod_swap_le _ _ _).trans (measure_prod_sandwich_le μS γ[m, n₀] hs2 hb (a := a)
    (by positivity : 0 ≤ ((q + 1 : ℕ) : ℝ) * (1 - η) / (((m - q : ℕ) : ℝ) * (1 + η)))
    (by positivity : 0 ≤ ((q + 1 : ℕ) : ℝ) * (1 + η) / (((m - q : ℕ) : ℝ) * (1 - η))) hsec)

/-- **The bias converges** to `a / (1 - δ)` when the residual converges to `a`. -/
private lemma tendsto_measure_bias_deviation_of_residual {mm nn n0 : ℕ → ℕ} {δ a : ℝ}
    (hδ1 : δ < 1) (hn : ∀ k, 0 < nn k) (hnm : ∀ k, nn k ≤ mm k) (hnn : Tendsto nn atTop atTop)
    (hδ : Tendsto (fun k => (nn k : ℝ) / (mm k : ℝ)) atTop (𝓝 δ))
    (θ : ∀ k, Fin (n0 k) → ℝ) (μS : ∀ k, Measure (Fin (n0 k) → Fin (nn k) → ℝ))
    [∀ k, IsProbabilityMeasure (μS k)]
    (hS : ∀ k, ∀ᵐ S ∂μS k, IsUnit ((Matrix.of S)ᵀ * Matrix.of S).det)
    (hres : ∀ ε, 0 < ε → Tendsto (fun k => μS k {S | ε ≤ |resid[θ k, S] - a|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (γ[mm k, n0 k].prod (μS k))
      {x | ε ≤ |bias[θ k, x.1, x.2] - a / (1 - δ)|}) atTop (𝓝 0) := by
  obtain ⟨Rb, hRb⟩ : ∃ Rb : ∀ k, (Fin (mm k) → Fin (n0 k) → ℝ) ×
      (Fin (n0 k) → Fin (nn k) → ℝ) → ℝ, ∀ k x, Rb k x = bias[θ k, x.1, x.2] :=
    ⟨fun k x => _, fun _ _ => rfl⟩
  simp only [← hRb]
  have hmm : Tendsto mm atTop atTop := tendsto_atTop_mono hnm hnn
  have hone : Tendsto (fun k => (mm k : ℝ) / (mm k : ℝ)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun k => (div_self ?_).symm
    exact_mod_cast ((hn k).trans_le (hnm k)).ne'
  obtain ⟨hνtop, hnν, -⟩ := tendsto_feature_ratios hδ1 one_pos hn hnm hmm hδ hone
  have hδ1' : 1 - δ ≠ 0 := by linarith
  have hL : a / (1 - δ) = a * (1 + δ / (1 - δ)) := by field_simp; ring
  obtain ⟨t, ht0, ht1, hlow, hhigh⟩ := exists_tolerance_sandwich hL hε
  have hc (u v : ℝ) (hv : v ≠ 0) : Tendsto (fun k =>
      (nn k : ℝ) * u / (((mm k - nn k + 1 : ℕ) : ℝ) * v)) atTop (𝓝 (δ / (1 - δ) * (u / v))) := by
    refine (hnν.mul_const (u / v)).congr fun k => ?_
    have : (0 : ℝ) < ((mm k - nn k + 1 : ℕ) : ℝ) := by positivity
    field_simp
  have hlowk := ((tendsto_const_nhds (x := a - t)).mul (tendsto_const_nhds.add
    (hc (1 - t) (1 + t) (by positivity)))).eventually (lt_mem_nhds hlow)
  have hhighk := ((tendsto_const_nhds (x := a + t)).mul (tendsto_const_nhds.add
    (hc (1 + t) (1 - t) (by linarith : (1 - t) ≠ 0)))).eventually (gt_mem_nhds hhigh)
  have hbound : Tendsto (fun k => μS k {S | t ≤ |resid[θ k, S] - a|} +
      (ENNReal.ofReal (60 / (t ^ 4 * ((mm k - nn k + 1 : ℕ) : ℝ) ^ 2)) +
        ENNReal.ofReal (60 / (t ^ 4 * (nn k : ℝ) ^ 2)))) atTop (𝓝 0) := by
    have := (hres t ht0).add ((ENNReal.tendsto_ofReal_div_mul_sq hνtop 60 (t ^ 4)).add
      (ENNReal.tendsto_ofReal_div_mul_sq (tendsto_natCast_atTop_atTop.comp hnn) 60 (t ^ 4)))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hlowk, hhighk] with k hk1 hk2
  refine le_trans (measure_mono fun x hx => ?_)
    (measure_bias_sandwich_le (hn k) (hnm k) (θ k) (μS k) (hS k) (a := a) ht0 ht1 (Rb k) (hRb k))
  simp only [Set.mem_ofPred_eq] at hx ⊢
  intro ⟨h1, h2⟩
  have : |Rb k x - a / (1 - δ)| < ε := by
    rw [abs_lt]; constructor <;> linarith
  exact absurd hx (not_le.2 this)

/-- The variance trace of least squares on `X S` has the law of `tr (Gᵀ G)⁻¹`, whatever the law of
the features. -/
private lemma measure_variance_le {m n n₀ : ℕ} (μS : Measure (Fin n₀ → Fin n → ℝ))
    [IsProbabilityMeasure μS] (hS : ∀ᵐ S ∂μS, IsUnit ((Matrix.of S)ᵀ * Matrix.of S).det)
    {B : Set ℝ} (hB : MeasurableSet B) :
    (γ[m, n₀].prod μS)
        {x | (((Matrix.of x.1 * Matrix.of x.2)ᵀ * (Matrix.of x.1 * Matrix.of x.2))⁻¹ *
          ((Matrix.of x.2)ᵀ * Matrix.of x.2)).trace ∈ B} ≤
      γ[m, n] {G | ((Matrix.of G)ᵀ * Matrix.of G)⁻¹.trace ∈ B} := by
  set E : Set ((Fin n₀ → Fin n → ℝ) × (Fin m → Fin n₀ → ℝ)) :=
    {z | (((Matrix.of z.2 * Matrix.of z.1)ᵀ * (Matrix.of z.2 * Matrix.of z.1))⁻¹ *
      ((Matrix.of z.1)ᵀ * Matrix.of z.1)).trace ∈ B} with hE
  have hmE : MeasurableSet E := by
    have hm : Measurable fun z : (Fin n₀ → Fin n → ℝ) × (Fin m → Fin n₀ → ℝ) =>
        (((Matrix.of z.2 * Matrix.of z.1)ᵀ * (Matrix.of z.2 * Matrix.of z.1))⁻¹ *
          ((Matrix.of z.1)ᵀ * Matrix.of z.1)).trace :=
      Measurable.matrix_trace (by fun_prop)
    exact hm hB
  refine le_trans (measure_prod_swap_le γ[m, n₀] μS E) ?_
  refine measure_prod_le_of_ae_section_le μS γ[m, n₀] hmE ?_
  filter_upwards [hS] with S hSS
  exact (measure_trace_inv_gram_mul_gram_mem (Matrix.of S) hSS hB).le

/-- **Ridgeless regression on random features of any law.** With `n → ∞`, `n / m → δ < 1` and the
squared distance from `θ` to the column space of the features converging in probability to `a`, the
risk converges in probability to `a / (1 - δ) + σ² δ / (1 - δ)`. -/
theorem tendsto_measure_risk_deviation_of_residual {mm nn n0 : ℕ → ℕ} {δ a : ℝ} (σ_sq : ℝ)
    (hδ1 : δ < 1) (hn : ∀ k, 0 < nn k) (hnm : ∀ k, nn k ≤ mm k) (hnn0 : ∀ k, nn k ≤ n0 k)
    (hnn : Tendsto nn atTop atTop)
    (hδ : Tendsto (fun k => (nn k : ℝ) / (mm k : ℝ)) atTop (𝓝 δ))
    (θ : ∀ k, Fin (n0 k) → ℝ) (μS : ∀ k, Measure (Fin (n0 k) → Fin (nn k) → ℝ))
    [∀ k, IsProbabilityMeasure (μS k)]
    (hS : ∀ k, ∀ᵐ S ∂μS k, IsUnit ((Matrix.of S)ᵀ * Matrix.of S).det)
    (hres : ∀ ε, 0 < ε → Tendsto (fun k => μS k {S | ε ≤ |resid[θ k, S] - a|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (γ[mm k, n0 k].prod (μS k))
      {x | ε ≤ |conditionalRisk σ_sq (θ k) (Matrix.of x.1) (Matrix.of x.2) -
        (a / (1 - δ) + σ_sq * (δ / (1 - δ)))|}) atTop (𝓝 0) := by
  have hmm : Tendsto mm atTop atTop := tendsto_atTop_mono hnm hnn
  obtain ⟨Rb, hRb⟩ : ∃ Rb : ∀ k, (Fin (mm k) → Fin (n0 k) → ℝ) ×
      (Fin (n0 k) → Fin (nn k) → ℝ) → ℝ, ∀ k x, Rb k x = bias[θ k, x.1, x.2] :=
    ⟨fun k x => _, fun _ _ => rfl⟩
  have hbias : ∀ ε, 0 < ε → Tendsto (fun k => (γ[mm k, n0 k].prod (μS k))
      {x | ε ≤ ‖Rb k x - a / (1 - δ)‖}) atTop (𝓝 0) := fun ε hε => by
    simp only [hRb, Real.norm_eq_abs]
    exact tendsto_measure_bias_deviation_of_residual hδ1 hn hnm hnn hδ θ μS hS hres hε
  simp only [← Real.norm_eq_abs, ← smul_eq_mul σ_sq]
  refine tendsto_measure_add_smul_deviation (fun k => γ[mm k, n0 k].prod (μS k))
    (fun k x => conditionalRisk σ_sq (θ k) (Matrix.of x.1) (Matrix.of x.2))
    Rb
    (fun k x => (((Matrix.of x.1 * Matrix.of x.2)ᵀ * (Matrix.of x.1 * Matrix.of x.2))⁻¹ *
      ((Matrix.of x.2)ᵀ * Matrix.of x.2)).trace) σ_sq (a / (1 - δ)) (δ / (1 - δ))
    (fun k x => by
      rw [hRb]
      exact conditionalRisk_of_feature σ_sq (θ k) _ _ (le_min (hnm k) (hnn0 k)))
    hbias
    (fun ε hε => ?_) hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_measure_trace_inv_gram_deviation hδ1 hn hnm hmm hδ hε)
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun k => ?_)
  exact measure_variance_le (μS k) (hS k) (B := {y | ε ≤ |y - δ / (1 - δ)|})
    (measurableSet_le measurable_const (by fun_prop))

end LinearRegression.DoubleDescent

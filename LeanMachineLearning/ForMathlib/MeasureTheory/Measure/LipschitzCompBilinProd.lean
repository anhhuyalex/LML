/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostQuadratic
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lipschitz functions of a product of two independent variables

Let `B : E × F → G` be a continuous bilinear map between normed spaces, for example the product of
two real numbers or an inner product, and let `φ` be `K`-Lipschitz on `G`. Let `X` and `V` be
independent variables with laws `μ` on `E` and `ν` on `F` and with finite first moments. The number
`E φ(B(X, V)) = ∫ φ (B x v) ∂(μ ⊗ ν)` depends continuously on the two laws for the quadratic
transport cost `Δ = transportCost (fun x y => edist x y ^ 2)`.

* `LipschitzWith.integrable_comp_bilin_prod`: `φ (B x v)` is integrable for the product measure.
* `LipschitzWith.integral_comp_bilin`: `v ↦ E φ(B(X, v))` is Lipschitz with constant `K ‖B‖ E‖X‖`.
* `MeasureTheory.ofReal_sq_integral_comp_bilin_prod_sub_le`: the bound
  `2 (K ‖B‖ E‖X'‖)² Δ(ν, ν') + 2 (K ‖B‖ E‖V‖)² Δ(μ, μ')` for
  `(E φ(B(X', V')) - E φ(B(X, V)))²`, where `φ` is real-valued.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H]

namespace LipschitzWith

variable {φ : G → H} {K : ℝ≥0} {μ : Measure E} {ν : Measure F}

omit [NormedSpace ℝ G] in
private lemma norm_le_add_mul_norm (hφ : LipschitzWith K φ) (z : G) : ‖φ z‖ ≤ ‖φ 0‖ + K * ‖z‖ := by
  have h := hφ.norm_sub_le z 0
  rw [sub_zero] at h
  calc ‖φ z‖ = ‖φ 0 + (φ z - φ 0)‖ := by rw [add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl h)

/-- A Lipschitz function of a bilinear expression in two independent integrable variables is
integrable. -/
theorem integrable_comp_bilin_prod (hφ : LipschitzWith K φ) (B : E →L[ℝ] F →L[ℝ] G)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : Integrable (fun x => x) μ)
    (hν : Integrable (fun x => x) ν) :
    Integrable (fun p : E × F => φ (B p.1 p.2)) (μ.prod ν) := by
  refine ((integrable_const ‖φ 0‖).add ((hμ.norm.mul_prod hν.norm).const_mul (K * ‖B‖))).mono'
    ((hφ.continuous.comp B.continuous₂).comp_aestronglyMeasurable
      (hμ.1.comp_fst.prodMk hν.1.comp_snd)) (ae_of_all _ fun p => ?_)
  calc ‖φ (B p.1 p.2)‖ ≤ ‖φ 0‖ + K * (‖B‖ * ‖p.1‖ * ‖p.2‖) :=
        (hφ.norm_le_add_mul_norm _).trans (by gcongr; exact B.le_opNorm₂ _ _)
    _ = ‖φ 0‖ + K * ‖B‖ * (‖p.1‖ * ‖p.2‖) := by ring

omit [MeasurableSpace F] in
/-- A Lipschitz function of a bilinear expression in an integrable variable is integrable. -/
theorem integrable_comp_bilin (hφ : LipschitzWith K φ) (B : E →L[ℝ] F →L[ℝ] G) [IsFiniteMeasure μ]
    (hμ : Integrable (fun x => x) μ) (v : F) : Integrable (fun x => φ (B x v)) μ := by
  refine ((integrable_const ‖φ 0‖).add (hμ.norm.const_mul (K * ‖B‖ * ‖v‖))).mono'
    ((hφ.continuous.comp (B.flip v).continuous).comp_aestronglyMeasurable hμ.1)
    (ae_of_all _ fun x => ?_)
  calc ‖φ (B x v)‖ ≤ ‖φ 0‖ + K * (‖B‖ * ‖x‖ * ‖v‖) :=
        (hφ.norm_le_add_mul_norm _).trans (by gcongr; exact B.le_opNorm₂ _ _)
    _ = ‖φ 0‖ + K * ‖B‖ * ‖v‖ * ‖x‖ := by ring

omit [MeasurableSpace F] in
/-- If `φ` is `K`-Lipschitz, then `v ↦ ∫ φ (B x v) ∂μ` is Lipschitz with constant
`K ‖B‖ ∫ ‖x‖ ∂μ`. -/
theorem integral_comp_bilin [NormedSpace ℝ H] (hφ : LipschitzWith K φ) (B : E →L[ℝ] F →L[ℝ] G)
    [IsFiniteMeasure μ] (hμ : Integrable (fun x => x) μ) :
    LipschitzWith (K * ‖B‖₊ * (∫ x, ‖x‖ ∂μ).toNNReal) fun v => ∫ x, φ (B x v) ∂μ := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  rw [NNReal.coe_mul, NNReal.coe_mul, coe_nnnorm,
    Real.coe_toNNReal _ (integral_nonneg fun _ => norm_nonneg _), dist_eq_norm, dist_eq_norm,
    ← integral_sub (hφ.integrable_comp_bilin B hμ v) (hφ.integrable_comp_bilin B hμ w),
    ← integral_const_mul, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hμ.norm.const_mul _).mul_const _) (ae_of_all _ fun x => ?_)
  calc ‖φ (B x v) - φ (B x w)‖ ≤ K * ‖B x (v - w)‖ := by rw [map_sub]; exact hφ.norm_sub_le _ _
    _ ≤ K * (‖B‖ * ‖x‖ * ‖v - w‖) := by gcongr; exact B.le_opNorm₂ _ _
    _ = K * ‖B‖ * ‖x‖ * ‖v - w‖ := by ring

end LipschitzWith

/-- **Stability of `E φ(B(X, V))` in the two laws.** Let `φ` be real-valued and `K`-Lipschitz, let
`B` be a continuous bilinear map, and let `μ, η` on `E` and `ν, θ` on `F` be probability measures
with finite first moments. Then `(∫ φ (B x v) ∂(η ⊗ θ) - ∫ φ (B x v) ∂(μ ⊗ ν))²` is at most
`2 (K ‖B‖ ∫ ‖x‖ ∂η)² Δ(ν, θ) + 2 (K ‖B‖ ∫ ‖v‖ ∂ν)² Δ(μ, η)`. The proof changes one law at a
time. -/
theorem MeasureTheory.ofReal_sq_integral_comp_bilin_prod_sub_le [BorelSpace E]
    [SecondCountableTopology E] [BorelSpace F] [SecondCountableTopology F] {φ : G → ℝ}
    {K : ℝ≥0} (hφ : LipschitzWith K φ) (B : E →L[ℝ] F →L[ℝ] G) {μ η : Measure E} {ν θ : Measure F}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    [IsProbabilityMeasure θ] (hμ : Integrable (fun x => x) μ) (hν : Integrable (fun x => x) ν)
    (hη : Integrable (fun x => x) η) (hθ : Integrable (fun x => x) θ) :
    ENNReal.ofReal ((∫ p, φ (B p.1 p.2) ∂(η.prod θ) - ∫ p, φ (B p.1 p.2) ∂(μ.prod ν)) ^ 2) ≤
      2 * ((K * ‖B‖₊ * (∫ x, ‖x‖ ∂η).toNNReal : ℝ≥0) : ℝ≥0∞) ^ 2 *
          transportCost (fun x y => edist x y ^ 2) ν θ +
        2 * ((K * ‖B‖₊ * (∫ x, ‖x‖ ∂ν).toNNReal : ℝ≥0) : ℝ≥0∞) ^ 2 *
          transportCost (fun x y => edist x y ^ 2) μ η := by
  have h1 := ofReal_sq_integral_sub_le_transportCost (μ := ν) (ν := θ)
    (hφ.integral_comp_bilin B hη)
    (hφ.integrable_comp_bilin_prod B hη hν).integral_prod_right
    (hφ.integrable_comp_bilin_prod B hη hθ).integral_prod_right
  have hL : LipschitzWith (K * ‖B‖₊ * (∫ x, ‖x‖ ∂ν).toNNReal) fun x => ∫ v, φ (B x v) ∂ν := by
    have h := hφ.integral_comp_bilin B.flip hν
    rwa [show ‖B.flip‖₊ = ‖B‖₊ from NNReal.eq B.opNorm_flip] at h
  have h2 := ofReal_sq_integral_sub_le_transportCost (μ := μ) (ν := η) hL
    (hφ.integrable_comp_bilin_prod B hμ hν).integral_prod_left
    (hφ.integrable_comp_bilin_prod B hη hν).integral_prod_left
  rw [integral_prod_symm _ (hφ.integrable_comp_bilin_prod B hη hθ),
    integral_prod _ (hφ.integrable_comp_bilin_prod B hμ hν)]
  have hswap : ∫ v, ∫ x, φ (B x v) ∂η ∂ν = ∫ x, ∫ v, φ (B x v) ∂ν ∂η := by
    rw [← integral_prod_symm _ (hφ.integrable_comp_bilin_prod B hη hν),
      ← integral_prod _ (hφ.integrable_comp_bilin_prod B hη hν)]
  rw [hswap] at h1
  generalize ∫ w, ∫ x, φ (B x w) ∂η ∂θ = A at *
  generalize ∫ x, ∫ v, φ (B x v) ∂ν ∂η = A' at *
  generalize ∫ x, ∫ v, φ (B x v) ∂ν ∂μ = I at *
  calc ENNReal.ofReal ((A - I) ^ 2)
      ≤ ENNReal.ofReal (2 * (A' - A) ^ 2 + 2 * (I - A') ^ 2) :=
        ENNReal.ofReal_le_ofReal (by linarith [sq_nonneg ((A' - A) - (I - A'))])
    _ = 2 * ENNReal.ofReal ((A' - A) ^ 2) + 2 * ENNReal.ofReal ((I - A') ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    _ ≤ _ := by
        rw [mul_assoc (2 : ℝ≥0∞), mul_assoc (2 : ℝ≥0∞)]
        gcongr

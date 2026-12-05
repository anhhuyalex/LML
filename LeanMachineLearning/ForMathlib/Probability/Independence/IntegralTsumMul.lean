/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Probability.Independence.Integration

/-!
# Series of independent random variables with summable `L²` norms

Let `X p`, `Y q` be square-integrable random variables on a probability space, indexed by a
countable type, with `∑ₚ ‖X p‖_{L²} < ∞` and `∑_q ‖Y q‖_{L²} < ∞`.  Then the series converge
absolutely almost surely and in `L¹`, and, if `X p` is independent of `Y q` for `p ≠ q` and `X p`
is centered, the covariance of the sums is the sum of the diagonal covariances:
`𝔼[(∑ₚ X p)(∑_q Y q)] = ∑ₚ 𝔼[X p Y p]`.  The off-diagonal terms vanish by independence, and the
double series is exchanged with the integral by `MeasureTheory.integral_tsum`, using Hölder's
inequality `∫ |X p Y q| ≤ ‖X p‖₂ ‖Y q‖₂`.

## Main declarations

* `ProbabilityTheory.integrable_tsum_of_tsum_eLpNorm_ne_top`: the sum of a series with summable
  `Lᵖ` norms is integrable.
* `ProbabilityTheory.integral_tsum_mul_tsum_of_indepFun`: the covariance formula.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Countable κ]
variable {E : Type*} [NormedAddCommGroup E]

omit [IsProbabilityMeasure μ] [Countable κ] in
/-- The `L²` norm of a square-integrable function valued in a normed group is at most `C` when
`∫ ‖f‖² ≤ C²`. -/
theorem eLpNorm_two_le_ofReal_of_integral_norm_sq_le {f : Ω → E} {C : ℝ} (hf : MemLp f 2 μ)
    (hC : 0 ≤ C) (h : ∫ ω, ‖f ω‖ ^ 2 ∂μ ≤ C ^ 2) : eLpNorm f 2 μ ≤ ENNReal.ofReal C := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  calc (∫ ω, ‖f ω‖ ^ 2 ∂μ) ^ (2 : ℝ)⁻¹ ≤ (C ^ 2) ^ (2 : ℝ)⁻¹ :=
        Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) h (by norm_num)
    _ = C := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hC]
        norm_num

omit [IsProbabilityMeasure μ] [Countable κ] in
/-- The `L²` norm of a square-integrable function is at most `C` when `∫ f² ≤ C²`. See
`eLpNorm_two_le_ofReal_of_integral_norm_sq_le` for functions valued in a normed group. -/
theorem eLpNorm_two_le_ofReal_of_integral_sq_le {f : Ω → ℝ} {C : ℝ} (hf : MemLp f 2 μ)
    (hC : 0 ≤ C) (h : ∫ ω, f ω ^ 2 ∂μ ≤ C ^ 2) : eLpNorm f 2 μ ≤ ENNReal.ofReal C :=
  eLpNorm_two_le_ofReal_of_integral_norm_sq_le hf hC (by simpa only [Real.norm_eq_abs, sq_abs])

omit [IsProbabilityMeasure μ] in
/-- **A series with summable `L¹` norms converges absolutely almost surely,** for functions
valued in a complete normed group. The measurability hypothesis is not needed. -/
theorem ae_summable_of_tsum_eLpNorm_ne_top [CompleteSpace E] {f : κ → Ω → E}
    (_hf : ∀ n, AEStronglyMeasurable (f n) μ) (h : ∑' n, eLpNorm (f n) 1 μ ≠ ∞) :
    ∀ᵐ ω ∂μ, Summable fun n => f n ω :=
  (summable_norm_of_tsum_eLpNorm_ne_top le_rfl h).mono fun _ hω => hω.of_norm

omit [IsProbabilityMeasure μ] in
/-- **A series with summable `L¹` norms is integrable,** for any measure and functions valued in
a complete normed group. -/
theorem integrable_tsum_of_tsum_eLpNorm_one_ne_top [CompleteSpace E] {f : κ → Ω → E}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (h : ∑' n, eLpNorm (f n) 1 μ ≠ ∞) :
    Integrable (fun ω => ∑' n, f n ω) μ := by
  refine ⟨?_, ?_⟩
  · refine aestronglyMeasurable_of_tendsto_ae (u := Filter.atTop)
      (f := fun (s : Finset κ) ω => ∑ n ∈ s, f n ω)
      (fun s => Finset.aestronglyMeasurable_fun_sum _ fun n _ => hf n) ?_
    filter_upwards [ae_summable_of_tsum_eLpNorm_ne_top hf h] with ω hω using hω.hasSum
  calc ∫⁻ ω, ‖∑' n, f n ω‖ₑ ∂μ ≤ ∫⁻ ω, ∑' n, ‖f n ω‖ₑ ∂μ :=
        lintegral_mono fun ω => enorm_tsum_le_tsum_enorm
    _ = ∑' n, eLpNorm (f n) 1 μ := by
        rw [lintegral_tsum fun n => (hf n).enorm]
        simp only [eLpNorm_one_eq_lintegral_enorm (hf _)]
    _ < ∞ := h.lt_top

/-- **A series with summable `Lᵖ` norms is integrable** (`p ≥ 1`, probability space), for
functions valued in a complete normed group. -/
theorem integrable_tsum_of_tsum_eLpNorm_ne_top [CompleteSpace E] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : κ → Ω → E}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (h : ∑' n, eLpNorm (f n) p μ ≠ ∞) :
    Integrable (fun ω => ∑' n, f n ω) μ :=
  integrable_tsum_of_tsum_eLpNorm_one_ne_top hf (ne_top_of_le_ne_top h
    (tsum_le_tsum fun _ => eLpNorm_le_eLpNorm_of_exponent_le hp))

omit [IsProbabilityMeasure μ] in
/-- **Covariance of two series of independent random variables.** If `∑ₚ ‖X p‖_{L²}` and
`∑_q ‖Y q‖_{L²}` are finite, `X p` is centered and independent of `Y q` for `p ≠ q`, then
`𝔼[(∑ₚ X p)(∑_q Y q)] = ∑ₚ 𝔼[X p Y p]`. The random variables may take values in any `RCLike`
field. -/
theorem integral_tsum_mul_tsum_of_indepFun {𝕜 : Type*} [RCLike 𝕜] {X Y : κ → Ω → 𝕜}
    (hX : ∀ p, MemLp (X p) 2 μ)
    (hY : ∀ p, MemLp (Y p) 2 μ) (hXs : ∑' p, eLpNorm (X p) 2 μ ≠ ∞)
    (hYs : ∑' p, eLpNorm (Y p) 2 μ ≠ ∞) (hind : ∀ p q, p ≠ q → IndepFun (X p) (Y q) μ)
    (hX0 : ∀ p, ∫ ω, X p ω ∂μ = 0) :
    ∫ ω, (∑' p, X p ω) * (∑' q, Y q ω) ∂μ = ∑' p, ∫ ω, X p ω * Y p ω ∂μ := by
  have hXn := summable_norm_of_tsum_eLpNorm_ne_top one_le_two hXs
  have hYn := summable_norm_of_tsum_eLpNorm_ne_top one_le_two hYs
  have hmeas : ∀ z : κ × κ, AEStronglyMeasurable (fun ω => X z.1 ω * Y z.2 ω) μ := fun z =>
    (hX z.1).aestronglyMeasurable.mul (hY z.2).aestronglyMeasurable
  have hbound : ∑' z : κ × κ, ∫⁻ ω, ‖X z.1 ω * Y z.2 ω‖ₑ ∂μ ≠ ∞ := by
    have h1 : ∀ z : κ × κ, ∫⁻ ω, ‖X z.1 ω * Y z.2 ω‖ₑ ∂μ ≤
        eLpNorm (X z.1) 2 μ * eLpNorm (Y z.2) 2 μ := fun z => by
      rw [← eLpNorm_one_eq_lintegral_enorm (hmeas z)]
      simpa only [ENNReal.coe_one, one_mul] using
        eLpNorm_le_eLpNorm_mul_eLpNorm (μ := μ) (p := 2) (q := 2) (r := 1)
          (fun x y : 𝕜 => x * y) 1 continuous_mul
          (hX z.1).aestronglyMeasurable (hY z.2).aestronglyMeasurable
          (Filter.Eventually.of_forall fun _ => by simp [nnnorm_mul])
          (hpqr := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩)
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum h1)
    rw [tsum_prod (f := fun a b => eLpNorm (X a) 2 μ * eLpNorm (Y b) 2 μ)]
    simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top hXs hYs
  have hoff : ∀ z : κ × κ, z.1 ≠ z.2 → ∫ ω, X z.1 ω * Y z.2 ω ∂μ = 0 := fun z hz => by
    rw [(hind _ _ hz).integral_fun_mul_eq_mul_integral (hX z.1).aestronglyMeasurable
      (hY z.2).aestronglyMeasurable, hX0, zero_mul]
  calc ∫ ω, (∑' p, X p ω) * (∑' q, Y q ω) ∂μ
      = ∫ ω, ∑' z : κ × κ, X z.1 ω * Y z.2 ω ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hXn, hYn] with ω h1 h2
        exact tsum_mul_tsum_of_summable_norm h1 h2
    _ = ∑' z : κ × κ, ∫ ω, X z.1 ω * Y z.2 ω ∂μ := integral_tsum hmeas hbound
    _ = ∑' p, ∫ ω, X p ω * Y p ω ∂μ := by
        have hinj : Function.Injective fun p : κ => (p, p) := fun a b h => (Prod.ext_iff.1 h).1
        rw [← (hinj.tsum_eq (f := fun z : κ × κ => ∫ ω, X z.1 ω * Y z.2 ω ∂μ) ?_)]
        intro z hz
        by_contra hne
        exact hz (hoff z fun h => hne ⟨z.1, Prod.ext rfl h⟩)

end ProbabilityTheory

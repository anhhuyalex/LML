/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Martingale.Convergence
public import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-!
# Nested conditional expectations in `L²`: Pythagoras and the equality case

For `m₁ ≤ m₂ ≤ m₀` and `f ∈ L²(μ)` the conditional expectations `μ[f | m₁]` and `μ[f | m₂]` are
orthogonal projections of `f` onto nested closed subspaces, so the smaller one is the projection of
the larger one and the Pythagorean theorem holds:
`‖μ[f | m₂] - μ[f | m₁]‖² = ‖μ[f | m₂]‖² - ‖μ[f | m₁]‖²`.
In particular the `L²` norm is monotone in the σ-algebra, and *equality of the norms forces equality
of the conditional expectations*.  This single fact is the engine of both Lemma 1.5
(exchangeable sequences) and Lemma 1.6 (weakly exchangeable arrays) of [Panchenko, 2013, §1.4].

Everything is proved with the function-level API (`condExp_condExp_of_le` and Tau Ceti's
self-adjointness `TauCeti.MeasureTheory.integral_condExp_smul`), not with `condExpL2`.

## Main declarations

* `MeasureTheory.integral_condExp_mul_condExp_of_le`:
  `∫ μ[f | m₁] * μ[f | m₂] = ∫ (μ[f | m₁])²` for `m₁ ≤ m₂`.
* `MeasureTheory.integral_sq_condExp_sub_condExp_of_le`: the Pythagorean identity.
* `MeasureTheory.integral_sq_condExp_le_of_le`: monotonicity of the `L²` norm.
* `MeasureTheory.condExp_ae_eq_of_integral_sq_condExp_eq`: equal norms imply equal conditional
  expectations almost everywhere.
* `MeasureTheory.condExp_ae_eq_of_dominated_convergence`: equality of two conditional expectations
  passes to dominated limits.
* `MeasureTheory.tendsto_integral_sq_condExp_of_ae_abs_le`: along an increasing sequence of
  σ-algebras the `L²` norms of `μ[f | 𝒢 n]` converge to that of `μ[f | ⨆ n, 𝒢 n]` for a.e. bounded
  `f` (Lévy's upward theorem); `MeasureTheory.tendsto_integral_sq_condExp` is the bounded case.
  This lets one compute the norm for an infinite conditioning family from finite sub-families.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], proofs of Lemmas 1.5, 1.6.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace MeasureTheory

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {m₁ m₂ : MeasurableSpace Ω} {f : Ω → ℝ}

/-- For `m₁ ≤ m₂ ≤ m₀` and `f ∈ L²`: `∫ μ[f | m₁] * μ[f | m₂] = ∫ (μ[f | m₁])²`; the finer
projection has the same inner product with `μ[f | m₁]` as `μ[f | m₁]` itself. -/
theorem integral_condExp_mul_condExp_of_le (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀)
    (hf : MemLp f 2 μ) :
    ∫ ω, μ[f | m₁] ω * μ[f | m₂] ω ∂μ = ∫ ω, μ[f | m₁] ω ^ 2 ∂μ := by
  have h1 : MemLp (μ[f | m₁]) 2 μ := hf.condExp (by norm_num)
  have h2 : MemLp (μ[f | m₂]) 2 μ := hf.condExp (by norm_num)
  have h3 : ∀ᵐ ω ∂μ, μ[μ[f | m₂] | m₁] ω = μ[f | m₁] ω := condExp_condExp_of_le hm₁₂ hm₂
  calc ∫ ω, μ[f | m₁] ω * μ[f | m₂] ω ∂μ
      = ∫ ω, μ[f | m₁] ω * μ[μ[f | m₂] | m₁] ω ∂μ := by
        simpa only [smul_eq_mul, mul_comm] using (TauCeti.MeasureTheory.integral_condExp_smul
          (hm₁₂.trans hm₂) (h2.integrable (by norm_num))
          stronglyMeasurable_condExp.aestronglyMeasurable (h2.integrable_mul h1)).symm
    _ = ∫ ω, μ[f | m₁] ω ^ 2 ∂μ := by
        refine integral_congr_ae (h3.mono fun ω hω => ?_)
        simp only [hω, sq]

/-- **Pythagoras for nested conditional expectations:** for `m₁ ≤ m₂ ≤ m₀` and `f ∈ L²`,
`∫ (μ[f | m₂] - μ[f | m₁])² = ∫ (μ[f | m₂])² - ∫ (μ[f | m₁])²`. -/
theorem integral_sq_condExp_sub_condExp_of_le (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀)
    (hf : MemLp f 2 μ) :
    ∫ ω, (μ[f | m₂] ω - μ[f | m₁] ω) ^ 2 ∂μ =
      ∫ ω, μ[f | m₂] ω ^ 2 ∂μ - ∫ ω, μ[f | m₁] ω ^ 2 ∂μ := by
  have h1 : MemLp (μ[f | m₁]) 2 μ := hf.condExp (by norm_num)
  have h2 : MemLp (μ[f | m₂]) 2 μ := hf.condExp (by norm_num)
  have e : ∀ ω, (μ[f | m₂] ω - μ[f | m₁] ω) ^ 2 =
      μ[f | m₂] ω ^ 2 - 2 * (μ[f | m₁] ω * μ[f | m₂] ω) + μ[f | m₁] ω ^ 2 := fun ω => by ring
  have i2 : Integrable (fun ω => μ[f | m₂] ω ^ 2) μ := h2.integrable_sq
  have i1 : Integrable (fun ω => μ[f | m₁] ω ^ 2) μ := h1.integrable_sq
  have i12 : Integrable (fun ω => 2 * (μ[f | m₁] ω * μ[f | m₂] ω)) μ :=
    (h1.integrable_mul h2).const_mul 2
  have i3 : Integrable
      (fun ω => μ[f | m₂] ω ^ 2 - 2 * (μ[f | m₁] ω * μ[f | m₂] ω)) μ := i2.sub i12
  simp_rw [e]
  rw [integral_add i3 i1, integral_sub i2 i12, integral_const_mul,
    integral_condExp_mul_condExp_of_le hm₁₂ hm₂ hf]
  ring

/-- **Monotonicity of the `L²` norm of conditional expectations** in the σ-algebra. -/
theorem integral_sq_condExp_le_of_le (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) (hf : MemLp f 2 μ) :
    ∫ ω, μ[f | m₁] ω ^ 2 ∂μ ≤ ∫ ω, μ[f | m₂] ω ^ 2 ∂μ := by
  have := integral_sq_condExp_sub_condExp_of_le hm₁₂ hm₂ hf
  have h0 : 0 ≤ ∫ ω, (μ[f | m₂] ω - μ[f | m₁] ω) ^ 2 ∂μ :=
    integral_nonneg fun ω => sq_nonneg _
  linarith

/-- **`L²` projection equality (Panchenko, proofs of Lemmas 1.5 and 1.6):** if `m₁ ≤ m₂ ≤ m₀`,
`f ∈ L²` and `μ[f | m₁]`, `μ[f | m₂]` have the same `L²` norm, they agree almost everywhere. -/
theorem condExp_ae_eq_of_integral_sq_condExp_eq (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀)
    (hf : MemLp f 2 μ)
    (hnorm : ∫ ω, μ[f | m₁] ω ^ 2 ∂μ = ∫ ω, μ[f | m₂] ω ^ 2 ∂μ) :
    μ[f | m₁] =ᵐ[μ] μ[f | m₂] := by
  have h1 : MemLp (μ[f | m₁]) 2 μ := hf.condExp (by norm_num)
  have h2 : MemLp (μ[f | m₂]) 2 μ := hf.condExp (by norm_num)
  have h0 : ∫ ω, (μ[f | m₂] ω - μ[f | m₁] ω) ^ 2 ∂μ = 0 := by
    rw [integral_sq_condExp_sub_condExp_of_le hm₁₂ hm₂ hf, hnorm, sub_self]
  have hint : Integrable (fun ω => (μ[f | m₂] ω - μ[f | m₁] ω) ^ 2) μ :=
    (h2.sub h1).integrable_sq
  have := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hint).1 h0
  filter_upwards [this] with ω hω
  have : μ[f | m₂] ω - μ[f | m₁] ω = 0 := by simpa using hω
  linarith

/-- **Equality of conditional expectations passes to dominated limits.** If `f n → f` almost
everywhere, with an integrable bound, and the conditional expectations of every `f n` given `m₁` and
given `m₂` agree, then the conditional expectations of `f` agree. -/
theorem condExp_ae_eq_of_dominated_convergence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℕ → Ω → E} {g : Ω → E} {bound : Ω → ℝ} (hm₁ : m₁ ≤ m₀) (hm₂ : m₂ ≤ m₀)
    (hf : ∀ n, AEStronglyMeasurable[m₀] (f n) μ) (hbound : Integrable bound μ)
    (hle : ∀ n, ∀ᵐ ω ∂μ, ‖f n ω‖ ≤ bound ω)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 (g ω)))
    (h : ∀ n, μ[f n | m₁] =ᵐ[μ] μ[f n | m₂]) : μ[g | m₁] =ᵐ[μ] μ[g | m₂] := by
  have h1 := tendsto_condExpL1_of_dominated_convergence hm₁ bound hf hbound hle hlim
  have h2 := tendsto_condExpL1_of_dominated_convergence hm₂ bound hf hbound hle hlim
  have heq : ∀ n, condExpL1 hm₁ μ (f n) = condExpL1 hm₂ μ (f n) := fun n =>
    Lp.ext ((condExp_ae_eq_condExpL1 hm₁ (f n)).symm.trans
      ((h n).trans (condExp_ae_eq_condExpL1 hm₂ (f n))))
  simp_rw [heq] at h1
  refine (condExp_ae_eq_condExpL1 hm₁ g).trans ?_
  rw [tendsto_nhds_unique h1 h2]
  exact (condExp_ae_eq_condExpL1 hm₂ g).symm

/-- **Convergence of `L²` norms along an increasing sequence of σ-algebras** (Lévy's upward
theorem plus bounded convergence): if `f` is almost everywhere bounded then
`∫ (μ[f | 𝒢 n])² → ∫ (μ[f | ⨆ n, 𝒢 n])²`. -/
theorem tendsto_integral_sq_condExp_of_ae_abs_le (𝒢 : ℕ → MeasurableSpace Ω)
    (hmono : Monotone 𝒢) (h𝒢 : ∀ n, 𝒢 n ≤ m₀) {C : ℝ} (hf : ∀ᵐ ω ∂μ, |f ω| ≤ C) :
    Tendsto (fun n => ∫ ω, μ[f | 𝒢 n] ω ^ 2 ∂μ) atTop
      (𝓝 (∫ ω, μ[f | ⨆ n, 𝒢 n] ω ^ 2 ∂μ)) := by
  let ℱ : Filtration ℕ m₀ := ⟨𝒢, hmono, h𝒢⟩
  refine tendsto_integral_of_dominated_convergence (fun _ => C ^ 2) (fun n => ?_)
    (integrable_const _) (fun n => ?_) ?_
  · exact ((stronglyMeasurable_condExp (m := 𝒢 n)).mono (h𝒢 n)).aestronglyMeasurable.pow 2
  · filter_upwards [ae_bdd_abs_condExp_of_ae_bdd_abs (μ := μ) (m := 𝒢 n) (R := C) hf] with ω hω
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hω 2
  · filter_upwards [tendsto_ae_condExp (μ := μ) (ℱ := ℱ) f] with ω hω
    exact hω.pow 2

/-- **Convergence of `L²` norms along an increasing sequence of σ-algebras** (Lévy's upward
theorem plus bounded convergence): if `f` is bounded then
`∫ (μ[f | 𝒢 n])² → ∫ (μ[f | ⨆ n, 𝒢 n])²`. A special case of
`tendsto_integral_sq_condExp_of_ae_abs_le`. -/
theorem tendsto_integral_sq_condExp (𝒢 : ℕ → MeasurableSpace Ω) (hmono : Monotone 𝒢)
    (h𝒢 : ∀ n, 𝒢 n ≤ m₀) {C : ℝ} (hf : ∀ ω, |f ω| ≤ C) :
    Tendsto (fun n => ∫ ω, μ[f | 𝒢 n] ω ^ 2 ∂μ) atTop
      (𝓝 (∫ ω, μ[f | ⨆ n, 𝒢 n] ω ^ 2 ∂μ)) :=
  tendsto_integral_sq_condExp_of_ae_abs_le 𝒢 hmono h𝒢 (ae_of_all _ hf)

end MeasureTheory

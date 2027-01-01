/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Algebra.Module.Star
import TauCeti.MeasureTheory.MeasurableSpace.Sigma

/-!
# The Cauchy–Schwarz inequality for integrals in a C⋆-algebra

Let `ξ` be a real function and let `X` have values in a unital C⋆-algebra, both square integrable
with respect to an arbitrary measure. Then `‖∫ ξ X‖² ≤ ∫ ξ² ‖∫ X⋆ X‖`. The right side has the norm
of the integral of `X⋆ X`, which is at most the integral of `‖X‖²`. The proof is the usual one: for
`c = ∫ ξ²` and `b = c⁻¹ ∫ ξ X`, the integral of `(X - ξ b)⋆ (X - ξ b)` is nonnegative.

As a consequence, `∫ g(X)² ≤ ‖∫ X⋆ X‖` for every real linear functional `g` of norm at most `1`. For
the counting measure on a finite set, this is a bound for `∑ i, g (a i) ^ 2`.

## Main results

* `CStarAlgebra.norm_integral_smul_sq_le`: the Cauchy–Schwarz inequality.
* `CStarAlgebra.integral_sq_apply_le`: the second moment of a functional.
* `CStarAlgebra.sum_sq_apply_le`: the same for finite sums.
* `CStarAlgebra.sum_integral_sq_apply_le`: the same for finitely many random elements.
-/

public section

open MeasureTheory

namespace CStarAlgebra

variable {Ω A : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [CStarAlgebra A] {X : Ω → A}

/-- The integral of the square of `X - ξ b`, for a real function `ξ` and a fixed element `b`. -/
theorem integral_star_sub_smul_mul_self {ξ : Ω → ℝ} (hξ : MemLp ξ 2 μ) (hX : MemLp X 2 μ) (b : A) :
    ∫ ω, star (X ω - ξ ω • b) * (X ω - ξ ω • b) ∂μ =
      ∫ ω, star (X ω) * X ω ∂μ - star (∫ ω, ξ ω • X ω ∂μ) * b - star b * ∫ ω, ξ ω • X ω ∂μ +
        (∫ ω, ξ ω ^ 2 ∂μ) • (star b * b) := by
  have hXs : MemLp (fun ω ↦ star (X ω)) 2 μ := hX.star
  have h1 : Integrable (fun ω ↦ star (X ω) * X ω) μ := hXs.integrable_mul hX
  have h2 : Integrable (fun ω ↦ ξ ω • X ω) μ := memLp_one_iff_integrable.1 (hξ.smul hX)
  have h3 : Integrable (fun ω ↦ ξ ω • star (X ω)) μ := memLp_one_iff_integrable.1 (hξ.smul hXs)
  have hstar : ∫ ω, ξ ω • star (X ω) ∂μ = star (∫ ω, ξ ω • X ω ∂μ) := by
    have h := (starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap.integral_comp_comm h2
    simpa using h
  have hexp (ω : Ω) : star (X ω - ξ ω • b) * (X ω - ξ ω • b) =
      star (X ω) * X ω - (ξ ω • star (X ω)) * b - star b * (ξ ω • X ω) +
        ξ ω ^ 2 • (star b * b) := by
    simp only [star_sub, star_smul, star_trivial, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
    module
  have h4 : Integrable (fun ω ↦ star (X ω) * X ω - (ξ ω • star (X ω)) * b) μ :=
    h1.sub (h3.mul_const b)
  have h5 : Integrable (fun ω ↦ star (X ω) * X ω - (ξ ω • star (X ω)) * b -
      star b * (ξ ω • X ω)) μ := h4.sub (h2.const_mul (star b))
  simp only [hexp]
  rw [integral_add h5 (hξ.integrable_sq.smul_const _), integral_sub h4 (h2.const_mul (star b)),
    integral_sub h1 (h3.mul_const b), integral_smul_const]
  rw [integral_mul_const_of_integrable h3, integral_const_mul_of_integrable h2, hstar]

/-- **The Cauchy–Schwarz inequality for a real random variable and a random element of a
C⋆-algebra**: `‖𝔼 ξ X‖² ≤ 𝔼 ξ² ‖𝔼 X⋆ X‖`. The measure is arbitrary. -/
theorem norm_integral_smul_sq_le {ξ : Ω → ℝ} (hξ : MemLp ξ 2 μ) (hX : MemLp X 2 μ) :
    ‖∫ ω, ξ ω • X ω ∂μ‖ ^ 2 ≤ (∫ ω, ξ ω ^ 2 ∂μ) * ‖∫ ω, star (X ω) * X ω ∂μ‖ := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hsq := integral_star_sub_smul_mul_self hξ hX
  set c := ∫ ω, ξ ω ^ 2 ∂μ with hc
  set B := ∫ ω, ξ ω • X ω ∂μ
  have hc0 : 0 ≤ c := integral_nonneg fun ω ↦ sq_nonneg _
  rcases hc0.eq_or_lt with h0 | h0
  · have hξ0 := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg (ξ ω)) hξ.integrable_sq).1
      (hc ▸ h0.symm)
    have hB : B = 0 := integral_eq_zero_of_ae <| hξ0.mono fun ω hω ↦ by
      simp [(pow_eq_zero_iff two_ne_zero).1 hω]
    simp [hB, ← h0]
  -- the integral of `(X - ξ B / c)⋆ (X - ξ B / c)` is nonnegative
  have hpos : 0 ≤ ∫ ω, star (X ω - ξ ω • c⁻¹ • B) * (X ω - ξ ω • c⁻¹ • B) ∂μ :=
    integral_nonneg fun ω ↦ star_mul_self_nonneg _
  have hval : ∫ ω, star (X ω) * X ω ∂μ - star B * (c⁻¹ • B) - star (c⁻¹ • B) * B +
      c • (star (c⁻¹ • B) * (c⁻¹ • B)) = ∫ ω, star (X ω) * X ω ∂μ - c⁻¹ • (star B * B) := by
    simp only [star_smul, star_trivial, smul_mul_assoc, mul_smul_comm, smul_inv_smul₀ h0.ne']
    abel
  rw [hsq, hval, sub_nonneg] at hpos
  have h1 := CStarAlgebra.norm_le_norm_of_le_of_nonneg hpos
    (smul_nonneg (inv_nonneg.2 hc0) (star_mul_self_nonneg B))
  rw [norm_smul, CStarRing.norm_star_mul_self, Real.norm_of_nonneg (inv_nonneg.2 hc0), ← sq] at h1
  exact (inv_mul_le_iff₀ h0).1 h1

/-- For a continuous real linear functional `g` of norm at most `1` on a C⋆-algebra and a square
integrable random element `X`, `𝔼 g(X)² ≤ ‖𝔼 X⋆ X‖`. -/
theorem integral_sq_apply_le {g : StrongDual ℝ A} (hg : ‖g‖ ≤ 1) (hX : MemLp X 2 μ) :
    ∫ ω, g (X ω) ^ 2 ∂μ ≤ ‖∫ ω, star (X ω) * X ω ∂μ‖ := by
  have hξ : MemLp (fun ω ↦ g (X ω)) 2 μ := g.comp_memLp' hX
  have h1 := norm_integral_smul_sq_le hξ hX
  have h2 : ∫ ω, g (X ω) ^ 2 ∂μ = g (∫ ω, g (X ω) • X ω ∂μ) := by
    have h := g.integral_comp_comm (μ := μ) (φ := fun ω ↦ g (X ω) • X ω)
      (memLp_one_iff_integrable.1 (hξ.smul hX))
    simpa only [map_smul, smul_eq_mul, sq] using h
  have h3 : ∫ ω, g (X ω) ^ 2 ∂μ ≤ ‖∫ ω, g (X ω) • X ω ∂μ‖ := by
    rw [h2]
    simpa using (Real.le_norm_self _).trans (g.le_of_opNorm_le hg (∫ ω, g (X ω) • X ω ∂μ))
  have h4 : 0 ≤ ∫ ω, g (X ω) ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
  rcases h4.eq_or_lt with h0 | h0
  · rw [← h0]
    exact norm_nonneg _
  · refine le_of_mul_le_mul_left (le_trans ?_ h1) h0
    rw [← sq]
    exact pow_le_pow_left₀ h4 h3 2

/-- For a continuous real linear functional `g` of norm at most `1` on a unital C⋆-algebra,
`∑ i, g (a i) ^ 2 ≤ ‖∑ i, a i⋆ a i‖`. -/
theorem sum_sq_apply_le {ι : Type*} [Fintype ι] {g : StrongDual ℝ A} (hg : ‖g‖ ≤ 1) (a : ι → A) :
    ∑ i, g (a i) ^ 2 ≤ ‖∑ i, star (a i) * a i‖ := by
  let _ : MeasurableSpace ι := ⊤
  simpa using integral_sq_apply_le (μ := Measure.count) hg (X := a) .of_discrete

/-- The integral over the disjoint union of finitely many measure spaces is the sum of the
integrals. -/
private lemma integrable_and_integral_sum_map_sigmaMk {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] {P : ∀ i, Measure (β i)} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : (Σ i, β i) → E} (hf : ∀ i, Integrable (fun x ↦ f ⟨i, x⟩) (P i)) :
    Integrable f (∑ i, (P i).map (Sigma.mk i)) ∧
      ∫ p, f p ∂(∑ i, (P i).map (Sigma.mk i)) = ∑ i, ∫ x, f ⟨i, x⟩ ∂P i := by
  have he (i : ι) := TauCeti.measurableEmbedding_sigmaMk (X := β) i
  have h (i : ι) : Integrable f ((P i).map (Sigma.mk i)) := (he i).integrable_map_iff.2 (hf i)
  refine ⟨integrable_finsetSum_measure.2 fun i _ ↦ h i, ?_⟩
  rw [integral_finsetSum_measure fun i _ ↦ h i]
  exact Finset.sum_congr rfl fun i _ ↦ (he i).integral_map f

/-- For a continuous real linear functional `g` of norm at most `1` on a unital C⋆-algebra and
finitely many square integrable random elements `X i`, which may be defined on different spaces,
`∑ i, 𝔼 g(X i)² ≤ ‖∑ i, 𝔼 (X i)⋆ X i‖`. -/
theorem sum_integral_sq_apply_le {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] {P : ∀ i, Measure (β i)} {g : StrongDual ℝ A} (hg : ‖g‖ ≤ 1)
    {X : ∀ i, β i → A} (hX : ∀ i, MemLp (X i) 2 (P i)) :
    ∑ i, ∫ x, g (X i x) ^ 2 ∂P i ≤ ‖∑ i, ∫ x, star (X i x) * X i x ∂P i‖ := by
  -- all elements are defined on the disjoint union of the spaces
  set ν : Measure (Σ i, β i) := ∑ i, (P i).map (Sigma.mk i) with hν
  have he (i : ι) : MeasurableEmbedding (Sigma.mk i : β i → Σ i, β i) :=
    TauCeti.measurableEmbedding_sigmaMk i
  have hm : AEStronglyMeasurable (fun p : Σ i, β i ↦ X p.1 p.2) ν := by
    rw [hν, ← Measure.sum_fintype, aestronglyMeasurable_sum_measure_iff]
    exact fun i ↦ (he i).aestronglyMeasurable_map_iff.2 (hX i).aestronglyMeasurable
  have hL : MemLp (fun p : Σ i, β i ↦ X p.1 p.2) 2 ν :=
    (memLp_two_iff_integrable_sq_norm hm).2
      (integrable_and_integral_sum_map_sigmaMk fun i ↦ (hX i).integrable_norm_pow two_ne_zero).1
  have h := integral_sq_apply_le hg hL
  rwa [(integrable_and_integral_sum_map_sigmaMk fun i ↦ (g.comp_memLp' (hX i)).integrable_sq).2,
    (integrable_and_integral_sum_map_sigmaMk fun i ↦ (hX i).star.integrable_mul (hX i)).2] at h

end CStarAlgebra

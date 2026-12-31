/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurieWeiss.Cavity
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.BinaryEntropyQuadraticMax
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurieWeiss.Pressure
import Mathlib.Probability.Moments.Variance

/-!
# Energy and entropy densities of the Curie--Weiss model

Krzakala--Zdeborová, Appendix 1.B, (1.29)--(1.30): at the maximizer `m*` of
`φ t = β t² / 2 + h t + binEntropy ((1 + t) / 2)` the energy density is
`-m* (m* / 2 + h)` and the entropy density is `binEntropy ((1 + m*) / 2)`. As in `Cavity.lean`
the field `h` is the product `β h` of the notes, so the weight is `exp (E)` with
`E = β / (2 N) (∑ σ i) ^ 2 + h ∑ σ i = -β H_N`, and `E / N` is `-β` times the energy density.

* `SpinGlasses.tendsto_inv_mul_integral_curieWeiss_exponent`: `⟨E⟩_N / N → β m² / 2 + h m`;
  `tendsto_inv_mul_integral_curieWeiss_exponent_of_nonneg` needs no hypothesis on the maximizers
  when `β ≥ 0`.
* `SpinGlasses.tendsto_inv_mul_gibbs_entropy_curieWeiss`: `(log Z_N - ⟨E⟩_N) / N` (the Gibbs
  entropy per site, `FreeEnergyDensity.sq_mul_deriv_free_energy_density`) tends to
  `binEntropy ((1 + m) / 2)`.

Both statements assume only that the value `β t² / 2 + h t` is the same at all maximizers `t`
of `φ`; uniqueness of the maximizer is not needed, so they hold at phase coexistence (`h = 0`,
`β > 1`), where the maximizers are `±m*`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace SpinGlasses

/-- **Energy density** (Krzakala--Zdeborová, Appendix 1.B, (1.30)): if `β t² / 2 + h t = c` at
every maximizer `t` of `φ` on `[-1, 1]`, then the Gibbs mean of `E / N` tends to `c`. -/
theorem tendsto_inv_mul_integral_curieWeiss_exponent {β h c : ℝ}
    (hc : ∀ t ∈ Icc (-1 : ℝ) 1,
      IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2))
        (Icc (-1 : ℝ) 1) t → β * t ^ 2 / 2 + h * t = c) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ρ : Fin N → ℤˣ,
      (β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((ρ i : ℤ) : ℝ))
      ∂(Measure.count.tilted fun ρ =>
        β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((ρ i : ℤ) : ℝ))) atTop (𝓝 c) := by
  have hlim := tendsto_integral_comp_magnetization (β := β) (h := h) (c := c)
    (G := fun t => β * t ^ 2 / 2 + h * t) (Gn := fun _ t => β * t ^ 2 / 2 + h * t)
    (by fun_prop) (fun u hu => .of_forall fun _ _ _ => refl_mem_uniformity hu) hc
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ρ => ?_)
  field_simp

/-- **Energy density for `β ≥ 0`** (Krzakala--Zdeborová, (1.30)): the Gibbs mean of `E / N`
tends to `β t² / 2 + h t` for *any* maximizer `t` of `φ` on `[-1, 1]`, including at phase
coexistence. -/
theorem tendsto_inv_mul_integral_curieWeiss_exponent_of_nonneg {β h t : ℝ} (hβ : 0 ≤ β)
    (ht : t ∈ Icc (-1 : ℝ) 1)
    (hmax : IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2))
      (Icc (-1 : ℝ) 1) t) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ρ : Fin N → ℤˣ,
      (β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((ρ i : ℤ) : ℝ))
      ∂(Measure.count.tilted fun ρ =>
        β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((ρ i : ℤ) : ℝ))) atTop
      (𝓝 (β * t ^ 2 / 2 + h * t)) := by
  refine tendsto_inv_mul_integral_curieWeiss_exponent fun s hs hms => ?_
  rcases Real.eq_or_eq_neg_of_isMaxOn_sq_add_binEntropy hβ ht hs hmax hms with rfl | ⟨rfl, rfl⟩
  · rfl
  · ring

/-- **Entropy density** (Krzakala--Zdeborová, Appendix 1.B, (1.30)): under the hypothesis of
`tendsto_inv_mul_integral_curieWeiss_exponent`, the Gibbs entropy per site
`(log Z_N - ⟨E⟩_N) / N` tends to `sup φ - c`; at a maximizer `t` this is
`binEntropy ((1 + t) / 2)`. -/
theorem tendsto_inv_mul_gibbs_entropy_curieWeiss {β h c : ℝ}
    (hc : ∀ t ∈ Icc (-1 : ℝ) 1,
      IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2))
        (Icc (-1 : ℝ) 1) t → β * t ^ 2 / 2 + h * t = c) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * (Real.log (∑ ρ : Fin N → ℤˣ,
        Real.exp (β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((ρ i : ℤ) : ℝ))) -
      ∫ ρ : Fin N → ℤˣ, (β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((ρ i : ℤ) : ℝ))
        ∂(Measure.count.tilted fun ρ =>
          β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((ρ i : ℤ) : ℝ)))) atTop
      (𝓝 (sSup ((fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2)) ''
        Icc (-1 : ℝ) 1) - c)) := by
  have h1 := tendsto_inv_mul_log_sum_exp_sq_add β h
  have h2 := tendsto_inv_mul_integral_curieWeiss_exponent hc
  refine (h1.sub h2).congr fun N => ?_
  rw [mul_sub]

end SpinGlasses

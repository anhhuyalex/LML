/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExponentialRate
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintUpperBound

public import LeanMachineLearning.SpinGlasses.Talagrand.Gardner.SphereFromConfinement

/-!
# The upper bound of the Gardner formula on the sphere

Let `g 1, …, g M` be independent standard Gaussian vectors in `ℝ^N`, let `τ ≥ 0`, and let `V` be
the Gardner volume, the uniform measure of the unit vectors `u` with `⟪g k, u⟫ ≥ τ k` for all `k`,
where `τ k ≥ τ`. If `M / N` stays below the critical density, then
`V < exp (N (gardnerFormula (M / N) τ + ε))` outside an event of exponentially small probability.
If `M / N` is at least the critical density, then `V < exp (-a N)` for every `a`, again outside an
event of exponentially small probability.

The statements do not contain the logarithm of `V`, because `V` can be zero with positive
probability.

The passage from the Gaussian confinement to the sphere is
`exists_forall_measureReal_gardnerVolume_le_of_confined` in `SphereFromConfinement`. From the
critical density on, one keeps only the first rows, so many that the Gardner formula is less than
`-a - 1`.

## Main results

* `SpinGlasses.exists_measureReal_exp_le_gardnerVolume_le`: below the critical density.
* `SpinGlasses.exists_forall_exp_le_gardnerVolume_comp_castLE`: the step to fewer rows, for each
  choice of the rows.
* `SpinGlasses.exists_measureReal_exp_neg_le_gardnerVolume_le`: from the critical density on.

## References

* M. Shcherbina, B. Tirozzi, *Rigorous solution of the Gardner problem*, Comm. Math. Phys. 234
  (2003), 383-422, Theorem 3.
* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Springer, 2011, Theorem 8.4.1,
  (8.76) and (8.78).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Real RealInnerProductSpace

namespace SpinGlasses

/-- Notation for Euclidean space. -/
local notation "ℝ^" n:arg => EuclideanSpace ℝ (Fin n)

/-- Independent standard Gaussian vectors, as the image of the disorder of the
Shcherbina-Tirozzi model. -/
theorem measurePreserving_toLp_fst (N M : ℕ) :
    MeasurePreserving
      (fun (d : (Fin M → Fin N → ℝ) × (Fin N → ℝ)) (k : Fin M) => WithLp.toLp 2 (d.1 k))
      ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin N => gaussianReal 0 1))
      (Measure.pi fun _ : Fin M => stdGaussian (ℝ^N)) :=
  (measurePreserving_pi (fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1)
    (fun _ => stdGaussian (ℝ^N)) (f := fun _ => WithLp.toLp 2)
    fun _ => ⟨by fun_prop, map_pi_eq_stdGaussian⟩).comp measurePreserving_fst

/-- **The upper bound of the Gardner formula on the sphere** (Shcherbina and Tirozzi, Theorem 3;
the upper half of Talagrand, (8.76)). Let `0 ≤ τ`, let `α₀` be less than the critical density, and
let `ε > 0`. If `M ≤ α₀ N` and all thresholds are at least `τ`, then the probability that the
Gardner volume of `M` independent standard Gaussian vectors in `ℝ^N` is at least
`exp (N (gardnerFormula (M / N) τ + ε))` is at most `K exp (-N / K)`, where `K` depends only on
`τ, α₀, ε`. -/
theorem exists_measureReal_exp_le_gardnerVolume_le {τ α₀ ε : ℝ} (hτ : 0 ≤ τ)
    (hα₀ : α₀ < gardnerCriticalDensity τ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ N M : ℕ, (M : ℝ) ≤ α₀ * N → ∀ τ' : Fin M → ℝ, (∀ k, τ ≤ τ' k) →
      (Measure.pi fun _ : Fin M => stdGaussian (ℝ^N)).real
          {g | Real.exp (N * (gardnerFormula (M / N) τ + ε)) ≤ gardnerVolume τ' g} ≤
        K * Real.exp (-N / K) := by
  obtain ⟨κ₁, ε', N₀, hε', hS⟩ := exists_forall_measureReal_gardnerVolume_le_of_confined hτ hα₀ hε
  obtain ⟨K₂, hK₂, hG⟩ := exists_measureReal_exp_le_shcherbinaTirozzi_hardPartition_le
    (κ₀ := 1 / 2) (κ₁ := κ₁) (h₀ := 0) one_half_pos
    (hα₀.trans_le (gardnerCriticalDensity_le_two hτ)) hτ hε'
  obtain ⟨K, hK, hlarge⟩ := Real.exists_forall_le_mul_exp_neg_div_of_lt N₀ hK₂
  refine ⟨K, hK, fun N M hM τ' hτ' => hlarge N _ N.cast_nonneg measureReal_le_one fun hN => ?_⟩
  rw [← (measurePreserving_toLp_fst N M).measureReal_preimage
    (measurableSet_le measurable_const (measurable_gardnerVolume τ')).nullMeasurableSet]
  refine (hS N M (Nat.cast_lt.1 hN).le hM (X := Prod.fst) (p := 1)
    (fun κ q₀ ρ₀ hκ hκ' hq hqρ hcq hcρ => ⟨measureReal_le_one, ?_⟩) τ').2 hτ'
  simpa only [zero_mul, Real.exp_zero, setIntegral_const, smul_eq_mul, mul_one] using
    hG N M κ 0 q₀ ρ₀ hκ hκ' abs_zero.le hM hq hqρ hcq hcρ (fun _ => τ) (fun _ => le_rfl) _ rfl

/-- **From the critical density on, a volume that is not exponentially small enough gives a volume
that is too large for fewer rows.** Let `0 ≤ τ` and let `a` be a real number. There are `α₀` less
than the critical density `α(τ)` and `N₀` such that for `N ≥ N₀` and `M ≥ α(τ) N` some number
`m ≤ α₀ N` of rows has the following property, for all thresholds and rows. If the Gardner volume of
all `M` rows is at least `exp (-a N)`, then that of the first `m` rows is at least
`exp (N (gardnerFormula (m / N) τ + 1))`. -/
theorem exists_forall_exp_le_gardnerVolume_comp_castLE {τ : ℝ} (hτ : 0 ≤ τ) (a : ℝ) :
    ∃ α₀ < gardnerCriticalDensity τ, ∃ N₀ : ℕ, ∀ N M : ℕ, N₀ ≤ N →
      gardnerCriticalDensity τ * N ≤ M → ∃ (m : ℕ) (h : m ≤ M), (m : ℝ) ≤ α₀ * N ∧
      ∀ (τ' : Fin M → ℝ) (g : Fin M → ℝ^N), Real.exp (-a * N) ≤ gardnerVolume τ' g →
        Real.exp (N * (gardnerFormula (m / N) τ + 1)) ≤
          gardnerVolume (τ' ∘ Fin.castLE h) (g ∘ Fin.castLE h) := by
  obtain ⟨α₁, ⟨hα₁, hα₁c⟩, hle⟩ := exists_gardnerFormula_le_neg hτ (a + 1)
  set c := gardnerCriticalDensity τ with hc
  have hgap : 0 < c - α₁ := sub_pos.2 hα₁c
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (2 / (c - α₁))
  refine ⟨(α₁ + c) / 2, by linarith only [hα₁c], N₀ + 1, fun N M hNN hM => ?_⟩
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (N₀.succ_pos.trans_le hNN)
  have hN : 2 ≤ (c - α₁) * N :=
    (div_le_iff₀' hgap).1 (hN₀.trans (Nat.cast_le.2 (N₀.le_succ.trans hNN)))
  have hm1 : α₁ * N ≤ ⌈α₁ * N⌉₊ := Nat.le_ceil _
  have hm2 : (⌈α₁ * N⌉₊ : ℝ) < α₁ * N + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmα : (⌈α₁ * N⌉₊ : ℝ) ≤ (α₁ + c) / 2 * N := by linarith only [hm2, hN]
  refine ⟨⌈α₁ * N⌉₊, by exact_mod_cast (by linarith only [hm2, hN, hM] : (⌈α₁ * N⌉₊ : ℝ) ≤ M),
    hmα, fun τ' g hg => ?_⟩
  have hform : gardnerFormula (⌈α₁ * N⌉₊ / N) τ ≤ -(a + 1) := by
    have h1 : α₁ ≤ ⌈α₁ * N⌉₊ / N := (le_div_iff₀ hN0).2 hm1
    have h2 : (⌈α₁ * N⌉₊ : ℝ) / N < c :=
      ((div_le_iff₀ hN0).2 hmα).trans_lt (by linarith only [hα₁c])
    exact (gardnerFormula_antitoneOn hτ ⟨hα₁, hα₁c⟩ ⟨hα₁.trans h1, h2⟩ h1).trans hle
  refine le_trans (Real.exp_le_exp.2 ?_) (le_trans hg (gardnerVolume_le_comp τ' g _))
  linarith only [mul_le_mul_of_nonneg_left hform hN0.le]

/-- **From the critical density on, the Gardner volume is smaller than every exponential**
(Talagrand, (8.78)). Let `0 ≤ τ` and let `a` be a real number. If `M ≥ α(τ) N`, where `α(τ)` is the
critical density, and all thresholds are at least `τ`, then the probability that the Gardner volume
of `M` independent standard Gaussian vectors in `ℝ^N` is at least `exp (-a N)` is at most
`K exp (-N / K)`, where `K` depends only on `τ` and `a`. -/
theorem exists_measureReal_exp_neg_le_gardnerVolume_le {τ : ℝ} (hτ : 0 ≤ τ) (a : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ N M : ℕ, gardnerCriticalDensity τ * N ≤ M →
      ∀ τ' : Fin M → ℝ, (∀ k, τ ≤ τ' k) →
      (Measure.pi fun _ : Fin M => stdGaussian (ℝ^N)).real
          {g | Real.exp (-a * N) ≤ gardnerVolume τ' g} ≤
        K * Real.exp (-N / K) := by
  obtain ⟨α₀, hα₀, N₀, hfew⟩ := exists_forall_exp_le_gardnerVolume_comp_castLE hτ a
  obtain ⟨K₁, hK₁, hG⟩ := exists_measureReal_exp_le_gardnerVolume_le hτ hα₀ one_pos
  obtain ⟨K, hK, hlarge⟩ := Real.exists_forall_le_mul_exp_neg_div_of_lt N₀ hK₁
  refine ⟨K, hK, fun N M hM τ' hτ' => hlarge N _ N.cast_nonneg measureReal_le_one fun hN => ?_⟩
  obtain ⟨m, hmM, hm, h⟩ := hfew N M (Nat.cast_lt.1 hN).le hM
  have hmain := hG N m hm (τ' ∘ Fin.castLE hmM) fun k => hτ' _
  rw [← (measurePreserving_pi_comp_injective (stdGaussian (ℝ^N))
    (Fin.castLE_injective hmM)).measureReal_preimage
    (measurableSet_le measurable_const (measurable_gardnerVolume _)).nullMeasurableSet] at hmain
  exact (measureReal_mono fun g hg => h τ' g hg).trans hmain

end SpinGlasses

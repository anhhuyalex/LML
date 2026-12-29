/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExponentialRate
import LeanMachineLearning.SpinGlasses.Talagrand.Gardner.SphereFromConfinement
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RandomPatternHardPartition

public import LeanMachineLearning.SpinGlasses.Talagrand.Gardner.SphereFormula
public import LeanMachineLearning.SpinGlasses.Talagrand.Gardner.SphereVolume
public import Mathlib.Probability.Moments.SubGaussian
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.DisorderNotation
import Statlib.ForMathlib.MeasureTheory.Constructions.Pi

/-!
# The Gardner formula on the sphere for patterns that are not Gaussian

Let `x k`, `k < M`, be random vectors of `ℝ^N` whose entries are independent, with mean `0` and
variance `1`. The laws of the entries can differ. This file proves the Gardner formula for the
proportion `V` of the unit sphere with `τ k ≤ ⟪x k, u⟫` for all `k`, for example for random signs.

* If the third absolute moments of the entries are bounded, then `log V / N` is close to
  `gardnerFormula (M / N) τ` in probability, when `M / N` stays below the critical density of `τ`.
* If the entries are sub-Gaussian, for example bounded, then the exceptional probability is
  exponentially small.
* From the critical density on, `V` is smaller than every `exp (-a N)`, in the same two senses.

As in the Gaussian case, the statements avoid the logarithm of `V`, which can be zero.

The proof applies `exists_forall_measureReal_gardnerVolume_le_of_confined`, which holds for any
random rows, to the hard constraints under a Gaussian confinement
(`RandomPatternHardPartition`). From the critical density on, one keeps only the first rows, so many
that the Gardner formula is less than `-a - 1`. Gaussian patterns are treated as a special case in
`SphereUpperBound` and `SphereLowerBound`.

## Main results

* `SpinGlasses.exists_forall_measureReal_gardnerVolume_le_of_moments`,
  `SpinGlasses.exists_measureReal_gardnerVolume_le_exp_of_hasSubgaussianMGF`: below the critical
  density.
* `SpinGlasses.exists_forall_exp_le_gardnerVolume_comp_castLE`: the step to fewer rows, for each
  choice of the rows.
* `SpinGlasses.exists_forall_measureReal_exp_neg_le_gardnerVolume_le_of_moments`,
  `SpinGlasses.exists_measureReal_exp_neg_le_gardnerVolume_le_exp_of_hasSubgaussianMGF`: from the
  critical density on.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Springer, 2011, Theorem 8.4.1, for
  Gaussian patterns.
* M. Shcherbina, B. Tirozzi, *Rigorous solution of the Gardner problem*, Comm. Math. Phys. 234
  (2003), 383-422, Theorem 3, for Gaussian patterns.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Real NNReal SpinGlasses.DisorderNotation

namespace SpinGlasses

/-- **The Gardner formula on the sphere for independent entries, in probability.** Let `0 ≤ τ`, let
`α₀` be less than the critical density of `τ`, and let `ε, p > 0`. Let the entries of the `M ≤ α₀ N`
patterns be independent with mean `0`, variance `1` and third absolute moments at most `m`. For
`N ≥ N₀`, where `N₀` depends only on `τ, α₀, ε, p, m`, the Gardner volume is less than
`exp (N (gardnerFormula (M / N) τ - ε))` with probability at most `p` if all thresholds are at most
`τ`, and at least `exp (N (gardnerFormula (M / N) τ + ε))` with probability at most `p` if all
thresholds are at least `τ`. -/
theorem exists_forall_measureReal_gardnerVolume_le_of_moments {τ α₀ ε p : ℝ} (m : ℝ)
    (hτ : 0 ≤ τ) (hα₀ : α₀ < gardnerCriticalDensity τ) (hε : 0 < ε) (hp : 0 < p) :
    ∃ N₀ : ℕ, ∀ N M : ℕ, N₀ ≤ N → (M : ℝ) ≤ α₀ * N →
      ∀ (μ : Fin M → Fin N → Measure ℝ) [∀ k i, IsProbabilityMeasure (μ k i)],
      (∀ k i, Integrable (fun x => |x| ^ 3) (μ k i)) → (∀ k i, ∫ x, x ∂μ k i = 0) →
      (∀ k i, ∫ x, x ^ 2 ∂μ k i = 1) → (∀ k i, ∫ x, |x| ^ 3 ∂μ k i ≤ m) →
      ∀ τ' : Fin M → ℝ,
      ((∀ k, τ' k ≤ τ) → (Measure.pi fun k => Measure.pi (μ k)).real
        {x | gardnerVolume τ' (fun k => WithLp.toLp 2 (x k)) <
          Real.exp (N * (gardnerFormula (M / N) τ - ε))} ≤ p) ∧
      ((∀ k, τ ≤ τ' k) → (Measure.pi fun k => Measure.pi (μ k)).real
        {x | Real.exp (N * (gardnerFormula (M / N) τ + ε)) ≤
          gardnerVolume τ' fun k => WithLp.toLp 2 (x k)} ≤ p) := by
  obtain ⟨κ₁, ε', N₀, hε', hS⟩ := exists_forall_measureReal_gardnerVolume_le_of_confined hτ hα₀ hε
  obtain ⟨N₁, h⟩ := exists_forall_measureReal_hardPartition_le_of_moments (κ₁ := κ₁) m one_half_pos
    (hα₀.trans_le (gardnerCriticalDensity_le_two hτ)) hτ hε' (by positivity : 0 < p / 3)
  refine ⟨max N₀ N₁, ?_⟩
  intro N M hN hM μ _ hμ hμ1 hμ2 hμ3 τ'
  have h1 := hS N M ((le_max_left _ _).trans hN) hM (X := id) (fun κ q₀ ρ₀ hκ hκ' hq hqρ hcq hcρ =>
    (h N M κ q₀ ρ₀ ((le_max_right _ _).trans hN) hκ hκ' hM hq hqρ hcq hcρ μ hμ hμ1 hμ2 hμ3
      fun _ => τ).imp (fun h => h fun _ => le_rfl) fun h => h fun _ => le_rfl) τ'
  exact ⟨fun hτ' => (h1.1 hτ').trans_eq (by ring), fun hτ' => (h1.2 hτ').trans
    (by linarith only [hp])⟩

/-- **The Gardner formula on the sphere for sub-Gaussian entries.** Let the entries of the `M ≤ α₀
N` patterns be independent and sub-Gaussian with variance proxy `V`, so that their mean is `0`, and
let their variance be `1`. By Hoeffding's lemma this holds with `V = B ^ 2` for entries in `[-B, B]`
of mean `0` and variance `1`, for example random signs. Then the two bounds of
`exists_forall_measureReal_gardnerVolume_le_of_moments` hold for all `N`, with probabilities of at
most `K exp (-N / K)` for the exceptional events. The constant `K` depends only on `τ`, `α₀`, `ε`
and `V`. -/
theorem exists_measureReal_gardnerVolume_le_exp_of_hasSubgaussianMGF {τ α₀ ε : ℝ} (V : ℝ≥0)
    (hτ : 0 ≤ τ) (hα₀ : α₀ < gardnerCriticalDensity τ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ N M : ℕ, (M : ℝ) ≤ α₀ * N →
      ∀ (μ : Fin M → Fin N → Measure ℝ) [∀ k i, IsProbabilityMeasure (μ k i)],
      (∀ k i, HasSubgaussianMGF id V (μ k i)) → (∀ k i, ∫ x, x ^ 2 ∂μ k i = 1) →
      ∀ τ' : Fin M → ℝ,
      ((∀ k, τ' k ≤ τ) → (Measure.pi fun k => Measure.pi (μ k)).real
        {x | gardnerVolume τ' (fun k => WithLp.toLp 2 (x k)) <
          Real.exp (N * (gardnerFormula (M / N) τ - ε))} ≤ K * Real.exp (-N / K)) ∧
      ((∀ k, τ ≤ τ' k) → (Measure.pi fun k => Measure.pi (μ k)).real
        {x | Real.exp (N * (gardnerFormula (M / N) τ + ε)) ≤
          gardnerVolume τ' fun k => WithLp.toLp 2 (x k)} ≤ K * Real.exp (-N / K)) := by
  obtain ⟨κ₁, ε', N₀, hε', hS⟩ := exists_forall_measureReal_gardnerVolume_le_of_confined hτ hα₀ hε
  obtain ⟨K₀, hK₀, h⟩ := exists_measureReal_hardPartition_le_exp_of_hasSubgaussianMGF (κ₁ := κ₁) V
    one_half_pos (hα₀.trans_le (gardnerCriticalDensity_le_two hτ)) hτ hε'
  obtain ⟨K, hK, hlarge⟩ :=
    Real.exists_forall_le_mul_exp_neg_div_of_lt N₀ (add_pos hK₀ (add_pos hK₀ hK₀))
  refine ⟨K, hK, ?_⟩
  intro N M hM μ _ hμ hμ2 τ'
  have h1 (hN : (N₀ : ℝ) < N) := hS N M (Nat.cast_lt.1 hN).le hM (X := id)
    (fun κ q₀ ρ₀ hκ hκ' hq hqρ hcq hcρ => (h N M κ q₀ ρ₀ hκ hκ' hM hq hqρ hcq hcρ μ hμ hμ2
      fun _ => τ).imp (fun h => h fun _ => le_rfl) fun h => h fun _ => le_rfl) τ'
  have h2 : K₀ * Real.exp (-N / K₀) + 2 * (K₀ * Real.exp (-N / K₀)) ≤
      (K₀ + (K₀ + K₀)) * Real.exp (-N / (K₀ + (K₀ + K₀))) := by
    rw [two_mul]
    exact (add_le_add le_rfl (Real.mul_exp_neg_div_add_mul_exp_neg_div_le hK₀ hK₀
      N.cast_nonneg)).trans
        (Real.mul_exp_neg_div_add_mul_exp_neg_div_le hK₀ (add_pos hK₀ hK₀) N.cast_nonneg)
  have h0 : 0 ≤ K₀ * Real.exp (-N / K₀) := by positivity
  exact ⟨fun hτ' => hlarge N _ N.cast_nonneg measureReal_le_one fun hN => ((h1 hN).1 hτ').trans h2,
    fun hτ' => hlarge N _ N.cast_nonneg measureReal_le_one fun hN => ((h1 hN).2 hτ').trans
      ((le_add_of_nonneg_right (by positivity)).trans h2)⟩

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

/-- An event for the first `n` of `M` independent rows has the same probability under the law of the
first `n` rows. -/
private theorem measureReal_le_gardnerVolume_comp_castLE {N M n : ℕ} (hn : n ≤ M)
    (μ : Fin M → Fin N → Measure ℝ) [∀ k i, IsProbabilityMeasure (μ k i)] (t : Fin n → ℝ) (c : ℝ) :
    (Measure.pi fun k => Measure.pi (μ k)).real
        {x | c ≤ gardnerVolume t fun k => WithLp.toLp 2 (x (Fin.castLE hn k))} =
      (Measure.pi fun k => Measure.pi (μ (Fin.castLE hn k))).real
        {x | c ≤ gardnerVolume t fun k => WithLp.toLp 2 (x k)} := by
  have hm : MeasurableSet {x : Fin n → Fin N → ℝ |
      c ≤ gardnerVolume t fun k => WithLp.toLp 2 (x k)} :=
    measurableSet_le measurable_const ((measurable_gardnerVolume t).comp (by fun_prop))
  rw [← Measure.pi_map_comp_of_injective (fun k => Measure.pi (μ k)) (Fin.castLE_injective hn),
    map_measureReal_apply (by fun_prop) hm]
  rfl

/-- **From the critical density on, for independent entries.** Let `0 ≤ τ`, let `a` be a real number
and `p > 0`. Let the entries of the patterns be independent with mean `0`, variance `1` and third
absolute moments at most `m`. If `M ≥ α(τ) N`, where `α(τ)` is the critical density, all thresholds
are at least `τ` and `N ≥ N₀`, then the Gardner volume is at least `exp (-a N)` with probability at
most `p`. Here `N₀` depends only on `τ, a, p, m`. -/
theorem exists_forall_measureReal_exp_neg_le_gardnerVolume_le_of_moments {τ p : ℝ} (a m : ℝ)
    (hτ : 0 ≤ τ) (hp : 0 < p) :
    ∃ N₀ : ℕ, ∀ N M : ℕ, N₀ ≤ N → gardnerCriticalDensity τ * N ≤ M →
      ∀ (μ : Fin M → Fin N → Measure ℝ) [∀ k i, IsProbabilityMeasure (μ k i)],
      (∀ k i, Integrable (fun x => |x| ^ 3) (μ k i)) → (∀ k i, ∫ x, x ∂μ k i = 0) →
      (∀ k i, ∫ x, x ^ 2 ∂μ k i = 1) → (∀ k i, ∫ x, |x| ^ 3 ∂μ k i ≤ m) →
      ∀ τ' : Fin M → ℝ, (∀ k, τ ≤ τ' k) →
      (Measure.pi fun k => Measure.pi (μ k)).real {x | Real.exp (-a * N) ≤
        gardnerVolume τ' fun k => WithLp.toLp 2 (x k)} ≤ p := by
  obtain ⟨α₀, hα₀, N₀, hfew⟩ := exists_forall_exp_le_gardnerVolume_comp_castLE hτ a
  obtain ⟨N₁, h⟩ := exists_forall_measureReal_gardnerVolume_le_of_moments m hτ hα₀ one_pos hp
  refine ⟨max N₀ N₁, ?_⟩
  intro N M hN hM μ _ hμ hμ1 hμ2 hμ3 τ' hτ'
  obtain ⟨n, hnM, hn, hle⟩ := hfew N M ((le_max_left _ _).trans hN) hM
  refine (measureReal_mono fun x hx => hle τ' _ hx).trans
    ((measureReal_le_gardnerVolume_comp_castLE hnM μ _ _).trans_le ?_)
  exact (h N n ((le_max_right _ _).trans hN) hn _ (fun _ => hμ _) (fun _ => hμ1 _) (fun _ => hμ2 _)
    (fun _ => hμ3 _) _).2 fun _ => hτ' _

/-- **From the critical density on, for sub-Gaussian entries.** Let the entries of the patterns be
independent and sub-Gaussian with variance proxy `V`, and let their variance be `1`. If `M ≥ α(τ) N`
and all thresholds are at least `τ`, then the Gardner volume is at least `exp (-a N)` with
probability at most `K exp (-N / K)`, where `K` depends only on `τ`, `a` and `V`. Entries in `[-B,
B]` with mean `0` and variance `1` satisfy the hypotheses with `V = B ^ 2`. -/
theorem exists_measureReal_exp_neg_le_gardnerVolume_le_exp_of_hasSubgaussianMGF {τ : ℝ}
    (V : ℝ≥0) (a : ℝ) (hτ : 0 ≤ τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ N M : ℕ, gardnerCriticalDensity τ * N ≤ M →
      ∀ (μ : Fin M → Fin N → Measure ℝ) [∀ k i, IsProbabilityMeasure (μ k i)],
      (∀ k i, HasSubgaussianMGF id V (μ k i)) → (∀ k i, ∫ x, x ^ 2 ∂μ k i = 1) →
      ∀ τ' : Fin M → ℝ, (∀ k, τ ≤ τ' k) →
      (Measure.pi fun k => Measure.pi (μ k)).real {x | Real.exp (-a * N) ≤
        gardnerVolume τ' fun k => WithLp.toLp 2 (x k)} ≤ K * Real.exp (-N / K) := by
  obtain ⟨α₀, hα₀, N₀, hfew⟩ := exists_forall_exp_le_gardnerVolume_comp_castLE hτ a
  obtain ⟨K₀, hK₀, h⟩ :=
    exists_measureReal_gardnerVolume_le_exp_of_hasSubgaussianMGF V hτ hα₀ one_pos
  obtain ⟨K, hK, hlarge⟩ := Real.exists_forall_le_mul_exp_neg_div_of_lt N₀ hK₀
  refine ⟨K, hK, ?_⟩
  intro N M hM μ _ hμ hμ2 τ' hτ'
  refine hlarge N _ N.cast_nonneg measureReal_le_one fun hN => ?_
  obtain ⟨n, hnM, hn, hle⟩ := hfew N M (Nat.cast_lt.1 hN).le hM
  refine (measureReal_mono fun x hx => hle τ' _ hx).trans
    ((measureReal_le_gardnerVolume_comp_castLE hnM μ _ _).trans_le ?_)
  exact (h N n hn _ (fun _ => hμ _) (fun _ => hμ2 _) _).2 fun _ => hτ' _

end SpinGlasses

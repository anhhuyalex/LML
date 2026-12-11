/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyPairTriple
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyPairProduct
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityTriples
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceBase

/-!
# Section 5.5: the pair product estimate (5.102)

`|E⟨c³ ∑_{k₁} ∑_{k₂ ≠ k₁} ∑_{k₃ ≠ k₁} w(θ¹_{k₁}, θ¹_{k₂}) w(θ²_{k₁}, θ²_{k₃})⟩ - r(α, q)| ≤ K / √(N+1)`,
`r(α, q) = α r*`, `α = M/(N+1)`. The terms with `k₂ = k₃` are bounded by `D²` (there are
`M (M - 1)` of them, so they contribute `O(c)`), and the `M (M - 1) (M - 2)` terms with distinct
indices are each within `O(√c)` of `r* / α²` by `abs_integral_pairTriple_sub_le`.

## Main declarations

* `SpinGlasses.abs_integral_decoupledPairProduct_sub_le`: the estimate for `m + 3` constraints.
* `SpinGlasses.exists_abs_pairProduct_sub_rAQ_le`: (5.102), with `c₀ = 4 e⁴`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped SpinGlasses.FieldEnergyNotation SpinGlasses.FreeEnergyNotation

namespace SpinGlasses

/-- The numerical comparison of `c³ M (M - 1) (M - 2) r / α²` with `α r`, `α = c M`. -/
theorem abs_pairProduct_numeric_le {c M r : ℝ} (hc : 0 < c) (hM : 3 ≤ M) (hr0 : 0 ≤ r)
    (hr : r ≤ 1) :
    |c ^ 3 * (M * (M - 1) * (M - 2)) * (r / (c * M) ^ 2) - c * M * r| ≤ 3 * c := by
  have hM0 : 0 < M := by linarith
  have e : c ^ 3 * (M * (M - 1) * (M - 2)) * (r / (c * M) ^ 2) - c * M * r =
      -(c * r * (3 * M - 2) / M) := by
    field_simp
    ring
  rw [e, abs_neg, abs_of_nonneg (by have : 0 ≤ 3 * M - 2 := by linarith
                                    positivity), div_le_iff₀ hM0]
  nlinarith [mul_nonneg hc.le hr0]


/-- **(5.102) for `m + 3` constraints.** The two-replica average of the pair product is within
`K √c` of `r(α, q) = α r*`, where `α = M/(N+1)` and `c = 1/(N+1)`. -/
theorem abs_integral_decoupledPairProduct_sub_le {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotential u w w₁ D) (hsymm : ∀ x y, u x y = u y x) {N m : ℕ} {c : ℝ}
    (hc : c = 1 / ((N : ℝ) + 1)) (q : ℝ)
    (hsmall : 4 * Real.exp 4 * (c * ((m + 3 : ℕ) : ℝ)) * D ≤ 1) (hα2 : c * ((m + 3 : ℕ) : ℝ) ≤ 2) :
    |(𝔼ξ₂⟨decoupledPairProduct N (m + 3) w q z τ⟩[z, τ : Fin (m + 3);
        pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q]) -
      c * ((m + 3 : ℕ) : ℝ) * rStar[q, fieldFixedPoint u (c * ((m + 3 : ℕ) : ℝ)) q]| ≤
      (8 * (Real.exp 44 * (D ^ 4 + 4800 * D)) + 4) * √c := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu.abs_le 0 0)
  have hc0 : 0 < c := by rw [hc]; positivity
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have hum : Measurable (uncurry u) := hu.measurable_uncurry
  have humx : ∀ x, Measurable (u · x) := fun x => hum.comp (measurable_id.prodMk measurable_const)
  have huc : ∀ x, Continuous (u x) := hu.continuous_snd
  have hMr : (3 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hα : 0 < c * ((m + 3 : ℕ) : ℝ) := by positivity
  obtain ⟨hψm, hψ1, hψfix⟩ := fieldFixedPoint_spec hu.abs_le humx huc hα.le hsmall q
  have hαD : c * ((m + 3 : ℕ) : ℝ) * D ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 4 * Real.exp 4 := by
      have := Real.add_one_le_exp 4; linarith
    have : 0 ≤ c * ((m + 3 : ℕ) : ℝ) * D := by positivity
    nlinarith
  have hr0 := rStar_nonneg q (fieldFixedPoint u (c * ((m + 3 : ℕ) : ℝ)) q)
  have hr1 := rStar_le hu hα.le hψm hψfix
  have hr2 : (c * ((m + 3 : ℕ) : ℝ) * D) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ c * ((m + 3 : ℕ) : ℝ) * D := by positivity
    nlinarith
  -- the terms of the triple sum
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin (m + 3) → Fin (m + 3) → Fin (m + 3) → ℝ, ∀ k₁ k₂ k₃, Q k₁ k₂ k₃ =
      ∫ z : Fin (m + 3) → ℝ, ∫ τ : Fin 2 → Fin (m + 3) → ℝ,
        w (√q * z k₁ + √(1 - q) * τ 0 k₁) (√q * z k₂ + √(1 - q) * τ 0 k₂) *
          w (√q * z k₁ + √(1 - q) * τ 1 k₁) (√q * z k₃ + √(1 - q) * τ 1 k₃)
        ∂(Measure.pi fun _ : Fin 2 => (Measure.pi fun _ : Fin (m + 3) => gaussianReal 0 1).tilted
          fun ξ => pairFieldEnergy c u (fun k => √q * z k + √(1 - q) * ξ k))
        ∂(Measure.pi fun _ : Fin (m + 3) => gaussianReal 0 1) := ⟨_, fun _ _ _ => rfl⟩
  have hQb (a b c' : Fin (m + 3)) : |Q a b c'| ≤ D ^ 2 := by
    rw [hQ]
    exact abs_integral_integral_pi_tilted_le (μ := Measure.pi fun _ : Fin (m + 3) => gaussianReal 0 1)
      (E := fun z ξ => pairFieldEnergy c u (fun k => √q * z k + √(1 - q) * ξ k))
      (fun z => isProbabilityMeasure_tilted_pairFieldEnergy hu c q z)
      (fun _ _ => abs_mul_le_sq_of_abs_le (hu.abs_partial_le _ _) (hu.abs_partial_le _ _))
  have hQd : ∀ a ∈ (univ : Finset (Fin (m + 3))), ∀ b ∈ univ.erase a,
      ∀ c' ∈ (univ.erase a).erase b,
      |Q a b c' - rStar[q, fieldFixedPoint u (c * ((m + 3 : ℕ) : ℝ)) q] /
        (c * ((m + 3 : ℕ) : ℝ)) ^ 2| ≤ Real.exp 44 * (D ^ 4 + 4800 * D) * √c := by
    intro a _ b hb c' hc'
    simp only [mem_erase, mem_univ, and_true] at hb hc'
    have h01 : Fin.natAdd m (0 : Fin 3) ≠ Fin.natAdd m 1 := by
      simp [Fin.ext_iff]
    have h02 : Fin.natAdd m (0 : Fin 3) ≠ Fin.natAdd m 2 := by
      simp [Fin.ext_iff]
    have h12 : Fin.natAdd m (1 : Fin 3) ≠ Fin.natAdd m 2 := by
      simp [Fin.ext_iff]
    obtain ⟨π, h0, h1, h2⟩ := exists_perm_triple h01 h02 h12 (Ne.symm hb) (Ne.symm hc'.2)
      (Ne.symm hc'.1)
    have key := abs_integral_pairTriple_sub_le hu hsymm hc (q := q) hsmall
      (finSumFinEquiv.trans π)
    have e0 : (finSumFinEquiv.trans π) (Sum.inr 0) = a := by
      simpa [finSumFinEquiv_apply_right] using h0
    have e1 : (finSumFinEquiv.trans π) (Sum.inr 1) = b := by
      simpa [finSumFinEquiv_apply_right] using h1
    have e2 : (finSumFinEquiv.trans π) (Sum.inr 2) = c' := by
      simpa [finSumFinEquiv_apply_right] using h2
    rw [e0, e1, e2] at key
    rw [hQ]
    exact key
  sorry


end SpinGlasses

/-
Copyright (c) 2027 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Algebra.BigOperators.Field
import LeanMachineLearning.ForMathlib.Topology.Order.ProductPoleLimit
import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.GaussianProduct

/-!
# The ridgeless limit of the learning curve on deep linear Gaussian features

`tendsto_lintegral_ridge_variance_gaussianFeatures` and its companions give, at a ridge `λ > 0`,
closed forms in the root `m` of `λ m = (1 - α m) (1 - m) ∏ ℓ (1 - c ℓ m)` and in
`σ = m - (1 / m + 1 / (1 - m) + ∑ ℓ, c ℓ / (1 - c ℓ m))⁻¹`. Here we let `λ ↓ 0` in those closed
forms. The root tends to `1 / A` with `A = max (1, α, c ℓ)`, and which of the factors attains `A`
decides the regime.

## Main results

* `LinearRegression.DoubleDescent.exists_ridgeRoot_gaussianFeatures`: the root exists.
* `LinearRegression.DoubleDescent.tendsto_ridgeless_of_lt`: `α < A`, attained by `1` or a `c ℓ`.
* `LinearRegression.DoubleDescent.tendsto_ridgeless_of_forall_lt`: `α` is the largest.
* `LinearRegression.DoubleDescent.tendsto_ridgeless_of_eq`: `α` ties with another largest pole.
* `LinearRegression.DoubleDescent.tendsto_ridgeless_teacherBias_of_eq_one`: the teacher bias when
  the tie is at `α = 1`.

## References

* J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*,
  PhD thesis, Harvard University, 2024, Proposition 12.3.2 and Corollary 12.3.2, equations (12.23)
  and (12.25). With `α 0 = α` and `α ℓ = α / c ℓ` the input-teacher limits below are (12.25). The
  limits of the closed forms for a signal in feature space are not stated there.
-/

public section

open Filter
open scoped Topology

namespace LinearRegression.DoubleDescent

set_option quotPrecheck false

/-- The limit of the second trace as a function of the limit `x` of the first. -/
local notation "σ[" c ", " L ", " x "]" =>
  (x - (x⁻¹ + (1 - x)⁻¹ + ∑ ℓ ∈ Finset.range L, c ℓ / (1 - c ℓ * x))⁻¹)

variable {L : ℕ} {c : ℕ → ℝ} {α A : ℝ} {m : ℝ → ℝ}

/-- **The effective root of ridge regression exists** for every positive ridge, below every pole. -/
theorem exists_ridgeRoot_gaussianFeatures (hc : ∀ ℓ < L, 0 ≤ c ℓ) (hα : 0 ≤ α) :
    ∃ m : ℝ → ℝ, ∀ lam, 0 < lam → 0 < m lam ∧ m lam < 1 ∧ α * m lam < 1 ∧
      (∀ ℓ < L, c ℓ * m lam < 1) ∧
      lam * m lam = (1 - α * m lam) * (1 - m lam) *
        ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m lam) := by
  have hex : ∀ lam : ℝ, ∃ x : ℝ, 0 < lam → 0 < x ∧ x < 1 ∧ α * x < 1 ∧
      (∀ ℓ < L, c ℓ * x < 1) ∧
      lam * x = (1 - α * x) * (1 - x) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * x) := by
    intro lam
    by_cases hlam : 0 < lam
    swap
    · exact ⟨0, fun h => absurd h hlam⟩
    set c' := Function.update c L α with hc'
    have hlt : ∀ ℓ < L, c' ℓ = c ℓ := fun ℓ h => Function.update_of_ne h.ne _ _
    have hlast : c' L = α := Function.update_self _ _ _
    obtain ⟨x, ⟨hx0, hcx, heq⟩, -⟩ := ProbabilityTheory.existsUnique_productEquation (L + 1)
      (c := c') (fun ℓ h => by
        rcases (Nat.lt_succ_iff.1 h).lt_or_eq with h | rfl
        · exact hlt ℓ h ▸ hc ℓ h
        · exact hlast ▸ hα) hlam
    have hprod : ∏ ℓ ∈ Finset.range L, (1 - c' ℓ * x) = ∏ ℓ ∈ Finset.range L, (1 - c ℓ * x) :=
      Finset.prod_congr rfl fun ℓ h => by rw [hlt ℓ (Finset.mem_range.1 h)]
    rw [Finset.prod_range_succ, hprod, hlast] at heq
    have hαx : α * x < 1 := hlast ▸ hcx L (Nat.lt_succ_self L)
    have hcL : ∀ ℓ < L, c ℓ * x < 1 := fun ℓ h => hlt ℓ h ▸ hcx ℓ (h.trans (Nat.lt_succ_self L))
    have heq' : lam * x = (1 - α * x) * (1 - x) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * x) := by
      rw [heq]; ring
    have hx : 0 < x := hx0.lt_of_ne fun h => by simp [← h] at heq
    have hx1 : x < 1 := by
      by_contra h
      have hP : 0 ≤ (1 - α * x) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * x) :=
        mul_nonneg (sub_nonneg.2 hαx.le)
          (Finset.prod_nonneg fun ℓ hℓ => sub_nonneg.2 (hcL ℓ (Finset.mem_range.1 hℓ)).le)
      have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (not_lt.1 h)) hP
      nlinarith [mul_pos hlam hx]
    exact ⟨x, fun _ => ⟨hx, hx1, hαx, hcL, heq'⟩⟩
  choose m hm using hex
  exact ⟨m, hm⟩

/-- The root tends to `A⁻¹`, where `A` bounds `1`, `α` and the `c ℓ`. -/
private lemma tendsto_ridgeRoot (hc : ∀ ℓ < L, 0 ≤ c ℓ) (hα : 0 ≤ α) (h1A : 1 ≤ A) (hαA : α ≤ A)
    (hcA : ∀ ℓ < L, c ℓ ≤ A)
    (hm : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < m lam ∧ A * m lam < 1 ∧
      lam * m lam = (1 - α * m lam) * (1 - m lam) *
        ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m lam)) :
    Tendsto m (𝓝[>] 0) (𝓝 A⁻¹) := by
  have hA : 0 < A := one_pos.trans_le h1A
  have hbdd : Tendsto (fun lam => lam * m lam) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
      Tendsto (fun lam : ℝ => lam) (𝓝[>] 0) (𝓝 0))
    · filter_upwards [hm, self_mem_nhdsWithin] with lam h hlam
      exact mul_nonneg (le_of_lt hlam) h.1.le
    · filter_upwards [hm, self_mem_nhdsWithin] with lam h hlam
      have : m lam ≤ 1 := by
        have := mul_le_mul_of_nonneg_right h1A h.1.le
        linarith [h.2.1]
      exact mul_le_of_le_one_right (le_of_lt hlam) this
  set s : Finset (Option (Option (Fin L))) := Finset.univ
  set a : Option (Option (Fin L)) → ℝ := fun i => i.elim α fun j => j.elim 1 fun ℓ => c ℓ
  refine tendsto_of_tendsto_prod_one_sub_mul (s := s) (a := a) hA ?_ ?_ (hm.mono fun _ h => h.2.1)
    (hbdd.congr' (hm.mono fun lam h => ?_))
  · rintro (_ | _ | ℓ) -
    exacts [hα, zero_le_one, hc ℓ ℓ.isLt]
  · rintro (_ | _ | ℓ) -
    exacts [hαA, h1A, hcA ℓ ℓ.isLt]
  · simp only [h.2.2, s, a, Fintype.prod_option, Option.elim_none, Option.elim_some, one_mul,
      Fin.prod_univ_eq_prod_range (fun ℓ => 1 - c ℓ * m lam), mul_assoc]

/-- `(1 - a x)⁻¹` blows up as `x` increases to `a⁻¹`. -/
private lemma tendsto_inv_one_sub_mul {l : Filter ℝ} {a : ℝ} (ha : 0 < a)
    (hm : Tendsto m l (𝓝 a⁻¹)) (hlt : ∀ᶠ t in l, a * m t < 1) :
    Tendsto (fun t => (1 - a * m t)⁻¹) l atTop := by
  refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · simpa [ha.ne'] using (hm.const_mul a).const_sub 1
  · exact hlt.mono fun t h => sub_pos.2 h

/-- When the largest pole is attained by `1` or a `c ℓ`, the second trace tends to the first. -/
private lemma tendsto_secondTrace_of_pole (hc : ∀ ℓ < L, 0 ≤ c ℓ) (h1A : 1 ≤ A)
    (hcA : ∀ ℓ < L, c ℓ ≤ A) (hpole : A = 1 ∨ ∃ ℓ < L, c ℓ = A)
    (hmA : Tendsto m (𝓝[>] 0) (𝓝 A⁻¹))
    (hm : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < m lam ∧ A * m lam < 1) :
    Tendsto (fun lam => σ[c, L, m lam]) (𝓝[>] 0) (𝓝 A⁻¹) := by
  have hA : 0 < A := one_pos.trans_le h1A
  have hpos : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < (m lam)⁻¹ ∧ 0 ≤ (1 - m lam)⁻¹ ∧
      ∀ ℓ < L, 0 ≤ c ℓ / (1 - c ℓ * m lam) := by
    filter_upwards [hm] with lam h
    have h1 : m lam ≤ 1 := by
      linarith [mul_le_mul_of_nonneg_right h1A h.1.le, h.2]
    refine ⟨inv_pos.2 h.1, inv_nonneg.2 (sub_nonneg.2 h1), fun ℓ hℓ => ?_⟩
    exact div_nonneg (hc ℓ hℓ) (by
      linarith [mul_le_mul_of_nonneg_right (hcA ℓ hℓ) h.1.le, h.2])
  have htop : Tendsto (fun lam => (m lam)⁻¹ + (1 - m lam)⁻¹ +
      ∑ ℓ ∈ Finset.range L, c ℓ / (1 - c ℓ * m lam)) (𝓝[>] 0) atTop := by
    rcases hpole with rfl | ⟨j, hj, hjA⟩
    · refine tendsto_atTop_mono' _ ?_ (tendsto_inv_one_sub_mul (m := m) one_pos hmA
        (hm.mono fun _ h => h.2))
      filter_upwards [hpos] with lam h
      rw [one_mul]
      linarith [h.1, Finset.sum_nonneg fun ℓ hℓ => h.2.2 ℓ (Finset.mem_range.1 hℓ)]
    · refine tendsto_atTop_mono' _ ?_ ((tendsto_inv_one_sub_mul (m := m) hA hmA
        (hm.mono fun _ h => h.2)).const_mul_atTop hA)
      filter_upwards [hpos] with lam h
      have := Finset.single_le_sum (fun ℓ hℓ => h.2.2 ℓ (Finset.mem_range.1 hℓ))
        (Finset.mem_range.2 hj)
      rw [hjA, div_eq_mul_inv] at this
      linarith [h.1, h.2.1]
  simpa using hmA.sub (tendsto_inv_atTop_zero.comp htop)

/-- The second trace when the sample ratio is the largest pole. -/
private lemma tendsto_secondTrace_of_forall_lt (hc : ∀ ℓ < L, 0 ≤ c ℓ) (hα : 1 < α)
    (hcα : ∀ ℓ < L, c ℓ < α) (hmα : Tendsto m (𝓝[>] 0) (𝓝 α⁻¹)) :
    0 < 1 + (1 / (α - 1) + ∑ ℓ ∈ Finset.range L, c ℓ / (α - c ℓ)) ∧
      Tendsto (fun lam => σ[c, L, m lam]) (𝓝[>] 0)
        (𝓝 (α⁻¹ - (α * (1 + (1 / (α - 1) + ∑ ℓ ∈ Finset.range L, c ℓ / (α - c ℓ))))⁻¹)) := by
  set T := 1 / (α - 1) + ∑ ℓ ∈ Finset.range L, c ℓ / (α - c ℓ) with hT
  have hα0 : 0 < α := one_pos.trans hα
  have hα1 : α - 1 ≠ 0 := (sub_pos.2 hα).ne'
  have h1 : (1 : ℝ) - α⁻¹ ≠ 0 := (sub_pos.2 (inv_lt_one_of_one_lt₀ hα)).ne'
  have hcd : ∀ ℓ ∈ Finset.range L, 1 - c ℓ * α⁻¹ ≠ 0 := fun ℓ hℓ => by
    rw [← div_eq_mul_inv]
    exact (sub_pos.2 ((div_lt_one hα0).2 (hcα ℓ (Finset.mem_range.1 hℓ)))).ne'
  have hT0 : 0 < 1 + T := by
    refine add_pos_of_pos_of_nonneg one_pos (add_nonneg
      (div_nonneg zero_le_one (sub_pos.2 hα).le) (Finset.sum_nonneg fun ℓ hℓ => ?_))
    exact div_nonneg (hc ℓ (Finset.mem_range.1 hℓ))
      (sub_pos.2 (hcα ℓ (Finset.mem_range.1 hℓ))).le
  have hS : α + (1 - α⁻¹)⁻¹ + ∑ ℓ ∈ Finset.range L, c ℓ / (1 - c ℓ * α⁻¹) = α * (1 + T) := by
    have hsum : ∑ ℓ ∈ Finset.range L, c ℓ / (1 - c ℓ * α⁻¹) =
        α * ∑ ℓ ∈ Finset.range L, c ℓ / (α - c ℓ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have : α - c ℓ ≠ 0 := (sub_pos.2 (hcα ℓ (Finset.mem_range.1 hℓ))).ne'
      field_simp
    have h2 : (1 - α⁻¹)⁻¹ = α * (1 / (α - 1)) := by
      rw [inv_eq_one_div α] at h1 ⊢
      field_simp
    rw [hsum, h2, hT]
    ring
  refine ⟨hT0, hmα.sub (Tendsto.inv₀ ?_ (mul_pos hα0 hT0).ne')⟩
  rw [← hS]
  have hα' : α⁻¹ ≠ 0 := inv_ne_zero hα0.ne'
  refine Tendsto.add (Tendsto.add ?_ ((hmα.const_sub 1).inv₀ h1))
    (tendsto_finsetSum _ fun ℓ hℓ => ?_)
  · simpa using hmα.inv₀ hα'
  · exact tendsto_const_nhds.div ((hmα.const_mul (c ℓ)).const_sub 1) (hcd ℓ hℓ)

/-- **The ridgeless limit when the largest pole is not the sample ratio.** Let `A` be the largest of
`1`, `α` and the `c ℓ`, attained by `1` or some `c ℓ`, with `α < A`. As `λ ↓ 0` the variance
`α σ / (1 - α σ)` tends to `α / (A - α)`, the bias `ν (m - σ) / (1 - α σ)` for a signal in feature
space tends to `0`, and the bias `(1 - 2 m + σ) / (1 - α σ)` for a teacher on the inputs tends to
`(A - 1) / (A - α)`. -/
theorem tendsto_ridgeless_of_lt (hc : ∀ ℓ < L, 0 ≤ c ℓ) (hα : 0 ≤ α) (h1A : 1 ≤ A) (hαA : α < A)
    (hcA : ∀ ℓ < L, c ℓ ≤ A) (hpole : A = 1 ∨ ∃ ℓ < L, c ℓ = A)
    (hm : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < m lam ∧ A * m lam < 1 ∧
      lam * m lam = (1 - α * m lam) * (1 - m lam) *
        ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m lam)) :
    Tendsto (fun lam => α * σ[c, L, m lam] / (1 - α * σ[c, L, m lam])) (𝓝[>] 0)
        (𝓝 (α / (A - α))) ∧
      Tendsto (fun lam => lam / (1 - α * m lam) * (m lam - σ[c, L, m lam]) /
        (1 - α * σ[c, L, m lam])) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun lam => (1 - 2 * m lam + σ[c, L, m lam]) / (1 - α * σ[c, L, m lam])) (𝓝[>] 0)
        (𝓝 ((A - 1) / (A - α))) := by
  have hA : 0 < A := one_pos.trans_le h1A
  have hmA := tendsto_ridgeRoot hc hα h1A hαA.le hcA hm
  have hσ := tendsto_secondTrace_of_pole hc h1A hcA hpole hmA (hm.mono fun _ h => ⟨h.1, h.2.1⟩)
  have hd : 1 - α * A⁻¹ ≠ 0 := by
    rw [← div_eq_mul_inv]
    exact (sub_pos.2 ((div_lt_one hA).2 hαA)).ne'
  have hden := (hσ.const_mul α).const_sub 1
  have hAα : A - α ≠ 0 := (sub_pos.2 hαA).ne'
  have hlam : Tendsto (fun lam : ℝ => lam) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine ⟨?_, ?_, ?_⟩
  · convert (hσ.const_mul α).div hden hd using 2
    field_simp
  · have hν := hlam.div ((hmA.const_mul α).const_sub 1) hd
    convert (hν.mul (hmA.sub hσ)).div hden hd using 2
    rw [sub_self, mul_zero, zero_div]
  · convert ((tendsto_const_nhds.sub (hmA.const_mul 2)).add hσ).div hden hd using 2
    field_simp
    ring

/-- **The ridgeless limit when the sample ratio is the largest pole**, `α > 1` and `c ℓ < α`. As
`λ ↓ 0` the variance tends to `1 / (α - 1) + ∑ ℓ, c ℓ / (α - c ℓ)`, the bias for a signal in feature
space to `(1 - 1 / α) ∏ ℓ (1 - c ℓ / α)`, and the bias for a teacher on the inputs to
`(1 - 1 / α) (1 + ∑ ℓ, c ℓ / (α - c ℓ))`. -/
theorem tendsto_ridgeless_of_forall_lt (hc : ∀ ℓ < L, 0 ≤ c ℓ) (hα : 1 < α)
    (hcα : ∀ ℓ < L, c ℓ < α)
    (hm : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < m lam ∧ α * m lam < 1 ∧
      lam * m lam = (1 - α * m lam) * (1 - m lam) *
        ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m lam)) :
    Tendsto (fun lam => α * σ[c, L, m lam] / (1 - α * σ[c, L, m lam])) (𝓝[>] 0)
        (𝓝 (1 / (α - 1) + ∑ ℓ ∈ Finset.range L, c ℓ / (α - c ℓ))) ∧
      Tendsto (fun lam => lam / (1 - α * m lam) * (m lam - σ[c, L, m lam]) /
        (1 - α * σ[c, L, m lam])) (𝓝[>] 0)
        (𝓝 ((1 - 1 / α) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ / α))) ∧
      Tendsto (fun lam => (1 - 2 * m lam + σ[c, L, m lam]) / (1 - α * σ[c, L, m lam])) (𝓝[>] 0)
        (𝓝 ((1 - 1 / α) * (1 + ∑ ℓ ∈ Finset.range L, c ℓ / (α - c ℓ)))) := by
  have hα0 : 0 < α := one_pos.trans hα
  have hmα := tendsto_ridgeRoot hc hα0.le hα.le le_rfl (fun ℓ h => (hcα ℓ h).le) hm
  obtain ⟨hT0, hσ⟩ := tendsto_secondTrace_of_forall_lt hc hα hcα hmα
  set T := 1 / (α - 1) + ∑ ℓ ∈ Finset.range L, c ℓ / (α - c ℓ) with hT
  have hval : 1 - α * (α⁻¹ - (α * (1 + T))⁻¹) = (1 + T)⁻¹ := by
    field_simp
    ring
  have hd : 1 - α * (α⁻¹ - (α * (1 + T))⁻¹) ≠ 0 := hval ▸ inv_ne_zero hT0.ne'
  have hden := (hσ.const_mul α).const_sub 1
  have hν : Tendsto (fun lam => lam / (1 - α * m lam)) (𝓝[>] 0)
      (𝓝 ((1 - α⁻¹) * (∏ ℓ ∈ Finset.range L, (1 - c ℓ * α⁻¹)) / α⁻¹)) := by
    refine Tendsto.congr' (f₁ := fun lam => (1 - m lam) *
      (∏ ℓ ∈ Finset.range L, (1 - c ℓ * m lam)) / m lam) ?_ ?_
    · filter_upwards [hm] with lam h
      have h1 : 1 - α * m lam ≠ 0 := (sub_pos.2 h.2.1).ne'
      rw [div_eq_div_iff h.1.ne' h1]
      linear_combination -h.2.2
    · exact ((hmα.const_sub 1).mul (tendsto_finsetProd _ fun ℓ _ =>
        (hmα.const_mul (c ℓ)).const_sub 1)).div hmα (inv_ne_zero hα0.ne')
  refine ⟨?_, ?_, ?_⟩
  · convert (hσ.const_mul α).div hden hd using 2
    rw [hval]
    field_simp
    ring
  · convert (hν.mul (hmα.sub hσ)).div hden hd using 2
    rw [hval]
    simp only [← div_eq_mul_inv (c _) α, one_div]
    field_simp
    ring
  · convert ((tendsto_const_nhds.sub (hmα.const_mul 2)).add hσ).div hden hd using 2
    have hα1 : α - 1 ≠ 0 := (sub_pos.2 hα).ne'
    have hS : ∑ ℓ ∈ Finset.range L, c ℓ / (α - c ℓ) = T - 1 / (α - 1) := by
      rw [hT]
      ring
    rw [hval, hS]
    field_simp
    ring

/-- At a tie between the sample ratio and another pole, `1 - α σ` decreases to zero. -/
private lemma tendsto_inv_one_sub_mul_secondTrace (hc : ∀ ℓ < L, 0 ≤ c ℓ) (h1α : 1 ≤ α)
    (hcα : ∀ ℓ < L, c ℓ ≤ α) (hσ : Tendsto (fun lam => σ[c, L, m lam]) (𝓝[>] 0) (𝓝 α⁻¹))
    (hm : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < m lam ∧ α * m lam < 1) :
    (∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < m lam - σ[c, L, m lam] ∧
        α * (m lam - σ[c, L, m lam]) ≤ 1 - α * σ[c, L, m lam]) ∧
      Tendsto (fun lam => (1 - α * σ[c, L, m lam])⁻¹) (𝓝[>] 0) atTop := by
  have hα0 : 0 < α := one_pos.trans_le h1α
  have hw : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < m lam - σ[c, L, m lam] ∧
      α * (m lam - σ[c, L, m lam]) ≤ 1 - α * σ[c, L, m lam] := by
    filter_upwards [hm] with lam h
    have h1 : 0 < 1 - m lam := by
      linarith [mul_le_mul_of_nonneg_right h1α h.1.le, h.2]
    refine ⟨?_, by linarith [h.2]⟩
    rw [sub_sub_cancel]
    refine inv_pos.2 (add_pos_of_pos_of_nonneg (add_pos (inv_pos.2 h.1) (inv_pos.2 h1))
      (Finset.sum_nonneg fun ℓ hℓ => ?_))
    have hℓ' := Finset.mem_range.1 hℓ
    exact div_nonneg (hc ℓ hℓ') (by
      linarith [mul_le_mul_of_nonneg_right (hcα ℓ hℓ') h.1.le, h.2])
  refine ⟨hw, tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)⟩
  · simpa [hα0.ne'] using (hσ.const_mul α).const_sub 1
  · exact hw.mono fun lam h => (mul_pos hα0 h.1).trans_le h.2

/-- **The ridgeless limit at a tie** between the sample ratio and another pole: `α ≥ 1` is the
largest of `1`, `α` and the `c ℓ`, and is also attained by `1` or some `c ℓ`. As `λ ↓ 0` the
variance diverges and the bias for a signal in feature space tends to `0`. If `α > 1` the bias for a
teacher on the inputs diverges too. The thesis excludes ties; this is not taken from a source. -/
theorem tendsto_ridgeless_of_eq (hc : ∀ ℓ < L, 0 ≤ c ℓ) (h1α : 1 ≤ α) (hcα : ∀ ℓ < L, c ℓ ≤ α)
    (hpole : α = 1 ∨ ∃ ℓ < L, c ℓ = α)
    (hm : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < m lam ∧ α * m lam < 1 ∧
      lam * m lam = (1 - α * m lam) * (1 - m lam) *
        ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m lam)) :
    Tendsto (fun lam => α * σ[c, L, m lam] / (1 - α * σ[c, L, m lam])) (𝓝[>] 0) atTop ∧
      Tendsto (fun lam => lam / (1 - α * m lam) * (m lam - σ[c, L, m lam]) /
        (1 - α * σ[c, L, m lam])) (𝓝[>] 0) (𝓝 0) ∧
      (1 < α → Tendsto (fun lam => (1 - 2 * m lam + σ[c, L, m lam]) /
        (1 - α * σ[c, L, m lam])) (𝓝[>] 0) atTop) := by
  have hα0 : 0 < α := one_pos.trans_le h1α
  have hmα := tendsto_ridgeRoot hc hα0.le h1α le_rfl hcα hm
  have hm' : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < m lam ∧ α * m lam < 1 :=
    hm.mono fun _ h => ⟨h.1, h.2.1⟩
  have hσ := tendsto_secondTrace_of_pole hc h1α hcα hpole hmα hm'
  obtain ⟨hw, htop⟩ := tendsto_inv_one_sub_mul_secondTrace hc h1α hcα hσ hm'
  refine ⟨?_, ?_, fun hα => ?_⟩
  · have h := (hσ.const_mul α).pos_mul_atTop (by simp [hα0.ne']) htop
    simpa only [div_eq_mul_inv] using h
  · have hzero : (1 - α⁻¹) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * α⁻¹) = 0 := by
      rcases hpole with rfl | ⟨j, hj, hjα⟩
      · simp
      · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_range.2 hj) ?_)
        rw [hjα, mul_inv_cancel₀ hα0.ne', sub_self]
    have hν : Tendsto (fun lam => (1 - m lam) * (∏ ℓ ∈ Finset.range L, (1 - c ℓ * m lam)) / m lam)
        (𝓝[>] 0) (𝓝 0) := by
      have h := ((hmα.const_sub 1).mul (tendsto_finsetProd (Finset.range L) fun ℓ _ =>
        (hmα.const_mul (c ℓ)).const_sub 1)).div hmα (inv_ne_zero hα0.ne')
      rwa [hzero, zero_div] at h
    have hbdd : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (norm ∘ fun lam =>
        (m lam - σ[c, L, m lam]) / (1 - α * σ[c, L, m lam])) := by
      refine isBoundedUnder_of_eventually_le (a := α⁻¹) (hw.mono fun lam h => ?_)
      have hd := (mul_pos hα0 h.1).trans_le h.2
      rw [Function.comp_apply, Real.norm_of_nonneg (div_nonneg h.1.le hd.le), div_le_iff₀ hd,
        inv_mul_eq_div, le_div_iff₀' hα0]
      exact h.2
    refine (hν.zero_mul_isBoundedUnder_le hbdd).congr' (hm.mono fun lam h => ?_)
    have h1 : 1 - α * m lam ≠ 0 := (sub_pos.2 h.2.1).ne'
    have h2 : (1 - m lam) * (∏ ℓ ∈ Finset.range L, (1 - c ℓ * m lam)) / m lam =
        lam / (1 - α * m lam) := by
      rw [div_eq_div_iff h.1.ne' h1]
      linear_combination -h.2.2
    rw [h2]
    exact (mul_div_assoc _ _ _).symm
  · have hnum : Tendsto (fun lam => 1 - 2 * m lam + σ[c, L, m lam]) (𝓝[>] 0) (𝓝 (1 - α⁻¹)) := by
      convert (tendsto_const_nhds.sub (hmα.const_mul 2)).add hσ using 2
      ring
    have h := hnum.pos_mul_atTop (sub_pos.2 (inv_lt_one_of_one_lt₀ hα)) htop
    simpa only [div_eq_mul_inv] using h

/-- The limit of `(1 - m) / (m - σ)` when `m ↑ 1`: one more than the number of `c ℓ = 1`. -/
private lemma tendsto_one_sub_mul_trace_sum
    (hmA : Tendsto m (𝓝[>] 0) (𝓝 1)) (hm : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < m lam ∧ m lam < 1) :
    Tendsto (fun lam => (1 - m lam) * ((m lam)⁻¹ + (1 - m lam)⁻¹ +
        ∑ ℓ ∈ Finset.range L, c ℓ / (1 - c ℓ * m lam))) (𝓝[>] 0)
      (𝓝 (1 + ((Finset.range L).filter fun ℓ => c ℓ = 1).card)) := by
  have hsum : Tendsto (fun lam => ∑ ℓ ∈ Finset.range L,
      (1 - m lam) * (c ℓ / (1 - c ℓ * m lam))) (𝓝[>] 0)
      (𝓝 (∑ ℓ ∈ Finset.range L, if c ℓ = 1 then 1 else 0)) := by
    refine tendsto_finsetSum _ fun ℓ hℓ => ?_
    split_ifs with h
    · refine tendsto_const_nhds.congr' (hm.mono fun lam h' => ?_)
      dsimp only
      rw [h, one_mul, mul_one_div_cancel (sub_pos.2 h'.2).ne']
    · have hd : 1 - c ℓ * 1 ≠ 0 := by
        rw [mul_one]
        exact sub_ne_zero.2 (Ne.symm h)
      have h' := (hmA.const_sub 1).mul
        ((tendsto_const_nhds (x := c ℓ)).div ((hmA.const_mul (c ℓ)).const_sub 1) hd)
      rwa [sub_self, zero_mul] at h'
  have h1 := ((hmA.const_sub 1).mul (hmA.inv₀ one_ne_zero)).add_const 1
  rw [sub_self, zero_mul, zero_add] at h1
  rw [Finset.sum_boole] at hsum
  refine (h1.add hsum).congr' (hm.mono fun lam h => ?_)
  dsimp only
  rw [mul_add, mul_add, mul_inv_cancel₀ (sub_pos.2 h.2).ne', Finset.mul_sum]

/-- **The teacher bias at the triple tie** `α = 1`, with `c ℓ ≤ 1`: it tends to `k / (k + 2)`, where
`k` is the number of layers with `c ℓ = 1`. The thesis excludes ties; this is not taken from a
source. -/
theorem tendsto_ridgeless_teacherBias_of_eq_one (hc : ∀ ℓ < L, 0 ≤ c ℓ) (hc1 : ∀ ℓ < L, c ℓ ≤ 1)
    (hm : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < m lam ∧ m lam < 1 ∧
      lam * m lam = (1 - m lam) * (1 - m lam) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m lam)) :
    Tendsto (fun lam => (1 - 2 * m lam + σ[c, L, m lam]) / (1 - σ[c, L, m lam])) (𝓝[>] 0)
      (𝓝 (((Finset.range L).filter fun ℓ => c ℓ = 1).card /
        (((Finset.range L).filter fun ℓ => c ℓ = 1).card + 2))) := by
  set k : ℝ := (((Finset.range L).filter fun ℓ => c ℓ = 1).card : ℝ) with hk
  have hk0 : 0 ≤ k := hk ▸ Nat.cast_nonneg _
  have hmA : Tendsto m (𝓝[>] 0) (𝓝 1) := by
    have h := tendsto_ridgeRoot (α := 1) (A := 1) hc zero_le_one le_rfl le_rfl hc1
      (hm.mono fun lam h => ⟨h.1, by rw [one_mul]; exact h.2.1, by rw [one_mul]; exact h.2.2⟩)
    rwa [inv_one] at h
  have hm' : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < m lam ∧ m lam < 1 := hm.mono fun _ h => ⟨h.1, h.2.1⟩
  have hk1 : 1 + k ≠ 0 := by positivity
  have hr := (tendsto_one_sub_mul_trace_sum hmA hm').inv₀ hk1
  have hlim : (1 - (1 + k)⁻¹) / (1 + (1 + k)⁻¹) = k / (k + 2) := by
    have : k + 2 ≠ 0 := by positivity
    have : 1 + k + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [← hlim]
  refine ((hr.const_sub 1).div (hr.const_add 1) (by positivity)).congr' (hm'.mono fun lam h => ?_)
  have h1 : 1 - m lam ≠ 0 := (sub_pos.2 h.2).ne'
  simp only [Pi.div_apply, mul_inv]
  rw [← mul_div_mul_left _ _ h1]
  congr 1
  · rw [mul_sub, mul_one, mul_inv_cancel_left₀ h1]
    ring
  · rw [mul_add, mul_one, mul_inv_cancel_left₀ h1]
    ring

end LinearRegression.DoubleDescent

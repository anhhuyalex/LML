/-
Copyright (c) 2027 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.GaussianProductRidge
import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.SecondTraceOfFirst
import LeanMachineLearning.ForMathlib.Topology.Order.ProductRidge
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The second resolvent trace of a product of Gaussian matrices at a fixed ridge

Let `K = Yᵀ Y` for a normalised product `Y` of Gaussian layers, and let `m` solve the product
equation `λ m = (1 - m) ∏ (1 - c ℓ m)` at `λ > 0`, so that `tr (K (K + λ)⁻¹) / n₀ → m`. Then
`tr ((K (K + λ)⁻¹)²) / n₀ → m - (1 / m + 1 / (1 - m) + ∑ ℓ, c ℓ / (1 - c ℓ m))⁻¹` in probability.
The second trace is `F λ + λ F' λ` for `F` the first trace, it lies between difference quotients of
`F`, and the limit of `F` is the inverse of `m ↦ (1 - m) ∏ (1 - c ℓ m) / m`.

## Main results

* `ProbabilityTheory.exists_resolventLimit_productEquation`: the limit of the first trace is a
  differentiable function of the ridge near `λ`.
* `ProbabilityTheory.tendsto_measureReal_secondTrace_resolvent_gaussianProduct`

## References

* This formula is an elementary consequence of the product equation; see
  `ProbabilityTheory.existsUnique_productEquation` for the sources of that equation. It is used for
  the learning curve at a positive ridge of J. Zavatone-Veth, *Statistical mechanics of Bayesian
  inference and learning in neural networks*, PhD thesis, Harvard University, 2024,
  Proposition 12.3.1, derived there with replicas.
-/

public section

open Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator

namespace ProbabilityTheory

local notation "Γ[" n ", " L "]" => Measure.pi fun ℓ : Fin L =>
  Measure.pi fun _ : Fin (n (Fin.val ℓ + 1)) => Measure.pi fun _ : Fin (n (Fin.val ℓ)) =>
    gaussianReal 0 1

local notation "𝐊[" n ", " L ", " X "]" =>
  ((matrixProduct n L X)ᵀ * matrixProduct n L X)

/-- The limit of the first trace as a function of the ridge: a local inverse of the product
equation, differentiable at `λ`. -/
theorem exists_resolventLimit_productEquation {L : ℕ} {c : ℕ → ℝ} {m lam : ℝ}
    (hc : ∀ ℓ < L, 0 ≤ c ℓ) (hm : 0 < m) (hm1 : m < 1) (hcm : ∀ ℓ < L, c ℓ * m < 1) (hlam : 0 < lam)
    (heq : lam * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m)) :
    ∃ g : ℝ → ℝ, g lam = m ∧
      HasDerivAt g (-(lam * (m⁻¹ + (1 - m)⁻¹ +
        ∑ ℓ ∈ Finset.range L, c ℓ / (1 - c ℓ * m))))⁻¹ lam ∧
      ∀ᶠ t in 𝓝 lam, 0 < t ∧ 0 ≤ g t ∧ (∀ ℓ < L, c ℓ * g t < 1) ∧
        t * g t = (1 - g t) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * g t) := by
  set ρ := (1 - m) / m with hρdef
  have hρ : 0 < ρ := div_pos (sub_pos.2 hm1) hm
  have hg1 : (1 + ρ)⁻¹ = m := by
    rw [hρdef]
    have := hm.ne'
    field_simp
    ring
  have hd : HasStrictDerivAt (fun x : ℝ => (1 + x)⁻¹) (-m ^ 2) ρ := by
    have h := HasStrictDerivAt.comp ρ (hasStrictDerivAt_inv (x := 1 + ρ) (add_pos one_pos hρ).ne')
      ((hasStrictDerivAt_id ρ).const_add 1)
    refine h.congr_deriv ?_
    rw [mul_one, ← inv_pow, hg1]
  obtain ⟨r, hrlam, hr, hinv⟩ := exists_inverse_mul_prod_one_sub (s := Finset.range L) (a := c)
    (g := fun x : ℝ => (1 + x)⁻¹) (fun ℓ h => hc ℓ (Finset.mem_range.1 h)) hρ
    (fun ℓ h => by rw [hg1]; exact hcm ℓ (Finset.mem_range.1 h)) (neg_nonpos.2 (sq_nonneg m)) hd
  have hlamρ : ρ * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m) = lam := by
    rw [hρdef, div_mul_eq_mul_div, ← heq, mul_div_cancel_right₀ _ hm.ne']
  rw [hg1, hlamρ] at hrlam hr hinv
  have hgm : (1 + r lam)⁻¹ = m := by rw [hrlam, hg1]
  have hderiv : HasDerivAt (fun t => (1 + r t)⁻¹) (-(lam * (m⁻¹ + (1 - m)⁻¹ +
      ∑ ℓ ∈ Finset.range L, c ℓ / (1 - c ℓ * m))))⁻¹ lam := by
    refine (HasDerivAt.comp lam (h₂ := fun x : ℝ => (1 + x)⁻¹) (by rw [hrlam]; exact hd.hasDerivAt)
      hr.hasDerivAt).congr_deriv ?_
    have e : m⁻¹ + (1 - m)⁻¹ = (m * (1 - m))⁻¹ := by
      have := (sub_pos.2 hm1).ne'
      field_simp
      ring
    have hq : -ρ * -m ^ 2 = m * (1 - m) := by
      rw [hρdef]
      field_simp
    have := (sub_pos.2 hm1).ne'
    rw [hq, e, ← hlamρ, hρdef]
    field_simp
  refine ⟨fun t => (1 + r t)⁻¹, hgm, hderiv, ?_⟩
  have hcont : Tendsto r (𝓝 lam) (𝓝 ρ) := hrlam ▸ hr.hasDerivAt.continuousAt
  have hc1 : ∀ᶠ t in 𝓝 lam, ∀ ℓ < L, c ℓ * (1 + r t)⁻¹ < 1 := by
    have h := (Finset.range L).eventually_all.2 fun ℓ hℓ =>
      (hderiv.continuousAt.tendsto.const_mul (c ℓ)).eventually_lt_const (u := 1)
        (by rw [hgm]; exact hcm ℓ (Finset.mem_range.1 hℓ))
    exact h.mono fun x hx ℓ hℓ => hx ℓ (Finset.mem_range.2 hℓ)
  filter_upwards [hinv, eventually_gt_nhds hlam, hcont.eventually (eventually_gt_nhds hρ), hc1]
    with t ht ht0 hr0 hgc
  have h1 : 0 < 1 + r t := add_pos one_pos hr0
  refine ⟨ht0, (inv_pos.2 h1).le, hgc, ?_⟩
  have e : r t * (1 + r t)⁻¹ = 1 - (1 + r t)⁻¹ := by
    field_simp
    ring
  refine (congrArg (· * (1 + r t)⁻¹) ht.symm).trans ?_
  rw [← e]
  ring

/-- **The second resolvent trace of a Gaussian product** at a fixed ridge `λ > 0`: if `m` solves
the product equation at `λ`, then `tr ((K (K + λ)⁻¹) ^ 2) / n₀` tends in probability to
`m - (1 / m + 1 / (1 - m) + ∑ ℓ, c ℓ / (1 - c ℓ m))⁻¹`. -/
theorem tendsto_measureReal_secondTrace_resolvent_gaussianProduct {n : ℕ → ℕ → ℕ} {L : ℕ}
    {c : ℕ → ℝ} {m lam ε : ℝ} (hc : ∀ ℓ < L, 0 < c ℓ)
    (hn0 : Tendsto (fun k => n k 0) atTop atTop)
    (hratio : ∀ ℓ < L, Tendsto (fun k => (n k 0 : ℝ) / n k (ℓ + 1)) atTop (𝓝 (c ℓ)))
    (hlam : 0 < lam) (hm : 0 < m) (hm1 : m < 1) (hcm : ∀ ℓ < L, c ℓ * m < 1)
    (heq : lam * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m)) (hε : 0 < ε) :
    Tendsto (fun k => (Γ[n k, L]).real {X | ε ≤
      |((𝐊[n k, L, X] * (𝐊[n k, L, X] + lam • 1)⁻¹) ^ 2).trace / n k 0 -
        (m - (m⁻¹ + (1 - m)⁻¹ + ∑ ℓ ∈ Finset.range L, c ℓ / (1 - c ℓ * m))⁻¹)|})
      atTop (𝓝 0) := by
  set D := m⁻¹ + (1 - m)⁻¹ + ∑ ℓ ∈ Finset.range L, c ℓ / (1 - c ℓ * m) with hDdef
  obtain ⟨g, hgm, hg, hsol⟩ :=
    exists_resolventLimit_productEquation (fun ℓ h => (hc ℓ h).le) hm hm1 hcm hlam heq
  set g' := (-(lam * D))⁻¹ with hg'
  have htarget : g lam + lam * g' = m - D⁻¹ := by
    have hD0 : D ≠ 0 := by
      refine (add_pos_of_pos_of_nonneg (add_pos (inv_pos.2 hm) (inv_pos.2 (sub_pos.2 hm1)))
        (Finset.sum_nonneg fun ℓ hℓ => div_nonneg (hc ℓ (Finset.mem_range.1 hℓ)).le
          (sub_pos.2 (hcm ℓ (Finset.mem_range.1 hℓ))).le)).ne'
    have hlam0 := hlam.ne'
    rw [hgm, hg']
    field_simp
    ring
  rw [← htarget]
  refine tendsto_measureReal_secondTrace_of_trace (fun k => Γ[n k, L])
    (M := fun k X => 𝐊[n k, L, X]) (fun k X => ?_)
    ((hn0.eventually_gt_atTop 0).mono fun k hk => Nat.cast_pos.2 hk) hlam hg
    (hsol.mono fun t h τ hτ => ?_) hε
  · simpa using posSemidef_conjTranspose_mul_self (matrixProduct (n k) L X)
  · exact tendsto_measureReal_of_le_abs_trace_resolvent_sub hc hn0 hratio h.1 h.2.1 h.2.2.1
      h.2.2.2 hτ _ (.of_forall fun _ _ hX => hX)

end ProbabilityTheory

/-
Copyright (c) 2027 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.GaussianProductRidge
import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.SecondTraceOfFirst
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.LogDeriv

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

/-- The ridge at which the product equation is solved by `x`. -/
local notation "Φ[" c ", " L ", " x "]" => ((1 - x) * (∏ ℓ ∈ Finset.range L, (1 - c ℓ * x)) / x)

/-- The derivative of the product equation solved for the ridge. -/
private lemma hasStrictDerivAt_productRidge {L : ℕ} {c : ℕ → ℝ} {m : ℝ} (hm : 0 < m) (hm1 : m < 1)
    (hcm : ∀ ℓ < L, c ℓ * m < 1) :
    HasStrictDerivAt (fun x => Φ[c, L, x])
      (-(Φ[c, L, m] * (m⁻¹ + (1 - m)⁻¹ + ∑ ℓ ∈ Finset.range L, c ℓ / (1 - c ℓ * m)))) m := by
  have h1 : 1 - m ≠ 0 := (sub_pos.2 hm1).ne'
  have h2 : ∀ ℓ ∈ Finset.range L, 1 - c ℓ * m ≠ 0 := fun ℓ hℓ =>
    (sub_pos.2 (hcm ℓ (Finset.mem_range.1 hℓ))).ne'
  have hprod : ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m) ≠ 0 := Finset.prod_ne_zero_iff.2 h2
  have hsmooth : ContDiffAt ℝ 1 (fun x => Φ[c, L, x]) m :=
    ((contDiffAt_const.sub contDiffAt_id).mul (contDiffAt_prod fun ℓ _ =>
      contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id))).div contDiffAt_id hm.ne'
  have hlin (a : ℝ) : HasDerivAt (fun x => 1 - a * x) (-a) m := by
    simpa using ((hasDerivAt_id m).const_mul a).const_sub 1
  have hd := ((hlin 1).fun_mul (HasDerivAt.fun_finsetProd (u := Finset.range L)
    (f := fun ℓ x => 1 - c ℓ * x) (x := m) fun ℓ _ => hlin (c ℓ))).fun_div (hasDerivAt_id m) hm.ne'
  simp only [one_mul, id_eq] at hd
  refine (hsmooth.hasStrictDerivAt hd one_ne_zero).congr_deriv ?_
  have hsum : ∑ ℓ ∈ Finset.range L, (∏ j ∈ (Finset.range L).erase ℓ, (1 - c j * m)) • -c ℓ =
      -((∏ ℓ ∈ Finset.range L, (1 - c ℓ * m)) *
        ∑ ℓ ∈ Finset.range L, c ℓ / (1 - c ℓ * m)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    rw [← Finset.mul_prod_erase _ _ hℓ, smul_eq_mul, mul_right_comm,
      mul_div_cancel₀ _ (h2 ℓ hℓ), mul_neg, mul_comm]
  rw [hsum]
  field_simp
  ring_nf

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
  have hΦm : Φ[c, L, m] = lam := by rw [← heq, mul_div_cancel_right₀ _ hm.ne']
  set D := m⁻¹ + (1 - m)⁻¹ + ∑ ℓ ∈ Finset.range L, c ℓ / (1 - c ℓ * m) with hDdef
  have hd := hasStrictDerivAt_productRidge hm hm1 hcm
  rw [hΦm] at hd
  have hD : 0 < lam * D := by
    refine mul_pos hlam (add_pos_of_pos_of_nonneg (add_pos (inv_pos.2 hm)
      (inv_pos.2 (sub_pos.2 hm1))) (Finset.sum_nonneg fun ℓ hℓ => ?_))
    exact div_nonneg (hc ℓ (Finset.mem_range.1 hℓ))
      (sub_pos.2 (hcm ℓ (Finset.mem_range.1 hℓ))).le
  have hne : -(lam * D) ≠ 0 := neg_ne_zero.2 hD.ne'
  set g := hd.localInverse (fun x => Φ[c, L, x]) _ m hne with hg
  have hgm : g lam = m := by
    rw [← hΦm]
    exact (hd.hasStrictFDerivAt_equiv hne).localInverse_apply_image
  have hderiv : HasStrictDerivAt g (-(lam * D))⁻¹ lam := by
    have h := hd.to_localInverse hne
    rwa [hΦm] at h
  refine ⟨g, hgm, hderiv.hasDerivAt, ?_⟩
  have hcont : Tendsto g (𝓝 lam) (𝓝 m) := hgm ▸ hderiv.hasDerivAt.continuousAt
  have hinv : ∀ᶠ t in 𝓝 lam, Φ[c, L, g t] = t := by
    rw [← hΦm]
    exact (hd.hasStrictFDerivAt_equiv hne).eventually_right_inverse
  have hc1 : ∀ᶠ x in 𝓝 m, ∀ ℓ < L, c ℓ * x < 1 := by
    have h := (Finset.range L).eventually_all.2 fun ℓ hℓ =>
      ((continuous_const_mul (c ℓ)).tendsto m).eventually_lt_const (u := 1)
        (hcm ℓ (Finset.mem_range.1 hℓ))
    exact h.mono fun x hx ℓ hℓ => hx ℓ (Finset.mem_range.2 hℓ)
  filter_upwards [hinv, eventually_gt_nhds hlam, hcont.eventually (eventually_gt_nhds hm),
    hcont.eventually hc1] with t ht ht0 hg0 hgc
  refine ⟨ht0, hg0.le, hgc, ?_⟩
  rw [div_eq_iff hg0.ne'] at ht
  exact ht.symm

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

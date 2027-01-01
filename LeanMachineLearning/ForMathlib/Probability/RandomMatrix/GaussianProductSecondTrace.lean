/-
Copyright (c) 2027 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.GaussianProductRidge
import LeanMachineLearning.ForMathlib.Analysis.Calculus.TwoPointSlope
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
  ring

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

/-- If the normalised first traces at five ridges are close to `g`, and the difference quotients of
`g` are close to `v`, then the normalised second trace is close to `v`. -/
private lemma abs_trace_sq_div_sub_lt_of_stencil {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℝ} (hM : M.PosSemidef) {g : ℝ → ℝ} {p lam δ τ v ε : ℝ} (hp : 0 < p)
    (hlam : 0 < lam) (hδ : 0 < δ) (hδlam : 2 * δ < lam) (hτ : τ = ε / 2 / (2 + 2 * (lam / δ)))
    (e0 : |(M * (M + lam • 1)⁻¹).trace / p - g lam| < τ)
    (e2 : |(M * (M + (lam + -2 * δ) • 1)⁻¹).trace / p - g (lam + -2 * δ)| < τ)
    (e1 : |(M * (M + (lam + -1 * δ) • 1)⁻¹).trace / p - g (lam + -1 * δ)| < τ)
    (e1' : |(M * (M + (lam + 1 * δ) • 1)⁻¹).trace / p - g (lam + 1 * δ)| < τ)
    (e2' : |(M * (M + (lam + 2 * δ) • 1)⁻¹).trace / p - g (lam + 2 * δ)| < τ)
    (hlo : |g lam - lam * (δ⁻¹ * (g (lam + -2 * δ) - g (lam + -1 * δ))) - v| < ε / 2)
    (hhi : |g lam - lam * (δ⁻¹ * (g (lam + 1 * δ) - g (lam + 2 * δ))) - v| < ε / 2) :
    |((M * (M + lam • 1)⁻¹) ^ 2).trace / p - v| < ε := by
  have hmem := hM.trace_sq_mul_inv_add_smul_one_mem (a0 := lam + -2 * δ) (a1 := lam + -1 * δ)
    (t := lam) (b0 := lam + 1 * δ) (b1 := lam + 2 * δ) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  rw [show lam + -1 * δ - (lam + -2 * δ) = δ by ring,
    show lam + 2 * δ - (lam + 1 * δ) = δ by ring] at hmem
  have hτ2 : τ * (2 + 2 * (lam / δ)) = ε / 2 := by
    rw [hτ, div_mul_cancel₀]
    positivity
  have hq (x y x' y' : ℝ) (hx : |x / p - x'| < τ) (hy : |y / p - y'| < τ) {z w : ℝ}
      (hz : |z / p - w| < τ) : |(z - lam * ((x - y) / δ)) / p -
        (w - lam * (δ⁻¹ * (x' - y')))| < ε / 2 := by
    have hld : 0 < lam / δ := div_pos hlam hδ
    have e : (z - lam * ((x - y) / δ)) / p - (w - lam * (δ⁻¹ * (x' - y'))) =
        (z / p - w) - lam / δ * ((x / p - x') - (y / p - y')) := by
      field_simp
      ring
    have hxy : |(x / p - x') - (y / p - y')| ≤ τ + τ :=
      (abs_sub _ _).trans (add_le_add hx.le hy.le)
    rw [e, ← hτ2]
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_mul, abs_of_pos hld]
    have := mul_le_mul_of_nonneg_left hxy hld.le
    have := (abs_nonneg _).trans_lt hz
    nlinarith
  have h1 := abs_lt.1 (hq _ _ _ _ e2 e1 e0)
  have h2 := abs_lt.1 (hq _ _ _ _ e1' e2' e0)
  have h3 := abs_lt.1 hlo
  have h4 := abs_lt.1 hhi
  have h5 := div_le_div_of_nonneg_right hmem.1 hp.le
  have h6 := div_le_div_of_nonneg_right hmem.2 hp.le
  rw [abs_lt]
  constructor <;> linarith [h1.1, h2.2, h3.1, h4.2]

/-- A step `δ` at which both difference quotients of `g` approximate the limit of the second trace
and at which the four side ridges keep the properties `P`. -/
private lemma exists_stencil {g : ℝ → ℝ} {g' lam v ε : ℝ} {P : ℝ → Prop} (hg : HasDerivAt g g' lam)
    (htarget : g lam + lam * g' = v) (hlam : 0 < lam) (hsol : ∀ᶠ t in 𝓝 lam, P t) (hε : 0 < ε) :
    ∃ δ : ℝ, |g lam - lam * (δ⁻¹ * (g (lam + -2 * δ) - g (lam + -1 * δ))) - v| < ε ∧
      |g lam - lam * (δ⁻¹ * (g (lam + 1 * δ) - g (lam + 2 * δ))) - v| < ε ∧
      P (lam + -2 * δ) ∧ P (lam + -1 * δ) ∧ P (lam + 1 * δ) ∧ P (lam + 2 * δ) ∧
      0 < δ ∧ 2 * δ < lam := by
  have hlim (s r : ℝ) (hsr : s - r = -1) :
      Tendsto (fun δ => g lam - lam * (δ⁻¹ * (g (lam + s * δ) - g (lam + r * δ)))) (𝓝[>] 0)
        (𝓝 (v)) := by
    have h := hg.tendsto_inv_smul_sub_two_points s r (nhdsGT_le_nhdsNE 0)
    simp only [smul_eq_mul, hsr, neg_one_mul] at h
    have h' := (h.const_mul lam).const_sub (g lam)
    rwa [mul_neg, sub_neg_eq_add, htarget] at h'
  have hnear (s : ℝ) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), P (lam + s * δ) := by
    have h : Tendsto (fun δ : ℝ => lam + s * δ) (𝓝[>] 0) (𝓝 lam) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      simpa using ((continuous_const_mul s).tendsto (0 : ℝ)).const_add lam
    exact h.eventually hsol
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 2 * δ < lam :=
    (((continuous_const_mul (2 : ℝ)).tendsto' 0 0 (mul_zero _)).mono_left
      nhdsWithin_le_nhds).eventually_lt_const hlam
  obtain ⟨δ, H⟩ := ((Metric.tendsto_nhds.1 (hlim (-2) (-1) (by norm_num)) _ hε).and
    ((Metric.tendsto_nhds.1 (hlim 1 2 (by norm_num)) _ hε).and
      ((hnear (-2)).and ((hnear (-1)).and ((hnear 1).and ((hnear 2).and
        (eventually_mem_nhdsWithin.and hsmall))))))).exists
  obtain ⟨hlo, hhi, h2, h1, h1', h2', hδ, hδlam⟩ := H
  rw [Real.dist_eq] at hlo hhi
  rw [Set.mem_Ioi] at hδ
  exact ⟨δ, hlo, hhi, h2, h1, h1', h2', hδ, hδlam⟩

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
  obtain ⟨δ, hlo, hhi, h2, h1, h1', h2', hδ, hδlam⟩ :=
    exists_stencil hg htarget hlam hsol (half_pos hε)
  set τ := ε / 2 / (2 + 2 * (lam / δ)) with hτdef
  have hτ : 0 < τ := div_pos (half_pos hε) (by positivity)
  have hB (t : ℝ) (h : 0 < t ∧ 0 ≤ g t ∧ (∀ ℓ < L, c ℓ * g t < 1) ∧
      t * g t = (1 - g t) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * g t)) :
      Tendsto (fun k => (Γ[n k, L]).real {X | τ ≤ |(𝐊[n k, L, X] *
        (𝐊[n k, L, X] + t • 1)⁻¹).trace / n k 0 - g t|}) atTop (𝓝 0) :=
    tendsto_measureReal_of_le_abs_trace_resolvent_sub hc hn0 hratio h.1 h.2.1 h.2.2.1
      h.2.2.2 hτ _ (.of_forall fun _ _ hX => hX)
  have h0 := hB lam ⟨hlam, hgm ▸ hm.le, hgm ▸ hcm, hgm ▸ heq⟩
  have hsum := (((h0.add (hB _ h2)).add (hB _ h1)).add (hB _ h1')).add (hB _ h2')
  simp only [add_zero] at hsum
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hsum
  filter_upwards [hn0.eventually_gt_atTop 0] with k hk
  refine (measureReal_mono ?_).trans <| (measureReal_union_le _ _).trans <| add_le_add_left
    ((measureReal_union_le _ _).trans <| add_le_add_left ((measureReal_union_le _ _).trans <|
      add_le_add_left (measureReal_union_le _ _) _) _) _
  intro X hfar
  by_contra hcon
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hcon
  obtain ⟨⟨⟨⟨e0, e2⟩, e1⟩, e1'⟩, e2'⟩ := hcon
  have hpsd : (𝐊[n k, L, X]).PosSemidef := by
    simpa using posSemidef_conjTranspose_mul_self (matrixProduct (n k) L X)
  exact hfar.not_gt (abs_trace_sq_div_sub_lt_of_stencil hpsd (Nat.cast_pos.2 hk) hlam hδ hδlam
    hτdef e0 e2 e1 e1' e2' hlo hhi)

end ProbabilityTheory

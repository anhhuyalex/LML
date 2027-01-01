/-
Copyright (c) 2027 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.RandomFeatureRidge
public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.GaussianProductSecondTrace
import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.GaussianProductSingularValue
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.RidgeResolvent
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.CoResolvent

/-!
# The learning curve of ridge regression on deep linear Gaussian features

Features `z = Yᵀ g` of dimension `d`, where `Y` is a normalised product of `L` Gaussian layers and
`g` a standard Gaussian input, independent of the weights; `n` samples, `d / n → α`, ridge `λ > 0`.
Let `m` solve `λ m = (1 - m) (1 - α m) ∏ ℓ (1 - c ℓ m)`, `ν = λ / (1 - α m)` and
`σ = m - (1 / m + 1 / (1 - m) + ∑ ℓ, c ℓ / (1 - c ℓ m))⁻¹`. Then the variance of ridge regression
tends to `α σ / (1 - α σ)` and its bias for an isotropic signal in feature space to
`ν (m - σ) / (1 - α σ)`, in probability.

## Main results

* `LinearRegression.DoubleDescent.tendsto_lintegral_ridge_variance_gaussianFeatures`
* `LinearRegression.DoubleDescent.tendsto_lintegral_ridge_bias_gaussianFeatures`
* `LinearRegression.DoubleDescent.tendsto_lintegral_ridge_bias_inputTeacher`: the teacher on the
  inputs, when all hidden widths exceed the input width; the limit is `(1 - 2 m + σ) / (1 - α σ)`.

## References

* J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*,
  PhD thesis, Harvard University, 2024, Proposition 12.3.1: the learning curve at a positive ridge,
  derived there with replicas. The explicit form here, for unstructured weights and an isotropic
  signal in feature space, is not stated in the thesis.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

namespace LinearRegression.DoubleDescent

set_option quotPrecheck false

local notation "Γ[" n ", " L "]" => Measure.pi fun ℓ : Fin L =>
  Measure.pi fun _ : Fin (n (Fin.val ℓ + 1)) => Measure.pi fun _ : Fin (n (Fin.val ℓ)) =>
    gaussianReal 0 1
local notation "𝐊[" n ", " L ", " X "]" => ((matrixProduct n L X)ᵀ * matrixProduct n L X)
local notation "𝐅[" M ", " t "]" => (M * (M + t • 1)⁻¹)

/-- **Concentration of the effective ridge.** If the normalised traces at `ν - δ` and `ν + δ` are
within `τ` of their limits `g`, and `t (1 - a g t)` crosses `λ` between these points with a margin,
then every root `t` of `t - λ = t tr (M (M + t)⁻¹) / n` lies between them. -/
private lemma ridgeRoot_mem_Icc {d : Type*} [Fintype d] [DecidableEq d] {M : Matrix d d ℝ}
    (hM : M.PosSemidef) {t lam a b n : ℝ} (ht : 0 < t) (ha : 0 < a) (hab : a ≤ b) (hn : 0 < n)
    (heq : t - lam = t * 𝐅[M, t].trace / n) (hlam : 0 < lam)
    (hlo : a * (1 - 𝐅[M, a].trace / n) < lam) (hhi : lam < b * (1 - 𝐅[M, b].trace / n)) :
    t ∈ Set.Icc a b := by
  have ht' : t * (1 - 𝐅[M, t].trace / n) = lam := by
    rw [mul_sub, mul_one, ← mul_div_assoc]
    linarith
  have hpos : 0 < 1 - 𝐅[M, t].trace / n := pos_of_mul_pos_right (ht' ▸ hlam) ht.le
  have hanti {s u : ℝ} (hs : 0 < s) (hsu : s ≤ u) : 𝐅[M, u].trace / n ≤ 𝐅[M, s].trace / n := by
    refine div_le_div_of_nonneg_right ?_ hn.le
    exact hM.antitoneOn_trace_mul_inv_add_smul_one hs (hs.trans_le hsu) hsu
  constructor <;> by_contra h <;> rw [not_le] at h
  · refine (lt_irrefl lam) (lt_of_le_of_lt ?_ hlo)
    rw [← ht']
    exact mul_le_mul h.le (sub_le_sub_left (hanti ht h.le) 1) hpos.le ha.le
  · have hb : 0 < b := ha.trans_le hab
    refine (lt_irrefl lam) (hhi.trans_le ?_)
    rw [← ht']
    exact mul_le_mul h.le (sub_le_sub_left (hanti hb h.le) 1)
      (pos_of_mul_pos_right (hlam.trans hhi) hb.le).le ht.le

set_option hygiene false in
local notation "π[" k ", " Y "]" => Measure.pi fun _ : Fin (p k) =>
  Measure.map (fun g => Yᵀ *ᵥ g) (Measure.pi fun _ : Fin (n k L) => gaussianReal 0 1)
set_option hygiene false in
local notation "𝐒[" k ", " z "]" => ((p k : ℝ)⁻¹ • ∑ i, vecMulVec (z i) (z i))
set_option hygiene false in
local notation "𝐑[" k ", " z "]" => (𝐒[k, z] + lam • 1)⁻¹

/-- The limits of the first and second traces of the Gram matrix at a fixed ridge, in the form
used below. -/
private lemma tendsto_measureReal_traces {n : ℕ → ℕ → ℕ} {L : ℕ} {c : ℕ → ℝ} {g t τ : ℝ}
    (hc : ∀ ℓ < L, 0 < c ℓ) (hn0 : Tendsto (fun k => n k 0) atTop atTop)
    (hratio : ∀ ℓ < L, Tendsto (fun k => (n k 0 : ℝ) / n k (ℓ + 1)) atTop (𝓝 (c ℓ)))
    (ht : 0 < t) (hg : 0 < g) (hg1 : g < 1) (hcg : ∀ ℓ < L, c ℓ * g < 1)
    (heq : t * g = (1 - g) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * g)) (hτ : 0 < τ) :
    Tendsto (fun k => (Γ[n k, L]).real
      ({X | τ ≤ |𝐅[𝐊[n k, L, X], t].trace / n k 0 - g|} ∪
        {X | τ ≤ |(𝐅[𝐊[n k, L, X], t] ^ 2).trace / n k 0 -
          (g - (g⁻¹ + (1 - g)⁻¹ + ∑ ℓ ∈ Finset.range L, c ℓ / (1 - c ℓ * g))⁻¹)|}))
      atTop (𝓝 0) := by
  have h1 := tendsto_measureReal_of_le_abs_trace_resolvent_sub (n := n) hc hn0 hratio ht hg.le
    hcg heq hτ (fun k => {X | τ ≤ |𝐅[𝐊[n k, L, X], t].trace / n k 0 - g|})
    (.of_forall fun _ _ hX => hX)
  have h2 := tendsto_measureReal_secondTrace_resolvent_gaussianProduct hc hn0 hratio ht hg hg1
    hcg heq hτ
  have h := h1.add h2
  rw [add_zero] at h
  exact squeeze_zero (fun _ => measureReal_nonneg) (fun _ => measureReal_union_le _ _) h

/-- The limit of the second trace as a function of the limit `x` of the first. -/
local notation "σ[" c ", " L ", " x "]" =>
  (x - (x⁻¹ + (1 - x)⁻¹ + ∑ ℓ ∈ Finset.range L, c ℓ / (1 - c ℓ * x))⁻¹)

/-- **Choice of the two ridges around `ν`.** Near `ν` there are `a < ν < b` at which the limits of
the traces are within `η` of their values at `ν` and `t (1 - α g t)` is on either side of `λ`. -/
private lemma exists_bracket {L : ℕ} {c : ℕ → ℝ} {α lam m ν η : ℝ} (hc : ∀ ℓ < L, 0 < c ℓ)
    (hα : 0 < α) (hm : 0 < m) (hm1 : m < 1) (hcm : ∀ ℓ < L, c ℓ * m < 1) (hν : 0 < ν)
    (hαm : α * m < 1) (hνlam : ν * (1 - α * m) = lam)
    (heq : ν * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m)) (hη : 0 < η) :
    ∃ a b ga gb : ℝ, 0 < a ∧ a ≤ b ∧ |a - ν| < η ∧ |b - ν| < η ∧
      (∀ t g, (t = a ∧ g = ga) ∨ (t = b ∧ g = gb) →
        0 < g ∧ g < 1 ∧ (∀ ℓ < L, c ℓ * g < 1) ∧
          t * g = (1 - g) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * g) ∧
          |g - m| < η ∧ |σ[c, L, g] - σ[c, L, m]| < η) ∧
      a * (1 - α * ga) < lam ∧ lam < b * (1 - α * gb) := by
  obtain ⟨g, hgm, hg, hsol⟩ :=
    exists_resolventLimit_productEquation (fun ℓ h => (hc ℓ h).le) hm hm1 hcm hν heq
  set D := m⁻¹ + (1 - m)⁻¹ + ∑ ℓ ∈ Finset.range L, c ℓ / (1 - c ℓ * m) with hDdef
  have hD : 0 < D := add_pos_of_pos_of_nonneg
    (add_pos (inv_pos.2 hm) (inv_pos.2 (sub_pos.2 hm1)))
    (Finset.sum_nonneg fun ℓ hℓ => div_nonneg (hc ℓ (Finset.mem_range.1 hℓ)).le
      (sub_pos.2 (hcm ℓ (Finset.mem_range.1 hℓ))).le)
  have hf : HasDerivAt (fun t => t * (1 - α * g t)) (1 - α * m + α * D⁻¹) ν := by
    refine ((hasDerivAt_id ν).fun_mul ((hg.const_mul α).const_sub 1)).congr_deriv ?_
    rw [id_eq, hgm]
    field_simp
  have hslope : 0 < 1 - α * m + α * D⁻¹ := add_pos (sub_pos.2 hαm) (mul_pos hα (inv_pos.2 hD))
  have hσ : ContinuousAt (fun x => σ[c, L, x]) m := by
    refine continuousAt_id.sub (ContinuousAt.inv₀ (((continuousAt_id.inv₀ hm.ne').add
      ((continuousAt_const.sub continuousAt_id).inv₀ (sub_pos.2 hm1).ne')).add
      (tendsto_finsetSum _ fun ℓ hℓ => ?_)) hD.ne')
    exact (continuousAt_const.div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
      (sub_pos.2 (hcm ℓ (Finset.mem_range.1 hℓ))).ne')
  have hgc : Tendsto g (𝓝 ν) (𝓝 m) := hgm ▸ hg.continuousAt
  have hnear : ∀ᶠ t in 𝓝 ν, |t - ν| < η ∧ 0 < t ∧ 0 < g t ∧ g t < 1 ∧
      (∀ ℓ < L, c ℓ * g t < 1) ∧ t * g t = (1 - g t) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * g t) ∧
      |g t - m| < η ∧ |σ[c, L, g t] - σ[c, L, m]| < η := by
    filter_upwards [Metric.ball_mem_nhds ν hη, hsol, hgc.eventually (eventually_gt_nhds hm),
      hgc.eventually (eventually_lt_nhds hm1), hgc.eventually (Metric.ball_mem_nhds m hη),
      (hσ.tendsto.comp hgc).eventually (Metric.ball_mem_nhds _ hη)] with t h1 h2 h3 h4 h5 h6
    simp only [Metric.mem_ball, Real.dist_eq] at h1 h5 h6
    exact ⟨h1, h2.1, h3, h4, h2.2.2.1, h2.2.2.2, h5, h6⟩
  have hfν : ν * (1 - α * g ν) = lam := by rw [hgm, hνlam]
  have hlim (s : ℝ) := hf.tendsto_inv_smul_sub_two_points s 0 (nhdsGT_le_nhdsNE 0)
  have hmove (s : ℝ) : Tendsto (fun δ : ℝ => ν + s * δ) (𝓝[>] 0) (𝓝 ν) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    simpa using ((continuous_const_mul s).tendsto (0 : ℝ)).const_add ν
  have h1 := (hlim (-1)).eventually_lt_const (u := 0) (by
    simp only [sub_zero, neg_smul, one_smul]; linarith)
  have h2 := (hlim 1).eventually_const_lt (u := 0) (by
    simp only [sub_zero, one_smul]; exact hslope)
  obtain ⟨δ, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hδ⟩ := ((((h1.and h2).and ((hmove (-1)).eventually hnear)).and
    ((hmove 1).eventually hnear)).and (eventually_mem_nhdsWithin (a := (0 : ℝ))
      (s := Set.Ioi 0))).exists
  rw [Set.mem_Ioi] at hδ
  simp only [smul_eq_mul, zero_mul, add_zero, hfν] at h1 h2
  have h1' := neg_of_mul_neg_right h1 (inv_nonneg.2 hδ.le)
  have h2' := pos_of_mul_pos_right h2 (inv_nonneg.2 hδ.le)
  refine ⟨ν + -1 * δ, ν + 1 * δ, g (ν + -1 * δ), g (ν + 1 * δ), h3.2.1, by linarith, h3.1,
    h4.1, fun t x h => ?_, by linarith, by linarith⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [h3.2.2, h4.2.2]

/-- A trace at `t ∈ [a, b]` is within `η` of `z` if the traces at `a` and `b` are within `τ` of
values which are within `η / 2` of `z`, and `τ ≤ η / 2`. -/
private lemma abs_trace_pow_sub_lt_of_mem_Icc {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℝ} (hM : M.PosSemidef) (j : ℕ) {a b t N x y z τ η : ℝ} (ha : 0 < a)
    (ht : 0 < t) (hmem : t ∈ Set.Icc a b) (hN : 0 < N)
    (h1 : |(𝐅[M, a] ^ j).trace / N - x| < τ) (h2 : |(𝐅[M, b] ^ j).trace / N - y| < τ)
    (hx : |x - z| < η / 2) (hy : |y - z| < η / 2) (hτ : τ ≤ η / 2 := by assumption) :
    |(𝐅[M, t] ^ j).trace / N - z| < η := by
  have u := div_le_div_of_nonneg_right (hM.antitoneOn_trace_mul_inv_add_smul_one_pow j ha ht
    hmem.1) hN.le
  have l := div_le_div_of_nonneg_right (hM.antitoneOn_trace_mul_inv_add_smul_one_pow j ht
    (ht.trans_le hmem.2) hmem.2) hN.le
  rw [abs_lt] at h1 h2 hx hy ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hx.1, hx.2, hy.1, hy.2]

/-- The margins on both sides of `λ` survive a small change of the aspect ratio and of the two
traces. -/
private lemma exists_margin_tolerance {a b α ga gb lam : ℝ} (ha : a * (1 - α * ga) < lam)
    (hb : lam < b * (1 - α * gb)) : ∃ θ : ℝ, 0 < θ ∧ ∀ r x y : ℝ, |r - α| < θ → |x - ga| < θ →
      |y - gb| < θ → a * (1 - r * x) < lam ∧ lam < b * (1 - r * y) := by
  have h : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (α, ga, gb),
      a * (1 - q.1 * q.2.1) < lam ∧ lam < b * (1 - q.1 * q.2.2) :=
    (((by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => a * (1 - q.1 * q.2.1)).tendsto
        _).eventually_lt_const ha).and
      (((by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => b * (1 - q.1 * q.2.2)).tendsto
        _).eventually_const_lt hb)
  obtain ⟨θ, hθ, hθm⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨θ, hθ, fun r x y hr hx hy => hθm (y := (r, x, y)) ?_⟩
  simp only [Prod.dist_eq, Real.dist_eq]
  exact max_lt hr (max_lt hx hy)

/-- **Concentration of the spectral statistics at the effective ridge** of a Gaussian product: any
function of the ridge `t`, the aspect ratio and the two normalised traces at `t` which is continuous
at the limit is close to its value there, uniformly over the roots `t` of the ridge equation. -/
private lemma tendsto_measureReal_spectral_statistic {n : ℕ → ℕ → ℕ} {L : ℕ} {p : ℕ → ℕ}
    {c : ℕ → ℝ} {α lam m ν ε : ℝ} (hc : ∀ ℓ < L, 0 < c ℓ) (hα : 0 < α)
    (hn0 : Tendsto (fun k => n k 0) atTop atTop) (hp : ∀ k, 0 < p k)
    (hratio : ∀ ℓ < L, Tendsto (fun k => (n k 0 : ℝ) / n k (ℓ + 1)) atTop (𝓝 (c ℓ)))
    (hαratio : Tendsto (fun k => (n k 0 : ℝ) / p k) atTop (𝓝 α))
    (hlam : 0 < lam) (hm : 0 < m) (hm1 : m < 1) (hcm : ∀ ℓ < L, c ℓ * m < 1) (hν : 0 < ν)
    (hαm : α * m < 1) (hνlam : ν * (1 - α * m) = lam)
    (heq : ν * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m)) (hε : 0 < ε)
    {Ψ : ℝ × ℝ × ℝ × ℝ → ℝ} (hΨ : ContinuousAt Ψ (ν, α, m, σ[c, L, m])) :
    Tendsto (fun k => (Γ[n k, L]).real {X | ∃ t : ℝ, 0 < t ∧
      t - lam = t * 𝐅[𝐊[n k, L, X], t].trace / p k ∧
      ε ≤ |Ψ (t, (n k 0 : ℝ) / p k, 𝐅[𝐊[n k, L, X], t].trace / n k 0,
        (𝐅[𝐊[n k, L, X], t] ^ 2).trace / n k 0) - Ψ (ν, α, m, σ[c, L, m])|}) atTop (𝓝 0) := by
  obtain ⟨η, hη, hΨη⟩ := Metric.continuousAt_iff.1 hΨ ε hε
  obtain ⟨a, b, ga, gb, ha, hab, haν, hbν, hg, hfa, hfb⟩ :=
    exists_bracket hc hα hm hm1 hcm hν hαm hνlam heq (half_pos hη)
  have hgA := hg a ga (.inl ⟨rfl, rfl⟩)
  have hgB := hg b gb (.inr ⟨rfl, rfl⟩)
  obtain ⟨θ, hθ, hθm⟩ := exists_margin_tolerance hfa hfb
  set τ := min θ (η / 2) with hτdef
  have hτ : 0 < τ := lt_min hθ (half_pos hη)
  have hA := tendsto_measureReal_traces hc hn0 hratio ha hgA.1 hgA.2.1 hgA.2.2.1 hgA.2.2.2.1 hτ
  have hB := tendsto_measureReal_traces hc hn0 hratio (ha.trans_le hab) hgB.1 hgB.2.1
    hgB.2.2.1 hgB.2.2.2.1 hτ
  have hsum := hA.add hB
  rw [add_zero] at hsum
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hsum
  filter_upwards [hn0.eventually_gt_atTop 0, Metric.tendsto_nhds.1 hαratio τ hτ] with k hk hr
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  rintro X ⟨t, ht, hroot, hfar⟩
  by_contra hcon
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hcon
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hcon
  have hpsd : (𝐊[n k, L, X]).PosSemidef := by
    simpa using posSemidef_conjTranspose_mul_self (matrixProduct (n k) L X)
  have hN : (0 : ℝ) < n k 0 := Nat.cast_pos.2 hk
  have hP : (0 : ℝ) < p k := Nat.cast_pos.2 (hp k)
  have hτθ : τ ≤ θ := min_le_left _ _
  have hτη : τ ≤ η / 2 := min_le_right _ _
  obtain ⟨hlo, hhi⟩ := hθm _ _ _ (hr.trans_le hτθ) (a1.trans_le hτθ) (b1.trans_le hτθ)
  have hfrac (u : ℝ) : (n k 0 : ℝ) / p k * (𝐅[𝐊[n k, L, X], u].trace / n k 0) =
      𝐅[𝐊[n k, L, X], u].trace / p k := by field_simp
  simp only [hfrac] at hlo hhi
  have hmem := ridgeRoot_mem_Icc hpsd ht ha hab hP hroot hlam hlo hhi
  obtain ⟨hdt, hd1, hd2⟩ : |t - ν| < η ∧ |𝐅[𝐊[n k, L, X], t].trace / n k 0 - m| < η ∧
      |(𝐅[𝐊[n k, L, X], t] ^ 2).trace / n k 0 - σ[c, L, m]| < η := by
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_lt] at haν hbν ⊢
      constructor <;> linarith [hmem.1, hmem.2]
    · simpa only [pow_one] using abs_trace_pow_sub_lt_of_mem_Icc hpsd 1 ha ht hmem hN
        (by simpa only [pow_one] using a1) (by simpa only [pow_one] using b1)
        hgA.2.2.2.2.1 hgB.2.2.2.2.1
    · exact abs_trace_pow_sub_lt_of_mem_Icc hpsd 2 ha ht hmem hN a2 b2 hgA.2.2.2.2.2
        hgB.2.2.2.2.2
  have hfin := hΨη (x := (t, (n k 0 : ℝ) / p k, 𝐅[𝐊[n k, L, X], t].trace / n k 0,
      (𝐅[𝐊[n k, L, X], t] ^ 2).trace / n k 0)) (by
    simp only [Prod.dist_eq, Real.dist_eq]
    exact max_lt hdt (max_lt (hr.trans_le (hτη.trans (half_le_self hη.le)))
      (max_lt hd1 hd2)))
  rw [Real.dist_eq] at hfin
  exact hfar.not_gt hfin

/-- If a quantity is close to a function `e` of the environment and of a root `t` of an equation,
and `e` at every root is close to `v`, then the quantity is close to `v`. -/
private lemma tendsto_lintegral_of_root {Ω Z : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    [∀ k, MeasurableSpace (Z k)] {μ : ∀ k, Measure (Ω k)} {ρ : ∀ k, Ω k → Measure (Z k)}
    (hρ : ∀ k ω (B : Set (Z k)), ρ k ω B ≤ 1) {R : ∀ k, Ω k → ℝ → Prop}
    (hR : ∀ k ω, ∃ t, R k ω t) {f : ∀ k, Ω k → Z k → ℝ} {e : ∀ k, Ω k → ℝ → ℝ} {v ε : ℝ}
    (hf : Tendsto (fun k => ∫⁻ ω, ρ k ω {z | ∃ t, R k ω t ∧ ε / 2 ≤ |f k ω z - e k ω t|} ∂μ k)
      atTop (𝓝 0))
    (he : Tendsto (fun k => μ k {ω | ∃ t, R k ω t ∧ ε / 2 ≤ |e k ω t - v|}) atTop (𝓝 0)) :
    Tendsto (fun k => ∫⁻ ω, ρ k ω {z | ε ≤ |f k ω z - v|} ∂μ k) atTop (𝓝 0) := by
  have hsum := hf.add he
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun k => ?_
  set bad := toMeasurable (μ k) {ω | ∃ t, R k ω t ∧ ε / 2 ≤ |e k ω t - v|} with hbad
  calc ∫⁻ ω, ρ k ω {z | ε ≤ |f k ω z - v|} ∂μ k
      ≤ ∫⁻ ω, ρ k ω {z | ∃ t, R k ω t ∧ ε / 2 ≤ |f k ω z - e k ω t|} +
          bad.indicator 1 ω ∂μ k := by
        refine lintegral_mono fun ω => ?_
        by_cases hω : ω ∈ bad
        · rw [Set.indicator_of_mem hω]
          exact (hρ k ω _).trans le_add_self
        refine le_trans (measure_mono fun z hz => ?_) le_self_add
        obtain ⟨t, ht⟩ := hR k ω
        have hclose : |e k ω t - v| < ε / 2 := by
          by_contra h
          exact hω (subset_toMeasurable _ _ ⟨t, ht, not_lt.1 h⟩)
        have hz' : ε ≤ |f k ω z - v| := hz
        have := abs_sub_le (f k ω z) (e k ω t) v
        exact ⟨t, ht, by linarith⟩
    _ = _ := by
        rw [lintegral_add_right _ (measurable_one.indicator (measurableSet_toMeasurable _ _)),
          lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable]

/-- The ratio of the top width to the input width has a positive limit. -/
private lemma exists_tendsto_top_width_div {n : ℕ → ℕ → ℕ} {L : ℕ} {c : ℕ → ℝ}
    (hc : ∀ ℓ < L, 0 < c ℓ) (hn0 : Tendsto (fun k => n k 0) atTop atTop)
    (hratio : ∀ ℓ < L, Tendsto (fun k => (n k 0 : ℝ) / n k (ℓ + 1)) atTop (𝓝 (c ℓ))) :
    ∃ r : ℝ, 0 < r ∧ Tendsto (fun k => (n k L : ℝ) / n k 0) atTop (𝓝 r) := by
  cases L with
  | zero =>
    refine ⟨1, one_pos, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [hn0.eventually_gt_atTop 0] with k hk
    rw [div_self (Nat.cast_ne_zero.2 hk.ne')]
  | succ L =>
    exact ⟨(c L)⁻¹, inv_pos.2 (hc L L.lt_succ_self),
      ((hratio L L.lt_succ_self).inv₀ (hc L L.lt_succ_self).ne').congr fun k => inv_div _ _⟩

/-- The top width is `o` of the square of the input width. -/
private lemma tendsto_top_width_div_sq {n : ℕ → ℕ → ℕ} {L : ℕ} {c : ℕ → ℝ}
    (hc : ∀ ℓ < L, 0 < c ℓ) (hn0 : Tendsto (fun k => n k 0) atTop atTop)
    (hratio : ∀ ℓ < L, Tendsto (fun k => (n k 0 : ℝ) / n k (ℓ + 1)) atTop (𝓝 (c ℓ))) :
    Tendsto (fun k => (n k L : ℝ) / (n k 0 : ℝ) ^ 2) atTop (𝓝 0) := by
  obtain ⟨r, -, hr⟩ := exists_tendsto_top_width_div hc hn0 hratio
  have h := hr.mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn0))
  rw [mul_zero] at h
  exact h.congr fun k => by simp only [Function.comp_apply]; ring

/-- The Gram matrix of a Gaussian product is bounded with probability tending to one. -/
private lemma exists_tendsto_measure_norm_gram {n : ℕ → ℕ → ℕ} {L : ℕ} {c : ℕ → ℝ}
    (hc : ∀ ℓ < L, 0 < c ℓ) (hn0 : Tendsto (fun k => n k 0) atTop atTop)
    (hratio : ∀ ℓ < L, Tendsto (fun k => (n k 0 : ℝ) / n k (ℓ + 1)) atTop (𝓝 (c ℓ))) :
    ∃ s : ℝ, Tendsto (fun k => (Γ[n k, L]) {X | ‖𝐊[n k, L, X]‖ ≤ s}ᶜ) atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := exists_tendsto_measureReal_opNorm_matrixProduct n L hc hn0 hratio
  have h' := (ENNReal.tendsto_ofReal h).congr fun _ => ofReal_measureReal
  rw [ENNReal.ofReal_zero] at h'
  refine ⟨C ^ 2, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
    (fun _ => zero_le) fun k => measure_mono fun X hX => ?_⟩
  by_contra hcon
  refine hX ?_
  have e := l2_opNorm_conjTranspose_mul_self (matrixProduct (n k) L X)
  rw [conjTranspose_eq_transpose_of_trivial] at e
  change ‖𝐊[n k, L, X]‖ ≤ C ^ 2
  rw [e, ← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (not_lt.1 hcon) 2

/-- The limit of the second trace is smaller than that of the first. -/
private lemma mul_secondTraceLimit_lt_one {L : ℕ} {c : ℕ → ℝ} {α m : ℝ} (hc : ∀ ℓ < L, 0 < c ℓ)
    (hα : 0 < α) (hm : 0 < m) (hm1 : m < 1) (hcm : ∀ ℓ < L, c ℓ * m < 1) (hαm : α * m < 1) :
    α * σ[c, L, m] < 1 := by
  have hD : 0 < m⁻¹ + (1 - m)⁻¹ + ∑ ℓ ∈ Finset.range L, c ℓ / (1 - c ℓ * m) :=
    add_pos_of_pos_of_nonneg (add_pos (inv_pos.2 hm) (inv_pos.2 (sub_pos.2 hm1)))
      (Finset.sum_nonneg fun ℓ hℓ => div_nonneg (hc ℓ (Finset.mem_range.1 hℓ)).le
        (sub_pos.2 (hcm ℓ (Finset.mem_range.1 hℓ))).le)
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ (inv_nonneg.2 hD.le)) hα.le).trans_lt hαm

private lemma tendsto_lintegral_ridge_variance_gaussianFeatures_of_pos {n : ℕ → ℕ → ℕ} {L : ℕ} {p :
  ℕ → ℕ} {c : ℕ → ℝ} {α lam m ν ε : ℝ}
    (hN : ∀ k, 0 < n k 0) (hp : ∀ k, 0 < p k) (hc : ∀ ℓ < L, 0 < c ℓ) (hα : 0 < α)
    (hn0 : Tendsto (fun k => n k 0) atTop atTop) (hpt : Tendsto p atTop atTop)
    (hratio : ∀ ℓ < L, Tendsto (fun k => (n k 0 : ℝ) / n k (ℓ + 1)) atTop (𝓝 (c ℓ)))
    (hαratio : Tendsto (fun k => (n k 0 : ℝ) / p k) atTop (𝓝 α))
    (hlam : 0 < lam) (hm : 0 < m) (hm1 : m < 1) (hcm : ∀ ℓ < L, c ℓ * m < 1) (hν : 0 < ν)
    (hαm : α * m < 1) (hνlam : ν * (1 - α * m) = lam)
    (heq : ν * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m)) (hε : 0 < ε) :
    Tendsto (fun k => ∫⁻ X, π[k, matrixProduct (n k) L X] {z | ε ≤ |(𝐊[n k, L, X] * 𝐑[k, z] * 𝐒[k,
      z] * 𝐑[k, z]).trace / p k -
      α * σ[c, L, m] / (1 - α * σ[c, L, m])|} ∂Γ[n k, L]) atTop (𝓝 0) := by
  have (k : ℕ) : Nonempty (Fin (n k 0)) := Fin.pos_iff_nonempty.1 (hN k)
  have (k : ℕ) : Nonempty (Fin (p k)) := Fin.pos_iff_nonempty.1 (hp k)
  obtain ⟨s, hs⟩ := exists_tendsto_measure_norm_gram hc hn0 hratio
  have hpsd (k : ℕ) (X) : (𝐊[n k, L, X]).PosSemidef := by
    simpa using posSemidef_conjTranspose_mul_self (matrixProduct (n k) L X)
  have hcond := tendsto_lintegral_ridge_variance_randomFeatures (μ := fun k => Γ[n k, L])
    (d := fun k => Fin (n k 0)) (e := fun k => Fin (n k L)) (ι := fun k => Fin (p k))
    (M := fun k X => (matrixProduct (n k) L X)ᵀ) (s := s)
    (by simpa only [transpose_transpose] using hs) hlam hα (by simpa using hpt)
    (by simpa using hαratio) (by simpa using tendsto_top_width_div_sq hc hn0 hratio) (half_pos hε)
  have hΨ : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ => q.2.1 * q.2.2.2 / (1 - q.2.1 * q.2.2.2)) (ν, α,
    m, σ[c, L, m]) :=
    ContinuousAt.div (Continuous.continuousAt (by fun_prop)) (Continuous.continuousAt (by fun_prop))
      (sub_pos.2 (mul_secondTraceLimit_lt_one hc hα hm hm1 hcm hαm)).ne'
  have hstat := ENNReal.tendsto_ofReal (tendsto_measureReal_spectral_statistic hc hα hn0 hp hratio
    hαratio hlam hm hm1 hcm hν hαm hνlam heq (half_pos hε) hΨ)
  replace hstat := hstat.congr fun _ => ofReal_measureReal
  rw [ENNReal.ofReal_zero] at hstat
  refine tendsto_lintegral_of_root
    (fun k X B => pi_map_mulVec_gaussian_apply_le_one (ι := fun k => Fin (p k))
      (d := fun k => Fin (n k 0)) (e := fun k => Fin (n k L)) k _ B)
    (R := fun k X t => 0 < t ∧ t - lam = t * 𝐅[𝐊[n k, L, X], t].trace / p k)
    (fun k X => ?_) (e := fun k X t => (n k 0 : ℝ) / p k * ((𝐅[𝐊[n k, L, X], t] ^ 2).trace / n k 0)
      /
      (1 - (n k 0 : ℝ) / p k * ((𝐅[𝐊[n k, L, X], t] ^ 2).trace / n k 0))) ?_ (by simpa only
        [and_assoc] using hstat)
  · exact ((hpsd k X).existsUnique_ridge_selfConsistent (Nat.cast_pos.2 (hp k)) hlam).exists
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcond
      (fun _ => zero_le) fun k => lintegral_mono fun X => measure_mono fun z ⟨t, ht, hfar⟩ => ?_
    refine ⟨t, ht.1, ?_, ?_⟩
    · simpa only [transpose_transpose, Fintype.card_fin] using ht.2
    have e : (𝐊[n k, L, X] * (𝐊[n k, L, X] + t • 1)⁻¹ * 𝐊[n k, L, X] *
          (𝐊[n k, L, X] + t • 1)⁻¹).trace / p k =
        (n k 0 : ℝ) / p k * ((𝐅[𝐊[n k, L, X], t] ^ 2).trace / n k 0) := by
      have := (Nat.cast_pos (α := ℝ)).2 (hN k)
      rw [sq]
      simp only [Matrix.mul_assoc]
      field_simp
    rw [← e] at hfar
    simpa only [transpose_transpose, Fintype.card_fin] using hfar

/-- **The variance of ridge regression on deep linear Gaussian features** at a positive ridge tends
in probability to `α σ / (1 - α σ)`. -/
theorem tendsto_lintegral_ridge_variance_gaussianFeatures {n : ℕ → ℕ → ℕ} {L : ℕ} {p : ℕ → ℕ} {c :
  ℕ → ℝ} {α lam m ν ε : ℝ}
    (hc : ∀ ℓ < L, 0 < c ℓ) (hα : 0 < α)
    (hn0 : Tendsto (fun k => n k 0) atTop atTop) (hpt : Tendsto p atTop atTop)
    (hratio : ∀ ℓ < L, Tendsto (fun k => (n k 0 : ℝ) / n k (ℓ + 1)) atTop (𝓝 (c ℓ)))
    (hαratio : Tendsto (fun k => (n k 0 : ℝ) / p k) atTop (𝓝 α))
    (hlam : 0 < lam) (hm : 0 < m) (hm1 : m < 1) (hcm : ∀ ℓ < L, c ℓ * m < 1) (hν : 0 < ν)
    (hαm : α * m < 1) (hνlam : ν * (1 - α * m) = lam)
    (heq : ν * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m)) (hε : 0 < ε) :
    Tendsto (fun k => ∫⁻ X, π[k, matrixProduct (n k) L X] {z | ε ≤ |(𝐊[n k, L, X] * 𝐑[k, z] * 𝐒[k,
      z] * 𝐑[k, z]).trace / p k -
      α * σ[c, L, m] / (1 - α * σ[c, L, m])|} ∂Γ[n k, L]) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hn0.eventually_gt_atTop 0).and (hpt.eventually_gt_atTop 0))
  have hshift := tendsto_add_atTop_nat N
  refine (tendsto_add_atTop_iff_nat N).1 (tendsto_lintegral_ridge_variance_gaussianFeatures_of_pos
    (n := fun k => n (k + N))
    (p := fun k => p (k + N)) (fun k => (hN _ (Nat.le_add_left _ _)).1)
    (fun k => (hN _ (Nat.le_add_left _ _)).2) hc hα (hn0.comp hshift) (hpt.comp hshift)
    (fun ℓ h => (hratio ℓ h).comp hshift) (hαratio.comp hshift) hlam hm hm1 hcm hν hαm hνlam heq hε)

private lemma tendsto_lintegral_ridge_bias_gaussianFeatures_of_pos {n : ℕ → ℕ → ℕ} {L : ℕ} {p : ℕ →
  ℕ} {c : ℕ → ℝ} {α lam m ν ε : ℝ}
    (hN : ∀ k, 0 < n k 0) (hp : ∀ k, 0 < p k) (hc : ∀ ℓ < L, 0 < c ℓ) (hα : 0 < α)
    (hn0 : Tendsto (fun k => n k 0) atTop atTop) (hpt : Tendsto p atTop atTop)
    (hratio : ∀ ℓ < L, Tendsto (fun k => (n k 0 : ℝ) / n k (ℓ + 1)) atTop (𝓝 (c ℓ)))
    (hαratio : Tendsto (fun k => (n k 0 : ℝ) / p k) atTop (𝓝 α))
    (hlam : 0 < lam) (hm : 0 < m) (hm1 : m < 1) (hcm : ∀ ℓ < L, c ℓ * m < 1) (hν : 0 < ν)
    (hαm : α * m < 1) (hνlam : ν * (1 - α * m) = lam)
    (heq : ν * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m)) (hε : 0 < ε) :
    Tendsto (fun k => ∫⁻ X, π[k, matrixProduct (n k) L X] {z | ε ≤ |lam ^ 2 * ((𝐑[k, z] * 𝐊[n k, L,
      X] * 𝐑[k, z]).trace / n k 0) -
      ν * (m - σ[c, L, m]) / (1 - α * σ[c, L, m])|} ∂Γ[n k, L]) atTop (𝓝 0) := by
  have (k : ℕ) : Nonempty (Fin (n k 0)) := Fin.pos_iff_nonempty.1 (hN k)
  have (k : ℕ) : Nonempty (Fin (p k)) := Fin.pos_iff_nonempty.1 (hp k)
  obtain ⟨s, hs⟩ := exists_tendsto_measure_norm_gram hc hn0 hratio
  have hpsd (k : ℕ) (X) : (𝐊[n k, L, X]).PosSemidef := by
    simpa using posSemidef_conjTranspose_mul_self (matrixProduct (n k) L X)
  have hcond := tendsto_lintegral_ridge_bias_randomFeatures (μ := fun k => Γ[n k, L])
    (d := fun k => Fin (n k 0)) (e := fun k => Fin (n k L)) (ι := fun k => Fin (p k))
    (M := fun k X => (matrixProduct (n k) L X)ᵀ) (A := fun _ _ => 1) (s := s) (a := 1)
    (by simpa only [transpose_transpose, norm_one, le_refl, and_true] using hs) hlam hα
    (by simpa using hpt) (by simpa using hαratio)
    (by simpa using tendsto_top_width_div_sq hc hn0 hratio) (half_pos hε)
  have hΨ : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ => q.1 * (q.2.2.1 - q.2.2.2) / (1 - q.2.1 *
    q.2.2.2)) (ν, α, m, σ[c, L, m]) :=
    ContinuousAt.div (Continuous.continuousAt (by fun_prop)) (Continuous.continuousAt (by fun_prop))
      (sub_pos.2 (mul_secondTraceLimit_lt_one hc hα hm hm1 hcm hαm)).ne'
  have hstat := ENNReal.tendsto_ofReal (tendsto_measureReal_spectral_statistic hc hα hn0 hp hratio
    hαratio hlam hm hm1 hcm hν hαm hνlam heq (half_pos hε) hΨ)
  replace hstat := hstat.congr fun _ => ofReal_measureReal
  rw [ENNReal.ofReal_zero] at hstat
  refine tendsto_lintegral_of_root
    (fun k X B => pi_map_mulVec_gaussian_apply_le_one (ι := fun k => Fin (p k))
      (d := fun k => Fin (n k 0)) (e := fun k => Fin (n k L)) k _ B)
    (R := fun k X t => 0 < t ∧ t - lam = t * 𝐅[𝐊[n k, L, X], t].trace / p k)
    (fun k X => ?_) (e := fun k X t => t * (𝐅[𝐊[n k, L, X], t].trace / n k 0 - (𝐅[𝐊[n k, L, X], t]
      ^ 2).trace / n k 0) /
      (1 - (n k 0 : ℝ) / p k * ((𝐅[𝐊[n k, L, X], t] ^ 2).trace / n k 0))) ?_ (by simpa only
        [and_assoc] using hstat)
  · exact ((hpsd k X).existsUnique_ridge_selfConsistent (Nat.cast_pos.2 (hp k)) hlam).exists
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcond
      (fun _ => zero_le) fun k => lintegral_mono fun X => measure_mono fun z ⟨t, ht, hfar⟩ => ?_
    refine ⟨t, ht.1, ?_, ?_⟩
    · simpa only [transpose_transpose, Fintype.card_fin] using ht.2
    have e1 : t ^ 2 * (((𝐊[n k, L, X] + t • 1)⁻¹ * 𝐊[n k, L, X] *
          (𝐊[n k, L, X] + t • 1)⁻¹).trace / n k 0) =
        t * (𝐅[𝐊[n k, L, X], t].trace / n k 0 -
          (𝐅[𝐊[n k, L, X], t] ^ 2).trace / n k 0) := by
      rw [← sub_div, ← (hpsd k X).mul_trace_inv_mul_self_mul_inv ht.1]
      ring
    have e2 : (𝐊[n k, L, X] * (𝐊[n k, L, X] + t • 1)⁻¹ * 𝐊[n k, L, X] *
          (𝐊[n k, L, X] + t • 1)⁻¹).trace / p k =
        (n k 0 : ℝ) / p k * ((𝐅[𝐊[n k, L, X], t] ^ 2).trace / n k 0) := by
      have := (Nat.cast_pos (α := ℝ)).2 (hN k)
      rw [sq]
      simp only [Matrix.mul_assoc]
      field_simp
    rw [← e1, ← e2] at hfar
    simpa only [transpose_transpose, Fintype.card_fin, Matrix.one_mul] using hfar

/-- **The bias of ridge regression on deep linear Gaussian features** at a positive ridge, for an
isotropic signal in feature space, tends in probability to `ν (m - σ) / (1 - α σ)`. -/
theorem tendsto_lintegral_ridge_bias_gaussianFeatures {n : ℕ → ℕ → ℕ} {L : ℕ} {p : ℕ → ℕ} {c : ℕ →
  ℝ} {α lam m ν ε : ℝ}
    (hc : ∀ ℓ < L, 0 < c ℓ) (hα : 0 < α)
    (hn0 : Tendsto (fun k => n k 0) atTop atTop) (hpt : Tendsto p atTop atTop)
    (hratio : ∀ ℓ < L, Tendsto (fun k => (n k 0 : ℝ) / n k (ℓ + 1)) atTop (𝓝 (c ℓ)))
    (hαratio : Tendsto (fun k => (n k 0 : ℝ) / p k) atTop (𝓝 α))
    (hlam : 0 < lam) (hm : 0 < m) (hm1 : m < 1) (hcm : ∀ ℓ < L, c ℓ * m < 1) (hν : 0 < ν)
    (hαm : α * m < 1) (hνlam : ν * (1 - α * m) = lam)
    (heq : ν * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m)) (hε : 0 < ε) :
    Tendsto (fun k => ∫⁻ X, π[k, matrixProduct (n k) L X] {z | ε ≤ |lam ^ 2 * ((𝐑[k, z] * 𝐊[n k, L,
      X] * 𝐑[k, z]).trace / n k 0) -
      ν * (m - σ[c, L, m]) / (1 - α * σ[c, L, m])|} ∂Γ[n k, L]) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hn0.eventually_gt_atTop 0).and (hpt.eventually_gt_atTop 0))
  have hshift := tendsto_add_atTop_nat N
  refine (tendsto_add_atTop_iff_nat N).1 (tendsto_lintegral_ridge_bias_gaussianFeatures_of_pos (n
    := fun k => n (k + N))
    (p := fun k => p (k + N)) (fun k => (hN _ (Nat.le_add_left _ _)).1)
    (fun k => (hN _ (Nat.le_add_left _ _)).2) hc hα (hn0.comp hshift) (hpt.comp hshift)
    (fun ℓ h => (hratio ℓ h).comp hshift) (hαratio.comp hshift) hlam hm hm1 hcm hν hαm hνlam heq hε)

/-- If all hidden widths exceed the input width in proportion, then the smallest eigenvalue of the
Gram matrix stays away from zero with probability tending to one. -/
private lemma exists_tendsto_measure_not_le_gram {n : ℕ → ℕ → ℕ} {L : ℕ} {c : ℕ → ℝ}
    (hc : ∀ ℓ < L, 0 < c ℓ) (hc1 : ∀ ℓ < L, c ℓ < 1)
    (hn0 : Tendsto (fun k => n k 0) atTop atTop)
    (hratio : ∀ ℓ < L, Tendsto (fun k => (n k 0 : ℝ) / n k (ℓ + 1)) atTop (𝓝 (c ℓ))) :
    ∃ b : ℝ, 0 < b ∧ Tendsto (fun k => (Γ[n k, L])
      {X | ¬ ∀ x : Fin (n k 0) → ℝ, b * (x ⬝ᵥ x) ≤ x ⬝ᵥ 𝐊[n k, L, X] *ᵥ x}) atTop (𝓝 0) := by
  obtain ⟨ρ, ⟨hρ0, hρ1⟩, hρc⟩ : ∃ ρ : ℝ, (0 < ρ ∧ ρ < 1) ∧ ∀ ℓ < L, c ℓ < ρ := by
    have h := (Finset.range L).eventually_all.2 fun ℓ hℓ =>
      (eventually_gt_nhds (hc1 ℓ (Finset.mem_range.1 hℓ))).filter_mono
        (nhdsWithin_le_nhds (s := Set.Iio 1))
    obtain ⟨ρ, ⟨h1, h0⟩, h2⟩ := ((h.and ((eventually_gt_nhds one_pos).filter_mono
      nhdsWithin_le_nhds)).and (eventually_mem_nhdsWithin (a := (1 : ℝ)))).exists
    exact ⟨ρ, ⟨h0, h2⟩, fun ℓ hℓ => h1 ℓ (Finset.mem_range.2 hℓ)⟩
  have hwide : ∀ᶠ k in atTop, ∀ j < L, (n k 0 : ℝ) ≤ ρ * n k (j + 1) := by
    have h := (Finset.range L).eventually_all.2 fun j hj =>
      ((hratio j (Finset.mem_range.1 hj)).eventually_lt_const (hρc j (Finset.mem_range.1 hj))).and
        ((hratio j (Finset.mem_range.1 hj)).eventually_const_lt (hc j (Finset.mem_range.1 hj)))
    refine h.mono fun k hk j hj => ?_
    obtain ⟨h1, h0⟩ := hk j (Finset.mem_range.2 hj)
    have hw : (0 : ℝ) < n k (j + 1) := by
      refine (Nat.cast_nonneg _).lt_of_ne fun h => ?_
      rw [← h, div_zero] at h0
      exact h0.false
    exact ((div_lt_iff₀ hw).1 h1).le
  obtain ⟨b, hb, h⟩ := exists_tendsto_measure_not_forall_le_matrixProduct_mulVec n L hρ0 hρ1 hn0
    (fun k => (1 : Matrix (Fin (n k 0)) (Fin (n k 0)) ℝ)) (fun k => by simp) hwide
  refine ⟨b, hb, h.congr fun k => congrArg _ (Set.ext fun X => not_congr (forall_congr' fun x =>
    ?_))⟩
  rw [one_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]

/-- The identities for a teacher on the inputs: with features `M g`, `G = Mᵀ M` invertible and the
signal covariance `M G⁻² Mᵀ`, every trace reduces to one of `G`. -/
private lemma input_teacher_traces {d e : Type*} [Fintype d] [DecidableEq d] [Fintype e]
    [DecidableEq e] (M : Matrix d e ℝ) (hG : IsUnit (Mᵀ * M).det) {t : ℝ} (ht : 0 < t) :
    (M * Mᵀ * (M * Mᵀ + t • 1)⁻¹).trace = 𝐅[Mᵀ * M, t].trace ∧
      (M * Mᵀ * (M * Mᵀ + t • 1)⁻¹ * (M * Mᵀ) * (M * Mᵀ + t • 1)⁻¹).trace =
        (𝐅[Mᵀ * M, t] ^ 2).trace ∧
      (M * (Mᵀ * M)⁻¹ * (Mᵀ * M)⁻¹ * Mᵀ * (M * Mᵀ + t • 1)⁻¹ * (M * Mᵀ) *
          (M * Mᵀ + t • 1)⁻¹).trace =
        ((Mᵀ * M + t • 1)⁻¹ * (Mᵀ * M + t • 1)⁻¹).trace := by
  set G := Mᵀ * M with hGdef
  set T := (M * Mᵀ + t • 1)⁻¹ with hT
  set U := (G + t • 1)⁻¹ with hU
  have hpush : T * M = M * U := by
    have h : IsUnit (Mᵀ * M - (-t) • 1).det := by
      have hpsd : (Mᵀ * M).PosSemidef := by
        simpa only [conjTranspose_eq_transpose_of_trivial] using
          posSemidef_conjTranspose_mul_self M
      rw [neg_smul, sub_neg_eq_add]
      exact (isUnit_iff_isUnit_det _).1 (hpsd.isUnit_add_smul_one ht)
    simpa only [neg_smul, sub_neg_eq_add] using
      inv_mul_sub_smul_one_mul (U := M) (V := Mᵀ) (neg_ne_zero.2 ht.ne') h
  have hkey : Mᵀ * (T * M) = G * U := by rw [hpush, ← Matrix.mul_assoc]
  have hGpsd : G.PosSemidef := by
    simpa [hGdef] using posSemidef_conjTranspose_mul_self M
  have hcomm : U * G = G * U := by
    have h : (G + t • 1) * U = 1 := mul_nonsing_inv _
      ((isUnit_iff_isUnit_det _).1 (hGpsd.isUnit_add_smul_one ht))
    have h' : U * (G + t • 1) = 1 := nonsing_inv_mul _
      ((isUnit_iff_isUnit_det _).1 (hGpsd.isUnit_add_smul_one ht))
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at h
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at h'
    exact add_right_cancel (h'.trans h.symm)
  have hcyc (B : Matrix e d ℝ) : (M * B * T).trace = (B * (T * M)).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [hcyc, hkey]
  · rw [show M * Mᵀ * T * (M * Mᵀ) * T = M * (Mᵀ * T * M * Mᵀ) * T by
      simp only [Matrix.mul_assoc], hcyc,
      show Mᵀ * T * M * Mᵀ * (T * M) = Mᵀ * (T * M) * (Mᵀ * (T * M)) by
        simp only [Matrix.mul_assoc], hkey, sq]
  · rw [show M * G⁻¹ * G⁻¹ * Mᵀ * T * (M * Mᵀ) * T = M * (G⁻¹ * G⁻¹ * Mᵀ * T * M * Mᵀ) * T by
      simp only [Matrix.mul_assoc], hcyc]
    rw [show G⁻¹ * G⁻¹ * Mᵀ * T * M * Mᵀ * (T * M) =
        G⁻¹ * (G⁻¹ * (Mᵀ * (T * M) * (Mᵀ * (T * M)))) by simp only [Matrix.mul_assoc], hkey]
    congr 1
    rw [Matrix.mul_assoc G U, nonsing_inv_mul_cancel_left G _ hG, ← Matrix.mul_assoc U, hcomm,
      Matrix.mul_assoc G, nonsing_inv_mul_cancel_left G _ hG]

/-- `(ν (G + ν)⁻¹)² = (1 - G (G + ν)⁻¹)²`, in traces. -/
private lemma sq_mul_trace_resolvent_sq {d : Type*} [Fintype d] [DecidableEq d] {G : Matrix d d ℝ}
    (hG : G.PosSemidef) {t : ℝ} (ht : 0 < t) :
    t ^ 2 * ((G + t • 1)⁻¹ * (G + t • 1)⁻¹).trace =
      Fintype.card d - 2 * 𝐅[G, t].trace + (𝐅[G, t] ^ 2).trace := by
  have h := (hG.smul_inv_add_smul_one_facts ht).1
  have e : t ^ 2 * ((G + t • 1)⁻¹ * (G + t • 1)⁻¹).trace =
      ((1 - 𝐅[G, t]) * (1 - 𝐅[G, t])).trace := by
    rw [← h, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, smul_eq_mul, sq]
  rw [e, sq]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, trace_sub, trace_one]
  ring

/-- The error of ridge regression for a noiseless teacher on the inputs. -/
private lemma inputTeacher_error {d e : Type*} [Fintype d] [DecidableEq d] [Fintype e]
    [DecidableEq e] (M : Matrix d e ℝ) (hG : IsUnit (Mᵀ * M).det) {S : Matrix d d ℝ}
    (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    ((Mᵀ * (S + lam • 1)⁻¹ * S * M * (Mᵀ * M)⁻¹ - 1)ᵀ *
        (Mᵀ * (S + lam • 1)⁻¹ * S * M * (Mᵀ * M)⁻¹ - 1)).trace =
      lam ^ 2 * (M * (Mᵀ * M)⁻¹ * (Mᵀ * M)⁻¹ * Mᵀ * (S + lam • 1)⁻¹ * (M * Mᵀ) *
        (S + lam • 1)⁻¹).trace := by
  set R := (S + lam • 1)⁻¹ with hR
  set G := Mᵀ * M with hGdef
  have hRS : R * S = 1 - lam • R := by
    have h : R * (S + lam • 1) = 1 := nonsing_inv_mul _
      ((isUnit_iff_isUnit_det _).1 (hS.isUnit_add_smul_one hlam))
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at h
    exact eq_sub_of_add_eq h
  have hB : Mᵀ * R * S * M * G⁻¹ - 1 = -(lam • (Mᵀ * R * M * G⁻¹)) := by
    rw [Matrix.mul_assoc Mᵀ R, hRS, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
      Matrix.sub_mul, ← hGdef, mul_nonsing_inv G hG, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul]
    abel
  have hRt : Rᵀ = R := hS.transpose_inv_add_smul_one hlam
  have hGt : G⁻¹ᵀ = G⁻¹ := by rw [transpose_nonsing_inv, hGdef, transpose_mul, transpose_transpose]
  rw [hB, transpose_neg, transpose_smul, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, smul_eq_mul, sq]
  congr 1
  simp only [transpose_mul, transpose_transpose, hRt, hGt]
  rw [show M * G⁻¹ * G⁻¹ * Mᵀ * R * (M * Mᵀ) * R = (M * G⁻¹) * (G⁻¹ * Mᵀ * R * M * Mᵀ * R) by
    simp only [Matrix.mul_assoc], trace_mul_comm (M * G⁻¹)]
  simp only [Matrix.mul_assoc]

/-- The signal covariance of a teacher on the inputs is bounded if the Gram matrix is bounded
below. -/
private lemma norm_inputTeacher_le {d e : Type*} [Fintype d] [DecidableEq d] [Fintype e]
    [DecidableEq e] (M : Matrix d e ℝ) {b : ℝ} (hb : 0 < b)
    (h : ∀ x : e → ℝ, b * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Mᵀ * M) *ᵥ x) :
    IsUnit (Mᵀ * M).det ∧ ‖M * (Mᵀ * M)⁻¹ * (Mᵀ * M)⁻¹ * Mᵀ‖ ≤ b⁻¹ := by
  set G := Mᵀ * M with hGdef
  have hsymm : Gᵀ = G := by rw [hGdef, transpose_mul, transpose_transpose]
  have hP : (G - b • 1).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_smul,
        transpose_one, hsymm]
    · rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
        smul_eq_mul]
      exact sub_nonneg.2 (h x)
  have e1 : G - b • 1 + b • 1 = G := sub_add_cancel _ _
  have hG : IsUnit G.det :=
    (isUnit_iff_isUnit_det _).1 (e1 ▸ hP.isUnit_add_smul_one hb)
  have hnorm : ‖G⁻¹‖ ≤ b⁻¹ := e1 ▸ hP.l2_opNorm_inv_add_smul_one_le hb
  refine ⟨hG, ?_⟩
  have hGt : G⁻¹ᵀ = G⁻¹ := by rw [transpose_nonsing_inv, hsymm]
  set N := M * G⁻¹ with hN
  have hNN : Nᵀ * N = G⁻¹ := by
    rw [hN, transpose_mul, hGt, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ, ← hGdef,
      mul_nonsing_inv G hG, Matrix.mul_one]
  have e2 : M * G⁻¹ * G⁻¹ * Mᵀ = N * Nᵀ := by
    rw [hN, transpose_mul, hGt]
    simp only [Matrix.mul_assoc]
  have h1 := l2_opNorm_conjTranspose_mul_self N
  have h2 := l2_opNorm_conjTranspose_mul_self Nᵀ
  rw [conjTranspose_eq_transpose_of_trivial] at h1 h2
  rw [transpose_transpose, show ‖Nᵀ‖ = ‖N‖ by
    rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]] at h2
  rw [e2, h2, ← h1, hNN]
  exact hnorm

set_option hygiene false in
local notation "ϖ[" k ", " M "]" => Measure.pi fun _ : Fin (p k) =>
  Measure.map (fun g => M *ᵥ g) (Measure.pi fun _ : Fin (n k 0) => gaussianReal 0 1)

/-- As `tendsto_lintegral_of_root`, when the comparison holds only on environments in `G`, which
have probability tending to one. -/
private lemma tendsto_lintegral_of_good {Ω Z : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    [∀ k, MeasurableSpace (Z k)] {μ : ∀ k, Measure (Ω k)} {ρ : ∀ k, Ω k → Measure (Z k)}
    (hρ : ∀ k ω (B : Set (Z k)), ρ k ω B ≤ 1) {R : ∀ k, Ω k → ℝ → Prop}
    (hR : ∀ k ω, ∃ t, R k ω t) {G : ∀ k, Ω k → Prop} {f : ∀ k, Ω k → Z k → ℝ}
    {e : ∀ k, Ω k → ℝ → ℝ} {v ε : ℝ}
    (hG : Tendsto (fun k => μ k {ω | ¬ G k ω}) atTop (𝓝 0))
    (hf : Tendsto (fun k => ∫⁻ ω, ρ k ω
      {z | ∃ t, R k ω t ∧ G k ω ∧ ε / 2 ≤ |f k ω z - e k ω t|} ∂μ k) atTop (𝓝 0))
    (he : Tendsto (fun k => μ k {ω | ∃ t, R k ω t ∧ ε / 2 ≤ |e k ω t - v|}) atTop (𝓝 0)) :
    Tendsto (fun k => ∫⁻ ω, ρ k ω {z | ε ≤ |f k ω z - v|} ∂μ k) atTop (𝓝 0) := by
  have hsum := (hf.add he).add hG
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun k => ?_
  set B1 := toMeasurable (μ k) {ω | ∃ t, R k ω t ∧ ε / 2 ≤ |e k ω t - v|} with hB1
  set B2 := toMeasurable (μ k) {ω | ¬ G k ω} with hB2
  have m1 : MeasurableSet B1 := measurableSet_toMeasurable _ _
  have m2 : MeasurableSet B2 := measurableSet_toMeasurable _ _
  calc ∫⁻ ω, ρ k ω {z | ε ≤ |f k ω z - v|} ∂μ k
      ≤ ∫⁻ ω, ρ k ω {z | ∃ t, R k ω t ∧ G k ω ∧ ε / 2 ≤ |f k ω z - e k ω t|} +
          B1.indicator 1 ω + B2.indicator 1 ω ∂μ k := by
        refine lintegral_mono fun ω => ?_
        by_cases h1 : ω ∈ B1
        · rw [Set.indicator_of_mem h1]
          exact (hρ k ω _).trans (le_add_self.trans le_self_add)
        by_cases h2 : ω ∈ B2
        · rw [Set.indicator_of_mem h2]
          exact (hρ k ω _).trans le_add_self
        refine le_trans (measure_mono fun z hz => ?_) (le_self_add.trans le_self_add)
        obtain ⟨t, ht⟩ := hR k ω
        have hGω : G k ω := by
          by_contra h
          exact h2 (subset_toMeasurable _ _ h)
        have hclose : |e k ω t - v| < ε / 2 := by
          by_contra h
          exact h1 (subset_toMeasurable _ _ ⟨t, ht, not_lt.1 h⟩)
        have hz' : ε ≤ |f k ω z - v| := hz
        have := abs_sub_le (f k ω z) (e k ω t) v
        exact ⟨t, ht, hGω, by linarith⟩
    _ = _ := by
        rw [lintegral_add_right _ (measurable_one.indicator m2),
          lintegral_add_right _ (measurable_one.indicator m1), lintegral_indicator_one m1,
          lintegral_indicator_one m2, measure_toMeasurable, measure_toMeasurable]

/-- The good event of the conditional step has probability tending to one. -/
private lemma tendsto_measure_compl_inputTeacher {n : ℕ → ℕ → ℕ} {L : ℕ} {r b s : ℝ}
    (hrt : Tendsto (fun k => (n k L : ℝ) / n k 0) atTop (𝓝 r)) (hb : 0 < b)
    (hs : Tendsto (fun k => (Γ[n k, L]) {X | ‖𝐊[n k, L, X]‖ ≤ s}ᶜ) atTop (𝓝 0))
    (hlow : Tendsto (fun k => (Γ[n k, L])
      {X | ¬ ∀ x : Fin (n k 0) → ℝ, b * (x ⬝ᵥ x) ≤ x ⬝ᵥ 𝐊[n k, L, X] *ᵥ x}) atTop (𝓝 0)) :
    Tendsto (fun k => (Γ[n k, L]) {X |
      ‖matrixProduct (n k) L X * (matrixProduct (n k) L X)ᵀ‖ ≤ s ∧
        ‖((n k L : ℝ) / n k 0) • (matrixProduct (n k) L X * (𝐊[n k, L, X])⁻¹ *
          (𝐊[n k, L, X])⁻¹ * (matrixProduct (n k) L X)ᵀ)‖ ≤ (r + 1) / b}ᶜ) atTop (𝓝 0) := by
  have hsum := hs.add hlow
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [hrt.eventually_lt_const (lt_add_one r)] with k hk
  refine (measure_mono fun X hX => ?_).trans (measure_union_le _ _)
  by_contra hcon
  simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not] at hcon
  obtain ⟨h1, h2⟩ := hcon
  refine hX ⟨?_, ?_⟩
  · have a1 := l2_opNorm_conjTranspose_mul_self (matrixProduct (n k) L X)
    have a2 := l2_opNorm_conjTranspose_mul_self (matrixProduct (n k) L X)ᴴ
    rw [conjTranspose_conjTranspose, l2_opNorm_conjTranspose] at a2
    rw [conjTranspose_eq_transpose_of_trivial] at a1 a2
    rwa [a2, ← a1]
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), div_eq_mul_inv (r + 1)]
    exact mul_le_mul hk.le (norm_inputTeacher_le _ hb h2).2 (norm_nonneg _)
      ((div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hk.le)

/-- The deviation of the error for a teacher on the inputs is the deviation of the bias of ridge
regression with signal covariance `(n_L / n₀) M G⁻² Mᵀ`. -/
private lemma inputTeacher_event {d e p : ℕ} (M : Matrix (Fin d) (Fin e) ℝ) (he : 0 < e)
    (hd : 0 < d) (hp : 0 < p) {b lam t ε : ℝ} (hb : 0 < b)
    (hgood : ∀ x : Fin e → ℝ, b * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Mᵀ * M) *ᵥ x)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (hlam : 0 < lam) (ht : 0 < t)
    (hroot : t - lam = t * 𝐅[Mᵀ * M, t].trace / p)
    (hfar : ε ≤ |((Mᵀ * (S + lam • 1)⁻¹ * S * M * (Mᵀ * M)⁻¹ - 1)ᵀ *
          (Mᵀ * (S + lam • 1)⁻¹ * S * M * (Mᵀ * M)⁻¹ - 1)).trace / e -
        (1 - 2 * (𝐅[Mᵀ * M, t].trace / e) + (𝐅[Mᵀ * M, t] ^ 2).trace / e) /
          (1 - (e : ℝ) / p * ((𝐅[Mᵀ * M, t] ^ 2).trace / e))|) :
    t - lam = t * (M * Mᵀ * (M * Mᵀ + t • 1)⁻¹).trace / Fintype.card (Fin p) ∧
      ε ≤ |lam ^ 2 * ((((d : ℝ) / e) • (M * (Mᵀ * M)⁻¹ * (Mᵀ * M)⁻¹ * Mᵀ) * (S + lam • 1)⁻¹ *
            (M * Mᵀ) * (S + lam • 1)⁻¹).trace / Fintype.card (Fin d)) -
        t ^ 2 * ((((d : ℝ) / e) • (M * (Mᵀ * M)⁻¹ * (Mᵀ * M)⁻¹ * Mᵀ) *
              (M * Mᵀ + t • 1)⁻¹ * (M * Mᵀ) * (M * Mᵀ + t • 1)⁻¹).trace / Fintype.card (Fin d)) /
          (1 - (M * Mᵀ * (M * Mᵀ + t • 1)⁻¹ * (M * Mᵀ) * (M * Mᵀ + t • 1)⁻¹).trace /
            Fintype.card (Fin p))| := by
  have hG := (norm_inputTeacher_le M hb hgood).1
  have hGpsd : (Mᵀ * M).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self M
  obtain ⟨t1, t2, t3⟩ := input_teacher_traces M hG ht
  have hsq := sq_mul_trace_resolvent_sq hGpsd ht
  rw [Fintype.card_fin] at hsq
  have he' : (e : ℝ) ≠ 0 := (Nat.cast_pos.2 he).ne'
  have hd' : (d : ℝ) ≠ 0 := (Nat.cast_pos.2 hd).ne'
  have hp' : (p : ℝ) ≠ 0 := (Nat.cast_pos.2 hp).ne'
  refine ⟨by rwa [t1, Fintype.card_fin], ?_⟩
  simp only [Matrix.smul_mul, trace_smul, smul_eq_mul, Fintype.card_fin]
  rw [t2, t3]
  rw [inputTeacher_error M hG hS hlam] at hfar
  convert hfar using 3
  · field_simp
  · congr 1
    · field_simp
      linear_combination hsq
    · field_simp

/-- The conditional step for a teacher on the inputs: on weights whose Gram matrix is bounded below
the error is close to its deterministic equivalent at every root of the ridge equation. -/
private lemma tendsto_lintegral_inputTeacher_conditional {n : ℕ → ℕ → ℕ} {L : ℕ} {p : ℕ → ℕ}
    {c : ℕ → ℝ} {α lam b ε : ℝ} (hN : ∀ k, 0 < n k 0) (hNL : ∀ k, 0 < n k L) (hp : ∀ k, 0 < p k)
    (hc : ∀ ℓ < L, 0 < c ℓ) (hα : 0 < α) (hn0 : Tendsto (fun k => n k 0) atTop atTop)
    (hpt : Tendsto p atTop atTop)
    (hratio : ∀ ℓ < L, Tendsto (fun k => (n k 0 : ℝ) / n k (ℓ + 1)) atTop (𝓝 (c ℓ)))
    (hαratio : Tendsto (fun k => (n k 0 : ℝ) / p k) atTop (𝓝 α)) (hlam : 0 < lam) (hb : 0 < b)
    (hlow : Tendsto (fun k => (Γ[n k, L])
      {X | ¬ ∀ x : Fin (n k 0) → ℝ, b * (x ⬝ᵥ x) ≤ x ⬝ᵥ 𝐊[n k, L, X] *ᵥ x}) atTop (𝓝 0))
    (hε : 0 < ε) :
    Tendsto (fun k => ∫⁻ X, ϖ[k, matrixProduct (n k) L X] {z | ∃ t : ℝ, (0 < t ∧
      t - lam = t * 𝐅[𝐊[n k, L, X], t].trace / p k) ∧
      (∀ x : Fin (n k 0) → ℝ, b * (x ⬝ᵥ x) ≤ x ⬝ᵥ 𝐊[n k, L, X] *ᵥ x) ∧
      ε ≤ |(((matrixProduct (n k) L X)ᵀ * 𝐑[k, z] * 𝐒[k, z] * matrixProduct (n k) L X *
            (𝐊[n k, L, X])⁻¹ - 1)ᵀ *
          ((matrixProduct (n k) L X)ᵀ * 𝐑[k, z] * 𝐒[k, z] * matrixProduct (n k) L X *
            (𝐊[n k, L, X])⁻¹ - 1)).trace / n k 0 -
        (1 - 2 * (𝐅[𝐊[n k, L, X], t].trace / n k 0) +
            (𝐅[𝐊[n k, L, X], t] ^ 2).trace / n k 0) /
          (1 - (n k 0 : ℝ) / p k * ((𝐅[𝐊[n k, L, X], t] ^ 2).trace / n k 0))|} ∂Γ[n k, L])
      atTop (𝓝 0) := by
  have (k : ℕ) : Nonempty (Fin (n k L)) := Fin.pos_iff_nonempty.1 (hNL k)
  have (k : ℕ) : Nonempty (Fin (p k)) := Fin.pos_iff_nonempty.1 (hp k)
  obtain ⟨s, hs⟩ := exists_tendsto_measure_norm_gram hc hn0 hratio
  obtain ⟨r, hr, hrt⟩ := exists_tendsto_top_width_div hc hn0 hratio
  have hbad := tendsto_measure_compl_inputTeacher hrt hb hs hlow
  have hdim : Tendsto (fun k => (n k L : ℝ) / p k) atTop (𝓝 (r * α)) :=
    (hrt.mul hαratio).congr fun k => by
      have := (Nat.cast_pos (α := ℝ)).2 (hN k)
      field_simp
  have he : Tendsto (fun k => (n k 0 : ℝ) / (n k L : ℝ) ^ 2) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn0)).mul
      ((hrt.inv₀ hr.ne').pow 2)
    rw [zero_mul] at h
    refine h.congr fun k => ?_
    have := (Nat.cast_pos (α := ℝ)).2 (hN k)
    have := (Nat.cast_pos (α := ℝ)).2 (hNL k)
    simp only [Function.comp_apply]
    field_simp
  have hcond := tendsto_lintegral_ridge_bias_randomFeatures (μ := fun k => Γ[n k, L])
    (d := fun k => Fin (n k L)) (e := fun k => Fin (n k 0)) (ι := fun k => Fin (p k))
    (M := fun k X => matrixProduct (n k) L X)
    (A := fun k X => ((n k L : ℝ) / n k 0) • (matrixProduct (n k) L X * (𝐊[n k, L, X])⁻¹ *
      (𝐊[n k, L, X])⁻¹ * (matrixProduct (n k) L X)ᵀ))
    (s := s) (a := (r + 1) / b) hbad hlam (mul_pos hr hα) (by simpa using hpt)
    (by simpa using hdim) (by simpa using he) hε
  beta_reduce at hcond
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcond
    (fun _ => zero_le) fun k => lintegral_mono fun X => ?_
  refine measure_mono fun z hz => ?_
  obtain ⟨t, ht, hgood, hfar⟩ := hz
  have h := inputTeacher_event (matrixProduct (n k) L X) (hN k) (hNL k) (hp k) hb hgood
    (S := (Fintype.card (Fin (p k)) : ℝ)⁻¹ • ∑ i, vecMulVec (z i) (z i))
    (posSemidef_smul_sum_vecMulVec (by positivity) z) hlam ht.1 ht.2
    (by simpa only [Fintype.card_fin] using hfar)
  exact ⟨t, ht.1, h⟩

private lemma tendsto_lintegral_ridge_bias_inputTeacher_of_pos {n : ℕ → ℕ → ℕ} {L : ℕ}
    {p : ℕ → ℕ} {c : ℕ → ℝ} {α lam m ν ε : ℝ} {b : ℝ}
    (hN : ∀ k, 0 < n k 0) (hNL : ∀ k, 0 < n k L) (hp : ∀ k, 0 < p k)
    (hc : ∀ ℓ < L, 0 < c ℓ) (hα : 0 < α)
    (hn0 : Tendsto (fun k => n k 0) atTop atTop) (hpt : Tendsto p atTop atTop)
    (hratio : ∀ ℓ < L, Tendsto (fun k => (n k 0 : ℝ) / n k (ℓ + 1)) atTop (𝓝 (c ℓ)))
    (hαratio : Tendsto (fun k => (n k 0 : ℝ) / p k) atTop (𝓝 α))
    (hlam : 0 < lam) (hm : 0 < m) (hm1 : m < 1) (hcm : ∀ ℓ < L, c ℓ * m < 1) (hν : 0 < ν)
    (hαm : α * m < 1) (hνlam : ν * (1 - α * m) = lam)
    (heq : ν * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m)) (hε : 0 < ε) (hb : 0 < b)
    (hlow : Tendsto (fun k => (Γ[n k, L])
      {X | ¬ ∀ x : Fin (n k 0) → ℝ, b * (x ⬝ᵥ x) ≤ x ⬝ᵥ 𝐊[n k, L, X] *ᵥ x}) atTop (𝓝 0)) :
    Tendsto (fun k => ∫⁻ X, ϖ[k, matrixProduct (n k) L X] {z | ε ≤
      |(((matrixProduct (n k) L X)ᵀ * 𝐑[k, z] * 𝐒[k, z] * matrixProduct (n k) L X *
            (𝐊[n k, L, X])⁻¹ - 1)ᵀ *
          ((matrixProduct (n k) L X)ᵀ * 𝐑[k, z] * 𝐒[k, z] * matrixProduct (n k) L X *
            (𝐊[n k, L, X])⁻¹ - 1)).trace / n k 0 -
        (1 - 2 * m + σ[c, L, m]) / (1 - α * σ[c, L, m])|} ∂Γ[n k, L]) atTop (𝓝 0) := by
  classical
  set V := (1 - 2 * m + σ[c, L, m]) / (1 - α * σ[c, L, m]) with hV
  have hpsd (k : ℕ) (X) : (𝐊[n k, L, X]).PosSemidef := by
    simpa using posSemidef_conjTranspose_mul_self (matrixProduct (n k) L X)
  have hcond := tendsto_lintegral_inputTeacher_conditional hN hNL hp hc hα hn0 hpt hratio
    hαratio hlam hb hlow (half_pos hε)
  have hΨ : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ =>
      (1 - 2 * q.2.2.1 + q.2.2.2) / (1 - q.2.1 * q.2.2.2)) (ν, α, m, σ[c, L, m]) :=
    ContinuousAt.div (Continuous.continuousAt (by fun_prop))
      (Continuous.continuousAt (by fun_prop))
      (sub_pos.2 (mul_secondTraceLimit_lt_one hc hα hm hm1 hcm hαm)).ne'
  have hstat := ENNReal.tendsto_ofReal (tendsto_measureReal_spectral_statistic hc hα hn0 hp hratio
    hαratio hlam hm hm1 hcm hν hαm hνlam heq (half_pos hε) hΨ)
  replace hstat := hstat.congr fun _ => ofReal_measureReal
  rw [ENNReal.ofReal_zero] at hstat
  refine tendsto_lintegral_of_good
    (fun k X B => pi_map_mulVec_gaussian_apply_le_one (ι := fun k => Fin (p k))
      (d := fun k => Fin (n k L)) (e := fun k => Fin (n k 0)) k _ B)
    (R := fun k X t => 0 < t ∧ t - lam = t * 𝐅[𝐊[n k, L, X], t].trace / p k)
    (fun k X => ((hpsd k X).existsUnique_ridge_selfConsistent (Nat.cast_pos.2 (hp k)) hlam).exists)
    (G := fun k X => ∀ x : Fin (n k 0) → ℝ, b * (x ⬝ᵥ x) ≤ x ⬝ᵥ 𝐊[n k, L, X] *ᵥ x)
    (e := fun k X t => (1 - 2 * (𝐅[𝐊[n k, L, X], t].trace / n k 0) +
        (𝐅[𝐊[n k, L, X], t] ^ 2).trace / n k 0) /
      (1 - (n k 0 : ℝ) / p k * ((𝐅[𝐊[n k, L, X], t] ^ 2).trace / n k 0)))
    hlow hcond
    (by simpa only [and_assoc, hV] using hstat)

/-- **The bias of ridge regression on deep linear Gaussian features for a teacher on the inputs**:
the error `|Mᵀ v - w|²` of the noiseless teacher `y = g · w`, averaged over an isotropic `w`, where
`v` is the ridge solution on the features `M g`. If every hidden width exceeds the input width in
proportion, it tends in probability to `(1 - 2 m + σ) / (1 - α σ)`. -/
theorem tendsto_lintegral_ridge_bias_inputTeacher {n : ℕ → ℕ → ℕ} {L : ℕ}
    {p : ℕ → ℕ} {c : ℕ → ℝ} {α lam m ν ε : ℝ}
    (hc : ∀ ℓ < L, 0 < c ℓ) (hc1 : ∀ ℓ < L, c ℓ < 1) (hα : 0 < α)
    (hn0 : Tendsto (fun k => n k 0) atTop atTop) (hpt : Tendsto p atTop atTop)
    (hratio : ∀ ℓ < L, Tendsto (fun k => (n k 0 : ℝ) / n k (ℓ + 1)) atTop (𝓝 (c ℓ)))
    (hαratio : Tendsto (fun k => (n k 0 : ℝ) / p k) atTop (𝓝 α))
    (hlam : 0 < lam) (hm : 0 < m) (hm1 : m < 1) (hcm : ∀ ℓ < L, c ℓ * m < 1) (hν : 0 < ν)
    (hαm : α * m < 1) (hνlam : ν * (1 - α * m) = lam)
    (heq : ν * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m)) (hε : 0 < ε) :
    Tendsto (fun k => ∫⁻ X, ϖ[k, matrixProduct (n k) L X] {z | ε ≤
      |(((matrixProduct (n k) L X)ᵀ * 𝐑[k, z] * 𝐒[k, z] * matrixProduct (n k) L X *
            (𝐊[n k, L, X])⁻¹ - 1)ᵀ *
          ((matrixProduct (n k) L X)ᵀ * 𝐑[k, z] * 𝐒[k, z] * matrixProduct (n k) L X *
            (𝐊[n k, L, X])⁻¹ - 1)).trace / n k 0 -
        (1 - 2 * m + σ[c, L, m]) / (1 - α * σ[c, L, m])|} ∂Γ[n k, L]) atTop (𝓝 0) := by
  obtain ⟨b, hb, hlow⟩ := exists_tendsto_measure_not_le_gram hc hc1 hn0 hratio
  obtain ⟨r, hr, hrt⟩ := exists_tendsto_top_width_div hc hn0 hratio
  have hNL : ∀ᶠ k in atTop, 0 < n k L := by
    filter_upwards [hrt.eventually_const_lt hr] with k hk
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [h, Nat.cast_zero, zero_div] at hk
    exact hk.false
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hn0.eventually_gt_atTop 0).and ((hpt.eventually_gt_atTop 0).and hNL))
  have hshift := tendsto_add_atTop_nat N
  refine (tendsto_add_atTop_iff_nat N).1 (tendsto_lintegral_ridge_bias_inputTeacher_of_pos
    (n := fun k => n (k + N)) (p := fun k => p (k + N)) (b := b)
    (fun k => (hN _ (Nat.le_add_left _ _)).1) (fun k => (hN _ (Nat.le_add_left _ _)).2.2)
    (fun k => (hN _ (Nat.le_add_left _ _)).2.1) hc hα (hn0.comp hshift) (hpt.comp hshift)
    (fun ℓ h => (hratio ℓ h).comp hshift) (hαratio.comp hshift) hlam hm hm1 hcm hν hαm hνlam
    heq hε hb (hlow.comp hshift))

end LinearRegression.DoubleDescent

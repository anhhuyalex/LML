/-
Copyright (c) 2027 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.RandomFeatureRidge
public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.GaussianProductSecondTrace
import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.LatentTeacherRidge
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.RidgeResolvent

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
  inputs, for hidden widths in any proportion; the limit is `(1 - 2 m + σ) / (1 - α σ)`.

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

set_option hygiene false in
local notation "γ[" k "]" => Measure.pi fun _ : Fin (p k) => Measure.pi fun _ : Fin (n k 0) =>
  gaussianReal 0 1
set_option hygiene false in
local notation "Σ̂[" k ", " x "]" => ((p k : ℝ)⁻¹ • ∑ i, vecMulVec (x i) (x i))
/-- The matrix `Mᵀ (M Σ̂ Mᵀ + λ)⁻¹ M Σ̂ - 1`, which maps a teacher `w` to the error `Mᵀ v - w`. -/
local notation "𝐁[" M ", " S ", " lam "]" => (Mᵀ * (M * S * Mᵀ + lam • 1)⁻¹ * M * S - 1)

private lemma tendsto_lintegral_ridge_bias_inputTeacher_of_pos {n : ℕ → ℕ → ℕ} {L : ℕ}
    {p : ℕ → ℕ} {c : ℕ → ℝ} {α lam m ν ε : ℝ}
    (hN : ∀ k, 0 < n k 0) (hp : ∀ k, 0 < p k) (hc : ∀ ℓ < L, 0 < c ℓ) (hα : 0 < α)
    (hn0 : Tendsto (fun k => n k 0) atTop atTop) (hpt : Tendsto p atTop atTop)
    (hratio : ∀ ℓ < L, Tendsto (fun k => (n k 0 : ℝ) / n k (ℓ + 1)) atTop (𝓝 (c ℓ)))
    (hαratio : Tendsto (fun k => (n k 0 : ℝ) / p k) atTop (𝓝 α))
    (hlam : 0 < lam) (hm : 0 < m) (hm1 : m < 1) (hcm : ∀ ℓ < L, c ℓ * m < 1) (hν : 0 < ν)
    (hαm : α * m < 1) (hνlam : ν * (1 - α * m) = lam)
    (heq : ν * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m)) (hε : 0 < ε) :
    Tendsto (fun k => ∫⁻ X, γ[k] {x | ε ≤
      |(𝐁[matrixProduct (n k) L X, Σ̂[k, x], lam]ᵀ *
            𝐁[matrixProduct (n k) L X, Σ̂[k, x], lam]).trace / n k 0 -
        (1 - 2 * m + σ[c, L, m]) / (1 - α * σ[c, L, m])|} ∂Γ[n k, L]) atTop (𝓝 0) := by
  classical
  have (k : ℕ) : Nonempty (Fin (n k 0)) := Fin.pos_iff_nonempty.1 (hN k)
  have (k : ℕ) : Nonempty (Fin (p k)) := Fin.pos_iff_nonempty.1 (hp k)
  set V := (1 - 2 * m + σ[c, L, m]) / (1 - α * σ[c, L, m]) with hV
  have hpsd (k : ℕ) (X) : (𝐊[n k, L, X]).PosSemidef := by
    simpa using posSemidef_conjTranspose_mul_self (matrixProduct (n k) L X)
  obtain ⟨s, hs⟩ := exists_tendsto_measure_norm_gram hc hn0 hratio
  have hcond := tendsto_lintegral_ridge_latentTeacher (μ := fun k => Γ[n k, L])
    (e := fun k => Fin (n k 0)) (ι := fun k => Fin (p k)) (G := fun k X => 𝐊[n k, L, X]) (s := s)
    hpsd hs hlam hα (by simpa using hpt) (by simpa using hαratio) (half_pos hε)
  simp only [Fintype.card_fin] at hcond
  have hΨ : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ =>
      (1 - 2 * q.2.2.1 + q.2.2.2) / (1 - q.2.1 * q.2.2.2)) (ν, α, m, σ[c, L, m]) :=
    ContinuousAt.div (Continuous.continuousAt (by fun_prop))
      (Continuous.continuousAt (by fun_prop))
      (sub_pos.2 (mul_secondTraceLimit_lt_one hc hα hm hm1 hcm hαm)).ne'
  have hstat := ENNReal.tendsto_ofReal (tendsto_measureReal_spectral_statistic hc hα hn0 hp hratio
    hαratio hlam hm hm1 hcm hν hαm hνlam heq (half_pos hε) hΨ)
  replace hstat := hstat.congr fun _ => ofReal_measureReal
  rw [ENNReal.ofReal_zero] at hstat
  have herr (k : ℕ) (X) (x : Fin (p k) → Fin (n k 0) → ℝ) :
      (𝐁[matrixProduct (n k) L X, Σ̂[k, x], lam]ᵀ *
          𝐁[matrixProduct (n k) L X, Σ̂[k, x], lam]).trace =
        lam ^ 2 * (((𝐊[n k, L, X] * Σ̂[k, x] + lam • 1)⁻¹)ᵀ *
          (𝐊[n k, L, X] * Σ̂[k, x] + lam • 1)⁻¹).trace := by
    rw [(ridge_latent_sub_one_eq (matrixProduct (n k) L X)
        (posSemidef_smul_sum_vecMulVec (by positivity) x) hlam).2.2, transpose_neg,
      transpose_smul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, trace_smul, smul_eq_mul, sq]
  simp only [herr, mul_div_assoc]
  refine tendsto_lintegral_of_root (fun k X B => prob_le_one)
    (R := fun k X t => 0 < t ∧ t - lam = t * 𝐅[𝐊[n k, L, X], t].trace / p k)
    (fun k X => ((hpsd k X).existsUnique_ridge_selfConsistent (Nat.cast_pos.2 (hp k)) hlam).exists)
    (e := fun k X t => (1 - 2 * (𝐅[𝐊[n k, L, X], t].trace / n k 0) +
        (𝐅[𝐊[n k, L, X], t] ^ 2).trace / n k 0) /
      (1 - (𝐅[𝐊[n k, L, X], t] ^ 2).trace / p k))
    hcond ?_
  have hid (k : ℕ) (y : ℝ) : (n k 0 : ℝ) / p k * (y / n k 0) = y / p k := by
    have : (n k 0 : ℝ) ≠ 0 := (Nat.cast_pos.2 (hN k)).ne'
    field_simp
  simpa only [and_assoc, hV, hid] using hstat

/-- **The bias of ridge regression on deep linear Gaussian features for a teacher on the inputs**:
the error `|Mᵀ v - w|²` of the noiseless teacher `y = g · w`, averaged over an isotropic `w`, where
`v` is the ridge solution on the features `M g`. For hidden widths of any proportion, including
bottlenecks narrower than the input, it tends in probability to `(1 - 2 m + σ) / (1 - α σ)`. -/
theorem tendsto_lintegral_ridge_bias_inputTeacher {n : ℕ → ℕ → ℕ} {L : ℕ}
    {p : ℕ → ℕ} {c : ℕ → ℝ} {α lam m ν ε : ℝ}
    (hc : ∀ ℓ < L, 0 < c ℓ) (hα : 0 < α)
    (hn0 : Tendsto (fun k => n k 0) atTop atTop) (hpt : Tendsto p atTop atTop)
    (hratio : ∀ ℓ < L, Tendsto (fun k => (n k 0 : ℝ) / n k (ℓ + 1)) atTop (𝓝 (c ℓ)))
    (hαratio : Tendsto (fun k => (n k 0 : ℝ) / p k) atTop (𝓝 α))
    (hlam : 0 < lam) (hm : 0 < m) (hm1 : m < 1) (hcm : ∀ ℓ < L, c ℓ * m < 1) (hν : 0 < ν)
    (hαm : α * m < 1) (hνlam : ν * (1 - α * m) = lam)
    (heq : ν * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m)) (hε : 0 < ε) :
    Tendsto (fun k => ∫⁻ X, γ[k] {x | ε ≤
      |(𝐁[matrixProduct (n k) L X, Σ̂[k, x], lam]ᵀ *
            𝐁[matrixProduct (n k) L X, Σ̂[k, x], lam]).trace / n k 0 -
        (1 - 2 * m + σ[c, L, m]) / (1 - α * σ[c, L, m])|} ∂Γ[n k, L]) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hn0.eventually_gt_atTop 0).and (hpt.eventually_gt_atTop 0))
  have hshift := tendsto_add_atTop_nat N
  exact (tendsto_add_atTop_iff_nat N).1 (tendsto_lintegral_ridge_bias_inputTeacher_of_pos
    (n := fun k => n (k + N)) (p := fun k => p (k + N)) (fun k => (hN _ (Nat.le_add_left _ _)).1)
    (fun k => (hN _ (Nat.le_add_left _ _)).2) hc hα (hn0.comp hshift) (hpt.comp hshift)
    (fun ℓ h => (hratio ℓ h).comp hshift) (hαratio.comp hshift) hlam hm hm1 hcm hν hαm hνlam heq hε)

end LinearRegression.DoubleDescent

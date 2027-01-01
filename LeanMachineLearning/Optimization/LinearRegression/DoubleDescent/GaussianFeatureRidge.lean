/-
Copyright (c) 2027 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.RandomFeatureRidge
public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.GaussianProductSecondTrace
import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.LatentTeacherLearningCurve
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

set_option hygiene false in
local notation "π[" k ", " Y "]" => Measure.pi fun _ : Fin (p k) =>
  Measure.map (fun g => Yᵀ *ᵥ g) (Measure.pi fun _ : Fin (n k L) => gaussianReal 0 1)
set_option hygiene false in
local notation "𝐒[" k ", " z "]" => ((p k : ℝ)⁻¹ • ∑ i, vecMulVec (z i) (z i))
set_option hygiene false in
local notation "𝐑[" k ", " z "]" => (𝐒[k, z] + lam • 1)⁻¹

/-- The limit of the second trace as a function of the limit `x` of the first. -/
local notation "σ[" c ", " L ", " x "]" =>
  (x - (x⁻¹ + (1 - x)⁻¹ + ∑ ℓ ∈ Finset.range L, c ℓ / (1 - c ℓ * x))⁻¹)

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
  obtain ⟨g, hgm, hg, hsol⟩ :=
    exists_resolventLimit_productEquation (fun ℓ h => (hc ℓ h).le) hm hm1 hcm hν heq
  set D := m⁻¹ + (1 - m)⁻¹ + ∑ ℓ ∈ Finset.range L, c ℓ / (1 - c ℓ * m) with hDdef
  have hD : 0 < D := add_pos_of_pos_of_nonneg
    (add_pos (inv_pos.2 hm) (inv_pos.2 (sub_pos.2 hm1)))
    (Finset.sum_nonneg fun ℓ hℓ => div_nonneg (hc ℓ (Finset.mem_range.1 hℓ)).le
      (sub_pos.2 (hcm ℓ (Finset.mem_range.1 hℓ))).le)
  have hσ : g ν + ν * (-(ν * D))⁻¹ = m - D⁻¹ := by
    have := hν.ne'
    have := hD.ne'
    rw [hgm]
    field_simp
    ring
  have hstat := tendsto_measureReal_ridgeRoot_statistic (fun k => Γ[n k, L])
    (M := fun k X => 𝐊[n k, L, X]) (fun k X => by
      simpa using posSemidef_conjTranspose_mul_self (matrixProduct (n k) L X))
    (N := fun k => (p k : ℝ)) (.of_forall fun k => Nat.cast_pos.2 (hp k)) (α := α) hα
    (by simpa using hαratio) hlam hν (by rwa [hgm]) (by rwa [hgm]) hg
    (hsol.mono fun t h τ hτ => by
      simpa using tendsto_measureReal_of_le_abs_trace_resolvent_sub hc hn0 hratio h.1 h.2.1
        h.2.2.1 h.2.2.2 hτ _ (.of_forall fun _ _ hX => hX)) (Ψ := Ψ) (by rwa [hσ, hgm]) hε
  rw [hσ, hgm] at hstat
  simpa only [Fintype.card_fin] using hstat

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
  obtain ⟨s, hs⟩ := exists_tendsto_measure_norm_gram hc hn0 hratio
  obtain ⟨g, hgm, hg, hsol⟩ :=
    exists_resolventLimit_productEquation (fun ℓ h => (hc ℓ h).le) hm hm1 hcm hν heq
  set D := m⁻¹ + (1 - m)⁻¹ + ∑ ℓ ∈ Finset.range L, c ℓ / (1 - c ℓ * m) with hDdef
  have hD : 0 < D := add_pos_of_pos_of_nonneg
    (add_pos (inv_pos.2 hm) (inv_pos.2 (sub_pos.2 hm1)))
    (Finset.sum_nonneg fun ℓ hℓ => div_nonneg (hc ℓ (Finset.mem_range.1 hℓ)).le
      (sub_pos.2 (hcm ℓ (Finset.mem_range.1 hℓ))).le)
  have hσ : g ν + ν * (-(ν * D))⁻¹ = m - D⁻¹ := by
    have := hν.ne'
    have := hD.ne'
    rw [hgm]
    field_simp
    ring
  have h := tendsto_lintegral_ridge_latentTeacher_of_trace (μ := fun k => Γ[n k, L])
    (e := fun k => Fin (n k 0)) (ι := fun k => Fin (p k)) (G := fun k X => 𝐊[n k, L, X]) (s := s)
    (α := α) (fun k X => by
      simpa using posSemidef_conjTranspose_mul_self (matrixProduct (n k) L X)) hs hlam hα
    (by simpa using hpt) (by simpa using hαratio) hν (by rwa [hgm]) (by rwa [hgm]) hg
    (hsol.mono fun t h τ hτ => by
      simpa using tendsto_measureReal_of_le_abs_trace_resolvent_sub hc hn0 hratio h.1 h.2.1
        h.2.2.1 h.2.2.2 hτ _ (.of_forall fun _ _ hX => hX))
    (by rw [hσ]; exact (mul_secondTraceLimit_lt_one hc hα hm hm1 hcm hαm).ne) hε
  rw [hσ, hgm] at h
  simp only [Fintype.card_fin] at h
  have herr (k : ℕ) (X) (x : Fin (p k) → Fin (n k 0) → ℝ) :
      (𝐁[matrixProduct (n k) L X, Σ̂[k, x], lam]ᵀ *
          𝐁[matrixProduct (n k) L X, Σ̂[k, x], lam]).trace =
        lam ^ 2 * (((𝐊[n k, L, X] * Σ̂[k, x] + lam • 1)⁻¹)ᵀ *
          (𝐊[n k, L, X] * Σ̂[k, x] + lam • 1)⁻¹).trace := by
    rw [(ridge_latent_sub_one_eq (matrixProduct (n k) L X)
        (posSemidef_smul_sum_vecMulVec (by positivity) x) hlam).2.2, transpose_neg,
      transpose_smul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, trace_smul, smul_eq_mul, sq]
  simpa only [herr, mul_div_assoc] using h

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

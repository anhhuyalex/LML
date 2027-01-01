/-
Copyright (c) 2027 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.GaussianProduct
public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.LatentTeacherLearningCurve
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.SpectralTransformDeriv
import LeanMachineLearning.ForMathlib.Topology.Order.ProductRidge
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# The learning curve of deep linear Gaussian features on structured data

Data are `x = H g` with `g ∼ N(0, I)`, features are `Y x` for a normalised product `Y` of Gaussian
layers and labels are `g · w` with `w` isotropic. Suppose the population `Σ = Hᵀ H` is bounded and
`tr (Σ (Σ + ρ)⁻¹) / n₀ → g ρ` for `ρ > 0`. For every `λ > 0` there is a `ρ` with
`λ = ρ ∏ ℓ (1 - c ℓ m) (1 - α m)`, `m = g ρ`, and the ridge error tends to
`(1 - 2 m + σ) / (1 - α σ)` with `σ = m - q / (1 + q ∑ ℓ, c ℓ / (1 - c ℓ m))` and `q = -ρ g' ρ`.
The differentiability of `g` is proved, not assumed.

## Main results

* `LinearRegression.DoubleDescent.tendsto_lintegral_ridge_structuredFeatures`

## References

* J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*,
  PhD thesis, Harvard University, 2024, Proposition 12.3.1, derives the curve with replicas, for a
  general teacher on the data. The teacher here is isotropic in the white coordinates `g`, that is,
  the teacher on the data `x` has covariance `Σ⁻¹`; other teachers are not covered.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

namespace LinearRegression.DoubleDescent

set_option quotPrecheck false

local notation "Γ[" n ", " L "]" => Measure.pi fun ℓ : Fin L =>
  Measure.pi fun _ : Fin (n (Fin.val ℓ + 1)) => Measure.pi fun _ : Fin (n (Fin.val ℓ)) =>
    gaussianReal 0 1
local notation "𝐅[" M ", " t "]" => (M * (M + t • 1)⁻¹)
/-- The product of the layer factors at the first trace `x`. -/
local notation "𝐏[" c ", " L ", " x "]" => (∏ ℓ ∈ Finset.range L, (1 - c ℓ * x))
/-- The second trace of the limit, as a function of the first trace `x` and `q = -ρ g' ρ`. -/
local notation "σ[" c ", " L ", " x ", " q "]" =>
  (x - q / (1 + q * ∑ ℓ ∈ Finset.range L, c ℓ / (1 - c ℓ * x)))

/-- The effective ridge of the features as a function of the ridge `ρ` of the population:
`ρ ↦ ρ ∏ ℓ (1 - c ℓ g ρ)` has a local inverse at `ρ`, with the stated derivative. -/
private lemma exists_populationRidge_inverse {L : ℕ} {c : ℕ → ℝ} {g : ℝ → ℝ} {g' ρ : ℝ}
    (hc : ∀ ℓ < L, 0 ≤ c ℓ) (hρ : 0 < ρ) (hcm : ∀ ℓ < L, c ℓ * g ρ < 1) (hg' : g' ≤ 0)
    (hg : HasStrictDerivAt g g' ρ) :
    ∃ r : ℝ → ℝ, r (ρ * 𝐏[c, L, g ρ]) = ρ ∧
      HasStrictDerivAt r (𝐏[c, L, g ρ] *
        (1 + -ρ * g' * ∑ ℓ ∈ Finset.range L, c ℓ / (1 - c ℓ * g ρ)))⁻¹ (ρ * 𝐏[c, L, g ρ]) ∧
      ∀ᶠ t in 𝓝 (ρ * 𝐏[c, L, g ρ]), r t * 𝐏[c, L, g (r t)] = t := by
  have h2 : ∀ ℓ ∈ Finset.range L, 1 - c ℓ * g ρ ≠ 0 := fun ℓ hℓ =>
    (sub_pos.2 (hcm ℓ (Finset.mem_range.1 hℓ))).ne'
  set S := ∑ ℓ ∈ Finset.range L, c ℓ / (1 - c ℓ * g ρ) with hS
  have hd : HasStrictDerivAt (fun x => x * 𝐏[c, L, g x])
      (𝐏[c, L, g ρ] * (1 + -ρ * g' * S)) ρ := by
    have h := (hasStrictDerivAt_id ρ).fun_mul (HasStrictDerivAt.fun_finsetProd
      (u := Finset.range L) (f := fun ℓ x => 1 - c ℓ * g x) (x := ρ)
      fun ℓ _ => (hg.const_mul (c ℓ)).const_sub 1)
    refine h.congr_deriv ?_
    have hsum : ∑ ℓ ∈ Finset.range L,
        (∏ j ∈ (Finset.range L).erase ℓ, (1 - c j * g ρ)) • -(c ℓ * g') =
        -(g' * 𝐏[c, L, g ρ] * S) := by
      rw [hS, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have e : (1 - c ℓ * g ρ) * (c ℓ / (1 - c ℓ * g ρ)) = c ℓ := mul_div_cancel₀ _ (h2 ℓ hℓ)
      rw [← Finset.mul_prod_erase _ _ hℓ, smul_eq_mul]
      linear_combination (g' * ∏ j ∈ (Finset.range L).erase ℓ, (1 - c j * g ρ)) * e
    rw [hsum, id_eq]
    ring
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun ℓ hℓ => div_nonneg (hc ℓ (Finset.mem_range.1 hℓ))
    (sub_pos.2 (hcm ℓ (Finset.mem_range.1 hℓ))).le
  have hne : 𝐏[c, L, g ρ] * (1 + -ρ * g' * S) ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 h2) (ne_of_gt ?_)
    exact add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 hρ.le) hg') hS0)
  exact ⟨hd.localInverse (fun x => x * 𝐏[c, L, g x]) _ ρ hne,
    (hd.hasStrictFDerivAt_equiv hne).localInverse_apply_image, hd.to_localInverse hne,
    (hd.hasStrictFDerivAt_equiv hne).eventually_right_inverse⟩

/-- Convergence of the first trace in probability, from convergence in mean. -/
private lemma tendsto_measureReal_trace_structured {n : ℕ → ℕ → ℕ} {L : ℕ} {c : ℕ → ℝ}
    (hc : ∀ ℓ < L, 0 < c ℓ) (hn0 : Tendsto (fun k => n k 0) atTop atTop)
    (hratio : ∀ ℓ < L, Tendsto (fun k => (n k 0 : ℝ) / n k (ℓ + 1)) atTop (𝓝 (c ℓ)))
    (hN : ∀ k, 0 < n k 0) {H : ∀ k, Matrix (Fin (n k 0)) (Fin (n k 0)) ℝ} {h : ℝ}
    (hH : ∀ k, ‖H k‖ ≤ h) {g : ℝ → ℝ}
    (hg : ∀ ν, 0 < ν → Tendsto (fun k => ((H k)ᵀ * H k *
      ((H k)ᵀ * H k + ν • 1)⁻¹).trace / (n k 0 : ℝ)) atTop (𝓝 (g ν)))
    {t m τ : ℝ} (ht : 0 < t) (hm0 : 0 ≤ m) (hcm : ∀ ℓ < L, c ℓ * m < 1)
    (heq : m = g (t / 𝐏[c, L, m])) (hτ : 0 < τ) :
    Tendsto (fun k => (Γ[n k, L]).real {X | τ ≤ |𝐅[(matrixProduct (n k) L X * H k)ᵀ *
      (matrixProduct (n k) L X * H k), t].trace / (n k 0 : ℝ) - m|}) atTop (𝓝 0) := by
  have hE := tendsto_integral_abs_trace_resolvent_sub_gaussianProduct_population n L hc hn0 hratio
    hH hg ht hm0 hcm heq
  have h0 := hE.div_const τ
  rw [zero_div] at h0
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun k => ?_) h0
  have : Nonempty (Fin (n k 0)) := Fin.pos_iff_nonempty.1 (hN k)
  set K := fun X => (matrixProduct (n k) L X * H k)ᵀ * (matrixProduct (n k) L X * H k) with hKdef
  have hK : Continuous K :=
    ((continuous_matrixProduct (n k) L).matrix_mul continuous_const).matrix_transpose.matrix_mul
      ((continuous_matrixProduct (n k) L).matrix_mul continuous_const)
  have hpsd (X) : (K X).PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self (matrixProduct (n k) L X * H k)
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hint : Integrable (fun X => |𝐅[K X, t].trace / (n k 0 : ℝ) - m|) (Γ[n k, L]) := by
    have hcont : Continuous fun X => |𝐅[K X, t].trace / (n k 0 : ℝ) - m| :=
      (((hK.matrix_mul (continuous_inv_add_smul_one hK hpsd ht)).matrix_trace.div_const
        _).sub continuous_const).abs
    refine Integrable.of_bound hcont.aestronglyMeasurable (1 + m) (.of_forall fun X => ?_)
    have h := (hpsd X).trace_mul_inv_add_smul_one_div_card_mem_Icc ht
    rw [Fintype.card_fin] at h
    rw [Real.norm_eq_abs, abs_abs, abs_sub_le_iff]
    constructor <;> linarith [h.1, h.2]
  rw [le_div_iff₀' hτ]
  exact mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => abs_nonneg _) hint τ

/-- The Gram matrix of the structured features is bounded with probability tending to one. -/
private lemma exists_tendsto_measure_norm_structured {n : ℕ → ℕ → ℕ} {L : ℕ} {c : ℕ → ℝ}
    (hc : ∀ ℓ < L, 0 < c ℓ) (hn0 : Tendsto (fun k => n k 0) atTop atTop)
    (hratio : ∀ ℓ < L, Tendsto (fun k => (n k 0 : ℝ) / n k (ℓ + 1)) atTop (𝓝 (c ℓ)))
    {H : ∀ k, Matrix (Fin (n k 0)) (Fin (n k 0)) ℝ} {h : ℝ} (hH : ∀ k, ‖H k‖ ≤ h) :
    ∃ s : ℝ, Tendsto (fun k => (Γ[n k, L]) {X | ‖(matrixProduct (n k) L X * H k)ᵀ *
      (matrixProduct (n k) L X * H k)‖ ≤ s}ᶜ) atTop (𝓝 0) := by
  obtain ⟨C, hC, hY⟩ := exists_tendsto_measureReal_opNorm_matrixProduct n L hc hn0 hratio
  have h' := (ENNReal.tendsto_ofReal hY).congr fun _ => ofReal_measureReal
  rw [ENNReal.ofReal_zero] at h'
  have hh : 0 ≤ h := (norm_nonneg _).trans (hH 0)
  refine ⟨(C * h) ^ 2, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
    (fun _ => zero_le) fun k => measure_mono fun X hX => ?_⟩
  by_contra hcon
  refine hX ?_
  set M := matrixProduct (n k) L X * H k with hM
  have e := l2_opNorm_conjTranspose_mul_self M
  rw [conjTranspose_eq_transpose_of_trivial] at e
  change ‖Mᵀ * M‖ ≤ (C * h) ^ 2
  rw [e, ← sq]
  refine pow_le_pow_left₀ (norm_nonneg _) ((l2_opNorm_mul _ _).trans ?_) 2
  exact mul_le_mul (not_lt.1 hcon) (hH k) (norm_nonneg _) hC

/-- `Mᵀ M` is positive semidefinite. -/
private lemma posSemidef_population {d e : ℕ → Type*} [∀ k, Fintype (d k)]
    (M : ∀ k, Matrix (d k) (e k) ℝ) (k : ℕ) : ((M k)ᵀ * M k).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (M k)
  rwa [conjTranspose_eq_transpose_of_trivial] at h

/-- `‖Hᵀ H‖ ≤ h²`. -/
private lemma norm_population_le {d : ℕ → Type*} [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)]
    {H : ∀ k, Matrix (d k) (d k) ℝ} {h : ℝ} (hH : ∀ k, ‖H k‖ ≤ h) (k : ℕ) :
    ‖(H k)ᵀ * H k‖ ≤ h * h := by
  have e := l2_opNorm_conjTranspose_mul_self (H k)
  rw [conjTranspose_eq_transpose_of_trivial] at e
  rw [e]
  exact mul_le_mul (hH k) (hH k) (norm_nonneg _) ((norm_nonneg _).trans (hH k))

/-- The first trace of the structured features converges at every ridge near `ν`. -/
private lemma first_trace_near {n : ℕ → ℕ → ℕ} {L : ℕ} {c : ℕ → ℝ}
    (hc : ∀ ℓ < L, 0 < c ℓ) (hn0 : Tendsto (fun k => n k 0) atTop atTop)
    (hratio : ∀ ℓ < L, Tendsto (fun k => (n k 0 : ℝ) / n k (ℓ + 1)) atTop (𝓝 (c ℓ)))
    (hN : ∀ k, 0 < n k 0) {H : ∀ k, Matrix (Fin (n k 0)) (Fin (n k 0)) ℝ} {h : ℝ}
    (hH : ∀ k, ‖H k‖ ≤ h) {g r : ℝ → ℝ} {g' r' ν ρ : ℝ}
    (hg : ∀ ν, 0 < ν → Tendsto (fun k => ((H k)ᵀ * H k *
      ((H k)ᵀ * H k + ν • 1)⁻¹).trace / (n k 0 : ℝ)) atTop (𝓝 (g ν)))
    (hν : 0 < ν) (hρ : 0 < ρ) (hcm : ∀ ℓ < L, c ℓ * g ρ < 1) (hrν : r ν = ρ)
    (hr : HasDerivAt r r' ν) (hd : HasDerivAt g g' ρ)
    (hinv : ∀ᶠ t in 𝓝 ν, r t * 𝐏[c, L, g (r t)] = t) :
    ∀ᶠ t in 𝓝 ν, ∀ τ, 0 < τ → Tendsto (fun k => (Γ[n k, L]).real
      {X | τ ≤ |𝐅[(matrixProduct (n k) L X * H k)ᵀ * (matrixProduct (n k) L X * H k), t].trace /
        Fintype.card (Fin (n k 0)) - g (r t)|}) atTop (𝓝 0) := by
  have hrc : Tendsto r (𝓝 ν) (𝓝 ρ) := hrν ▸ hr.continuousAt
  have hgc : Tendsto (fun t => g (r t)) (𝓝 ν) (𝓝 (g ρ)) := hd.continuousAt.tendsto.comp hrc
  have hc1 : ∀ᶠ t in 𝓝 ν, ∀ ℓ < L, c ℓ * g (r t) < 1 := by
    have h := (Finset.range L).eventually_all.2 fun ℓ hℓ =>
      (hgc.const_mul (c ℓ)).eventually_lt_const (u := 1) (hcm ℓ (Finset.mem_range.1 hℓ))
    exact h.mono fun x hx ℓ hℓ => hx ℓ (Finset.mem_range.2 hℓ)
  filter_upwards [hc1, hinv, eventually_gt_nhds hν, hrc.eventually (eventually_gt_nhds hρ)]
    with t htc hti ht hrt τ hτ
  have hP : 0 < 𝐏[c, L, g (r t)] :=
    Finset.prod_pos fun ℓ hℓ => sub_pos.2 (htc ℓ (Finset.mem_range.1 hℓ))
  have hm0 : 0 ≤ g (r t) := ge_of_tendsto' (hg _ hrt) fun k => by
    have h := (posSemidef_population H k).trace_mul_inv_add_smul_one_sq_bounds hrt
    exact div_nonneg (h.1.trans h.2.1) (Nat.cast_nonneg _)
  simp only [Fintype.card_fin]
  refine tendsto_measureReal_trace_structured hc hn0 hratio hN hH hg ht hm0 htc ?_ hτ
  rw [eq_div_iff hP.ne' |>.2 hti |>.symm]

set_option hygiene false in
local notation "γ[" k "]" => Measure.pi fun _ : Fin (p k) => Measure.pi fun _ : Fin (n k 0) =>
  gaussianReal 0 1
set_option hygiene false in
local notation "Σ̂[" k ", " x "]" => ((p k : ℝ)⁻¹ • ∑ i, vecMulVec (x i) (x i))
/-- The matrix `Mᵀ (M Σ̂ Mᵀ + λ)⁻¹ M Σ̂ - 1`, which maps a teacher `w` to the error `Mᵀ v - w`. -/
local notation "𝐁[" M ", " S ", " lam "]" => (Mᵀ * (M * S * Mᵀ + lam • 1)⁻¹ * M * S - 1)

private lemma tendsto_lintegral_ridge_structuredFeatures_of_pos {n : ℕ → ℕ → ℕ} {L : ℕ}
    {p : ℕ → ℕ} {c : ℕ → ℝ} {α lam ρ ε : ℝ} (hN : ∀ k, 0 < n k 0) (hp : ∀ k, 0 < p k)
    (hc : ∀ ℓ < L, 0 < c ℓ) (hα : 0 < α) (hn0 : Tendsto (fun k => n k 0) atTop atTop)
    (hpt : Tendsto p atTop atTop)
    (hratio : ∀ ℓ < L, Tendsto (fun k => (n k 0 : ℝ) / n k (ℓ + 1)) atTop (𝓝 (c ℓ)))
    (hαratio : Tendsto (fun k => (n k 0 : ℝ) / p k) atTop (𝓝 α))
    {H : ∀ k, Matrix (Fin (n k 0)) (Fin (n k 0)) ℝ} {h : ℝ} (hH : ∀ k, ‖H k‖ ≤ h) {g : ℝ → ℝ}
    (hg : ∀ ν, 0 < ν → Tendsto (fun k => ((H k)ᵀ * H k *
      ((H k)ᵀ * H k + ν • 1)⁻¹).trace / (n k 0 : ℝ)) atTop (𝓝 (g ν)))
    (hlam : 0 < lam) (hρ : 0 < ρ) (hcm : ∀ ℓ < L, c ℓ * g ρ < 1) (hαm : α * g ρ < 1)
    (heq : ρ * 𝐏[c, L, g ρ] * (1 - α * g ρ) = lam) (hε : 0 < ε) :
    Tendsto (fun k => ∫⁻ X, γ[k] {x | ε ≤
      |(𝐁[matrixProduct (n k) L X * H k, Σ̂[k, x], lam]ᵀ *
            𝐁[matrixProduct (n k) L X * H k, Σ̂[k, x], lam]).trace / n k 0 -
        (1 - 2 * g ρ + σ[c, L, g ρ, -ρ * deriv g ρ]) /
          (1 - α * σ[c, L, g ρ, -ρ * deriv g ρ])|} ∂Γ[n k, L]) atTop (𝓝 0) := by
  classical
  have (k : ℕ) : Nonempty (Fin (n k 0)) := Fin.pos_iff_nonempty.1 (hN k)
  have (k : ℕ) : Nonempty (Fin (p k)) := Fin.pos_iff_nonempty.1 (hp k)
  have hg' : ∀ ν, 0 < ν → Tendsto (fun k => ((H k)ᵀ * H k * ((H k)ᵀ * H k + ν • 1)⁻¹).trace /
      (Fintype.card (Fin (n k 0)) : ℝ)) atTop (𝓝 (g ν)) := by simpa using hg
  have hS := posSemidef_population H
  obtain ⟨g', hg'0, hd⟩ := exists_hasDerivAt_of_tendsto_trace_mul_inv hS
    (norm_population_le hH) hg' hρ
  obtain ⟨s, hs⟩ := exists_tendsto_measure_norm_structured hc hn0 hratio hH
  obtain ⟨r, hrν, hr, hinv⟩ :=
    exists_populationRidge_inverse (fun ℓ h => (hc ℓ h).le) hρ hcm hg'0 hd
  have hP : 0 < 𝐏[c, L, g ρ] :=
    Finset.prod_pos fun ℓ hℓ => sub_pos.2 (hcm ℓ (Finset.mem_range.1 hℓ))
  set ν := ρ * 𝐏[c, L, g ρ] with hνdef
  have hν : 0 < ν := mul_pos hρ hP
  set T := ∑ ℓ ∈ Finset.range L, c ℓ / (1 - c ℓ * g ρ) with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun ℓ hℓ => div_nonneg (hc ℓ (Finset.mem_range.1 hℓ)).le
    (sub_pos.2 (hcm ℓ (Finset.mem_range.1 hℓ))).le
  have hq : 0 ≤ -ρ * g' := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 hρ.le) hg'0
  have hqT : 0 < 1 + -ρ * g' * T := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hq hT0)
  have hh : HasDerivAt (fun t => g (r t)) (g' * (𝐏[c, L, g ρ] * (1 + -ρ * g' * T))⁻¹) ν :=
    HasDerivAt.comp ν (by rw [hrν]; exact hd.hasDerivAt) hr.hasDerivAt
  have hσ : g (r ν) + ν * (g' * (𝐏[c, L, g ρ] * (1 + -ρ * g' * T))⁻¹) =
      σ[c, L, g ρ, -ρ * g'] := by
    have e : ρ * 𝐏[c, L, g ρ] * (g' * (𝐏[c, L, g ρ] * (1 + -ρ * g' * T))⁻¹) =
        ρ * g' / (1 + -ρ * g' * T) := by
      rw [mul_inv, div_eq_mul_inv]
      linear_combination (ρ * g' * (1 + -ρ * g' * T)⁻¹) * mul_inv_cancel₀ hP.ne'
    rw [hrν, hνdef, ← hT, e]
    ring
  have hσle : σ[c, L, g ρ, -ρ * g'] ≤ g ρ := sub_le_self _ (div_nonneg hq hqT.le)
  have h := tendsto_lintegral_ridge_latentTeacher_of_trace (μ := fun k => Γ[n k, L])
    (e := fun k => Fin (n k 0)) (ι := fun k => Fin (p k))
    (G := fun k X => (matrixProduct (n k) L X * H k)ᵀ * (matrixProduct (n k) L X * H k))
    (s := s) (α := α) (fun k X => by
      have h := posSemidef_conjTranspose_mul_self (matrixProduct (n k) L X * H k)
      rwa [conjTranspose_eq_transpose_of_trivial] at h)
    hs hlam hα (by simpa using hpt) (by simpa using hαratio) hν (h := fun t => g (r t))
    (by rwa [hrν]) (by rw [hrν]; exact heq) hh
    (first_trace_near hc hn0 hratio hN hH hg hν hρ hcm hrν hr.hasDerivAt hd.hasDerivAt
      (hinv)) (by rw [hσ]; exact ((mul_le_mul_of_nonneg_left hσle hα.le).trans_lt hαm).ne) hε
  rw [hσ, hrν] at h
  rw [hd.hasDerivAt.deriv]
  have herr (k : ℕ) (M : Matrix (Fin (n k L)) (Fin (n k 0)) ℝ) (x : Fin (p k) → Fin (n k 0) → ℝ) :=
    trace_transpose_mul_ridge_latent_error M
      (posSemidef_smul_sum_vecMulVec (c := (p k : ℝ)⁻¹) (by positivity) x) hlam
  simp only [Fintype.card_fin, ← hT] at h
  simpa only [herr, mul_div_assoc] using h

/-- **Ridge regression on deep linear Gaussian features of structured data.** Let `Σ = Hᵀ H` be
bounded with `tr (Σ (Σ + ν)⁻¹) / n₀ → g ν`, and let `ρ > 0` satisfy
`ρ ∏ ℓ (1 - c ℓ g ρ) (1 - α g ρ) = λ` with all factors positive. The error of the teacher
`y = g · w`, averaged over an isotropic `w`, tends in probability to `(1 - 2 m + σ) / (1 - α σ)`,
where `m = g ρ`, `q = -ρ g' ρ` and `σ = m - q / (1 + q ∑ ℓ, c ℓ / (1 - c ℓ m))`. -/
theorem tendsto_lintegral_ridge_structuredFeatures {n : ℕ → ℕ → ℕ} {L : ℕ}
    {p : ℕ → ℕ} {c : ℕ → ℝ} {α lam ρ ε : ℝ}
    (hc : ∀ ℓ < L, 0 < c ℓ) (hα : 0 < α) (hn0 : Tendsto (fun k => n k 0) atTop atTop)
    (hpt : Tendsto p atTop atTop)
    (hratio : ∀ ℓ < L, Tendsto (fun k => (n k 0 : ℝ) / n k (ℓ + 1)) atTop (𝓝 (c ℓ)))
    (hαratio : Tendsto (fun k => (n k 0 : ℝ) / p k) atTop (𝓝 α))
    {H : ∀ k, Matrix (Fin (n k 0)) (Fin (n k 0)) ℝ} {h : ℝ} (hH : ∀ k, ‖H k‖ ≤ h) {g : ℝ → ℝ}
    (hg : ∀ ν, 0 < ν → Tendsto (fun k => ((H k)ᵀ * H k *
      ((H k)ᵀ * H k + ν • 1)⁻¹).trace / (n k 0 : ℝ)) atTop (𝓝 (g ν)))
    (hlam : 0 < lam) (hρ : 0 < ρ) (hcm : ∀ ℓ < L, c ℓ * g ρ < 1) (hαm : α * g ρ < 1)
    (heq : ρ * 𝐏[c, L, g ρ] * (1 - α * g ρ) = lam) (hε : 0 < ε) :
    Tendsto (fun k => ∫⁻ X, γ[k] {x | ε ≤
      |(𝐁[matrixProduct (n k) L X * H k, Σ̂[k, x], lam]ᵀ *
            𝐁[matrixProduct (n k) L X * H k, Σ̂[k, x], lam]).trace / n k 0 -
        (1 - 2 * g ρ + σ[c, L, g ρ, -ρ * deriv g ρ]) /
          (1 - α * σ[c, L, g ρ, -ρ * deriv g ρ])|} ∂Γ[n k, L]) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hn0.eventually_gt_atTop 0).and (hpt.eventually_gt_atTop 0))
  have hs := tendsto_add_atTop_nat N
  exact (tendsto_add_atTop_iff_nat N).1 (tendsto_lintegral_ridge_structuredFeatures_of_pos
    (n := fun k => n (k + N)) (p := fun k => p (k + N)) (H := fun k => H (k + N))
    (fun k => (hN _ (Nat.le_add_left _ _)).1) (fun k => (hN _ (Nat.le_add_left _ _)).2) hc hα
    (hn0.comp hs) (hpt.comp hs) (fun ℓ h => (hratio ℓ h).comp hs) (hαratio.comp hs)
    (fun k => hH _) (fun ν hν => (hg ν hν).comp hs) hlam hρ hcm hαm heq hε)

/-- **The population ridge of the structured curve exists and is unique** for every `λ > 0`. -/
theorem existsUnique_structuredRidge {n : ℕ → ℕ} {L : ℕ} {c : ℕ → ℝ} {α lam : ℝ}
    (hc : ∀ ℓ < L, 0 < c ℓ) (hα : 0 < α) (hn : Tendsto n atTop atTop)
    {H : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ} {h : ℝ} (hH : ∀ k, ‖H k‖ ≤ h) {g : ℝ → ℝ}
    (hg : ∀ ν, 0 < ν → Tendsto (fun k => ((H k)ᵀ * H k *
      ((H k)ᵀ * H k + ν • 1)⁻¹).trace / (n k : ℝ)) atTop (𝓝 (g ν))) (hlam : 0 < lam) :
    ∃! ρ, 0 < ρ ∧ (∀ ℓ < L, c ℓ * g ρ < 1) ∧ α * g ρ < 1 ∧
      ρ * 𝐏[c, L, g ρ] * (1 - α * g ρ) = lam := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hn.eventually_gt_atTop 0)
  have (k : ℕ) : Nonempty (Fin (n (k + N))) :=
    Fin.pos_iff_nonempty.1 (hN _ (Nat.le_add_left _ _))
  have hS := posSemidef_population fun k => H (k + N)
  have hSn := norm_population_le fun k => hH (k + N)
  have hg' : ∀ ν, 0 < ν → Tendsto (fun k => ((H (k + N))ᵀ * H (k + N) *
      ((H (k + N))ᵀ * H (k + N) + ν • 1)⁻¹).trace / (Fintype.card (Fin (n (k + N))) : ℝ))
      atTop (𝓝 (g ν)) := fun ν hν => by
    simp only [Fintype.card_fin]
    exact (hg ν hν).comp (tendsto_add_atTop_nat N)
  have hcont : ContinuousOn g (Set.Ioi 0) := fun ν hν => by
    obtain ⟨_, -, hd⟩ := exists_hasDerivAt_of_tendsto_trace_mul_inv hS hSn hg' hν
    exact hd.hasDerivAt.continuousAt.continuousWithinAt
  have key := existsUnique_mul_prod_one_sub_eq (s := Finset.insertNone (Finset.range L))
    (a := fun o => o.elim α c) (B := h * h) (fun o ho => by
      cases o with
      | none => exact hα.le
      | some ℓ => exact (hc ℓ (Finset.mem_range.1 (Finset.some_mem_insertNone.1 ho))).le)
    hcont (antitoneOn_of_tendsto_trace_mul_inv hS hg')
    (fun ν hν => limit_trace_mul_inv_mem_Icc hS hSn hg' hν) hlam
  refine (existsUnique_congr fun ρ => and_congr_right fun _ => ?_).1 key
  simp only [Finset.forall_mem_insertNone, Finset.prod_insertNone, Option.elim_none,
    Option.elim_some, Finset.mem_range]
  rw [and_assoc, and_left_comm]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [mul_comm (1 - α * g ρ), mul_assoc]

end LinearRegression.DoubleDescent

/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

import TauCeti.Analysis.Matrix.MeasurableSpace
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.MatrixOps
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
public import LeanMachineLearning.ForMathlib.Analysis.Normed.UnitBallNet
public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.FitErrorConcentration
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Probability.Distributions.Chi.Gaussian
public import TauCeti.Probability.Distributions.ChiSquared.Tail

/-!
# The smallest singular value of a tall Gaussian matrix

For a `p × r` matrix `W` of independent standard Gaussians with `r / p → ρ < 1`, the smallest
eigenvalue of `Wᵀ W` is of order `p`: the norm of `(Wᵀ W)⁻¹` is at most `C / p` with probability
tending to one.

## Main results

* `LinearRegression.DoubleDescent.measure_le_norm_inv_gram_le`: the finite-size tail bound.
* `LinearRegression.DoubleDescent.exists_tendsto_measure_norm_inv_gram`: the limit.

## References

* K. R. Davidson and S. J. Szarek, *Local operator theory, random matrices and Banach spaces*
  (2001), Theorem II.13, gives the sharp constant `σ_min(W) ≥ √p - √r - t` through Gordon's
  inequality. The proof here is the elementary net argument, with a non-sharp constant; see also
  R. Vershynin, *High-Dimensional Probability*, Section 4.6.
-/

public section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped Topology Matrix.Norms.L2Operator RealInnerProductSpace

namespace LinearRegression.DoubleDescent

local notation "γ[" a ", " b "]" => Measure.pi fun _ : Fin a => Measure.pi fun _ : Fin b =>
  gaussianReal 0 1

/-- The lower tail of `uᵀ (Wᵀ W) u`-type variables: `uᵀ (Wᵀ W)⁻¹ u` exceeds `1 / (β m)`,
`m = p - q`, with probability at most `exp (-m (β - 1 - log β) / 2)`. -/
theorem measureReal_le_quadForm_inv_gram {p q : ℕ} (hqp : q + 1 ≤ p) (u : Fin (q + 1) → ℝ)
    (hu : u ⬝ᵥ u = 1) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    γ[p, q + 1].real
        {W | (β * ((p - q : ℕ) : ℝ))⁻¹ ≤ u ⬝ᵥ (((Matrix.of W)ᵀ * Matrix.of W)⁻¹ *ᵥ u)} ≤
      Real.exp (-(((p - q : ℕ) : ℝ) * (β - 1 - Real.log β) / 2)) := by
  have hm : (0 : ℝ) < ((p - q : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hW : Measurable fun W : Fin p → Fin (q + 1) → ℝ =>
      (Matrix.of W : Matrix (Fin p) (Fin (q + 1)) ℝ) :=
    Measurable.of_eval_matrix _ fun i k => (measurable_pi_apply k).comp (measurable_pi_apply i)
  have hf : Measurable fun W : Fin p → Fin (q + 1) → ℝ =>
      u ⬝ᵥ (((Matrix.of W)ᵀ * Matrix.of W)⁻¹ *ᵥ u) :=
    Measurable.dotProduct measurable_const (Measurable.matrix_mulVec
      (TauCeti.measurable_matrix_inv.comp
        (Measurable.matrix_mul (Measurable.matrix_transpose hW) hW)) measurable_const)
  have hS : MeasurableSet {y : ℝ | (β * ((p - q : ℕ) : ℝ))⁻¹ ≤ y} :=
    measurableSet_le measurable_const measurable_id
  have h1 := map_measureReal_apply (μ := γ[p, q + 1]) hf hS
  rw [map_quadForm_inv_gram hqp u hu, map_measureReal_apply (by fun_prop) hS] at h1
  have h2 := map_measureReal_apply
    (μ := stdGaussian (EuclideanSpace ℝ (Fin (p - q))))
    (f := fun x => ‖x‖ ^ 2) (by fun_prop) (measurableSet_Iic (a := β * ((p - q : ℕ) : ℝ)))
  rw [TauCeti.Probability.stdGaussian_map_norm_sq, finrank_euclideanSpace_fin] at h2
  refine h1.symm.trans_le (le_trans (measureReal_mono (fun x hx => ?_))
    (h2.symm.trans_le (TauCeti.Probability.chiSquared_tail_lower_rate hβ1)))
  have hx' : (β * ((p - q : ℕ) : ℝ))⁻¹ ≤ (‖x‖ ^ 2)⁻¹ := hx
  have hpos : (0 : ℝ) < (‖x‖ ^ 2)⁻¹ := (inv_pos.2 (mul_pos hβ0 hm)).trans_le hx'
  exact (inv_le_inv₀ (mul_pos hβ0 hm) (inv_pos.1 hpos)).1 hx'

/-- The tail of `wᵀ (Wᵀ W)⁻¹ w` for `‖w‖ ≤ 1`. -/
private lemma measureReal_lt_quadForm_inv_gram_le {p q : ℕ} (hqp : q + 1 ≤ p) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (w : EuclideanSpace ℝ (Fin (q + 1))) (hw : ‖w‖ ≤ 1) :
    γ[p, q + 1].real
        {W | (β * ((p - q : ℕ) : ℝ))⁻¹ <
          w.ofLp ⬝ᵥ (((Matrix.of W)ᵀ * Matrix.of W)⁻¹ *ᵥ w.ofLp)} ≤
      Real.exp (-(((p - q : ℕ) : ℝ) * (β - 1 - Real.log β) / 2)) := by
  have hm : (0 : ℝ) < ((p - q : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  set t : ℝ := (β * ((p - q : ℕ) : ℝ))⁻¹ with ht
  have ht0 : 0 < t := inv_pos.2 (mul_pos hβ0 hm)
  set Q : (Fin p → Fin (q + 1) → ℝ) → EuclideanSpace ℝ (Fin (q + 1)) → ℝ := fun W w =>
    w.ofLp ⬝ᵥ (((Matrix.of W)ᵀ * Matrix.of W)⁻¹ *ᵥ w.ofLp) with hQ
  change γ[p, q + 1].real {W | t < Q W w} ≤ _
  rcases eq_or_ne w 0 with rfl | h0
  · have : {W : Fin p → Fin (q + 1) → ℝ | t < Q W 0} = ∅ := by
      ext W
      simp [hQ, ht0.le]
    rw [this, measureReal_empty]
    positivity
  have hn : 0 < ‖w‖ := norm_pos_iff.2 h0
  set u : Fin (q + 1) → ℝ := ‖w‖⁻¹ • w.ofLp with hu
  have huu : u ⬝ᵥ u = 1 := by
    have : w.ofLp ⬝ᵥ w.ofLp = ‖w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [hu, smul_dotProduct, dotProduct_smul]
    rw [this, smul_eq_mul, smul_eq_mul]
    field_simp
  refine (measureReal_mono fun W hW => ?_).trans
    (measureReal_le_quadForm_inv_gram hqp u huu hβ0 hβ1)
  have hQu : Q W w = ‖w‖ ^ 2 * (u ⬝ᵥ (((Matrix.of W)ᵀ * Matrix.of W)⁻¹ *ᵥ u)) := by
    simp only [hQ, hu, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp
  have hW' : t < Q W w := hW
  have hpos : 0 < u ⬝ᵥ (((Matrix.of W)ᵀ * Matrix.of W)⁻¹ *ᵥ u) :=
    pos_of_mul_pos_right (hQu ▸ ht0.trans hW') (sq_nonneg _)
  exact (hW'.trans_eq hQu).le.trans
    (mul_le_of_le_one_left hpos.le (pow_le_one₀ (norm_nonneg _) hw))

/-- **The smallest singular value of a tall Gaussian matrix**, finite size: for a `p × (q+1)`
Gaussian matrix, `m = p - q` and `0 < β ≤ 1`, the norm of `(Wᵀ W)⁻¹` is at least `8 / (β m)`
with probability at most `2 · 25^(q+1) · exp (-m (β - 1 - log β) / 2)`. -/
theorem measure_le_norm_inv_gram_le {p q : ℕ} (hqp : q + 1 ≤ p) {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) :
    γ[p, q + 1].real {W | 8 / (β * ((p - q : ℕ) : ℝ)) < ‖((Matrix.of W)ᵀ * Matrix.of W)⁻¹‖} ≤
      2 * 25 ^ (q + 1) * Real.exp (-(((p - q : ℕ) : ℝ) * (β - 1 - Real.log β) / 2)) := by
  have hm : (0 : ℝ) < ((p - q : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  set t : ℝ := (β * ((p - q : ℕ) : ℝ))⁻¹ with ht
  have ht0 : 0 < t := inv_pos.2 (mul_pos hβ0 hm)
  set e := Real.exp (-(((p - q : ℕ) : ℝ) * (β - 1 - Real.log β) / 2)) with he
  obtain ⟨A, hA1, hAc, hAn⟩ := exists_finset_unitBall_net (EuclideanSpace ℝ (Fin (q + 1)))
  rw [finrank_euclideanSpace_fin] at hAc
  set Q : (Fin p → Fin (q + 1) → ℝ) → EuclideanSpace ℝ (Fin (q + 1)) → ℝ := fun W w =>
    w.ofLp ⬝ᵥ (((Matrix.of W)ᵀ * Matrix.of W)⁻¹ *ᵥ w.ofLp) with hQ
  set mid : EuclideanSpace ℝ (Fin (q + 1)) × EuclideanSpace ℝ (Fin (q + 1)) → Bool →
      EuclideanSpace ℝ (Fin (q + 1)) := fun ab s =>
    (1 / 2 : ℝ) • (if s then ab.1 + ab.2 else ab.1 - ab.2) with hmid
  have hsub : {W : Fin p → Fin (q + 1) → ℝ | 8 / (β * ((p - q : ℕ) : ℝ)) <
        ‖((Matrix.of W)ᵀ * Matrix.of W)⁻¹‖} ⊆
      ⋃ x ∈ (A ×ˢ A) ×ˢ (Finset.univ : Finset Bool), {W | t < Q W (mid x.1 x.2)} := by
    intro W hW
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    have hmem (a) (ha : a ∈ A) (b) (hb : b ∈ A) (s : Bool) : Q W (mid (a, b) s) ≤ t :=
      not_lt.1 (hnot ((a, b), s) (Finset.mem_product.2
        ⟨Finset.mem_product.2 ⟨ha, hb⟩, Finset.mem_univ _⟩))
    have hpsd : (((Matrix.of W)ᵀ * Matrix.of W)⁻¹).PosSemidef := by
      have h := posSemidef_conjTranspose_mul_self (Matrix.of W)
      rw [conjTranspose_eq_transpose_of_trivial] at h
      exact h.inv
    have hn := hpsd.l2_opNorm_le_eight_mul_of_net (A := (A : Set _)) (t := t)
      (fun x hx => hAn x hx) fun a ha b hb => ⟨hmem a ha b hb true, hmem a ha b hb false⟩
    refine (not_le.2 (show 8 / (β * ((p - q : ℕ) : ℝ)) <
      ‖((Matrix.of W)ᵀ * Matrix.of W)⁻¹‖ from hW)) ?_
    rwa [div_eq_mul_inv, ← ht]
  have hmidn (x) (hx : x ∈ (A ×ˢ A) ×ˢ (Finset.univ : Finset Bool)) : ‖mid x.1 x.2‖ ≤ 1 := by
    have hA2 := Finset.mem_product.1 (Finset.mem_product.1 hx).1
    have h1 := hA1 _ hA2.1
    have h2 := hA1 _ hA2.2
    rw [hmid]
    simp only [norm_smul, Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
    split
    · linarith [norm_add_le x.1.1 x.1.2]
    · linarith [norm_sub_le x.1.1 x.1.2]
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ e fun x hx =>
    measureReal_lt_quadForm_inv_gram_le hqp hβ0 hβ1 _ (hmidn x hx)).trans ?_
  rw [nsmul_eq_mul, Finset.card_product, Finset.card_product]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h25 : (25 : ℝ) ^ (q + 1) = 5 ^ (q + 1) * 5 ^ (q + 1) := by
    rw [← mul_pow]; norm_num
  have hA' : (A.card : ℝ) ≤ 5 ^ (q + 1) := by exact_mod_cast hAc
  rw [h25, Finset.card_univ, Fintype.card_bool]
  push_cast
  nlinarith [mul_le_mul hA' hA' (Nat.cast_nonneg _) (by positivity)]

/-- The tail bound at `β = exp (-(2 log 25 / (1 - c) + 3))` when `r ≤ (p - r) + p c`. -/
private lemma measureReal_norm_inv_gram_le_exp {p r : ℕ} {c : ℝ} (h1c : 0 < 1 - c) (hr : r ≤ p)
    (hp0 : (0 : ℝ) < p) (hrc : (r : ℝ) ≤ c * p) :
    γ[p, r].real {W | 8 / (Real.exp (-(2 * (1 - c)⁻¹ * Real.log 25 + 3)) * (1 - c)) / (p : ℝ) <
        ‖((Matrix.of W)ᵀ * Matrix.of W)⁻¹‖} ≤
      2 * Real.exp (-((1 - c) * (p : ℝ))) := by
  set K := (1 - c)⁻¹ with hK
  have hK0 : 0 < K := inv_pos.2 h1c
  set L := Real.log 25 with hL
  have hL0 : 0 < L := Real.log_pos (by norm_num)
  set β := Real.exp (-(2 * K * L + 3)) with hβ
  have hβ0 : 0 < β := Real.exp_pos _
  have hβ1 : β ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [mul_pos hK0 hL0])
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · have he : {W : Fin (p) → Fin r → ℝ |
        8 / (β * (1 - c)) / (p : ℝ) < ‖((Matrix.of W)ᵀ * Matrix.of W)⁻¹‖} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun W hW => ?_
      have : IsEmpty (Fin r) := by rw [h0]; infer_instance
      rw [Set.mem_ofPred_eq, Subsingleton.elim ((Matrix.of W)ᵀ * Matrix.of W)⁻¹ 0,
        norm_zero] at hW
      exact hW.not_ge (by positivity)
    rw [he, measureReal_empty]
    positivity
  obtain ⟨q, hq⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  have hqp : q + 1 ≤ p := hq ▸ hr
  set m : ℝ := ((p - q : ℕ) : ℝ) with hm
  have hmp : (1 - c) * (p : ℝ) ≤ m := by
    have : (q : ℝ) + 1 = r := by exact_mod_cast hq.symm
    rw [hm, Nat.cast_sub (by omega)]
    linarith
  have hm0 : 0 < m := (mul_pos h1c hp0).trans_le hmp
  have hqm : ((q + 1 : ℕ) : ℝ) ≤ K * m := by
    have h1 : ((q + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast hqp
    refine h1.trans ?_
    rw [hK, inv_mul_eq_div, le_div_iff₀' h1c]
    exact hmp
  have hsub : {W : Fin (p) → Fin (q + 1) → ℝ | 8 / (β * (1 - c)) / (p : ℝ) <
      ‖((Matrix.of W)ᵀ * Matrix.of W)⁻¹‖} ⊆
      {W | 8 / (β * m) < ‖((Matrix.of W)ᵀ * Matrix.of W)⁻¹‖} := fun W hW => by
    have hW' : 8 / (β * (1 - c)) / (p : ℝ) < ‖((Matrix.of W)ᵀ * Matrix.of W)⁻¹‖ := hW
    refine lt_of_le_of_lt ?_ hW'
    rw [div_div, mul_assoc]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hmp hβ0.le)
  rw [hq]
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measure_le_norm_inv_gram_le hqp hβ0 hβ1).trans ?_)
  rw [mul_assoc, ← hm]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  have h25 : (25 : ℝ) ^ (q + 1) = Real.exp (((q + 1 : ℕ) : ℝ) * L) := by
    rw [Real.exp_natCast_mul, hL, Real.exp_log (by norm_num)]
  have hlog : Real.log β = -(2 * K * L + 3) := by rw [hβ, Real.log_exp]
  rw [h25, ← Real.exp_add, Real.exp_le_exp, hlog]
  nlinarith [mul_le_mul_of_nonneg_right hqm hL0.le, mul_nonneg hm0.le hβ0.le]

/-- **The smallest singular value of a tall Gaussian matrix is of order `√p`.** For `p → ∞` and
`r / p → ρ < 1`, there is `C` such that `‖(Wᵀ W)⁻¹‖ ≤ C / p` with probability tending to one. -/
theorem exists_tendsto_measure_norm_inv_gram {p r : ℕ → ℕ} {ρ : ℝ} (hρ : ρ < 1)
    (hr : ∀ᶠ k in atTop, r k ≤ p k) (hp : Tendsto p atTop atTop)
    (hratio : Tendsto (fun k => (r k : ℝ) / (p k : ℝ)) atTop (𝓝 ρ)) :
    ∃ C : ℝ, 0 < C ∧ Tendsto (fun k => γ[p k, r k]
      {W | C / (p k : ℝ) < ‖((Matrix.of W)ᵀ * Matrix.of W)⁻¹‖}) atTop (𝓝 0) := by
  obtain ⟨c, hρc, hc1⟩ := exists_between (max_lt hρ one_pos)
  have hc0 : 0 < c := (le_max_right _ _).trans_lt hρc
  have h1c : 0 < 1 - c := sub_pos.2 hc1
  set β := Real.exp (-(2 * (1 - c)⁻¹ * Real.log 25 + 3)) with hβ
  have hβ0 : 0 < β := Real.exp_pos _
  refine ⟨8 / (β * (1 - c)), by positivity, ?_⟩
  have hbound : ∀ᶠ k in atTop, γ[p k, r k].real
      {W | 8 / (β * (1 - c)) / (p k : ℝ) < ‖((Matrix.of W)ᵀ * Matrix.of W)⁻¹‖} ≤
      2 * Real.exp (-((1 - c) * (p k : ℝ))) := by
    filter_upwards [hratio.eventually_lt_const ((le_max_left _ _).trans_lt hρc),
      hp.eventually_ge_atTop 1, hr] with k hk hp1 hrk
    have hp0 : (0 : ℝ) < p k := Nat.cast_pos.2 hp1
    rw [div_lt_iff₀ hp0] at hk
    exact measureReal_norm_inv_gram_le_exp h1c hrk hp0 (by linarith)
  refine (ENNReal.tendsto_toReal_zero_iff fun _ => measure_ne_top _ _).1 ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hbound ?_
  have : Tendsto (fun k => (1 - c) * (p k : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hp).const_mul_atTop h1c
  simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp this).const_mul 2

end LinearRegression.DoubleDescent

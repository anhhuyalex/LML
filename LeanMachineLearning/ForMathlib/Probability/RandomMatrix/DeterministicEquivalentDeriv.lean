/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.ResolventDeriv
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareDeriv
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.RidgeSelfConsistentDeriv
public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.DeterministicEquivalent

/-!
# Deterministic equivalents obtained by differentiation

In the setting of `ProbabilityTheory.tendsto_integral_sq_trace_resolvent_sub`, the deterministic
equivalent of `tr (A G)`, `G = (S_hat + λ)⁻¹`, may be differentiated in `λ`. This gives the
equivalents of `tr (A G²)`, `tr (A S_hat G²)` and `tr (A S_hat² G²)`, which involve `(S + ν)⁻¹` and
the derivative `ν' = (1 - tr (S² (S + ν)⁻²) / n)⁻¹` of the effective regularisation.

The argument is that mean square convergence passes to derivatives under a uniform bound on the
second derivatives; no new probabilistic estimate is needed.

## Main results

* `ProbabilityTheory.tendsto_integral_sq_trace_resolvent_sq_sub`: `tr (A G²)`.
* `ProbabilityTheory.tendsto_integral_sq_trace_cov_resolvent_sq_sub`: `tr (A S_hat G²)`.
* `ProbabilityTheory.tendsto_integral_sq_trace_cov_sq_resolvent_sq_sub`: `tr (A S_hat² G²)`.

## References

* B. Loureiro's lecture notes, Corollary 1, equations (C.22), (C.23) and (C.24), which obtain these
  by differentiating the theorem of Silverstein and Bai.
* F. Bach, *High-dimensional analysis of double descent for linear regression with random
  projections*, SIAM Journal on Mathematics of Data Science 6 (2024), cited there for the
  derivation.
-/

@[expose] public section

open MeasureTheory Filter Matrix Topology Set
open scoped Matrix.Norms.L2Operator

namespace ProbabilityTheory

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]

/-- The sample covariance matrix. -/
local notation "𝐒[" z "]" => ((Fintype.card ι : ℝ)⁻¹ • ∑ i, vecMulVec (z i) (z i))

/-- The resolvent of the sample covariance matrix at penalty `l`. -/
local notation "𝐆[" z ", " l "]" => (𝐒[z] + l • (1 : Matrix _ _ ℝ))⁻¹

/-- The resolvent of the second moment matrix. -/
local notation "𝐓[" S ", " t "]" => (S + t • (1 : Matrix _ _ ℝ))⁻¹

/-- `|tr (C (M + t)⁻ᵏ)| / dim ≤ ‖C‖ / t ^ k`. -/
private theorem abs_trace_mul_inv_pow_div_le {M : Matrix d d ℝ} (hM : M.PosSemidef) {t c : ℝ}
    (ht : 0 < t) (hc : 0 ≤ c) (C : Matrix d d ℝ) (hC : ‖C‖ ≤ c) (k : ℕ) :
    |(C * (M + t • 1)⁻¹ ^ k).trace / Fintype.card d| ≤ c / t ^ k := by
  rcases isEmpty_or_nonempty d with h | h
  · simp [Matrix.trace, div_nonneg hc (pow_nonneg ht.le k)]
  have hd : (0 : ℝ) < Fintype.card d := Nat.cast_pos.2 Fintype.card_pos
  rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, mul_comm (c / t ^ k)]
  refine (abs_trace_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ hd.le)
  rw [div_eq_mul_inv, ← inv_pow]
  exact mul_le_mul hC ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _)
    (hM.l2_opNorm_inv_add_smul_one_le ht) _)) (norm_nonneg _) hc

/-- The two derivatives in `l` of `tr (A (M + l)⁻¹) / dim`. -/
private theorem hasDerivAt_resolvent_trace_div {M : Matrix d d ℝ} (hM : M.PosSemidef) {l : ℝ}
    (hl : 0 < l) (A : Matrix d d ℝ) :
    HasDerivAt (fun l : ℝ => (A * (M + l • 1)⁻¹).trace / Fintype.card d)
        (-(A * (M + l • 1)⁻¹ ^ 2).trace / Fintype.card d) l ∧
      HasDerivAt (fun l : ℝ => -(A * (M + l • 1)⁻¹ ^ 2).trace / Fintype.card d)
        (2 * (A * (M + l • 1)⁻¹ ^ 3).trace / Fintype.card d) l := by
  have h1 := (hM.hasDerivAt_trace_mul_inv_pow hl A 1).div_const (Fintype.card d : ℝ)
  have h2 := ((hM.hasDerivAt_trace_mul_inv_pow hl A 2).fun_neg).div_const (Fintype.card d : ℝ)
  simp only [pow_one, Nat.cast_one, neg_one_mul, one_add_one_eq_two] at h1
  refine ⟨h1, h2.congr_deriv ?_⟩
  simp [neg_mul, neg_neg]

/-- The derivative of the effective regularisation, in matrix form, with bounds on the first two
derivatives. -/
private theorem hasDerivAt_effective_regularisation {S : Matrix d d ℝ} (hS : S.PosSemidef) {n : ℝ}
    (hn : 0 < n) {ν : ℝ → ℝ} (hν : ∀ l, 0 < l → 0 < ν l)
    (he : ∀ l, 0 < l → ν l - l = ν l * (S * 𝐓[S, ν l]).trace / n) {l : ℝ} (hl : 0 < l) :
    HasDerivAt ν (1 - (S * S * 𝐓[S, ν l] ^ 2).trace / n)⁻¹ l ∧
      l / ν l ≤ 1 - (S * S * 𝐓[S, ν l] ^ 2).trace / n := by
  set μ : Measure ℝ := (ENNReal.ofReal n⁻¹) • ∑ i, Measure.dirac (hS.isHermitian.eigenvalues i)
    with hμdef
  have hfin : IsFiniteMeasure μ := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hμ : ∀ᵐ s ∂μ, 0 ≤ s := by
    refine Measure.ae_smul_measure ?_ _
    rw [ae_iff]
    simp [hS.eigenvalues_nonneg]
  have hint {t : ℝ} (ht : 0 < t) : ∫ s, s / (s + t) ∂μ = (S * 𝐓[S, t]).trace / n := by
    rw [hμdef, integral_smul_measure, integral_finsetSum_measure fun i _ =>
      integrable_dirac (by simp), ENNReal.toReal_ofReal (inv_nonneg.2 hn.le),
      hS.trace_mul_inv_add_smul_one ht]
    simp [div_eq_inv_mul]
  have he' (l : ℝ) (hl : 0 < l) : 1 * ν l - l = ν l * ∫ s, s / (s + ν l) ∂μ := by
    rw [hint (hν l hl), one_mul, ← mul_div_assoc]
    exact he l hl
  have hD : ∫ s, (s / (s + ν l)) ^ 2 ∂μ = (S * S * 𝐓[S, ν l] ^ 2).trace / n := by
    have h1 := hasDerivAt_mul_integral_div_add hμ (hν l hl)
    have h2 : HasDerivAt (fun t => t * ((S * 𝐓[S, t]).trace / n))
        ((S * S * 𝐓[S, ν l] ^ 2).trace / n) (ν l) := by
      have h := (hasDerivAt_id' (ν l)).fun_mul
        ((hS.hasDerivAt_trace_mul_inv_pow (hν l hl) S 1).div_const n)
      simp only [pow_one, Nat.cast_one, neg_one_mul, one_add_one_eq_two, one_mul] at h
      refine h.congr_deriv ?_
      have hu : (S + ν l • 1) * 𝐓[S, ν l] = 1 := mul_nonsing_inv _
        ((isUnit_iff_isUnit_det _).1 (hS.isUnit_add_smul_one (hν l hl)))
      have e : S * 𝐓[S, ν l] = S * S * 𝐓[S, ν l] ^ 2 + ν l • (S * 𝐓[S, ν l] ^ 2) := by
        have hc : Commute S 𝐓[S, ν l] := by
          have h0 : Commute (S + ν l • 1) S :=
            (Commute.refl S).add_left ((Commute.one_left S).smul_left _)
          obtain ⟨u, hu'⟩ := hS.isUnit_add_smul_one (hν l hl)
          rw [← hu'] at h0 ⊢
          rw [← coe_units_inv]
          exact (h0.units_inv_left).symm
        have h3 : S * 𝐓[S, ν l] = (S + ν l • 1) * 𝐓[S, ν l] * (S * 𝐓[S, ν l]) := by
          rw [hu, Matrix.one_mul]
        nth_rewrite 1 [h3]
        rw [add_mul, add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, sq]
        congr 1
        · rw [Matrix.mul_assoc S, ← Matrix.mul_assoc 𝐓[S, ν l], ← hc.eq]
          simp only [Matrix.mul_assoc]
        · rw [← Matrix.mul_assoc 𝐓[S, ν l], ← hc.eq, Matrix.mul_assoc]
      conv_lhs => rw [e]
      rw [trace_add, trace_smul, smul_eq_mul]
      ring
    refine h1.unique (h2.congr_of_eventuallyEq ?_)
    filter_upwards [Ioi_mem_nhds (hν l hl)] with t ht
    rw [hint ht]
  refine ⟨hD ▸ hasDerivAt_of_ridge_selfConsistent hμ hν he' hl, ?_⟩
  exact hD ▸ div_le_sub_integral_div_add_sq hμ (hν l hl) (he' l hl)

/-- `tr A - tr (A S (S + t)⁻¹) = t tr (A (S + t)⁻¹)`. -/
private theorem trace_sub_trace_mul_resolvent {S : Matrix d d ℝ} (hS : S.PosSemidef) {t : ℝ}
    (ht : 0 < t) (A : Matrix d d ℝ) :
    A.trace - (A * S * 𝐓[S, t] ^ 1).trace = t * (A * 𝐓[S, t]).trace := by
  have hu : (S + t • 1) * 𝐓[S, t] = 1 := mul_nonsing_inv _
    ((isUnit_iff_isUnit_det _).1 (hS.isUnit_add_smul_one ht))
  have h := congrArg (fun X => (A * X).trace) hu
  simp only [add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    trace_add, trace_smul, smul_eq_mul, Matrix.mul_one] at h
  rw [pow_one, Matrix.mul_assoc, ← h, add_sub_cancel_left]

/-- The effective regularisation lies between `l` and `l + c s`. -/
private theorem effective_regularisation_mem {S : Matrix d d ℝ} (hS : S.PosSemidef)
    {n s c l ν : ℝ} (hn : 0 < n) (hs : ‖S‖ ≤ s) (hc : Fintype.card d / n ≤ c)
    (hd : (0 : ℝ) < Fintype.card d) (hν : 0 < ν)
    (he : ν - l = ν * (S * 𝐓[S, ν]).trace / n) : l ≤ ν ∧ ν ≤ l + c * s := by
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hs
  have h0 : 0 ≤ (S * 𝐓[S, ν]).trace := by
    rw [hS.trace_mul_inv_add_smul_one hν]
    exact Finset.sum_nonneg fun i _ => div_nonneg (hS.eigenvalues_nonneg i)
      (add_nonneg (hS.eigenvalues_nonneg i) hν.le)
  have h1 : ν * (S * 𝐓[S, ν]).trace ≤ s * Fintype.card d := by
    have h := abs_trace_mul_inv_pow_div_le hS hν hs0 S hs 1
    rw [pow_one, pow_one, abs_of_nonneg (div_nonneg h0 hd.le), div_le_div_iff₀ hd hν] at h
    rwa [mul_comm]
  refine ⟨by linarith [div_nonneg (mul_nonneg hν.le h0) hn.le], ?_⟩
  have h2 : ν * (S * 𝐓[S, ν]).trace / n ≤ c * s := by
    refine (div_le_div_of_nonneg_right h1 hn.le).trans ?_
    rw [mul_div_assoc, mul_comm c]
    exact mul_le_mul_of_nonneg_left hc hs0
  linarith

/-- The bound on the second derivative of `H (ν l) / l`. -/
private theorem abs_second_derivative_le {lam l H H1 H2 ν1 ν2 a b1 b2 K N : ℝ} (hlam : 0 < lam)
    (hl : lam ≤ l) (h0 : |H| ≤ a) (h1 : |H1| ≤ b1) (h2 : |H2| ≤ b2) (hν1 : |ν1| ≤ K)
    (hν2 : |ν2| ≤ N) :
    |(H2 * ν1 ^ 2 + H1 * ν2) / l - 2 * (H1 * ν1) / l ^ 2 + 2 * H / l ^ 3| ≤
      (b2 * K ^ 2 + b1 * N) / lam + 2 * (b1 * K) / lam ^ 2 + 2 * a / lam ^ 3 := by
  have hl0 : 0 < l := hlam.trans_le hl
  have hb1 : 0 ≤ b1 := (abs_nonneg _).trans h1
  have hb2 : 0 ≤ b2 := (abs_nonneg _).trans h2
  have hK : 0 ≤ K := (abs_nonneg _).trans hν1
  have hN : 0 ≤ N := (abs_nonneg _).trans hν2
  have ha : 0 ≤ a := (abs_nonneg _).trans h0
  have hdiv {x y : ℝ} (hx : |x| ≤ y) (k : ℕ) : |x / l ^ k| ≤ y / lam ^ k := by
    rw [abs_div, abs_of_pos (pow_pos hl0 k)]
    exact div_le_div₀ ((abs_nonneg _).trans hx) hx (pow_pos hlam k)
      (pow_le_pow_left₀ hlam.le hl k)
  have e1 : |H2 * ν1 ^ 2 + H1 * ν2| ≤ b2 * K ^ 2 + b1 * N := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_pow]
      exact mul_le_mul h2 (pow_le_pow_left₀ (abs_nonneg _) hν1 2) (by positivity) hb2
    · rw [abs_mul]
      exact mul_le_mul h1 hν2 (abs_nonneg _) hb1
  have e2 : |2 * (H1 * ν1)| ≤ 2 * (b1 * K) := by
    rw [abs_mul, abs_two, abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h1 hν1 (abs_nonneg _) hb1) zero_le_two
  have e3 : |2 * H| ≤ 2 * a := by
    rw [abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left h0 zero_le_two
  have h1' := hdiv e1 1
  rw [pow_one, pow_one] at h1'
  exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1' (hdiv e2 2)))
    (hdiv e3 3))


private theorem integrable_sq_resolvent_trace_sub {ρ : ι → Measure (d → ℝ)}
    [∀ i, IsProbabilityMeasure (ρ i)] {l : ℝ} (hl : 0 < l) (A : Matrix d d ℝ) (b c : ℝ) :
    Integrable (fun z => ((A * 𝐆[z, l]).trace / b - c) ^ 2) (Measure.pi ρ) := by
  classical
  have hres : Continuous fun z : ι → d → ℝ => 𝐆[z, l] :=
    continuous_inv_add_smul_one (by fun_prop)
      (fun z => posSemidef_smul_sum_vecMulVec (by positivity) z) hl
  have hcont : Continuous fun z : ι → d → ℝ => ((A * 𝐆[z, l]).trace / b - c) ^ 2 :=
    (((continuous_const.matrix_mul hres).matrix_trace.div_const b).sub continuous_const).pow 2
  refine .of_bound hcont.aestronglyMeasurable
    ((|(Fintype.card d : ℝ) * (‖A‖ * l⁻¹)| / |b| + |c|) ^ 2) (.of_forall fun z => ?_)
  rw [norm_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add ?_ le_rfl)) 2
  rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs]
  refine div_le_div_of_nonneg_right (le_trans ((abs_trace_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((posSemidef_smul_sum_vecMulVec (by positivity) z).l2_opNorm_inv_add_smul_one_le hl)
      (norm_nonneg _))
    (Nat.cast_nonneg _))) (le_abs_self _)) (abs_nonneg _)


/-- `|tr (C (M + t)⁻ᵏ)| / dim ≤ b / lam ^ k` for `lam ≤ t` and `‖C‖ ≤ b`. -/
private theorem abs_trace_mul_inv_pow_div_le_of_le {M : Matrix d d ℝ} (hM : M.PosSemidef)
    {t b lam : ℝ} (hlam : 0 < lam) (ht : lam ≤ t) (hb : 0 ≤ b) (C : Matrix d d ℝ) (hC : ‖C‖ ≤ b)
    (k : ℕ) : |(C * (M + t • 1)⁻¹ ^ k).trace / Fintype.card d| ≤ b / lam ^ k :=
  (abs_trace_mul_inv_pow_div_le hM (hlam.trans_le ht) hb C hC k).trans
    (div_le_div_of_nonneg_left hb (pow_pos hlam k) (pow_le_pow_left₀ hlam.le ht k))

/-- Bounds on `H t = (tr A - tr (A S (S + t)⁻¹)) / dim` and its two derivatives. -/
private theorem abs_deterministic_traces_le {S A : Matrix d d ℝ} (hS : S.PosSemidef)
    {t lam a s : ℝ} (hlam : 0 < lam) (ht : 0 < t) (hlamt : lam ≤ t) (ha : ‖A‖ ≤ a)
    (hs : ‖S‖ ≤ s) :
    |(A.trace - (A * S * 𝐓[S, t] ^ 1).trace) / (Fintype.card d : ℝ)| ≤ a ∧
      |(A * S * 𝐓[S, t] ^ 2).trace / (Fintype.card d : ℝ)| ≤ a * s / lam ^ 2 ∧
      |-2 * (A * S * 𝐓[S, t] ^ 3).trace / (Fintype.card d : ℝ)| ≤ 2 * (a * s) / lam ^ 3 := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hs
  have hAS : ‖A * S‖ ≤ a * s := (norm_mul_le _ _).trans (mul_le_mul ha hs (norm_nonneg _) ha0)
  refine ⟨?_, abs_trace_mul_inv_pow_div_le_of_le hS hlam hlamt (mul_nonneg ha0 hs0) _ hAS 2, ?_⟩
  · rw [trace_sub_trace_mul_resolvent hS ht, mul_div_assoc, abs_mul, abs_of_pos ht]
    have h := abs_trace_mul_inv_pow_div_le hS ht ha0 A ha 1
    rw [pow_one, pow_one] at h
    refine (mul_le_mul_of_nonneg_left h ht.le).trans_eq ?_
    rw [mul_div_cancel₀ _ ht.ne']
  · rw [mul_div_assoc, abs_mul, abs_neg, abs_two, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (abs_trace_mul_inv_pow_div_le_of_le hS hlam hlamt (mul_nonneg ha0 hs0) _ hAS 3) zero_le_two

/-- The first two derivatives of `l ↦ H (ν l) / l`. -/
private theorem hasDerivAt_comp_div_id {H H1 H2 ν ν1 ν2 : ℝ → ℝ} {l : ℝ} (hl : l ≠ 0)
    (h1 : HasDerivAt H (H1 (ν l)) (ν l)) (h2 : HasDerivAt H1 (H2 (ν l)) (ν l))
    (h3 : HasDerivAt ν (ν1 l) l) (h4 : HasDerivAt ν1 (ν2 l) l) :
    HasDerivAt (fun l => H (ν l) / l) (H1 (ν l) * ν1 l / l - H (ν l) / l ^ 2) l ∧
      HasDerivAt (fun l => H1 (ν l) * ν1 l / l - H (ν l) / l ^ 2)
        ((H2 (ν l) * ν1 l ^ 2 + H1 (ν l) * ν2 l) / l - 2 * (H1 (ν l) * ν1 l) / l ^ 2 +
          2 * H (ν l) / l ^ 3) l := by
  have hH : HasDerivAt (fun l => H (ν l)) (H1 (ν l) * ν1 l) l := h1.comp l h3
  have hH1 : HasDerivAt (fun l => H1 (ν l)) (H2 (ν l) * ν1 l) l := h2.comp l h3
  refine ⟨(hH.fun_div (hasDerivAt_id' l) hl).congr_deriv ?_,
    (((hH1.fun_mul h4).fun_div (hasDerivAt_id' l) hl).fun_sub
      (hH.fun_div (hasDerivAt_pow 2 l) (pow_ne_zero 2 hl))).congr_deriv ?_⟩
  · field_simp
  · field_simp
    ring

/-- Bounds on the first two derivatives of the effective regularisation on `[lam, lam + 1]`. -/
private theorem abs_regularisation_derivatives_le {S : Matrix d d ℝ} (hS : S.PosSemidef)
    {n s c lam l ν K : ℝ} (hn : 0 < n) (hlam : 0 < lam) (hl : l ∈ Icc lam (lam + 1))
    (hs : ‖S‖ ≤ s) (hc : Fintype.card d / n ≤ c) (hν : 0 < ν) (hνhi : ν ≤ l + c * s)
    (hD : l / ν ≤ 1 - (S * S * 𝐓[S, ν] ^ 2).trace / n) (hK : K = (lam + 1 + c * s) / lam)
    (hlamν : lam ≤ ν := by assumption) (hd : (0 : ℝ) < Fintype.card d := by assumption) :
    |(1 - (S * S * 𝐓[S, ν] ^ 2).trace / n)⁻¹| ≤ K ∧
      |-2 * (S * S * 𝐓[S, ν] ^ 3).trace / n * (1 - (S * S * 𝐓[S, ν] ^ 2).trace / n)⁻¹ ^ 3| ≤
        2 * c * s ^ 2 / lam ^ 3 * K ^ 3 := by
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hs
  have hc0 : 0 ≤ c := (div_nonneg (Nat.cast_nonneg _) hn.le).trans hc
  have hl0 : 0 < l := hlam.trans_le hl.1
  have hSS : ‖S * S‖ ≤ s ^ 2 :=
    sq s ▸ (norm_mul_le _ _).trans (mul_le_mul hs hs (norm_nonneg _) hs0)
  have hpos : 0 < (1 - (S * S * 𝐓[S, ν] ^ 2).trace / n)⁻¹ := inv_pos.2
    ((div_pos hl0 hν).trans_le hD)
  have h1 : |(1 - (S * S * 𝐓[S, ν] ^ 2).trace / n)⁻¹| ≤ K := by
    rw [abs_of_pos hpos]
    refine (inv_anti₀ (div_pos hl0 hν) hD).trans ?_
    rw [inv_div, hK]
    exact div_le_div₀ (by positivity) (by linarith [hl.2]) hlam hl.1
  have e : (S * S * 𝐓[S, ν] ^ 3).trace / n =
      (S * S * 𝐓[S, ν] ^ 3).trace / Fintype.card d * (Fintype.card d / n) := by
    field_simp
  refine ⟨h1, ?_⟩
  rw [abs_mul, abs_pow, mul_div_assoc, abs_mul, abs_neg, abs_two, e, abs_mul,
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg (Fintype.card d)) hn.le)]
  refine mul_le_mul ?_ (pow_le_pow_left₀ (abs_nonneg _) h1 3) (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (abs_trace_mul_inv_pow_div_le_of_le hS hlam hlamν (sq_nonneg s) _ hSS 3) hc
    (div_nonneg (Nat.cast_nonneg _) hn.le) (by positivity)) zero_le_two).trans_eq ?_
  ring

/-- The second derivative of `tr (A (M + l)⁻¹) / dim` is at most `2 a / lam ^ 3`. -/
private theorem abs_two_mul_trace_cube_le {M : Matrix d d ℝ} (hM : M.PosSemidef) {lam l a : ℝ}
    (hlam : 0 < lam) (hl : lam ≤ l) (ha0 : 0 ≤ a) (A : Matrix d d ℝ) (ha : ‖A‖ ≤ a) :
    |2 * (A * (M + l • 1)⁻¹ ^ 3).trace / Fintype.card d| ≤ 2 * a / lam ^ 3 := by
  rw [mul_div_assoc, abs_mul, abs_two, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (abs_trace_mul_inv_pow_div_le_of_le hM hlam hl ha0 A ha 3) zero_le_two

/-- The deterministic equivalent `g l = (ν l / l) tr (A (S + ν l)⁻¹) / dim` of the resolvent trace,
written as `(tr A - tr (A S (S + ν l)⁻¹)) / dim / l`, has two derivatives in `l`, the second one
bounded on `[lam, lam + 1]` uniformly in the dimension. -/
private theorem exists_hasDerivAt_deterministic {S A : Matrix d d ℝ} (hS : S.PosSemidef)
    {n a s c lam : ℝ} (hn : 0 < n) (hlam : 0 < lam) (ha : ‖A‖ ≤ a) (hs : ‖S‖ ≤ s)
    (hc : Fintype.card d / n ≤ c) (hd : (0 : ℝ) < Fintype.card d) {ν : ℝ → ℝ}
    (hν : ∀ l, 0 < l → 0 < ν l)
    (he : ∀ l, 0 < l → ν l - l = ν l * (S * 𝐓[S, ν l]).trace / n)
    {K : ℝ} (hK : K = (lam + 1 + c * s) / lam) :
    ∃ g' g'' : ℝ → ℝ,
      (∀ l, 0 < l → HasDerivAt (fun l => (A.trace - (A * S * 𝐓[S, ν l] ^ 1).trace) /
        Fintype.card d / l) (g' l) l) ∧
      (∀ l, 0 < l → HasDerivAt g' (g'' l) l) ∧
      (∀ l, 0 < l → g' l = (A * S * 𝐓[S, ν l] ^ 2).trace / Fintype.card d *
          (1 - (S * S * 𝐓[S, ν l] ^ 2).trace / n)⁻¹ / l -
        (A.trace - (A * S * 𝐓[S, ν l] ^ 1).trace) / Fintype.card d / l ^ 2) ∧
      ∀ l ∈ Icc lam (lam + 1), |g'' l| ≤
        (2 * (a * s) / lam ^ 3 * K ^ 2 + a * s / lam ^ 2 *
          (2 * c * s ^ 2 / lam ^ 3 * K ^ 3)) / lam +
          2 * (a * s / lam ^ 2 * K) / lam ^ 2 + 2 * a / lam ^ 3 := by
  set H := fun t : ℝ => (A.trace - (A * S * 𝐓[S, t] ^ 1).trace) / (Fintype.card d : ℝ) with hH
  set H1 := fun t : ℝ => (A * S * 𝐓[S, t] ^ 2).trace / (Fintype.card d : ℝ) with hH1
  set H2 := fun t : ℝ => -2 * (A * S * 𝐓[S, t] ^ 3).trace / (Fintype.card d : ℝ) with hH2
  set ν1 := fun l : ℝ => (1 - (S * S * 𝐓[S, ν l] ^ 2).trace / (n : ℝ))⁻¹ with hν1
  set ν2 := fun l : ℝ => -2 * (S * S * 𝐓[S, ν l] ^ 3).trace / n * ν1 l ^ 3 with hν2
  have hHd (t : ℝ) (ht : 0 < t) : HasDerivAt H (H1 t) t ∧ HasDerivAt H1 (H2 t) t := by
    have h1 := ((hS.hasDerivAt_trace_mul_inv_pow ht (A * S) 1).const_sub A.trace).div_const
      (Fintype.card d : ℝ)
    have h2 := (hS.hasDerivAt_trace_mul_inv_pow ht (A * S) 2).div_const (Fintype.card d : ℝ)
    refine ⟨h1.congr_deriv (by simp [hH1]), h2.congr_deriv (by simp [hH2])⟩
  have hD (l : ℝ) (hl : 0 < l) := hasDerivAt_effective_regularisation hS hn hν he hl
  have hνd (l : ℝ) (hl : 0 < l) : HasDerivAt ν (ν1 l) l ∧ HasDerivAt ν1 (ν2 l) l := by
    refine ⟨(hD l hl).1, ?_⟩
    have h1 := (((hS.hasDerivAt_trace_mul_inv_pow (hν l hl) (S * S) 2).div_const n).comp l
      (hD l hl).1).const_sub 1
    have h2 := h1.fun_inv ((div_pos hl (hν l hl)).trans_le (hD l hl).2).ne'
    refine h2.congr_deriv ?_
    simp only [hν2, hν1, Function.comp_apply, Nat.cast_ofNat]
    rw [div_eq_mul_inv, ← inv_pow]
    generalize (1 - (S * S * 𝐓[S, ν l] ^ 2).trace / (n : ℝ))⁻¹ = y
    ring
  set g' := fun l => H1 (ν l) * ν1 l / l - H (ν l) / l ^ 2 with hg'
  set g'' := fun l => (H2 (ν l) * ν1 l ^ 2 + H1 (ν l) * ν2 l) / l -
    2 * (H1 (ν l) * ν1 l) / l ^ 2 + 2 * H (ν l) / l ^ 3 with hg''
  have hg (l : ℝ) (hl : 0 < l) : HasDerivAt (fun l => H (ν l) / l) (g' l) l ∧
      HasDerivAt g' (g'' l) l :=
    hasDerivAt_comp_div_id (H := H) (H1 := H1) (H2 := H2) hl.ne' (hHd _ (hν l hl)).1
      (hHd _ (hν l hl)).2 (hνd l hl).1 (hνd l hl).2
  refine ⟨g', g'', fun l hl => (hg l hl).1, fun l hl => (hg l hl).2, fun l _ => rfl,
    fun l hl => ?_⟩
  have hl0 : 0 < l := hlam.trans_le hl.1
  have hνl := hν l hl0
  obtain ⟨hνlo, hνhi⟩ := effective_regularisation_mem hS hn hs hc hd hνl (he l hl0)
  have hlamν : lam ≤ ν l := hl.1.trans hνlo
  obtain ⟨hHle, hH1le, hH2le⟩ := abs_deterministic_traces_le hS hlam hνl hlamν ha hs
  obtain ⟨hν1le, hν2le⟩ := abs_regularisation_derivatives_le hS hn hlam hl (hs := hs) hc hνl hνhi
    (hD l hl0).2 hK
  exact abs_second_derivative_le hlam hl.1 hHle hH1le hH2le hν1le hν2le



/-- `exists_hasDerivAt_deterministic`, with the size conditions as a premise of the conclusion, so
that the derivatives can be chosen for every member of a sequence. -/
private theorem exists_hasDerivAt_deterministic_of_good {S A : Matrix d d ℝ} (hS : S.PosSemidef)
    {n : ℕ} {a s c lam : ℝ} (hlam : 0 < lam) (ha : ‖A‖ ≤ a) (hs : ‖S‖ ≤ s) {ν : ℝ → ℝ}
    (hν : ∀ l, 0 < l → 0 < ν l)
    (he : ∀ l, 0 < l → ν l - l = ν l * (S * 𝐓[S, ν l]).trace / n)
    {K : ℝ} (hK : K = (lam + 1 + c * s) / lam) :
    ∃ g' g'' : ℝ → ℝ, 0 < n ∧ (0 : ℝ) < Fintype.card d ∧ (Fintype.card d : ℝ) / n ≤ c →
      (∀ l, 0 < l → HasDerivAt (fun l => (A.trace - (A * S * 𝐓[S, ν l] ^ 1).trace) /
        Fintype.card d / l) (g' l) l) ∧
      (∀ l, 0 < l → HasDerivAt g' (g'' l) l) ∧
      (∀ l, 0 < l → g' l = (A * S * 𝐓[S, ν l] ^ 2).trace / Fintype.card d *
          (1 - (S * S * 𝐓[S, ν l] ^ 2).trace / (n : ℝ))⁻¹ / l -
        (A.trace - (A * S * 𝐓[S, ν l] ^ 1).trace) / Fintype.card d / l ^ 2) ∧
      ∀ l ∈ Icc lam (lam + 1), |g'' l| ≤
        (2 * (a * s) / lam ^ 3 * K ^ 2 +
            a * s / lam ^ 2 * (2 * c * s ^ 2 / lam ^ 3 * K ^ 3)) / lam +
          2 * (a * s / lam ^ 2 * K) / lam ^ 2 + 2 * a / lam ^ 3 := by
  by_cases h : 0 < n ∧ (0 : ℝ) < Fintype.card d ∧ (Fintype.card d : ℝ) / n ≤ c
  · obtain ⟨g', g'', hg⟩ := exists_hasDerivAt_deterministic hS (Nat.cast_pos.2 h.1) hlam ha hs
      h.2.2 h.2.1 hν he hK
    exact ⟨g', g'', fun _ => hg⟩
  · exact ⟨0, 0, fun h' => absurd h' h⟩

/-- In the proportional limit both sizes are eventually positive and `d / n ≤ α + 1`. -/
private theorem eventually_sizes {p n : ℕ → ℕ} {α : ℝ} (hα : 0 < α) (hn : Tendsto n atTop atTop)
    (hratio : Tendsto (fun k => (p k : ℝ) / n k) atTop (𝓝 α)) :
    ∀ᶠ k in atTop, 0 < n k ∧ (0 : ℝ) < p k ∧ (p k : ℝ) / n k ≤ α + 1 := by
  filter_upwards [hn.eventually_gt_atTop 0, hratio.eventually (lt_mem_nhds hα),
    hratio.eventually (gt_mem_nhds (lt_add_one α))] with k hk hr hr'
  refine ⟨hk, (Nat.cast_nonneg _).lt_of_ne fun h => ?_, hr'.le⟩
  simp [← h] at hr

/-- `S_hat G = 1 - λ G` for the sample covariance `S_hat` and its resolvent `G`. -/
private theorem sampleCovariance_mul_resolvent (z : ι → d → ℝ) {l : ℝ} (hl : 0 < l) :
    𝐒[z] * 𝐆[z, l] = 1 - l • 𝐆[z, l] := by
  have hu : (𝐒[z] + l • 1) * 𝐆[z, l] = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1
    (((posSemidef_smul_sum_vecMulVec (by positivity) z).posDef_add_smul_one hl).isUnit))
  rw [add_mul, Matrix.smul_mul l, Matrix.one_mul] at hu
  exact eq_sub_of_add_eq hu

private theorem sampleCovariance_mul_resolvent_sq (z : ι → d → ℝ) {l : ℝ} (hl : 0 < l) :
    𝐒[z] * 𝐆[z, l] ^ 2 = 𝐆[z, l] - l • 𝐆[z, l] ^ 2 := by
  rw [sq, ← Matrix.mul_assoc, sampleCovariance_mul_resolvent z hl, Matrix.sub_mul,
    Matrix.one_mul, Matrix.smul_mul]

private theorem sampleCovariance_sq_mul_resolvent_sq (z : ι → d → ℝ) {l : ℝ} (hl : 0 < l) :
    𝐒[z] ^ 2 * 𝐆[z, l] ^ 2 = 1 - (2 * l) • 𝐆[z, l] + l ^ 2 • 𝐆[z, l] ^ 2 := by
  rw [sq 𝐒[z], Matrix.mul_assoc, sampleCovariance_mul_resolvent_sq z hl, Matrix.mul_sub,
    Matrix.mul_smul, sampleCovariance_mul_resolvent_sq z hl,
    sampleCovariance_mul_resolvent z hl]
  module

private theorem integrable_sq_resolvent_trace_sq_sub {ρ : ι → Measure (d → ℝ)}
    [∀ i, IsProbabilityMeasure (ρ i)] {l : ℝ} (hl : 0 < l) (A : Matrix d d ℝ) (b c e : ℝ) :
    Integrable (fun z => ((A * 𝐆[z, l] ^ 2).trace / b - c + e) ^ 2) (Measure.pi ρ) := by
  classical
  have hres : Continuous fun z : ι → d → ℝ => 𝐆[z, l] :=
    continuous_inv_add_smul_one (by fun_prop)
      (fun z => posSemidef_smul_sum_vecMulVec (by positivity) z) hl
  have hcont : Continuous fun z : ι → d → ℝ => ((A * 𝐆[z, l] ^ 2).trace / b - c + e) ^ 2 :=
    ((((continuous_const.matrix_mul (hres.pow 2)).matrix_trace.div_const b).sub
      continuous_const).add continuous_const).pow 2
  refine .of_bound hcont.aestronglyMeasurable
    ((|(Fintype.card d : ℝ) * (‖A‖ * (l⁻¹) ^ 2)| / |b| + |c| + |e|) ^ 2) (.of_forall fun z => ?_)
  rw [norm_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add ?_ le_rfl)) le_rfl)) 2
  rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs]
  refine div_le_div_of_nonneg_right (le_trans ((abs_trace_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((norm_pow_le' _ two_pos).trans
    (pow_le_pow_left₀ (norm_nonneg _)
    ((posSemidef_smul_sum_vecMulVec (by positivity) z).l2_opNorm_inv_add_smul_one_le hl) _))
    (norm_nonneg _)) (Nat.cast_nonneg _))) (le_abs_self _)) (abs_nonneg _)

/-- **The deterministic equivalent of the squared resolvent** (Corollary 1 of the Loureiro notes,
equation (C.24)), obtained by differentiating Theorem 2 in the penalty. -/
theorem tendsto_integral_sq_trace_resolvent_sq_sub {d ι : ℕ → Type*} [∀ k, Fintype (d k)]
    [∀ k, DecidableEq (d k)] [∀ k, Fintype (ι k)] {ρ : ∀ k, ι k → Measure (d k → ℝ)}
    [∀ k i, IsProbabilityMeasure (ρ k i)] {S A : ∀ k, Matrix (d k) (d k) ℝ} {s lam a α : ℝ}
    {v : ℕ → ℝ} {ν : ℕ → ℝ → ℝ} (h4 : ∀ k i, MemLp (fun w => w ⬝ᵥ w) 2 (ρ k i))
    (hmean : ∀ k i (C : Matrix (d k) (d k) ℝ), ∫ w, w ⬝ᵥ (C *ᵥ w) ∂ρ k i = (C * S k).trace)
    (hvar : ∀ k i (C : Matrix (d k) (d k) ℝ),
      ∫ w, (w ⬝ᵥ (C *ᵥ w) - (C * S k).trace) ^ 2 ∂ρ k i ≤ v k * ‖C‖ ^ 2)
    (hv : ∀ k, 0 ≤ v k) (hS : ∀ k, (S k).PosSemidef) (hs : ∀ k, ‖S k‖ ≤ s) (hlam : 0 < lam)
    (hν : ∀ k l, 0 < l → 0 < ν k l)
    (hνeq : ∀ k l, 0 < l → ν k l - l =
      ν k l * (S k * (S k + ν k l • 1)⁻¹).trace / Fintype.card (ι k))
    (ha : ∀ k, ‖A k‖ ≤ a) (hα : 0 < α)
    (hn : Tendsto (fun k => Fintype.card (ι k)) atTop atTop)
    (hratio : Tendsto (fun k => (Fintype.card (d k) : ℝ) / Fintype.card (ι k)) atTop (𝓝 α))
    (hvd : Tendsto (fun k => v k / (Fintype.card (d k) : ℝ) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ z, ((A k * (((Fintype.card (ι k) : ℝ)⁻¹ • ∑ i, vecMulVec (z i) (z i)) +
            lam • 1)⁻¹ ^ 2).trace / Fintype.card (d k) -
        ((A k).trace - (A k * S k * 𝐓[S k, ν k lam] ^ 1).trace) / Fintype.card (d k) / lam ^ 2 +
        (A k * S k * 𝐓[S k, ν k lam] ^ 2).trace / Fintype.card (d k) *
          (1 - (S k * S k * 𝐓[S k, ν k lam] ^ 2).trace / (Fintype.card (ι k) : ℝ))⁻¹ / lam) ^ 2
          ∂Measure.pi (ρ k)) atTop (𝓝 0) := by
  set K := (lam + 1 + (α + 1) * s) / lam with hK
  set C := 2 * a / lam ^ 3 + ((2 * (a * s) / lam ^ 3 * K ^ 2 +
    a * s / lam ^ 2 * (2 * (α + 1) * s ^ 2 / lam ^ 3 * K ^ 3)) / lam +
    2 * (a * s / lam ^ 2 * K) / lam ^ 2 + 2 * a / lam ^ 3) with hC
  have hev := eventually_sizes hα hn hratio
  have H (k : ℕ) := exists_hasDerivAt_deterministic_of_good (n := Fintype.card (ι k))
    (c := α + 1) (hS k) hlam (ha k) (hs k) (hν k) (hνeq k) hK
  choose g' g'' hg using H
  set f := fun (k : ℕ) (z : ι k → d k → ℝ) (l : ℝ) => (A k * (((Fintype.card (ι k) : ℝ)⁻¹ •
    ∑ i, vecMulVec (z i) (z i)) + l • 1)⁻¹).trace /
    Fintype.card (d k) - ((A k).trace - (A k * S k * 𝐓[S k, ν k l] ^ 1).trace) /
    Fintype.card (d k) / l with hf
  have hIcc {l : ℝ} (hl : l ∈ Icc lam (lam + 1)) : 0 < l := hlam.trans_le hl.1
  have key := tendsto_integral_sq_deriv_of_tendsto_integral_sq (Ω := fun k => ι k → d k → ℝ)
    (μ := fun k => Measure.pi (ρ k)) (l := atTop) (f := f)
    (f' := fun k z l => -(A k * (((Fintype.card (ι k) : ℝ)⁻¹ •
      ∑ i, vecMulVec (z i) (z i)) + l • 1)⁻¹ ^ 2).trace / Fintype.card (d k) - g' k l)
    (f'' := fun k z l => 2 * (A k * (((Fintype.card (ι k) : ℝ)⁻¹ •
      ∑ i, vecMulVec (z i) (z i)) + l • 1)⁻¹ ^ 3).trace / Fintype.card (d k) - g'' k l)
    (x := lam) (η := 1) (C := C) (M := 1) one_pos ?_ (fun k => by simp) ?_ ?_ ?_ ?_ ?_
  · refine key.congr' (hev.mono fun k hk => integral_congr_ae (.of_forall fun z => ?_))
    dsimp only
    rw [(hg k hk).2.2.1 lam hlam, ← neg_sq]
    congr 1
    ring
  · have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha 0)
    have hs0 : 0 ≤ s := (norm_nonneg _).trans (hs 0)
    have hK0 : 0 ≤ K := div_nonneg (by positivity) hlam.le
    positivity
  · filter_upwards [hev] with k hk z l hl
    refine ((hasDerivAt_resolvent_trace_div (posSemidef_smul_sum_vecMulVec (by positivity) z)
      (hIcc hl) (A k)).1.fun_sub
      ((hg k hk).1 l (hIcc hl))).congr_deriv rfl
  · filter_upwards [hev] with k hk z l hl
    refine ((hasDerivAt_resolvent_trace_div (posSemidef_smul_sum_vecMulVec (by positivity) z)
      (hIcc hl) (A k)).2.fun_sub
      ((hg k hk).2.1 l (hIcc hl))).congr_deriv rfl
  · filter_upwards [hev] with k hk z l hl
    refine (abs_sub _ _).trans (add_le_add ?_ ((hg k hk).2.2.2 l hl))
    exact abs_two_mul_trace_cube_le (posSemidef_smul_sum_vecMulVec (by positivity) z) hlam hl.1
      ((norm_nonneg _).trans (ha k)) (A k) (ha k)
  · exact .of_forall fun k l hl => integrable_sq_resolvent_trace_sub (ρ := ρ k) (hIcc hl) (A k) _ _
  · intro l hl
    have h := tendsto_integral_sq_trace_resolvent_sub (ρ := ρ) (S := S) (A := A) (v := v)
      (ν := fun k => ν k l) h4 hmean hvar hv hs (hIcc hl) (fun k => hν k l (hIcc hl))
      (fun k => hνeq k l (hIcc hl)) ha hα hn hratio hvd
    refine h.congr fun k => integral_congr_ae (.of_forall fun z => ?_)
    simp only [hf]
    rw [trace_sub_trace_mul_resolvent (hS k) (hν k l (hIcc hl))]
    ring


/-- **The deterministic equivalent of `tr (A S_hat G²)`** (Corollary 1 of the Loureiro notes,
equation (C.22)), where `S_hat` is the sample covariance and `G` its resolvent. -/
theorem tendsto_integral_sq_trace_cov_resolvent_sq_sub {d ι : ℕ → Type*} [∀ k, Fintype (d k)]
    [∀ k, DecidableEq (d k)] [∀ k, Fintype (ι k)] {ρ : ∀ k, ι k → Measure (d k → ℝ)}
    [∀ k i, IsProbabilityMeasure (ρ k i)] {S A : ∀ k, Matrix (d k) (d k) ℝ} {s lam a α : ℝ}
    {v : ℕ → ℝ} {ν : ℕ → ℝ → ℝ} (h4 : ∀ k i, MemLp (fun w => w ⬝ᵥ w) 2 (ρ k i))
    (hmean : ∀ k i (C : Matrix (d k) (d k) ℝ), ∫ w, w ⬝ᵥ (C *ᵥ w) ∂ρ k i = (C * S k).trace)
    (hvar : ∀ k i (C : Matrix (d k) (d k) ℝ),
      ∫ w, (w ⬝ᵥ (C *ᵥ w) - (C * S k).trace) ^ 2 ∂ρ k i ≤ v k * ‖C‖ ^ 2)
    (hv : ∀ k, 0 ≤ v k) (hS : ∀ k, (S k).PosSemidef) (hs : ∀ k, ‖S k‖ ≤ s) (hlam : 0 < lam)
    (hν : ∀ k l, 0 < l → 0 < ν k l)
    (hνeq : ∀ k l, 0 < l → ν k l - l =
      ν k l * (S k * (S k + ν k l • 1)⁻¹).trace / Fintype.card (ι k))
    (ha : ∀ k, ‖A k‖ ≤ a) (hα : 0 < α)
    (hn : Tendsto (fun k => Fintype.card (ι k)) atTop atTop)
    (hratio : Tendsto (fun k => (Fintype.card (d k) : ℝ) / Fintype.card (ι k)) atTop (𝓝 α))
    (hvd : Tendsto (fun k => v k / (Fintype.card (d k) : ℝ) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ z, ((A k *
          (((Fintype.card (ι k) : ℝ)⁻¹ • ∑ i, vecMulVec (z i) (z i)) *
            (((Fintype.card (ι k) : ℝ)⁻¹ • ∑ i, vecMulVec (z i) (z i)) + lam • 1)⁻¹ ^ 2)).trace /
          Fintype.card (d k) -
        (A k * S k * 𝐓[S k, ν k lam] ^ 2).trace / Fintype.card (d k) *
          (1 - (S k * S k * 𝐓[S k, ν k lam] ^ 2).trace / (Fintype.card (ι k) : ℝ))⁻¹) ^ 2
          ∂Measure.pi (ρ k)) atTop (𝓝 0) := by
  have h1 := tendsto_integral_sq_trace_resolvent_sub (ρ := ρ) (S := S) (A := A) (v := v)
    (ν := fun k => ν k lam) h4 hmean hvar hv hs hlam (fun k => hν k lam hlam)
    (fun k => hνeq k lam hlam) ha hα hn hratio hvd
  have h2 := tendsto_integral_sq_trace_resolvent_sq_sub h4 hmean hvar hv hS hs hlam hν hνeq ha hα
    hn hratio hvd
  refine (tendsto_integral_sq_linear_combination 1 (-lam)
    (.of_forall fun k => integrable_sq_resolvent_trace_sub hlam (A k) _ _)
    (.of_forall fun k => ?_) h1 h2).congr fun k => integral_congr_ae (.of_forall fun z => ?_)
  · exact integrable_sq_resolvent_trace_sq_sub hlam (A k) _ _ _
  dsimp only
  rw [sampleCovariance_mul_resolvent_sq z hlam, Matrix.mul_sub, Matrix.mul_smul, trace_sub,
    trace_smul, smul_eq_mul, mul_div_assoc,
    trace_sub_trace_mul_resolvent (hS k) (hν k lam hlam)]
  field_simp
  ring

/-- **The deterministic equivalent of `tr (A S_hat² G²)`** (Corollary 1 of the Loureiro notes,
equation (C.23) when `A = 1`). -/
theorem tendsto_integral_sq_trace_cov_sq_resolvent_sq_sub {d ι : ℕ → Type*} [∀ k, Fintype (d k)]
    [∀ k, DecidableEq (d k)] [∀ k, Fintype (ι k)] {ρ : ∀ k, ι k → Measure (d k → ℝ)}
    [∀ k i, IsProbabilityMeasure (ρ k i)] {S A : ∀ k, Matrix (d k) (d k) ℝ} {s lam a α : ℝ}
    {v : ℕ → ℝ} {ν : ℕ → ℝ → ℝ} (h4 : ∀ k i, MemLp (fun w => w ⬝ᵥ w) 2 (ρ k i))
    (hmean : ∀ k i (C : Matrix (d k) (d k) ℝ), ∫ w, w ⬝ᵥ (C *ᵥ w) ∂ρ k i = (C * S k).trace)
    (hvar : ∀ k i (C : Matrix (d k) (d k) ℝ),
      ∫ w, (w ⬝ᵥ (C *ᵥ w) - (C * S k).trace) ^ 2 ∂ρ k i ≤ v k * ‖C‖ ^ 2)
    (hv : ∀ k, 0 ≤ v k) (hS : ∀ k, (S k).PosSemidef) (hs : ∀ k, ‖S k‖ ≤ s) (hlam : 0 < lam)
    (hν : ∀ k l, 0 < l → 0 < ν k l)
    (hνeq : ∀ k l, 0 < l → ν k l - l =
      ν k l * (S k * (S k + ν k l • 1)⁻¹).trace / Fintype.card (ι k))
    (ha : ∀ k, ‖A k‖ ≤ a) (hα : 0 < α)
    (hn : Tendsto (fun k => Fintype.card (ι k)) atTop atTop)
    (hratio : Tendsto (fun k => (Fintype.card (d k) : ℝ) / Fintype.card (ι k)) atTop (𝓝 α))
    (hvd : Tendsto (fun k => v k / (Fintype.card (d k) : ℝ) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ z, ((A k *
          (((Fintype.card (ι k) : ℝ)⁻¹ • ∑ i, vecMulVec (z i) (z i)) ^ 2 *
            (((Fintype.card (ι k) : ℝ)⁻¹ • ∑ i, vecMulVec (z i) (z i)) + lam • 1)⁻¹ ^ 2)).trace /
          Fintype.card (d k) -
        ((A k).trace / Fintype.card (d k) -
          2 * (((A k).trace - (A k * S k * 𝐓[S k, ν k lam] ^ 1).trace) / Fintype.card (d k)) +
          (((A k).trace - (A k * S k * 𝐓[S k, ν k lam] ^ 1).trace) / Fintype.card (d k) -
            lam * ((A k * S k * 𝐓[S k, ν k lam] ^ 2).trace / Fintype.card (d k) *
              (1 - (S k * S k * 𝐓[S k, ν k lam] ^ 2).trace /
                (Fintype.card (ι k) : ℝ))⁻¹)))) ^ 2
          ∂Measure.pi (ρ k)) atTop (𝓝 0) := by
  have h1 := tendsto_integral_sq_trace_resolvent_sub (ρ := ρ) (S := S) (A := A) (v := v)
    (ν := fun k => ν k lam) h4 hmean hvar hv hs hlam (fun k => hν k lam hlam)
    (fun k => hνeq k lam hlam) ha hα hn hratio hvd
  have h2 := tendsto_integral_sq_trace_resolvent_sq_sub h4 hmean hvar hv hS hs hlam hν hνeq ha hα
    hn hratio hvd
  refine (tendsto_integral_sq_linear_combination (-(2 * lam)) (lam ^ 2)
    (.of_forall fun k => integrable_sq_resolvent_trace_sub hlam (A k) _ _)
    (.of_forall fun k => ?_) h1 h2).congr fun k => integral_congr_ae (.of_forall fun z => ?_)
  · exact integrable_sq_resolvent_trace_sq_sub hlam (A k) _ _ _
  dsimp only
  rw [sampleCovariance_sq_mul_resolvent_sq z hlam, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_sub, trace_smul, trace_smul, smul_eq_mul,
    smul_eq_mul,
    trace_sub_trace_mul_resolvent (hS k) (hν k lam hlam)]
  field_simp
  ring

end ProbabilityTheory

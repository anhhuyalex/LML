/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Analysis.Complex.PowerSeries.Polydisc
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Taylor series of holomorphic functions of several variables as formal power series

The multi-index Taylor coefficients at the origin of a holomorphic function `f : ℂ^κ → ℂ` form a
formal power series `(fun α ↦ mvTaylorCoeff f 0 α : MvPowerSeries κ ℂ)`. This file shows that the
passage to this series is compatible with products, polynomials, logarithms and locally uniform
limits.

## Main results

* `TendstoLocallyUniformlyOn.tendsto_mvTaylorCoeff`: the several variable form of
  `TendstoLocallyUniformlyOn.tendsto_coeff_taylorSeries`.
* `TauCeti.coeff_mul_eq_mvTaylorCoeff`, `TauCeti.coeff_coe_eq_mvTaylorCoeff`.
* `TauCeti.coeff_log_subst_eq_mvTaylorCoeff`: the Taylor series of an analytic logarithm of `P`
  is the
  formal logarithm of the Taylor series of `P`.
-/

public section

open Filter Metric Set
open scoped Topology

variable {κ E : Type*} [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Taylor coefficients of a locally uniform limit.** If holomorphic functions converge locally
uniformly on a polydisc, then their Taylor coefficients at the centre converge. -/
theorem TendstoLocallyUniformlyOn.tendsto_mvTaylorCoeff [CompleteSpace E] {ι : Type*}
    {l : Filter ι} {f : ι → (κ → ℂ) → E} {g : (κ → ℂ) → E} {R : ℝ} (hR : 0 < R)
    (h : TendstoLocallyUniformlyOn f g l (ball 0 R))
    (hf : ∀ᶠ n in l, DifferentiableOn ℂ (f n) (ball 0 R)) (hg : DifferentiableOn ℂ g (ball 0 R))
    (α : κ → ℕ) :
    Tendsto (fun n ↦ TauCeti.mvTaylorCoeff (f n) 0 α) l (𝓝 (TauCeti.mvTaylorCoeff g 0 α)) := by
  set r := R / 2 with hr
  have hr0 : 0 < r := half_pos hR
  have hsub : closedBall (0 : κ → ℂ) r ⊆ ball 0 R := closedBall_subset_ball (half_lt_self hR)
  have hunif : TendstoUniformlyOn f g l (closedBall 0 r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 h _ hsub
      (isCompact_closedBall _ _)
  have hpi : (univ.pi fun i ↦ ball ((0 : κ → ℂ) i) r) = ball (0 : κ → ℂ) r :=
    (ball_pi _ hr0).symm
  set C := ∏ i : κ, r⁻¹ ^ α i with hC
  have hC0 : 0 < C := Finset.prod_pos fun i _ ↦ pow_pos (inv_pos.2 hr0) _
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [hf, Metric.tendstoUniformlyOn_iff.1 hunif (ε / (2 * C)) (by positivity)]
    with n hfn hn
  have hsub' : ball (0 : κ → ℂ) r ⊆ ball 0 R := ball_subset_closedBall.trans hsub
  have h0 : (0 : κ → ℂ) ∈ ball (0 : κ → ℂ) R := mem_ball_self hR
  have han {u : (κ → ℂ) → E} (hu : DifferentiableOn ℂ u (ball 0 R)) : AnalyticAt ℂ u 0 :=
    hu.analyticOnNhd_of_finiteDimensional isOpen_ball 0 h0
  have hbd := DifferentiableOn.norm_mvTaylorCoeff_le_mul_prod (f := f n - g) (z := 0)
    (r := fun _ ↦ r) (M := ε / (2 * C)) (by rw [hpi]; exact (hfn.sub hg).mono hsub')
    (fun _ ↦ hr0) (fun w hw ↦ by
      rw [hpi] at hw
      rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]
      exact (hn w (ball_subset_closedBall hw)).le) α
  rw [(han hfn).mvTaylorCoeff_sub (han hg), ← dist_eq_norm, ← hC] at hbd
  refine hbd.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos hε hC0]

namespace TauCeti

/-- If `F` and `G` are the Taylor series of `f` and `g` at the origin, then `F * G` is that of
`f * g`. -/
theorem coeff_mul_eq_mvTaylorCoeff {f g : (κ → ℂ) → ℂ} {F G : MvPowerSeries κ ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hF : ∀ e : κ →₀ ℕ, MvPowerSeries.coeff e F = mvTaylorCoeff f 0 e)
    (hG : ∀ e : κ →₀ ℕ, MvPowerSeries.coeff e G = mvTaylorCoeff g 0 e) (e : κ →₀ ℕ) :
    MvPowerSeries.coeff e (F * G) = mvTaylorCoeff (f * g) 0 e := by
  classical
  rw [MvPowerSeries.coeff_mul, hf.mvTaylorCoeff_mul hg]
  simp only [hF, hG]
  set φ : (κ → ℕ) ≃ (κ →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  have hφ (β : κ → ℕ) : ⇑(φ β) = β := rfl
  symm
  refine Finset.sum_bij' (fun β _ ↦ (φ β, e - φ β)) (fun p _ ↦ ⇑p.1) (fun β hβ ↦ ?_)
    (fun p hp ↦ ?_) (fun β _ ↦ hφ β) (fun p hp ↦ ?_) fun β _ ↦ rfl
  · have h : φ β ≤ e := fun i ↦ Finset.mem_Iic.1 hβ i
    exact Finset.mem_antidiagonal.2 (add_tsub_cancel_of_le h)
  · rw [Finset.mem_antidiagonal] at hp
    exact Finset.mem_Iic.2 fun i ↦ by rw [← hp]; exact Nat.le_add_right _ _
  · rw [Finset.mem_antidiagonal] at hp
    have h : φ ⇑p.1 = p.1 := Finsupp.ext fun _ ↦ rfl
    exact Prod.ext h (by rw [h, ← hp, add_tsub_cancel_left])

/-- The Taylor series of the constant function `1` is `1`. -/
private lemma coeff_one_eq_mvTaylorCoeff (e : κ →₀ ℕ) :
    MvPowerSeries.coeff e (1 : MvPowerSeries κ ℂ) = mvTaylorCoeff (1 : (κ → ℂ) → ℂ) 0 e := by
  classical
  rw [MvPowerSeries.coeff_one, mvTaylorCoeff_one]
  have h : ⇑e = 0 ↔ e = 0 := ⟨fun h ↦ DFunLike.coe_injective h, fun h ↦ h ▸ rfl⟩
  simp only [h]

/-- If `F` is the Taylor series of `f`, then `F ^ k` is that of `f ^ k`. -/
theorem coeff_pow_eq_mvTaylorCoeff {f : (κ → ℂ) → ℂ} {F : MvPowerSeries κ ℂ}
    (hf : AnalyticAt ℂ f 0)
    (hF : ∀ e : κ →₀ ℕ, MvPowerSeries.coeff e F = mvTaylorCoeff f 0 e) (k : ℕ) (e : κ →₀ ℕ) :
    MvPowerSeries.coeff e (F ^ k) = mvTaylorCoeff (f ^ k) 0 e := by
  induction k generalizing e with
  | zero => rw [pow_zero, pow_zero, coeff_one_eq_mvTaylorCoeff]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact coeff_mul_eq_mvTaylorCoeff (hf.pow k) hf ih hF e

/-- The Taylor series of a polynomial function is that polynomial. -/
theorem coeff_coe_eq_mvTaylorCoeff (Q : MvPolynomial κ ℂ) (e : κ →₀ ℕ) :
    MvPowerSeries.coeff e (Q : MvPowerSeries κ ℂ) =
      mvTaylorCoeff (fun x ↦ MvPolynomial.eval x Q) 0 e := by
  classical
  have han (Q : MvPolynomial κ ℂ) : AnalyticAt ℂ (fun x : κ → ℂ ↦ MvPolynomial.eval x Q) 0 :=
    AnalyticOnNhd.eval_mvPolynomial Q 0 (mem_univ _)
  rw [MvPolynomial.coeff_coe]
  induction Q using MvPolynomial.induction_on' with
  | monomial s a =>
    have h : (fun x : κ → ℂ ↦ MvPolynomial.eval x (MvPolynomial.monomial s a)) =
        a • fun x : κ → ℂ ↦ ∏ i, x i ^ s i := funext fun x ↦ by
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
      rfl
    rw [h, mvTaylorCoeff_const_smul, mvTaylorCoeff_prod_pow, MvPolynomial.coeff_monomial,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp only [DFunLike.coe_fn_eq]
  | add p q hp hq =>
    have h : (fun x : κ → ℂ ↦ MvPolynomial.eval x (p + q)) =
        (fun x ↦ MvPolynomial.eval x p) + fun x ↦ MvPolynomial.eval x q :=
      funext fun x ↦ map_add _ p q
    rw [h, (han p).mvTaylorCoeff_add (han q), ← hp, ← hq]
    exact (map_add (MvPolynomial.lcoeff ℂ e) p q).symm

/-- The logarithmic series converges uniformly where `‖w x‖ ≤ 1 / 2`. -/
private lemma tendstoUniformlyOn_logTaylor {X : Type*} {w : X → ℂ} {s : Set X}
    (hw : ∀ x ∈ s, ‖w x‖ ≤ 1 / 2) :
    TendstoUniformlyOn (fun n x ↦ Complex.logTaylor (n + 1) (w x))
      (fun x ↦ Complex.log (1 + w x)) atTop s := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).eventually_lt_const hε] with n hn x hx
  have hwx := hw x hx
  rw [dist_eq_norm]
  refine (Complex.norm_log_sub_logTaylor_le n (hwx.trans_lt (by norm_num))).trans_lt
    (lt_of_le_of_lt ?_ hn)
  have h2 : (1 - ‖w x‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  have hinv : 0 ≤ (1 - ‖w x‖)⁻¹ := inv_nonneg.2 (by linarith)
  rw [div_le_iff₀ (by positivity)]
  calc ‖w x‖ ^ (n + 1) * (1 - ‖w x‖)⁻¹ ≤ (1 / 2) ^ (n + 1) * 2 :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hwx _) h2 hinv (by positivity)
    _ = (1 / 2) ^ n * 1 := by rw [pow_succ]; ring
    _ ≤ (1 / 2) ^ n * (n + 1) := by
        gcongr
        exact le_add_of_nonneg_left n.cast_nonneg

omit [Fintype κ] in
/-- The formal logarithm of a series with constant coefficient one is computed, coefficient by
coefficient, by the partial sums of the logarithmic series. -/
private lemma coeff_log_subst {a : MvPowerSeries κ ℂ} (ha : MvPowerSeries.constantCoeff a = 0)
    (e : κ →₀ ℕ) {N : ℕ} (hN : e.degree < N) :
    MvPowerSeries.coeff e ((PowerSeries.log ℂ).subst a) =
      ∑ k ∈ Finset.range N, (-1) ^ (k + 1) / (k : ℂ) * MvPowerSeries.coeff e (a ^ k) := by
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero ha),
    finsum_eq_sum_of_support_subset (s := Finset.range N)]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.coeff_log, smul_eq_mul]
    split_ifs with hk
    · simp [hk]
    · rw [map_div₀, map_pow, map_neg, map_one, map_natCast]
  · intro k hk
    rw [Finset.coe_range, mem_Iio]
    by_contra hkN
    refine hk ?_
    have h : MvPowerSeries.coeff e (a ^ k) = 0 := MvPowerSeries.coeff_of_lt_order <|
      (Nat.cast_lt.2 (hN.trans_le (not_lt.1 hkN))).trans_le
        (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero k ha)
    simp only [h, smul_zero]

/-- **The Taylor series of an analytic logarithm is the formal logarithm.** -/
theorem coeff_log_subst_eq_mvTaylorCoeff {ℓ P : (κ → ℂ) → ℂ} {F : MvPowerSeries κ ℂ}
    (hℓ : AnalyticAt ℂ ℓ 0) (hP : AnalyticAt ℂ P 0) (h0 : ℓ 0 = 0)
    (h : ∀ᶠ x in 𝓝 0, Complex.exp (ℓ x) = P x)
    (hF : ∀ e : κ →₀ ℕ, MvPowerSeries.coeff e F = mvTaylorCoeff P 0 e) (e : κ →₀ ℕ) :
    MvPowerSeries.coeff e ((PowerSeries.log ℂ).subst (F - 1)) = mvTaylorCoeff ℓ 0 e := by
  classical
  set w : (κ → ℂ) → ℂ := P - 1 with hw
  have hwa : AnalyticAt ℂ w 0 := hP.sub analyticAt_const
  have hw0 : w 0 = 0 := by
    rw [hw, Pi.sub_apply, Pi.one_apply, ← h.self_of_nhds, h0, Complex.exp_zero, sub_self]
  have hTw (e : κ →₀ ℕ) : MvPowerSeries.coeff e (F - 1) = mvTaylorCoeff w 0 e := by
    rw [map_sub, hF, coeff_one_eq_mvTaylorCoeff, hw]
    exact (hP.mvTaylorCoeff_sub analyticAt_const e).symm
  have hcc : MvPowerSeries.constantCoeff (F - 1) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hTw]
    exact hwa.mvTaylorCoeff_zero.trans hw0
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ x ∈ ball (0 : κ → ℂ) r, DifferentiableAt ℂ ℓ x ∧
      DifferentiableAt ℂ w x ∧ ‖w x‖ < 1 / 2 ∧ Complex.log (1 + w x) = ℓ x := by
    refine Metric.eventually_nhds_iff_ball.1 ?_
    have h1 : ∀ᶠ x in 𝓝 (0 : κ → ℂ), ‖w x‖ < 1 / 2 := by
      refine hwa.continuousAt.norm.eventually_lt_const ?_
      simp [hw0]
    have h2 : ∀ᶠ x in 𝓝 (0 : κ → ℂ), ‖ℓ x‖ < Real.pi := by
      refine hℓ.continuousAt.norm.eventually_lt_const ?_
      simp [h0, Real.pi_pos]
    filter_upwards [h, h1, h2, hℓ.eventually_analyticAt, hwa.eventually_analyticAt]
      with x hx h1 h2 ha hb
    have him := abs_lt.1 ((Complex.abs_im_le_norm (ℓ x)).trans_lt h2)
    refine ⟨ha.differentiableAt, hb.differentiableAt, h1, ?_⟩
    rw [hw, Pi.sub_apply, Pi.one_apply, add_sub_cancel, ← hx, Complex.log_exp him.1 him.2.le]
  set S : ℕ → (κ → ℂ) → ℂ := fun n ↦
    ∑ k ∈ Finset.range n, ((-1) ^ (k + 1) / (k : ℂ)) • w ^ k with hS
  have hSval (n : ℕ) (x : κ → ℂ) : S n x = Complex.logTaylor n (w x) := by
    simp only [hS, Finset.sum_apply, Complex.logTaylor]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, div_mul_eq_mul_div]
  have hunif : TendstoUniformlyOn (fun n ↦ S (n + 1)) ℓ atTop (ball 0 r) :=
    ((tendstoUniformlyOn_logTaylor fun x hx ↦ (hball x hx).2.2.1.le).congr
      (Eventually.of_forall fun n x _ ↦ (hSval _ x).symm)).congr_right
      fun x hx ↦ (hball x hx).2.2.2
  have hSd (n : ℕ) : DifferentiableOn ℂ (S (n + 1)) (ball 0 r) := fun x hx ↦ by
    have hwx := (hball x hx).2.1
    have : DifferentiableAt ℂ (S (n + 1)) x :=
      DifferentiableAt.sum fun k _ ↦ (hwx.pow k).const_smul _
    exact this.differentiableWithinAt
  have hlim := hunif.tendstoLocallyUniformlyOn.tendsto_mvTaylorCoeff hr
    (Eventually.of_forall hSd) (fun x hx ↦ (hball x hx).1.differentiableWithinAt) e
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
  filter_upwards [eventually_ge_atTop e.degree] with n hn
  rw [coeff_log_subst hcc e (Nat.lt_succ_of_le hn), hS,
    mvTaylorCoeff_sum _ fun k _ ↦ (hwa.pow k).const_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mvTaylorCoeff_const_smul, smul_eq_mul, coeff_pow_eq_mvTaylorCoeff hwa hTw]

end TauCeti

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ChebyshevAssociation
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import LeanMachineLearning.ForMathlib.Analysis.Calculus.MonotoneAlongLevelCurve
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Two convex functions of the slope are positively associated in a tilted Gaussian step

Let `ρ` be a probability density on `ℝ` with `ρ' = (t m(z) - κ z + c) ρ`, where `0 ≤ t`, `0 < κ` and
`m` is strictly increasing. This is the law after a Gaussian step tilted by `exp (t W)` with
`W' = m` and `κ = 1 / s ^ 2`. Let

`Q(F, H) = 𝔼 (F' H' / m') + t Cov(F, H)`.

If `F` and `H` are convex functions of `m`, then `Q(F, m) Q(m, H) ≤ Q(m, m) Q(F, H)`. For `t = 0`
this is Chebyshev's inequality for the weight `m'`. In the Parisi recursion `Q(F, m)` is the
derivative of the mean of `F` in the starting point, and the inequality says how the mean of `F` at
a fixed slope changes if `W` moves in the direction `H`.

## The proof

For a function `G` put `S(G; u) = 𝔼 ((G - 𝔼 G) 1_{z > u})`. Integration by parts gives
`Q(F, H) = ∫ F' (ρ b + t S(H))` with `b = H' / m'`. For `H = m` we have `ρ + t S(m) = κ S(z)`,
because the integral of `ρ'` over the half-line above `u` is `-ρ u`. So the claim is Chebyshev's
inequality for the functions `F' / m'` and `(ρ b + t S(H)) / S(z)`. The second function is
nondecreasing: its derivative is nonnegative because `b(u) m - H` has its maximum at `u`.

## Main results

* `MeasureTheory.integral_add_covariance_mul_le`: the association inequality.

## References

* D. Panchenko, *On the Parisi formula for the free energy in the Sherrington-Kirkpatrick model*,
  for the tilted Gaussian steps of the recursion. The inequality was found for this library.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MeasureTheory

variable {ρ f F G H m w a b : ℝ → ℝ} {t κ c C L u : ℝ}

/-- The integral of `G - 𝔼 G` over the half-line above `u`, for the density `ρ`. -/
local notation "S(" G ", " ρ "; " u ")" => ∫ z in Ioi u, (G z - ∫ y, G y * ρ y) * ρ z

/-- The centered function has the integral `0`. -/
private theorem integral_centered (hρ : Integrable ρ) (h1 : ∫ z, ρ z = 1)
    (hG : Integrable fun z => G z * ρ z) :
    Integrable (fun z => (G z - ∫ y, G y * ρ y) * ρ z) ∧
      ∫ z, (G z - ∫ y, G y * ρ y) * ρ z = 0 := by
  simp only [sub_mul]
  refine ⟨hG.sub (hρ.const_mul _), ?_⟩
  rw [integral_sub hG (hρ.const_mul _), integral_const_mul, h1]
  simp

/-- The tail integral through the lower half-line. -/
private theorem tail_eq_neg (hρ : Integrable ρ) (h1 : ∫ z, ρ z = 1)
    (hG : Integrable fun z => G z * ρ z) (u : ℝ) :
    S(G, ρ; u) = -∫ z in Iic u, (G z - ∫ y, G y * ρ y) * ρ z := by
  obtain ⟨hi, h0⟩ := integral_centered hρ h1 hG
  have := integral_add_compl (measurableSet_Iic (a := u)) hi
  rw [h0, compl_Iic] at this
  linarith

private theorem hasDerivAt_tail (hρ : Integrable ρ) (h1 : ∫ z, ρ z = 1) (hρc : Continuous ρ)
    (hG : Integrable fun z => G z * ρ z) (hGc : Continuous G) (u : ℝ) :
    HasDerivAt (fun u => S(G, ρ; u)) (-((G u - ∫ y, G y * ρ y) * ρ u)) u :=
  (integral_centered hρ h1 hG).1.integrableOn.hasDerivAt_integral_Ioi (a := u - 1)
    (by fun_prop) (by linarith)

private theorem tendsto_tail (hρ : Integrable ρ) (h1 : ∫ z, ρ z = 1)
    (hG : Integrable fun z => G z * ρ z) :
    Tendsto (fun u => S(G, ρ; u)) atTop (𝓝 0) ∧ Tendsto (fun u => S(G, ρ; u)) atBot (𝓝 0) := by
  refine ⟨tendsto_integral_Ioi_zero tendsto_id, ?_⟩
  simp only [tail_eq_neg hρ h1 hG]
  simpa using (tendsto_integral_Iic_zero (μ := volume)
    (f := fun z => (G z - ∫ y, G y * ρ y) * ρ z) tendsto_id).neg

/-- The tail integral of a nondecreasing function is nonnegative. -/
private theorem tail_nonneg (hρ : Integrable ρ) (h1 : ∫ z, ρ z = 1) (h0 : ∀ z, 0 ≤ ρ z)
    (hG : Integrable fun z => G z * ρ z) (hGm : Monotone G) (u : ℝ) : 0 ≤ S(G, ρ; u) := by
  rcases le_total (∫ y, G y * ρ y) (G u) with h | h
  · exact setIntegral_nonneg measurableSet_Ioi fun z hz =>
      mul_nonneg (sub_nonneg.2 (h.trans (hGm (le_of_lt hz)))) (h0 z)
  · rw [tail_eq_neg hρ h1 hG, Left.nonneg_neg_iff]
    exact setIntegral_nonpos measurableSet_Iic fun z hz =>
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ((hGm hz).trans h)) (h0 z)

/-- The tail integral is linear. -/
private theorem tail_sub (hρ : Integrable ρ) (h1 : ∫ z, ρ z = 1)
    (hG : Integrable fun z => G z * ρ z) (hH : Integrable fun z => H z * ρ z) (l : ℝ) (u : ℝ) :
    S(fun z => l * G z - H z, ρ; u) = l * S(G, ρ; u) - S(H, ρ; u) := by
  have hl : ∫ z, (l * G z - H z) * ρ z = l * (∫ z, G z * ρ z) - ∫ z, H z * ρ z := by
    simp only [sub_mul, mul_assoc]
    rw [integral_sub (hG.const_mul l) hH, integral_const_mul]
  have e (z : ℝ) : (l * G z - H z - (l * (∫ z, G z * ρ z) - ∫ z, H z * ρ z)) * ρ z =
      l * ((G z - ∫ z, G z * ρ z) * ρ z) - (H z - ∫ z, H z * ρ z) * ρ z := by ring
  simp only [hl, e]
  rw [integral_sub ((integral_centered hρ h1 hG).1.integrableOn.const_mul l)
    (integral_centered hρ h1 hH).1.integrableOn, integral_const_mul]

/-- A tail integral of a function with the derivative bounded by `L`. -/
private theorem abs_tail_le (hρ : Integrable ρ) (h1 : ∫ z, ρ z = 1) (h0 : ∀ z, 0 ≤ ρ z)
    (hz : Integrable fun z => z * ρ z) (hG : Integrable fun z => G z * ρ z)
    (hd : ∀ z, HasDerivAt G (f z) z) (hL : ∀ z, |f z| ≤ L) (u : ℝ) :
    |S(G, ρ; u)| ≤ L * S(fun z => z, ρ; u) := by
  have hi (l : ℝ) {H : ℝ → ℝ} (hH : Integrable fun z => H z * ρ z) :
      Integrable fun z => (l * z - H z) * ρ z := by
    simp only [sub_mul, mul_assoc]
    exact (hz.const_mul l).sub hH
  have hm (σ : ℝ) (hσ : |σ| = 1) : Monotone fun z => L * z - σ * G z := by
    have h (z : ℝ) := ((hasDerivAt_id z).const_mul L).sub ((hd z).const_mul σ)
    refine monotone_of_hasDerivAt_nonneg h fun z => ?_
    simp only [mul_one, Pi.zero_apply, sub_nonneg]
    exact (le_abs_self _).trans (by rw [abs_mul, hσ, one_mul]; exact hL z)
  have hσ (σ : ℝ) : Integrable fun z => σ * G z * ρ z := by
    simpa only [mul_assoc] using hG.const_mul σ
  have key (σ : ℝ) (h : |σ| = 1) := tail_nonneg hρ h1 h0 (hi L (hσ σ)) (hm σ h) u
  have e (σ : ℝ) : S(fun z => σ * G z, ρ; u) = σ * S(G, ρ; u) := by
    have := tail_sub (H := fun _ => 0) hρ h1 hG (by simp) σ u
    simpa only [sub_zero, zero_mul, integral_zero, sub_self] using this
  have k1 := key 1 (by simp)
  have k2 := key (-1) (by simp)
  rw [tail_sub hρ h1 hz (hσ _), e] at k1 k2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The tail integral of the identity is integrable** if the second moment is finite. -/
private theorem integrable_tail_id (hρ : Integrable ρ) (h1 : ∫ z, ρ z = 1) (h0 : ∀ z, 0 ≤ ρ z)
    (hρc : Continuous ρ) (hz : Integrable fun z => z * ρ z)
    (hz2 : Integrable fun z => z ^ 2 * ρ z) : Integrable fun u => S(fun z => z, ρ; u) := by
  set E := ∫ y, y * ρ y
  let q : ℝ → ℝ := fun z => (z - E) ^ 2 * ρ z
  have hq : Integrable q := by
    refine ((hz2.sub (hz.const_mul (2 * E))).add (hρ.const_mul (E ^ 2))).congr
      (.of_forall fun z => ?_)
    simp only [q, Pi.add_apply, Pi.sub_apply]; ring
  have hq0 (z : ℝ) : 0 ≤ q z := mul_nonneg (sq_nonneg _) (h0 z)
  have hS (u : ℝ) := hasDerivAt_tail hρ h1 hρc hz continuous_id u
  have hS0 (u : ℝ) := tail_nonneg hρ h1 h0 hz monotone_id u
  have hSc : Continuous fun u => S(fun z => z, ρ; u) :=
    continuous_iff_continuousAt.2 fun u => (hS u).continuousAt
  -- an antiderivative
  let P : ℝ → ℝ := fun u => (u - E) * S(fun z => z, ρ; u) - ∫ z in Ioi u, q z
  have hP (u : ℝ) : HasDerivAt P S(fun z => z, ρ; u) u := by
    have h2 := (hq.integrableOn (s := Ioi (u - 1))).hasDerivAt_integral_Ioi (t := u)
      (by fun_prop) (by linarith)
    refine ((((hasDerivAt_id u).sub_const E).mul (hS u)).sub h2).congr_deriv ?_
    simp only [q, id]
    ring
  have hmul (u : ℝ) := (integral_centered hρ h1 hz).1.const_mul (u - E)
  have hup (u : ℝ) (hu : E ≤ u) : P u ≤ 0 := by
    simp only [P]
    rw [← integral_const_mul, sub_nonpos]
    refine setIntegral_mono_on (hmul u).integrableOn hq.integrableOn measurableSet_Ioi
      fun z hz => ?_
    have hz' : u < z := hz
    simp only [q]
    rw [← mul_assoc, sq]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (h0 z)
  have hlo (u : ℝ) (hu : u ≤ E) : -∫ z, q z ≤ P u := by
    have h3 := integral_add_compl (measurableSet_Iic (a := u)) hq
    rw [compl_Iic] at h3
    simp only [P]
    rw [tail_eq_neg hρ h1 hz, mul_neg, ← integral_const_mul]
    have : ∫ z in Iic u, (u - E) * ((z - E) * ρ z) ≤ ∫ z in Iic u, q z := by
      refine setIntegral_mono_on (hmul u).integrableOn hq.integrableOn measurableSet_Iic
        fun z hz => ?_
      have hz' : z ≤ u := hz
      simp only [q]
      rw [← mul_assoc, sq]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (h0 z)
    linarith
  refine integrable_of_intervalIntegral_norm_bounded (∫ z, q z) (a := fun n : ℝ => -n)
    (b := fun n => n) (l := atTop) (fun n => (hSc.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    tendsto_neg_atTop_atBot tendsto_id ?_
  filter_upwards [eventually_ge_atTop |E|] with n hn
  rw [intervalIntegral.integral_congr fun x _ => Real.norm_of_nonneg (hS0 x),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hP x)
    (hSc.intervalIntegrable _ _)]
  linarith [hup n ((le_abs_self E).trans hn), hlo (-n) (by linarith [neg_abs_le E])]

/-- **Integration by parts:** the covariance of `F` and `H` as an integral of `F'`. -/
private theorem integral_deriv_mul_tail (hρ : Integrable ρ) (h1 : ∫ z, ρ z = 1)
    (hρc : Continuous ρ) (hF : ∀ z, HasDerivAt F (f z) z) (hC : ∀ z, |F z| ≤ C) (hHc : Continuous H)
    (hH : Integrable fun z => H z * ρ z)
    (hi : Integrable fun u => f u * S(H, ρ; u)) :
    ∫ u, f u * S(H, ρ; u) =
      (∫ z, F z * H z * ρ z) - (∫ z, F z * ρ z) * ∫ z, H z * ρ z := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun z => (hF z).continuousAt
  have hb {G : ℝ → ℝ} (hG : Integrable G) : Integrable fun z => F z * G z :=
    hG.bdd_mul hFc.aestronglyMeasurable (.of_forall hC)
  have h2 (u : ℝ) := (hF u).mul (hasDerivAt_tail hρ h1 hρc hH hHc u)
  have h3 := hb (integral_centered hρ h1 hH).1
  obtain ⟨ht, hb'⟩ := tendsto_tail hρ h1 hH
  have h4 := integral_of_hasDerivAt_of_tendsto (f' := fun u => f u * S(H, ρ; u) -
      F u * ((H u - ∫ y, H y * ρ y) * ρ u)) (fun u => (h2 u).congr_deriv (by ring))
    (hi.sub h3) (bdd_le_mul_tendsto_zero' C (.of_forall hC) hb')
    (bdd_le_mul_tendsto_zero' C (.of_forall hC) ht)
  have e (z : ℝ) : F z * ((H z - ∫ y, H y * ρ y) * ρ z) =
      F z * (H z * ρ z) - (∫ y, H y * ρ y) * (F z * ρ z) := by ring
  rw [integral_sub hi h3, sub_self, sub_eq_zero] at h4
  simp only [h4, e, mul_assoc]
  rw [integral_sub (hb hH) ((hb hρ).const_mul _), integral_const_mul, mul_comm (∫ y, H y * ρ y)]

/-- **The density in terms of tail integrals.** If `ρ' = (t m - κ z + c) ρ`, then
`ρ + t S(m) = κ S(z)`, and `c = κ 𝔼 z - t 𝔼 m`. -/
private theorem density_add_tail (hρ : Integrable ρ) (h1 : ∫ z, ρ z = 1)
    (hd : ∀ z, HasDerivAt ρ ((t * m z - κ * z + c) * ρ z) z) (hz : Integrable fun z => z * ρ z)
    (hm : Integrable fun z => m z * ρ z) :
    c = κ * (∫ y, y * ρ y) - t * (∫ y, m y * ρ y) ∧
      ∀ u, ρ u + t * S(m, ρ; u) = κ * S(fun z => z, ρ; u) := by
  obtain ⟨m1, m0⟩ := integral_centered hρ h1 hm
  obtain ⟨z1, z0⟩ := integral_centered hρ h1 hz
  set c' := t * (∫ y, m y * ρ y) - κ * (∫ y, y * ρ y) + c
  have e (z : ℝ) : (t * m z - κ * z + c) * ρ z = t * ((m z - ∫ y, m y * ρ y) * ρ z) -
      κ * ((z - ∫ y, y * ρ y) * ρ z) + c' * ρ z := by
    simp only [c']; ring
  have i1 : Integrable fun z => t * ((m z - ∫ y, m y * ρ y) * ρ z) -
      κ * ((z - ∫ y, y * ρ y) * ρ z) := (m1.const_mul t).sub (z1.const_mul κ)
  have i2 : Integrable fun z => (t * m z - κ * z + c) * ρ z := by
    simp only [e]
    exact i1.add (hρ.const_mul c')
  have t1 := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (fun x _ => hd x)
    i2.integrableOn hρ.integrableOn
  have t2 := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0) (fun x _ => hd x)
    i2.integrableOn hρ.integrableOn
  have h2 := integral_of_hasDerivAt_of_tendsto hd i2 t2 t1
  simp only [e] at h2
  rw [integral_add i1 (hρ.const_mul c'), integral_sub (m1.const_mul t) (z1.const_mul κ)] at h2
  simp only [integral_const_mul, m0, z0, h1, mul_zero, sub_zero, zero_add, mul_one] at h2
  refine ⟨by simp only [c'] at h2; linarith, fun u => ?_⟩
  have h3 := integral_Ioi_of_hasDerivAt_of_tendsto' (a := u) (fun x _ => hd x) i2.integrableOn t1
  simp only [e, h2, zero_mul, add_zero] at h3
  rw [integral_sub (m1.const_mul t).integrableOn (z1.const_mul κ).integrableOn, integral_const_mul,
    integral_const_mul] at h3
  linarith

/-- **The inequality behind the monotonicity.** If `G` has its maximum at `u`, then
`(u - 𝔼 z) S(G) ≤ (G u - 𝔼 G) S(z)` at `u`. -/
private theorem mul_tail_le_of_forall_le (hρ : Integrable ρ) (h1 : ∫ z, ρ z = 1)
    (h0 : ∀ z, 0 ≤ ρ z) (hz : Integrable fun z => z * ρ z) (hG : Integrable fun z => G z * ρ z)
    (hu : ∀ z, G z ≤ G u) :
    (u - ∫ y, y * ρ y) * S(G, ρ; u) ≤ (G u - ∫ y, G y * ρ y) * S(fun z => z, ρ; u) := by
  set E := ∫ y, y * ρ y
  set e := ∫ y, G y * ρ y
  -- `g = G u - G`
  have hg : Integrable fun z => (G u - G z) * ρ z := by
    simp only [sub_mul]; exact (hρ.const_mul _).sub hG
  have hg0 (z : ℝ) : 0 ≤ (G u - G z) * ρ z := mul_nonneg (sub_nonneg.2 (hu z)) (h0 z)
  have hgE : ∫ z, (G u - G z) * ρ z = G u - e := by
    simp only [sub_mul]
    rw [integral_sub (hρ.const_mul _) hG, integral_const_mul, h1, mul_one]
  have hv : Integrable fun z => (z - u) * ρ z := by
    simp only [sub_mul]; exact hz.sub (hρ.const_mul u)
  have hvE : ∫ z, (z - u) * ρ z = E - u := by
    simp only [sub_mul]
    rw [integral_sub hz (hρ.const_mul u), integral_const_mul, h1, mul_one]
  have a1 : S(G, ρ; u) = (G u - e) * (∫ z in Ioi u, ρ z) - ∫ z in Ioi u, (G u - G z) * ρ z := by
    rw [← integral_const_mul, ← integral_sub (hρ.const_mul _).integrableOn hg.integrableOn]
    exact integral_congr_ae (.of_forall fun z => by ring)
  have a2 : S(fun z => z, ρ; u) = (∫ z in Ioi u, (z - u) * ρ z) + (u - E) * ∫ z in Ioi u, ρ z := by
    rw [← integral_const_mul, ← integral_add hv.integrableOn (hρ.const_mul _).integrableOn]
    exact integral_congr_ae (.of_forall fun z => by ring)
  have b1 : 0 ≤ ∫ z in Ioi u, (G u - G z) * ρ z := integral_nonneg hg0
  have b2 : ∫ z in Ioi u, (G u - G z) * ρ z ≤ G u - e :=
    hgE ▸ setIntegral_le_integral hg (.of_forall hg0)
  have b3 : 0 ≤ ∫ z in Ioi u, (z - u) * ρ z := setIntegral_nonneg measurableSet_Ioi
    fun z hz => mul_nonneg (sub_nonneg.2 (le_of_lt hz)) (h0 z)
  have b4 : E - u ≤ ∫ z in Ioi u, (z - u) * ρ z := by
    have h3 := integral_add_compl (measurableSet_Iic (a := u)) hv
    rw [compl_Iic, hvE] at h3
    have : ∫ z in Iic u, (z - u) * ρ z ≤ 0 := setIntegral_nonpos measurableSet_Iic
      fun z hz => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hz) (h0 z)
    linarith
  rw [a1, a2]
  rcases le_total E u with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 h) b1, mul_nonneg (b1.trans b2) b3]
  · nlinarith [mul_le_mul b2 b4 (sub_nonneg.2 h) (b1.trans b2)]

/-- The function `b u * m - H` has its maximum at `u`, if `H' = b m'` and `b` is nondecreasing. -/
private theorem const_mul_sub_le (hmd : ∀ z, HasDerivAt m (w z) z) (hw : ∀ z, 0 ≤ w z)
    (hHd : ∀ z, HasDerivAt H (b z * w z) z) (hb : Monotone b) (u z : ℝ) :
    b u * m z - H z ≤ b u * m u - H u := by
  have hG (z : ℝ) : HasDerivAt (fun z => b u * m z - H z) ((b u - b z) * w z) z :=
    (((hmd z).const_mul (b u)).sub (hHd z)).congr_deriv (by ring)
  have hc : Continuous fun z => b u * m z - H z :=
    continuous_iff_continuousAt.2 fun z => (hG z).continuousAt
  rcases le_total z u with h | h
  · refine monotoneOn_of_deriv_nonneg (convex_Iic u) hc.continuousOn
      (fun x _ => (hG x).differentiableAt.differentiableWithinAt) (fun x hx => ?_) h
        (mem_Iic.2 le_rfl) h
    rw [(hG x).deriv]
    exact mul_nonneg (sub_nonneg.2 (hb (interior_subset hx))) (hw x)
  · refine antitoneOn_of_deriv_nonpos (convex_Ici u) hc.continuousOn
      (fun x _ => (hG x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
        (mem_Ici.2 le_rfl) h h
    rw [(hG x).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hb (interior_subset hx))) (hw x)

/-- **The ratio is nondecreasing.** Let `H' = b m'` with a continuous nondecreasing function `b`.
Then `(ρ b + t S(H)) / S(z)` is nondecreasing. -/
private theorem monotone_ratio (hρ : Integrable ρ) (h1 : ∫ z, ρ z = 1) (h0 : ∀ z, 0 < ρ z)
    (hd : ∀ z, HasDerivAt ρ ((t * m z - κ * z + c) * ρ z) z) (ht : 0 ≤ t)
    (hz : Integrable fun z => z * ρ z) (hm : Integrable fun z => m z * ρ z)
    (hH : Integrable fun z => H z * ρ z) (hmd : ∀ z, HasDerivAt m (w z) z) (hw : ∀ z, 0 ≤ w z)
    (hHd : ∀ z, HasDerivAt H (b z * w z) z) (hb : Monotone b) (hbc : Continuous b)
    (hS : ∀ u, 0 < S(fun z => z, ρ; u)) :
    Monotone fun u => (ρ u * b u + t * S(H, ρ; u)) / S(fun z => z, ρ; u) := by
  have hρc : Continuous ρ := continuous_iff_continuousAt.2 fun u => (hd u).continuousAt
  have hHc : Continuous H := continuous_iff_continuousAt.2 fun u => (hHd u).continuousAt
  have dH (u : ℝ) := hasDerivAt_tail hρ h1 hρc hH hHc u
  have dz (u : ℝ) := hasDerivAt_tail hρ h1 hρc hz continuous_id u
  have cH : Continuous fun u => S(H, ρ; u) :=
    continuous_iff_continuousAt.2 fun u => (dH u).continuousAt
  have cz : Continuous fun u => S(fun z => z, ρ; u) :=
    continuous_iff_continuousAt.2 fun u => (dz u).continuousAt
  obtain ⟨hc, hN⟩ := density_add_tail hρ h1 hd hz hm
  refine monotone_of_forall_exists_hasDerivAt_le
    (((hρc.mul hbc).add (cH.const_mul t)).div cz fun u => (hS u).ne') fun x => ?_
  refine ⟨fun u => (ρ u * b x + t * S(H, ρ; u)) / S(fun z => z, ρ; u), _, rfl, fun z hxz => ?_,
    (((hd x).mul_const (b x)).add ((dH x).const_mul t)).div (dz x) (hS x).ne',
    div_nonneg ?_ (sq_nonneg _)⟩
  · exact div_le_div_of_nonneg_right (add_le_add_left
      (mul_le_mul_of_nonneg_left (hb hxz.le) (h0 z).le) _) (hS z).le
  have hG : Integrable fun z => (b x * m z - H z) * ρ z := by
    simp only [sub_mul, mul_assoc]; exact (hm.const_mul _).sub hH
  have hGe : ∫ z, (b x * m z - H z) * ρ z = b x * (∫ z, m z * ρ z) - ∫ z, H z * ρ z := by
    simp only [sub_mul, mul_assoc]
    rw [integral_sub (hm.const_mul _) hH, integral_const_mul]
  have key := mul_tail_le_of_forall_le hρ h1 (fun z => (h0 z).le) hz hG
    (const_mul_sub_le hmd hw hHd hb x)
  rw [tail_sub hρ h1 hm hH, hGe] at key
  have hNx := hN x
  have h2 := mul_nonneg (mul_nonneg ht (h0 x).le) (sub_nonneg.2 key)
  refine h2.trans_eq ?_
  simp only [Pi.add_apply]
  rw [hc]
  linear_combination (-(x - ∫ y, y * ρ y) * b x * ρ x) * hNx

/-- **The bilinear form as an integral** of `F'` against `ρ b + t S(H)`. -/
private theorem integral_mul_density_add_tail (hρ : Integrable ρ) (h1 : ∫ z, ρ z = 1)
    (h0 : ∀ z, 0 ≤ ρ z) (hρc : Continuous ρ) (hz : Integrable fun z => z * ρ z)
    (hz2 : Integrable fun z => z ^ 2 * ρ z) (hFd : ∀ z, HasDerivAt F (f z) z)
    (hFC : ∀ z, |F z| ≤ C) (hFL : ∀ z, |f z| ≤ L) (hHd : ∀ z, HasDerivAt H (b z * w z) z)
    (hHC : ∀ z, |H z| ≤ C) (hHL : ∀ z, |b z * w z| ≤ L)
    (hfb : Integrable fun z => f z * b z * ρ z) (t : ℝ) :
    Integrable (fun u => f u * (ρ u * b u + t * S(H, ρ; u))) ∧
      ∫ u, f u * (ρ u * b u + t * S(H, ρ; u)) = (∫ z, f z * b z * ρ z) +
        t * ((∫ z, F z * H z * ρ z) - (∫ z, F z * ρ z) * ∫ z, H z * ρ z) := by
  have hHc : Continuous H := continuous_iff_continuousAt.2 fun u => (hHd u).continuousAt
  have hH : Integrable fun z => H z * ρ z :=
    hρ.bdd_mul hHc.aestronglyMeasurable (.of_forall hHC)
  have hfm : Measurable f := by
    rw [show f = deriv F from funext fun z => (hFd z).deriv.symm]
    exact measurable_deriv F
  have hS : Integrable fun u => S(H, ρ; u) :=
    ((integrable_tail_id hρ h1 h0 hρc hz hz2).const_mul L).mono'
      (continuous_iff_continuousAt.2 fun u =>
        (hasDerivAt_tail hρ h1 hρc hH hHc u).continuousAt).aestronglyMeasurable
      (.of_forall fun u => abs_tail_le hρ h1 h0 hz hH hHd hHL u)
  have hfS : Integrable fun u => f u * S(H, ρ; u) :=
    hS.bdd_mul hfm.aestronglyMeasurable (.of_forall hFL)
  have e (u : ℝ) : f u * (ρ u * b u + t * S(H, ρ; u)) =
      f u * b u * ρ u + t * (f u * S(H, ρ; u)) := by ring
  simp only [e]
  refine ⟨hfb.add (hfS.const_mul t), ?_⟩
  rw [integral_add hfb (hfS.const_mul t), integral_const_mul,
    integral_deriv_mul_tail hρ h1 hρc hFd hFC hHc hH hfS]

/-- The tail integral of the identity is positive. -/
private theorem tail_id_pos (hρ : Integrable ρ) (h1 : ∫ z, ρ z = 1) (h0 : ∀ z, 0 < ρ z)
    (ht : 0 ≤ t) (hκ : 0 < κ) (hm : Integrable fun z => m z * ρ z) (hmm : Monotone m)
    (hN : ρ u + t * S(m, ρ; u) = κ * S(fun z => z, ρ; u)) : 0 < S(fun z => z, ρ; u) := by
  refine pos_of_mul_pos_right ?_ hκ.le
  rw [← hN]
  exact add_pos_of_pos_of_nonneg (h0 u)
    (mul_nonneg ht (tail_nonneg hρ h1 (fun z => (h0 z).le) hm hmm u))

/-- Chebyshev's inequality for `a` and `n / N` with the weight `w N`. -/
private theorem integral_mul_integral_le_of_monotone_div {n N : ℝ → ℝ} (ha : Monotone a)
    (hr : Monotone fun u => n u / N u) (hw : ∀ u, 0 ≤ w u) (hN : ∀ u, 0 < N u)
    (i1 : Integrable fun u => w u * N u) (i2 : Integrable fun u => a u * w u * N u)
    (i3 : Integrable fun u => w u * n u) (i4 : Integrable fun u => a u * w u * n u) :
    (∫ u, a u * w u * N u) * ∫ u, w u * n u ≤ (∫ u, w u * N u) * ∫ u, a u * w u * n u := by
  have e1 (u : ℝ) : w u * N u * a u = a u * w u * N u := by ring
  have e2 (u : ℝ) : w u * N u * (n u / N u) = w u * n u := by
    rw [mul_assoc, mul_div_cancel₀ _ (hN u).ne']
  have e3 (u : ℝ) : w u * N u * (a u * (n u / N u)) = a u * w u * n u := by
    rw [mul_left_comm, e2, mul_assoc]
  have key := integral_mul_mul_integral_mul_le_integral_mul_integral_mul_mul (μ := volume)
    (p := fun u => w u * N u) (a := a) (b := fun u => n u / N u)
    (fun u => mul_nonneg (hw u) (hN u).le) i1 (by simpa only [e1] using i2)
    (by simpa only [e2] using i3) (by simpa only [e3] using i4) fun x y => ?_
  · simpa only [e1, e2, e3] using key
  rcases le_total x y with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (ha h)) (sub_nonpos.2 (hr h))
  · exact mul_nonneg (sub_nonneg.2 (ha h)) (sub_nonneg.2 (hr h))

/-- **The association inequality for a density `ρ` with `ρ' = (t m - κ z + c) ρ`,** where `0 ≤ t`,
`0 < κ` and `m' = w > 0`. Let `F' = a w` and `H' = b w` with nondecreasing functions `a` and `b`, so
that `F` and `H` are convex functions of `m`. For the bilinear form
`Q(F, H) = 𝔼 (F' H' / m') + t Cov(F, H)` we have `Q(F, m) Q(m, H) ≤ Q(m, m) Q(F, H)`. -/
theorem integral_add_covariance_mul_le (hρ : Integrable ρ) (h1 : ∫ z, ρ z = 1)
    (h0 : ∀ z, 0 < ρ z) (hd : ∀ z, HasDerivAt ρ ((t * m z - κ * z + c) * ρ z) z) (ht : 0 ≤ t)
    (hκ : 0 < κ) (hz2 : Integrable fun z => z ^ 2 * ρ z)
    (hmd : ∀ z, HasDerivAt m (w z) z) (hw : ∀ z, 0 < w z)
    (hFd : ∀ z, HasDerivAt F (a z * w z) z) (hHd : ∀ z, HasDerivAt H (b z * w z) z)
    (ha : Monotone a) (hb : Monotone b) (hbc : Continuous b)
    (hmC : ∀ z, |m z| ≤ C) (hFC : ∀ z, |F z| ≤ C) (hHC : ∀ z, |H z| ≤ C)
    (hwL : ∀ z, |w z| ≤ L) (hFL : ∀ z, |a z * w z| ≤ L) (hHL : ∀ z, |b z * w z| ≤ L)
    (hab : Integrable fun z => a z * w z * b z * ρ z) :
    ((∫ z, a z * w z * ρ z) + t * ((∫ z, F z * m z * ρ z) - (∫ z, F z * ρ z) * ∫ z, m z * ρ z)) *
        ((∫ z, b z * w z * ρ z) +
          t * ((∫ z, m z * H z * ρ z) - (∫ z, m z * ρ z) * ∫ z, H z * ρ z)) ≤
      ((∫ z, w z * ρ z) + t * ((∫ z, m z * m z * ρ z) - (∫ z, m z * ρ z) * ∫ z, m z * ρ z)) *
        ((∫ z, a z * w z * b z * ρ z) +
          t * ((∫ z, F z * H z * ρ z) - (∫ z, F z * ρ z) * ∫ z, H z * ρ z)) := by
  have hρc : Continuous ρ := continuous_iff_continuousAt.2 fun u => (hd u).continuousAt
  have h0' (z : ℝ) := (h0 z).le
  have hmc : Continuous m := continuous_iff_continuousAt.2 fun u => (hmd u).continuousAt
  have hHc : Continuous H := continuous_iff_continuousAt.2 fun u => (hHd u).continuousAt
  have hz : Integrable fun z => z * ρ z := by
    refine (hz2.add hρ).mono' (by fun_prop) (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (h0 z)]
    simp only [Pi.add_apply]
    nlinarith [h0 z, sq_abs z, sq_nonneg (|z| - 1), abs_nonneg z]
  have hm : Integrable fun z => m z * ρ z := hρ.bdd_mul hmc.aestronglyMeasurable (.of_forall hmC)
  have hH : Integrable fun z => H z * ρ z := hρ.bdd_mul hHc.aestronglyMeasurable (.of_forall hHC)
  have hmm : Monotone m := monotone_of_hasDerivAt_nonneg hmd fun z => (hw z).le
  obtain ⟨-, hN⟩ := density_add_tail hρ h1 hd hz hm
  have hS (u : ℝ) := tail_id_pos hρ h1 h0 ht hκ hm hmm (hN u)
  have hwm : Measurable w := by
    rw [show w = deriv m from funext fun z => (hmd z).deriv.symm]
    exact measurable_deriv m
  have hbd {f : ℝ → ℝ} (hf : ∀ z, |f z * w z| ≤ L) (hfm : Measurable f) :
      Integrable fun z => f z * w z * ρ z :=
    hρ.bdd_mul (hfm.mul hwm).aestronglyMeasurable (.of_forall hf)
  have h1w (z : ℝ) : HasDerivAt m (1 * w z) z := (hmd z).congr_deriv (one_mul _).symm
  have hwL' (z : ℝ) : |1 * w z| ≤ L := by simpa only [one_mul] using hwL z
  -- the four values of the bilinear form
  have q1 := integral_mul_density_add_tail (b := fun _ => 1) hρ h1 h0' hρc hz hz2 hFd hFC hFL h1w
    hmC hwL' (by simpa only [mul_one] using hbd hFL ha.measurable) t
  have q2 := integral_mul_density_add_tail hρ h1 h0' hρc hz hz2 hmd hmC hwL hHd hHC hHL
    (by simpa only [mul_comm (w _)] using hbd hHL hb.measurable) t
  have q3 := integral_mul_density_add_tail (b := fun _ => 1) hρ h1 h0' hρc hz hz2 hmd hmC hwL h1w
    hmC hwL' (by simpa only [mul_one, one_mul] using hbd hwL' measurable_const) t
  have q4 := integral_mul_density_add_tail hρ h1 h0' hρc hz hz2 hFd hFC hFL hHd hHC hHL
    hab t
  simp only [mul_one, hN] at q1 q3
  simp only [mul_comm (w _) (b _)] at q2
  rw [← q1.2, ← q2.2, ← q3.2, ← q4.2]
  refine integral_mul_integral_le_of_monotone_div ha ?_ (fun z => (hw z).le)
    (fun u => mul_pos hκ (hS u)) q3.1 q1.1 q2.1 q4.1
  have hr := (monotone_ratio hρ h1 h0 hd ht hz hm hH hmd (fun z => (hw z).le) hHd hb hbc
    hS).div_const hκ.le
  simpa only [div_div, mul_comm _ κ] using hr

end MeasureTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.GraphicalModel.PottsFerromagnet
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.Variance

/-!
# The free entropy of the ferromagnetic Potts ansatz and its first order transition

Krzakala–Zdeborová, Section 6.5.  On a `d`-regular graph the ansatz `χ_{s₀} = a`,
`χ_s = (1 - a)/(q - 1)` has the Bethe free entropy per vertex `Potts.ferromagnetFreeEntropy`
(6.12), and its derivative in `a` is a multiple of `RHS(a) - a`, where `RHS(a) = a` is the belief
propagation equation (6.11).  For `q ≥ 3` this shows that a ferromagnetic fixed point with a larger
free entropy than the paramagnet exists already at the stability threshold `β_stab` of the latter,
and on a neighbourhood of it: the transition is of first order.

## Main results

* `Potts.ferromagnetFreeEntropy`: the free entropy (6.12) as a function of `a`, `θ = 1 - exp (-β)`;
* `Potts.hasDerivAt_ferromagnetFreeEntropy`: its derivative;
* `Potts.eventually_exists_fixedPt_ferromagnetFreeEntropy_lt`: the first order transition.
-/

@[expose] public section

open Set Filter Real
open scoped Topology

namespace Potts

/-- **The Bethe free entropy per vertex of the ferromagnetic ansatz** (6.12) on a `d`-regular
graph, `q` colors, `θ = 1 - exp (-β)`. -/
noncomputable def ferromagnetFreeEntropy (q θ : ℝ) (d : ℕ) (a : ℝ) : ℝ :=
  log ((1 - θ * a) ^ d + (q - 1) * (1 - θ * ((1 - a) / (q - 1))) ^ d) -
    d / 2 * log (1 - θ * (a ^ 2 + (1 - a) ^ 2 / (q - 1)))

/-- Unfolding lemma for `Potts.ferromagnetFreeEntropy`. -/
theorem ferromagnetFreeEntropy_def (q θ : ℝ) (d : ℕ) (a : ℝ) :
    ferromagnetFreeEntropy q θ d a =
      log ((1 - θ * a) ^ d + (q - 1) * (1 - θ * ((1 - a) / (q - 1))) ^ d) -
        d / 2 * log (1 - θ * (a ^ 2 + (1 - a) ^ 2 / (q - 1))) :=
  (rfl)

variable {q θ a : ℝ}

private theorem one_sub_mul_pos_of_mem (hθ : θ < 1) (ha : a ∈ Icc (0 : ℝ) 1) : 0 < 1 - θ * a := by
  rcases le_total θ 0 with h | h
  · linarith only [mul_nonpos_of_nonpos_of_nonneg h ha.1]
  · linarith only [mul_le_mul_of_nonneg_left ha.2 h, hθ]

private theorem div_mem_Icc_of_two_le (hq : 2 ≤ q) (ha : a ∈ Icc (0 : ℝ) 1) :
    (1 - a) / (q - 1) ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (sub_nonneg.2 ha.2) (by linarith),
    (div_le_one (by linarith)).2 (by linarith [ha.1])⟩

/-- The quotient rule form of `Φ'(a)` factors through `RHS(a) - a`. -/
private theorem deriv_value_eq (hq : 2 ≤ q) (hθ : θ < 1) (n : ℕ) (ha : a ∈ Icc (0 : ℝ) 1)
    {A B r : ℝ} (hA : A = 1 - θ * a) (hB : B = 1 - θ * ((1 - a) / (q - 1)))
    (hr : r = A ^ n / (A ^ n + (q - 1) * B ^ n)) :
    ((n + 1 : ℕ) * A ^ n * -θ + (q - 1) * ((n + 1 : ℕ) * B ^ n * (θ / (q - 1)))) /
          (A ^ (n + 1) + (q - 1) * B ^ (n + 1)) -
        (n + 1 : ℕ) / 2 * (-θ * (2 * a - 2 * (1 - a) / (q - 1)) / (a * A + (1 - a) * B)) =
      -((n + 1 : ℕ) * θ * (q - θ) * (r - a)) /
        ((q - 1) * (a * A + (1 - a) * B) * (r * A + (1 - r) * B)) := by
  have hq1 : 0 < q - 1 := by linarith
  have hA0 : 0 < A := hA ▸ one_sub_mul_pos_of_mem hθ ha
  have hB0 : 0 < B := hB ▸ one_sub_mul_pos_of_mem hθ (div_mem_Icc_of_two_le hq ha)
  have hC0 : 0 < a * A + (1 - a) * B :=
    (convex_Ioi (0 : ℝ)) hA0 hB0 ha.1 (sub_nonneg.2 ha.2) (add_sub_cancel _ _)
  have hS0 : 0 < A ^ (n + 1) + (q - 1) * B ^ (n + 1) :=
    add_pos (pow_pos hA0 _) (mul_pos hq1 (pow_pos hB0 _))
  have hZ0 : 0 < A ^ n + (q - 1) * B ^ n := add_pos (pow_pos hA0 _) (mul_pos hq1 (pow_pos hB0 _))
  have hD : r * A + (1 - r) * B =
      (A ^ (n + 1) + (q - 1) * B ^ (n + 1)) / (A ^ n + (q - 1) * B ^ n) := by
    rw [hr, pow_succ, pow_succ]
    field_simp
    ring
  have hD0 : 0 < r * A + (1 - r) * B := hD ▸ div_pos hS0 hZ0
  have hkey : (q * r - 1) * (a * A + (1 - a) * B) - (q * a - 1) * (r * A + (1 - r) * B) =
      (r - a) * (q - θ) := by
    have hqθ : q - θ = A + (q - 1) * B := by
      rw [hA, hB]
      field_simp
      ring
    rw [hqθ]
    ring
  have hfirst : (A ^ n - B ^ n) / (A ^ (n + 1) + (q - 1) * B ^ (n + 1)) =
      (q * r - 1) / ((q - 1) * (r * A + (1 - r) * B)) := by
    rw [hD, hr]
    field_simp
    ring
  calc ((n + 1 : ℕ) * A ^ n * -θ + (q - 1) * ((n + 1 : ℕ) * B ^ n * (θ / (q - 1)))) /
          (A ^ (n + 1) + (q - 1) * B ^ (n + 1)) -
        (n + 1 : ℕ) / 2 * (-θ * (2 * a - 2 * (1 - a) / (q - 1)) / (a * A + (1 - a) * B))
      = -((n + 1 : ℕ) * θ) *
            ((A ^ n - B ^ n) / (A ^ (n + 1) + (q - 1) * B ^ (n + 1))) +
          (n + 1 : ℕ) * θ * (q * a - 1) / ((q - 1) * (a * A + (1 - a) * B)) := by
        have := hq1.ne'
        field_simp
        ring
    _ = -((n + 1 : ℕ) * θ * ((r - a) * (q - θ))) /
          ((q - 1) * (a * A + (1 - a) * B) * (r * A + (1 - r) * B)) := by
        have hq1' := hq1.ne'
        have hC1 := hC0.ne'
        have hD1 := hD0.ne'
        rw [hfirst, ← hkey]
        generalize a * A + (1 - a) * B = C at hC1 ⊢
        generalize r * A + (1 - r) * B = D at hD1 ⊢
        field_simp
        ring
    _ = _ := by ring

/-- **The derivative of the free entropy of the ansatz** is a multiple of `RHS(a) - a`: with
`A = 1 - θ a`, `B = 1 - θ (1 - a)/(q - 1)`, `r = A^n / (A^n + (q - 1) B^n)` and `d = n + 1`,
`Φ'(a) = -d θ (q - θ) (r - a) / ((q - 1) (a A + (1 - a) B) (r A + (1 - r) B))`.  For a
ferromagnet, `θ < 0`, `Φ` increases exactly where `a < r`, so the stable fixed points are its local
maxima. -/
theorem hasDerivAt_ferromagnetFreeEntropy (hq : 2 ≤ q) (hθ : θ < 1) (n : ℕ)
    (ha : a ∈ Icc (0 : ℝ) 1) {A B r : ℝ} (hA : A = 1 - θ * a)
    (hB : B = 1 - θ * ((1 - a) / (q - 1))) (hr : r = A ^ n / (A ^ n + (q - 1) * B ^ n)) :
    HasDerivAt (ferromagnetFreeEntropy q θ (n + 1))
      (-((n + 1 : ℕ) * θ * (q - θ) * (r - a)) /
        ((q - 1) * (a * A + (1 - a) * B) * (r * A + (1 - r) * B))) a := by
  have hq1 : 0 < q - 1 := by linarith
  have hA0 : 0 < A := hA ▸ one_sub_mul_pos_of_mem hθ ha
  have hB0 : 0 < B := hB ▸ one_sub_mul_pos_of_mem hθ (div_mem_Icc_of_two_le hq ha)
  have hC : 1 - θ * (a ^ 2 + (1 - a) ^ 2 / (q - 1)) = a * A + (1 - a) * B := by
    rw [hA, hB]
    field_simp
    ring
  have hC0 : 0 < a * A + (1 - a) * B := by
    rcases ha.1.eq_or_lt with h | h
    · simpa [← h] using hB0
    · exact add_pos_of_pos_of_nonneg (mul_pos h hA0) (mul_nonneg (sub_nonneg.2 ha.2) hB0.le)
  have hS0 : 0 < A ^ (n + 1) + (q - 1) * B ^ (n + 1) :=
    add_pos (pow_pos hA0 _) (mul_pos hq1 (pow_pos hB0 _))
  have hZ0 : 0 < A ^ n + (q - 1) * B ^ n := add_pos (pow_pos hA0 _) (mul_pos hq1 (pow_pos hB0 _))
  have hdA : HasDerivAt (fun x => 1 - θ * x) (-θ) a := by
    simpa using ((hasDerivAt_id a).const_mul θ).const_sub 1
  have hdB : HasDerivAt (fun x => 1 - θ * ((1 - x) / (q - 1))) (θ / (q - 1)) a :=
    ((((hasDerivAt_id a).const_sub 1).div_const (q - 1)).const_mul θ).const_sub 1
      |>.congr_deriv (by ring)
  have hdC : HasDerivAt (fun x => 1 - θ * (x ^ 2 + (1 - x) ^ 2 / (q - 1)))
      (-θ * (2 * a - 2 * (1 - a) / (q - 1))) a :=
    (((hasDerivAt_pow 2 a).add ((((hasDerivAt_id a).const_sub 1).pow 2).div_const
      (q - 1))).const_mul θ).const_sub 1 |>.congr_deriv (by
        simp only [id, Nat.cast_ofNat]
        ring)
  have hS : (1 - θ * a) ^ (n + 1) + (q - 1) * (1 - θ * ((1 - a) / (q - 1))) ^ (n + 1) =
      A ^ (n + 1) + (q - 1) * B ^ (n + 1) := by rw [hA, hB]
  have h1 := ((hdA.pow (n + 1)).add ((hdB.pow (n + 1)).const_mul (q - 1))).log
    (show _ ≠ (0 : ℝ) by
      simp only [Pi.add_apply, Pi.pow_apply]
      rw [hS]
      exact hS0.ne')
  have h2 := (hdC.log (by rw [hC]; exact hC0.ne')).const_mul (((n + 1 : ℕ) : ℝ) / 2)
  refine (h1.sub h2).congr_deriv ?_
  simp only [Pi.add_apply, Pi.pow_apply, Nat.add_sub_cancel]
  rw [hS, hC, ← hA, ← hB]
  exact deriv_value_eq hq hθ n ha hA hB hr

/-- `a < RHS(a)` is a comparison of logarithms. -/
private theorem lt_rhs_iff (hq : 2 ≤ q) (hθ : θ < 1) (n : ℕ) (ha : a ∈ Ioo (0 : ℝ) 1) :
    a < (1 - θ * a) ^ n /
        ((1 - θ * a) ^ n + (q - 1) * (1 - θ * ((1 - a) / (q - 1))) ^ n) ↔
      log (q - 1) < n * (log (1 - θ * a) - log (1 - θ * ((1 - a) / (q - 1)))) + log (1 - a) -
        log a := by
  have hq1 : 0 < q - 1 := by linarith
  have ha' : a ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ha
  have hA := one_sub_mul_pos_of_mem hθ ha'
  have hB := one_sub_mul_pos_of_mem hθ (div_mem_Icc_of_two_le hq ha')
  set A := 1 - θ * a
  set B := 1 - θ * ((1 - a) / (q - 1))
  have ha1 : 0 < 1 - a := sub_pos.2 ha.2
  have h : (n : ℝ) * (log A - log B) + log (1 - a) - log a - log (q - 1) =
      log ((1 - a) * A ^ n) - log (a * ((q - 1) * B ^ n)) := by
    simp only [log_mul ha1.ne' (pow_pos hA n).ne', log_mul hq1.ne' (pow_pos hB n).ne', log_pow,
      log_mul ha.1.ne' (mul_pos hq1 (pow_pos hB n)).ne']
    ring
  rw [← sub_pos (b := log (q - 1)), h, sub_pos,
    lt_div_iff₀ (add_pos (pow_pos hA n) (mul_pos hq1 (pow_pos hB n)))]
  refine Iff.trans ?_
    (log_lt_log_iff (mul_pos ha.1 (mul_pos hq1 (pow_pos hB n))) (mul_pos ha1 (pow_pos hA n))).symm
  constructor <;> intro <;> linarith

/-- The derivative in `x` of the logarithmic form of `x < RHS(x)` at `θ = -K`. -/
private theorem hasDerivAt_log_rhs (hq : 2 ≤ q) (n : ℕ) {K x : ℝ} (hK : 0 ≤ K)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun x => n * (log (1 + K * x) - log (1 + K * ((1 - x) / (q - 1)))) + log (1 - x) - log x)
      (n * K * (q + K) / ((q - 1) * ((1 + K * x) * (1 + K * ((1 - x) / (q - 1))))) -
        1 / (x * (1 - x))) x := by
  have hq1 : 0 < q - 1 := by linarith
  have h1x : 0 < 1 - x := sub_pos.2 hx.2
  have hA : 0 < 1 + K * x := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hK hx.1.le)
  have hB : 0 < 1 + K * ((1 - x) / (q - 1)) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hK (div_pos h1x hq1).le)
  have hdA : HasDerivAt (fun x => 1 + K * x) K x := by
    simpa using ((hasDerivAt_id x).const_mul K).const_add 1
  have hdB : HasDerivAt (fun x => 1 + K * ((1 - x) / (q - 1))) (-K / (q - 1)) x :=
    (((((hasDerivAt_id x).const_sub 1).div_const (q - 1)).const_mul K).const_add 1).congr_deriv
      (by ring)
  refine (((((hdA.log hA.ne').sub (hdB.log hB.ne')).const_mul (n : ℝ)).add
    (((hasDerivAt_id x).const_sub 1).log h1x.ne')).sub (hasDerivAt_log hx.1.ne')).congr_deriv ?_
  have hx0 := hx.1.ne'
  have hA' := hA.ne'
  have hq1' := hq1.ne'
  have h1x' := h1x.ne'
  have hB' : q - 1 + K * (1 - x) ≠ 0 := (add_pos_of_pos_of_nonneg hq1 (mul_nonneg hK h1x.le)).ne'
  simp only [id]
  field_simp
  ring

private theorem threshold_bound_lt (hq : 1 < q) (n : ℕ) :
    1 * (q * (n + 1)) + q * ((q - 2) * n) < q * (q * (n + 1)) := by
  have h : q * (q * (n + 1)) - (1 * (q * (n + 1)) + q * ((q - 2) * n)) = q * (q - 1 + n) := by ring
  have h2 : 0 ≤ (n : ℝ) := n.cast_nonneg
  have hq0 : 0 < q := one_pos.trans hq
  have := mul_pos hq0 (show 0 < q - 1 + n by linarith only [hq, h2])
  linarith only [this, h]

/-- At `K = q/(n - 1)` the derivative of the logarithmic form of `x < RHS(x)` is positive strictly
between `1/q` and `1/q + (q - 2) n / (q (n + 1))`: its numerator factors as
`K q (n + 1) (x - 1/q) (e - x)`. -/
private theorem deriv_log_rhs_pos (hq : 2 < q) {n : ℕ} (hn : 2 ≤ n) {K x : ℝ}
    (hK : K = q / (n - 1)) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hxe : x ∈ Ioo q⁻¹ (q⁻¹ + (q - 2) * n / (q * (n + 1)))) :
    0 < n * K * (q + K) / ((q - 1) * ((1 + K * x) * (1 + K * ((1 - x) / (q - 1))))) -
      1 / (x * (1 - x)) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hK0 : 0 < K := hK ▸ div_pos hq0 (sub_pos.2 hn1)
  have h1 : 0 < 1 + K * x := add_pos one_pos (mul_pos hK0 hx.1)
  have h2 : 0 < 1 + K * ((1 - x) / (q - 1)) :=
    add_pos one_pos (mul_pos hK0 (div_pos (sub_pos.2 hx.2) hq1))
  rw [sub_pos, div_lt_div_iff₀ (mul_pos hx.1 (sub_pos.2 hx.2)) (mul_pos hq1 (mul_pos h1 h2))]
  have hfac : n * K * (q + K) * (x * (1 - x)) -
      (q - 1) * ((1 + K * x) * (1 + K * ((1 - x) / (q - 1)))) =
      K * q * (n + 1) * ((x - q⁻¹) * (q⁻¹ + (q - 2) * n / (q * (n + 1)) - x)) := by
    have hq1' := hq1.ne'
    have hq0' := hq0.ne'
    have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn' : (n : ℝ) - 1 ≠ 0 := (sub_pos.2 hn1).ne'
    rw [hK]
    field_simp
    ring
  have := mul_pos (mul_pos (mul_pos hK0 hq0) (show (0 : ℝ) < n + 1 by positivity))
    (mul_pos (sub_pos.2 hxe.1) (sub_pos.2 hxe.2))
  rw [one_mul]
  linarith only [this, hfac]

/-- At the stability threshold `θ = -q/(n - 1)` of the paramagnet, the right hand side of (6.11) is
above the diagonal on an explicit interval to the right of `1/q`. -/
private theorem lt_rhs_of_mem_Ioc (hq : 2 < q) {n : ℕ} (hn : 2 ≤ n) (hθ : θ = -(q / (n - 1)))
    (ha : a ∈ Ioc q⁻¹ (q⁻¹ + (q - 2) * n / (q * (n + 1)))) :
    a < (1 - θ * a) ^ n /
      ((1 - θ * a) ^ n + (q - 1) * (1 - θ * ((1 - a) / (q - 1))) ^ n) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  set e := q⁻¹ + (q - 2) * n / (q * (n + 1)) with he
  have he1 : e < 1 := by
    rw [he, inv_eq_one_div, div_add_div _ _ hq0.ne' (by positivity), div_lt_one (by positivity)]
    exact threshold_bound_lt (one_lt_two.trans hq) n
  set K : ℝ := q / (n - 1) with hK
  have hK0 : 0 < K := div_pos hq0 (by linarith)
  have hsub : Icc q⁻¹ e ⊆ Ioo (0 : ℝ) 1 := fun x hx =>
    ⟨(inv_pos.2 hq0).trans_le hx.1, hx.2.trans_lt he1⟩
  set h : ℝ → ℝ := fun x =>
    n * (log (1 + K * x) - log (1 + K * ((1 - x) / (q - 1)))) + log (1 - x) - log x with hh
  have hderiv (x : ℝ) (hx : x ∈ Icc q⁻¹ e) := hasDerivAt_log_rhs hq.le n hK0.le (hsub hx)
  have hpos (x : ℝ) (hx : x ∈ Ioo q⁻¹ e) : 0 < deriv h x := by
    have hx' := hsub (Ioo_subset_Icc_self hx)
    rw [(hderiv x (Ioo_subset_Icc_self hx)).deriv]
    exact deriv_log_rhs_pos hq hn hK hx' hx
  have hmono : StrictMonoOn h (Icc q⁻¹ e) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    exact hpos x hx
  have h0 : h q⁻¹ = log (q - 1) := by
    have hq1' := hq1.ne'
    have h1 : (1 - q⁻¹) / (q - 1) = q⁻¹ := by field_simp
    have h2 : 1 - q⁻¹ = (q - 1) * q⁻¹ := by field_simp
    simp only [hh, h1]
    rw [h2, log_mul hq1.ne' (inv_ne_zero hq0.ne')]
    ring
  have := hmono (left_mem_Icc.2 (ha.1.le.trans ha.2)) (Ioc_subset_Icc_self ha) ha.1
  rw [h0] at this
  refine (lt_rhs_iff hq.le (by linarith) n (hsub (Ioc_subset_Icc_self ha))).2 ?_
  rwa [hθ, neg_mul, neg_mul, sub_neg_eq_add, sub_neg_eq_add]

/-- The denominator of `Φ'(a)` is positive. -/
private theorem den_pos (hq : 2 ≤ q) (hθ : θ < 1) (n : ℕ) (ha : a ∈ Icc (0 : ℝ) 1) {A B r : ℝ}
    (hA : A = 1 - θ * a) (hB : B = 1 - θ * ((1 - a) / (q - 1)))
    (hr : r = A ^ n / (A ^ n + (q - 1) * B ^ n)) :
    0 < (q - 1) * (a * A + (1 - a) * B) * (r * A + (1 - r) * B) := by
  have hq1 : 0 < q - 1 := by linarith
  have hA0 : 0 < A := hA ▸ one_sub_mul_pos_of_mem hθ ha
  have hB0 : 0 < B := hB ▸ one_sub_mul_pos_of_mem hθ (div_mem_Icc_of_two_le hq ha)
  have h (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < t * A + (1 - t) * B :=
    (convex_Ioi (0 : ℝ)) hA0 hB0 ht.1 (sub_nonneg.2 ht.2) (add_sub_cancel _ _)
  have hZ0 : 0 < A ^ n + (q - 1) * B ^ n := add_pos (pow_pos hA0 _) (mul_pos hq1 (pow_pos hB0 _))
  refine mul_pos (mul_pos hq1 (h a ha)) (h r ⟨?_, ?_⟩) <;> rw [hr]
  · exact div_nonneg (pow_pos hA0 _).le hZ0.le
  · exact (div_le_one hZ0).2 (le_add_of_nonneg_right (mul_nonneg hq1.le (pow_pos hB0 _).le))

/-- The free entropy of the ansatz is continuous in `θ` below `1`. -/
private theorem continuousAt_ferromagnetFreeEntropy_theta (hq : 2 ≤ q) (hθ : θ < 1) (d : ℕ)
    (ha : a ∈ Ioo (0 : ℝ) 1) : ContinuousAt (fun θ => ferromagnetFreeEntropy q θ d a) θ := by
  have hq1 : 0 < q - 1 := by linarith
  have ha' : a ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ha
  have hA := one_sub_mul_pos_of_mem hθ ha'
  have hB := one_sub_mul_pos_of_mem hθ (div_mem_Icc_of_two_le hq ha')
  have hC : 0 < 1 - θ * (a ^ 2 + (1 - a) ^ 2 / (q - 1)) := by
    have h : 1 - θ * (a ^ 2 + (1 - a) ^ 2 / (q - 1)) =
        a * (1 - θ * a) + (1 - a) * (1 - θ * ((1 - a) / (q - 1))) := by
      field_simp
      ring
    rw [h]
    exact add_pos (mul_pos ha.1 hA) (mul_pos (sub_pos.2 ha.2) hB)
  have hS := add_pos (pow_pos hA d) (mul_pos hq1 (pow_pos hB d))
  have hcS : ContinuousAt (fun t : ℝ => (1 - t * a) ^ d +
      (q - 1) * (1 - t * ((1 - a) / (q - 1))) ^ d) θ := by fun_prop
  have hcC : ContinuousAt (fun t : ℝ => 1 - t * (a ^ 2 + (1 - a) ^ 2 / (q - 1))) θ := by fun_prop
  exact (hcS.log hS.ne').sub (continuousAt_const.mul (hcC.log hC.ne'))

/-- For a ferromagnet the free entropy of the ansatz decreases at `a = 1`, which is therefore not
a maximiser. -/
private theorem not_isMaxOn_ferromagnetFreeEntropy_one (hq : 2 ≤ q) (hθ : θ < 0) (n : ℕ) {l : ℝ}
    (hl : l < 1) :
    ¬IsMaxOn (ferromagnetFreeEntropy q θ (n + 1)) (Icc l 1) 1 := fun hmax => by
  have hq1 : 0 < q - 1 := by linarith
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hder := hasDerivAt_ferromagnetFreeEntropy hq (hθ.trans one_pos) n h1 rfl rfl rfl
  have hn := IsLocalMaxOn.hasFDerivWithinAt_nonpos hmax.isLocalMaxOn
    hder.hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc l 1).segment_subset (right_mem_Icc.2 hl.le) (left_mem_Icc.2 hl.le)))
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hn
  have hA := one_sub_mul_pos_of_mem (hθ.trans one_pos) h1
  have hr : (1 - θ * 1) ^ n /
      ((1 - θ * 1) ^ n + (q - 1) * (1 - θ * ((1 - 1) / (q - 1))) ^ n) < 1 := by
    rw [div_lt_one (by simpa using add_pos (pow_pos hA n) hq1)]
    simpa using hq1
  refine absurd hn (not_le.2 (mul_pos_of_neg_of_neg (sub_neg.2 hl) (div_neg_of_neg_of_pos
    (neg_neg_of_pos (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity) hθ) (by linarith)) (sub_neg.2 hr)))
    (den_pos hq (hθ.trans one_pos) n h1 rfl rfl rfl))))

/-- For a ferromagnet, a point of `[1/q, 1]` with a larger free entropy than the paramagnet forces
a ferromagnetic fixed point with a larger free entropy than the paramagnet: the maximiser of the
free entropy on `[1/q, 1]` is one. -/
private theorem exists_fixedPt_of_ferromagnetFreeEntropy_lt (hq : 2 ≤ q) (hθ : θ < 0) (n : ℕ)
    {e : ℝ} (he : e ∈ Icc q⁻¹ 1)
    (hlt : ferromagnetFreeEntropy q θ (n + 1) q⁻¹ < ferromagnetFreeEntropy q θ (n + 1) e) :
    ∃ a ∈ Ioo q⁻¹ 1,
      (1 - θ * a) ^ n / ((1 - θ * a) ^ n + (q - 1) * (1 - θ * ((1 - a) / (q - 1))) ^ n) = a ∧
      ferromagnetFreeEntropy q θ (n + 1) q⁻¹ < ferromagnetFreeEntropy q θ (n + 1) a := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hinv : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hinv0 : 0 ≤ q⁻¹ := inv_nonneg.2 hq0.le
  have hsub : Icc q⁻¹ 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left (inv_nonneg.2 hq0.le)
  have hder (x : ℝ) (hx : x ∈ Icc q⁻¹ 1) := hasDerivAt_ferromagnetFreeEntropy hq
    (hθ.trans one_pos) n (hsub hx) rfl rfl rfl
  obtain ⟨a, ha, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hinv.le)
    fun x hx => (hder x hx).continuousAt.continuousWithinAt
  have hlta := hlt.trans_le (hmax he)
  have ha1 : q⁻¹ < a := ha.1.lt_of_ne fun h => (h ▸ hlta).false
  have hA := one_sub_mul_pos_of_mem (hθ.trans one_pos) (hsub ha)
  have hB := one_sub_mul_pos_of_mem (hθ.trans one_pos) (div_mem_Icc_of_two_le hq (hsub ha))
  have ha2 : a < 1 := ha.2.lt_of_ne fun h => by
    subst h
    exact not_isMaxOn_ferromagnetFreeEntropy_one hq hθ n hinv hmax
  refine ⟨a, ⟨ha1, ha2⟩, ?_, hlta⟩
  have h0 := (hmax.isLocalMax (Icc_mem_nhds ha1 ha2)).hasDerivAt_eq_zero (hder a ha)
  rw [div_eq_zero_iff, or_iff_left (den_pos hq (hθ.trans one_pos) n (hsub ha) rfl rfl rfl).ne',
    neg_eq_zero, mul_eq_zero] at h0
  refine sub_eq_zero.1 (h0.resolve_left (mul_ne_zero (mul_ne_zero ?_ hθ.ne) (by linarith)))
  positivity

/-- **The ferromagnetic transition of the Potts model with `q ≥ 3` colors is of first order**
(Section 6.5.2): on a neighbourhood of the stability threshold `θ = -q/(d - 2)` of the paramagnet,
`d = n + 1 ≥ 3`, belief propagation has a fixed point `a > 1/q` whose free entropy is larger than
the one of the paramagnet `a = 1/q`.  In particular the paramagnet stops maximising the free
entropy while it is still locally stable, `θ > -q/(d - 2)`. -/
theorem eventually_exists_fixedPt_ferromagnetFreeEntropy_lt (hq : 2 < q) {n : ℕ} (hn : 2 ≤ n) :
    ∀ᶠ θ in 𝓝 (-(q / (n - 1))), ∃ a ∈ Ioo q⁻¹ 1,
      (1 - θ * a) ^ n / ((1 - θ * a) ^ n + (q - 1) * (1 - θ * ((1 - a) / (q - 1))) ^ n) = a ∧
      ferromagnetFreeEntropy q θ (n + 1) q⁻¹ < ferromagnetFreeEntropy q θ (n + 1) a := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hq0 : 0 < q := by linarith
  set θ₀ : ℝ := -(q / (n - 1)) with hθ₀
  have hθ0 : θ₀ < 0 := neg_neg_of_pos (div_pos hq0 (by linarith))
  set e := q⁻¹ + (q - 2) * n / (q * (n + 1)) with he
  have he0 : q⁻¹ < e :=
    lt_add_of_pos_right _ (div_pos (mul_pos (by linarith) (by linarith)) (by positivity))
  have he1 : e < 1 := by
    rw [he, inv_eq_one_div, div_add_div _ _ hq0.ne' (by positivity), div_lt_one (by positivity)]
    exact threshold_bound_lt (one_lt_two.trans hq) n
  have hsub : Icc q⁻¹ e ⊆ Ioo (0 : ℝ) 1 := fun x hx =>
    ⟨(inv_pos.2 hq0).trans_le hx.1, hx.2.trans_lt he1⟩
  -- at the threshold the free entropy increases on `[1/q, e]`
  have hlt₀ : ferromagnetFreeEntropy q θ₀ (n + 1) q⁻¹ < ferromagnetFreeEntropy q θ₀ (n + 1) e := by
    have hder (x : ℝ) (hx : x ∈ Icc q⁻¹ e) := hasDerivAt_ferromagnetFreeEntropy hq.le
      (hθ0.trans one_pos) n (Ioo_subset_Icc_self (hsub hx)) rfl rfl rfl
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x hx => (hder x hx).continuousAt.continuousWithinAt) (fun x hx => ?_)
      (left_mem_Icc.2 he0.le) (right_mem_Icc.2 he0.le) he0
    rw [interior_Icc] at hx
    rw [(hder x (Ioo_subset_Icc_self hx)).deriv]
    have hr := lt_rhs_of_mem_Ioc hq hn hθ₀ (Ioo_subset_Ioc_self hx)
    refine div_pos (neg_pos.2 (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity) hθ0) (by linarith)) (sub_pos.2 hr)))
      (den_pos hq.le (hθ0.trans one_pos) n (Ioo_subset_Icc_self (hsub (Ioo_subset_Icc_self hx)))
        rfl rfl rfl)
  have he' : e ∈ Ioo (0 : ℝ) 1 := hsub (right_mem_Icc.2 he0.le)
  have hinv : q⁻¹ ∈ Ioo (0 : ℝ) 1 := hsub (left_mem_Icc.2 he0.le)
  filter_upwards [(continuousAt_ferromagnetFreeEntropy_theta hq.le (hθ0.trans one_pos) (n + 1)
    hinv).eventually_lt (continuousAt_ferromagnetFreeEntropy_theta hq.le (hθ0.trans one_pos)
    (n + 1) he') hlt₀, Iio_mem_nhds hθ0] with θ hlt hθ
  exact exists_fixedPt_of_ferromagnetFreeEntropy_lt hq.le hθ n ⟨he0.le, he1.le⟩ hlt

end Potts

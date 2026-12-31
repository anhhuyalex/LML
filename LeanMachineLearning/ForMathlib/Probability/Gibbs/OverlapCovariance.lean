/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Covariance

/-!
# The covariance of site overlaps and the realized gain

Let `a` and `b` be the conditional means of two spins, let `S` be the conditional mean of their
product, and let the sampled spins be `1`. The identities of Nishimori type say that the means of
`a`, `a * b` and `a * b ^ 2` do not change if they are multiplied by `a`, `S` and `a`. The
covariance of the overlaps at the two sites, for two replicas that are independent given the level,
is `∫ S ^ 2 - (∫ a ^ 2) * ∫ b ^ 2`. This file expresses it by the conditional covariance `S - a * b`
and the realized gains `2 * a - a ^ 2` and `2 * b - b ^ 2`.

## Main results

* `ProbabilityTheory.integral_sq_sub_mul_integral_sq_eq`: the decomposition of the covariance.
* `ProbabilityTheory.integral_mul_one_sub_mul_one_sub_eq`: the conditional covariance from the
  product of two residuals.

## References

* E. Marinari, J.-C. Mourrat, G. Parisi, *The Edwards–Anderson model in large dimension*, Lemma 3.3.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}

/-- The mean of the realized gain. -/
private theorem integral_two_mul_sub_sq {c : Ω → ℝ} (hc : Integrable c Q)
    (hc2 : Integrable (fun ω => c ω ^ 2) Q) (h : ∫ ω, c ω ∂Q = ∫ ω, c ω ^ 2 ∂Q) :
    ∫ ω, (2 * c ω - c ω ^ 2) ∂Q = ∫ ω, c ω ^ 2 ∂Q := by
  rw [integral_sub (hc.const_mul 2) hc2, integral_const_mul, h]
  ring

private theorem memLp_two_mul_sub_sq [IsFiniteMeasure Q] {c : Ω → ℝ} (hc : Measurable c) {C : ℝ}
    (hcC : ∀ ω, |c ω| ≤ C) : MemLp (fun ω => 2 * c ω - c ω ^ 2) 2 Q := by
  refine .of_bound (by fun_prop) (2 * C + C ^ 2) (ae_of_all _ fun ω => ?_)
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul, norm_pow, Real.norm_eq_abs, abs_two]
  have := hcC ω
  gcongr

/-- **Reduction to the realized gain.** For bounded functions `a`, `b` and `S` with
`∫ a = ∫ a ^ 2`, `∫ b = ∫ b ^ 2`, `∫ a * b = ∫ a * b * S` and
`∫ a * b ^ 2 = ∫ a ^ 2 * b = ∫ a ^ 2 * b ^ 2`, the covariance `∫ S ^ 2 - (∫ a ^ 2) * ∫ b ^ 2` of the
overlaps is the sum of `∫ (S - a * b) ^ 2` and of the covariance of the realized gains
`2 * a - a ^ 2` and `2 * b - b ^ 2`, minus `2 * ∫ a * b * (S - a * b)`. -/
theorem integral_sq_sub_mul_integral_sq_eq [IsProbabilityMeasure Q] {a b S : Ω → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hS : Measurable S) {C : ℝ} (haC : ∀ ω, |a ω| ≤ C)
    (hbC : ∀ ω, |b ω| ≤ C) (hSC : ∀ ω, |S ω| ≤ C) (h1 : ∫ ω, a ω ∂Q = ∫ ω, a ω ^ 2 ∂Q)
    (h2 : ∫ ω, b ω ∂Q = ∫ ω, b ω ^ 2 ∂Q) (h3 : ∫ ω, a ω * b ω ∂Q = ∫ ω, a ω * b ω * S ω ∂Q)
    (h4 : ∫ ω, a ω * b ω ^ 2 ∂Q = ∫ ω, a ω ^ 2 * b ω ^ 2 ∂Q)
    (h5 : ∫ ω, a ω ^ 2 * b ω ∂Q = ∫ ω, a ω ^ 2 * b ω ^ 2 ∂Q) :
    ∫ ω, S ω ^ 2 ∂Q - (∫ ω, a ω ^ 2 ∂Q) * ∫ ω, b ω ^ 2 ∂Q =
      ∫ ω, (S ω - a ω * b ω) ^ 2 ∂Q +
        cov[fun ω => 2 * a ω - a ω ^ 2, fun ω => 2 * b ω - b ω ^ 2; Q] -
          2 * ∫ ω, a ω * b ω * (S ω - a ω * b ω) ∂Q := by
  have hi (i j k : ℕ) : Integrable (fun ω => a ω ^ i * b ω ^ j * S ω ^ k) Q := by
    refine .of_bound (by fun_prop) (C ^ i * C ^ j * C ^ k) (ae_of_all _ fun ω => ?_)
    have hC : 0 ≤ C := (abs_nonneg _).trans (haC ω)
    simp only [norm_mul, norm_pow, Real.norm_eq_abs]
    gcongr
    exacts [haC ω, hbC ω, hSC ω]
  have ia : Integrable a Q := by simpa using hi 1 0 0
  have ib : Integrable b Q := by simpa using hi 0 1 0
  have ia2 : Integrable (fun ω => a ω ^ 2) Q := by simpa using hi 2 0 0
  have ib2 : Integrable (fun ω => b ω ^ 2) Q := by simpa using hi 0 2 0
  have iab : Integrable (fun ω => a ω * b ω) Q := by simpa using hi 1 1 0
  have iab2 : Integrable (fun ω => a ω * b ω ^ 2) Q := by simpa using hi 1 2 0
  have ia2b : Integrable (fun ω => a ω ^ 2 * b ω) Q := by simpa using hi 2 1 0
  have ia2b2 : Integrable (fun ω => a ω ^ 2 * b ω ^ 2) Q := by simpa using hi 2 2 0
  have iS2 : Integrable (fun ω => S ω ^ 2) Q := by simpa using hi 0 0 2
  have iabS : Integrable (fun ω => a ω * b ω * S ω) Q := by simpa using hi 1 1 1
  have e1 : ∫ ω, (S ω - a ω * b ω) ^ 2 ∂Q = ∫ ω, S ω ^ 2 ∂Q - 2 * ∫ ω, a ω * b ω * S ω ∂Q +
      ∫ ω, a ω ^ 2 * b ω ^ 2 ∂Q := by
    have i1 : Integrable (fun ω => S ω ^ 2 - 2 * (a ω * b ω * S ω)) Q := iS2.sub (iabS.const_mul 2)
    rw [← integral_const_mul, ← integral_sub iS2 (iabS.const_mul 2), ← integral_add i1 ia2b2]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  have e2 : ∫ ω, a ω * b ω * (S ω - a ω * b ω) ∂Q =
      ∫ ω, a ω * b ω * S ω ∂Q - ∫ ω, a ω ^ 2 * b ω ^ 2 ∂Q := by
    rw [← integral_sub iabS ia2b2]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  have e3 : ∫ ω, (2 * a ω - a ω ^ 2) * (2 * b ω - b ω ^ 2) ∂Q =
      4 * ∫ ω, a ω * b ω * S ω ∂Q - 3 * ∫ ω, a ω ^ 2 * b ω ^ 2 ∂Q := by
    have i1 : Integrable (fun ω => 4 * (a ω * b ω) - 2 * (a ω * b ω ^ 2)) Q :=
      (iab.const_mul 4).sub (iab2.const_mul 2)
    have i2 : Integrable (fun ω => a ω ^ 2 * b ω ^ 2 - 2 * (a ω ^ 2 * b ω)) Q :=
      ia2b2.sub (ia2b.const_mul 2)
    calc ∫ ω, (2 * a ω - a ω ^ 2) * (2 * b ω - b ω ^ 2) ∂Q
        = ∫ ω, (4 * (a ω * b ω) - 2 * (a ω * b ω ^ 2) +
            (a ω ^ 2 * b ω ^ 2 - 2 * (a ω ^ 2 * b ω))) ∂Q :=
          integral_congr_ae (ae_of_all _ fun ω => by ring)
      _ = 4 * ∫ ω, a ω * b ω * S ω ∂Q - 3 * ∫ ω, a ω ^ 2 * b ω ^ 2 ∂Q := by
          rw [integral_add i1 i2, integral_sub (iab.const_mul 4) (iab2.const_mul 2),
            integral_sub ia2b2 (ia2b.const_mul 2)]
          simp only [integral_const_mul, h3, h4, h5]
          ring
  rw [covariance_eq_sub (memLp_two_mul_sub_sq ha haC) (memLp_two_mul_sub_sq hb hbC), e1, e2]
  simp only [Pi.mul_apply, e3, integral_two_mul_sub_sq ia ia2 h1, integral_two_mul_sub_sq ib ib2 h2]
  ring

/-- **The conditional covariance from the residuals.** Let `a` and `b` be the conditional means of
two variables with values `±1` and `S` the conditional mean of their product. If the means with the
weight `B` satisfy `∫ B = ∫ B * S` and `∫ B * a = ∫ B * b = ∫ B * (a * b)`, then the product
`(1 - a) * (1 - b)` has the same mean with the weight `B` as `S - a * b`. -/
theorem integral_mul_one_sub_mul_one_sub_eq {a b S B : Ω → ℝ}
    (iB : Integrable B Q) (ia : Integrable (fun y => B y * a y) Q)
    (ib : Integrable (fun y => B y * b y) Q) (iS : Integrable (fun y => B y * S y) Q)
    (iab : Integrable (fun y => B y * (a y * b y)) Q)
    (hS : ∫ y, B y ∂Q = ∫ y, B y * S y ∂Q)
    (ha : ∫ y, B y * a y ∂Q = ∫ y, B y * (a y * b y) ∂Q)
    (hb : ∫ y, B y * b y ∂Q = ∫ y, B y * (a y * b y) ∂Q) :
    ∫ y, B y * ((1 - a y) * (1 - b y)) ∂Q = ∫ y, B y * (S y - a y * b y) ∂Q := by
  have i1 : Integrable (fun y => B y - B y * a y) Q := iB.sub ia
  have i2 : Integrable (fun y => B y * b y - B y * (a y * b y)) Q := ib.sub iab
  calc ∫ y, B y * ((1 - a y) * (1 - b y)) ∂Q
      = ∫ y, ((B y - B y * a y) - (B y * b y - B y * (a y * b y))) ∂Q := by
        congr 1 with y
        ring
    _ = (∫ y, B y * S y ∂Q) - ∫ y, B y * (a y * b y) ∂Q := by
        rw [integral_sub i1 i2, integral_sub iB ia, integral_sub ib iab]
        linear_combination hS - ha - hb
    _ = ∫ y, B y * (S y - a y * b y) ∂Q := by
        simp only [mul_sub, integral_sub iS iab]

end ProbabilityTheory

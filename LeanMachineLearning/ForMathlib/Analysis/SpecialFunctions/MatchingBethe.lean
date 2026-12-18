/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The Bethe entropy of matchings on a `d`-regular graph

Krzakala–Zdeborová, Exercise 6.3 (c). Parametrize the uniform belief propagation solution of the
matching problem on a `d`-regular graph by the odds `x = p / (1 - p) ≥ 0`: the fugacity is
`λ(x) = x (1 + (d - 1) x)` and the Bethe free entropy per vertex is
`φ(x) = (d / 2) log (1 + (d - 1) x) - (d / 2 - 1) log (1 + d x)`
(`FactorGraph.betheFreeEntropy_matching_odds`). The matched edges per vertex are
`m(x) = d x / (2 (1 + d x))` and the Bethe estimate of the number of matchings with `m N` edges is
`exp (N s)` with `s = φ - m log λ`, the Legendre transform of `φ` in `log λ`.

* `Real.hasDerivAt_matchingBetheEntropy`: `s' (x) = - m' (x) log λ (x)`, the Legendre relation
  `d s / d m = - log λ`, for `x > 0`.
* `Real.existsUnique_nonneg_mul_one_add_mul_eq`: for every fugacity `λ ≥ 0` there is exactly one
  `x ≥ 0` with `x (1 + (d - 1) x) = λ`, so the uniform solution exists and is unique in `x ≥ 0`.
* `Real.hasDerivAt_matchingBethePhi`: `φ' (x) = m (x) λ' (x) / λ (x)`, that is
  `λ d φ / d λ = m`, the density of matched edges is the derivative of the free entropy.
-/

@[expose] public section

open Real

namespace Real

/-- **The density of matched edges is the logarithmic derivative of the Bethe free entropy.** For
`d ≥ 1` and `x > 0`, `φ' (x) = m (x) λ' (x) / λ (x)` with `φ (x) = (d / 2) log (1 + (d - 1) x)
- (d / 2 - 1) log (1 + d x)`, `m (x) = d x / (2 (1 + d x))` and `λ (x) = x (1 + (d - 1) x)`. -/
theorem hasDerivAt_matchingBethePhi {d x : ℝ} (hd : 1 ≤ d) (hx : 0 < x) :
    HasDerivAt (fun x => d / 2 * log (1 + (d - 1) * x) - (d / 2 - 1) * log (1 + d * x))
      (d * x / (2 * (1 + d * x)) * (1 + 2 * (d - 1) * x) / (x * (1 + (d - 1) * x))) x := by
  have h1 : 0 < 1 + (d - 1) * x := by nlinarith
  have h2 : 0 < 1 + d * x := by nlinarith
  have d1 : HasDerivAt (fun x => 1 + (d - 1) * x) (d - 1) x := by
    simpa using ((hasDerivAt_id x).const_mul (d - 1)).const_add 1
  have d2 : HasDerivAt (fun x => 1 + d * x) d x := by
    simpa using ((hasDerivAt_id x).const_mul d).const_add 1
  convert ((d1.log h1.ne').const_mul (d / 2)).sub ((d2.log h2.ne').const_mul (d / 2 - 1)) using 1
  field_simp
  ring

/-- **The Legendre relation for matchings**: `s (x) = φ (x) - m (x) log λ (x)` has derivative
`- m' (x) log λ (x)` with `m' (x) = d / (2 (1 + d x)²)`, so `d s / d m = - log λ`. -/
theorem hasDerivAt_matchingBetheEntropy {d x : ℝ} (hd : 1 ≤ d) (hx : 0 < x) :
    HasDerivAt (fun x => d / 2 * log (1 + (d - 1) * x) - (d / 2 - 1) * log (1 + d * x) -
        d * x / (2 * (1 + d * x)) * log (x * (1 + (d - 1) * x)))
      (-(d / (2 * (1 + d * x) ^ 2) * log (x * (1 + (d - 1) * x)))) x := by
  have h1 : 0 < 1 + (d - 1) * x := by nlinarith
  have h2 : 0 < 1 + d * x := by nlinarith
  have d1 : HasDerivAt (fun x => 1 + (d - 1) * x) (d - 1) x := by
    simpa using ((hasDerivAt_id x).const_mul (d - 1)).const_add 1
  have d2 : HasDerivAt (fun x => 1 + d * x) d x := by
    simpa using ((hasDerivAt_id x).const_mul d).const_add 1
  have n1 : HasDerivAt (fun x => d * x) d x := by simpa using (hasDerivAt_id x).const_mul d
  have n2 : HasDerivAt (fun x => 2 * (1 + d * x)) (2 * d) x := by simpa using d2.const_mul 2
  have hm : HasDerivAt (fun x => d * x / (2 * (1 + d * x))) (d / (2 * (1 + d * x) ^ 2)) x := by
    convert n1.div n2 (mul_pos two_pos h2).ne' using 1
    field_simp
    ring
  have hl : HasDerivAt (fun x => log (x * (1 + (d - 1) * x)))
      ((1 + 2 * (d - 1) * x) / (x * (1 + (d - 1) * x))) x := by
    have e1 : HasDerivAt (fun x : ℝ => x) 1 x := hasDerivAt_id x
    convert (e1.mul d1).log (mul_pos hx h1).ne' using 1
    simp only [Pi.mul_apply]
    ring
  convert (hasDerivAt_matchingBethePhi hd hx).sub (hm.mul hl) using 1
  field_simp
  ring

/-- **Existence and uniqueness of the uniform solution**: for `d > 1` and a fugacity `λ ≥ 0`
there is exactly one odds `x ≥ 0` with `x (1 + (d - 1) x) = λ`, namely
`x = (√(1 + 4 (d - 1) λ) - 1) / (2 (d - 1))`. -/
theorem existsUnique_nonneg_mul_one_add_mul_eq {d lam : ℝ} (hd : 1 < d) (hlam : 0 ≤ lam) :
    ∃! x : ℝ, 0 ≤ x ∧ x * (1 + (d - 1) * x) = lam := by
  have hd' : 0 < d - 1 := by linarith
  refine ⟨(√(1 + 4 * (d - 1) * lam) - 1) / (2 * (d - 1)), ⟨?_, ?_⟩, ?_⟩
  · have : 1 ≤ √(1 + 4 * (d - 1) * lam) :=
      Real.one_le_sqrt.2 (by nlinarith)
    exact div_nonneg (by linarith) (by positivity)
  · have h := Real.sq_sqrt (show 0 ≤ 1 + 4 * (d - 1) * lam by nlinarith)
    field_simp
    nlinarith [h]
  · rintro y ⟨hy, hyl⟩
    have h := Real.sq_sqrt (show 0 ≤ 1 + 4 * (d - 1) * lam by nlinarith)
    have h2 : √(1 + 4 * (d - 1) * lam) = 1 + 2 * (d - 1) * y := by
      refine (Real.sqrt_eq_iff_mul_self_eq (by nlinarith) (by nlinarith)).2 ?_
      nlinarith [hyl]
    rw [h2]
    field_simp
    ring

end Real

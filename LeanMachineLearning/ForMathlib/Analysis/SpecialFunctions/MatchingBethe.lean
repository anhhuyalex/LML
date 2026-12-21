/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic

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
* `Real.tendsto_iterate_two_mul_inv_one_add`: the recursion `y ↦ (1 + λ c y)⁻¹` for the
  probability that a vertex of the tree is not covered converges along even times, two steps being
  a contraction.
-/

@[expose] public section

open Real Filter
open scoped Topology

namespace Real

/-- **The monomer-dimer recursion on a regular tree converges**: at fugacity
`λ = x (1 + c x)` with `x, c ≥ 0`, the even iterates of `y ↦ (1 + λ c y)⁻¹` from any `y ≥ 0` tend
to the fixed point `(1 + c x)⁻¹`.

Informal proof: with `s = c x` two steps give `T (T y) - z = s² (y - z) / (1 + a y + a)`, where
`a = s (1 + s)` and `z` is the fixed point, so they contract by `s² / (1 + s + s²) < 1`. -/
theorem tendsto_iterate_two_mul_inv_one_add {c x y : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Tendsto (fun n => (fun y => (1 + x * (1 + c * x) * (c * y))⁻¹)^[2 * n] y) atTop
      (𝓝 (1 + c * x)⁻¹) := by
  set T : ℝ → ℝ := fun y => (1 + x * (1 + c * x) * (c * y))⁻¹ with hT
  set z : ℝ := (1 + c * x)⁻¹ with hz
  set s : ℝ := c * x with hs
  set a : ℝ := x * (1 + s) * c with ha
  set q : ℝ := s ^ 2 / (1 + s + s ^ 2) with hq
  have hs0 : 0 ≤ s := mul_nonneg hc hx
  have ha0 : 0 ≤ a := mul_nonneg (mul_nonneg hx (by positivity)) hc
  have has : a = s * (1 + s) := by
    rw [ha, hs]
    ring
  have hTa (y : ℝ) : T y = (1 + a * y)⁻¹ := by
    simp only [hT, ha]
    ring_nf
  have hq0 : 0 ≤ q := div_nonneg (sq_nonneg _) (by positivity)
  have hq1 : q < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have htwo (y : ℝ) (hy : 0 ≤ y) : |T (T y) - z| ≤ q * |y - z| := by
    have h1 : 0 < 1 + a * y := by positivity
    have h2 : 0 < 1 + a * y + a := by positivity
    have h3 : 0 < 1 + s := by positivity
    have heq : T (T y) - z = s ^ 2 / (1 + a * y + a) * (y - z) := by
      have hTT : T (T y) = (1 + a * y) / (1 + a * y + a) := by
        rw [hTa, hTa]
        field_simp
      rw [hTT, hz, has]
      rw [has] at h1 h2
      field_simp
      ring
    rw [heq, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) h2.le)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
    have h4 : 0 ≤ a * y := mul_nonneg ha0 hy
    nlinarith
  have hT0 (y : ℝ) (hy : 0 ≤ y) : 0 ≤ T y := by
    rw [hTa]
    positivity
  have hiter (n : ℕ) : 0 ≤ T^[2 * n] y ∧ |T^[2 * n] y - z| ≤ q ^ n * |y - z| := by
    induction n with
    | zero => simpa using hy
    | succ n ih =>
      have h : T^[2 * (n + 1)] y = T (T (T^[2 * n] y)) := by
        rw [Nat.mul_succ, add_comm, Function.iterate_add_apply]
        rfl
      rw [h, pow_succ', mul_assoc]
      exact ⟨hT0 _ (hT0 _ ih.1), (htwo _ ih.1).trans (mul_le_mul_of_nonneg_left ih.2 hq0)⟩
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => (hiter n).2) ?_)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const |y - z|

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

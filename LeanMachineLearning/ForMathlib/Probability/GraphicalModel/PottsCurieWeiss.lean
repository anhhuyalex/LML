/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.SlopeNat
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The fully connected limit of the Bethe free entropy of the Potts ferromagnet

Krzakala–Zdeborová, Exercise 6.2 (b), the free-entropy part. For `q = 2`, `a = (1 + m)/2` and
`β = -2 β_MF/d`, the Bethe free entropy per vertex of the ferromagnetic ansatz on a
`d`-regular graph (`SimpleGraph.potts_ferromagnet_bethe`) is
`log (A^d + B^d) - (d/2) log (1 - θ (1 + m²)/2)` with `θ = 1 - e^{2β_MF/d}`,
`A = 1 - θ (1 + m)/2`, `B = 1 - θ (1 - m)/2`. As `d → ∞` it tends to
`log (2 cosh (β_MF m)) - β_MF m²/2 + β_MF/2`: the Curie–Weiss free entropy (1.22) up to the
additive term `β_MF/2`, which is the energy `β_MF/2` of the `-β_MF/d` weight on each of the `d/2`
edges per vertex when all colours agree (`m = 1`): the Potts weight is `e^{-β 1[s_i = s_j]}`
whereas the Ising weight is `e^{β_MF s_i s_j/N}`, and `1[s_i = s_j] = (1 + s_i s_j)/2`.

## Main results

* `Potts.tendsto_ising_bethe_freeEntropy`: the fully connected limit of the Bethe free entropy.
-/

@[expose] public section

open Filter Topology Real

namespace Potts

/-- **The scaling limit of the logarithm of an edge weight**:
`(n + 1) log (1 - (1 - e^{x/(n+1)}) c) → c x`. -/
theorem tendsto_nat_succ_mul_log_one_sub_mul (c x : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * Real.log (1 - (1 - Real.exp (x / ((n : ℝ) + 1))) * c))
      atTop (𝓝 (c * x)) := by
  set f : ℝ → ℝ := fun y => Real.log (1 - (1 - Real.exp y) * c) with hf
  have hf0 : f 0 = 0 := by simp [hf]
  have hd : HasDerivAt f c 0 := by
    have h1 : HasDerivAt (fun y => 1 - (1 - Real.exp y) * c) (Real.exp 0 * c) 0 := by
      simpa using (((hasDerivAt_exp 0).const_sub 1).mul_const c).const_sub 1
    have h2 := h1.log (by simp)
    simpa [hf] using h2
  exact hd.tendsto_nat_succ_mul_div_add_one hf0 x

/-- The weights `1 - (1 - e^{x/(n+1)}) c` tend to `1`. -/
theorem tendsto_one_sub_one_sub_exp_mul (c x : ℝ) :
    Tendsto (fun n : ℕ => 1 - (1 - Real.exp (x / ((n : ℝ) + 1))) * c) atTop (𝓝 1) := by
  have hs : Tendsto (fun n : ℕ => x / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul x
    simpa [div_eq_mul_inv] using this
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((Real.continuous_exp.tendsto 0).comp hs)).mul_const c)
  simpa using this

/-- **Exercise 6.2 (b), free entropy**: the Bethe free entropy per vertex of the `q = 2`
ferromagnetic ansatz on `d = n + 1` regular graphs at `β = -2 β_MF/d` tends to the Curie–Weiss
free entropy `log (2 cosh (β_MF m)) - β_MF m²/2` plus the trivial term `β_MF/2`. -/
theorem tendsto_ising_bethe_freeEntropy (βMF m : ℝ) :
    Tendsto (fun n : ℕ =>
      Real.log ((1 - (1 - Real.exp (2 * βMF / ((n : ℝ) + 1))) * ((1 + m) / 2)) ^ (n + 1) +
        (1 - (1 - Real.exp (2 * βMF / ((n : ℝ) + 1))) * ((1 - m) / 2)) ^ (n + 1)) -
      ((n : ℝ) + 1) / 2 * Real.log
        (1 - (1 - Real.exp (2 * βMF / ((n : ℝ) + 1))) * ((1 + m ^ 2) / 2)))
      atTop (𝓝 (Real.log (2 * Real.cosh (βMF * m)) - βMF * m ^ 2 / 2 + βMF / 2)) := by
  set x := 2 * βMF with hx
  have hA := tendsto_nat_succ_mul_log_one_sub_mul ((1 + m) / 2) x
  have hB := tendsto_nat_succ_mul_log_one_sub_mul ((1 - m) / 2) x
  have hE := tendsto_nat_succ_mul_log_one_sub_mul ((1 + m ^ 2) / 2) x
  have hApos : ∀ᶠ n : ℕ in atTop, 0 < 1 - (1 - Real.exp (x / ((n : ℝ) + 1))) * ((1 + m) / 2) :=
    (tendsto_one_sub_one_sub_exp_mul ((1 + m) / 2) x).eventually (lt_mem_nhds one_pos)
  have hBpos : ∀ᶠ n : ℕ in atTop, 0 < 1 - (1 - Real.exp (x / ((n : ℝ) + 1))) * ((1 - m) / 2) :=
    (tendsto_one_sub_one_sub_exp_mul ((1 - m) / 2) x).eventually (lt_mem_nhds one_pos)
  have hsum : Tendsto (fun n : ℕ =>
      Real.log (Real.exp (((n : ℝ) + 1) *
          Real.log (1 - (1 - Real.exp (x / ((n : ℝ) + 1))) * ((1 + m) / 2))) +
        Real.exp (((n : ℝ) + 1) *
          Real.log (1 - (1 - Real.exp (x / ((n : ℝ) + 1))) * ((1 - m) / 2)))))
      atTop (𝓝 (Real.log (Real.exp ((1 + m) / 2 * x) + Real.exp ((1 - m) / 2 * x)))) :=
    (((Real.continuous_exp.tendsto _).comp hA).add ((Real.continuous_exp.tendsto _).comp hB)).log
      (by positivity)
  have hlim := hsum.sub (hE.const_mul (1 / 2))
  have hval : Real.log (Real.exp ((1 + m) / 2 * x) + Real.exp ((1 - m) / 2 * x)) -
      1 / 2 * ((1 + m ^ 2) / 2 * x) =
      Real.log (2 * Real.cosh (βMF * m)) - βMF * m ^ 2 / 2 + βMF / 2 := by
    have e1 : Real.exp ((1 + m) / 2 * x) = Real.exp βMF * Real.exp (βMF * m) := by
      rw [← Real.exp_add]; congr 1; rw [hx]; ring
    have e2 : Real.exp ((1 - m) / 2 * x) = Real.exp βMF * Real.exp (-(βMF * m)) := by
      rw [← Real.exp_add]; congr 1; rw [hx]; ring
    have h1 : Real.exp ((1 + m) / 2 * x) + Real.exp ((1 - m) / 2 * x) =
        Real.exp βMF * (2 * Real.cosh (βMF * m)) := by
      rw [e1, e2, Real.cosh_eq]; ring
    rw [h1, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, hx]
    ring
  rw [← hval]
  refine hlim.congr' ?_
  filter_upwards [hApos, hBpos] with n hAn hBn
  have hpow : ∀ A : ℝ, 0 < A → A ^ (n + 1) = Real.exp (((n : ℝ) + 1) * Real.log A) := fun A hA => by
    rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.exp_natCast_mul,
      Real.exp_log hA]
  rw [hpow _ hAn, hpow _ hBn]
  ring

end Potts

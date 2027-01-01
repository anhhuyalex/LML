/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.TraceInequalities.ArakiLiebThirring
import TauCeti.Geometry.Lie.Exponential.Units.Trotter

/-!
# The Golden–Thompson inequality

* `Matrix.IsHermitian.re_trace_exp_add_le_re_trace_mul`,
  `Matrix.IsHermitian.trace_exp_add_le_trace_mul`: the Golden–Thompson inequality
  `Tr exp (A + B) ≤ Tr (exp A * exp B)` for complex Hermitian and for real symmetric matrices.
* `NormedSpace.tendsto_exp_smul_mul_exp_smul_pow`: the Lie product formula in a Banach algebra.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercises 13.28 and 13.29.
-/

public section

open Filter Topology
open scoped Matrix.Norms.Operator ComplexOrder

/-- **The Lie product formula** in a Banach algebra: `(exp (x / m) * exp (y / m)) ^ m` converges
to `exp (x + y)`. This is Tau Ceti's formula for units, stated in the algebra. -/
theorem NormedSpace.tendsto_exp_smul_mul_exp_smul_pow {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (x y : A) :
    Tendsto (fun m : ℕ ↦ (NormedSpace.exp ((1 / (m : ℝ)) • x) *
      NormedSpace.exp ((1 / (m : ℝ)) • y)) ^ m) atTop (𝓝 (NormedSpace.exp (x + y))) := by
  simpa only [Function.comp_def, Units.val_pow_eq_pow_val, Units.val_mul, TauCeti.expUnit_coe]
    using (Units.continuous_val.tendsto _).comp
      (TauCeti.tendsto_expUnit_smul_mul_expUnit_smul_pow x y)

/-- The `m`-th power of `exp (x / m)` is `exp x`. -/
theorem NormedSpace.exp_one_div_smul_pow {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (x : A) {m : ℕ} (hm : m ≠ 0) :
    NormedSpace.exp ((1 / (m : ℝ)) • x) ^ m = NormedSpace.exp x := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have h : m • (1 / (m : ℝ)) • x = x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_one_div_cancel (Nat.cast_ne_zero.2 hm), one_smul]
  rw [← NormedSpace.exp_nsmul, h]

namespace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- **The Golden–Thompson inequality**: `Tr exp (A + B) ≤ Tr (exp A * exp B)` for Hermitian
matrices, stated for the real parts of the traces.

Informal proof: by the Lieb–Thirring inequality, the trace of `(exp (A / m) * exp (B / m)) ^ m` is
at most the trace of `exp A * exp B`. Let `m → ∞` and use the Lie product formula. -/
theorem IsHermitian.re_trace_exp_add_le_re_trace_mul {A B : Matrix n n ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    (NormedSpace.exp (A + B)).trace.re ≤ (NormedSpace.exp A * NormedSpace.exp B).trace.re := by
  have hpos {C : Matrix n n ℂ} (hC : C.IsHermitian) (r : ℝ) :
      (NormedSpace.exp (r • C)).PosSemidef :=
    (hC.smul (IsSelfAdjoint.all r)).posDef_exp.posSemidef
  have hlim : Tendsto (fun m : ℕ ↦ (NormedSpace.exp ((1 / (m : ℝ)) • A) *
      NormedSpace.exp ((1 / (m : ℝ)) • B)) ^ m) atTop (𝓝 (NormedSpace.exp (A + B))) :=
    NormedSpace.tendsto_exp_smul_mul_exp_smul_pow A B
  have hpow (C : Matrix n n ℂ) {m : ℕ} (hm : m ≠ 0) :
      NormedSpace.exp ((1 / (m : ℝ)) • C) ^ m = NormedSpace.exp C :=
    NormedSpace.exp_one_div_smul_pow C hm
  refine le_of_tendsto (((Complex.continuous_re.comp continuous_id.matrix_trace).tendsto _).comp
    hlim) ?_
  filter_upwards [eventually_ne_atTop 0] with m hm
  have h := (hpos hA (1 / (m : ℝ))).re_trace_mul_pow_le (hpos hB (1 / (m : ℝ))) m
  rw [hpow A hm, hpow B hm] at h
  exact h

/-- **The Golden–Thompson inequality for real symmetric matrices.** -/
theorem IsHermitian.trace_exp_add_le_trace_mul {A B : Matrix n n ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    (NormedSpace.exp (A + B)).trace ≤ (NormedSpace.exp A * NormedSpace.exp B).trace := by
  let φ : Matrix n n ℝ →+* Matrix n n ℂ := Complex.ofRealHom.mapMatrix
  have hφ : Continuous φ := continuous_id.matrix_map Complex.continuous_ofReal
  have hexp (C : Matrix n n ℝ) : φ (NormedSpace.exp C) = NormedSpace.exp (φ C) :=
    NormedSpace.map_exp φ hφ C
  have htr (C : Matrix n n ℝ) : (φ C).trace.re = C.trace := by
    simp [φ, Matrix.trace]
  have hh {C : Matrix n n ℝ} (hC : C.IsHermitian) : (φ C).IsHermitian :=
    hC.map _ fun x ↦ by simp
  simpa only [← map_add, ← hexp, ← map_mul, htr] using
    (hh hA).re_trace_exp_add_le_re_trace_mul (hh hB)
end Matrix

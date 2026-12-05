/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Approximate integration by parts for a random sign

Talagrand, *Spin Glasses*, Section 4.6, (4.198)–(4.200). For a symmetric random sign `η` and a
function `v` with three derivatives on `[-1, 1]`, `E η v(η)` is the Gaussian-like main term
`E v'(η)` up to an error at most `sup |v'''| / 3`.

* `abs_sub_sub_add_le_of_hasDerivAt_three`: `|v 1 - v (-1) - (v' 1 + v' (-1))| ≤ 2 C / 3` when
  `|v'''| ≤ C` on `[-1, 1]`; this is (4.198) with the error bound (4.200).
* `integral_units_uniformOn_eq`: the uniform sign law averages a function over `±1`.
* `abs_integral_units_mul_sub_integral_deriv_le`: (4.199)–(4.200),
  `|E η v(η) - E v'(η)| ≤ C / 3`.

The proof avoids the book's integral formula: `φ x = v x - v (-x) - x (v' x + v' (-x))` vanishes at
`0` and `|φ' x| = x |v'' x - v'' (-x)| ≤ 2 C x²`.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory

/-- **Approximate integration by parts, deterministic form (Talagrand (4.198), (4.200)).** If `v`,
`v'`, `v''` have derivatives `v'`, `v''`, `v'''` at every point of `[-1, 1]` and `|v'''| ≤ C`
there, then `|v 1 - v (-1) - (v' 1 + v' (-1))| ≤ 2 C / 3`. -/
theorem abs_sub_sub_add_le_of_hasDerivAt_three {v v' v'' v''' : ℝ → ℝ} {C : ℝ}
    (hv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt v (v' x) x)
    (hv' : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt v' (v'' x) x)
    (hv'' : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt v'' (v''' x) x)
    (hC : ∀ x ∈ Icc (-1 : ℝ) 1, |v''' x| ≤ C) :
    |v 1 - v (-1) - (v' 1 + v' (-1))| ≤ 2 * C / 3 := by
  have hneg : ∀ x ∈ Icc (0 : ℝ) 1, -x ∈ Icc (-1 : ℝ) 1 := fun x hx => ⟨by linarith [hx.2],
    by linarith [hx.1]⟩
  have hpos : ∀ x ∈ Icc (0 : ℝ) 1, x ∈ Icc (-1 : ℝ) 1 := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  -- `|v'' x - v'' (-x)| ≤ 2 C x` by the mean value inequality on `[-x, x]`
  have hmv : ∀ x ∈ Icc (0 : ℝ) 1, |v'' x - v'' (-x)| ≤ C * (x - -x) := fun x hx => by
    have hsub : Icc (-x) x ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (by linarith [hx.2]) hx.2
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := v'') (f' := v''') (C := C)
      (fun y hy => (hv'' y (hsub hy)).hasDerivWithinAt)
      (fun y hy => by simpa [Real.norm_eq_abs] using hC y (hsub ⟨hy.1, hy.2.le⟩)) x
      ⟨by linarith [hx.1], le_rfl⟩
    simpa [Real.norm_eq_abs] using this
  set φ : ℝ → ℝ := fun x => v x - v (-x) - x * (v' x + v' (-x)) with hφ
  have hφd : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ (-(x * (v'' x - v'' (-x)))) x := fun x hx => by
    have h1 := hv x (hpos x hx)
    have h2 : HasDerivAt (fun y => v (-y)) (-v' (-x)) x := by
      simpa [Function.comp_def] using HasDerivAt.comp x (hv (-x) (hneg x hx)) (hasDerivAt_neg x)
    have h3 := hv' x (hpos x hx)
    have h4 : HasDerivAt (fun y => v' (-y)) (-v'' (-x)) x := by
      simpa [Function.comp_def] using HasDerivAt.comp x (hv' (-x) (hneg x hx)) (hasDerivAt_neg x)
    have := (h1.fun_sub h2).fun_sub ((hasDerivAt_id' x).fun_mul (h3.fun_add h4))
    convert this using 1
    ring
  -- compare `± φ` with `2 C x³ / 3` on `[0, 1]`
  have hcmp : ∀ s : ℝ, s = 1 ∨ s = -1 → s * φ 1 ≤ 2 * C / 3 := by
    intro s hs
    have hs2 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    set g : ℝ → ℝ := fun x => s * φ x - 2 * C * x ^ 3 / 3
    have hgd : ∀ x ∈ Icc (0 : ℝ) 1,
        HasDerivAt g (s * -(x * (v'' x - v'' (-x))) - 2 * C * x ^ 2) x := fun x hx => by
      have := ((hφd x hx).const_mul s).sub (((hasDerivAt_pow 3 x).const_mul (2 * C)).div_const 3)
      convert this using 1
      push_cast
      ring
    have hanti : AntitoneOn g (Icc 0 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
        (fun x hx => (hgd x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hgd x (interior_subset hx)).hasDerivWithinAt) fun x hx => ?_
      have hx := interior_subset hx
      have hm := hmv x hx
      have hb : s * -(x * (v'' x - v'' (-x))) ≤ |x| * |v'' x - v'' (-x)| := by
        calc s * -(x * (v'' x - v'' (-x))) ≤ |s * -(x * (v'' x - v'' (-x)))| := le_abs_self _
          _ = |x| * |v'' x - v'' (-x)| := by rw [abs_mul, abs_neg, abs_mul, hs2, one_mul]
      rw [abs_of_nonneg hx.1] at hb
      nlinarith [mul_le_mul_of_nonneg_left hm hx.1]
    have h01 := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    simp only [g, hφ] at h01
    norm_num at h01
    simp only [hφ]
    linarith
  have hφ1 : φ 1 = v 1 - v (-1) - (v' 1 + v' (-1)) := by simp [hφ]
  rw [← hφ1, abs_le]
  constructor
  · linarith [hcmp (-1) (Or.inr rfl)]
  · linarith [hcmp 1 (Or.inl rfl)]

/-- The uniform law on the signs `±1` averages a function over `1` and `-1`. -/
theorem integral_units_uniformOn_eq (f : ℤˣ → ℝ) :
    ∫ u, f u ∂(uniformOn (univ : Set ℤˣ)) = (f 1 + f (-1)) / 2 := by
  have hs : ∀ u : ℤˣ, (uniformOn (univ : Set ℤˣ)).real {u} = 1 / 2 := fun u => by
    rw [Measure.real, uniformOn_univ]
    simp [Fintype.card_units_int]
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by
    ext u; simp [Int.units_eq_one_or]
  rw [integral_fintype Integrable.of_finite]
  simp only [hs, huniv]
  rw [Finset.sum_pair (by decide)]
  simp only [smul_eq_mul]
  ring

/-- **Approximate integration by parts for a random sign (Talagrand (4.199)–(4.200)).** For a
uniform sign `η`, if `v`, `v'`, `v''` have derivatives `v'`, `v''`, `v'''` on `[-1, 1]` and
`|v'''| ≤ C` there, then `|E η v(η) - E v'(η)| ≤ C / 3`. -/
theorem abs_integral_units_mul_sub_integral_deriv_le {v v' v'' v''' : ℝ → ℝ} {C : ℝ}
    (hv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt v (v' x) x)
    (hv' : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt v' (v'' x) x)
    (hv'' : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt v'' (v''' x) x)
    (hC : ∀ x ∈ Icc (-1 : ℝ) 1, |v''' x| ≤ C) :
    |∫ u, ((u : ℤ) : ℝ) * v ((u : ℤ) : ℝ) ∂(uniformOn (univ : Set ℤˣ)) -
        ∫ u, v' ((u : ℤ) : ℝ) ∂(uniformOn (univ : Set ℤˣ))| ≤ C / 3 := by
  rw [integral_units_uniformOn_eq, integral_units_uniformOn_eq]
  have := abs_sub_sub_add_le_of_hasDerivAt_three hv hv' hv'' hC
  have e : ((((1 : ℤˣ) : ℤ) : ℝ) * v (((1 : ℤˣ) : ℤ) : ℝ) +
      (((-1 : ℤˣ) : ℤ) : ℝ) * v (((-1 : ℤˣ) : ℤ) : ℝ)) / 2 -
      (v' (((1 : ℤˣ) : ℤ) : ℝ) + v' (((-1 : ℤˣ) : ℤ) : ℝ)) / 2 =
      (v 1 - v (-1) - (v' 1 + v' (-1))) / 2 := by
    push_cast; ring
  rw [e, abs_div, abs_two]
  linarith

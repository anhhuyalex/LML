/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.GraphicalModel.PottsFerromagnet
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.SlopeNat
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Artanh
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh

/-!
# The Ising ferromagnet from the Potts ferromagnet (`q = 2`)

Krzakala–Zdeborová, Exercise 6.2. With `q = 2` and `χ_± = (1 ± m)/2` the belief propagation
fixed-point equation of the ferromagnetic ansatz (6.11) reads
`m = -((cosh(β/2) + m sinh(β/2))^n - (cosh(β/2) - m sinh(β/2))^n) /
  ((cosh(β/2) + m sinh(β/2))^n + (cosh(β/2) - m sinh(β/2))^n)`, `n = d - 1`
(`Potts.two_mul_rhs_sub_one`); the printed (6.25) has `cosh β` in the second numerator term where
`cosh (β/2)` is meant.
-/

@[expose] public section

open Real

namespace Potts

/-- `e^{-β/2} (cosh (β/2) ∓ m sinh (β/2))` is the Potts message factor
`1 - (1 - e^{-β}) (1 ± m)/2`. -/
theorem one_sub_mul_eq_exp_mul_cosh_sinh (β m : ℝ) :
    1 - (1 - Real.exp (-β)) * ((1 + m) / 2) =
      Real.exp (-(β / 2)) * (Real.cosh (β / 2) - m * Real.sinh (β / 2)) := by
  have h : Real.exp (-β) = Real.exp (-(β / 2)) * Real.exp (-(β / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (β / 2) * Real.exp (-(β / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  rw [Real.cosh_eq, Real.sinh_eq, h]
  linear_combination (-(1 / 2) : ℝ) * (1 - m) * h2

/-- **Exercise 6.2 (a), (6.25)**: for `q = 2` and `a = (1 + m)/2`, twice the right hand side of
(6.11) minus one is the hyperbolic expression of (6.25) (with `cosh (β/2)`, see errata). -/
theorem two_mul_rhs_sub_one (β m : ℝ) (hm : |m| ≤ 1) (n : ℕ) :
    2 * ((1 - (1 - Real.exp (-β)) * ((1 + m) / 2)) ^ n /
        ((1 - (1 - Real.exp (-β)) * ((1 + m) / 2)) ^ n +
          ((2 : ℝ) - 1) *
            (1 - (1 - Real.exp (-β)) * ((1 - (1 + m) / 2) / ((2 : ℝ) - 1))) ^ n)) - 1 =
      -((Real.cosh (β / 2) + m * Real.sinh (β / 2)) ^ n -
          (Real.cosh (β / 2) - m * Real.sinh (β / 2)) ^ n) /
        ((Real.cosh (β / 2) + m * Real.sinh (β / 2)) ^ n +
          (Real.cosh (β / 2) - m * Real.sinh (β / 2)) ^ n) := by
  have hA := one_sub_mul_eq_exp_mul_cosh_sinh β m
  have hB : 1 - (1 - Real.exp (-β)) * ((1 - (1 + m) / 2) / ((2 : ℝ) - 1)) =
      Real.exp (-(β / 2)) * (Real.cosh (β / 2) + m * Real.sinh (β / 2)) := by
    have := one_sub_mul_eq_exp_mul_cosh_sinh β (-m)
    rw [show (1 - (1 + m) / 2) / ((2 : ℝ) - 1) = (1 + -m) / 2 by norm_num; ring]
    rw [this]; ring
  have habs : |Real.sinh (β / 2)| < Real.cosh (β / 2) := by
    rw [abs_lt]; constructor
    · have := Real.cosh_eq (β / 2); have := Real.sinh_eq (β / 2)
      have := Real.exp_pos (-(β / 2)); have := Real.exp_pos (β / 2); linarith
    · have := Real.cosh_eq (β / 2); have := Real.sinh_eq (β / 2)
      have := Real.exp_pos (-(β / 2)); have := Real.exp_pos (β / 2); linarith
  have hms : |m * Real.sinh (β / 2)| < Real.cosh (β / 2) := by
    rw [abs_mul]
    calc |m| * |Real.sinh (β / 2)| ≤ 1 * |Real.sinh (β / 2)| :=
          mul_le_mul_of_nonneg_right hm (abs_nonneg _)
      _ < _ := by rwa [one_mul]
  have hP : 0 < Real.cosh (β / 2) + m * Real.sinh (β / 2) := by
    have := (abs_lt.mp hms).1; linarith
  have hQ : 0 < Real.cosh (β / 2) - m * Real.sinh (β / 2) := by
    have := (abs_lt.mp hms).2; linarith
  rw [hA, hB, show ((2 : ℝ) - 1) = 1 by norm_num, one_mul, mul_pow, mul_pow]
  have hE : 0 < Real.exp (-(β / 2)) ^ n := pow_pos (Real.exp_pos _) n
  have hPn := pow_pos hP n
  have hQn := pow_pos hQ n
  field_simp
  ring

/-- Multiple-angle formula for `artanh`: for `|x| < 1`,
`tanh (n artanh x) = ((1 + x)^n - (1 - x)^n) / ((1 + x)^n + (1 - x)^n)`. -/
theorem tanh_nat_mul_artanh {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) (n : ℕ) :
    Real.tanh (n * Real.artanh x) =
      ((1 + x) ^ n - (1 - x) ^ n) / ((1 + x) ^ n + (1 - x) ^ n) := by
  have h1 : 0 < 1 + x := by linarith [hx.1]
  have h2 : 0 < 1 - x := by linarith [hx.2]
  have hu : 0 < (1 + x) / (1 - x) := div_pos h1 h2
  set r := Real.sqrt ((1 + x) / (1 - x)) with hr
  have hrpos : 0 < r := Real.sqrt_pos.mpr hu
  have hr2 : r ^ 2 = (1 + x) / (1 - x) := Real.sq_sqrt hu.le
  have hexp : Real.exp (n * Real.artanh x) = r ^ n := by
    rw [Real.exp_nat_mul, Real.exp_artanh hx]
  have hexp' : Real.exp (-(n * Real.artanh x)) = (r ^ n)⁻¹ := by
    rw [Real.exp_neg, hexp]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, hexp, hexp']
  have hrn : 0 < r ^ n := pow_pos hrpos n
  have hrr : (r ^ n) ^ 2 = (1 + x) ^ n / (1 - x) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul, hr2, div_pow]
  have h2n : 0 < (1 - x) ^ n := pow_pos h2 n
  have key : (r ^ n) ^ 2 * (1 - x) ^ n = (1 + x) ^ n := by
    rw [hrr]; field_simp
  field_simp
  rw [← key]
  ring

/-- **Exercise 6.2 (a), (6.26)**: the right hand side of (6.25) is
`-tanh (n artanh (m tanh (β/2)))`. -/
theorem neg_tanh_nat_mul_artanh (β m : ℝ) (hm : |m| ≤ 1) (n : ℕ) :
    -((Real.cosh (β / 2) + m * Real.sinh (β / 2)) ^ n -
          (Real.cosh (β / 2) - m * Real.sinh (β / 2)) ^ n) /
        ((Real.cosh (β / 2) + m * Real.sinh (β / 2)) ^ n +
          (Real.cosh (β / 2) - m * Real.sinh (β / 2)) ^ n) =
      -Real.tanh (n * Real.artanh (m * Real.tanh (β / 2))) := by
  have hc : 0 < Real.cosh (β / 2) := Real.cosh_pos _
  have ht : |Real.tanh (β / 2)| < 1 := by
    rw [abs_lt]; exact ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
  have hx : m * Real.tanh (β / 2) ∈ Set.Ioo (-1 : ℝ) 1 := by
    have : |m * Real.tanh (β / 2)| < 1 := by
      rw [abs_mul]
      calc |m| * |Real.tanh (β / 2)| ≤ 1 * |Real.tanh (β / 2)| :=
            mul_le_mul_of_nonneg_right hm (abs_nonneg _)
        _ < 1 := by rwa [one_mul]
    exact abs_lt.mp this
  rw [tanh_nat_mul_artanh hx]
  have hP : Real.cosh (β / 2) + m * Real.sinh (β / 2) =
      Real.cosh (β / 2) * (1 + m * Real.tanh (β / 2)) := by
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp
  have hQ : Real.cosh (β / 2) - m * Real.sinh (β / 2) =
      Real.cosh (β / 2) * (1 - m * Real.tanh (β / 2)) := by
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp
  have h1 : 0 < (1 + m * Real.tanh (β / 2)) ^ n := pow_pos (by linarith [hx.1]) n
  have h2 : 0 < (1 - m * Real.tanh (β / 2)) ^ n := pow_pos (by linarith [hx.2]) n
  have h3 : 0 < Real.cosh (β / 2) ^ n := pow_pos hc n
  rw [hP, hQ, mul_pow, mul_pow]
  field_simp

/-- **Exercise 6.2 (a), (6.25)–(6.26)**: for `q = 2` and `a = (1 + m)/2` the ferromagnetic belief
propagation fixed-point equation (6.11) is `m = -tanh (n artanh (m tanh (β/2)))`, `n = d - 1`. -/
theorem ising_bp_iff (β m : ℝ) (hm : |m| ≤ 1) (n : ℕ) :
    (1 + m) / 2 * ((1 - (1 - Real.exp (-β)) * ((1 + m) / 2)) ^ n +
        ((2 : ℝ) - 1) * (1 - (1 - Real.exp (-β)) *
          ((1 - (1 + m) / 2) / ((2 : ℝ) - 1))) ^ n) =
      (1 - (1 - Real.exp (-β)) * ((1 + m) / 2)) ^ n ↔
    m = -Real.tanh (n * Real.artanh (m * Real.tanh (β / 2))) := by
  have hrhs := two_mul_rhs_sub_one β m hm n
  rw [neg_tanh_nat_mul_artanh β m hm n] at hrhs
  rw [← hrhs]
  have hA : 0 < 1 - (1 - Real.exp (-β)) * ((1 + m) / 2) := by
    rw [one_sub_mul_eq_exp_mul_cosh_sinh]
    refine mul_pos (Real.exp_pos _) ?_
    have habs : |Real.sinh (β / 2)| < Real.cosh (β / 2) := by
      rw [abs_lt]
      have := Real.cosh_eq (β / 2); have := Real.sinh_eq (β / 2)
      have := Real.exp_pos (-(β / 2)); have := Real.exp_pos (β / 2)
      constructor <;> linarith
    have : |m * Real.sinh (β / 2)| < Real.cosh (β / 2) := by
      rw [abs_mul]
      calc |m| * |Real.sinh (β / 2)| ≤ 1 * |Real.sinh (β / 2)| :=
            mul_le_mul_of_nonneg_right hm (abs_nonneg _)
        _ < _ := by rwa [one_mul]
    linarith [(abs_lt.mp this).2]
  have hB : 0 < 1 - (1 - Real.exp (-β)) * ((1 - (1 + m) / 2) / ((2 : ℝ) - 1)) := by
    have := one_sub_mul_eq_exp_mul_cosh_sinh β (-m)
    rw [show (1 - (1 + m) / 2) / ((2 : ℝ) - 1) = (1 + -m) / 2 by norm_num; ring, this]
    refine mul_pos (Real.exp_pos _) ?_
    have habs : |Real.sinh (β / 2)| < Real.cosh (β / 2) := by
      rw [abs_lt]
      have := Real.cosh_eq (β / 2); have := Real.sinh_eq (β / 2)
      have := Real.exp_pos (-(β / 2)); have := Real.exp_pos (β / 2)
      constructor <;> linarith
    have : |(-m) * Real.sinh (β / 2)| < Real.cosh (β / 2) := by
      rw [abs_mul, abs_neg]
      calc |m| * |Real.sinh (β / 2)| ≤ 1 * |Real.sinh (β / 2)| :=
            mul_le_mul_of_nonneg_right hm (abs_nonneg _)
        _ < _ := by rwa [one_mul]
    linarith [(abs_lt.mp this).2]
  have hD := add_pos (pow_pos hA n) (mul_pos (by norm_num : (0 : ℝ) < 2 - 1) (pow_pos hB n))
  generalize (1 - (1 - Real.exp (-β)) * ((1 + m) / 2)) ^ n = An at hD ⊢
  generalize (2 - 1 : ℝ) * (1 - (1 - Real.exp (-β)) *
    ((1 - (1 + m) / 2) / ((2 : ℝ) - 1))) ^ n = Bn at hD ⊢
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    field_simp at h
    linarith

/-- **Exercise 6.2 (b), (6.27)**: the Bethe–Peierls map of the Potts ferromagnet at
`q = 2`, `d = n + 1`, `β = -2 β_MF / d`, tends as `d → ∞` to the Curie–Weiss map
`m ↦ tanh (β_MF m)`. -/
theorem tendsto_ising_bp_map (βMF m : ℝ) :
    Filter.Tendsto
      (fun n : ℕ => -Real.tanh (n * Real.artanh (m * Real.tanh (-2 * βMF / ((n : ℝ) + 1) / 2))))
      Filter.atTop (nhds (Real.tanh (βMF * m))) := by
  have hf : HasDerivAt (fun y => Real.artanh (m * Real.tanh y)) m 0 := by
    have h1 : HasDerivAt (fun y => m * Real.tanh y) (m * (1 - Real.tanh 0 ^ 2)) 0 :=
      (Real.hasDerivAt_tanh 0).const_mul m
    have h2 := (Real.hasDerivAt_artanh (x := m * Real.tanh 0) (by simp)).comp (0 : ℝ) h1
    simp only [Real.tanh_zero, mul_zero, sq, sub_zero, mul_one, inv_one, one_mul] at h2
    exact h2
  have hlim := hf.tendsto_nat_mul_div_add_one (by simp) (-βMF)
  have := (Real.continuous_tanh.tendsto _).comp hlim
  have h3 := this.neg
  rw [show -Real.tanh (m * -βMF) = Real.tanh (βMF * m) by
    rw [← Real.tanh_neg]; ring_nf] at h3
  refine h3.congr fun n => ?_
  simp only [Function.comp]
  congr 3
  ring_nf

/-- **The `q = 2` Potts update is the Ising update** (4.2) with the coupling `J = -β/2`:
`e^{-β 1[s = t]} ∝ e^{-(β/2) s t}`, and with no field the cavity magnetization of `n` equal
incoming messages `m` is `tanh (n artanh (m tanh J))`
(`SimpleGraph.cavityMagnetization_eq_tanh`). -/
theorem neg_tanh_nat_mul_artanh_eq_ising (β m : ℝ) (n : ℕ) :
    -Real.tanh (n * Real.artanh (m * Real.tanh (β / 2))) =
      Real.tanh (n * Real.artanh (m * Real.tanh (-(β / 2)))) := by
  rw [Real.tanh_neg, mul_neg, Real.artanh_neg_eq_neg_artanh, mul_neg, Real.tanh_neg]

end Potts

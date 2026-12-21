/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Derivative, cubic lower bound and logarithm identity of the inverse hyperbolic tangent -/

@[expose] public section

open Filter Set Topology

namespace Real

/-- The derivative of the inverse hyperbolic tangent on `(-1, 1)`. Adapted from TauCeti's
`Real.hasDerivAt_artanh` in `TauCeti/Analysis/SpecialFunctions/Artanh.lean`. -/
theorem hasDerivAt_artanh {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt Real.artanh (1 - x ^ 2)⁻¹ x := by
  have hx₁ : (-1 : ℝ) < x := hx.1
  have hx₂ : x < 1 := hx.2
  have hsub : (1 : ℝ) - x ≠ 0 := (sub_pos.2 hx₂).ne'
  have hadd : (1 : ℝ) + x ≠ 0 := (show 0 < 1 + x by linarith).ne'
  have hpos : (0 : ℝ) < (1 + x) / (1 - x) := div_pos (by linarith) (by linarith)
  have hnum : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
  have hden : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have hquot : HasDerivAt (fun y : ℝ => (1 + y) / (1 - y))
      ((1 * (1 - x) - (1 + x) * -1) / (1 - x) ^ 2) x := hnum.div hden hsub
  have hlog : HasDerivAt (fun y : ℝ => Real.log ((1 + y) / (1 - y)))
      ((1 * (1 - x) - (1 + x) * -1) / (1 - x) ^ 2 / ((1 + x) / (1 - x))) x :=
    hquot.log hpos.ne'
  have hfactor : (1 : ℝ) - x ^ 2 = (1 - x) * (1 + x) := by ring
  have hval : 1 / 2 * ((1 * (1 - x) - (1 + x) * -1) / (1 - x) ^ 2 / ((1 + x) / (1 - x)))
      = (1 - x ^ 2)⁻¹ := by
    rw [hfactor]
    field_simp
    ring
  have hhalf : HasDerivAt (fun y : ℝ => 1 / 2 * Real.log ((1 + y) / (1 - y)))
      (1 - x ^ 2)⁻¹ x := hval ▸ hlog.const_mul (1 / 2 : ℝ)
  refine hhalf.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact Real.artanh_eq_half_log (Ioo_subset_Icc_self hy)

/-- The cubic lower bound for the inverse hyperbolic tangent on `[0, 1)`.
Adapted from TauCeti's `Real.add_pow_three_div_three_le_artanh`. Here the bound follows
by comparing derivatives on the interval. -/
theorem add_pow_three_div_three_le_artanh {x : ℝ} (hx : 0 ≤ x) (hx₁ : x < 1) :
    x + x ^ 3 / 3 ≤ artanh x := by
  let f (y : ℝ) := artanh y - (y + y ^ 3 / 3)
  have hd {y : ℝ} (hy : y ∈ Icc 0 x) :
      HasDerivAt f ((1 - y ^ 2)⁻¹ - (1 + y ^ 2)) y := by
    have h₁ : y ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hy.1], hy.2.trans_lt hx₁⟩
    have hp : HasDerivAt (fun z : ℝ => z + z ^ 3 / 3) (1 + y ^ 2) y := by
      convert (hasDerivAt_id' y).fun_add ((hasDerivAt_pow 3 y).div_const 3) using 1
      norm_num
    exact (hasDerivAt_artanh h₁).fun_sub hp
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) x)
    (fun y hy => (hd hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd (interior_subset hy)).differentiableAt.differentiableWithinAt)
    (fun y hy => by
      have hy' := interior_subset hy
      have hpos : 0 < 1 - y ^ 2 := by
        nlinarith [mul_pos (sub_pos.mpr (hy'.2.trans_lt hx₁)) (by linarith [hy'.1] : 0 < 1 + y)]
      rw [(hd hy').deriv, sub_nonneg, ← one_div, le_div_iff₀ hpos]
      nlinarith [sq_nonneg (y ^ 2)])
  have h := hm (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  simpa only [f, artanh_zero, zero_pow (by decide : (3 : ℕ) ≠ 0), zero_div, add_zero,
    sub_zero, sub_nonneg] using h

/-- The strict lower bound `x < artanh x` on `(0, 1)`, from `add_pow_three_div_three_le_artanh`.
Adapted from TauCeti's `Real.self_lt_artanh`. -/
theorem self_lt_artanh {x : ℝ} (hx : 0 < x) (hx₁ : x < 1) : x < artanh x := by
  linarith [add_pow_three_div_three_le_artanh hx.le hx₁, pow_pos hx 3]

/-- The derivative of `Real.artanh` on `(-1, 1)`, in `deriv` form. Adapted from TauCeti's
`Real.deriv_artanh`. -/
theorem deriv_artanh {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    deriv artanh x = (1 - x ^ 2)⁻¹ :=
  (hasDerivAt_artanh hx).deriv

/-- `Real.artanh` is continuous on `(-1, 1)`. Adapted from TauCeti's `Real.continuousOn_artanh`. -/
theorem continuousOn_artanh : ContinuousOn artanh (Ioo (-1 : ℝ) 1) := fun _ hx =>
  (hasDerivAt_artanh hx).continuousAt.continuousWithinAt

/-- `Real.artanh` is strictly convex on `[0, 1)`: its derivative `(1 - x ^ 2)⁻¹` is strictly
increasing there. Adapted from TauCeti's `Real.strictConvexOn_artanh`. -/
theorem strictConvexOn_artanh : StrictConvexOn ℝ (Ico 0 1) artanh := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ico 0 1)
    (continuousOn_artanh.mono fun x hx => ⟨by linarith [hx.1], hx.2⟩) ?_
  rw [interior_Ico]
  intro x hx y hy hxy
  rw [deriv_artanh ⟨by linarith [hx.1], hx.2⟩, deriv_artanh ⟨by linarith [hy.1], hy.2⟩]
  exact (inv_lt_inv₀ (by nlinarith [hx.1, hx.2]) (by nlinarith [hy.1, hy.2])).2
    (by nlinarith [hx.1])

/-- The slope `artanh x / x` is strictly increasing on `(0, 1)`. Adapted from TauCeti's
`Real.strictMonoOn_artanh_div`. -/
theorem strictMonoOn_artanh_div :
    StrictMonoOn (fun x => artanh x / x) (Ioo 0 1) := by
  intro x hx y hy hxy
  have hconv := strictConvexOn_artanh.2 ⟨le_rfl, zero_lt_one⟩ ⟨hy.1.le, hy.2⟩ hy.1.ne
    (sub_pos.2 ((div_lt_one hy.1).2 hxy)) (div_pos hx.1 hy.1) (by ring)
  have hpt : (1 - x / y) • (0 : ℝ) + (x / y) • y = x := by
    simp only [smul_eq_mul, mul_zero, zero_add]
    exact div_mul_cancel₀ x hy.1.ne'
  rw [hpt, artanh_zero, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at hconv
  have hmul : artanh x * y < artanh y * x :=
    (mul_lt_mul_of_pos_right hconv hy.1).trans_eq
      (by rw [mul_right_comm, div_mul_cancel₀ _ hy.1.ne', mul_comm])
  exact (div_lt_div_iff₀ hx.1 hy.1).2 hmul

/-- The inverse hyperbolic tangent is odd (on all of `ℝ`, junk values included). -/
theorem artanh_neg_eq_neg_artanh (x : ℝ) : artanh (-x) = -artanh x := by
  have h : (1 + -x) / (1 - -x) = ((1 + x) / (1 - x))⁻¹ := by
    rw [inv_div, ← sub_eq_add_neg, sub_neg_eq_add]
  rw [artanh, artanh, h, sqrt_inv, log_inv]

/-- `log (1 + x)` splits into an even part and the odd part `artanh x`. -/
theorem log_one_add_eq_log_one_sub_sq_div_two_add_artanh {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    log (1 + x) = log (1 - x ^ 2) / 2 + artanh x := by
  have h₁ : (1 : ℝ) - x ≠ 0 := (sub_pos.2 hx.2).ne'
  have h₂ : (1 : ℝ) + x ≠ 0 := (show 0 < 1 + x by linarith [hx.1]).ne'
  rw [artanh_eq_half_log (Ioo_subset_Icc_self hx), log_div h₂ h₁,
    show 1 - x ^ 2 = (1 - x) * (1 + x) by ring, log_mul h₁ h₂]
  ring

@[fun_prop]
theorem measurable_artanh : Measurable artanh :=
  measurable_log.comp (((measurable_const.add measurable_id).div
    (measurable_const.sub measurable_id)).sqrt)

/-- `artanh (t * tanh x)` has argument in `(-1, 1)` when `|t| ≤ 1`. -/
theorem mul_tanh_mem_Ioo {t : ℝ} (ht : |t| ≤ 1) (x : ℝ) : t * tanh x ∈ Ioo (-1 : ℝ) 1 := by
  refine abs_lt.1 ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans_lt (abs_tanh_lt_one x)

theorem hasDerivAt_artanh_mul_tanh {t : ℝ} (ht : |t| ≤ 1) (x : ℝ) :
    HasDerivAt (fun x => artanh (t * tanh x))
      ((1 - (t * tanh x) ^ 2)⁻¹ * (t * (1 - tanh x ^ 2))) x :=
  HasDerivAt.comp (h₂ := artanh) x (hasDerivAt_artanh (mul_tanh_mem_Ioo ht x))
    ((hasDerivAt_tanh x).const_mul t)

/-- For `0 ≤ t ≤ 1` the message function `x ↦ artanh (t * tanh x)` is monotone. -/
theorem monotone_artanh_mul_tanh {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Monotone fun x => artanh (t * tanh x) := by
  have habs : |t| ≤ 1 := abs_le.2 ⟨by linarith, ht1⟩
  refine monotone_of_hasDerivAt_nonneg (hasDerivAt_artanh_mul_tanh habs) fun x => ?_
  have hy := mul_tanh_mem_Ioo habs x
  have hz := abs_lt.1 (abs_tanh_lt_one x)
  exact mul_nonneg (inv_nonneg.2 (by nlinarith [hy.1, hy.2]))
    (mul_nonneg ht (by nlinarith [hz.1, hz.2]))

/-- For `0 ≤ t ≤ 1` the message function `x ↦ artanh (t * tanh x)` is concave on `[0, ∞)`. -/
theorem concaveOn_artanh_mul_tanh {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ConcaveOn ℝ (Ici 0) fun x => artanh (t * tanh x) := by
  have habs : |t| ≤ 1 := abs_le.2 ⟨by linarith, ht1⟩
  have hd := hasDerivAt_artanh_mul_tanh habs
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx y hy hxy => ?_
  rw [interior_Ici, Set.mem_Ioi] at hx hy
  rw [(hd x).deriv, (hd y).deriv]
  have h0 : 0 ≤ tanh x := Real.tanh_nonneg hx.le
  have hz : tanh x ≤ tanh y := Real.strictMono_tanh.monotone hxy
  set a := tanh x with ha
  set b := tanh y with hb
  have ha1 : a < 1 := (abs_lt.1 (abs_tanh_lt_one x)).2
  have hb1 : b < 1 := (abs_lt.1 (abs_tanh_lt_one y)).2
  have hb0 : 0 ≤ b := h0.trans hz
  have htb : t * b < 1 := (mul_le_of_le_one_left hb0 ht1).trans_lt hb1
  have hta : t * a ≤ t * b := mul_le_mul_of_nonneg_left hz ht
  have hta0 : 0 ≤ t * a := mul_nonneg ht h0
  have hpa : 0 < 1 - (t * a) ^ 2 := by nlinarith
  have hpb : 0 < 1 - (t * b) ^ 2 := by nlinarith
  rw [inv_mul_eq_div, inv_mul_eq_div, div_le_div_iff₀ hpb hpa]
  have hsq : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ h0 hz 2
  have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht ht1
  nlinarith [mul_nonneg ht (mul_nonneg (sub_nonneg.2 ht2) (sub_nonneg.2 hsq))]

/-- **The message function** `x ↦ artanh (t * tanh x)` of a coupling is `|t|`-Lipschitz. -/
theorem lipschitzWith_artanh_mul_tanh {t : ℝ} (ht : |t| ≤ 1) :
    LipschitzWith ‖t‖₊ fun x => artanh (t * tanh x) := by
  have hd := hasDerivAt_artanh_mul_tanh ht
  refine lipschitzWith_of_nnNorm_deriv_le (fun x => (hd x).differentiableAt) fun x => ?_
  rw [(hd x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have hy := mul_tanh_mem_Ioo ht x
  have hpos : 0 < 1 - (t * tanh x) ^ 2 := by nlinarith [hy.1, hy.2]
  have hnum : 0 ≤ 1 - tanh x ^ 2 := by
    have := abs_lt.1 (abs_tanh_lt_one x)
    nlinarith [this.1, this.2]
  have hle : 1 - tanh x ^ 2 ≤ 1 - (t * tanh x) ^ 2 := by
    have h1 : t ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) ht
    rw [mul_pow]
    exact sub_le_sub_left (mul_le_of_le_one_left (sq_nonneg _) h1) _
  rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 hpos.le), abs_of_nonneg hnum,
    inv_mul_eq_div, div_le_iff₀ hpos]
  exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)

/-- `artanh (tanh a tanh b) = ½ (log cosh (a + b) - log cosh (a - b))`. -/
theorem artanh_tanh_mul_tanh (a b : ℝ) :
    artanh (tanh a * tanh b) = (log (cosh (a + b)) - log (cosh (a - b))) / 2 := by
  have h := mul_tanh_mem_Ioo (abs_tanh_lt_one a).le b
  have ha := (cosh_pos a).ne'
  have hb := (cosh_pos b).ne'
  have hfrac : (1 + tanh a * tanh b) / (1 - tanh a * tanh b) = cosh (a + b) / cosh (a - b) := by
    have h1 : 1 + tanh a * tanh b = cosh (a + b) / (cosh a * cosh b) := by
      rw [cosh_add, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
      field_simp
    have h2 : 1 - tanh a * tanh b = cosh (a - b) / (cosh a * cosh b) := by
      rw [cosh_sub, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
      field_simp
    rw [h1, h2, div_div_div_cancel_right₀ (mul_ne_zero ha hb)]
  rw [artanh_eq_half_log (Ioo_subset_Icc_self h), hfrac,
    log_div (cosh_pos _).ne' (cosh_pos _).ne']
  ring

/-- A message through a coupling `J` is no larger than `|J|`. -/
theorem abs_artanh_tanh_mul_tanh_le (J x : ℝ) : |artanh (tanh J * tanh x)| ≤ |J| := by
  have h := abs_log_cosh_sub_log_cosh_le (x + J) (x - J)
  rw [add_sub_sub_cancel, ← two_mul, abs_mul, Nat.abs_ofNat] at h
  rw [mul_comm, artanh_tanh_mul_tanh, abs_div, Nat.abs_ofNat, div_le_iff₀ two_pos, mul_comm |J|]
  exact h

/-- For a nonnegative coupling and a nonnegative field the message
`artanh (tanh J * tanh x)` lies between `0` and `J`. -/
theorem artanh_tanh_mul_tanh_mem_Icc {J x : ℝ} (hJ : 0 ≤ J) (hx : 0 ≤ x) :
    artanh (tanh J * tanh x) ∈ Set.Icc 0 J := by
  have h : ∀ y : ℝ, 0 ≤ y → 0 ≤ tanh y := fun y hy => by
    rw [tanh_eq_sinh_div_cosh]
    exact div_nonneg (sinh_nonneg_iff.2 hy) (cosh_pos y).le
  exact ⟨artanh_nonneg (mul_nonneg (h J hJ) (h x hx)),
    (le_abs_self _).trans ((abs_artanh_tanh_mul_tanh_le J x).trans_eq (abs_of_nonneg hJ))⟩

/-- **The zero-temperature limit of a message** (Krzakala--Zdeborová, Exercise 4.2):
`artanh (tanh (β J) tanh (β x(β))) / β → (|J + a| - |J - a|) / 2` as `β → ∞` when
`x(β) → a`. -/
theorem tendsto_artanh_tanh_mul_tanh_div_atTop (J : ℝ) {x : ℝ → ℝ} {a : ℝ}
    (hx : Tendsto x atTop (𝓝 a)) :
    Tendsto (fun β => artanh (tanh (β * J) * tanh (β * x β)) / β) atTop
      (𝓝 ((|J + a| - |J - a|) / 2)) := by
  refine (((tendsto_log_cosh_mul_div_atTop (tendsto_const_nhds.add hx)).sub
    (tendsto_log_cosh_mul_div_atTop (tendsto_const_nhds.sub hx))).div_const 2).congr fun β => ?_
  rw [artanh_tanh_mul_tanh, ← mul_add, ← mul_sub]
  ring

/-- `(|J + a| - |J - a|) / 2` is `a` clipped to `[-J, J]`. -/
theorem abs_add_sub_abs_sub_div_two {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {J : K} (hJ : 0 ≤ J) (a : K) :
    (|J + a| - |J - a|) / 2 = max (-J) (min a J) := by
  rw [div_eq_iff two_ne_zero]
  rcases le_total a (-J) with h | h
  · rw [min_eq_left (h.trans (neg_le_self hJ)), max_eq_left h,
      abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    ring
  rcases le_total a J with h' | h'
  · rw [min_eq_left h', max_eq_right h, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    ring
  · rw [min_eq_right h', max_eq_right (neg_le_self hJ), abs_of_nonneg (by linarith),
      abs_of_nonpos (by linarith)]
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
    rw [Real.exp_natCast_mul, Real.exp_artanh hx]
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

end Real

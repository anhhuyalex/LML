/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogCoshShift
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurieWeiss.SaddlePoint

/-!
# The replica-symmetric free entropy of the random field Ising model

Krzakala--Zdeborová, Sections 2.2.2 and 2.2.3. With i.i.d. fields `h ∼ μ` the replica computation
gives the action (the exponent of the integrand over the magnetization `m` and its conjugate `m̂`)

`G(m, m̂) = β m² / 2 - m̂ m + 𝔼 log (2 cosh (β h + m̂))`

and, after eliminating `m̂ = β m`, the replica-symmetric potential

`Φ_RS(m) = -β m² / 2 + 𝔼 log (2 cosh (β (h + m)))`.

Both are written out in every statement below. The notes write
`Φ(β, Δ) = extr_{m, m̂} G = extr_m Φ_RS`. What this file proves, for an arbitrary law `μ` of the
fields with a finite first moment (the notes take `μ = N(0, Δ)`):

* `SpinGlasses.critical_rfim_action_iff`: the two stationarity equations hold exactly when
  `m̂ = β m` and `m = 𝔼 tanh (β (h + m))` (the mean-field equation);
* `SpinGlasses.sSup_iInf_rfim_action_eq`: if `m*` maximizes `Φ_RS` then `m*` solves the mean-field
  equation and `sup_{m ∈ [-1, 1]} inf_{m̂} G = Φ_RS (m*)`, so "extr" is a supremum over `m` of an
  infimum over `m̂` (`G` is convex in `m̂`), as in the Curie--Weiss model;
* `SpinGlasses.exists_isMaxOn_rfim_rs_potential`: for `β > 0` such an `m*` exists;
* `SpinGlasses.exists_iInf_rfim_action_eq`: the large deviation function `inf_{m̂} G(m, m̂)` is
  attained at a solution of `m = 𝔼 tanh (β h + m̂)`;
* `SpinGlasses.iInf_rfim_action_dirac`: for a constant field it is the Curie--Weiss function
  `β m² / 2 + β h m + binEntropy ((1 + m) / 2)`;
* `SpinGlasses.eq_of_hasDerivAt_of_rfim_rs_potential_le` and
  `SpinGlasses.tendsto_integral_mul_tanh_mul_atTop`: the energy (2.2) and its zero-temperature
  limit (2.3).
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace SpinGlasses

variable {μ : Measure ℝ} {β m y : ℝ}

/-- **Stationary points of the action** (Krzakala--Zdeborová, Section 2.2.3): `∂G/∂m = 0` and
`∂G/∂m̂ = 0` hold exactly when `m̂ = β m` and `m = 𝔼 tanh (β (h + m))`. -/
theorem critical_rfim_action_iff (μ : Measure ℝ) (β m y : ℝ) :
    (β * m - y = 0 ∧ -m + ∫ h, Real.tanh (β * h + y) ∂μ = 0) ↔
      (y = β * m ∧ m = ∫ h, Real.tanh (β * (h + m)) ∂μ) := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain rfl : y = β * m := by linarith
    exact ⟨rfl, by simp only [mul_add]; linarith⟩
  · rintro ⟨rfl, h2⟩
    refine ⟨by ring, ?_⟩
    simp only [← mul_add]
    linarith

/-- Eliminating `m̂ = β m` turns the action into the replica-symmetric potential. -/
theorem rfim_action_mul_self (μ : Measure ℝ) (β m : ℝ) :
    β * m ^ 2 / 2 - β * m * m + ∫ h, Real.log (2 * Real.cosh (β * h + β * m)) ∂μ =
      -(β * m ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ := by
  simp only [mul_add]
  ring

/-- The derivative of the action in `m` is `β m - m̂`. -/
theorem hasDerivAt_rfim_action_left (μ : Measure ℝ) (β m y : ℝ) :
    HasDerivAt (fun m => β * m ^ 2 / 2 - y * m + ∫ h, Real.log (2 * Real.cosh (β * h + y)) ∂μ)
      (β * m - y) m := by
  have h := (((hasDerivAt_pow 2 m).const_mul β).div_const 2).sub ((hasDerivAt_id m).const_mul y)
  convert h.add_const (∫ h, Real.log (2 * Real.cosh (β * h + y)) ∂μ) using 1
  · simp
  · norm_num
    ring

section Integrable

variable [IsProbabilityMeasure μ]

/-- The derivative of the action in `m̂` is `-m + 𝔼 tanh (β h + m̂)`. -/
theorem hasDerivAt_rfim_action_right (hμ : Integrable id μ) (β m y : ℝ) :
    HasDerivAt (fun y => β * m ^ 2 / 2 - y * m + ∫ h, Real.log (2 * Real.cosh (β * h + y)) ∂μ)
      (-m + ∫ h, Real.tanh (β * h + y) ∂μ) y := by
  have hg : Integrable (fun h => β * h) μ := hμ.const_mul β
  have h1 := hasDerivAt_integral_log_two_mul_cosh_add hg y
  have h2 := ((hasDerivAt_id y).mul_const m).const_sub (β * m ^ 2 / 2)
  convert h2.add h1 using 1
  · ext y'
    simp only [Pi.add_apply, id]
  · simp

/-- The derivative of `Φ_RS` is `β (𝔼 tanh (β (h + m)) - m)`: its critical points solve the
mean-field equation `m = 𝔼 tanh (β (h + m))`. -/
theorem hasDerivAt_rfim_rs_potential (hμ : Integrable id μ) (β m : ℝ) :
    HasDerivAt (fun m => -(β * m ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ)
      (β * ((∫ h, Real.tanh (β * (h + m)) ∂μ) - m)) m := by
  have hg : Integrable (fun h => β * h) μ := hμ.const_mul β
  have h1 := (hasDerivAt_integral_log_two_mul_cosh_add hg (β * m)).comp m
    ((hasDerivAt_id m).const_mul β)
  have h2 := (((hasDerivAt_pow 2 m).const_mul β).div_const 2).neg
  convert h2.add h1 using 1
  · ext m'
    simp only [Pi.add_apply, Pi.neg_apply, Function.comp_apply, mul_add]
  · simp only [mul_add]
    simp
    ring

/-- **The action is minimal in `m̂` at a solution of `m = 𝔼 tanh (β h + m̂)`**: the tangent line of
the convex function `m̂ ↦ 𝔼 log (2 cosh (β h + m̂))` lies below its graph. -/
theorem rfim_action_le_of_integral_tanh_eq (hμ : Integrable id μ) {y₀ : ℝ}
    (hy : ∫ h, Real.tanh (β * h + y₀) ∂μ = m) (y : ℝ) :
    β * m ^ 2 / 2 - y₀ * m + ∫ h, Real.log (2 * Real.cosh (β * h + y₀)) ∂μ ≤
      β * m ^ 2 / 2 - y * m + ∫ h, Real.log (2 * Real.cosh (β * h + y)) ∂μ := by
  have := integral_log_two_mul_cosh_add_ge (hμ.const_mul β) y₀ y
  simp only [id] at this
  rw [hy] at this
  nlinarith

/-- The action is bounded below in `m̂` for `|m| ≤ 1`. -/
theorem bddBelow_range_rfim_action (hμ : Integrable id μ) (hm : |m| ≤ 1) :
    BddBelow (range fun y =>
      β * m ^ 2 / 2 - y * m + ∫ h, Real.log (2 * Real.cosh (β * h + y)) ∂μ) := by
  refine ⟨β * m ^ 2 / 2 - |β| * ∫ h, |h| ∂μ, ?_⟩
  rintro _ ⟨y, rfl⟩
  have hab : Integrable (fun h : ℝ => |h|) μ := hμ.abs
  have h1 : ∫ h, (|y| - |β| * |h|) ∂μ ≤ ∫ h, Real.log (2 * Real.cosh (β * h + y)) ∂μ := by
    refine integral_mono ((integrable_const _).sub (hab.const_mul _))
      (integrable_log_two_mul_cosh_add (hμ.const_mul β) y) fun h => ?_
    refine le_trans ?_ (Real.abs_le_log_two_mul_cosh _)
    have := abs_add_le (β * h + y) (-(β * h))
    simp only [abs_neg, abs_mul] at this
    rw [add_neg_cancel_comm] at this
    linarith
  rw [integral_sub (integrable_const _) (hab.const_mul _), integral_const, integral_const_mul]
    at h1
  simp only [probReal_univ, smul_eq_mul, one_mul] at h1
  have h2 : |y * m| ≤ |y| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hm
  have := le_abs_self (y * m)
  beta_reduce
  linarith

/-- Infimum over `m̂` is at most the value at `m̂ = β m`, i.e. `Φ_RS (m)`. -/
theorem iInf_rfim_action_le (hμ : Integrable id μ) (hm : |m| ≤ 1) :
    ⨅ y, (β * m ^ 2 / 2 - y * m + ∫ h, Real.log (2 * Real.cosh (β * h + y)) ∂μ) ≤
      -(β * m ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ := by
  rw [← rfim_action_mul_self]
  exact ciInf_le (bddBelow_range_rfim_action hμ hm) (β * m)

/-- **The large deviation function of the magnetization** (Krzakala--Zdeborová, Section 2.2.3):
for `|m| < 1` the infimum over `m̂` of the action is attained at some `m̂` with
`m = 𝔼 tanh (β h + m̂)`. -/
theorem exists_iInf_rfim_action_eq (hμ : Integrable id μ) (hm : |m| < 1) :
    ∃ y₀, ∫ h, Real.tanh (β * h + y₀) ∂μ = m ∧
      ⨅ y, (β * m ^ 2 / 2 - y * m + ∫ h, Real.log (2 * Real.cosh (β * h + y)) ∂μ) =
        β * m ^ 2 / 2 - y₀ * m + ∫ h, Real.log (2 * Real.cosh (β * h + y₀)) ∂μ := by
  obtain ⟨y₀, hy⟩ := exists_integral_tanh_add_eq (g := fun h => β * h)
    (hμ.const_mul β).aestronglyMeasurable hm
  refine ⟨y₀, hy, le_antisymm (ciInf_le (bddBelow_range_rfim_action hμ hm.le) y₀)
    (le_ciInf fun y => rfim_action_le_of_integral_tanh_eq hμ hy y)⟩

/-- **The replica-symmetric free entropy is the value of the extremum** (Krzakala--Zdeborová,
Section 2.2.3, (2.1)). If `m*` maximizes `Φ_RS (m) = -β m² / 2 + 𝔼 log (2 cosh (β (h + m)))`
over `ℝ`, then `m*` solves the mean-field equation `m = 𝔼 tanh (β (h + m))` and
`sup_{m ∈ [-1, 1]} inf_{m̂} (β m² / 2 - m̂ m + 𝔼 log (2 cosh (β h + m̂))) = Φ_RS (m*)`. -/
theorem sSup_iInf_rfim_action_eq (hμ : Integrable id μ) (hβ : β ≠ 0) {m' : ℝ}
    (hmax : IsMaxOn (fun m => -(β * m ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ)
      univ m') :
    m' = ∫ h, Real.tanh (β * (h + m')) ∂μ ∧
      sSup ((fun m => ⨅ y, (β * m ^ 2 / 2 - y * m +
        ∫ h, Real.log (2 * Real.cosh (β * h + y)) ∂μ)) '' Icc (-1 : ℝ) 1) =
        -(β * m' ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + m'))) ∂μ := by
  have hd := (hmax.isLocalMax univ_mem).hasDerivAt_eq_zero (hasDerivAt_rfim_rs_potential hμ β m')
  have hfix : ∫ h, Real.tanh (β * (h + m')) ∂μ = m' := by
    rcases mul_eq_zero.1 hd with h | h
    · exact absurd h hβ
    · linarith
  refine ⟨hfix.symm, ?_⟩
  have hm' : |m'| ≤ 1 := by
    rw [← hfix]
    simpa using norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun h => Real.tanh (β * (h + m'))) (C := 1)
      (Eventually.of_forall fun h => by simpa using (Real.abs_tanh_lt_one _).le)
  have hy : ∫ h, Real.tanh (β * h + β * m') ∂μ = m' := by simpa only [mul_add] using hfix
  have hle : ∀ m ∈ Icc (-1 : ℝ) 1, ⨅ y, (β * m ^ 2 / 2 - y * m +
      ∫ h, Real.log (2 * Real.cosh (β * h + y)) ∂μ) ≤
        -(β * m' ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + m'))) ∂μ := fun m hm =>
    (iInf_rfim_action_le hμ (abs_le.2 hm)).trans (hmax (mem_univ m))
  have hval : ⨅ y, (β * m' ^ 2 / 2 - y * m' + ∫ h, Real.log (2 * Real.cosh (β * h + y)) ∂μ) =
      -(β * m' ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + m'))) ∂μ := by
    refine le_antisymm (hle m' (abs_le.1 hm')) (le_ciInf fun y => ?_)
    rw [← rfim_action_mul_self]
    exact rfim_action_le_of_integral_tanh_eq hμ hy y
  refine le_antisymm (csSup_le ⟨_, m', abs_le.1 hm', rfl⟩ ?_) ?_
  · rintro _ ⟨m, hm, rfl⟩
    exact hle m hm
  · have hbdd : BddAbove ((fun m => ⨅ y, (β * m ^ 2 / 2 - y * m +
        ∫ h, Real.log (2 * Real.cosh (β * h + y)) ∂μ)) '' Icc (-1 : ℝ) 1) :=
      ⟨_, by rintro _ ⟨m, hm, rfl⟩; exact hle m hm⟩
    exact hval.ge.trans (le_csSup hbdd ⟨m', abs_le.1 hm', rfl⟩)

private theorem integrable_log_two_mul_cosh_mul_add (hμ : Integrable id μ) (β m : ℝ) :
    Integrable (fun h => Real.log (2 * Real.cosh (β * (h + m)))) μ := by
  have hg : Integrable (fun h : ℝ => β * h) μ := hμ.const_mul β
  simpa only [mul_add] using integrable_log_two_mul_cosh_add hg (β * m)

private theorem integral_log_two_mul_cosh_mul_add_le (hμ : Integrable id μ) (hβ : 0 ≤ β)
    (m : ℝ) :
    ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ ≤
      Real.log 2 + β * ∫ h, |h| ∂μ + β * |m| := by
  have hab : Integrable (fun h : ℝ => |h|) μ := hμ.abs
  have hi := integrable_log_two_mul_cosh_mul_add hμ β m
  have h1 := integral_mono hi (((integrable_const (Real.log 2 + β * |m|)).add
    (hab.const_mul β))) fun h => by
    refine (le_abs_self _).trans ((Real.abs_log_two_mul_cosh_le _).trans ?_)
    have := abs_add_le h m
    rw [abs_mul, abs_of_nonneg hβ]
    change _ ≤ Real.log 2 + β * |m| + β * |h|
    nlinarith [mul_le_mul_of_nonneg_left this hβ]
  simp only [Pi.add_apply] at h1
  rw [integral_add (integrable_const _) (hab.const_mul β), integral_const, integral_const_mul]
    at h1
  simp only [probReal_univ, smul_eq_mul, one_mul] at h1
  linarith

/-- **The replica-symmetric potential has a global maximizer** when `β > 0`; by
`sSup_iInf_rfim_action_eq` it solves the mean-field equation. -/
theorem exists_isMaxOn_rfim_rs_potential (hμ : Integrable id μ) (hβ : 0 < β) :
    ∃ m', IsMaxOn (fun m => -(β * m ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ)
      univ m' := by
  set Φ : ℝ → ℝ := fun m => -(β * m ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ
  have hcont : Continuous Φ :=
    continuous_iff_continuousAt.2 fun m => (hasDerivAt_rfim_rs_potential hμ β m).continuousAt
  set I := ∫ h, |h| ∂μ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun h => abs_nonneg h
  have hΦ0 : Real.log 2 ≤ ∫ h, Real.log (2 * Real.cosh (β * (h + 0))) ∂μ := by
    have : ∫ h : ℝ, Real.log 2 ∂μ ≤ ∫ h, Real.log (2 * Real.cosh (β * (h + 0))) ∂μ := by
      refine integral_mono (integrable_const _) (integrable_log_two_mul_cosh_mul_add hμ β 0)
        fun h => ?_
      rw [Real.log_two_mul_cosh]
      linarith [Real.log_cosh_nonneg (β * (h + 0))]
    simpa using this
  have hbig : ∀ m, 2 + 2 * I ≤ |m| → Φ m ≤ Φ 0 := fun m hm => by
    have h1 := integral_log_two_mul_cosh_mul_add_le hμ hβ.le m
    have h2 : I ≤ |m| * I := le_mul_of_one_le_left hI0 (by linarith)
    have h3 : 0 ≤ β * (m ^ 2 / 2 - |m| - I) := by
      refine mul_nonneg hβ.le ?_
      have : m ^ 2 = |m| ^ 2 := (sq_abs m).symm
      nlinarith [abs_nonneg m]
    simp only [Φ]
    nlinarith
  have hev : ∀ᶠ m in cocompact ℝ, Φ m ≤ Φ 0 := by
    refine Eventually.filter_mono cocompact_le_atBot_atTop ?_
    rw [eventually_sup]
    refine ⟨?_, ?_⟩
    · filter_upwards [eventually_le_atBot (-(2 + 2 * I))] with m hm
      exact hbig m (by rw [abs_of_neg (by linarith)]; linarith)
    · filter_upwards [eventually_ge_atTop (2 + 2 * I)] with m hm
      exact hbig m (by rw [abs_of_pos (by linarith)]; linarith)
  obtain ⟨x, hx⟩ := hcont.exists_forall_ge' 0 hev
  exact ⟨x, fun y _ => hx y⟩

/-- **Existence of the replica-symmetric solution** (Krzakala--Zdeborová, (2.1)): for `β > 0`
there is a solution `m*` of the mean-field equation `m = 𝔼 tanh (β (h + m))`, namely a global
maximizer of `Φ_RS`, and `sup_{m ∈ [-1, 1]} inf_{m̂} G(m, m̂) = Φ_RS (m*)`. No assumption on `m*`
is needed: the notes' "where `m*` will satisfy" is a conclusion here. -/
theorem exists_sSup_iInf_rfim_action_eq (hμ : Integrable id μ) (hβ : 0 < β) :
    ∃ m' : ℝ, m' = ∫ h, Real.tanh (β * (h + m')) ∂μ ∧
      sSup ((fun m => ⨅ y, (β * m ^ 2 / 2 - y * m +
        ∫ h, Real.log (2 * Real.cosh (β * h + y)) ∂μ)) '' Icc (-1 : ℝ) 1) =
        -(β * m' ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + m'))) ∂μ := by
  obtain ⟨m', hm'⟩ := exists_isMaxOn_rfim_rs_potential hμ hβ
  exact ⟨m', sSup_iInf_rfim_action_eq hμ hβ.ne' hm'⟩

/-- **The energy in the replica-symmetric picture** (Krzakala--Zdeborová, (2.2)): the derivative in
`β` of `Φ_RS` at a fixed magnetization `m` is `-m² / 2 + 𝔼 [(h + m) tanh (β (h + m))]`. -/
theorem hasDerivAt_rfim_rs_potential_beta (hμ : Integrable id μ) (m β₀ : ℝ) :
    HasDerivAt (fun β => -(β * m ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ)
      (-(m ^ 2 / 2) + ∫ h, (h + m) * Real.tanh (β₀ * (h + m)) ∂μ) β₀ := by
  have hcm : ∀ β : ℝ, Continuous fun h : ℝ => Real.log (2 * Real.cosh (β * (h + m))) := fun β =>
    Real.continuous_log_two_mul_cosh.comp (by fun_prop)
  have hmeas : Measurable fun h : ℝ => h + m := by fun_prop
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := β₀)
    (F := fun β h => Real.log (2 * Real.cosh (β * (h + m))))
    (F' := fun β h => (h + m) * Real.tanh (β * (h + m))) (s := univ) (bound := fun h => |h + m|)
    univ_mem (Eventually.of_forall fun β => (hcm β).aestronglyMeasurable)
    (integrable_log_two_mul_cosh_mul_add hμ β₀ m)
    (by fun_prop : Continuous fun h : ℝ => (h + m) * Real.tanh (β₀ * (h + m))).aestronglyMeasurable
    (Eventually.of_forall fun h β _ => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_tanh_lt_one _).le)
    (hμ.add (integrable_const m)).abs
    (Eventually.of_forall fun h β _ => by
      have := (Real.hasDerivAt_log_two_mul_cosh (β * (h + m))).comp β
        ((hasDerivAt_id β).mul_const (h + m))
      convert this using 1
      · rfl
      · simp [mul_comm])
  have h2 := ((hasDerivAt_id β₀).mul_const (m ^ 2 / 2)).neg.add hd.2
  convert h2 using 1
  · ext β
    simp only [Pi.add_apply, Pi.neg_apply, id]
    ring_nf
  · simp

/-- **Envelope formula for the energy**: if `V` is differentiable at `β₀`, lies above
`β ↦ Φ_RS (m)` (the free entropy `V = sup_m Φ_RS` does) and touches it at `β₀`, then
`V' (β₀) = -m² / 2 + 𝔼 [(h + m) tanh (β₀ (h + m))]`. With `m = m*` and `V = Φ(β, Δ)` this is
(2.2): `𝔼⟨e⟩ = -∂_β Φ = m*² / 2 - 𝔼 [(h + m*) tanh (β (h + m*))]`; differentiability of `m*(β)` is
not needed. -/
theorem eq_of_hasDerivAt_of_rfim_rs_potential_le (hμ : Integrable id μ) (m : ℝ) {V : ℝ → ℝ}
    {β₀ v : ℝ} (hV : HasDerivAt V v β₀)
    (hle : ∀ β, -(β * m ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ ≤ V β)
    (heq : V β₀ =
      -(β₀ * m ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β₀ * (h + m))) ∂μ) :
    v = -(m ^ 2 / 2) + ∫ h, (h + m) * Real.tanh (β₀ * (h + m)) ∂μ := by
  have hmax : IsLocalMax (fun β => (-(β * m ^ 2 / 2) +
      ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ) - V β) β₀ :=
    Filter.Eventually.of_forall fun β => by simp only [heq]; linarith [hle β]
  have := hmax.hasDerivAt_eq_zero ((hasDerivAt_rfim_rs_potential_beta hμ m β₀).sub hV)
  linarith

/-- **Zero temperature** (Krzakala--Zdeborová, (2.3)): for fixed `m`,
`𝔼 [(h + m) tanh (β (h + m))] → 𝔼 |h + m|` as `β → ∞`. -/
theorem tendsto_integral_mul_tanh_mul_atTop (hμ : Integrable id μ) (m : ℝ) :
    Tendsto (fun β : ℝ => ∫ h, (h + m) * Real.tanh (β * (h + m)) ∂μ) atTop
      (𝓝 (∫ h, |h + m| ∂μ)) := by
  have hint : Integrable (fun h => |h + m|) μ := (hμ.add (integrable_const m)).abs
  refine tendsto_integral_filter_of_dominated_convergence (fun h => |h + m|)
    (Eventually.of_forall fun β => (by fun_prop :
      Continuous fun h : ℝ => (h + m) * Real.tanh (β * (h + m))).aestronglyMeasurable)
    (Eventually.of_forall fun β => Eventually.of_forall fun h => ?_) hint
    (Eventually.of_forall fun h => Real.tendsto_mul_tanh_mul_atTop (h + m))
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_tanh_lt_one _).le

/-- **Curie--Weiss as the case of a constant field**: for the point mass `μ = δ_c` the infimum of
the action over `m̂` is the Curie--Weiss function `β m² / 2 + β c m + binEntropy ((1 + m) / 2)`
(`SpinGlasses.iInf_curieWeiss_action_eq` with the rescaled field `β c`). -/
theorem iInf_rfim_action_dirac (c : ℝ) (hm : |m| ≤ 1) :
    ⨅ y, (β * m ^ 2 / 2 - y * m +
        ∫ h, Real.log (2 * Real.cosh (β * h + y)) ∂(Measure.dirac c)) =
      β * m ^ 2 / 2 + β * c * m + Real.binEntropy ((1 + m) / 2) := by
  rw [← iInf_curieWeiss_action_eq (β := β) (h := β * c) hm]
  refine ((Equiv.addLeft (β * c)).trans (Equiv.neg ℝ)).iInf_congr fun y => ?_
  simp only [integral_dirac, Equiv.trans_apply, Equiv.coe_addLeft, Equiv.neg_apply, neg_mul,
    Real.cosh_neg]
  ring

end Integrable

end SpinGlasses

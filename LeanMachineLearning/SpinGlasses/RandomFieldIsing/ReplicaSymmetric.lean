/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogCoshShift
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurieWeiss.SaddlePoint
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhSigmoid
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The replica-symmetric free entropy of the random field Ising model

Krzakala--Zdeborová, Sections 2.2.2 and 2.2.3. In the replica computation the fields `h` enter
only through the *effective field* `βh`, with law `ν` (for `h ∼ μ` this is the image of `μ` under
`x ↦ β x`, see `SpinGlasses.integral_log_two_mul_cosh_map_mul`). The action (the exponent of the
integrand over the magnetization `m` and its conjugate `m̂`) is

`G(m, m̂) = β m² / 2 - m̂ m + 𝔼_ν log (2 cosh (x + m̂))`

and, after eliminating `m̂ = β m`, the replica-symmetric potential is

`Φ_RS(m) = -β m² / 2 + 𝔼_ν log (2 cosh (x + β m))`.

Both are written out in every statement below. The notes write
`Φ(β, Δ) = extr_{m, m̂} G = extr_m Φ_RS`. What this file proves, for an arbitrary law `ν` with a
finite first moment (the notes take `ν = N(0, β² Δ)`):

* `SpinGlasses.critical_rfim_action_iff`: the two stationarity equations hold exactly when
  `m̂ = β m` and `m = 𝔼 tanh (x + β m)` (the mean-field equation);
* `SpinGlasses.iSup_iInf_rfim_action_eq`: if `m*` maximizes `Φ_RS` then `m*` solves the mean-field
  equation and `sup_m inf_{m̂} G = Φ_RS (m*)` (in `EReal`), so "extr" is a supremum over `m` of an
  infimum over `m̂` (`G` is convex in `m̂`), as in the Curie--Weiss model;
* `SpinGlasses.exists_isMaxOn_rfim_rs_potential`: for `β > 0` such an `m*` exists, and for `β ≥ 0`
  there is a maximizer that solves the mean-field equation
  (`SpinGlasses.exists_isMaxOn_rfim_rs_potential_and_eq_integral_tanh`);
* `SpinGlasses.exists_iInf_rfim_action_eq`: the large deviation function `inf_{m̂} G(m, m̂)` is
  attained at a solution of `m = 𝔼 tanh (x + m̂)`;
* `SpinGlasses.iInf_rfim_action_dirac`: for a constant effective field `c` it is the Curie--Weiss
  function `β m² / 2 + c m + binEntropy ((1 + m) / 2)`;
* `SpinGlasses.eq_of_hasDerivAt_of_rfim_rs_potential_le` and
  `SpinGlasses.tendsto_integral_mul_tanh_mul_atTop`: the energy (2.2) and its zero-temperature
  limit (2.3), stated for the field law `μ` since they differentiate in `β`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace SpinGlasses

variable {ν μ : Measure ℝ} {β m y : ℝ}

/-- For `ν` the image of the field law `μ` under `x ↦ β x`, the expectations over `ν` are the
notes' expectations `𝔼_h log (2 cosh (β (h + m)))`. -/
theorem integral_log_two_mul_cosh_map_mul (μ : Measure ℝ) (β m : ℝ) :
    ∫ x, Real.log (2 * Real.cosh (x + β * m)) ∂(μ.map (β * ·)) =
      ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ := by
  have hf : Continuous fun x : ℝ => Real.log (2 * Real.cosh (x + β * m)) :=
    Real.continuous_log_two_mul_cosh.comp (by fun_prop)
  rw [integral_map (φ := fun x : ℝ => β * x) (by fun_prop) hf.aestronglyMeasurable]
  simp only [mul_add]

/-- A field law with a finite first moment has an effective field with a finite first moment. -/
theorem integrable_id_map_mul (hμ : Integrable id μ) (β : ℝ) :
    Integrable id (μ.map (β * ·)) := by
  rw [integrable_map_measure aestronglyMeasurable_id (by fun_prop)]
  exact hμ.const_mul β

/-- **Stationary points of the action** (Krzakala--Zdeborová, Section 2.2.3): `∂G/∂m = 0` and
`∂G/∂m̂ = 0` hold exactly when `m̂ = β m` and `m = 𝔼 tanh (x + β m)`. -/
theorem critical_rfim_action_iff (ν : Measure ℝ) (β m y : ℝ) :
    (β * m - y = 0 ∧ -m + ∫ x, Real.tanh (x + y) ∂ν = 0) ↔
      (y = β * m ∧ m = ∫ x, Real.tanh (x + β * m) ∂ν) := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain rfl : y = β * m := by linarith
    exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, h2⟩
    exact ⟨by ring, by linarith⟩

/-- Eliminating `m̂ = β m` turns the action into the replica-symmetric potential. -/
theorem rfim_action_mul_self (ν : Measure ℝ) (β m : ℝ) :
    β * m ^ 2 / 2 - β * m * m + ∫ x, Real.log (2 * Real.cosh (x + β * m)) ∂ν =
      -(β * m ^ 2 / 2) + ∫ x, Real.log (2 * Real.cosh (x + β * m)) ∂ν := by
  ring

/-- The derivative of the action in `m` is `β m - m̂`. -/
theorem hasDerivAt_rfim_action_left (ν : Measure ℝ) (β m y : ℝ) :
    HasDerivAt (fun m => β * m ^ 2 / 2 - y * m + ∫ x, Real.log (2 * Real.cosh (x + y)) ∂ν)
      (β * m - y) m := by
  have h := (((hasDerivAt_pow 2 m).const_mul β).div_const 2).sub ((hasDerivAt_id m).const_mul y)
  convert h.add_const (∫ x, Real.log (2 * Real.cosh (x + y)) ∂ν) using 1
  · simp
  · norm_num
    ring

section Integrable

variable [IsProbabilityMeasure ν]

/-- The derivative of the action in `m̂` is `-m + 𝔼 tanh (x + m̂)`. -/
theorem hasDerivAt_rfim_action_right (hν : Integrable id ν) (β m y : ℝ) :
    HasDerivAt (fun y => β * m ^ 2 / 2 - y * m + ∫ x, Real.log (2 * Real.cosh (x + y)) ∂ν)
      (-m + ∫ x, Real.tanh (x + y) ∂ν) y := by
  have h1 := hasDerivAt_integral_log_two_mul_cosh_add (g := fun x : ℝ => x) hν y
  have h2 := ((hasDerivAt_id y).mul_const m).const_sub (β * m ^ 2 / 2)
  convert h2.add h1 using 1
  · ext y'
    simp only [Pi.add_apply, id]
  · simp

/-- The derivative of `Φ_RS` is `β (𝔼 tanh (x + β m) - m)`: its critical points solve the
mean-field equation `m = 𝔼 tanh (x + β m)`. -/
theorem hasDerivAt_rfim_rs_potential (hν : Integrable id ν) (β m : ℝ) :
    HasDerivAt (fun m => -(β * m ^ 2 / 2) + ∫ x, Real.log (2 * Real.cosh (x + β * m)) ∂ν)
      (β * ((∫ x, Real.tanh (x + β * m) ∂ν) - m)) m := by
  have h1 := (hasDerivAt_integral_log_two_mul_cosh_add (g := fun x : ℝ => x) hν (β * m)).comp m
    ((hasDerivAt_id m).const_mul β)
  have h2 := (((hasDerivAt_pow 2 m).const_mul β).div_const 2).neg
  convert h2.add h1 using 1
  · ext m'
    simp only [Pi.add_apply, Pi.neg_apply, Function.comp_apply]
  · simp
    ring

/-- **The action is minimal in `m̂` at a solution of `m = 𝔼 tanh (x + m̂)`**: the tangent line of
the convex function `m̂ ↦ 𝔼 log (2 cosh (x + m̂))` lies below its graph. -/
theorem rfim_action_le_of_integral_tanh_eq (hν : Integrable id ν) {y₀ : ℝ}
    (hy : ∫ x, Real.tanh (x + y₀) ∂ν = m) (y : ℝ) :
    β * m ^ 2 / 2 - y₀ * m + ∫ x, Real.log (2 * Real.cosh (x + y₀)) ∂ν ≤
      β * m ^ 2 / 2 - y * m + ∫ x, Real.log (2 * Real.cosh (x + y)) ∂ν := by
  have := integral_log_two_mul_cosh_add_ge (g := fun x : ℝ => x) hν y₀ y
  rw [hy] at this
  nlinarith

/-- The action is bounded below in `m̂` for `|m| ≤ 1`. -/
theorem bddBelow_range_rfim_action (hν : Integrable id ν) (hm : |m| ≤ 1) :
    BddBelow (range fun y =>
      β * m ^ 2 / 2 - y * m + ∫ x, Real.log (2 * Real.cosh (x + y)) ∂ν) := by
  refine ⟨β * m ^ 2 / 2 - ∫ x, |x| ∂ν, ?_⟩
  rintro _ ⟨y, rfl⟩
  have h1 := abs_sub_integral_abs_le_integral_log_two_mul_cosh_add (g := fun x : ℝ => x) hν y
  have h2 : |y * m| ≤ |y| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hm
  have := le_abs_self (y * m)
  beta_reduce
  linarith

/-- **The large deviation function of the magnetization** (Krzakala--Zdeborová, Section 2.2.3):
for `|m| < 1` the infimum over `m̂` of the action is attained at some `m̂` with
`m = 𝔼 tanh (x + m̂)`. -/
theorem exists_iInf_rfim_action_eq (hν : Integrable id ν) (hm : |m| < 1) :
    ∃ y₀, ∫ x, Real.tanh (x + y₀) ∂ν = m ∧
      ⨅ y, (β * m ^ 2 / 2 - y * m + ∫ x, Real.log (2 * Real.cosh (x + y)) ∂ν) =
        β * m ^ 2 / 2 - y₀ * m + ∫ x, Real.log (2 * Real.cosh (x + y₀)) ∂ν := by
  obtain ⟨y₀, hy⟩ := exists_integral_tanh_add_eq (g := fun x : ℝ => x)
    hν.aestronglyMeasurable hm
  exact ⟨y₀, hy, le_antisymm (ciInf_le (bddBelow_range_rfim_action hν hm.le) y₀)
    (le_ciInf fun y => rfim_action_le_of_integral_tanh_eq hν hy y)⟩

/-- **The replica-symmetric free entropy is the value of the extremum, at a maximizer that solves
the mean-field equation.** If `m*` maximizes `Φ_RS` and `m* = 𝔼 tanh (x + β m*)`, then
`sup_{m ∈ ℝ} inf_{m̂ ∈ ℝ} (β m² / 2 - m̂ m + 𝔼 log (2 cosh (x + m̂))) = Φ_RS (m*)`, where the
infimum is taken in `EReal` (it is `-∞` for `|m| > 1`). For `β ≠ 0` every maximizer solves the
equation (`iSup_iInf_rfim_action_eq`); for `β = 0` every `m` is a maximizer. -/
theorem iSup_iInf_rfim_action_eq_of_eq_integral_tanh (hν : Integrable id ν) {m' : ℝ}
    (hmax : IsMaxOn (fun m => -(β * m ^ 2 / 2) + ∫ x, Real.log (2 * Real.cosh (x + β * m)) ∂ν)
      univ m') (hfix : m' = ∫ x, Real.tanh (x + β * m') ∂ν) :
    ⨆ m : ℝ, ⨅ y : ℝ, ((β * m ^ 2 / 2 - y * m +
      ∫ x, Real.log (2 * Real.cosh (x + y)) ∂ν : ℝ) : EReal) =
      ((-(β * m' ^ 2 / 2) + ∫ x, Real.log (2 * Real.cosh (x + β * m')) ∂ν : ℝ) : EReal) := by
  refine le_antisymm (iSup_le fun m => ?_) ?_
  · refine (iInf_le _ (β * m)).trans ?_
    rw [rfim_action_mul_self]
    exact_mod_cast hmax (mem_univ m)
  · refine le_iSup_of_le m' (le_iInf fun y => ?_)
    rw [← rfim_action_mul_self]
    exact_mod_cast rfim_action_le_of_integral_tanh_eq hν hfix.symm y

/-- **The replica-symmetric free entropy is the value of the extremum** (Krzakala--Zdeborová,
Section 2.2.3, (2.1)). If `m*` maximizes `Φ_RS (m) = -β m² / 2 + 𝔼 log (2 cosh (x + β m))` over
`ℝ`, then `m*` solves the mean-field equation `m = 𝔼 tanh (x + β m)` and
`sup_{m ∈ ℝ} inf_{m̂ ∈ ℝ} (β m² / 2 - m̂ m + 𝔼 log (2 cosh (x + m̂))) = Φ_RS (m*)`, where the
infimum is taken in `EReal` (it is `-∞` for `|m| > 1`). -/
theorem iSup_iInf_rfim_action_eq (hν : Integrable id ν) (hβ : β ≠ 0) {m' : ℝ}
    (hmax : IsMaxOn (fun m => -(β * m ^ 2 / 2) + ∫ x, Real.log (2 * Real.cosh (x + β * m)) ∂ν)
      univ m') :
    m' = ∫ x, Real.tanh (x + β * m') ∂ν ∧
      ⨆ m : ℝ, ⨅ y : ℝ, ((β * m ^ 2 / 2 - y * m +
        ∫ x, Real.log (2 * Real.cosh (x + y)) ∂ν : ℝ) : EReal) =
        ((-(β * m' ^ 2 / 2) + ∫ x, Real.log (2 * Real.cosh (x + β * m')) ∂ν : ℝ) : EReal) := by
  have hd := (hmax.isLocalMax univ_mem).hasDerivAt_eq_zero (hasDerivAt_rfim_rs_potential hν β m')
  have hfix : m' = ∫ x, Real.tanh (x + β * m') ∂ν := by
    linarith [(mul_eq_zero.1 hd).resolve_left hβ]
  exact ⟨hfix, iSup_iInf_rfim_action_eq_of_eq_integral_tanh hν hmax hfix⟩

/-- **The replica-symmetric potential has a global maximizer** when `β > 0`; by
`iSup_iInf_rfim_action_eq` it solves the mean-field equation. -/
theorem exists_isMaxOn_rfim_rs_potential (hν : Integrable id ν) (hβ : 0 < β) :
    ∃ m', IsMaxOn (fun m => -(β * m ^ 2 / 2) + ∫ x, Real.log (2 * Real.cosh (x + β * m)) ∂ν)
      univ m' := by
  set Φ : ℝ → ℝ := fun m => -(β * m ^ 2 / 2) + ∫ x, Real.log (2 * Real.cosh (x + β * m)) ∂ν
  have hcont : Continuous Φ :=
    continuous_iff_continuousAt.2 fun m => (hasDerivAt_rfim_rs_potential hν β m).continuousAt
  set I := ∫ x, |x| ∂ν with hI
  have hI0 : 0 ≤ I := integral_nonneg fun x => abs_nonneg x
  have hΦ0 : Real.log 2 ≤ ∫ x, Real.log (2 * Real.cosh (x + β * 0)) ∂ν := by
    have : ∫ x : ℝ, Real.log 2 ∂ν ≤ ∫ x, Real.log (2 * Real.cosh (x + β * 0)) ∂ν := by
      refine integral_mono (integrable_const _)
        (integrable_log_two_mul_cosh_add (g := fun x : ℝ => x) hν (β * 0)) fun x => ?_
      rw [Real.log_two_mul_cosh]
      linarith [Real.log_cosh_nonneg (x + β * 0)]
    simpa using this
  set J := I / β with hJ
  have hIJ : I = β * J := by rw [hJ]; field_simp
  have hJ0 : 0 ≤ J := div_nonneg hI0 hβ.le
  have hbig : ∀ m, 2 + 2 * J ≤ |m| → Φ m ≤ Φ 0 := fun m hm => by
    have h1 := integral_log_two_mul_cosh_add_le (g := fun x : ℝ => x) hν (β * m)
    rw [abs_mul, abs_of_pos hβ] at h1
    have h3 : 0 ≤ β * (m ^ 2 / 2 - |m| - J) := by
      refine mul_nonneg hβ.le ?_
      have : m ^ 2 = |m| ^ 2 := (sq_abs m).symm
      nlinarith [abs_nonneg m]
    simp only [Φ]
    rw [← hI] at h1
    nlinarith
  have hev : ∀ᶠ m in cocompact ℝ, Φ m ≤ Φ 0 := by
    refine Eventually.filter_mono cocompact_le_atBot_atTop ?_
    rw [eventually_sup]
    refine ⟨?_, ?_⟩
    · filter_upwards [eventually_le_atBot (-(2 + 2 * J))] with m hm
      exact hbig m (by rw [abs_of_neg (by linarith)]; linarith)
    · filter_upwards [eventually_ge_atTop (2 + 2 * J)] with m hm
      exact hbig m (by rw [abs_of_pos (by linarith)]; linarith)
  obtain ⟨x, hx⟩ := hcont.exists_forall_ge' 0 hev
  exact ⟨x, fun y _ => hx y⟩

/-- For `β ≥ 0` the replica-symmetric potential has a global maximizer that solves the mean-field
equation `m = 𝔼 tanh (x + β m)`. For `β = 0` the potential is constant and the solution is
`m = 𝔼 tanh x`. -/
theorem exists_isMaxOn_rfim_rs_potential_and_eq_integral_tanh (hν : Integrable id ν)
    (hβ : 0 ≤ β) :
    ∃ m', IsMaxOn (fun m => -(β * m ^ 2 / 2) + ∫ x, Real.log (2 * Real.cosh (x + β * m)) ∂ν)
      univ m' ∧ m' = ∫ x, Real.tanh (x + β * m') ∂ν := by
  rcases hβ.eq_or_lt with rfl | hβ
  · exact ⟨∫ x, Real.tanh x ∂ν, fun m _ => by simp, by simp⟩
  · obtain ⟨m', hm'⟩ := exists_isMaxOn_rfim_rs_potential hν hβ
    exact ⟨m', hm', (iSup_iInf_rfim_action_eq hν hβ.ne' hm').1⟩

/-- **Existence of the replica-symmetric solution** (Krzakala--Zdeborová, (2.1)): for `β ≥ 0`
there is a solution `m*` of the mean-field equation `m = 𝔼 tanh (x + β m)`, namely a global
maximizer of `Φ_RS`, and `sup_m inf_{m̂} G(m, m̂) = Φ_RS (m*)`. No assumption on `m*` is needed:
the notes' "where `m*` will satisfy" is a conclusion here. -/
theorem exists_iSup_iInf_rfim_action_eq (hν : Integrable id ν) (hβ : 0 ≤ β) :
    ∃ m' : ℝ, m' = ∫ x, Real.tanh (x + β * m') ∂ν ∧
      ⨆ m : ℝ, ⨅ y : ℝ, ((β * m ^ 2 / 2 - y * m +
        ∫ x, Real.log (2 * Real.cosh (x + y)) ∂ν : ℝ) : EReal) =
        ((-(β * m' ^ 2 / 2) + ∫ x, Real.log (2 * Real.cosh (x + β * m')) ∂ν : ℝ) : EReal) := by
  obtain ⟨m', hmax, hfix⟩ := exists_isMaxOn_rfim_rs_potential_and_eq_integral_tanh hν hβ
  exact ⟨m', hfix, iSup_iInf_rfim_action_eq_of_eq_integral_tanh hν hmax hfix⟩

/-- **Curie--Weiss as the case of a constant field**: for the point mass `ν = δ_c` the infimum of
the action over `m̂` is the Curie--Weiss function `β m² / 2 + c m + binEntropy ((1 + m) / 2)`
(`SpinGlasses.iInf_curieWeiss_action_eq` with the rescaled field `c`). -/
theorem iInf_rfim_action_dirac (c : ℝ) (hm : |m| ≤ 1) :
    ⨅ y, (β * m ^ 2 / 2 - y * m +
        ∫ x, Real.log (2 * Real.cosh (x + y)) ∂(Measure.dirac c)) =
      β * m ^ 2 / 2 + c * m + Real.binEntropy ((1 + m) / 2) := by
  rw [← iInf_curieWeiss_action_eq (β := β) (h := c) hm]
  refine ((Equiv.addLeft c).trans (Equiv.neg ℝ)).iInf_congr fun y => ?_
  simp only [integral_dirac, Equiv.trans_apply, Equiv.coe_addLeft, Equiv.neg_apply, neg_mul,
    Real.cosh_neg]
  ring

end Integrable

section Energy

variable [IsProbabilityMeasure μ]

/-- The one-site free entropy `h ↦ log (2 cosh (β (h + m)))` is integrable for a field law with a
finite first moment. -/
theorem integrable_log_two_mul_cosh_mul_add (hμ : Integrable id μ) (β m : ℝ) :
    Integrable (fun h => Real.log (2 * Real.cosh (β * (h + m)))) μ := by
  have hg : Integrable (fun h : ℝ => β * h) μ := hμ.const_mul β
  simpa only [mul_add] using integrable_log_two_mul_cosh_add hg (β * m)

/-- **The energy in the replica-symmetric picture** (Krzakala--Zdeborová, (2.2)): the derivative in
`β` of `Φ_RS` at a fixed magnetization `m` is `-m² / 2 + 𝔼 [(h + m) tanh (β (h + m))]`. -/
theorem hasDerivAt_rfim_rs_potential_beta (hμ : Integrable id μ) (m β₀ : ℝ) :
    HasDerivAt (fun β => -(β * m ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ)
      (-(m ^ 2 / 2) + ∫ h, (h + m) * Real.tanh (β₀ * (h + m)) ∂μ) β₀ := by
  have hcm : ∀ β : ℝ, Continuous fun h : ℝ => Real.log (2 * Real.cosh (β * (h + m))) := fun β =>
    Real.continuous_log_two_mul_cosh.comp (by fun_prop)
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
`β ↦ Φ_RS (m)` near `β₀` (the free entropy `V = sup_m Φ_RS` does) and touches it at `β₀`, then
`V' (β₀) = -m² / 2 + 𝔼 [(h + m) tanh (β₀ (h + m))]`. With `m = m*` and `V = Φ(β, Δ)` this is
(2.2): `𝔼⟨e⟩ = -∂_β Φ = m*² / 2 - 𝔼 [(h + m*) tanh (β (h + m*))]`; differentiability of `m*(β)` is
not needed. -/
theorem eq_of_hasDerivAt_of_rfim_rs_potential_le (hμ : Integrable id μ) (m : ℝ) {V : ℝ → ℝ}
    {β₀ v : ℝ} (hV : HasDerivAt V v β₀)
    (hle : ∀ᶠ β in 𝓝 β₀,
      -(β * m ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ ≤ V β)
    (heq : V β₀ =
      -(β₀ * m ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β₀ * (h + m))) ∂μ) :
    v = -(m ^ 2 / 2) + ∫ h, (h + m) * Real.tanh (β₀ * (h + m)) ∂μ := by
  have hmax : IsLocalMax (fun β => (-(β * m ^ 2 / 2) +
      ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ) - V β) β₀ :=
    hle.mono fun β hβ => by simp only [heq]; linarith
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

end Energy

end SpinGlasses

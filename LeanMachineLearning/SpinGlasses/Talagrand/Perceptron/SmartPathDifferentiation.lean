/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathModel
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
public import LeanMachineLearning.ForMathlib.Analysis.RatioBound
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianStein
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Differentiating the perceptron smart-path fields and energy

Talagrand (2.15), (2.22) and (2.27), at fixed disorder and fixed configuration. The full
system size is `N + 1`; there may be no old coordinates or no constraints. Square roots
are differentiated only for `0 < t < 1`. The potential need only be differentiable for
this calculation; no boundedness or second derivative is needed until later analytic steps.

These are pointwise derivatives. Differentiating the normalized replica and disorder
averages also requires integrable bounds, and is a separate statement.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace SpinGlasses

/-- The parameter derivative of a fixed-spin field in (2.15), with full size `N + 1`. -/
theorem hasDerivAt_perceptron_smart_path_field {N : ℕ} {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (g : Fin N → ℝ) (a : ℝ)
    (σ : Fin N → ℤˣ) (ε : ℤˣ) (ξ : ℝ) :
    HasDerivAt
      (fun s => (Real.sqrt (N + 1 : ℕ))⁻¹ * (∑ i, g i * ((σ i : ℤ) : ℝ)) +
        Real.sqrt (s / (N + 1)) * a * ((ε : ℤ) : ℝ) +
        Real.sqrt ((1 - s) / (N + 1)) * ξ)
      ((1 / (2 * Real.sqrt (N + 1 : ℕ))) *
        (a * ((ε : ℤ) : ℝ) / Real.sqrt t - ξ / Real.sqrt (1 - t))) t := by
  have hL : (0 : ℝ) ≤ N + 1 := by positivity
  have hp := Real.hasDerivAt_sqrt_div_const hL ht.1.ne'
  have hm := (Real.hasDerivAt_sqrt_div_const hL (sub_pos.mpr ht.2).ne').comp t
    ((hasDerivAt_id t).const_sub 1)
  convert (hp.mul_const a |>.mul_const ((ε : ℤ) : ℝ) |>.const_add
    ((Real.sqrt (N + 1 : ℕ))⁻¹ * (∑ i, g i * ((σ i : ℤ) : ℝ)))).add
    (hm.mul_const ξ) using 1
  · rfl
  · push_cast; ring

/-- The field vector moves with the parameter `s` with derivative `S'_k` of (2.27). -/
theorem hasDerivAt_smartPathField {N M : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (ω : SmartPathDisorder N M) (x : SmartPathState N M) :
    HasDerivAt (fun s => smartPathField s ω x)
      (fun k => (1 / (2 * Real.sqrt (N + 1 : ℕ))) *
        (ω.1.2 k * ((x.1.2 : ℤ) : ℝ) / Real.sqrt t - x.2 k / Real.sqrt (1 - t))) t :=
  hasDerivAt_pi.2 fun k =>
    hasDerivAt_perceptron_smart_path_field ht (ω.1.1 k) (ω.1.2 k) x.1.1 x.1.2 (x.2 k)

/-- **The fixed-state energy derivative (2.27) and (5.12) for a general field energy**, split into
`E'_a + E'_ξ + E'_Y`. Only the Fréchet derivative of `V` is used. -/
theorem hasDerivAt_smartPathFieldEnergy {N M : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    {V : (Fin M → ℝ) → ℝ} {V' : Fin M → (Fin M → ℝ) → ℝ}
    (hV : ∀ S, HasFDerivAt V
      (∑ k, V' k S • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℝ) k) S)
    (ω : SmartPathDisorder N M) (x : SmartPathState N M) :
    HasDerivAt (fun s => smartPathFieldEnergy V s ω x)
      (smartPathFieldEnergyDerivA V' t ω x + smartPathFieldEnergyDerivXi V' t ω x +
        smartPathEnergyDerivY t ω x) t := by
  have hY := ((hasDerivAt_id t).const_sub 1).sqrt (sub_pos.mpr ht.2).ne'
  have hU := (hV (smartPathField t ω x)).comp_hasDerivAt t (hasDerivAt_smartPathField ht ω x)
  have h := ((hY.const_mul ((x.1.2 : ℤ) : ℝ)).mul_const ω.2).add hU
  have hf : (fun s => smartPathFieldEnergy V s ω x) = fun s =>
      ((x.1.2 : ℤ) : ℝ) * Real.sqrt (1 - id s) * ω.2 + (V ∘ fun s => smartPathField s ω x) s :=
    rfl
  rw [hf]
  refine h.congr_deriv ?_
  simp only [smartPathFieldEnergyDerivA_def, smartPathFieldEnergyDerivXi_def,
    smartPathEnergyDerivY_def, _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, id_eq, ← Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by ring
  · ring

/-- Pointwise bound on the last-field term of the energy derivative on `δ ≤ 1 - t`. -/
theorem abs_smartPathEnergyDerivY_le {N M : ℕ} {t δ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ 1 - t)
    (ω : SmartPathDisorder N M) (x : SmartPathState N M) :
    |smartPathEnergyDerivY t ω x| ≤ |ω.2| / (2 * Real.sqrt δ) := by
  rw [smartPathEnergyDerivY_def]
  have hx : |-((x.1.2 : ℤ) : ℝ) * ω.2| = |ω.2| := by
    rw [abs_mul, abs_neg, abs_units_cast_eq_one, one_mul]
  have h2 : 0 < 2 * Real.sqrt δ := by have := Real.sqrt_pos.2 hδ; positivity
  refine abs_div_le_div_of_le_abs h2 ?_ hx.le
  rw [abs_of_nonneg (by positivity)]
  have := Real.sqrt_le_sqrt hδt
  linarith

/-- Pointwise bound on the quenched-disorder term of the energy derivative on `δ ≤ t`. -/
theorem abs_smartPathFieldEnergyDerivA_le {N M : ℕ} {V' : Fin M → (Fin M → ℝ) → ℝ} {D : ℝ}
    (hD : ∀ k S, |V' k S| ≤ D) {t δ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t)
    (ω : SmartPathDisorder N M) (x : SmartPathState N M) :
    |smartPathFieldEnergyDerivA V' t ω x| ≤
      ∑ k, D * (1 / (2 * Real.sqrt (N + 1 : ℕ))) * (|ω.1.2 k| / Real.sqrt δ) := by
  rw [smartPathFieldEnergyDerivA_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD k 0)
  have hterm : |ω.1.2 k * ((x.1.2 : ℤ) : ℝ) / Real.sqrt t| ≤ |ω.1.2 k| / Real.sqrt δ := by
    simpa only [abs_mul, abs_units_cast_eq_one, mul_one] using
      abs_div_sqrt_le_abs_div_sqrt (ω.1.2 k * ((x.1.2 : ℤ) : ℝ)) t δ hδ hδt
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.sqrt (N + 1 : ℕ))),
    ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (hD _ _) (by positivity)) hterm
    (abs_nonneg _) (mul_nonneg hD0 (by positivity))

/-- Pointwise bound on the auxiliary-spin term of the energy derivative on `δ ≤ 1 - t`. -/
theorem abs_smartPathFieldEnergyDerivXi_le {N M : ℕ} {V' : Fin M → (Fin M → ℝ) → ℝ} {D : ℝ}
    (hD : ∀ k S, |V' k S| ≤ D) {t δ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ 1 - t)
    (ω : SmartPathDisorder N M) (x : SmartPathState N M) :
    |smartPathFieldEnergyDerivXi V' t ω x| ≤
      ∑ k, D * (1 / (2 * Real.sqrt (N + 1 : ℕ))) * (|x.2 k| / Real.sqrt δ) := by
  rw [smartPathFieldEnergyDerivXi_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD k 0)
  have hterm : |- x.2 k / Real.sqrt (1 - t)| ≤ |x.2 k| / Real.sqrt δ := by
    rw [neg_div, abs_neg]
    exact abs_div_sqrt_le_abs_div_sqrt (x.2 k) (1 - t) δ hδ hδt
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.sqrt (N + 1 : ℕ))),
    ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (hD _ _) (by positivity)) hterm
    (abs_nonneg _) (mul_nonneg hD0 (by positivity))

/-- On a closed interval inside `(0, 1)`, the energy derivative grows at most linearly in
the absolute values of the auxiliary coordinates. This is an integrable Gaussian envelope. -/
theorem abs_deriv_smartPathFieldEnergy_le {N M : ℕ} {t δ : ℝ}
    (hδ : 0 < δ) (ht : t ∈ Set.Icc δ (1 - δ)) {V' : Fin M → (Fin M → ℝ) → ℝ} {D : ℝ}
    (hD : ∀ k S, |V' k S| ≤ D) (ω : SmartPathDisorder N M) (x : SmartPathState N M) :
    |smartPathFieldEnergyDerivA V' t ω x + smartPathFieldEnergyDerivXi V' t ω x +
        smartPathEnergyDerivY t ω x| ≤
      |ω.2| / (2 * Real.sqrt δ) + ∑ k, D * (1 / (2 * Real.sqrt (N + 1 : ℕ))) *
        ((|ω.1.2 k| + |x.2 k|) / Real.sqrt δ) := by
  have hδ1 : δ ≤ 1 - t := by linarith [ht.2]
  have hA := abs_smartPathFieldEnergyDerivA_le hD hδ ht.1 ω x
  have hX := abs_smartPathFieldEnergyDerivXi_le hD hδ hδ1 ω x
  have hY := abs_smartPathEnergyDerivY_le hδ hδ1 ω x
  have h1 := (abs_add_le (smartPathFieldEnergyDerivA V' t ω x +
    smartPathFieldEnergyDerivXi V' t ω x) (smartPathEnergyDerivY t ω x)).trans
    (add_le_add_left (abs_add_le _ _) _)
  have hsum : ∑ k, D * (1 / (2 * Real.sqrt (N + 1 : ℕ))) * (|ω.1.2 k| / Real.sqrt δ) +
      ∑ k, D * (1 / (2 * Real.sqrt (N + 1 : ℕ))) * (|x.2 k| / Real.sqrt δ) =
      ∑ k, D * (1 / (2 * Real.sqrt (N + 1 : ℕ))) * ((|ω.1.2 k| + |x.2 k|) / Real.sqrt δ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  linarith

/-- The auxiliary coordinates are integrable for the smart-path base law. -/
theorem integrable_abs_snd_smartPathBase {N M : ℕ} (k : Fin M) :
    Integrable (fun x : SmartPathState N M => |x.2 k|) (smartPathBase N M) :=
  (integrable_comp_eval (μ := fun _ : Fin M => gaussianReal 0 1) (i := k)
    (f := fun x : ℝ => |x|) (integrable_abs_id_gaussianReal (m := 0) (v := 1))).comp_snd _

/-- The derivative envelope is integrable against any finite base law whose auxiliary
coordinates are integrable. -/
theorem integrable_perceptron_smart_path_envelope_of {N M : ℕ}
    {μ : Measure (SmartPathState N M)} [IsFiniteMeasure μ]
    (hξ : ∀ k : Fin M, Integrable (fun x : SmartPathState N M => |x.2 k|) μ)
    (D δ y : ℝ) (a : Fin M → ℝ) :
    Integrable (fun x : SmartPathState N M =>
      |y| / (2 * Real.sqrt δ) + ∑ k, D * (1 / (2 * Real.sqrt (N + 1 : ℕ))) *
        ((|a k| + |x.2 k|) / Real.sqrt δ)) μ :=
  (integrable_const _).add (integrable_finsetSum _ fun k _ =>
    (((integrable_const (|a k|)).add (hξ k)).div_const _).const_mul _)

/-- The Gaussian derivative envelope is integrable against counting times Gaussian measure. -/
theorem integrable_perceptron_smart_path_envelope {N M : ℕ} (D δ y : ℝ) (a : Fin M → ℝ) :
    Integrable (fun x : SmartPathState N M =>
      |y| / (2 * Real.sqrt δ) + ∑ k, D * (1 / (2 * Real.sqrt (N + 1 : ℕ))) *
        ((|a k| + |x.2 k|) / Real.sqrt δ)) (smartPathBase N M) :=
  integrable_perceptron_smart_path_envelope_of integrable_abs_snd_smartPathBase D δ y a

/-- The energy is affine in the last field `y = ω.2`: its derivative is
`√(1 - t) ε` (`ε` the last spin), at any `t`, for every field energy `V`. -/
theorem hasDerivAt_smartPathFieldEnergy_lastField {N M : ℕ} (V : (Fin M → ℝ) → ℝ) (t : ℝ)
    (ω₀ : (Fin M → Fin N → ℝ) × (Fin M → ℝ)) (x : SmartPathState N M) (y : ℝ) :
    HasDerivAt (fun r => smartPathFieldEnergy V t (ω₀, r) x)
      (Real.sqrt (1 - t) * ((x.1.2 : ℤ) : ℝ)) y := by
  have h := ((hasDerivAt_id y).const_mul (((x.1.2 : ℤ) : ℝ) * Real.sqrt (1 - t))).add_const
    (V fun k => smartPathField t (ω₀, y) x k)
  have hf : (fun r => smartPathFieldEnergy V t (ω₀, r) x) = fun r =>
      ((x.1.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * id r + V fun k => smartPathField t (ω₀, y) x k :=
    rfl
  rw [hf]
  convert h using 1
  simp [mul_comm]

/-- Replace the `k`-th quenched coupling `a_k` of the disorder by `z`. -/
def smartPathDisorderUpdate {N M : ℕ} (ω : SmartPathDisorder N M) (k : Fin M) (z : ℝ) :
    SmartPathDisorder N M :=
  ((ω.1.1, Function.update ω.1.2 k z), ω.2)

/-- Along `a_k`, the `k`-th field is affine with slope `√(t/(N+1)) ε`. -/
theorem smartPathField_update_self {N M : ℕ} (t : ℝ) (ω : SmartPathDisorder N M) (k : Fin M)
    (z : ℝ) (x : SmartPathState N M) :
    smartPathField t (smartPathDisorderUpdate ω k z) x k =
      (smartPathField t (smartPathDisorderUpdate ω k 0) x k) +
        Real.sqrt (t / (N + 1)) * ((x.1.2 : ℤ) : ℝ) * z := by
  simp [smartPathField, smartPathFieldNoAux, smartPathDisorderUpdate]
  ring

/-- The other fields do not depend on `a_k`. -/
theorem smartPathField_update_of_ne {N M : ℕ} (t : ℝ) (ω : SmartPathDisorder N M) {k k' : Fin M}
    (h : k' ≠ k) (z : ℝ) (x : SmartPathState N M) :
    smartPathField t (smartPathDisorderUpdate ω k z) x k' = smartPathField t ω x k' := by
  simp [smartPathField, smartPathFieldNoAux, smartPathDisorderUpdate, Function.update_of_ne h]

/-- Along `a_k`, the field vector moves only in its coordinate `k`, affinely with slope
`√(t/(N+1)) ε`. -/
theorem smartPathField_disorderUpdate_eq {N M : ℕ} (t : ℝ) (ω : SmartPathDisorder N M)
    (k : Fin M) (z : ℝ) (x : SmartPathState N M) :
    smartPathField t (smartPathDisorderUpdate ω k z) x =
      Function.update (smartPathField t ω x) k
        (smartPathField t (smartPathDisorderUpdate ω k 0) x k +
          Real.sqrt (t / (N + 1)) * ((x.1.2 : ℤ) : ℝ) * z) := by
  funext k'
  rcases eq_or_ne k' k with rfl | h
  · rw [Function.update_self, smartPathField_update_self]
  · rw [Function.update_of_ne h, smartPathField_update_of_ne t ω h]

/-- Chain rule along an affine path in one coordinate, for a function with a partial
derivative `W'` in that coordinate. -/
theorem hasDerivAt_comp_update_const_add_mul {M : ℕ} {W : (Fin M → ℝ) → ℝ}
    {W' : (Fin M → ℝ) → ℝ} {k : Fin M}
    (hW : ∀ S r, HasDerivAt (fun r => W (Function.update S k r)) (W' (Function.update S k r)) r)
    (S : Fin M → ℝ) (S₀ c z : ℝ) :
    HasDerivAt (fun r => W (Function.update S k (S₀ + c * r)))
      (c * W' (Function.update S k (S₀ + c * z))) z := by
  have hl : HasDerivAt (fun r : ℝ => S₀ + c * r) c z := by
    simpa using ((hasDerivAt_id z).const_mul c).const_add S₀
  exact ((hW S (S₀ + c * z)).comp z hl).congr_deriv (mul_comm _ _)

/-- The energy is differentiable in `a_k`, with derivative `√(t/(N+1)) ε ∂_kV(S)`. -/
theorem hasDerivAt_smartPathFieldEnergy_update {N M : ℕ} {V : (Fin M → ℝ) → ℝ}
    {V' : Fin M → (Fin M → ℝ) → ℝ}
    (hV : ∀ S k r, HasDerivAt (fun r => V (Function.update S k r))
      (V' k (Function.update S k r)) r)
    (t : ℝ) (ω : SmartPathDisorder N M) (k : Fin M) (x : SmartPathState N M) (z : ℝ) :
    HasDerivAt (fun r => smartPathFieldEnergy V t (smartPathDisorderUpdate ω k r) x)
      (Real.sqrt (t / (N + 1)) *
        (((x.1.2 : ℤ) : ℝ) * V' k (smartPathField t (smartPathDisorderUpdate ω k z) x))) z := by
  have hfun : (fun r => smartPathFieldEnergy V t (smartPathDisorderUpdate ω k r) x) = fun r =>
      ((x.1.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * ω.2 + V (Function.update (smartPathField t ω x) k
        (smartPathField t (smartPathDisorderUpdate ω k 0) x k +
          Real.sqrt (t / (N + 1)) * ((x.1.2 : ℤ) : ℝ) * r)) := funext fun r => by
    rw [smartPathFieldEnergy_eq, ← smartPathField_disorderUpdate_eq]
    rfl
  rw [hfun, smartPathField_disorderUpdate_eq t ω k z x]
  exact ((hasDerivAt_comp_update_const_add_mul (fun S r => hV S k r) _ _ _ z).const_add
    _).congr_deriv (by ring)

/-- The observable `ε ∂_kV(S)` moves with `a_k` with derivative `√(t/(N+1)) ∂_k∂_kV(S)`. -/
theorem hasDerivAt_lastSpin_mul_partial_update {N M : ℕ} {V'k V''k : (Fin M → ℝ) → ℝ} {k : Fin M}
    (hV' : ∀ S r, HasDerivAt (fun r => V'k (Function.update S k r))
      (V''k (Function.update S k r)) r)
    (t : ℝ) (ω : SmartPathDisorder N M) (x : SmartPathState N M) (z : ℝ) :
    HasDerivAt (fun r => ((x.1.2 : ℤ) : ℝ) *
        V'k (smartPathField t (smartPathDisorderUpdate ω k r) x))
      (Real.sqrt (t / (N + 1)) *
        V''k (smartPathField t (smartPathDisorderUpdate ω k z) x)) z := by
  have hfun : (fun r => ((x.1.2 : ℤ) : ℝ) *
      V'k (smartPathField t (smartPathDisorderUpdate ω k r) x)) = fun r => ((x.1.2 : ℤ) : ℝ) *
      V'k (Function.update (smartPathField t ω x) k
        (smartPathField t (smartPathDisorderUpdate ω k 0) x k +
          Real.sqrt (t / (N + 1)) * ((x.1.2 : ℤ) : ℝ) * r)) := funext fun r => by
    rw [smartPathField_disorderUpdate_eq t ω k r x]
  rw [hfun, smartPathField_disorderUpdate_eq t ω k z x]
  refine ((hasDerivAt_comp_update_const_add_mul hV' _ _ _ z).const_mul
    (((x.1.2 : ℤ) : ℝ))).congr_deriv ?_
  have h2 : ((x.1.2 : ℤ) : ℝ) * ((x.1.2 : ℤ) : ℝ) = 1 := by
    rw [← sq]; exact units_cast_sq _
  linear_combination (Real.sqrt (t / (N + 1)) * V''k (Function.update (smartPathField t ω x) k
    (smartPathField t (smartPathDisorderUpdate ω k 0) x k +
      Real.sqrt (t / (N + 1)) * ((x.1.2 : ℤ) : ℝ) * z))) * h2

/-- Along the auxiliary coordinate `ξ_k`, the `k`-th field is affine with slope
`√((1-t)/(N+1))`. -/
theorem smartPathField_xi_self {N M : ℕ} (t : ℝ) (ω : SmartPathDisorder N M) (k : Fin M)
    (s : PerceptronSpin N) (ξ : Fin M → ℝ) (τ : ℝ) :
    smartPathField t ω (s, Function.update ξ k τ) k =
      smartPathField t ω (s, Function.update ξ k 0) k +
        Real.sqrt ((1 - t) / (N + 1)) * τ := by
  simp [smartPathField, smartPathFieldNoAux]

/-- The other fields do not depend on `ξ_k`. -/
theorem smartPathField_xi_of_ne {N M : ℕ} (t : ℝ) (ω : SmartPathDisorder N M) {k k' : Fin M}
    (h : k' ≠ k) (s : PerceptronSpin N) (ξ : Fin M → ℝ) (τ : ℝ) :
    smartPathField t ω (s, Function.update ξ k τ) k' = smartPathField t ω (s, ξ) k' := by
  simp [smartPathField, smartPathFieldNoAux, Function.update_of_ne h]

/-- Along `ξ_k`, the field vector moves only in its coordinate `k`, affinely with slope
`√((1-t)/(N+1))`. -/
theorem smartPathField_xi_eq {N M : ℕ} (t : ℝ) (ω : SmartPathDisorder N M) (k : Fin M)
    (s : PerceptronSpin N) (ξ : Fin M → ℝ) (τ : ℝ) :
    smartPathField t ω (s, Function.update ξ k τ) =
      Function.update (smartPathField t ω (s, ξ)) k
        (smartPathField t ω (s, Function.update ξ k 0) k +
          Real.sqrt ((1 - t) / (N + 1)) * τ) := by
  funext k'
  rcases eq_or_ne k' k with rfl | h
  · rw [Function.update_self, smartPathField_xi_self]
  · rw [Function.update_of_ne h, smartPathField_xi_of_ne t ω h]

end SpinGlasses

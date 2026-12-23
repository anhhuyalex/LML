/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Order.MonotoneMaximizer
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConstantPath
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConstantPathTangent
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.InfimumBelowOne
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricInstability
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetryLowDensity
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.RSFixedPoint

/-!
# A criterion for replica symmetry with one variable

Let `f` be a convex Lipschitz activation function. This file gives a sufficient condition for a
constant path `c` to attain the infimum in the variational formula of the Ising perceptron, at any
density `α`. The condition is also necessary: see `SpinGlasses.perceptronParisiValue_eq_const_iff`.
It has one variable `v ∈ [0, 1)`. Let `c = 𝔼 tanh² (√r Z)`, let `g` be the second moment of the
derivative along the recursion of the constant path `c`, and let `γ` be the second moment for the
field functional at the constant field `r`. The condition is
`α ∫ g over [c, v] ≤ sup over t ≥ 0 of (t v - r c - ∫ γ over [r, t])` for all `v ∈ [0, 1)`.
It is the form of Toninelli's and Talagrand's condition for the Sherrington-Kirkpatrick model. The
Almeida-Thouless condition is its second-order part at `v = c`. It does not imply the condition for
all `v`: see `SpinGlasses.exists_convex_almeidaThouless_le_and_lt_const`.

The proof uses the tangents of the two path functionals at the constant paths `c` and `r`. For a
path `q`, the trial field is `H(q(u))`, where `H(v)` is a maximizer of `t v - ∫ γ over [r, t]`. The
function `H` is automatically nondecreasing.

## Main results

* `SpinGlasses.IsStepPath.stepPathRecursion_const_sub_le_of_lipschitzWith`: the tangent of the
  recursion at a constant path, for convex Lipschitz functions.
* `SpinGlasses.perceptronParisiValue_eq_const_of_forall_exists_le`: the criterion.
* `SpinGlasses.perceptronParisiValue_eq_const_of_forall_integral_le`: the choice `t = r + v - c`
  gives a condition on `g` alone, `α ∫ g over [c, v] ≤ r (v - c) + (v - c)² / 2`.
* `SpinGlasses.perceptronParisiValue_eq_log_integral_exp_of_forall_exists_le` and
  `SpinGlasses.perceptronParisiValue_eq_log_integral_exp_of_forall_integral_le`: the case
  `c = r = 0`, where the variational value is the annealed value.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Set
open scoped NNReal

namespace SpinGlasses

variable {f : ℝ → ℝ} {K : ℝ≥0} {α c r : ℝ} {k : ℕ} {ζ q : ℕ → ℝ}

/-- The image of a step path under a nondecreasing nonnegative function is a step path. -/
theorem IsStepPath.comp_monotone (hq : IsStepPath k ζ q) {H : ℝ → ℝ} (hH : Monotone H)
    (h0 : ∀ v, 0 ≤ H v) : IsStepPath k ζ (fun p => if p = 0 then 0 else H (q p)) where
  weight_zero := hq.weight_zero
  weight_last := hq.weight_last
  strictMonoOn_weight := hq.strictMonoOn_weight
  value_zero := rfl
  monotoneOn_value := fun a ha b hb hab => by
    dsimp only
    split_ifs with h1 h2
    exacts [le_rfl, h0 _, absurd (Nat.le_zero.1 (‹b = 0› ▸ hab)) h1,
      hH (hq.monotoneOn_value ha hb hab)]

/-- The overlap `𝔼 tanh² (√r Z)` is less than `1`. -/
theorem integral_tanh_sq_sqrt_lt_one (hr : 0 ≤ r) :
    ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1 < 1 :=
  (strictMonoOn_integral_tanh_sq_sqrt (mem_Ici.2 hr) (mem_Ici.2 (by linarith))
    (lt_add_one r)).trans_le (integral_tanh_sq_sqrt_mem_Icc _).2

/-- **The tangent of the recursion at a constant path, for convex Lipschitz functions.** The
function need not be differentiable. The largest value of the path and `c` are less than `1`, so the
terminal function can be replaced by a smoothing, which has two bounded derivatives. -/
theorem IsStepPath.stepPathRecursion_const_sub_le_of_lipschitzWith (hq : IsStepPath k ζ q)
    (hf : LipschitzWith K f) (hconv : ConvexOn ℝ univ f) (hq1 : q k < 1) (hc : c ∈ Ico (0 : ℝ) 1) :
    stepPathRecursion f 1 1 (fun p => p) κ[c] -
        (∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) *
          ∫ t in c..q (p + 1), oneJumpSecondMoment f 1 c t) / 2 ≤ stepPathRecursion f 1 k ζ q := by
  have hm := hf.continuous.measurable
  have hO := hf.isBigO_one_add_abs
  have hT : q k ⊔ c < 1 := max_lt hq1 hc.2
  obtain ⟨h1, D, D₂, h2⟩ := exists_bounds_deriv_log_integral_exp_comp_add_gaussianReal hm
    (C := K) (fun x y => by simpa only [Real.dist_eq] using hf.dist_le_mul_one_add_dist x y)
    (Real.sqrt_pos.2 (sub_pos.2 hT)).ne'
  obtain ⟨h3, -, h4⟩ := (contDiff_succ_iff_deriv (n := 1)).1 h1
  have hc' : ConvexOn ℝ univ fun x => Real.log (∫ ξ, Real.exp (f (x + √(1 - (q k ⊔ c)) * ξ))
      ∂gaussianReal 0 1) := by
    rw [← parisiRecursion_one_weight_one]
    exact convexOn_parisiRecursion hm hO hconv _ fun _ _ => zero_le_one
  have h := hq.stepPathRecursion_const_sub_le h3 (fun x => (h2 x).1) (h4.differentiable one_ne_zero)
    (fun x => (h2 x).2) hc' (le_max_left _ c) ⟨hc.1, le_max_right (q k) c⟩
  rw [stepPathRecursion_eq_of_smoothing hm hO hq (le_max_left _ c) hT.le,
    stepPathRecursion_eq_of_smoothing hm hO (isStepPath_const hc.1) (T := q k ⊔ c) (by simp)
      hT.le]
  refine le_of_eq_of_le ?_ h
  congr 2
  refine Finset.sum_congr rfl fun p hp => ?_
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  have h5 : q (p + 1) ≤ q k := hq.monotoneOn_value (mem_Iic.2 (Finset.mem_range.1 hp))
    (mem_Iic.2 le_rfl) (Finset.mem_range.1 hp)
  exact oneJumpSecondMoment_eq_of_smoothing hm hO (le_max_right _ _)
    (ht.2.trans (sup_le (le_max_right _ _) (h5.trans (le_max_left _ _)))) hT.le

/-- **A trial field for a path.** If for each value `v` of the path `q` there is `t ≥ 0` with
`A v + ∫ γ over [r, t] ≤ t v`, then there is one field path `h` with the partition of `q`, such that
`A (q p) + ∫ γ over [r, h p] ≤ h p * q p` for all `p`. -/
theorem IsStepPath.exists_fieldPath_forall_le (hq : IsStepPath k ζ q) (hr : 0 ≤ r) {A : ℝ → ℝ}
    (h : ∀ p < k, ∃ t, 0 ≤ t ∧ A (q (p + 1)) + (∫ s in r..t, fieldSecondMoment r s) ≤
      t * q (p + 1)) :
    ∃ h : ℕ → ℝ, IsStepPath k ζ h ∧ ∀ p < k, A (q (p + 1)) +
      (∫ s in r..h (p + 1), fieldSecondMoment r s) ≤ h (p + 1) * q (p + 1) := by
  choose! t ht0 ht using h
  set R := r + ∑ p ∈ Finset.range k, t p with hRdef
  have hsum (p : ℕ) (hp : p < k) : t p ≤ R :=
    (Finset.single_le_sum (f := t) (fun i hi => ht0 i (Finset.mem_range.1 hi))
      (Finset.mem_range.2 hp)).trans (le_add_of_nonneg_left hr)
  have hrR : r ≤ R := le_add_of_nonneg_right
    (Finset.sum_nonneg fun i hi => ht0 i (Finset.mem_range.1 hi))
  have hR := hr.trans hrR
  have hint : IntervalIntegrable (fieldSecondMoment r) volume 0 R :=
    ((continuousOn_fieldSecondMoment hr).mono fun x hx => by
      rw [uIcc_of_le hR] at hx; exact hx.1).intervalIntegrable
  have hΓ := intervalIntegral.continuousOn_primitive_interval' hint
    (by rw [uIcc_of_le hR]; exact ⟨hr, hrR⟩)
  rw [uIcc_of_le hR] at hΓ
  obtain ⟨H, hH, hmax⟩ := isCompact_Icc.exists_monotone_forall_mul_sub_le ⟨0, le_rfl, hR⟩ hΓ
  refine ⟨_, hq.comp_monotone hH fun v => (hmax v).1.1, fun p hp => ?_⟩
  have := (hmax (q (p + 1))).2 (t p) ⟨ht0 p hp, hsum p hp⟩
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
  linarith [ht p hp]

/-- **The lower bound for one path.** If the condition of the criterion holds at the values of the
path `q`, then the variational functional at `q` is at least its value at the constant path `c`. -/
theorem IsStepPath.stepPathRecursion_const_add_isingEntropy_le (hq : IsStepPath k ζ q)
    (hf : LipschitzWith K f) (hconv : ConvexOn ℝ univ f) (hα : 0 ≤ α) (hr : 0 ≤ r)
    (hc : c = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) (hq1 : q k < 1)
    (h : ∀ p < k, ∃ t, 0 ≤ t ∧ α * (∫ s in c..q (p + 1), oneJumpSecondMoment f 1 c s) + r * c +
      (∫ s in r..t, fieldSecondMoment r s) ≤ t * q (p + 1)) :
    ((α * stepPathRecursion f 1 1 (fun p => p) κ[c] : ℝ) : EReal) +
        isingEntropy (stepPath 1 (fun p => p) κ[c]) ≤
      ((α * stepPathRecursion f 1 k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q) := by
  obtain ⟨h, hh, hle⟩ := hq.exists_fieldPath_forall_le hr
    (A := fun v => α * (∫ s in c..v, oneJumpSecondMoment f 1 c s) + r * c) h
  have hc1 : c ∈ Ico (0 : ℝ) 1 :=
    ⟨hc ▸ (integral_tanh_sq_mem_Icc _).1, hc.trans_lt (integral_tanh_sq_sqrt_lt_one hr)⟩
  have h1 := mul_le_mul_of_nonneg_left
    (hq.stepPathRecursion_const_sub_le_of_lipschitzWith hf hconv hq1 hc1) hα
  have h2 := hh.isingFieldFunctional_const_sub_le hr
  have h3 : ∫ u in (0 : ℝ)..1, stepPath k ζ h u * stepPath k ζ q u =
      ∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * (h (p + 1) * q (p + 1)) := by
    have e := hq.integral_eq_sum (g := fun u => stepPath k ζ h u * stepPath k ζ q u)
      (c := fun p => h (p + 1) * q (p + 1))
      (fun i hi u hu => by rw [hq.stepPath_of_mem_Ico hi hu, hh.stepPath_of_mem_Ico hi hu])
      k.zero_le
    rwa [hq.weight_zero, Nat.Ico_zero_eq_range] at e
  have h4 := Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hle p (Finset.mem_range.1 hp))
    (hq.weight_sub_nonneg (Finset.mem_range.1 hp))
  have h5 : ∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * (r * c) = r * c := by
    rw [← Finset.sum_mul, hq.sum_weight_sub, one_mul]
  simp only [mul_add, Finset.sum_add_distrib, h5, mul_left_comm _ α, ← Finset.mul_sum] at h4
  refine le_trans ?_ (add_le_add_right (le_isingEntropy (stepPath k ζ q) hh) _)
  rw [isingEntropy_const hr hc, ← EReal.coe_add, ← EReal.coe_add, h3]
  exact EReal.coe_le_coe_iff.2 (by linarith)

/-- **A criterion for replica symmetry.** Let `f` be convex and Lipschitz, and let
`c = 𝔼 tanh² (√r Z)`. Suppose that for each `v ∈ [0, 1)` there is `t ≥ 0` with
`α ∫ g over [c, v] + r c + ∫ γ over [r, t] ≤ t v`, where `g = oneJumpSecondMoment f 1 c` and
`γ = fieldSecondMoment r`. Then the constant path `c` attains the infimum in the variational formula
of the Ising perceptron at the density `α`. -/
theorem perceptronParisiValue_eq_const_of_forall_exists_le (hf : LipschitzWith K f)
    (hconv : ConvexOn ℝ univ f) (hα : 0 ≤ α) (hr : 0 ≤ r)
    (hc : c = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1)
    (h : ∀ v ∈ Ico (0 : ℝ) 1, ∃ t, 0 ≤ t ∧ α * (∫ s in c..v, oneJumpSecondMoment f 1 c s) + r * c +
      (∫ s in r..t, fieldSecondMoment r s) ≤ t * v) :
    (perceptronParisiValue f α : EReal) =
      ((α * stepPathRecursion f 1 1 (fun p => p) κ[c] : ℝ) : EReal) +
        isingEntropy (stepPath 1 (fun p => p) κ[c]) := by
  have hm := hf.continuous.measurable
  have hO := hf.isBigO_one_add_abs
  have hc1 : c ∈ Icc (0 : ℝ) 1 := by
    rw [hc]
    exact integral_tanh_sq_mem_Icc _
  refine le_antisymm (perceptronParisiValue_le_stepPathRecursion_add_isingEntropy hm hO hα
    (isStepPath_const hc1.1) (by simpa using hc1.2)) ?_
  rw [coe_perceptronParisiValue hm hO hα, ← iInf_isStepPath_lt_one_eq hm hO]
  refine le_iInf₂ fun k ζ => le_iInf₂ fun q hq => le_iInf fun hq1 => ?_
  refine hq.stepPathRecursion_const_add_isingEntropy_le hf hconv hα hr hc hq1
    fun p hp => h _ ⟨?_, ?_⟩
  · exact hq.value_zero.symm.le.trans (hq.monotoneOn_value (mem_Iic.2 k.zero_le) (mem_Iic.2 hp)
      (p + 1).zero_le)
  · exact (hq.monotoneOn_value (mem_Iic.2 hp) (mem_Iic.2 le_rfl) hp).trans_lt hq1

/-- **A condition on the activation alone.** The function `γ = fieldSecondMoment r` has the value
`c` at `r`, and it is `1`-Lipschitz. The choice `t = r + v - c` in the criterion therefore gives the
sufficient condition `α ∫ g over [c, v] ≤ r (v - c) + (v - c)² / 2` for all `v ∈ [0, 1)`. -/
theorem perceptronParisiValue_eq_const_of_forall_integral_le (hf : LipschitzWith K f)
    (hconv : ConvexOn ℝ univ f) (hα : 0 ≤ α) (hr : 0 ≤ r)
    (hc : c = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1)
    (h : ∀ v ∈ Ico (0 : ℝ) 1, α * (∫ s in c..v, oneJumpSecondMoment f 1 c s) ≤
      r * (v - c) + (v - c) ^ 2 / 2) :
    (perceptronParisiValue f α : EReal) =
      ((α * stepPathRecursion f 1 1 (fun p => p) κ[c] : ℝ) : EReal) +
        isingEntropy (stepPath 1 (fun p => p) κ[c]) := by
  refine perceptronParisiValue_eq_const_of_forall_exists_le hf hconv hα hr hc
    fun v hv => ⟨r + v - c, ?_, ?_⟩
  · have := integral_tanh_sq_sqrt_le hr
    linarith [hv.1]
  · have h1 := integral_fieldSecondMoment_le hr (t := r + v - c)
      (by linarith [hv.1, integral_tanh_sq_sqrt_le hr])
    rw [← hc] at h1
    linarith [h v hv]

/-- **The annealed value from the criterion at `c = r = 0`.** If for each `v ∈ [0, 1)` there is
`t ≥ 0` with `α ∫ g over [0, v] + ∫ γ over [0, t] ≤ t v`, then the variational value is
`α log 𝔼 exp f(G)`. For small `v` the condition forces `𝔼 f'(G) exp f(G) = 0` if `α > 0`, which
holds for even `f`. -/
theorem perceptronParisiValue_eq_log_integral_exp_of_forall_exists_le (hf : LipschitzWith K f)
    (hconv : ConvexOn ℝ univ f) (hα : 0 ≤ α)
    (h : ∀ v ∈ Ico (0 : ℝ) 1, ∃ t, 0 ≤ t ∧ α * (∫ s in 0..v, oneJumpSecondMoment f 1 0 s) +
      (∫ s in 0..t, fieldSecondMoment 0 s) ≤ t * v) :
    perceptronParisiValue f α = α * Real.log (∫ y, Real.exp (f y) ∂gaussianReal 0 1) := by
  have e := perceptronParisiValue_eq_const_of_forall_exists_le (c := 0) (r := 0) hf hconv
    hα le_rfl (by simp) (by simpa using h)
  simp only [ite_self, stepPath_const_zero, isingEntropy_zero, add_zero,
    stepPathRecursion_zero_path] at e
  exact EReal.coe_eq_coe_iff.1 e

/-- **The annealed value from a condition on the activation alone:** `α ∫ g over [0, v] ≤ v² / 2`
for all `v ∈ [0, 1)`, where `g` is the second moment of the derivative along the recursion of the
constant path `0`. -/
theorem perceptronParisiValue_eq_log_integral_exp_of_forall_integral_le (hf : LipschitzWith K f)
    (hconv : ConvexOn ℝ univ f) (hα : 0 ≤ α)
    (h : ∀ v ∈ Ico (0 : ℝ) 1, α * (∫ s in 0..v, oneJumpSecondMoment f 1 0 s) ≤ v ^ 2 / 2) :
    perceptronParisiValue f α = α * Real.log (∫ y, Real.exp (f y) ∂gaussianReal 0 1) :=
  perceptronParisiValue_eq_log_integral_exp_of_forall_exists_le hf hconv hα
    fun v hv => ⟨v, hv.1, by
      have h1 := integral_fieldSecondMoment_le le_rfl hv.1
      simp only [Real.sqrt_zero, mul_zero, Real.tanh_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, integral_zero, zero_mul, sub_zero, zero_add] at h1
      linarith [h v hv]⟩

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Topology.Order.PerturbedMaximum
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConstantPathConvexity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConvexityInLaw
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MassTransfer
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetryCriterion
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConstantPathTangent
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TwoValuePath
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.GaussianTanhAverage
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropyStrongConvexity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricFormula
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathOrder
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathRefinement
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathVariance
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.RSFixedPoint

/-!
# The entropy when mass is moved away from a constant path

Let `c = 𝔼 tanh² (√r Z)`. The Ising entropy `S` of the constant path `c` is attained at the constant
field `r`. Move a small mass `e` of the path from the value `c` to a value `v < 1`. This file proves
an upper bound of the entropy to first order in `e`:
`S(path) ≤ S(c) + (e / 2) max over t ≥ 0 of (t v - r c - ∫ γ over [r, t]) + o(e)`,
where `γ = fieldSecondMoment r`. It is stated in the following form. If the entropy of the path is
at least `S(c) + e b(e)`, and `b(e)` tends to `A`, then there is a number `t ≥ 0` with
`A ≤ (t v - r c - ∫ γ over [r, t]) / 2`.

The entropy is a supremum over field paths, and only the field paths with the same partition are
needed. So a near maximizer has two values: `y` on the large part of the interval and `z` on the
small part. These values are bounded, `y` tends to `r`, and a limit point of the values `z` is the
number `t`. The limit of the slopes uses that the field functional is a convex function of the mass
`e`, so that the slopes are nondecreasing in `e`.

## Main results

* `SpinGlasses.IsStepPath.exists_field_of_lt_isingEntropy`: in the definition of the entropy of a
  step path it is enough to take field paths with the same partition.
* `SpinGlasses.exists_forall_isingFieldFunctional_const_add_le`: the trial value of a constant field
  tends to `-∞` at least linearly, if the overlap is less than `1`.
* `SpinGlasses.exists_field_of_isingEntropy_two_values_ge_of_le`,
  `SpinGlasses.exists_field_of_isingEntropy_two_values_ge_of_ge`: the expansion of the entropy for
  `c ≤ v` and for `v ≤ c`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set

namespace SpinGlasses

variable {a b c r v x A : ℝ} {k : ℕ} {ζ q : ℕ → ℝ}

/-! ### Fields with the partition of the path -/

/-- **Fields with the partition of the path are enough:** every number below the entropy of a step
path is below the trial value of a field path with the same partition. -/
theorem IsStepPath.exists_field_of_lt_isingEntropy (hq : IsStepPath k ζ q) {B : ℝ}
    (hB : (B : EReal) < isingEntropy (stepPath k ζ q)) :
    ∃ h, IsStepPath k ζ h ∧ B < isingFieldFunctional k ζ h +
      (∑ p ∈ Finset.range k, (ζ (p + 1) - ζ p) * (h (p + 1) * q (p + 1))) / 2 := by
  simp only [isingEntropy, stepPathConjugate_def, lt_iSup_iff] at hB
  obtain ⟨k', ζ', h', hh', hB⟩ := hB
  have hqm := hq.isMonotonePath le_rfl
  obtain ⟨H, hH, hHT, he, hle⟩ := hqm.exists_monotone_comp_field (hh'.isMonotonePath le_rfl)
  have hh := hq.comp_monotoneOn (hH.monotoneOn _) (hHT 0).1
  have hval (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) : stepPath k ζ (fun p => if p = 0 then 0 else H (q p))
      u = H (stepPath k ζ q u) := by
    obtain ⟨i, hi, hui⟩ := hq.exists_mem_Ico hu
    simp [hh.stepPath_of_mem_Ico hi hui, hq.stepPath_of_mem_Ico hi hui]
  have h1 : monotoneFieldFunctional (fun u => H (stepPath k ζ q u)) ≤
      isingFieldFunctional k ζ (fun p => if p = 0 then 0 else H (q p)) := by
    rw [← monotoneFieldFunctional_stepPath hh]
    exact monotoneFieldFunctional_le_of_forall_integral_le (hh.isMonotonePath (T := h' k') (by
        split_ifs
        exacts [(hHT 0).1.trans (hHT 0).2, (hHT _).2]))
      ⟨hH.comp_monotoneOn hqm.monotoneOn, fun u _ => hHT _⟩ fun s hs =>
        (integral_congr_of_eqOn_Ico hval hs).le
  have h2 := hq.integral_eq_sum (g := fun u => H (stepPath k ζ q u) * stepPath k ζ q u)
    (c := fun p => H (q (p + 1)) * q (p + 1))
    (fun i hi u hu => by rw [hq.stepPath_of_mem_Ico hi hu]) k.zero_le
  rw [hq.weight_zero, Nat.Ico_zero_eq_range] at h2
  refine ⟨_, hh, (EReal.coe_lt_coe_iff.1 hB).trans_le ?_⟩
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
  rw [← he, h2, monotoneFieldFunctional_stepPath hh'] at *
  linarith

/-! ### The field functional at a path with two values -/

/-- The field functional at a path with two values is the value of the recursion of the function
`log cosh - b / 2`, also for the weights `0` and `1`. -/
private theorem isingFieldFunctional_two_values_eq (x a b : ℝ) :
    isingFieldFunctional 2 (twoValues x 1) (twoValues a b) =
      stepPathRecursion (fun x => Real.log (Real.cosh x) - b / 2) b 2 (twoValues x 1)
        (twoValues a b) := rfl

/-- The function `log cosh`, moved by a constant, is convex. -/
private theorem convexOn_log_cosh_sub (a : ℝ) :
    ConvexOn ℝ univ fun x => Real.log (Real.cosh x) - a :=
  (Real.convexOn_log_cosh.add_const (-a)).congr fun _ _ => (sub_eq_add_neg _ _).symm

/-- The field functional is a convex function of the mass. -/
private theorem convexOn_isingFieldFunctional_two_values (a b : ℝ) : ConvexOn ℝ (Icc 0 1) fun x =>
    isingFieldFunctional 2 (twoValues x 1) (twoValues a b) :=
  convexOn_stepPathRecursion_two_values_weight (lipschitzWith_log_cosh_sub_const (b / 2))
    (convexOn_log_cosh_sub _) b a b

/-- The field functional is a continuous function of the two values. -/
private theorem continuous_isingFieldFunctional_two_values (x : ℝ) : Continuous fun z : ℝ × ℝ =>
    isingFieldFunctional 2 (twoValues x 1) (twoValues z.1 z.2) := by
  have h2 : Continuous fun z : ℝ × ℝ => twoValues z.1 z.2 := continuous_pi fun
    | 0 => continuous_const
    | 1 => continuous_fst
    | _ + 2 => continuous_snd
  have h3 : Continuous fun z : ℝ × ℝ => Function.update (twoValues z.1 z.2) (2 + 1) z.2 :=
    h2.update _ continuous_snd
  have h := continuous_parisiRecursion (P := ℝ × ℝ)
    (F := fun z x => Real.log (Real.cosh x) - z.2 / 2)
    ((Real.lipschitzWith_log_cosh.continuous.comp continuous_snd).sub (by fun_prop))
    (fun z => lipschitzWith_log_cosh_sub_const (z.2 / 2)) (2 + 1) (twoValues x 1)
    (δ := fun z p => √(Function.update (twoValues z.1 z.2) (2 + 1) z.2 (p + 1) -
      twoValues z.1 z.2 p)) (continuous_pi fun p => (((continuous_apply (p + 1)).comp h3).sub
        ((continuous_apply p).comp h2)).sqrt)
  simp only [isingFieldFunctional_two_values_eq, stepPathRecursion_def]
  exact h.comp (f := fun z : ℝ × ℝ => (z, 0)) (by fun_prop)

/-- The field functional for the weights `1` and `0`. -/
private theorem isingFieldFunctional_two_values_weight (ha : 0 ≤ a) (hab : a ≤ b) :
    isingFieldFunctional 2 (twoValues 1 1) (twoValues a b) =
        isingFieldFunctional 1 (fun p => p) κ[a] ∧
      isingFieldFunctional 2 (twoValues 0 1) (twoValues a b) =
        isingFieldFunctional 1 (fun p => p) κ[b] := by
  have hL := lipschitzWith_log_cosh_sub_const (b / 2)
  rw [isingFieldFunctional_eq_stepPathRecursion (isStepPath_const ha) (T := b) (by simpa),
    isingFieldFunctional_eq_stepPathRecursion (isStepPath_const (ha.trans hab)) (T := b) (by simp)]
  exact ⟨stepPathRecursion_two_values_weight_one hL.continuous.measurable hL.isBigO_one_add_abs hab
    le_rfl, stepPathRecursion_two_values_weight_zero hL.continuous.measurable
      hL.isBigO_one_add_abs ha hab⟩

/-- The two derivatives of the field functional in the mass. -/
private theorem tendsto_isingFieldFunctional_two_values (ha : 0 ≤ a) (hab : a ≤ b) :
    Tendsto (fun e : ℝ => (isingFieldFunctional 2 (twoValues (1 - e) 1) (twoValues a b) -
        isingFieldFunctional 1 (fun p => p) κ[a]) / e) (𝓝[>] 0)
      (𝓝 (-(∫ s in a..b, fieldSecondMoment a s) / 2)) ∧
    Tendsto (fun e : ℝ => (isingFieldFunctional 2 (twoValues e 1) (twoValues a b) -
        isingFieldFunctional 1 (fun p => p) κ[b]) / e) (𝓝[>] 0)
      (𝓝 (-(∫ s in b..a, fieldSecondMoment b s) / 2)) := by
  obtain ⟨h1, h2, h3, h4⟩ := log_cosh_sub_const_derivative_bounds (b / 2)
  have h5 := tendsto_stepPathRecursion_two_values_sub_div_one_sub h1 h2 h3 h4 ha hab le_rfl
  have h6 := tendsto_stepPathRecursion_two_values_sub_div h1 h2 h3 h4 ha hab le_rfl
  simp only [oneJumpSecondMoment_log_cosh_sub] at h5 h6
  rw [isingFieldFunctional_eq_stepPathRecursion (isStepPath_const ha) (T := b) (by simpa),
    isingFieldFunctional_eq_stepPathRecursion (isStepPath_const (ha.trans hab)) (T := b) (by simp),
    intervalIntegral.integral_symm a b, neg_neg]
  exact ⟨h5, h6⟩

/-! ### Constant fields -/

/-- The trial value of a constant field is at most the entropy of the constant path. -/
private theorem isingFieldFunctional_const_add_le (hr : 0 ≤ r)
    (hc : c = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) {y : ℝ} (hy : 0 ≤ y) :
    isingFieldFunctional 1 (fun p => p) κ[y] + y * c / 2 ≤
      isingFieldFunctional 1 (fun p => p) κ[r] + r * c / 2 := by
  have h := le_isingEntropy (stepPath 1 (fun p => p) κ[c]) (isStepPath_const hy)
  rw [isingEntropy_const hr hc, EReal.coe_le_coe_iff, integral_congr_of_eqOn_Ico
    (g' := fun _ => y * c) (fun u hu => by rw [stepPath_const _ hu.1, stepPath_const _ hu.1])
      (left_mem_Icc.2 zero_le_one)] at h
  simpa using h

/-- **The trial value of a constant field** `y` is at most `C - (1 - v) y / 4` for the overlap
`v < 1`. -/
theorem exists_forall_isingFieldFunctional_const_add_le (hv : v ∈ Ico (0 : ℝ) 1) :
    ∃ C, ∀ y, 0 ≤ y → isingFieldFunctional 1 (fun p => p) κ[y] + y * v / 2 ≤
      C - (1 - v) / 4 * y := by
  obtain ⟨r, hr, h⟩ := exists_integral_tanh_sq_sqrt_eq (c := (1 + v) / 2)
    ⟨by linarith [hv.1], by linarith [hv.2]⟩
  refine ⟨isingFieldFunctional 1 (fun p => p) κ[r] + r * ((1 + v) / 2) / 2, fun y hy => ?_⟩
  have := isingFieldFunctional_const_add_le (r := r) (by linarith [hv.1]) h.symm hy
  linarith

/-- **The constant field in the entropy of a constant path is unique.** -/
theorem eq_of_isingFieldFunctional_const_add_eq (hr : 0 ≤ r)
    (hc : c = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) {y : ℝ} (hy : 0 ≤ y)
    (h : isingFieldFunctional 1 (fun p => p) κ[y] + y * c / 2 =
      isingFieldFunctional 1 (fun p => p) κ[r] + r * c / 2) : y = r := by
  have hd {x : ℝ} (hx : 0 < x) : HasDerivAt (fun x => isingFieldFunctional 1 (fun p => p) κ[x] +
      x * c / 2) (-(∫ z, Real.tanh (z * √x) ^ 2 ∂gaussianReal 0 1) / 2 + c / 2) x :=
    (hasDerivAt_isingFieldFunctional_const hx).add
      ((((hasDerivAt_id x).mul_const c).div_const 2).congr_deriv (by ring))
  have hconc : StrictConcaveOn ℝ (Ici 0) fun x => isingFieldFunctional 1 (fun p => p) κ[x] +
      x * c / 2 := by
    refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) ?_ fun a ha b hb hab => ?_
    · exact (((continuous_isingFieldFunctional_two_values 1).comp (by fun_prop :
        Continuous fun x : ℝ => (x, x))).continuousOn.congr fun x hx =>
          (isingFieldFunctional_two_values_weight hx le_rfl).1.symm).add (by fun_prop)
    · rw [interior_Ici, mem_Ioi] at ha hb
      rw [(hd ha).deriv, (hd hb).deriv]
      have := strictMonoOn_integral_tanh_sq_sqrt (mem_Ici.2 ha.le) (mem_Ici.2 hb.le) hab
      dsimp only at this
      linarith
  exact hconc.eq_of_isMaxOn (fun x hx => (isingFieldFunctional_const_add_le hr hc hx).trans_eq
    h.symm) (fun x hx => isingFieldFunctional_const_add_le hr hc hx) hy hr

/-! ### The expansion of the entropy -/

/-- The fields of the near maximizers are bounded: `S + e (A - 1)` is at most the convex combination
of the trial values of the two constant fields. -/
private theorem exists_bound_of_near_maximizer (hc : c ∈ Ico (0 : ℝ) 1) (hv : v ∈ Ico (0 : ℝ) 1)
    (S A : ℝ) : ∃ R, ∀ e ∈ Ioo (0 : ℝ) (1 / 2), ∀ y z, 0 ≤ y → 0 ≤ z →
      isingFieldFunctional 1 (fun p => p) κ[y] + y * c / 2 ≤ S →
      S + e * (A - 1) ≤ (1 - e) * (isingFieldFunctional 1 (fun p => p) κ[y] + y * c / 2) +
        e * (isingFieldFunctional 1 (fun p => p) κ[z] + z * v / 2) → y ≤ R ∧ z ≤ R := by
  obtain ⟨C₁, hC₁⟩ := exists_forall_isingFieldFunctional_const_add_le hc
  obtain ⟨C₂, hC₂⟩ := exists_forall_isingFieldFunctional_const_add_le hv
  have hdiv {u y Y : ℝ} (hu : u < 1) (h : (1 - u) / 4 * y ≤ Y) : y ≤ Y * 4 / (1 - u) := by
    rw [le_div_iff₀ (sub_pos.2 hu)]
    linarith
  refine ⟨max ((C₁ - S + |C₂ - S - (A - 1)|) * 4 / (1 - c)) ((C₂ - S - (A - 1)) * 4 / (1 - v)),
    fun e he y z hy hz hyS h => ?_⟩
  have h1 := hC₁ y hy
  have h2 := hC₂ z hz
  generalize isingFieldFunctional 1 (fun p => p) κ[y] + y * c / 2 = φ at *
  generalize isingFieldFunctional 1 (fun p => p) κ[z] + z * v / 2 = ψ at *
  have h3 : (1 - e) * (S - φ) ≤ e * (ψ - S - (A - 1)) := by linarith
  have h4 : 0 ≤ ψ - S - (A - 1) := le_of_mul_le_mul_left ((mul_zero e).trans_le
    ((mul_nonneg (by linarith [he.2]) (sub_nonneg.2 hyS)).trans h3)) he.1
  have h5 : S - φ ≤ ψ - S - (A - 1) := by
    refine le_of_mul_le_mul_left (h3.trans (mul_le_mul_of_nonneg_right ?_ h4))
      (by linarith [he.2] : 0 < 1 - e)
    linarith [he.2]
  have h6 : 0 ≤ (1 - v) / 4 * z := mul_nonneg (by linarith [hv.2]) hz
  exact ⟨(hdiv hc.2 (by linarith [le_abs_self (C₂ - S - (A - 1))])).trans (le_max_left _ _),
    (hdiv hv.2 (by linarith)).trans (le_max_right _ _)⟩

/-- The compactness argument for both cases. The number `L e (y, z)` is the value of the field
functional at the path with the value `y` on a set of measure `1 - e` and `z` on a set of measure
`e`. The set `D` is the set of the pairs `(y, z)` with the right order. -/
private theorem exists_field_of_eventually_exists_le (hr : 0 ≤ r)
    (hc : c = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) (hv : v ∈ Ico (0 : ℝ) 1)
    {D : Set (ℝ × ℝ)} (hD : IsClosed D) (hD0 : ∀ p ∈ D, 0 ≤ p.1 ∧ 0 ≤ p.2) {L : ℝ → ℝ × ℝ → ℝ}
    (hcont : ∀ e, Continuous (L e)) (hconv : ∀ p ∈ D, ConvexOn ℝ (Icc 0 1) fun e => L e p)
    (h0 : ∀ p ∈ D, L 0 p = isingFieldFunctional 1 (fun p => p) κ[p.1])
    (h1 : ∀ p ∈ D, L 1 p = isingFieldFunctional 1 (fun p => p) κ[p.2])
    (hlim : ∀ p ∈ D, Tendsto (fun e => (L e p - isingFieldFunctional 1 (fun p => p) κ[p.1]) / e)
      (𝓝[>] 0) (𝓝 (-(∫ s in p.1..p.2, fieldSecondMoment p.1 s) / 2))) {b : ℝ → ℝ}
    (hb : Tendsto b (𝓝[>] 0) (𝓝 A))
    (h : ∀ᶠ e in 𝓝[>] 0, ∃ p ∈ D, isingFieldFunctional 1 (fun p => p) κ[r] + r * c / 2 + e * b e ≤
      L e p + ((1 - e) * (p.1 * c) + e * (p.2 * v)) / 2) :
    ∃ t, 0 ≤ t ∧ A ≤ (t * v - r * c - ∫ s in r..t, fieldSecondMoment r s) / 2 := by
  have hc1 : c ∈ Ico (0 : ℝ) 1 :=
    ⟨hc ▸ (integral_tanh_sq_sqrt_mem_Icc r).1, hc.trans_lt (integral_tanh_sq_sqrt_lt_one hr)⟩
  have hφS (p : ℝ × ℝ) (hp : p ∈ D) := isingFieldFunctional_const_add_le hr hc (hD0 p hp).1
  obtain ⟨R, hR⟩ := exists_bound_of_near_maximizer hc1 hv
    (isingFieldFunctional 1 (fun p => p) κ[r] + r * c / 2) A
  have hc0 : Continuous fun p : ℝ × ℝ => L 0 p + p.1 * c / 2 := by
    have := hcont 0
    fun_prop
  have hce (e : ℝ) : Continuous fun p : ℝ × ℝ =>
      (L e p - L 0 p) / e + (p.2 * v - p.1 * c) / 2 := by
    have := hcont e
    have := hcont 0
    fun_prop
  -- the near maximizers are in a compact set
  have hK : IsCompact (D ∩ Icc (0, 0) (R, R)) := isCompact_Icc.inter_left hD
  obtain ⟨p, ⟨hp, -⟩, hp1, hp2⟩ := hK.exists_eq_forall_le_of_eventually_exists_add_mul_le
    (φ := fun p => L 0 p + p.1 * c / 2) (b := b) (A := A)
    (m := isingFieldFunctional 1 (fun p => p) κ[r] + r * c / 2)
    (ρ := fun e p => (L e p - L 0 p) / e + (p.2 * v - p.1 * c) / 2)
    (hc0.upperSemicontinuous.upperSemicontinuousOn _)
    (fun p hp => by rw [h0 p hp.1]; exact hφS p hp.1)
    (fun e _ => (hce e).upperSemicontinuous.upperSemicontinuousOn _)
    (fun p hp x hx y hy hxy => by
      have := (hconv p hp.1).secant_mono (a := 0) (by simp) (Ioc_subset_Icc_self hx)
        (Ioc_subset_Icc_self hy) hx.1.ne' hy.1.ne' hxy
      simp only [sub_zero] at this
      exact add_le_add this le_rfl) hb (by
      filter_upwards [h, hb.eventually_const_lt (sub_one_lt A),
        Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with e ⟨p, hp, h2⟩ h3 he
      obtain ⟨-, h4⟩ := hconv p hp
      replace h4 := h4 (x := 0) (by simp) (y := 1) (by simp) (a := 1 - e) (b := e)
        (by linarith [he.2]) he.1.le (by ring)
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add, h0 p hp, h1 p hp] at h4
      obtain ⟨h5, h6⟩ := hR e he p.1 p.2 (hD0 p hp).1 (hD0 p hp).2 (hφS p hp) (by
        linarith [mul_le_mul_of_nonneg_left h3.le he.1.le])
      refine ⟨p, ⟨hp, ⟨(hD0 p hp).1, (hD0 p hp).2⟩, h5, h6⟩, h2.trans_eq ?_⟩
      have := he.1.ne'
      field_simp
      ring)
  have hp3 : p.1 = r := by
    refine eq_of_isingFieldFunctional_const_add_eq hr hc (hD0 p hp).1 ?_
    rw [← h0 p hp]
    exact hp1
  refine ⟨p.2, (hD0 p hp).2, ?_⟩
  have h2 := ge_of_tendsto ((hlim p hp).add_const ((p.2 * v - p.1 * c) / 2)) (by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with e he
    have := hp2 e ⟨he.1, he.2.le⟩
    rwa [h0 p hp] at this)
  rw [hp3] at h2
  linarith

/-- A near maximizer in the entropy of a path with two values has two values. -/
private theorem exists_two_values_field_of_lt_isingEntropy (hx : x ∈ Ioo (0 : ℝ) 1) (ha : 0 ≤ a)
    (hab : a ≤ b) {B e s : ℝ} (he : 0 < e) (hB : ((B + e * s : ℝ) : EReal) ≤
      isingEntropy (stepPath 2 (twoValues x 1) (twoValues a b))) :
    ∃ y z, 0 ≤ y ∧ y ≤ z ∧ B + e * (s - e) ≤
      isingFieldFunctional 2 (twoValues x 1) (twoValues y z) +
        (x * (y * a) + (1 - x) * (z * b)) / 2 := by
  have h0 : B + e * (s - e) < B + e * s := by linarith [mul_pos he he]
  obtain ⟨h, hh, hB⟩ := (isStepPath_twoValues_weight hx ha hab).exists_field_of_lt_isingEntropy
    ((EReal.coe_lt_coe_iff.2 h0).trans_le hB)
  have h1 := hh.value_nonneg one_le_two
  have h2 := hh.value_le_succ one_lt_two
  refine ⟨h 1, h 2, h1, h2, hB.le.trans_eq ?_⟩
  rw [isingFieldFunctional_eq_of_ae_eq hh (isStepPath_twoValues_weight hx h1 h2)
    (.of_eq (funext fun u => by simp [stepPath_def, Finset.sum_range_succ, hh.value_zero]))]
  simp [Finset.sum_range_succ]

/-- **The entropy when mass is moved to a larger value.** Let `c = 𝔼 tanh² (√r Z) ≤ v < 1`, and
consider the paths with the value `c` on `[0, 1 - e)` and `v` on `[1 - e, 1)`. If their entropy is
at least `S(c) + e b(e)` for small `e`, and `b(e)` tends to `A`, then there is `t ≥ 0` with
`A ≤ (t v - r c - ∫ γ over [r, t]) / 2`. -/
theorem exists_field_of_isingEntropy_two_values_ge_of_le (hr : 0 ≤ r)
    (hc : c = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) (hcv : c ≤ v) (hv : v < 1) {b : ℝ → ℝ}
    (hb : Tendsto b (𝓝[>] 0) (𝓝 A))
    (h : ∀ᶠ e in 𝓝[>] 0, ((isingFieldFunctional 1 (fun p => p) κ[r] + r * c / 2 + e * b e : ℝ) :
      EReal) ≤ isingEntropy (stepPath 2 (twoValues (1 - e) 1) (twoValues c v))) :
    ∃ t, 0 ≤ t ∧ A ≤ (t * v - r * c - ∫ s in r..t, fieldSecondMoment r s) / 2 := by
  have hc0 : 0 ≤ c := hc ▸ (integral_tanh_sq_sqrt_mem_Icc r).1
  refine exists_field_of_eventually_exists_le hr hc ⟨hc0.trans hcv, hv⟩
    (D := {p | 0 ≤ p.1 ∧ p.1 ≤ p.2})
    ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_fst continuous_snd)) (fun p hp => ⟨hp.1, hp.1.trans hp.2⟩)
    (L := fun e p => isingFieldFunctional 2 (twoValues (1 - e) 1) (twoValues p.1 p.2))
    (fun e => continuous_isingFieldFunctional_two_values _)
    (fun p _ => ⟨convex_Icc 0 1, fun x hx y hy s t hs ht hst => ?_⟩)
    (fun p hp => by
      simpa only [sub_zero] using (isingFieldFunctional_two_values_weight hp.1 hp.2).1)
    (fun p hp => by
      simpa only [sub_self] using (isingFieldFunctional_two_values_weight hp.1 hp.2).2)
    (fun p hp => (tendsto_isingFieldFunctional_two_values hp.1 hp.2).1)
    (b := fun e => b e - e) (by simpa using hb.sub (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))
    ?_
  · obtain ⟨-, h1⟩ := convexOn_isingFieldFunctional_two_values p.1 p.2
    replace h1 := h1 (x := 1 - x)
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ (y := 1 - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
        hs ht hst
    simp only [smul_eq_mul] at h1 ⊢
    rwa [show 1 - (s * x + t * y) = s * (1 - x) + t * (1 - y) by linear_combination -hst]
  · filter_upwards [h, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with e h1 he
    obtain ⟨y, z, hy, hyz, h2⟩ := exists_two_values_field_of_lt_isingEntropy (x := 1 - e)
      ⟨by linarith [he.2], by linarith [he.1]⟩ hc0 hcv he.1 h1
    refine ⟨(y, z), ⟨hy, hyz⟩, h2.trans_eq ?_⟩
    ring

/-- **The entropy when mass is moved to a smaller value.** Let `v ≤ c = 𝔼 tanh² (√r Z)`, and
consider the paths with the value `v` on `[0, e)` and `c` on `[e, 1)`. If their entropy is at least
`S(c) + e b(e)` for small `e`, and `b(e)` tends to `A`, then there is `t ≥ 0` with
`A ≤ (t v - r c - ∫ γ over [r, t]) / 2`. -/
theorem exists_field_of_isingEntropy_two_values_ge_of_ge (hr : 0 ≤ r)
    (hc : c = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) (hv : 0 ≤ v) (hvc : v ≤ c) {b : ℝ → ℝ}
    (hb : Tendsto b (𝓝[>] 0) (𝓝 A))
    (h : ∀ᶠ e in 𝓝[>] 0, ((isingFieldFunctional 1 (fun p => p) κ[r] + r * c / 2 + e * b e : ℝ) :
      EReal) ≤ isingEntropy (stepPath 2 (twoValues e 1) (twoValues v c))) :
    ∃ t, 0 ≤ t ∧ A ≤ (t * v - r * c - ∫ s in r..t, fieldSecondMoment r s) / 2 := by
  have hc1 : c < 1 := hc.trans_lt (integral_tanh_sq_sqrt_lt_one hr)
  refine exists_field_of_eventually_exists_le hr hc ⟨hv, hvc.trans_lt hc1⟩
    (D := {p | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd continuous_fst)) (fun p hp => ⟨hp.1.trans hp.2, hp.1⟩)
    (L := fun e p => isingFieldFunctional 2 (twoValues e 1) (twoValues p.2 p.1))
    (fun e => (continuous_isingFieldFunctional_two_values e).comp
      (f := fun p : ℝ × ℝ => (p.2, p.1)) (by fun_prop))
    (fun p _ => convexOn_isingFieldFunctional_two_values p.2 p.1)
    (fun p hp => (isingFieldFunctional_two_values_weight hp.1 hp.2).2)
    (fun p hp => (isingFieldFunctional_two_values_weight hp.1 hp.2).1)
    (fun p hp => (tendsto_isingFieldFunctional_two_values hp.1 hp.2).2)
    (b := fun e => b e - e) (by simpa using hb.sub (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))
    ?_
  filter_upwards [h, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with e h1 he
  obtain ⟨y, z, hy, hyz, h2⟩ := exists_two_values_field_of_lt_isingEntropy he hv hvc he.1 h1
  refine ⟨(z, y), ⟨hy, hyz⟩, h2.trans_eq ?_⟩
  ring

end SpinGlasses

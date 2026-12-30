/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiDisjointSupports
import LeanMachineLearning.ForMathlib.Probability.PositiveAssociation
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Moments.Convex

/-!
# Janson's inequality

Let `Z = ∑ a, Y a` be a finite sum of nonnegative square integrable random variables, and for every
`a` let `N a` be a set of indices, the neighbours of `a`. Put `m = 𝔼 Z` and
`Δ = ∑ a, ∑ b ∈ N a, 𝔼 (Y a * Y b)`. Janson's inequality is a bound for the lower tail:
`𝔼 exp (t (Z - m)) ≤ exp ((exp (t Δ / m) - t Δ / m - 1) m² / Δ)` for `t ≤ 0`, and so
`ℙ (Z ≤ m - s) ≤ exp (-s² / (2 Δ))` for `s ≥ 0`.

It holds if `𝔼 (Y a * exp (t ∑ b ∈ N a, Y b)) * 𝔼 exp (t Z) ≤ 𝔼 (Y a * exp (t Z))` for `t ≤ 0`. This
condition is satisfied if every `Y a` is a product of nonnegative monotone functions of independent
variables `x i`, `i ∈ S a`, and `N a` contains all `b` such that `S a` and `S b` intersect. The
classical case is that of the products of independent variables with values in `{0, 1}`. The
condition follows from Harris' inequality for the measure with the density `Y a`, which is a product
measure too.

## Main results

* `ProbabilityTheory.integral_prod_mul_mul_integral_prod_mul_le`: Harris' inequality for a product
  measure with a product density.
* `ProbabilityTheory.cgf_sum_le_of_integral_mul_exp_ge`: Janson's inequality under the condition
  above.
* `ProbabilityTheory.iIndepFun.cgf_sum_prod_le`: Janson's inequality for products of monotone
  functions of independent variables.
* `ProbabilityTheory.iIndepFun.measureReal_sum_prod_le_sub_le`,
  `ProbabilityTheory.iIndepFun.measureReal_forall_prod_eq_zero_le`: the lower tail, and the
  probability that all products vanish.
* `ProbabilityTheory.iIndepFun.measureReal_sum_prod_le_sub_le_of_nonneg`: the lower tail for
  products of independent nonnegative variables.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 6.31 and Remark 6.6.
-/

public section

open MeasureTheory Real Set
open scoped ENNReal

namespace ProbabilityTheory

section Abstract

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype κ] {Y : κ → Ω → ℝ} {N : κ → Finset κ}

/-- The comparison function in Janson's inequality has the derivative `m * exp (s * Δ / m)`, also
for `Δ = 0` and `m = 0`. -/
private theorem hasDerivAt_janson (m Δ s : ℝ) :
    HasDerivAt (fun s ↦ s * m + (exp (s * Δ / m) - s * Δ / m - 1) * (m ^ 2 / Δ))
      (m * exp (s * Δ / m)) s := by
  have h : HasDerivAt (fun s ↦ s * Δ / m) (Δ / m) s := by
    simpa using ((hasDerivAt_id' s).mul_const Δ).div_const m
  refine (((hasDerivAt_id' s).mul_const m).fun_add
    (((h.exp.fun_sub h).sub_const 1).mul_const _)).congr_deriv ?_
  rcases eq_or_ne Δ 0 with rfl | hΔ
  · simp
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  field_simp
  ring

/-- The second moments in Janson's inequality bound the mean of `Z * exp (s Z)` from below. -/
private theorem mul_exp_mul_mgf_le (h0 : ∀ a, 0 ≤ᵐ[μ] Y a) (hY : ∀ a, MemLp (Y a) 2 μ) {s : ℝ}
    (hs : s ≤ 0) (h : ∀ a, (∫ ω, Y a ω * exp (s * ∑ b ∈ N a, Y b ω) ∂μ) *
      mgf (fun ω ↦ ∑ b, Y b ω) μ s ≤ ∫ ω, Y a ω * exp (s * ∑ b, Y b ω) ∂μ) :
    (∑ a, ∫ ω, Y a ω ∂μ) * exp (s * (∑ a, ∑ b ∈ N a, ∫ ω, Y a ω * Y b ω ∂μ) /
      ∑ a, ∫ ω, Y a ω ∂μ) * mgf (fun ω ↦ ∑ b, Y b ω) μ s ≤
        ∑ a, ∫ ω, Y a ω * exp (s * ∑ b, Y b ω) ∂μ := by
  have hi (a : κ) : Integrable (Y a) μ := (hY a).integrable one_le_two
  set m := ∑ a, ∫ ω, Y a ω ∂μ with hm
  set Δ := ∑ a, ∑ b ∈ N a, ∫ ω, Y a ω * Y b ω ∂μ with hΔ
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun a _ ↦ integral_nonneg_of_ae (h0 a)
  rcases hm0.eq_or_lt with hm0 | hm0
  · rw [← hm0, zero_mul, zero_mul]
    exact Finset.sum_nonneg fun a _ ↦ integral_nonneg_of_ae
      ((h0 a).mono fun ω hω ↦ mul_nonneg hω (exp_pos _).le)
  refine le_trans ?_ (Finset.sum_le_sum fun a _ ↦ h a)
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ mgf_nonneg
  -- Use the tangent of the exponential function at `c = s * Δ / m`.
  set c := s * Δ / m with hc
  have hij (a b : κ) : Integrable (fun ω ↦ Y a ω * Y b ω) μ := (hY a).integrable_mul (hY b)
  have hie (a : κ) : Integrable (fun ω ↦ Y a ω * exp (s * ∑ b ∈ N a, Y b ω)) μ := by
    refine (hi a).mul_bdd (c := 1) ?_ ?_
    · exact continuous_exp.comp_aestronglyMeasurable
        ((Finset.aestronglyMeasurable_fun_sum _ fun b _ ↦ (hi b).1).const_mul s)
    filter_upwards [ae_all_iff.2 h0] with ω hω
    rw [norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg hs (Finset.sum_nonneg fun b _ ↦ hω b)
  have ha (a : κ) : exp c * ((1 - c) * ∫ ω, Y a ω ∂μ + s * ∑ b ∈ N a, ∫ ω, Y a ω * Y b ω ∂μ) ≤
      ∫ ω, Y a ω * exp (s * ∑ b ∈ N a, Y b ω) ∂μ := by
    have hsum : Integrable (fun ω ↦ ∑ b ∈ N a, Y a ω * Y b ω) μ :=
      integrable_finsetSum _ fun b _ ↦ hij a b
    rw [← integral_finsetSum _ fun b _ ↦ hij a b, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hi a).const_mul _) (hsum.const_mul s), ← integral_const_mul]
    refine integral_mono_ae ((((hi a).const_mul _).add (hsum.const_mul s)).const_mul _) (hie a)
      ((h0 a).mono fun ω hω ↦ ?_)
    have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp (s * ∑ b ∈ N a, Y b ω - c)) (exp_pos c).le
    rw [← exp_add, add_sub_cancel] at h1
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 hω)
    simp only [← Finset.mul_sum]
    ring
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun a _ ↦ ha a)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hm, ← hΔ]
  have h2 : c * m = s * Δ := div_mul_cancel₀ _ hm0.ne'
  linear_combination exp c * h2

/-- The bound `exp x - x - 1 ≤ x² / 2` for `x ≤ 0`. -/
private theorem exp_sub_sub_one_le_sq_div_two_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    exp x - x - 1 ≤ x ^ 2 / 2 := by
  have h := quadratic_le_exp_of_nonneg (neg_nonneg.2 hx)
  have h1 : exp x * (1 - x + x ^ 2 / 2) ≤ 1 := by
    have h2 := mul_le_mul_of_nonneg_left h (exp_pos x).le
    rw [← exp_add, add_neg_cancel, exp_zero] at h2
    linarith
  nlinarith [exp_pos x, sq_nonneg x, sq_nonneg (x ^ 2)]

/-- **Janson's inequality** for a finite sum `Z` of nonnegative square integrable random variables
`Y a`. Let `𝔼 (Y a * exp (s ∑ b ∈ N a, Y b)) * 𝔼 exp (s Z) ≤ 𝔼 (Y a * exp (s Z))` for all `a` and
`s ≤ 0`. With `m = 𝔼 Z` and `Δ = ∑ a, ∑ b ∈ N a, 𝔼 (Y a * Y b)` we have
`log 𝔼 exp (t Z) ≤ t m + (exp (t Δ / m) - t Δ / m - 1) m² / Δ` for `t ≤ 0`. -/
theorem cgf_sum_le_of_integral_mul_exp_ge (h0 : ∀ a, 0 ≤ᵐ[μ] Y a) (hY : ∀ a, MemLp (Y a) 2 μ)
    (h : ∀ a, ∀ s ≤ 0, (∫ ω, Y a ω * exp (s * ∑ b ∈ N a, Y b ω) ∂μ) *
      mgf (fun ω ↦ ∑ b, Y b ω) μ s ≤ ∫ ω, Y a ω * exp (s * ∑ b, Y b ω) ∂μ)
    {m Δ : ℝ} (hm : m = ∑ a, ∫ ω, Y a ω ∂μ) (hΔ : Δ = ∑ a, ∑ b ∈ N a, ∫ ω, Y a ω * Y b ω ∂μ)
    {t : ℝ} (ht : t ≤ 0) :
    cgf (fun ω ↦ ∑ a, Y a ω) μ t ≤
      t * m + (exp (t * Δ / m) - t * Δ / m - 1) * (m ^ 2 / Δ) := by
  have hZm : AEStronglyMeasurable (fun ω ↦ ∑ a, Y a ω) μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun a _ ↦ (hY a).aestronglyMeasurable
  set Z : Ω → ℝ := fun ω ↦ ∑ a, Y a ω
  have he (s : ℝ) (hs : s ≤ 0) : Integrable (fun ω ↦ exp (s * Z ω)) μ := by
    refine .of_bound (by fun_prop) 1 ?_
    filter_upwards [ae_all_iff.2 h0] with ω hω
    rw [norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg hs (Finset.sum_nonneg fun b _ ↦ hω b)
  have hint (s : ℝ) (hs : s < 0) : s ∈ interior (integrableExpSet Z μ) :=
    interior_mono (fun r hr ↦ he r (le_of_lt hr)) (by simpa using hs : s ∈ interior (Iio 0))
  let ψ (s : ℝ) : ℝ := s * m + (exp (s * Δ / m) - s * Δ / m - 1) * (m ^ 2 / Δ)
  have hψ (s : ℝ) : HasDerivAt ψ (m * exp (s * Δ / m)) s := hasDerivAt_janson m Δ s
  have hcont : ContinuousOn (fun s ↦ cgf Z μ s - ψ s) (Icc t 0) :=
    ((TauCeti.continuousOn_mgf_Icc (he t ht) (he 0 le_rfl)).log fun s hs ↦
      (mgf_pos (he s hs.2)).ne').sub fun s _ ↦ (hψ s).continuousAt.continuousWithinAt
  have hd (s : ℝ) (hs : s ∈ interior (Icc t 0)) :
      HasDerivAt (fun s ↦ cgf Z μ s - ψ s) (deriv (cgf Z μ) s - m * exp (s * Δ / m)) s := by
    rw [interior_Icc] at hs
    exact (analyticAt_cgf (hint s hs.2)).differentiableAt.hasDerivAt.fun_sub (hψ s)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc t 0) hcont
    (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
  · have := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    simpa [ψ, sub_nonpos] using this
  · rw [(hd s hs).deriv, sub_nonneg]
    rw [interior_Icc] at hs
    rw [deriv_cgf (hint s hs.2), le_div_iff₀ (mgf_pos (he s hs.2.le))]
    have key := mul_exp_mul_mgf_le h0 hY hs.2.le fun a ↦ h a s hs.2.le
    rw [← hm, ← hΔ, ← integral_finsetSum _ fun a _ ↦ ?_] at key
    · simpa only [Z, Finset.sum_mul] using key
    refine ((hY a).integrable one_le_two).mul_bdd (c := 1) (he s hs.2.le).1 ?_
    filter_upwards [ae_all_iff.2 h0] with ω hω
    rw [norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg hs.2.le (Finset.sum_nonneg fun b _ ↦ hω b)

/-- **The lower tail in Janson's inequality.** With `m` and `Δ` as in
`ProbabilityTheory.cgf_sum_le_of_integral_mul_exp_ge`, `ℙ (Z ≤ m - s) ≤ exp (-s² / (2 Δ))`. -/
theorem measureReal_sum_le_sub_le_of_integral_mul_exp_ge (h0 : ∀ a, 0 ≤ᵐ[μ] Y a)
    (hY : ∀ a, MemLp (Y a) 2 μ)
    (h : ∀ a, ∀ s ≤ 0, (∫ ω, Y a ω * exp (s * ∑ b ∈ N a, Y b ω) ∂μ) *
      mgf (fun ω ↦ ∑ b, Y b ω) μ s ≤ ∫ ω, Y a ω * exp (s * ∑ b, Y b ω) ∂μ)
    {m Δ : ℝ} (hm : m = ∑ a, ∫ ω, Y a ω ∂μ) (hΔ : Δ = ∑ a, ∑ b ∈ N a, ∫ ω, Y a ω * Y b ω ∂μ)
    {s : ℝ} (hs : 0 ≤ s) :
    μ.real {ω | ∑ a, Y a ω ≤ m - s} ≤ exp (-s ^ 2 / (2 * Δ)) := by
  have hm0 : 0 ≤ m := hm ▸ Finset.sum_nonneg fun a _ ↦ integral_nonneg_of_ae (h0 a)
  have hΔ0 : 0 ≤ Δ := hΔ ▸ Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
    integral_nonneg_of_ae (by
      filter_upwards [h0 a, h0 b] with ω ha hb using mul_nonneg ha hb)
  have ht : -(s / Δ) ≤ 0 := neg_nonpos.2 (div_nonneg hs hΔ0)
  have hi : Integrable (fun ω ↦ exp (-(s / Δ) * ∑ a, Y a ω)) μ := by
    refine .of_bound (continuous_exp.comp_aestronglyMeasurable ((Finset.aestronglyMeasurable_fun_sum
      _ fun a _ ↦ (hY a).aestronglyMeasurable).const_mul _)) 1 ?_
    filter_upwards [ae_all_iff.2 h0] with ω hω
    rw [norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg ht (Finset.sum_nonneg fun b _ ↦ hω b)
  refine (measure_le_le_exp_cgf (m - s) ht hi).trans (exp_le_exp.2 ?_)
  have h1 := cgf_sum_le_of_integral_mul_exp_ge h0 hY h hm hΔ ht
  have h2 := mul_le_mul_of_nonneg_right (exp_sub_sub_one_le_sq_div_two_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ht hΔ0) hm0))
    (div_nonneg (sq_nonneg m) hΔ0)
  have h3 : (-(s / Δ) * Δ / m) ^ 2 / 2 * (m ^ 2 / Δ) ≤ s ^ 2 / (2 * Δ) := by
    rcases hΔ0.eq_or_lt with h | h
    · simp [← h]
    rcases hm0.eq_or_lt with h' | h'
    · simpa [← h'] using by positivity
    exact le_of_eq (by field_simp)
  have h4 : -(s / Δ) * s + s ^ 2 / (2 * Δ) = -s ^ 2 / (2 * Δ) := by ring
  linarith

end Abstract

section Product

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Preorder (α i)]
  [∀ i, @Std.Total (α i) (· ≤ ·)] [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)}

/-- **Harris' inequality for a product measure with a product density.** Let every factor be totally
ordered, and let `G x = ∏ i, g i (x i)` be nonnegative and integrable for a product of σ-finite
measures. For bounded monotone functions `u` and `v`, `(∫ G u) (∫ G v) ≤ (∫ G) (∫ G u v)`. -/
theorem integral_prod_mul_mul_integral_prod_mul_le [∀ i, SigmaFinite (μ i)] {g : ∀ i, α i → ℝ}
    (hg : ∀ i, Measurable (g i)) (hg0 : ∀ i, 0 ≤ g i)
    (hgi : Integrable (fun x ↦ ∏ i, g i (x i)) (Measure.pi μ)) {u v : (∀ i, α i) → ℝ}
    (hu : Monotone u) (hv : Monotone v) (hum : Measurable u) (hvm : Measurable v)
    (hub : ∃ C, ∀ x, |u x| ≤ C) (hvb : ∃ C, ∀ x, |v x| ≤ C) :
    (∫ x, (∏ i, g i (x i)) * u x ∂Measure.pi μ) * ∫ x, (∏ i, g i (x i)) * v x ∂Measure.pi μ ≤
      (∫ x, ∏ i, g i (x i) ∂Measure.pi μ) *
        ∫ x, (∏ i, g i (x i)) * (u x * v x) ∂Measure.pi μ := by
  have hG0 (x : ∀ i, α i) : 0 ≤ ∏ i, g i (x i) := Finset.prod_nonneg fun i _ ↦ hg0 i (x i)
  set p := ∫ x, ∏ i, g i (x i) ∂Measure.pi μ with hp
  have hp1 : p = ∏ i, ∫ y, g i y ∂μ i := integral_fintype_prod_eq_prod _
  by_cases hp0 : p = 0
  · have hG : (fun x ↦ ∏ i, g i (x i)) =ᵐ[Measure.pi μ] 0 :=
      (integral_eq_zero_iff_of_nonneg hG0 hgi).1 hp0
    have h1 : ∫ x, (∏ i, g i (x i)) * u x ∂Measure.pi μ = 0 :=
      integral_eq_zero_of_ae (hG.mono fun x hx ↦ mul_eq_zero_of_left hx _)
    rw [h1, hp0, zero_mul, zero_mul]
  -- The normalized densities define a product of probability measures.
  have hc (i : ι) : ∫ y, g i y ∂μ i ≠ 0 :=
    Finset.prod_ne_zero_iff.1 (hp1 ▸ hp0) i (Finset.mem_univ i)
  let f (i : ι) (y : α i) : ℝ≥0∞ := ENNReal.ofReal (g i y / ∫ y, g i y ∂μ i)
  have hc0 (i : ι) : 0 ≤ ∫ y, g i y ∂μ i := integral_nonneg (hg0 i)
  have hprob (i : ι) : IsProbabilityMeasure ((μ i).withDensity (f i)) :=
    TauCeti.MeasureTheory.isProbabilityMeasure_withDensity_ofReal
      (ae_of_all _ fun y ↦ div_nonneg (hg0 i y) (hc0 i))
      (by rw [integral_div, div_self (hc i)])
  have hfm (i : ι) : Measurable (f i) := by fun_prop
  have key (w : (∀ i, α i) → ℝ) : ∫ x, w x ∂Measure.pi (fun i ↦ (μ i).withDensity (f i)) =
      (∫ x, (∏ i, g i (x i)) * w x ∂Measure.pi μ) / p := by
    rw [TauCeti.pi_withDensity μ hfm, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun x ↦ ENNReal.prod_lt_top fun i _ ↦ ENNReal.ofReal_lt_top), ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [ENNReal.toReal_prod, smul_eq_mul,
      ENNReal.toReal_ofReal (div_nonneg (hg0 _ _) (hc0 _)), Finset.prod_div_distrib, ← hp1]
    ring
  have h := (IsPositivelyAssociated.pi fun i ↦ .of_total ((μ i).withDensity (f i))) u v hu hv
    hum hvm hub hvb
  have hp2 : 0 < p := (integral_nonneg hG0).lt_of_ne' hp0
  rw [key, key, key, div_mul_div_comm, div_le_div_iff₀ (by positivity) hp2] at h
  refine le_of_mul_le_mul_right (h.trans_eq ?_) hp2
  ring

variable [DecidableEq ι] [∀ i, IsProbabilityMeasure (μ i)] {κ : Type*} [Fintype κ]
  {S : κ → Finset ι} {g : κ → ∀ i, α i → ℝ}

omit [∀ i, Preorder (α i)] [∀ i, @Std.Total (α i) (· ≤ ·)] [DecidableEq ι] [Fintype κ] in
/-- Products of functions of coordinates outside `S a` are independent of a product of functions of
the coordinates in `S a`. -/
private theorem integral_prod_mul_exp_sum_of_disjoint (hgm : ∀ a i, Measurable (g a i)) {a : κ}
    {T : Finset κ} (hT : ∀ b ∈ T, Disjoint (S a) (S b)) (s : ℝ) :
    ∫ x, (∏ i ∈ S a, g a i (x i)) * exp (s * ∑ b ∈ T, ∏ i ∈ S b, g b i (x i)) ∂Measure.pi μ =
      (∫ x, ∏ i ∈ S a, g a i (x i) ∂Measure.pi μ) *
        ∫ x, exp (s * ∑ b ∈ T, ∏ i ∈ S b, g b i (x i)) ∂Measure.pi μ := by
  classical
  have h := integral_pi_prod_of_disjoint_supports (𝕜 := ℝ) μ
    (fun c : Bool ↦ if c then S a else (S a)ᶜ) (fun c x ↦ if c then ∏ i ∈ S a, g a i (x i) else
      exp (s * ∑ b ∈ T, ∏ i ∈ S b, g b i (x i))) Finset.univ
    (by simp [disjoint_compl_right, disjoint_compl_left])
    (fun c _ ↦ by cases c <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop)
    fun c _ x y hxy ↦ by
      cases c
      · simp only [Bool.false_eq_true, ite_false] at hxy ⊢
        congr 2
        refine Finset.sum_congr rfl fun b hb ↦ Finset.prod_congr rfl fun i hi ↦ ?_
        rw [hxy i (Finset.mem_compl.2 (Finset.disjoint_right.1 (hT b hb) hi))]
      · exact Finset.prod_congr rfl fun i hi ↦ by rw [hxy i hi]
  simpa using h

/-- The condition in Janson's inequality for products of monotone functions. -/
private theorem integral_prod_mul_exp_mul_mgf_le (hgm : ∀ a i, Measurable (g a i))
    (hgmono : ∀ a i, Monotone (g a i)) (hg0 : ∀ a i, 0 ≤ g a i)
    (hY : ∀ a, Integrable (fun x : ∀ i, α i ↦ ∏ i ∈ S a, g a i (x i)) (Measure.pi μ)) (a : κ)
    {s : ℝ} (hs : s ≤ 0) :
    (∫ x, (∏ i ∈ S a, g a i (x i)) *
      exp (s * ∑ b with ¬Disjoint (S a) (S b), ∏ i ∈ S b, g b i (x i)) ∂Measure.pi μ) *
      mgf (fun x ↦ ∑ b, ∏ i ∈ S b, g b i (x i)) (Measure.pi μ) s ≤
    ∫ x, (∏ i ∈ S a, g a i (x i)) * exp (s * ∑ b, ∏ i ∈ S b, g b i (x i)) ∂Measure.pi μ := by
  let Y (b : κ) (x : ∀ i, α i) : ℝ := ∏ i ∈ S b, g b i (x i)
  have hYm (b : κ) : Measurable (Y b) := by fun_prop
  have hY0 (b : κ) (x : ∀ i, α i) : 0 ≤ Y b x := Finset.prod_nonneg fun i _ ↦ hg0 b i (x i)
  have hYmono (b : κ) : Monotone (Y b) := fun x y hxy ↦
    Finset.prod_le_prod₀ (fun i _ ↦ hg0 b i _) fun i _ ↦ hgmono b i (hxy i)
  -- Exponentials of the partial sums are antitone and bounded.
  have he (T : Finset κ) : Measurable (fun x ↦ exp (s * ∑ b ∈ T, Y b x)) ∧
      Monotone (fun x ↦ -exp (s * ∑ b ∈ T, Y b x)) ∧ ∀ x, |-exp (s * ∑ b ∈ T, Y b x)| ≤ 1 := by
    refine ⟨by fun_prop, fun x y hxy ↦ neg_le_neg (exp_le_exp.2 (mul_le_mul_of_nonpos_left
      (Finset.sum_le_sum fun b _ ↦ hYmono b hxy) hs)), fun x ↦ ?_⟩
    rw [abs_neg, abs_of_pos (exp_pos _), exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg hs (Finset.sum_nonneg fun b _ ↦ hY0 b x)
  let A : Finset κ := {b | ¬Disjoint (S a) (S b)}
  let B : Finset κ := {b | Disjoint (S a) (S b)}
  have hAB (x : ∀ i, α i) : ∑ b ∈ B, Y b x + ∑ b ∈ A, Y b x = ∑ b, Y b x :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  -- Harris' inequality for the measure with the density `Y a`.
  let f (i : ι) (y : α i) : ℝ := if i ∈ S a then g a i y else 1
  have hf (x : ∀ i, α i) : ∏ i, f i (x i) = Y a x := by simp [f, Y, Finset.prod_ite_mem]
  have harris := integral_prod_mul_mul_integral_prod_mul_le (μ := μ) (g := f)
    (fun i ↦ by by_cases h : i ∈ S a <;> simp [f, h, hgm a i])
    (fun i y ↦ by by_cases h : i ∈ S a <;> simp [f, h, show 0 ≤ g a i y from hg0 a i y])
    (by simpa only [hf] using hY a)
    (he A).2.1 (he B).2.1 (he A).1.neg (he B).1.neg ⟨1, (he A).2.2⟩ ⟨1, (he B).2.2⟩
  simp only [hf, mul_neg, integral_neg, neg_mul, neg_neg, ← exp_add] at harris
  simp only [← mul_add, add_comm (∑ b ∈ A, Y b _), hAB] at harris
  have hind := integral_prod_mul_exp_sum_of_disjoint (μ := μ) (T := B) hgm (a := a)
    (fun b hb ↦ (Finset.mem_filter.1 hb).2) s
  have hint (T : Finset κ) : Integrable (fun x ↦ exp (s * ∑ b ∈ T, Y b x)) (Measure.pi μ) :=
    .of_bound (he T).1.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by simpa using (he T).2.2 x)
  have hle : mgf (fun x ↦ ∑ b, Y b x) (Measure.pi μ) s ≤
      ∫ x, exp (s * ∑ b ∈ B, Y b x) ∂Measure.pi μ :=
    integral_mono (hint _) (hint B) fun x ↦ exp_le_exp.2 (mul_le_mul_of_nonpos_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ ↦ hY0 b x) hs)
  rcases (integral_nonneg (hY0 a) : 0 ≤ ∫ x, Y a x ∂Measure.pi μ).eq_or_lt with hp | hp
  · have hzero : Y a =ᵐ[Measure.pi μ] 0 := (integral_eq_zero_iff_of_nonneg (hY0 a) (hY a)).1 hp.symm
    have h1 : ∫ x, Y a x * exp (s * ∑ b ∈ A, Y b x) ∂Measure.pi μ = 0 :=
      integral_eq_zero_of_ae (hzero.mono fun x hx ↦ mul_eq_zero_of_left hx _)
    exact (mul_eq_zero_of_left h1 _).trans_le
      (integral_nonneg fun x ↦ mul_nonneg (hY0 a x) (exp_pos _).le)
  · refine le_of_mul_le_mul_left ?_ hp
    refine le_trans (le_trans (le_of_eq (mul_left_comm _ _ _)) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hle hp.le) (integral_nonneg fun x ↦
        mul_nonneg (hY0 a x) (exp_pos _).le))) ?_
    rw [← hind]
    exact harris

end Product

section Independent

variable {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [DecidableEq ι] [Fintype κ]
  {S : κ → Finset ι}

/-- **Independent variables satisfy the condition in Janson's inequality.** Let the `X i` be
independent with values in totally ordered spaces, and let `Y a = ∏ i ∈ S a, g a i (X i)` with
nonnegative monotone functions `g a i`. Then
`𝔼 (Y a * exp (s U)) * 𝔼 exp (s ∑ b, Y b) ≤ 𝔼 (Y a * exp (s ∑ b, Y b))` for `s ≤ 0`, where `U` is
the sum of the `Y b` such that `S b` intersects `S a`. -/
theorem iIndepFun.integral_prod_mul_exp_mul_mgf_le {α : ι → Type*} [∀ i, Preorder (α i)]
    [∀ i, @Std.Total (α i) (· ≤ ·)] [∀ i, MeasurableSpace (α i)] {X : ∀ i, Ω → α i}
    (hX : iIndepFun X P) (hXm : ∀ i, AEMeasurable (X i) P) {g : κ → ∀ i, α i → ℝ}
    (hgm : ∀ a i, Measurable (g a i)) (hgmono : ∀ a i, Monotone (g a i)) (hg0 : ∀ a i, 0 ≤ g a i)
    (hY : ∀ a, Integrable (fun ω ↦ ∏ i ∈ S a, g a i (X i ω)) P) (a : κ) {s : ℝ} (hs : s ≤ 0) :
    (∫ ω, (∏ i ∈ S a, g a i (X i ω)) *
      exp (s * ∑ b with ¬Disjoint (S a) (S b), ∏ i ∈ S b, g b i (X i ω)) ∂P) *
      mgf (fun ω ↦ ∑ b, ∏ i ∈ S b, g b i (X i ω)) P s ≤
    ∫ ω, (∏ i ∈ S a, g a i (X i ω)) * exp (s * ∑ b, ∏ i ∈ S b, g b i (X i ω)) ∂P := by
  have := hX.isProbabilityMeasure
  -- Only the finite set `T` of coordinates matters.
  let T : Finset ι := Finset.univ.biUnion S
  have hT (b : κ) (i : ι) (hi : i ∈ S b) : i ∈ T := Finset.mem_biUnion.2 ⟨b, Finset.mem_univ b, hi⟩
  let S' (b : κ) : Finset T := (S b).subtype (· ∈ T)
  have hprod (b : κ) (ω : Ω) : ∏ i ∈ S' b, g b i (X i ω) = ∏ i ∈ S b, g b i (X i ω) :=
    Finset.prod_subtype_of_mem (fun i ↦ g b i (X i ω)) (hT b)
  have hdisj (b : κ) : Disjoint (S' a) (S' b) ↔ Disjoint (S a) (S b) := by
    simp only [S', Finset.disjoint_left, Finset.mem_subtype, Subtype.forall]
    exact ⟨fun h i hi ↦ h i (hT a i hi) hi, fun h i _ hi ↦ h hi⟩
  have hXT : AEMeasurable (fun ω (i : T) ↦ X i ω) P := .of_eval fun i ↦ hXm i
  have hlaw : P.map (fun ω (i : T) ↦ X i ω) = Measure.pi fun i : T ↦ P.map (X i) :=
    (iIndepFun_iff_map_fun_eq_pi_map fun i : T ↦ hXm i).1 (hX.precomp Subtype.val_injective)
  have key {F : (∀ i : T, α i) → ℝ} (hF : Measurable F) :
      ∫ x, F x ∂Measure.pi (fun i : T ↦ P.map (X i)) = ∫ ω, F (fun i ↦ X i ω) ∂P := by
    rw [← hlaw, integral_map hXT hF.aestronglyMeasurable]
  have h := ProbabilityTheory.integral_prod_mul_exp_mul_mgf_le (S := S')
    (μ := fun i : T ↦ P.map (X i)) (g := fun b i ↦ g b i) (fun b i ↦ hgm b i)
    (fun b i ↦ hgmono b i) (fun b i ↦ hg0 b i) (fun b ↦ by
      rw [← hlaw, integrable_map_measure
        (by fun_prop : Measurable _).aestronglyMeasurable hXT]
      simpa only [Function.comp_def, hprod] using hY b) a hs
  rw [mgf, key (by fun_prop), key (by fun_prop), key (by fun_prop)] at h
  simpa only [hdisj, hprod, mgf] using h

section Monotone

variable {α : ι → Type*} [∀ i, Preorder (α i)] [∀ i, @Std.Total (α i) (· ≤ ·)]
  [∀ i, MeasurableSpace (α i)] {X : ∀ i, Ω → α i} {g : κ → ∀ i, α i → ℝ} {m Δ : ℝ}

/-- **Janson's inequality.** Let `Y a = ∏ i ∈ S a, g a i (X i)` be square integrable products of
nonnegative monotone functions of independent variables `X i`, and let `Z = ∑ a, Y a`. With
`m = 𝔼 Z` and `Δ = ∑ 𝔼 (Y a * Y b)`, where the sum is over all `a` and `b` such that `S a` and `S b`
intersect, `log 𝔼 exp (t Z) ≤ t m + (exp (t Δ / m) - t Δ / m - 1) m² / Δ` for `t ≤ 0`. -/
theorem iIndepFun.cgf_sum_prod_le (hX : iIndepFun X P) (hXm : ∀ i, AEMeasurable (X i) P)
    (hgm : ∀ a i, Measurable (g a i)) (hgmono : ∀ a i, Monotone (g a i)) (hg0 : ∀ a i, 0 ≤ g a i)
    (hY : ∀ a, MemLp (fun ω ↦ ∏ i ∈ S a, g a i (X i ω)) 2 P)
    (hm : m = ∑ a, ∫ ω, ∏ i ∈ S a, g a i (X i ω) ∂P)
    (hΔ : Δ = ∑ a, ∑ b with ¬Disjoint (S a) (S b),
      ∫ ω, (∏ i ∈ S a, g a i (X i ω)) * ∏ i ∈ S b, g b i (X i ω) ∂P) {t : ℝ} (ht : t ≤ 0) :
    cgf (fun ω ↦ ∑ a, ∏ i ∈ S a, g a i (X i ω)) P t ≤
      t * m + (exp (t * Δ / m) - t * Δ / m - 1) * (m ^ 2 / Δ) := by
  have := hX.isProbabilityMeasure
  exact cgf_sum_le_of_integral_mul_exp_ge
    (fun a ↦ ae_of_all _ fun ω ↦ Finset.prod_nonneg fun i _ ↦ hg0 a i _) hY
    (fun a _ hs ↦ hX.integral_prod_mul_exp_mul_mgf_le hXm hgm hgmono hg0
      (fun a ↦ (hY a).integrable one_le_two) a hs) hm hΔ ht

/-- **The lower tail in Janson's inequality:** with the notation of
`ProbabilityTheory.iIndepFun.cgf_sum_prod_le`, `ℙ (Z ≤ m - s) ≤ exp (-s² / (2 Δ))` for `s ≥ 0`. -/
theorem iIndepFun.measureReal_sum_prod_le_sub_le (hX : iIndepFun X P)
    (hXm : ∀ i, AEMeasurable (X i) P)
    (hgm : ∀ a i, Measurable (g a i)) (hgmono : ∀ a i, Monotone (g a i)) (hg0 : ∀ a i, 0 ≤ g a i)
    (hY : ∀ a, MemLp (fun ω ↦ ∏ i ∈ S a, g a i (X i ω)) 2 P)
    (hm : m = ∑ a, ∫ ω, ∏ i ∈ S a, g a i (X i ω) ∂P)
    (hΔ : Δ = ∑ a, ∑ b with ¬Disjoint (S a) (S b),
      ∫ ω, (∏ i ∈ S a, g a i (X i ω)) * ∏ i ∈ S b, g b i (X i ω) ∂P) {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | ∑ a, ∏ i ∈ S a, g a i (X i ω) ≤ m - s} ≤ exp (-s ^ 2 / (2 * Δ)) := by
  have := hX.isProbabilityMeasure
  exact measureReal_sum_le_sub_le_of_integral_mul_exp_ge
    (fun a ↦ ae_of_all _ fun ω ↦ Finset.prod_nonneg fun i _ ↦ hg0 a i _) hY
    (fun a _ hs ↦ hX.integral_prod_mul_exp_mul_mgf_le hXm hgm hgmono hg0
      (fun a ↦ (hY a).integrable one_le_two) a hs) hm hΔ hs

/-- **The probability that all products vanish** is at most `exp (-m² / (2 Δ))`, with the notation
of `ProbabilityTheory.iIndepFun.cgf_sum_prod_le`. -/
theorem iIndepFun.measureReal_forall_prod_eq_zero_le (hX : iIndepFun X P)
    (hXm : ∀ i, AEMeasurable (X i) P)
    (hgm : ∀ a i, Measurable (g a i)) (hgmono : ∀ a i, Monotone (g a i)) (hg0 : ∀ a i, 0 ≤ g a i)
    (hY : ∀ a, MemLp (fun ω ↦ ∏ i ∈ S a, g a i (X i ω)) 2 P)
    (hm : m = ∑ a, ∫ ω, ∏ i ∈ S a, g a i (X i ω) ∂P)
    (hΔ : Δ = ∑ a, ∑ b with ¬Disjoint (S a) (S b),
      ∫ ω, (∏ i ∈ S a, g a i (X i ω)) * ∏ i ∈ S b, g b i (X i ω) ∂P) :
    P.real {ω | ∀ a, ∏ i ∈ S a, g a i (X i ω) = 0} ≤ exp (-m ^ 2 / (2 * Δ)) := by
  have := hX.isProbabilityMeasure
  have hm0 : 0 ≤ m := hm ▸ Finset.sum_nonneg fun a _ ↦ integral_nonneg fun ω ↦
    Finset.prod_nonneg fun i _ ↦ hg0 a i _
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (hX.measureReal_sum_prod_le_sub_le hXm hgm hgmono hg0 hY hm hΔ hm0)
  exact ((Finset.sum_eq_zero fun a _ ↦ hω a).trans (sub_self m).symm).le

end Monotone

/-- **The lower tail in Janson's inequality for products of independent nonnegative variables.** Let
`Y a = ∏ i ∈ S a, X i`, `m = ∑ a, 𝔼 (Y a)` and `Δ = ∑ 𝔼 (Y a * Y b)`, where the last sum is over all
`a` and `b` such that `S a` and `S b` intersect. Then `ℙ (∑ a, Y a ≤ m - s) ≤ exp (-s² / (2 Δ))`.
The classical case is that of variables with values in `{0, 1}`. -/
theorem iIndepFun.measureReal_sum_prod_le_sub_le_of_nonneg {X : ι → Ω → ℝ} (hX : iIndepFun X P)
    (hXm : ∀ i, AEMeasurable (X i) P) (hX0 : ∀ i, 0 ≤ᵐ[P] X i)
    (hY : ∀ a, MemLp (fun ω ↦ ∏ i ∈ S a, X i ω) 2 P) {m Δ : ℝ}
    (hm : m = ∑ a, ∫ ω, ∏ i ∈ S a, X i ω ∂P)
    (hΔ : Δ = ∑ a, ∑ b with ¬Disjoint (S a) (S b), ∫ ω, (∏ i ∈ S a, X i ω) * ∏ i ∈ S b, X i ω ∂P)
    {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | ∑ a, ∏ i ∈ S a, X i ω ≤ m - s} ≤ exp (-s ^ 2 / (2 * Δ)) := by
  have h (a : κ) : (fun ω ↦ ∏ i ∈ S a, max (X i ω) 0) =ᵐ[P] fun ω ↦ ∏ i ∈ S a, X i ω := by
    filter_upwards [(Filter.eventually_all_finset (S a)).2 fun i _ ↦ hX0 i] with ω hω
    exact Finset.prod_congr rfl fun i hi ↦ max_eq_left (hω i hi)
  have key := hX.measureReal_sum_prod_le_sub_le (S := S) (g := fun _ _ x ↦ max x 0) (m := m)
    (Δ := Δ) hXm (fun _ _ ↦ by fun_prop) (fun _ _ _ _ h ↦ max_le_max_right 0 h)
    (fun _ _ x ↦ le_max_right x 0) (fun a ↦ (memLp_congr_ae (h a)).2 (hY a))
    (hm.trans (Finset.sum_congr rfl fun a _ ↦ (integral_congr_ae (h a)).symm))
    (hΔ.trans (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      (integral_congr_ae ((h a).fun_mul (h b))).symm)) hs
  refine (measureReal_congr ?_).trans_le key
  filter_upwards [ae_all_iff.2 h] with ω hω
  exact (congrArg (· ≤ m - s) (Finset.sum_congr rfl fun a _ ↦ (hω a).symm)).to_iff

end Independent

end ProbabilityTheory

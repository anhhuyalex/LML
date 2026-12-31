/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExpDominatesLinear
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.CoordinateAverageBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.UnionBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.ExpSq
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.ExpSumUpperTail
public import Mathlib.Analysis.Complex.ExponentialBounds
public import TauCeti.Analysis.SpecialFunctions.Softmax.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Rademacher.Basic
import LeanMachineLearning.ForMathlib.Probability.Moments.SignSum.SignSumTail

/-!
# Retrieval of all patterns of a dense associative memory at the same time

A memory stores the patterns `ξ μ`, `μ ∈ κ`, with independent coordinates. The query of the
pattern `ν` is a function of the pattern. Its softmax weight is
`exp (λ ⟨ξ ν, s ν⟩) / ∑ μ, exp (λ ⟨ξ μ, s ν⟩)`. The file bounds the probability that one of the
patterns in a finite set `A` has a weight at most `1 - δ`. So for `A = κ` all patterns are retrieved
at the same time.

For a fixed query one large overlap `⟨ξ μ, s ν⟩`, or a large sum of the terms with smaller overlaps,
must compensate the term of `ν` (`ProbabilityTheory.iIndepFun.measureReal_mul_exp_le_sum_exp_le`).
The bound is integrated over the row `ν`, and a union bound over `ν ∈ A` follows. The second event
has a doubly exponentially small probability, except if the query itself is atypical. This gives the
three terms of the bounds. The integral over the query is an annealed average: for exponentially
many patterns the atypical patterns limit the capacity, and not the typical ones.

For `log |κ| ≤ a N` the results are

* Gaussian patterns with `λ ≥ 1`, query equal to the pattern: `a < log 2 / 4`;
* Gaussian patterns, `r ≤ min λ 1` and `C = r - r² / 2`: `a < C`, `4 a < log 2` and
  `2 a < a / C - 1 - log (a / C)`;
* uniform signs, query with overlap at least `m`: `2 a < θ m - log cosh θ` for some `θ ≥ 0` and
  `a < r m - log cosh r` for some `r ∈ (0, λ]`.

## Main results

* `SpinGlasses.measureReal_pi_softmax_le`: one pattern, for a general overlap function.
* `SpinGlasses.measureReal_pi_exists_softmax_le`,
  `SpinGlasses.exists_tendsto_measureReal_pi_exists_softmax_le`: the patterns in `A`, for
  independent coordinates and a query that is a function of the coordinates of the pattern.
* `SpinGlasses.measureReal_pi_exists_softmax_le_rademacher`,
  `SpinGlasses.exists_tendsto_measureReal_pi_exists_softmax_le_rademacher`: signs.
* `SpinGlasses.measureReal_pi_exists_softmax_le_gaussian`,
  `SpinGlasses.exists_tendsto_measureReal_pi_exists_softmax_le_gaussian`,
  `SpinGlasses.exists_tendsto_measureReal_pi_exists_softmax_le_gaussian_of_one_le`: Gaussian
  patterns.

## References

* C. Lucibello and M. Mézard, *Exponential capacity of dense associative memories*, Phys. Rev.
  Lett. 132 (2024), 077301.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Real Function TauCeti TauCeti.Probability
open scoped Topology

namespace SpinGlasses

section Rows

variable {κ Z : Type*} [Fintype κ] [MeasurableSpace Z] {Q : Measure Z} [IsProbabilityMeasure Q]

/-- If the weight of `ν` is at most `1 - δ`, then the sum of the other terms is at least `δ` times
the term of `ν`. -/
private theorem mul_exp_le_sum_erase_of_softmax_le [DecidableEq κ] {g : κ → ℝ} {ν : κ} {δ : ℝ}
    (h : softmax g ν ≤ 1 - δ) : δ * exp (g ν) ≤ ∑ μ ∈ univ.erase ν, exp (g μ) := by
  have h0 : 0 ≤ ∑ μ ∈ univ.erase ν, exp (g μ) := by positivity
  rw [softmax_apply, div_le_iff₀ (sum_pos (fun _ _ => exp_pos _) ⟨ν, mem_univ ν⟩),
    ← add_sum_erase univ _ (mem_univ ν)] at h
  rcases le_total 0 δ with hδ | hδ
  · nlinarith [mul_nonneg hδ h0]
  · exact (mul_nonpos_of_nonpos_of_nonneg hδ (exp_pos _).le).trans h0

/-- The sum over independent rows other than `ν`, for a fixed query with the overlaps `f` and with
the overlap `m` of its own pattern. -/
private theorem measureReal_pi_mul_exp_le_sum_erase_le [DecidableEq κ] {f : Z → ℝ}
    (hf : Measurable f) (ν : κ) {lam θ r p : ℝ} (hθ : 0 ≤ θ) (hr : 0 ≤ r) (hrl : r ≤ lam)
    (hp : 0 ≤ p) (hiθ : Integrable (fun y => exp (θ * f y)) Q)
    (hir : Integrable (fun y => exp (r * f y)) Q) (m u δ : ℝ) :
    (Measure.pi fun _ : κ => Q).real
        {ξ | δ * exp (lam * m) ≤ ∑ μ ∈ univ.erase ν, exp (lam * f (ξ μ))} ≤
      Fintype.card κ * exp (θ * u) * (exp (-(θ * m)) * mgf f Q θ) + exp (2 - δ * exp (lam * u)) +
        (Fintype.card κ * exp (r * u)) ^ p * (exp (-(r * m)) * mgf f Q r) ^ p := by
  have hmp (μ : κ) := measurePreserving_eval (fun _ : κ => Q) μ
  have hmgf (μ : κ) (a : ℝ) : mgf (fun ξ : κ → Z => f (ξ μ)) (Measure.pi fun _ : κ => Q) a =
      mgf f Q a :=
    integral_comp_eval (μ := fun _ : κ => Q) (i := μ) (f := fun y => exp (a * f y)) (by fun_prop)
  have hsum (a : ℝ) : exp (a * u) * ∑ μ ∈ univ.erase ν, exp (-(a * m)) *
      mgf (fun ξ : κ → Z => f (ξ μ)) (Measure.pi fun _ : κ => Q) a ≤
        Fintype.card κ * exp (a * u) * (exp (-(a * m)) * mgf f Q a) := by
    simp only [hmgf, sum_const, nsmul_eq_mul]
    rw [mul_comm (Fintype.card κ : ℝ), mul_assoc (exp (a * u))]
    have := mgf_nonneg (X := f) (μ := Q) (t := a)
    gcongr
    exact card_le_univ _
  have hind : iIndepFun (fun μ (ξ : κ → Z) => f (ξ μ)) (Measure.pi fun _ : κ => Q) :=
    iIndepFun_pi (X := fun _ => f) fun _ => hf.aemeasurable
  refine (hind.measureReal_mul_exp_le_sum_exp_le
    (fun μ => (hf.comp (measurable_pi_apply μ)).aemeasurable) (univ.erase ν) hθ hr hrl hp
    (fun μ _ => (hmp μ).integrable_comp_of_integrable hiθ)
    (fun μ _ => (hmp μ).integrable_comp_of_integrable hir) m u δ).trans ?_
  have h2 := rpow_le_rpow (mul_nonneg (exp_pos _).le (sum_nonneg fun μ _ =>
    mul_nonneg (exp_pos _).le mgf_nonneg)) (hsum r) hp
  rw [mul_rpow (mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le)
    (mul_nonneg (exp_pos _).le mgf_nonneg)] at h2
  exact add_le_add (add_le_add_left (hsum θ) _) h2

/-- **The softmax weight of a pattern, for its own query.** The rows `ξ μ` are independent with the
law `Q`, and `f y z` is the overlap of the pattern of the row `y` and the query of the row `z`. The
bound has free parameters: a level `u`, the orders `θ` and `r ≤ λ` of two exponential moments, and a
power `p`. -/
theorem measureReal_pi_softmax_le {f : Z → Z → ℝ} (hf : Measurable (uncurry f)) (ν : κ)
    {lam θ r p : ℝ} (hθ : 0 ≤ θ) (hr : 0 ≤ r) (hrl : r ≤ lam) (hp : 0 ≤ p)
    (hiθ : ∀ᵐ z ∂Q, Integrable (fun y => exp (θ * f y z)) Q)
    (hir : ∀ᵐ z ∂Q, Integrable (fun y => exp (r * f y z)) Q)
    (hIθ : Integrable (fun z => exp (-(θ * f z z)) * mgf (fun y => f y z) Q θ) Q)
    (hIr : Integrable (fun z => (exp (-(r * f z z)) * mgf (fun y => f y z) Q r) ^ p) Q)
    (u δ : ℝ) :
    (Measure.pi fun _ : κ => Q).real
        {ξ | softmax (fun μ => lam * f (ξ μ) (ξ ν)) ν ≤ 1 - δ} ≤
      Fintype.card κ * exp (θ * u) * ∫ z, exp (-(θ * f z z)) * mgf (fun y => f y z) Q θ ∂Q +
        exp (2 - δ * exp (lam * u)) + (Fintype.card κ * exp (r * u)) ^ p *
          ∫ z, (exp (-(r * f z z)) * mgf (fun y => f y z) Q r) ^ p ∂Q := by
  classical
  have hfm (μ : κ) : Measurable fun ξ : κ → Z => f (ξ μ) (ξ ν) :=
    hf.comp (f := fun ξ : κ → Z => (ξ μ, ξ ν)) (by fun_prop)
  have hS : MeasurableSet {ξ : κ → Z | softmax (fun μ => lam * f (ξ μ) (ξ ν)) ν ≤ 1 - δ} := by
    simp only [softmax_apply]
    exact measurableSet_le (by fun_prop) measurable_const
  refine (measureReal_pi_le_integral_of_ae_update_le (fun _ : κ => Q) ν hS
    (((hIθ.const_mul (Fintype.card κ * exp (θ * u))).add
      (integrable_const (exp (2 - δ * exp (lam * u))))).add
        (hIr.const_mul ((Fintype.card κ * exp (r * u)) ^ p))) ?_).trans_eq ?_
  · filter_upwards [hiθ, hir] with z hz1 hz2
    refine (measureReal_mono fun ξ hξ => ?_).trans (measureReal_pi_mul_exp_le_sum_erase_le
      (f := fun y => f y z) (hf.comp measurable_prodMk_right) ν hθ hr hrl hp hz1 hz2 (f z z) u δ)
    have hξ : softmax (fun μ => lam * f (update ξ ν z μ) (update ξ ν z ν)) ν ≤ 1 - δ := hξ
    have h1 := mul_exp_le_sum_erase_of_softmax_le hξ
    rw [update_self, sum_congr rfl fun μ hμ => by rw [update_of_ne (ne_of_mem_erase hμ)]] at h1
    exact h1
  · rw [integral_add' ((hIθ.const_mul _).add (integrable_const _)) (hIr.const_mul _),
      integral_add' (hIθ.const_mul _) (integrable_const _)]
    simp only [integral_const_mul, integral_const, probReal_univ, one_smul]

end Rows

section Coordinates

variable {κ ι E : Type*} [Fintype κ] [Fintype ι] [MeasurableSpace E] {ρ : Measure E}
  [IsProbabilityMeasure ρ] {x s : E → ℝ}

omit [MeasurableSpace E] in
private theorem exp_mul_sum_eq_prod (t : ℝ) (y z : ι → E) :
    exp (t * ∑ j, x (y j) * s (z j)) = ∏ j, exp (t * s (z j) * x (y j)) := by
  rw [← exp_sum, mul_sum]
  exact congrArg exp (sum_congr rfl fun j _ => by ring)

/-- The normalized exponential moment of the overlap of an independent pattern and the query of `z`
is a product over the coordinates. -/
private theorem exp_neg_mul_mgf_overlap (t : ℝ) (z : ι → E) :
    exp (-(t * ∑ j, x (z j) * s (z j))) *
        mgf (fun y : ι → E => ∑ j, x (y j) * s (z j)) (Measure.pi fun _ => ρ) t =
      ∏ j, exp (-(t * (x (z j) * s (z j)))) * mgf x ρ (t * s (z j)) := by
  have h1 : exp (-(t * ∑ j, x (z j) * s (z j))) = ∏ j, exp (-(t * (x (z j) * s (z j)))) := by
    rw [← exp_sum, sum_neg_distrib, mul_sum]
  have h2 : mgf (fun y : ι → E => ∑ j, x (y j) * s (z j)) (Measure.pi fun _ => ρ) t =
      ∏ j, mgf x ρ (t * s (z j)) := by
    simp only [mgf, exp_mul_sum_eq_prod]
    exact integral_fintype_prod_eq_prod (𝕜 := ℝ) fun j y => exp (t * s (z j) * x y)
  rw [h1, h2, prod_mul_distrib]

/-- **Many patterns at the same time, finite size.** The rows `ξ ν` have independent coordinates
with the law `ρ`. The pattern `ν` is `x (ξ ν j)`, and its query is `s (ξ ν j)`. The bound is a union
bound over `ν ∈ A` with the bound for one pattern, whose integrals are powers of integrals over one
coordinate. -/
theorem measureReal_pi_exists_softmax_le (hx : Measurable x) (hs : Measurable s)
    (hxe : ∀ t, Integrable (fun y => exp (t * x y)) ρ) (A : Finset κ) {lam θ r p : ℝ}
    (hθ : 0 ≤ θ) (hr : 0 ≤ r) (hrl : r ≤ lam) (hp : 0 ≤ p)
    (hIθ : Integrable (fun z => exp (-(θ * (x z * s z))) * mgf x ρ (θ * s z)) ρ)
    (hIr : Integrable (fun z => (exp (-(r * (x z * s z))) * mgf x ρ (r * s z)) ^ p) ρ)
    (u δ : ℝ) :
    (Measure.pi fun _ : κ => Measure.pi fun _ : ι => ρ).real
        {ξ | ∃ ν ∈ A, softmax (fun μ => lam * ∑ j, x (ξ μ j) * s (ξ ν j)) ν ≤ 1 - δ} ≤
      A.card * (Fintype.card κ * exp (θ * u) *
          (∫ z, exp (-(θ * (x z * s z))) * mgf x ρ (θ * s z) ∂ρ) ^ Fintype.card ι +
        exp (2 - δ * exp (lam * u)) + (Fintype.card κ * exp (r * u)) ^ p *
          (∫ z, (exp (-(r * (x z * s z))) * mgf x ρ (r * s z)) ^ p ∂ρ) ^ Fintype.card ι) := by
  have hint (t : ℝ) (z : ι → E) :
      Integrable (fun y : ι → E => exp (t * ∑ j, x (y j) * s (z j))) (Measure.pi fun _ => ρ) := by
    simp only [exp_mul_sum_eq_prod]
    exact Integrable.fintype_prod fun j => hxe (t * s (z j))
  have hpow (z : ι → E) : (∏ j, exp (-(r * (x (z j) * s (z j)))) * mgf x ρ (r * s (z j))) ^ p =
      ∏ j, (exp (-(r * (x (z j) * s (z j)))) * mgf x ρ (r * s (z j))) ^ p :=
    (finsetProd_rpow _ _ (fun j _ => mul_nonneg (exp_pos _).le mgf_nonneg) p).symm
  refine measureReal_le_card_mul_of_forall_exists A (t := fun ν => {ξ : κ → ι → E |
    softmax (fun μ => lam * ∑ j, x (ξ μ j) * s (ξ ν j)) ν ≤ 1 - δ}) (fun _ h => h) fun ν _ => ?_
  refine (measureReal_pi_softmax_le (f := fun y z : ι → E => ∑ j, x (y j) * s (z j))
    (by simp only [uncurry_def]; fun_prop) ν hθ hr hrl hp (ae_of_all _ (hint θ))
    (ae_of_all _ (hint r)) ?_ ?_ u δ).trans_eq ?_
  · simp only [exp_neg_mul_mgf_overlap]
    exact Integrable.fintype_prod fun _ => hIθ
  · simp only [exp_neg_mul_mgf_overlap, hpow]
    exact Integrable.fintype_prod fun _ => hIr
  · simp only [exp_neg_mul_mgf_overlap, hpow]
    rw [integral_fintype_prod_eq_pow (𝕜 := ℝ)
        (fun z => exp (-(θ * (x z * s z))) * mgf x ρ (θ * s z)),
      integral_fintype_prod_eq_pow (𝕜 := ℝ)
        (fun z => (exp (-(r * (x z * s z))) * mgf x ρ (r * s z)) ^ p)]

end Coordinates

section Limit

/-- The bound of the union over the patterns tends to zero, if the number of the patterns and the
number of all rows are at most `exp (g N)` and `exp (a N)`. -/
private theorem exists_tendsto_card_mul_bound {β : Type*} {l : Filter β} {N A M : β → ℝ}
    (hN : Tendsto N l atTop) {a g lam θ r p J₁ J₂ : ℝ} (hA0 : ∀ n, 0 ≤ A n) (hM0 : ∀ n, 0 ≤ M n)
    (hA : ∀ᶠ n in l, A n ≤ exp (g * N n)) (hM : ∀ᶠ n in l, M n ≤ exp (a * N n))
    (hlam : 0 < lam) (hp : 0 ≤ p) (h₁ : a + g < J₁) (h₂ : g + p * a < J₂) :
    ∃ e > 0, ∃ c > 0, Tendsto (fun n => A n * (M n * exp (θ * (e * N n)) * exp (-(J₁ * N n)) +
      exp (2 - exp (-(c * N n)) * exp (lam * (e * N n))) +
        (M n * exp (r * (e * N n))) ^ p * exp (-(J₂ * N n)))) l (𝓝 0) := by
  have hev : ∀ᶠ e in 𝓝[>] (0 : ℝ), a + g + θ * e < J₁ ∧ g + p * (a + r * e) < J₂ := by
    have h {f : ℝ → ℝ} (hf : Continuous f) {b : ℝ} (hb : f 0 < b) : ∀ᶠ e in 𝓝 0, f e < b :=
      hf.continuousAt.eventually_lt_const hb
    exact nhdsWithin_le_nhds ((h (by fun_prop) (by simpa using h₁)).and
      (h (by fun_prop) (by simpa using h₂)))
  obtain ⟨e, ⟨h3, h4⟩, he⟩ := (hev.and self_mem_nhdsWithin).exists
  have he : 0 < e := he
  refine ⟨e, he, lam * e / 2, by positivity, ?_⟩
  have hlin {b : ℝ} (hb : b < 0) : Tendsto (fun n => exp (b * N n)) l (𝓝 0) :=
    tendsto_exp_atBot.comp (hN.const_mul_atTop_of_neg hb)
  have hmid : Tendsto (fun n => exp (g * N n + 2 - exp (lam * e / 2 * N n))) l (𝓝 0) := by
    have hb : 0 < lam * e / 2 := by positivity
    refine tendsto_exp_atBot.comp ((((tendsto_mul_sub_mul_exp_atBot g hb one_pos).comp
      hN).atBot_add tendsto_const_nhds (C := 2)).congr fun n => ?_)
    simp only [comp_apply]
    ring
  have hsum := ((hlin (b := a + g + θ * e - J₁) (by linarith)).add hmid).add
    (hlin (b := g + p * (a + r * e) - J₂) (by linarith))
  simp only [add_zero] at hsum
  refine squeeze_zero' (.of_forall fun n => ?_) ?_ hsum
  · have := hA0 n
    have := hM0 n
    positivity
  filter_upwards [hA, hM] with n hAn hMn
  have hAn0 := hA0 n
  have hMn0 := hM0 n
  have hpw : (M n * exp (r * (e * N n))) ^ p ≤ exp (p * ((a + r * e) * N n)) := by
    refine (rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hMn (exp_pos _).le)
      hp).trans_eq ?_
    rw [← exp_add, ← exp_mul]
    ring_nf
  calc _ ≤ exp (g * N n) * (exp (a * N n) * exp (θ * (e * N n)) * exp (-(J₁ * N n)) +
        exp (2 - exp (-(lam * e / 2 * N n)) * exp (lam * (e * N n))) +
          exp (p * ((a + r * e) * N n)) * exp (-(J₂ * N n))) := by gcongr
    _ = _ := by
      simp only [mul_add, ← exp_add]
      ring_nf

/-- **Retrieval of many patterns at the same time.** Let `|κ| ≤ exp (a N)` and `|A| ≤ exp (g N)`.
If the two conditions `h₁` and `h₂` on the integrals over one coordinate hold, then with
probability tending to one all patterns in `A` have weights larger than `1 - exp (-c N)`, for some
`c > 0`. The case `A = univ` has `g = a`, and one pattern has `g = 0`. -/
theorem exists_tendsto_measureReal_pi_exists_softmax_le {β E : Type*} {l : Filter β}
    {κ ι : β → Type*} [∀ n, Fintype (κ n)] [∀ n, Fintype (ι n)] [MeasurableSpace E]
    {ρ : Measure E} [IsProbabilityMeasure ρ] {x s : E → ℝ} (hx : Measurable x) (hs : Measurable s)
    (hxe : ∀ t, Integrable (fun y => exp (t * x y)) ρ)
    (hN : Tendsto (fun n => Fintype.card (ι n)) l atTop) {a g : ℝ} (A : ∀ n, Finset (κ n))
    (hA : ∀ᶠ n in l, ((A n).card : ℝ) ≤ exp (g * Fintype.card (ι n)))
    (hκ : ∀ᶠ n in l, (Fintype.card (κ n) : ℝ) ≤ exp (a * Fintype.card (ι n)))
    {lam θ r p : ℝ} (hθ : 0 ≤ θ) (hr : 0 < r) (hrl : r ≤ lam) (hp : 0 ≤ p)
    (hIθ : Integrable (fun z => exp (-(θ * (x z * s z))) * mgf x ρ (θ * s z)) ρ)
    (hIr : Integrable (fun z => (exp (-(r * (x z * s z))) * mgf x ρ (r * s z)) ^ p) ρ)
    (h₁ : a + g + log (∫ z, exp (-(θ * (x z * s z))) * mgf x ρ (θ * s z) ∂ρ) < 0)
    (h₂ : g + p * a + log (∫ z, (exp (-(r * (x z * s z))) * mgf x ρ (r * s z)) ^ p ∂ρ) < 0) :
    ∃ c > 0, Tendsto (fun n => (Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => ρ).real
      {ξ | ∃ ν ∈ A n, softmax (fun μ => lam * ∑ j, x (ξ μ j) * s (ξ ν j)) ν ≤
        1 - exp (-(c * Fintype.card (ι n)))}) l (𝓝 0) := by
  have hpos {F : E → ℝ} (hF : ∀ z, 0 < F z) (hi : Integrable F ρ) : 0 < ∫ z, F z ∂ρ := by
    rw [integral_pos_iff_support_of_nonneg (fun z => (hF z).le) hi,
      show support F = Set.univ from Set.eq_univ_of_forall fun z => (hF z).ne', measure_univ]
    exact one_pos
  have hφ (t : ℝ) (z : E) : 0 < exp (-(t * (x z * s z))) * mgf x ρ (t * s z) :=
    mul_pos (exp_pos _) (mgf_pos (hxe _))
  obtain ⟨e, he, c, hc, hlim⟩ := exists_tendsto_card_mul_bound (θ := θ) (r := r)
    (tendsto_natCast_atTop_atTop.comp hN) (fun n => Nat.cast_nonneg (A n).card)
    (fun n => Nat.cast_nonneg (Fintype.card (κ n))) hA hκ (hr.trans_le hrl) hp
    (J₁ := -log (∫ z, exp (-(θ * (x z * s z))) * mgf x ρ (θ * s z) ∂ρ))
    (J₂ := -log (∫ z, (exp (-(r * (x z * s z))) * mgf x ρ (r * s z)) ^ p ∂ρ))
    (by linarith) (by linarith)
  refine ⟨c, hc, squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_) hlim⟩
  refine (measureReal_pi_exists_softmax_le hx hs hxe (A n) hθ hr.le hrl hp hIθ hIr
    (e * Fintype.card (ι n)) _).trans_eq ?_
  have hpow {I : ℝ} (hI : 0 < I) (n : β) :
      exp (-(-log I * Fintype.card (ι n))) = I ^ Fintype.card (ι n) := by
    rw [← rpow_natCast, rpow_def_of_pos hI, neg_mul, neg_neg]
  simp only [comp_apply]
  rw [hpow (hpos (hφ θ) hIθ), hpow (hpos (fun z => rpow_pos_of_pos (hφ r z) p) hIr)]

end Limit

section Signs

/-- **Many sign patterns at the same time, with damaged queries, finite size.** The query of the
pattern `ν` is `d ν j * ξ ν j`, with fixed signs `d ν j`. Its overlap with the pattern is at least
`m`. The bound is the same for all such `d`, so it also holds for signs `d` that are random and
independent of the patterns. -/
theorem measureReal_pi_exists_softmax_le_rademacher {κ ι : Type*} [Fintype κ] [Fintype ι]
    (A : Finset κ) {d : κ → ι → ℝ} (hd : ∀ ν j, d ν j = 1 ∨ d ν j = -1) {m : ℝ}
    (hm : ∀ ν ∈ A, m * Fintype.card ι ≤ ∑ j, d ν j) {lam θ r p : ℝ} (hθ : 0 ≤ θ) (hr : 0 ≤ r)
    (hrl : r ≤ lam) (hp : 0 ≤ p) (u δ : ℝ) :
    (Measure.pi fun _ : κ => Measure.pi fun _ : ι => rademacherMeasure).real
        {ξ | ∃ ν ∈ A, softmax (fun μ => lam * ∑ j, ξ μ j * (d ν j * ξ ν j)) ν ≤ 1 - δ} ≤
      A.card * (Fintype.card κ * exp (θ * u) *
          exp (-((θ * m - log (cosh θ)) * Fintype.card ι)) +
        exp (2 - δ * exp (lam * u)) + (Fintype.card κ * exp (r * u)) ^ p *
          exp (-(p * (r * m - log (cosh r)) * Fintype.card ι))) := by
  refine measureReal_le_card_mul_of_forall_exists A (t := fun ν => {ξ : κ → ι → ℝ |
    softmax (fun μ => lam * ∑ j, ξ μ j * (d ν j * ξ ν j)) ν ≤ 1 - δ}) (fun _ h => h) fun ν hν => ?_
  set f : (ι → ℝ) → (ι → ℝ) → ℝ := fun y z => ∑ j, y j * (d ν j * z j) with hf
  set Q : Measure (ι → ℝ) := Measure.pi fun _ => rademacherMeasure with hQ
  have hae : ∀ᵐ z ∂Q, f z z = ∑ j, d ν j ∧ ∀ t, mgf (fun y => f y z) Q t =
      cosh t ^ Fintype.card ι := by
    filter_upwards [ae_eq_one_or_eq_neg_one_pi_rademacherMeasure] with z hz
    refine ⟨sum_congr rfl fun j _ => ?_, fun t => ?_⟩
    · rcases hz j with h | h <;> simp [h]
    · rw [iIndepFun_eval_pi_rademacherMeasure.mgf_sum_mul_of_hasLaw_rademacherMeasure
        hasLaw_eval_pi_rademacherMeasure univ (fun j => d ν j * z j) t, ← card_univ, ← prod_const]
      refine prod_congr rfl fun j _ => ?_
      rcases hz j with h | h <;> rcases hd ν j with h' | h' <;> simp [h, h']
  have hint (t : ℝ) : ∀ᵐ z ∂Q, Integrable (fun y => exp (t * f y z)) Q := by
    filter_upwards [hae] with z hz
    refine .of_integral_ne_zero ?_
    rw [show ∫ y, exp (t * f y z) ∂Q = cosh t ^ Fintype.card ι from hz.2 t]
    exact (pow_pos (cosh_pos t) _).ne'
  have hφ (t : ℝ) : (fun z => exp (-(t * f z z)) * mgf (fun y => f y z) Q t) =ᵐ[Q]
      fun _ => exp (-(t * ∑ j, d ν j)) * cosh t ^ Fintype.card ι := by
    filter_upwards [hae] with z hz
    rw [hz.1, hz.2]
  have hφp : (fun z => (exp (-(r * f z z)) * mgf (fun y => f y z) Q r) ^ p) =ᵐ[Q]
      fun _ => (exp (-(r * ∑ j, d ν j)) * cosh r ^ Fintype.card ι) ^ p := (hφ r).fun_comp (· ^ p)
  have hle {t : ℝ} (ht : 0 ≤ t) : exp (-(t * ∑ j, d ν j)) * cosh t ^ Fintype.card ι ≤
      exp (-((t * m - log (cosh t)) * Fintype.card ι)) := by
    rw [← exp_log (cosh_pos t), ← exp_natCast_mul, ← exp_add, log_exp]
    exact exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left (hm ν hν) ht])
  refine (measureReal_pi_softmax_le (f := f) (by simp only [uncurry_def, hf]; fun_prop) ν hθ hr hrl
    hp (hint θ) (hint r) ((integrable_congr (hφ θ)).2 (integrable_const _))
    ((integrable_congr hφp).2 (integrable_const _)) u δ).trans ?_
  rw [integral_congr_ae (hφ θ), integral_congr_ae hφp]
  simp only [integral_const, probReal_univ, one_smul]
  have h2 := rpow_le_rpow (by positivity) (hle hr) hp
  rw [← exp_mul] at h2
  gcongr
  · exact hle hθ
  · exact h2.trans_eq (by ring_nf)

/-- **Retrieval of many sign patterns at the same time, with damaged queries.** Let
`|κ| ≤ exp (a N)` and `|A| ≤ exp (g N)`. If `a + g < θ m - log cosh θ` for some `θ ≥ 0` and
`a < r m - log cosh r` for some `r ∈ (0, λ]`, then with probability tending to one all patterns in
`A` have weights larger than `1 - exp (-c N)`, for some `c > 0`. -/
theorem exists_tendsto_measureReal_pi_exists_softmax_le_rademacher {β : Type*} {l : Filter β}
    {κ ι : β → Type*} [∀ n, Fintype (κ n)] [∀ n, Fintype (ι n)]
    (hN : Tendsto (fun n => Fintype.card (ι n)) l atTop) {a g : ℝ} (A : ∀ n, Finset (κ n))
    (hA : ∀ᶠ n in l, ((A n).card : ℝ) ≤ exp (g * Fintype.card (ι n)))
    (hκ : ∀ᶠ n in l, (Fintype.card (κ n) : ℝ) ≤ exp (a * Fintype.card (ι n)))
    {d : ∀ n, κ n → ι n → ℝ} (hd : ∀ n ν j, d n ν j = 1 ∨ d n ν j = -1) {m : ℝ}
    (hm : ∀ n, ∀ ν ∈ A n, m * Fintype.card (ι n) ≤ ∑ j, d n ν j)
    {lam θ r : ℝ} (hθ : 0 ≤ θ) (hr : r ∈ Set.Ioc 0 lam)
    (h₁ : a + g < θ * m - log (cosh θ)) (h₂ : a < r * m - log (cosh r)) :
    ∃ c > 0, Tendsto (fun n =>
      (Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => rademacherMeasure).real
      {ξ | ∃ ν ∈ A n, softmax (fun μ => lam * ∑ j, ξ μ j * (d n ν j * ξ ν j)) ν ≤
        1 - exp (-(c * Fintype.card (ι n)))}) l (𝓝 0) := by
  obtain ⟨p, hp, hpg⟩ : ∃ p : ℝ, 0 ≤ p ∧ g < p * (r * m - log (cosh r) - a) := by
    have h := sub_pos.2 h₂
    refine ⟨|g| / (r * m - log (cosh r) - a) + 1, by positivity, ?_⟩
    rw [add_mul, div_mul_cancel₀ _ h.ne', one_mul]
    linarith [le_abs_self g]
  obtain ⟨e, he, c, hc, hlim⟩ := exists_tendsto_card_mul_bound (θ := θ) (r := r)
    (tendsto_natCast_atTop_atTop.comp hN) (fun n => Nat.cast_nonneg (A n).card)
    (fun n => Nat.cast_nonneg (Fintype.card (κ n))) hA hκ (hr.1.trans_le hr.2) hp h₁
    (J₂ := p * (r * m - log (cosh r))) (by linarith)
  exact ⟨c, hc, squeeze_zero (fun n => measureReal_nonneg) (fun n =>
    measureReal_pi_exists_softmax_le_rademacher (A n) (hd n) (hm n) hθ hr.1.le hr.2 hp
      (e * Fintype.card (ι n)) _) hlim⟩

end Signs

section Gaussian

private theorem exp_neg_mul_mgf_gaussianReal (t z : ℝ) :
    exp (-(t * (z * z))) * mgf id (gaussianReal 0 1) (t * z) = exp (-(t - t ^ 2 / 2) * z ^ 2) := by
  rw [mgf_id_gaussianReal, ← exp_add, NNReal.coe_one]
  ring_nf

/-- **Many Gaussian patterns at the same time, finite size.** The query is the pattern itself. -/
theorem measureReal_pi_exists_softmax_le_gaussian {κ ι : Type*} [Fintype κ] [Fintype ι]
    (A : Finset κ) {lam r p : ℝ} (hr : 0 ≤ r) (hr2 : r ≤ 2) (hrl : r ≤ lam) (hp : 0 ≤ p)
    (u δ : ℝ) :
    (Measure.pi fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1).real
        {ξ | ∃ ν ∈ A, softmax (fun μ => lam * ∑ j, ξ μ j * ξ ν j) ν ≤ 1 - δ} ≤
      A.card * (Fintype.card κ * exp u * (√2)⁻¹ ^ Fintype.card ι +
        exp (2 - δ * exp (lam * u)) + (Fintype.card κ * exp (r * u)) ^ p *
          (√(1 + 2 * p * (r - r ^ 2 / 2)))⁻¹ ^ Fintype.card ι) := by
  have hC : 0 ≤ p * (r - r ^ 2 / 2) := mul_nonneg hp (by nlinarith)
  have hpow (z : ℝ) : (exp (-(r * (z * z))) * mgf id (gaussianReal 0 1) (r * z)) ^ p =
      exp (-(p * (r - r ^ 2 / 2)) * z ^ 2) := by
    rw [exp_neg_mul_mgf_gaussianReal, ← exp_mul]
    ring_nf
  have hneg : -(p * (r - r ^ 2 / 2)) < 1 / 2 := by linarith
  have h := measureReal_pi_exists_softmax_le (ι := ι) (ρ := gaussianReal 0 1) (x := id) (s := id)
    measurable_id measurable_id (fun t => integrable_exp_mul_gaussianReal t) A zero_le_one hr hrl
    hp (by
      simp only [id, exp_neg_mul_mgf_gaussianReal]
      exact integrable_exp_mul_sq_gaussianReal (by norm_num)) (by
      simp only [id, hpow]
      exact integrable_exp_mul_sq_gaussianReal hneg) u δ
  simp only [id, hpow] at h
  simp only [exp_neg_mul_mgf_gaussianReal] at h
  rw [integral_exp_mul_sq_gaussianReal hneg, integral_exp_mul_sq_gaussianReal (by norm_num),
    one_mul] at h
  refine h.trans_eq ?_
  norm_num [mul_assoc]

/-- **Retrieval of many Gaussian patterns at the same time.** The query is the pattern itself. Let
`|κ| ≤ exp (a N)` and `|A| ≤ exp (g N)`, and let `C = r - r² / 2` with `r ∈ (0, λ]`. The best
choice is `r = min λ 1`. Under the conditions `a < C`, `h₁` and `h₂`, with probability tending to
one all patterns in `A` have weights larger than `1 - exp (-c N)`, for some `c > 0`. -/
theorem exists_tendsto_measureReal_pi_exists_softmax_le_gaussian {β : Type*} {l : Filter β}
    {κ ι : β → Type*} [∀ n, Fintype (κ n)] [∀ n, Fintype (ι n)]
    (hN : Tendsto (fun n => Fintype.card (ι n)) l atTop) {a g : ℝ} (A : ∀ n, Finset (κ n))
    (hA : ∀ᶠ n in l, ((A n).card : ℝ) ≤ exp (g * Fintype.card (ι n)))
    (hκ : ∀ᶠ n in l, (Fintype.card (κ n) : ℝ) ≤ exp (a * Fintype.card (ι n)))
    {lam r : ℝ} (hr : r ∈ Set.Ioc 0 lam) (ha : 0 < a) (haC : a < r - r ^ 2 / 2)
    (h₁ : 2 * (a + g) < log 2)
    (h₂ : 2 * g < a / (r - r ^ 2 / 2) - 1 - log (a / (r - r ^ 2 / 2))) :
    ∃ c > 0, Tendsto (fun n =>
      (Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => gaussianReal 0 1).real
      {ξ | ∃ ν ∈ A n, softmax (fun μ => lam * ∑ j, ξ μ j * ξ ν j) ν ≤
        1 - exp (-(c * Fintype.card (ι n)))}) l (𝓝 0) := by
  set C := r - r ^ 2 / 2 with hC
  have hC0 : 0 < C := ha.trans haC
  set p := (C / a - 1) / (2 * C) with hp
  have hp0 : 0 ≤ p := div_nonneg (sub_nonneg.2 ((one_le_div ha).2 haC.le)) (by positivity)
  have hpC : 1 - 2 * (-(p * C)) = C / a := by rw [hp]; field_simp; ring
  have hpow (z : ℝ) : (exp (-(r * (z * z))) * mgf id (gaussianReal 0 1) (r * z)) ^ p =
      exp (-(p * C) * z ^ 2) := by
    rw [exp_neg_mul_mgf_gaussianReal, ← exp_mul, ← hC]
    ring_nf
  have hneg : -(p * C) < 1 / 2 := by linarith [mul_nonneg hp0 hC0.le]
  refine exists_tendsto_measureReal_pi_exists_softmax_le (x := id) (s := id) measurable_id
    measurable_id (fun t => integrable_exp_mul_gaussianReal t) hN A hA hκ zero_le_one hr.1 hr.2 hp0
    ?_ ?_ ?_ ?_
  · simp only [id, exp_neg_mul_mgf_gaussianReal]
    exact integrable_exp_mul_sq_gaussianReal (by norm_num)
  · simp only [id, hpow]
    exact integrable_exp_mul_sq_gaussianReal hneg
  · simp only [id, exp_neg_mul_mgf_gaussianReal]
    rw [integral_exp_mul_sq_gaussianReal (by norm_num), log_inv, log_sqrt (by norm_num)]
    norm_num
    linarith
  · simp only [id, hpow]
    have h1 : log (C / a) = -log (a / C) := by rw [← inv_div a C, log_inv]
    rw [integral_exp_mul_sq_gaussianReal hneg, log_inv, hpC, log_sqrt (by positivity)]
    have : p * a = (1 - a / C) / 2 := by rw [hp]; field_simp
    linarith

/-- **Retrieval of all Gaussian patterns for `λ ≥ 1`:** the number of the patterns is at most
`exp (a N)` with `a < log 2 / 4`. -/
theorem exists_tendsto_measureReal_pi_exists_softmax_le_gaussian_of_one_le {β : Type*}
    {l : Filter β} {κ ι : β → Type*} [∀ n, Fintype (κ n)] [∀ n, Fintype (ι n)]
    (hN : Tendsto (fun n => Fintype.card (ι n)) l atTop) {a : ℝ}
    (hκ : ∀ᶠ n in l, (Fintype.card (κ n) : ℝ) ≤ exp (a * Fintype.card (ι n)))
    {lam : ℝ} (hlam : 1 ≤ lam) (ha : a < log 2 / 4) :
    ∃ c > 0, Tendsto (fun n =>
      (Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => gaussianReal 0 1).real
      {ξ | ∃ ν, softmax (fun μ => lam * ∑ j, ξ μ j * ξ ν j) ν ≤
        1 - exp (-(c * Fintype.card (ι n)))}) l (𝓝 0) := by
  obtain ⟨b, hb, hb4⟩ := exists_between (max_lt ha (show (0 : ℝ) < log 2 / 4 by positivity))
  obtain ⟨hab, hb0⟩ := max_lt_iff.1 hb
  have hκb : ∀ᶠ n in l, (Fintype.card (κ n) : ℝ) ≤ exp (b * Fintype.card (ι n)) :=
    hκ.mono fun n h => h.trans (exp_le_exp.2 (by gcongr))
  have hlog2 := log_two_lt_d9
  have h2b : b / (1 - 1 ^ 2 / 2) = 2 * b := by ring
  have h2 : log (2 * b) < -1 := by
    rw [log_lt_iff_lt_exp (by positivity), exp_neg, lt_inv_comm₀ (by positivity) (exp_pos 1)]
    refine exp_one_lt_d9.trans ((lt_inv_comm₀ (by norm_num) (by positivity)).2 ?_)
    norm_num at hlog2 ⊢
    linarith
  simpa using exists_tendsto_measureReal_pi_exists_softmax_le_gaussian hN (fun _ => univ)
    (by simpa using hκb) hκb (r := 1) ⟨one_pos, hlam⟩ hb0 (by norm_num at hlog2 ⊢; linarith)
    (by linarith) (by rw [h2b]; linarith)

end Gaussian

end SpinGlasses

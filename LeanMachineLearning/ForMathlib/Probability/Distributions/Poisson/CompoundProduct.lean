/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Compound
import LeanMachineLearning.ForMathlib.Probability.HasLaw

/-!
# Products over the points of a compound Poisson block

A block is a pair `(N, (X_l)_l)` with `N ~ Po(r)` and i.i.d. marks `X_l` of law `ν`, independent of
`N`. This file computes the expectation of a product `∏_{l < N} g(X_l)` over its points, for real or
complex `g`; `Compound.lean` has the version for functions with values in `[0, ∞]`.

## Main results

* `measurable_prod_range_block`, `measurable_sum_range_block`: products and sums over the points
  are measurable functions of the block.
* `integral_prod_infinitePi_const`, `integrable_prod_infinitePi_const`: finite products over i.i.d.
  coordinates.
* `integral_complex_pow_poissonMeasure`: the generating function of the Poisson law at a complex
  number.
* `integral_prod_range_poisson_infinitePi`: `E ∏_{l < N} g(X_l) = exp(r (∫ g dν - 1))`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-- The generating function of the Poisson law at a complex number:
`∫ z^n dPo(r) = exp(r (z - 1))`. -/
theorem integral_complex_pow_poissonMeasure (r : ℝ≥0) (z : ℂ) :
    ∫ n, z ^ n ∂Po(r) = Complex.exp (r * (z - 1)) := by
  have hz : Integrable (fun n : ℕ => z ^ n) Po(r) :=
    (integrable_pow_poissonMeasure r ‖z‖).mono' .of_discrete (ae_of_all _ fun n => by simp)
  have h := (NormedSpace.expSeries_div_hasSum_exp ((r : ℂ) * z)).mul_left (Complex.exp (-r))
  rw [← Complex.exp_eq_exp_ℂ, ← Complex.exp_add] at h
  refine (hasSum_integral_poissonMeasure hz).unique ?_
  convert h using 1
  · funext n
    rw [mul_pow, Complex.real_smul]
    push_cast
    ring
  · congr 1
    ring

/-- A product over the points of a Poisson block `(N, (X_l)_l)` is a measurable function of the
block. -/
@[to_additive /-- A sum over the points of a Poisson block
`(N, (X_l)_l)` is a measurable function of the block. -/]
theorem measurable_prod_range_block {S 𝕜 : Type*} [MeasurableSpace S] [CommMonoid 𝕜]
    [MeasurableSpace 𝕜] [MeasurableMul₂ 𝕜] {g : S → 𝕜} (hg : Measurable g) :
    Measurable fun q : ℕ × (ℕ → S) => ∏ l ∈ Finset.range q.1, g (q.2 l) := by
  apply measurable_from_prod_countable_right
  intro k
  change Measurable fun y : ℕ → S => ∏ l ∈ Finset.range k, g (y l)
  exact Finset.measurable_prod _ fun l _ => hg.comp (measurable_pi_apply l)

/-- For i.i.d. coordinates, `E ∏_{i ∈ s} g(x_i) = (E g)^{|s|}`, for `g` with values in an `RCLike`
field. No integrability is needed. -/
theorem integral_prod_infinitePi_const {ι S 𝕜 : Type*} [MeasurableSpace S] [RCLike 𝕜]
    (ν : Measure S) [IsProbabilityMeasure ν] {g : S → 𝕜} (hg : Measurable g) (s : Finset ι) :
    ∫ x, ∏ i ∈ s, g (x i) ∂Measure.infinitePi (fun _ : ι => ν) = (∫ y, g y ∂ν) ^ s.card := by
  have hind : iIndepFun (fun (i : s) (x : ι → S) => g (x i))
      (Measure.infinitePi fun _ : ι => ν) :=
    (iIndepFun_infinitePi (X := fun _ => g) fun _ => hg).precomp Subtype.val_injective
  have hl : ∀ i : ι, ∫ x, g (x i) ∂Measure.infinitePi (fun _ : ι => ν) = ∫ y, g y ∂ν := fun i =>
    (hasLaw_eval_infinitePi (fun _ : ι => ν) i).integral_comp hg.aestronglyMeasurable
  simp_rw [← Finset.prod_coe_sort s]
  rw [hind.integral_fun_prod_eq_prod_integral fun i =>
    (hg.comp (measurable_pi_apply _)).aestronglyMeasurable]
  simp [hl]

/-- For i.i.d. coordinates, a finite product `∏_{i ∈ s} g(x_i)` is integrable if `g` is. -/
theorem integrable_prod_infinitePi_const {ι S 𝕜 : Type*} [MeasurableSpace S] [RCLike 𝕜]
    (ν : Measure S) [IsProbabilityMeasure ν] {g : S → 𝕜} (hg : Measurable g)
    (hi : Integrable g ν) (s : Finset ι) :
    Integrable (fun x => ∏ i ∈ s, g (x i)) (Measure.infinitePi fun _ : ι => ν) := by
  refine ⟨(Finset.measurable_prod _ fun i _ =>
    hg.comp (measurable_pi_apply i)).aestronglyMeasurable, ?_⟩
  have henorm : ∀ x : ι → S, ‖∏ i ∈ s, g (x i)‖ₑ = ∏ i ∈ s, ‖g (x i)‖ₑ := fun x => by
    simp [enorm, nnnorm_prod]
  simp_rw [hasFiniteIntegral_iff_enorm, henorm]
  rw [lintegral_prod_infinitePi_const ν s hg.enorm]
  exact ENNReal.pow_lt_top hi.2

/-- A product over the points of one Poisson block is integrable if its factor is. -/
theorem integrable_prod_range_poisson_infinitePi {S 𝕜 : Type*} [MeasurableSpace S] [RCLike 𝕜]
    (ν : Measure S) [IsProbabilityMeasure ν] (r : ℝ≥0) {g : S → 𝕜} (hg : Measurable g)
    (hi : Integrable g ν) :
    Integrable (fun q : ℕ × (ℕ → S) => ∏ l ∈ Finset.range q.1, g (q.2 l))
      (Po(r).prod (Measure.infinitePi fun _ : ℕ => ν)) := by
  rw [integrable_prod_iff (measurable_prod_range_block hg).aestronglyMeasurable]
  refine ⟨ae_of_all _ fun k => integrable_prod_infinitePi_const ν hg hi (.range k), ?_⟩
  simp_rw [norm_prod, integral_prod_infinitePi_const ν hg.norm, Finset.card_range]
  exact integrable_pow_poissonMeasure r _

/-- **Compound Poisson block, product functional.** If `N ~ Po(r)` is independent of the i.i.d.
points `X_l ~ ν`, then `E ∏_{l < N} g(X_l) = exp(r (∫ g dν - 1))` for every `ν`-integrable complex
function `g`. -/
theorem integral_prod_range_poisson_infinitePi {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] (r : ℝ≥0) {g : S → ℂ} (hg : Measurable g)
    (hi : Integrable g ν) :
    ∫ q : ℕ × (ℕ → S), ∏ l ∈ Finset.range q.1, g (q.2 l)
        ∂(Po(r).prod (Measure.infinitePi fun _ : ℕ => ν)) =
      Complex.exp (r * (∫ y, g y ∂ν - 1)) := by
  rw [integral_prod _ (integrable_prod_range_poisson_infinitePi ν r hg hi)]
  simp_rw [integral_prod_infinitePi_const ν hg, Finset.card_range]
  exact integral_complex_pow_poissonMeasure r _

end ProbabilityTheory

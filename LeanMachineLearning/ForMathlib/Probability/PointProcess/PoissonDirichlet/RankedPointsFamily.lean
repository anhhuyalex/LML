/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.RankedPointsMarks
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.RankedPointsLaw
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.RandomMeasureLaw
import LeanMachineLearning.ForMathlib.Probability.HasLaw
import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePi
import LeanMachineLearning.ForMathlib.Probability.PointProcess.Poisson.RankedPoints

/-!
# The union of a family of scaled processes

Let `0 < ζ < 1`, and let `U a`, for `a` in a countable set `A`, be independent sequences with the
law of the ranked points of the Poisson process with intensity `ζ x ^ (-1 - ζ) dx`. Multiply the
points of `U a` by a number `x a > 0`, and suppose that `S = ∑ₐ (x a) ^ ζ` is finite. This file puts
all the points `U a n * x a` together and arranges them in decreasing order.

## Main results

* `ProbabilityTheory.hasLaw_sum_dirac_rankedZetaPoissonLaw_family`: after division by `S ^ (1 / ζ)`,
  the points `U a n * x a`, with the mark `a`, form a Poisson process with intensity
  `ζ x ^ (-1 - ζ) dx ⊗ Λ`, where `Λ {a} = (x a) ^ ζ / S`.
* `ProbabilityTheory.exists_equiv_hasLaw_ranked_family`,
  `ProbabilityTheory.exists_equiv_hasLaw_poissonDirichlet_family`: the numbers `x a` can also
  depend on a random parameter that is independent of the points. In decreasing order, the points
  are again ranked points of the `ζ`-process, and after normalization they are Poisson-Dirichlet
  weights. They are independent of the parameter and of the indices `a` of the points in this order.
  Given the parameter, these indices are i.i.d. with the law `Λ`.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 2.3, the proof of
  Theorem 2.12, Eq. (2.99)-(2.104).
-/

@[expose] public section

open MeasureTheory Set
open TauCeti.Probability (zetaIntensity)
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [Countable A]
  [MeasurableSingletonClass A] {P : Measure Ω} {ζ : ℝ} {U : Ω → A → ℕ → ℝ≥0∞}

omit [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] in
/-- The normalization constant `(∑ₐ (x a) ^ ζ) ^ (1 / ζ)` is positive and finite. -/
private theorem tsum_rpow_rpow_inv_ne_zero_and_ne_top [Nonempty A] (hζ0 : 0 < ζ) {x : A → ℝ≥0∞}
    (hx : ∀ a, 0 < x a) (hS : ∑' a, x a ^ ζ ≠ ∞) :
    (∑' a, x a ^ ζ) ^ ζ⁻¹ ≠ 0 ∧ (∑' a, x a ^ ζ) ^ ζ⁻¹ ≠ ∞ := by
  obtain ⟨a⟩ := ‹Nonempty A›
  refine ⟨fun h => (hx a).ne' ?_, ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hζ0.le) hS⟩
  rw [ENNReal.rpow_eq_zero_iff_of_pos (inv_pos.2 hζ0), tsum_eq_zero_iff] at h
  exact (ENNReal.rpow_eq_zero_iff_of_pos hζ0).1 (h a)

/-- **The union of a family of scaled processes is a Poisson process.** Let `U a`, `a ∈ A`, be
independent sequences of ranked points of the process with intensity `ζ x ^ (-1 - ζ) dx`, let
`x a > 0` and `S = ∑ₐ (x a) ^ ζ < ∞`. The points `U a n * x a / S ^ (1 / ζ)` with the marks `a` form
a Poisson process with intensity `ζ x ^ (-1 - ζ) dx ⊗ Λ`, where `Λ` has the weights
`(x a) ^ ζ / S`. -/
theorem hasLaw_sum_dirac_rankedZetaPoissonLaw_family (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hU : HasLaw U (Measure.infinitePi fun _ : A => rankedZetaPoissonLaw ζ) P) {x : A → ℝ≥0∞}
    (hx : ∀ a, 0 < x a) (hS : ∑' a, x a ^ ζ ≠ ∞) {Λ : Measure A}
    (hΛ : ∀ a, Λ {a} = x a ^ ζ / ∑' b, x b ^ ζ) :
    HasLaw (fun ω => Measure.sum fun i : A × ℕ =>
        Measure.dirac (U ω i.1 i.2 * x i.1 / (∑' b, x b ^ ζ) ^ ζ⁻¹, i.1))
      (poissonProcessLaw (((zetaIntensity ζ).map ENNReal.ofReal).prod Λ)) P := by
  set c := (∑' b, x b ^ ζ) ^ ζ⁻¹ with hc
  have hy (a : A) : (x a / c) ^ ζ = Λ {a} := by
    rw [ENNReal.div_rpow_of_nonneg _ _ hζ0.le, hc, ENNReal.rpow_inv_rpow hζ0.ne', hΛ]
  have hxt (a : A) : x a < ∞ := by
    refine lt_top_iff_ne_top.2 fun h => ne_top_of_tsum_ne_top hS a ?_
    rw [h, ENNReal.top_rpow_of_pos hζ0]
  have hc0 (a : A) : c ≠ 0 ∧ c ≠ ∞ :=
    have : Nonempty A := ⟨a⟩
    tsum_rpow_rpow_inv_ne_zero_and_ne_top hζ0 hx hS
  -- the points below `a`
  have hm (a : A) : Measurable fun t : ℝ≥0∞ => (t * (x a / c), a) := by fun_prop
  have hint (a : A) : ((zetaIntensity ζ).map ENNReal.ofReal).map
      (fun t : ℝ≥0∞ => (t * (x a / c), a)) =
        ((zetaIntensity ζ).map ENNReal.ofReal).prod (Λ {a} • Measure.dirac a) := by
    have e := zetaIntensity_map_ofReal_map_mul ζ
      (ENNReal.div_pos (hx a).ne' (hc0 a).2) (ENNReal.div_lt_top (hxt a).ne (hc0 a).1)
    rw [Measure.prod_smul_right, Measure.prod_dirac, ← Measure.map_smul _ (by fun_prop),
      ← hy, ← e]
    exact (Measure.map_map (g := fun t => (t, a)) (f := fun t => t * (x a / c)) (by fun_prop)
      (by fun_prop)).symm
  have hlaw (a : A) : HasLaw (fun ω => Measure.sum fun n =>
      Measure.dirac (U ω a n * (x a / c), a)) (poissonProcessLaw
        (((zetaIntensity ζ).map ENNReal.ofReal).prod (Λ {a} • Measure.dirac a))) P := by
    have h1 : HasLaw (fun ω => U ω a) (rankedZetaPoissonLaw ζ) P :=
      (hasLaw_eval_infinitePi (fun _ : A => rankedZetaPoissonLaw ζ) a).comp hU
    have h2 := HasLaw.comp ⟨(Measure.measurable_map _ (hm a)).aemeasurable,
      poissonProcessLaw_map (hm a)⟩ (h1.sum_dirac_rankedZetaPoissonLaw hζ0 hζ1)
    simpa only [Function.comp_def, Measure.map_sum_dirac (hm a), hint] using h2
  have hind : iIndepFun (fun a ω => Measure.sum fun n =>
      Measure.dirac (U ω a n * (x a / c), a)) P :=
    (iIndepFun_hasLaw_of_hasLaw_infinitePi hU).1.comp
      (fun a (t : ℕ → ℝ≥0∞) => Measure.sum fun n => Measure.dirac (t n * (x a / c), a)) fun a =>
        TauCeti.MeasureTheory.measurable_sum_dirac.comp (by fun_prop)
  have hsum := hasLaw_sum_poissonProcessLaw hind hlaw
  rw [← Measure.prod_sum_right, Measure.sum_smul_dirac] at hsum
  refine hsum.congr (.of_forall fun ω => ?_)
  simp only [mul_div_assoc, Measure.sum_sum]

variable {𝒟 : Type*} [MeasurableSpace 𝒟] {ν : Measure 𝒟} [IsProbabilityMeasure ν] {D : Ω → 𝒟}
  {x : 𝒟 → A → ℝ≥0∞} {Λ : 𝒟 → Measure A} [∀ d, IsProbabilityMeasure (Λ d)]
  {K : Kernel 𝒟 (ℕ → A)} [IsMarkovKernel K]

/-- **The union of a family of scaled processes, in decreasing order.** Let `U a`, `a ∈ A`, be
independent sequences of ranked points of the process with intensity `ζ x ^ (-1 - ζ) dx`. Let `D` be
a random parameter that is independent of them, with law `ν`. Let `x d a > 0` with
`S d = ∑ₐ (x d a) ^ ζ < ∞`, and let `Λ d` be the probability measure with the weights
`(x d a) ^ ζ / S d`. There is a random enumeration `e` of the pairs `(a, n)` that puts the points
`U a n * x D a` in decreasing order. In this order, the points divided by `(S D) ^ (1 / ζ)` are
again ranked points of the `ζ`-process. They are independent of the parameter and the first
coordinates of the pairs together. Given the parameter `d`, these first coordinates are i.i.d. with
law `Λ d`. -/
theorem exists_equiv_hasLaw_ranked_family (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hDU : HasLaw (fun ω => (D ω, U ω))
      (ν.prod (Measure.infinitePi fun _ : A => rankedZetaPoissonLaw ζ)) P) (hxm : Measurable x)
    (hx : ∀ᵐ d ∂ν, ∀ a, 0 < x d a) (hS : ∀ᵐ d ∂ν, ∑' a, x d a ^ ζ ≠ ∞)
    (hΛ : ∀ᵐ d ∂ν, ∀ a, Λ d {a} = x d a ^ ζ / ∑' b, x d b ^ ζ)
    (hK : ∀ d, K d = Measure.infinitePi fun _ : ℕ => Λ d) :
    ∃ e : Ω → ℕ ≃ A × ℕ, (∀ n i, MeasurableSet {ω | e ω n = i}) ∧
      (∀ᵐ ω ∂P, StrictAnti fun n => U ω (e ω n).1 (e ω n).2 * x (D ω) (e ω n).1) ∧
      HasLaw (fun ω => (fun n => U ω (e ω n).1 (e ω n).2 * x (D ω) (e ω n).1 /
          (∑' a, x (D ω) a ^ ζ) ^ ζ⁻¹, (D ω, fun n => (e ω n).1)))
        ((rankedZetaPoissonLaw ζ).prod (ν ⊗ₘ K)) P := by
  obtain ⟨e, he, hanti, hlaw⟩ := exists_equiv_hasLaw_ranked_poissonProcess_compProd
    ((HasLaw.id.ae_rankedZetaPoissonLaw hζ0 hζ1).mono fun _ h => h.1)
    (HasLaw.id.sum_dirac_rankedZetaPoissonLaw hζ0 hζ1) hDU
    (x := fun d v (i : A × ℕ) => v i.1 i.2 * x d i.1 / (∑' a, x d a ^ ζ) ^ ζ⁻¹)
    (y := fun _ _ i => i.1) (by fun_prop) (by fun_prop) hK (by
      filter_upwards [hx, hS, hΛ] with d h1 h2 h3
      exact hasLaw_sum_dirac_rankedZetaPoissonLaw_family hζ0 hζ1 HasLaw.id h1 h2 h3)
  refine ⟨e, he, ?_, hlaw⟩
  exact hanti.mono fun ω hω m n hmn =>
    lt_of_not_ge fun h => (hω hmn).not_ge (ENNReal.div_le_div_right h _)

/-- **The normalized union of a family of scaled processes.** In the setting of
`exists_equiv_hasLaw_ranked_family`, consider the weights `U a n * x D a / ∑ U b m * x D b`. In
decreasing order, they have the law `PD(ζ)`. They are independent of the parameter `D` and the first
coordinates of the pairs `(a, n)` together. Given the parameter `d`, these first coordinates are
i.i.d. with law `Λ d`. -/
theorem exists_equiv_hasLaw_poissonDirichlet_family (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hDU : HasLaw (fun ω => (D ω, U ω))
      (ν.prod (Measure.infinitePi fun _ : A => rankedZetaPoissonLaw ζ)) P) (hxm : Measurable x)
    (hx : ∀ᵐ d ∂ν, ∀ a, 0 < x d a) (hS : ∀ᵐ d ∂ν, ∑' a, x d a ^ ζ ≠ ∞)
    (hΛ : ∀ᵐ d ∂ν, ∀ a, Λ d {a} = x d a ^ ζ / ∑' b, x d b ^ ζ)
    (hK : ∀ d, K d = Measure.infinitePi fun _ : ℕ => Λ d) :
    ∃ e : Ω → ℕ ≃ A × ℕ, (∀ n i, MeasurableSet {ω | e ω n = i}) ∧
      (∀ᵐ ω ∂P, StrictAnti fun n => U ω (e ω n).1 (e ω n).2 * x (D ω) (e ω n).1) ∧
      HasLaw (fun ω => (fun n => (U ω (e ω n).1 (e ω n).2 * x (D ω) (e ω n).1 /
          ∑' i : A × ℕ, U ω i.1 i.2 * x (D ω) i.1).toReal, (D ω, fun n => (e ω n).1)))
        ((poissonDirichletLaw ζ).prod (ν ⊗ₘ K)) P := by
  obtain ⟨e, he, hanti, hlaw⟩ := exists_equiv_hasLaw_ranked_family hζ0 hζ1 hDU hxm hx hS hΛ hK
  refine ⟨e, he, hanti, ?_⟩
  have hn : HasLaw (fun (t : ℕ → ℝ≥0∞) n => (t n / ∑' m, t m).toReal) (poissonDirichletLaw ζ)
    (rankedZetaPoissonLaw ζ) := HasLaw.id.normalize_rankedZetaPoissonLaw
  have hmap : HasLaw (Prod.map (fun (t : ℕ → ℝ≥0∞) n => (t n / ∑' m, t m).toReal) id)
      ((poissonDirichletLaw ζ).prod (ν ⊗ₘ K)) ((rankedZetaPoissonLaw ζ).prod (ν ⊗ₘ K)) :=
    ⟨by fun_prop, by
      rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id, hn.map_eq]⟩
  refine (hmap.comp hlaw).congr ?_
  have hD : HasLaw D ν P := (hasLaw_fst_prod _ _).comp hDU
  have : Nonempty A := by
    obtain ⟨d, -⟩ := hx.exists
    exact nonempty_of_isProbabilityMeasure (Λ d)
  filter_upwards [ae_of_ae_map hD.aemeasurable (hD.map_eq.symm ▸ hx),
    ae_of_ae_map hD.aemeasurable (hD.map_eq.symm ▸ hS)] with ω h1 h2
  obtain ⟨hc0, hct⟩ := tsum_rpow_rpow_inv_ne_zero_and_ne_top hζ0 h1 h2
  refine Prod.ext (funext fun n => ?_) rfl
  simp only [Function.comp_apply, Prod.map_apply,
    div_eq_mul_inv _ ((∑' a, x (D ω) a ^ ζ) ^ ζ⁻¹), ENNReal.tsum_mul_right]
  rw [ENNReal.mul_div_mul_right _ _ (ENNReal.inv_ne_zero.2 hct) (ENNReal.inv_ne_top.2 hc0),
    (e ω).tsum_eq fun i : A × ℕ => U ω i.1 i.2 * x (D ω) i.1]

end ProbabilityTheory

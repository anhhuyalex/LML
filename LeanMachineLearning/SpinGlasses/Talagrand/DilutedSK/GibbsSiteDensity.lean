/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.GibbsAverageMeasurability
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdateWithDensity
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The Gibbs density of one spin of the diluted model is log-Lipschitz

Talagrand's Section 6.7: the terms `θ` are non positive and `A`-Lipschitz ((6.172), (6.173); the
concavity of Section 6.7 is not used here). Changing the spin at a site `i` moves the energy
`-H` by at most `A r dist`, where `r` is the number of terms through `i`
(`abs_dilutedEnergy_update_sub_le`), so the density `Y` of the law of the spin `σ i` under the
Gibbs measure, with respect to the spin law `η`, satisfies `Y y ≤ Y x exp (r A dist y x)`
(`exists_gibbs_siteDensity`, Lemma 6.7.4). This is purely deterministic: it holds for every
realization of the disorder.

## Main declarations

* `SpinGlasses.abs_dilutedEnergy_update_sub_le`: the energy is Lipschitz in one spin.
* `SpinGlasses.exists_gibbs_siteDensity`: Lemma 6.7.4, with the identification of the density.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 6.7.4.
-/

@[expose] public section

open Finset MeasureTheory Real
open scoped NNReal ENNReal

namespace SpinGlasses

variable {ι X T : Type*} [LinearOrder ι] [Fintype ι] [DecidableEq ι]

section Lipschitz

variable [PseudoMetricSpace X]

omit [Fintype ι] in
/-- The spins of a clause `I` before and after changing the spin at `i` from `x` to `y` are at
total distance `dist y x` when `i ∈ I`, and `0` otherwise. -/
theorem sum_dist_update_comp_orderEmbOfFin_le {p : ℕ} (I : {I : Finset ι // I.card = p})
    (σ : ι → X) (i : ι) (x y : X) :
    ∑ j, dist ((Function.update σ i y ∘ I.1.orderEmbOfFin I.2) j)
        ((Function.update σ i x ∘ I.1.orderEmbOfFin I.2) j) ≤
      if i ∈ I.1 then dist y x else 0 := by
  have h : ∀ j : Fin p, dist ((Function.update σ i y ∘ I.1.orderEmbOfFin I.2) j)
      ((Function.update σ i x ∘ I.1.orderEmbOfFin I.2) j) =
      if I.1.orderEmbOfFin I.2 j = i then dist y x else 0 := fun j => by
    by_cases hj : I.1.orderEmbOfFin I.2 j = i
    · simp [hj]
    · simp [hj]
  simp only [h]
  split_ifs with hi
  · rw [← Finset.sum_filter]
    have hc : (univ.filter fun j : Fin p => I.1.orderEmbOfFin I.2 j = i).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [mem_filter, mem_univ, true_and] at ha hb
      exact (I.1.orderEmbOfFin I.2).injective (ha.trans hb.symm)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left dist_nonneg (by exact_mod_cast hc)
  · refine le_of_eq (Finset.sum_eq_zero fun j _ => ?_)
    have : I.1.orderEmbOfFin I.2 j ≠ i := fun hj => hi (hj ▸ orderEmbOfFin_mem _ _ j)
    simp [this]

/-- **Changing one spin moves the energy by a Lipschitz amount.** If every term is `A`-Lipschitz
for the `ℓ¹` distance of the clause spins (Talagrand (6.173)), changing the spin at `i` from `x`
to `y` changes the energy by at most `A dist y x` times the number of terms of the clauses
through `i`. -/
theorem abs_dilutedEnergy_update_sub_le (p : ℕ) {θ : T → (Fin p → X) → ℝ} {A : ℝ≥0}
    (hA : ∀ t (s s' : Fin p → X), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (σ : ι → X) (i : ι) (x y : X) :
    |dilutedEnergy p θ r t (Function.update σ i y) - dilutedEnergy p θ r t (Function.update σ i x)|
      ≤ A * dist y x * ∑ I with i ∈ I.1, (r I : ℝ) := by
  simp only [dilutedEnergy, ← Finset.sum_sub_distrib, Finset.sum_filter, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j ∈ range (r I), |θ (t I j) (Function.update σ i y ∘ I.1.orderEmbOfFin I.2) -
      θ (t I j) (Function.update σ i x ∘ I.1.orderEmbOfFin I.2)| ≤
      A * (if i ∈ I.1 then dist y x else 0) := fun j _ =>
    (hA _ _ _).trans (mul_le_mul_of_nonneg_left
      (sum_dist_update_comp_orderEmbOfFin_le I σ i x y) A.2)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, card_range, nsmul_eq_mul]
  split_ifs <;> simp [mul_comm]

/-- A term that is `A`-Lipschitz for the `ℓ¹` distance of the clause spins is continuous. -/
theorem continuous_of_abs_sub_le_mul_sum_dist {p : ℕ} {f : (Fin p → X) → ℝ} {A : ℝ≥0}
    (hA : ∀ s s' : Fin p → X, |f s - f s'| ≤ A * ∑ j, dist (s j) (s' j)) : Continuous f := by
  have : LipschitzWith (A * p) f := LipschitzWith.of_dist_le_mul fun s s' => by
    rw [Real.dist_eq]
    refine (hA s s').trans ?_
    have h : ∑ j, dist (s j) (s' j) ≤ p * dist s s' := by
      calc ∑ j, dist (s j) (s' j) ≤ ∑ _j : Fin p, dist s s' :=
            Finset.sum_le_sum fun j _ => dist_le_pi_dist s s' j
        _ = p * dist s s' := by simp
    calc (A : ℝ) * ∑ j, dist (s j) (s' j) ≤ A * (p * dist s s') :=
          mul_le_mul_of_nonneg_left h A.2
      _ = ↑(A * p) * dist s s' := by push_cast; ring
  exact this.continuous

end Lipschitz

section SiteDensity

variable [PseudoMetricSpace X] [MeasurableSpace X] [SecondCountableTopology X] [BorelSpace X]

/-- **The Gibbs density of one spin is log-Lipschitz (Talagrand, Lemma 6.7.4).** Let every term
`θ t` be non positive and `A`-Lipschitz for the `ℓ¹` distance of the clause spins ((6.172),
(6.173); concavity is not needed). Then the law of the spin `σ i` under the Gibbs measure
`η^{⊗ι} e^{-H} / Z` has a measurable density `Y` with respect to `η`, namely
`Y x = (∫ e^{-H(σ with σ i := x)} dη^{⊗ι}(σ)) / Z`, and for every realization of the disorder
`Y y ≤ Y x exp (r A dist y x)`, where `r = ∑_{I ∋ i} r I` is the number of terms through `i`. -/
theorem exists_gibbs_siteDensity (p : ℕ) {θ : T → (Fin p → X) → ℝ} {A : ℝ≥0}
    (hA : ∀ t (s s' : Fin p → X), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0) (η : Measure X) [IsProbabilityMeasure η]
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T) (i : ι) :
    ∃ Y : X → ℝ, Measurable Y ∧ (∀ x, 0 ≤ Y x) ∧
      ((Measure.pi fun _ : ι => η).tilted (dilutedEnergy p θ r t)).map (fun σ => σ i) =
        η.withDensity (fun x => ENNReal.ofReal (Y x)) ∧
      ∀ x y, Y y ≤ Y x * exp (A * (∑ I with i ∈ I.1, (r I : ℝ)) * dist y x) := by
  have hθm : ∀ t, Measurable (θ t) := fun t =>
    (continuous_of_abs_sub_le_mul_sum_dist (hA t)).measurable
  have hEm := measurable_dilutedEnergy p hθm r t
  have hE0 : ∀ σ : ι → X, dilutedEnergy p θ r t σ ≤ 0 := fun σ =>
    Finset.sum_nonpos fun I _ => Finset.sum_nonpos fun k _ => hθ0 _ _
  set P : Measure (ι → X) := Measure.pi fun _ : ι => η with hP
  set Z : ℝ := ∫ σ, exp (dilutedEnergy p θ r t σ) ∂P with hZ
  have hZpos : 0 < Z := integral_exp_pos_of_ae_le hEm.aemeasurable (ae_of_all _ hE0)
  have hGm : Measurable fun q : (ι → X) × X =>
      exp (dilutedEnergy p θ r t (Function.update q.1 i q.2)) :=
    measurable_exp.comp (hEm.comp measurable_update')
  have hint : ∀ x : X,
      Integrable (fun σ => exp (dilutedEnergy p θ r t (Function.update σ i x))) P := fun x =>
    Integrable.of_bound
      (hGm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
      (ae_of_all _ fun σ => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        exact exp_le_one_iff.2 (hE0 _))
  refine ⟨fun x => (∫ σ, exp (dilutedEnergy p θ r t (Function.update σ i x)) ∂P) / Z,
    ?_, fun x => div_nonneg (integral_nonneg fun _ => (exp_pos _).le) hZpos.le, ?_, ?_⟩
  · exact (hGm.stronglyMeasurable.integral_prod_left').measurable.div_const Z
  · have hΦ : Measurable fun σ : ι → X =>
        ENNReal.ofReal (exp (dilutedEnergy p θ r t σ) / Z) :=
      ENNReal.measurable_ofReal.comp ((measurable_exp.comp hEm).div_const Z)
    have h1 := map_eval_withDensity_pi (fun _ : ι => η) i hΦ
    have e : P.tilted (dilutedEnergy p θ r t) =
        P.withDensity (fun σ => ENNReal.ofReal (exp (dilutedEnergy p θ r t σ) / Z)) := rfl
    rw [e, h1]
    congr 1
    funext x
    rw [← ofReal_integral_eq_lintegral_ofReal ((hint x).div_const Z)
      (ae_of_all _ fun σ => div_nonneg (exp_pos _).le hZpos.le), integral_div]
  · intro x y
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hZpos.le
    have hpt : ∀ σ : ι → X, exp (dilutedEnergy p θ r t (Function.update σ i y)) ≤
        exp (dilutedEnergy p θ r t (Function.update σ i x)) *
          exp (A * dist y x * ∑ I with i ∈ I.1, (r I : ℝ)) := fun σ => by
      rw [← exp_add]
      refine exp_le_exp.2 ?_
      have := (le_abs_self _).trans (abs_dilutedEnergy_update_sub_le p hA r t σ i x y)
      linarith
    calc ∫ σ, exp (dilutedEnergy p θ r t (Function.update σ i y)) ∂P
        ≤ ∫ σ, exp (dilutedEnergy p θ r t (Function.update σ i x)) *
            exp (A * dist y x * ∑ I with i ∈ I.1, (r I : ℝ)) ∂P :=
          integral_mono (hint y) ((hint x).mul_const _) hpt
      _ = _ := by
          rw [integral_mul_const]
          congr 2
          ring

end SiteDensity

end SpinGlasses

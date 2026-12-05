/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Median
public import LeanMachineLearning.SpinGlasses.Talagrand.ProductConcentration.ConvexDistanceSeparation
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability

/-!
# Concentration around a median for convex-sublevel Lipschitz functions of independent coordinates

Talagrand, *A new look at independence*, Theorem 6.8 (the form used in Lemma 4.4.5 of
*Spin Glasses*). Let `P = Measure.pi ν` be a product of probability measures on a finite type `Ω`,
let `valVec v x ∈ ℝ^J` be the vector of real values of a point `x`, with oscillation at most `D`
in each coordinate. Let `G : ℝ^J → ℝ` have convex sublevel sets and be `L`-Lipschitz on a convex
set `Ct`, with `P {x | valVec v x ∈ Ct} = c > 0`. Then `G ∘ valVec v` has a median `m` such that
`P (u ≤ |G (valVec v x) - m|) ≤ (1 - c) + (4 / c) * exp (-u² / (4 D² L²))`.
-/

@[expose] public section

open Finset Metric MeasureTheory

namespace SpinGlasses

variable {J Ω : Type*} [Fintype J] [DecidableEq J] [Fintype Ω] [DecidableEq Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (ν : J → Measure Ω)
  [∀ j, IsProbabilityMeasure (ν j)]

omit [DecidableEq Ω] in
/-- The point masses of a probability measure on a finite type sum to one. -/
theorem sum_measureReal_singleton_eq_one (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∑ a, μ.real {a} = 1 := by
  rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

omit [DecidableEq J] [DecidableEq Ω] [Fintype Ω] in
/-- **The product measure of a finite set is its product mass** for the weights
`p j a = (ν j).real {a}`. -/
theorem measureReal_pi_eq_prodMass (S : Finset (J → Ω)) :
    (Measure.pi ν).real (S : Set (J → Ω)) = prodMass (fun j a => (ν j).real {a}) S := by
  rw [← sum_measureReal_singleton, prodMass_def]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  rfl

section Pair

variable (v : J → Ω → ℝ) {D : ℝ}

omit [DecidableEq J] [DecidableEq Ω] [Fintype Ω] in
/-- **Product of the masses of a low sublevel set and a distant high set.** For `a ≤ b`, the sets
`{x ∈ C | G x ≤ a}` and `{x ∈ C | b ≤ G x}` satisfy
`P (·) * P (·) ≤ exp (-(b - a)² / (4 D² L²))`. -/
theorem measureReal_mul_measureReal_le [Finite Ω] (hD : 0 < D) (hv : ∀ j a b, |v j a - v j b| ≤ D)
    {Ct : Set (EuclideanSpace ℝ J)} (hCt : Convex ℝ Ct) {G : EuclideanSpace ℝ J → ℝ}
    (hG : ∀ a, Convex ℝ {q | G q ≤ a}) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ q ∈ Ct, ∀ q' ∈ Ct, G q - G q' ≤ L * ‖q - q'‖) {a b : ℝ} (hab : a ≤ b) :
    (Measure.pi ν).real {x | valVec v x ∈ Ct ∧ G (valVec v x) ≤ a} *
        (Measure.pi ν).real {x | valVec v x ∈ Ct ∧ b ≤ G (valVec v x)} ≤
      Real.exp (-((b - a) ^ 2 / (4 * D ^ 2 * L ^ 2))) := by
  classical
  have := Fintype.ofFinite Ω
  set A : Finset (J → Ω) := Finset.univ.filter fun x => valVec v x ∈ Ct ∧ G (valVec v x) ≤ a
    with hA
  set B : Finset (J → Ω) := Finset.univ.filter fun x => valVec v x ∈ Ct ∧ b ≤ G (valVec v x)
    with hB
  have hAset : {x | valVec v x ∈ Ct ∧ G (valVec v x) ≤ a} = (A : Set (J → Ω)) := by
    ext x; simp [hA]
  have hBset : {x | valVec v x ∈ Ct ∧ b ≤ G (valVec v x)} = (B : Set (J → Ω)) := by
    ext x; simp [hB]
  rw [hAset, hBset, measureReal_pi_eq_prodMass, measureReal_pi_eq_prodMass]
  have hp0 : ∀ j ω, 0 ≤ (fun j a => (ν j).real {a}) j ω := fun j ω => measureReal_nonneg
  have hp1 : ∀ j, ∑ ω, (fun j a => (ν j).real {a}) j ω = 1 := fun j =>
    sum_measureReal_singleton_eq_one (ν j)
  have hmass0 : 0 ≤ prodMass (fun j a => (ν j).real {a}) A :=
    Finset.sum_nonneg fun y _ => prod_weight_nonneg _ hp0 y
  rcases hmass0.eq_or_lt with h0 | hApos
  · rw [← h0, zero_mul]; exact (Real.exp_pos _).le
  have hAne : A.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [prodMass_def, h] at hApos
  have hhull : convexHull ℝ (valVec v '' (A : Set (J → Ω))) ⊆ Ct ∩ {q | G q ≤ a} := by
    refine convexHull_min ?_ (hCt.inter (hG a))
    rintro _ ⟨y, hy, rfl⟩
    simp only [hA, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy
    exact hy
  have hne : (convexHull ℝ (valVec v '' (A : Set (J → Ω)))).Nonempty :=
    (convexHull_nonempty_iff (𝕜 := ℝ)).2 ((Set.Nonempty.image _ (by exact_mod_cast hAne)))
  have hsep : ∀ y ∈ B, (b - a) / L ≤
      Metric.infDist (valVec v y) (convexHull ℝ (valVec v '' (A : Set (J → Ω)))) := by
    intro y hy
    simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine (Metric.le_infDist hne).2 fun q hq => ?_
    obtain ⟨hqC, hqG⟩ := hhull hq
    have h1 := hlip _ hy.1 q hqC
    rw [dist_eq_norm, div_le_iff₀ hL]
    simp only [Set.mem_ofPred_eq] at hqG
    nlinarith
  have := prodMass_mul_prodMass_le _ hp0 hp1 v hD (div_nonneg (sub_nonneg.2 hab) hL.le) hv hApos
    hsep
  refine this.trans_eq ?_
  congr 2
  field_simp

end Pair

section Median

variable {v : J → Ω → ℝ} {D : ℝ}

omit [Fintype J] [Fintype Ω] [DecidableEq J] [DecidableEq Ω] [∀ j, IsProbabilityMeasure (ν j)] in
/-- Every set of a finite product of finite measurable spaces with measurable singletons is
measurable. -/
theorem measurableSet_pi_of_finite [Finite J] [Finite Ω] (S : Set (J → Ω)) : MeasurableSet S :=
  (Set.toFinite S).measurableSet

omit [DecidableEq J] [DecidableEq Ω] [Fintype Ω] in
/-- **Concentration around a median of a convex-sublevel Lipschitz function of independent
coordinates** (Talagrand, *A new look at independence*, Theorem 6.8, in the form used for
Lemma 4.4.5 of *Spin Glasses*). Let `G : ℝ^J → ℝ` have convex sublevel sets and be
`L`-Lipschitz (in the one-sided form `G q - G q' ≤ L ‖q - q'‖`) on a convex set `Ct`. If
`valVec v x ∈ Ct` with probability `c > 0` under the product measure, then `G ∘ valVec v` has a
median `m` such that, for every `u ≥ 0`,
`P (u ≤ |G (valVec v x) - m|) ≤ (1 - c) + (4 / c) exp (-u² / (4 D² L²))`. -/
theorem exists_median_measureReal_abs_sub_ge_le [Finite Ω] (hD : 0 < D)
    (hv : ∀ j a b, |v j a - v j b| ≤ D)
    {Ct : Set (EuclideanSpace ℝ J)} (hCt : Convex ℝ Ct) {G : EuclideanSpace ℝ J → ℝ}
    (hG : ∀ a, Convex ℝ {q | G q ≤ a}) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ q ∈ Ct, ∀ q' ∈ Ct, G q - G q' ≤ L * ‖q - q'‖)
    (hc : 0 < (Measure.pi ν).real {x | valVec v x ∈ Ct}) :
    ∃ m : ℝ, ∀ u : ℝ, 0 ≤ u →
      (Measure.pi ν).real {x | u ≤ |G (valVec v x) - m|} ≤
        (1 - (Measure.pi ν).real {x | valVec v x ∈ Ct}) +
          4 / (Measure.pi ν).real {x | valVec v x ∈ Ct} *
            Real.exp (-(u ^ 2 / (4 * D ^ 2 * L ^ 2))) := by
  classical
  have := Fintype.ofFinite Ω
  set P := Measure.pi ν with hP
  set C : Set (J → Ω) := {x | valVec v x ∈ Ct} with hC
  set c := P.real C with hcdef
  have hCm : MeasurableSet C := measurableSet_pi_of_finite C
  have hPC0 : P C ≠ 0 := fun h => hc.ne' (by simp [hcdef, measureReal_def, h])
  have : IsProbabilityMeasure (ProbabilityTheory.cond P C) :=
    ProbabilityTheory.cond_isProbabilityMeasure hPC0
  obtain ⟨m, hlo, hhi⟩ := ProbabilityTheory.exists_median (ProbabilityTheory.cond P C)
    (f := fun x => G (valVec v x)) (measurable_of_countable _)
  have hcond : ∀ t : Set (J → Ω), (ProbabilityTheory.cond P C).real t = c⁻¹ * P.real (C ∩ t) := by
    intro t
    rw [measureReal_def, ProbabilityTheory.cond_apply hCm, ENNReal.toReal_mul,
      ENNReal.toReal_inv]
    rfl
  rw [hcond] at hlo hhi
  have hlo' : c / 2 ≤ P.real {x | valVec v x ∈ Ct ∧ G (valVec v x) ≤ m} := by
    change c / 2 ≤ P.real (C ∩ {ω | G (valVec v ω) ≤ m})
    have : c * (1 / 2) ≤ c * (c⁻¹ * P.real (C ∩ {ω | G (valVec v ω) ≤ m})) :=
      mul_le_mul_of_nonneg_left hlo hc.le
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this
    linarith
  have hhi' : c / 2 ≤ P.real {x | valVec v x ∈ Ct ∧ m ≤ G (valVec v x)} := by
    change c / 2 ≤ P.real (C ∩ {ω | m ≤ G (valVec v ω)})
    have : c * (1 / 2) ≤ c * (c⁻¹ * P.real (C ∩ {ω | m ≤ G (valVec v ω)})) :=
      mul_le_mul_of_nonneg_left hhi hc.le
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this
    linarith
  refine ⟨m, fun u hu => ?_⟩
  set E := Real.exp (-(u ^ 2 / (4 * D ^ 2 * L ^ 2))) with hE
  have hup := measureReal_mul_measureReal_le ν v hD hv hCt hG hL hlip (a := m) (b := m + u)
    (by linarith)
  have hlow := measureReal_mul_measureReal_le ν v hD hv hCt hG hL hlip (a := m - u) (b := m)
    (by linarith)
  rw [show m + u - m = u by ring] at hup
  rw [show m - (m - u) = u by ring] at hlow
  set Up := {x | valVec v x ∈ Ct ∧ m + u ≤ G (valVec v x)} with hUp
  set Lo := {x | valVec v x ∈ Ct ∧ G (valVec v x) ≤ m - u} with hLo
  have hUp' : P.real Up ≤ 2 / c * E := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith [measureReal_nonneg (μ := P) (s := Up)]
  have hLo' : P.real Lo ≤ 2 / c * E := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith [measureReal_nonneg (μ := P) (s := Lo)]
  have hsub : {x | u ≤ |G (valVec v x) - m|} ⊆ Cᶜ ∪ (Up ∪ Lo) := by
    intro x hx
    by_cases hxC : x ∈ C
    · right
      have hx' : u ≤ |G (valVec v x) - m| := hx
      rcases le_abs'.1 hx' with h | h
      · right; exact ⟨hxC, by linarith⟩
      · left; exact ⟨hxC, by linarith⟩
    · left; exact hxC
  calc P.real {x | u ≤ |G (valVec v x) - m|}
      ≤ P.real (Cᶜ ∪ (Up ∪ Lo)) := measureReal_mono hsub
    _ ≤ P.real Cᶜ + P.real (Up ∪ Lo) := measureReal_union_le _ _
    _ ≤ P.real Cᶜ + (P.real Up + P.real Lo) := by
        gcongr; exact measureReal_union_le _ _
    _ ≤ (1 - c) + (2 / c * E + 2 / c * E) := by
        rw [probReal_compl_eq_one_sub hCm]; gcongr
    _ = (1 - c) + 4 / c * E := by ring

end Median

end SpinGlasses

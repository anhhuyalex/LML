/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Concentration.Talagrand -- shake: keep
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Median
import Mathlib.Probability.HasLaw

/-!
# Concentration around a median for functions that are quasiconvex and Lipschitz on a set

This is the concentration principle behind Lemma 4.4.5 of Talagrand, *Spin Glasses*, who refers to
Section 6 of *A new look at independence* (Ann. Probab. 24, 1996). Let `X j`, `j ∈ J`, be
independent real random variables, each almost surely in an interval of length at most `w`. Let
`G : ℝ^J → ℝ` be quasiconvex and `L`-Lipschitz on a set `C`, with `P (X ∈ C) = c > 0`. Then there is
a number `m`, a median of `G (X)` given `X ∈ C`, such that
`P (u ≤ |G (X) - m|) ≤ (1 - c) + (4 / c) * exp (-u² / (4 w² L²))`.

The proof applies Tau Ceti's exponential bound for the distance to a convex set
(`TauCeti.Probability.measureReal_mul_integral_exp_infDist_sq_div_four_le`, for intervals of length
at most one) to the sublevel sets of `G` in `C`. Tau Ceti's own median inequality is the case where
`C` is the whole space.

## Main results

* `ProbabilityTheory.iIndepFun.measureReal_mul_integral_exp_infDist_sq_le`: the exponential bound
  for the distance to a convex set, for intervals of length at most `w`.
* `ProbabilityTheory.iIndepFun.measureReal_mul_measureReal_le_of_quasiconvexOn`: the two-set form
  `P (X ∈ C, G (X) ≤ a) P (X ∈ C, b ≤ G (X)) ≤ exp (-(b - a)² / (4 w² L²))`.
* `ProbabilityTheory.iIndepFun.measureReal_median_tails_of_quasiconvexOn` and
  `ProbabilityTheory.iIndepFun.measureReal_median_tails_le_two_mul_of_quasiconvexOn`: both tails
  about a median of `G (X)`.
* `ProbabilityTheory.iIndepFun.exists_median_measureReal_abs_sub_ge_le`: the concentration around a
  median.
* `ProbabilityTheory.iIndepFun.exists_median_measureReal_abs_sub_ge_le_of_units`: the case of
  independent signs.
-/

public section

open MeasureTheory Metric Set
open scoped NNReal Pointwise

namespace ProbabilityTheory.iIndepFun

variable {J Ω : Type*} [Fintype J] [MeasurableSpace Ω] {P : Measure Ω} {X : J → Ω → ℝ}
  {l r : J → ℝ} {w : ℝ}

/-- **Talagrand's exponential bound for the distance to a convex set.** Let the `X j` be
independent, each almost surely in an interval of length at most `w`, and let `A` be convex. Then
`P (X ∈ A) * E exp (dist (X, A)² / (4 w²)) ≤ 1`. -/
theorem measureReal_mul_integral_exp_infDist_sq_le (hi : iIndepFun X P)
    (hX : ∀ j, AEMeasurable (X j) P) (hw : 0 < w) (hwidth : ∀ j, r j - l j ≤ w)
    (hbox : ∀ j, ∀ᵐ ω ∂P, X j ω ∈ Icc (l j) (r j)) {A : Set (EuclideanSpace ℝ J)}
    (hA : Convex ℝ A) :
    P.real {ω | WithLp.toLp 2 (fun j => X j ω) ∈ A} *
      ∫ ω, Real.exp (infDist (WithLp.toLp 2 fun j => X j ω) A ^ 2 / (4 * w ^ 2)) ∂P ≤ 1 := by
  have := hi.isProbabilityMeasure
  have hY (j : J) : AEMeasurable (fun ω => w⁻¹ * X j ω) P := (hX j).const_mul _
  have hP (j : J) : IsProbabilityMeasure (P.map fun ω => w⁻¹ * X j ω) :=
    (Measure.isProbabilityMeasure_map_iff (hY j)).2 inferInstance
  have hlaw : HasLaw (fun ω j => w⁻¹ * X j ω) (Measure.pi fun j => P.map fun ω => w⁻¹ * X j ω) P :=
    (hi.comp (fun _ x => w⁻¹ * x) fun _ => measurable_const_mul _).hasLaw_pi
      fun j => hasLaw_map (hY j)
  have key := TauCeti.Probability.measureReal_mul_integral_exp_infDist_sq_div_four_le
    (μ := fun j => P.map fun ω => w⁻¹ * X j ω) (a := fun j => w⁻¹ * l j) (b := fun j => w⁻¹ * r j)
    (fun j => by rw [← mul_sub, inv_mul_le_iff₀ hw, mul_one]; exact hwidth j)
    (fun j => (ae_map_iff (hY j) measurableSet_Icc).2 <| by
      filter_upwards [hbox j] with ω hω
      exact ⟨mul_le_mul_of_nonneg_left hω.1 (by positivity),
        mul_le_mul_of_nonneg_left hω.2 (by positivity)⟩)
    (hA.smul w⁻¹)
  have hscale (ω : Ω) : (WithLp.toLp 2 fun j => w⁻¹ * X j ω : EuclideanSpace ℝ J) =
      w⁻¹ • WithLp.toLp 2 fun j => X j ω := rfl
  have hcont : Continuous fun x : J → ℝ =>
      Real.exp (infDist (WithLp.toLp 2 x : EuclideanSpace ℝ J) (w⁻¹ • A) ^ 2 / 4) := by
    have := PiLp.continuous_toLp 2 fun _ : J => ℝ
    fun_prop
  rw [← hlaw.integral_comp hcont.aestronglyMeasurable] at key
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun ω => (Real.exp_pos _).le))
    (le_of_eq_of_le (congrArg _ (integral_congr_ae (.of_forall fun ω => ?_))) key)
  · rw [← hlaw.map_eq]
    refine (measureReal_mono fun ω hω => ?_).trans
      (ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_map_apply hlaw.aemeasurable _))
    exact smul_mem_smul_set (a := w⁻¹) (s := A) hω
  · simp only [Function.comp_apply, hscale, infDist_smul₀, norm_inv, Real.norm_of_nonneg hw.le]
    congr 1
    field_simp

/-- **Product of the masses of a low sublevel set and a distant high set.** Let the `X j` be
independent, each almost surely in an interval of length at most `w`, and let `G` be quasiconvex
and `L`-Lipschitz on `C`. For `a ≤ b`,
`P (X ∈ C, G (X) ≤ a) * P (X ∈ C, b ≤ G (X)) ≤ exp (-(b - a)² / (4 w² L²))`. -/
theorem measureReal_mul_measureReal_le_of_quasiconvexOn (hi : iIndepFun X P)
    (hX : ∀ j, AEMeasurable (X j) P) (hw : 0 < w) (hwidth : ∀ j, r j - l j ≤ w)
    (hbox : ∀ j, ∀ᵐ ω ∂P, X j ω ∈ Icc (l j) (r j)) {C : Set (EuclideanSpace ℝ J)}
    {G : EuclideanSpace ℝ J → ℝ} (hG : QuasiconvexOn ℝ C G) {L : ℝ≥0}
    (hL : LipschitzOnWith L G C) {a b : ℝ} (hab : a ≤ b) :
    P.real {ω | WithLp.toLp 2 (fun j => X j ω) ∈ C ∧ G (WithLp.toLp 2 fun j => X j ω) ≤ a} *
        P.real {ω | WithLp.toLp 2 (fun j => X j ω) ∈ C ∧ b ≤ G (WithLp.toLp 2 fun j => X j ω)} ≤
      Real.exp (-((b - a) ^ 2 / (4 * w ^ 2 * L ^ 2))) := by
  have := hi.isProbabilityMeasure
  rcases eq_or_ne L 0 with rfl | hL0
  · simpa using (mul_le_of_le_one_right measureReal_nonneg measureReal_le_one).trans
      measureReal_le_one
  have hLpos : (0 : ℝ) < L := by positivity
  set Z : Ω → EuclideanSpace ℝ J := fun ω => WithLp.toLp 2 fun j => X j ω
  set A : Set (EuclideanSpace ℝ J) := {x | x ∈ C ∧ G x ≤ a}
  set B : Set Ω := {ω | Z ω ∈ C ∧ b ≤ G (Z ω)}
  change P.real (Z ⁻¹' A) * P.real B ≤ _
  rcases A.eq_empty_or_nonempty with hA | hA
  · simp [hA, Real.exp_nonneg]
  set e : ℝ := (b - a) ^ 2 / (4 * w ^ 2 * L ^ 2)
  have key := hi.measureReal_mul_integral_exp_infDist_sq_le hX hw hwidth hbox (hG a)
  have hZ : AEMeasurable Z P :=
    (WithLp.measurable_toLp 2 _).comp_aemeasurable (aemeasurable_pi_iff.2 hX)
  have hint : Integrable (fun ω => Real.exp (infDist (Z ω) A ^ 2 / (4 * w ^ 2))) P := by
    have hcont : Continuous fun x => Real.exp (infDist x A ^ 2 / (4 * w ^ 2)) := by fun_prop
    obtain ⟨K, hK⟩ := (isCompact_univ_pi fun j =>
      isCompact_Icc (a := l j) (b := r j)).exists_bound_of_continuousOn
        (hcont.comp (PiLp.continuous_toLp 2 fun _ : J => ℝ)).continuousOn
    refine .of_bound (hcont.measurable.comp_aemeasurable hZ).aestronglyMeasurable K ?_
    filter_upwards [ae_all_iff.2 hbox] with ω hω using hK _ fun j _ => hω j
  have hmarkov : Real.exp e * P.real B ≤
      ∫ ω, Real.exp (infDist (Z ω) A ^ 2 / (4 * w ^ 2)) ∂P := by
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω => ?_)
      (Real.exp_pos _).le) (mul_meas_ge_le_integral_of_nonneg
        (.of_forall fun _ => (Real.exp_pos _).le) hint (Real.exp e))
    have hd : (b - a) / L ≤ infDist (Z ω) A := (le_infDist hA).2 fun y hy => by
      rw [div_le_iff₀' hLpos]
      have h := hL.dist_le_mul _ hω.1 _ hy.1
      rw [Real.dist_eq] at h
      linarith [le_abs_self (G (Z ω) - G y), hω.2, hy.2]
    refine Real.exp_le_exp.2 ?_
    calc e = ((b - a) / L) ^ 2 / (4 * w ^ 2) := by simp only [e]; field_simp
      _ ≤ _ := by have := div_nonneg (sub_nonneg.2 hab) hLpos.le; gcongr
  have h : P.real (Z ⁻¹' A) * (Real.exp e * P.real B) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hmarkov measureReal_nonneg).trans key
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  linarith

/-- **Concentration around a median of a function that is quasiconvex and Lipschitz on a set**
(the principle behind Lemma 4.4.5 of Talagrand, *Spin Glasses*). Let the `X j` be independent, each
almost surely in an interval of length at most `w`, and let `G` be quasiconvex and `L`-Lipschitz on
`C`. Let `c = P (X ∈ C)`. There is a number `m`, a median of `G (X)` given `X ∈ C`, such that for
every `u ≥ 0` `P (u ≤ |G (X) - m|) ≤ (1 - c) + (4 / c) exp (-u² / (4 w² L²))`. For `c = 0` the
right-hand side is `1` in Lean. -/
theorem exists_median_measureReal_abs_sub_ge_le (hi : iIndepFun X P)
    (hX : ∀ j, AEMeasurable (X j) P) (hw : 0 < w) (hwidth : ∀ j, r j - l j ≤ w)
    (hbox : ∀ j, ∀ᵐ ω ∂P, X j ω ∈ Icc (l j) (r j)) {C : Set (EuclideanSpace ℝ J)}
    (hCm : NullMeasurableSet {ω | WithLp.toLp 2 (fun j => X j ω) ∈ C} P)
    {G : EuclideanSpace ℝ J → ℝ} (hG : QuasiconvexOn ℝ C G) {L : ℝ≥0}
    (hL : LipschitzOnWith L G C) :
    ∃ m : ℝ, ∀ u : ℝ, 0 ≤ u →
      P.real {ω | u ≤ |G (WithLp.toLp 2 fun j => X j ω) - m|} ≤
        (1 - P.real {ω | WithLp.toLp 2 (fun j => X j ω) ∈ C}) +
          4 / P.real {ω | WithLp.toLp 2 (fun j => X j ω) ∈ C} *
            Real.exp (-(u ^ 2 / (4 * w ^ 2 * L ^ 2))) := by
  have := hi.isProbabilityMeasure
  have htwo {a b : ℝ} (hab : a ≤ b) :=
    hi.measureReal_mul_measureReal_le_of_quasiconvexOn hX hw hwidth hbox hG hL hab
  set Z : Ω → EuclideanSpace ℝ J := fun ω => WithLp.toLp 2 fun j => X j ω
  have hZ : AEMeasurable Z P :=
    (WithLp.measurable_toLp 2 _).comp_aemeasurable (aemeasurable_pi_iff.2 hX)
  set S : Set Ω := {ω | Z ω ∈ C}
  set c := P.real S
  rcases (measureReal_nonneg : 0 ≤ c).eq_or_lt with hc | hc
  · exact ⟨0, fun u _ => measureReal_le_one.trans_eq (by simp [show c = 0 from hc.symm])⟩
  -- a median of `G (X)` for the restriction of `P` to `X ∈ C`, where `G` is Lipschitz
  obtain ⟨m, hlo, hhi⟩ := exists_median (P.restrict S) (f := fun ω => G (Z ω)) <| by
    obtain ⟨g, hg, hgG⟩ := hL.extend_real
    refine (hg.continuous.measurable.comp_aemeasurable hZ).restrict.congr ?_
    filter_upwards [ae_restrict_mem₀ hCm] with ω hω using (hgG hω).symm
  have hrestrict (t : Set Ω) : (P.restrict S).real t = P.real (S ∩ t) := by
    rw [measureReal_def, Measure.restrict_apply₀' hCm, inter_comm, measureReal_def]
  rw [hrestrict, hrestrict, inter_univ] at hlo hhi
  replace hlo : c / 2 ≤ P.real {ω | Z ω ∈ C ∧ G (Z ω) ≤ m} := hlo
  replace hhi : c / 2 ≤ P.real {ω | Z ω ∈ C ∧ m ≤ G (Z ω)} := hhi
  refine ⟨m, fun u hu => ?_⟩
  have hup := htwo (show m ≤ m + u by linarith)
  have hlow := htwo (show m - u ≤ m by linarith)
  rw [add_sub_cancel_left] at hup
  rw [sub_sub_cancel] at hlow
  set U := {ω | Z ω ∈ C ∧ m + u ≤ G (Z ω)}
  set D := {ω | Z ω ∈ C ∧ G (Z ω) ≤ m - u}
  set E := Real.exp (-(u ^ 2 / (4 * w ^ 2 * L ^ 2)))
  have hU : P.real U ≤ 2 / c * E := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith [mul_le_mul_of_nonneg_right hlo (measureReal_nonneg (μ := P) (s := U))]
  have hD : P.real D ≤ 2 / c * E := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith [mul_le_mul_of_nonneg_left hhi (measureReal_nonneg (μ := P) (s := D))]
  have hsub : {ω | u ≤ |G (Z ω) - m|} ⊆ Sᶜ ∪ (U ∪ D) := fun ω (hω : u ≤ |G (Z ω) - m|) => by
    by_cases hS : ω ∈ S
    · rcases le_abs'.1 hω with h | h
      · exact .inr (.inr ⟨hS, by linarith⟩)
      · exact .inr (.inl ⟨hS, by linarith⟩)
    · exact .inl hS
  calc P.real {ω | u ≤ |G (Z ω) - m|} ≤ P.real Sᶜ + (P.real U + P.real D) :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _ |>.trans
          (by gcongr; exact measureReal_union_le _ _))
    _ ≤ (1 - c) + (2 / c * E + 2 / c * E) := by
        rw [probReal_compl_eq_one_sub₀ hCm]; gcongr
    _ = (1 - c) + 4 / c * E := by ring

/-- An event `D` has at most the probability of `D ∩ A` plus that of the complement of `A`. -/
private theorem measureReal_le_compl_add_inter [IsFiniteMeasure P] (A D : Set Ω) :
    P.real D ≤ P.real Aᶜ + P.real (A ∩ D) := by
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
  exact (em (ω ∈ A)).symm.imp id fun h ↦ ⟨h, hω⟩

/-- **Both tails about a median of a function that is quasiconvex and Lipschitz on a set.** Let the
`X j` be independent, each almost surely in an interval of length at most `w`, let `G` be
quasiconvex and `L`-Lipschitz on `C`, and let `p = P (X ∉ C) < 1 / 2`. For a median `m` of `G (X)`
and `t > 0`, the probabilities of `G (X) ≥ m + t` and of `G (X) ≤ m - t` are at most
`p + exp (-t² / (4 w² L²)) / (1 / 2 - p)`. -/
theorem measureReal_median_tails_of_quasiconvexOn (hi : iIndepFun X P)
    (hX : ∀ j, AEMeasurable (X j) P) (hw : 0 < w) (hwidth : ∀ j, r j - l j ≤ w)
    (hbox : ∀ j, ∀ᵐ ω ∂P, X j ω ∈ Icc (l j) (r j)) {C : Set (EuclideanSpace ℝ J)}
    {G : EuclideanSpace ℝ J → ℝ} (hG : QuasiconvexOn ℝ C G) {L : ℝ≥0}
    (hL : LipschitzOnWith L G C)
    (hp : P.real {ω | WithLp.toLp 2 (fun j => X j ω) ∉ C} < 1 / 2) {m : ℝ}
    (hlo : 1 / 2 ≤ P.real {ω | G (WithLp.toLp 2 fun j => X j ω) ≤ m})
    (hhi : 1 / 2 ≤ P.real {ω | m ≤ G (WithLp.toLp 2 fun j => X j ω)}) {t : ℝ} (ht : 0 < t) :
    P.real {ω | m + t ≤ G (WithLp.toLp 2 fun j => X j ω)} ≤
        P.real {ω | WithLp.toLp 2 (fun j => X j ω) ∉ C} +
          (1 / 2 - P.real {ω | WithLp.toLp 2 (fun j => X j ω) ∉ C})⁻¹ *
            Real.exp (-(t ^ 2 / (4 * w ^ 2 * L ^ 2))) ∧
      P.real {ω | G (WithLp.toLp 2 fun j => X j ω) ≤ m - t} ≤
        P.real {ω | WithLp.toLp 2 (fun j => X j ω) ∉ C} +
          (1 / 2 - P.real {ω | WithLp.toLp 2 (fun j => X j ω) ∉ C})⁻¹ *
            Real.exp (-(t ^ 2 / (4 * w ^ 2 * L ^ 2))) := by
  have := hi.isProbabilityMeasure
  set p := P.real {ω | WithLp.toLp 2 (fun j => X j ω) ∉ C}
  have hsplit (D : Set Ω) :
      P.real D ≤ p + P.real ({ω | WithLp.toLp 2 (fun j => X j ω) ∈ C} ∩ D) :=
    measureReal_le_compl_add_inter {ω | WithLp.toLp 2 (fun j => X j ω) ∈ C} D
  have hp' : 0 < 1 / 2 - p := by linarith
  have hlo' : 1 / 2 - p ≤ P.real {ω | WithLp.toLp 2 (fun j => X j ω) ∈ C ∧
      G (WithLp.toLp 2 fun j => X j ω) ≤ m} := sub_le_iff_le_add'.2 (hlo.trans (hsplit _))
  have hhi' : 1 / 2 - p ≤ P.real {ω | WithLp.toLp 2 (fun j => X j ω) ∈ C ∧
      m ≤ G (WithLp.toLp 2 fun j => X j ω)} := sub_le_iff_le_add'.2 (hhi.trans (hsplit _))
  have h1 := hi.measureReal_mul_measureReal_le_of_quasiconvexOn hX hw hwidth hbox hG hL
    (show m ≤ m + t by linarith)
  have h2 := hi.measureReal_mul_measureReal_le_of_quasiconvexOn hX hw hwidth hbox hG hL
    (show m - t ≤ m by linarith)
  rw [add_sub_cancel_left] at h1
  rw [sub_sub_cancel] at h2
  refine ⟨(hsplit _).trans (add_le_add_right ?_ p), (hsplit _).trans (add_le_add_right ?_ p)⟩
  · rw [← div_eq_inv_mul, le_div_iff₀' hp']
    exact (mul_le_mul_of_nonneg_right hlo' measureReal_nonneg).trans h1
  · rw [← div_eq_inv_mul, le_div_iff₀ hp']
    exact (mul_le_mul_of_nonneg_left hhi' measureReal_nonneg).trans h2

/-- **Both tails about a median, without a small denominator.** In the situation of
`ProbabilityTheory.iIndepFun.measureReal_median_tails_of_quasiconvexOn` both probabilities are at
most `2 p + 2 exp (-t² / (4 w² L²))` if `G (X)` is measurable, and `p` may be any number. -/
theorem measureReal_median_tails_le_two_mul_of_quasiconvexOn (hi : iIndepFun X P)
    (hX : ∀ j, AEMeasurable (X j) P) (hw : 0 < w) (hwidth : ∀ j, r j - l j ≤ w)
    (hbox : ∀ j, ∀ᵐ ω ∂P, X j ω ∈ Icc (l j) (r j)) {C : Set (EuclideanSpace ℝ J)}
    {G : EuclideanSpace ℝ J → ℝ} (hG : QuasiconvexOn ℝ C G) {L : ℝ≥0}
    (hL : LipschitzOnWith L G C)
    (hGm : AEMeasurable (fun ω ↦ G (WithLp.toLp 2 fun j => X j ω)) P) {m : ℝ}
    (hlo : 1 / 2 ≤ P.real {ω | G (WithLp.toLp 2 fun j => X j ω) ≤ m})
    (hhi : 1 / 2 ≤ P.real {ω | m ≤ G (WithLp.toLp 2 fun j => X j ω)}) {t : ℝ} (ht : 0 < t) :
    P.real {ω | m + t ≤ G (WithLp.toLp 2 fun j => X j ω)} ≤
        2 * P.real {ω | WithLp.toLp 2 (fun j => X j ω) ∉ C} +
          2 * Real.exp (-(t ^ 2 / (4 * w ^ 2 * L ^ 2))) ∧
      P.real {ω | G (WithLp.toLp 2 fun j => X j ω) ≤ m - t} ≤
        2 * P.real {ω | WithLp.toLp 2 (fun j => X j ω) ∉ C} +
          2 * Real.exp (-(t ^ 2 / (4 * w ^ 2 * L ^ 2))) := by
  have := hi.isProbabilityMeasure
  set p := P.real {ω | WithLp.toLp 2 (fun j => X j ω) ∉ C}
  have hsplit (D : Set Ω) :
      P.real D ≤ p + P.real ({ω | WithLp.toLp 2 (fun j => X j ω) ∈ C} ∩ D) :=
    measureReal_le_compl_add_inter {ω | WithLp.toLp 2 (fun j => X j ω) ∈ C} D
  -- If `A` and `B` are disjoint and `P B ≥ 1 / 2`, then `P A ≤ 1 / 2`.
  have key {A B : Set Ω} {e : ℝ} (hA : NullMeasurableSet A P) (hAB : Disjoint A B)
      (hB : 1 / 2 ≤ P.real B)
      (h : P.real ({ω | WithLp.toLp 2 (fun j => X j ω) ∈ C} ∩ A) *
        P.real ({ω | WithLp.toLp 2 (fun j => X j ω) ∈ C} ∩ B) ≤ e) : P.real A ≤ 2 * p + 2 * e := by
    have h1 : P.real A + P.real B ≤ 1 := by
      rw [← measureReal_union₀' hA hAB.aedisjoint]
      exact measureReal_le_one
    have h2 : P.real ({ω | WithLp.toLp 2 (fun j => X j ω) ∈ C} ∩ A) ≤ P.real A :=
      measureReal_mono inter_subset_right
    have h3 := hsplit A
    have h4 := hsplit B
    have hp : 0 ≤ p := measureReal_nonneg
    have h5 : 0 ≤ P.real ({ω | WithLp.toLp 2 (fun j => X j ω) ∈ C} ∩ A) := measureReal_nonneg
    nlinarith only [h, h1, h2, h3, h4, hp, h5, hB]
  constructor
  · refine key (nullMeasurableSet_le aemeasurable_const hGm)
      (disjoint_left.2 fun ω h1 h2 ↦ ?_) hlo ?_
    · simp only [mem_ofPred_eq] at h1 h2
      linarith
    · have h := hi.measureReal_mul_measureReal_le_of_quasiconvexOn hX hw hwidth hbox hG hL
        (show m ≤ m + t by linarith)
      rwa [add_sub_cancel_left, mul_comm] at h
  · refine key (nullMeasurableSet_le hGm aemeasurable_const)
      (disjoint_left.2 fun ω h1 h2 ↦ ?_) hhi ?_
    · simp only [mem_ofPred_eq] at h1 h2
      linarith
    · have h := hi.measureReal_mul_measureReal_le_of_quasiconvexOn hX hw hwidth hbox hG hL
        (show m - t ≤ m by linarith)
      rwa [sub_sub_cancel] at h

/-- **Concentration around a median for independent signs.** The case of
`ProbabilityTheory.iIndepFun.exists_median_measureReal_abs_sub_ge_le` where the coordinates are
independent signs with any laws. The interval length is `w = 2`. -/
theorem exists_median_measureReal_abs_sub_ge_le_of_units {ζ : J → Ω → ℤˣ} (hi : iIndepFun ζ P)
    (hζ : ∀ j, AEMeasurable (ζ j) P) {C : Set (EuclideanSpace ℝ J)} {G : EuclideanSpace ℝ J → ℝ}
    (hG : QuasiconvexOn ℝ C G) {L : ℝ≥0} (hL : LipschitzOnWith L G C) :
    ∃ m : ℝ, ∀ u : ℝ, 0 ≤ u →
      P.real {ω | u ≤ |G (WithLp.toLp 2 fun j => ((ζ j ω : ℤ) : ℝ)) - m|} ≤
        (1 - P.real {ω | WithLp.toLp 2 (fun j => ((ζ j ω : ℤ) : ℝ)) ∈ C}) +
          4 / P.real {ω | WithLp.toLp 2 (fun j => ((ζ j ω : ℤ) : ℝ)) ∈ C} *
            Real.exp (-(u ^ 2 / (16 * L ^ 2))) := by
  have hm : Measurable fun ε : ℤˣ => ((ε : ℤ) : ℝ) := .of_discrete
  have hC : NullMeasurableSet {ω | WithLp.toLp 2 (fun j => ((ζ j ω : ℤ) : ℝ)) ∈ C} P :=
    (aemeasurable_pi_iff.2 hζ).nullMeasurableSet_preimage
      (s := {x : J → ℤˣ | WithLp.toLp 2 (fun j => ((x j : ℤ) : ℝ)) ∈ C}) .of_discrete
  obtain ⟨m, h⟩ := (hi.comp _ fun _ => hm).exists_median_measureReal_abs_sub_ge_le
    (fun j => hm.comp_aemeasurable (hζ j)) two_pos (l := fun _ => -1) (r := fun _ => 1)
    (fun _ => by norm_num)
    (fun j => .of_forall fun ω => by rcases Int.units_eq_one_or (ζ j ω) with h | h <;> simp [h])
    hC hG hL
  exact ⟨m, fun u hu => (h u hu).trans_eq (by norm_num [Function.comp_def])⟩

end ProbabilityTheory.iIndepFun

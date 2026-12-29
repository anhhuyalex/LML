/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiMixture
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConvexityInLaw
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MinimizerBelowOne
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathWeights
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.VariationalFormula
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.MonotoneLawConvergence

/-!
# Uniqueness of the minimizer of a functional of monotone paths

The variational value of the Ising perceptron is the infimum of `V(p) + S(p)` over the monotone
paths `p : (0, 1) → [0, 1]`. The entropy `S` is convex in the law of `p`. If `V` is strictly convex
in the law of `p`, then two minimizers have the same law. Monotone paths with the same law are equal
almost everywhere, so the minimizer is unique.

The argument uses only the strict convexity at midpoints. So it is stated for every functional `V`
with this property.

If `V` is Lipschitz in `L¹`, then all minimizers stay below some `v < 1`, because the slope of the
entropy is not bounded at paths with values near `1`. So the strict convexity is needed only on the
paths below `v`. If `V` is only convex, but every minimizer is constant, then the minimizer is
unique too: the average of two different laws would be the law of a minimizer that is not constant.

The file `ActivationMinimizerUniqueness.lean` applies this to the perceptron.

## Main results

* `SpinGlasses.ae_eq_of_add_isingEntropy_le_of_forall_map_eq`,
  `SpinGlasses.ae_eq_of_add_isingEntropy_le`: two minimizers are equal almost everywhere.
* `SpinGlasses.ae_eq_of_add_isingEntropy_le_of_forall_lt_one`: strict convexity on the paths below
  every `v < 1` is enough.
* `SpinGlasses.ae_eq_of_forall_ae_eq_const`: if `V` is convex and all minimizers are constant, then
  two minimizers are equal almost everywhere.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set

namespace SpinGlasses

open scoped PathLaw

variable {T P : ℝ} {V : (ℝ → ℝ) → ℝ}

/-- Every convex combination of the laws of two monotone paths is the law of a monotone path. -/
theorem IsMonotonePath.exists_map_eq_add {p p' : ℝ → ℝ} (hp : IsMonotonePath T p)
    (hp' : IsMonotonePath T p') {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∃ q, IsMonotonePath T q ∧ 𝓛[q] = ENNReal.ofReal a • 𝓛[p] + ENNReal.ofReal b • 𝓛[p'] := by
  have := hp.isProbabilityMeasure_map
  have := hp'.isProbabilityMeasure_map
  have : IsProbabilityMeasure (ENNReal.ofReal a • 𝓛[p] + ENNReal.ofReal b • 𝓛[p']) :=
    isProbabilityMeasure_ofReal_smul_add ha hb hab
  obtain ⟨q, hq, hqT, h⟩ := exists_monotoneOn_map_restrict_Ioo_eq
    (ν := ENNReal.ofReal a • 𝓛[p] + ENNReal.ofReal b • 𝓛[p']) (a := 0) (b := T)
    (ae_add_measure_iff.2 ⟨Measure.ae_smul_measure hp.ae_map_mem_Icc _,
      Measure.ae_smul_measure hp'.ae_map_mem_Icc _⟩)
  exact ⟨q, ⟨hq, hqT⟩, h⟩

/-- **The entropy at the midpoint of two laws:** if `V + S` is at most `P` at two monotone paths `p`
and `p'`, and if the law of `q` is the average of their laws, then `S(q)` is at most `P` minus the
average of `V(p)` and `V(p')`. -/
private theorem isingEntropy_le_of_map_eq_half_add {q p p' : ℝ → ℝ} (hq : IsMonotonePath T q)
    (hp : IsMonotonePath T p) (hp' : IsMonotonePath T p')
    (hlaw : 𝓛[q] = ENNReal.ofReal (1 / 2) • 𝓛[p] + ENNReal.ofReal (1 / 2) • 𝓛[p'])
    (h : (V p : EReal) + isingEntropy p ≤ P) (h' : (V p' : EReal) + isingEntropy p' ≤ P) :
    isingEntropy q ≤ ((P - (1 / 2 * V p + 1 / 2 * V p') : ℝ) : EReal) := by
  have hS {p : ℝ → ℝ} (h : (V p : EReal) + isingEntropy p ≤ P) :
      isingEntropy p ≤ ((P - V p : ℝ) : EReal) := by
    rw [EReal.coe_sub]
    exact (EReal.le_sub_iff_add_le (by simp) (by simp)).2 (by rwa [add_comm])
  refine (isingEntropy_le_sum_of_map_eq (s := Finset.univ) (c := fun _ : Fin 2 => 1 / 2)
    (Q := ![p, p']) (b := ![P - V p, P - V p']) hq (fun _ _ => by norm_num)
    (fun i _ => by fin_cases i <;> assumption) (by rw [Fin.sum_univ_two]; exact hlaw)
    (fun i _ => by fin_cases i; exacts [hS h, hS h'])).trans_eq (congrArg _ ?_)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **Two minimizers are equal almost everywhere.** Let `V + S` be at most `P` at the monotone paths
`p` and `p'`. Let `q` be a monotone path whose law is the average of the two laws. If the laws are
different, assume that `V(q)` is below the average of `V(p)` and `V(p')`, and that `P` is at most
`V(q) + S(q)`. Then `p = p'` almost everywhere. The condition is only about `q`, so `V` can be a
functional with a meaning on a part of the paths only. -/
theorem ae_eq_of_add_isingEntropy_le_of_forall_map_eq {p p' : ℝ → ℝ}
    (hp : IsMonotonePath T p) (hp' : IsMonotonePath T p')
    (hV : ∀ q, IsMonotonePath T q →
      𝓛[q] = ENNReal.ofReal (1 / 2) • 𝓛[p] + ENNReal.ofReal (1 / 2) • 𝓛[p'] → 𝓛[p] ≠ 𝓛[p'] →
        V q < 1 / 2 * V p + 1 / 2 * V p' ∧ (P : EReal) ≤ (V q : EReal) + isingEntropy q)
    (h : (V p : EReal) + isingEntropy p ≤ P) (h' : (V p' : EReal) + isingEntropy p' ≤ P) :
    p =ᵐ[volume.restrict (Ioo 0 1)] p' := by
  refine ae_eq_of_monotoneOn_of_map_eq hp.aemeasurable hp'.aemeasurable
    (ae_restrict_mem measurableSet_Ioo) hp.monotoneOn hp'.monotoneOn (of_not_not fun hne => ?_)
  obtain ⟨q, hq, hlaw⟩ := hp.exists_map_eq_add hp' (a := 1 / 2) (b := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨h1, hP⟩ := hV q hq hlaw hne
  have h2 := hP.trans (add_le_add_right (isingEntropy_le_of_map_eq_half_add hq hp hp' hlaw h h') _)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h2
  linarith

/-- **Two minimizers are equal almost everywhere.** Let `V` be strictly convex at the midpoint of
two different laws of monotone paths, and let `P` be a lower bound of `V + S`. If `V + S` is at most
`P` at the monotone paths `p` and `p'`, then `p = p'` almost everywhere. -/
theorem ae_eq_of_add_isingEntropy_le
    (hV : ∀ q p p' : ℝ → ℝ, IsMonotonePath T q → IsMonotonePath T p → IsMonotonePath T p' →
      𝓛[q] = ENNReal.ofReal (1 / 2) • 𝓛[p] + ENNReal.ofReal (1 / 2) • 𝓛[p'] → 𝓛[p] ≠ 𝓛[p'] →
        V q < 1 / 2 * V p + 1 / 2 * V p')
    (hP : ∀ q, IsMonotonePath T q → (P : EReal) ≤ (V q : EReal) + isingEntropy q) {p p' : ℝ → ℝ}
    (hp : IsMonotonePath T p) (hp' : IsMonotonePath T p')
    (h : (V p : EReal) + isingEntropy p ≤ P) (h' : (V p' : EReal) + isingEntropy p' ≤ P) :
    p =ᵐ[volume.restrict (Ioo 0 1)] p' :=
  ae_eq_of_add_isingEntropy_le_of_forall_map_eq hp hp'
    (fun q hq hlaw hne => ⟨hV q p p' hq hp hp' hlaw hne, hP q hq⟩) h h'

/-- **Uniqueness from strict convexity below the end point.** Let `V` be Lipschitz in `L¹` on the
monotone paths with values in `[0, 1]`. For every `v < 1` let `V` be strictly convex at the midpoint
of two different laws of paths with values in `[0, v]`. Then two minimizers of `V + S` are equal
almost everywhere. The minimizers stay below some `v < 1` by
`SpinGlasses.exists_lt_one_forall_ae_le_of_isMinimizer`, so no condition is needed for `v = 1`. -/
theorem ae_eq_of_add_isingEntropy_le_of_forall_lt_one {C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ q q', IsMonotonePath 1 q → IsMonotonePath 1 q' →
      |V q' - V q| ≤ C * ∫ u in (0 : ℝ)..1, |q' u - q u|)
    (hV : ∀ v < 1, ∀ q p p' : ℝ → ℝ, IsMonotonePath v q → IsMonotonePath v p →
      IsMonotonePath v p' → 𝓛[q] = ENNReal.ofReal (1 / 2) • 𝓛[p] + ENNReal.ofReal (1 / 2) • 𝓛[p'] →
        𝓛[p] ≠ 𝓛[p'] → V q < 1 / 2 * V p + 1 / 2 * V p')
    (hP : ∀ q, IsMonotonePath 1 q → (P : EReal) ≤ (V q : EReal) + isingEntropy q) {p p' : ℝ → ℝ}
    (hp : IsMonotonePath 1 p) (hp' : IsMonotonePath 1 p')
    (h : (V p : EReal) + isingEntropy p ≤ P) (h' : (V p' : EReal) + isingEntropy p' ≤ P) :
    p =ᵐ[volume.restrict (Ioo 0 1)] p' := by
  obtain ⟨v, hv, hmin⟩ := exists_lt_one_forall_ae_le_of_isMinimizer hC
  -- a minimizer is equal to a path with values in `[0, v]`
  have key {p : ℝ → ℝ} (hp : IsMonotonePath 1 p) (h : (V p : EReal) + isingEntropy p ≤ P) :
      IsMonotonePath v (fun u => min (p u) v) ∧
        p =ᵐ[volume.restrict (Ioo 0 1)] (fun u => min (p u) v) ∧
        (V fun u => min (p u) v : EReal) + isingEntropy (fun u => min (p u) v) ≤ P := by
    have hae : p =ᵐ[volume.restrict (Ioo 0 1)] fun u => min (p u) v :=
      (hmin hlip hp fun q hq => h.trans (hP q hq)).mono fun u hu => (min_eq_left hu).symm
    have hm := hp.min_const hv.1
    have hVe : V (fun u => min (p u) v) = V p := by
      refine sub_eq_zero.1 (abs_nonpos_iff.1 ((hlip _ _ hp (hm.mono hv.2.le)).trans_eq
        (mul_eq_zero_of_right C ?_)))
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      exact integral_eq_zero_of_ae (hae.mono fun u hu => by simp [← hu])
    exact ⟨hm, hae, by rwa [hVe, ← isingEntropy_congr_ae hae]⟩
  obtain ⟨h1, h2, h3⟩ := key hp h
  obtain ⟨h1', h2', h3'⟩ := key hp' h'
  exact h2.trans ((ae_eq_of_add_isingEntropy_le (hV v hv.2)
    (fun q hq => hP q (hq.mono hv.2.le)) h1 h1' h3 h3').trans h2'.symm)

/-- **Uniqueness from constant minimizers.** Let `V` be convex at the midpoint of two laws of
monotone paths. If every minimizer of `V + S` is constant almost everywhere, then two minimizers are
equal almost everywhere: a path whose law is the average of the two laws is a minimizer too. -/
theorem ae_eq_of_forall_ae_eq_const
    (hV : ∀ q p p' : ℝ → ℝ, IsMonotonePath T q → IsMonotonePath T p → IsMonotonePath T p' →
      𝓛[q] = ENNReal.ofReal (1 / 2) • 𝓛[p] + ENNReal.ofReal (1 / 2) • 𝓛[p'] →
        V q ≤ 1 / 2 * V p + 1 / 2 * V p')
    (hconst : ∀ q, IsMonotonePath T q → (V q : EReal) + isingEntropy q ≤ P →
      ∃ c, ∀ᵐ u ∂volume.restrict (Ioo 0 1), q u = c) {p p' : ℝ → ℝ}
    (hp : IsMonotonePath T p) (hp' : IsMonotonePath T p')
    (h : (V p : EReal) + isingEntropy p ≤ P) (h' : (V p' : EReal) + isingEntropy p' ≤ P) :
    p =ᵐ[volume.restrict (Ioo 0 1)] p' := by
  obtain ⟨q, hq, hlaw⟩ := hp.exists_map_eq_add hp' (a := 1 / 2) (b := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨c, hc⟩ := hconst q hq <| (add_le_add_right
    (isingEntropy_le_of_map_eq_half_add hq hp hp' hlaw h h') _).trans <| by
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith [hV q p p' hq hp hp' hlaw]
  have hc' := (ae_map_iff hq.aemeasurable (measurableSet_singleton c)).2 hc
  rw [hlaw, ae_add_measure_iff] at hc'
  have h2 : ENNReal.ofReal (1 / 2) ≠ 0 := by simp
  have key {r : ℝ → ℝ} (hr : IsMonotonePath T r)
      (h : ∀ᵐ x ∂ENNReal.ofReal (1 / 2) • 𝓛[r], x = c) :
      ∀ᵐ u ∂volume.restrict (Ioo 0 1), r u = c :=
    (ae_map_iff hr.aemeasurable (measurableSet_singleton c)).1
      ((Measure.ae_ennreal_smul_measure_iff h2).1 h)
  filter_upwards [key hp hc'.1, key hp' hc'.2] with u h3 h4
  rw [h3, h4]

end SpinGlasses

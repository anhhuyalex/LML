/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropySemicontinuity
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreshPattern
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.OverlapLawExistence
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathFormula

/-!
# Lower semicontinuity of the perceptron functional and existence of a minimizer

The variational value of the Ising perceptron is the infimum of `α V(p) + S(p)` over the monotone
paths `p : (0, 1) → [0, 1]`, where `V` is the pattern recursion, or its mean over random activation
functions, and `S` is the Ising entropy. Under convergence almost everywhere, `V` is continuous and
`S`, as a supremum of continuous functions, is lower semicontinuous. The monotone paths are compact,
so the infimum is attained.

The overlap laws with the Ghirlanda–Guerra identities form a compact set, and their quantile paths
depend continuously on the law. So the laws whose quantile path is a minimizer form a compact set.

These facts use only the continuity of `V`, so they are stated for every functional with this
property (`SpinGlasses.IsPathContinuous`).

## Main results

* `SpinGlasses.IsPathContinuous`: functionals that are continuous along monotone paths.
* `SpinGlasses.isPathContinuous_monotonePathRecursion`,
  `SpinGlasses.isPathContinuous_integral_monotonePathRecursion`: the pattern recursion, and its mean
  over random activation functions.
* `SpinGlasses.IsPathContinuous.add_isingEntropy_le_of_ae_tendsto`: the functional is lower
  semicontinuous.
* `SpinGlasses.IsPathContinuous.coe_isingParisiValue_eq_iInf`: the variational value is the infimum
  over monotone paths.
* `SpinGlasses.IsPathContinuous.exists_isMonotonePath_eq`,
  `SpinGlasses.exists_isMonotonePath_eq_perceptronParisiValue`,
  `SpinGlasses.exists_isMonotonePath_eq_randomPerceptronParisiValue`: a minimizer exists.
* `SpinGlasses.IsPathContinuous.exists_isStepPath_lt_one_add_lt`: step paths with values less than
  `1` are enough for the infimum, with the conjugate of any functional in place of the entropy.
* `SpinGlasses.IsPathContinuous.add_isingEntropy_le_of_tendsto_overlapLaw`: lower semicontinuity in
  the overlap law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Asymptotics

namespace SpinGlasses

namespace IsPathContinuous

variable {T : ℝ} {V : (ℝ → ℝ) → ℝ}

/-- **The functional `V(p) + S(p)` is lower semicontinuous** for the convergence almost everywhere
of monotone paths, if `V` is continuous. -/
theorem add_isingEntropy_le_of_ae_tendsto (hV : IsPathContinuous T V) {q : ℕ → ℝ → ℝ} {p : ℝ → ℝ}
    (hq : ∀ n, IsMonotonePath T (q n)) (hp : IsMonotonePath T p)
    (hlim : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun n => q n u) atTop (𝓝 (p u)))
    {c : ℕ → ℝ} {c' : ℝ} (hc : Tendsto c atTop (𝓝 c'))
    (h : ∀ᶠ n in atTop, (V (q n) : EReal) + isingEntropy (q n) ≤ c n) :
    (V p : EReal) + isingEntropy p ≤ c' := by
  have h1 : isingEntropy p ≤ ((c' - V p : ℝ) : EReal) := stepPathConjugate_le_of_ae_tendsto
    (Ln := fun _ => isingFieldFunctional) (fun _ => tendsto_const_nhds) hq hlim
    (c := fun n => ((c n - V (q n) : ℝ) : EReal))
    ((continuous_coe_real_ereal.tendsto _).comp (hc.sub (hV hq hp hlim)))
    (h.mono fun n hn => by
      rw [EReal.coe_sub]
      exact EReal.le_sub_iff_add_le (by simp) (by simp) |>.2 (by rwa [add_comm]))
  refine (add_le_add_right h1 _).trans_eq ?_
  rw [← EReal.coe_add, add_sub_cancel]

/-- **Existence of a minimizer.** If the infimum of `V(p) + S(p)` over the monotone paths
`p : (0, 1) → [0, T]` is a real number `P`, then it is attained. -/
theorem exists_isMonotonePath_eq (hV : IsPathContinuous T V) {P : ℝ}
    (hP : (⨅ (q : ℝ → ℝ) (_ : IsMonotonePath T q), (V q : EReal) + isingEntropy q) = P) :
    ∃ p, IsMonotonePath T p ∧ (V p : EReal) + isingEntropy p = P := by
  have hlt (n : ℕ) : ∃ q, IsMonotonePath T q ∧
      (V q : EReal) + isingEntropy q < ((P + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
    have h : (⨅ (q : ℝ → ℝ) (_ : IsMonotonePath T q), (V q : EReal) + isingEntropy q) <
        ((P + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
      rw [hP, EReal.coe_lt_coe_iff]
      exact lt_add_of_pos_right _ Nat.one_div_pos_of_nat
    obtain ⟨q, h⟩ := iInf_lt_iff.1 h
    obtain ⟨hq, h⟩ := iInf_lt_iff.1 h
    exact ⟨q, hq, h⟩
  choose q hq hqn using hlt
  obtain ⟨φ, p, hφ, hp, hlim⟩ := exists_subseq_isMonotonePath_tendsto hq
  refine ⟨p, hp, le_antisymm ?_ (hP ▸ iInf₂_le p hp)⟩
  refine hV.add_isingEntropy_le_of_ae_tendsto (fun n => hq (φ n)) hp
    ((ae_restrict_mem measurableSet_Ioo).mono hlim) (c := fun n => _) ?_
    (.of_forall fun n => (hqn (φ n)).le)
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop |>.const_add
    P

/-- A functional that is continuous along monotone paths is bounded below on the monotone paths with
values in `[0, T]`, because these paths are compact. -/
theorem exists_forall_le (hV : IsPathContinuous T V) : ∃ c, ∀ p, IsMonotonePath T p → c ≤ V p := by
  by_contra! h
  choose q hq hlt using fun n : ℕ => h (-n)
  obtain ⟨φ, p, hφ, hp, hlim⟩ := exists_subseq_isMonotonePath_tendsto hq
  have h1 := hV (fun n => hq (φ n)) hp ((ae_restrict_mem measurableSet_Ioo).mono hlim)
  exact not_tendsto_nhds_of_tendsto_atBot (tendsto_atBot_mono (fun n => (hlt (φ n)).le)
    (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop))) _ h1

/-- **The variational value is the infimum over monotone paths,** for every functional `V` that is
continuous along monotone paths. The function `W` has the values of `V` at the step paths. -/
theorem coe_isingParisiValue_eq_iInf (hV : IsPathContinuous 1 V)
    {W : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ}
    (hW : ∀ k ζ q, IsStepPath k ζ q → q k ≤ 1 → V (stepPath k ζ q) = W k ζ q) :
    (isingParisiValue W : EReal) =
      ⨅ (q : ℝ → ℝ) (_ : IsMonotonePath 1 q), (V q : EReal) + isingEntropy q := by
  obtain ⟨c, hc⟩ := hV.exists_forall_le
  exact (coe_isingParisiValue fun k ζ q hq hq1 =>
    (hc _ (hq.isMonotonePath hq1)).trans_eq (hW k ζ q hq hq1)).trans
      (hV.iInf_isStepPath_eq_iInf_isMonotonePath isingFieldFunctional hW)

end IsPathContinuous

/-- **The variational problem of the Ising perceptron has a minimizer:** for every measurable
function `f` such that `f(G)` and `exp f(G)` are integrable, and every `α ≥ 0`, there is a monotone
path `p : (0, 1) → [0, 1]` with `α V(p) + S(p) = 𝒫(α)`. -/
theorem exists_isMonotonePath_eq_perceptronParisiValue {f : ℝ → ℝ} (hf : Measurable f)
    (hi : Integrable f (gaussianReal 0 1))
    (he : Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1))
    {α : ℝ} (hα : 0 ≤ α) : ∃ p, IsMonotonePath 1 p ∧
      ((α * monotonePathRecursion f 1 p : ℝ) : EReal) + isingEntropy p =
        perceptronParisiValue f α :=
  ((isPathContinuous_monotonePathRecursion_of_integrable hf (T := 1) (by simpa using hi)
    (by simpa using he)).const_mul α).exists_isMonotonePath_eq
      ((iInf_isMonotonePath_eq_of_integrable hf hi he α).trans
        (coe_perceptronParisiValue_of_integrable hf hi he hα).symm)

/-- **The variational problem for random activation functions has a minimizer,** under the
integrability conditions and for `α ≥ 0`. -/
theorem IsIntegrableActivation.exists_isMonotonePath_eq_randomPerceptronParisiValue {Θ : Type*}
    [MeasurableSpace Θ] {ν : Measure Θ} [SFinite ν] {f : Θ → ℝ → ℝ}
    (h : IsIntegrableActivation ν f) {α : ℝ} (hα : 0 ≤ α) : ∃ p, IsMonotonePath 1 p ∧
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p =
        randomPerceptronParisiValue ν f α :=
  (h.isPathContinuous_integral_monotonePathRecursion.const_mul α).exists_isMonotonePath_eq
    (h.coe_randomPerceptronParisiValue_eq_iInf_isMonotonePath hα).symm

/-! ### The functional at the quantile path of an overlap law -/

/-- Every monotone path `p : (0, 1) → [0, 1]` is the quantile path of an overlap law with the
Ghirlanda–Guerra identities. -/
theorem IsMonotonePath.exists_isGhirlandaGuerraOverlapLaw {p : ℝ → ℝ} (hp : IsMonotonePath 1 p) :
    ∃ Γ : ProbabilityMeasure (ℕ → ℕ → ℝ), IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure _) ∧
      IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p := by
  obtain ⟨Γ, hΓ, h⟩ := SpinGlasses.exists_isGhirlandaGuerraOverlapLaw (q := 1)
    (ζ := ⟨(volume.restrict (Ioo (0 : ℝ) 1)).map p,
      hp.isProbabilityMeasure_map⟩) hp.ae_map_mem_Icc
  refine ⟨Γ, hΓ, hp, ?_⟩
  rw [← ProbabilityMeasure.toMeasure_map, h]
  rfl

namespace IsPathContinuous

variable {V : (ℝ → ℝ) → ℝ} (hV : IsPathContinuous 1 V)
include hV

/-- The functional has the same value at all quantile paths of a law. -/
theorem add_isingEntropy_eq_of_isQuantilePath {Γ : Measure (ℕ → ℕ → ℝ)} {p p' : ℝ → ℝ}
    (hp : IsQuantilePath Γ p) (hp' : IsQuantilePath Γ p') :
    (V p : EReal) + isingEntropy p = (V p' : EReal) + isingEntropy p' := by
  rw [hV.congr_ae hp.isMonotonePath hp'.isMonotonePath (hp.ae_eq hp'),
    isingEntropy_congr_ae (hp.ae_eq hp')]

/-- **Lower semicontinuity in the overlap law.** Let the Ghirlanda–Guerra overlap laws `Γ n`
converge to `Γ'`, and let the functional at the quantile path of `Γ n` be at most `c n`, with
`c n → c'`. Then the functional at the quantile path of `Γ'` is at most `c'`. -/
theorem add_isingEntropy_le_of_tendsto_overlapLaw {Γ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    {Γ' : ProbabilityMeasure (ℕ → ℕ → ℝ)} (hlim : Tendsto Γ atTop (𝓝 Γ')) {q : ℕ → ℝ → ℝ}
    {p : ℝ → ℝ} (hq : ∀ n, IsQuantilePath (Γ n : Measure (ℕ → ℕ → ℝ)) (q n))
    (hp : IsQuantilePath (Γ' : Measure (ℕ → ℕ → ℝ)) p) {c : ℕ → ℝ} {c' : ℝ}
    (hc : Tendsto c atTop (𝓝 c'))
    (h : ∀ᶠ n in atTop, (V (q n) : EReal) + isingEntropy (q n) ≤ c n) :
    (V p : EReal) + isingEntropy p ≤ c' :=
  hV.add_isingEntropy_le_of_ae_tendsto (fun n => (hq n).isMonotonePath) hp.isMonotonePath
    (IsQuantilePath.ae_tendsto hlim hq hp) hc h

/-- The Ghirlanda–Guerra overlap laws at whose quantile paths the functional is at most `P` form a
closed set. -/
theorem isClosed_setOf_overlapLaw_add_isingEntropy_le (P : ℝ) :
    IsClosed {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ) |
      IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) ∧
      ∀ p, IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p →
        (V p : EReal) + isingEntropy p ≤ P} := by
  refine IsSeqClosed.isClosed fun Γ Γ' hΓ hlim => ?_
  have hΓ' := (isCompact_setOf_isGhirlandaGuerraOverlapLaw 1).isClosed.mem_of_tendsto hlim
    (.of_forall fun n => (hΓ n).1)
  choose p hp using fun n => exists_isQuantilePath (hΓ n).1
  exact ⟨hΓ', fun p' hp' => hV.add_isingEntropy_le_of_tendsto_overlapLaw hlim hp hp'
    tendsto_const_nhds (.of_forall fun n => (hΓ n).2 _ (hp n))⟩

/-- **Closed sets without minimizers keep a distance from the infimum.** If the functional is larger
than `P` at the quantile paths of all Ghirlanda–Guerra laws in the closed set `C`, then it is larger
than `P + t` at all these paths, for some `t > 0`. -/
theorem exists_pos_forall_lt_add_isingEntropy {P : ℝ} {C : Set (ProbabilityMeasure (ℕ → ℕ → ℝ))}
    (hC : IsClosed C)
    (hmin : ∀ Γ ∈ C, IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) →
      ∀ p, IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p → ¬(V p : EReal) + isingEntropy p ≤ P) :
    ∃ t > 0, ∀ Γ ∈ C, IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) →
      ∀ p, IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p →
        ¬(V p : EReal) + isingEntropy p ≤ ((P + t : ℝ) : EReal) := by
  by_contra! hcon
  choose Γ hΓC hΓ p hp hle using fun n : ℕ => hcon _ (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  let := TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure (ℕ → ℕ → ℝ))
  obtain ⟨Γ', hΓ', φ, hφ, hlim⟩ :=
    (isCompact_setOf_isGhirlandaGuerraOverlapLaw 1).tendsto_subseq hΓ
  obtain ⟨p', hp'⟩ := exists_isQuantilePath hΓ'
  refine hmin Γ' (hC.mem_of_tendsto hlim (.of_forall fun n => hΓC _)) hΓ' p' hp' ?_
  refine hV.add_isingEntropy_le_of_tendsto_overlapLaw hlim (fun n => hp (φ n)) hp'
    (c := fun n => _) ?_ (.of_forall fun n => hle (φ n))
  simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop).const_add P

end IsPathContinuous

end SpinGlasses

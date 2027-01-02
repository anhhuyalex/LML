/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Function.DensityOneGoodSets
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProdCountableFactor
import LeanMachineLearning.ForMathlib.Order.Filter.UltrafilterChoice
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathFunctionalSemicontinuity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFormula
import LeanMachineLearning.ForMathlib.Analysis.Normed.Group.CompactSupportBound
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationLowerBound
import LeanMachineLearning.ForMathlib.Analysis.Cesaro
import LeanMachineLearning.ForMathlib.Analysis.DensityOneConvergence
import LeanMachineLearning.ForMathlib.Analysis.TwoParameterGrowth
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ParameterSelection
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Portmanteau
import LeanMachineLearning.ForMathlib.Probability.StrongLawMixture
import LeanMachineLearning.ForMathlib.Topology.Metrizable.PiCountable
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FamilyRestoredCovariance
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Limiting overlaps of the perceptron minimize the Parisi formula

Every pattern of the Ising perceptron has an independent random type `θ` with the law `ν` on a
finite space, and the activation `f θ`. The free energy per spin converges to the infimum of
`α ∫ V_{f θ}(p) dν(θ) + S(p)` over the monotone paths `p`. This file proves that the limits of the
overlap laws of the perturbed model attain this infimum, for most sizes. There are a set `J` of
numbers of spins, with density one, and sets of types of the patterns and of parameters of the
perturbation, with probability tending to `1`, such that every weak limit of the laws of the overlap
array along `J`, at types and parameters in these sets, has the Ghirlanda–Guerra identities and a
quantile path which is a minimizer. The case of one activation function is the one of a single type.

The sum of the increments of the free energy, for one more spin and `α` more patterns, is
asymptotically at least the functional at the limiting path, and its average over the sizes is the
infimum. So most increments are close to the infimum. The average is taken over a window of numbers
of patterns, because the patterns are not added at the rate `α` at each step. The increments are
then small at some number of patterns at a bounded distance from the given one. This is enough,
because finitely many patterns do not change a Ghirlanda–Guerra limit.

The statements are about the perturbed model. They make no claim about the overlap in the model
without the perturbation. The strength of the perturbation is `o(√N)`, so it does not change the
limit of the free energy.

## Main results

* `SpinGlasses.exists_sizes_forall_limiting_family_overlap_isMinimizer`,
  `SpinGlasses.exists_sizes_forall_limiting_overlap_isMinimizer`: limiting overlaps are minimizers,
  for random activation functions and for one activation function.
* `SpinGlasses.exists_sizes_forall_tendsto_familyOverlapLaw_of_unique`,
  `SpinGlasses.exists_sizes_forall_tendsto_overlapLaw_of_unique`: if the minimizer is unique, the
  overlap laws converge.
* `SpinGlasses.exists_sizes_forall_tendsto_integral_sq_overlap_sub`: if the minimizer is unique and
  constant, the overlap concentrates.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Topology Set Asymptotics
open scoped Matrix NNReal

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} {f : Θ → ℝ → ℝ}

/-! ### A bounded number of patterns -/

section PatternChange

variable {ι : Type*} {U : Ultrafilter ι} {N M : ι → ℕ} {τ : ι → ℕ → Θ} {s : ι → ℝ} {y : ι → ℕ → ℝ}
  {Λ Λ' : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {Γ Γ' : ProbabilityMeasure (ℕ → ℕ → ℝ)}

/-- **One more pattern does not change the limit of the overlap laws,** if the limit without this
pattern has the Ghirlanda–Guerra identities. The type of the new pattern may depend on the size. -/
theorem eq_of_tendsto_familyOverlapLaw_succ [Finite Θ] (hf : ∀ θ, ∃ L, LipschitzWith L (f θ))
    {B : ℝ} (hB : ∀ θ x, |f θ x| ≤ B)
    (hΛ : ∀ᶠ i in U, (Λ i).toMeasure =
      familyOverlapLaw[N i, M i, f, fun b : Fin (M i) => τ i b, s i, y i])
    (hΛ' : ∀ᶠ i in U, (Λ' i).toMeasure =
      familyOverlapLaw[N i, M i + 1, f, fun b : Fin (M i + 1) => τ i b, s i, y i])
    (hlim : Tendsto Λ U (𝓝 Γ)) (hlim' : Tendsto Λ' U (𝓝 Γ'))
    (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ))) : Γ' = Γ := by
  -- the type of the new pattern is constant along the ultrafilter
  obtain ⟨t, ht⟩ := Ultrafilter.eventually_exists_iff.1
    (.of_forall fun i => ⟨τ i (M i), rfl⟩ : ∀ᶠ i in U, ∃ t, τ i (M i) = t)
  obtain ⟨L, hL⟩ := hf t
  have hfm (θ : Θ) : Measurable (f θ) := (hf θ).choose_spec.continuous.measurable
  have hp (i : ι) := measurable_perturbation (N := N i) (s i) (y i)
  refine eq_of_tendsto_overlapArray_patterns_add (M := fun _ => 0) (m := 1) (f := fun _ => f t)
    (fun i => isTypedGaussianField_patternField (N i)) ((hfm t).comp measurable_snd)
    (fun _ => hL) (fun _ => hB t) (Q := fun i => patternLaw[M i, N i].prod tensorField[N i])
    (H := fun i q σ => ∑ b : Fin (M i), f (τ i b) patternField[N i, σ, q.1 b] +
      perturbation[N i, s i, y i, σ, q.2])
    (fun i σ => by have := hp i σ; have := fun b => hfm (τ i b); fun_prop)
    hlim' hlim hΓ ?_ ?_
  · filter_upwards [hΛ', ht] with i hi hit
    rw [hi, ← map_overlap_patterns_sum_eq ((Equiv.sumComm (Fin (0 + 1)) (Fin (M i))).trans
      finSumFinEquiv) (hp i) (h := fun b => f (τ i b)) fun b => hfm _]
    simp [hit]
  · filter_upwards [hΛ] with i hi
    rw [hi, ← map_overlap_patterns_sum_eq (Equiv.emptySum (Fin 0) (Fin (M i))) (hp i)
      (h := fun b => f (τ i b)) fun b => hfm _]
    simp

/-- **A bounded number of patterns does not change the limit.** Let the overlap laws of the
perturbed perceptrons with `M i` and with `M' i` patterns, at the same types and parameters,
converge to `Γ` and to `Γ'`. If `|M i - M' i|` is bounded and both limits have the Ghirlanda–Guerra
identities, then `Γ = Γ'`. -/
theorem eq_of_tendsto_familyOverlapLaw_of_le_add [Finite Θ] {M' : ι → ℕ} {R : ℕ}
    (hf : ∀ θ, ∃ L, LipschitzWith L (f θ)) {B : ℝ} (hB : ∀ θ x, |f θ x| ≤ B)
    (hM : ∀ i, M i ≤ M' i + R) (hM' : ∀ i, M' i ≤ M i + R)
    (hΛ : ∀ i, (Λ i).toMeasure =
      familyOverlapLaw[N i, M i, f, fun b : Fin (M i) => τ i b, s i, y i])
    (hΛ' : ∀ i, (Λ' i).toMeasure =
      familyOverlapLaw[N i, M' i, f, fun b : Fin (M' i) => τ i b, s i, y i])
    (hlim : Tendsto Λ U (𝓝 Γ)) (hlim' : Tendsto Λ' U (𝓝 Γ'))
    (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    (hΓ' : IsGhirlandaGuerraOverlapLaw 1 (Γ' : Measure (ℕ → ℕ → ℝ))) : Γ = Γ' := by
  wlog hle : ∀ᶠ i in U, M i ≤ M' i generalizing M M' Λ Λ' Γ Γ'
  · refine (this hM' hM hΛ' hΛ hlim' hlim hΓ' hΓ ?_).symm
    exact (Ultrafilter.eventually_not.2 hle).mono fun i hi => (not_le.1 hi).le
  -- the difference is constant along the ultrafilter
  obtain ⟨d, -, hd⟩ := (Ultrafilter.eventually_exists_mem_iff (finite_Iic R)).1
    (hle.mono fun i hi => ⟨M' i - M i, Nat.sub_le_iff_le_add'.2 (hM' i),
      (Nat.add_sub_of_le hi).symm⟩ : ∀ᶠ i in U, ∃ d ∈ Iic R, M' i = M i + d)
  have hfm (θ : Θ) : Measurable (f θ) := (hf θ).choose_spec.continuous.measurable
  have key (d : ℕ) : ∀ {Λ₁ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
      {Γ₁ : ProbabilityMeasure (ℕ → ℕ → ℝ)}, (∀ᶠ i in U, (Λ₁ i).toMeasure =
        familyOverlapLaw[N i, M i + d, f, fun b : Fin (M i + d) => τ i b, s i, y i]) →
      Tendsto Λ₁ U (𝓝 Γ₁) → Γ₁ = Γ := by
    induction d with
    | zero =>
      exact fun h h1 => tendsto_nhds_unique (h1.congr' (h.mono fun i hi =>
        ProbabilityMeasure.toMeasure_injective (hi.trans (hΛ i).symm))) hlim
    | succ d ih =>
      intro Λ₁ Γ₁ h h1
      obtain ⟨Λ₂, hΛ₂⟩ : ∃ Λ₂ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ), ∀ i, (Λ₂ i).toMeasure =
          familyOverlapLaw[N i, M i + d, f, fun b : Fin (M i + d) => τ i b, s i, y i] :=
        ⟨fun i => ⟨_, (isProbabilityMeasure_familyOverlapLaw_and_ae_mem hfm _ _ _ _).1⟩,
          fun i => rfl⟩
      obtain ⟨Γ₂, h2⟩ := exists_tendsto_ultrafilter_overlapArray (U := U) hΛ₂
      obtain rfl := ih (.of_forall hΛ₂) h2
      exact eq_of_tendsto_familyOverlapLaw_succ hf hB (.of_forall hΛ₂) h h2 h1 hΓ
  exact (key d (hd.mono fun i hi => by rw [hΛ' i, hi]) hlim').symm

end PatternChange

variable [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  [Finite Θ] [MeasurableSingletonClass Θ]

/-! ### Tight increments -/

omit [MeasurableSpace Θ] [Finite Θ] [MeasurableSingletonClass Θ] in
/-- If `m ≤ M + R`, then a property holds for at most `R` more of the first `m` numbers than of the
first `M` numbers. -/
private theorem card_filter_fin_le_add {m M R : ℕ} (h : m ≤ M + R) (p : ℕ → Prop)
    [DecidablePred p] : (Finset.univ.filter fun b : Fin m => p b).card ≤
      (Finset.univ.filter fun b : Fin M => p b).card + R := by
  have e (n : ℕ) : (Finset.univ.filter fun b : Fin n => p b).card = Nat.count p n := by
    rw [Nat.count_eq_card_filter_range, ← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ,
      Finset.filter_map, Finset.card_map]
    rfl
  rw [e, e]
  refine (Nat.count_monotone p h).trans ?_
  rw [Nat.count_add]
  exact Nat.add_le_add_left (Nat.count_le _) _

/-- **The increments at a nearby number of patterns bound the functional.** Consider perturbed
perceptrons with `N i → ∞` spins, `M i` patterns, `M i / N i → α`, and given types of the patterns
whose proportions among the first `M i` patterns converge. Let `|m i - M i| ≤ R`, and let `C` be a
closed set of laws such that the functional is larger than `c` at the quantile paths of all
Ghirlanda–Guerra laws in `C`. Then the probability of the parameters at which the overlap law with
`M i` patterns is in `C` and the increment with `m i` patterns is at most `c` tends to `0`. -/
theorem tendsto_measureReal_familyOverlapLaw_mem_and_familyIncrement_le [DecidableEq Θ] {ι : Type*}
    {l : Filter ι} {N M m : ι → ℕ} {R : ℕ} (hN : Tendsto N l atTop) {α : ℝ}
    (hα : Tendsto (fun i => (M i : ℝ) / N i) l (𝓝 α)) (hm : ∀ i, m i ≤ M i + R)
    (hm' : ∀ i, M i ≤ m i + R) (hf : ∀ θ, ContDiff ℝ 3 (f θ)) (hfc : ∀ θ, HasCompactSupport (f θ))
    {τ : ι → ℕ → Θ} (hτ : ∀ t, Tendsto (fun i =>
      ((Finset.univ.filter fun b : Fin (M i) => τ i b = t).card : ℝ) / N i) l (𝓝 (α * ν.real {t})))
    {s s' : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (hs' : ∀ i, 0 ≤ s' i) (hst : Tendsto s l atTop)
    (hMs : Tendsto (fun i => M i / s i ^ 4) l (𝓝 0))
    (hss : Tendsto (fun i => s' i ^ 2 - s i ^ 2) l (𝓝 0))
    (hsN : Tendsto (fun i => s i ^ 2 / ((N i : ℝ) + 1)) l (𝓝 0))
    {Λ : ι → (ℕ → ℝ) → ProbabilityMeasure (ℕ → ℕ → ℝ)} (hΛ : ∀ i y, (Λ i y).toMeasure =
      familyOverlapLaw[N i, M i, f, fun b : Fin (M i) => τ i b, s i, y])
    {C : Set (ProbabilityMeasure (ℕ → ℕ → ℝ))} (hC : IsClosed C) {c : ℝ}
    (hCc : ∀ Γ ∈ C, IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) →
      ∀ p, IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p →
        ¬((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p ≤ c) :
    Tendsto (fun i => uniformParameters[ℕ].real {y | Λ i y ∈ C ∧
      familyIncrement[N i, m i, ν, f, fun b : Fin (m i) => τ i b, α, s i, s' i, y] ≤ c}) l
        (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hτ' (t : Θ) := tendsto_natCast_div_of_le_add (tendsto_natCast_atTop_atTop.comp hN) (hτ t)
    (fun i => card_filter_fin_le_add (hm i) (τ i · = t))
    fun i => card_filter_fin_le_add (hm' i) (τ i · = t)
  have hfm (θ : Θ) := (hf θ).continuous.measurable
  obtain ⟨B, hB⟩ := HasCompactSupport.exists_forall_norm_le hfc fun θ => (hf θ).continuous
  have hL (θ : Θ) := ContDiff.lipschitzWith_of_hasCompactSupport (hfc θ) (hf θ) (by norm_num)
  obtain ⟨S, hS, hS1, hSg⟩ :=
    exists_good_parameters_forall_add_isingEntropy_le (ν := ν) hN hα hf hfc
    hτ hs hs' hst hMs hss hsN
  obtain ⟨S', hS', hS1', hSg'⟩ := exists_good_parameters_forall_add_isingEntropy_le (ν := ν) hN
    (tendsto_natCast_div_of_le_add (tendsto_natCast_atTop_atTop.comp hN) hα hm hm') hf hfc
    hτ' hs hs' hst
    (tendsto_natCast_div_of_le_add ((tendsto_pow_atTop four_ne_zero).comp hst) hMs hm hm') hss hsN
  have hSS := tendsto_measureReal_inter_of_tendsto_univ (by simp) hS' hS1 hS1'
  obtain ⟨A, hA⟩ : ∃ A : ι → Set (ℕ → ℝ), ∀ i, A i = {y | Λ i y ∈ C ∧
      familyIncrement[N i, m i, ν, f, fun b : Fin (m i) => τ i b, α, s i, s' i, y] ≤ c} :=
    ⟨_, fun _ => rfl⟩
  simp only [← hA]
  -- eventually no good parameters have the two properties
  have key : ∀ᶠ i in l, ∀ y ∈ S i ∩ S' i, y ∉ A i := by
    refine eventually_forall_notMem_of_forall_ultrafilter ((hSS.eventually_const_lt one_pos).mono
      fun i hi => nonempty_of_measureReal_ne_zero hi.ne') fun U hUl y hy hyA => ?_
    have hyU : ∀ᶠ i in (U : Filter ι), Λ i (y i) ∈ C ∧ familyIncrement[N i, m i, ν, f,
        fun b : Fin (m i) => τ i b, α, s i, s' i, y i] ≤ c :=
      hyA.mono fun i h => (hA i).subset h
    obtain ⟨Λ', hΛ'⟩ : ∃ Λ' : ι → ProbabilityMeasure (ℕ → ℕ → ℝ), ∀ i, (Λ' i).toMeasure =
        familyOverlapLaw[N i, m i, f, fun b : Fin (m i) => τ i b, s i, y i] :=
      ⟨fun i => ⟨_, (isProbabilityMeasure_familyOverlapLaw_and_ae_mem hfm _ _ _ _).1⟩, fun i => rfl⟩
    obtain ⟨Γ, hlim⟩ := exists_tendsto_ultrafilter_overlapArray (U := U) fun i => hΛ i (y i)
    obtain ⟨Γ', hlim'⟩ := exists_tendsto_ultrafilter_overlapArray (U := U) hΛ'
    obtain ⟨hΓ, -⟩ := hSg y (hy.mono fun i h => h.1) hUl hlim fun i => hΛ i (y i)
    obtain ⟨hΓ', hΓ'c⟩ := hSg' y (hy.mono fun i h => h.2) hUl hlim' hΛ'
    obtain rfl : Γ = Γ' := eq_of_tendsto_familyOverlapLaw_of_le_add hL hB hm' hm
      (fun i => hΛ i (y i)) hΛ' hlim hlim' hΓ hΓ'
    obtain ⟨p, hp⟩ := exists_isQuantilePath hΓ
    exact hCc Γ (hC.mem_of_tendsto hlim (hyU.mono fun i h => h.1)) hΓ p hp
      (hΓ'c p hp c (hyU.mono fun i h => h.2).frequently)
  have h0 : Tendsto (fun i => 1 - uniformParameters[ℕ].real (S i ∩ S' i)) l (𝓝 0) := by
    simpa using hSS.const_sub 1
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) (key.mono fun i hi => ?_) h0
  rw [← probReal_compl_eq_one_sub ((hS i).inter (hS' i))]
  exact measureReal_mono fun y hy hyS => hi y hyS hy

/-- **The increments at a nearby number of patterns, for random types.** This is
`tendsto_measureReal_familyOverlapLaw_mem_and_familyIncrement_le` for independent types of the
patterns with the law `ν`, and for the joint probability of the types and the parameters. -/
theorem tendsto_measureReal_familyOverlapLaw_mem_and_typedIncrement_le {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {N M m : ι → ℕ} {R : ℕ} (hN : Tendsto N l atTop) {α : ℝ}
    (hα : Tendsto (fun i => (M i : ℝ) / N i) l (𝓝 α)) (hm : ∀ i, m i ≤ M i + R)
    (hm' : ∀ i, M i ≤ m i + R) (hf : ∀ θ, ContDiff ℝ 3 (f θ)) (hfc : ∀ θ, HasCompactSupport (f θ))
    {s s' : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (hs' : ∀ i, 0 ≤ s' i) (hst : Tendsto s l atTop)
    (hMs : Tendsto (fun i => M i / s i ^ 4) l (𝓝 0))
    (hss : Tendsto (fun i => s' i ^ 2 - s i ^ 2) l (𝓝 0))
    (hsN : Tendsto (fun i => s i ^ 2 / ((N i : ℝ) + 1)) l (𝓝 0))
    {Λ : ι → (ℕ → Θ) × (ℕ → ℝ) → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ i ω, (Λ i ω).toMeasure =
      familyOverlapLaw[N i, M i, f, fun b : Fin (M i) => ω.1 b, s i, ω.2])
    {C : Set (ProbabilityMeasure (ℕ → ℕ → ℝ))} (hC : IsClosed C) {c : ℝ}
    (hCc : ∀ Γ ∈ C, IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) →
      ∀ p, IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p →
        ¬((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p ≤ c) :
    Tendsto (fun i => typesAndParameters[ν].real {ω : (ℕ → Θ) × (ℕ → ℝ) | Λ i ω ∈ C ∧
      typedIncrement[N i, m i, ν, f, α, s i, s' i, ω] ≤ c}) l (𝓝 0) := by
  classical
  obtain ⟨θ₀⟩ := ν.nonempty_of_neZero
  -- the law and the increment depend only on the types of the first `M i + m i` patterns
  obtain ⟨e, he⟩ : ∃ e : ∀ i, (Fin (M i + m i) → Θ) → ℕ → Θ, ∀ i (τ : ℕ → Θ),
      ∀ b < M i + m i, e i (fun b => τ b) b = τ b :=
    ⟨fun i z b => if h : b < M i + m i then z ⟨b, h⟩ else θ₀, fun i τ b hb => by simp [hb]⟩
  have h1 (i : ι) (τ : ℕ → Θ) (b : Fin (M i)) : e i (fun b => τ b) b = τ b :=
    he i τ b (b.isLt.trans_le (Nat.le_add_right _ _))
  have h2 (i : ι) (τ : ℕ → Θ) (b : Fin (m i)) : e i (fun b => τ b) b = τ b :=
    he i τ b (b.isLt.trans_le (Nat.le_add_left _ _))
  have h3 (i : ι) (τ : ℕ → Θ) (y : ℕ → ℝ) : Λ i (e i (fun b => τ b), y) = Λ i (τ, y) :=
    ProbabilityMeasure.toMeasure_injective (by rw [hΛ, hΛ]; simp only [h1])
  have h := tendsto_measureReal_prod_of_ae_tendsto_of_countable
    (μ := Measure.infinitePi fun _ : ℕ => ν) (ν := uniformParameters[ℕ]) (l := l)
    (g := fun i (τ : ℕ → Θ) => fun b : Fin (M i + m i) => τ b) (fun i => by fun_prop)
    (fun i z => {y | Λ i (e i z, y) ∈ C ∧ familyIncrement[N i, m i, ν, f,
      fun b : Fin (m i) => e i z b, α, s i, s' i, y] ≤ c}) ?_
  · simpa only [h2, h3, mem_ofPred_eq] using h
  filter_upwards [ae_forall_tendsto_card_filter_div ν hN hα] with τ hτ
  simp only [h2, h3]
  exact tendsto_measureReal_familyOverlapLaw_mem_and_familyIncrement_le hN hα hm hm' hf hfc
    (τ := fun _ => τ) hτ hs hs' hst hMs hss hsN (fun i y => hΛ i (τ, y)) hC hCc

/-- **Markov's inequality for the increments.** If the mean of the increments is close to the
variational value, then the increments are close to it at most types and parameters. -/
theorem eventually_measureReal_le_typedIncrement_le {ι : Type*} {l : Filter ι}
    {N M : ι → ℕ} (hN : Tendsto N l atTop) {α : ℝ}
    (hα : Tendsto (fun i => (M i : ℝ) / N i) l (𝓝 α)) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hfc : ∀ θ, HasCompactSupport (f θ)) {s s' : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (hs' : ∀ i, 0 ≤ s' i)
    (hst : Tendsto s l atTop) (hMs : Tendsto (fun i => M i / s i ^ 4) l (𝓝 0))
    (hss : Tendsto (fun i => s' i ^ 2 - s i ^ 2) l (𝓝 0))
    (hsN : Tendsto (fun i => s i ^ 2 / ((N i : ℝ) + 1)) l (𝓝 0)) {t η : ℝ} (ht : 0 < t)
    (hη : 0 < η) (hle : ∀ i, ∫ ω : (ℕ → Θ) × (ℕ → ℝ),
      typedIncrement[N i, M i, ν, f, α, s i, s' i, ω] ∂typesAndParameters[ν] ≤
        randomPerceptronParisiValue ν f α + η) :
    ∀ᶠ i in l, typesAndParameters[ν].real {ω : (ℕ → Θ) × (ℕ → ℝ) |
      randomPerceptronParisiValue ν f α + 2 * t ≤
        typedIncrement[N i, M i, ν, f, α, s i, s' i, ω]} ≤ 2 * η / t := by
  obtain ⟨B, hB⟩ := HasCompactSupport.exists_forall_norm_le hfc fun θ => (hf θ).continuous
  filter_upwards [eventually_le_integral_min_typedIncrement (ν := ν) hN hα hf hfc hs hs' hst hMs hss
    hsN (le_add_of_nonneg_right ht.le) hη, hN.eventually_ne_atTop 0] with i hi hNi
  have h1 := integrable_typedIncrement (ν := ν) (fun θ => (hf θ).continuous.measurable) hB hNi (M i)
    (hs i) (hs' i) α
  have h2 := h1.inf (integrable_const (randomPerceptronParisiValue ν f α + t))
  have h3 := mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω => sub_nonneg.2 (min_le_left _ _))
    (h1.sub h2) t
  rw [le_div_iff₀ ht, mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω => ?_) ht.le).trans (h3.trans ?_)
  · have h4 := min_le_right typedIncrement[N i, M i, ν, f, α, s i, s' i, ω]
      (randomPerceptronParisiValue ν f α + t)
    simp only [mem_ofPred_eq]
    linarith [mem_ofPred_eq ▸ hω]
  · exact (integral_sub h1 h2).trans_le ((sub_le_sub (hle i) hi).trans_eq (by ring))

/-- **Tight increments force the overlap to be near the minimizers.** Let the closed set `C`
contain no Ghirlanda–Guerra law of a minimizer. For every `δ > 0` there is `η > 0` such that for
every radius `R` and all large `n` the following holds. If the mean increment at `n` spins and at
some number `m` of patterns with `|m - M n| ≤ R` is at most the variational value plus `η`, then the
overlap law with `M n` patterns is in `C` with probability less than `δ` in the types and the
parameters. -/
theorem exists_pos_forall_eventually_measureReal_familyOverlapLaw_mem_lt {M : ℕ → ℕ} {α : ℝ}
    {s : ℕ → ℝ} (hM : Tendsto (fun n : ℕ => (M n : ℝ) / n) atTop (𝓝 α))
    (hf : ∀ θ, ContDiff ℝ 3 (f θ)) (hfc : ∀ θ, HasCompactSupport (f θ)) (hs : ∀ n, 0 ≤ s n)
    (hst : Tendsto s atTop atTop) (hs4 : Tendsto (fun n : ℕ => (n : ℝ) / s n ^ 4) atTop (𝓝 0))
    (hs2 : Tendsto (fun n => s (n + 1) ^ 2 - s n ^ 2) atTop (𝓝 0))
    {Λ : ℕ → (ℕ → Θ) × (ℕ → ℝ) → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ n ω, (Λ n ω).toMeasure =
      familyOverlapLaw[n, M n, f, fun b : Fin (M n) => ω.1 b, s n, ω.2])
    {C : Set (ProbabilityMeasure (ℕ → ℕ → ℝ))} (hC : IsClosed C)
    (hmin : ∀ Γ ∈ C, IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) →
      ∀ p, IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p →
        ¬((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p ≤
          randomPerceptronParisiValue ν f α) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ R : ℕ, ∀ᶠ n in atTop, ∀ m, m ≤ M n + R → M n ≤ m + R →
      ∫ ω : (ℕ → Θ) × (ℕ → ℝ), typedIncrement[n, m, ν, f, α, s n, s (n + 1), ω]
        ∂typesAndParameters[ν] ≤ randomPerceptronParisiValue ν f α + η →
      typesAndParameters[ν].real {ω | Λ n ω ∈ C} < δ := by
  have hfu : Measurable (uncurry f) :=
    measurable_from_prod_countable_right fun θ => (hf θ).continuous.measurable
  obtain ⟨B, hB⟩ := HasCompactSupport.exists_forall_norm_le hfc fun θ => (hf θ).continuous
  obtain ⟨t, ht, hCt⟩ := ((isPathContinuous_integral_monotonePathRecursion (ν := ν) hfu
    hB).const_mul α).exists_pos_forall_lt_add_isingEntropy hC hmin
  refine ⟨t * δ / 8, by positivity, fun R => ?_⟩
  by_contra hcon
  obtain ⟨n, hn, h⟩ := exists_seq_forall_of_frequently
    ((not_eventually.1 hcon).and_eventually (eventually_ne_atTop 0))
  simp only [not_forall, not_lt] at h
  choose hbad hn0 using h
  choose m hm hm' hle hδle using hbad
  have hMn := hM.comp hn
  have hsn : Tendsto (fun k => s (n k) ^ 2 / ((n k : ℝ) + 1)) atTop (𝓝 0) :=
    ((tendsto_add_sub_and_div_natCast_add (u := fun n => s n ^ 2) hs2 1).2.comp hn).congr
      fun k => by simp
  have hMs : Tendsto (fun k => (M (n k) : ℝ) / s (n k) ^ 4) atTop (𝓝 0) := by
    have h1 := hMn.mul (hs4.comp hn)
    rw [mul_zero] at h1
    exact h1.congr fun k => div_mul_div_cancel₀ (Nat.cast_ne_zero.2 (hn0 k))
  have h0 := tendsto_measureReal_familyOverlapLaw_mem_and_typedIncrement_le (ν := ν) hn hMn hm
    hm' hf hfc (fun k => hs (n k)) (fun k => hs (n k + 1)) (hst.comp hn) hMs (hs2.comp hn) hsn
    (fun k => hΛ (n k)) hC hCt
  have h1 := eventually_measureReal_le_typedIncrement_le (ν := ν) hn
    (tendsto_natCast_div_of_le_add (tendsto_natCast_atTop_atTop.comp hn) hMn hm hm') hf hfc
    (fun k => hs (n k)) (fun k => hs (n k + 1)) (hst.comp hn)
    (tendsto_natCast_div_of_le_add ((tendsto_pow_atTop four_ne_zero).comp (hst.comp hn)) hMs hm hm')
    (hs2.comp hn) hsn (half_pos ht) (by positivity) hle
  obtain ⟨k, hk, hk'⟩ := ((h0.eventually_lt_const (half_pos hδ)).and h1).exists
  have h2 : {ω | Λ (n k) ω ∈ C} ⊆ {ω | Λ (n k) ω ∈ C ∧ typedIncrement[n k, m k, ν, f, α, s (n k),
      s (n k + 1), ω] ≤ randomPerceptronParisiValue ν f α + t} ∪
      {ω | randomPerceptronParisiValue ν f α + 2 * (t / 2) ≤
        typedIncrement[n k, m k, ν, f, α, s (n k), s (n k + 1), ω]} := fun ω hω =>
    (le_total _ _).imp (fun h => ⟨hω, h⟩) fun h => by
      rw [mul_div_cancel₀ t two_ne_zero]; exact h
  have h3 := (hδle k).trans ((measureReal_mono h2).trans (measureReal_union_le _ _))
  have h4 : 2 * (t * δ / 8) / (t / 2) = δ / 2 := by field_simp; ring
  linarith

/-! ### Most sizes -/

variable {α : ℝ} {M : ℕ → ℕ} {s : ℕ → ℝ}

/-- **The overlap laws are near the minimizers for most sizes.** Let the closed set `C` contain no
Ghirlanda–Guerra law of a minimizer. Then for all `δ > 0` the set of the sizes `n` at which the
overlap law is in `C` with probability at least `δ` in the types and the parameters has density
zero. The number `M n` of patterns is at a bounded distance from a nondecreasing real sequence `x`
with `x (n + 1) - x n → α`. -/
theorem eventually_ncard_measureReal_familyOverlapLaw_mem_le {x : ℕ → ℝ}
    (hx : Monotone x) (hxα : Tendsto (fun n => x (n + 1) - x n) atTop (𝓝 α)) {R : ℝ}
    (hMx : ∀ n, |(M n : ℝ) - x n| ≤ R) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hfc : ∀ θ, HasCompactSupport (f θ)) (hs : ∀ n, 0 ≤ s n) (hst : Tendsto s atTop atTop)
    (hs4 : Tendsto (fun n : ℕ => (n : ℝ) / s n ^ 4) atTop (𝓝 0))
    (hs2 : Tendsto (fun n => s (n + 1) ^ 2 - s n ^ 2) atTop (𝓝 0))
    {Λ : ℕ → (ℕ → Θ) × (ℕ → ℝ) → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ n ω, (Λ n ω).toMeasure =
      familyOverlapLaw[n, M n, f, fun b : Fin (M n) => ω.1 b, s n, ω.2])
    {C : Set (ProbabilityMeasure (ℕ → ℕ → ℝ))} (hC : IsClosed C)
    (hmin : ∀ Γ ∈ C, IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) →
      ∀ p, IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p →
        ¬((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p ≤
          randomPerceptronParisiValue ν f α) {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') :
    ∀ᶠ N : ℕ in atTop,
      (({n | δ ≤ typesAndParameters[ν].real {ω | Λ n ω ∈ C}} ∩ Iio N).ncard : ℝ) ≤ δ' * N := by
  have hxn := Tendsto.div_natCast_of_tendsto_sub hxα
  have hM := hxn.div_of_abs_sub_le tendsto_natCast_atTop_atTop hMx
  obtain ⟨η, hη, hgood⟩ := exists_pos_forall_eventually_measureReal_familyOverlapLaw_mem_lt
    (ν := ν) hM hf hfc hs hst hs4 hs2 hΛ hC hmin hδ
  obtain ⟨F, B, hFB, hFΔ, hF, hFs⟩ := exists_averaged_free_energy (ν := ν) hf hfc α hs hst hs4 hs2
  -- the centre of the window, shifted such that it is nonnegative
  have hx0 (n : ℕ) : 0 ≤ x n + |x 0| := by linarith [neg_abs_le (x 0), hx n.zero_le]
  have hfloor : Tendsto (fun n : ℕ => (⌊x n + |x 0|⌋₊ : ℝ) / n) atTop (𝓝 α) := by
    refine hxn.div_of_abs_sub_le tendsto_natCast_atTop_atTop (R := |x 0| + 1) fun n => ?_
    have h1 := Nat.floor_le (hx0 n)
    have h2 := Nat.lt_floor_add_one (x n + |x 0|)
    exact abs_le.2 ⟨by linarith [abs_nonneg (x 0)], by linarith⟩
  have hup (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * F n ⌊x n + |x 0|⌋₊ ≤ randomPerceptronParisiValue ν f α + ε := by
    filter_upwards [(tendsto_integral_isingPatternFreeEnergy_of_contDiff (ν := ν) hf hfc
      hfloor).eventually_le_const (lt_add_of_pos_right _ (half_pos hε)),
      (Tendsto.div_natCast_of_tendsto_sub (u := fun n => s n ^ 2) hs2).eventually_le_const
        (half_pos hε), eventually_ne_atTop 0] with n h1 h2 hn0
    have h4 := mul_le_mul_of_nonneg_left (hFs n hn0 ⌊x n + |x 0|⌋₊)
      (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) n))
    rw [mul_add, inv_mul_eq_div _ (s n ^ 2)] at h4
    linarith
  obtain ⟨R₁, hR₁⟩ := exists_radius_eventually_ncard_le_mul
    (P := randomPerceptronParisiValue ν f α) rfl hFB hF (x := fun n => x n + |x 0|)
    (fun _ _ h => add_le_add_left (hx h) _) (hx0 0) (by simpa using hxα) hup hη (half_pos hδ')
  refine eventually_ncard_le_mul_of_eventually_imp hR₁ ?_ (half_lt_self hδ')
  filter_upwards [hgood ⌈R₁ + |x 0| + R⌉₊, eventually_ne_atTop 0] with n hn hn0 hnA m hm
  by_contra hlt
  rw [hFΔ n hn0] at hlt
  have h1 : |(m : ℝ) - M n| ≤ ⌈R₁ + |x 0| + R⌉₊ := by
    have h2 := abs_le.1 (hMx n)
    have h3 := abs_le.1 hm
    refine le_trans (abs_le.2 ⟨?_, ?_⟩) (Nat.le_ceil _) <;>
      linarith [abs_nonneg (x 0)]
  have h2 := abs_le.1 h1
  refine absurd (hn m ?_ ?_ (not_le.1 hlt).le) (not_lt.2 hnA)
  · exact_mod_cast (by linarith : (m : ℝ) ≤ M n + ⌈R₁ + |x 0| + R⌉₊)
  · exact_mod_cast (by linarith : (M n : ℝ) ≤ m + ⌈R₁ + |x 0| + R⌉₊)

/-- **Limiting overlaps minimize the Parisi formula, for random activation functions.** Let `f θ` be
three times continuously differentiable with compact support for every type `θ` in a finite space
with the probability measure `ν`, and let `α ≥ 0`. Consider the Ising perceptron with `n` spins and
`M n` patterns, whose types are the first `M n` terms of a sequence `ω.1`. Here `M n` is at a
bounded distance from a nondecreasing real sequence `x` with `x (n + 1) - x n → α`, for example
`M n = ⌊α n⌋`. Add the perturbation of strength `s n` with the parameters `ω.2`, where `s n → ∞`,
`n / (s n)⁴ → 0` and `(s (n + 1))² - (s n)² → 0`. Then there are a set `J` of sizes, whose
complement has density zero, and measurable sets `S n` of types and parameters, whose probability
tends to `1` if the types are independent with the law `ν`, such that the following holds for all
`ω n ∈ S n`. Every weak limit `Γ` along `J` of the laws of the overlap array of the perturbed model
has the Ghirlanda–Guerra identities, and its quantile path `p` attains the infimum in the Parisi
formula: `α ∫ V_{f θ}(p) dν(θ) + S(p)` is the variational value. -/
theorem exists_sizes_forall_limiting_family_overlap_isMinimizer {x : ℕ → ℝ}
    (hx : Monotone x) (hxα : Tendsto (fun n => x (n + 1) - x n) atTop (𝓝 α)) {R : ℝ}
    (hMx : ∀ n, |(M n : ℝ) - x n| ≤ R) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hfc : ∀ θ, HasCompactSupport (f θ)) (hs : ∀ n, 0 ≤ s n) (hst : Tendsto s atTop atTop)
    (hs4 : Tendsto (fun n : ℕ => (n : ℝ) / s n ^ 4) atTop (𝓝 0))
    (hs2 : Tendsto (fun n => s (n + 1) ^ 2 - s n ^ 2) atTop (𝓝 0)) :
    ∃ J : Set ℕ, Tendsto (fun N : ℕ => ((Jᶜ ∩ Iio N).ncard : ℝ) / N) atTop (𝓝 0) ∧
      ∃ S : ℕ → Set ((ℕ → Θ) × (ℕ → ℝ)), (∀ n, MeasurableSet (S n)) ∧
        Tendsto (fun n => typesAndParameters[ν].real (S n)) atTop (𝓝 1) ∧
        ∀ ω : ℕ → (ℕ → Θ) × (ℕ → ℝ), (∀ᶠ n in atTop ⊓ 𝓟 J, ω n ∈ S n) →
          ∀ {l : Filter ℕ} [l.NeBot] {Λ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)}
            {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}, l ≤ atTop ⊓ 𝓟 J → Tendsto Λ l (𝓝 Γ) →
            (∀ n, (Λ n).toMeasure =
              familyOverlapLaw[n, M n, f, fun b : Fin (M n) => (ω n).1 b, s n, (ω n).2]) →
            IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) ∧
            ∀ p, IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p →
              ((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p =
                randomPerceptronParisiValue ν f α := by
  have hα := ge_of_tendsto' hxα fun n => sub_nonneg.2 (hx n.le_succ)
  have hfm (θ : Θ) := (hf θ).continuous.measurable
  have hfu : Measurable (uncurry f) := measurable_from_prod_countable_right hfm
  obtain ⟨B, hB⟩ := HasCompactSupport.exists_forall_norm_le hfc fun θ => (hf θ).continuous
  have hfI := IsIntegrableActivation.of_abs_le (ν := ν) hfu hB
  have hV := hfI.isPathContinuous_integral_monotonePathRecursion.const_mul α
  obtain ⟨Λ₀, hΛ₀⟩ : ∃ Λ₀ : ℕ → (ℕ → Θ) × (ℕ → ℝ) → ProbabilityMeasure (ℕ → ℕ → ℝ), ∀ n ω,
      (Λ₀ n ω).toMeasure = familyOverlapLaw[n, M n, f, fun b : Fin (M n) => ω.1 b, s n, ω.2] :=
    ⟨fun n ω => ⟨_, (isProbabilityMeasure_familyOverlapLaw_and_ae_mem hfm _ _ _ _).1⟩,
      fun n ω => rfl⟩
  let := TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure (ℕ → ℕ → ℝ))
  -- the set of the laws of minimizers is closed and not empty
  have hcl := hV.isClosed_setOf_overlapLaw_add_isingEntropy_le (randomPerceptronParisiValue ν f α)
  set A := {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ) |
    IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) ∧
      ∀ p, IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p →
        ((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p ≤
          randomPerceptronParisiValue ν f α} with hA
  have hne : A.Nonempty := by
    obtain ⟨p, hp, hpP⟩ := hfI.exists_isMonotonePath_eq_randomPerceptronParisiValue hα
    obtain ⟨Γ, hΓ, hΓp⟩ := hp.exists_isGhirlandaGuerraOverlapLaw
    exact ⟨Γ, hΓ, fun p' hp' =>
      (hV.add_isingEntropy_eq_of_isQuantilePath hp' hΓp).trans_le hpP.le⟩
  obtain ⟨J, hJ, S, hS, hS1, h⟩ := exists_compl_density_zero_and_measurableSet
    (μ := typesAndParameters[ν]) (g := fun n ω => Metric.infDist (Λ₀ n ω) A)
    fun ε hε δ hδ δ' hδ' => eventually_ncard_measureReal_familyOverlapLaw_mem_le hx hxα hMx hf
      hfc hs hst hs4 hs2 hΛ₀ (C := {Γ | ε ≤ Metric.infDist Γ A})
      (isClosed_le continuous_const (Metric.continuous_infDist_pt A))
      (fun Γ hΓC hΓ p hp hle => by
        have hΓA : Γ ∈ A := ⟨hΓ, fun p' hp' =>
          (hV.add_isingEntropy_eq_of_isQuantilePath hp' hp).trans_le hle⟩
        exact absurd hΓC (not_le.2 ((Metric.infDist_zero_of_mem hΓA).trans_lt hε))) hδ hδ'
  refine ⟨J, hJ, S, hS, hS1, fun ω hω {l _ Λ Γ} hl hlim hΛ => ?_⟩
  have hΛeq (n : ℕ) : Λ n = Λ₀ n (ω n) :=
    ProbabilityMeasure.toMeasure_injective ((hΛ n).trans (hΛ₀ n (ω n)).symm)
  have hdist : Metric.infDist Γ A ≤ 0 := le_of_forall_pos_le_add fun ε hε => by
    rw [zero_add]
    exact le_of_tendsto (((Metric.continuous_infDist_pt A).tendsto Γ).comp hlim)
      ((Eventually.filter_mono hl (h ω hω ε hε)).mono fun n hn => by
        simpa only [comp_apply, hΛeq n] using hn.le)
  have hΓA : Γ ∈ A := (hcl.mem_iff_infDist_zero hne).2 (hdist.antisymm Metric.infDist_nonneg)
  exact ⟨hΓA.1, fun p hp => (hΓA.2 p hp).antisymm
    (hfI.randomPerceptronParisiValue_le_add_isingEntropy hα hp.isMonotonePath)⟩

/-- Laws of overlap arrays converge along a filter if all their limits along ultrafilters are the
Ghirlanda–Guerra law with the quantile path `p₀`. -/
private theorem tendsto_overlapLaw_of_forall_isQuantilePath {l : Filter ℕ} {p₀ : ℝ → ℝ}
    {Γ₀ : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΓ₀ : IsGhirlandaGuerraOverlapLaw 1 (Γ₀ : Measure (ℕ → ℕ → ℝ)))
    (hq₀ : IsQuantilePath (Γ₀ : Measure (ℕ → ℕ → ℝ)) p₀)
    {μ : ∀ n, Measure (ℕ → Fin n → ℤˣ)} {Λ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ n, (Λ n : Measure (ℕ → ℕ → ℝ)) = (μ n).map fun σ k k' => overlap[n, σ k, σ k'])
    (h : ∀ (U : Ultrafilter ℕ) (Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)), (U : Filter ℕ) ≤ l →
      Tendsto Λ U (𝓝 Γ) → IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) ∧
        ∀ p, IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p →
          p =ᵐ[volume.restrict (Ioo 0 1)] p₀) : Tendsto Λ l (𝓝 Γ₀) := by
  refine (tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
  obtain ⟨Γ, hlim⟩ := exists_tendsto_ultrafilter_overlapArray (U := U) hΛ
  obtain ⟨hΓ, hp₀⟩ := h U Γ hU hlim
  obtain ⟨p, hp⟩ := exists_isQuantilePath hΓ
  have hΓeq : Γ = Γ₀ := ProbabilityMeasure.toMeasure_injective <|
    hΓ.eq_of_map_apply_zero_one_eq hΓ₀ <| by
      rw [← hp.map_eq, ← hq₀.map_eq]
      exact Measure.map_congr (hp₀ p hp)
  exact hΓeq ▸ hlim

/-- **If the minimizer is unique, the overlap converges.** In the situation of
`exists_sizes_forall_limiting_family_overlap_isMinimizer`, assume that every minimizer in the Parisi
formula is almost everywhere equal to the path `p₀`. Then the laws of the overlap array of the
perturbed model converge along `J`, at all good types and parameters, to the Ghirlanda–Guerra law
with the quantile path `p₀`. The uniqueness is a hypothesis. -/
theorem exists_sizes_forall_tendsto_familyOverlapLaw_of_unique {x : ℕ → ℝ}
    (hx : Monotone x) (hxα : Tendsto (fun n => x (n + 1) - x n) atTop (𝓝 α)) {R : ℝ}
    (hMx : ∀ n, |(M n : ℝ) - x n| ≤ R) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hfc : ∀ θ, HasCompactSupport (f θ)) (hs : ∀ n, 0 ≤ s n) (hst : Tendsto s atTop atTop)
    (hs4 : Tendsto (fun n : ℕ => (n : ℝ) / s n ^ 4) atTop (𝓝 0))
    (hs2 : Tendsto (fun n => s (n + 1) ^ 2 - s n ^ 2) atTop (𝓝 0)) {p₀ : ℝ → ℝ}
    (hp₀ : IsMonotonePath 1 p₀)
    (huniq : ∀ p, IsMonotonePath 1 p →
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 p ∂ν : ℝ) : EReal) + isingEntropy p =
        randomPerceptronParisiValue ν f α → p =ᵐ[volume.restrict (Ioo 0 1)] p₀) :
    ∃ Γ₀ : ProbabilityMeasure (ℕ → ℕ → ℝ),
      IsGhirlandaGuerraOverlapLaw 1 (Γ₀ : Measure (ℕ → ℕ → ℝ)) ∧
      IsQuantilePath (Γ₀ : Measure (ℕ → ℕ → ℝ)) p₀ ∧
      ∃ J : Set ℕ, Tendsto (fun N : ℕ => ((Jᶜ ∩ Iio N).ncard : ℝ) / N) atTop (𝓝 0) ∧
        ∃ S : ℕ → Set ((ℕ → Θ) × (ℕ → ℝ)), (∀ n, MeasurableSet (S n)) ∧
          Tendsto (fun n => typesAndParameters[ν].real (S n)) atTop (𝓝 1) ∧
          ∀ ω : ℕ → (ℕ → Θ) × (ℕ → ℝ), (∀ᶠ n in atTop ⊓ 𝓟 J, ω n ∈ S n) →
            ∀ {Λ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)}, (∀ n, (Λ n).toMeasure =
              familyOverlapLaw[n, M n, f, fun b : Fin (M n) => (ω n).1 b, s n, (ω n).2]) →
              Tendsto Λ (atTop ⊓ 𝓟 J) (𝓝 Γ₀) := by
  obtain ⟨J, hJ, S, hS, hS1, h⟩ := exists_sizes_forall_limiting_family_overlap_isMinimizer (ν := ν)
    hx hxα hMx hf hfc hs hst hs4 hs2
  obtain ⟨Γ₀, hΓ₀, hq₀⟩ := hp₀.exists_isGhirlandaGuerraOverlapLaw
  refine ⟨Γ₀, hΓ₀, hq₀, J, hJ, S, hS, hS1, fun ω hω {Λ} hΛ =>
    tendsto_overlapLaw_of_forall_isQuantilePath hΓ₀ hq₀ hΛ fun U Γ hU hlim => ?_⟩
  obtain ⟨hΓ, hmin⟩ := h ω hω hU hlim hΛ
  exact ⟨hΓ, fun p hp => huniq p hp.isMonotonePath (hmin p hp)⟩

/-! ### One activation function -/

variable {g : ℝ → ℝ}

omit [MeasurableSpace Θ] [Finite Θ] [MeasurableSingletonClass Θ] in
/-- For a single type, a set of types and parameters is a set of parameters. -/
private theorem exists_measurableSet_uniformParameters_of_unit
    {S : ℕ → Set ((ℕ → Unit) × (ℕ → ℝ))} (hS : ∀ n, MeasurableSet (S n))
    (hS1 : Tendsto (fun n => typesAndParameters[Measure.dirac ()].real (S n)) atTop (𝓝 1)) :
    ∃ S' : ℕ → Set (ℕ → ℝ), (∀ n, MeasurableSet (S' n)) ∧
      Tendsto (fun n => uniformParameters[ℕ].real (S' n)) atTop (𝓝 1) ∧
      ∀ n, ∀ y ∈ S' n, (fun _ => (), y) ∈ S n := by
  refine ⟨fun n => Prod.mk (fun _ => ()) ⁻¹' S n, fun n => measurable_prodMk_left (hS n),
    hS1.congr fun n => ?_, fun n y hy => hy⟩
  have h : S n = univ ×ˢ (Prod.mk (fun _ => ()) ⁻¹' S n) := by ext ⟨τ, y⟩; simp
  conv_lhs => rw [h]
  rw [measureReal_prod_prod, probReal_univ, one_mul]

/-- **Limiting overlaps minimize the Parisi formula.** Let `g` be three times continuously
differentiable with compact support, and let `α ≥ 0`. Consider the Ising perceptron with `n` spins
and `M n` patterns, where `M n` is at a bounded distance from a nondecreasing real sequence `x` with
`x (n + 1) - x n → α`, for example `M n = ⌊α n⌋`. Add the perturbation of strength `s n`, where
`s n → ∞`, `n / (s n)⁴ → 0` and `(s (n + 1))² - (s n)² → 0`. Then there are a set `J` of sizes,
whose complement has density zero, and measurable sets `S n` of parameters of the perturbation,
whose probability tends to `1`, such that the following holds for all parameters `y n ∈ S n`. Every
weak limit `Γ` along `J` of the laws of the overlap array of the perturbed model has the
Ghirlanda–Guerra identities, and its quantile path `p` attains the infimum in the Parisi formula:
`α V(p) + S(p) = 𝒫(α)`. -/
theorem exists_sizes_forall_limiting_overlap_isMinimizer {x : ℕ → ℝ} (hx : Monotone x)
    (hxα : Tendsto (fun n => x (n + 1) - x n) atTop (𝓝 α)) {R : ℝ}
    (hMx : ∀ n, |(M n : ℝ) - x n| ≤ R) (hf : ContDiff ℝ 3 g) (hfc : HasCompactSupport g)
    (hs : ∀ n, 0 ≤ s n) (hst : Tendsto s atTop atTop)
    (hs4 : Tendsto (fun n : ℕ => (n : ℝ) / s n ^ 4) atTop (𝓝 0))
    (hs2 : Tendsto (fun n => s (n + 1) ^ 2 - s n ^ 2) atTop (𝓝 0)) :
    ∃ J : Set ℕ, Tendsto (fun N : ℕ => ((Jᶜ ∩ Iio N).ncard : ℝ) / N) atTop (𝓝 0) ∧
      ∃ S : ℕ → Set (ℕ → ℝ), (∀ n, MeasurableSet (S n)) ∧
        Tendsto (fun n => uniformParameters[ℕ].real (S n)) atTop (𝓝 1) ∧
        ∀ y : ℕ → ℕ → ℝ, (∀ᶠ n in atTop ⊓ 𝓟 J, y n ∈ S n) →
          ∀ {l : Filter ℕ} [l.NeBot] {Λ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)}
            {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}, l ≤ atTop ⊓ 𝓟 J → Tendsto Λ l (𝓝 Γ) →
            (∀ n, (Λ n).toMeasure = perturbedPerceptronOverlapLaw[n, M n, g, s n, y n]) →
            IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) ∧
            ∀ p, IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p →
              ((α * monotonePathRecursion g 1 p : ℝ) : EReal) + isingEntropy p =
                perceptronParisiValue g α := by
  obtain ⟨J, hJ, S, hS, hS1, h⟩ := exists_sizes_forall_limiting_family_overlap_isMinimizer
    (ν := Measure.dirac ()) hx hxα hMx (fun _ => hf) (fun _ => hfc) hs hst hs4 hs2
  obtain ⟨S', hS', hS1', hSS⟩ := exists_measurableSet_uniformParameters_of_unit hS hS1
  refine ⟨J, hJ, S', hS', hS1', fun y hy {l _ Λ Γ} hl hlim hΛ => ?_⟩
  simpa [randomPerceptronParisiValue_const] using
    h (fun n => (fun _ => (), y n)) (hy.mono fun n hn => hSS n _ hn) hl hlim hΛ

/-- **If the minimizer is unique, the overlap converges.** In the situation of
`exists_sizes_forall_limiting_overlap_isMinimizer`, assume that every minimizer in the Parisi
formula is almost everywhere equal to the path `p₀`. Then the laws of the overlap array of the
perturbed model converge along `J`, at all good parameters, to the Ghirlanda–Guerra law with the
quantile path `p₀`. The uniqueness is a hypothesis. For small `α` it is proved in
`ReplicaSymmetricMinimizer.lean`. -/
theorem exists_sizes_forall_tendsto_overlapLaw_of_unique {x : ℕ → ℝ} (hx : Monotone x)
    (hxα : Tendsto (fun n => x (n + 1) - x n) atTop (𝓝 α)) {R : ℝ}
    (hMx : ∀ n, |(M n : ℝ) - x n| ≤ R) (hf : ContDiff ℝ 3 g) (hfc : HasCompactSupport g)
    (hs : ∀ n, 0 ≤ s n) (hst : Tendsto s atTop atTop)
    (hs4 : Tendsto (fun n : ℕ => (n : ℝ) / s n ^ 4) atTop (𝓝 0))
    (hs2 : Tendsto (fun n => s (n + 1) ^ 2 - s n ^ 2) atTop (𝓝 0)) {p₀ : ℝ → ℝ}
    (hp₀ : IsMonotonePath 1 p₀)
    (huniq : ∀ p, IsMonotonePath 1 p → ((α * monotonePathRecursion g 1 p : ℝ) : EReal) +
      isingEntropy p = perceptronParisiValue g α → p =ᵐ[volume.restrict (Ioo 0 1)] p₀) :
    ∃ Γ₀ : ProbabilityMeasure (ℕ → ℕ → ℝ),
      IsGhirlandaGuerraOverlapLaw 1 (Γ₀ : Measure (ℕ → ℕ → ℝ)) ∧
      IsQuantilePath (Γ₀ : Measure (ℕ → ℕ → ℝ)) p₀ ∧
      ∃ J : Set ℕ, Tendsto (fun N : ℕ => ((Jᶜ ∩ Iio N).ncard : ℝ) / N) atTop (𝓝 0) ∧
        ∃ S : ℕ → Set (ℕ → ℝ), (∀ n, MeasurableSet (S n)) ∧
          Tendsto (fun n => uniformParameters[ℕ].real (S n)) atTop (𝓝 1) ∧
          ∀ y : ℕ → ℕ → ℝ, (∀ᶠ n in atTop ⊓ 𝓟 J, y n ∈ S n) →
            ∀ {Λ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)},
              (∀ n, (Λ n).toMeasure = perturbedPerceptronOverlapLaw[n, M n, g, s n, y n]) →
              Tendsto Λ (atTop ⊓ 𝓟 J) (𝓝 Γ₀) := by
  obtain ⟨J, hJ, S, hS, hS1, h⟩ := exists_sizes_forall_limiting_overlap_isMinimizer hx hxα hMx hf
    hfc hs hst hs4 hs2
  obtain ⟨Γ₀, hΓ₀, hq₀⟩ := hp₀.exists_isGhirlandaGuerraOverlapLaw
  refine ⟨Γ₀, hΓ₀, hq₀, J, hJ, S, hS, hS1, fun y hy {Λ} hΛ =>
    tendsto_overlapLaw_of_forall_isQuantilePath hΓ₀ hq₀ hΛ fun U Γ hU hlim => ?_⟩
  obtain ⟨hΓ, hmin⟩ := h y hy hU hlim hΛ
  exact ⟨hΓ, fun p hp => huniq p hp.isMonotonePath (hmin p hp)⟩

omit [MeasurableSpace Θ] [Finite Θ] [MeasurableSingletonClass Θ] in
/-- The mean of `(R₁₂ - q)²` in terms of the quantile path. -/
theorem IsQuantilePath.integral_sq_sub_eq {Γ : Measure (ℕ → ℕ → ℝ)} {p : ℝ → ℝ}
    (hp : IsQuantilePath Γ p) (q : ℝ) :
    ∫ R, (R 0 1 - q) ^ 2 ∂Γ = ∫ u in (0 : ℝ)..1, (p u - q) ^ 2 :=
  (hp.integral_comp (φ := fun x => (x - q) ^ 2)
    (Continuous.stronglyMeasurable (by fun_prop))).symm

/-- The mean of `(R₁₂ - q)²` for two replicas of the perturbed model converges along each filter
along which the laws of the overlap array converge. -/
theorem tendsto_integral_sq_overlap_sub (hg : Measurable g) {l : Filter ℕ} [l.NeBot]
    {y : ℕ → ℕ → ℝ} {Λ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} (hlim : Tendsto Λ l (𝓝 Γ))
    (hΛ : ∀ n, (Λ n).toMeasure = perturbedPerceptronOverlapLaw[n, M n, g, s n, y n]) (q : ℝ) :
    Tendsto (fun n => ∫ R, (R 0 1 - q) ^ 2 ∂perturbedPerceptronOverlapLaw[n, M n, g, s n, y n]) l
      (𝓝 (∫ R, (R 0 1 - q) ^ 2 ∂(Γ : Measure (ℕ → ℕ → ℝ)))) := by
  refine (ProbabilityMeasure.tendsto_integral_of_ae_abs_le hlim (g := fun R => (R 0 1 - q) ^ 2)
    (K := (1 + |q|) ^ 2) (by fun_prop) (.of_forall fun n => ?_)).2.congr fun n => by rw [hΛ n]
  rw [hΛ n]
  filter_upwards [(isProbabilityMeasure_familyOverlapLaw_and_ae_mem (f := fun _ : Unit => g)
    (fun _ => hg) n (fun _ : Fin (M n) => ()) (s n) (y n)).2] with R hR
  have h := hR 0 trivial 1 trivial
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨by linarith [le_abs_self q, h.1],
    by linarith [neg_abs_le q, h.2]⟩) 2

/-- **If the minimizer is unique and constant, the overlap concentrates.** In the situation of
`exists_sizes_forall_limiting_overlap_isMinimizer`, assume that every minimizer in the Parisi
formula is almost everywhere equal to the constant `q`. Then the mean of `(R₁₂ - q)²` for two
replicas of the perturbed model tends to `0` along `J`, at all good parameters. The uniqueness among
all monotone paths is a hypothesis. It holds for small `α`, see
`exists_const_sizes_forall_tendsto_integral_sq_overlap_sub_of_abs_le`. -/
theorem exists_sizes_forall_tendsto_integral_sq_overlap_sub {x : ℕ → ℝ}
    (hx : Monotone x) (hxα : Tendsto (fun n => x (n + 1) - x n) atTop (𝓝 α)) {R : ℝ}
    (hMx : ∀ n, |(M n : ℝ) - x n| ≤ R) (hf : ContDiff ℝ 3 g) (hfc : HasCompactSupport g)
    (hs : ∀ n, 0 ≤ s n) (hst : Tendsto s atTop atTop)
    (hs4 : Tendsto (fun n : ℕ => (n : ℝ) / s n ^ 4) atTop (𝓝 0))
    (hs2 : Tendsto (fun n => s (n + 1) ^ 2 - s n ^ 2) atTop (𝓝 0)) {q : ℝ} (hq : q ∈ Icc 0 1)
    (huniq : ∀ p, IsMonotonePath 1 p → ((α * monotonePathRecursion g 1 p : ℝ) : EReal) +
      isingEntropy p = perceptronParisiValue g α → ∀ᵐ u ∂volume.restrict (Ioo 0 1), p u = q) :
    ∃ J : Set ℕ, Tendsto (fun N : ℕ => ((Jᶜ ∩ Iio N).ncard : ℝ) / N) atTop (𝓝 0) ∧
      ∃ S : ℕ → Set (ℕ → ℝ), (∀ n, MeasurableSet (S n)) ∧
        Tendsto (fun n => uniformParameters[ℕ].real (S n)) atTop (𝓝 1) ∧
        ∀ y : ℕ → ℕ → ℝ, (∀ᶠ n in atTop ⊓ 𝓟 J, y n ∈ S n) →
          Tendsto (fun n => ∫ R, (R 0 1 - q) ^ 2
            ∂perturbedPerceptronOverlapLaw[n, M n, g, s n, y n]) (atTop ⊓ 𝓟 J) (𝓝 0) := by
  have hfm := hf.continuous.measurable
  obtain ⟨Γ₀, -, hq₀, J, hJ, S, hS, hS1, h⟩ := exists_sizes_forall_tendsto_overlapLaw_of_unique
    hx hxα hMx hf hfc hs hst hs4 hs2 (p₀ := fun _ => q) (.const hq) huniq
  refine ⟨J, hJ, S, hS, hS1, fun y hy => ?_⟩
  have hpm (n : ℕ) := isProbabilityMeasure_familyOverlapLaw_and_ae_mem (f := fun _ : Unit => g)
    (fun _ => hfm) n (fun _ : Fin (M n) => ()) (s n) (y n)
  have hlim := h y hy (Λ := fun n => ⟨_, (hpm n).1⟩) fun n => rfl
  rcases (atTop ⊓ 𝓟 J).eq_or_neBot with hbot | _
  · rw [hbot]; exact tendsto_bot
  · simpa [hq₀.integral_sq_sub_eq q] using tendsto_integral_sq_overlap_sub hfm hlim (fun _ => rfl) q

end SpinGlasses

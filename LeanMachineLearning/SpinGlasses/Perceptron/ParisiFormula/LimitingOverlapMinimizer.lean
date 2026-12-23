/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.DensityOneGoodSets
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreeEnergyLimit
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathFunctionalSemicontinuity

/-!
# Limiting overlaps of the perceptron minimize the Parisi formula

The free energy per spin of the Ising perceptron converges to the infimum of `α V(p) + S(p)` over
the monotone paths `p`. This file proves that the limits of the overlap laws of the perturbed model
attain this infimum, for most sizes. There are a set `J` of numbers of spins, with density one, and
sets of parameters of the perturbation, with probability tending to `1`, such that every weak limit
of the laws of the overlap array along `J`, at parameters in these sets, has the Ghirlanda–Guerra
identities and a quantile path which is a minimizer.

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

* `SpinGlasses.exists_sizes_forall_limiting_overlap_isMinimizer`: limiting overlaps are minimizers.
* `SpinGlasses.exists_sizes_forall_tendsto_overlapLaw_of_unique`: if the minimizer is unique, the
  overlap laws converge.
* `SpinGlasses.exists_sizes_forall_tendsto_integral_sq_overlap_sub`: if the minimizer is unique and
  constant, the overlap concentrates.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Topology Set Asymptotics
open scoped Matrix NNReal

namespace SpinGlasses

open scoped IsingPerturbation

variable {f : ℝ → ℝ} {α : ℝ} {M : ℕ → ℕ} {s : ℕ → ℝ}

/-- **A bounded number of patterns does not change the limit.** Let the overlap laws of the
perturbed perceptrons with `M k` and with `M' k` patterns, at the same parameters, converge to `Γ`
and to `Γ'`. If `|M k - M' k|` is bounded and both limits have the Ghirlanda–Guerra identities, then
`Γ = Γ'`. -/
theorem eq_of_tendsto_perturbedPerceptronOverlapLaw_of_le_add {N M M' : ℕ → ℕ} {R : ℕ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) {y : ℕ → ℕ → ℝ}
    (hM : ∀ k, M k ≤ M' k + R) (hM' : ∀ k, M' k ≤ M k + R)
    {Λ Λ' : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)} {Γ Γ' : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ k, (Λ k).toMeasure = perturbedPerceptronOverlapLaw[N k, M k, f, s k, y k])
    (hΛ' : ∀ k, (Λ' k).toMeasure = perturbedPerceptronOverlapLaw[N k, M' k, f, s k, y k])
    (hlim : Tendsto Λ atTop (𝓝 Γ)) (hlim' : Tendsto Λ' atTop (𝓝 Γ'))
    (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    (hΓ' : IsGhirlandaGuerraOverlapLaw 1 (Γ' : Measure (ℕ → ℕ → ℝ))) : Γ = Γ' := by
  wlog hfreq : ∃ᶠ k in atTop, M k ≤ M' k generalizing M M' Λ Λ' Γ Γ'
  · refine (this hM' hM hΛ' hΛ hlim' hlim hΓ' hΓ (Eventually.frequently ?_)).symm
    exact (not_frequently.1 hfreq).mono fun k hk => (not_le.1 hk).le
  -- the difference is constant along a subsequence
  obtain ⟨d, hd⟩ : ∃ d, ∃ᶠ k in atTop, M' k = M k + d := by
    by_contra! hcon
    refine hfreq (((Finset.range (R + 1)).eventually_all.2 fun d _ =>
      hcon d).mono fun k hk hle => ?_)
    exact hk (M' k - M k) (Finset.mem_range.2 (by have := hM' k; omega)) (by omega)
  obtain ⟨φ, hφ, hφd⟩ := extraction_of_frequently_atTop hd
  exact (eq_of_tendsto_overlapArray_patterns_add d hf hB (N := N ∘ φ) (M := M ∘ φ)
    (Q := fun k => tensorField[N (φ k)])
    (H := fun k q σ => perturbation[N (φ k), s (φ k), y (φ k), σ, q])
    (fun k => measurable_perturbation (s (φ k)) (y (φ k)))
    (hlim'.comp hφ.tendsto_atTop) (hlim.comp hφ.tendsto_atTop) hΓ
    (fun k => by simp only [comp_apply]; rw [hΛ' (φ k), hφd k]) fun k => hΛ (φ k)).symm

/-- **Closed sets without minimizers keep a distance from the infimum.** If the closed set `C` of
laws contains no Ghirlanda–Guerra law whose quantile path is a minimizer, then the functional is
larger than the infimum plus some `t > 0` at all Ghirlanda–Guerra laws in `C`. -/
theorem exists_pos_forall_lt_add_isingEntropy (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) {C : Set (ProbabilityMeasure (ℕ → ℕ → ℝ))} (hC : IsClosed C)
    (hmin : ∀ Γ ∈ C, IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) →
      ∀ p, IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p →
        ¬((α * monotonePathRecursion f 1 p : ℝ) : EReal) + isingEntropy p ≤
          perceptronParisiValue f α) :
    ∃ t > 0, ∀ Γ ∈ C, IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) →
      ∀ p, IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p →
        ¬((α * monotonePathRecursion f 1 p : ℝ) : EReal) + isingEntropy p ≤
          ((perceptronParisiValue f α + t : ℝ) : EReal) := by
  by_contra! hcon
  choose Γ hΓC hΓ p hp hle using fun n : ℕ => hcon _ (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  let := TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure (ℕ → ℕ → ℝ))
  obtain ⟨Γ', hΓ', φ, hφ, hlim⟩ :=
    (isCompact_setOf_isGhirlandaGuerraOverlapLaw 1).tendsto_subseq hΓ
  obtain ⟨p', hp'⟩ := exists_isQuantilePath hΓ'
  refine hmin Γ' (hC.mem_of_tendsto hlim (.of_forall fun n => hΓC _)) hΓ' p' hp' ?_
  refine add_isingEntropy_le_of_tendsto_overlapLaw hf hO hlim (fun n => hp (φ n)) hp'
    (c := fun n => _) ?_ (.of_forall fun n => hle (φ n))
  simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop).const_add
    (perceptronParisiValue f α)

/-- **Markov's inequality for the increments.** If the mean of the increments is close to the
variational value, then the increments are close to it at most parameters. -/
theorem eventually_measureReal_le_cavityIncrement_le {N M : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hα : Tendsto (fun i => ((M i + 2 : ℕ) : ℝ) / N i) atTop (𝓝 α)) (hf : ContDiff ℝ 3 f)
    (hfc : HasCompactSupport f) {s s' : ℕ → ℝ} (hs : ∀ i, 0 ≤ s i) (hs' : ∀ i, 0 ≤ s' i)
    (hst : Tendsto s atTop atTop) (hMs : Tendsto (fun i => M i / s i ^ 4) atTop (𝓝 0))
    (hss : Tendsto (fun i => s' i ^ 2 - s i ^ 2) atTop (𝓝 0))
    (hsN : Tendsto (fun i => s i ^ 2 / ((N i : ℝ) + 1)) atTop (𝓝 0)) {t η : ℝ} (ht : 0 < t)
    (hη : 0 < η)
    (hle : ∀ i, ∫ y, cavityIncrement[N i, M i, f, α, s i, s' i, y] ∂uniformParameters[ℕ] ≤
      perceptronParisiValue f α + η) :
    ∀ᶠ i in atTop, uniformParameters[ℕ].real {y | perceptronParisiValue f α + 2 * t ≤
      cavityIncrement[N i, M i, f, α, s i, s' i, y]} ≤ 2 * η / t := by
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf.continuous
  filter_upwards [eventually_le_integral_min_increments hN hα hf hfc hs hs' hst hMs hss hsN
    (le_add_of_nonneg_right ht.le) hη, hN.eventually_ne_atTop 0] with i hi hNi
  have h1 := integrable_cavityIncrement hNi (M i) hf.continuous.measurable hB α (hs i) (hs' i)
  have h2 := h1.inf (integrable_const (perceptronParisiValue f α + t))
  have h3 := mul_meas_ge_le_integral_of_nonneg (.of_forall fun y => sub_nonneg.2 (min_le_left _ _))
    (h1.sub h2) t
  rw [le_div_iff₀ ht, mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono fun y hy => ?_) ht.le).trans (h3.trans ?_)
  · have h4 := min_le_right cavityIncrement[N i, M i, f, α, s i, s' i, y]
      (perceptronParisiValue f α + t)
    change t ≤ _ - min _ _
    linarith [Set.mem_ofPred_eq ▸ hy]
  · exact (integral_sub h1 h2).trans_le ((sub_le_sub (hle i) hi).trans_eq (by ring))

/-- A bounded change of the natural number `m k` and a constant do not change the limit of
`m k / d k` if `d k → ∞`. -/
private theorem tendsto_add_div_of_le_add {m m' : ℕ → ℕ} {d : ℕ → ℝ} {a : ℝ} {R : ℕ}
    (hd : Tendsto d atTop atTop) (hm : Tendsto (fun k => (m k : ℝ) / d k) atTop (𝓝 a))
    (h : ∀ k, m' k ≤ m k + R) (h' : ∀ k, m k ≤ m' k + R) (c : ℕ) :
    Tendsto (fun k => ((m' k + c : ℕ) : ℝ) / d k) atTop (𝓝 a) := by
  refine hm.div_of_abs_sub_le hd (R := R + c) fun k => ?_
  have h1 : (m' k : ℝ) ≤ m k + R := by exact_mod_cast h k
  have h2 : (m k : ℝ) ≤ m' k + R := by exact_mod_cast h' k
  have h3 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  push_cast
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The increments at a nearby number of patterns bound the functional.** Consider perturbed
perceptrons with `N k → ∞` spins and `M k` patterns, `M k / N k → α`, and numbers `m k` with
`|m k - M k| ≤ R`. There are measurable sets `S k` of parameters, whose probability tends to `1`,
with the following property. Assume that eventually `y k ∈ S k`, the overlap law with `M k` patterns
is in the closed set `C`, and the increment with `m k` patterns is at most `c`. Then `C` contains a
Ghirlanda–Guerra law with `α V(p) + S(p) ≤ c` at its quantile paths `p`. -/
theorem exists_good_parameters_exists_mem_add_isingEntropy_le {N M m : ℕ → ℕ} {R : ℕ}
    (hN : Tendsto N atTop atTop) (hα : Tendsto (fun k => (M k : ℝ) / N k) atTop (𝓝 α))
    (hm : ∀ k, m k ≤ M k + R) (hm' : ∀ k, M k ≤ m k + R) (hf : ContDiff ℝ 3 f)
    (hfc : HasCompactSupport f) {s s' : ℕ → ℝ} (hs : ∀ k, 0 ≤ s k) (hs' : ∀ k, 0 ≤ s' k)
    (hst : Tendsto s atTop atTop) (hMs : Tendsto (fun k => M k / s k ^ 4) atTop (𝓝 0))
    (hss : Tendsto (fun k => s' k ^ 2 - s k ^ 2) atTop (𝓝 0))
    (hsN : Tendsto (fun k => s k ^ 2 / ((N k : ℝ) + 1)) atTop (𝓝 0)) :
    ∃ S : ℕ → Set (ℕ → ℝ), (∀ k, MeasurableSet (S k)) ∧
      Tendsto (fun k => uniformParameters[ℕ].real (S k)) atTop (𝓝 1) ∧
      ∀ {y : ℕ → ℕ → ℝ} {Λ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)}
        {C : Set (ProbabilityMeasure (ℕ → ℕ → ℝ))} {c : ℝ}, IsClosed C →
        (∀ k, (Λ k).toMeasure = perturbedPerceptronOverlapLaw[N k, M k, f, s k, y k]) →
        (∀ᶠ k in atTop, y k ∈ S k ∧ Λ k ∈ C ∧ cavityIncrement[N k, m k, f, α, s k, s' k, y k] ≤ c) →
        ∃ Γ ∈ C, IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) ∧
          ∀ p, IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p →
            ((α * monotonePathRecursion f 1 p : ℝ) : EReal) + isingEntropy p ≤ c := by
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf.continuous
  have hfm := hf.continuous.measurable
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hfc hf (by norm_num)
  have hgood {m' : ℕ → ℕ} (h : ∀ k, m' k ≤ M k + R) (h' : ∀ k, M k ≤ m' k + R) :=
    exists_good_parameters_forall_add_isingEntropy_le hN
      (tendsto_add_div_of_le_add (tendsto_natCast_atTop_atTop.comp hN) hα h h' 2) hf hfc hs hs' hst
      (tendsto_add_div_of_le_add ((tendsto_pow_atTop four_ne_zero).comp hst) hMs h h' 0) hss hsN
  obtain ⟨S, hS, hS1, hSg⟩ := hgood hm hm'
  obtain ⟨S', hS', hS1', hSg'⟩ := hgood (m' := M) (fun _ => Nat.le_add_right _ _)
    fun _ => Nat.le_add_right _ _
  refine ⟨fun k => S k ∩ S' k, fun k => (hS k).inter (hS' k),
    tendsto_measureReal_inter_of_tendsto_univ (by simp) hS' hS1 hS1', fun {y Λ C c} hC hΛ hy => ?_⟩
  obtain ⟨Λ', hΛ'⟩ : ∃ Λ' : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ),
      ∀ k, (Λ' k).toMeasure = perturbedPerceptronOverlapLaw[N k, m k, f, s k, y k] :=
    ⟨fun k => ⟨_, (isProbabilityMeasure_perturbedPerceptronOverlapLaw_and_ae_mem (N k) (m k) hfm
      (s k) (y k)).1⟩, fun k => rfl⟩
  -- limits of the overlap laws with `M k` and with `m k` patterns along a subsequence
  obtain ⟨θ, Γ, hθ, hlim⟩ := exists_tendsto_subseq_perturbedPerceptronOverlapLaw hfm hΛ
  obtain ⟨θ', Γ', hθ', hlim'⟩ := exists_tendsto_subseq_perturbedPerceptronOverlapLaw
    (N := N ∘ θ) (M := m ∘ θ) (s := s ∘ θ) (y := y ∘ θ) (Λ := Λ' ∘ θ) hfm fun k => hΛ' (θ k)
  have hφ := (hθ.comp hθ').tendsto_atTop
  have hlim₁ := hlim.comp hθ'.tendsto_atTop
  obtain ⟨hΓ, -⟩ := hSg' y (hy.mono fun k h => h.1.2) hφ (tendsto_map'_iff.2 hlim₁) hΛ
  obtain ⟨hΓ', hΓ'c⟩ := hSg y (hy.mono fun k h => h.1.1) hφ (tendsto_map'_iff.2 hlim') hΛ'
  obtain rfl : Γ = Γ' := eq_of_tendsto_perturbedPerceptronOverlapLaw_of_le_add hL hB
    (N := N ∘ θ ∘ θ') (M := M ∘ θ ∘ θ') (M' := m ∘ θ ∘ θ') (s := s ∘ θ ∘ θ') (y := y ∘ θ ∘ θ')
    (fun k => hm' _) (fun k => hm _) (fun k => hΛ _) (fun k => hΛ' _) hlim₁ hlim' hΓ hΓ'
  exact ⟨Γ, hC.mem_of_tendsto hlim₁ (hφ.eventually (hy.mono fun k h => h.2.1)), hΓ, fun p hp =>
    hΓ'c p hp c (Eventually.frequently (Eventually.filter_mono hφ (hy.mono fun k h => h.2.2)))⟩

/-- **Tight increments force the overlap to be near the minimizers.** Let the closed set `C`
contain no Ghirlanda–Guerra law of a minimizer. For every `δ > 0` there is `η > 0` such that for
every radius `R` and all large `n` the following holds. If the mean increment at `n` spins and at
some number `m` of patterns with `|m - M n| ≤ R` is at most the variational value plus `η`, then the
overlap law with `M n` patterns is in `C` with probability less than `δ` in the parameters. -/
theorem exists_pos_forall_eventually_measureReal_overlapLaw_mem_lt
    (hM : Tendsto (fun n : ℕ => (M n : ℝ) / n) atTop (𝓝 α)) (hf : ContDiff ℝ 3 f)
    (hfc : HasCompactSupport f) (hs : ∀ n, 0 ≤ s n) (hst : Tendsto s atTop atTop)
    (hs4 : Tendsto (fun n : ℕ => (n : ℝ) / s n ^ 4) atTop (𝓝 0))
    (hs2 : Tendsto (fun n => s (n + 1) ^ 2 - s n ^ 2) atTop (𝓝 0))
    {Λ : ℕ → (ℕ → ℝ) → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ n y, (Λ n y).toMeasure = perturbedPerceptronOverlapLaw[n, M n, f, s n, y])
    {C : Set (ProbabilityMeasure (ℕ → ℕ → ℝ))} (hC : IsClosed C)
    (hmin : ∀ Γ ∈ C, IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) →
      ∀ p, IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p →
        ¬((α * monotonePathRecursion f 1 p : ℝ) : EReal) + isingEntropy p ≤
          perceptronParisiValue f α) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ R : ℕ, ∀ᶠ n in atTop, ∀ m, m ≤ M n + R → M n ≤ m + R →
      ∫ y, cavityIncrement[n, m, f, α, s n, s (n + 1), y] ∂uniformParameters[ℕ] ≤
        perceptronParisiValue f α + η →
      uniformParameters[ℕ].real {y | Λ n y ∈ C} < δ := by
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨t, ht, hCt⟩ := exists_pos_forall_lt_add_isingEntropy (α := α) hf.continuous.measurable
    (isBigO_one_add_abs_of_forall_abs_le hB) hC hmin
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
  obtain ⟨S, hS, hS1, hSg⟩ := exists_good_parameters_exists_mem_add_isingEntropy_le hn hMn hm hm' hf
    hfc (fun k => hs (n k)) (fun k => hs (n k + 1)) (hst.comp hn) hMs (hs2.comp hn) hsn
  -- good parameters at which the overlap law is in `C` and the increment is small
  have hy : ∀ᶠ k in atTop, ∃ y, y ∈ S k ∧ Λ (n k) y ∈ C ∧
      cavityIncrement[n k, m k, f, α, s (n k), s (n k + 1), y] ≤ perceptronParisiValue f α + t := by
    filter_upwards [hS1.eventually_const_lt (sub_lt_self 1 (half_pos hδ)),
      eventually_measureReal_le_cavityIncrement_le hn
        (tendsto_add_div_of_le_add (tendsto_natCast_atTop_atTop.comp hn) hMn hm hm' 2) hf hfc
        (fun k => hs (n k)) (fun k => hs (n k + 1)) (hst.comp hn)
        (tendsto_add_div_of_le_add ((tendsto_pow_atTop four_ne_zero).comp (hst.comp hn)) hMs hm hm'
          0) (hs2.comp hn) hsn (half_pos ht) (by positivity) hle] with k h1 h2
    by_contra! hcon
    have h3 : {y | Λ (n k) y ∈ C} ⊆ (S k)ᶜ ∪ {y | perceptronParisiValue f α + 2 * (t / 2) ≤
        cavityIncrement[n k, m k, f, α, s (n k), s (n k + 1), y]} := fun y hyC =>
      (em (y ∈ S k)).elim (fun hyS => .inr (by
        rw [mul_div_cancel₀ t two_ne_zero]; exact (hcon y hyS hyC).le)) .inl
    have h4 := (hδle k).trans ((measureReal_mono h3).trans (measureReal_union_le _ _))
    rw [probReal_compl_eq_one_sub (hS k)] at h4
    have h5 : 2 * (t * δ / 8) / (t / 2) = δ / 2 := by field_simp; ring
    linarith
  obtain ⟨y, hy⟩ := hy.choice
  obtain ⟨Γ, hΓC, hΓ, hΓc⟩ := hSg hC (fun k => hΛ (n k) (y k)) hy
  obtain ⟨p, hp⟩ := exists_isQuantilePath hΓ
  exact hCt Γ hΓC hΓ p hp (hΓc p hp)

/-- **The overlap laws are near the minimizers for most sizes.** Let the closed set `C` contain no
Ghirlanda–Guerra law of a minimizer. Then for all `δ > 0` the set of the sizes `n` at which the
overlap law is in `C` with probability at least `δ` in the parameters has density zero. The number
`M n` of patterns is at a bounded distance from a nondecreasing real sequence `x` with
`x (n + 1) - x n → α`. -/
theorem eventually_ncard_measureReal_overlapLaw_mem_le (hα : 0 ≤ α) {x : ℕ → ℝ} (hx : Monotone x)
    (hxα : Tendsto (fun n => x (n + 1) - x n) atTop (𝓝 α)) {R : ℝ}
    (hMx : ∀ n, |(M n : ℝ) - x n| ≤ R) (hf : ContDiff ℝ 3 f) (hfc : HasCompactSupport f)
    (hs : ∀ n, 0 ≤ s n) (hst : Tendsto s atTop atTop)
    (hs4 : Tendsto (fun n : ℕ => (n : ℝ) / s n ^ 4) atTop (𝓝 0))
    (hs2 : Tendsto (fun n => s (n + 1) ^ 2 - s n ^ 2) atTop (𝓝 0))
    {Λ : ℕ → (ℕ → ℝ) → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ n y, (Λ n y).toMeasure = perturbedPerceptronOverlapLaw[n, M n, f, s n, y])
    {C : Set (ProbabilityMeasure (ℕ → ℕ → ℝ))} (hC : IsClosed C)
    (hmin : ∀ Γ ∈ C, IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) →
      ∀ p, IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p →
        ¬((α * monotonePathRecursion f 1 p : ℝ) : EReal) + isingEntropy p ≤
          perceptronParisiValue f α) {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') :
    ∀ᶠ N : ℕ in atTop,
      (({n | δ ≤ uniformParameters[ℕ].real {y | Λ n y ∈ C}} ∩ Iio N).ncard : ℝ) ≤ δ' * N := by
  have hxn := Tendsto.div_natCast_of_tendsto_sub hxα
  have hM := hxn.div_of_abs_sub_le tendsto_natCast_atTop_atTop hMx
  obtain ⟨η, hη, hgood⟩ := exists_pos_forall_eventually_measureReal_overlapLaw_mem_lt hM hf hfc hs
    hst hs4 hs2 hΛ hC hmin hδ
  obtain ⟨F, B, hFB, hFΔ, hF, hFs⟩ := exists_averaged_free_energy hf hfc α hs hst hs4 hs2
  -- the centre of the window, shifted such that it is nonnegative
  have hx0 (n : ℕ) : 0 ≤ x n + |x 0| := by linarith [neg_abs_le (x 0), hx n.zero_le]
  have hfloor : Tendsto (fun n : ℕ => (⌊x n + |x 0|⌋₊ : ℝ) / n) atTop (𝓝 α) := by
    refine hxn.div_of_abs_sub_le tendsto_natCast_atTop_atTop (R := |x 0| + 1) fun n => ?_
    have h1 := Nat.floor_le (hx0 n)
    have h2 := Nat.lt_floor_add_one (x n + |x 0|)
    exact abs_le.2 ⟨by linarith [abs_nonneg (x 0)], by linarith⟩
  have hup (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * F n ⌊x n + |x 0|⌋₊ ≤ perceptronParisiValue f α + ε := by
    filter_upwards [(tendsto_integral_perceptronFreeEnergy_of_contDiff hf hfc hα
      hfloor).eventually_le_const (lt_add_of_pos_right _ (by positivity : 0 < ε / 3)),
      (Tendsto.div_natCast_of_tendsto_sub (u := fun n => s n ^ 2) hs2).eventually_le_const
        (by positivity : 0 < ε / 3), (tendsto_const_div_atTop_nhds_zero_nat
          (2 * B)).eventually_le_const (by positivity : 0 < ε / 3), eventually_ne_atTop 0]
      with n h1 h2 h3 hn0
    have h4 := mul_le_mul_of_nonneg_left (hFs n hn0 ⌊x n + |x 0|⌋₊)
      (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) n))
    rw [mul_add, mul_add, inv_mul_eq_div _ (s n ^ 2), inv_mul_eq_div _ (2 * B)] at h4
    linarith
  obtain ⟨R₁, hR₁⟩ := exists_radius_eventually_ncard_le_mul (P := perceptronParisiValue f α) rfl hFB
    hF (x := fun n => x n + |x 0|) (fun _ _ h => add_le_add_left (hx h) _) (hx0 0)
    (by simpa using hxα) hup hη (half_pos hδ')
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

/-- The functional has the same value at all quantile paths of a law. -/
theorem IsQuantilePath.add_isingEntropy_eq (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    {Γ : Measure (ℕ → ℕ → ℝ)} {p p' : ℝ → ℝ} (hp : IsQuantilePath Γ p) (hp' : IsQuantilePath Γ p') :
    ((α * monotonePathRecursion f 1 p : ℝ) : EReal) + isingEntropy p =
      ((α * monotonePathRecursion f 1 p' : ℝ) : EReal) + isingEntropy p' := by
  rw [monotonePathRecursion_congr_ae hf hO hp.isMonotonePath hp'.isMonotonePath (hp.ae_eq hp'),
    isingEntropy_congr_ae (hp.ae_eq hp')]

/-- Every monotone path `p : (0, 1) → [0, 1]` is the quantile path of an overlap law with the
Ghirlanda–Guerra identities. -/
theorem IsMonotonePath.exists_isGhirlandaGuerraOverlapLaw {p : ℝ → ℝ} (hp : IsMonotonePath 1 p) :
    ∃ Γ : ProbabilityMeasure (ℕ → ℕ → ℝ), IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure _) ∧
      IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p := by
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  obtain ⟨Γ, hΓ, h⟩ := SpinGlasses.exists_isGhirlandaGuerraOverlapLaw (q := 1)
    (ζ := ⟨(volume.restrict (Ioo (0 : ℝ) 1)).map p,
      (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).2 inferInstance⟩)
    ((ae_map_iff hp.aemeasurable measurableSet_Icc).2
      ((ae_restrict_mem measurableSet_Ioo).mono hp.mem_Icc))
  refine ⟨Γ, hΓ, hp, ?_⟩
  rw [← ProbabilityMeasure.toMeasure_map, h]
  rfl

/-- The overlap laws of minimizers form a closed set. -/
theorem isClosed_setOf_overlapLaw_isMinimizer (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (α : ℝ) : IsClosed {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ) |
      IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) ∧
      ∀ p, IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p →
        ((α * monotonePathRecursion f 1 p : ℝ) : EReal) + isingEntropy p ≤
          perceptronParisiValue f α} := by
  refine IsSeqClosed.isClosed fun Γ Γ' hΓ hlim => ?_
  have hΓ' := (isCompact_setOf_isGhirlandaGuerraOverlapLaw 1).isClosed.mem_of_tendsto hlim
    (.of_forall fun n => (hΓ n).1)
  choose p hp using fun n => exists_isQuantilePath (hΓ n).1
  exact ⟨hΓ', fun p' hp' => add_isingEntropy_le_of_tendsto_overlapLaw hf hO hlim hp hp'
    tendsto_const_nhds (.of_forall fun n => (hΓ n).2 _ (hp n))⟩

/-- **Limiting overlaps minimize the Parisi formula.** Let `f` be three times continuously
differentiable with compact support, and let `α ≥ 0`. Consider the Ising perceptron with `n` spins
and `M n` patterns, where `M n` is at a bounded distance from a nondecreasing real sequence `x` with
`x (n + 1) - x n → α`, for example `M n = ⌊α n⌋`. Add the perturbation of strength `s n`, where
`s n → ∞`, `n / (s n)⁴ → 0` and `(s (n + 1))² - (s n)² → 0`. Then there are a set `J` of sizes,
whose complement has density zero, and measurable sets `S n` of parameters of the perturbation,
whose probability tends to `1`, such that the following holds for all parameters `y n ∈ S n`. Every
weak limit `Γ` along `J` of the laws of the overlap array of the perturbed model has the
Ghirlanda–Guerra identities, and its quantile path `p` attains the infimum in the Parisi formula:
`α V(p) + S(p) = 𝒫(α)`. -/
theorem exists_sizes_forall_limiting_overlap_isMinimizer (hα : 0 ≤ α) {x : ℕ → ℝ} (hx : Monotone x)
    (hxα : Tendsto (fun n => x (n + 1) - x n) atTop (𝓝 α)) {R : ℝ}
    (hMx : ∀ n, |(M n : ℝ) - x n| ≤ R) (hf : ContDiff ℝ 3 f) (hfc : HasCompactSupport f)
    (hs : ∀ n, 0 ≤ s n) (hst : Tendsto s atTop atTop)
    (hs4 : Tendsto (fun n : ℕ => (n : ℝ) / s n ^ 4) atTop (𝓝 0))
    (hs2 : Tendsto (fun n => s (n + 1) ^ 2 - s n ^ 2) atTop (𝓝 0)) :
    ∃ J : Set ℕ, Tendsto (fun N : ℕ => ((Jᶜ ∩ Iio N).ncard : ℝ) / N) atTop (𝓝 0) ∧
      ∃ S : ℕ → Set (ℕ → ℝ), (∀ n, MeasurableSet (S n)) ∧
        Tendsto (fun n => uniformParameters[ℕ].real (S n)) atTop (𝓝 1) ∧
        ∀ y : ℕ → ℕ → ℝ, (∀ᶠ n in atTop ⊓ 𝓟 J, y n ∈ S n) →
          ∀ {l : Filter ℕ} [l.NeBot] {Λ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)}
            {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}, l ≤ atTop ⊓ 𝓟 J → Tendsto Λ l (𝓝 Γ) →
            (∀ n, (Λ n).toMeasure = perturbedPerceptronOverlapLaw[n, M n, f, s n, y n]) →
            IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) ∧
            ∀ p, IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p →
              ((α * monotonePathRecursion f 1 p : ℝ) : EReal) + isingEntropy p =
                perceptronParisiValue f α := by
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf.continuous
  have hfm := hf.continuous.measurable
  have hO := isBigO_one_add_abs_of_forall_abs_le hB
  obtain ⟨Λ₀, hΛ₀⟩ : ∃ Λ₀ : ℕ → (ℕ → ℝ) → ProbabilityMeasure (ℕ → ℕ → ℝ),
      ∀ n y, (Λ₀ n y).toMeasure = perturbedPerceptronOverlapLaw[n, M n, f, s n, y] :=
    ⟨fun n y => ⟨_, (isProbabilityMeasure_perturbedPerceptronOverlapLaw_and_ae_mem n (M n) hfm
      (s n) y).1⟩, fun n y => rfl⟩
  let := TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure (ℕ → ℕ → ℝ))
  -- the set of the laws of minimizers is closed and not empty
  have hcl := isClosed_setOf_overlapLaw_isMinimizer hfm hO α
  set A := {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ) |
    IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) ∧
      ∀ p, IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p →
        ((α * monotonePathRecursion f 1 p : ℝ) : EReal) + isingEntropy p ≤
          perceptronParisiValue f α} with hA
  have hne : A.Nonempty := by
    obtain ⟨p, hp, hpP⟩ := exists_isMonotonePath_eq_perceptronParisiValue hfm hO hα
    obtain ⟨Γ, hΓ, hΓp⟩ := hp.exists_isGhirlandaGuerraOverlapLaw
    exact ⟨Γ, hΓ, fun p' hp' => (hp'.add_isingEntropy_eq hfm hO hΓp).trans_le hpP.le⟩
  obtain ⟨J, hJ, S, hS, hS1, h⟩ := exists_compl_density_zero_and_measurableSet
    (μ := uniformParameters[ℕ]) (g := fun n y => Metric.infDist (Λ₀ n y) A)
    fun ε hε δ hδ δ' hδ' => eventually_ncard_measureReal_overlapLaw_mem_le hα hx hxα hMx hf hfc hs
      hst hs4 hs2 hΛ₀ (C := {Γ | ε ≤ Metric.infDist Γ A})
      (isClosed_le continuous_const (Metric.continuous_infDist_pt A))
      (fun Γ hΓC hΓ p hp hle => by
        have hΓA : Γ ∈ A := ⟨hΓ, fun p' hp' => (hp'.add_isingEntropy_eq hfm hO hp).trans_le hle⟩
        have h1 := Metric.infDist_zero_of_mem hΓA
        exact absurd hΓC (not_le.2 (h1.trans_lt hε))) hδ hδ'
  refine ⟨J, hJ, S, hS, hS1, fun y hy {l _ Λ Γ} hl hlim hΛ => ?_⟩
  have hΛeq (n : ℕ) : Λ n = Λ₀ n (y n) :=
    ProbabilityMeasure.toMeasure_injective ((hΛ n).trans (hΛ₀ n (y n)).symm)
  have hdist : Metric.infDist Γ A ≤ 0 := le_of_forall_pos_le_add fun ε hε => by
    rw [zero_add]
    exact le_of_tendsto (((Metric.continuous_infDist_pt A).tendsto Γ).comp hlim)
      ((Eventually.filter_mono hl (h y hy ε hε)).mono fun n hn => by
        simpa only [comp_apply, hΛeq n] using hn.le)
  have hΓA : Γ ∈ A := (hcl.mem_iff_infDist_zero hne).2 (hdist.antisymm Metric.infDist_nonneg)
  exact ⟨hΓA.1, fun p hp => (hΓA.2 p hp).antisymm
    (perceptronParisiValue_le_add_isingEntropy hfm hO hα hp.isMonotonePath)⟩

/-- **If the minimizer is unique, the overlap converges.** In the situation of
`exists_sizes_forall_limiting_overlap_isMinimizer`, assume that every minimizer in the Parisi
formula is almost everywhere equal to the path `p₀`. Then the laws of the overlap array of the
perturbed model converge along `J`, at all good parameters, to the Ghirlanda–Guerra law with the
quantile path `p₀`. The uniqueness is a hypothesis: this file does not prove it for any `f` and
`α`. -/
theorem exists_sizes_forall_tendsto_overlapLaw_of_unique (hα : 0 ≤ α) {x : ℕ → ℝ} (hx : Monotone x)
    (hxα : Tendsto (fun n => x (n + 1) - x n) atTop (𝓝 α)) {R : ℝ}
    (hMx : ∀ n, |(M n : ℝ) - x n| ≤ R) (hf : ContDiff ℝ 3 f) (hfc : HasCompactSupport f)
    (hs : ∀ n, 0 ≤ s n) (hst : Tendsto s atTop atTop)
    (hs4 : Tendsto (fun n : ℕ => (n : ℝ) / s n ^ 4) atTop (𝓝 0))
    (hs2 : Tendsto (fun n => s (n + 1) ^ 2 - s n ^ 2) atTop (𝓝 0)) {p₀ : ℝ → ℝ}
    (hp₀ : IsMonotonePath 1 p₀)
    (huniq : ∀ p, IsMonotonePath 1 p → ((α * monotonePathRecursion f 1 p : ℝ) : EReal) +
      isingEntropy p = perceptronParisiValue f α → p =ᵐ[volume.restrict (Ioo 0 1)] p₀) :
    ∃ Γ₀ : ProbabilityMeasure (ℕ → ℕ → ℝ),
      IsGhirlandaGuerraOverlapLaw 1 (Γ₀ : Measure (ℕ → ℕ → ℝ)) ∧
      IsQuantilePath (Γ₀ : Measure (ℕ → ℕ → ℝ)) p₀ ∧
      ∃ J : Set ℕ, Tendsto (fun N : ℕ => ((Jᶜ ∩ Iio N).ncard : ℝ) / N) atTop (𝓝 0) ∧
        ∃ S : ℕ → Set (ℕ → ℝ), (∀ n, MeasurableSet (S n)) ∧
          Tendsto (fun n => uniformParameters[ℕ].real (S n)) atTop (𝓝 1) ∧
          ∀ y : ℕ → ℕ → ℝ, (∀ᶠ n in atTop ⊓ 𝓟 J, y n ∈ S n) →
            ∀ {Λ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)},
              (∀ n, (Λ n).toMeasure = perturbedPerceptronOverlapLaw[n, M n, f, s n, y n]) →
              Tendsto Λ (atTop ⊓ 𝓟 J) (𝓝 Γ₀) := by
  obtain ⟨J, hJ, S, hS, hS1, h⟩ := exists_sizes_forall_limiting_overlap_isMinimizer hα hx hxα hMx hf
    hfc hs hst hs4 hs2
  obtain ⟨Γ₀, hΓ₀, hq₀⟩ := hp₀.exists_isGhirlandaGuerraOverlapLaw
  refine ⟨Γ₀, hΓ₀, hq₀, J, hJ, S, hS, hS1, fun y hy {Λ} hΛ =>
    tendsto_of_subseq_tendsto fun n hn => ?_⟩
  obtain ⟨θ, Γ, hθ, hlim⟩ := exists_tendsto_subseq_perturbedPerceptronOverlapLaw
    (N := n) (M := M ∘ n) (s := s ∘ n) (y := y ∘ n) (Λ := Λ ∘ n) hf.continuous.measurable
    fun k => hΛ (n k)
  obtain ⟨hΓ, hmin⟩ := h y hy (hn.comp hθ.tendsto_atTop) (tendsto_map'_iff.2 hlim) hΛ
  obtain ⟨p, hp⟩ := exists_isQuantilePath hΓ
  have hΓeq : Γ = Γ₀ := ProbabilityMeasure.toMeasure_injective <|
    hΓ.eq_of_map_apply_zero_one_eq hΓ₀ <| by
      rw [← hp.map_eq, ← hq₀.map_eq]
      exact Measure.map_congr (huniq p hp.isMonotonePath (hmin p hp))
  exact ⟨θ, hΓeq ▸ hlim⟩

/-- **If the minimizer is unique and constant, the overlap concentrates.** In the situation of
`exists_sizes_forall_limiting_overlap_isMinimizer`, assume that every minimizer in the Parisi
formula is almost everywhere equal to the constant `q`. Then the mean of `(R₁₂ - q)²` for two
replicas of the perturbed model tends to `0` along `J`, at all good parameters. The uniqueness among
all monotone paths is a hypothesis. For a small `α`,
`exists_unique_rs_fixed_point_and_perceptronParisiValue_eq` gives one constant minimizer and a
unique solution of the replica-symmetric equations, which is not the uniqueness required here. -/
theorem exists_sizes_forall_tendsto_integral_sq_overlap_sub (hα : 0 ≤ α) {x : ℕ → ℝ}
    (hx : Monotone x) (hxα : Tendsto (fun n => x (n + 1) - x n) atTop (𝓝 α)) {R : ℝ}
    (hMx : ∀ n, |(M n : ℝ) - x n| ≤ R) (hf : ContDiff ℝ 3 f) (hfc : HasCompactSupport f)
    (hs : ∀ n, 0 ≤ s n) (hst : Tendsto s atTop atTop)
    (hs4 : Tendsto (fun n : ℕ => (n : ℝ) / s n ^ 4) atTop (𝓝 0))
    (hs2 : Tendsto (fun n => s (n + 1) ^ 2 - s n ^ 2) atTop (𝓝 0)) {q : ℝ} (hq : q ∈ Icc 0 1)
    (huniq : ∀ p, IsMonotonePath 1 p → ((α * monotonePathRecursion f 1 p : ℝ) : EReal) +
      isingEntropy p = perceptronParisiValue f α → ∀ᵐ u ∂volume.restrict (Ioo 0 1), p u = q) :
    ∃ J : Set ℕ, Tendsto (fun N : ℕ => ((Jᶜ ∩ Iio N).ncard : ℝ) / N) atTop (𝓝 0) ∧
      ∃ S : ℕ → Set (ℕ → ℝ), (∀ n, MeasurableSet (S n)) ∧
        Tendsto (fun n => uniformParameters[ℕ].real (S n)) atTop (𝓝 1) ∧
        ∀ y : ℕ → ℕ → ℝ, (∀ᶠ n in atTop ⊓ 𝓟 J, y n ∈ S n) →
          Tendsto (fun n => ∫ R, (R 0 1 - q) ^ 2
            ∂perturbedPerceptronOverlapLaw[n, M n, f, s n, y n]) (atTop ⊓ 𝓟 J) (𝓝 0) := by
  have hfm := hf.continuous.measurable
  obtain ⟨Γ₀, -, hq₀, J, hJ, S, hS, hS1, h⟩ := exists_sizes_forall_tendsto_overlapLaw_of_unique hα
    hx hxα hMx hf hfc hs hst hs4 hs2 (p₀ := fun _ => q) ⟨monotoneOn_const, fun _ _ => hq⟩ huniq
  refine ⟨J, hJ, S, hS, hS1, fun y hy => ?_⟩
  have hpm (n : ℕ) := isProbabilityMeasure_perturbedPerceptronOverlapLaw_and_ae_mem n (M n) hfm
    (s n) (y n)
  have hlim := h y hy (Λ := fun n => ⟨_, (hpm n).1⟩) fun n => rfl
  have h0 : ∫ R, (R 0 1 - q) ^ 2 ∂(Γ₀ : Measure (ℕ → ℕ → ℝ)) = 0 := by
    rw [← integral_map (φ := fun R : ℕ → ℕ → ℝ => R 0 1) (f := fun x => (x - q) ^ 2)
      (Measurable.aemeasurable (by fun_prop)) (by fun_prop), ← hq₀.map_eq,
      integral_map aemeasurable_const (by fun_prop)]
    simp
  rcases (atTop ⊓ 𝓟 J).eq_or_neBot with hbot | _
  · rw [hbot]; exact tendsto_bot
  have h1 := (ProbabilityMeasure.tendsto_integral_of_ae_abs_le hlim
    (g := fun R => (R 0 1 - q) ^ 2) (K := 4) (by fun_prop) (.of_forall fun n => ?_)).2
  · rwa [h0] at h1
  · filter_upwards [(hpm n).2] with R hR
    have h2 := hR 0 trivial 1 trivial
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [h2.1, h2.2, hq.1, hq.2]

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.SpinIncrementLimit

/-!
# The increments of the free energy and the limiting overlap

Consider perturbed perceptrons with `N → ∞` spins and `M` patterns, `M / N → α`, at good parameters
of the perturbation. If the laws of the overlap arrays converge, the limit has the Ghirlanda–Guerra
identities. Let `p` be its quantile path. This file proves that the increment of the mean free
energy for one more spin plus `α` times the increment for one more pattern is asymptotically at
least the variational functional `α V(p) + S(p)` at this path `p`.

The lower bound for the free energy uses only that the functional is at least its infimum. The
statement for the path `p` itself gives information on the limiting overlap when the increments are
close to the infimum.

## Main results

* `SpinGlasses.exists_tendsto_subseq_perturbedPerceptronOverlapLaw`: convergent subsequences of the
  overlap laws.
* `SpinGlasses.exists_good_parameters_forall_add_isingEntropy_le`: the increments and the functional
  at the limiting overlap path.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Proposition 7.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Topology Set Asymptotics
open scoped Matrix NNReal

namespace SpinGlasses

open scoped IsingPerturbation

/-- The energy of `σ` in the perceptron with the patterns `z.1` and the perturbation `z.2`. -/
local notation "energy[" N ", " f ", " s ", " y ", " σ ", " z "]" =>
  ∑ a, f patternField[N, σ, Prod.fst z a] + perturbation[N, s, y, σ, Prod.snd z]

/-- The sum of the spin increment and `α` times the pattern increment of the mean free energy. -/
scoped notation "cavityIncrement[" N ", " M ", " f ", " α ", " s ", " s' ", " y "]" =>
  meanLogZ[N + 1, M + 2, f, s', y] - meanLogZ[N, M + 2, f, s, y] - Real.log 2 +
    α * (meanLogZ[N, M + 2 + 1, f, s, y] - meanLogZ[N, M + 2, f, s, y])

/-- The law of the overlap array of the perturbed perceptron is a probability measure, and the array
is almost surely in the compact set of the arrays with entries in `[-1, 1]`. -/
theorem isProbabilityMeasure_perturbedPerceptronOverlapLaw_and_ae_mem (N M : ℕ) {f : ℝ → ℝ}
    (hf : Measurable f) (s : ℝ) (y : ℕ → ℝ) :
    IsProbabilityMeasure perturbedPerceptronOverlapLaw[N, M, f, s, y] ∧
      ∀ᵐ R ∂perturbedPerceptronOverlapLaw[N, M, f, s, y],
        R ∈ univ.pi fun _ : ℕ => univ.pi fun _ : ℕ => Icc (-1 : ℝ) 1 := by
  have hG : Measurable fun z : disorder[M, N] => Measure.infinitePi fun _ : ℕ =>
      Measure.count.tilted fun σ : Fin N → ℤˣ => energy[N, f, s, y, σ, z] :=
    Measure.measurable_infinitePi_const
      (measurable_count_tilted _ (measurable_perturbedPerceptron_energy (fun _ => hf) s y))
  have : IsProbabilityMeasure ((patternLaw[M, N].prod tensorField[N]).bind fun z =>
      Measure.infinitePi fun _ : ℕ =>
        Measure.count.tilted fun σ : Fin N → ℤˣ => energy[N, f, s, y, σ, z]) :=
    isProbabilityMeasure_bind hG.aemeasurable (ae_of_all _ fun _ => inferInstance)
  have hm : Measurable fun (σ : ℕ → Fin N → ℤˣ) k k' => overlap[N, σ k, σ k'] := by fun_prop
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance,
    (ae_map_iff hm.aemeasurable ?_).2 (ae_of_all _ fun σ k _ k' _ =>
      abs_le.1 (abs_inv_mul_units_dotProduct_le_one (by simp) _ _))⟩
  exact .univ_pi fun _ => .univ_pi fun _ => measurableSet_Icc

/-- **The overlap laws of perturbed perceptrons have convergent subsequences,** for all numbers of
spins and patterns and all parameters. -/
theorem exists_tendsto_subseq_perturbedPerceptronOverlapLaw {N M : ℕ → ℕ} {f : ℝ → ℝ}
    (hf : Measurable f) {s : ℕ → ℝ} {y : ℕ → ℕ → ℝ} {Λ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ i, (Λ i).toMeasure = perturbedPerceptronOverlapLaw[N i, M i, f, s i, y i]) :
    ∃ (θ : ℕ → ℕ) (Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)), StrictMono θ ∧
      Tendsto (Λ ∘ θ) atTop (𝓝 Γ) := by
  have hK : IsCompact (univ.pi fun _ : ℕ => univ.pi fun _ : ℕ => Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨θ, Γ, hθ, -, hlim⟩ := ProbabilityMeasure.exists_tendsto_subseq_of_measure_eq_one hK Λ
    fun i => (mem_ae_iff_prob_eq_one hK.isClosed.measurableSet).1 <| by
      rw [hΛ i]
      exact (isProbabilityMeasure_perturbedPerceptronOverlapLaw_and_ae_mem _ _ hf _ _).2
  exact ⟨θ, Γ, hθ, hlim⟩

/-- The law of the sampled array of the perturbed perceptron is a probability measure. -/
private theorem isProbabilityMeasure_bind_map_patternArray (N M : ℕ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) (s : ℝ) (y : ℕ → ℝ) : IsProbabilityMeasure
      ((patternLaw[M, N].prod tensorField[N]).bind fun ω =>
        (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin N → ℤˣ =>
          energy[N, f, s, y, σ, ω]).map
            fun σ => patternArray[N, deriv f, deriv (deriv f), ω.1, σ]) := by
  have hf1 : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv (n := 2).1 hf).2.2
  have hf1m := hf1.continuous.measurable
  have hf2m := (hf1.continuous_deriv (by norm_num)).measurable
  exact isProbabilityMeasure_bind (Measure.measurable_map_of_measurable_of_measurable_uncurry
    (Measure.measurable_infinitePi_const (measurable_count_tilted _
      (measurable_perturbedPerceptron_energy (fun _ => hf.continuous.measurable) s y)))
        (by fun_prop)).aemeasurable
    (ae_of_all _ fun ω => (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance)

/-- The increments along a sequence with convergent overlap laws. This is
`exists_good_parameters_forall_add_isingEntropy_le` for one sequence and after the choice of the
good parameters: `hgood` is the conclusion of `exists_good_parameters_forall_restored_covariance`.
-/
private theorem frequently_add_isingEntropy_le_increments {N M : ℕ → ℕ} (hN0 : ∀ i, N i ≠ 0)
    (hN : Tendsto N atTop atTop) {α : ℝ}
    (hα : Tendsto (fun i => ((M i + 2 : ℕ) : ℝ) / N i) atTop (𝓝 α)) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) (hfc : HasCompactSupport f) {s s' : ℕ → ℝ} (hs : ∀ i, 0 ≤ s i)
    (hs' : ∀ i, 0 ≤ s' i) (hss : Tendsto (fun i => s' i ^ 2 - s i ^ 2) atTop (𝓝 0))
    (hsN : Tendsto (fun i => s i ^ 2 / ((N i : ℝ) + 1)) atTop (𝓝 0)) {y : ℕ → ℕ → ℝ}
    (hy : ∀ i q, |y i q| ≤ 2) {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hgood : ∀ {l' : Filter ℕ} [l'.NeBot]
      {Λ : ℕ → ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}
      {Λ' : ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}, l' ≤ atTop → Tendsto Λ l' (𝓝 Λ') →
        (∀ i, (Λ i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
          (patternLaw[M i + 2, N i].prod tensorField[N i]).bind fun ω =>
            (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
              energy[N i, f, s i, y i, σ, ω]).map
                fun σ => patternArray[N i, deriv f, deriv (deriv f), ω.1, σ]) →
        IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) ∧
        (Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))).map (fun X k k' => (X.1 k k').1) = Γ ∧
        ∃ (a : ℝ → ℝ) (c : ℝ), Monotone a ∧ 0 ≤ a 0 ∧
          c + a 1 = ∫ x, x * a x ∂(Γ : Measure (ℕ → ℕ → ℝ)).map (fun R => R 0 1) ∧
          ∀ᵐ X ∂(Λ' : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))), ∀ k,
            (∀ k', k ≠ k' → (X.1 k k').2 = a (X.1 k k').1) ∧ (X.1 k k).2 = a 1 ∧ X.2 k = c) :
    IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) ∧
    ∀ {p : ℝ → ℝ}, IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p → ∀ ε > 0, ∃ᶠ i in atTop,
      ((α * monotonePathRecursion f 1 p : ℝ) : EReal) + isingEntropy p ≤
        ((cavityIncrement[N i, M i, f, α, s i, s' i, y i] + ε : ℝ) : EReal) := by
  have hf1 : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv (n := 2).1 hf).2.2
  have hf2 : ContDiff ℝ 1 (deriv (deriv f)) := (contDiff_succ_iff_deriv (n := 1).1 hf1).2.2
  have hfm := hf.continuous.measurable
  have hf1m := hf1.continuous.measurable
  have hf2m := hf2.continuous.measurable
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨D₁, hD₁⟩ := hfc.deriv.exists_bound_of_continuous hf1.continuous
  obtain ⟨D, hD⟩ := hfc.exists_forall_abs_deriv_deriv_sub_mul_deriv_le (hf.of_le (by norm_num))
  simp only [Real.norm_eq_abs] at hB hD₁
  obtain ⟨r, hr⟩ := hα.bddAbove_range
  have hr (i : ℕ) : ((M i + 2 : ℕ) : ℝ) / N i ≤ r := hr ⟨i, rfl⟩
  have hHm (i : ℕ) := measurable_perturbation (N := N i) (s i) (y i)
  let Λ (i : ℕ) : ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ)) :=
    ⟨_, isProbabilityMeasure_bind_map_patternArray (N i) (M i + 2) hf (s i) (y i)⟩
  obtain ⟨θ, Λ', hθ, hlim₁⟩ := exists_tendsto_subseq_patternArray (M := fun i => M i + 2) hr
    hHm hfm hf1m hf2m hD₁ hD (Λ := Λ) fun i => rfl
  have hl : map θ atTop ≤ atTop := hθ.tendsto_atTop
  have hlim : Tendsto Λ (map θ atTop) (𝓝 Λ') := tendsto_map'_iff.2 hlim₁
  obtain ⟨hΓ, hΛΓ, a, c, ha, ha0, hac, haΛ⟩ := hgood hl hlim fun i => rfl
  refine ⟨hΓ, fun {p} hp ε hε => ?_⟩
  obtain ⟨S₀, hS₀, h1⟩ := exists_tendsto_isingEntropy_eq_spin_increment hN0 (hN.mono_left hl) hr hf
    hfc hs hs' (hss.mono_left hl) (hsN.mono_left hl) hy (fun i => rfl) hlim hΓ hΛΓ ha ha0 hac haΛ hp
  have h2 := tendsto_meanLogZ_succ_pattern_sub (M := fun i => M i + 2)
    (Λ := fun i => (Λ i).map fun X k k' => (X.1 k k').1) (Γ := Γ) hN0 hfm
    (isBigO_one_add_abs_of_forall_abs_le hB) hs hy
    (fun i => by
      rw [ProbabilityMeasure.toMeasure_map]
      exact map_overlap_patternArray_eq (hHm i) hfm hf1m hf2m)
    (by
      have h3 : Λ'.map (fun X k k' => (X.1 k k').1) = Γ :=
        ProbabilityMeasure.toMeasure_injective (by rwa [ProbabilityMeasure.toMeasure_map])
      rw [← h3]
      exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim (by fun_prop)) hΓ hp
  refine Frequently.filter_mono (Eventually.frequently ?_) hl
  filter_upwards [h1.eventually_const_lt (sub_lt_self _ (half_pos hε)),
    (h2.const_mul α).eventually_const_lt (sub_lt_self _ (half_pos hε))] with i hi1 hi2
  rw [hS₀, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

/-- **The increments of the free energy bound the functional at the limiting overlap path.**
Consider perceptrons with `N i → ∞` spins and `M i` patterns, `(M i + 2) / N i → α`. There are
measurable sets `S i` of parameters of the perturbation whose probability tends to `1`, such that
the following holds for all parameters `y i` eventually in `S i`. If the laws of the overlap arrays
of the perturbed models converge to `Γ`, along any finer filter, then `Γ` has the Ghirlanda–Guerra
identities. If moreover the sum of the spin increment and of `α` times the pattern increment is at
most `c` for arbitrarily late `i`, then `α V(p) + S(p) ≤ c` at the quantile path `p` of `Γ`. -/
theorem exists_good_parameters_forall_add_isingEntropy_le {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {N M : ι → ℕ} (hN : Tendsto N l atTop) {α : ℝ}
    (hα : Tendsto (fun i => ((M i + 2 : ℕ) : ℝ) / N i) l (𝓝 α)) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) (hfc : HasCompactSupport f) {s s' : ι → ℝ} (hs : ∀ i, 0 ≤ s i)
    (hs' : ∀ i, 0 ≤ s' i) (hst : Tendsto s l atTop)
    (hMs : Tendsto (fun i => M i / s i ^ 4) l (𝓝 0))
    (hss : Tendsto (fun i => s' i ^ 2 - s i ^ 2) l (𝓝 0))
    (hsN : Tendsto (fun i => s i ^ 2 / ((N i : ℝ) + 1)) l (𝓝 0)) :
    ∃ S : ι → Set (ℕ → ℝ), (∀ i, MeasurableSet (S i)) ∧
      Tendsto (fun i => uniformParameters[ℕ].real (S i)) l (𝓝 1) ∧
      ∀ y : ι → ℕ → ℝ, (∀ᶠ i in l, y i ∈ S i) →
        ∀ {l' : Filter ι} [l'.NeBot] {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
          {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}, l' ≤ l → Tendsto Λ l' (𝓝 Γ) →
          (∀ i, (Λ i).toMeasure = perturbedPerceptronOverlapLaw[N i, M i, f, s i, y i]) →
          IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) ∧
          ∀ p, IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p → ∀ c : ℝ,
            (∃ᶠ i in l', cavityIncrement[N i, M i, f, α, s i, s' i, y i] ≤ c) →
              ((α * monotonePathRecursion f 1 p : ℝ) : EReal) + isingEntropy p ≤ c := by
  have hf1 : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv (n := 2).1 hf).2.2
  obtain ⟨D₁, hD₁⟩ := hfc.deriv.exists_bound_of_continuous hf1.continuous
  simp only [Real.norm_eq_abs] at hD₁
  obtain ⟨S, hS, hbox, hS1, hgood⟩ := exists_good_parameters_forall_restored_covariance hN hα
    (hf.of_le (by norm_num)) hfc hD₁ hst hMs
  refine ⟨S, hS, hS1, fun y hyS {l' _ Λ Γ} hl hlim hΛ => ?_⟩
  -- a countably generated filter along which the overlap laws converge
  have hle : l' ≤ l ⊓ comap Λ (𝓝 Γ) := le_inf hl (tendsto_iff_comap.1 hlim)
  obtain ⟨Λa, hΛa⟩ : ∃ Λa : ι → ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ)),
      ∀ i, (Λa i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
        (patternLaw[M i + 2, N i].prod tensorField[N i]).bind fun ω =>
          (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
            energy[N i, f, s i, y i, σ, ω]).map
              fun σ => patternArray[N i, deriv f, deriv (deriv f), ω.1, σ] :=
    ⟨fun i => ⟨_, isProbabilityMeasure_bind_map_patternArray (N i) (M i + 2) hf (s i) (y i)⟩,
      fun i => rfl⟩
  have key {P : ι → Prop} (hP : ∃ᶠ i in l', P i) : ∃ j : ℕ → ι, (∀ k, P (j k)) ∧
      IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) ∧
      ∀ {p : ℝ → ℝ}, IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p → ∀ ε > 0, ∃ᶠ k in atTop,
        ((α * monotonePathRecursion f 1 p : ℝ) : EReal) + isingEntropy p ≤
          ((cavityIncrement[N (j k), M (j k), f, α, s (j k), s' (j k), y (j k)] + ε : ℝ) :
            EReal) := by
    obtain ⟨j, hj, hjP⟩ := exists_seq_forall_of_frequently ((hP.and_eventually
      (hl (hyS.and (hN.eventually_ne_atTop 0)))).filter_mono hle)
    obtain ⟨hjl, hjΛ⟩ := tendsto_inf.1 hj
    refine ⟨j, fun k => (hjP k).1, frequently_add_isingEntropy_le_increments
      (fun k => (hjP k).2.2) (hN.comp hjl) (hα.comp hjl) hf hfc (fun k => hs _) (fun k => hs' _)
      (hss.comp hjl) (hsN.comp hjl) (fun k q => ?_) fun {l'' _ Λ₁ Λ'} hl'' hlim₁ hΛ₁ => ?_⟩
    · have h := hbox _ _ (hjP k).2.1 q
      exact abs_le.2 ⟨by linarith [h.1], h.2⟩
    · have hjl'' := (hjl.mono_left hl'')
      obtain ⟨h1, h2, a, c, h3, h4, h5⟩ := hgood y hyS (l' := map j l'') hjl'' (Λ := Λa)
        (tendsto_map'_iff.2 (hlim₁.congr fun k => ProbabilityMeasure.toMeasure_injective
          ((hΛ₁ k).trans (hΛa (j k)).symm)))
        (tendsto_map'_iff.2 ((tendsto_comap_iff.1 hjΛ).mono_left hl'')) hΛa hΛ
      exact ⟨h1, h2, a, c, h3, (h4 0).1, h5⟩
  obtain ⟨-, -, hΓ, -⟩ := key (P := fun _ => True) (Eventually.frequently (.of_forall fun _ => ⟨⟩))
  refine ⟨hΓ, fun p hp c hc => ?_⟩
  obtain ⟨j, hj, -, h⟩ := key hc
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz => ?_
  obtain ⟨k, hk⟩ := (h hp (z - c) (sub_pos.2 (EReal.coe_lt_coe_iff.1 hz))).exists
  exact hk.trans (EReal.coe_le_coe_iff.2 (by linarith [hj k]))

end SpinGlasses

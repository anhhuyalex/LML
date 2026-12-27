/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherParisiFormula

/-!
# The limit of the free energy at one overlap with the teacher

The energy of a configuration `σ` for the pattern `(θ, y)` is
`f θ (N^{-1/2} τ · y) (N^{-1/2} σ · y)`, where `τ` is the teacher. The Parisi formula with a teacher
is a supremum over the overlaps `s`. This file gives a meaning to each term of this supremum: the
variational value at the overlap `s`, plus the entropy `log 2`, is the limit of the free energy per
spin of the configurations whose overlap with the teacher is close to `s`.

* *Upper bound.* The free energy of the configurations with an overlap in a closed set
  `K ⊆ (-1, 1)` is at most the supremum of the variational values over `K`.
* *Lower bound.* The configurations with an overlap in `[s, s + 2 / N]` are enough for the
  variational value at `s`.

## Main results

* `SpinGlasses.eventually_integral_log_sum_exp_mem_teacher_le`: the upper bound for a closed set of
  overlaps.
* `SpinGlasses.tendsto_integral_log_sum_exp_overlap_mem_Icc`: the limit for intervals of overlaps
  that shrink to `s ∈ (-1, 1)`.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Theorem 2.3, is the formula
  without a teacher. The statements of this file are not in that paper.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Set Topology
open scoped Matrix NNReal

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {f : Θ → ℝ → ℝ → ℝ} {C : ℝ≥0} {α s : ℝ}

/-- **The upper bound for a closed set of overlaps with the teacher.** Let `K ⊆ (-1, 1)` be closed,
and let the variational values `teacherParisiValue ν f α s` be at most `B` for all `s ∈ K`. Let the
sets `I N` be eventually in every neighbourhood of `K`, for example `I N = K`, and let them contain
an overlap. If `f` is bounded and measurable, and `M N / N → α > 0`, then for every `η > 0`,
eventually the mean free energy per spin of the configurations with an overlap in `I N` is at most
`log 2 + B + η`, for all teachers. -/
theorem eventually_integral_log_sum_exp_mem_teacher_le
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hC : ∀ θ z y, |f θ z y| ≤ C)
    (hα : 0 < α) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {K : Set ℝ}
    (hK : IsClosed K) (hK1 : K ⊆ Ioo (-1) 1) {I : ℕ → Set ℝ} [∀ N, DecidablePred (· ∈ I N)]
    (hI : Tendsto I atTop (𝓝ˢ K).smallSets)
    (hne : ∀ᶠ N in atTop, ∃ σ : Fin N → ℤˣ, overlap[N, (1 : Fin N → ℤˣ), σ] ∈ I N) {B : ℝ}
    (hB : ∀ s ∈ K, teacherParisiValue ν f α s ≤ B) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ τ : Fin N → ℤˣ, (N : ℝ)⁻¹ * ∫ x, Real.log (
      ∑ σ : {σ : Fin N → ℤˣ // overlap[N, τ, σ] ∈ I N},
        Real.exp (∑ i, teacherEnergy[N, f, τ] σ.val (x i)))
          ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N]) ≤ Real.log 2 + B + η := by
  have h := eventually_integral_log_sum_exp_mem_resampled_le (ν := ν) (B := B) hf hC hM hK
    (hK1.trans Ioo_subset_Icc_self) hI hne (fun s₀ hs₀ s hs hlim ε hε => ?_) hη
  · filter_upwards [h, hne, eventually_ne_atTop 0] with N hN ⟨σ₀, hσ₀⟩ hN0 τ
    have hN1 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
    have : Nonempty {σ : Fin N → ℤˣ // overlap[N, (1 : Fin N → ℤˣ), σ] ∈ I N} := ⟨⟨σ₀, hσ₀⟩⟩
    rw [integral_log_sum_exp_mem_teacher_eq hf (M N) τ 1,
      ← integral_log_sum_exp_mem_resampled_eq hf hN0]
    have hE : Integrable (fun x : Fin (M N) → (Θ × ℝ) × (Fin N → ℝ) => Real.log (
        ∑ σ : {σ : Fin N → ℤˣ // overlap[N, (1 : Fin N → ℤˣ), σ] ∈ I N},
          Real.exp (∑ i, resampledEnergy[N, f, (1 : Fin N → ℤˣ)] σ.val (x i))))
            (Measure.pi fun _ => typedPatternLaw[ν.prod (gaussianReal 0 1), N]) :=
      integrable_log_sum_exp fun σ => integrable_finsetSum _ fun i _ =>
        .of_bound (((measurable_resampledEnergy hf 1 σ.val).comp
          (measurable_pi_apply i)).aestronglyMeasurable) C (.of_forall fun _ => hC _ _ _)
    simp only [add_comm (-Real.log (2 ^ N)), Finset.log_sum_exp_add_const _ Finset.univ_nonempty]
      at hN
    rw [integral_add hE (integrable_const _), mul_add, Real.log_pow] at hN
    simp only [integral_const, probReal_univ, one_smul] at hN
    have : (N : ℝ)⁻¹ * -(N * Real.log 2) = -Real.log 2 := by field_simp
    linarith
  · have hs2 : s₀ ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one s₀).2 (abs_lt.2 (hK1 hs₀))
    obtain ⟨r, ζ, q, S, hζ0, hζ1, hmono, q0, hqm, hql, hS, hle⟩ :=
      exists_cascadePartition_add_le_teacherParisiValue (ν := ν) hf hC hs2 α (half_pos hε)
    filter_upwards [eventually_integral_log_sum_overlap_one_le_cascade_stepPath (ν := ν) hζ0 hζ1
      hmono hs2 hlim hs q0 hqm hql hf hC hS hα hM (half_pos hε)] with N hN
    rw [integral_log_sum_overlap_one_eq_sliceMean hf] at hN
    linarith [hB s₀ hs₀]

/-- The limit at one overlap, if the types of the patterns are in a space in `Type`. The general
case follows from `exists_eq_comp_bool_sequence`. -/
private theorem tendsto_integral_log_sum_exp_overlap_mem_Icc_type_zero {Θ : Type}
    [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν] {f : Θ → ℝ → ℝ → ℝ}
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hC : ∀ θ z y, |f θ z y| ≤ C)
    (hα : 0 < α) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (hs : s ∈ Ioo (-1) 1) {a b : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 s)) (hb : Tendsto b atTop (𝓝 s))
    (has : ∀ᶠ N in atTop, a N ≤ s) (hsb : ∀ᶠ N : ℕ in atTop, s + 2 / N ≤ b N)
    (τ : ∀ N, Fin N → ℤˣ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, Real.log (∑ σ : overlapSlice[N, τ N, a N, b N],
      Real.exp (∑ i, teacherEnergy[N, f, τ N] σ.val (x i)))
        ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop
          (𝓝 (Real.log 2 + teacherParisiValue ν f α s)) := by
  have hs1 := abs_lt.2 hs
  have hex : ∀ᶠ N in atTop, ∀ τ : Fin N → ℤˣ, Nonempty overlapSlice[N, τ, s, s + 2 / N] := by
    filter_upwards [eventually_ne_atTop 0] with N hN0 τ
    obtain ⟨σ, hσ⟩ := exists_overlap_mem_Icc hN0 τ (Ioo_subset_Icc_self hs)
    exact ⟨⟨σ, hσ⟩⟩
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · have h := eventually_le_integral_log_sum_exp_slice (ν := ν) (α := α)
      (c := Real.log 2 + teacherParisiValue ν f α s) hf hC hs1 (fun q hq => ?_)
        (half_pos (sub_pos.2 hc))
    · have hlim : Tendsto (fun N : ℕ => (N, M N)) atTop
          (comap (fun q : ℕ × ℕ => (q.1, (q.2 : ℝ) / q.1)) (atTop ×ˢ 𝓝 α)) :=
        tendsto_comap_iff.2 (tendsto_id.prodMk hM)
      filter_upwards [hlim.eventually h, hex, has, hsb] with N hN hne haN hbN
      have := hne (τ N)
      have hle := integral_log_sum_exp_mem_mono (ν := ν) hf hC (M N) (τ N) (Icc_subset_Icc haN hbN)
      linarith [hN (τ N), mul_le_mul_of_nonneg_left hle (inv_nonneg.2 (N.cast_nonneg (α := ℝ)))]
    · rw [add_sub_add_left_eq_sub, EReal.coe_sub]
      refine (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).2 ?_
      rw [(coe_teacherParisiValue_and_mem_Icc (ν := ν) (α := α) hf hC hs).1, add_comm]
      exact iInf₂_le q hq
  · have hI : Tendsto (fun N => Icc (a N) (b N)) atTop (𝓝ˢ {s}).smallSets := by
      rw [nhdsSet_singleton]
      exact ha.Icc hb
    filter_upwards [eventually_integral_log_sum_exp_mem_teacher_le (ν := ν)
      (B := teacherParisiValue ν f α s) hf hC hα hM isClosed_singleton (singleton_subset_iff.2 hs)
        hI (by
          filter_upwards [hex, has, hsb] with N hne haN hbN
          obtain ⟨σ⟩ := hne 1
          exact ⟨σ.val, Icc_subset_Icc haN hbN σ.property⟩)
        (fun t ht => ht ▸ le_rfl) (half_pos (sub_pos.2 hc))] with N hN
    linarith [hN (τ N)]

/-- **The limit of the free energy at one overlap with the teacher.** Let `f` be bounded and
measurable, let `M N / N → α > 0`, and let `s ∈ (-1, 1)`. Let the intervals `[a N, b N]` shrink to
`s` and contain `[s, s + 2 / N]`, so that they contain an overlap. Then the mean free energy per
spin of the configurations with an overlap in `[a N, b N]` converges to
`log 2 + teacherParisiValue ν f α s`. The teachers `τ N` are arbitrary. -/
theorem tendsto_integral_log_sum_exp_overlap_mem_Icc
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hC : ∀ θ z y, |f θ z y| ≤ C)
    (hα : 0 < α) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (hs : s ∈ Ioo (-1) 1) {a b : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 s)) (hb : Tendsto b atTop (𝓝 s))
    (has : ∀ᶠ N in atTop, a N ≤ s) (hsb : ∀ᶠ N : ℕ in atTop, s + 2 / N ≤ b N)
    (τ : ∀ N, Fin N → ℤˣ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, Real.log (∑ σ : overlapSlice[N, τ N, a N, b N],
      Real.exp (∑ i, teacherEnergy[N, f, τ N] σ.val (x i)))
        ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop
          (𝓝 (Real.log 2 + teacherParisiValue ν f α s)) := by
  obtain ⟨t, g, ht, hgm, hgC, rfl⟩ := exists_eq_comp_bool_sequence hf hC
  have := (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).2 ‹IsProbabilityMeasure ν›
  have h := tendsto_integral_log_sum_exp_overlap_mem_Icc_type_zero (ν := ν.map t) hgm hgC hα hM hs
    ha hb has hsb τ
  rw [teacherParisiValue_map ht hgm hgC α hs] at h
  refine h.congr fun N => congrArg _ ?_
  exact ((measurePreserving_pi _ (fun _ : Fin (M N) => typedPatternLaw[ν.map t, N]) fun _ =>
    (ht.measurePreserving ν).prod (.id (Measure.pi fun _ : Fin N =>
      gaussianReal 0 1))).integral_comp_of_aestronglyMeasurable
        (measurable_log_sum_exp_mem hgm (τ N) (Icc (a N) (b N))).aestronglyMeasurable).symm

end SpinGlasses

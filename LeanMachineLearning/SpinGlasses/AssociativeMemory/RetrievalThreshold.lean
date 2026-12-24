/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.BinaryEntropyTanh
public import LeanMachineLearning.SpinGlasses.AssociativeMemory.SoftmaxRetrieval

/-!
# Closed forms of the retrieval threshold of a dense associative memory

By `SpinGlasses.AssociativeMemory.SoftmaxRetrieval` the softmax weight of one pattern tends to one
or to zero if the exponential rate `α` of the number of the other patterns is below or above
`sup_{0 < θ ≤ λ} (θ m - Λ θ)`. This file computes the supremum in two cases.

* Gaussian patterns, `Λ θ = θ² v / 2`, `m > 0`, `v > 0`: it is `λ m - λ² v / 2` for `λ v ≤ m` and
  `m² / (2 v)` for `λ v ≥ m`. If the query is the pattern, then `m = v = 1`, and the threshold is
  `λ - λ² / 2` for `λ ≤ 1` and `1 / 2` for `λ ≥ 1`.
* Uniform signs, `Λ θ = log cosh θ`, `m > 0`: it is `λ m - log cosh λ` for `tanh λ ≤ m`, and
  `log 2 - H ((1 + m) / 2)` for `tanh λ ≥ m`, with the binary entropy `H`. The second value does not
  depend on `λ`. It is the exponential rate of the number of uniform sign vectors such that one of
  them has overlap `m` with the query.

## Main results

* `SpinGlasses.isGreatest_image_mul_sub_sq_div_two_mul`,
  `SpinGlasses.isGreatest_image_mul_sub_log_cosh`: the two suprema are maxima with these values.
* `SpinGlasses.exists_tendsto_measureReal_softmaxWeight_le_gaussian_self`,
  `SpinGlasses.exists_tendsto_measureReal_le_softmaxWeight_gaussian_self`: a Gaussian pattern that
  is its own query.
* `SpinGlasses.exists_tendsto_measureReal_softmaxWeight_le_rademacher_of_lt`,
  `SpinGlasses.exists_tendsto_measureReal_le_softmaxWeight_rademacher_of_lt`: signs.

## References

* C. Lucibello and M. Mézard, *Exponential capacity of dense associative memories*, Phys. Rev.
  Lett. 132 (2024), 077301.
-/

public section

open MeasureTheory ProbabilityTheory Filter Real TauCeti.Probability
open scoped Topology

namespace SpinGlasses

/-- **The Gaussian threshold:** the maximum of `θ m - θ² v / 2` for `θ ∈ (0, λ]`. -/
theorem isGreatest_image_mul_sub_sq_div_two_mul {lam m v : ℝ} (hlam : 0 < lam) (hm : 0 < m)
    (hv : 0 < v) :
    IsGreatest ((fun θ => θ * m - θ ^ 2 / 2 * v) '' Set.Ioc 0 lam)
      (if lam * v ≤ m then lam * m - lam ^ 2 / 2 * v else m ^ 2 / (2 * v)) := by
  split_ifs with h
  · refine ⟨⟨lam, ⟨hlam, le_rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨θ, ⟨-, hθl⟩, rfl⟩
    dsimp only
    nlinarith [mul_nonneg (sub_nonneg.2 hθl) (sub_nonneg.2 h),
      mul_nonneg hv.le (sq_nonneg (lam - θ))]
  · refine ⟨⟨m / v, ⟨by positivity, (div_le_iff₀ hv).2 (not_le.1 h).le⟩, by field_simp; ring⟩, ?_⟩
    rintro _ ⟨θ, -, rfl⟩
    dsimp only
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (m - θ * v)]

/-- **The threshold for signs:** the maximum of `θ m - log cosh θ` for `θ ∈ (0, λ]`. -/
theorem isGreatest_image_mul_sub_log_cosh {lam m : ℝ} (hlam : 0 < lam) (hm : 0 < m) :
    IsGreatest ((fun θ => θ * m - log (cosh θ)) '' Set.Ioc 0 lam)
      (if tanh lam ≤ m then lam * m - log (cosh lam) else log 2 - binEntropy ((1 + m) / 2)) := by
  split_ifs with h
  · refine ⟨⟨lam, ⟨hlam, le_rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨θ, ⟨-, hθl⟩, rfl⟩
    have h1 := mul_sub_log_cosh_le_log_two_sub_binEntropy (abs_tanh_lt_one lam).le θ
    rw [log_two_sub_binEntropy_tanh] at h1
    dsimp only
    nlinarith [mul_nonneg (sub_nonneg.2 hθl) (sub_nonneg.2 h)]
  · have hm1 : m ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, (not_le.1 h).trans (tanh_lt_one lam)⟩
    have ht := tanh_artanh hm1
    refine ⟨⟨artanh m, ⟨artanh_pos ⟨hm, hm1.2⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [← artanh_tanh lam]
      exact artanh_le_artanh hm1.1 (tanh_lt_one lam) (not_le.1 h).le
    · have h2 := log_two_sub_binEntropy_tanh (artanh m)
      rw [ht] at h2
      exact h2.symm
    · rintro _ ⟨θ, -, rfl⟩
      exact mul_sub_log_cosh_le_log_two_sub_binEntropy (abs_lt.2 hm1).le θ

/-- A rate below the threshold leaves room for an exponentially small error. -/
private theorem exists_pos_lt_mul_sub_div_mul {lam θ m Λ α : ℝ} (hθ : θ ∈ Set.Ioc 0 lam)
    (h : α < θ * m - Λ) : ∃ c > 0, c < lam * m - lam / θ * (α + Λ) := by
  refine exists_between ?_
  have h0 : lam * m - lam / θ * (α + Λ) = lam / θ * (θ * m - Λ - α) := by
    have := hθ.1.ne'
    field_simp
    ring
  rw [h0]
  exact mul_pos (div_pos (hθ.1.trans_le hθ.2) hθ.1) (sub_pos.2 h)

section Signs

variable {β : Type*} {l : Filter β} {κ ι : β → Type*} [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)]
  [∀ n, Fintype (ι n)] {α lam : ℝ} {x σ : ∀ n, ι n → ℝ} {m : ℝ}

/-- **Retrieval of a sign pattern below the threshold, in closed form.** The other patterns have
uniform signs, and the overlap of the pattern `x` and the query `σ` tends to `m > 0`. -/
theorem exists_tendsto_measureReal_softmaxWeight_le_rademacher_of_lt
    (hN : Tendsto (fun n => Fintype.card (ι n)) l atTop) (hlam : 0 < lam) (hm0 : 0 < m)
    (hκ : Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ * log (Fintype.card (κ n))) l (𝓝 α))
    (hσ : ∀ n j, σ n j = 1 ∨ σ n j = -1)
    (hm : Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ j, x n j * σ n j) l (𝓝 m))
    (hα : α < if tanh lam ≤ m then lam * m - log (cosh lam)
      else log 2 - binEntropy ((1 + m) / 2)) :
    ∃ c > 0, Tendsto (fun n =>
      (Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => rademacherMeasure).real
      {ξ | exp (lam * ∑ j, x n j * σ n j) / (exp (lam * ∑ j, x n j * σ n j) +
        ∑ μ, exp (lam * ∑ j, ξ μ j * σ n j)) ≤ 1 - exp (-(c * Fintype.card (ι n)))})
      l (𝓝 0) := by
  obtain ⟨θ, hθ, hθe⟩ := (isGreatest_image_mul_sub_log_cosh hlam hm0).1
  obtain ⟨c, hc, hc'⟩ := exists_pos_lt_mul_sub_div_mul hθ (hα.trans_eq hθe.symm)
  exact ⟨c, hc, tendsto_measureReal_softmaxWeight_le_rademacher hN hκ hθ hσ hm hc'⟩

/-- **No retrieval of a sign pattern above the threshold, in closed form.** The other patterns have
uniform signs, and the overlap of the pattern `x` and the query `σ` tends to `m > 0`. -/
theorem exists_tendsto_measureReal_le_softmaxWeight_rademacher_of_lt
    (hN : Tendsto (fun n => Fintype.card (ι n)) l atTop) (hlam : 0 < lam) (hm0 : 0 < m)
    (hκ : Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ * log (Fintype.card (κ n))) l (𝓝 α))
    (hσ : ∀ n j, σ n j = 1 ∨ σ n j = -1)
    (hm : Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ j, x n j * σ n j) l (𝓝 m))
    (hα : (if tanh lam ≤ m then lam * m - log (cosh lam)
      else log 2 - binEntropy ((1 + m) / 2)) < α) :
    ∃ c > 0, Tendsto (fun n =>
      (Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => rademacherMeasure).real
      {ξ | exp (-(c * Fintype.card (ι n))) ≤ exp (lam * ∑ j, x n j * σ n j) /
        (exp (lam * ∑ j, x n j * σ n j) + ∑ μ, exp (lam * ∑ j, ξ μ j * σ n j))}) l (𝓝 0) := by
  have hT := isGreatest_image_mul_sub_log_cosh hlam hm0
  have hα0 : 0 < α := by
    have hθ : 0 < min lam m := lt_min hlam hm0
    have h1 := hT.2 (Set.mem_image_of_mem _ ⟨hθ, min_le_left lam m⟩)
    have h2 : log (cosh (min lam m)) ≤ min lam m ^ 2 / 2 :=
      (log_le_iff_le_exp (cosh_pos _)).2 (cosh_le_exp_half_sq _)
    nlinarith [mul_pos hθ hθ, mul_le_mul_of_nonneg_left (min_le_right lam m) hθ.le]
  exact exists_tendsto_measureReal_le_softmaxWeight_rademacher hN hα0 hlam hκ hσ hm
    fun θ hθ => (hT.2 (Set.mem_image_of_mem _ hθ)).trans_lt hα

end Signs

section Gaussian

variable {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)] {α lam : ℝ}

/-- The law of the pairs (coordinate of the pattern, coordinate of the query) if the query is the
pattern. -/
private theorem measurePreserving_diag_prod (n : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (R : Measure Ω) [IsProbabilityMeasure R] :
    MeasurePreserving (fun q : (Fin n → ℝ) × Ω => (fun j => (q.1 j, q.1 j), q.2))
      ((Measure.pi fun _ => gaussianReal 0 1).prod R)
      ((Measure.pi fun _ => (gaussianReal 0 1).map fun z => (z, z)).prod R) := by
  have hd : Measurable fun z : ℝ => (z, z) := by fun_prop
  have := (Measure.isProbabilityMeasure_map_iff (μ := gaussianReal 0 1) hd.aemeasurable).2
    inferInstance
  exact (measurePreserving_pi (f := fun _ z => (z, z)) _ _ fun _ => hd.measurePreserving _).prod
    (MeasurePreserving.id R)

private theorem integral_and_integrable_diag :
    (Integrable (fun p : ℝ × ℝ => p.1 * p.2) ((gaussianReal 0 1).map fun z => (z, z)) ∧
      Integrable (fun p : ℝ × ℝ => p.2 ^ 2) ((gaussianReal 0 1).map fun z => (z, z))) ∧
    ∫ p, p.1 * p.2 ∂((gaussianReal 0 1).map fun z => (z, z)) = 1 ∧
      ∫ p, p.2 ^ 2 ∂((gaussianReal 0 1).map fun z => (z, z)) = 1 := by
  have hd : Measurable fun z : ℝ => (z, z) := by fun_prop
  have hi : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hv : ∫ z, z ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_of_integral_eq_zero (by fun_prop) (by simp)] at h
    simpa using h
  refine ⟨⟨(integrable_map_measure (by fun_prop) hd.aemeasurable).2 ?_,
    (integrable_map_measure (by fun_prop) hd.aemeasurable).2 hi⟩, ?_, ?_⟩
  · simpa only [Function.comp_def, ← sq] using hi
  · rw [integral_map hd.aemeasurable (by fun_prop)]
    simpa only [← sq] using hv
  · rw [integral_map hd.aemeasurable (by fun_prop)]
    exact hv

/-- The threshold for `m = v = 1`. -/
private theorem isGreatest_image_sub_sq_div_two (hlam : 0 < lam) :
    IsGreatest ((fun θ : ℝ => θ * 1 - θ ^ 2 / 2 * 1) '' Set.Ioc 0 lam)
      (if lam ≤ 1 then lam - lam ^ 2 / 2 else 1 / 2) := by
  simpa using isGreatest_image_mul_sub_sq_div_two_mul hlam one_pos one_pos

/-- **Retrieval of a Gaussian pattern below the threshold, in closed form.** The pattern `q.1` and
the other patterns `q.2 μ` have independent standard Gaussian coordinates, the query is the pattern
`q.1`, and `log |κ n| / n → α`. If `α < λ - λ² / 2` for `λ ≤ 1`, or `α < 1 / 2` for `λ ≥ 1`, then
the softmax weight of the pattern tends to one. -/
theorem exists_tendsto_measureReal_softmaxWeight_le_gaussian_self (hlam : 0 < lam)
    (hκ : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * log (Fintype.card (κ n))) atTop (𝓝 α))
    (hα : α < if lam ≤ 1 then lam - lam ^ 2 / 2 else 1 / 2) :
    ∃ c > 0, Tendsto (fun n : ℕ => ((Measure.pi fun _ : Fin n => gaussianReal 0 1).prod
      (Measure.pi fun _ : κ n => Measure.pi fun _ : Fin n => gaussianReal 0 1)).real
      {q | exp (lam * ∑ j, q.1 j * q.1 j) / (exp (lam * ∑ j, q.1 j * q.1 j) +
        ∑ μ, exp (lam * ∑ j, q.2 μ j * q.1 j)) ≤ 1 - exp (-(c * n))}) atTop (𝓝 0) := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := gaussianReal 0 1) (f := fun z => (z, z))
    (by fun_prop)).2 inferInstance
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := integral_and_integrable_diag
  obtain ⟨θ, hθ, hθe⟩ := (isGreatest_image_sub_sq_div_two hlam).1
  obtain ⟨c, hc, hc'⟩ := exists_pos_lt_mul_sub_div_mul hθ (hα.trans_eq hθe.symm)
  refine ⟨c, hc, (tendsto_measureReal_softmaxWeight_le_gaussian hκ h1 h2 hθ
    (by rwa [h3, h4])).congr fun n => ?_⟩
  exact ((measurePreserving_diag_prod n _).measureReal_preimage
    (measurableSet_le (by fun_prop) (by fun_prop)).nullMeasurableSet).symm

/-- **No retrieval of a Gaussian pattern above the threshold, in closed form.** The setting is the
one of `exists_tendsto_measureReal_softmaxWeight_le_gaussian_self`. If `α > λ - λ² / 2` for `λ ≤ 1`,
or `α > 1 / 2` for `λ ≥ 1`, then the softmax weight of the pattern is exponentially small. -/
theorem exists_tendsto_measureReal_le_softmaxWeight_gaussian_self (hlam : 0 < lam)
    (hκ : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * log (Fintype.card (κ n))) atTop (𝓝 α))
    (hα : (if lam ≤ 1 then lam - lam ^ 2 / 2 else 1 / 2) < α) :
    ∃ c > 0, Tendsto (fun n : ℕ => ((Measure.pi fun _ : Fin n => gaussianReal 0 1).prod
      (Measure.pi fun _ : κ n => Measure.pi fun _ : Fin n => gaussianReal 0 1)).real
      {q | exp (-(c * n)) ≤ exp (lam * ∑ j, q.1 j * q.1 j) / (exp (lam * ∑ j, q.1 j * q.1 j) +
        ∑ μ, exp (lam * ∑ j, q.2 μ j * q.1 j))}) atTop (𝓝 0) := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := gaussianReal 0 1) (f := fun z => (z, z))
    (by fun_prop)).2 inferInstance
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := integral_and_integrable_diag
  have hT := isGreatest_image_sub_sq_div_two hlam
  have hα0 : 0 < α := lt_of_le_of_lt (by split_ifs <;> nlinarith) hα
  obtain ⟨c, hc, h⟩ := exists_tendsto_measureReal_le_softmaxWeight_gaussian hα0 hlam hκ h1 h2
    fun θ hθ => by
      rw [h3, h4]
      exact (hT.2 (Set.mem_image_of_mem _ hθ)).trans_lt hα
  refine ⟨c, hc, h.congr fun n => ?_⟩
  exact ((measurePreserving_diag_prod n _).measureReal_preimage
    (measurableSet_le (by fun_prop) (by fun_prop)).nullMeasurableSet).symm

end Gaussian

end SpinGlasses

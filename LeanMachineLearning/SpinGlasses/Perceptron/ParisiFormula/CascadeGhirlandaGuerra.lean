/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.Order.BigOperators.MonomialBound
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CascadeJointDeviation

/-!
# The Ghirlanda–Guerra identities for the model with truncated cascade weights

This file averages the approximate Ghirlanda–Guerra identities of the finite-leaf enriched model
over the cascade weights (OpenAI 2026, Lemma 5.5). The error is `(log 2 + Δ² + 3 D) / (s u_p b_p²)`,
where `Δ²` is a second difference of the mean and `D` bounds the mean absolute deviation of the
log-partition function over all the disorder (`CascadeJointDeviation.lean`). At a minimizer of the
comparison functional, `Δ²` is at most `2 N pen_j s²`.

* `SpinGlasses.abs_cascade_enriched_ghirlandaGuerra_defect_le`: the bound at a fixed leaf set;
* `SpinGlasses.eventually_abs_cascade_enriched_ghirlandaGuerra_defect_le`: for all large leaf sets,
  with `D = √(N h_r + K² ∑ b² + 2 C² N t) + 2 √(Var log W) + ε`;
* `SpinGlasses.eventually_forall_comparisonBox_abs_cascade_enriched_ghirlandaGuerra_defect_le`:
  uniformly on the box;
* `SpinGlasses.eventually_forall_isMinOn_abs_cascade_enriched_ghirlandaGuerra_defect_le` and
  `SpinGlasses.eventually_forall_isMinOn_abs_cascade_enriched_ghirlandaGuerra_defect_le_of_penalty`:
  at minimizers of the comparison functional;
* `SpinGlasses.eventually_forall_isMinOn_abs_overlapArray_ghirlandaGuerra_defect_le`: the same for
  the law of the arrays of spin and tree overlaps.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Lemma 5.5 and the proof of
  Proposition 5.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function Filter Topology
open scoped Matrix NNReal ENNReal

namespace SpinGlasses

universe u

variable {r N : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] {ρ : Measure 𝒳} [IsProbabilityMeasure ρ]

/-- **The joint Ghirlanda–Guerra defect bound at a fixed leaf set** (OpenAI, Lemma 5.5 with the
deviation bound of the proof of Proposition 5.1): if, over the cascade and the rest of the disorder
jointly, the mean absolute deviation of the log-partition function with truncated cascade weights
is at most `D` at `u` and at the two displaced perturbations `u ± s e_p`, then the defect for the
mixed monomial `R^{p.1} T^{p.2}` is at most `(log 2 + Δ² + 3 D) / (s u_p b_p²)`, where `Δ²` is the
second difference of `cascadeTruncatedMeanLogPartition` in `u p` with step `s`. -/
theorem abs_cascade_enriched_ghirlandaGuerra_defect_le (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b)
    (hb0 : ∀ q, 0 ≤ b q) {K : ℝ} (hu : ∀ q, |u q| ≤ K) {p : ℕ × ℕ} (hbp : 0 < b p) (hup : 0 < u p)
    {s : ℝ} (hs : 0 < s) (hplusK : |u p + s| ≤ K) (hminusK : |u p - s| ≤ K) {t : ℝ} (ht : 0 ≤ t)
    {L : Finset (Fin r → ℕ)} [Nonempty L] {D : ℝ}
    (hdev : ∀ y0 ∈ ({u p - s, u p, u p + s} : Set ℝ),
      ∫ q, |enrichedLogPartition f (truncatedCascadeWeight L q.1) h b (update u p y0) q.2.1 q.2.2 -
          cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f b t h (update u p y0)|
        ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ])) ≤ D)
    {R : Type*} [Fintype R] [DecidableEq R] (r₀ : R) {Φ : (R → (Fin N → ℤˣ) × L) → ℝ}
    (hΦ : ∀ σ, |Φ σ| ≤ 1) :
    |(∫ q, ∫ σ, Φ (fun i => σ (some i)) *
          (∑ i ∈ univ.erase r₀, overlapMonomial[N, r, p, σ (some r₀), σ (some i)] -
            Fintype.card R * overlapMonomial[N, r, p, σ (some r₀), σ none])
          ∂(Measure.pi fun _ : Option R =>
            enrichedGibbs[N, f, truncatedCascadeWeight L q.1, h, b, u, q.2.1, q.2.2])
          ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ]))) +
        (∫ q, ∫ σ, Φ σ ∂(Measure.pi fun _ : R =>
            enrichedGibbs[N, f, truncatedCascadeWeight L q.1, h, b, u, q.2.1, q.2.2])
          ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ]))) *
        (∫ q, ∫ σ, overlapMonomial[N, r, p, σ 0, σ 1] ∂(Measure.pi fun _ : Fin 2 =>
            enrichedGibbs[N, f, truncatedCascadeWeight L q.1, h, b, u, q.2.1, q.2.2])
          ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ])))| ≤
      (Real.log 2 + (cascadeTruncatedMeanLogPartition ρ ζ L f b t h (update u p (u p + s)) +
          cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f b t h (update u p (u p - s)) -
          2 * cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f b t h u) + 3 * D) /
        (s * u p * b p ^ 2) := by
  have hupd : ∀ y0 ∈ ({u p - s, u p, u p + s} : Set ℝ), ∀ q, |update u p y0 q| ≤ K := by
    rintro y0 hy0
    refine (Function.forall_update_iff u fun _ z => |z| ≤ K).2 ⟨?_, fun q _ => hu q⟩
    rcases hy0 with rfl | rfl | rfl
    exacts [hminusK, hu p, hplusK]
  have hjoint := fun y0 hy0 =>
    integral_cascade_enrichedLogPartition_truncatedCascadeWeight (ρ := ρ) hN hζ0 hζ1 hmono hf hC h0
      hm hb hb0 (hupd y0 hy0) ht (L := L)
  have hplus := hjoint _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  have hminus := hjoint _ (Set.mem_insert _ _)
  have hzero := hjoint _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  rw [update_eq_self] at hzero
  refine abs_enriched_ghirlandaGuerra_defect_le_of_random_weights hN hf (μ := cascadeLaw(ζ))
    (measurable_truncatedCascadeWeight L) hb hb0 hu hbp hup hs _
    ((memLp_two_cascade_enrichedLogPartition_truncatedCascadeWeight (K := 0) hN hζ0 hζ1 hmono
      hf hC h0 hm hb hb0 (fun _ => by simp) ht).integrable one_le_two) (fun y0 hy0 => ?_) ?_ r₀ hΦ
  · rw [hjoint y0 hy0]
    exact hdev y0 hy0
  · rw [hplus, hminus, hzero]

/-- **The joint Ghirlanda–Guerra defect bound for the model with truncated cascade weights,
averaged over the cascade** (OpenAI, Lemma 5.5 with the deviation bound of the proof of
Proposition 5.1): for every `ε > 0` and all large enough finite leaf sets `L`, the defect for the
mixed monomial `R^{p.1} T^{p.2}`, with all Gibbs averages taken over the cascade and the rest of the
disorder jointly, is at most `(log 2 + Δ² + 3 (√V + 2 √(Var log W) + ε)) / (s u_p b_p²)`. Here `Δ²`
is the second difference in `u p` with step `s` of `cascadeTruncatedMeanLogPartition` and
`V = N h_r + K² ∑ b² + 2 C² N t`. -/
theorem eventually_abs_cascade_enriched_ghirlandaGuerra_defect_le (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b)
    (hb0 : ∀ q, 0 ≤ b q) {K : ℝ} (hu : ∀ q, |u q| ≤ K) {p : ℕ × ℕ} (hbp : 0 < b p) (hup : 0 < u p)
    {s : ℝ} (hs : 0 < s) (hplusK : |u p + s| ≤ K) (hminusK : |u p - s| ≤ K) {t : ℝ} (ht : 0 ≤ t)
    {ε : ℝ} (hε : 0 < ε) {R : Type*} [Fintype R] [DecidableEq R] (r₀ : R)
    {Φ : ∀ L : Finset (Fin r → ℕ), (R → (Fin N → ℤˣ) × L) → ℝ} (hΦ : ∀ L σ, |Φ L σ| ≤ 1) :
    ∀ᶠ L : Finset (Fin r → ℕ) in atTop,
      |(∫ q, ∫ σ, Φ L (fun i => σ (some i)) *
          (∑ i ∈ univ.erase r₀, overlapMonomial[N, r, p, σ (some r₀), σ (some i)] -
            Fintype.card R * overlapMonomial[N, r, p, σ (some r₀), σ none])
          ∂(Measure.pi fun _ : Option R =>
            enrichedGibbs[N, f, truncatedCascadeWeight L q.1, h, b, u, q.2.1, q.2.2])
          ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ]))) +
        (∫ q, ∫ σ, Φ L σ ∂(Measure.pi fun _ : R =>
            enrichedGibbs[N, f, truncatedCascadeWeight L q.1, h, b, u, q.2.1, q.2.2])
          ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ]))) *
        (∫ q, ∫ σ, overlapMonomial[N, r, p, σ 0, σ 1] ∂(Measure.pi fun _ : Fin 2 =>
            enrichedGibbs[N, f, truncatedCascadeWeight L q.1, h, b, u, q.2.1, q.2.2])
          ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ])))| ≤
      (Real.log 2 + (cascadeTruncatedMeanLogPartition ρ ζ L f b t h (update u p (u p + s)) +
          cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f b t h (update u p (u p - s)) -
          2 * cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f b t h u) +
        3 * (√(N * h (Fin.last r) + K ^ 2 * ∑' q, b q ^ 2 + 2 * (C : ℝ) ^ 2 * (N * t).toNNReal) +
          2 * √(Var[fun u_c => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i).toReal;
            cascadeLaw(ζ)]) + ε)) / (s * u p * b p ^ 2) := by
  have hupd : ∀ y0, |y0| ≤ K → ∀ q, |update u p y0 q| ≤ K := fun y0 hy0 =>
    (Function.forall_update_iff u fun _ z => |z| ≤ K).2 ⟨hy0, fun q _ => hu q⟩
  have hdev := fun y0 (hy0 : |y0| ≤ K) =>
    eventually_integral_abs_cascade_enrichedLogPartition_sub_le (ρ := ρ) hN hζ0 hζ1 hmono hf hC h0
      hm hb hb0 (hupd y0 hy0) ht hε
  filter_upwards [eventually_finset_mem_atTop (fun _ => 0), hdev _ hminusK, hdev _ hplusK,
    eventually_integral_abs_cascade_enrichedLogPartition_sub_le (ρ := ρ) hN hζ0 hζ1 hmono hf hC h0
      hm hb hb0 hu ht hε] with L hL hdm hdp hd0
  have : Nonempty L := ⟨⟨fun _ => 0, hL⟩⟩
  refine abs_cascade_enriched_ghirlandaGuerra_defect_le hN hζ0 hζ1 hmono hf hC h0 hm hb hb0 hu hbp
    hup hs hplusK hminusK ht (fun y0 hy0 => ?_) r₀ (hΦ L)
  rcases hy0 with rfl | rfl | rfl
  · exact hdm
  · rw [update_eq_self]; exact hd0
  · exact hdp

/-- **The joint Ghirlanda–Guerra defect bound, uniformly on the comparison box** (OpenAI, Lemma 5.5
with the deviation bound of the proof of Proposition 5.1): for every `ε > 0` and all large enough
finite leaf sets `L`, the bound of `abs_cascade_enriched_ghirlandaGuerra_defect_le` holds at every
parameter `x = (t, h, v)` of the box and every coordinate `j` with `1 ≤ v_j - s` and
`v_j + s ≤ 2`, with `D = √(N h_r + 4 ∑ b² + 2 C² N t) + 2 √(Var log W) + ε`. The perturbation is
`u = extend enum v (3/2)`, and `Δ²` is the second difference along the box coordinate `j`. Since the
threshold on `L` does not depend on `x`, the bound applies at minimizers that depend on `L`. -/
theorem eventually_forall_comparisonBox_abs_cascade_enriched_ghirlandaGuerra_defect_le
    (hN : N ≠ 0) {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    {m : ℕ} (enum : Fin m ↪ ℕ × ℕ) {α H ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : Finset (Fin r → ℕ) in atTop, ∀ x ∈ comparisonBox[r, m, α, H], ∀ j : Fin m,
      0 < b (enum j) → ∀ s > 0, 1 ≤ x.2.2 j - s → x.2.2 j + s ≤ 2 →
      ∀ (R : Type u) [Fintype R] [DecidableEq R] (r₀ : R) (Φ : (R → (Fin N → ℤˣ) × L) → ℝ),
      (∀ σ, |Φ σ| ≤ 1) →
      |(∫ q, ∫ σ, Φ (fun i => σ (some i)) *
          (∑ i ∈ univ.erase r₀, overlapMonomial[N, r, enum j, σ (some r₀), σ (some i)] -
            Fintype.card R * overlapMonomial[N, r, enum j, σ (some r₀), σ none])
          ∂(Measure.pi fun _ : Option R => enrichedGibbs[N, f, truncatedCascadeWeight L q.1,
            x.2.1, b, extend enum x.2.2 fun _ => (3 / 2 : ℝ), q.2.1, q.2.2])
          ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * x.1).toNNReal).prod enrichedLaw[N, L, ρ]))) +
        (∫ q, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => enrichedGibbs[N, f,
            truncatedCascadeWeight L q.1, x.2.1, b, extend enum x.2.2 fun _ => (3 / 2 : ℝ), q.2.1,
            q.2.2])
          ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * x.1).toNNReal).prod enrichedLaw[N, L, ρ]))) *
        (∫ q, ∫ σ, overlapMonomial[N, r, enum j, σ 0, σ 1] ∂(Measure.pi fun _ : Fin 2 =>
            enrichedGibbs[N, f, truncatedCascadeWeight L q.1, x.2.1, b,
              extend enum x.2.2 fun _ => (3 / 2 : ℝ), q.2.1, q.2.2])
          ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * x.1).toNNReal).prod enrichedLaw[N, L, ρ])))| ≤
      (Real.log 2 + (cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f b x.1 x.2.1
            (extend enum (update x.2.2 j (x.2.2 j + s)) fun _ => (3 / 2 : ℝ)) +
          cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f b x.1 x.2.1
            (extend enum (update x.2.2 j (x.2.2 j - s)) fun _ => (3 / 2 : ℝ)) -
          2 * cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f b x.1 x.2.1
            (extend enum x.2.2 fun _ => (3 / 2 : ℝ))) +
        3 * (√(N * x.2.1 (Fin.last r) + 2 ^ 2 * ∑' p, b p ^ 2 +
            2 * (C : ℝ) ^ 2 * (N * x.1).toNNReal) +
          2 * √(Var[fun u_c => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i).toReal;
            cascadeLaw(ζ)]) + ε)) / (s * x.2.2 j * b (enum j) ^ 2) := by
  filter_upwards [eventually_finset_mem_atTop (fun _ => 0),
    eventually_forall_comparisonBox_integral_abs_cascade_enrichedMeanLogPartition_sub_le (ρ := ρ) hN
      hζ0 hζ1 hmono hf hC hb hb0 enum hε (α := α) (H := H)] with L hL hU x hx j hbj s hs hminus
    hplus R _ _ r₀ Φ hΦ
  have : Nonempty L := ⟨⟨fun _ => 0, hL⟩⟩
  have hv := fun i => hx.2.2 i (Set.mem_univ i)
  have huj : extend enum x.2.2 (fun _ => (3 / 2 : ℝ)) (enum j) = x.2.2 j :=
    enum.injective.extend_apply _ _ _
  have hupd := fun y0 => (enum.injective.extend_update x.2.2 (fun _ => (3 / 2 : ℝ)) j y0).symm
  have hup : 0 < extend enum x.2.2 (fun _ => (3 / 2 : ℝ)) (enum j) := by
    rw [huj]; linarith [(hv j).1]
  have hplusK : |extend enum x.2.2 (fun _ => (3 / 2 : ℝ)) (enum j) + s| ≤ 2 := by
    rw [huj]; exact abs_le.2 ⟨by linarith [(hv j).1], hplus⟩
  have hminusK : |extend enum x.2.2 (fun _ => (3 / 2 : ℝ)) (enum j) - s| ≤ 2 := by
    rw [huj]; exact abs_le.2 ⟨by linarith [(hv j).1], by linarith [(hv j).2]⟩
  have hdefect := abs_cascade_enriched_ghirlandaGuerra_defect_le (ρ := ρ) hN hζ0 hζ1 hmono hf hC
    hx.2.1.1 hx.2.1.2.1 hb hb0 (abs_extend_perturbation_le_two enum hv) hbj hup hs hplusK hminusK
    hx.1.1 (L := L) (D := √(N * x.2.1 (Fin.last r) + 2 ^ 2 * ∑' p, b p ^ 2 +
      2 * (C : ℝ) ^ 2 * (N * x.1).toNNReal) +
        2 * √(Var[fun u_c => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i).toReal;
          cascadeLaw(ζ)]) + ε) (fun y0 hy0 => ?_) r₀ hΦ
  · rwa [huj, hupd, hupd] at hdefect
  · have hy : y0 ∈ Set.Icc (1 : ℝ) 2 := by
      rw [huj] at hy0
      rcases hy0 with rfl | rfl | rfl
      exacts [⟨hminus, by linarith [(hv j).2]⟩, hv j, ⟨by linarith [(hv j).1], hplus⟩]
    have hz := update_mem_comparisonBox hx j hy
    rw [hupd]
    exact (integral_abs_cascade_enrichedLogPartition_sub_le_add hN hζ0 hζ1 hmono hf hC hz.2.1.1
      hz.2.1.2.1 hb hb0 (abs_extend_perturbation_le_two enum fun i => hz.2.2 i (Set.mem_univ i))
      hz.1.1).trans (by linarith [hU _ hz])

/-- **The joint Ghirlanda–Guerra defect bound at minimizers of the comparison functional**
(OpenAI, Lemma 5.5 with (5.16)): for every `ε > 0` and all large enough finite leaf sets `L`, at
every minimizer `x = (t, h, v)` of `cascadeComparisonFunctional` on the box, and every coordinate
`j` with `1 ≤ v_j - s` and `v_j + s ≤ 2`, the defect for the mixed monomial `R^{p.1} T^{p.2}` with
`p = enum j` is at most `(log 2 + 2 N pen_j s² + 3 D) / (s v_j b_p²)`, where
`D = √(N h_r + 4 ∑ b² + 2 C² N t) + 2 √(Var log W) + ε`. The threshold on `L` does not depend on
the minimizer, which may depend on `L`. -/
theorem eventually_forall_isMinOn_abs_cascade_enriched_ghirlandaGuerra_defect_le
    (hN : N ≠ 0) {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    (q : Fin (r + 1) → ℝ) (S_q V_q δ : ℝ) {m : ℕ} (enum : Fin m ↪ ℕ × ℕ) (pen : Fin m → ℝ)
    {α H ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : Finset (Fin r → ℕ) in atTop, ∀ x ∈ comparisonBox[r, m, α, H],
      IsMinOn (cascadeComparisonFunctional (N := N) ρ ζ L f b q S_q V_q δ enum pen)
        comparisonBox[r, m, α, H] x → ∀ j : Fin m,
      0 < b (enum j) → ∀ s > 0, 1 ≤ x.2.2 j - s → x.2.2 j + s ≤ 2 →
      ∀ (R : Type u) [Fintype R] [DecidableEq R] (r₀ : R) (Φ : (R → (Fin N → ℤˣ) × L) → ℝ),
      (∀ σ, |Φ σ| ≤ 1) →
      |(∫ q, ∫ σ, Φ (fun i => σ (some i)) *
          (∑ i ∈ univ.erase r₀, overlapMonomial[N, r, enum j, σ (some r₀), σ (some i)] -
            Fintype.card R * overlapMonomial[N, r, enum j, σ (some r₀), σ none])
          ∂(Measure.pi fun _ : Option R => enrichedGibbs[N, f, truncatedCascadeWeight L q.1,
            x.2.1, b, extend enum x.2.2 fun _ => (3 / 2 : ℝ), q.2.1, q.2.2])
          ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * x.1).toNNReal).prod enrichedLaw[N, L, ρ]))) +
        (∫ q, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => enrichedGibbs[N, f,
            truncatedCascadeWeight L q.1, x.2.1, b, extend enum x.2.2 fun _ => (3 / 2 : ℝ), q.2.1,
            q.2.2])
          ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * x.1).toNNReal).prod enrichedLaw[N, L, ρ]))) *
        (∫ q, ∫ σ, overlapMonomial[N, r, enum j, σ 0, σ 1] ∂(Measure.pi fun _ : Fin 2 =>
            enrichedGibbs[N, f, truncatedCascadeWeight L q.1, x.2.1, b,
              extend enum x.2.2 fun _ => (3 / 2 : ℝ), q.2.1, q.2.2])
          ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * x.1).toNNReal).prod enrichedLaw[N, L, ρ])))| ≤
      (Real.log 2 + 2 * N * pen j * s ^ 2 +
        3 * (√(N * x.2.1 (Fin.last r) + 2 ^ 2 * ∑' p, b p ^ 2 +
            2 * (C : ℝ) ^ 2 * (N * x.1).toNNReal) +
          2 * √(Var[fun u_c => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i).toReal;
            cascadeLaw(ζ)]) + ε)) / (s * x.2.2 j * b (enum j) ^ 2) := by
  filter_upwards [eventually_forall_comparisonBox_abs_cascade_enriched_ghirlandaGuerra_defect_le
    (ρ := ρ) hN hζ0 hζ1 hmono hf hC hb hb0 enum hε (α := α) (H := H)] with L hL x hx hmin j hbj s hs
    hminus hplus R _ _ r₀ Φ hΦ
  have hv := hx.2.2 j (Set.mem_univ j)
  have hΔ := second_difference_cascadeTruncatedMeanLogPartition_le hN ζ L f b q S_q V_q δ enum pen
    (isMinOn_iff.1 hmin _ (update_mem_comparisonBox hx j ⟨by linarith [hv.1], hplus⟩))
    (isMinOn_iff.1 hmin _ (update_mem_comparisonBox hx j ⟨hminus, by linarith [hv.2]⟩))
  refine (hL x hx j hbj s hs hminus hplus R r₀ Φ hΦ).trans (div_le_div_of_nonneg_right ?_ ?_)
  · linarith
  · have : 0 < x.2.2 j := by linarith [hv.1]
    positivity

/-- **The joint Ghirlanda–Guerra defect bound at minimizers, with the shifts placed by the
penalty** (OpenAI, Lemma 5.5 with (5.12) and (5.16)): as
`eventually_forall_isMinOn_abs_cascade_enriched_ghirlandaGuerra_defect_le`, but the hypothesis that
`v_j ± s` lies in `[1, 2]` is replaced by `0 < pen_j`, `s ≤ 1/2` and
`2 (∑ b²) / N ≤ pen_j (1/2 - s)²`. At a minimizer the penalty is at most `2 (∑ b²) / N`
(`sum_penalty_le_of_le_cascadeComparisonFunctional`), so `|v_j - 3/2| ≤ 1/2 - s`. -/
theorem eventually_forall_isMinOn_abs_cascade_enriched_ghirlandaGuerra_defect_le_of_penalty
    (hN : N ≠ 0) {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    (q : Fin (r + 1) → ℝ) (S_q V_q δ : ℝ) {m : ℕ} (enum : Fin m ↪ ℕ × ℕ) {pen : Fin m → ℝ}
    (hpen : ∀ i, 0 ≤ pen i) {α H ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : Finset (Fin r → ℕ) in atTop, ∀ x ∈ comparisonBox[r, m, α, H],
      IsMinOn (cascadeComparisonFunctional (N := N) ρ ζ L f b q S_q V_q δ enum pen)
        comparisonBox[r, m, α, H] x → ∀ j : Fin m, 0 < b (enum j) → 0 < pen j →
      ∀ s > 0, s ≤ 1 / 2 →
      2 * (∑' p, b p ^ 2) / N ≤ pen j * (1 / 2 - s) ^ 2 →
      ∀ (R : Type u) [Fintype R] [DecidableEq R] (r₀ : R) (Φ : (R → (Fin N → ℤˣ) × L) → ℝ),
      (∀ σ, |Φ σ| ≤ 1) →
      |(∫ q, ∫ σ, Φ (fun i => σ (some i)) *
          (∑ i ∈ univ.erase r₀, overlapMonomial[N, r, enum j, σ (some r₀), σ (some i)] -
            Fintype.card R * overlapMonomial[N, r, enum j, σ (some r₀), σ none])
          ∂(Measure.pi fun _ : Option R => enrichedGibbs[N, f, truncatedCascadeWeight L q.1,
            x.2.1, b, extend enum x.2.2 fun _ => (3 / 2 : ℝ), q.2.1, q.2.2])
          ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * x.1).toNNReal).prod enrichedLaw[N, L, ρ]))) +
        (∫ q, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => enrichedGibbs[N, f,
            truncatedCascadeWeight L q.1, x.2.1, b, extend enum x.2.2 fun _ => (3 / 2 : ℝ), q.2.1,
            q.2.2])
          ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * x.1).toNNReal).prod enrichedLaw[N, L, ρ]))) *
        (∫ q, ∫ σ, overlapMonomial[N, r, enum j, σ 0, σ 1] ∂(Measure.pi fun _ : Fin 2 =>
            enrichedGibbs[N, f, truncatedCascadeWeight L q.1, x.2.1, b,
              extend enum x.2.2 fun _ => (3 / 2 : ℝ), q.2.1, q.2.2])
          ∂(cascadeLaw(ζ).prod ((poissonMeasure (N * x.1).toNNReal).prod enrichedLaw[N, L, ρ])))| ≤
      (Real.log 2 + 2 * N * pen j * s ^ 2 +
        3 * (√(N * x.2.1 (Fin.last r) + 2 ^ 2 * ∑' p, b p ^ 2 +
            2 * (C : ℝ) ^ 2 * (N * x.1).toNNReal) +
          2 * √(Var[fun u_c => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i).toReal;
            cascadeLaw(ζ)]) + ε)) / (s * x.2.2 j * b (enum j) ^ 2) := by
  filter_upwards [eventually_finset_mem_atTop (fun _ => 0),
    eventually_forall_isMinOn_abs_cascade_enriched_ghirlandaGuerra_defect_le (ρ := ρ) hN hζ0 hζ1
      hmono hf hC hb hb0 q S_q V_q δ enum pen hε (α := α) (H := H)] with L hL hdef x hx hmin j hbj
    hpj s hs hs2 hB R _ _ r₀ Φ hΦ
  have : Nonempty L := ⟨⟨_, hL⟩⟩
  have hsum := sum_penalty_le_of_le_cascadeComparisonFunctional hN hζ0 hζ1 hmono hf hC hb hb0 q
    S_q V_q δ enum pen hx
    (isMinOn_iff.1 hmin _ ⟨hx.1, hx.2.1, fun _ _ => ⟨by norm_num, by norm_num⟩⟩)
  have hj : pen j * (x.2.2 j - 3 / 2) ^ 2 ≤ pen j * (1 / 2 - s) ^ 2 :=
    ((single_le_sum (fun i _ => mul_nonneg (hpen i) (sq_nonneg _)) (mem_univ j)).trans
      hsum).trans hB
  have hv := abs_le.1 (abs_le_of_sq_le_sq (le_of_mul_le_mul_left hj hpj) (by linarith))
  exact hdef x hx hmin j hbj s hs (by linarith [hv.1]) (by linarith [hv.2]) R r₀ Φ hΦ

/-- **The joint Ghirlanda–Guerra defect of the law of the overlap arrays at minimizers** (OpenAI,
Lemma 5.5, before the limit): for every `ε > 0` and all large enough finite leaf sets `L`, at every
minimizer `x = (t, h, v)` of `cascadeComparisonFunctional` on the box and every coordinate `j`
satisfying the conditions of
`eventually_forall_isMinOn_abs_cascade_enriched_ghirlandaGuerra_defect_le_of_penalty`, let `Λ` be
the law of the array of pairs `(R(σˡ, σˡ'), T(γˡ, γˡ'))` of spin and tree overlaps of a sample from
the Gibbs measure, averaged over the cascade and the rest of the disorder. Then the two sides of the
joint Ghirlanda–Guerra identity for a monomial in the entries of the first `n` replicas and
`R^{p₁} T^{p₂}`, `p = enum j`, differ by at most the bound of that theorem. This is the input of
`ghirlandaGuerra_prod_of_tendsto`. -/
theorem eventually_forall_isMinOn_abs_overlapArray_ghirlandaGuerra_defect_le
    (hN : N ≠ 0) {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    (q : Fin (r + 1) → ℝ) (S_q V_q δ : ℝ) {m : ℕ} (enum : Fin m ↪ ℕ × ℕ) {pen : Fin m → ℝ}
    (hpen : ∀ i, 0 ≤ pen i) {α H ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : Finset (Fin r → ℕ) in atTop, ∀ x ∈ comparisonBox[r, m, α, H],
      IsMinOn (cascadeComparisonFunctional (N := N) ρ ζ L f b q S_q V_q δ enum pen)
        comparisonBox[r, m, α, H] x → ∀ j : Fin m, 0 < b (enum j) → 0 < pen j →
      ∀ s > 0, s ≤ 1 / 2 → 2 * (∑' p, b p ^ 2) / N ≤ pen j * (1 / 2 - s) ^ 2 →
      ∀ Λ : Measure (ℕ → ℕ → ℝ × ℝ),
      Λ = (((cascadeLaw(ζ).prod ((poissonMeasure (N * x.1).toNNReal).prod
        enrichedLaw[N, L, ρ])).bind
        fun q => Measure.infinitePi fun _ : ℕ => enrichedGibbs[N, f, truncatedCascadeWeight L q.1,
          x.2.1, b, extend enum x.2.2 fun _ => (3 / 2 : ℝ), q.2.1, q.2.2]).map
        enrichedOverlapArray[N, r]) →
      ∀ (n : ℕ) (k : Fin n) (m₁ m₂ : {p : Fin n × Fin n // p.1 ≠ p.2} → ℕ),
      |n * ∫ B, (∏ e, (offDiag[n, B] e).1 ^ m₁ e * (offDiag[n, B] e).2 ^ m₂ e) *
            ((B k n).1 ^ (enum j).1 * (B k n).2 ^ (enum j).2) ∂Λ -
          ((∫ B, ∏ e, (offDiag[n, B] e).1 ^ m₁ e * (offDiag[n, B] e).2 ^ m₂ e ∂Λ) *
            (∫ B, (B 0 1).1 ^ (enum j).1 * (B 0 1).2 ^ (enum j).2 ∂Λ) +
          ∑ k' ∈ univ.erase k, ∫ B, (∏ e, (offDiag[n, B] e).1 ^ m₁ e *
            (offDiag[n, B] e).2 ^ m₂ e) * ((B k k').1 ^ (enum j).1 * (B k k').2 ^ (enum j).2) ∂Λ)| ≤
      (Real.log 2 + 2 * N * pen j * s ^ 2 +
        3 * (√(N * x.2.1 (Fin.last r) + 2 ^ 2 * ∑' p, b p ^ 2 +
            2 * (C : ℝ) ^ 2 * (N * x.1).toNNReal) +
          2 * √(Var[fun u_c => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel u_c α i).toReal;
            cascadeLaw(ζ)]) + ε)) / (s * x.2.2 j * b (enum j) ^ 2) := by
  filter_upwards [eventually_finset_mem_atTop (fun _ => 0),
    eventually_forall_isMinOn_abs_cascade_enriched_ghirlandaGuerra_defect_le_of_penalty (ρ := ρ) hN
      hζ0 hζ1 hmono hf hC hb hb0 q S_q V_q δ enum hpen hε (α := α) (H := H)] with L hL0 hL x hx
    hmin j hbj hpj s hs hs2 hB Λ hΛ n k m₁ m₂
  have : Nonempty L := ⟨⟨_, hL0⟩⟩
  have e := integral_pi_ghirlandaGuerra_defect_eq
    (measurable_enrichedGibbs_uncurry hf (measurable_truncatedCascadeWeight L) x.2.1 b
      (extend enum x.2.2 fun _ => (3 / 2 : ℝ)))
    (K := enrichedOverlap[N, r])
    (measurable_of_finite _) hΛ k (f := fun z => ∏ e, (z e).1 ^ m₁ e * (z e).2 ^ m₂ e)
    (ψ := fun z : ℝ × ℝ => z.1 ^ (enum j).1 * z.2 ^ (enum j).2) (by fun_prop) (by fun_prop)
    (C := 1) (D := 1)
    (fun σ => abs_prod_pow_mul_pow_le_one _ (fun e _ => (abs_enrichedOverlap_le_one _ _).1)
      (fun e _ => (abs_enrichedOverlap_le_one _ _).2) _ _)
    (fun a a' => abs_pow_mul_pow_le_one (abs_enrichedOverlap_le_one a a').1
      (abs_enrichedOverlap_le_one a a').2 _ _)
  rw [← abs_neg, ← e]
  have h := hL x hx hmin j hbj hpj s hs hs2 hB (Fin n) k
    (fun σ => ∏ e : {p : Fin n × Fin n // p.1 ≠ p.2},
      ((N : ℝ)⁻¹ * ((fun i => (((σ e.val.1).1 i : ℤ) : ℝ)) ⬝ᵥ
        fun i => (((σ e.val.2).1 i : ℤ) : ℝ))) ^ m₁ e *
      (((Fin.prefixOverlap (σ e.val.1).2.val (σ e.val.2).2.val : ℕ) + 1 : ℝ) / (r + 1)) ^ m₂ e)
    (fun σ => abs_prod_pow_mul_pow_le_one _ (fun e _ => (abs_enrichedOverlap_le_one _ _).1)
      (fun e _ => (abs_enrichedOverlap_le_one _ _).2) _ _)
  simp only [Fintype.card_fin] at h
  exact h

end SpinGlasses

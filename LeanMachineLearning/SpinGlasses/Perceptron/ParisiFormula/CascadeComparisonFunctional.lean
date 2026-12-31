/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldFunctionalGrowth
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ZeroTimeTruncation
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CascadeEnrichedModel
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldPathExtension
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.VariationalFormula

/-!
# The comparison functional of the finite-leaf enriched model

The upper bound for the free energy (OpenAI, Proposition 5.1) minimizes a penalized functional
`J_N(t, h, u)`, Eq. (5.9), over a compact box of the pattern density `t`, the field path `h` and the
free coordinates `u` of the perturbation. This file defines the functional for the cascade-averaged
finite-leaf model and shows that its minimizers avoid the faces `t = 0` and `h_r = H` (Lemma 5.4).

## Main declarations

* `SpinGlasses.cascadeComparisonFunctional`: the functional `J_N`.
* `SpinGlasses.continuousOn_cascadeComparisonFunctional`: its continuity on the compact box.
* `SpinGlasses.sum_penalty_le_of_le_cascadeComparisonFunctional`,
  `SpinGlasses.second_difference_cascadeTruncatedMeanLogPartition_le`: the penalty (5.12) and the
  second difference (5.16) at a minimizer.
* `SpinGlasses.inv_mul_cascadeTruncatedMeanLogPartition_le`: an upper bound for the mean
  log-partition function per spin by its value at `t = 0`.
* `SpinGlasses.isingFieldFunctional_extendFieldPath_add_le`: the growth of `ℓ(h)` in the last value
  `h_r` of the field path.
* `SpinGlasses.cascadeComparisonFunctional_zero_t_ge`,
  `SpinGlasses.cascadeTruncatedMeanLogPartition_uniform_zero_t_zero_u_le_isingEntropy`: the lower
  bound on the face `t = 0`, for general and for uniform weights of the spins.
* `SpinGlasses.cascadeComparisonFunctional_top_face_ge`: the lower bound on the face `h_r = H`,
  Eq. (5.11).

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 5.1–5.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function Filter Topology
open scoped Matrix NNReal ENNReal

namespace SpinGlasses

/-- **Comparison functional `J_N` for the cascade-averaged finite-leaf enriched model**
(the analogue of OpenAI, Eq. (5.9)):
`J_N(t, h, u) = -N⁻¹ cascadeTruncatedMeanLogPartition(t, h, u) - ½ ∑ w_i q_i h_i + S_q +
  t (V_q + δ) + ∑_{j < m} pen_j (u_j - 3/2)²`.
It differs from (5.9) in four ways: the cascade is truncated to the finite leaf set `L`; the
numbers `S_q` and `V_q` are parameters (the paper's `S_I(q)` and `V_f(q)`); the penalty weights
`pen_j` are parameters (the paper's `2^{-j}`); and only the `m` coordinates `enum j` of the
perturbation are free, the others being fixed at `3/2`. -/
noncomputable def cascadeComparisonFunctional {𝒳 : Type*} [MeasurableSpace 𝒳]
    (ρ : Measure 𝒳) {r N m : ℕ} (ζ : ℕ → ℝ)
    (L : Finset (Fin r → ℕ)) (f : (Fin N → ℤˣ) → 𝒳 → ℝ) (m₀ : (Fin N → ℤˣ) → ℝ)
    (b : ℕ × ℕ → ℝ) (q : Fin (r + 1) → ℝ) (S_q V_q δ : ℝ) (enum : Fin m ↪ ℕ × ℕ) (pen : Fin m → ℝ)
    (x : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ)) : ℝ :=
  -(N : ℝ)⁻¹ * cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b x.1 x.2.1
      (Function.extend enum x.2.2 fun _ => (3 / 2 : ℝ)) -
    (2 : ℝ)⁻¹ * ∑ i : Fin (r + 1),
      ((if i.val + 1 ≤ r then ζ i.val else 1) -
        (if i.val = 0 then 0 else if i.val ≤ r then ζ (i.val - 1) else 1)) * q i * x.2.1 i +
    S_q + x.1 * (V_q + δ) +
    ∑ j : Fin m, pen j * (x.2.2 j - 3 / 2) ^ 2

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ρ : Measure 𝒳} [IsProbabilityMeasure ρ]

/-- **Lipschitz bound for `cascadeTruncatedMeanLogPartition` on the comparison box**, with the
constant `C N + 3/2 N + 4 ∑ b²` of `abs_enrichedMeanLogPartition_sub_le_mul_dist`. -/
theorem abs_cascadeTruncatedMeanLogPartition_sub_le_mul_dist {r N m : ℕ} (hN : N ≠ 0)
    {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {L : Finset (Fin r → ℕ)} [Nonempty L]
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1)
    {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) (enum : Fin m ↪ ℕ × ℕ) {α H : ℝ}
    {x y : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ)} (hx : x ∈ comparisonBox[r, m, α, H])
    (hy : y ∈ comparisonBox[r, m, α, H]) :
    |cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b x.1 x.2.1
        (Function.extend enum x.2.2 fun _ => (3 / 2 : ℝ)) -
      cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b y.1 y.2.1
        (Function.extend enum y.2.2 fun _ => (3 / 2 : ℝ))| ≤
      ((C : ℝ) * N + (3 / 2 : ℝ) * N + 4 * ∑' p, b p ^ 2) * dist x y := by
  simp only [cascadeTruncatedMeanLogPartition]
  rw [← integral_sub (integrable_enrichedMeanLogPartition_truncatedCascadeWeight hN hζ0 hζ1 hmono
      hf hC hm₀ hx.2.1.1 hx.2.1.2.1 hb hb0
      (abs_extend_perturbation_le_two enum fun j => hx.2.2 j (Set.mem_univ j)) hx.1.1)
    (integrable_enrichedMeanLogPartition_truncatedCascadeWeight hN hζ0 hζ1 hmono hf hC hm₀ hy.2.1.1
      hy.2.1.2.1 hb hb0 (abs_extend_perturbation_le_two enum fun j => hy.2.2 j (Set.mem_univ j))
      hy.1.1)]
  have h := norm_integral_le_of_ae_norm_le (μ := cascadeLaw(ζ))
    (C := ((C : ℝ) * N + (3 / 2 : ℝ) * N + 4 * ∑' p, b p ^ 2) * dist x y)
    (ae_of_all _ fun u_c => (Real.norm_eq_abs _).trans_le
      (abs_enrichedMeanLogPartition_sub_le_mul_dist (ρ := ρ) hN hf hC configWeight[m₀, L, u_c]
        hb hb0 enum hx hy))
  rwa [Real.norm_eq_abs] at h

/-- **Continuity of `cascadeComparisonFunctional` on the compact parameter box**
`[0, α] × {0 ≤ h_0 ≤ … ≤ h_r ≤ H} × [1, 2]^m`. -/
theorem continuousOn_cascadeComparisonFunctional {r N m : ℕ} (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} [Nonempty L] {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1) {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    (q : Fin (r + 1) → ℝ) (S_q V_q δ : ℝ) (enum : Fin m ↪ ℕ × ℕ) (pen : Fin m → ℝ) {α H : ℝ} :
    ContinuousOn (cascadeComparisonFunctional (N := N) ρ ζ L f m₀ b q S_q V_q δ enum pen)
      comparisonBox[r, m, α, H] := by
  set S : Set (ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ)) := comparisonBox[r, m, α, H]
  set u_of : (Fin m → ℝ) → ℕ × ℕ → ℝ := fun v => Function.extend enum v (fun _ => (3 / 2 : ℝ))
  have hF_lip : ContinuousOn (fun x : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ) =>
      cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b x.1 x.2.1 (u_of x.2.2)) S := by
    have hK0 : 0 ≤ (C : ℝ) * N + (3 / 2 : ℝ) * N + 4 * ∑' p, b p ^ 2 := by
      have hsq : 0 ≤ ∑' p, b p ^ 2 := tsum_nonneg fun p => sq_nonneg _
      positivity
    refine (LipschitzOnWith.of_dist_le_mul
      (K := Real.nnabs ((C : ℝ) * N + (3 / 2 : ℝ) * N + 4 * ∑' p, b p ^ 2))
      fun x hx y hy => ?_).continuousOn
    rw [Real.dist_eq, Real.coe_nnabs, abs_of_nonneg hK0]
    exact abs_cascadeTruncatedMeanLogPartition_sub_le_mul_dist hN hζ0 hζ1 hmono hf hC hm₀ hb hb0
      enum hx hy
  have h1 : ContinuousOn (fun x : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ) =>
      -(N : ℝ)⁻¹ *
        cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b x.1 x.2.1 (u_of x.2.2)) S :=
    continuousOn_const.mul hF_lip
  have h2 : ContinuousOn (fun x : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ) =>
      (2 : ℝ)⁻¹ * ∑ i : Fin (r + 1),
        ((if i.val + 1 ≤ r then ζ i.val else 1) -
          (if i.val = 0 then 0 else if i.val ≤ r then ζ (i.val - 1) else 1)) * q i * x.2.1 i) S :=
    (Continuous.continuousOn (by fun_prop))
  have h3 : ContinuousOn (fun x : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ) => S_q) S :=
    continuousOn_const
  have h4 : ContinuousOn (fun x : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ) => x.1 * (V_q + δ)) S :=
    (Continuous.continuousOn (by fun_prop))
  have h5 : ContinuousOn (fun x : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ) =>
      ∑ j : Fin m, pen j * (x.2.2 j - 3 / 2) ^ 2) S :=
    (Continuous.continuousOn (by fun_prop))
  exact (((h1.sub h2).add h3).add h4).add h5

omit [IsProbabilityMeasure ρ] in
/-- **Changing the perturbation in the comparison functional**: replacing the free coordinates `v`
by `v'` changes `cascadeComparisonFunctional` by `-N⁻¹` times the change of
`cascadeTruncatedMeanLogPartition` plus the change of the penalty. -/
theorem cascadeComparisonFunctional_perturbation_sub {r N m : ℕ} (ζ : ℕ → ℝ)
    (L : Finset (Fin r → ℕ)) (f : (Fin N → ℤˣ) → 𝒳 → ℝ) (m₀ : (Fin N → ℤˣ) → ℝ) (b : ℕ × ℕ → ℝ)
    (q : Fin (r + 1) → ℝ)
    (S_q V_q δ : ℝ) (enum : Fin m ↪ ℕ × ℕ) (pen : Fin m → ℝ)
    (x : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ)) (v' : Fin m → ℝ) :
    cascadeComparisonFunctional (N := N) ρ ζ L f m₀ b q S_q V_q δ enum pen (x.1, x.2.1, v') -
      cascadeComparisonFunctional (N := N) ρ ζ L f m₀ b q S_q V_q δ enum pen x =
      -(N : ℝ)⁻¹ * (cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b x.1 x.2.1
          (extend enum v' fun _ => (3 / 2 : ℝ)) -
        cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b x.1 x.2.1
          (extend enum x.2.2 fun _ => (3 / 2 : ℝ))) +
      (∑ j, pen j * (v' j - 3 / 2) ^ 2 - ∑ j, pen j * (x.2.2 j - 3 / 2) ^ 2) := by
  simp only [cascadeComparisonFunctional]
  ring

omit [IsProbabilityMeasure ρ] in
/-- **Moving one perturbation coordinate in the comparison functional**: changing the coordinate
`j` of `v` to `a` changes `cascadeComparisonFunctional` by `-N⁻¹` times the change of
`cascadeTruncatedMeanLogPartition` plus the change `pen_j ((a - 3/2)² - (v_j - 3/2)²)` of the
penalty. -/
theorem cascadeComparisonFunctional_update_sub {r N m : ℕ} (ζ : ℕ → ℝ) (L : Finset (Fin r → ℕ))
    (f : (Fin N → ℤˣ) → 𝒳 → ℝ) (m₀ : (Fin N → ℤˣ) → ℝ) (b : ℕ × ℕ → ℝ) (q : Fin (r + 1) → ℝ)
    (S_q V_q δ : ℝ)
    (enum : Fin m ↪ ℕ × ℕ) (pen : Fin m → ℝ) (x : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ)) (j : Fin m)
    (a : ℝ) :
    cascadeComparisonFunctional (N := N) ρ ζ L f m₀ b q S_q V_q δ enum pen
        (x.1, x.2.1, update x.2.2 j a) -
      cascadeComparisonFunctional (N := N) ρ ζ L f m₀ b q S_q V_q δ enum pen x =
      -(N : ℝ)⁻¹ * (cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b x.1 x.2.1
          (extend enum (update x.2.2 j a) fun _ => (3 / 2 : ℝ)) -
        cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b x.1 x.2.1
          (extend enum x.2.2 fun _ => (3 / 2 : ℝ))) +
      pen j * ((a - 3 / 2) ^ 2 - (x.2.2 j - 3 / 2) ^ 2) := by
  have hsum : ∑ i, pen i * (update x.2.2 j a i - 3 / 2) ^ 2 =
      ∑ i, pen i * (x.2.2 i - 3 / 2) ^ 2 + pen j * ((a - 3 / 2) ^ 2 - (x.2.2 j - 3 / 2) ^ 2) := by
    have hfun : (fun i => pen i * (update x.2.2 j a i - 3 / 2) ^ 2) =
        update (fun i => pen i * (x.2.2 i - 3 / 2) ^ 2) j (pen j * (a - 3 / 2) ^ 2) := by
      funext i
      rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [update_of_ne hij]
    rw [hfun, sum_update_of_mem (mem_univ j), sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ j)
      (fun i => pen i * (x.2.2 i - 3 / 2) ^ 2)]
    ring
  rw [cascadeComparisonFunctional_perturbation_sub, hsum]
  ring

omit [IsProbabilityMeasure ρ] in
/-- **The second difference of the mean at a minimizer of the comparison functional** (OpenAI,
(5.16)): if `cascadeComparisonFunctional` at `x` is at most its values at the two points where the
coordinate `j` of `v` is moved by `± s`, then the second difference of
`cascadeTruncatedMeanLogPartition` along this coordinate is at most `2 N pen_j s²`. -/
theorem second_difference_cascadeTruncatedMeanLogPartition_le {r N m : ℕ} (hN : N ≠ 0)
    (ζ : ℕ → ℝ) (L : Finset (Fin r → ℕ)) (f : (Fin N → ℤˣ) → 𝒳 → ℝ) (m₀ : (Fin N → ℤˣ) → ℝ)
    (b : ℕ × ℕ → ℝ)
    (q : Fin (r + 1) → ℝ) (S_q V_q δ : ℝ) (enum : Fin m ↪ ℕ × ℕ) (pen : Fin m → ℝ)
    {x : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ)} {j : Fin m} {s : ℝ}
    (hplus : cascadeComparisonFunctional (N := N) ρ ζ L f m₀ b q S_q V_q δ enum pen x ≤
      cascadeComparisonFunctional (N := N) ρ ζ L f m₀ b q S_q V_q δ enum pen
        (x.1, x.2.1, update x.2.2 j (x.2.2 j + s)))
    (hminus : cascadeComparisonFunctional (N := N) ρ ζ L f m₀ b q S_q V_q δ enum pen x ≤
      cascadeComparisonFunctional (N := N) ρ ζ L f m₀ b q S_q V_q δ enum pen
        (x.1, x.2.1, update x.2.2 j (x.2.2 j - s))) :
    cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b x.1 x.2.1
        (extend enum (update x.2.2 j (x.2.2 j + s)) fun _ => (3 / 2 : ℝ)) +
      cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b x.1 x.2.1
        (extend enum (update x.2.2 j (x.2.2 j - s)) fun _ => (3 / 2 : ℝ)) -
      2 * cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b x.1 x.2.1
        (extend enum x.2.2 fun _ => (3 / 2 : ℝ)) ≤ 2 * N * pen j * s ^ 2 := by
  have hp := cascadeComparisonFunctional_update_sub (ρ := ρ) ζ L f m₀ b q S_q V_q δ enum pen x j
    (x.2.2 j + s)
  have hm := cascadeComparisonFunctional_update_sub (ρ := ρ) ζ L f m₀ b q S_q V_q δ enum pen x j
    (x.2.2 j - s)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  set Δp := cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b x.1 x.2.1
    (extend enum (update x.2.2 j (x.2.2 j + s)) fun _ => (3 / 2 : ℝ)) -
      cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b x.1 x.2.1
        (extend enum x.2.2 fun _ => (3 / 2 : ℝ))
  set Δm := cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b x.1 x.2.1
    (extend enum (update x.2.2 j (x.2.2 j - s)) fun _ => (3 / 2 : ℝ)) -
      cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b x.1 x.2.1
        (extend enum x.2.2 fun _ => (3 / 2 : ℝ))
  have hle : (N : ℝ)⁻¹ * (Δp + Δm) ≤ 2 * pen j * s ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_left hle hNpos.le
  rw [← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul] at this
  linarith

/-- **The penalty at a minimizer is small** (OpenAI, (5.12)): if `cascadeComparisonFunctional` at a
point `x` of the box is at most its value at the same `(t, h)` with all free coordinates equal to
`3/2`, then `∑ j, pen_j (v_j - 3/2)² ≤ 2 (∑ b²) / N`. -/
theorem sum_penalty_le_of_le_cascadeComparisonFunctional {r N m : ℕ} (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} [Nonempty L] {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1) {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    (q : Fin (r + 1) → ℝ) (S_q V_q δ : ℝ) (enum : Fin m ↪ ℕ × ℕ) (pen : Fin m → ℝ) {α H : ℝ}
    {x : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ)} (hx : x ∈ comparisonBox[r, m, α, H])
    (hle : cascadeComparisonFunctional (N := N) ρ ζ L f m₀ b q S_q V_q δ enum pen x ≤
      cascadeComparisonFunctional (N := N) ρ ζ L f m₀ b q S_q V_q δ enum pen
        (x.1, x.2.1, fun _ => (3 / 2 : ℝ))) :
    ∑ j, pen j * (x.2.2 j - 3 / 2) ^ 2 ≤ 2 * (∑' p, b p ^ 2) / N := by
  have hd := cascadeComparisonFunctional_perturbation_sub (ρ := ρ) ζ L f m₀ b q S_q V_q δ enum pen x
    fun _ => (3 / 2 : ℝ)
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    sum_const_zero, zero_sub] at hd
  have hu := cascadeTruncatedMeanLogPartition_mem_Icc_of_perturbation (ρ := ρ) hN hζ0 hζ1 hmono
    (L := L) hf hC hm₀ hx.2.1.1 hx.2.1.2.1 hb hb0
    (abs_extend_perturbation_le_two enum fun j => hx.2.2 j (Set.mem_univ j)) hx.1.1
  have hc := cascadeTruncatedMeanLogPartition_mem_Icc_of_perturbation (ρ := ρ) hN hζ0 hζ1 hmono
    (L := L) hf hC hm₀ hx.2.1.1 hx.2.1.2.1 hb hb0
    (abs_extend_perturbation_le_two enum (v := fun _ => (3 / 2 : ℝ)) fun _ =>
      ⟨by norm_num, by norm_num⟩) hx.1.1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hD := mul_le_mul_of_nonneg_left (show
    cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b x.1 x.2.1
        (extend enum x.2.2 fun _ => (3 / 2 : ℝ)) -
      cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b x.1 x.2.1
        (extend enum (fun _ => (3 / 2 : ℝ)) fun _ => (3 / 2 : ℝ)) ≤ 2 * ∑' p, b p ^ 2 by
    linarith [hu.2, hc.1]) (inv_nonneg.2 hNpos.le)
  rw [neg_mul, ← mul_neg, neg_sub] at hd
  refine (show ∑ j, pen j * (x.2.2 j - 3 / 2) ^ 2 ≤ (N : ℝ)⁻¹ * (2 * ∑' p, b p ^ 2) by
    linarith).trans_eq (by ring)

/-- **An upper bound for the mean log-partition function per spin** that is uniform in the
perturbation: if the mean log-partition function at `t = 0` without perturbation is at most
`N S + 𝔼[-log ∑_{β ∈ L} v_β]`, then for `t ≥ 0` and `|u_p| ≤ K`,
`N⁻¹ 𝔼 L_N(t, h, u) ≤ S + C t + N⁻¹ (𝔼[-log ∑_{β ∈ L} v_β] + K² (∑ b²) / 2)`. Both excluded
faces of the comparison functional use it. For the uniform weights of the spins, `S = ℓ(h)` is
allowed. -/
theorem inv_mul_cascadeTruncatedMeanLogPartition_le {r N : ℕ} (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} (h0L : (fun _ : Fin r => (0 : ℕ)) ∈ L)
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1)
    {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) {u : ℕ × ℕ → ℝ} {K : ℝ}
    (hu : ∀ p, |u p| ≤ K) {t : ℝ} (ht : 0 ≤ t) {S : ℝ}
    (hS : cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b 0 h 0 ≤
      N * S + ∫ u_c, -Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ)) :
    (N : ℝ)⁻¹ * cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b t h u ≤
      S + C * t +
        (N : ℝ)⁻¹ * ((∫ u_c, -Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ)) +
          (K ^ 2 * ∑' p, b p ^ 2) / 2) := by
  have : Nonempty L := ⟨⟨fun _ => 0, h0L⟩⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have ht_lip := abs_cascadeTruncatedMeanLogPartition_sub_t_le (ρ := ρ) (L := L) hN hζ0 hζ1 hmono hf
    hC hm₀ h0 hm hb hb0 hu ht le_rfl
  rw [sub_zero, abs_of_nonneg ht] at ht_lip
  have hpert := (cascadeTruncatedMeanLogPartition_mem_Icc_of_perturbation (ρ := ρ) (L := L) hN
    hζ0 hζ1 hmono hf hC hm₀ h0 hm hb hb0 hu le_rfl).2
  rw [inv_mul_le_iff₀ hNpos, mul_add, mul_add, mul_inv_cancel_left₀ hNpos.ne']
  linarith [(abs_le.1 ht_lip).2]

/-- **Uniform lower bound on `cascadeComparisonFunctional` at `t = 0`** (OpenAI, proof of
Lemma 5.4), for any number `S_q` such that the mean log-partition function at `t = 0` without
perturbation is at most `N (S_q - ½ ∫₀¹ h(u) q(u) du) + 𝔼[-log ∑_{β ∈ L} v_β]`. For the uniform
weights of the spins, the entropy `S_q = S_I(q)` of the paper is allowed
(`cascadeTruncatedMeanLogPartition_uniform_zero_t_zero_u_le_isingEntropy`). At `t = 0`, for any
feasible `(h, u)`, `J_N(0, h, u) ≥ -N⁻¹ (𝔼[-log ∑_{β ∈ L} v_β] + 2 ∑' p, b p ^ 2)`. -/
theorem cascadeComparisonFunctional_zero_t_ge {r N m : ℕ} (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} (h0L : (fun _ : Fin r => (0 : ℕ)) ∈ L)
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1)
    {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    {q : Fin (r + 1) → ℝ} {S_q V_q δ : ℝ} (enum : Fin m ↪ ℕ × ℕ)
    {pen : Fin m → ℝ} (hpen : ∀ j, 0 ≤ pen j)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {v : Fin m → ℝ} (hv : ∀ j, v j ∈ Set.Icc (1 : ℝ) 2)
    (hS : cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b 0 h 0 ≤
      N * (S_q - (2 : ℝ)⁻¹ * ∑ i : Fin (r + 1),
        ((if i.val + 1 ≤ r then ζ i.val else 1) -
          (if i.val = 0 then 0 else if i.val ≤ r then ζ (i.val - 1) else 1)) * q i * h i) +
        ∫ u_c, -Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ)) :
    -((N : ℝ)⁻¹ * ((∫ u_c, -Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ)) +
        2 * ∑' p, b p ^ 2)) ≤
      cascadeComparisonFunctional (N := N) ρ ζ L f m₀ b q S_q V_q δ enum pen (0, h, v) := by
  have hpen_nonneg : 0 ≤ ∑ j : Fin m, pen j * (v j - 3 / 2) ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hpen j) (sq_nonneg _)
  have hdiv := inv_mul_cascadeTruncatedMeanLogPartition_le (ρ := ρ) hN hζ0 hζ1 hmono h0L hf hC hm₀
    hb hb0 h0 hm (abs_extend_perturbation_le_two enum hv) le_rfl hS
  rw [show ((2 : ℝ) ^ 2 * ∑' p, b p ^ 2) / 2 = 2 * ∑' p, b p ^ 2 by ring] at hdiv
  simp only [cascadeComparisonFunctional]
  linarith

/-- **The bound at `t = 0` for the uniform weights of the spins, by the entropy** (OpenAI, proof of
Lemma 5.4: "at `t = 0`, the entropy definition and (5.4) give `J_N(0, h, u) ≥ -O(e_N²)`"). If the
entropy `S_I(q)` of the step path `q` on the cascade partition is finite, then the mean
log-partition function at `t = 0` without perturbation is at most
`N (S_I(q) - ½ ∫₀¹ h(u) q(u) du) + 𝔼[-log ∑_{β ∈ L} v_β]`. -/
theorem cascadeTruncatedMeanLogPartition_uniform_zero_t_zero_u_le_isingEntropy {r N : ℕ}
    (hN : N ≠ 0) {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {L : Finset (Fin r → ℕ)}
    (h0L : (fun _ : Fin r => (0 : ℕ)) ∈ L) {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    {q : Fin (r + 1) → ℝ} (q0 : 0 ≤ q 0) (hqm : Monotone q)
    (hS : isingEntropy (stepPath (r + 1) cascadePartition[r, ζ] (extendFieldPath q)) ≠ ⊤)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) :
    cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f (fun _ => (2 ^ N)⁻¹) b 0 h 0 ≤
      N * ((isingEntropy (stepPath (r + 1) cascadePartition[r, ζ] (extendFieldPath q))).toReal -
        (2 : ℝ)⁻¹ * ∑ i : Fin (r + 1),
          ((if i.val + 1 ≤ r then ζ i.val else 1) -
            (if i.val = 0 then 0 else if i.val ≤ r then ζ (i.val - 1) else 1)) * q i * h i) +
        ∫ u_c, -Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ) := by
  have hle := EReal.toReal_le_toReal (le_isingEntropy _ (isStepPath_extendFieldPath hζ0 hζ1 hmono
    h0 hm)) (EReal.coe_ne_bot _) hS
  rw [EReal.toReal_coe, integral_stepPath_extendFieldPath_mul hζ0 hζ1 hmono h0 hm q0 hqm] at hle
  have hsum : (∑ i : Fin (r + 1), (cascadePartition[r, ζ] (i.val + 1) -
      cascadePartition[r, ζ] i.val) * q i * h i) / 2 = (2 : ℝ)⁻¹ * ∑ i : Fin (r + 1),
          ((if i.val + 1 ≤ r then ζ i.val else 1) -
            (if i.val = 0 then 0 else if i.val ≤ r then ζ (i.val - 1) else 1)) * q i * h i := by
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by
      have hne : i.val + 1 ≠ 0 := Nat.succ_ne_zero i.val
      simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
      ring
  have hzero := cascadeTruncatedMeanLogPartition_zero_t_zero_u_le_of_le_exp (ρ := ρ)
    (c := -(N * Real.log 2)) (e := 0) hN hζ0 hζ1 hmono h0L hf hC uniform_pos_and_sum_eq_one
    (fun σ => by simp [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log]) hb hb0 h0 hm
  have hlast : extendFieldPath h (r + 1) = h (Fin.last r) := extendFieldPath_succ h (Fin.last r)
  simp only [Pi.zero_apply, add_zero, neg_add_cancel, zero_add, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hlast, ← isingFieldFunctional_def] at hzero
  refine hzero.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)) le_rfl)
  linarith

/-- **The field functional and the overlap term on the top face** (OpenAI, proof of Lemma 5.4): for
a nondecreasing field path `h ≥ 0` and `q_i ≤ 1`, with the weights `w_i = ζ_{i+1} - ζ_i`,
`w_r (1 - q_r) h_r / 2 + ½ ∑_i w_i q_i h_i + ℓ(h) ≤ √h_r 𝔼|G| + ∑_p log 2 / ζ_p`. -/
theorem isingFieldFunctional_extendFieldPath_add_le {r : ℕ} {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p)
    (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r)) {q : Fin (r + 1) → ℝ}
    (hq_le : ∀ i, q i ≤ 1) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) :
    (1 - cascadePartition[r, ζ] r) * (1 - q (Fin.last r)) / 2 * h (Fin.last r) +
        (2 : ℝ)⁻¹ * ∑ i : Fin (r + 1),
          (cascadePartition[r, ζ] (i.val + 1) - cascadePartition[r, ζ] i.val) * q i * h i +
        isingFieldFunctional (r + 1) cascadePartition[r, ζ] (extendFieldPath h) ≤
      √(h (Fin.last r)) * (∫ y, |y| ∂gaussianReal 0 1) +
        ∑ p ∈ Finset.Ico 1 (r + 1), Real.log 2 / cascadePartition[r, ζ] p := by
  have hstep := isStepPath_extendFieldPath hζ0 hζ1 hmono h0 hm
  have hgrow := isingFieldFunctional_le_sqrt_mul_add_sub hstep
  have hint : ∫ u in (0 : ℝ)..1, stepPath (r + 1) cascadePartition[r, ζ] (extendFieldPath h) u =
      ∑ i : Fin (r + 1), (cascadePartition[r, ζ] (i.val + 1) - cascadePartition[r, ζ] i.val) *
        h i := by
    simpa using integral_stepPath_extendFieldPath_eq_sum hζ0 hζ1 hmono h0 hm 0
  have hone : extendFieldPath h 1 = h 0 := extendFieldPath_succ h 0
  rw [hone, hint] at hgrow
  have hsqrt := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hm (Fin.zero_le (Fin.last r))))
    (integral_nonneg (μ := gaussianReal 0 1) fun y : ℝ => abs_nonneg y)
  have hsingle := single_le_sum (f := fun i : Fin (r + 1) =>
      (cascadePartition[r, ζ] (i.val + 1) - cascadePartition[r, ζ] i.val) * (1 - q i) * h i)
    (fun i _ => mul_nonneg (mul_nonneg (sub_nonneg.2 (hstep.strictMonoOn_weight.monotoneOn
      (Set.mem_Iic.2 i.isLt.le) (Set.mem_Iic.2 i.isLt) i.val.le_succ)) (sub_nonneg.2 (hq_le i)))
      (h0.trans (hm (Fin.zero_le i)))) (mem_univ (Fin.last r))
  have hlast : cascadePartition[r, ζ] (r + 1) = 1 := hstep.weight_last
  simp only [Fin.val_last, mul_sub, sub_mul, mul_one, sum_sub_distrib]
    at hsingle hlast hgrow hsqrt ⊢
  rw [hlast] at hsingle
  linarith

/-- **Uniform lower bound on `cascadeComparisonFunctional` on the top face `h r = H`** (OpenAI,
Lemma 5.4, Eq. (5.11)): for any feasible `(t, h, v)` with `h (Fin.last r) = H`. The coefficient
`w_r (1 - q_r) / 2` of `H` is positive when `q_r < 1`, as the paper assumes;
`J_N(t, h, v) ≥ w_r (1 - q_r) / 2 * H - √H 𝔼|G| - C_ζ - α (C + |V_q + δ|) + S_q - log 2 -
  N⁻¹ (𝔼[-log ∑_{β ∈ L} v_β] + 2 ∑' p, b p ^ 2)`. The term `log 2` allows for all probability
weights of the spins; it is not in the paper, where the weights are uniform. -/
theorem cascadeComparisonFunctional_top_face_ge {r N m : ℕ} (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} (h0L : (fun _ : Fin r => (0 : ℕ)) ∈ L)
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1)
    {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    {q : Fin (r + 1) → ℝ} (hq_le : ∀ i, q i ≤ 1)
    (S_q V_q δ : ℝ) (enum : Fin m ↪ ℕ × ℕ)
    {pen : Fin m → ℝ} (hpen : ∀ j, 0 ≤ pen j)
    {α H : ℝ} {t : ℝ} (ht0 : 0 ≤ t) (htα : t ≤ α)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) (hH : h (Fin.last r) = H)
    {v : Fin m → ℝ} (hv : ∀ j, v j ∈ Set.Icc (1 : ℝ) 2) :
    ((1 - cascadePartition[r, ζ] r) * (1 - q (Fin.last r)) / 2) * H -
        √H * (∫ y, |y| ∂gaussianReal 0 1) -
        ∑ p ∈ Finset.Ico 1 (r + 1), Real.log 2 / cascadePartition[r, ζ] p -
        α * ((C : ℝ) + |V_q + δ|) + S_q - Real.log 2 -
        (N : ℝ)⁻¹ * ((∫ u_c, -Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ)) +
          2 * ∑' p, b p ^ 2) ≤
      cascadeComparisonFunctional (N := N) ρ ζ L f m₀ b q S_q V_q δ enum pen (t, h, v) := by
  have hdiv := inv_mul_cascadeTruncatedMeanLogPartition_le (ρ := ρ) hN hζ0 hζ1 hmono h0L hf hC hm₀
    hb hb0 h0 hm (abs_extend_perturbation_le_two enum hv) ht0
    (cascadeTruncatedMeanLogPartition_zero_t_zero_u_le hN hζ0 hζ1 hmono h0L hf hC hm₀ hb hb0 h0 hm)
  rw [show ((2 : ℝ) ^ 2 * ∑' p, b p ^ 2) / 2 = 2 * ∑' p, b p ^ 2 by ring] at hdiv
  have hgrow := isingFieldFunctional_extendFieldPath_add_le hζ0 hζ1 hmono hq_le h0 hm
  have hpen_nonneg : 0 ≤ ∑ j : Fin m, pen j * (v j - 3 / 2) ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hpen j) (sq_nonneg _)
  have ht_bound : -(α * |V_q + δ|) ≤ t * (V_q + δ) := by
    have h1 := mul_le_mul_of_nonneg_right htα (abs_nonneg (V_q + δ))
    have h2 := mul_le_mul_of_nonneg_left (neg_abs_le (V_q + δ)) ht0
    linarith
  have hCt : (C : ℝ) * t ≤ (C : ℝ) * α := mul_le_mul_of_nonneg_left htα C.coe_nonneg
  have hsum_eq : ∑ i : Fin (r + 1),
      (cascadePartition[r, ζ] (i.val + 1) - cascadePartition[r, ζ] i.val) * q i * h i =
      ∑ i : Fin (r + 1), ((if i.val + 1 ≤ r then ζ i.val else 1) -
        (if i.val = 0 then 0 else if i.val ≤ r then ζ (i.val - 1) else 1)) * q i * h i :=
    Finset.sum_congr rfl fun i _ => by simp
  rw [hsum_eq, hH] at hgrow
  simp only [cascadeComparisonFunctional]
  linarith

end SpinGlasses

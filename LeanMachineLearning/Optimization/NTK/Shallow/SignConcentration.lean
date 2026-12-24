/-
Copyright (c) 2025 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.NTK.Shallow.Kernel
public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.MillsRatio

/-!
# Neurons with an uncertain sign under Gaussian initialization

For a Gaussian weight matrix `W₀` with `m` rows, the number of rows `w` with `|w ⬝ x| ≤ τ ‖x‖` is at
most `m τ + √(m/2 · ln(1/δ))` with probability at least `1 − δ`. This is Lemma 4.2 in Section 4.2 of
the deep learning theory notes (Telgarsky 2021). The proof combines a bound for the Gaussian density
with Hoeffding's inequality.

## Main results

* `NTK.signAmbiguous` : the set of these rows.
* `NTK.prob_signAmbiguous_le_tau` : the probability for one row is at most `τ`.
* `NTK.reluSignConcentration` : Lemma 4.2.
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory NNReal Filter
open scoped Matrix

namespace NTK

variable {d m : ℕ}

/-! ### Sign concentration under Gaussian initialization (Lemma 4.2) -/

/-- The set of neuron indices whose inner product with `x` is small in absolute value.
  `signAmbiguous τ x W₀ = {j : |wⱼ₀ᵀx| ≤ τ‖x‖}`. -/
noncomputable def signAmbiguous (τ : ℝ) (x : Fin d → ℝ) (W₀ : Fin m → Fin d → ℝ) : Finset (Fin m) :=
  Finset.univ.filter (fun j =>
    |∑ k : Fin d, W₀ j k * x k| ≤ τ * Real.sqrt (x ⬝ᵥ x))

/-- The linear map sending a row vector `w` to the dot product `∑ k, w k * x k`. -/
noncomputable def dotMap {d : ℕ} (x : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun w := ∑ k, w k * x k
  map_add' w₁ w₂ := by simp [Finset.sum_add_distrib, add_mul]
  map_smul' c w := by simp [Finset.mul_sum, mul_assoc]

/-- The continuous linear functional associated to `dotMap x`. -/
noncomputable def dotCLM {d : ℕ} (x : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (dotMap x)

/-- The pushforward of `𝒩(0, I_d)` by `w ↦ ∑ k, w k * x k` is a centred 1D Gaussian with
variance `x ⬝ᵥ x`. This is `map_gaussianRowMeasure_dotProduct` with the dot product written out. -/
lemma map_gaussianRowMeasure_dot {d : ℕ} (x : Fin d → ℝ) :
    Measure.map (fun w => ∑ k, w k * x k) (Measure.pi fun _ : Fin d => gaussianReal 0 1) =
      gaussianReal 0 (Real.toNNReal (x ⬝ᵥ x)) := map_gaussianRowMeasure_dotProduct x

/-- Informal proof: The density of a 1D Gaussian $Z \sim \mathcal{N}(0, v)$ is
$f(z) = \frac{1}{\sqrt{2\pi v}} e^{-z^2/(2v)}$.
Since $e^{-z^2/(2v)} \le 1$ for all $z$, the probability of the interval $[-a, a]$ is bounded by:
$$ P(|Z| \le a) = \int_{-a}^{a} f(z) dz \le \int_{-a}^{a} \frac{1}{\sqrt{2\pi v}} dz =
\frac{2a}{\sqrt{2\pi v}} $$
(Source: Rick Durrett, "Probability: Theory and Examples", Gaussian density bounds). -/
-- Integral of a constant function over the symmetric interval [-a, a].
private lemma setIntegral_const_abs_bound (a : ℝ) (ha : 0 ≤ a) (c : ℝ) :
    ∫ (_z : ℝ) in {z | |z| ≤ a}, c = 2 * a * c := by
  have h_set : {z : ℝ | |z| ≤ a} = Set.Icc (-a) a := by ext z; simp [abs_le]
  rw [h_set, setIntegral_const]
  rw [measureReal_def, Real.volume_Icc]
  simp only [sub_neg_eq_add]
  have h_pos : 0 ≤ a + a := by linarith
  rw [ENNReal.toReal_ofReal h_pos]
  have : a + a = 2 * a := by ring
  rw [this, smul_eq_mul]

/-- Small-ball bound for a centered Gaussian of variance `v`: `ℙ(|z| ≤ a) ≤ 2a / √(2π v)`. -/
lemma gaussianReal_Icc_bound (v : ℝ≥0) (hv : 0 < v) (a : ℝ) (ha : 0 ≤ a) :
    (gaussianReal 0 v).real {z | |z| ≤ a} ≤ 2 * a / Real.sqrt (2 * Real.pi * v) := by
  have hv_ne : v ≠ 0 := ne_of_gt hv
  have h1 : (gaussianReal 0 v).real {z | |z| ≤ a} = ∫ z in {z | |z| ≤ a}, gaussianPDFReal 0 v z :=
      by
    change ((gaussianReal 0 v) {z | |z| ≤ a}).toReal = _
    rw [gaussianReal_apply_eq_integral 0 hv_ne]
    exact ENNReal.toReal_ofReal (integral_nonneg (fun z => gaussianPDFReal_nonneg 0 v z))
  rw [h1]
  have h2 : ∫ z in {z | |z| ≤ a}, gaussianPDFReal 0 v z ≤ ∫ (z : ℝ) in {z | |z| ≤ a},
      (Real.sqrt (2 * Real.pi * v))⁻¹ := by
    apply setIntegral_mono
    · exact (integrable_gaussianPDFReal 0 v).integrableOn
    · have h_set : {z : ℝ | |z| ≤ a} = Set.Icc (-a) a := by ext z; simp [abs_le]
      rw [h_set]
      exact continuous_const.integrableOn_Icc
    · exact fun z => ProbabilityTheory.gaussianPDFReal_le_inv_sqrt 0 v z
  have h3 : ∫ (z : ℝ) in {z | |z| ≤ a}, (Real.sqrt (2 * Real.pi * v))⁻¹ =
      2 * a / Real.sqrt (2 * Real.pi * v) := by
    rw [setIntegral_const_abs_bound a ha]
    rw [div_eq_mul_inv]
  exact h2.trans_eq h3


/-- For a standard Gaussian row `w`, the probability that `|w ⬝ x| ≤ τ ‖x‖` is at most `τ` (the sign
of the preactivation is ambiguous at scale `τ`). -/
lemma prob_signAmbiguous_le_tau {d : ℕ} (x : Fin d → ℝ) (hx : 0 < x ⬝ᵥ x) (τ : ℝ) (hτ : 0 < τ) :
    (Measure.pi fun _ : Fin d => gaussianReal 0 1).real {w | |∑ k, w k * x k| ≤ τ * Real.sqrt (x ⬝ᵥ
        x)} ≤ τ := by
  have h_map := map_gaussianRowMeasure_dot x
  have h_prob_eq : (Measure.pi fun _ : Fin d =>
      gaussianReal 0 1).real {w | |∑ k, w k * x k| ≤ τ * Real.sqrt (x ⬝ᵥ x)} =
      (gaussianReal 0 (Real.toNNReal (x ⬝ᵥ x))).real {z | |z| ≤ τ * Real.sqrt (x ⬝ᵥ x)} := by
    have h_set : {z : ℝ | |z| ≤ τ * Real.sqrt (x ⬝ᵥ x)} = Set.Icc (- (τ * Real.sqrt (x ⬝ᵥ x))) (τ *
        Real.sqrt (x ⬝ᵥ x)) := by ext z; simp [abs_le]
    have h_meas : Measurable (fun w : Fin d → ℝ => ∑ k, w k * x k) :=
        (dotCLM x).continuous.measurable
    have h_preimage : {w : Fin d → ℝ | |∑ k, w k * x k| ≤ τ * Real.sqrt (x ⬝ᵥ x)} =
      (fun w : Fin d → ℝ => ∑ k, w k * x k) ⁻¹' (Set.Icc (- (τ * Real.sqrt (x ⬝ᵥ x))) (τ * Real.sqrt
          (x ⬝ᵥ x))) := by ext w; simp [abs_le]
    rw [h_preimage]
    have h_map_apply : (Measure.map (fun w => ∑ k, w k * x k) (Measure.pi fun _ : Fin d =>
        gaussianReal 0 1)) (Set.Icc (- (τ * Real.sqrt (x ⬝ᵥ x))) (τ * Real.sqrt (x ⬝ᵥ x))) =
      (Measure.pi fun _ : Fin d => gaussianReal 0 1) ((fun w : Fin d → ℝ => ∑ k, w k * x k) ⁻¹'
          (Set.Icc (- (τ * Real.sqrt (x ⬝ᵥ x))) (τ * Real.sqrt (x ⬝ᵥ x)))) :=
        Measure.map_apply h_meas measurableSet_Icc
    have h_real_eq : ((Measure.pi fun _ : Fin d => gaussianReal 0 1).real ((fun w : Fin d → ℝ => ∑
        k, w k * x k) ⁻¹' (Set.Icc (- (τ * Real.sqrt (x ⬝ᵥ x))) (τ * Real.sqrt (x ⬝ᵥ x))))) =
      (Measure.map (fun w => ∑ k, w k * x k) (Measure.pi fun _ : Fin d =>
          gaussianReal 0 1)).real (Set.Icc (- (τ * Real.sqrt
          (x ⬝ᵥ x))) (τ * Real.sqrt (x ⬝ᵥ x))) := by
      exact congr_arg ENNReal.toReal h_map_apply.symm
    rw [h_real_eq, h_map, ← h_set]
  have h_bound := gaussianReal_Icc_bound (Real.toNNReal (x ⬝ᵥ x)) (Real.toNNReal_pos.mpr hx)
    (τ * Real.sqrt (x ⬝ᵥ x)) (mul_nonneg hτ.le (Real.sqrt_nonneg _))
  have h_simp : 2 * (τ * Real.sqrt (x ⬝ᵥ x)) / Real.sqrt (2 * Real.pi * Real.toNNReal (x ⬝ᵥ x)) =
      τ * Real.sqrt (2 / Real.pi) := by
    have h_toNNReal : (Real.toNNReal (x ⬝ᵥ x) : ℝ) = x ⬝ᵥ x := Real.coe_toNNReal _ hx.le
    rw [h_toNNReal]
    have h_sqrt_mul : Real.sqrt (2 * Real.pi * (x ⬝ᵥ x)) = Real.sqrt (2 * Real.pi) * Real.sqrt (x ⬝ᵥ
        x) :=
      Real.sqrt_mul (by positivity) (x ⬝ᵥ x)
    rw [h_sqrt_mul]
    have h1 : 2 * (τ * Real.sqrt (x ⬝ᵥ x)) / (Real.sqrt (2 * Real.pi) * Real.sqrt (x ⬝ᵥ x)) =
              (τ * (2 / Real.sqrt (2 * Real.pi))) * (Real.sqrt (x ⬝ᵥ x) / Real.sqrt (x ⬝ᵥ x)) :=
                  by ring
    rw [h1]
    have h_sqrt_pos : 0 < Real.sqrt (x ⬝ᵥ x) := Real.sqrt_pos.mpr hx
    rw [div_self h_sqrt_pos.ne', mul_one]
    have h2 : 2 / Real.sqrt (2 * Real.pi) = Real.sqrt (2 / Real.pi) := by
      have h_two : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt (by positivity)).symm
      nth_rw 1 [h_two]
      rw [Real.sqrt_mul (by positivity) Real.pi]
      have h_div : (Real.sqrt 2 * Real.sqrt 2) / (Real.sqrt 2 * Real.sqrt Real.pi) =
          Real.sqrt 2 / Real.sqrt Real.pi := by
        rw [mul_div_mul_left]
        have : (0:ℝ) < 2 := by norm_num
        exact (Real.sqrt_pos.mpr this).ne'
      rw [h_div]
      exact (Real.sqrt_div (by positivity) Real.pi).symm
    rw [h2]
  have h_final : τ * Real.sqrt (2 / Real.pi) ≤ τ := by
    have h_pi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have h_frac : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr h_pi
    have h_sqrt : Real.sqrt (2 / Real.pi) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h_frac
    rw [Real.sqrt_one] at h_sqrt
    have h_mul := mul_le_mul_of_nonneg_left h_sqrt hτ.le
    rw [mul_one] at h_mul
    exact h_mul
  rw [h_prob_eq]
  exact h_bound.trans (le_of_eq h_simp) |> fun h => h.trans h_final

/-- Hoeffding bound for the number of coordinates among `m` i.i.d. draws that land in an event `S`
of probability at most `p`: it exceeds `m p + t` with probability at most `exp (-2 t² / m)`. -/
lemma hoeffding_indicators_pi
    (m : ℕ) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Set Ω) [DecidablePred (· ∈ S)] (hS : MeasurableSet S) (p : ℝ) (hp : μ.real S ≤ p)
    (t : ℝ) (ht : 0 ≤ t) :
    (Measure.pi (fun _ : Fin m => μ)).real
      {ω : Fin m → Ω | (m : ℝ) * p + t < (Finset.univ.filter (fun j => ω j ∈ S)).card}
      ≤ Real.exp (- 2 * t ^ 2 / m) := by
  let X : Fin m → (Fin m → Ω) → ℝ := fun j ω ↦ if ω j ∈ S then 1 else 0
  have hX_meas : ∀ j, Measurable (X j) := fun j ↦ Measurable.ite (measurable_pi_apply _
      hS) measurable_const measurable_const
  have hX_bound : ∀ j, ∀ᵐ ω ∂(Measure.pi (fun _ : Fin m => μ)), X j ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun j ↦ Eventually.of_forall (fun ω ↦ by dsimp [X]; split_ifs <;> simp)
  have Hmap : ∀ j, Measure.map (fun ω : Fin m → Ω ↦ ω j) (Measure.pi (fun _ : Fin m => μ)) = μ := by
    intro j
    rw [Measure.pi_map_eval]
    simp [measure_univ]
  have hX_mean : ∀ j, (Measure.pi (fun _ : Fin m => μ))[X j] ≤ p := by
    intro j
    have h1 : ∫ x, (fun x ↦ if x ∈ S then (1 : ℝ) else 0) (x j) ∂(Measure.pi (fun _ : Fin m => μ)) =
        ∫ x, if x ∈ S then (1 : ℝ) else 0 ∂(Measure.map (fun ω ↦ ω j) (Measure.pi
        (fun _ : Fin m => μ))) := by
      have : (fun x : Fin m → Ω ↦ (fun y ↦ if y ∈ S then (1 : ℝ) else 0) (x j)) =
          (fun x ↦ if x ∈ S then (1 : ℝ) else 0) ∘ (fun ω ↦ ω j) := rfl
      rw [this]
      have h_int_map := integral_map (measurable_pi_apply j).aemeasurable (f :=
          fun y : Ω ↦ if y ∈ S then (1 : ℝ) else 0) (μ := Measure.pi (fun _ : Fin m ↦ μ))
      have h_aestrongly_meas : AEStronglyMeasurable (fun y : Ω ↦ if y ∈ S then
          (1 : ℝ) else 0) (Measure.map (fun ω : Fin m → Ω ↦ ω j) (Measure.pi (fun _ : Fin m ↦
          μ))) := by
        apply Measurable.aestronglyMeasurable
        exact Measurable.ite hS measurable_const measurable_const
      exact (h_int_map h_aestrongly_meas).symm
    rw [h1, Hmap]
    have eq : (fun x ↦ if x ∈ S then (1 : ℝ) else 0) = S.indicator (fun _ ↦ (1 : ℝ)) :=
        by ext x; by_cases hx : x ∈ S <;> simp [hx, Set.indicator]
    rw [eq, integral_indicator hS]
    simp [hp]
  let Y : Fin m → (Fin m → Ω) → ℝ := fun j ω ↦ X j ω - (Measure.pi (fun _ : Fin m => μ))[X j]
  have hY_indep : iIndepFun Y (Measure.pi (fun _ : Fin m => μ)) := by
    have h_aemeas : ∀ i : Fin m, AEMeasurable (fun x : Ω ↦ (if x ∈ S then (1 : ℝ) else 0) -
        (Measure.pi (fun _ : Fin m => μ))[X i]) μ :=
      fun i ↦ ((Measurable.ite hS measurable_const measurable_const).sub
          measurable_const).aemeasurable
    exact iIndepFun_pi h_aemeas
  have hY_subG : ∀ j, HasSubgaussianMGF (Y j) (1 / 4 : ℝ≥0) (Measure.pi (fun _ : Fin m => μ)) := by
    intro j
    have hm : AEMeasurable (X j) (Measure.pi (fun _ : Fin m => μ)) := (hX_meas j).aemeasurable
    have h_subG := hasSubgaussianMGF_of_mem_Icc hm (hX_bound j)
    have eq : (((‖(1 : ℝ) - 0‖₊) / 2) ^ 2) = (1 / 4 : ℝ≥0) := by
      ext; simp; norm_num
    rw [eq] at h_subG
    exact h_subG
  have h_hoeffding := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_indep (s :=
      Finset.univ) (fun i _ ↦ hY_subG i) (ε := t) ht
  have eq_bound : Real.exp (-t ^ 2 / (2 * ↑(∑ i : Fin m, (1 / 4 : ℝ≥0)))) =
      Real.exp (- 2 * t ^ 2 / m) := by
    congr 1
    push_cast
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [eq_bound] at h_hoeffding
  have h_subset : {ω : Fin m → Ω | (m : ℝ) * p + t < (Finset.univ.filter (fun j => ω j ∈ S)).card} ⊆
      {ω | t ≤ ∑ i : Fin m, Y i ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h_card : ((Finset.univ.filter (fun j => ω j ∈ S)).card : ℝ) = ∑ j : Fin m, X j ω := by
      dsimp [X]
      rw [Finset.sum_ite]
      simp
    rw [h_card] at hω
    have h_mean_sum : (∑ i : Fin m, (Measure.pi (fun _ : Fin m => μ))[X i]) ≤ m * p := by
      have : (∑ i : Fin m, (Measure.pi (fun _ : Fin m => μ))[X i]) ≤ ∑ i : Fin m, p :=
          Finset.sum_le_sum (fun i _ ↦ hX_mean i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    dsimp [Y]
    rw [Finset.sum_sub_distrib]
    linarith
  exact (measureReal_mono h_subset).trans h_hoeffding

/-- **Lemma 4.2** (Telgarsky 2021 / Hoeffding concentration).
Let `x ∈ ℝᵈ` with `‖x‖ > 0` and let `W₀ ~ 𝒩(0, Iᵈ)^{⊗m}`.
For any `τ > 0` and `δ ∈ (0,1)`, with probability at least `1 − δ` over `W₀`,
  `|{j : |wⱼ₀ᵀx| ≤ τ‖x‖₂}| ≤ mτ + √(m/2 · ln(1/δ))`.

**Proof:** Each indicator is Bernoulli with mean `≤ τ` (Gaussian density bound);
apply Hoeffding's inequality to the i.i.d. sum. -/
theorem reluSignConcentration
    (x : Fin d → ℝ) (hx : 0 < x ⬝ᵥ x)
    (τ : ℝ) (hτ : 0 < τ)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin d => gaussianReal 0 1).real {W₀ |
      (m : ℝ) * τ + Real.sqrt ((m : ℝ) / 2 * Real.log (1 / δ)) <
        (signAmbiguous τ x W₀).card} ≤ δ := by
  by_cases hm : m = 0
  · subst hm
    have h_empty : {W₀ : Fin 0 → Fin d → ℝ | ((0 : ℕ) : ℝ) * τ +
      Real.sqrt (((0 : ℕ) : ℝ) / 2 * Real.log (1 / δ)) < ↑(signAmbiguous τ x W₀).card} = ∅ := by
      ext W₀
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have h_card : (signAmbiguous τ x W₀).card = 0 := Finset.card_eq_zero.mpr (by simp
          [signAmbiguous])
      rw [h_card, Nat.cast_zero]
      norm_num
    rw [h_empty, measureReal_empty]
    exact hδ.le
  have h_m_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have h_prob := prob_signAmbiguous_le_tau x hx τ hτ
  have h_t_nonneg : 0 ≤ Real.sqrt ((m : ℝ) / 2 * Real.log (1 / δ)) := Real.sqrt_nonneg _
  have hS_meas : MeasurableSet {w : Fin d → ℝ | |∑ k, w k * x k| ≤ τ * Real.sqrt (x ⬝ᵥ x)} := by
    apply measurableSet_le
    · exact (Measurable.norm (dotCLM x).continuous.measurable)
    · exact measurable_const
  have h_hoeffding := hoeffding_indicators_pi m (Measure.pi fun _ : Fin d => gaussianReal 0 1)
    {w | |∑ k, w k * x k| ≤ τ * Real.sqrt (x ⬝ᵥ x)} hS_meas τ h_prob
    (Real.sqrt ((m : ℝ) / 2 * Real.log (1 / δ))) h_t_nonneg
  have h_one_lt_div : 1 ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by linarith)
  have h_log_pos : 0 ≤ Real.log (1 / δ) := Real.log_nonneg h_one_lt_div
  have h_sq : (Real.sqrt ((m : ℝ) / 2 * Real.log (1 / δ))) ^ 2 = (m : ℝ) / 2 * Real.log (1 / δ) :=
    Real.sq_sqrt (mul_nonneg (div_nonneg (Nat.cast_nonneg m) zero_le_two) h_log_pos)
  have h_calc : -2 * (Real.sqrt ((m : ℝ) / 2 * Real.log (1 / δ))) ^ 2 / (m : ℝ) =
      -Real.log (1 / δ) := by
    rw [h_sq]
    calc
      -2 * ((m : ℝ) / 2 * Real.log (1 / δ)) / (m : ℝ)
      _ = -((2 * ((m : ℝ) / 2)) * Real.log (1 / δ)) / (m : ℝ) := by ring
      _ = -((m : ℝ) * Real.log (1 / δ)) / (m : ℝ) := by
        have : 2 * ((m : ℝ) / 2) = (m : ℝ) := mul_div_cancel₀ (m : ℝ) two_ne_zero
        rw [this]
      _ = -Real.log (1 / δ) * ((m : ℝ) / (m : ℝ)) := by ring
      _ = -Real.log (1 / δ) := by rw [div_self h_m_pos.ne', mul_one]
  have h_exp : Real.exp (- 2 * (Real.sqrt ((m : ℝ) / 2 * Real.log (1 / δ))) ^ 2 / m) = δ := by
    rw [h_calc, Real.exp_neg, Real.exp_log (zero_lt_one.trans_le h_one_lt_div)]
    rw [one_div, inv_inv]
  exact h_hoeffding.trans (le_of_eq h_exp)

end NTK

end

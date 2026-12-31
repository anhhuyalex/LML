/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IndependentCoordinates
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ModelSelection
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianExp
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.MaximumSecondMoment
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Analysis.Real.Sqrt

/-!
# The risk of the Lasso with Gaussian noise

Let `φ i`, `i : ι`, be finitely many vectors of norm at most one of an inner product space, and let
the point `s` be observed through `⟪s, φ i⟫ + ε g i` with centered jointly Gaussian `g i`. The Lasso
minimizes `‖∑ β i φ i‖² - 2 ∑ β i (⟪s, φ i⟫ + ε g i) + r ∑ |β i|`. If `r ≥ 4 ε (1 + √(log |ι|))`,
then its mean quadratic risk is at most an absolute constant times the risk of the noiseless
problem plus `r ε`.

The `ℓ¹` balls of radius `(m + 1) ε` are the models of the general bound
`ProbabilityTheory.IsGaussianProcess.integral_norm_sub_sq_le_of_penalized`.

## Main result

* `ProbabilityTheory.IsGaussianProcess.integral_lasso_risk_le`: the risk bound of the Lasso.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 5.15.
-/

public section

open MeasureTheory Real Set
open scoped RealInnerProductSpace

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Fintype ι] {g : ι → Ω → ℝ}

/-- The sum of the weights of the models. -/
private theorem tsum_exp_neg_mul_succ_le {θ : ℝ} (hθ : 0 < θ) :
    Summable (fun m : ℕ ↦ exp (-(θ * (m + 1)))) ∧ ∑' m : ℕ, exp (-(θ * (m + 1))) ≤ 1 / θ := by
  have h1 : exp (-θ) < 1 := exp_lt_one_iff.2 (neg_neg_of_pos hθ)
  have h2 (m : ℕ) : exp (-(θ * (m + 1))) = exp (-θ) * exp (-θ) ^ m := by
    rw [← exp_natCast_mul, ← exp_add]
    ring_nf
  simp only [h2]
  refine ⟨(summable_geometric_of_lt_one (exp_nonneg _) h1).mul_left _, ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (exp_nonneg _) h1, ← div_eq_mul_inv,
    div_le_div_iff₀ (sub_pos.2 h1) hθ]
  have h3 := mul_le_mul_of_nonneg_right (add_one_le_exp θ) (exp_nonneg (-θ))
  rw [← exp_add, add_neg_cancel, exp_zero] at h3
  linarith

/-- The numerical constants of the proof: `K = 4 √2 / 5` and `θ = (1 - √(log 2)) / K`. -/
private theorem constants_bound {K θ : ℝ} (hK : K = 4 * √2 / 5) (hθ : θ = (1 - √(log 2)) / K) :
    1 < K ∧ 0 < θ ∧ 1 + 1 / θ ≤ 8 ∧ 36 * K ^ 3 / (K - 1) ^ 2 ≤ 3100 := by
  have h1 : 1.4142 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √2 < 1.4143 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h3 : √(log 2) < 0.8326 :=
    (Real.sqrt_lt' (by norm_num)).2 (log_two_lt_d9.trans (by norm_num))
  have hK1 : 1.1313 < K := by rw [hK]; linarith
  have hK2 : K < 1.13145 := by rw [hK]; linarith
  have hK0 : 0 < K := by linarith
  have hθ1 : 1 / 7 ≤ θ := by
    rw [hθ, le_div_iff₀ hK0]
    linarith
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · have : 1 / θ ≤ 7 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  · have h4 : K ^ 3 ≤ 1.13145 ^ 3 := by gcongr
    have h5 : (0.1313 : ℝ) ^ 2 ≤ (K - 1) ^ 2 := by
      gcongr
      linarith
    rw [div_le_iff₀ (by linarith [show (0 : ℝ) < 0.1313 ^ 2 by norm_num])]
    linarith [show (36 : ℝ) * 1.13145 ^ 3 ≤ 3100 * 0.1313 ^ 2 by norm_num]

/-- The regularization parameter dominates the penalty of the model selection theorem. -/
private theorem penalty_le {K θ ε r Δ a : ℝ} (n : ℕ) (hK : K = 4 * √2 / 5)
    (hθ : θ = (1 - √(log 2)) / K) (hθ0 : 0 < θ) (hε : 0 < ε) (ha : 0 ≤ a) (hΔ0 : 0 ≤ Δ)
    (hΔ : Δ ≤ a * ε * √(2 * log (2 * n))) (hr : 4 * ε * (1 + √(log n)) ≤ r) :
    2 * K * ε * (Δ + ε * (θ * a) + √(Δ * (ε * (θ * a)))) ≤ r * (a * ε) := by
  have hK0 : 0 < K := by rw [hK]; positivity
  have h1 : √(Δ * (ε * (θ * a))) ≤ Δ / 4 + ε * (θ * a) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    linarith [sq_nonneg (Δ / 4 - ε * (θ * a))]
  have h2 : √(log (2 * n)) ≤ √(log 2) + √(log n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [log_mul two_ne_zero (by positivity)]
      exact Real.sqrt_add_le_add_sqrt _ _
  have h3 : K * √(2 * log (2 * n)) = 8 / 5 * √(log (2 * n)) := by
    rw [hK, Real.sqrt_mul zero_le_two]
    linear_combination 4 / 5 * √(log (2 * n)) * Real.mul_self_sqrt (zero_le_two (α := ℝ))
  have h4 : K * θ = 1 - √(log 2) := by rw [hθ, mul_div_cancel₀ _ hK0.ne']
  calc 2 * K * ε * (Δ + ε * (θ * a) + √(Δ * (ε * (θ * a))))
      ≤ 2 * K * ε * (Δ + ε * (θ * a) + (Δ / 4 + ε * (θ * a))) := by gcongr
    _ = K * ε * (5 / 2 * Δ + 4 * (ε * (θ * a))) := by ring
    _ ≤ K * ε * (5 / 2 * (a * ε * √(2 * log (2 * n))) + 4 * (ε * (θ * a))) := by gcongr
    _ = a * ε ^ 2 * (5 / 2 * (K * √(2 * log (2 * n))) + 4 * (K * θ)) := by ring
    _ = a * ε * (4 * ε * (√(log (2 * n)) + 1 - √(log 2))) := by rw [h3, h4]; ring
    _ ≤ a * ε * (4 * ε * (1 + √(log n))) := by
      gcongr
      linarith
    _ ≤ a * ε * r := by gcongr
    _ = _ := by ring

/-- A linear combination is at most the `ℓ¹` norm of the coefficients times the largest value. -/
private theorem sum_mul_le_mul_norm {b : ℝ} {β : ι → ℝ} (hβ : ∑ i, |β i| ≤ b) (z : ι → ℝ) :
    ∑ i, β i * z i ≤ b * ‖z‖ := by
  calc ∑ i, β i * z i ≤ ∑ i, |β i| * ‖z‖ := Finset.sum_le_sum fun i _ ↦
        (le_abs_self _).trans ((abs_mul _ _).trans_le (by gcongr; exact norm_le_pi_norm z i))
    _ = (∑ i, |β i|) * ‖z‖ := (Finset.sum_mul ..).symm
    _ ≤ _ := by gcongr

/-- The processes `β ↦ ∑ i, β i * g i` over the `ℓ¹` ball of radius `a`: the supremum is
nonnegative and its mean is at most `a √(2 log (2 n))`. -/
private theorem iSup_sum_mul_bounds [IsProbabilityMeasure P]
    (hg : ∀ i, HasGaussianLaw (g i) P) (h0 : ∀ i, P[g i] = 0)
    (hgv : ∀ i, ∫ ω, g i ω ^ 2 ∂P ≤ 1) {a : ℝ} (ha : 0 ≤ a) :
    (∀ ω, 0 ≤ ⨆ β : {β : ι → ℝ | ∑ i, |β i| ≤ a}, ∑ i, β.val i * g i ω) ∧
      ∫ ω, ⨆ β : {β : ι → ℝ | ∑ i, |β i| ≤ a}, ∑ i, β.val i * g i ω ∂P ≤
        a * √(2 * log (2 * Fintype.card ι)) := by
  have hbd (ω) : ∀ β : {β : ι → ℝ | ∑ i, |β i| ≤ a},
      ∑ i, β.val i * g i ω ≤ a * ‖fun i ↦ g i ω‖ := fun β ↦ sum_mul_le_mul_norm β.property _
  have hS0 : (0 : ι → ℝ) ∈ {β : ι → ℝ | ∑ i, |β i| ≤ a} := by simpa
  have : Nonempty {β : ι → ℝ | ∑ i, |β i| ≤ a} := ⟨0, hS0⟩
  have hsup (ω) : 0 ≤ ⨆ β : {β : ι → ℝ | ∑ i, |β i| ≤ a}, ∑ i, β.val i * g i ω :=
    le_ciSup_of_le ⟨_, forall_mem_range.2 (hbd ω)⟩ ⟨0, hS0⟩ (by simp)
  have hgi : Integrable (fun ω ↦ ‖fun i ↦ g i ω‖) P :=
    (Integrable.of_eval fun i ↦ (hg i).integrable).norm
  refine ⟨hsup, ?_⟩
  calc _ ≤ ∫ ω, a * ‖fun i ↦ g i ω‖ ∂P :=
        integral_mono_of_nonneg (.of_forall hsup) (hgi.const_mul _)
          (.of_forall fun ω ↦ ciSup_le (hbd ω))
    _ ≤ _ := by
      rw [integral_const_mul]
      gcongr
      simpa using integral_norm_le_of_hasSubgaussianMGF fun i ↦
        (hg i).hasSubgaussianMGF_of_integral_sq_le (h0 i) (hgv i)

/-- The process `β ↦ ∑ i, β i * g i` is centered and Gaussian. -/
private theorem isGaussianProcess_sum_mul (hg : IsGaussianProcess g P) (h0 : ∀ i, P[g i] = 0) :
    IsGaussianProcess (fun (β : ι → ℝ) ω ↦ ∑ i, β i * g i ω) P ∧
      ∀ β : ι → ℝ, ∫ ω, ∑ i, β i * g i ω ∂P = 0 := by
  refine ⟨by
    simpa using hg.sum_clm_comp (fun (β : ι → ℝ) i ↦ β i • ContinuousLinearMap.id ℝ ℝ)
      fun _ i ↦ i, fun β ↦ ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ (hg.hasGaussianLaw_eval i).integrable.const_mul _]
  simp [integral_const_mul, h0]

/-- The index of the smallest ball containing `β` is at most `1 + ‖β‖₁ / ε`. -/
private theorem mem_ball_floor {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) (β : ι → ℝ) :
    β ∈ {β : ι → ℝ | ∑ i, |β i| ≤ (⌊(∑ i, |β i|) / ε⌋₊ + 1) * ε} ∧
      r * ((⌊(∑ i, |β i|) / ε⌋₊ + 1) * ε) ≤ r * ∑ i, |β i| + r * ε := by
  have h1 := (div_lt_iff₀ hε).1 (Nat.lt_floor_add_one ((∑ i, |β i|) / ε))
  have h2 := (le_div_iff₀ hε).1 (Nat.floor_le (a := (∑ i, |β i|) / ε) (by positivity))
  exact ⟨h1.le, by linarith [mul_le_mul_of_nonneg_left h2 hr]⟩

/-- **The risk of the Lasso** (Boucheron, Lugosi and Massart, Theorem 5.15, with an explicit
constant). The coefficients `b ω` minimize the penalized criterion for almost every `ω`; they need
not depend measurably on `ω`. The hypothesis `hV` holds with equality in the isonormal model, where
the covariances of the `g i` are the inner products of the `φ i`. -/
theorem IsGaussianProcess.integral_lasso_risk_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (hg : IsGaussianProcess g P) (h0 : ∀ i, P[g i] = 0) {φ : ι → H}
    (hφ : ∀ i, ‖φ i‖ ≤ 1)
    (hV : ∀ β : ι → ℝ, Var[fun ω ↦ ∑ i, β i * g i ω; P] ≤ ‖∑ i, β i • φ i‖ ^ 2)
    {ε r : ℝ} (hε : 0 < ε) (hr : 4 * ε * (1 + √(log (Fintype.card ι))) ≤ r) (s : H)
    {b : Ω → ι → ℝ}
    (hb : ∀ᵐ ω ∂P, ∀ β : ι → ℝ,
      ‖∑ i, b ω i • φ i‖ ^ 2 - 2 * (⟪s, ∑ i, b ω i • φ i⟫ + ε * ∑ i, b ω i * g i ω) +
        r * ∑ i, |b ω i| ≤
      ‖∑ i, β i • φ i‖ ^ 2 - 2 * (⟪s, ∑ i, β i • φ i⟫ + ε * ∑ i, β i * g i ω) +
        r * ∑ i, |β i|) (β : ι → ℝ) :
    ∫ ω, ‖∑ i, b ω i • φ i - s‖ ^ 2 ∂P ≤
      3100 * (‖∑ i, β i • φ i - s‖ ^ 2 + r * ∑ i, |β i| + 4 * (r * ε)) := by
  classical
  have := hg.isProbabilityMeasure
  have hr4 : 4 * ε ≤ r := hr.trans' (by
    linarith [mul_nonneg hε.le (Real.sqrt_nonneg (log (Fintype.card ι)))])
  have hr0 : 0 ≤ r := by linarith
  obtain ⟨hW, hW0⟩ := isGaussianProcess_sum_mul hg h0
  have hgv (i) : ∫ ω, g i ω ^ 2 ∂P ≤ 1 := by
    have h := hV (Pi.single i 1)
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, ite_smul, one_smul, zero_smul] at h
    rw [← variance_of_integral_eq_zero (hg.hasGaussianLaw_eval i).aemeasurable (h0 i)]
    exact h.trans (pow_le_one₀ (norm_nonneg _) (hφ i))
  have hΔ (m : ℕ) := iSup_sum_mul_bounds hg.hasGaussianLaw_eval h0 hgv
    (show 0 ≤ (m + 1) * ε by positivity)
  obtain ⟨K, hK⟩ : ∃ K, K = 4 * √2 / 5 := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (1 - √(log 2)) / K := ⟨_, rfl⟩
  obtain ⟨hK1, hθ0, hc1, hc2⟩ := constants_bound hK hθ
  obtain ⟨hs, hsum⟩ := tsum_exp_neg_mul_succ_le hθ0
  have hfl := mem_ball_floor (ι := ι) hε hr0
  have key := hW.integral_norm_sub_sq_le_of_penalized
    (S := fun m : ℕ ↦ {β : ι → ℝ | ∑ i, |β i| ≤ (m + 1) * ε}) (φ := fun β ↦ ∑ i, β i • φ i)
    (x := fun m ↦ θ * (m + 1)) (pen := fun m ↦ r * ((m + 1) * ε)) (ρ := fun _ ↦ r * ε)
    (τ := b) (m' := fun ω ↦ ⌊(∑ i, |b ω i|) / ε⌋₊) hW0 (fun m ↦ by fun_prop)
    (fun t u ↦ by
      convert hV (t - u) using 2
      · ext ω
        simp [sub_mul]
      · simp [sub_smul])
    (fun m ↦ .of_forall fun ω ↦ by fun_prop)
    (fun m ↦ .of_forall fun ω ↦ ⟨_, forall_mem_range.2 fun β ↦
      sum_mul_le_mul_norm β.property fun i ↦ g i ω⟩)
    (fun m ↦ by positivity) hs hK1 hε (fun _ ↦ by positivity)
    (fun m ↦ penalty_le _ hK hθ hθ0 hε (by positivity) (integral_nonneg (hΔ m).1)
      (hΔ m).2 hr)
    s (.of_forall fun ω ↦ (hfl (b ω)).1)
    (hb.mono fun ω hω m t ht ↦ by
      have h1 := hω t
      have h2 := (hfl (b ω)).2
      have h3 := mul_le_mul_of_nonneg_left (show ∑ i, |t i| ≤ (m + 1) * ε from ht) hr0
      linarith) (hfl β).1
  have h1 : ε ^ 2 * (1 + ∑' m : ℕ, exp (-(θ * (m + 1)))) ≤ 2 * (r * ε) := by
    calc _ ≤ ε ^ 2 * 8 := by gcongr; linarith
      _ = 2 * (4 * ε * ε) := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ 3100 * (‖∑ i, β i • φ i - s‖ ^ 2 + (r * ∑ i, |β i| + r * ε + r * ε) +
        2 * (r * ε)) := by
        refine key.trans ?_
        gcongr
        exact (hfl β).2
    _ = _ := by ring

end ProbabilityTheory

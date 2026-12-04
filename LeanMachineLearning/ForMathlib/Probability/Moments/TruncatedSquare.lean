/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.SecondMoment
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# The truncated squared deviation `min d ((a² - c)²)` varies at most linearly

Talagrand, Lemma 4.3.10. For `d ≥ 0` the map `x ↦ min d (x²)` is `2 √d`-Lipschitz
(`abs_min_sq_sub_min_sq_le`). With `x = a² - c`, `|x - y| = |a² - b²| ≤ |a - b| (|a| + |b|)`, so the
sum over finitely many coordinates, and the expectation over a random coordinate, of
`min d ((a² - c)²)` change by at most `2 √d` times a Cauchy-Schwarz product when `a` is replaced
by `b`. Neither bound needs `d ≤ 1`, independence or identical laws.
-/

@[expose] public section

open MeasureTheory Finset

open scoped RealInnerProductSpace

namespace ProbabilityTheory

/-- `min d (x²) = (min √d |x|)²` for `d ≥ 0`. -/
theorem min_sq_eq_sq_min_sqrt {d : ℝ} (hd : 0 ≤ d) (x : ℝ) :
    min d (x ^ 2) = (min (Real.sqrt d) |x|) ^ 2 := by
  have hs := Real.sq_sqrt hd
  rcases le_total |x| (Real.sqrt d) with h | h
  · have h2 : x ^ 2 ≤ d := by
      calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
        _ ≤ Real.sqrt d ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
        _ = d := hs
    rw [min_eq_right h, sq_abs, min_eq_right h2]
  · have h2 : d ≤ x ^ 2 := by
      calc d = Real.sqrt d ^ 2 := hs.symm
        _ ≤ |x| ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
        _ = x ^ 2 := sq_abs x
    rw [min_eq_left h, hs, min_eq_left h2]

/-- **Lipschitz bound for the truncated square.** For `d ≥ 0`,
`|min d x² - min d y²| ≤ 2 √d |x - y|`. -/
theorem abs_min_sq_sub_min_sq_le {d : ℝ} (hd : 0 ≤ d) (x y : ℝ) :
    |min d (x ^ 2) - min d (y ^ 2)| ≤ 2 * Real.sqrt d * |x - y| := by
  rw [min_sq_eq_sq_min_sqrt hd, min_sq_eq_sq_min_sqrt hd]
  have hp0 : 0 ≤ min (Real.sqrt d) |x| := le_min (Real.sqrt_nonneg _) (abs_nonneg _)
  have hq0 : 0 ≤ min (Real.sqrt d) |y| := le_min (Real.sqrt_nonneg _) (abs_nonneg _)
  have hp : min (Real.sqrt d) |x| ≤ Real.sqrt d := min_le_left _ _
  have hq : min (Real.sqrt d) |y| ≤ Real.sqrt d := min_le_left _ _
  have hpq : abs (min (Real.sqrt d) |x| - min (Real.sqrt d) |y|) ≤ |x - y| := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero]
    exact max_le (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub x y)
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hp0 hq0)]
  exact mul_le_mul (by linarith) hpq (abs_nonneg _) (by positivity)

/-- The variation of `min d ((a² - c)²)` in `a`, pointwise: it is at most
`2 √d |a - b| (|a| + |b|)`. -/
theorem abs_min_sq_sub_sq_sub_min_sq_sub_sq_le {d : ℝ} (hd : 0 ≤ d) (a b c : ℝ) :
    |min d ((a ^ 2 - c) ^ 2) - min d ((b ^ 2 - c) ^ 2)| ≤
      2 * Real.sqrt d * (|a - b| * (|a| + |b|)) := by
  refine (abs_min_sq_sub_min_sq_le hd _ _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [sub_sub_sub_cancel_right, sq_sub_sq, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (abs_add_le a b) (abs_nonneg _)

variable {ι : Type*} [Fintype ι]

/-- **Variation of the truncated sum (Talagrand (4.87)–(4.89)).** For real vectors `a, b` indexed by
a finite type and `d ≥ 0`, `|∑ min d ((aᵢ² - c)²) - ∑ min d ((bᵢ² - c)²)|` is at most
`2 √d (∑ (aᵢ - bᵢ)²)^{1/2} ((∑ aᵢ²)^{1/2} + (∑ bᵢ²)^{1/2})`. -/
theorem abs_sum_min_sq_sub_sq_sub_le {d : ℝ} (hd : 0 ≤ d) (a b : ι → ℝ) (c : ℝ) :
    |∑ i, min d ((a i ^ 2 - c) ^ 2) - ∑ i, min d ((b i ^ 2 - c) ^ 2)| ≤
      2 * Real.sqrt d * (Real.sqrt (∑ i, (a i - b i) ^ 2) *
        (Real.sqrt (∑ i, a i ^ 2) + Real.sqrt (∑ i, b i ^ 2))) := by
  have hcs : ∀ u v : ι → ℝ, ∑ i, |u i| * |v i| ≤
      Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ i, v i ^ 2) := fun u v => by
    simpa only [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => |u i|)
      (fun i => |v i|)
  rw [← Finset.sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |min d ((a i ^ 2 - c) ^ 2) - min d ((b i ^ 2 - c) ^ 2)|
      ≤ ∑ i, 2 * Real.sqrt d * (|a i - b i| * |a i| + |a i - b i| * |b i|) :=
        sum_le_sum fun i _ => by
          simpa only [mul_add] using abs_min_sq_sub_sq_sub_min_sq_sub_sq_le hd (a i) (b i) c
    _ = 2 * Real.sqrt d * (∑ i, |a i - b i| * |a i| + ∑ i, |a i - b i| * |b i|) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := by
        rw [mul_add (Real.sqrt (∑ i, (a i - b i) ^ 2))]
        exact mul_le_mul_of_nonneg_left (add_le_add (hcs _ _) (hcs _ _)) (by positivity)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Variation of the truncated sum under a Gram bound (Talagrand (4.87)).** If the rows `η i` of a
finite family satisfy `∑ ⟪η i, w⟫² ≤ Λ ‖w‖²` for all `w`, then
`|∑ min d ((⟪η i, z₁⟫² - c)²) - ∑ min d ((⟪η i, z₂⟫² - c)²)| ≤
2 √d Λ ‖z₁ - z₂‖ (‖z₁‖ + ‖z₂‖)`. -/
theorem abs_sum_min_inner_sq_sub_le_of_gram {d Λ : ℝ} (hd : 0 ≤ d) (hΛ : 0 ≤ Λ) (η : ι → E)
    (hG : ∀ w : E, ∑ i, ⟪η i, w⟫ ^ 2 ≤ Λ * ‖w‖ ^ 2) (c : ℝ) (z₁ z₂ : E) :
    |∑ i, min d ((⟪η i, z₁⟫ ^ 2 - c) ^ 2) - ∑ i, min d ((⟪η i, z₂⟫ ^ 2 - c) ^ 2)| ≤
      2 * Real.sqrt d * Λ * ‖z₁ - z₂‖ * (‖z₁‖ + ‖z₂‖) := by
  refine (abs_sum_min_sq_sub_sq_sub_le hd (fun i => ⟪η i, z₁⟫) (fun i => ⟪η i, z₂⟫) c).trans ?_
  have hs : ∀ w : E, Real.sqrt (∑ i, ⟪η i, w⟫ ^ 2) ≤ Real.sqrt Λ * ‖w‖ := fun w =>
    (Real.sqrt_le_sqrt (hG w)).trans_eq (by rw [Real.sqrt_mul hΛ, Real.sqrt_sq (norm_nonneg _)])
  have h1 : Real.sqrt (∑ i, (⟪η i, z₁⟫ - ⟪η i, z₂⟫) ^ 2) ≤ Real.sqrt Λ * ‖z₁ - z₂‖ := by
    simpa only [← inner_sub_right] using hs (z₁ - z₂)
  have hsq : Real.sqrt Λ * Real.sqrt Λ = Λ := Real.mul_self_sqrt hΛ
  calc 2 * Real.sqrt d * (Real.sqrt (∑ i, (⟪η i, z₁⟫ - ⟪η i, z₂⟫) ^ 2) *
        (Real.sqrt (∑ i, ⟪η i, z₁⟫ ^ 2) + Real.sqrt (∑ i, ⟪η i, z₂⟫ ^ 2)))
      ≤ 2 * Real.sqrt d * (Real.sqrt Λ * ‖z₁ - z₂‖ *
        (Real.sqrt Λ * ‖z₁‖ + Real.sqrt Λ * ‖z₂‖)) := by
        gcongr
        · exact hs z₁
        · exact hs z₂
    _ = 2 * Real.sqrt d * (Real.sqrt Λ * Real.sqrt Λ) * ‖z₁ - z₂‖ * (‖z₁‖ + ‖z₂‖) := by ring
    _ = _ := by rw [hsq]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Variation of the expected truncated penalty (Talagrand (4.86)).** Let `Y` be a random vector
with `E ⟪Y, w⟫² ≤ q ‖w‖²` for all `w`, and `R z = E min d ((⟪Y, z⟫² - c)²)`. Then
`|R z₁ - R z₂| ≤ 2 √d q ‖z₁ - z₂‖ (‖z₁‖ + ‖z₂‖)`. -/
theorem abs_integral_min_sq_sub_sq_sub_le [IsProbabilityMeasure P] {Y : Ω → E} {d q : ℝ}
    (hd : 0 ≤ d) (hq : 0 ≤ q) (hY : ∀ w : E, MemLp (fun ω => ⟪Y ω, w⟫) 2 P)
    (hq2 : ∀ w : E, ∫ ω, ⟪Y ω, w⟫ ^ 2 ∂P ≤ q * ‖w‖ ^ 2) (c : ℝ) (z₁ z₂ : E) :
    |∫ ω, min d ((⟪Y ω, z₁⟫ ^ 2 - c) ^ 2) ∂P - ∫ ω, min d ((⟪Y ω, z₂⟫ ^ 2 - c) ^ 2) ∂P| ≤
      2 * Real.sqrt d * q * ‖z₁ - z₂‖ * (‖z₁‖ + ‖z₂‖) := by
  have hint : ∀ z : E, Integrable (fun ω => min d ((⟪Y ω, z⟫ ^ 2 - c) ^ 2)) P := fun z =>
    (integrable_const d).mono' (by
      have := (hY z).aestronglyMeasurable
      fun_prop)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min hd (sq_nonneg _))]
        exact min_le_left _ _)
  have habs : ∀ z : E, MemLp (fun ω => |⟪Y ω, z⟫|) 2 P := fun z => (hY z).norm
  have hsq : ∀ z : E, ∫ ω, |⟪Y ω, z⟫| ^ 2 ∂P ≤ (Real.sqrt q * ‖z‖) ^ 2 := fun z => by
    simp only [sq_abs]
    rw [mul_pow, Real.sq_sqrt hq]
    exact hq2 z
  have hw := fun z : E => abs_integral_mul_le_of_integral_sq_le (habs (z₁ - z₂)) (habs z)
    (by positivity) (by positivity) (hsq (z₁ - z₂)) (hsq z)
  rw [← integral_sub (hint z₁) (hint z₂)]
  have hpt : ∀ ω, |min d ((⟪Y ω, z₁⟫ ^ 2 - c) ^ 2) - min d ((⟪Y ω, z₂⟫ ^ 2 - c) ^ 2)| ≤
      2 * Real.sqrt d * (|⟪Y ω, z₁ - z₂⟫| * |⟪Y ω, z₁⟫| + |⟪Y ω, z₁ - z₂⟫| * |⟪Y ω, z₂⟫|) :=
    fun ω => by
      simpa only [mul_add, inner_sub_right] using
        abs_min_sq_sub_sq_sub_min_sq_sub_sq_le hd ⟪Y ω, z₁⟫ ⟪Y ω, z₂⟫ c
  refine (abs_integral_le_integral_abs).trans ?_
  have hm1 : Integrable (fun ω => |⟪Y ω, z₁ - z₂⟫| * |⟪Y ω, z₁⟫|) P :=
    (habs (z₁ - z₂)).integrable_mul (habs z₁)
  have hm2 : Integrable (fun ω => |⟪Y ω, z₁ - z₂⟫| * |⟪Y ω, z₂⟫|) P :=
    (habs (z₁ - z₂)).integrable_mul (habs z₂)
  calc ∫ ω, |min d ((⟪Y ω, z₁⟫ ^ 2 - c) ^ 2) - min d ((⟪Y ω, z₂⟫ ^ 2 - c) ^ 2)| ∂P
      ≤ ∫ ω, 2 * Real.sqrt d * (|⟪Y ω, z₁ - z₂⟫| * |⟪Y ω, z₁⟫| +
          |⟪Y ω, z₁ - z₂⟫| * |⟪Y ω, z₂⟫|) ∂P :=
        integral_mono ((hint z₁).sub (hint z₂)).abs ((hm1.add hm2).const_mul _) hpt
    _ = 2 * Real.sqrt d * (∫ ω, |⟪Y ω, z₁ - z₂⟫| * |⟪Y ω, z₁⟫| ∂P +
          ∫ ω, |⟪Y ω, z₁ - z₂⟫| * |⟪Y ω, z₂⟫| ∂P) := by
        rw [integral_const_mul, integral_add hm1 hm2]
    _ ≤ 2 * Real.sqrt d * (Real.sqrt q * ‖z₁ - z₂‖ * (Real.sqrt q * ‖z₁‖) +
          Real.sqrt q * ‖z₁ - z₂‖ * (Real.sqrt q * ‖z₂‖)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · exact (le_abs_self _).trans (by simpa using hw z₁)
        · exact (le_abs_self _).trans (by simpa using hw z₂)
    _ = _ := by
        have := Real.mul_self_sqrt hq
        calc _ = 2 * Real.sqrt d * (Real.sqrt q * Real.sqrt q) * ‖z₁ - z₂‖ * (‖z₁‖ + ‖z₂‖) := by
              ring
          _ = _ := by rw [this]

end ProbabilityTheory

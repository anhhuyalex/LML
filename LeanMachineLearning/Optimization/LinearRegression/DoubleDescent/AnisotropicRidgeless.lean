/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import
  LeanMachineLearning.ForMathlib.Probability.RandomMatrix.Ridge.RidgeEffectiveRegularization
public import
  LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.AnisotropicProjectorLimit

/-!
# Minimum norm interpolation with anisotropic Gaussian covariates

Take `r` samples of `d` Gaussian covariates with covariance `diag(s)`, `r < d`, and let `u` be the
target. In the `d × r` matrix `F = diag(√s) G` of the samples, the noiseless part of the excess
risk of the minimum norm interpolator is `∑ᵢ sᵢ ((1 - P) u)ᵢ²`, where `P` projects on the columns
of `F`, and label noise of variance `σ²` adds `σ² tr ((Fᵀ F)⁻¹ Fᵀ diag(s) F (Fᵀ F)⁻¹)`.

Neither is a quadratic form in `P` or a trace of `(Fᵀ F)⁻¹`, but both are derivatives at `t = 0`
for the variances `sᵢ (1 + t sᵢ)`: the bias of the residual `u_tᵀ (1 - P_t) u_t` with
`u_t i = uᵢ √(1 + t sᵢ)`, which is concave in `t`, and the variance of `-tr (F_tᵀ F_t)⁻¹`, which
is concave too. Their deterministic equivalents are explicit in the solution `κ` of
`∑ᵢ sᵢ / (sᵢ + κ) = r`, with difference quotients controlled uniformly in the size. So no limit
of the spectrum of `s` is assumed.

## Main results

* `LinearRegression.DoubleDescent.tendsto_measure_interpolationBias_deviation`: the bias minus
  `(1 + v) κ² ∑ᵢ uᵢ² sᵢ / (sᵢ + κ)²` tends to `0` in probability.
* `LinearRegression.DoubleDescent.tendsto_measure_interpolationVariance_deviation`: the variance
  term minus `v` tends to `0` in probability.

Here `v = S / (r - S)` with `S = ∑ᵢ sᵢ² / (sᵢ + κ)²`.

## References

* T. Hastie, A. Montanari, S. Rosset, R. J. Tibshirani, *Surprises in high-dimensional ridgeless
  least squares interpolation*, arXiv:1903.08560, Theorem 2: the bias and variance of the minimum
  norm interpolator with a general covariance. Here the covariates are Gaussian and the covariance
  is diagonal. The proof by concavity in `t` is not in that paper.
-/

public section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal Topology

namespace LinearRegression.DoubleDescent

local notation "γ[" d ", " r "]" => Measure.pi fun _ : Fin d => Measure.pi fun _ : Fin r =>
  gaussianReal 0 1

/-- The features `diag(√s) G`. -/
local notation "𝐅[" s ", " G "]" => (diagonal (fun i => √(s i)) * Matrix.of G)

/-- The projector off the features. -/
local notation "𝐐[" s ", " G "]" => (1 - gramProjector 𝐅[s, G])

/-- **Concavity in the perturbation parameter.** With variances `sᵢ (1 + t sᵢ)` and target
`uᵢ √(1 + t sᵢ)` the residual is at most its value at `t = 0` plus `t` times the excess risk. -/
private lemma quadForm_perturbed_le {d r : ℕ} {s u : Fin d → ℝ} {t : ℝ} (hs : ∀ i, 0 < s i)
    (ht : ∀ i, 0 < 1 + t * s i) {G : Fin d → Fin r → ℝ}
    (hG : IsUnit ((Matrix.of G)ᵀ * Matrix.of G).det) :
    (fun i => u i * √(1 + t * s i)) ⬝ᵥ (𝐐[fun i => s i * (1 + t * s i), G] *ᵥ
        fun i => u i * √(1 + t * s i)) ≤
      u ⬝ᵥ (𝐐[s, G] *ᵥ u) + t * ∑ i, s i * ((𝐐[s, G] *ᵥ u) i) ^ 2 := by
  have h0 := isUnit_det_gram_features hs hG
  have h1 := isUnit_det_gram_features (fun i => mul_pos (hs i) (ht i)) hG
  set z := (((𝐅[s, G])ᵀ * 𝐅[s, G])⁻¹ * (𝐅[s, G])ᵀ) *ᵥ u with hz
  have hres : 𝐐[s, G] *ᵥ u = u - 𝐅[s, G] *ᵥ z := one_sub_gramProjector_mulVec _ _
  refine (dotProduct_one_sub_gramProjector_mulVec_le _ h1 _ z).trans_eq ?_
  have e : (fun i => u i * √(1 + t * s i)) - 𝐅[fun i => s i * (1 + t * s i), G] *ᵥ z =
      fun i => √(1 + t * s i) * (𝐐[s, G] *ᵥ u) i := by
    ext i
    rw [hres]
    simp only [Pi.sub_apply, ← mulVec_mulVec, mulVec_diagonal]
    rw [Real.sqrt_mul (hs i).le]
    ring
  have hsq : u ⬝ᵥ (𝐐[s, G] *ᵥ u) = (𝐐[s, G] *ᵥ u) ⬝ᵥ (𝐐[s, G] *ᵥ u) := by
    rw [dotProduct_one_sub_gramProjector_mulVec_self, sub_mulVec, one_mulVec, dotProduct_sub]
  rw [e, hsq]
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (ht i).le]
  ring

/-- If `V (±τ) ≤ V 0 ± τ B` and `V` is close to `L` at `-τ, 0, τ`, then `B` is close to the
difference quotients of `L`. -/
private lemma abs_sub_lt_of_difference_quotients {Vp V0 Vm Lp L0 Lm B b τ ε : ℝ} (hτ : 0 < τ)
    (hp : Vp ≤ V0 + τ * B) (hm : Vm ≤ V0 - τ * B)
    (h1 : -(ε * τ / 4) < Vp - Lp ∧ Vp - Lp < ε * τ / 4)
    (h2 : -(ε * τ / 4) < V0 - L0 ∧ V0 - L0 < ε * τ / 4)
    (h3 : -(ε * τ / 4) < Vm - Lm ∧ Vm - Lm < ε * τ / 4)
    (hup : (Lp - L0) / τ ∈ Set.Ioo (b - ε / 2) (b + ε / 2))
    (hlow : (L0 - Lm) / τ ∈ Set.Ioo (b - ε / 2) (b + ε / 2)) : |B - b| < ε := by
  have hu := (div_lt_iff₀ hτ).1 hlow.2
  have hl := (lt_div_iff₀ hτ).1 hup.1
  refine abs_sub_lt_iff.2 ⟨?_, ?_⟩
  · have : τ * B < τ * (b + ε) := by linarith [h2.2, h3.1]
    linarith [lt_of_mul_lt_mul_left this hτ.le]
  · have : τ * (b - ε) < τ * B := by linarith [h1.1, h2.2]
    linarith [lt_of_mul_lt_mul_left this hτ.le]

/-- The denominator `M` is within a relative `|t| (E + s₁ (1 + E))` of its value at `t = 0`. -/
private lemma abs_denom_sub_le {n : ℕ} {s : Fin n → ℝ} {D : Fin n → ℝ} {s1 l t E : ℝ}
    (hs : ∀ i, 0 < s i) (hs1 : ∀ i, s i ≤ s1) (hs10 : 0 ≤ s1) (hl : 0 < l) (ht1 : |t| ≤ 1)
    (hE0 : 0 ≤ E) (hinv : ∀ i, |1 / D i - 1 / (1 + s i * l) ^ 2| ≤ E * |t| / (1 + s i * l) ^ 2) :
    |(∑ i, s i * (1 + t * s i) / D i) - ∑ i, s i / (1 + s i * l) ^ 2| ≤
      |t| * (E + s1 * (1 + E)) * ∑ i, s i / (1 + s i * l) ^ 2 := by
  have hA (i) : 0 < (1 + s i * l) ^ 2 := pow_pos (add_pos one_pos (mul_pos (hs i) hl)) 2
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h1 : |1 / D i| ≤ (1 + E) / (1 + s i * l) ^ 2 := by
    have h := abs_sub_abs_le_abs_sub (1 / D i) (1 / (1 + s i * l) ^ 2)
    rw [abs_of_nonneg (one_div_nonneg.2 (hA i).le)] at h
    have h2 : E * |t| / (1 + s i * l) ^ 2 ≤ E / (1 + s i * l) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_right hE0 ht1) (hA i).le
    rw [add_div]
    linarith [hinv i]
  have e : s i * (1 + t * s i) / D i - s i / (1 + s i * l) ^ 2 =
      s i * (1 / D i - 1 / (1 + s i * l) ^ 2) + t * s i * (s i * (1 / D i)) := by ring
  have h3 : |t * s i * (s i * (1 / D i))| ≤
      |t| * s1 * (s i * ((1 + E) / (1 + s i * l) ^ 2)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (hs i)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hs1 i) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left h1 (hs i).le) (mul_nonneg (hs i).le (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) hs10)
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (hs i)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hinv i) (hs i).le) h3).trans_eq ?_
  ring

/-- The ratio `N / M` is stable under a relative perturbation of the denominators. -/
private lemma abs_sum_div_sum_sub_le {n r : ℕ} {s : Fin n → ℝ} {D : Fin n → ℝ} {s1 l t E : ℝ}
    (hr : 0 < r) (hs : ∀ i, 0 < s i) (hs1 : ∀ i, s i ≤ s1) (hs10 : 0 ≤ s1) (hl : 0 < l)
    (ht1 : |t| ≤ 1) (hE0 : 0 ≤ E) (htβ : |t| * (E + s1 * (1 + E)) ≤ 1 / 2)
    (hinv : ∀ i, |1 / D i - 1 / (1 + s i * l) ^ 2| ≤ E * |t| / (1 + s i * l) ^ 2)
    (hsum : ∑ i, s i * l / (1 + s i * l) = r) :
    |(∑ i, s i ^ 2 / D i) / (∑ i, s i * (1 + t * s i) / D i) -
      (∑ i, s i ^ 2 / (1 + s i * l) ^ 2) / ∑ i, s i / (1 + s i * l) ^ 2| ≤
      2 * s1 * (2 * E + s1 * (1 + E)) * |t| := by
  have hn : (Finset.univ : Finset (Fin n)).Nonempty := by
    refine Finset.nonempty_of_ne_empty fun h => hr.ne ?_
    rw [h, Finset.sum_empty] at hsum
    exact_mod_cast hsum
  have hA (i) : 0 < (1 + s i * l) ^ 2 := pow_pos (add_pos one_pos (mul_pos (hs i) hl)) 2
  set N := ∑ i, s i ^ 2 / D i with hN
  set M := ∑ i, s i * (1 + t * s i) / D i with hM
  set N0 := ∑ i, s i ^ 2 / (1 + s i * l) ^ 2 with hN0
  set M0 := ∑ i, s i / (1 + s i * l) ^ 2 with hM0
  set β := |t| * (E + s1 * (1 + E)) with hβ
  have hM00 : 0 < M0 := Finset.sum_pos (fun i _ => div_pos (hs i) (hA i)) hn
  have hN00 : 0 ≤ N0 := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hA i).le
  have hNM : N0 ≤ s1 * M0 := by
    rw [hN0, hM0, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_div_assoc, sq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hs1 i) (hs i).le) (hA i).le
  have hNd : |N - N0| ≤ E * |t| * N0 := by
    rw [hN, hN0, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [div_eq_mul_one_div, div_eq_mul_one_div (s i ^ 2), ← mul_sub, abs_mul]
    rw [abs_of_nonneg (sq_nonneg (s i))]
    refine (mul_le_mul_of_nonneg_left (hinv i) (sq_nonneg _)).trans_eq ?_
    ring
  have hMd : |M - M0| ≤ β * M0 := abs_denom_sub_le hs hs1 hs10 hl ht1 hE0 hinv
  have hM2 : M0 / 2 ≤ M := by
    linarith [(abs_le.1 hMd).1, mul_le_mul_of_nonneg_right htβ hM00.le]
  have hM0' : 0 < M := (half_pos hM00).trans_le hM2
  have e : N / M - N0 / M0 = ((N - N0) * M0 - N0 * (M - M0)) / (M * M0) := by
    rw [div_sub_div _ _ hM0'.ne' hM00.ne']
    ring
  rw [e, abs_div, abs_of_pos (mul_pos hM0' hM00), div_le_iff₀ (mul_pos hM0' hM00)]
  have h1 : |(N - N0) * M0 - N0 * (M - M0)| ≤ N0 * M0 * (E * |t| + β) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hM00, abs_of_nonneg hN00]
    refine (add_le_add (mul_le_mul_of_nonneg_right hNd hM00.le)
      (mul_le_mul_of_nonneg_left hMd hN00)).trans_eq ?_
    ring
  have h2 : N0 * M0 ≤ 2 * s1 * (M * M0) := by
    refine (mul_le_mul_of_nonneg_right hNM hM00.le).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hM2 (mul_nonneg hs10 hM00.le)]
  have hsum0 : 0 ≤ E * |t| + β := add_nonneg (mul_nonneg hE0 (abs_nonneg _)) (by positivity)
  refine h1.trans ((mul_le_mul_of_nonneg_right h2 hsum0).trans_eq ?_)
  rw [hβ]
  ring

/-- The perturbed solution is at most twice the unperturbed one. -/
private lemma le_two_mul_of_sum_eq {n : ℕ} [Nonempty (Fin n)] {s : Fin n → ℝ} {l m t c : ℝ}
    (hs : ∀ i, 0 < s i) (hl : 0 < l) (hm : 0 < m) (hts : ∀ i, 1 / 2 ≤ 1 + t * s i)
    (hsum : ∑ i, s i * l / (1 + s i * l) = c)
    (hsumt : ∑ i, s i * (1 + t * s i) * m / (1 + s i * (1 + t * s i) * m) = c) : m ≤ 2 * l := by
  by_contra h
  have hlt : ∑ i, s i * l / (1 + s i * l) <
      ∑ i, s i * (1 + t * s i) * m / (1 + s i * (1 + t * s i) * m) := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
    have hA : 0 < 1 + s i * l := add_pos one_pos (mul_pos (hs i) hl)
    have hB : 0 < 1 + s i * (1 + t * s i) * m :=
      add_pos one_pos (mul_pos (mul_pos (hs i) (by linarith [hts i])) hm)
    have hlt : s i * l < s i * (1 + t * s i) * m := by
      rw [mul_assoc]
      refine mul_lt_mul_of_pos_left ?_ (hs i)
      nlinarith [mul_le_mul_of_nonneg_right (hts i) hm.le]
    rw [div_lt_div_iff₀ hA hB]
    linarith
  rw [hsum, hsumt] at hlt
  exact lt_irrefl _ hlt

/-- The two solutions of the ridgeless equation, for the variances `sᵢ` and `sᵢ (1 + t sᵢ)`, in
terms of `l = κ⁻¹`: an exact formula for the difference quotient. -/
private lemma exists_quotient {n r : ℕ} {s : Fin n → ℝ} {s1 l m t : ℝ} (hr : 0 < r)
    (hs : ∀ i, 0 < s i) (hs1 : ∀ i, s i ≤ s1) (hl : 0 < l) (hm : 0 < m)
    (ht : |t| * s1 ≤ 1 / 2) (hsum : ∑ i, s i * l / (1 + s i * l) = r)
    (hsumt : ∑ i, s i * (1 + t * s i) * m / (1 + s i * (1 + t * s i) * m) = r) :
    (∀ i, 1 / 2 ≤ 1 + t * s i ∧ 1 + t * s i ≤ 3 / 2) ∧ m ≤ 2 * l ∧
      l - m = t * l * ((∑ i, s i ^ 2 / ((1 + s i * (1 + t * s i) * m) * (1 + s i * l))) /
        ∑ i, s i * (1 + t * s i) / ((1 + s i * (1 + t * s i) * m) * (1 + s i * l))) ∧
      0 ≤ (∑ i, s i ^ 2 / ((1 + s i * (1 + t * s i) * m) * (1 + s i * l))) /
        ∑ i, s i * (1 + t * s i) / ((1 + s i * (1 + t * s i) * m) * (1 + s i * l)) ∧
      (∑ i, s i ^ 2 / ((1 + s i * (1 + t * s i) * m) * (1 + s i * l))) /
        ∑ i, s i * (1 + t * s i) / ((1 + s i * (1 + t * s i) * m) * (1 + s i * l)) ≤ 2 * s1 := by
  have hn : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    exact hr.ne (by exact_mod_cast hsum)
  have hts (i) : 1 / 2 ≤ 1 + t * s i ∧ 1 + t * s i ≤ 3 / 2 := by
    have h : |t * s i| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (hs i)]
      exact (mul_le_mul_of_nonneg_left (hs1 i) (abs_nonneg t)).trans ht
    rw [abs_le] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hb (i) : 0 < s i * (1 + t * s i) := mul_pos (hs i) (by linarith [(hts i).1])
  have hA (i) : 0 < 1 + s i * l := add_pos one_pos (mul_pos (hs i) hl)
  have hB (i) : 0 < 1 + s i * (1 + t * s i) * m := add_pos one_pos (mul_pos (hb i) hm)
  set D := fun i => (1 + s i * (1 + t * s i) * m) * (1 + s i * l) with hD
  have hD0 (i) : 0 < D i := mul_pos (hB i) (hA i)
  have hg (i) : s i * (1 + t * s i) * m / (1 + s i * (1 + t * s i) * m) -
      s i * l / (1 + s i * l) = (m - l) * (s i * (1 + t * s i) / D i) +
        t * l * (s i ^ 2 / D i) := by
    rw [div_sub_div _ _ (hB i).ne' (hA i).ne']
    simp only [hD]
    ring
  have hle : m ≤ 2 * l :=
    le_two_mul_of_sum_eq hs hl hm (fun i => (hts i).1) hsum hsumt
  set N := ∑ i, s i ^ 2 / D i with hN
  set M := ∑ i, s i * (1 + t * s i) / D i with hM
  have hM0 : 0 < M := Finset.sum_pos (fun i _ => div_pos (hb i) (hD0 i)) Finset.univ_nonempty
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hD0 i).le
  have hid : (m - l) * M + t * l * N = 0 := by
    rw [hM, hN, Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    simp_rw [← hg]
    rw [Finset.sum_sub_distrib, hsum, hsumt, sub_self]
  refine ⟨hts, hle, ?_, div_nonneg hN0 hM0.le, (div_le_iff₀ hM0).2 ?_⟩
  · rw [← mul_div_assoc, eq_div_iff hM0.ne']
    linear_combination -hid
  · rw [hN, hM, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (hD0 i).le
    have h1 : s i ≤ 2 * (1 + t * s i) * s1 := by
      nlinarith [hs1 i, (hts i).1, (hs i).le.trans (hs1 i)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (hs i).le]

/-- Uniformly in the size, the difference quotients `l N / M` are within `K |t|` of their value
at `t = 0`, and the denominators within a relative `E |t|`. -/
private lemma quotient_bounds {n r : ℕ} {s : Fin n → ℝ} {s1 Λ l m t : ℝ} (hr : 0 < r)
    (hs : ∀ i, 0 < s i) (hs1 : ∀ i, s i ≤ s1) (hs10 : 0 ≤ s1) (hl : 0 < l) (hlΛ : l ≤ Λ)
    (hm : 0 < m) (ht : |t| * s1 ≤ 1 / 2) (ht1 : |t| ≤ 1)
    (htβ : |t| * (4 * s1 ^ 2 * Λ + s1 * (1 + 4 * s1 ^ 2 * Λ)) ≤ 1 / 2)
    (hsum : ∑ i, s i * l / (1 + s i * l) = r)
    (hsumt : ∑ i, s i * (1 + t * s i) * m / (1 + s i * (1 + t * s i) * m) = r) :
    (∀ i, |1 / ((1 + s i * (1 + t * s i) * m) * (1 + s i * l)) - 1 / (1 + s i * l) ^ 2| ≤
      4 * s1 ^ 2 * Λ * |t| / (1 + s i * l) ^ 2) ∧
    |(∑ i, s i ^ 2 / ((1 + s i * (1 + t * s i) * m) * (1 + s i * l))) /
        (∑ i, s i * (1 + t * s i) / ((1 + s i * (1 + t * s i) * m) * (1 + s i * l))) -
      (∑ i, s i ^ 2 / (1 + s i * l) ^ 2) / ∑ i, s i / (1 + s i * l) ^ 2| ≤
      2 * s1 * (2 * (4 * s1 ^ 2 * Λ) + s1 * (1 + 4 * s1 ^ 2 * Λ)) * |t| := by
  obtain ⟨hts, hle, hd, hq0, hq⟩ := exists_quotient hr hs hs1 hl hm ht hsum hsumt
  set E := 4 * s1 ^ 2 * Λ with hE
  have hΛ : 0 ≤ Λ := hl.le.trans hlΛ
  have hE0 : 0 ≤ E := by positivity
  have hA (i) : 0 < 1 + s i * l := add_pos one_pos (mul_pos (hs i) hl)
  have hb (i) : 0 < s i * (1 + t * s i) := mul_pos (hs i) (by linarith [(hts i).1])
  have hB (i) : 1 ≤ 1 + s i * (1 + t * s i) * m := le_add_of_nonneg_right (mul_pos (hb i) hm).le
  have hml : |m - l| ≤ |t| * Λ * (2 * s1) := by
    rw [abs_sub_comm, hd, abs_mul, abs_mul]
    rw [abs_of_pos hl, abs_of_nonneg hq0]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hlΛ (abs_nonneg _)) hq hq0
      (mul_nonneg (abs_nonneg _) hΛ)
  have hdiff (i) : |s i * (1 + t * s i) * m - s i * l| ≤ E * |t| := by
    have e : s i * (1 + t * s i) * m - s i * l =
        s i * (1 + t * s i) * (m - l) + t * l * s i ^ 2 := by ring
    have h1 : |s i * (1 + t * s i) * (m - l)| ≤ s1 * (3 / 2) * (|t| * Λ * (2 * s1)) := by
      rw [abs_mul, abs_of_pos (hb i)]
      exact mul_le_mul (mul_le_mul (hs1 i) (hts i).2 (by linarith [(hts i).1]) hs10) hml
        (abs_nonneg _) (by positivity)
    have h2 : |t * l * s i ^ 2| ≤ |t| * Λ * s1 ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hl, abs_of_nonneg (sq_nonneg (s i))]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hlΛ (abs_nonneg _))
        (pow_le_pow_left₀ (hs i).le (hs1 i) 2) (sq_nonneg _) (mul_nonneg (abs_nonneg _) hΛ)
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    rw [hE]
    ring
  have hinv (i) : |1 / ((1 + s i * (1 + t * s i) * m) * (1 + s i * l)) - 1 / (1 + s i * l) ^ 2| ≤
      E * |t| / (1 + s i * l) ^ 2 := by
    have hB0 : 0 < 1 + s i * (1 + t * s i) * m := one_pos.trans_le (hB i)
    have e : 1 / ((1 + s i * (1 + t * s i) * m) * (1 + s i * l)) - 1 / (1 + s i * l) ^ 2 =
        -(s i * (1 + t * s i) * m - s i * l) / (1 + s i * (1 + t * s i) * m) /
          (1 + s i * l) ^ 2 := by
      have hA0 := (hA i).ne'
      have hB1 := hB0.ne'
      generalize s i * (1 + t * s i) * m = X at hB1 ⊢
      generalize s i * l = Y at hA0 ⊢
      field_simp
      ring
    rw [e, abs_div, abs_of_pos (pow_pos (hA i) 2), abs_div]
    rw [abs_neg, abs_of_pos hB0]
    refine div_le_div_of_nonneg_right ((div_le_self (abs_nonneg _) (hB i)).trans (hdiff i))
      (sq_nonneg _)
  exact ⟨hinv, abs_sum_div_sum_sub_le hr hs hs1 hs10 hl ht1 hE0 htβ hinv hsum⟩

/-- A solution of the ridgeless equation in terms of `l = κ⁻¹`. -/
private lemma sum_inv_form {n : ℕ} {s : Fin n → ℝ} {κ c : ℝ} (hκ : 0 < κ)
    (h : ∑ i, s i / (s i + κ) = c) : ∑ i, s i * κ⁻¹ / (1 + s i * κ⁻¹) = c := by
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hκ.ne'
  field_simp
  rw [add_comm]

/-- The solution of the ridgeless equation is bounded below along the sequence. -/
private lemma exists_eventually_inv_le {d r : ℕ → ℕ} {ρ s0 : ℝ} (hρ1 : ρ < 1)
    (hr0 : ∀ k, 0 < r k) (hd : Tendsto d atTop atTop)
    (hratio : Tendsto (fun k => (r k : ℝ) / (d k : ℝ)) atTop (𝓝 ρ)) (s : ∀ k, Fin (d k) → ℝ)
    (hs0 : 0 < s0) (hs : ∀ k i, s0 ≤ s k i) (κ : ℕ → ℝ) (hκ0 : ∀ k, 0 < κ k)
    (hκ : ∀ k, ∑ i, s k i / (s k i + κ k) = r k) :
    ∃ Λ, 0 < Λ ∧ ∀ᶠ k in atTop, (κ k)⁻¹ ≤ Λ := by
  have hρ0 : 0 ≤ ρ := ge_of_tendsto' hratio fun k => by positivity
  set ρ' := (1 + ρ) / 2 with hρ'
  have hρ'0 : 0 < ρ' := by rw [hρ']; linarith
  have hm : 0 < s0 * (1 - ρ') / ρ' := div_pos (mul_pos hs0 (by rw [hρ']; linarith)) hρ'0
  refine ⟨_, inv_pos.2 hm, ?_⟩
  filter_upwards [hratio.eventually_lt_const (show ρ < ρ' by rw [hρ']; linarith),
    hd.eventually_gt_atTop 0] with k hk hk'
  exact inv_anti₀ hm (le_of_sum_div_add_eq hs0 (hs k) (hr0 k) hρ'0
    ((div_lt_iff₀ (Nat.cast_pos.2 hk')).1 hk).le (hκ0 k) (hκ k))

/-- The ridgeless equation for the perturbed variances `sᵢ (1 + t sᵢ)` has a solution. -/
private lemma exists_perturbed {d r : ℕ → ℕ} {s1 t : ℝ} (hr0 : ∀ k, 0 < r k)
    (s : ∀ k, Fin (d k) → ℝ) (hs : ∀ k i, 0 < s k i) (hs1 : ∀ k i, s k i ≤ s1)
    (ht : |t| * s1 ≤ 1 / 2) (κ : ℕ → ℝ) (hκ0 : ∀ k, 0 < κ k)
    (hκ : ∀ k, ∑ i, s k i / (s k i + κ k) = r k) :
    ∃ m : ℕ → ℝ, ∀ k, 0 < m k ∧
      ∑ i, s k i * (1 + t * s k i) / (s k i * (1 + t * s k i) + m k) = r k := by
  have h (k) : ∃ m : ℝ, 0 < m ∧
      ∑ i, s k i * (1 + t * s k i) / (s k i * (1 + t * s k i) + m) = r k := by
    have hpos (i) : 0 < s k i * (1 + t * s k i) := by
      have h : |t * s k i| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos (hs k i)]
        exact (mul_le_mul_of_nonneg_left (hs1 k i) (abs_nonneg t)).trans ht
      exact mul_pos (hs k i) (by linarith [(abs_le.1 h).1])
    have hlt : ∑ i, s k i / (s k i + κ k) < ∑ _i : Fin (d k), (1 : ℝ) := by
      refine Finset.sum_lt_sum_of_nonempty ?_ fun i _ =>
        (div_lt_one (add_pos (hs k i) (hκ0 k))).2 (lt_add_of_pos_right _ (hκ0 k))
      refine Finset.nonempty_of_ne_empty fun h => (hr0 k).ne' ?_
      have h' := hκ k
      rw [h, Finset.sum_empty] at h'
      exact_mod_cast h'.symm
    rw [hκ k, Finset.sum_const, Finset.card_univ, nsmul_one] at hlt
    exact (MeasureTheory.existsUnique_sum_div_add_eq hpos (Nat.cast_pos.2 (hr0 k)) hlt).exists
  choose m hm using h
  exact ⟨m, hm⟩

/-- The perturbed solution in terms of `l = κ⁻¹`. -/
private lemma sum_inv_form_perturbed {n : ℕ} {s : Fin n → ℝ} {m c t : ℝ} (hm : 0 < m)
    (h : ∑ i, s i * (1 + t * s i) / (s i * (1 + t * s i) + m) = c) :
    ∑ i, s i * (1 + t * s i) * m⁻¹ / (1 + s i * (1 + t * s i) * m⁻¹) = c :=
  sum_inv_form (s := fun i => s i * (1 + t * s i)) hm h

/-- The variance formula in terms of `κ` and in terms of `l = κ⁻¹`. -/
private lemma variance_formula {n r : ℕ} {s : Fin n → ℝ} {κ : ℝ} (hr : 0 < r)
    (hs : ∀ i, 0 < s i) (hκ : 0 < κ) (h : ∑ i, s i / (s i + κ) = r) :
    (∑ i, s i ^ 2 / (s i + κ) ^ 2) / (r - ∑ i, s i ^ 2 / (s i + κ) ^ 2) =
      κ⁻¹ * ((∑ i, s i ^ 2 / (1 + s i * κ⁻¹) ^ 2) / ∑ i, s i / (1 + s i * κ⁻¹) ^ 2) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    refine Finset.nonempty_of_ne_empty fun h0 => hr.ne' ?_
    rw [h0, Finset.sum_empty] at h
    exact_mod_cast h.symm
  have h1 : (∑ i, s i ^ 2 / (1 + s i * κ⁻¹) ^ 2) = κ ^ 2 * ∑ i, s i ^ 2 / (s i + κ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hκ.ne'
    field_simp
    ring
  have h2 : (∑ i, s i / (1 + s i * κ⁻¹) ^ 2) = κ ^ 2 * ∑ i, s i / (s i + κ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hκ.ne'
    field_simp
    ring
  have h3 : (r : ℝ) - ∑ i, s i ^ 2 / (s i + κ) ^ 2 = κ * ∑ i, s i / (s i + κ) ^ 2 := by
    rw [← h, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (add_pos (hs i) hκ).ne'
    field_simp
    ring
  have h4 : (∑ i, s i / (s i + κ) ^ 2) ≠ 0 :=
    (Finset.sum_pos (fun i _ => div_pos (hs i) (pow_pos (add_pos (hs i) hκ) 2)) hne).ne'
  rw [h1, h2, h3, mul_div_mul_left _ _ (pow_ne_zero 2 hκ.ne')]
  have := hκ.ne'
  field_simp

/-- Perturbed variances stay in a fixed window. -/
private lemma mul_perturbation_mem {a s0 s1 t : ℝ} (hs0 : 0 < s0) (ha : a ∈ Set.Icc s0 s1)
    (ht : |t| * s1 ≤ 1 / 2) : a * (1 + t * a) ∈ Set.Icc (s0 * (1 / 2)) (s1 * 2) := by
  have ha0 : 0 < a := hs0.trans_le ha.1
  have h : |t * a| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos ha0]
    exact (mul_le_mul_of_nonneg_left ha.2 (abs_nonneg t)).trans ht
  rw [abs_le] at h
  exact ⟨mul_le_mul ha.1 (by linarith [h.1]) (by norm_num) ha0.le,
    mul_le_mul ha.2 (by linarith [h.2]) (by linarith [h.1]) (ha0.le.trans ha.2)⟩

/-- The Gram matrix of the perturbed features. -/
private lemma gram_perturbed {d r : ℕ} {s : Fin d → ℝ} {t : ℝ} (hs : ∀ i, 0 ≤ s i)
    (ht : ∀ i, 0 ≤ 1 + t * s i) (G : Fin d → Fin r → ℝ) :
    (𝐅[fun i => s i * (1 + t * s i), G])ᵀ * 𝐅[fun i => s i * (1 + t * s i), G] =
      (𝐅[s, G])ᵀ * 𝐅[s, G] + t • ((𝐅[s, G])ᵀ * diagonal s * 𝐅[s, G]) := by
  have e : 𝐅[fun i => s i * (1 + t * s i), G] =
      diagonal (fun i => √(1 + t * s i)) * 𝐅[s, G] := by
    rw [← Matrix.mul_assoc, diagonal_mul_diagonal]
    congr 2
    ext i
    rw [Real.sqrt_mul (hs i), mul_comm]
  have e2 : diagonal (fun i => √(1 + t * s i)) * diagonal (fun i => √(1 + t * s i)) =
      1 + t • diagonal s := by
    rw [diagonal_mul_diagonal, ← diagonal_one, ← diagonal_smul, diagonal_add]
    congr 1
    ext i
    exact Real.mul_self_sqrt (ht i)
  rw [e, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (diagonal _) (diagonal _), e2, Matrix.add_mul, Matrix.one_mul]
  rw [Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc _ (diagonal s)]

/-- The tangent inequality for `tr (Fᵀ F)⁻¹` in the variance perturbation. -/
private lemma trace_inv_tangent {d r : ℕ} {s : Fin d → ℝ} {t : ℝ} (hs : ∀ i, 0 < s i)
    (ht : ∀ i, 0 < 1 + t * s i) {G : Fin d → Fin r → ℝ}
    (hG : IsUnit ((Matrix.of G)ᵀ * Matrix.of G).det) :
    Matrix.trace (((𝐅[s, G])ᵀ * 𝐅[s, G])⁻¹) - t * Matrix.trace (((𝐅[s, G])ᵀ * 𝐅[s, G])⁻¹ *
        ((𝐅[s, G])ᵀ * diagonal s * 𝐅[s, G]) * ((𝐅[s, G])ᵀ * 𝐅[s, G])⁻¹) ≤
      Matrix.trace (((𝐅[fun i => s i * (1 + t * s i), G])ᵀ *
        𝐅[fun i => s i * (1 + t * s i), G])⁻¹) := by
  have hpd (v : Fin d → ℝ) (hv : ∀ i, 0 < v i) : ((𝐅[v, G])ᵀ * 𝐅[v, G]).PosDef := by
    have h := posSemidef_conjTranspose_mul_self 𝐅[v, G]
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact h.posDef_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_det_gram_features hv hG))
  have e := gram_perturbed (fun i => (hs i).le) (fun i => (ht i).le) G
  have h := hpd _ fun i => mul_pos (hs i) (ht i)
  rw [e] at h ⊢
  exact trace_inv_sub_mul_le_trace_inv_add (hpd s hs) h

/-- A step small enough for all the uniform bounds. -/
private lemma exists_small_step {s1 β C ε : ℝ} (hs1 : 0 ≤ s1) (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (hε : 0 < ε) : ∃ τ, 0 < τ ∧ τ ≤ 1 ∧ τ * s1 ≤ 1 / 2 ∧ τ * β ≤ 1 / 2 ∧ τ * C ≤ ε / 8 := by
  set B := 1 + s1 + β + 4 * C / ε with hB
  have h4C : 0 ≤ 4 * C / ε := by positivity
  have hB1 : 1 ≤ B := by linarith
  have hτB (c : ℝ) (hc : c ≤ B) : 1 / (2 * B) * c ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨1 / (2 * B), by positivity, by linarith [hτB 1 hB1], hτB _ (by linarith),
    hτB _ (by linarith), ?_⟩
  have h := hτB (4 * C / ε) (by linarith)
  rw [mul_div_assoc', div_le_iff₀ hε] at h
  linarith

/-- The difference quotient of `κ⁻¹` under the variance perturbation is close to the variance
formula `S / (r - S)`. -/
private lemma variance_quotient {n r : ℕ} {s : Fin n → ℝ} {s1 Λ τ ε κ m t : ℝ} (hr : 0 < r)
    (hs : ∀ i, 0 < s i) (hs1 : ∀ i, s i ≤ s1) (hs10 : 0 ≤ s1) (hκ0 : 0 < κ)
    (hκ : ∑ i, s i / (s i + κ) = r) (hlΛ : κ⁻¹ ≤ Λ) (ht : |t| = τ) (hτ1 : τ ≤ 1)
    (hτs : τ * s1 ≤ 1 / 2)
    (hτβ : τ * (4 * s1 ^ 2 * Λ + s1 * (1 + 4 * s1 ^ 2 * Λ)) ≤ 1 / 2)
    (hτC : τ * (Λ * (2 * s1 * (2 * (4 * s1 ^ 2 * Λ) + s1 * (1 + 4 * s1 ^ 2 * Λ)))) ≤ ε / 8)
    (hε : 0 < ε) (hm : 0 < m)
    (hms : ∑ i, s i * (1 + t * s i) / (s i * (1 + t * s i) + m) = r) :
    ∃ w, κ⁻¹ - m⁻¹ = t * κ⁻¹ * w ∧
      |κ⁻¹ * w - (∑ i, s i ^ 2 / (s i + κ) ^ 2) / (r - ∑ i, s i ^ 2 / (s i + κ) ^ 2)| < ε / 2 ∧
      ∀ i, 0 < 1 + t * s i := by
  have hΛ : 0 ≤ Λ := (inv_pos.2 hκ0).le.trans hlΛ
  set E := 4 * s1 ^ 2 * Λ with hE
  set C := Λ * (2 * s1 * (2 * E + s1 * (1 + E))) with hC
  have hts : |t| * s1 ≤ 1 / 2 := by rwa [ht]
  have hsumt := sum_inv_form_perturbed hm hms
  have hsum0 := sum_inv_form hκ0 hκ
  obtain ⟨hpos, -, hdq, -, -⟩ := exists_quotient hr hs hs1 (inv_pos.2 hκ0)
    (inv_pos.2 hm) hts hsum0 hsumt
  have hb := (quotient_bounds hr hs hs1 hs10 (inv_pos.2 hκ0) hlΛ
    (inv_pos.2 hm) hts (by rwa [ht]) (by rwa [ht]) hsum0 hsumt).2
  refine ⟨_, hdq, ?_, fun i => lt_of_lt_of_le (by norm_num) (hpos i).1⟩
  rw [variance_formula hr hs hκ0 hκ, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.2 hκ0)]
  refine (mul_le_mul hlΛ hb (abs_nonneg _) hΛ).trans_lt ?_
  rw [ht, ← mul_assoc, ← hE, ← hC]
  rw [mul_comm]
  linarith

/-- The deterministic part of the variance theorem: if `tr (Fᵀ F)⁻¹` is close to its
equivalent for the variances perturbed by `-τ, 0, τ`, then the variance is close to its formula. -/
private lemma variance_deviation_lt {d r : ℕ} {s : Fin d → ℝ} {s1 Λ τ ε κ mp mn : ℝ}
    (hr : 0 < r) (hs : ∀ i, 0 < s i) (hs1 : ∀ i, s i ≤ s1) (hs10 : 0 ≤ s1) (hκ0 : 0 < κ)
    (hκ : ∑ i, s i / (s i + κ) = r) (hlΛ : κ⁻¹ ≤ Λ) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hτs : τ * s1 ≤ 1 / 2)
    (hτβ : τ * (4 * s1 ^ 2 * Λ + s1 * (1 + 4 * s1 ^ 2 * Λ)) ≤ 1 / 2)
    (hτC : τ * (Λ * (2 * s1 * (2 * (4 * s1 ^ 2 * Λ) + s1 * (1 + 4 * s1 ^ 2 * Λ)))) ≤ ε / 8)
    (hmp0 : 0 < mp) (hmp : ∑ i, s i * (1 + τ * s i) / (s i * (1 + τ * s i) + mp) = r)
    (hmn0 : 0 < mn) (hmn : ∑ i, s i * (1 + -τ * s i) / (s i * (1 + -τ * s i) + mn) = r)
    {G : Fin d → Fin r → ℝ} (hG : IsUnit ((Matrix.of G)ᵀ * Matrix.of G).det)
    (h1 : |Matrix.trace (((𝐅[fun i => s i * (1 + τ * s i), G])ᵀ *
      𝐅[fun i => s i * (1 + τ * s i), G])⁻¹) - mp⁻¹| < ε * τ / 4)
    (h2 : |Matrix.trace (((𝐅[s, G])ᵀ * 𝐅[s, G])⁻¹) - κ⁻¹| < ε * τ / 4)
    (h3 : |Matrix.trace (((𝐅[fun i => s i * (1 + -τ * s i), G])ᵀ *
      𝐅[fun i => s i * (1 + -τ * s i), G])⁻¹) - mn⁻¹| < ε * τ / 4) :
    |Matrix.trace (((𝐅[s, G])ᵀ * 𝐅[s, G])⁻¹ * ((𝐅[s, G])ᵀ * diagonal s * 𝐅[s, G]) *
        ((𝐅[s, G])ᵀ * 𝐅[s, G])⁻¹) -
      (∑ i, s i ^ 2 / (s i + κ) ^ 2) / (r - ∑ i, s i ^ 2 / (s i + κ) ^ 2)| < ε := by
  have hε : 0 < ε := pos_of_mul_pos_left
    (show 0 < ε * τ by linarith [(abs_nonneg _).trans_lt h2]) hτ.le
  have hτa : |τ| = τ := abs_of_pos hτ
  have hτn : |(-τ)| = τ := by rw [abs_neg, hτa]
  replace h1 := abs_lt.1 h1
  replace h2 := abs_lt.1 h2
  replace h3 := abs_lt.1 h3
  obtain ⟨wp, hdp, hbp, hpp⟩ :=
    variance_quotient hr hs hs1 hs10 hκ0 hκ hlΛ hτa
      hτ1 hτs hτβ hτC hε hmp0 hmp
  obtain ⟨wn, hdn, hbn, hpn⟩ :=
    variance_quotient hr hs hs1 hs10 hκ0 hκ hlΛ hτn
      hτ1 hτs hτβ hτC hε hmn0 hmn
  have hup : (-mp⁻¹ - -κ⁻¹) / τ = κ⁻¹ * wp := by
    rw [div_eq_iff hτ.ne']
    linear_combination hdp
  have hlow : (-κ⁻¹ - -mn⁻¹) / τ = κ⁻¹ * wn := by
    rw [div_eq_iff hτ.ne']
    linear_combination -hdn
  have hIoo {a b : ℝ} (h : |a - b| < ε / 2) : a ∈ Set.Ioo (b - ε / 2) (b + ε / 2) :=
    ⟨by linarith [(abs_lt.1 h).1], by linarith [(abs_lt.1 h).2]⟩
  have htp := trace_inv_tangent hs hpp hG
  have htn := trace_inv_tangent hs hpn hG
  generalize Matrix.trace (((𝐅[fun i => s i * (1 + τ * s i), G])ᵀ *
    𝐅[fun i => s i * (1 + τ * s i), G])⁻¹) = Tp at htp h1
  generalize Matrix.trace (((𝐅[fun i => s i * (1 + -τ * s i), G])ᵀ *
    𝐅[fun i => s i * (1 + -τ * s i), G])⁻¹) = Tm at htn h3
  generalize Matrix.trace (((𝐅[s, G])ᵀ * 𝐅[s, G])⁻¹ *
    ((𝐅[s, G])ᵀ * diagonal s * 𝐅[s, G]) * ((𝐅[s, G])ᵀ * 𝐅[s, G])⁻¹) = W
      at htp htn ⊢
  generalize Matrix.trace (((𝐅[s, G])ᵀ * 𝐅[s, G])⁻¹) = T0 at htp htn h2
  exact abs_sub_lt_of_difference_quotients (Vp := -Tp) (V0 := -T0) (Vm := -Tm)
    (Lp := -mp⁻¹) (L0 := -κ⁻¹) (Lm := -mn⁻¹) hτ (by linarith) (by linarith)
    ⟨by linarith [h1.2], by linarith [h1.1]⟩ ⟨by linarith [h2.2], by linarith [h2.1]⟩
    ⟨by linarith [h3.2], by linarith [h3.1]⟩ (by rw [hup]; exact hIoo hbp)
    (by rw [hlow]; exact hIoo hbn)

/-- **The variance of minimum norm interpolation with anisotropic Gaussian covariates** (Hastie,
Montanari, Rosset and Tibshirani, Theorem 2, variance term, for diagonal Gaussian covariance).
Let `d → ∞` be the number of covariates, `r` the number of samples with `r / d → ρ < 1`,
variances `s` in `[s₀, s₁]`, `κ` the solution of `∑ᵢ sᵢ / (sᵢ + κ) = r` and
`S = ∑ᵢ sᵢ² / (sᵢ + κ)²`. Then `tr ((Fᵀ F)⁻¹ Fᵀ diag(s) F (Fᵀ F)⁻¹) - S / (r - S) → 0` in
probability. -/
theorem tendsto_measure_interpolationVariance_deviation {d r : ℕ → ℕ} {ρ s0 s1 : ℝ}
    (hρ1 : ρ < 1) (hr0 : ∀ k, 0 < r k) (hd : Tendsto d atTop atTop)
    (hratio : Tendsto (fun k => (r k : ℝ) / (d k : ℝ)) atTop (𝓝 ρ)) (s : ∀ k, Fin (d k) → ℝ)
    (hs0 : 0 < s0) (hs : ∀ k i, s k i ∈ Set.Icc s0 s1) (κ : ℕ → ℝ) (hκ0 : ∀ k, 0 < κ k)
    (hκ : ∀ k, ∑ i, s k i / (s k i + κ k) = r k) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => γ[d k, r k] {G | ε ≤
      |Matrix.trace (((𝐅[s k, G])ᵀ * 𝐅[s k, G])⁻¹ *
          ((𝐅[s k, G])ᵀ * diagonal (s k) * 𝐅[s k, G]) * ((𝐅[s k, G])ᵀ * 𝐅[s k, G])⁻¹) -
        (∑ i, s k i ^ 2 / (s k i + κ k) ^ 2) /
          (r k - ∑ i, s k i ^ 2 / (s k i + κ k) ^ 2)|}) atTop (𝓝 0) := by
  have hs' (k i) : 0 < s k i := hs0.trans_le (hs k i).1
  have hs1' (k i) : s k i ≤ s1 := (hs k i).2
  have hs10 : 0 ≤ s1 := by
    obtain ⟨k, hk⟩ := (hd.eventually_ge_atTop 1).exists
    exact (hs' k ⟨0, hk⟩).le.trans (hs1' k ⟨0, hk⟩)
  obtain ⟨Λ, hΛ, hinv⟩ := exists_eventually_inv_le hρ1 hr0 hd hratio s hs0 (fun k i => (hs k i).1)
    κ hκ0 hκ
  set E := 4 * s1 ^ 2 * Λ with hE
  set β := E + s1 * (1 + E) with hβ
  set C := Λ * (2 * s1 * (2 * E + s1 * (1 + E))) with hC
  have hE0 : 0 ≤ E := by positivity
  have hβ0 : 0 ≤ β := by positivity
  have hC0 : 0 ≤ C := by positivity
  obtain ⟨τ, hτ, hτ1, hτs, hτβ, hτC⟩ := exists_small_step hs10 hβ0 hC0 hε
  have hτa : |τ| = τ := abs_of_pos hτ
  have hτn : |(-τ)| = τ := by rw [abs_neg, hτa]
  obtain ⟨mp, hmp⟩ := exists_perturbed (t := τ) hr0 s hs' hs1' (by rwa [hτa]) κ hκ0 hκ
  obtain ⟨mn, hmn⟩ := exists_perturbed (t := -τ) hr0 s hs' hs1' (by rwa [hτn]) κ hκ0 hκ
  have hη : 0 < ε * τ / 4 := by positivity
  have hV (t : ℝ) (ht : |t| * s1 ≤ 1 / 2) (m : ℕ → ℝ) (hm : ∀ k, 0 < m k ∧
      ∑ i, s k i * (1 + t * s k i) / (s k i * (1 + t * s k i) + m k) = r k) :=
    tendsto_measure_trace_inv_anisotropicGram_deviation hρ1 hr0 hd hratio
      (fun k i => s k i * (1 + t * s k i)) (mul_pos hs0 one_half_pos)
      (fun k i => mul_perturbation_mem hs0 (hs k i) ht) m (fun k => (hm k).1) (fun k => (hm k).2) hη
  have h0 := tendsto_measure_trace_inv_anisotropicGram_deviation hρ1 hr0 hd hratio s hs0 hs κ hκ0
    hκ hη
  have hsum := ((hV τ (by rwa [hτa]) mp hmp).add h0).add (hV (-τ) (by rwa [hτn]) mn hmn)
  rw [add_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_lt_sub_one hρ1 hd hratio, hinv] with k hk hlΛ
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) le_rfl))
  filter_upwards [ae_isUnit_det_gram_gaussianMatrix (r k) (d k) (by omega)] with G hG
  intro hbad
  by_contra hgood
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq] at hgood
  obtain ⟨⟨h1, h2⟩, h3⟩ := hgood
  exact hbad.not_gt (variance_deviation_lt (hr0 k) (hs' k) (hs1' k) hs10 (hκ0 k) (hκ k) hlΛ hτ
    hτ1 hτs hτβ hτC (hmp k).1 (hmp k).2 (hmn k).1 (hmn k).2 hG (not_le.1 h1) (not_le.1 h2)
    (not_le.1 h3))

/-- One term of the difference quotient of the bias. -/
private lemma bias_term_le {a s1 l Λ t w w0 E C y : ℝ} (ha : 0 < a) (ha1 : a ≤ s1)
    (hs10 : 0 ≤ s1) (hl : 0 < l) (hΛ : 0 ≤ Λ) (hts : 1 / 2 ≤ 1 + t * a ∧ 1 + t * a ≤ 3 / 2)
    (hE0 : 0 ≤ E) (hC0 : 0 ≤ C) (hinv : |y - 1 / (1 + a * l) ^ 2| ≤ E * |t| / (1 + a * l) ^ 2)
    (hlw : |l * w - l * w0| ≤ Λ * C * |t|) (hlw0 : 0 ≤ l * w) (hlw1 : l * w ≤ Λ * (2 * s1)) :
    |(1 + (1 + t * a) * l * w) * y - (1 + l * w0) * (1 / (1 + a * l) ^ 2)| ≤
      ((1 + 4 * Λ * s1) * E + Λ * C + 2 * Λ * s1 ^ 2) * |t| := by
  have hA : 0 < 1 + a * l := add_pos one_pos (mul_pos ha hl)
  have e : (1 + (1 + t * a) * l * w) * y - (1 + l * w0) * (1 / (1 + a * l) ^ 2) =
      (1 + (1 + t * a) * l * w) * (y - 1 / (1 + a * l) ^ 2) +
      ((l * w - l * w0) + t * a * (l * w)) * (1 / (1 + a * l) ^ 2) := by ring
  have h1 : |1 + (1 + t * a) * l * w| ≤ 1 + 4 * Λ * s1 := by
    have h0 : 0 ≤ (1 + t * a) * l * w := by
      rw [mul_assoc]
      exact mul_nonneg (by linarith [hts.1]) hlw0
    rw [abs_of_nonneg (add_nonneg zero_le_one h0), mul_assoc]
    have := mul_le_mul hts.2 hlw1 hlw0 (by norm_num : (0 : ℝ) ≤ 3 / 2)
    nlinarith [mul_nonneg hΛ hs10]
  have hA1 : 1 ≤ (1 + a * l) ^ 2 := one_le_pow₀ (le_add_of_nonneg_right (mul_pos ha hl).le)
  have h2 : |y - 1 / (1 + a * l) ^ 2| ≤ E * |t| :=
    hinv.trans (div_le_self (mul_nonneg hE0 (abs_nonneg _)) hA1)
  have h3 : |(l * w - l * w0) + t * a * (l * w)| ≤ Λ * C * |t| + |t| * s1 * (Λ * (2 * s1)) := by
    refine (abs_add_le _ _).trans (add_le_add hlw ?_)
    rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_nonneg hlw0]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ha1 (abs_nonneg _)) hlw1 hlw0
      (mul_nonneg (abs_nonneg _) hs10)
  have h4 : |1 / (1 + a * l) ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (one_div_nonneg.2 (sq_nonneg _))]
    exact (div_le_one (pow_pos hA 2)).2 hA1
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
    (mul_le_mul h3 h4 (abs_nonneg _) (by positivity))).trans_eq ?_
  ring

/-- The difference of the deterministic equivalents of the perturbed and unperturbed residuals,
as `t` times an explicit sum. -/
private lemma bias_difference {n : ℕ} {s u : Fin n → ℝ} {l m t w : ℝ}
    (hA : ∀ i, 1 + s i * l ≠ 0) (hB : ∀ i, 1 + s i * (1 + t * s i) * m ≠ 0)
    (hm : l - m = t * l * w) :
    ∑ i, u i ^ 2 * (1 + t * s i) / (1 + s i * (1 + t * s i) * m) -
        ∑ i, u i ^ 2 / (1 + s i * l) =
      t * ∑ i, u i ^ 2 * s i * ((1 + (1 + t * s i) * l * w) *
        (1 / ((1 + s i * (1 + t * s i) * m) * (1 + s i * l)))) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have key : (1 + t * s i) * (1 + s i * l) - (1 + s i * (1 + t * s i) * m) =
      t * s i * (1 + (1 + t * s i) * l * w) := by
    rw [show m = l - t * l * w by linarith]
    ring
  rw [div_sub_div _ _ (hB i) (hA i), show u i ^ 2 * (1 + t * s i) * (1 + s i * l) -
    (1 + s i * (1 + t * s i) * m) * u i ^ 2 =
    u i ^ 2 * (t * s i * (1 + (1 + t * s i) * l * w)) by linear_combination u i ^ 2 * key]
  ring

/-- The difference quotient in `t` of the deterministic equivalent of the perturbed residual is
within `K |t|` of its value at `t = 0`. -/
private lemma bias_quotient {n r : ℕ} {s u : Fin n → ℝ} {s1 Λ h l m t : ℝ} (hr : 0 < r)
    (hs : ∀ i, 0 < s i) (hs1 : ∀ i, s i ≤ s1) (hs10 : 0 ≤ s1) (hl : 0 < l) (hlΛ : l ≤ Λ)
    (hm : 0 < m) (ht : |t| * s1 ≤ 1 / 2) (ht1 : |t| ≤ 1)
    (htβ : |t| * (4 * s1 ^ 2 * Λ + s1 * (1 + 4 * s1 ^ 2 * Λ)) ≤ 1 / 2)
    (hu : u ⬝ᵥ u ≤ h) (hsum : ∑ i, s i * l / (1 + s i * l) = r)
    (hsumt : ∑ i, s i * (1 + t * s i) * m / (1 + s i * (1 + t * s i) * m) = r) :
    ∃ q, ∑ i, u i ^ 2 * (1 + t * s i) / (1 + s i * (1 + t * s i) * m) -
        ∑ i, u i ^ 2 / (1 + s i * l) = t * q ∧
      |q - (1 + l * ((∑ i, s i ^ 2 / (1 + s i * l) ^ 2) / ∑ i, s i / (1 + s i * l) ^ 2)) *
          ∑ i, u i ^ 2 * s i / (1 + s i * l) ^ 2| ≤
        ((1 + 4 * Λ * s1) * (4 * s1 ^ 2 * Λ) +
          Λ * (2 * s1 * (2 * (4 * s1 ^ 2 * Λ) + s1 * (1 + 4 * s1 ^ 2 * Λ))) + 2 * Λ * s1 ^ 2) *
          (s1 * h) * |t| := by
  obtain ⟨hts, -, hdq, hw0, hw⟩ := exists_quotient hr hs hs1 hl hm ht hsum hsumt
  obtain ⟨hinv, hratio⟩ := quotient_bounds hr hs hs1 hs10 hl hlΛ hm ht ht1 htβ hsum hsumt
  set w := (∑ i, s i ^ 2 / ((1 + s i * (1 + t * s i) * m) * (1 + s i * l))) /
    ∑ i, s i * (1 + t * s i) / ((1 + s i * (1 + t * s i) * m) * (1 + s i * l))
  set w0 := (∑ i, s i ^ 2 / (1 + s i * l) ^ 2) / ∑ i, s i / (1 + s i * l) ^ 2
  set E := 4 * s1 ^ 2 * Λ with hE
  set C := 2 * s1 * (2 * E + s1 * (1 + E)) with hC
  have hΛ : 0 ≤ Λ := hl.le.trans hlΛ
  have hE0 : 0 ≤ E := by positivity
  have hC0 : 0 ≤ C := by positivity
  have hA (i) : 0 < 1 + s i * l := add_pos one_pos (mul_pos (hs i) hl)
  have hB (i) : 0 < 1 + s i * (1 + t * s i) * m :=
    add_pos one_pos (mul_pos (mul_pos (hs i) (by linarith [(hts i).1])) hm)
  refine ⟨∑ i, u i ^ 2 * s i * ((1 + (1 + t * s i) * l * w) *
    (1 / ((1 + s i * (1 + t * s i) * m) * (1 + s i * l)))),
    bias_difference (fun i => (hA i).ne') (fun i => (hB i).ne') hdq, ?_⟩
  have hlw : |l * w - l * w0| ≤ Λ * C * |t| := by
    rw [← mul_sub, abs_mul, abs_of_pos hl, mul_assoc]
    exact mul_le_mul hlΛ hratio (abs_nonneg _) hΛ
  have hlw0 : 0 ≤ l * w := mul_nonneg hl.le hw0
  have hlw1 : l * w ≤ Λ * (2 * s1) := mul_le_mul hlΛ hw hw0 hΛ
  have hterm (i) := bias_term_le (hs i) (hs1 i) hs10 hl hΛ (hts i) hE0 hC0 (hinv i) hlw hlw0 hlw1
  have hsumu : ∑ i, u i ^ 2 * s i ≤ s1 * h := by
    have h1 : ∑ i, u i ^ 2 * s i ≤ ∑ i, u i * u i * s1 :=
      Finset.sum_le_sum fun i _ => by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (hs1 i) (mul_self_nonneg _)
    rw [← Finset.sum_mul, mul_comm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hu hs10)
  set K := (1 + 4 * Λ * s1) * E + Λ * C + 2 * Λ * s1 ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have e : (1 + l * w0) * ∑ i, u i ^ 2 * s i / (1 + s i * l) ^ 2 =
      ∑ i, u i ^ 2 * s i * ((1 + l * w0) * (1 / (1 + s i * l) ^ 2)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h5 : ∑ i, |u i ^ 2 * s i * ((1 + (1 + t * s i) * l * w) *
        (1 / ((1 + s i * (1 + t * s i) * m) * (1 + s i * l)))) -
      u i ^ 2 * s i * ((1 + l * w0) * (1 / (1 + s i * l) ^ 2))| ≤
      ∑ i, u i ^ 2 * s i * (K * |t|) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 : 0 ≤ u i ^ 2 * s i := mul_nonneg (sq_nonneg _) (hs i).le
    rw [← mul_sub, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (hterm i) h0
  rw [← Finset.sum_mul] at h5
  refine h5.trans ((mul_le_mul_of_nonneg_right hsumu (mul_nonneg hK0 (abs_nonneg _))).trans_eq ?_)
  ring

/-- The deterministic equivalent of the bias in terms of `κ` and in terms of `l = κ⁻¹`. -/
private lemma bias_formula {n r : ℕ} {s u : Fin n → ℝ} {κ : ℝ} (hr : 0 < r)
    (hs : ∀ i, 0 < s i) (hκ : 0 < κ) (h : ∑ i, s i / (s i + κ) = r) :
    (1 + (∑ i, s i ^ 2 / (s i + κ) ^ 2) / (r - ∑ i, s i ^ 2 / (s i + κ) ^ 2)) *
        (κ ^ 2 * ∑ i, u i ^ 2 * s i / (s i + κ) ^ 2) =
      (1 + κ⁻¹ * ((∑ i, s i ^ 2 / (1 + s i * κ⁻¹) ^ 2) / ∑ i, s i / (1 + s i * κ⁻¹) ^ 2)) *
        ∑ i, u i ^ 2 * s i / (1 + s i * κ⁻¹) ^ 2 := by
  rw [variance_formula hr hs hκ h, Finset.mul_sum (a := κ ^ 2)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hκ.ne'
  field_simp
  ring

/-- The perturbed residual is close to its deterministic equivalent, written with `l = κ⁻¹`. -/
private lemma tendsto_measure_perturbed_residual {d r : ℕ → ℕ} {ρ h s0 s1 t : ℝ} (hρ1 : ρ < 1)
    (hr0 : ∀ k, 0 < r k) (hd : Tendsto d atTop atTop)
    (hratio : Tendsto (fun k => (r k : ℝ) / (d k : ℝ)) atTop (𝓝 ρ)) (s : ∀ k, Fin (d k) → ℝ)
    (hs0 : 0 < s0) (hs : ∀ k i, s k i ∈ Set.Icc s0 s1) (u : ∀ k, Fin (d k) → ℝ)
    (hu : ∀ k, u k ⬝ᵥ u k ≤ h) (ht : |t| * s1 ≤ 1 / 2) (m : ℕ → ℝ)
    (hm : ∀ k, 0 < m k ∧
      ∑ i, s k i * (1 + t * s k i) / (s k i * (1 + t * s k i) + m k) = r k)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun k => γ[d k, r k] {G | η ≤
      |(fun i => u k i * √(1 + t * s k i)) ⬝ᵥ (𝐐[fun i => s k i * (1 + t * s k i), G] *ᵥ
          fun i => u k i * √(1 + t * s k i)) -
        ∑ i, u k i ^ 2 * (1 + t * s k i) / (1 + s k i * (1 + t * s k i) * (m k)⁻¹)|})
      atTop (𝓝 0) := by
  have hts (k i) : 1 / 2 ≤ 1 + t * s k i ∧ 1 + t * s k i ≤ 3 / 2 := by
    have h : |t * s k i| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (hs0.trans_le (hs k i).1)]
      exact (mul_le_mul_of_nonneg_left (hs k i).2 (abs_nonneg t)).trans ht
    rw [abs_le] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hpos (k i) : 0 ≤ 1 + t * s k i := le_trans (by norm_num) (hts k i).1
  have hut (k) : (fun i => u k i * √(1 + t * s k i)) ⬝ᵥ (fun i => u k i * √(1 + t * s k i)) ≤
      2 * h := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu k) zero_le_two)
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hpos k i), mul_comm 2]
    exact mul_le_mul_of_nonneg_left ((hts k i).2.trans (by norm_num)) (mul_self_nonneg _)
  refine (tendsto_measure_projector_quadForm_deviation hρ1 hr0 hd hratio
    (fun k i => s k i * (1 + t * s k i)) (mul_pos hs0 one_half_pos)
    (fun k i => mul_perturbation_mem hs0 (hs k i) ht) m (fun k => (hm k).1) (fun k => (hm k).2)
    _ hut hη).congr fun k => ?_
  have e : ∑ i, (u k i * √(1 + t * s k i)) ^ 2 *
        (m k / (s k i * (1 + t * s k i) + m k)) =
      ∑ i, u k i ^ 2 * (1 + t * s k i) / (1 + s k i * (1 + t * s k i) * (m k)⁻¹) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (hm k).1.ne'
    rw [mul_pow, Real.sq_sqrt (hpos k i), add_comm (s k i * _)]
    field_simp
  rw [e]

/-- The difference quotient of the deterministic equivalent of the perturbed residual is close to
the bias formula. -/
private lemma bias_quotient_close {n r : ℕ} {s u : Fin n → ℝ} {s1 Λ h τ ε κ m t : ℝ}
    (hr : 0 < r) (hs : ∀ i, 0 < s i) (hs1 : ∀ i, s i ≤ s1) (hs10 : 0 ≤ s1) (hu : u ⬝ᵥ u ≤ h)
    (hκ0 : 0 < κ) (hκ : ∑ i, s i / (s i + κ) = r) (hlΛ : κ⁻¹ ≤ Λ) (ht : |t| = τ)
    (hτ1 : τ ≤ 1) (hτs : τ * s1 ≤ 1 / 2)
    (hτβ : τ * (4 * s1 ^ 2 * Λ + s1 * (1 + 4 * s1 ^ 2 * Λ)) ≤ 1 / 2)
    (hτC : τ * (((1 + 4 * Λ * s1) * (4 * s1 ^ 2 * Λ) +
      Λ * (2 * s1 * (2 * (4 * s1 ^ 2 * Λ) + s1 * (1 + 4 * s1 ^ 2 * Λ))) + 2 * Λ * s1 ^ 2) *
      (s1 * h)) ≤ ε / 8)
    (hε : 0 < ε) (hm : 0 < m)
    (hms : ∑ i, s i * (1 + t * s i) / (s i * (1 + t * s i) + m) = r) :
    ∃ q, ∑ i, u i ^ 2 * (1 + t * s i) / (1 + s i * (1 + t * s i) * m⁻¹) -
        ∑ i, u i ^ 2 / (1 + s i * κ⁻¹) = t * q ∧
      |q - (1 + (∑ i, s i ^ 2 / (s i + κ) ^ 2) / (r - ∑ i, s i ^ 2 / (s i + κ) ^ 2)) *
          (κ ^ 2 * ∑ i, u i ^ 2 * s i / (s i + κ) ^ 2)| < ε / 2 ∧
      ∀ i, 0 < 1 + t * s i := by
  set E := 4 * s1 ^ 2 * Λ with hE
  set C := ((1 + 4 * Λ * s1) * E + Λ * (2 * s1 * (2 * E + s1 * (1 + E))) + 2 * Λ * s1 ^ 2) *
    (s1 * h) with hC
  have hts : |t| * s1 ≤ 1 / 2 := by rwa [ht]
  have hsumt := sum_inv_form_perturbed hm hms
  have hsum0 := sum_inv_form hκ0 hκ
  have hpos := (exists_quotient hr hs hs1 (inv_pos.2 hκ0)
    (inv_pos.2 hm) hts hsum0 hsumt).1
  obtain ⟨q, hq, hqb⟩ := bias_quotient hr hs hs1 hs10 (inv_pos.2 hκ0) hlΛ
    (inv_pos.2 hm) hts (by rwa [ht]) (by rwa [ht]) hu hsum0 hsumt
  refine ⟨q, hq, ?_, fun i => lt_of_lt_of_le (by norm_num) (hpos i).1⟩
  rw [bias_formula hr hs hκ0 hκ]
  refine hqb.trans_lt ?_
  rw [← hE, ← hC, ht, mul_comm]
  linarith

/-- The deterministic part of the bias theorem: if the perturbed residuals are close to their
equivalents at `-τ, 0, τ`, then the excess risk is close to the bias formula. -/
private lemma bias_deviation_lt {d r : ℕ} {s u : Fin d → ℝ} {s1 Λ h τ ε κ mp mn : ℝ}
    (hr : 0 < r) (hs : ∀ i, 0 < s i) (hs1 : ∀ i, s i ≤ s1) (hs10 : 0 ≤ s1) (hu : u ⬝ᵥ u ≤ h)
    (hκ0 : 0 < κ) (hκ : ∑ i, s i / (s i + κ) = r) (hlΛ : κ⁻¹ ≤ Λ) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hτs : τ * s1 ≤ 1 / 2)
    (hτβ : τ * (4 * s1 ^ 2 * Λ + s1 * (1 + 4 * s1 ^ 2 * Λ)) ≤ 1 / 2)
    (hτC : τ * (((1 + 4 * Λ * s1) * (4 * s1 ^ 2 * Λ) +
      Λ * (2 * s1 * (2 * (4 * s1 ^ 2 * Λ) + s1 * (1 + 4 * s1 ^ 2 * Λ))) + 2 * Λ * s1 ^ 2) *
      (s1 * h)) ≤ ε / 8)
    (hmp0 : 0 < mp) (hmp : ∑ i, s i * (1 + τ * s i) / (s i * (1 + τ * s i) + mp) = r)
    (hmn0 : 0 < mn) (hmn : ∑ i, s i * (1 + -τ * s i) / (s i * (1 + -τ * s i) + mn) = r)
    {G : Fin d → Fin r → ℝ} (hG : IsUnit ((Matrix.of G)ᵀ * Matrix.of G).det)
    (h1 : |(fun i => u i * √(1 + τ * s i)) ⬝ᵥ (𝐐[fun i => s i * (1 + τ * s i), G] *ᵥ
        fun i => u i * √(1 + τ * s i)) -
      ∑ i, u i ^ 2 * (1 + τ * s i) / (1 + s i * (1 + τ * s i) * mp⁻¹)| < ε * τ / 4)
    (h2 : |u ⬝ᵥ (𝐐[s, G] *ᵥ u) - ∑ i, u i ^ 2 / (1 + s i * κ⁻¹)| < ε * τ / 4)
    (h3 : |(fun i => u i * √(1 + -τ * s i)) ⬝ᵥ (𝐐[fun i => s i * (1 + -τ * s i), G] *ᵥ
        fun i => u i * √(1 + -τ * s i)) -
      ∑ i, u i ^ 2 * (1 + -τ * s i) / (1 + s i * (1 + -τ * s i) * mn⁻¹)| < ε * τ / 4) :
    |∑ i, s i * ((𝐐[s, G] *ᵥ u) i) ^ 2 -
      (1 + (∑ i, s i ^ 2 / (s i + κ) ^ 2) / (r - ∑ i, s i ^ 2 / (s i + κ) ^ 2)) *
        (κ ^ 2 * ∑ i, u i ^ 2 * s i / (s i + κ) ^ 2)| < ε := by
  have hε : 0 < ε := pos_of_mul_pos_left
    (show 0 < ε * τ by linarith [(abs_nonneg _).trans_lt h2]) hτ.le
  have hτa : |τ| = τ := abs_of_pos hτ
  have hτn : |(-τ)| = τ := by rw [abs_neg, hτa]
  replace h1 := abs_lt.1 h1
  replace h2 := abs_lt.1 h2
  replace h3 := abs_lt.1 h3
  obtain ⟨qp, hdp, hbp, hpp⟩ :=
    bias_quotient_close hr hs hs1 hs10 hu hκ0 hκ hlΛ hτa
      hτ1 hτs hτβ hτC hε hmp0 hmp
  obtain ⟨qn, hdn, hbn, hpn⟩ :=
    bias_quotient_close hr hs hs1 hs10 hu hκ0 hκ hlΛ hτn
      hτ1 hτs hτβ hτC hε hmn0 hmn
  have hcp := quadForm_perturbed_le (u := u) hs hpp hG
  have hcn := quadForm_perturbed_le (u := u) hs hpn hG
  have hIoo {a b : ℝ} (h : |a - b| < ε / 2) : a ∈ Set.Ioo (b - ε / 2) (b + ε / 2) :=
    ⟨by linarith [(abs_lt.1 h).1], by linarith [(abs_lt.1 h).2]⟩
  generalize (fun i => u i * √(1 + τ * s i)) ⬝ᵥ (𝐐[fun i => s i * (1 + τ * s i), G] *ᵥ
    fun i => u i * √(1 + τ * s i)) = Vp at hcp h1
  generalize (fun i => u i * √(1 + -τ * s i)) ⬝ᵥ (𝐐[fun i => s i * (1 + -τ * s i), G] *ᵥ
    fun i => u i * √(1 + -τ * s i)) = Vm at hcn h3
  generalize u ⬝ᵥ (𝐐[s, G] *ᵥ u) = V0 at hcp hcn h2
  generalize ∑ i, s i * ((𝐐[s, G] *ᵥ u) i) ^ 2 = W at hcp hcn ⊢
  exact abs_sub_lt_of_difference_quotients (Vp := Vp) (V0 := V0) (Vm := Vm) hτ
    (by linarith) (by linarith) h1 h2 h3
    (by rw [hdp, mul_div_cancel_left₀ _ hτ.ne']; exact hIoo hbp)
    (by
      have e : ∑ i, u i ^ 2 / (1 + s i * κ⁻¹) -
          ∑ i, u i ^ 2 * (1 + -τ * s i) / (1 + s i * (1 + -τ * s i) * mn⁻¹) =
          τ * qn := by linear_combination -hdn
      rw [e, mul_div_cancel_left₀ _ hτ.ne']
      exact hIoo hbn)

/-- **The bias of minimum norm interpolation with anisotropic Gaussian covariates** (Hastie,
Montanari, Rosset and Tibshirani, Theorem 2, bias term, for diagonal Gaussian covariance). Let
`d → ∞` be the number of covariates, `r` the number of samples with `r / d → ρ < 1`, variances
`s` in `[s₀, s₁]`, `‖u‖² ≤ h`, `κ` the solution of `∑ᵢ sᵢ / (sᵢ + κ) = r`,
`S = ∑ᵢ sᵢ² / (sᵢ + κ)²` and `v = S / (r - S)`. Then
`∑ᵢ sᵢ ((1 - P) u)ᵢ² - (1 + v) κ² ∑ᵢ uᵢ² sᵢ / (sᵢ + κ)² → 0` in probability. -/
theorem tendsto_measure_interpolationBias_deviation {d r : ℕ → ℕ} {ρ h s0 s1 : ℝ}
    (hρ1 : ρ < 1) (hr0 : ∀ k, 0 < r k) (hd : Tendsto d atTop atTop)
    (hratio : Tendsto (fun k => (r k : ℝ) / (d k : ℝ)) atTop (𝓝 ρ)) (s : ∀ k, Fin (d k) → ℝ)
    (hs0 : 0 < s0) (hs : ∀ k i, s k i ∈ Set.Icc s0 s1) (u : ∀ k, Fin (d k) → ℝ)
    (hu : ∀ k, u k ⬝ᵥ u k ≤ h) (κ : ℕ → ℝ) (hκ0 : ∀ k, 0 < κ k)
    (hκ : ∀ k, ∑ i, s k i / (s k i + κ k) = r k) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => γ[d k, r k] {G | ε ≤
      |∑ i, s k i * ((𝐐[s k, G] *ᵥ u k) i) ^ 2 -
        (1 + (∑ i, s k i ^ 2 / (s k i + κ k) ^ 2) /
            (r k - ∑ i, s k i ^ 2 / (s k i + κ k) ^ 2)) *
          (κ k ^ 2 * ∑ i, u k i ^ 2 * s k i / (s k i + κ k) ^ 2)|}) atTop (𝓝 0) := by
  have hs' (k i) : 0 < s k i := hs0.trans_le (hs k i).1
  have hs1' (k i) : s k i ≤ s1 := (hs k i).2
  have hs10 : 0 ≤ s1 := by
    obtain ⟨k, hk⟩ := (hd.eventually_ge_atTop 1).exists
    exact (hs' k ⟨0, hk⟩).le.trans (hs1' k ⟨0, hk⟩)
  have hh : 0 ≤ h := (Finset.sum_nonneg fun _ _ => mul_self_nonneg _).trans (hu 0)
  obtain ⟨Λ, hΛ, hinv⟩ := exists_eventually_inv_le hρ1 hr0 hd hratio s hs0 (fun k i => (hs k i).1)
    κ hκ0 hκ
  set E := 4 * s1 ^ 2 * Λ with hE
  set β := E + s1 * (1 + E) with hβ
  set C := ((1 + 4 * Λ * s1) * E + Λ * (2 * s1 * (2 * E + s1 * (1 + E))) + 2 * Λ * s1 ^ 2) *
    (s1 * h) with hC
  have hE0 : 0 ≤ E := by positivity
  have hβ0 : 0 ≤ β := by positivity
  have hC0 : 0 ≤ C := by positivity
  obtain ⟨τ, hτ, hτ1, hτs, hτβ, hτC⟩ := exists_small_step hs10 hβ0 hC0 hε
  have hτa : |τ| = τ := abs_of_pos hτ
  have hτn : |(-τ)| = τ := by rw [abs_neg, hτa]
  obtain ⟨mp, hmp⟩ := exists_perturbed (t := τ) hr0 s hs' hs1' (by rwa [hτa]) κ hκ0 hκ
  obtain ⟨mn, hmn⟩ := exists_perturbed (t := -τ) hr0 s hs' hs1' (by rwa [hτn]) κ hκ0 hκ
  have hη : 0 < ε * τ / 4 := by positivity
  have hV := fun t (ht : |t| * s1 ≤ 1 / 2) m hm =>
    tendsto_measure_perturbed_residual hρ1 hr0 hd hratio s hs0 hs u hu (t := t) ht m hm hη
  have h00 : |(0 : ℝ)| * s1 ≤ 1 / 2 := by norm_num
  have h0 := hV 0 h00 κ fun k => ⟨hκ0 k, by simpa using hκ k⟩
  have hsum := ((hV τ (by rwa [hτa]) mp hmp).add h0).add (hV (-τ) (by rwa [hτn]) mn hmn)
  rw [add_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_lt_sub_one hρ1 hd hratio, hinv] with k hk hlΛ
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) le_rfl))
  filter_upwards [ae_isUnit_det_gram_gaussianMatrix (r k) (d k) (by omega)] with G hG
  intro hbad
  by_contra hgood
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq] at hgood
  obtain ⟨⟨h1, h2⟩, h3⟩ := hgood
  simp only [zero_mul, add_zero, mul_one, Real.sqrt_one] at h2
  exact hbad.not_gt (bias_deviation_lt (hr0 k) (hs' k) (hs1' k) hs10 (hu k) (hκ0 k) (hκ k) hlΛ hτ
    hτ1 hτs hτβ hτC (hmp k).1 (hmp k).2 (hmn k).1 (hmn k).2 hG (not_le.1 h1) (not_le.1 h2)
    (not_le.1 h3))

end LinearRegression.DoubleDescent

end

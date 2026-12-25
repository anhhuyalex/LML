/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Nat.Choose.Cast

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
public import LeanMachineLearning.ForMathlib.Data.Nat.Recurrence
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
public import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.IidSumMoments
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Elementary estimates for the moment expansion of an i.i.d. sum

Analytic ingredients of the proof that the `k`-th moment of a centered i.i.d. sum is the Gaussian
one up to a relative error `n^{-1/2}` (the second order Taylor remainder of `u ↦ u^p`,
`pow_succ_sub_pow_sub_mul_le`, is in `AddPowEstimates`):

* `Nat.eq_zero_of_odd_of_two_step_mul`: a sequence `a` with `a 1 = 0` and
  `a (k + 2) = (k + 1) a k` (the Gaussian moments) vanishes at odd indices;
* `ProbabilityTheory.abs_le_of_abs_sub_le_sqrt_pow`: if `e 0 = 0` and the increments of `e` are at
  most `c (√(n + 1))^p`, then `|e n| ≤ c (√(n + 1))^{p+2}`.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, after Eq. (1.122).
-/

@[expose] public section

open MeasureTheory Finset

namespace ProbabilityTheory

/-- `1 ≤ √(n + 1)`. -/
theorem one_le_sqrt_natCast_add_one (n : ℕ) : 1 ≤ Real.sqrt ((n : ℝ) + 1) :=
  Real.one_le_sqrt.2 (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- **Summation of increments of order `√(n+1)^p`:** if `e 0 = 0` and
`|e (n + 1) - e n| ≤ c (√(n + 1))^p` for all `n`, then `|e n| ≤ c (√(n + 1))^{p+2}`. -/
theorem abs_le_of_abs_sub_le_sqrt_pow {e : ℕ → ℝ} (he0 : e 0 = 0) {c : ℝ} (hc : 0 ≤ c) {p : ℕ}
    (h : ∀ n : ℕ, |e (n + 1) - e n| ≤ c * Real.sqrt ((n : ℝ) + 1) ^ p) (n : ℕ) :
    |e n| ≤ c * Real.sqrt ((n : ℝ) + 1) ^ (p + 2) := by
  have key : |e n| ≤ (n : ℝ) * (c * Real.sqrt ((n : ℝ) + 1) ^ p) := by
    have hstep : ∀ {k : ℕ}, k < n → dist (e k) (e (k + 1)) ≤
        c * Real.sqrt ((n : ℝ) + 1) ^ p := fun {k} hk => by
      have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk.le
      have hb : |e (k + 1) - e k| ≤ c * Real.sqrt ((n : ℝ) + 1) ^ p :=
        (h k).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by linarith)) p) hc)
      simpa only [Real.dist_eq, abs_sub_comm] using hb
    simpa only [he0, dist_zero_left, Real.norm_eq_abs, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul] using
      dist_le_range_sum_of_dist_le
        (d := fun _ => c * Real.sqrt ((n : ℝ) + 1) ^ p) n hstep
  refine key.trans ?_
  have hs : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  rw [pow_add, hs]
  have : (n : ℝ) * (c * Real.sqrt ((n : ℝ) + 1) ^ p) ≤ ((n : ℝ) + 1) *
      (c * Real.sqrt ((n : ℝ) + 1) ^ p) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  nlinarith

private theorem abs_gaussian_moment_increment_sub_le
    {a : ℕ → ℝ} (ha1 : a 1 = 0) (ha : ∀ k, a (k + 2) = (k + 1) * a k)
    {σ2 : ℝ} (hσ : 0 ≤ σ2) {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    |(k.choose 2 : ℝ) * σ2 * (a (k - 2) * σ2 ^ ((k - 2) / 2) * (n : ℝ) ^ ((k - 2) / 2)) -
      (a k * σ2 ^ (k / 2) * (((n + 1 : ℕ) : ℝ)) ^ (k / 2) -
        a k * σ2 ^ (k / 2) * (n : ℝ) ^ (k / 2))|
        ≤ ((k : ℝ) * (k - 1) * |a k| * σ2 ^ (k / 2)) *
          Real.sqrt ((n : ℝ) + 1) ^ (k - 3) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · obtain ⟨p, rfl⟩ : ∃ p, m = p + 2 := ⟨m - 2, by omega⟩
    have e1 : 2 * (p + 2) - 2 = 2 * p + 2 := by omega
    have e2 : 2 * (p + 2) / 2 = p + 2 := by omega
    have e3 : (2 * p + 2) / 2 = p + 1 := by omega
    have e4 : 2 * (p + 2) - 3 = 2 * p + 1 := by omega
    have hch : ((2 * (p + 2)).choose 2 : ℝ) = (p + 2 : ℝ) * (2 * (p : ℝ) + 3) := by
      rw [Nat.cast_choose_two]
      push_cast
      ring
    have hak : a (2 * (p + 2)) = (2 * (p : ℝ) + 3) * a (2 * p + 2) := by
      rw [show 2 * (p + 2) = (2 * p + 2) + 2 by ring, ha]
      push_cast
      ring
    rw [e1, e2, e3, e4, hch, hak]
    obtain ⟨hg0, hg1⟩ := pow_succ_sub_pow_sub_mul_le (Nat.cast_nonneg (α := ℝ) n) p
    set g := ((n : ℝ) + 1) ^ (p + 2) - (n : ℝ) ^ (p + 2) - (p + 2 : ℝ) * (n : ℝ) ^ (p + 1)
      with hg_def
    have hΘ : (p + 2 : ℝ) * (2 * (p : ℝ) + 3) * σ2 * (a (2 * p + 2) * σ2 ^ (p + 1) *
        (n : ℝ) ^ (p + 1)) - ((2 * (p : ℝ) + 3) * a (2 * p + 2) * σ2 ^ (p + 2) *
          (((n + 1 : ℕ) : ℝ)) ^ (p + 2) - (2 * (p : ℝ) + 3) * a (2 * p + 2) * σ2 ^ (p + 2) *
            (n : ℝ) ^ (p + 2)) = -((2 * (p : ℝ) + 3) * a (2 * p + 2) * σ2 ^ (p + 2) * g) := by
      rw [hg_def]
      push_cast
      ring
    have hs : ((n : ℝ) + 1) ^ p ≤ Real.sqrt ((n : ℝ) + 1) ^ (2 * p + 1) := by
      rw [pow_succ, pow_mul, Real.sq_sqrt (by positivity)]
      exact le_mul_of_one_le_right (by positivity) (one_le_sqrt_natCast_add_one n)
    have hg : g ≤ ((2 * (p + 2) : ℕ) : ℝ) * (((2 * (p + 2) : ℕ) : ℝ) - 1) *
        Real.sqrt ((n : ℝ) + 1) ^ (2 * p + 1) :=
      hg1.trans (mul_le_mul (by push_cast; linarith [sq_nonneg (p : ℝ), Nat.cast_nonneg (α := ℝ) p])
        hs (by positivity) (by push_cast; linarith [sq_nonneg (p : ℝ), Nat.cast_nonneg (α := ℝ) p]))
    rw [hΘ, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ σ2 ^ (p + 2)),
      abs_of_nonneg hg0]
    exact (mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq (by ring)
  · have h1 : a (2 * m + 1) = 0 := Nat.eq_zero_of_odd_of_two_step_mul ha1 ha ⟨m, rfl⟩
    have h2 : a (2 * m + 1 - 2) = 0 := Nat.eq_zero_of_odd_of_two_step_mul ha1 ha ⟨m - 1, by omega⟩
    rw [h1, h2]
    simp

/-- **The leading terms cancel in the increment of the Gaussian reference.**  For a sequence `a`
with `a 1 = 0` and `a (k + 2) = (k + 1) a k` and `σ2 ≥ 0`, the quantity
`Θ = C(k, 2) σ2 · ref_{k-2}(n) - (ref_k(n + 1) - ref_k(n))`, where
`ref_j(n) = a j σ2^{j/2} n^{j/2}`, satisfies `|Θ| ≤ c (√(n + 1))^{k-3}` for some `c ≥ 0` and all
`n`, for each `k ≥ 3`.  (For odd `k` it vanishes; for even `k` the leading terms cancel because
`C(2m, 2) a_{2m-2} = m a_{2m}` and the remainder is the Taylor remainder of `n ↦ n^m`.) -/
theorem exists_abs_cancellation_le {a : ℕ → ℝ} (ha1 : a 1 = 0) (ha : ∀ k, a (k + 2) = (k + 1) * a k)
    {σ2 : ℝ} (hσ : 0 ≤ σ2) {k : ℕ} (hk : 3 ≤ k) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ,
      |(k.choose 2 : ℝ) * σ2 * (a (k - 2) * σ2 ^ ((k - 2) / 2) * (n : ℝ) ^ ((k - 2) / 2)) -
        (a k * σ2 ^ (k / 2) * (((n + 1 : ℕ) : ℝ)) ^ (k / 2) -
          a k * σ2 ^ (k / 2) * (n : ℝ) ^ (k / 2))|
        ≤ c * Real.sqrt ((n : ℝ) + 1) ^ (k - 3) := by
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (by omega)
  exact ⟨(k : ℝ) * (k - 1) * |a k| * σ2 ^ (k / 2),
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hk1))
      (abs_nonneg _)) (pow_nonneg hσ _),
    abs_gaussian_moment_increment_sub_le ha1 ha hσ hk⟩

/-- `n^{⌊j/2⌋} ≤ (√(n + 1))^j`. -/
theorem natCast_pow_div_two_le_sqrt_pow (n j : ℕ) :
    (n : ℝ) ^ (j / 2) ≤ Real.sqrt ((n : ℝ) + 1) ^ j := by
  have hs1 := one_le_sqrt_natCast_add_one n
  calc (n : ℝ) ^ (j / 2) ≤ ((n : ℝ) + 1) ^ (j / 2) :=
        pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) _
    _ = Real.sqrt ((n : ℝ) + 1) ^ (2 * (j / 2)) := by
        rw [pow_mul, Real.sq_sqrt (by positivity)]
    _ ≤ Real.sqrt ((n : ℝ) + 1) ^ j := pow_le_pow_right₀ hs1 (Nat.mul_div_le j 2)

/-- The terms of order at least `s` in the recurrence for the moments of an i.i.d. sum are of order
`r ^ (k - s)` when the `j`-th moment `M j` of the shorter sum is of order `r ^ j`. -/
private theorem abs_sum_Ico_choose_mul_le {k s : ℕ} {β B C M : ℕ → ℝ} {r : ℝ} (hr : 1 ≤ r)
    (hβ : ∀ j ≤ k, |β j| ≤ B j) (hM : ∀ j, s ≤ j → j ≤ k → |M (k - j)| ≤ C (k - j) * r ^ (k - j)) :
    |∑ j ∈ Ico s (k + 1), (k.choose j : ℝ) * β j * M (k - j)| ≤
      (∑ j ∈ Ico s (k + 1), (k.choose j : ℝ) * B j * C (k - j)) * r ^ (k - s) := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  obtain ⟨hsj, hjk⟩ := Finset.mem_Ico.1 hj
  have hB := hβ j (Nat.lt_succ_iff.1 hjk)
  have hC := hM j hsj (Nat.lt_succ_iff.1 hjk)
  have hC0 : 0 ≤ C (k - j) :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hC) (pow_pos (zero_lt_one.trans_le hr) _)
  have hpow : r ^ (k - j) ≤ r ^ (k - s) := pow_le_pow_right₀ hr (by omega)
  simp only [abs_mul, Nat.abs_cast, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hB
    (hC.trans (mul_le_mul_of_nonneg_left hpow hC0)) (abs_nonneg _) ((abs_nonneg _).trans hB))
    (Nat.cast_nonneg _)

/-- **Uniform moment bound for a centered i.i.d. sum under moment bounds `B`:** for any sequence
`B : ℕ → ℝ` (`B j ≥ 0`) and exponent `k : ℕ`, there exists `C ≥ 0` depending only on `B` and `k`
such that for every probability space `(Ω, ν)`, every centered `g : Ω → ℝ` with all powers
integrable and `|∫ g^j dν| ≤ B j`, and every `n : ℕ`,
`|𝔼 (∑_{i < n} g(y_i))^k| ≤ C (√(n + 1))^k`. -/
theorem exists_abs_integral_pow_sum_pi_le (B : ℕ → ℝ) (hB0 : ∀ j, 0 ≤ B j) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] {g : Ω → ℝ},
        (∀ j ≤ k, Integrable (fun x => g x ^ j) ν) →
        ∫ x, g x ∂ν = 0 →
        (∀ j ≤ k, |∫ x, g x ^ j ∂ν| ≤ B j) →
        ∀ n : ℕ,
          |∫ y : Fin n → Ω, (∑ i, g (y i)) ^ k ∂(Measure.pi fun _ : Fin n => ν)| ≤
            C * Real.sqrt ((n : ℝ) + 1) ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | k'
    · refine ⟨1, zero_le_one, fun ν _ _ _ _ n => ?_⟩
      simp
    · refine ⟨0, le_rfl, fun {Ω} _ ν _ {g} hint h0 _ n => ?_⟩
      have hg : Integrable g ν := by simpa using hint 1 le_rfl
      simp [integral_pi_sum_eval ν g hg, h0]
    · choose! C hC0 hC using ih
      let c : ℝ := ∑ j ∈ Ico 2 (k' + 3), ((k' + 2).choose j : ℝ) * B j * C (k' + 2 - j)
      have hc0 : 0 ≤ c := Finset.sum_nonneg fun j hj => by
        have hlt : k' + 2 - j < k' + 2 := by
          have hj2 := (Finset.mem_Ico.1 hj).1
          omega
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB0 j)) (hC0 _ hlt)
      refine ⟨c, hc0, fun {Ω} _ ν _ {g} hint h0 hBg n => ?_⟩
      let M_n (m : ℕ) : ℝ := ∫ y : Fin m → Ω, (∑ i, g (y i)) ^ (k' + 2) ∂(Measure.pi fun _ => ν)
      have hM0 : M_n 0 = 0 := by simp [M_n]
      have hstep (m : ℕ) : |M_n (m + 1) - M_n m| ≤ c * Real.sqrt ((m : ℝ) + 1) ^ k' := by
        have hrec := integral_pow_sum_pi_succ (k := k' + 2) hint m
        have hsplit : M_n (m + 1) - M_n m =
            ∑ j ∈ Ico 2 (k' + 3),
              ((k' + 2).choose j : ℝ) * (∫ x, g x ^ j ∂ν) *
                ∫ y : Fin m → Ω, (∑ i, g (y i)) ^ (k' + 2 - j) ∂(Measure.pi fun _ => ν) := by
          dsimp only [M_n]
          rw [hrec, ← Finset.sum_range_add_sum_Ico _ (show 2 ≤ k' + 2 + 1 by omega)]
          simp [Finset.sum_range_succ, h0]
        rw [hsplit]
        exact abs_sum_Ico_choose_mul_le (C := C)
          (M := fun i => ∫ y : Fin m → Ω, (∑ i, g (y i)) ^ i ∂(Measure.pi fun _ => ν))
          (one_le_sqrt_natCast_add_one m) hBg fun j hj2 _ => hC _ (by omega) ν
            (fun i hi => hint i (by omega)) h0 (fun i hi => hBg i (by omega)) m
      exact abs_le_of_abs_sub_le_sqrt_pow hM0 hc0 hstep n

/-- One half of the two-step recurrence for a binomial convolution. -/
private theorem sum_antidiagonal_choose_mul_succ {R : Type*} [CommSemiring R] {x : ℕ → R} {u : R}
    (hx1 : x 1 = 0) (hx : ∀ n : ℕ, x (n + 2) = (n + 1) * u * x n) (y : ℕ → R) (k : ℕ) :
    ∑ p ∈ antidiagonal (k + 1), ((k + 1).choose p.1 : R) * (x (p.1 + 1) * y p.2) =
      (k + 1) * u * ∑ p ∈ antidiagonal k, (k.choose p.1 : R) * (x p.1 * y p.2) := by
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.mul_sum]
  simp only [zero_add, hx1, zero_mul, mul_zero]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h : ((k : R) + 1) * (k.choose p.1 : R) = ((k + 1).choose (p.1 + 1) : R) * (p.1 + 1) := by
    simpa using congrArg (Nat.cast : ℕ → R) (Nat.add_one_mul_choose_eq k p.1)
  calc _ = ((k + 1).choose (p.1 + 1) : R) * (p.1 + 1) * (u * (x p.1 * y p.2)) := by
        rw [hx]; ring
    _ = _ := by rw [← h]; ring

/-- **Two-step recurrence for a binomial convolution:** if `x 1 = y 1 = 0`,
`x (n + 2) = (n + 1) u x n` and `y (n + 2) = (n + 1) v y n`, then
`z k = ∑_{i + j = k} C(k, i) x i y j` satisfies `z (k + 2) = (k + 1) (u + v) z k`.  This is the
additivity of the variance of independent centered Gaussian variables, on the level of moments. -/
theorem sum_antidiagonal_choose_mul_add_two {R : Type*} [CommSemiring R] {x y : ℕ → R} {u v : R}
    (hx1 : x 1 = 0) (hx : ∀ n : ℕ, x (n + 2) = (n + 1) * u * x n)
    (hy1 : y 1 = 0) (hy : ∀ n : ℕ, y (n + 2) = (n + 1) * v * y n) (k : ℕ) :
    ∑ p ∈ antidiagonal (k + 2), ((k + 2).choose p.1 : R) * (x p.1 * y p.2) =
      (k + 1) * (u + v) * ∑ p ∈ antidiagonal k, (k.choose p.1 : R) * (x p.1 * y p.2) := by
  have hswap (n : ℕ) (f : ℕ → ℕ → R) :
      ∑ p ∈ antidiagonal n, (n.choose p.1 : R) * f p.1 p.2 =
        ∑ p ∈ antidiagonal n, (n.choose p.1 : R) * f p.2 p.1 := by
    rw [← Finset.Nat.sum_antidiagonal_swap]
    exact Finset.sum_congr rfl fun p hp => by
      rw [Prod.fst_swap, Prod.snd_swap, Nat.choose_symm_of_eq_add (mem_antidiagonal.1 hp).symm]
  have h2 : ∑ p ∈ antidiagonal (k + 1), ((k + 1).choose p.2 : R) * (x (p.1 + 1) * y p.2) =
      ∑ p ∈ antidiagonal (k + 1), ((k + 1).choose p.1 : R) * (x (p.1 + 1) * y p.2) :=
    Finset.sum_congr rfl fun p hp => by
      rw [Nat.choose_symm_of_eq_add (mem_antidiagonal.1 hp).symm]
  rw [Finset.sum_antidiagonal_choose_succ_mul (fun i j => x i * y j) (k + 1), h2,
    sum_antidiagonal_choose_mul_succ hx1 hx, hswap _ (fun i j => x i * y (j + 1))]
  simp_rw [mul_comm (x _) (y (_ + 1))]
  rw [sum_antidiagonal_choose_mul_succ hy1 hy, hswap _ (fun i j => y i * x j)]
  simp_rw [mul_comm (y _) (x _)]
  ring

/-- **Binomial identity for Gaussian-scaled variance powers:**
`∑_{j ≤ k} C(k, j) (a(j) v₁^{j/2}) (a(k - j) v₂^{(k - j)/2}) = a(k) (v₁ + v₂)^{k/2}`
for any sequence `a` with `a 0 = 1`, `a 1 = 0`, `a (n + 2) = (n + 1) a n`, and any `v₁, v₂ : ℝ`
(no sign assumption on `v₁` or `v₂`). -/
theorem sum_choose_mul_gaussian_moments_eq {a : ℕ → ℝ}
    (ha0 : a 0 = 1) (ha1 : a 1 = 0) (ha : ∀ n, a (n + 2) = (n + 1) * a n)
    (v₁ v₂ : ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (a j * v₁ ^ (j / 2)) * (a (k - j) * v₂ ^ ((k - j) / 2))) =
      a k * (v₁ + v₂) ^ (k / 2) := by
  have hrec (v : ℝ) (n : ℕ) :
      a (n + 2) * v ^ ((n + 2) / 2) = (n + 1) * v * (a n * v ^ (n / 2)) := by
    rw [ha, Nat.add_div_right n two_pos, pow_succ]
    ring
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (k.choose i : ℝ) * (a i * v₁ ^ (i / 2)) * (a j * v₂ ^ (j / 2))) k]
  simp_rw [mul_assoc (Nat.cast _ : ℝ)]
  induction k using Nat.twoStepInduction with
  | zero => simp [ha0]
  | one => simp [Finset.Nat.antidiagonal_succ, ha1]
  | more k ih _ =>
    rw [sum_antidiagonal_choose_mul_add_two (x := fun i => a i * v₁ ^ (i / 2))
      (y := fun i => a i * v₂ ^ (i / 2)) (by simp [ha1]) (hrec v₁) (by simp [ha1]) (hrec v₂), ih,
      hrec]

/-- The expansion of the moments of a centered i.i.d. sum is exact up to order two. -/
private theorem integral_pow_sum_pi_eq_of_le_two {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {g : Ω → ℝ} {a : ℕ → ℝ} (ha0 : a 0 = 1) (ha1 : a 1 = 0) (ha2 : a 2 = 1)
    {k : ℕ} (hk : k ≤ 2) (hint : ∀ j ≤ k, Integrable (fun x => g x ^ j) ν)
    (h0 : ∫ x, g x ∂ν = 0) (n : ℕ) :
    ∫ y : Fin n → Ω, (∑ i, g (y i)) ^ k ∂(Measure.pi fun _ : Fin n => ν) =
      a k * (∫ x, g x ^ 2 ∂ν) ^ (k / 2) * (n : ℝ) ^ (k / 2) := by
  interval_cases k
  · simp [ha0]
  · have hg : Integrable g ν := by simpa using hint 1 le_rfl
    simp [integral_pi_sum_eval ν g hg, h0, ha1]
  · induction n with
    | zero => simp
    | succ m ihm =>
      rw [integral_pow_sum_pi_succ (k := 2) hint m,
        ← Finset.sum_range_add_sum_Ico _ (show 2 ≤ 3 by omega)]
      simp [Finset.sum_range_succ, h0, ihm, ha2]
      ring

/-- The error of the moment expansion over one step of the recurrence: the error of the moment
of order `k - 2`, the terms of higher order `R` and the error of the reference add up. -/
private theorem abs_sub_sub_sub_le_of_eq_add {M M' N ref ref' refN R c v b cR cT cN ρ : ℝ}
    (hM : M' = M + c * v * N + R) (hc : 0 ≤ c) (hv : 0 ≤ v) (hvb : v ≤ b)
    (hN : |N - refN| ≤ cN * ρ) (hR : |R| ≤ cR * ρ)
    (hT : |c * v * refN - (ref' - ref)| ≤ cT * ρ) :
    |(M' - ref') - (M - ref)| ≤ (c * b * cN + cR + cT) * ρ := by
  have h : |c * v * (N - refN)| ≤ c * b * (cN * ρ) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hc hv)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hvb hc) hN (abs_nonneg _)
      (mul_nonneg hc (hv.trans hvb))
  calc |(M' - ref') - (M - ref)|
      = |c * v * (N - refN) + R + (c * v * refN - (ref' - ref))| := by rw [hM]; ring_nf
    _ ≤ c * b * (cN * ρ) + cR * ρ + cT * ρ :=
        (abs_add_three _ _ _).trans (add_le_add (add_le_add h hR) hT)
    _ = _ := by ring

/-- **Uniform quantitative moment expansion of a centered i.i.d. sum under moment bounds `B`:**
Given `B : ℕ → ℝ` (`B j ≥ 0`), a sequence `a` with `a 0 = 1`, `a 1 = 0`, `a (n + 2) = (n + 1) a n`,
and `k : ℕ`, there exists `C ≥ 0` depending only on `B, a, k` such that for every probability space
`(Ω, ν)`, every centered `g : Ω → ℝ` with integrable powers up to order `k` and `|∫ g^j dν| ≤ B
j`, and every
`n : ℕ`,
`|𝔼 (∑_{i < n} g(y_i))^k - a(k) (∫ g² dν)^{k/2} n^{k/2}| ≤ C (√(n + 1))^{k - 1}`. -/
theorem exists_abs_integral_pow_sum_pi_sub_le (B : ℕ → ℝ) (hB0 : ∀ j, 0 ≤ B j)
    {a : ℕ → ℝ} (ha0 : a 0 = 1) (ha1 : a 1 = 0) (ha : ∀ n, a (n + 2) = (n + 1) * a n)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] {g : Ω → ℝ},
        (∀ j ≤ k, Integrable (fun x => g x ^ j) ν) →
        ∫ x, g x ∂ν = 0 →
        (∀ j ≤ k, |∫ x, g x ^ j ∂ν| ≤ B j) →
        ∀ n : ℕ,
          |∫ y : Fin n → Ω, (∑ i, g (y i)) ^ k ∂(Measure.pi fun _ : Fin n => ν) -
              a k * (∫ x, g x ^ 2 ∂ν) ^ (k / 2) * (n : ℝ) ^ (k / 2)| ≤
            C * Real.sqrt ((n : ℝ) + 1) ^ (k - 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases lt_or_ge k 3 with hk3 | hk3
    · exact ⟨0, le_rfl, fun ν _ _ hint h0 _ n => by
        rw [integral_pow_sum_pi_eq_of_le_two ν ha0 ha1 (by simpa [ha0] using ha 0)
          (Nat.lt_succ_iff.1 hk3) hint h0 n]
        simp⟩
    · choose! C hC0 hC using ih
      choose! C_pri hCpri0 hCpri using fun j => exists_abs_integral_pow_sum_pi_le B hB0 j
      have hk1 : (0 : ℝ) ≤ (k : ℝ) * (k - 1) * |a k| :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg k)
          (sub_nonneg.2 (Nat.one_le_cast.mpr (by omega)))) (abs_nonneg _)
      have hc0 : 0 ≤ (k.choose 2 : ℝ) * B 2 * C (k - 2) +
          ∑ i ∈ Finset.Ico 3 (k + 1), (k.choose i : ℝ) * B i * C_pri (k - i) +
            (k : ℝ) * (k - 1) * |a k| * B 2 ^ (k / 2) :=
        add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB0 2))
          (hC0 _ (by omega))) (Finset.sum_nonneg fun i _ =>
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB0 i)) (hCpri0 _)))
          (mul_nonneg hk1 (pow_nonneg (hB0 2) _))
      refine ⟨_, hc0, fun {Ω} _ ν _ {g} hint h0 hBg n => ?_⟩
      let M_fn (m : ℕ) (j : ℕ) : ℝ :=
        ∫ y : Fin m → Ω, (∑ i, g (y i)) ^ j ∂(Measure.pi fun _ => ν)
      set μ2 : ℝ := ∫ x, g x ^ 2 ∂ν with hμ2
      have hμ2_0 : 0 ≤ μ2 := integral_nonneg fun _ => sq_nonneg _
      have hμ2_le : μ2 ≤ B 2 := (le_abs_self _).trans (hBg 2 (by omega))
      have hrec2 (m : ℕ) : M_fn (m + 1) k = M_fn m k + (k.choose 2 : ℝ) * μ2 * M_fn m (k - 2) +
          ∑ i ∈ Finset.Ico 3 (k + 1), (k.choose i : ℝ) * (∫ x, g x ^ i ∂ν) * M_fn m (k - i) := by
        dsimp only [M_fn]
        rw [integral_pow_sum_pi_succ (k := k) hint m,
          ← Finset.sum_range_add_sum_Ico _ (show 3 ≤ k + 1 by omega)]
        simp [Finset.sum_range_succ, h0, μ2, add_assoc]
      have hΔ (m : ℕ) := abs_sub_sub_sub_le_of_eq_add (ρ := Real.sqrt ((m : ℝ) + 1) ^ (k - 3))
        (hrec2 m) (Nat.cast_nonneg _) hμ2_0 hμ2_le
        (hC (k - 2) (by omega) ν (fun a ha => hint a (by omega)) h0
          (fun a ha => hBg a (by omega)) m)
        (abs_sum_Ico_choose_mul_le (C := C_pri) (one_le_sqrt_natCast_add_one m) hBg
          fun j _ _ => hCpri _ ν (fun a ha => hint a (by omega)) h0
            (fun a ha => hBg a (by omega)) m)
        ((abs_gaussian_moment_increment_sub_le ha1 ha hμ2_0 hk3 m).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hμ2_0 hμ2_le _) hk1) (by positivity)))
      have he0 : M_fn 0 k - a k * μ2 ^ (k / 2) * ((0 : ℕ) : ℝ) ^ (k / 2) = 0 := by
        simp [M_fn, zero_pow (by omega : k ≠ 0), zero_pow (by omega : k / 2 ≠ 0)]
      have hres := abs_le_of_abs_sub_le_sqrt_pow
        (e := fun m => M_fn m k - a k * μ2 ^ (k / 2) * (m : ℝ) ^ (k / 2)) he0 hc0 hΔ n
      rwa [show k - 3 + 2 = k - 1 by omega] at hres

/-- The moments of one block of size `n` at a scale `r` with `√(n + 1) ≤ T r`: the moment and its
Gaussian reference are of order `r ^ k`, and their difference is smaller by a factor `r`. -/
private theorem exists_abs_integral_pow_sum_pi_scale_le (B : ℕ → ℝ) (hB0 : ∀ j, 0 ≤ B j)
    {a : ℕ → ℝ} (ha0 : a 0 = 1) (ha1 : a 1 = 0) (ha : ∀ n, a (n + 2) = (n + 1) * a n)
    {T : ℝ} (hT : 0 ≤ T) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] {g : Ω → ℝ},
        (∀ j ≤ k, Integrable (fun x => g x ^ j) ν) →
        ∫ x, g x ∂ν = 0 →
        (∀ j ≤ k, |∫ x, g x ^ j ∂ν| ≤ B j) →
        ∀ (n : ℕ) {r : ℝ}, 1 ≤ r → Real.sqrt ((n : ℝ) + 1) ≤ T * r →
          |∫ y : Fin n → Ω, (∑ i, g (y i)) ^ k ∂(Measure.pi fun _ : Fin n => ν)| ≤ C * r ^ k ∧
          |∫ y : Fin n → Ω, (∑ i, g (y i)) ^ k ∂(Measure.pi fun _ : Fin n => ν) -
              a k * (∫ x, g x ^ 2 ∂ν) ^ (k / 2) * (n : ℝ) ^ (k / 2)| * r ≤ C * r ^ k := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_integral_pow_sum_pi_le B hB0 k
  obtain ⟨D, hD0, hD⟩ := exists_abs_integral_pow_sum_pi_sub_le B hB0 ha0 ha1 ha k
  refine ⟨K * T ^ k + D * T ^ (k - 1), by positivity, fun ν _ g hint h0 hBg n r hr hn => ?_⟩
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hpow (j : ℕ) : Real.sqrt ((n : ℝ) + 1) ^ j ≤ T ^ j * r ^ j := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hn _
  constructor
  · calc _ ≤ K * (T ^ k * r ^ k) :=
          (hK ν hint h0 hBg n).trans (mul_le_mul_of_nonneg_left (hpow k) hK0)
      _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
            (by positivity)
  · rcases k with _ | k
    · simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul, ha0, Nat.zero_div, mul_one,
        sub_self, abs_zero, zero_mul]
      positivity
    · calc _ ≤ D * (T ^ k * r ^ k) * r := mul_le_mul_of_nonneg_right
            ((hD ν hint h0 hBg n).trans (mul_le_mul_of_nonneg_left (hpow k) hD0)) hr0
        _ = D * T ^ k * r ^ (k + 1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
            (by positivity)

/-- The product of two moments and the product of their references, at a common scale `r`. -/
private theorem abs_mul_sub_mul_mul_le {A₁ A₂ R₁ R₂ C₁ C₂ r p₁ p₂ : ℝ} (hr : 1 ≤ r)
    (hA₂ : |A₂| ≤ C₂ * p₂) (hA₁ : |A₁| ≤ C₁ * p₁)
    (h₁ : |A₁ - R₁| * r ≤ C₁ * p₁) (h₂ : |A₂ - R₂| * r ≤ C₂ * p₂) :
    |A₁ * A₂ - R₁ * R₂| * r ≤ 3 * (C₁ * C₂) * (p₁ * p₂) := by
  have hR₁ : |R₁| ≤ 2 * (C₁ * p₁) := by
    have h3 : |A₁ - R₁| ≤ C₁ * p₁ := (le_mul_of_one_le_right (abs_nonneg _) hr).trans h₁
    have h4 := abs_sub_abs_le_abs_sub R₁ A₁
    rw [abs_sub_comm] at h4
    linarith
  calc |A₁ * A₂ - R₁ * R₂| * r = |(A₁ - R₁) * A₂ + R₁ * (A₂ - R₂)| * r := by ring_nf
    _ ≤ (|(A₁ - R₁) * A₂| + |R₁ * (A₂ - R₂)|) * r :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) (zero_le_one.trans hr)
    _ = |A₁ - R₁| * r * |A₂| + |R₁| * (|A₂ - R₂| * r) := by rw [abs_mul, abs_mul]; ring
    _ ≤ C₁ * p₁ * (C₂ * p₂) + 2 * (C₁ * p₁) * (C₂ * p₂) :=
        add_le_add (mul_le_mul h₁ hA₂ (abs_nonneg _) ((abs_nonneg _).trans hA₁))
          (mul_le_mul hR₁ h₂ (by positivity) ((abs_nonneg _).trans hR₁))
    _ = _ := by ring

/-- The Gaussian reference of the normalized sum of two blocks of sizes `L` and `M`, expanded with
the binomial formula. -/
private theorem inv_sqrt_pow_mul_add_div_pow_eq_sum {a : ℕ → ℝ}
    (ha0 : a 0 = 1) (ha1 : a 1 = 0) (ha : ∀ n, a (n + 2) = (n + 1) * a n)
    {L : ℝ} (hL : 0 < L) (M v₁ v₂ : ℝ) (m : ℕ) :
    ((Real.sqrt L)⁻¹) ^ m * a m * (v₁ + M / L * v₂) ^ (m / 2) =
      (L⁻¹) ^ m * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) *
        ((a j * v₁ ^ (j / 2) * L ^ (j / 2)) *
          (a (m - j) * v₂ ^ ((m - j) / 2) * M ^ ((m - j) / 2))) := by
  have hbin := sum_choose_mul_gaussian_moments_eq ha0 ha1 ha (v₁ * L) (v₂ * M) m
  simp only [mul_pow, ← mul_assoc] at hbin ⊢
  rw [hbin]
  obtain ⟨l, rfl | rfl⟩ := Nat.even_or_odd' m
  · have h : (Real.sqrt L)⁻¹ ^ 2 * (v₁ + M / L * v₂) = L⁻¹ ^ 2 * (v₁ * L + v₂ * M) := by
      rw [inv_pow, Real.sq_sqrt hL.le]
      field_simp
    have hl := congrArg (fun x => a (2 * l) * x ^ l) h
    simp only [mul_pow, ← pow_mul] at hl
    rw [Nat.mul_div_cancel_left l two_pos]
    linarith only [hl]
  · simp [Nat.eq_zero_of_odd_of_two_step_mul ha1 ha ⟨l, rfl⟩]

/-- The moments of the normalized sum of two independent i.i.d. sums, expanded with the binomial
formula. -/
private theorem integral_add_pow_avg_two_pi_eq_sum {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (ν₁ : Measure Ω₁) [IsProbabilityMeasure ν₁] (ν₂ : Measure Ω₂)
    [IsProbabilityMeasure ν₂] {f₁ : Ω₁ → ℝ} {f₂ : Ω₂ → ℝ} {m : ℕ} (hm : 0 < m)
    (hint₁ : ∀ j ≤ m, Integrable (fun x => f₁ x ^ j) ν₁)
    (hint₂ : ∀ j ≤ m, Integrable (fun x => f₂ x ^ j) ν₂) (c : ℝ) (L M : ℕ) :
    ∫ p : (Fin L → Ω₁) × (Fin M → Ω₂), (c * ∑ i, f₁ (p.1 i) + c * ∑ j, f₂ (p.2 j)) ^ m
        ∂((Measure.pi fun _ : Fin L => ν₁).prod (Measure.pi fun _ : Fin M => ν₂)) =
      c ^ m * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) *
        ((∫ x : Fin L → Ω₁, (∑ i, f₁ (x i)) ^ j ∂(Measure.pi fun _ => ν₁)) *
          ∫ y : Fin M → Ω₂, (∑ i, f₂ (y i)) ^ (m - j) ∂(Measure.pi fun _ => ν₂)) := by
  have hi₁ (j : ℕ) (hj : j ≤ m) := integrable_pow_sum_pi (fun i hi => hint₁ i (hi.trans hj)) L
  have hi₂ (j : ℕ) (hj : j ≤ m) := integrable_pow_sum_pi (fun i hi => hint₂ i (hi.trans hj)) M
  have hm₁ := (hi₁ 1 hm).aemeasurable
  have hm₂ := (hi₂ 1 hm).aemeasurable
  simp only [pow_one] at hm₁ hm₂
  have hind := indepFun_prod₀ hm₁ hm₂
  simp_rw [← mul_add, mul_pow]
  rw [integral_const_mul, integral_add_pow_of_indepFun hind m
    (fun j hj => (hi₁ j hj).comp_fst _) (fun j hj => (hi₂ j hj).comp_snd _)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_fun_fst (fun x : Fin L → Ω₁ => (∑ i, f₁ (x i)) ^ j),
    integral_fun_snd (fun y : Fin M → Ω₂ => (∑ i, f₂ (y i)) ^ (m - j))]
  simp [mul_assoc]

/-- **Moment expansion for the sum of two i.i.d. blocks of comparable sizes.** For centered
`f₁`, `f₂` with bounded moments and block sizes `1 ≤ L`, `M ≤ A L`, the moments of
`L⁻¹ (∑_{i<L} f₁ + ∑_{j<M} f₂)` are those of a centered Gaussian of variance
`(σ₁² + (M / L) σ₂²) / L`, up to `C L^{-(m+1)/2}`; `C` depends only on `A`, `m` and the moment
bounds. -/
theorem exists_abs_integral_add_pow_avg_two_pi_sub_le_of_le_mul
    (B₁ B₂ : ℕ → ℝ) (hB₁ : ∀ j, 0 ≤ B₁ j) (hB₂ : ∀ j, 0 ≤ B₂ j)
    {a : ℕ → ℝ} (ha0 : a 0 = 1) (ha1 : a 1 = 0) (ha : ∀ n, a (n + 2) = (n + 1) * a n)
    (A : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
        (ν₁ : Measure Ω₁) [IsProbabilityMeasure ν₁]
        (ν₂ : Measure Ω₂) [IsProbabilityMeasure ν₂]
        {f₁ : Ω₁ → ℝ} {f₂ : Ω₂ → ℝ},
        (∀ j ≤ m, Integrable (fun x => f₁ x ^ j) ν₁) →
        ∫ x, f₁ x ∂ν₁ = 0 →
        (∀ j ≤ m, |∫ x, f₁ x ^ j ∂ν₁| ≤ B₁ j) →
        (∀ j ≤ m, Integrable (fun x => f₂ x ^ j) ν₂) →
        ∫ x, f₂ x ∂ν₂ = 0 →
        (∀ j ≤ m, |∫ x, f₂ x ^ j ∂ν₂| ≤ B₂ j) →
        ∀ (L M : ℕ), 1 ≤ L → (M : ℝ) ≤ A * L →
          |∫ p : (Fin L → Ω₁) × (Fin M → Ω₂),
              ((L : ℝ)⁻¹ * ∑ i, f₁ (p.1 i) + (L : ℝ)⁻¹ * ∑ j, f₂ (p.2 j)) ^ m
              ∂((Measure.pi fun _ : Fin L => ν₁).prod (Measure.pi fun _ : Fin M => ν₂)) -
            ((Real.sqrt L)⁻¹) ^ m * a m *
              ((∫ x, f₁ x ^ 2 ∂ν₁) + ((M : ℝ) / L) * (∫ x, f₂ x ^ 2 ∂ν₂)) ^ (m / 2)| ≤
            C * ((Real.sqrt L)⁻¹) ^ (m + 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨0, le_rfl, ?_⟩
    intros
    simp [ha0]
  -- both blocks have size at most `T² L - 1`
  set T : ℝ := Real.sqrt (max A 1 + 1) with hT
  choose C₁ hC₁0 hC₁ using exists_abs_integral_pow_sum_pi_scale_le B₁ hB₁ ha0 ha1 ha
    (Real.sqrt_nonneg _ : 0 ≤ T)
  choose C₂ hC₂0 hC₂ using exists_abs_integral_pow_sum_pi_scale_le B₂ hB₂ ha0 ha1 ha
    (Real.sqrt_nonneg _ : 0 ≤ T)
  refine ⟨∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (3 * (C₁ j * C₂ (m - j))),
    Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg zero_le_three (mul_nonneg (hC₁0 _) (hC₂0 _))), ?_⟩
  intro Ω₁ Ω₂ _ _ ν₁ _ ν₂ _ f₁ f₂ hint₁ h0₁ hB₁f hint₂ h0₂ hB₂f L M hL1 hML
  have hL1' : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL1
  have hL : (0 : ℝ) < L := zero_lt_one.trans_le hL1'
  set r : ℝ := Real.sqrt L with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hL
  have hr1 : 1 ≤ r := Real.one_le_sqrt.2 hL1'
  have hsqrt {n : ℕ} (hn : (n : ℝ) ≤ max A 1 * L) : Real.sqrt ((n : ℝ) + 1) ≤ T * r := by
    rw [hT, hr, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsL := hsqrt (le_mul_of_one_le_left hL.le (le_max_right A 1))
  have hsM := hsqrt (hML.trans (mul_le_mul_of_nonneg_right (le_max_left A 1) hL.le))
  have hfac (x y : ℝ) : |(L : ℝ)⁻¹ ^ m * x - (L : ℝ)⁻¹ ^ m * y| = (L : ℝ)⁻¹ ^ m * |x - y| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  rw [integral_add_pow_avg_two_pi_eq_sum ν₁ ν₂ hm hint₁ hint₂,
    inv_sqrt_pow_mul_add_div_pow_eq_sum ha0 ha1 ha hL, hfac, ← Finset.sum_sub_distrib]
  have hscale : ((L : ℝ)⁻¹) ^ m * r ^ m = r⁻¹ ^ (m + 1) * r := by
    have h : (L : ℝ)⁻¹ * r = r⁻¹ := by
      rw [← Real.sq_sqrt hL.le, ← hr]
      field_simp
    rw [← mul_pow, h, pow_succ, inv_mul_cancel_right₀ hr0.ne']
  refine le_of_mul_le_mul_right ?_ hr0
  rw [mul_assoc, mul_assoc, ← hscale, mul_left_comm (Finset.sum _ _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hr0.le).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  obtain ⟨h1, h2⟩ := hC₁ j ν₁ (fun i hi => hint₁ i (hi.trans hj')) h0₁
    (fun i hi => hB₁f i (hi.trans hj')) L hr1 hsL
  obtain ⟨h3, h4⟩ := hC₂ (m - j) ν₂ (fun i hi => hint₂ i (by omega)) h0₂
    (fun i hi => hB₂f i (by omega)) M hr1 hsM
  have h := abs_mul_sub_mul_mul_le hr1 h3 h1 h2 h4
  rw [← pow_add, Nat.add_sub_cancel' hj'] at h
  rw [← mul_sub, abs_mul, Nat.abs_cast]
  simp only [mul_assoc] at h ⊢
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

/-- **Uniform moment expansion of the sum of two independent centered i.i.d. sums:**
If `X` is a sum of `L` i.i.d. variables under `ν₁` (`L ≥ 1`, moments bounded by `B₁`) and `Y` is an
independent sum of `M` i.i.d. variables under `ν₂` (`M ≤ L`, moments bounded by `B₂`), then
`|𝔼[(L⁻¹ X + L⁻¹ Y)^m] - (√L)⁻¹^m a(m) (v₁ + (M / L) v₂)^{m/2}| ≤ C (√L)⁻¹^{m+1}` uniformly in
`L ≥ 1` and `M ≤ L`. -/
theorem exists_abs_integral_add_pow_avg_two_pi_sub_le_all_orders
    (B₁ B₂ : ℕ → ℝ) (hB₁ : ∀ j, 0 ≤ B₁ j) (hB₂ : ∀ j, 0 ≤ B₂ j)
    {a : ℕ → ℝ} (ha0 : a 0 = 1) (ha1 : a 1 = 0) (ha : ∀ n, a (n + 2) = (n + 1) * a n)
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
        (ν₁ : Measure Ω₁) [IsProbabilityMeasure ν₁]
        (ν₂ : Measure Ω₂) [IsProbabilityMeasure ν₂]
        {f₁ : Ω₁ → ℝ} {f₂ : Ω₂ → ℝ},
        (∀ j ≤ m, Integrable (fun x => f₁ x ^ j) ν₁) →
        ∫ x, f₁ x ∂ν₁ = 0 →
        (∀ j ≤ m, |∫ x, f₁ x ^ j ∂ν₁| ≤ B₁ j) →
        (∀ j ≤ m, Integrable (fun x => f₂ x ^ j) ν₂) →
        ∫ x, f₂ x ∂ν₂ = 0 →
        (∀ j ≤ m, |∫ x, f₂ x ^ j ∂ν₂| ≤ B₂ j) →
        ∀ (L M : ℕ), 1 ≤ L → (M : ℝ) ≤ L →
          |∫ p : (Fin L → Ω₁) × (Fin M → Ω₂),
              ((L : ℝ)⁻¹ * ∑ i, f₁ (p.1 i) + (L : ℝ)⁻¹ * ∑ j, f₂ (p.2 j)) ^ m
              ∂((Measure.pi fun _ : Fin L => ν₁).prod (Measure.pi fun _ : Fin M => ν₂)) -
            ((Real.sqrt L)⁻¹) ^ m * a m *
              ((∫ x, f₁ x ^ 2 ∂ν₁) + ((M : ℝ) / L) * (∫ x, f₂ x ^ 2 ∂ν₂)) ^ (m / 2)| ≤
            C * ((Real.sqrt L)⁻¹) ^ (m + 1) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_abs_integral_add_pow_avg_two_pi_sub_le_of_le_mul B₁ B₂ hB₁ hB₂ ha0 ha1 ha 1 m
  refine ⟨C, hC0, ?_⟩
  intro Ω₁ Ω₂ _ _ ν₁ _ ν₂ _ f₁ f₂ hint₁ h0₁ hB₁f hint₂ h0₂ hB₂f L M hL1 hML
  exact hC ν₁ ν₂ hint₁ h0₁ hB₁f hint₂ h0₂ hB₂f L M hL1 (by rwa [one_mul])

section Main

variable {Ω : Type*} [MeasurableSpace Ω]
  {ν : Measure Ω} [IsProbabilityMeasure ν] {f : Ω → ℝ}

/-- **Moment expansion of an i.i.d. centered sum** (Talagrand, Eq. (1.122)).  Let `f` be centered
under `ν` with integrable powers up to order `k`, and let `a` satisfy `a 0 = 1`, `a 1 = 0`,
`a (k + 2) = (k + 1) a k` (the moments of a standard Gaussian).  Then for every `k` there is `C`
with `|𝔼 (∑_{i<n} f (yᵢ))^k - a k σ2^{⌊k/2⌋} n^{⌊k/2⌋}| ≤ C (√(n + 1))^{k-1}` for all `n`, where
`σ2 = ∫ f² dν`. -/
theorem iid_sum_moment_expansion {k : ℕ} (hint : ∀ j ≤ k, Integrable (fun x => f x ^ j) ν)
    (h0 : ∫ x, f x ∂ν = 0) {a : ℕ → ℝ} (ha0 : a 0 = 1) (ha1 : a 1 = 0)
    (ha : ∀ k, a (k + 2) = (k + 1) * a k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |∫ y : Fin n → Ω, (∑ i, f (y i)) ^ k ∂(Measure.pi fun _ : Fin n => ν) -
        a k * (∫ x, f x ^ 2 ∂ν) ^ (k / 2) * (n : ℝ) ^ (k / 2)| ≤
      C * Real.sqrt ((n : ℝ) + 1) ^ (k - 1) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_integral_pow_sum_pi_sub_le
    (fun j => |∫ x, f x ^ j ∂ν|) (fun _ => abs_nonneg _) ha0 ha1 ha k
  exact ⟨C, hC, hbound ν hint h0 (fun _ _ => le_rfl)⟩

/-- **The moments of the normalized i.i.d. sum** (Talagrand, Eq. (1.122)).  Under the hypotheses
of `iid_sum_moment_expansion`, for every `m` there is `C` such that for all `N > 0`,
`|𝔼 (N⁻¹ ∑_{i<N} f (yᵢ))^m - N^{-m/2} a m σ2^{⌊m/2⌋}| ≤ C N^{-(m+1)/2}`, where
`N^{-1/2}` is written `(√N)⁻¹`. -/
theorem abs_integral_pow_avg_sub_le {m : ℕ} (hint : ∀ j ≤ m, Integrable (fun x => f x ^ j) ν)
    (h0 : ∫ x, f x ∂ν = 0) {a : ℕ → ℝ} (ha0 : a 0 = 1) (ha1 : a 1 = 0)
    (ha : ∀ k, a (k + 2) = (k + 1) * a k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
      |∫ y : Fin N → Ω, ((N : ℝ)⁻¹ * ∑ i, f (y i)) ^ m ∂(Measure.pi fun _ : Fin N => ν) -
        ((Real.sqrt N)⁻¹) ^ m * a m * (∫ x, f x ^ 2 ∂ν) ^ (m / 2)| ≤
      C * ((Real.sqrt N)⁻¹) ^ (m + 1) := by
  -- the case of an empty second block
  obtain ⟨C, hC0, hC⟩ := exists_abs_integral_add_pow_avg_two_pi_sub_le_all_orders
    (fun j => |∫ x, f x ^ j ∂ν|) (fun _ => 1) (fun _ => abs_nonneg _) (fun _ => zero_le_one)
    ha0 ha1 ha m
  refine ⟨C, hC0, fun N hN => ?_⟩
  have h := hC ν (Measure.dirac ()) (f₂ := fun _ => 0) hint h0 (fun _ _ => le_rfl)
    (fun _ _ => integrable_const _) (by simp)
    (fun j _ => by rcases j with _ | j <;> simp) N 0 hN (by simp)
  simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero, Nat.cast_zero, zero_div,
    zero_mul] at h
  rwa [integral_fun_fst (fun y : Fin N → Ω => ((N : ℝ)⁻¹ * ∑ i, f (y i)) ^ m), probReal_univ,
    one_smul] at h

end Main

end ProbabilityTheory

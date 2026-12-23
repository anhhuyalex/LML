/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiTranspose
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AMPAverages
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AMPStep
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianGram

/-!
# The state evolution induction along one realisation

The state evolution recursion of approximate message passing for the spiked Gaussian matrix, and
the deterministic induction showing that along a typical realisation of the Gaussian representation
each iterate is close to its Gaussian approximation `μ_k V + τ_k Z`, and that the coefficient
vectors have the state evolution covariances.

## Main results

* `ProbabilityTheory.ampStateEvolution`, `ProbabilityTheory.ampCovariance`: the means, standard
  deviations and covariances of state evolution.
* `ProbabilityTheory.isAmpClose_of_isAmpTypical`: closeness at every time.
* `ProbabilityTheory.tendsto_joint_average`, `ProbabilityTheory.tendsto_ampCoeff_dotProduct`: the
  joint limit at several times.

## References

* E. Bolthausen, *An iterative construction of solutions of the TAP equations for the
  Sherrington-Kirkpatrick model*, Comm. Math. Phys. 325 (2014).
* M. Bayati and A. Montanari, *The dynamics of message passing on dense graphs*, IEEE Trans.
  Inform. Theory 57 (2011).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InnerProductSpace Finset Filter Topology
open scoped RealInnerProductSpace NNReal Matrix

namespace ProbabilityTheory

/-- The state evolution recursion: the pair `(μ_k, τ_k)` such that the `k`-th iterate behaves like
`μ_k V + τ_k Z`, where `V` is a signal entry and `Z` a standard Gaussian. -/
def ampStateEvolution (μ : Measure ℝ) (lam : ℝ) (f : ℕ → ℝ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | k + 1 =>
    let s := ampStateEvolution μ lam f k
    (√lam * ∫ p, p.1 * f k (s.1 * p.1 + s.2 * p.2) ∂(μ.prod (gaussianReal 0 1)),
      √(∫ p, f k (s.1 * p.1 + s.2 * p.2) ^ 2 ∂(μ.prod (gaussianReal 0 1))))

@[simp]
theorem ampStateEvolution_zero (μ : Measure ℝ) (lam : ℝ) (f : ℕ → ℝ → ℝ) :
    ampStateEvolution μ lam f 0 = (1, 0) := (rfl)

/-- The recursion for the state evolution. -/
theorem ampStateEvolution_succ (μ : Measure ℝ) (lam : ℝ) (f : ℕ → ℝ → ℝ) (k : ℕ) :
    ampStateEvolution μ lam f (k + 1) =
      (√lam * ∫ p, p.1 * f k ((ampStateEvolution μ lam f k).1 * p.1 +
          (ampStateEvolution μ lam f k).2 * p.2) ∂(μ.prod (gaussianReal 0 1)),
        √(∫ p, f k ((ampStateEvolution μ lam f k).1 * p.1 +
          (ampStateEvolution μ lam f k).2 * p.2) ^ 2 ∂(μ.prod (gaussianReal 0 1)))) := (rfl)

/-- The covariance of the Gaussian parts of the iterates at two times: the iterates at the times
`s` and `t` behave jointly like `μ_s V + Z_s` and `μ_t V + Z_t` with `E Z_s Z_t` equal to this
number. -/
def ampCovariance (μ : Measure ℝ) (lam : ℝ) (f : ℕ → ℝ → ℝ) : ℕ → ℕ → ℝ
  | s + 1, t + 1 =>
    ∫ q, f s ((ampStateEvolution μ lam f s).1 * q.1 + q.2 0) *
        f t ((ampStateEvolution μ lam f t).1 * q.1 + q.2 1)
      ∂μ.prod (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
        !![(ampStateEvolution μ lam f s).2 ^ 2, ampCovariance μ lam f s t;
          ampCovariance μ lam f s t, (ampStateEvolution μ lam f t).2 ^ 2])
  | _, _ => 0

@[simp]
theorem ampCovariance_zero_left (μ : Measure ℝ) (lam : ℝ) (f : ℕ → ℝ → ℝ) (t : ℕ) :
    ampCovariance μ lam f 0 t = 0 := by
  cases t <;> rfl

@[simp]
theorem ampCovariance_zero_right (μ : Measure ℝ) (lam : ℝ) (f : ℕ → ℝ → ℝ) (s : ℕ) :
    ampCovariance μ lam f s 0 = 0 := by
  cases s <;> rfl

/-- The recursion for the state evolution covariances. -/
theorem ampCovariance_succ_succ (μ : Measure ℝ) (lam : ℝ) (f : ℕ → ℝ → ℝ) (s t : ℕ) :
    ampCovariance μ lam f (s + 1) (t + 1) =
      ∫ q, f s ((ampStateEvolution μ lam f s).1 * q.1 + q.2 0) *
          f t ((ampStateEvolution μ lam f t).1 * q.1 + q.2 1)
        ∂μ.prod (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
          !![(ampStateEvolution μ lam f s).2 ^ 2, ampCovariance μ lam f s t;
            ampCovariance μ lam f s t, (ampStateEvolution μ lam f t).2 ^ 2]) := (rfl)

/-- The variance of state evolution is the covariance of a time with itself. -/
theorem ampCovariance_self (μ : Measure ℝ) (lam : ℝ) {f : ℕ → ℝ → ℝ}
    (hf : ∀ k, Measurable (f k)) (k : ℕ) :
    ampCovariance μ lam f k k = (ampStateEvolution μ lam f k).2 ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    set τ := (ampStateEvolution μ lam f k).2 with hτ
    have hS : !![τ ^ 2, τ ^ 2; τ ^ 2, τ ^ 2] = Matrix.of fun _ _ : Fin 2 => τ ^ 2 := by
      ext a b
      fin_cases a <;> fin_cases b <;> rfl
    have hm : Measurable fun z : ℝ => (WithLp.toLp 2 fun _ : Fin 2 => τ * z) :=
      (PiLp.continuous_toLp 2 _).measurable.comp (by fun_prop)
    have h := (Measure.map_prod_map μ (gaussianReal 0 1) measurable_id hm)
    rw [Measure.map_id] at h
    rw [ampCovariance_succ_succ, ih, ← hτ, hS, multivariateGaussian_const_sq, h,
      integral_map (by fun_prop) (by fun_prop), ampStateEvolution_succ,
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    simp [sq, ← hτ]

/-! ### The limit along one realisation -/

section Path

variable {K : ℕ}

/-- The signal of size `n` read off a sequence of samples. -/
def ampSignal (x : ℕ → ℝ × (Fin K → ℝ)) (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => (x i).1

@[simp]
theorem ampSignal_apply (x : ℕ → ℝ × (Fin K → ℝ)) (n : ℕ) (i : Fin n) :
    ampSignal x n i = (x i).1 := (rfl)

/-- The noise vectors of size `n` read off a sequence of samples. -/
def ampNoise (x : ℕ → ℝ × (Fin K → ℝ)) (n : ℕ) (j : Fin K) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => (x i).2 j

@[simp]
theorem ampNoise_apply (x : ℕ → ℝ × (Fin K → ℝ)) (n : ℕ) (j : Fin K) (i : Fin n) :
    ampNoise x n j i = (x i).2 j := (rfl)

/-- Replacing finitely many iterates by their Gaussian approximations in a weighted average is
harmless when each is close in normalised norm. -/
theorem tendsto_average_sub {ι : Type*} [Fintype ι] {x : ℕ → ℝ × (Fin K → ℝ)}
    {h : ι → ∀ n, Fin n → ℝ} {wt : ℝ × (Fin K → ℝ) → ℝ} {Ψ : (ι → ℝ) × ℝ → ℝ} {L : ℝ≥0}
    (hL : ∀ v, LipschitzWith L fun t => Ψ (t, v)) {c : ι → ℝ} {θ : ℕ → ι → Fin K → ℝ}
    {E : ℕ → ℝ}
    (hclose : ∀ a, Tendsto (fun n : ℕ => √((n : ℝ)⁻¹ * ∑ i : Fin n,
      (h a n i - (c a * (x i).1 + ∑ j, θ n a j * (x i).2 j)) ^ 2)) atTop (𝓝 0)) {C : ℝ}
    (hwt : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * ∑ i : Fin n, wt (x i) ^ 2 ≤ C)
    (hunif : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (∑ i ∈ range n,
      wt (x i) * Ψ (fun a => c a * (x i).1 + ∑ j, θ n a j * (x i).2 j, (x i).1)) - E n)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (∑ i : Fin n, wt (x i) * Ψ (fun a => h a n i, (x i).1)) -
      E n) atTop (𝓝 0) := by
  set h' := fun (a : ι) (n : ℕ) (i : Fin n) => c a * (x i).1 + ∑ j, θ n a j * (x i).2 j with hh'
  have hdiff : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, wt (x i) *
      (Ψ (fun a => h a n i, (x i).1) - Ψ (fun a => h' a n i, (x i).1))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ => ∑ a, √C * L *
      √((n : ℝ)⁻¹ * ∑ i : Fin n, (h a n i - h' a n i) ^ 2)) ?_ ?_
    · filter_upwards [hwt] with n hn
      have hn0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
      have h1 : |∑ i : Fin n, wt (x i) *
          (Ψ (fun a => h a n i, (x i).1) - Ψ (fun a => h' a n i, (x i).1))| ≤
          ∑ a, L * ∑ i : Fin n, |wt (x i)| * |h a n i - h' a n i| := by
        simp only [mul_sum]
        rw [sum_comm]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
        simp only [mul_left_comm (L : ℝ), ← mul_sum]
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine ((hL (x i).1).dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
        refine (dist_pi_le_iff (sum_nonneg fun _ _ => abs_nonneg _)).2 fun a => ?_
        exact single_le_sum (f := fun a => |h a n i - h' a n i|) (fun _ _ => abs_nonneg _)
          (mem_univ a)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hn0]
      refine (mul_le_mul_of_nonneg_left h1 hn0).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun a _ => ?_
      have h2 := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i : Fin n => |wt (x i)|)
        fun i => |h a n i - h' a n i|
      simp only [sq_abs] at h2
      have h3 : (n : ℝ)⁻¹ * ∑ i : Fin n, |wt (x i)| * |h a n i - h' a n i| ≤
          √((n : ℝ)⁻¹ * ∑ i : Fin n, wt (x i) ^ 2) *
            √((n : ℝ)⁻¹ * ∑ i : Fin n, (h a n i - h' a n i) ^ 2) := by
        refine (mul_le_mul_of_nonneg_left h2 hn0).trans (le_of_eq ?_)
        rw [Real.sqrt_mul hn0, Real.sqrt_mul hn0, mul_mul_mul_comm, Real.mul_self_sqrt hn0]
      rw [mul_left_comm, mul_comm √C, mul_assoc]
      refine mul_le_mul_of_nonneg_left (h3.trans ?_) L.coe_nonneg
      gcongr
    · simpa only [mul_zero, sum_const_zero] using
        tendsto_finsetSum univ fun a _ => (hclose a).const_mul (√C * L)
  have := hdiff.add hunif
  rw [add_zero] at this
  refine this.congr fun n => ?_
  rw [← Fin.sum_univ_eq_sum_range fun i => wt (x i) *
    Ψ (fun a => c a * (x i).1 + ∑ j, θ n a j * (x i).2 j, (x i).1), ← add_sub_assoc, ← mul_add,
    ← sum_add_distrib]
  exact congrArg (fun y => (n : ℝ)⁻¹ * y - E n)
    (sum_congr rfl fun i _ => by simp only [hh']; ring)

/-- The coefficients of the noises in the Gaussian approximation of the `k`-th iterate. -/
def ampCoeff (lam : ℝ) (f f' : ℕ → ℝ → ℝ) (x : ℕ → ℝ × (Fin K → ℝ))
    (w : ∀ n, ℕ → EuclideanSpace ℝ (Fin n)) (k n : ℕ) : Fin K → ℝ := fun j =>
  if (j : ℕ) < k then
    ⟪ampQuery lam f f' (ampSignal x n) (w n) j,
      ampDrive f (k - 1)
        (ampField lam f f' (answerAction (w n)) (ampSignal x n) (k - 1))⟫ / √n
  else 0

theorem ampCoeff_def (lam : ℝ) (f f' : ℕ → ℝ → ℝ) (x : ℕ → ℝ × (Fin K → ℝ))
    (w : ∀ n, ℕ → EuclideanSpace ℝ (Fin n)) (k n : ℕ) (j : Fin K) :
    ampCoeff lam f f' x w k n j = if (j : ℕ) < k then
      ⟪ampQuery lam f f' (ampSignal x n) (w n) j, ampDrive f (k - 1)
        (ampField lam f f' (answerAction (w n)) (ampSignal x n) (k - 1))⟫ / √n else 0 := (rfl)

@[simp]
theorem ampCoeff_zero (lam : ℝ) (f f' : ℕ → ℝ → ℝ) (x : ℕ → ℝ × (Fin K → ℝ))
    (w : ∀ n, ℕ → EuclideanSpace ℝ (Fin n)) (n : ℕ) : ampCoeff lam f f' x w 0 n = 0 := by
  funext j
  simp [ampCoeff_def]

/-- The properties of a realisation of the signal and the noises used in the induction. -/
structure IsAmpTypical (μ : Measure ℝ) (lam R : ℝ) (f f' : ℕ → ℝ → ℝ) (B : ℕ → ℝ≥0)
    (x : ℕ → ℝ × (Fin K → ℝ)) (w : ∀ n, ℕ → EuclideanSpace ℝ (Fin n)) : Prop where
  signal : ∀ i, |(x i).1| ≤ R
  noise : ∀ j : Fin K, ∃ C, ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * ∑ i : Fin n, (x i).2 j ^ 2 ≤ C
  overlap : ∀ j : Fin K, ∀ l ≤ (j : ℕ), Tendsto (fun n =>
    ⟪ampQuery lam f f' (ampSignal x n) (w n) l, ampNoise x n j⟫ / √n) atTop (𝓝 0)
  recursion : ∀ n, ∀ j : Fin K,
    ampQuery lam f f' (ampSignal x n) (w n) j ≠ 0 → w n j = ampNoise x n j -
      ∑ l ∈ range j, ⟪ampQuery lam f f' (ampSignal x n) (w n) l, ampNoise x n j⟫ •
        ampQuery lam f f' (ampSignal x n) (w n) l +
      (√2 - 1) • ⟪ampQuery lam f f' (ampSignal x n) (w n) j, ampNoise x n j⟫ •
        ampQuery lam f f' (ampSignal x n) (w n) j +
      ∑ l ∈ range j, ⟪w n l, ampQuery lam f f' (ampSignal x n) (w n) j⟫ •
        ampQuery lam f f' (ampSignal x n) (w n) l
  average : ∀ k ≤ K, ∀ (wt : ℝ × (Fin K → ℝ) → ℝ) (Ψ : ℝ × ℝ → ℝ),
    (wt = (fun _ => 1) ∨ wt = Prod.fst ∨ ∃ j, wt = fun y => y.2 j) →
    (Ψ = (fun p => f k p.1) ∨ Ψ = (fun p => f k p.1 ^ 2) ∨ Ψ = fun p => f' k p.1) → k < K →
    ∀ r : ℕ → Fin K → ℝ, (∀ n, r n ∈ Metric.closedBall 0 (∑ i ∈ range K, (B i : ℝ))) →
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (∑ i ∈ range n,
        wt (x i) * Ψ ((ampStateEvolution μ lam f k).1 * (x i).1 + ∑ j, r n j * (x i).2 j,
          (x i).1)) -
      ∫ y, wt y * Ψ ((ampStateEvolution μ lam f k).1 * y.1 + ∑ j, r n j * y.2 j, y.1)
        ∂μ.prod (Measure.pi fun _ : Fin K => gaussianReal 0 1)) atTop (𝓝 0)

/-- The `k`-th iterate is close to its Gaussian approximation. -/
def IsAmpClose (μ : Measure ℝ) (lam : ℝ) (f f' : ℕ → ℝ → ℝ) (x : ℕ → ℝ × (Fin K → ℝ))
    (w : ∀ n, ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : Prop :=
  Tendsto (fun n : ℕ => √((n : ℝ)⁻¹ * ∑ i : Fin n,
      (ampField lam f f' (answerAction (w n)) (ampSignal x n) k i -
        ((ampStateEvolution μ lam f k).1 * (x i).1 +
          ∑ j, ampCoeff lam f f' x w k n j * (x i).2 j)) ^ 2)) atTop (𝓝 0) ∧
    Tendsto (fun n => √(∑ j, ampCoeff lam f f' x w k n j ^ 2)) atTop
      (𝓝 (ampStateEvolution μ lam f k).2)

theorem isAmpClose_iff {μ : Measure ℝ} {lam : ℝ} {f f' : ℕ → ℝ → ℝ} {x : ℕ → ℝ × (Fin K → ℝ)}
    {w : ∀ n, ℕ → EuclideanSpace ℝ (Fin n)} {k : ℕ} :
    IsAmpClose μ lam f f' x w k ↔
      Tendsto (fun n : ℕ => √((n : ℝ)⁻¹ * ∑ i : Fin n,
          (ampField lam f f' (answerAction (w n)) (ampSignal x n) k i -
            ((ampStateEvolution μ lam f k).1 * (x i).1 +
              ∑ j, ampCoeff lam f f' x w k n j * (x i).2 j)) ^ 2)) atTop (𝓝 0) ∧
        Tendsto (fun n => √(∑ j, ampCoeff lam f f' x w k n j ^ 2)) atTop
          (𝓝 (ampStateEvolution μ lam f k).2) := Iff.rfl

/-- The normalised norm of a bounded signal is bounded. -/
theorem norm_ampSignal_div_le {x : ℕ → ℝ × (Fin K → ℝ)} {R : ℝ}
    (hx : ∀ i, |(x i).1| ≤ R) {n : ℕ} (hn : 0 < n) : ‖ampSignal x n‖ / √n ≤ R := by
  have h : ‖ampSignal x n‖ / √n = √((n : ℝ)⁻¹ * ∑ i : Fin n, (x i).1 ^ 2) :=
    (sqrt_inv_mul_sum_sq_eq_norm_div (ampSignal x n)).symm
  rw [h, Real.sqrt_le_left ((abs_nonneg _).trans (hx 0))]
  refine (mul_le_mul_of_nonneg_left (sum_le_card_nsmul (univ : Finset (Fin n))
    (fun i => (x i).1 ^ 2) (R ^ 2) fun i _ =>
      sq_le_sq' (abs_le.1 (hx i)).1 (abs_le.1 (hx i)).2) (by positivity)).trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀]
  exact_mod_cast hn.ne'

/-- The noise part of the Gaussian approximation as a vector. -/
theorem sum_ampCoeff_succ_mul {lam : ℝ} {f f' : ℕ → ℝ → ℝ}
    {x : ℕ → ℝ × (Fin K → ℝ)} {w : ∀ n, ℕ → EuclideanSpace ℝ (Fin n)} {k n : ℕ} (hk : k < K)
    (i : Fin n) : ∑ j, ampCoeff lam f f' x w (k + 1) n j * (x i).2 j =
      (∑ j ∈ range (k + 1), (⟪ampQuery lam f f' (ampSignal x n) (w n) j, ampDrive f k
        (ampField lam f f' (answerAction (w n)) (ampSignal x n) k)⟫ / √n) •
          zeroExt (ampNoise x n) j) i := by
  set m := ampDrive f k (ampField lam f f' (answerAction (w n)) (ampSignal x n) k) with hm
  set q := ampQuery lam f f' (ampSignal x n) (w n) with hq
  have h1 (j : Fin K) : ampCoeff lam f f' x w (k + 1) n j * (x i).2 j =
      if (j : ℕ) < k + 1 then (⟪q j, m⟫ / √n) * zeroExt (ampNoise x n) j i else 0 := by
    have hz : zeroExt (ampNoise x n) j = ampNoise x n j := zeroExt_apply (ampNoise x n) j
    rw [ampCoeff, hz]
    split_ifs
    · rfl
    · rw [zero_mul]
  rw [sum_congr rfl fun j _ => h1 j, Fin.sum_univ_eq_sum_range fun j =>
    if j < k + 1 then (⟪q j, m⟫ / √n) * zeroExt (ampNoise x n) j i else 0, ← sum_filter,
    WithLp.ofLp_sum, Finset.sum_apply]
  refine sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [mem_filter, mem_range]
  omega

section Induction

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {lam R : ℝ} {f f' : ℕ → ℝ → ℝ}
  {B L M : ℕ → ℝ≥0} {x : ℕ → ℝ × (Fin K → ℝ)} {w : ∀ n, ℕ → EuclideanSpace ℝ (Fin n)}

omit [IsProbabilityMeasure μ] in
theorem isAmpClose_zero : IsAmpClose μ lam f f' x w 0 := by
  refine ⟨tendsto_const_nhds.congr fun n => ?_, tendsto_const_nhds.congr fun n => by simp⟩
  simp [ampField_zero, ampSignal]

omit [IsProbabilityMeasure μ] in
theorem abs_ampCoeff_le (hB : ∀ k x, |f k x| ≤ B k) {k : ℕ} (hk : k ≤ K) (n : ℕ) :
    ampCoeff lam f f' x w k n ∈ Metric.closedBall 0 (∑ i ∈ range K, (B i : ℝ)) := by
  have h0 : (0 : ℝ) ≤ ∑ i ∈ range K, (B i : ℝ) := sum_nonneg fun _ _ => NNReal.coe_nonneg _
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg h0]
  intro j
  rw [Real.norm_eq_abs, ampCoeff]
  split_ifs with hj
  · have hle : (B (k - 1) : ℝ) ≤ ∑ i ∈ range K, (B i : ℝ) :=
      single_le_sum (f := fun i => (B i : ℝ)) (fun _ _ => NNReal.coe_nonneg _)
        (mem_range.2 (by omega))
    refine le_trans ?_ hle
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine div_le_of_le_mul₀ (Real.sqrt_nonneg _) (NNReal.coe_nonneg _) ?_
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans
      ((norm_ampDrive_le (hB _) _).trans_eq (by rw [Fintype.card_fin, mul_comm])))
    rw [ampQuery_def]
    exact norm_gramSchmidtNormed_le _
  · simpa using h0

omit [IsProbabilityMeasure μ] in
/-- The averages needed in one step, computed from closeness at the current step. -/
theorem tendsto_of_isAmpClose (ht : IsAmpTypical μ lam R f f' B x w)
    (hB : ∀ k x, |f k x| ≤ B k) {k : ℕ} (hk : k < K) (hc : IsAmpClose μ lam f f' x w k)
    {wt : ℝ × (Fin K → ℝ) → ℝ} {Ψ : ℝ × ℝ → ℝ}
    (hwt : wt = (fun _ => 1) ∨ wt = Prod.fst ∨ ∃ j, wt = fun y => y.2 j)
    (hΨ : Ψ = (fun p => f k p.1) ∨ Ψ = (fun p => f k p.1 ^ 2) ∨ Ψ = fun p => f' k p.1)
    {Lc : ℝ≥0} (hLc : ∀ v, LipschitzWith Lc fun t => Ψ (t, v)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (∑ i : Fin n, wt (x i) *
        Ψ (ampField lam f f' (answerAction (w n)) (ampSignal x n) k i, (x i).1)) -
      ∫ y, wt y * Ψ ((ampStateEvolution μ lam f k).1 * y.1 +
          ∑ j, ampCoeff lam f f' x w k n j * y.2 j, y.1)
        ∂μ.prod (Measure.pi fun _ : Fin K => gaussianReal 0 1)) atTop (𝓝 0) := by
  have hbound : ∃ C, ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * ∑ i : Fin n, wt (x i) ^ 2 ≤ C := by
    have hconst (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, wt (x i) ^ 2 ≤ C) :
        ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * ∑ i : Fin n, wt (x i) ^ 2 ≤ C := by
      refine Eventually.of_forall fun n => ?_
      refine (mul_le_mul_of_nonneg_left (sum_le_card_nsmul (univ : Finset (Fin n)) (fun i => wt
          (x i) ^ 2)
          C fun i _ => h i)
        (by positivity)).trans ?_
      rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_of_le_one_left hC (inv_mul_le_one (a := (n : ℝ)))
    rcases hwt with rfl | rfl | ⟨j, rfl⟩
    · exact ⟨1, hconst 1 zero_le_one fun i => by simp⟩
    · exact ⟨R ^ 2, hconst _ (sq_nonneg R) fun i =>
        sq_le_sq' (abs_le.1 (ht.signal i)).1 (abs_le.1 (ht.signal i)).2⟩
    · exact ht.noise j
  obtain ⟨C, hC⟩ := hbound
  exact tendsto_average_sub (ι := Unit) (h := fun _ n i =>
      ampField lam f f' (answerAction (w n)) (ampSignal x n) k i)
    (Ψ := fun p => Ψ (p.1 (), p.2))
    (fun v => LipschitzWith.of_dist_le_mul fun t t' => ((hLc v).dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist t t' ()) Lc.coe_nonneg))
    (c := fun _ => (ampStateEvolution μ lam f k).1)
    (θ := fun n _ => ampCoeff lam f f' x w k n) (fun _ => hc.1) hC
    (ht.average k hk.le wt Ψ hwt hΨ hk _ fun n => abs_ampCoeff_le hB hk.le n)

omit [IsProbabilityMeasure μ] in
/-- Weighted averages with a weight depending on the signal converge to their state evolution
values. -/
theorem tendsto_signal_average (ht : IsAmpTypical μ lam R f f' B x w)
    (hB : ∀ k x, |f k x| ≤ B k) {k : ℕ} (hk : k < K) (hc : IsAmpClose μ lam f f' x w k)
    {a : ℝ → ℝ} (ha : a = (fun _ => 1) ∨ a = id) (hai : Integrable a μ)
    {Ψ : ℝ × ℝ → ℝ}
    (hΨ : Ψ = (fun p => f k p.1) ∨ Ψ = (fun p => f k p.1 ^ 2) ∨ Ψ = fun p => f' k p.1)
    (hΨm : Measurable Ψ) {Lc : ℝ≥0} (hLc : ∀ v, LipschitzWith Lc fun t => Ψ (t, v))
    {C : ℝ} (hC : ∀ p, |Ψ p| ≤ C) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, a (x i).1 *
        Ψ (ampField lam f f' (answerAction (w n)) (ampSignal x n) k i, (x i).1)) atTop
      (𝓝 (∫ p, a p.1 * Ψ ((ampStateEvolution μ lam f k).1 * p.1 +
        (ampStateEvolution μ lam f k).2 * p.2, p.1) ∂μ.prod (gaussianReal 0 1))) := by
  set c := (ampStateEvolution μ lam f k).1
  have ham : Measurable a := by
    rcases ha with rfl | rfl <;> fun_prop
  have hwt : (fun y : ℝ × (Fin K → ℝ) => a y.1) = (fun _ => 1) ∨
      (fun y : ℝ × (Fin K → ℝ) => a y.1) = Prod.fst ∨
      ∃ j : Fin K, (fun y : ℝ × (Fin K → ℝ) => a y.1) = fun y => y.2 j := by
    rcases ha with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have h := tendsto_of_isAmpClose ht hB hk hc hwt hΨ hLc
  have hcont := continuous_integral_mul_comp_const_mul_prod_gaussianReal (μ := μ) hai ham hΨm
    (fun v => (hLc v).continuous) hC c
  have h2 := (hcont.tendsto _).comp hc.2
  have h3 := h.add h2
  rw [zero_add] at h3
  refine h3.congr fun n => ?_
  have h4 := integral_prod_pi_gaussianReal_comp_sum_mul (μ := μ) (ampCoeff lam f f' x w k n)
    (F := fun p => a p.1 * Ψ (c * p.1 + p.2, p.1))
    ((ham.comp measurable_fst).mul (hΨm.comp (by fun_prop)))
  simp only [Function.comp_apply]
  rw [← h4]
  exact sub_add_cancel _ _

/-- The error in the Onsager coefficient along the query `j` vanishes. -/
theorem tendsto_onsager (ht : IsAmpTypical μ lam R f f' B x w)
    (hB : ∀ k x, |f k x| ≤ B k) (hf : ∀ k x, HasDerivAt (f k) (f' k x) x)
    (hL : ∀ k x, |f' k x| ≤ L k) (hM : ∀ k, LipschitzWith (M k) (f' k)) {k : ℕ} (hk : k < K)
    (hc : IsAmpClose μ lam f f' x w k) (j : Fin K) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, (x i).2 j *
          f k (ampField lam f f' (answerAction (w n)) (ampSignal x n) k i) -
        ((n : ℝ)⁻¹ * ∑ i, f' k (ampField lam f f' (answerAction (w n)) (ampSignal x n) k i)) *
          ampCoeff lam f f' x w k n j) atTop (𝓝 0) := by
  set c := (ampStateEvolution μ lam f k).1
  have hf'm : Measurable (f' k) := (hM k).continuous.measurable
  have hfm : Measurable (f k) :=
    (show Differentiable ℝ (f k) from fun x => (hf k x).differentiableAt).continuous.measurable
  have hLip : LipschitzWith (L k) (f k) :=
    lipschitzWith_of_nnNorm_deriv_le (fun x => (hf k x).differentiableAt) fun x => by
      rw [(hf k x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
      exact hL k x
  have h1 := tendsto_of_isAmpClose ht hB hk hc (wt := fun y => y.2 j) (Ψ := fun p => f k p.1)
    (Or.inr (Or.inr ⟨j, rfl⟩)) (Or.inl rfl) fun _ => hLip
  have h2 := tendsto_signal_average ht hB hk hc (a := fun _ => 1) (Or.inl rfl)
    (integrable_const 1) (Ψ := fun p => f' k p.1) (Or.inr (Or.inr rfl))
    (hf'm.comp measurable_fst) (fun _ => hM k) fun p => hL k p.1
  have hcont := continuous_integral_mul_comp_const_mul_prod_gaussianReal (μ := μ) (h := fun _ =>
      1) (integrable_const 1)
    measurable_const (Ψ := fun p => f' k p.1) (hf'm.comp measurable_fst)
    (fun _ => (hM k).continuous) (fun p => hL k p.1) c
  have h3 := (hcont.tendsto _).comp hc.2
  have h4 := h3.sub h2
  rw [sub_self] at h4
  have h5 : Tendsto (fun n => ampCoeff lam f f' x w k n j *
      (∫ p, 1 * f' k (c * p.1 + √(∑ i, ampCoeff lam f f' x w k n i ^ 2) * p.2)
          ∂μ.prod (gaussianReal 0 1) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, 1 *
          f' k (ampField lam f f' (answerAction (w n)) (ampSignal x n) k i))) atTop (𝓝 0) := by
    refine isBoundedUnder_le_mul_tendsto_zero (isBoundedUnder_of
      ⟨∑ i ∈ range K, (B i : ℝ), fun n => ?_⟩) h4
    exact (norm_le_pi_norm _ j).trans
      (mem_closedBall_zero_iff.1 (abs_ampCoeff_le hB hk.le n))
  have h6 := h1.add h5
  rw [add_zero] at h6
  refine h6.congr fun n => ?_
  have h7 := integral_prod_pi_gaussianReal_mul_comp_sum_mul (μ := μ) (ampCoeff lam f f' x w k n) j
    (Ψ := fun p => f k p.1) (Ψ' := fun p => f' k p.1) (hfm.comp measurable_fst)
    (hf'm.comp measurable_fst) c (fun t _ => hf k t) (fun p => hB k p.1) fun p => hL k p.1
  rw [h7]
  simp only [one_mul]
  ring

/-- A bounded-derivative denoiser is Lipschitz, and so is its square. -/
theorem lipschitzWith_denoiser (hB : ∀ k x, |f k x| ≤ B k)
    (hf : ∀ k x, HasDerivAt (f k) (f' k x) x) (hL : ∀ k x, |f' k x| ≤ L k) (k : ℕ) :
    LipschitzWith (L k) (f k) ∧ LipschitzWith (2 * B k * L k) fun t => f k t ^ 2 := by
  have h : LipschitzWith (L k) (f k) :=
    lipschitzWith_of_nnNorm_deriv_le (fun x => (hf k x).differentiableAt) fun x => by
      rw [(hf k x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
      exact hL k x
  refine ⟨h, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have h1 := h.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq] at h1
  rw [Real.dist_eq, Real.dist_eq, sq_sub_sq, abs_mul]
  push_cast
  have h2 : |f k x + f k y| ≤ 2 * (B k : ℝ) := by
    rw [two_mul]
    exact (abs_add_le _ _).trans (add_le_add (hB k x) (hB k y))
  exact (mul_le_mul h2 h1 (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- The inner product of two coefficient vectors is the empirical correlation of the two
denoised iterates, by Parseval's identity. -/
theorem ampCoeff_dotProduct_succ {s t : ℕ} (hs : s < K) (ht : t < K) (n : ℕ) :
    ampCoeff lam f f' x w (s + 1) n ⬝ᵥ ampCoeff lam f f' x w (t + 1) n =
      (n : ℝ)⁻¹ * ∑ i : Fin n, f s (ampField lam f f' (answerAction (w n)) (ampSignal x n) s i) *
        f t (ampField lam f f' (answerAction (w n)) (ampSignal x n) t i) := by
  wlog hst : s ≤ t generalizing s t
  · rw [dotProduct_comm, this ht hs (le_of_not_ge hst)]
    exact congrArg _ (sum_congr rfl fun i _ => mul_comm _ _)
  set m := fun j => ampDrive f j (ampField lam f f' (answerAction (w n)) (ampSignal x n) j) with hm
  set q := ampQuery lam f f' (ampSignal x n) (w n) with hq
  have h1 (j : Fin K) : ampCoeff lam f f' x w (s + 1) n j * ampCoeff lam f f' x w (t + 1) n j =
      if (j : ℕ) < s + 1 then ⟪q j, m s⟫ * ⟪q j, m t⟫ / n else 0 := by
    simp only [ampCoeff_def, Nat.add_sub_cancel, ← hq, hm]
    split_ifs with h h'
    · rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    · omega
    all_goals simp
  have hP := sum_inner_gramSchmidtNormed_mul_inner (f := m) s.lt_succ_self t
  rw [← ampQuery_def, ← hq] at hP
  have h2 : (range K).filter (· < s + 1) = range (s + 1) := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [dotProduct, sum_congr rfl fun j _ => h1 j, Fin.sum_univ_eq_sum_range fun j =>
    if j < s + 1 then ⟪q j, m s⟫ * ⟪q j, m t⟫ / n else 0, ← sum_filter, h2, ← sum_div, hP,
    inv_mul_eq_div]
  simp [PiLp.inner_apply, hm, ampDrive_apply, mul_comm]

/-- One step of the induction: the squared size of the noise coefficients converges. -/
theorem tendsto_ampCoeff_norm (ht : IsAmpTypical μ lam R f f' B x w)
    (hB : ∀ k x, |f k x| ≤ B k) (hf : ∀ k x, HasDerivAt (f k) (f' k x) x)
    (hL : ∀ k x, |f' k x| ≤ L k) {k : ℕ} (hk : k < K) (hc : IsAmpClose μ lam f f' x w k) :
    Tendsto (fun n => √(∑ j, ampCoeff lam f f' x w (k + 1) n j ^ 2)) atTop
      (𝓝 (ampStateEvolution μ lam f (k + 1)).2) := by
  have hfm : Measurable (f k) := (lipschitzWith_denoiser hB hf hL k).1.continuous.measurable
  have h := tendsto_signal_average ht hB hk hc (a := fun _ => 1) (Or.inl rfl)
    (integrable_const 1) (Ψ := fun p => f k p.1 ^ 2) (Or.inr (Or.inl rfl))
    ((hfm.comp measurable_fst).pow_const 2) (fun _ => (lipschitzWith_denoiser hB hf hL k).2)
    (C := (B k : ℝ) ^ 2) fun p => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB k _) 2
  simp only [one_mul] at h
  rw [ampStateEvolution_succ]
  refine h.sqrt.congr fun n => congrArg _ ?_
  simp only [sq]
  exact (ampCoeff_dotProduct_succ hk hk n).symm

omit [IsProbabilityMeasure μ] in
/-- The distance of the next iterate to its Gaussian approximation, at a fixed size. -/
theorem sqrt_mean_sq_ampField_succ_le (ht : IsAmpTypical μ lam R f f' B x w)
    (hB : ∀ k x, |f k x| ≤ B k) {k : ℕ} (hk : k < K) {n : ℕ} (hn : 0 < n) (a : ℝ) :
    let h := ampField lam f f' (answerAction (w n)) (ampSignal x n)
    let q := ampQuery lam f f' (ampSignal x n) (w n)
    √((n : ℝ)⁻¹ * ∑ i : Fin n, (h (k + 1) i -
        (a * (x i).1 + ∑ j, ampCoeff lam f f' x w (k + 1) n j * (x i).2 j)) ^ 2) ≤
      |√lam * ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i).1 * f k (h k i)) - a| * R +
      ((∑ i ∈ range k, |⟪zeroExt (ampNoise x n) i, ampDrive f k (h k)⟫ / n -
          ((n : ℝ)⁻¹ * ∑ a, f' k (h k a)) * (⟪q i, ampDrive f (k - 1) (h (k - 1))⟫ / √n)|) +
        2 * B k * ∑ j ∈ range (k + 1), ∑ l ∈ range (j + 1),
          |⟪q l, zeroExt (ampNoise x n) j⟫ / √n|) := by
  intro h q
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  have hzg (j : ℕ) (hj : j < K) : zeroExt (ampNoise x n) j = ampNoise x n ⟨j, hj⟩ :=
    zeroExt_apply (ampNoise x n) ⟨j, hj⟩
  have hdet := norm_ampField_succ_sub_div_le (lam := lam) (f := f) (f' := f') (w := w n)
    (g := zeroExt (ampNoise x n)) (v := ampSignal x n) (k := k) (hB k) (fun j hj h0 => by
      have hjK : j < K := hj.trans_lt hk
      rw [hzg j hjK]
      exact ht.recursion n ⟨j, hjK⟩ h0)
  simp only [Fintype.card_fin] at hdet
  set m := ampDrive f k (h k) with hm
  set c := √lam / n * ⟪ampSignal x n, m⟫ with hc
  set S := ∑ j ∈ range (k + 1), (⟪q j, m⟫ / √n) • zeroExt (ampNoise x n) j with hS
  have hc' : √lam * ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i).1 * f k (h k i)) = c := by
    have hin : ⟪ampSignal x n, m⟫ = ∑ i : Fin n, (x i).1 * f k (h k i) := by
      simp [PiLp.inner_apply, hm, ampDrive_apply, ampSignal, mul_comm]
    rw [hc, hin]
    ring
  have hSi (i : Fin n) : ∑ j, ampCoeff lam f f' x w (k + 1) n j * (x i).2 j = S i :=
    sum_ampCoeff_succ_mul hk i
  have hv : ‖ampSignal x n‖ / √n ≤ R := norm_ampSignal_div_le ht.signal hn
  have heq : ∑ i : Fin n, (h (k + 1) i -
      (a * (x i).1 + ∑ j, ampCoeff lam f f' x w (k + 1) n j * (x i).2 j)) ^ 2 =
      ∑ i, (h (k + 1) - (a • ampSignal x n + S)) i ^ 2 :=
    sum_congr rfl fun i _ => by rw [hSi]; rfl
  rw [heq, sqrt_inv_mul_sum_sq_eq_norm_div, hc']
  have htri : ‖h (k + 1) - (a • ampSignal x n + S)‖ ≤
      ‖h (k + 1) - (c • ampSignal x n + S)‖ + |c - a| * ‖ampSignal x n‖ := by
    rw [← Real.norm_eq_abs, ← norm_smul]
    refine le_trans (le_of_eq (congrArg _ ?_)) (norm_add_le _ _)
    module
  refine (div_le_div_of_nonneg_right htri (Real.sqrt_nonneg _)).trans ?_
  rw [add_div, add_comm, mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hv (abs_nonneg _)) hdet

/-- One step of the induction: the next iterate is close to its Gaussian approximation. -/
theorem tendsto_ampField_succ (ht : IsAmpTypical μ lam R f f' B x w)
    (hR : ∀ᵐ v ∂μ, |v| ≤ R)
    (hB : ∀ k x, |f k x| ≤ B k) (hf : ∀ k x, HasDerivAt (f k) (f' k x) x)
    (hL : ∀ k x, |f' k x| ≤ L k) (hM : ∀ k, LipschitzWith (M k) (f' k)) {k : ℕ} (hk : k < K)
    (hc : IsAmpClose μ lam f f' x w k) :
    Tendsto (fun n : ℕ => √((n : ℝ)⁻¹ * ∑ i : Fin n,
      (ampField lam f f' (answerAction (w n)) (ampSignal x n) (k + 1) i -
        ((ampStateEvolution μ lam f (k + 1)).1 * (x i).1 +
          ∑ j, ampCoeff lam f f' x w (k + 1) n j * (x i).2 j)) ^ 2)) atTop (𝓝 0) := by
  have hfm : Measurable (f k) := (lipschitzWith_denoiser hB hf hL k).1.continuous.measurable
  have hid : Integrable (id : ℝ → ℝ) μ :=
    Integrable.of_bound aestronglyMeasurable_id R (hR.mono fun v hv => by simpa using hv)
  have hsig := tendsto_signal_average ht hB hk hc (a := id) (Or.inr rfl) hid
    (Ψ := fun p => f k p.1) (Or.inl rfl) (hfm.comp measurable_fst)
    (fun _ => (lipschitzWith_denoiser hB hf hL k).1) fun p => hB k p.1
  have hμ : (ampStateEvolution μ lam f (k + 1)).1 = √lam *
      ∫ p, id p.1 * f k ((ampStateEvolution μ lam f k).1 * p.1 +
        (ampStateEvolution μ lam f k).2 * p.2) ∂μ.prod (gaussianReal 0 1) := by
    rw [ampStateEvolution_succ]
    rfl
  have h1 := (((hsig.const_mul √lam).sub_const (ampStateEvolution μ lam f (k +
          1)).1).abs.mul_const R)
  rw [← hμ, sub_self, abs_zero, zero_mul] at h1
  have h2 := tendsto_finsetSum (range k) fun i (hi : i ∈ range k) => by
    have hiK : i < K := (mem_range.1 hi).trans hk
    refine (tendsto_onsager ht hB hf hL hM hk hc ⟨i, hiK⟩).abs.congr' (f₂ := fun n : ℕ =>
      |⟪zeroExt (ampNoise x n) i, ampDrive f k
          (ampField lam f f' (answerAction (w n)) (ampSignal x n) k)⟫ / n -
        ((n : ℝ)⁻¹ * ∑ a, f' k (ampField lam f f' (answerAction (w n)) (ampSignal x n) k a)) *
          (⟪ampQuery lam f f' (ampSignal x n) (w n) i, ampDrive f (k - 1)
            (ampField lam f f' (answerAction (w n)) (ampSignal x n) (k - 1))⟫ / √n)|)
      (Eventually.of_forall fun n => ?_)
    beta_reduce
    rw [show zeroExt (ampNoise x n) i = ampNoise x n ⟨i, hiK⟩ from
      zeroExt_apply (ampNoise x n) ⟨i, hiK⟩, ampCoeff, ite_eq_left (mem_range.1 hi)]
    have hin (y : EuclideanSpace ℝ (Fin n)) : ⟪ampNoise x n ⟨i, hiK⟩, ampDrive f k y⟫ =
        ∑ a : Fin n, (x a).2 ⟨i, hiK⟩ * f k (y a) := by
      simp [PiLp.inner_apply, ampDrive_apply, ampNoise, mul_comm]
    rw [hin, inv_mul_eq_div]
  have h3 := tendsto_finsetSum (range (k + 1)) fun j (hj : j ∈ range (k + 1)) =>
    tendsto_finsetSum (range (j + 1)) fun l (hl : l ∈ range (j + 1)) => by
      have hjK : j < K := by have := mem_range.1 hj; omega
      refine ((ht.overlap ⟨j, hjK⟩ l (Nat.lt_succ_iff.1 (mem_range.1 hl))).abs).congr
        (f₂ := fun n : ℕ => |⟪ampQuery lam f f' (ampSignal x n) (w n) l,
          zeroExt (ampNoise x n) j⟫ / √n|) fun n => ?_
      rw [show zeroExt (ampNoise x n) j = ampNoise x n ⟨j, hjK⟩ from
        zeroExt_apply (ampNoise x n) ⟨j, hjK⟩]
  have h4 := h1.add (h2.add (h3.const_mul (2 * (B k : ℝ))))
  simp only [abs_zero, sum_const_zero, mul_zero, add_zero] at h4
  refine squeeze_zero' (Eventually.of_forall fun n => Real.sqrt_nonneg _) ?_ h4
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact sqrt_mean_sq_ampField_succ_le ht hB hk hn _

/-- State evolution along a typical realisation. -/
theorem isAmpClose_of_isAmpTypical (ht : IsAmpTypical μ lam R f f' B x w)
    (hR : ∀ᵐ v ∂μ, |v| ≤ R)
    (hB : ∀ k x, |f k x| ≤ B k) (hf : ∀ k x, HasDerivAt (f k) (f' k x) x)
    (hL : ∀ k x, |f' k x| ≤ L k) (hM : ∀ k, LipschitzWith (M k) (f' k)) :
    ∀ k ≤ K, IsAmpClose μ lam f f' x w k := by
  intro k
  induction k with
  | zero => exact fun _ => isAmpClose_zero
  | succ k ih =>
    intro hk
    have hk' : k < K := hk
    have hc := ih hk'.le
    exact ⟨tendsto_ampField_succ ht hR hB hf hL hM hk' hc,
      tendsto_ampCoeff_norm ht hB hf hL hk' hc⟩

omit [IsProbabilityMeasure μ] in
/-- The product of two denoisers is a Lipschitz function of the pair of their arguments. -/
theorem lipschitzWith_denoiser_mul (hB : ∀ k x, |f k x| ≤ B k)
    (hf : ∀ k x, HasDerivAt (f k) (f' k x) x) (hL : ∀ k x, |f' k x| ≤ L k) (s t : ℕ) :
    LipschitzWith (B t * L s + B s * L t) fun p : Fin 2 → ℝ => f s (p 0) * f t (p 1) := by
  refine LipschitzWith.of_dist_le_mul fun p p' => ?_
  have h (k : ℕ) (a : Fin 2) : |f k (p a) - f k (p' a)| ≤ L k * dist p p' := by
    rw [← Real.dist_eq]
    exact (((lipschitzWith_denoiser hB hf hL k).1.dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist p p' a) (L k).coe_nonneg))
  rw [Real.dist_eq, show f s (p 0) * f t (p 1) - f s (p' 0) * f t (p' 1) =
    (f s (p 0) - f s (p' 0)) * f t (p 1) + f s (p' 0) * (f t (p 1) - f t (p' 1)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul (h s 0) (hB t _) (abs_nonneg _) (by positivity))
    (mul_le_mul (hB s _) (h t 1) (abs_nonneg _) (B s).coe_nonneg)).trans_eq ?_
  push_cast
  ring

/-- **The joint limit at several times**: if the iterates at the times `τ a` are close to their
Gaussian approximations and the Gram matrix of the coefficients tends to `S`, then the empirical
average of a function of these iterates and the signal tends to its expectation under
`μ_{τ a} V + Z_a` with `Z ~ 𝒩(0, S)`. -/
theorem tendsto_joint_average {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : ι → ℕ)
    (hτ : ∀ a, τ a ≤ K) (hB : ∀ k x, |f k x| ≤ B k)
    (hc : ∀ a, IsAmpClose μ lam f f' x w (τ a)) {S : Matrix ι ι ℝ}
    (hS : Tendsto (fun n => Matrix.of fun a b =>
      ampCoeff lam f f' x w (τ a) n ⬝ᵥ ampCoeff lam f f' x w (τ b) n) atTop (𝓝 S))
    {ψ : (ι → ℝ) × ℝ → ℝ} (hψm : Measurable ψ) {C : ℝ} (hψC : ∀ p, |ψ p| ≤ C) {Lψ : ℝ≥0}
    (hψL : ∀ v, LipschitzWith Lψ fun t => ψ (t, v))
    (hu : ∀ r : ℕ → ι → Fin K → ℝ, (∀ n, r n ∈ Metric.closedBall 0 (∑ i ∈ range K, (B i : ℝ))) →
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (∑ i ∈ range n, 1 * ψ (fun a =>
          (ampStateEvolution μ lam f (τ a)).1 * (x i).1 + ∑ j, r n a j * (x i).2 j, (x i).1)) -
        ∫ y, 1 * ψ (fun a => (ampStateEvolution μ lam f (τ a)).1 * y.1 + ∑ j, r n a j * y.2 j,
          y.1) ∂μ.prod (Measure.pi fun _ : Fin K => gaussianReal 0 1)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n,
        ψ (fun a => ampField lam f f' (answerAction (w n)) (ampSignal x n) (τ a) i, (x i).1))
      atTop (𝓝 (∫ q, ψ (fun a => (ampStateEvolution μ lam f (τ a)).1 * q.1 + q.2 a, q.1)
        ∂μ.prod (multivariateGaussian 0 S))) := by
  set c := fun a => (ampStateEvolution μ lam f (τ a)).1 with hcdef
  set θ := fun (n : ℕ) (a : ι) => ampCoeff lam f f' x w (τ a) n with hθdef
  have hθ (n) : θ n ∈ Metric.closedBall 0 (∑ i ∈ range K, (B i : ℝ)) := by
    have h0 : (0 : ℝ) ≤ ∑ i ∈ range K, (B i : ℝ) := sum_nonneg fun _ _ => NNReal.coe_nonneg _
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg h0]
    exact fun a => mem_closedBall_zero_iff.1 (abs_ampCoeff_le hB (hτ a) n)
  have hbound : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * ∑ _i : Fin n, (1 : ℝ) ^ 2 ≤ 1 :=
    Eventually.of_forall fun n => by simp [inv_mul_le_one]
  have h1 := tendsto_average_sub (wt := fun _ => 1) (h := fun a n i =>
      ampField lam f f' (answerAction (w n)) (ampSignal x n) (τ a) i) hψL (c := c) (θ := θ)
    (fun a => (hc a).1) hbound (hu θ hθ)
  have h2 := tendsto_integral_prod_pi_gaussianReal_comp_sum_mul (μ := μ) (K := fun _ : ℕ => Fin K)
    (a := θ) (isClosed_setOfPred_posSemidef.mem_of_tendsto hS
      (Eventually.of_forall fun n => by
        have h := Matrix.posSemidef_self_mul_conjTranspose (Matrix.of (θ n))
        rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
        exact h)) hS hψm hψC (fun v => (hψL v).continuous) c
  have h3 := h1.add h2
  rw [zero_add] at h3
  simp only [one_mul] at h3
  exact h3.congr fun n => sub_add_cancel _ _

/-- **The covariances of the coefficient vectors converge** to the state evolution covariances,
given the uniform law of large numbers for the products of two denoisers. -/
theorem tendsto_ampCoeff_dotProduct (hB : ∀ k x, |f k x| ≤ B k)
    (hf : ∀ k x, HasDerivAt (f k) (f' k x) x) (hL : ∀ k x, |f' k x| ≤ L k)
    (hc : ∀ k ≤ K, IsAmpClose μ lam f f' x w k)
    (hu : ∀ s < K, ∀ t < K, ∀ r : ℕ → Fin 2 → Fin K → ℝ,
      (∀ n, r n ∈ Metric.closedBall 0 (∑ i ∈ range K, (B i : ℝ))) →
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (∑ i ∈ range n, 1 *
          (f s ((ampStateEvolution μ lam f (![s, t] 0)).1 * (x i).1 + ∑ j, r n 0 j * (x i).2 j) *
            f t ((ampStateEvolution μ lam f (![s, t] 1)).1 * (x i).1 +
              ∑ j, r n 1 j * (x i).2 j))) -
        ∫ y, 1 * (f s ((ampStateEvolution μ lam f (![s, t] 0)).1 * y.1 + ∑ j, r n 0 j * y.2 j) *
            f t ((ampStateEvolution μ lam f (![s, t] 1)).1 * y.1 + ∑ j, r n 1 j * y.2 j))
          ∂μ.prod (Measure.pi fun _ : Fin K => gaussianReal 0 1)) atTop (𝓝 0))
    (s t : ℕ) (hs : s ≤ K) (ht : t ≤ K) :
    Tendsto (fun n => ampCoeff lam f f' x w s n ⬝ᵥ ampCoeff lam f f' x w t n) atTop
      (𝓝 (ampCovariance μ lam f s t)) := by
  have hself (k : ℕ) (hk : k ≤ K) : Tendsto (fun n =>
      ampCoeff lam f f' x w k n ⬝ᵥ ampCoeff lam f f' x w k n) atTop
      (𝓝 ((ampStateEvolution μ lam f k).2 ^ 2)) :=
    ((hc k hk).2.pow 2).congr fun n => by
      rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
      simp only [dotProduct, sq]
  induction s generalizing t with
  | zero => simp
  | succ s ih =>
    cases t with
    | zero => simp
    | succ t =>
      have hsK : s < K := hs
      have htK : t < K := ht
      have hst := ih t hsK.le htK.le
      have hG : Tendsto (fun n => Matrix.of fun a b : Fin 2 =>
          ampCoeff lam f f' x w (![s, t] a) n ⬝ᵥ ampCoeff lam f f' x w (![s, t] b) n) atTop
          (𝓝 !![(ampStateEvolution μ lam f s).2 ^ 2, ampCovariance μ lam f s t;
            ampCovariance μ lam f s t, (ampStateEvolution μ lam f t).2 ^ 2]) := by
        refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
        fin_cases a <;> fin_cases b
        exacts [hself s hsK.le, hst, hst.congr fun n => dotProduct_comm _ _, hself t htK.le]
      have hfm (k) : Measurable (f k) :=
        (lipschitzWith_denoiser hB hf hL k).1.continuous.measurable
      have h := tendsto_joint_average (μ := μ) ![s, t]
        (fun a => by fin_cases a; exacts [hsK.le, htK.le]) hB
        (fun a => by fin_cases a; exacts [hc s hsK.le, hc t htK.le]) hG
        (ψ := fun p => f s (p.1 0) * f t (p.1 1)) (by fun_prop) (C := B s * B t)
        (fun p => by
          rw [abs_mul]
          exact mul_le_mul (hB s _) (hB t _) (abs_nonneg _) (B s).coe_nonneg)
        (fun _ => lipschitzWith_denoiser_mul hB hf hL s t) (hu s hsK t htK)
      rw [ampCovariance_succ_succ]
      exact h.congr fun n => (ampCoeff_dotProduct_succ hsK htK n).symm

end Induction

end Path

end ProbabilityTheory

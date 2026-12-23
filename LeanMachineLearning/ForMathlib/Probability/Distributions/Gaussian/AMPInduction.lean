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

The state evolution recursion of approximate message passing for the spiked Gaussian matrix with
side information: each coordinate carries `s : S`, its signal entry is `σ s` and its denoiser is
`f k s`. The signal strength and the denoisers may depend on the size `n`, as long as they converge
(uniformly in `s` and the argument). The deterministic induction shows that along a typical
realisation of the Gaussian representation each iterate is close to its Gaussian approximation
`μ_k σ(s) + τ_k Z`, and that the coefficient vectors have the state evolution covariances.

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

section StateEvolution

variable {S : Type*} [MeasurableSpace S] (ν : Measure S) (σ : S → ℝ) (lam : ℝ)
  (f : ℕ → S → ℝ → ℝ)

/-- The state evolution recursion: the pair `(μ_k, τ_k)` such that the `k`-th iterate behaves like
`μ_k σ(s) + τ_k Z`, where `s ~ ν` is the side information of a coordinate, `σ s` its signal entry
and `Z` a standard Gaussian. -/
def ampStateEvolution : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | k + 1 =>
    let c := ampStateEvolution k
    (√lam * ∫ p, σ p.1 * f k p.1 (c.1 * σ p.1 + c.2 * p.2) ∂(ν.prod (gaussianReal 0 1)),
      √(∫ p, f k p.1 (c.1 * σ p.1 + c.2 * p.2) ^ 2 ∂(ν.prod (gaussianReal 0 1))))

@[simp]
theorem ampStateEvolution_zero : ampStateEvolution ν σ lam f 0 = (1, 0) := (rfl)

/-- The recursion for the state evolution. -/
theorem ampStateEvolution_succ (k : ℕ) :
    ampStateEvolution ν σ lam f (k + 1) =
      (√lam * ∫ p, σ p.1 * f k p.1 ((ampStateEvolution ν σ lam f k).1 * σ p.1 +
          (ampStateEvolution ν σ lam f k).2 * p.2) ∂(ν.prod (gaussianReal 0 1)),
        √(∫ p, f k p.1 ((ampStateEvolution ν σ lam f k).1 * σ p.1 +
          (ampStateEvolution ν σ lam f k).2 * p.2) ^ 2 ∂(ν.prod (gaussianReal 0 1)))) := (rfl)

/-- The covariance of the Gaussian parts of the iterates at two times: the iterates at the times
`s` and `t` behave jointly like `μ_s σ + Z_s` and `μ_t σ + Z_t` with `E Z_s Z_t` equal to this
number. -/
def ampCovariance : ℕ → ℕ → ℝ
  | s + 1, t + 1 =>
    ∫ q, f s q.1 ((ampStateEvolution ν σ lam f s).1 * σ q.1 + q.2 0) *
        f t q.1 ((ampStateEvolution ν σ lam f t).1 * σ q.1 + q.2 1)
      ∂ν.prod (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
        !![(ampStateEvolution ν σ lam f s).2 ^ 2, ampCovariance s t;
          ampCovariance s t, (ampStateEvolution ν σ lam f t).2 ^ 2])
  | _, _ => 0

@[simp]
theorem ampCovariance_zero_left (t : ℕ) : ampCovariance ν σ lam f 0 t = 0 := by
  cases t <;> rfl

@[simp]
theorem ampCovariance_zero_right (s : ℕ) : ampCovariance ν σ lam f s 0 = 0 := by
  cases s <;> rfl

/-- The recursion for the state evolution covariances. -/
theorem ampCovariance_succ_succ (s t : ℕ) :
    ampCovariance ν σ lam f (s + 1) (t + 1) =
      ∫ q, f s q.1 ((ampStateEvolution ν σ lam f s).1 * σ q.1 + q.2 0) *
          f t q.1 ((ampStateEvolution ν σ lam f t).1 * σ q.1 + q.2 1)
        ∂ν.prod (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
          !![(ampStateEvolution ν σ lam f s).2 ^ 2, ampCovariance ν σ lam f s t;
            ampCovariance ν σ lam f s t, (ampStateEvolution ν σ lam f t).2 ^ 2]) := (rfl)

/-- The variance of state evolution is the covariance of a time with itself. -/
theorem ampCovariance_self {σ : S → ℝ} (hσ : Measurable σ) {f : ℕ → S → ℝ → ℝ}
    (hf : ∀ k, Measurable (Function.uncurry (f k))) (k : ℕ) :
    ampCovariance ν σ lam f k k = (ampStateEvolution ν σ lam f k).2 ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    set τ := (ampStateEvolution ν σ lam f k).2 with hτ
    have hS : !![τ ^ 2, τ ^ 2; τ ^ 2, τ ^ 2] = Matrix.of fun _ _ : Fin 2 => τ ^ 2 := by
      ext a b
      fin_cases a <;> fin_cases b <;> rfl
    have hm : Measurable fun z : ℝ => (WithLp.toLp 2 fun _ : Fin 2 => τ * z) :=
      (PiLp.continuous_toLp 2 _).measurable.comp (by fun_prop)
    have h := (Measure.map_prod_map ν (gaussianReal 0 1) measurable_id hm)
    rw [Measure.map_id] at h
    have hF : Measurable fun q : S × EuclideanSpace ℝ (Fin 2) =>
        f k q.1 ((ampStateEvolution ν σ lam f k).1 * σ q.1 + q.2 0) *
          f k q.1 ((ampStateEvolution ν σ lam f k).1 * σ q.1 + q.2 1) := by
      have h (a : Fin 2) : Measurable fun q : S × EuclideanSpace ℝ (Fin 2) =>
          f k q.1 ((ampStateEvolution ν σ lam f k).1 * σ q.1 + q.2 a) :=
        (hf k).comp (measurable_fst.prodMk (by fun_prop :
          Measurable fun q : S × EuclideanSpace ℝ (Fin 2) =>
            (ampStateEvolution ν σ lam f k).1 * σ q.1 + q.2 a))
      exact (h 0).mul (h 1)
    rw [ampCovariance_succ_succ, ih, ← hτ, hS, multivariateGaussian_const_sq, h,
      integral_map (measurable_id.prodMap hm).aemeasurable hF.aestronglyMeasurable,
      ampStateEvolution_succ, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    simp [sq, ← hτ]

end StateEvolution

/-- A bounded-derivative denoiser is Lipschitz, and so is its square. -/
theorem lipschitzWith_denoiser {B L : ℕ → ℝ≥0} {f f' : ℕ → ℝ → ℝ} (hB : ∀ k x, |f k x| ≤ B k)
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

/-! ### Averages that only move by a uniformly small amount -/

/-- An average of terms bounded by `c ≥ 0` is at most `c`. -/
theorem inv_card_mul_sum_le {ι : Type*} [Fintype ι] {g : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hg : ∀ i, g i ≤ c) : (Fintype.card ι : ℝ)⁻¹ * ∑ i, g i ≤ c := by
  refine (mul_le_mul_of_nonneg_left (sum_le_card_nsmul univ g c fun i _ => hg i)
    (by positivity)).trans ?_
  rw [card_univ, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_of_le_one_left hc (inv_mul_le_one (a := (Fintype.card ι : ℝ)))

/-- Replacing a function by a uniform limit does not change the limit of averages whose weights
are bounded in mean square. -/
theorem tendsto_average_mul_sub_of_tendstoUniformly {α : Type*} {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] {G : ℕ → α → ℝ} {g : α → ℝ} (h : TendstoUniformly G g atTop)
    {a : ∀ n, ι n → ℝ} {z : ∀ n, ι n → α} {C : ℝ}
    (ha : ∀ᶠ n in atTop, (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, a n i ^ 2 ≤ C) :
    Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, a n i * (G n (z n i) - g (z n i)))
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set δ := ε / (2 + |C|) with hδ
  have hδ0 : 0 < δ := by positivity
  filter_upwards [Metric.tendstoUniformly_iff.1 h δ hδ0, ha] with n hn hC
  set N : ℝ := (Fintype.card (ι n) : ℝ) with hN
  have hN0 : 0 ≤ N⁻¹ := by positivity
  have hb (i : ι n) : |a n i * (G n (z n i) - g (z n i))| ≤ (1 + a n i ^ 2) / 2 * δ := by
    rw [abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
    · nlinarith [sq_nonneg (|a n i| - 1), sq_abs (a n i)]
    · rw [← Real.dist_eq, dist_comm]
      exact (hn _).le
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hN0]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ => hb i)) hN0).trans_lt ?_
  have h1 : N⁻¹ * ∑ _i : ι n, (1 : ℝ) ≤ 1 := inv_card_mul_sum_le zero_le_one fun _ => le_rfl
  have h2 : N⁻¹ * ∑ i, (1 + a n i ^ 2) / 2 * δ =
      (N⁻¹ * ∑ _i : ι n, (1 : ℝ) + N⁻¹ * ∑ i, a n i ^ 2) / 2 * δ := by
    rw [← sum_mul, ← sum_div, sum_add_distrib]
    ring
  rw [h2]
  calc _ ≤ (1 + |C|) / 2 * δ := by
        gcongr
        exact hC.trans (le_abs_self C)
    _ < (2 + |C|) * δ := by
        refine mul_lt_mul_of_pos_right ?_ hδ0
        linarith [abs_nonneg C]
    _ = ε := by rw [hδ]; field_simp

/-! ### The limit along one realisation -/

/-- One realisation of approximate message passing at all sizes: the signal map `σ`, the signal
strengths `lam n`, the denoisers `F n k` and `F' n k` of size `n` and step `k`, the side
information and noises `x n i` of the coordinates, and the answers `w n` of the matrix. -/
structure AmpPath (S : Type*) (ι : ℕ → Type*) (K : ℕ) where
  /-- The signal of a coordinate as a function of its side information. -/
  σ : S → ℝ
  /-- The signal strength at each size. -/
  lam : ℕ → ℝ
  /-- The denoisers. -/
  F : ℕ → ℕ → S → ℝ → ℝ
  /-- The derivatives of the denoisers. -/
  F' : ℕ → ℕ → S → ℝ → ℝ
  /-- The side information and noises of the coordinates. -/
  x : ∀ n, ι n → S × (Fin K → ℝ)
  /-- The answers of the matrix. -/
  w : ∀ n, ℕ → EuclideanSpace ℝ (ι n)

namespace AmpPath

variable {S : Type*} {ι : ℕ → Type*} {K : ℕ} (P : AmpPath S ι K) (n : ℕ)

/-- The signal of size `n`. -/
def signal : EuclideanSpace ℝ (ι n) := WithLp.toLp 2 fun i => P.σ (P.x n i).1

@[simp]
theorem signal_apply (i : ι n) : P.signal n i = P.σ (P.x n i).1 := (rfl)

/-- The noise vector `j` of size `n`. -/
def noise (j : Fin K) : EuclideanSpace ℝ (ι n) := WithLp.toLp 2 fun i => (P.x n i).2 j

@[simp]
theorem noise_apply (j : Fin K) (i : ι n) : P.noise n j i = (P.x n i).2 j := (rfl)

/-- The denoisers of the coordinates at size `n`. -/
def denoiser : ℕ → ι n → ℝ → ℝ := fun k i => P.F n k (P.x n i).1

/-- The derivative terms of the coordinates at size `n`. -/
def denoiser' : ℕ → ι n → ℝ → ℝ := fun k i => P.F' n k (P.x n i).1

theorem denoiser_apply (k : ℕ) (i : ι n) (h : ℝ) : P.denoiser n k i h = P.F n k (P.x n i).1 h :=
  (rfl)

theorem denoiser'_apply (k : ℕ) (i : ι n) (h : ℝ) :
    P.denoiser' n k i h = P.F' n k (P.x n i).1 h := (rfl)

variable [∀ n, Fintype (ι n)]

/-- The iteration of size `n`, written in the answers. -/
def field : ℕ → EuclideanSpace ℝ (ι n) :=
  ampField (P.lam n) (P.denoiser n) (P.denoiser' n) (answerAction (P.w n)) (P.signal n)

theorem field_def : P.field n = ampField (P.lam n) (P.denoiser n) (P.denoiser' n)
    (answerAction (P.w n)) (P.signal n) := (rfl)

/-- The orthonormalised history of the iteration of size `n`. -/
def query : ℕ → EuclideanSpace ℝ (ι n) :=
  ampQuery (P.lam n) (P.denoiser n) (P.denoiser' n) (P.signal n) (P.w n)

theorem query_def : P.query n = ampQuery (P.lam n) (P.denoiser n) (P.denoiser' n) (P.signal n)
    (P.w n) := (rfl)

/-- The coefficients of the noises in the Gaussian approximation of the `k`-th iterate. -/
def coeff (k : ℕ) : Fin K → ℝ := fun j =>
  if (j : ℕ) < k then
    ⟪P.query n j, ampDrive (P.denoiser n) (k - 1) (P.field n (k - 1))⟫ / √(Fintype.card (ι n))
  else 0

theorem coeff_def (k : ℕ) (j : Fin K) : P.coeff n k j = if (j : ℕ) < k then
    ⟪P.query n j, ampDrive (P.denoiser n) (k - 1) (P.field n (k - 1))⟫ / √(Fintype.card (ι n))
    else 0 := (rfl)

@[simp]
theorem coeff_zero : P.coeff n 0 = 0 := by
  funext j
  simp [coeff_def]

end AmpPath

variable {S : Type*} {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}

/-- Replacing finitely many iterates by their Gaussian approximations in a weighted average is
harmless when each is close in normalised norm. -/
theorem tendsto_average_sub {A : Type*} [Fintype A] {x : ∀ n, ι n → S × (Fin K → ℝ)}
    {h : A → ∀ n, ι n → ℝ} {wt : S × (Fin K → ℝ) → ℝ} {Ψ : (A → ℝ) × S → ℝ} {L : ℝ≥0}
    (hL : ∀ v, LipschitzWith L fun t => Ψ (t, v)) {σ : S → ℝ} {c : A → ℝ}
    {θ : ℕ → A → Fin K → ℝ} {E : ℕ → ℝ}
    (hclose : ∀ a, Tendsto (fun n : ℕ => √((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i : ι n,
      (h a n i - (c a * σ (x n i).1 + ∑ j, θ n a j * (x n i).2 j)) ^ 2)) atTop (𝓝 0)) {C : ℝ}
    (hwt : ∀ᶠ n : ℕ in atTop, (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i : ι n, wt (x n i) ^ 2 ≤ C)
    (hunif : Tendsto (fun n : ℕ => (Fintype.card (ι n) : ℝ)⁻¹ * (∑ i : ι n,
      wt (x n i) * Ψ (fun a => c a * σ (x n i).1 + ∑ j, θ n a j * (x n i).2 j, (x n i).1)) - E n)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (Fintype.card (ι n) : ℝ)⁻¹ *
      (∑ i : ι n, wt (x n i) * Ψ (fun a => h a n i, (x n i).1)) - E n) atTop (𝓝 0) := by
  set h' := fun (a : A) (n : ℕ) (i : ι n) => c a * σ (x n i).1 + ∑ j, θ n a j * (x n i).2 j
    with hh'
  have hdiff : Tendsto (fun n : ℕ => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i : ι n, wt (x n i) *
      (Ψ (fun a => h a n i, (x n i).1) - Ψ (fun a => h' a n i, (x n i).1))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ => ∑ a, √C * L *
      √((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i : ι n, (h a n i - h' a n i) ^ 2)) ?_ ?_
    · filter_upwards [hwt] with n hn
      have hn0 : (0 : ℝ) ≤ (Fintype.card (ι n) : ℝ)⁻¹ := by positivity
      have h1 : |∑ i : ι n, wt (x n i) *
          (Ψ (fun a => h a n i, (x n i).1) - Ψ (fun a => h' a n i, (x n i).1))| ≤
          ∑ a, L * ∑ i : ι n, |wt (x n i)| * |h a n i - h' a n i| := by
        simp only [mul_sum]
        rw [sum_comm]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
        simp only [mul_left_comm (L : ℝ), ← mul_sum]
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine ((hL (x n i).1).dist_le_mul _ _).trans
          (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
        refine (dist_pi_le_iff (sum_nonneg fun _ _ => abs_nonneg _)).2 fun a => ?_
        exact single_le_sum (f := fun a => |h a n i - h' a n i|) (fun _ _ => abs_nonneg _)
          (mem_univ a)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hn0]
      refine (mul_le_mul_of_nonneg_left h1 hn0).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun a _ => ?_
      have h2 := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i : ι n => |wt (x n i)|)
        fun i => |h a n i - h' a n i|
      simp only [sq_abs] at h2
      have h3 : (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i : ι n, |wt (x n i)| * |h a n i - h' a n i| ≤
          √((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i : ι n, wt (x n i) ^ 2) *
            √((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i : ι n, (h a n i - h' a n i) ^ 2) := by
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
  rw [← add_sub_assoc, ← mul_add, ← sum_add_distrib]
  exact congrArg (fun y => (Fintype.card (ι n) : ℝ)⁻¹ * y - E n)
    (sum_congr rfl fun i _ => by simp only [hh']; ring)

variable [MeasurableSpace S]

/-- The properties of a realisation used in the induction: the signal is bounded, the sizes grow,
the noises are typical, the answers satisfy the recursion, the parameters converge to their limits
`lam`, `f`, `f'`, and the empirical averages converge. -/
structure IsAmpTypical (ν : Measure S) (lam R : ℝ) (f f' : ℕ → S → ℝ → ℝ) (B : ℕ → ℝ≥0)
    (P : AmpPath S ι K) : Prop where
  signal : ∀ n i, |P.σ (P.x n i).1| ≤ R
  card : Tendsto (fun n => Fintype.card (ι n)) atTop atTop
  noise : ∀ j : Fin K, ∃ C, ∀ᶠ n : ℕ in atTop,
    (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i : ι n, (P.x n i).2 j ^ 2 ≤ C
  overlap : ∀ j : Fin K, ∀ l ≤ (j : ℕ), Tendsto (fun n =>
    ⟪P.query n l, P.noise n j⟫ / √(Fintype.card (ι n))) atTop (𝓝 0)
  recursion : ∀ n, ∀ j : Fin K, P.query n j ≠ 0 → P.w n j = P.noise n j -
    ∑ l ∈ range j, ⟪P.query n l, P.noise n j⟫ • P.query n l +
    (√2 - 1) • ⟪P.query n j, P.noise n j⟫ • P.query n j +
    ∑ l ∈ range j, ⟪P.w n l, P.query n j⟫ • P.query n l
  lam_tendsto : Tendsto P.lam atTop (𝓝 lam)
  denoiser_tendsto : ∀ k, TendstoUniformly (fun n (p : ℝ × S) => P.F n k p.2 p.1)
    (fun p => f k p.2 p.1) atTop
  denoiser'_tendsto : ∀ k, TendstoUniformly (fun n (p : ℝ × S) => P.F' n k p.2 p.1)
    (fun p => f' k p.2 p.1) atTop
  abs_denoiser_le : ∀ n k s h, |P.F n k s h| ≤ B k
  average : ∀ k ≤ K, ∀ (wt : S × (Fin K → ℝ) → ℝ) (Ψ : ℝ × S → ℝ),
    (wt = (fun _ => 1) ∨ wt = (fun y => P.σ y.1) ∨ ∃ j, wt = fun y => y.2 j) →
    (Ψ = (fun p => f k p.2 p.1) ∨ Ψ = (fun p => f k p.2 p.1 ^ 2) ∨ Ψ = fun p => f' k p.2 p.1) →
    k < K →
    ∀ r : ℕ → Fin K → ℝ, (∀ n, r n ∈ Metric.closedBall 0 (∑ i ∈ range K, (B i : ℝ))) →
    Tendsto (fun n : ℕ => (Fintype.card (ι n) : ℝ)⁻¹ * (∑ i : ι n,
        wt (P.x n i) * Ψ ((ampStateEvolution ν P.σ lam f k).1 * P.σ (P.x n i).1 +
          ∑ j, r n j * (P.x n i).2 j, (P.x n i).1)) -
      ∫ y, wt y * Ψ ((ampStateEvolution ν P.σ lam f k).1 * P.σ y.1 + ∑ j, r n j * y.2 j, y.1)
        ∂ν.prod (Measure.pi fun _ : Fin K => gaussianReal 0 1)) atTop (𝓝 0)

/-- The `k`-th iterate is close to its Gaussian approximation. -/
def IsAmpClose (ν : Measure S) (lam : ℝ) (f : ℕ → S → ℝ → ℝ) (P : AmpPath S ι K) (k : ℕ) :
    Prop :=
  Tendsto (fun n : ℕ => √((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i : ι n,
      (P.field n k i - ((ampStateEvolution ν P.σ lam f k).1 * P.σ (P.x n i).1 +
          ∑ j, P.coeff n k j * (P.x n i).2 j)) ^ 2)) atTop (𝓝 0) ∧
    Tendsto (fun n => √(∑ j, P.coeff n k j ^ 2)) atTop (𝓝 (ampStateEvolution ν P.σ lam f k).2)

theorem isAmpClose_iff {ν : Measure S} {lam : ℝ} {f : ℕ → S → ℝ → ℝ} {P : AmpPath S ι K}
    {k : ℕ} : IsAmpClose ν lam f P k ↔
      Tendsto (fun n : ℕ => √((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i : ι n,
          (P.field n k i - ((ampStateEvolution ν P.σ lam f k).1 * P.σ (P.x n i).1 +
              ∑ j, P.coeff n k j * (P.x n i).2 j)) ^ 2)) atTop (𝓝 0) ∧
        Tendsto (fun n => √(∑ j, P.coeff n k j ^ 2)) atTop
          (𝓝 (ampStateEvolution ν P.σ lam f k).2) := Iff.rfl

omit [MeasurableSpace S] in
/-- The normalised norm of a bounded signal is bounded. -/
theorem norm_ampSignal_div_le {P : AmpPath S ι K} {R : ℝ} {n : ℕ}
    (hx : ∀ i, |P.σ (P.x n i).1| ≤ R) (hn : 0 < Fintype.card (ι n)) :
    ‖P.signal n‖ / √(Fintype.card (ι n)) ≤ R := by
  have : Nonempty (ι n) := Fintype.card_pos_iff.1 hn
  have hR : 0 ≤ R := (abs_nonneg _).trans (hx (Classical.arbitrary _))
  rw [← sqrt_inv_mul_sum_sq_eq_norm_div, Real.sqrt_le_left hR]
  exact inv_card_mul_sum_le (sq_nonneg R) fun i =>
    sq_le_sq' (abs_le.1 (hx i)).1 (abs_le.1 (hx i)).2

omit [MeasurableSpace S] in
/-- The noise part of the Gaussian approximation as a vector. -/
theorem sum_ampCoeff_succ_mul {P : AmpPath S ι K} {k n : ℕ} (hk : k < K) (i : ι n) :
    ∑ j, P.coeff n (k + 1) j * (P.x n i).2 j =
      (∑ j ∈ range (k + 1), (⟪P.query n j, ampDrive (P.denoiser n) k (P.field n k)⟫ /
        √(Fintype.card (ι n))) • zeroExt (P.noise n) j) i := by
  set m := ampDrive (P.denoiser n) k (P.field n k) with hm
  set N := √(Fintype.card (ι n)) with hN
  have h1 (j : Fin K) : P.coeff n (k + 1) j * (P.x n i).2 j =
      if (j : ℕ) < k + 1 then (⟪P.query n j, m⟫ / N) * zeroExt (P.noise n) j i else 0 := by
    have hz : zeroExt (P.noise n) j = P.noise n j := zeroExt_apply (P.noise n) j
    rw [AmpPath.coeff_def, hz]
    split_ifs
    · rfl
    · rw [zero_mul]
  rw [sum_congr rfl fun j _ => h1 j, Fin.sum_univ_eq_sum_range fun j =>
    if j < k + 1 then (⟪P.query n j, m⟫ / N) * zeroExt (P.noise n) j i else 0, ← sum_filter,
    WithLp.ofLp_sum, Finset.sum_apply]
  refine sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [mem_filter, mem_range]
  omega

section Induction

variable {ν : Measure S} [IsProbabilityMeasure ν] {lam R : ℝ} {f f' : ℕ → S → ℝ → ℝ}
  {B L M : ℕ → ℝ≥0} {P : AmpPath S ι K}

omit [IsProbabilityMeasure ν] in
theorem isAmpClose_zero : IsAmpClose ν lam f P 0 := by
  refine ⟨tendsto_const_nhds.congr fun n => ?_, tendsto_const_nhds.congr fun n => by simp⟩
  simp [AmpPath.field_def, ampField_zero]

omit [IsProbabilityMeasure ν] [MeasurableSpace S] in
theorem abs_ampCoeff_le (hB : ∀ n k s h, |P.F n k s h| ≤ B k) {k : ℕ} (hk : k ≤ K) (n : ℕ) :
    P.coeff n k ∈ Metric.closedBall 0 (∑ i ∈ range K, (B i : ℝ)) := by
  have h0 : (0 : ℝ) ≤ ∑ i ∈ range K, (B i : ℝ) := sum_nonneg fun _ _ => NNReal.coe_nonneg _
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg h0]
  intro j
  rw [Real.norm_eq_abs, AmpPath.coeff_def]
  split_ifs with hj
  · have hle : (B (k - 1) : ℝ) ≤ ∑ i ∈ range K, (B i : ℝ) :=
      single_le_sum (f := fun i => (B i : ℝ)) (fun _ _ => NNReal.coe_nonneg _)
        (mem_range.2 (by omega))
    refine le_trans ?_ hle
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine div_le_of_le_mul₀ (Real.sqrt_nonneg _) (NNReal.coe_nonneg _) ?_
    have hd := norm_ampDrive_le (f := P.denoiser n) (B := B (k - 1)) (k := k - 1)
      (fun i h => hB n (k - 1) (P.x n i).1 h) (P.field n (k - 1))
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans
      (hd.trans_eq (mul_comm _ _)))
    rw [AmpPath.query_def, ampQuery_def]
    exact norm_gramSchmidtNormed_le _
  · simpa using h0

omit [IsProbabilityMeasure ν] in
/-- The averages needed in one step, computed from closeness at the current step. -/
theorem tendsto_of_isAmpClose (ht : IsAmpTypical ν lam R f f' B P) {k : ℕ} (hk : k < K)
    (hc : IsAmpClose ν lam f P k) {wt : S × (Fin K → ℝ) → ℝ} {Ψ : ℝ × S → ℝ}
    (hwt : wt = (fun _ => 1) ∨ wt = (fun y => P.σ y.1) ∨ ∃ j, wt = fun y => y.2 j)
    (hΨ : Ψ = (fun p => f k p.2 p.1) ∨ Ψ = (fun p => f k p.2 p.1 ^ 2) ∨
      Ψ = fun p => f' k p.2 p.1)
    {Lc : ℝ≥0} (hLc : ∀ v, LipschitzWith Lc fun t => Ψ (t, v)) :
    (∃ C, ∀ᶠ n : ℕ in atTop, (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i : ι n, wt (P.x n i) ^ 2 ≤ C) ∧
    Tendsto (fun n : ℕ => (Fintype.card (ι n) : ℝ)⁻¹ * (∑ i : ι n, wt (P.x n i) *
        Ψ (P.field n k i, (P.x n i).1)) -
      ∫ y, wt y * Ψ ((ampStateEvolution ν P.σ lam f k).1 * P.σ y.1 +
          ∑ j, P.coeff n k j * y.2 j, y.1)
        ∂ν.prod (Measure.pi fun _ : Fin K => gaussianReal 0 1)) atTop (𝓝 0) := by
  have hbound : ∃ C, ∀ᶠ n : ℕ in atTop,
      (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i : ι n, wt (P.x n i) ^ 2 ≤ C := by
    rcases hwt with rfl | rfl | ⟨j, rfl⟩
    · exact ⟨1, .of_forall fun n => inv_card_mul_sum_le zero_le_one fun i => by simp⟩
    · exact ⟨R ^ 2, .of_forall fun n => inv_card_mul_sum_le (sq_nonneg R) fun i =>
        sq_le_sq' (abs_le.1 (ht.signal n i)).1 (abs_le.1 (ht.signal n i)).2⟩
    · exact ht.noise j
  refine ⟨hbound, ?_⟩
  obtain ⟨C, hC⟩ := hbound
  exact tendsto_average_sub (A := Unit) (h := fun _ n i => P.field n k i)
    (Ψ := fun p => Ψ (p.1 (), p.2))
    (fun v => LipschitzWith.of_dist_le_mul fun t t' => ((hLc v).dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist t t' ()) Lc.coe_nonneg))
    (σ := P.σ) (c := fun _ => (ampStateEvolution ν P.σ lam f k).1)
    (θ := fun n _ => P.coeff n k) (fun _ => hc.1) hC
    (ht.average k hk.le wt Ψ hwt hΨ hk _ fun n => abs_ampCoeff_le ht.abs_denoiser_le hk.le n)

omit [IsProbabilityMeasure ν] in
/-- Weighted averages with a weight depending on the side information converge to their state
evolution values. -/
theorem tendsto_signal_average (ht : IsAmpTypical ν lam R f f' B P) (hσ : Measurable P.σ)
    {k : ℕ} (hk : k < K) (hc : IsAmpClose ν lam f P k)
    {a : S → ℝ} (ha : a = (fun _ => 1) ∨ a = P.σ) (hai : Integrable a ν)
    {Ψ : ℝ × S → ℝ}
    (hΨ : Ψ = (fun p => f k p.2 p.1) ∨ Ψ = (fun p => f k p.2 p.1 ^ 2) ∨
      Ψ = fun p => f' k p.2 p.1)
    (hΨm : Measurable Ψ) {Lc : ℝ≥0} (hLc : ∀ v, LipschitzWith Lc fun t => Ψ (t, v))
    {C : ℝ} (hC : ∀ p, |Ψ p| ≤ C) :
    Tendsto (fun n : ℕ => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i : ι n, a (P.x n i).1 *
        Ψ (P.field n k i, (P.x n i).1)) atTop
      (𝓝 (∫ p, a p.1 * Ψ ((ampStateEvolution ν P.σ lam f k).1 * P.σ p.1 +
        (ampStateEvolution ν P.σ lam f k).2 * p.2, p.1) ∂ν.prod (gaussianReal 0 1))) := by
  set c := (ampStateEvolution ν P.σ lam f k).1
  have ham : Measurable a := by
    rcases ha with rfl | rfl
    exacts [measurable_const, hσ]
  have hwt : (fun y : S × (Fin K → ℝ) => a y.1) = (fun _ => 1) ∨
      (fun y : S × (Fin K → ℝ) => a y.1) = (fun y => P.σ y.1) ∨
      ∃ j : Fin K, (fun y : S × (Fin K → ℝ) => a y.1) = fun y => y.2 j := by
    rcases ha with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have h := (tendsto_of_isAmpClose ht hk hc hwt hΨ hLc).2
  have hcont := continuous_integral_mul_comp_const_mul_prod_gaussianReal (μ := ν) hai ham hσ hΨm
    (fun v => (hLc v).continuous) hC c
  have h2 := (hcont.tendsto _).comp hc.2
  have h3 := h.add h2
  rw [zero_add] at h3
  refine h3.congr fun n => ?_
  have h4 := integral_prod_pi_gaussianReal_comp_sum_mul (μ := ν) (P.coeff n k)
    (F := fun p => a p.1 * Ψ (c * P.σ p.1 + p.2, p.1))
    ((ham.comp measurable_fst).mul (hΨm.comp (by fun_prop)))
  simp only [Function.comp_apply]
  rw [← h4]
  exact sub_add_cancel _ _

omit [IsProbabilityMeasure ν] in
/-- The error in the Onsager coefficient along the query `j` vanishes. -/
theorem tendsto_onsager [IsProbabilityMeasure ν] (ht : IsAmpTypical ν lam R f f' B P)
    (hσ : Measurable P.σ) (hfm : ∀ k, Measurable fun p : ℝ × S => f k p.2 p.1)
    (hf'm : ∀ k, Measurable fun p : ℝ × S => f' k p.2 p.1)
    (hB : ∀ k s x, |f k s x| ≤ B k) (hf : ∀ k s x, HasDerivAt (f k s) (f' k s x) x)
    (hL : ∀ k s x, |f' k s x| ≤ L k) (hM : ∀ k s, LipschitzWith (M k) (f' k s)) {k : ℕ}
    (hk : k < K) (hc : IsAmpClose ν lam f P k) (j : Fin K) :
    Tendsto (fun n : ℕ => (Fintype.card (ι n) : ℝ)⁻¹ * (∑ i : ι n, (P.x n i).2 j *
          P.F n k (P.x n i).1 (P.field n k i)) -
        ((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, P.F' n k (P.x n i).1 (P.field n k i)) *
          P.coeff n k j) atTop (𝓝 0) := by
  set c := (ampStateEvolution ν P.σ lam f k).1
  have hLip (s : S) : LipschitzWith (L k) (f k s) :=
    (lipschitzWith_denoiser (f := fun k => f k s) (f' := fun k => f' k s) (fun k => hB k s)
      (fun k => hf k s) (fun k => hL k s) k).1
  have h1 := tendsto_of_isAmpClose ht hk hc (wt := fun y => y.2 j) (Ψ := fun p => f k p.2 p.1)
    (Or.inr (Or.inr ⟨j, rfl⟩)) (Or.inl rfl) hLip
  obtain ⟨C, hC⟩ := h1.1
  have h1' := tendsto_average_mul_sub_of_tendstoUniformly (ht.denoiser_tendsto k)
    (a := fun n i => (P.x n i).2 j) (z := fun n i => (P.field n k i, (P.x n i).1)) hC
  have h2 := tendsto_signal_average ht hσ hk hc (a := fun _ => 1) (Or.inl rfl)
    (integrable_const 1) (Ψ := fun p => f' k p.2 p.1) (Or.inr (Or.inr rfl))
    (hf'm k) (hM k) fun p => hL k p.2 p.1
  have h2' := tendsto_average_mul_sub_of_tendstoUniformly (ht.denoiser'_tendsto k)
    (a := fun n (_ : ι n) => (1 : ℝ)) (z := fun n i => (P.field n k i, (P.x n i).1))
    (.of_forall fun n => inv_card_mul_sum_le (c := 1) zero_le_one fun _ => by norm_num)
  have h3 := ((continuous_integral_mul_comp_const_mul_prod_gaussianReal (μ := ν)
    (h := fun _ => 1) (integrable_const 1) measurable_const hσ (hf'm k)
    (fun s => (hM k s).continuous) (fun p => hL k p.2 p.1) c).tendsto _).comp hc.2
  have h4 := h3.sub (h2.add h2')
  rw [add_zero, sub_self] at h4
  have h5 := isBoundedUnder_le_mul_tendsto_zero (f := fun n => P.coeff n k j)
    (isBoundedUnder_of ⟨∑ i ∈ range K, (B i : ℝ), fun n => (norm_le_pi_norm _ j).trans
      (mem_closedBall_zero_iff.1 (abs_ampCoeff_le ht.abs_denoiser_le hk.le n))⟩) h4
  have h6 := (h1.2.add h1').add h5
  rw [add_zero, add_zero] at h6
  refine h6.congr fun n => ?_
  have h7 := integral_prod_pi_gaussianReal_mul_comp_sum_mul (μ := ν) (σ := P.σ) (P.coeff n k) j
    (Ψ := fun p => f k p.2 p.1) (Ψ' := fun p => f' k p.2 p.1) (hfm k) (hf'm k) hσ c
    (fun t s => hf k s t) (fun p => hB k p.2 p.1) fun p => hL k p.2 p.1
  have e1 : ∑ i : ι n, 1 * (P.F' n k (P.x n i).1 (P.field n k i) -
      f' k (P.x n i).1 (P.field n k i)) =
      ∑ i, P.F' n k (P.x n i).1 (P.field n k i) - ∑ i, f' k (P.x n i).1 (P.field n k i) := by
    simp only [one_mul, sum_sub_distrib]
  have e2 : ∑ i : ι n, (P.x n i).2 j * (P.F n k (P.x n i).1 (P.field n k i) -
      f k (P.x n i).1 (P.field n k i)) =
      ∑ i, (P.x n i).2 j * P.F n k (P.x n i).1 (P.field n k i) -
        ∑ i, (P.x n i).2 j * f k (P.x n i).1 (P.field n k i) := by
    simp only [mul_sub, sum_sub_distrib]
  dsimp only
  rw [h7, e1, e2]
  simp only [one_mul, Function.comp_apply]
  ring

omit [IsProbabilityMeasure ν] [MeasurableSpace S] in
/-- The inner product of two coefficient vectors is the empirical correlation of the two
denoised iterates, by Parseval's identity. -/
theorem ampCoeff_dotProduct_succ {s t : ℕ} (hs : s < K) (ht : t < K) (n : ℕ) :
    P.coeff n (s + 1) ⬝ᵥ P.coeff n (t + 1) =
      (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i : ι n, P.F n s (P.x n i).1 (P.field n s i) *
        P.F n t (P.x n i).1 (P.field n t i) := by
  wlog hst : s ≤ t generalizing s t
  · rw [dotProduct_comm, this ht hs (le_of_not_ge hst)]
    exact congrArg _ (sum_congr rfl fun i _ => mul_comm _ _)
  set m := fun j => ampDrive (P.denoiser n) j (P.field n j) with hm
  have h1 (j : Fin K) : P.coeff n (s + 1) j * P.coeff n (t + 1) j =
      if (j : ℕ) < s + 1 then ⟪P.query n j, m s⟫ * ⟪P.query n j, m t⟫ / Fintype.card (ι n)
      else 0 := by
    simp only [AmpPath.coeff_def, Nat.add_sub_cancel, hm]
    split_ifs with h h'
    · rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    · omega
    all_goals simp
  have hq : P.query n = gramSchmidtNormed ℝ m := by
    rw [AmpPath.query_def, ampQuery_def]
    rfl
  have hPa := sum_inner_gramSchmidtNormed_mul_inner (f := m) s.lt_succ_self t
  rw [← hq] at hPa
  have h2 : (range K).filter (· < s + 1) = range (s + 1) := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [dotProduct, sum_congr rfl fun j _ => h1 j, Fin.sum_univ_eq_sum_range fun j =>
    if j < s + 1 then ⟪P.query n j, m s⟫ * ⟪P.query n j, m t⟫ / Fintype.card (ι n) else 0,
    ← sum_filter, h2, ← sum_div, hPa, inv_mul_eq_div]
  simp [PiLp.inner_apply, hm, ampDrive_apply, AmpPath.denoiser_apply, mul_comm]

omit [IsProbabilityMeasure ν] in
/-- The empirical correlation of the denoised iterates may be computed with the limit denoisers. -/
theorem tendsto_ampCoeff_dotProduct_sub (ht : IsAmpTypical ν lam R f f' B P)
    (hB : ∀ k s x, |f k s x| ≤ B k) {s t : ℕ} (hs : s < K) (ht' : t < K) :
    Tendsto (fun n => P.coeff n (s + 1) ⬝ᵥ P.coeff n (t + 1) -
      (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i : ι n, f s (P.x n i).1 (P.field n s i) *
        f t (P.x n i).1 (P.field n t i)) atTop (𝓝 0) := by
  have hbound (a : ∀ n, ι n → ℝ) (k : ℕ) (ha : ∀ n i, |a n i| ≤ B k) :
      ∀ᶠ n in atTop, (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, a n i ^ 2 ≤ (B k : ℝ) ^ 2 :=
    .of_forall fun n => inv_card_mul_sum_le (sq_nonneg _) fun i =>
      sq_le_sq' (abs_le.1 (ha n i)).1 (abs_le.1 (ha n i)).2
  have h1 := tendsto_average_mul_sub_of_tendstoUniformly (ht.denoiser_tendsto t)
    (z := fun n i => (P.field n t i, (P.x n i).1))
    (hbound (fun n i => P.F n s (P.x n i).1 (P.field n s i)) s
      fun n i => ht.abs_denoiser_le _ _ _ _)
  have h2 := tendsto_average_mul_sub_of_tendstoUniformly (ht.denoiser_tendsto s)
    (z := fun n i => (P.field n s i, (P.x n i).1))
    (hbound (fun n i => f t (P.x n i).1 (P.field n t i)) t fun n i => hB _ _ _)
  have h := h1.add h2
  rw [add_zero] at h
  refine h.congr fun n => ?_
  rw [ampCoeff_dotProduct_succ hs ht', ← mul_add, ← mul_sub, ← sum_add_distrib,
    ← sum_sub_distrib]
  exact congrArg _ (sum_congr rfl fun i _ => by ring)

/-- One step of the induction: the squared size of the noise coefficients converges. -/
theorem tendsto_ampCoeff_norm (ht : IsAmpTypical ν lam R f f' B P) (hσ : Measurable P.σ)
    (hfm : ∀ k, Measurable fun p : ℝ × S => f k p.2 p.1)
    (hB : ∀ k s x, |f k s x| ≤ B k) (hf : ∀ k s x, HasDerivAt (f k s) (f' k s x) x)
    (hL : ∀ k s x, |f' k s x| ≤ L k) {k : ℕ} (hk : k < K) (hc : IsAmpClose ν lam f P k) :
    Tendsto (fun n => √(∑ j, P.coeff n (k + 1) j ^ 2)) atTop
      (𝓝 (ampStateEvolution ν P.σ lam f (k + 1)).2) := by
  have h := tendsto_signal_average ht hσ hk hc (a := fun _ => 1) (Or.inl rfl)
    (integrable_const 1) (Ψ := fun p => f k p.2 p.1 ^ 2) (Or.inr (Or.inl rfl))
    ((hfm k).pow_const 2) (fun s => (lipschitzWith_denoiser (f := fun k => f k s)
      (f' := fun k => f' k s) (fun k => hB k s) (fun k => hf k s) (fun k => hL k s) k).2)
    (C := (B k : ℝ) ^ 2) fun p => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB k _ _) 2
  have h' := (tendsto_ampCoeff_dotProduct_sub ht hB hk hk).add h
  simp only [one_mul, sq (f k _ _), sub_add_cancel, zero_add] at h'
  rw [ampStateEvolution_succ]
  simp only [sq (f k _ _)]
  refine h'.sqrt.congr fun n => congrArg _ ?_
  simp only [dotProduct, sq]

omit [IsProbabilityMeasure ν] [MeasurableSpace S] in
/-- The distance of the next iterate to its Gaussian approximation, at a fixed size. -/
theorem sqrt_mean_sq_ampField_succ_le {n k : ℕ} (hk : k < K)
    (hsig : ∀ i, |P.σ (P.x n i).1| ≤ R) (hn : 0 < Fintype.card (ι n))
    (hB : ∀ s h, |P.F n k s h| ≤ B k)
    (hrec : ∀ j : Fin K, P.query n j ≠ 0 → P.w n j = P.noise n j -
      ∑ l ∈ range j, ⟪P.query n l, P.noise n j⟫ • P.query n l +
      (√2 - 1) • ⟪P.query n j, P.noise n j⟫ • P.query n j +
      ∑ l ∈ range j, ⟪P.w n l, P.query n j⟫ • P.query n l) (a : ℝ) :
    √((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i : ι n, (P.field n (k + 1) i -
        (a * P.σ (P.x n i).1 + ∑ j, P.coeff n (k + 1) j * (P.x n i).2 j)) ^ 2) ≤
      |√(P.lam n) * ((Fintype.card (ι n) : ℝ)⁻¹ *
          ∑ i : ι n, P.σ (P.x n i).1 * P.F n k (P.x n i).1 (P.field n k i)) - a| * R +
      ((∑ i ∈ range k, |⟪zeroExt (P.noise n) i, ampDrive (P.denoiser n) k (P.field n k)⟫ /
            Fintype.card (ι n) -
          ((Fintype.card (ι n) : ℝ)⁻¹ * ∑ a, P.F' n k (P.x n a).1 (P.field n k a)) *
            (⟪P.query n i, ampDrive (P.denoiser n) (k - 1) (P.field n (k - 1))⟫ /
              √(Fintype.card (ι n)))|) +
        2 * B k * ∑ j ∈ range (k + 1), ∑ l ∈ range (j + 1),
          |⟪P.query n l, zeroExt (P.noise n) j⟫ / √(Fintype.card (ι n))|) := by
  have : Nonempty (ι n) := Fintype.card_pos_iff.1 hn
  have hzg (j : ℕ) (hj : j < K) : zeroExt (P.noise n) j = P.noise n ⟨j, hj⟩ :=
    zeroExt_apply (P.noise n) ⟨j, hj⟩
  have hdet := norm_ampField_succ_sub_div_le (lam := P.lam n) (f := P.denoiser n)
    (f' := P.denoiser' n) (w := P.w n) (g := zeroExt (P.noise n)) (v := P.signal n) (k := k)
    (B := B k) (fun i h => hB _ h) (fun j hj h0 => by
      have hjK : j < K := hj.trans_lt hk
      rw [hzg j hjK]
      exact hrec ⟨j, hjK⟩ h0)
  simp only [← AmpPath.field_def, ← AmpPath.query_def, AmpPath.denoiser'_apply] at hdet
  set m := ampDrive (P.denoiser n) k (P.field n k) with hm
  set c := √(P.lam n) / Fintype.card (ι n) * ⟪P.signal n, m⟫ with hc
  set T := ∑ j ∈ range (k + 1), (⟪P.query n j, m⟫ / √(Fintype.card (ι n))) •
    zeroExt (P.noise n) j with hT
  have hc' : √(P.lam n) * ((Fintype.card (ι n) : ℝ)⁻¹ *
      ∑ i : ι n, P.σ (P.x n i).1 * P.F n k (P.x n i).1 (P.field n k i)) = c := by
    have hin : ⟪P.signal n, m⟫ =
        ∑ i : ι n, P.σ (P.x n i).1 * P.F n k (P.x n i).1 (P.field n k i) := by
      simp [PiLp.inner_apply, hm, ampDrive_apply, AmpPath.denoiser_apply, mul_comm]
    rw [hc, hin]
    ring
  have hTi (i : ι n) : ∑ j, P.coeff n (k + 1) j * (P.x n i).2 j = T i :=
    sum_ampCoeff_succ_mul hk i
  have hv := norm_ampSignal_div_le hsig hn
  have heq : ∑ i : ι n, (P.field n (k + 1) i -
      (a * P.σ (P.x n i).1 + ∑ j, P.coeff n (k + 1) j * (P.x n i).2 j)) ^ 2 =
      ∑ i, (P.field n (k + 1) - (a • P.signal n + T)) i ^ 2 :=
    sum_congr rfl fun i _ => by rw [hTi]; rfl
  rw [heq, sqrt_inv_mul_sum_sq_eq_norm_div, hc']
  have htri : ‖P.field n (k + 1) - (a • P.signal n + T)‖ ≤
      ‖P.field n (k + 1) - (c • P.signal n + T)‖ + |c - a| * ‖P.signal n‖ := by
    rw [← Real.norm_eq_abs, ← norm_smul]
    refine le_trans (le_of_eq (congrArg _ ?_)) (norm_add_le _ _)
    module
  refine (div_le_div_of_nonneg_right htri (Real.sqrt_nonneg _)).trans ?_
  rw [add_div, add_comm, mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hv (abs_nonneg _)) hdet

/-- The signal strength times the correlation of the signal with the denoised iterate converges to
the mean of state evolution. -/
theorem tendsto_ampField_succ_mean (ht : IsAmpTypical ν lam R f f' B P) (hσ : Measurable P.σ)
    (hR : ∀ᵐ s ∂ν, |P.σ s| ≤ R) (hfm : ∀ k, Measurable fun p : ℝ × S => f k p.2 p.1)
    (hB : ∀ k s x, |f k s x| ≤ B k) (hf : ∀ k s x, HasDerivAt (f k s) (f' k s x) x)
    (hL : ∀ k s x, |f' k s x| ≤ L k) {k : ℕ} (hk : k < K) (hc : IsAmpClose ν lam f P k) :
    Tendsto (fun n => √(P.lam n) * ((Fintype.card (ι n) : ℝ)⁻¹ *
        ∑ i : ι n, P.σ (P.x n i).1 * P.F n k (P.x n i).1 (P.field n k i))) atTop
      (𝓝 (ampStateEvolution ν P.σ lam f (k + 1)).1) := by
  have hid : Integrable P.σ ν := Integrable.of_bound hσ.aestronglyMeasurable R
    (hR.mono fun s hs => by simpa using hs)
  have hsig := tendsto_signal_average ht hσ hk hc (a := P.σ) (Or.inr rfl) hid
    (Ψ := fun p => f k p.2 p.1) (Or.inl rfl) (hfm k)
    (fun s => (lipschitzWith_denoiser (f := fun k => f k s) (f' := fun k => f' k s)
      (fun k => hB k s) (fun k => hf k s) (fun k => hL k s) k).1) fun p => hB k p.2 p.1
  have hdiff := tendsto_average_mul_sub_of_tendstoUniformly (ht.denoiser_tendsto k)
    (a := fun n i => P.σ (P.x n i).1) (z := fun n i => (P.field n k i, (P.x n i).1))
    (C := R ^ 2) (.of_forall fun n => inv_card_mul_sum_le (sq_nonneg R) fun i =>
      sq_le_sq' (abs_le.1 (ht.signal n i)).1 (abs_le.1 (ht.signal n i)).2)
  have h := ht.lam_tendsto.sqrt.mul (hdiff.add hsig)
  rw [zero_add] at h
  rw [ampStateEvolution_succ]
  refine h.congr fun n => ?_
  rw [← mul_add, ← sum_add_distrib]
  exact congrArg (fun y => √(P.lam n) * ((Fintype.card (ι n) : ℝ)⁻¹ * y))
    (sum_congr rfl fun i _ => by ring)

/-- One step of the induction: the next iterate is close to its Gaussian approximation. -/
theorem tendsto_ampField_succ (ht : IsAmpTypical ν lam R f f' B P) (hσ : Measurable P.σ)
    (hR : ∀ᵐ s ∂ν, |P.σ s| ≤ R) (hfm : ∀ k, Measurable fun p : ℝ × S => f k p.2 p.1)
    (hf'm : ∀ k, Measurable fun p : ℝ × S => f' k p.2 p.1)
    (hB : ∀ k s x, |f k s x| ≤ B k) (hf : ∀ k s x, HasDerivAt (f k s) (f' k s x) x)
    (hL : ∀ k s x, |f' k s x| ≤ L k) (hM : ∀ k s, LipschitzWith (M k) (f' k s)) {k : ℕ}
    (hk : k < K) (hc : IsAmpClose ν lam f P k) :
    Tendsto (fun n : ℕ => √((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i : ι n,
      (P.field n (k + 1) i - ((ampStateEvolution ν P.σ lam f (k + 1)).1 * P.σ (P.x n i).1 +
          ∑ j, P.coeff n (k + 1) j * (P.x n i).2 j)) ^ 2)) atTop (𝓝 0) := by
  have h1 := ((tendsto_ampField_succ_mean ht hσ hR hfm hB hf hL hk hc).sub_const
    (ampStateEvolution ν P.σ lam f (k + 1)).1).abs.mul_const R
  rw [sub_self, abs_zero, zero_mul] at h1
  have h2 := tendsto_finsetSum (range k) fun i (hi : i ∈ range k) => by
    have hiK : i < K := (mem_range.1 hi).trans hk
    refine (tendsto_onsager ht hσ hfm hf'm hB hf hL hM hk hc ⟨i, hiK⟩).abs.congr'
      (f₂ := fun n : ℕ => |⟪zeroExt (P.noise n) i,
          ampDrive (P.denoiser n) k (P.field n k)⟫ / Fintype.card (ι n) -
        ((Fintype.card (ι n) : ℝ)⁻¹ * ∑ a, P.F' n k (P.x n a).1 (P.field n k a)) *
          (⟪P.query n i, ampDrive (P.denoiser n) (k - 1) (P.field n (k - 1))⟫ /
            √(Fintype.card (ι n)))|)
      (Eventually.of_forall fun n => ?_)
    beta_reduce
    rw [show zeroExt (P.noise n) i = P.noise n ⟨i, hiK⟩ from zeroExt_apply (P.noise n) ⟨i, hiK⟩,
      AmpPath.coeff_def, ite_eq_left (mem_range.1 hi)]
    have hin : ⟪P.noise n ⟨i, hiK⟩, ampDrive (P.denoiser n) k (P.field n k)⟫ =
        ∑ a : ι n, (P.x n a).2 ⟨i, hiK⟩ * P.F n k (P.x n a).1 (P.field n k a) := by
      simp [PiLp.inner_apply, ampDrive_apply, AmpPath.denoiser_apply, mul_comm]
    rw [hin, inv_mul_eq_div]
  have h3 := tendsto_finsetSum (range (k + 1)) fun j (hj : j ∈ range (k + 1)) =>
    tendsto_finsetSum (range (j + 1)) fun l (hl : l ∈ range (j + 1)) => by
      have hjK : j < K := by have := mem_range.1 hj; omega
      refine ((ht.overlap ⟨j, hjK⟩ l (Nat.lt_succ_iff.1 (mem_range.1 hl))).abs).congr
        (f₂ := fun n : ℕ => |⟪P.query n l, zeroExt (P.noise n) j⟫ / √(Fintype.card (ι n))|)
        fun n => ?_
      rw [show zeroExt (P.noise n) j = P.noise n ⟨j, hjK⟩ from
        zeroExt_apply (P.noise n) ⟨j, hjK⟩]
  have h4 := h1.add (h2.add (h3.const_mul (2 * (B k : ℝ))))
  simp only [abs_zero, sum_const_zero, mul_zero, add_zero] at h4
  refine squeeze_zero' (Eventually.of_forall fun n => Real.sqrt_nonneg _) ?_ h4
  filter_upwards [ht.card.eventually_gt_atTop 0] with n hn
  exact sqrt_mean_sq_ampField_succ_le hk (ht.signal n) hn (ht.abs_denoiser_le n k)
    (ht.recursion n) _

/-- State evolution along a typical realisation. -/
theorem isAmpClose_of_isAmpTypical (ht : IsAmpTypical ν lam R f f' B P) (hσ : Measurable P.σ)
    (hR : ∀ᵐ s ∂ν, |P.σ s| ≤ R) (hfm : ∀ k, Measurable fun p : ℝ × S => f k p.2 p.1)
    (hf'm : ∀ k, Measurable fun p : ℝ × S => f' k p.2 p.1)
    (hB : ∀ k s x, |f k s x| ≤ B k) (hf : ∀ k s x, HasDerivAt (f k s) (f' k s x) x)
    (hL : ∀ k s x, |f' k s x| ≤ L k) (hM : ∀ k s, LipschitzWith (M k) (f' k s)) :
    ∀ k ≤ K, IsAmpClose ν lam f P k := by
  intro k
  induction k with
  | zero => exact fun _ => isAmpClose_zero
  | succ k ih =>
    intro hk
    have hk' : k < K := hk
    have hc := ih hk'.le
    exact ⟨tendsto_ampField_succ ht hσ hR hfm hf'm hB hf hL hM hk' hc,
      tendsto_ampCoeff_norm ht hσ hfm hB hf hL hk' hc⟩

/-- The product of two denoisers is a Lipschitz function of the pair of their arguments. -/
theorem lipschitzWith_denoiser_mul {f f' : ℕ → ℝ → ℝ} (hB : ∀ k x, |f k x| ≤ B k)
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
Gaussian approximations and the Gram matrix of the coefficients tends to `G`, then the empirical
average of a function of these iterates and the side information tends to its expectation under
`μ_{τ a} σ(s) + Z_a` with `Z ~ 𝒩(0, G)`. -/
theorem tendsto_joint_average {A : Type*} [Fintype A] [DecidableEq A] (τ : A → ℕ)
    (hτ : ∀ a, τ a ≤ K) (hσ : Measurable P.σ) (hB : ∀ n k s h, |P.F n k s h| ≤ B k)
    (hc : ∀ a, IsAmpClose ν lam f P (τ a)) {G : Matrix A A ℝ}
    (hG : Tendsto (fun n => Matrix.of fun a b =>
      P.coeff n (τ a) ⬝ᵥ P.coeff n (τ b)) atTop (𝓝 G))
    {ψ : (A → ℝ) × S → ℝ} (hψm : Measurable ψ) {C : ℝ} (hψC : ∀ p, |ψ p| ≤ C) {Lψ : ℝ≥0}
    (hψL : ∀ v, LipschitzWith Lψ fun t => ψ (t, v))
    (hu : ∀ r : ℕ → A → Fin K → ℝ, (∀ n, r n ∈ Metric.closedBall 0 (∑ i ∈ range K, (B i : ℝ))) →
      Tendsto (fun n : ℕ => (Fintype.card (ι n) : ℝ)⁻¹ * (∑ i : ι n, 1 * ψ (fun a =>
          (ampStateEvolution ν P.σ lam f (τ a)).1 * P.σ (P.x n i).1 + ∑ j, r n a j * (P.x n i).2 j,
          (P.x n i).1)) -
        ∫ y, 1 * ψ (fun a => (ampStateEvolution ν P.σ lam f (τ a)).1 * P.σ y.1 +
          ∑ j, r n a j * y.2 j, y.1) ∂ν.prod (Measure.pi fun _ : Fin K => gaussianReal 0 1))
        atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i : ι n,
        ψ (fun a => P.field n (τ a) i, (P.x n i).1))
      atTop (𝓝 (∫ q, ψ (fun a => (ampStateEvolution ν P.σ lam f (τ a)).1 * P.σ q.1 + q.2 a, q.1)
        ∂ν.prod (multivariateGaussian 0 G))) := by
  set c := fun a => (ampStateEvolution ν P.σ lam f (τ a)).1 with hcdef
  set θ := fun (n : ℕ) (a : A) => P.coeff n (τ a) with hθdef
  have hθ (n) : θ n ∈ Metric.closedBall 0 (∑ i ∈ range K, (B i : ℝ)) := by
    have h0 : (0 : ℝ) ≤ ∑ i ∈ range K, (B i : ℝ) := sum_nonneg fun _ _ => NNReal.coe_nonneg _
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg h0]
    exact fun a => mem_closedBall_zero_iff.1 (abs_ampCoeff_le hB (hτ a) n)
  have hbound : ∀ᶠ n : ℕ in atTop,
      (Fintype.card (ι n) : ℝ)⁻¹ * ∑ _i : ι n, (1 : ℝ) ^ 2 ≤ 1 :=
    Eventually.of_forall fun n => inv_card_mul_sum_le zero_le_one fun _ => by norm_num
  have h1 := tendsto_average_sub (wt := fun _ => 1) (h := fun a n i => P.field n (τ a) i) hψL
    (σ := P.σ) (c := c) (θ := θ) (fun a => (hc a).1) hbound (hu θ hθ)
  have h2 := tendsto_integral_prod_pi_gaussianReal_comp_sum_mul (μ := ν) (K := fun _ : ℕ => Fin K)
    (a := θ) (isClosed_setOfPred_posSemidef.mem_of_tendsto hG
      (Eventually.of_forall fun n => by
        have h := Matrix.posSemidef_self_mul_conjTranspose (Matrix.of (θ n))
        rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
        exact h)) hG hψm hψC (fun v => (hψL v).continuous) hσ c
  have h3 := h1.add h2
  rw [zero_add] at h3
  simp only [one_mul] at h3
  exact h3.congr fun n => sub_add_cancel _ _

/-- **The covariances of the coefficient vectors converge** to the state evolution covariances,
given the uniform law of large numbers for the products of two denoisers. -/
theorem tendsto_ampCoeff_dotProduct (ht : IsAmpTypical ν lam R f f' B P) (hσ : Measurable P.σ)
    (hfm : ∀ k, Measurable fun p : ℝ × S => f k p.2 p.1)
    (hB : ∀ k s x, |f k s x| ≤ B k) (hf : ∀ k s x, HasDerivAt (f k s) (f' k s x) x)
    (hL : ∀ k s x, |f' k s x| ≤ L k) (hc : ∀ k ≤ K, IsAmpClose ν lam f P k)
    (hu : ∀ s < K, ∀ t < K, ∀ r : ℕ → Fin 2 → Fin K → ℝ,
      (∀ n, r n ∈ Metric.closedBall 0 (∑ i ∈ range K, (B i : ℝ))) →
      Tendsto (fun n : ℕ => (Fintype.card (ι n) : ℝ)⁻¹ * (∑ i : ι n, 1 *
          (f s (P.x n i).1 ((ampStateEvolution ν P.σ lam f (![s, t] 0)).1 * P.σ (P.x n i).1 +
              ∑ j, r n 0 j * (P.x n i).2 j) *
            f t (P.x n i).1 ((ampStateEvolution ν P.σ lam f (![s, t] 1)).1 * P.σ (P.x n i).1 +
              ∑ j, r n 1 j * (P.x n i).2 j))) -
        ∫ y, 1 * (f s y.1 ((ampStateEvolution ν P.σ lam f (![s, t] 0)).1 * P.σ y.1 +
              ∑ j, r n 0 j * y.2 j) *
            f t y.1 ((ampStateEvolution ν P.σ lam f (![s, t] 1)).1 * P.σ y.1 +
              ∑ j, r n 1 j * y.2 j))
          ∂ν.prod (Measure.pi fun _ : Fin K => gaussianReal 0 1)) atTop (𝓝 0))
    (s t : ℕ) (hs : s ≤ K) (ht' : t ≤ K) :
    Tendsto (fun n => P.coeff n s ⬝ᵥ P.coeff n t) atTop
      (𝓝 (ampCovariance ν P.σ lam f s t)) := by
  have hself (k : ℕ) (hk : k ≤ K) : Tendsto (fun n => P.coeff n k ⬝ᵥ P.coeff n k) atTop
      (𝓝 ((ampStateEvolution ν P.σ lam f k).2 ^ 2)) :=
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
      have htK : t < K := ht'
      have hst := ih t hsK.le htK.le
      have hG : Tendsto (fun n => Matrix.of fun a b : Fin 2 =>
          P.coeff n (![s, t] a) ⬝ᵥ P.coeff n (![s, t] b)) atTop
          (𝓝 !![(ampStateEvolution ν P.σ lam f s).2 ^ 2, ampCovariance ν P.σ lam f s t;
            ampCovariance ν P.σ lam f s t, (ampStateEvolution ν P.σ lam f t).2 ^ 2]) := by
        refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
        fin_cases a <;> fin_cases b
        exacts [hself s hsK.le, hst, hst.congr fun n => dotProduct_comm _ _, hself t htK.le]
      have h := tendsto_joint_average (ν := ν) (lam := lam) (f := f) ![s, t]
        (fun a => by fin_cases a; exacts [hsK.le, htK.le]) hσ ht.abs_denoiser_le
        (fun a => by fin_cases a; exacts [hc s hsK.le, hc t htK.le]) hG
        (ψ := fun p => f s p.2 (p.1 0) * f t p.2 (p.1 1))
        (((hfm s).comp (by fun_prop : Measurable fun p : (Fin 2 → ℝ) × S => (p.1 0, p.2))).mul
          ((hfm t).comp (by fun_prop : Measurable fun p : (Fin 2 → ℝ) × S => (p.1 1, p.2))))
        (C := B s * B t)
        (fun p => by
          rw [abs_mul]
          exact mul_le_mul (hB s _ _) (hB t _ _) (abs_nonneg _) (B s).coe_nonneg)
        (fun v => lipschitzWith_denoiser_mul (f := fun k => f k v) (f' := fun k => f' k v)
          (fun k => hB k v) (fun k => hf k v) (fun k => hL k v) s t) (hu s hsK t htK)
      rw [ampCovariance_succ_succ]
      have h' := (tendsto_ampCoeff_dotProduct_sub ht hB hsK htK).add h
      rw [zero_add] at h'
      exact h'.congr fun n => sub_add_cancel _ _

end Induction

end ProbabilityTheory

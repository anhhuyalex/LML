/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiTranspose
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AMPAverages
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AMPRecursion
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AMPStep
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianGram

/-!
# The state evolution induction along one realisation

The state evolution of approximate message passing for the spiked Gaussian matrix with side
information and memory: each coordinate carries `s : S`, its signal entry is `σ s` and its denoiser
at time `k` is `f k s`, a function of the iterates `h 1, …, h k`. The signal strength and the
denoisers may depend on the size `n`, as long as they converge (uniformly in `s` and the
arguments). The deterministic induction shows that along a typical realisation of the Gaussian
representation the history of the iterates is close to its Gaussian approximation `μ σ(s) + Z`,
and that the coefficient vectors of `Z` have the state evolution covariances.

## Main results

* `ProbabilityTheory.isAmpClose_of_isAmpTypical`: closeness and convergence of the covariances at
  every time.
* `ProbabilityTheory.tendsto_average_of_isAmpClose`: the empirical averages of a function of the
  history converge to their state evolution values.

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

/-! ### Lipschitz bounds for the denoisers -/

/-- A function of finitely many real variables with partial derivatives bounded by `L` is
Lipschitz for the sup norm. -/
theorem lipschitzWith_of_abs_partial_le {k : ℕ} {g : (Fin k → ℝ) → ℝ}
    {g' : (Fin k → ℝ) → Fin k → ℝ}
    (hg : ∀ x, HasFDerivAt g
      (∑ a, g' x a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) a) x)
    {L : ℝ≥0} (hL : ∀ x a, |g' x a| ≤ L) : LipschitzWith (k * L) g := by
  refine lipschitzWith_of_nnnorm_fderiv_le (fun x => (hg x).differentiableAt) fun x => ?_
  rw [(hg x).fderiv, ← NNReal.coe_le_coe, coe_nnnorm]
  push_cast
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  rw [_root_.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  have h (a : Fin k) : ‖(g' x a • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin k => ℝ) a) y‖ ≤ L * ‖y‖ := by
    rw [_root_.smul_apply, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hL x a) (norm_le_pi_norm y a) (norm_nonneg _) L.coe_nonneg
  refine (sum_le_sum fun a _ => h a).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- The product of two bounded Lipschitz real functions is Lipschitz. -/
theorem LipschitzWith.mul_of_abs_le {α : Type*} [PseudoMetricSpace α] {g h : α → ℝ}
    {Lg Lh Bg Bh : ℝ≥0} (hg : LipschitzWith Lg g) (hh : LipschitzWith Lh h)
    (hBg : ∀ x, |g x| ≤ Bg) (hBh : ∀ x, |h x| ≤ Bh) :
    LipschitzWith (Bg * Lh + Bh * Lg) fun x => g x * h x := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, show g x * h x - g y * h y = g x * (h x - h y) + h y * (g x - g y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  push_cast
  rw [add_mul, mul_assoc, mul_assoc]
  refine add_le_add (mul_le_mul (hBg x) ?_ (abs_nonneg _) Bg.coe_nonneg)
    (mul_le_mul (hBh y) ?_ (abs_nonneg _) Bh.coe_nonneg)
  · rw [← Real.dist_eq]
    exact hh.dist_le_mul x y
  · rw [← Real.dist_eq]
    exact hg.dist_le_mul x y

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
strengths `lam n`, the denoisers `F n k` and their partial derivatives `F' n k` of size `n` and
step `k`, the side information and noises `x n i` of the coordinates, and the answers `w n` of the
matrix. -/
structure AmpPath (S : Type*) (ι : ℕ → Type*) (K : ℕ) where
  /-- The signal of a coordinate as a function of its side information. -/
  σ : S → ℝ
  /-- The signal strength at each size. -/
  lam : ℕ → ℝ
  /-- The denoisers. -/
  F : ℕ → ∀ k, S → (Fin k → ℝ) → ℝ
  /-- The partial derivatives of the denoisers. -/
  F' : ℕ → ∀ k, S → (Fin k → ℝ) → Fin k → ℝ
  /-- The side information and noises of the coordinates. -/
  x : ∀ n, ι n → S × (Fin K → ℝ)
  /-- The answers of the matrix. -/
  w : ∀ n, ℕ → EuclideanSpace ℝ (ι n)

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

section Path

variable (P : AmpPath S ι K)

/-- The signal of size `n`. -/
local notation "𝐯[" n "]" =>
  (WithLp.toLp 2 fun i => AmpPath.σ P (Prod.fst (AmpPath.x P n i)))

/-- The noise vector `j` of size `n`. -/
local notation "𝐳[" n ", " j "]" =>
  (WithLp.toLp 2 fun i => Prod.snd (AmpPath.x P n i) j)

/-- The denoisers of the coordinates at size `n`. -/
local notation "𝐅[" n "]" => fun k i => AmpPath.F P n k (Prod.fst (AmpPath.x P n i))

/-- The partial derivatives of the denoisers of the coordinates at size `n`. -/
local notation "𝐅'[" n "]" => fun k i => AmpPath.F' P n k (Prod.fst (AmpPath.x P n i))

/-- The iteration of size `n`, written in the answers. -/
local notation "𝐡[" n "]" =>
  ampMemField (AmpPath.lam P n) 𝐅[n] 𝐅'[n] (answerAction (AmpPath.w P n)) 𝐯[n]

/-- The denoised iterate at time `t` of size `n`. -/
local notation "𝐦[" n ", " t "]" => ampMemDrive 𝐅[n] 𝐡[n] t

/-- The orthonormalised history of the iteration of size `n`. -/
local notation "𝐪[" n "]" =>
  ampQuery (AmpPath.lam P n) 𝐅[n] 𝐅'[n] 𝐯[n] (AmpPath.w P n)

/-- The coefficients of the noises in the Gaussian approximation of the iterate at time
`t + 1`. -/
local notation "θ[" n ", " t "]" =>
  (fun j : Fin K => ⟪𝐪[n] (Fin.val j), 𝐦[n, t]⟫ / √(Fintype.card (ι n)))

/-- The properties of a realisation used in the induction: the signal is bounded, the sizes grow,
the noises are typical, the answers satisfy the recursion, the parameters converge to their limits
`lam`, `f`, `f'`, and the empirical averages converge. -/
structure IsAmpTypical [MeasurableSpace S] (ν : Measure S) (lam R : ℝ)
    (f : ∀ k, S → (Fin k → ℝ) → ℝ) (f' : ∀ k, S → (Fin k → ℝ) → Fin k → ℝ) (B : ℕ → ℝ≥0) :
    Prop where
  signal : ∀ n i, |P.σ (P.x n i).1| ≤ R
  card : Tendsto (fun n => Fintype.card (ι n)) atTop atTop
  noise : ∀ j : Fin K, ∃ C, ∀ᶠ n : ℕ in atTop,
    (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i : ι n, (P.x n i).2 j ^ 2 ≤ C
  overlap : ∀ j : Fin K, ∀ l ≤ (j : ℕ), Tendsto (fun n =>
    ⟪𝐪[n] l, 𝐳[n, j]⟫ / √(Fintype.card (ι n))) atTop (𝓝 0)
  recursion : ∀ n, ∀ j : Fin K, 𝐪[n] j ≠ 0 → P.w n j = 𝐳[n, j] -
    ∑ l ∈ range j, ⟪𝐪[n] l, 𝐳[n, j]⟫ • 𝐪[n] l +
    (√2 - 1) • ⟪𝐪[n] j, 𝐳[n, j]⟫ • 𝐪[n] j +
    ∑ l ∈ range j, ⟪P.w n l, 𝐪[n] j⟫ • 𝐪[n] l
  lam_tendsto : Tendsto P.lam atTop (𝓝 lam)
  denoiser_tendsto : ∀ k, TendstoUniformly (fun n (p : (Fin k → ℝ) × S) => P.F n k p.2 p.1)
    (fun p => f k p.2 p.1) atTop
  denoiser'_tendsto : ∀ k j, TendstoUniformly (fun n (p : (Fin k → ℝ) × S) => P.F' n k p.2 p.1 j)
    (fun p => f' k p.2 p.1 j) atTop
  abs_denoiser_le : ∀ n k s x, |P.F n k s x| ≤ B k
  average : ∀ k < K, ∀ (wt : S × (Fin K → ℝ) → ℝ) (Ψ : (Fin k → ℝ) × S → ℝ),
    (wt = (fun _ => 1) ∨ wt = (fun y => P.σ y.1) ∨ ∃ j, wt = fun y => y.2 j) →
    (Ψ = (fun p => f k p.2 p.1) ∨ (∃ j, Ψ = fun p => f' k p.2 p.1 j) ∨
      ∃ (a : ℕ) (h : a ≤ k),
        Ψ = fun p => f a p.2 (fun j => p.1 (Fin.castLE h j)) * f k p.2 p.1) →
    ∀ r : ℕ → Fin k → Fin K → ℝ,
      (∀ n, r n ∈ Metric.closedBall 0 (∑ i ∈ range K, (B i : ℝ))) →
    Tendsto (fun n : ℕ => (Fintype.card (ι n) : ℝ)⁻¹ * (∑ i : ι n,
        wt (P.x n i) * Ψ (fun a => ampMemMean ν P.σ lam f a * P.σ (P.x n i).1 +
          ∑ j, r n a j * (P.x n i).2 j, (P.x n i).1)) -
      ∫ y, wt y * Ψ (fun a => ampMemMean ν P.σ lam f a * P.σ y.1 + ∑ j, r n a j * y.2 j, y.1)
        ∂ν.prod (Measure.pi fun _ : Fin K => gaussianReal 0 1)) atTop (𝓝 0)

/-- The first `k` iterates are close to their Gaussian approximations, and the covariances of the
coefficients of the noises converge. -/
def IsAmpClose [MeasurableSpace S] (ν : Measure S) (lam : ℝ) (f : ∀ k, S → (Fin k → ℝ) → ℝ)
    (k : ℕ) : Prop :=
  (∀ t < k, Tendsto (fun n : ℕ => √((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i : ι n,
      (𝐡[n] (t + 1) i - (ampMemMean ν P.σ lam f t * P.σ (P.x n i).1 +
        ∑ j, θ[n, t] j * (P.x n i).2 j)) ^ 2)) atTop (𝓝 0)) ∧
    ∀ a < k, ∀ b < k, Tendsto (fun n => θ[n, a] ⬝ᵥ θ[n, b]) atTop
      (𝓝 (ampMemCov ν P.σ lam f a b))

variable {P}

theorem isAmpClose_zero [MeasurableSpace S] {ν : Measure S} {lam : ℝ}
    {f : ∀ k, S → (Fin k → ℝ) → ℝ} : IsAmpClose P ν lam f 0 :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- The norm of a denoised iterate. -/
private theorem norm_drive_le {B : ℕ → ℝ≥0} (hB : ∀ n k s x, |P.F n k s x| ≤ B k) (n t : ℕ) :
    ‖𝐦[n, t]‖ ≤ √(Fintype.card (ι n)) * B t :=
  norm_ampMemDrive_le (f := 𝐅[n]) (fun i x => hB n t (P.x n i).1 x) _

private theorem norm_query_le (n t : ℕ) : ‖𝐪[n] t‖ ≤ 1 :=
  norm_gramSchmidtNormed_le _

/-- A query is orthogonal to the earlier denoised iterates. -/
private theorem inner_query_drive_eq_zero {n t l : ℕ} (h : t < l) :
    ⟪𝐪[n] l, 𝐦[n, t]⟫ = 0 := by
  rw [gramSchmidtNormed, real_inner_smul_left, gramSchmidt_inv_triangular ℝ _ h, mul_zero]

/-- The coefficients of the noises are bounded. -/
private theorem abs_coeff_le {B : ℕ → ℝ≥0} (hB : ∀ n k s x, |P.F n k s x| ≤ B k) {t : ℕ}
    (ht : t < K) (n : ℕ) (j : Fin K) : |θ[n, t] j| ≤ ∑ i ∈ range K, (B i : ℝ) := by
  have hle : (B t : ℝ) ≤ ∑ i ∈ range K, (B i : ℝ) :=
    single_le_sum (f := fun i => (B i : ℝ)) (fun _ _ => NNReal.coe_nonneg _) (mem_range.2 ht)
  refine le_trans ?_ hle
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine div_le_of_le_mul₀ (Real.sqrt_nonneg _) (NNReal.coe_nonneg _) ?_
  refine (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (norm_query_le n j)).trans ((norm_drive_le hB n t).trans_eq (mul_comm _ _)))

private theorem coeff_mem_closedBall {B : ℕ → ℝ≥0} (hB : ∀ n k s x, |P.F n k s x| ≤ B k) {k : ℕ}
    (hk : k ≤ K) (n : ℕ) :
    (fun a : Fin k => θ[n, a]) ∈ Metric.closedBall 0 (∑ i ∈ range K, (B i : ℝ)) := by
  have h0 : (0 : ℝ) ≤ ∑ i ∈ range K, (B i : ℝ) := sum_nonneg fun _ _ => NNReal.coe_nonneg _
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg h0]
  refine fun a => (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
  exact abs_coeff_le hB (a.isLt.trans_le hk) n j

/-- Averages of a function of the history may be computed with the Gaussian approximations of the
iterates. -/
private theorem tendsto_average_history [MeasurableSpace S] {ν : Measure S} {lam : ℝ}
    {f : ∀ k, S → (Fin k → ℝ) → ℝ} {k : ℕ} (hc : IsAmpClose P ν lam f k)
    {wt : S × (Fin K → ℝ) → ℝ} {Ψ : (Fin k → ℝ) × S → ℝ} {L : ℝ≥0}
    (hL : ∀ v, LipschitzWith L fun t => Ψ (t, v)) {C : ℝ}
    (hwt : ∀ᶠ n : ℕ in atTop, (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i : ι n, wt (P.x n i) ^ 2 ≤ C)
    {E : ℕ → ℝ}
    (hu : Tendsto (fun n : ℕ => (Fintype.card (ι n) : ℝ)⁻¹ * (∑ i : ι n,
        wt (P.x n i) * Ψ (fun a => ampMemMean ν P.σ lam f a * P.σ (P.x n i).1 +
          ∑ j, θ[n, a] j * (P.x n i).2 j, (P.x n i).1)) - E n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (Fintype.card (ι n) : ℝ)⁻¹ * (∑ i : ι n,
      wt (P.x n i) * Ψ (fun a => 𝐡[n] (a + 1) i, (P.x n i).1)) - E n) atTop (𝓝 0) :=
  tendsto_average_sub (A := Fin k) (h := fun a n i => 𝐡[n] (a + 1) i) hL (σ := P.σ)
    (c := fun a => ampMemMean ν P.σ lam f a) (θ := fun n a => θ[n, a])
    (fun a => hc.1 a a.isLt) hwt hu

omit [∀ n, Fintype (ι n)] in
private theorem ampMemDrive_apply_eq (n t : ℕ) (i : ι n) :
    𝐦[n, t] i = P.F n t (P.x n i).1 (fun a => 𝐡[n] (a + 1) i) := (rfl)

/-- The inner product of two coefficient vectors is the empirical correlation of the two denoised
iterates, by Parseval's identity. -/
private theorem dotProduct_coeff_eq {a b : ℕ} (ha : a < K) (hb : b < K) (n : ℕ) :
    θ[n, a] ⬝ᵥ θ[n, b] = (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i : ι n, 𝐦[n, a] i * 𝐦[n, b] i := by
  have h1 (j : Fin K) : θ[n, a] j * θ[n, b] j = if (j : ℕ) < a + 1 then
      ⟪𝐪[n] j, 𝐦[n, a]⟫ * ⟪𝐪[n] j, 𝐦[n, b]⟫ / Fintype.card (ι n) else 0 := by
    split_ifs with h
    · rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    · rw [inner_query_drive_eq_zero (P := P) (t := a) (by omega), zero_div, zero_mul]
  have hPa := sum_inner_gramSchmidtNormed_mul_inner (f := fun t => 𝐦[n, t]) a.lt_succ_self b
  have h2 : (range K).filter (· < a + 1) = range (a + 1) := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [dotProduct, sum_congr rfl fun j _ => h1 j, Fin.sum_univ_eq_sum_range fun j =>
    if j < a + 1 then ⟪𝐪[n] j, 𝐦[n, a]⟫ * ⟪𝐪[n] j, 𝐦[n, b]⟫ / Fintype.card (ι n) else 0,
    ← sum_filter, h2, ← sum_div, hPa, inv_mul_eq_div]
  exact congrArg (· / (Fintype.card (ι n) : ℝ))
    ((PiLp.inner_apply _ _).trans (sum_congr rfl fun i _ => mul_comm _ _))

/-- The noise part of the Gaussian approximation as a vector. -/
private theorem sum_coeff_mul {k n : ℕ} (hk : k < K) (i : ι n) :
    ∑ j, θ[n, k] j * (P.x n i).2 j = (∑ j ∈ range (k + 1),
      (⟪𝐪[n] j, 𝐦[n, k]⟫ / √(Fintype.card (ι n))) • zeroExt (fun j => 𝐳[n, j]) j) i := by
  have h1 (j : Fin K) : θ[n, k] j * (P.x n i).2 j = if (j : ℕ) < k + 1 then
      (⟪𝐪[n] j, 𝐦[n, k]⟫ / √(Fintype.card (ι n))) * zeroExt (fun j => 𝐳[n, j]) j i else 0 := by
    split_ifs with h
    · rw [zeroExt_apply]
    · rw [inner_query_drive_eq_zero (P := P) (t := k) (by omega), zero_div, zero_mul]
  rw [sum_congr rfl fun j _ => h1 j, Fin.sum_univ_eq_sum_range fun j => if j < k + 1 then
    (⟪𝐪[n] j, 𝐦[n, k]⟫ / √(Fintype.card (ι n))) * zeroExt (fun j => 𝐳[n, j]) j i else 0,
    ← sum_filter, WithLp.ofLp_sum, Finset.sum_apply]
  refine sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [mem_filter, mem_range]
  omega

/-- The normalised norm of the bounded signal is bounded. -/
private theorem norm_signal_div_le {R : ℝ} {n : ℕ} (hx : ∀ i, |P.σ (P.x n i).1| ≤ R)
    (hn : 0 < Fintype.card (ι n)) : ‖𝐯[n]‖ / √(Fintype.card (ι n)) ≤ R := by
  have : Nonempty (ι n) := Fintype.card_pos_iff.1 hn
  have hR : 0 ≤ R := (abs_nonneg _).trans (hx (Classical.arbitrary _))
  rw [← sqrt_inv_mul_sum_sq_eq_norm_div, Real.sqrt_le_left hR]
  exact inv_card_mul_sum_le (sq_nonneg R) fun i =>
    sq_le_sq' (abs_le.1 (hx i)).1 (abs_le.1 (hx i)).2

/-- The distance of the next iterate to its Gaussian approximation, at a fixed size. -/
private theorem sqrt_mean_sq_field_succ_le {n k : ℕ} {R B : ℝ} (hk : k < K)
    (hsig : ∀ i, |P.σ (P.x n i).1| ≤ R) (hn : 0 < Fintype.card (ι n))
    (hB : ∀ s x, |P.F n k s x| ≤ B)
    (hrec : ∀ j : Fin K, 𝐪[n] j ≠ 0 → P.w n j = 𝐳[n, j] -
      ∑ l ∈ range j, ⟪𝐪[n] l, 𝐳[n, j]⟫ • 𝐪[n] l +
      (√2 - 1) • ⟪𝐪[n] j, 𝐳[n, j]⟫ • 𝐪[n] j +
      ∑ l ∈ range j, ⟪P.w n l, 𝐪[n] j⟫ • 𝐪[n] l) (a : ℝ) :
    √((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i : ι n, (𝐡[n] (k + 1) i -
        (a * P.σ (P.x n i).1 + ∑ j, θ[n, k] j * (P.x n i).2 j)) ^ 2) ≤
      |√(P.lam n) * ((Fintype.card (ι n) : ℝ)⁻¹ *
          ∑ i : ι n, P.σ (P.x n i).1 * 𝐦[n, k] i) - a| * R +
      ((∑ i ∈ range k, |⟪zeroExt (fun j => 𝐳[n, j]) i, 𝐦[n, k]⟫ / Fintype.card (ι n) -
          ∑ b : Fin k, ((Fintype.card (ι n) : ℝ)⁻¹ *
              ∑ c, P.F' n k (P.x n c).1 (fun d => 𝐡[n] (d + 1) c) b) *
            (⟪𝐪[n] i, 𝐦[n, b]⟫ / √(Fintype.card (ι n)))|) +
        2 * B * ∑ j ∈ range (k + 1), ∑ l ∈ range (j + 1),
          |⟪𝐪[n] l, zeroExt (fun j => 𝐳[n, j]) j⟫ / √(Fintype.card (ι n))|) := by
  have : Nonempty (ι n) := Fintype.card_pos_iff.1 hn
  have hzg (j : ℕ) (hj : j < K) : zeroExt (fun j => 𝐳[n, j]) j = 𝐳[n, ⟨j, hj⟩] :=
    zeroExt_apply (fun j => 𝐳[n, j]) ⟨j, hj⟩
  have hdet := norm_ampMemField_succ_sub_div_le (lam := P.lam n) (f := 𝐅[n]) (f' := 𝐅'[n])
    (w := P.w n) (g := zeroExt fun j => 𝐳[n, j]) (v := 𝐯[n]) (k := k) (B := B)
    (fun i x => hB _ x) (fun j hj h0 => by
      have hjK : j < K := hj.trans_lt hk
      rw [hzg j hjK]
      exact hrec ⟨j, hjK⟩ h0)
  set m := 𝐦[n, k] with hm
  set c := √(P.lam n) / Fintype.card (ι n) * ⟪𝐯[n], m⟫ with hc
  set T := ∑ j ∈ range (k + 1), (⟪𝐪[n] j, m⟫ / √(Fintype.card (ι n))) •
    zeroExt (fun j => 𝐳[n, j]) j with hT
  have hc' : √(P.lam n) * ((Fintype.card (ι n) : ℝ)⁻¹ *
      ∑ i : ι n, P.σ (P.x n i).1 * m i) = c := by
    have hin : ⟪𝐯[n], m⟫ = ∑ i : ι n, P.σ (P.x n i).1 * m i :=
      (PiLp.inner_apply _ _).trans (sum_congr rfl fun i _ => mul_comm _ _)
    rw [hc, hin]
    ring
  have hTi (i : ι n) : ∑ j, θ[n, k] j * (P.x n i).2 j = T i := sum_coeff_mul hk i
  have hv := norm_signal_div_le hsig hn
  have heq : ∑ i : ι n, (𝐡[n] (k + 1) i -
      (a * P.σ (P.x n i).1 + ∑ j, θ[n, k] j * (P.x n i).2 j)) ^ 2 =
      ∑ i, (𝐡[n] (k + 1) - (a • 𝐯[n] + T)) i ^ 2 :=
    sum_congr rfl fun i _ => by rw [hTi]; rfl
  rw [heq, sqrt_inv_mul_sum_sq_eq_norm_div, hc']
  have htri : ‖𝐡[n] (k + 1) - (a • 𝐯[n] + T)‖ ≤
      ‖𝐡[n] (k + 1) - (c • 𝐯[n] + T)‖ + |c - a| * ‖𝐯[n]‖ := by
    rw [← Real.norm_eq_abs, ← norm_smul]
    refine le_trans (le_of_eq (congrArg _ ?_)) (norm_add_le _ _)
    module
  refine (div_le_div_of_nonneg_right htri (Real.sqrt_nonneg _)).trans ?_
  rw [add_div, add_comm, mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hv (abs_nonneg _)) hdet

/-- One step of the induction: the next iterate is close to its Gaussian approximation, once the
mean and the Onsager coefficients converge. -/
private theorem tendsto_field_succ [MeasurableSpace S] {ν : Measure S} {lam R : ℝ}
    {f : ∀ k, S → (Fin k → ℝ) → ℝ} {f' : ∀ k, S → (Fin k → ℝ) → Fin k → ℝ} {B : ℕ → ℝ≥0}
    (ht : IsAmpTypical P ν lam R f f' B) {k : ℕ} (hk : k < K) {a : ℝ}
    (hmean : Tendsto (fun n => √(P.lam n) * ((Fintype.card (ι n) : ℝ)⁻¹ *
      ∑ i : ι n, P.σ (P.x n i).1 * 𝐦[n, k] i)) atTop (𝓝 a))
    (hons : ∀ j : Fin K, Tendsto (fun n : ℕ => (Fintype.card (ι n) : ℝ)⁻¹ *
        (∑ i : ι n, (P.x n i).2 j * 𝐦[n, k] i) - ∑ b : Fin k, ((Fintype.card (ι n) : ℝ)⁻¹ *
          ∑ i, P.F' n k (P.x n i).1 (fun d => 𝐡[n] (d + 1) i) b) * θ[n, b] j) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => √((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i : ι n, (𝐡[n] (k + 1) i -
      (a * P.σ (P.x n i).1 + ∑ j, θ[n, k] j * (P.x n i).2 j)) ^ 2)) atTop (𝓝 0) := by
  have h1 := (hmean.sub_const a).abs.mul_const R
  rw [sub_self, abs_zero, zero_mul] at h1
  have h2 := tendsto_finsetSum (range k) fun i (hi : i ∈ range k) => by
    have hiK : i < K := (mem_range.1 hi).trans hk
    refine (hons ⟨i, hiK⟩).abs.congr' (f₂ := fun n : ℕ =>
      |⟪zeroExt (fun j => 𝐳[n, j]) i, 𝐦[n, k]⟫ / Fintype.card (ι n) -
        ∑ b : Fin k, ((Fintype.card (ι n) : ℝ)⁻¹ *
            ∑ c, P.F' n k (P.x n c).1 (fun d => 𝐡[n] (d + 1) c) b) *
          (⟪𝐪[n] i, 𝐦[n, b]⟫ / √(Fintype.card (ι n)))|) (Eventually.of_forall fun n => ?_)
    beta_reduce
    have hz : zeroExt (fun j => 𝐳[n, j]) i = 𝐳[n, ⟨i, hiK⟩] :=
      zeroExt_apply (fun j => 𝐳[n, j]) ⟨i, hiK⟩
    have hin : ⟪𝐳[n, ⟨i, hiK⟩], 𝐦[n, k]⟫ = ∑ c : ι n, (P.x n c).2 ⟨i, hiK⟩ * 𝐦[n, k] c :=
      (PiLp.inner_apply _ _).trans (sum_congr rfl fun c _ => mul_comm _ _)
    rw [hz, hin, inv_mul_eq_div]
  have h3 := tendsto_finsetSum (range (k + 1)) fun j (hj : j ∈ range (k + 1)) =>
    tendsto_finsetSum (range (j + 1)) fun l (hl : l ∈ range (j + 1)) => by
      have hjK : j < K := by have := mem_range.1 hj; omega
      refine ((ht.overlap ⟨j, hjK⟩ l (Nat.lt_succ_iff.1 (mem_range.1 hl))).abs).congr
        (f₂ := fun n : ℕ => |⟪𝐪[n] l, zeroExt (fun j => 𝐳[n, j]) j⟫ / √(Fintype.card (ι n))|)
        fun n => ?_
      rw [show zeroExt (fun j => 𝐳[n, j]) j = 𝐳[n, ⟨j, hjK⟩] from
        zeroExt_apply (fun j => 𝐳[n, j]) ⟨j, hjK⟩]
  have h4 := h1.add (h2.add (h3.const_mul (2 * (B k : ℝ))))
  simp only [abs_zero, sum_const_zero, mul_zero, add_zero] at h4
  refine squeeze_zero' (Eventually.of_forall fun n => Real.sqrt_nonneg _) ?_ h4
  filter_upwards [ht.card.eventually_gt_atTop 0] with n hn
  exact sqrt_mean_sq_field_succ_le hk (ht.signal n) hn (ht.abs_denoiser_le n k)
    (ht.recursion n) _

section Induction

variable [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν] {lam R : ℝ}
  {f : ∀ k, S → (Fin k → ℝ) → ℝ} {f' : ∀ k, S → (Fin k → ℝ) → Fin k → ℝ} {B L M : ℕ → ℝ≥0}

/-- **The empirical averages of a function of the history converge** to their state evolution
values, given closeness and the uniform law of large numbers for that function. -/
theorem tendsto_average_of_isAmpClose (hσ : Measurable P.σ)
    (hfm : ∀ k, Measurable fun p : (Fin k → ℝ) × S => f k p.2 p.1)
    (hB : ∀ k s x, |f k s x| ≤ B k) (hFB : ∀ n k s x, |P.F n k s x| ≤ B k) {k : ℕ} (hk : k ≤ K)
    (hc : IsAmpClose P ν lam f k) {a : S → ℝ} (ham : Measurable a) {A : ℝ}
    (hA : ∀ᵐ v ∂ν, |a v| ≤ A)
    (haA : ∀ᶠ n : ℕ in atTop, (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i : ι n, a (P.x n i).1 ^ 2 ≤ A ^ 2)
    {Ψ : (Fin k → ℝ) × S → ℝ} (hΨm : Measurable Ψ) {C : ℝ} (hC : ∀ p, |Ψ p| ≤ C) {LΨ : ℝ≥0}
    (hL : ∀ v, LipschitzWith LΨ fun t => Ψ (t, v))
    (hu : ∀ r : ℕ → Fin k → Fin K → ℝ,
      (∀ n, r n ∈ Metric.closedBall 0 (∑ i ∈ range K, (B i : ℝ))) →
      Tendsto (fun n : ℕ => (Fintype.card (ι n) : ℝ)⁻¹ * (∑ i : ι n, a (P.x n i).1 *
          Ψ (fun a => ampMemMean ν P.σ lam f a * P.σ (P.x n i).1 + ∑ j, r n a j * (P.x n i).2 j,
            (P.x n i).1)) -
        ∫ y, a y.1 * Ψ (fun a => ampMemMean ν P.σ lam f a * P.σ y.1 + ∑ j, r n a j * y.2 j, y.1)
          ∂ν.prod (Measure.pi fun _ : Fin K => gaussianReal 0 1)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i : ι n, a (P.x n i).1 *
        Ψ (fun a => 𝐡[n] (a + 1) i, (P.x n i).1)) atTop
      (𝓝 (∫ q, a q.1 * Ψ (fun a => ampMemMean ν P.σ lam f a * P.σ q.1 + q.2 a, q.1)
        ∂ν.prod (multivariateGaussian 0
          (Matrix.of fun a b : Fin k => ampMemCov ν P.σ lam f a b)))) := by
  have h := tendsto_average_history hc (wt := fun y => a y.1) (Ψ := Ψ) hL haA
    (hu _ fun n => coeff_mem_closedBall hFB hk n)
  have hG : Tendsto (fun n => Matrix.of fun r s : Fin k => θ[n, r] ⬝ᵥ θ[n, s]) atTop
      (𝓝 (Matrix.of fun a b : Fin k => ampMemCov ν P.σ lam f a b)) :=
    tendsto_pi_nhds.2 fun r => tendsto_pi_nhds.2 fun s => hc.2 r r.isLt s s.isLt
  have h2 := tendsto_integral_prod_pi_gaussianReal_comp_sum_mul (μ := ν)
    (K := fun _ : ℕ => Fin K) (a := fun n (r : Fin k) => θ[n, r])
    (posSemidef_ampMemCov (lam := lam) hσ hfm hB k) hG (Ψ := fun p => a p.2 * Ψ p)
    ((ham.comp measurable_snd).mul hΨm) (C := A * C) (hA.mono fun v hv t => by
      rw [abs_mul]
      exact mul_le_mul hv (hC _) (abs_nonneg _) ((abs_nonneg _).trans hv))
    (fun v => (hL v).continuous.const_mul _) hσ (fun a : Fin k => ampMemMean ν P.σ lam f a)
  have h3 := h.add h2
  rw [zero_add] at h3
  exact h3.congr fun n => sub_add_cancel _ _

/-- The average of a function of the history appearing in the induction. -/
private theorem tendsto_average_typical (ht : IsAmpTypical P ν lam R f f' B)
    (hσ : Measurable P.σ) (hR : ∀ᵐ s ∂ν, |P.σ s| ≤ R)
    (hfm : ∀ k, Measurable fun p : (Fin k → ℝ) × S => f k p.2 p.1)
    (hB : ∀ k s x, |f k s x| ≤ B k) {k : ℕ} (hk : k < K) (hc : IsAmpClose P ν lam f k)
    {a : S → ℝ} (ha : a = (fun _ => 1) ∨ a = P.σ)
    {Ψ : (Fin k → ℝ) × S → ℝ}
    (hΨ : Ψ = (fun p => f k p.2 p.1) ∨ (∃ j, Ψ = fun p => f' k p.2 p.1 j) ∨
      ∃ (b : ℕ) (h : b ≤ k), Ψ = fun p => f b p.2 (fun j => p.1 (Fin.castLE h j)) * f k p.2 p.1)
    (hΨm : Measurable Ψ) {C : ℝ} (hC : ∀ p, |Ψ p| ≤ C) {LΨ : ℝ≥0}
    (hL : ∀ v, LipschitzWith LΨ fun t => Ψ (t, v)) :
    Tendsto (fun n : ℕ => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i : ι n, a (P.x n i).1 *
        Ψ (fun a => 𝐡[n] (a + 1) i, (P.x n i).1)) atTop
      (𝓝 (∫ q, a q.1 * Ψ (fun a => ampMemMean ν P.σ lam f a * P.σ q.1 + q.2 a, q.1)
        ∂ν.prod (multivariateGaussian 0
          (Matrix.of fun a b : Fin k => ampMemCov ν P.σ lam f a b)))) := by
  obtain ⟨A, ham, hA, haA, hwt⟩ : ∃ A : ℝ, Measurable a ∧ (∀ᵐ v ∂ν, |a v| ≤ A) ∧
      (∀ᶠ n : ℕ in atTop, (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i : ι n, a (P.x n i).1 ^ 2 ≤ A ^ 2) ∧
      ((fun y : S × (Fin K → ℝ) => a y.1) = (fun _ => 1) ∨
        (fun y : S × (Fin K → ℝ) => a y.1) = (fun y => P.σ y.1) ∨
        ∃ j : Fin K, (fun y : S × (Fin K → ℝ) => a y.1) = fun y => y.2 j) := by
    rcases ha with rfl | rfl
    · exact ⟨1, measurable_const, ae_of_all _ fun _ => by simp,
        .of_forall fun n => inv_card_mul_sum_le (sq_nonneg _) fun i => le_rfl, Or.inl rfl⟩
    · exact ⟨R, hσ, hR, .of_forall fun n => inv_card_mul_sum_le (sq_nonneg R) fun i =>
        sq_le_sq' (abs_le.1 (ht.signal n i)).1 (abs_le.1 (ht.signal n i)).2, Or.inr (Or.inl rfl)⟩
  exact tendsto_average_of_isAmpClose hσ hfm hB ht.abs_denoiser_le hk.le hc ham hA haA hΨm hC hL
    (ht.average k hk _ Ψ hwt hΨ)

/-- The signal strength times the correlation of the signal with the denoised iterate converges to
the mean of state evolution. -/
private theorem tendsto_mean (ht : IsAmpTypical P ν lam R f f' B) (hσ : Measurable P.σ)
    (hR : ∀ᵐ s ∂ν, |P.σ s| ≤ R) (hfm : ∀ k, Measurable fun p : (Fin k → ℝ) × S => f k p.2 p.1)
    (hB : ∀ k s x, |f k s x| ≤ B k) {k : ℕ} (hk : k < K) (hc : IsAmpClose P ν lam f k)
    {LΨ : ℝ≥0} (hL : ∀ v, LipschitzWith LΨ (f k v)) :
    Tendsto (fun n => √(P.lam n) * ((Fintype.card (ι n) : ℝ)⁻¹ *
        ∑ i : ι n, P.σ (P.x n i).1 * 𝐦[n, k] i)) atTop (𝓝 (ampMemMean ν P.σ lam f k)) := by
  have hsig := tendsto_average_typical ht hσ hR hfm hB hk hc (a := P.σ) (Or.inr rfl)
    (Ψ := fun p => f k p.2 p.1) (Or.inl rfl) (hfm k) (fun p => hB k p.2 p.1) hL
  have hdiff := tendsto_average_mul_sub_of_tendstoUniformly (ht.denoiser_tendsto k)
    (a := fun n i => P.σ (P.x n i).1)
    (z := fun n i => (fun a : Fin k => 𝐡[n] (a + 1) i, (P.x n i).1))
    (C := R ^ 2) (.of_forall fun n => inv_card_mul_sum_le (sq_nonneg R) fun i =>
      sq_le_sq' (abs_le.1 (ht.signal n i)).1 (abs_le.1 (ht.signal n i)).2)
  have h := ht.lam_tendsto.sqrt.mul (hdiff.add hsig)
  rw [zero_add] at h
  rw [ampMemMean_eq]
  refine h.congr fun n => ?_
  rw [← mul_add, ← sum_add_distrib]
  exact congrArg (fun y => √(P.lam n) * ((Fintype.card (ι n) : ℝ)⁻¹ * y))
    (sum_congr rfl fun i _ => by rw [ampMemDrive_apply_eq]; ring)

/-- The error in the Onsager coefficients along the query `j` vanishes. -/
private theorem tendsto_onsager (ht : IsAmpTypical P ν lam R f f' B) (hσ : Measurable P.σ)
    (hR : ∀ᵐ s ∂ν, |P.σ s| ≤ R) (hfm : ∀ k, Measurable fun p : (Fin k → ℝ) × S => f k p.2 p.1)
    (hf'm : ∀ k, Measurable fun p : (Fin k → ℝ) × S => f' k p.2 p.1)
    (hB : ∀ k s x, |f k s x| ≤ B k)
    (hf : ∀ k s x, HasFDerivAt (f k s)
      (∑ a, f' k s x a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) a) x)
    (hL : ∀ k s x a, |f' k s x a| ≤ L k) (hM : ∀ k s, LipschitzWith (M k) (f' k s)) {k : ℕ}
    (hk : k < K) (hc : IsAmpClose P ν lam f k) (j : Fin K) :
    Tendsto (fun n : ℕ => (Fintype.card (ι n) : ℝ)⁻¹ * (∑ i : ι n, (P.x n i).2 j * 𝐦[n, k] i) -
      ∑ a : Fin k, ((Fintype.card (ι n) : ℝ)⁻¹ *
          ∑ i, P.F' n k (P.x n i).1 (fun b => 𝐡[n] (b + 1) i) a) * θ[n, a] j) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := ht.noise j
  have hlip (s : S) : LipschitzWith (k * L k) (f k s) :=
    lipschitzWith_of_abs_partial_le (hf k s) (hL k s)
  have hlip' (a : Fin k) (s : S) : LipschitzWith (M k) fun x => f' k s x a :=
    LipschitzWith.of_dist_le_mul fun x y =>
      (dist_le_pi_dist _ _ a).trans ((hM k s).dist_le_mul x y)
  have h1 := tendsto_average_history hc (wt := fun y => y.2 j) (Ψ := fun p => f k p.2 p.1) hlip hC
    (ht.average k hk _ _ (Or.inr (Or.inr ⟨j, rfl⟩)) (Or.inl rfl) _
      fun n => coeff_mem_closedBall ht.abs_denoiser_le hk.le n)
  have h1' := tendsto_average_mul_sub_of_tendstoUniformly (ht.denoiser_tendsto k)
    (a := fun n i => (P.x n i).2 j)
    (z := fun n i => (fun a : Fin k => 𝐡[n] (a + 1) i, (P.x n i).1)) hC
  have h2 (a : Fin k) := tendsto_average_history hc (wt := fun _ => 1)
    (Ψ := fun p => f' k p.2 p.1 a) (hlip' a) (C := 1)
    (.of_forall fun n => inv_card_mul_sum_le zero_le_one fun _ => by norm_num)
    (ht.average k hk _ _ (Or.inl rfl) (Or.inr (Or.inl ⟨a, rfl⟩)) _
      fun n => coeff_mem_closedBall ht.abs_denoiser_le hk.le n)
  have h2' (a : Fin k) := tendsto_average_mul_sub_of_tendstoUniformly (ht.denoiser'_tendsto k a)
    (a := fun n (_ : ι n) => (1 : ℝ))
    (z := fun n i => (fun a : Fin k => 𝐡[n] (a + 1) i, (P.x n i).1))
    (.of_forall fun n => inv_card_mul_sum_le (c := 1) zero_le_one fun _ => by norm_num)
  have h3 := tendsto_finsetSum univ fun (a : Fin k) _ =>
    isBoundedUnder_le_mul_tendsto_zero (f := fun n => θ[n, a] j)
      (isBoundedUnder_of ⟨∑ i ∈ range K, (B i : ℝ), fun n =>
        abs_coeff_le ht.abs_denoiser_le (a.isLt.trans hk) n j⟩)
      (by simpa only [add_zero] using (h2 a).add (h2' a))
  have h4 := (h1.add h1').sub h3
  rw [add_zero, sum_const_zero, sub_zero] at h4
  refine h4.congr fun n => ?_
  have h5 := integral_prod_pi_gaussianReal_mul_comp_sum_mul (μ := ν) (σ := P.σ)
    (fun a : Fin k => θ[n, a]) j (Ψ := fun p => f k p.2 p.1) (Ψ' := fun p => f' k p.2 p.1)
    (hfm k) (hf'm k) hσ (fun a => ampMemMean ν P.σ lam f a) (fun t s => hf k s t)
    (fun p => hB k p.2 p.1) fun p a => hL k p.2 p.1 a
  have e (a : Fin k) : (Fintype.card (ι n) : ℝ)⁻¹ *
        ∑ i, P.F' n k (P.x n i).1 (fun b => 𝐡[n] (b + 1) i) a =
      ((Fintype.card (ι n) : ℝ)⁻¹ * (∑ i : ι n, 1 * f' k (P.x n i).1
          (fun b => 𝐡[n] (b + 1) i) a) -
        ∫ y, 1 * f' k y.1 (fun b : Fin k => ampMemMean ν P.σ lam f b * P.σ y.1 +
          ∑ i, θ[n, b] i * y.2 i) a ∂ν.prod (Measure.pi fun _ : Fin K => gaussianReal 0 1)) +
      ((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i : ι n, 1 * (P.F' n k (P.x n i).1
          (fun b => 𝐡[n] (b + 1) i) a - f' k (P.x n i).1 (fun b => 𝐡[n] (b + 1) i) a)) +
      ∫ y, f' k y.1 (fun b : Fin k => ampMemMean ν P.σ lam f b * P.σ y.1 +
          ∑ i, θ[n, b] i * y.2 i) a ∂ν.prod (Measure.pi fun _ : Fin K => gaussianReal 0 1) := by
    simp only [one_mul, sum_sub_distrib]
    ring
  have e' : (Fintype.card (ι n) : ℝ)⁻¹ * (∑ i : ι n, (P.x n i).2 j * 𝐦[n, k] i) =
      ((Fintype.card (ι n) : ℝ)⁻¹ * (∑ i : ι n, (P.x n i).2 j *
          f k (P.x n i).1 (fun b => 𝐡[n] (b + 1) i)) -
        ∫ y, y.2 j * f k y.1 (fun b : Fin k => ampMemMean ν P.σ lam f b * P.σ y.1 +
          ∑ i, θ[n, b] i * y.2 i) ∂ν.prod (Measure.pi fun _ : Fin K => gaussianReal 0 1)) +
      ((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i : ι n, (P.x n i).2 j *
          (P.F n k (P.x n i).1 (fun b => 𝐡[n] (b + 1) i) -
            f k (P.x n i).1 (fun b => 𝐡[n] (b + 1) i))) +
      ∫ y, y.2 j * f k y.1 (fun b : Fin k => ampMemMean ν P.σ lam f b * P.σ y.1 +
          ∑ i, θ[n, b] i * y.2 i) ∂ν.prod (Measure.pi fun _ : Fin K => gaussianReal 0 1) := by
    simp only [ampMemDrive_apply_eq, mul_sub, sum_sub_distrib]
    ring
  rw [e', h5]
  have e'' : ∑ a : Fin k, ((Fintype.card (ι n) : ℝ)⁻¹ *
        ∑ i, P.F' n k (P.x n i).1 (fun b => 𝐡[n] (b + 1) i) a) * θ[n, a] j =
      (∑ a : Fin k, θ[n, a] j * (((Fintype.card (ι n) : ℝ)⁻¹ * (∑ i : ι n, 1 * f' k (P.x n i).1
          (fun b => 𝐡[n] (b + 1) i) a) -
        ∫ y, 1 * f' k y.1 (fun b : Fin k => ampMemMean ν P.σ lam f b * P.σ y.1 +
          ∑ i, θ[n, b] i * y.2 i) a ∂ν.prod (Measure.pi fun _ : Fin K => gaussianReal 0 1)) +
      (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i : ι n, 1 * (P.F' n k (P.x n i).1
          (fun b => 𝐡[n] (b + 1) i) a - f' k (P.x n i).1 (fun b => 𝐡[n] (b + 1) i) a))) +
      ∑ a : Fin k, θ[n, a] j * ∫ y, f' k y.1 (fun b : Fin k =>
          ampMemMean ν P.σ lam f b * P.σ y.1 + ∑ i, θ[n, b] i * y.2 i) a
        ∂ν.prod (Measure.pi fun _ : Fin K => gaussianReal 0 1) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [e a]
    ring
  rw [e'']
  ring

/-- The covariances of the coefficient vectors converge to the state evolution covariances. -/
private theorem tendsto_coeff_dotProduct (ht : IsAmpTypical P ν lam R f f' B)
    (hσ : Measurable P.σ) (hR : ∀ᵐ s ∂ν, |P.σ s| ≤ R)
    (hfm : ∀ k, Measurable fun p : (Fin k → ℝ) × S => f k p.2 p.1)
    (hB : ∀ k s x, |f k s x| ≤ B k) (hlip : ∀ k, ∃ Lf : ℝ≥0, ∀ s, LipschitzWith Lf (f k s))
    {a k : ℕ} (hak : a ≤ k) (hk : k < K) (hc : IsAmpClose P ν lam f k) :
    Tendsto (fun n => θ[n, a] ⬝ᵥ θ[n, k]) atTop (𝓝 (ampMemCov ν P.σ lam f a k)) := by
  obtain ⟨La, hLa⟩ := hlip a
  obtain ⟨Lk, hLk⟩ := hlip k
  set Ψ := fun p : (Fin k → ℝ) × S =>
    f a p.2 (fun j => p.1 (Fin.castLE hak j)) * f k p.2 p.1 with hΨ
  have hΨm : Measurable Ψ :=
    ((hfm a).comp (by fun_prop : Measurable fun p : (Fin k → ℝ) × S =>
      (fun j : Fin a => p.1 (Fin.castLE hak j), p.2))).mul (hfm k)
  have hcast : LipschitzWith 1 fun (t : Fin k → ℝ) (j : Fin a) => t (Fin.castLE hak j) :=
    LipschitzWith.of_dist_le_mul fun t t' => by
      rw [NNReal.coe_one, one_mul]
      exact (dist_pi_le_iff dist_nonneg).2 fun j => dist_le_pi_dist t t' _
  have h := tendsto_average_typical ht hσ hR hfm hB hk hc (a := fun _ => 1) (Or.inl rfl)
    (Ψ := Ψ) (Or.inr (Or.inr ⟨a, hak, rfl⟩)) hΨm (C := B a * B k) (fun p => by
      rw [abs_mul]
      exact mul_le_mul (hB a _ _) (hB k _ _) (abs_nonneg _) (B a).coe_nonneg)
    (fun v => LipschitzWith.mul_of_abs_le ((hLa v).comp hcast) (hLk v)
      (fun _ => hB a _ _) fun _ => hB k _ _)
  have hE : ∫ q, 1 * Ψ (fun a => ampMemMean ν P.σ lam f a * P.σ q.1 + q.2 a, q.1)
      ∂ν.prod (multivariateGaussian 0
        (Matrix.of fun a b : Fin k => ampMemCov ν P.σ lam f a b)) =
      ampMemCov ν P.σ lam f a k := by
    simp only [one_mul]
    set G := fun p : S × (Fin (max a k) → ℝ) =>
      f a p.1 (fun j => ampMemMean ν P.σ lam f j * P.σ p.1 +
          p.2 (Fin.castLE (le_max_left a k) j)) *
        f k p.1 (fun j => ampMemMean ν P.σ lam f j * P.σ p.1 +
          p.2 (Fin.castLE (le_max_right a k) j)) with hG
    have hGm : Measurable G := by
      refine Measurable.mul ?_ ?_
      · exact (hfm a).comp (by fun_prop : Measurable fun p : S × (Fin (max a k) → ℝ) =>
          (fun j : Fin a => ampMemMean ν P.σ lam f j * P.σ p.1 +
            p.2 (Fin.castLE (le_max_left _ _) j), p.1))
      · exact (hfm k).comp (by fun_prop : Measurable fun p : S × (Fin (max a k) → ℝ) =>
          (fun j : Fin k => ampMemMean ν P.σ lam f j * P.σ p.1 +
            p.2 (Fin.castLE (le_max_right _ _) j), p.1))
    rw [ampMemCov_eq, ← integral_prod_multivariateGaussian_castLE (max_le hak le_rfl)
      (posSemidef_ampMemCov hσ hfm hB k) hGm]
    rfl
  rw [hE] at h
  have hbound (b : ℕ) (g : ∀ n, ι n → ℝ) (hg : ∀ n i, |g n i| ≤ B b) :
      ∀ᶠ n in atTop, (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, g n i ^ 2 ≤ (B b : ℝ) ^ 2 :=
    .of_forall fun n => inv_card_mul_sum_le (sq_nonneg _) fun i =>
      sq_le_sq' (abs_le.1 (hg n i)).1 (abs_le.1 (hg n i)).2
  have h1 := tendsto_average_mul_sub_of_tendstoUniformly (ht.denoiser_tendsto k)
    (z := fun n i => (fun b : Fin k => 𝐡[n] (b + 1) i, (P.x n i).1))
    (hbound a (fun n i => 𝐦[n, a] i) fun n i => ht.abs_denoiser_le _ _ _ _)
  have h2 := tendsto_average_mul_sub_of_tendstoUniformly (ht.denoiser_tendsto a)
    (z := fun n i => (fun b : Fin a => 𝐡[n] (b + 1) i, (P.x n i).1))
    (hbound k (fun n i => f k (P.x n i).1 (fun b => 𝐡[n] (b + 1) i)) fun n i => hB _ _ _)
  have h3 := (h1.add h2).add h
  rw [add_zero, zero_add] at h3
  refine h3.congr fun n => ?_
  have hdot : θ[n, a] ⬝ᵥ θ[n, k] =
      (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i : ι n, 𝐦[n, a] i * 𝐦[n, k] i :=
    dotProduct_coeff_eq (hak.trans_lt hk) hk n
  rw [hdot, ← mul_add, ← mul_add, ← sum_add_distrib, ← sum_add_distrib]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  simp only [hΨ, ampMemDrive_apply_eq, Fin.val_castLE]
  ring

/-- **State evolution along a typical realisation.** -/
theorem isAmpClose_of_isAmpTypical (ht : IsAmpTypical P ν lam R f f' B) (hσ : Measurable P.σ)
    (hR : ∀ᵐ s ∂ν, |P.σ s| ≤ R) (hfm : ∀ k, Measurable fun p : (Fin k → ℝ) × S => f k p.2 p.1)
    (hf'm : ∀ k, Measurable fun p : (Fin k → ℝ) × S => f' k p.2 p.1)
    (hB : ∀ k s x, |f k s x| ≤ B k)
    (hf : ∀ k s x, HasFDerivAt (f k s)
      (∑ a, f' k s x a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) a) x)
    (hL : ∀ k s x a, |f' k s x a| ≤ L k) (hM : ∀ k s, LipschitzWith (M k) (f' k s)) :
    ∀ k ≤ K, IsAmpClose P ν lam f k := by
  have hlip (k : ℕ) : ∃ Lf : ℝ≥0, ∀ s, LipschitzWith Lf (f k s) :=
    ⟨k * L k, fun s => lipschitzWith_of_abs_partial_le (hf k s) (hL k s)⟩
  intro k
  induction k with
  | zero => exact fun _ => isAmpClose_zero
  | succ k ih =>
    intro hk
    have hk' : k < K := hk
    have hc := ih hk'.le
    obtain ⟨Lk, hLk⟩ := hlip k
    refine ⟨fun t htk => ?_, fun a ha b hb => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 htk with h | rfl
      · exact hc.1 t h
      exact tendsto_field_succ ht hk' (tendsto_mean ht hσ hR hfm hB hk' hc hLk)
        fun j => tendsto_onsager ht hσ hR hfm hf'm hB hf hL hM hk' hc j
    have hlast (a : ℕ) (ha : a ≤ k) :=
      tendsto_coeff_dotProduct ht hσ hR hfm hB hlip ha hk' hc
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha' | rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb' | rfl
      exacts [hc.2 a ha' b hb', hlast a ha'.le]
    · rw [ampMemCov_comm hσ hfm hB]
      exact (hlast b (Nat.lt_succ_iff.1 hb)).congr fun n => dotProduct_comm _ _

end Induction

end Path

end ProbabilityTheory

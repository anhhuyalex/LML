/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AMPSecondMoment
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AMPStability
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AMPTruncation
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianMatrixNorm

/-!
# State evolution for Lipschitz denoisers

State evolution of approximate message passing with memory, for denoisers of linear growth with
bounded Lipschitz partial derivatives and pseudo-Lipschitz test functions of order `2`.

The proof truncates the denoisers at a level `T`, applies state evolution for bounded denoisers,
and controls the error of the truncation by the stability of the iteration, on the event where the
noise matrix has operator norm of order `√N`.

## Main results

* `ProbabilityTheory.tendsto_measureReal_ampMemField_goeAction_of_lipschitz`: state evolution for
  Lipschitz denoisers and pseudo-Lipschitz test functions.

## References

The theorem covers, for test functions of order `2`, the scalar case of Theorem 1 of Javanmard and
Montanari (the symmetric matrix with side information depending on the block), and its rectangular
counterpart is Theorem 1 of Bayati and Montanari. Differences: the denoisers here may use the whole
history, the matrix has a rank one spike, the side information is i.i.d. within a block with a
bounded signal, and the convergence is in probability rather than almost sure.

* M. Bayati and A. Montanari, *The dynamics of message passing on dense graphs*, IEEE Trans.
  Inform. Theory 57 (2011).
* A. Javanmard and A. Montanari, *State evolution for general approximate message passing
  algorithms, with applications to spatial coupling*, Information and Inference 2 (2013).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace NNReal Matrix Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### The operator norm of the noise -/

section Noise

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The symmetrised matrix of `G` has operator norm at most `√2` times that of `G`. -/
private theorem norm_goeMul_le (G : EuclideanSpace ℝ (ι × ι)) (q : EuclideanSpace ℝ ι) :
    ‖goeMul G q‖ ≤ √2 * ‖Matrix.of fun i j => G (i, j)‖ * ‖q‖ := by
  set A : Matrix ι ι ℝ := Matrix.of fun i j => G (i, j) with hA
  have h : goeMul G q = (√2)⁻¹ • (WithLp.toLp 2 (A *ᵥ q.ofLp) +
      WithLp.toLp 2 (Aᴴ *ᵥ q.ofLp) : EuclideanSpace ℝ ι) := by
    ext i
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, star_trivial, hA, Matrix.of_apply, ← sum_add_distrib,
      ← add_mul, div_eq_inv_mul]
  have h1 : ‖(WithLp.toLp 2 (A *ᵥ q.ofLp) : EuclideanSpace ℝ ι)‖ ≤ ‖A‖ * ‖q‖ :=
    Matrix.l2_opNorm_mulVec A q
  have h2 : ‖(WithLp.toLp 2 (Aᴴ *ᵥ q.ofLp) : EuclideanSpace ℝ ι)‖ ≤ ‖A‖ * ‖q‖ :=
    (Matrix.l2_opNorm_mulVec Aᴴ q).trans_eq (by rw [Matrix.l2_opNorm_conjTranspose])
  have hs : (√2)⁻¹ * 2 = √2 := by rw [inv_mul_eq_div, Real.div_sqrt]
  rw [h, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2))
    (by positivity)).trans_eq ?_
  linear_combination (‖A‖ * ‖q‖) * hs

/-- The noise map is Lipschitz if the noise matrix has operator norm of order `√N`. -/
private theorem norm_goeAction_sub_le {L : ℝ} (hL : 0 ≤ L) {G : EuclideanSpace ℝ (ι × ι)}
    (hG : ‖Matrix.of fun i j => G (i, j)‖ ≤ L * √(Fintype.card ι))
    (m m' : ℕ → EuclideanSpace ℝ ι) (k : ℕ) :
    ‖goeAction G k m - goeAction G k m'‖ ≤ √2 * L * ‖m k - m' k‖ := by
  have hsub : goeMul G (m k) - goeMul G (m' k) = goeMul G (m k - m' k) := by
    ext i
    simp only [PiLp.sub_apply, div_sub_div_same, ← sum_sub_distrib, mul_sub]
  rw [finrank_euclideanSpace, ← smul_sub, hsub, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((norm_goeMul_le G _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG (by positivity))
      (norm_nonneg _))) (by positivity)).trans ?_
  have h : (√(Fintype.card ι : ℝ))⁻¹ * √(Fintype.card ι) ≤ 1 := inv_mul_le_one_of_le₀ le_rfl
    (Real.sqrt_nonneg _)
  refine le_trans (le_of_eq (by ring)) (mul_le_of_le_one_right
    (show 0 ≤ √2 * L * ‖m k - m' k‖ by positivity) h)

end Noise

/-- The operator norm of the noise matrix is of order `√N` with high probability. -/
private theorem exists_tendsto_measureReal_opNorm_gt {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    [∀ n, DecidableEq (ι n)] (hι : Tendsto (fun n => Fintype.card (ι n)) atTop atTop) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun n => (stdGaussian (EuclideanSpace ℝ (ι n × ι n))).real
      {G | L * √(Fintype.card (ι n)) < ‖Matrix.of fun i j => G (i, j)‖}) atTop (𝓝 0) := by
  obtain ⟨L, hL0, hL⟩ := exists_measureReal_l2_opNorm_gaussian_gt_le_exp 1
  refine ⟨L, hL0, squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_)
    (show Tendsto (fun n => L * Real.exp (-(Fintype.card (ι n) : ℝ))) atTop (𝓝 0) by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.comp hι)).const_mul L)⟩
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (ι n × ι n → ℝ))
      (Measure.pi fun _ => gaussianReal 0 1) (stdGaussian (EuclideanSpace ℝ (ι n × ι n))) :=
    ⟨(MeasurableEquiv.toLp 2 _).measurable, map_pi_eq_stdGaussian⟩
  have h2 := h1.comp (measurePreserving_curry_symm fun (_ : ι n) (_ : ι n) => gaussianReal 0 1)
  rw [measureReal_def, ← h2.measure_preimage_emb
    ((MeasurableEquiv.curry (ι n) (ι n) ℝ).symm.trans
      (MeasurableEquiv.toLp 2 _)).measurableEmbedding, ← measureReal_def]
  exact hL (ι n) (ι n) (by rw [one_mul])

/-! ### State evolution of the truncated denoisers along the level of truncation -/

section Level

variable {S : Type*} [MeasurableSpace S]
  {f : ∀ k, S → (Fin k → ℝ) → ℝ} {f' : ∀ k, S → (Fin k → ℝ) → Fin k → ℝ} {C L M : ℕ → ℝ≥0}
  {ν : Measure S} [IsProbabilityMeasure ν] {σ : S → ℝ} {R lam : ℝ} {K : ℕ}

/-- The truncated denoiser at the level `t + 1`. -/
local notation "g[" t "]" => fun k s x =>
  ((t : ℕ) + 1 : ℝ) * Real.arctan (f k s x / ((t : ℕ) + 1 : ℝ))

/-- The covariance matrix of the first `K` state evolution noises. -/
local notation "Γ[" f "]" => multivariateGaussian 0
  (Matrix.of fun a a' : Fin K => ampMemCov ν σ lam f a a')

/-- The state evolution approximation of the iterates. -/
local notation "X[" f "]" q:max => fun a : Fin K =>
  ampMemMean ν σ lam f a * σ (Prod.fst q) + (Prod.snd q) a

/-- The test function `∑ j, r (f j (x₁, …, x_j)) ^ 2` of the history has quadratic growth and is
pseudo-Lipschitz, uniformly over the `1`-Lipschitz functions `r` with `|r u| ≤ |u|`. -/
private theorem exists_pseudoLipschitz_history (h : IsAmpLipschitzDenoisers f f' C L M) (K : ℕ) :
    ∃ Cq : ℝ, 0 ≤ Cq ∧ ∃ Lq : ℝ≥0, ∀ r : ℝ → ℝ, (∀ u v, |r u - r v| ≤ |u - v|) →
      (∀ u, |r u| ≤ |u|) →
      (∀ (x : Fin K → ℝ) s, |∑ j : Fin K, r (f j s fun a => x (Fin.castLE j.isLt.le a)) ^ 2| ≤
        Cq * (1 + ∑ a, x a ^ 2)) ∧
      ∀ (x x' : Fin K → ℝ) s, |∑ j : Fin K, r (f j s fun a => x (Fin.castLE j.isLt.le a)) ^ 2 -
          ∑ j : Fin K, r (f j s fun a => x' (Fin.castLE j.isLt.le a)) ^ 2| ≤
        Lq * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖ := by
  refine ⟨∑ j : Fin K, (2 * (C j : ℝ) ^ 2 + 2 * (((j : ℕ) * L j : ℝ≥0) : ℝ) ^ 2), by positivity,
    ∑ j : Fin K, (j : ℕ) * L j * (2 * C j + (j : ℕ) * L j), fun r hr hr0 => ?_⟩
  have hcomp (j : Fin K) (x : Fin K → ℝ) : ‖fun a => x (Fin.castLE j.isLt.le a)‖ ≤ ‖x‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ => norm_le_pi_norm x _
  have h1 := pseudoLipschitz_sum_sq (A := Fin K) (S := S)
    (u := fun (j : Fin K) p => r (f j p.2 fun a => p.1 (Fin.castLE j.isLt.le a)))
    (α := fun j => C j) (β := fun j => (j : ℕ) * L j)
    (fun j x s => (hr0 _).trans ((h.abs_le _ _ _).trans (by
      push_cast
      gcongr
      exact hcomp j x)))
    (fun j x x' s => by
      have h2 := (h.lipschitzWith j s).dist_le_mul (fun a => x (Fin.castLE j.isLt.le a))
        (fun a => x' (Fin.castLE j.isLt.le a))
      rw [Real.dist_eq, dist_eq_norm] at h2
      exact (hr _ _).trans (h2.trans (mul_le_mul_of_nonneg_left (hcomp j (x - x'))
        (NNReal.coe_nonneg _))))
  exact ⟨fun x s => h1.1 x s, fun x x' s => h1.2 x x' s⟩

/-- The state evolution values of the truncated denoisers converge to those of the Lipschitz
denoisers, also for test functions which depend on the level. -/
private theorem tendsto_integral_ampStateEvolution (h : IsAmpLipschitzDenoisers f f' C L M)
    (hσ : Measurable σ) (hR : ∀ᵐ s ∂ν, |σ s| ≤ R) {Ψ : ℕ → (Fin K → ℝ) × S → ℝ}
    {Ψ₀ : (Fin K → ℝ) × S → ℝ} (hΨ : ∀ t, Measurable (Ψ t)) (hΨ₀ : Measurable Ψ₀) {D : ℝ}
    (hD : 0 ≤ D) (hΨD : ∀ t x s, |Ψ t (x, s)| ≤ D * (1 + ∑ a, x a ^ 2))
    (hlim : ∀ s (x : ℕ → Fin K → ℝ) x₀, Tendsto x atTop (𝓝 x₀) →
      Tendsto (fun t => Ψ t (x t, s)) atTop (𝓝 (Ψ₀ (x₀, s)))) :
    Tendsto (fun t => ∫ q, Ψ t (X[g[t]] q, q.1) ∂ν.prod Γ[g[t]]) atTop
      (𝓝 (∫ q, Ψ₀ (X[f] q, q.1) ∂ν.prod Γ[f])) := by
  obtain ⟨hC, hμ⟩ := h.tendsto_ampMemCov_truncation (ν := ν) (lam := lam) hσ hR K
  have hμv : Tendsto (fun t (a : Fin K) => ampMemMean ν σ lam (g[t]) a) atTop
      (𝓝 fun a : Fin K => ampMemMean ν σ lam f a) := tendsto_pi_nhds.2 fun a => hμ a a.isLt
  obtain ⟨m, hm⟩ := hμv.norm.bddAbove_range
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm ⟨0, rfl⟩)
  have hmeas (μ : Fin K → ℝ) : Measurable fun q : S × EuclideanSpace ℝ (Fin K) =>
      ((fun a => μ a * σ q.1 + q.2 a), q.1) := by fun_prop
  refine tendsto_integral_prod_multivariateGaussian
    (F := fun t q => Ψ t (X[g[t]] q, q.1)) (F₀ := fun q => Ψ₀ (X[f] q, q.1))
    (fun t => posSemidef_ampMemCov (ν := ν) (lam := lam) hσ
      (fun k => (h.isAmpMemParameters_truncation (lam := lam) tendsto_const_nhds
        (T := (t : ℝ) + 1) (by positivity)).measurable 0 k)
      ((h.isAmpMemParameters_truncation (lam := lam) tendsto_const_nhds
        (T := (t : ℝ) + 1) (by positivity)).abs_le 0) K)
    (h.posSemidef_ampMemCov hσ hR K)
    (tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => hC a a.isLt b b.isLt)
    (fun t => ((hΨ t).comp (hmeas _)).stronglyMeasurable)
    (hΨ₀.comp (hmeas _)).stronglyMeasurable
    (D := D * (3 + 2 * K * (m * |R|) ^ 2)) (p := 2) ?_ fun s z z₀ hz => ?_
  · filter_upwards [hR] with s hs t z
    have h1 (a : Fin K) : (ampMemMean ν σ lam (g[t]) a * σ s + z a) ^ 2 ≤
        2 * (m * |R|) ^ 2 + 2 * z a ^ 2 := by
      have h2 : |ampMemMean ν σ lam (g[t]) a * σ s| ≤ m * |R| := by
        rw [abs_mul]
        exact mul_le_mul ((norm_le_pi_norm _ a).trans (hm ⟨t, rfl⟩))
          (hs.trans (le_abs_self R)) (abs_nonneg _) hm0
      refine add_sq_le.trans ?_
      rw [mul_add, ← sq_abs (_ * _)]
      gcongr
    have h3 : ∑ a : Fin K, (ampMemMean ν σ lam (g[t]) a * σ s + z a) ^ 2 ≤
        2 * K * (m * |R|) ^ 2 + 2 * ‖z‖ ^ 2 := by
      refine (sum_le_sum fun a _ => h1 a).trans_eq ?_
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum,
        EuclideanSpace.real_norm_sq_eq]
      ring
    rw [Real.norm_eq_abs, mul_assoc]
    refine (hΨD _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hD)
    nlinarith [sq_nonneg ‖z‖, mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) K)
      (sq_nonneg (m * |R|))) (sq_nonneg ‖z‖)]
  · refine hlim s _ _ (tendsto_pi_nhds.2 fun a => ?_)
    exact ((hμ a a.isLt).mul_const _).add
      (((PiLp.continuous_apply 2 _ a).tendsto _).comp hz)

/-- The state evolution values of the squares of the history and of its denoised values converge
along the truncations. -/
private theorem tendsto_integral_ampStateEvolution_history
    (h : IsAmpLipschitzDenoisers f f' C L M) (hσ : Measurable σ) (hR : ∀ᵐ s ∂ν, |σ s| ≤ R) :
    Tendsto (fun t : ℕ => ∫ q, (∑ a, (X[g[t]] q) a ^ 2 + ∑ j : Fin K,
        f j q.1 (fun a => (X[g[t]] q) (Fin.castLE j.isLt.le a)) ^ 2) ∂ν.prod Γ[g[t]]) atTop
      (𝓝 (∫ q, (∑ a, (X[f] q) a ^ 2 + ∑ j : Fin K,
        f j q.1 (fun a => (X[f] q) (Fin.castLE j.isLt.le a)) ^ 2) ∂ν.prod Γ[f])) := by
  obtain ⟨Cq, hCq, Lq, hq⟩ := exists_pseudoLipschitz_history h K
  have hcont (s : S) (j : Fin K) : Continuous fun x : Fin K → ℝ =>
      f j s fun a => x (Fin.castLE j.isLt.le a) :=
    (h.lipschitzWith j s).continuous.comp (by fun_prop)
  have hmeas (j : Fin K) : Measurable fun p : (Fin K → ℝ) × S =>
      f j p.2 fun a => p.1 (Fin.castLE j.isLt.le a) := by
    exact (h.measurable j).comp ((by fun_prop : Measurable fun p : (Fin K → ℝ) × S =>
      fun a : Fin j => p.1 (Fin.castLE j.isLt.le a)).prodMk measurable_snd)
  refine tendsto_integral_ampStateEvolution (ν := ν) (lam := lam) (K := K) h hσ hR
    (Ψ := fun _ p => ∑ a, p.1 a ^ 2 +
      ∑ j : Fin K, f j p.2 (fun a => p.1 (Fin.castLE j.isLt.le a)) ^ 2)
    (Ψ₀ := fun p => ∑ a, p.1 a ^ 2 +
      ∑ j : Fin K, f j p.2 (fun a => p.1 (Fin.castLE j.isLt.le a)) ^ 2)
    (fun _ => (by fun_prop : Measurable fun p : (Fin K → ℝ) × S => ∑ a, p.1 a ^ 2).add
      (Finset.measurable_fun_sum _ fun j _ => (hmeas j).pow_const 2))
    ((by fun_prop : Measurable fun p : (Fin K → ℝ) × S => ∑ a, p.1 a ^ 2).add
      (Finset.measurable_fun_sum _ fun j _ => (hmeas j).pow_const 2))
    (D := 1 + Cq) (by positivity)
    (fun _ x s => by
      have h1 := (hq id (fun _ _ => le_rfl) fun _ => le_rfl).1 x s
      have h2 : 0 ≤ ∑ a, x a ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg h2]
      simp only [id_eq] at h1
      linarith)
    (fun s x x₀ hx => by
      refine Tendsto.add ?_ (tendsto_finsetSum _ fun j _ =>
        (((hcont s j).tendsto x₀).comp hx).pow 2)
      exact tendsto_finsetSum _ fun a _ => ((tendsto_pi_nhds.1 hx) a).pow 2)

/-- **The choice of the level of truncation:** at a large enough level, the state evolution
values of the truncation error, of the second moments and of the test function are close to their
limits. -/
private theorem exists_truncation_level (h : IsAmpLipschitzDenoisers f f' C L M)
    (hσ : Measurable σ) (hR : ∀ᵐ s ∂ν, |σ s| ≤ R) {ψ : (Fin K → ℝ) × S → ℝ}
    (hψm : Measurable ψ) {Cψ : ℝ} (hC : 0 ≤ Cψ)
    (hψC : ∀ x v, |ψ (x, v)| ≤ Cψ * (1 + ∑ a, x a ^ 2)) {Lψ : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖)
    (B : ℝ) {e ε : ℝ} (he : 0 < e) (hε : 0 < ε) :
    ∃ t : ℕ, (∫ q, ∑ j : Fin K, (f j q.1 (fun a => (X[g[t]] q) (Fin.castLE j.isLt.le a)) -
          ((t : ℝ) + 1) * Real.arctan (f j q.1 (fun a => (X[g[t]] q) (Fin.castLE j.isLt.le a)) /
            ((t : ℝ) + 1))) ^ 2 ∂ν.prod Γ[g[t]]) < e ^ 2 / 8 ∧
      (∫ q, (∑ a, (X[g[t]] q) a ^ 2 + ∑ j : Fin K,
          f j q.1 (fun a => (X[g[t]] q) (Fin.castLE j.isLt.le a)) ^ 2) ∂ν.prod Γ[g[t]]) <
        (∫ q, (∑ a, (X[f] q) a ^ 2 + ∑ j : Fin K,
          f j q.1 (fun a => (X[f] q) (Fin.castLE j.isLt.le a)) ^ 2) ∂ν.prod Γ[f]) + 1 / 2 ∧
      |(∫ q, ψ (X[g[t]] q, q.1) ∂ν.prod Γ[g[t]]) - ∫ q, ψ (X[f] q, q.1) ∂ν.prod Γ[f]| < ε ∧
      (∑ k ∈ range K, (L k : ℝ)) * B / ((t : ℝ) + 1) ^ 2 ≤ e := by
  obtain ⟨Cq, hCq, Lq, hq⟩ := exists_pseudoLipschitz_history h K
  have hcont (s : S) (j : Fin K) : Continuous fun x : Fin K → ℝ =>
      f j s fun a => x (Fin.castLE j.isLt.le a) :=
    (h.lipschitzWith j s).continuous.comp (by fun_prop)
  have hmeas (j : Fin K) : Measurable fun p : (Fin K → ℝ) × S =>
      f j p.2 fun a => p.1 (Fin.castLE j.isLt.le a) := by
    exact (h.measurable j).comp ((by fun_prop : Measurable fun p : (Fin K → ℝ) × S =>
      fun a : Fin j => p.1 (Fin.castLE j.isLt.le a)).prodMk measurable_snd)
  have htr (t : ℕ) (u : ℝ) : |u - ((t : ℝ) + 1) * Real.arctan (u / ((t : ℝ) + 1))| ≤ |u| :=
    Real.abs_sub_mul_arctan_div_le_abs (by positivity) u
  have hE := tendsto_integral_ampStateEvolution (ν := ν) (lam := lam) (K := K) h hσ hR
    (Ψ := fun t p => ∑ j : Fin K, (f j p.2 (fun a => p.1 (Fin.castLE j.isLt.le a)) -
      ((t : ℝ) + 1) * Real.arctan (f j p.2 (fun a => p.1 (Fin.castLE j.isLt.le a)) /
        ((t : ℝ) + 1))) ^ 2) (Ψ₀ := fun _ => 0)
    (fun t => Finset.measurable_fun_sum _ fun j _ => ((hmeas j).sub
      ((Real.continuous_arctan.measurable.comp ((hmeas j).div_const _)).const_mul _)).pow_const 2)
    measurable_const hCq
    (fun t x s => (hq _ (fun u v => Real.abs_sub_mul_arctan_div_sub_le (by positivity) u v)
      (htr t)).1 x s)
    (fun s x x₀ hx => by
      have h1 (j : Fin K) := ((hcont s j).tendsto x₀).comp hx
      have h2 := tendsto_finsetSum univ fun j (_ : j ∈ univ) =>
        ((h1 j).sub (Real.tendsto_mul_arctan_div (h1 j))).pow 2
      simpa using h2)
  have hW := tendsto_integral_ampStateEvolution_history (ν := ν) (lam := lam) (K := K) h hσ hR
  have hP := tendsto_integral_ampStateEvolution (ν := ν) (lam := lam) (K := K) h hσ hR
    (Ψ := fun _ => ψ) (Ψ₀ := ψ) (fun _ => hψm) hψm hC (fun _ => hψC)
    fun s x x₀ hx => tendsto_apply_of_pseudoLipschitz hψL s hx
  have hT : Tendsto (fun t : ℕ => (∑ k ∈ range K, (L k : ℝ)) * B / ((t : ℝ) + 1) ^ 2) atTop
      (𝓝 0) := tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  rw [integral_zero] at hE
  exact ((hE.eventually_lt_const (by positivity)).and ((hW.eventually_lt_const
    (lt_add_of_pos_right _ (by norm_num))).and ((Metric.tendsto_nhds.1 hP ε hε).and
      (hT.eventually_le_const he)))).exists

end Level

/-! ### The comparison of the two iterations -/

section Compare

variable {ι S : Type*} [Fintype ι]
  {f : ∀ k, S → (Fin k → ℝ) → ℝ} {f' : ∀ k, S → (Fin k → ℝ) → Fin k → ℝ}
  [MeasurableSpace S] {C L M : ℕ → ℝ≥0} {K : ℕ}

/-- On a history whose squares and truncation errors are small on average, the truncated
denoisers and their derivatives are close to the Lipschitz ones. -/
private theorem average_truncation_error_le (h : IsAmpLipschitzDenoisers f f' C L M)
    {s : ι → S} {y : ι → Fin K → ℝ} {B e T Λ : ℝ} (hT : 0 < T) (he : 0 ≤ e)
    (hBΛ : √B ≤ Λ) (hB : 0 ≤ B) (hLT : (∑ k ∈ range K, (L k : ℝ)) * B / T ^ 2 ≤ e)
    (hW : ∀ j : Fin K, (Fintype.card ι : ℝ)⁻¹ *
      ∑ i, f j (s i) (fun a => y i (Fin.castLE j.isLt.le a)) ^ 2 ≤ B)
    (hE : ∀ j : Fin K, (Fintype.card ι : ℝ)⁻¹ *
      ∑ i, (f j (s i) (fun a => y i (Fin.castLE j.isLt.le a)) - T * Real.arctan
        (f j (s i) (fun a => y i (Fin.castLE j.isLt.le a)) / T)) ^ 2 ≤ e ^ 2) (j : Fin K) :
    let z := fun i => fun a : Fin j => y i (Fin.castLE j.isLt.le a)
    ‖WithLp.toLp 2 fun i => T * Real.arctan (f j (s i) (z i) / T)‖ ≤ Λ * √(Fintype.card ι) ∧
      ‖(WithLp.toLp 2 fun i => f j (s i) (z i)) -
          WithLp.toLp 2 fun i => T * Real.arctan (f j (s i) (z i) / T)‖ ≤
        e * √(Fintype.card ι) ∧
      ∀ a : Fin j, (Fintype.card ι : ℝ)⁻¹ * ∑ i, |f' j (s i) (z i) a -
        (1 + (f j (s i) (z i) / T) ^ 2)⁻¹ * f' j (s i) (z i) a| ≤ e := by
  intro z
  refine ⟨?_, ?_, fun a => ?_⟩
  · refine (EuclideanSpace.norm_toLp_le_of_average_sq_le (Real.sqrt_nonneg B) ?_).trans
      (mul_le_mul_of_nonneg_right hBΛ (Real.sqrt_nonneg _))
    rw [Real.sq_sqrt hB]
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)).trans (hW j)
    exact sq_le_sq.2 (Real.abs_mul_arctan_div_le_abs hT _)
  · exact EuclideanSpace.norm_toLp_le_of_average_sq_le he (hE j)
  · have h1 (i : ι) : |f' j (s i) (z i) a -
        (1 + (f j (s i) (z i) / T) ^ 2)⁻¹ * f' j (s i) (z i) a| ≤
          L j / T ^ 2 * f j (s i) (z i) ^ 2 := by
      set u := (f j (s i) (z i) / T) ^ 2 with hu
      have hu0 : 0 ≤ u := sq_nonneg _
      have h2 : 1 - (1 + u)⁻¹ = u * (1 + u)⁻¹ := by field_simp; ring
      have h3 : 0 ≤ u * (1 + u)⁻¹ := by positivity
      have h4 : u * (1 + u)⁻¹ ≤ u :=
        mul_le_of_le_one_right hu0 (inv_le_one_of_one_le₀ (le_add_of_nonneg_right hu0))
      rw [← one_sub_mul, h2, abs_mul, abs_of_nonneg h3]
      refine (mul_le_mul h4 (h.abs_deriv_le _ _ _ _) (abs_nonneg _) hu0).trans_eq ?_
      rw [hu, div_pow]
      ring
    have hL : (L j : ℝ) ≤ ∑ k ∈ range K, (L k : ℝ) :=
      single_le_sum (f := fun k => (L k : ℝ)) (fun k _ => (L k).coe_nonneg) (mem_range.2 j.isLt)
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h1 i) (by positivity)).trans ?_
    rw [← mul_sum, mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (hW j) (by positivity)).trans (le_trans ?_ hLT)
    rw [div_mul_eq_mul_div]
    gcongr

/-- **The iterates of the Lipschitz and truncated denoisers are close** when the noise map is
Lipschitz, the signal is bounded, and the history of the truncated iteration has small squares and
truncation errors on average. -/
private theorem norm_ampMemField_truncation_sub_le (h : IsAmpLipschitzDenoisers f f' C L M)
    {s : ι → S} {lam B e T Λ : ℝ} {v : EuclideanSpace ℝ ι}
    {A : ℕ → (ℕ → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι} (hT : 0 < T) (he : 0 ≤ e)
    (hΛ : 0 ≤ Λ) (hBΛ : √B ≤ Λ) (hB : 0 ≤ B) (hlam : √lam ≤ Λ)
    (hfΛ : ∑ k ∈ range K, ((k : ℝ) * L k + L k + M k) ≤ Λ)
    (hv : ‖v‖ ≤ Λ * √(Fintype.card ι))
    (hA : ∀ m m' k, ‖A k m - A k m'‖ ≤ Λ * ‖m k - m' k‖)
    (hLT : (∑ k ∈ range K, (L k : ℝ)) * B / T ^ 2 ≤ e) {y : ι → Fin K → ℝ}
    (hy : ∀ i a, y i a = ampMemField lam (fun k i x => T * Real.arctan (f k (s i) x / T))
      (fun k i x a => (1 + (f k (s i) x / T) ^ 2)⁻¹ * f' k (s i) x a) A v (a + 1) i)
    (hW : ∀ j : Fin K, (Fintype.card ι : ℝ)⁻¹ *
      ∑ i, f j (s i) (fun a => y i (Fin.castLE j.isLt.le a)) ^ 2 ≤ B)
    (hE : ∀ j : Fin K, (Fintype.card ι : ℝ)⁻¹ *
      ∑ i, (f j (s i) (fun a => y i (Fin.castLE j.isLt.le a)) - T * Real.arctan
        (f j (s i) (fun a => y i (Fin.castLE j.isLt.le a)) / T)) ^ 2 ≤ e ^ 2)
    {k : ℕ} (hk : k ≤ K) :
    ‖ampMemField lam (fun k i => f k (s i)) (fun k i => f' k (s i)) A v k -
        ampMemField lam (fun k i x => T * Real.arctan (f k (s i) x / T))
          (fun k i x a => (1 + (f k (s i) x / T) ^ 2)⁻¹ * f' k (s i) x a) A v k‖ ≤
      (2 + 2 * ((Λ + Λ ^ 3 + 2 * K * Λ) * (Λ * K + 1))) ^ K * e * √(Fintype.card ι) := by
  have hsum (j : ℕ) (hj : j < K) : (j : ℝ) * L j ≤ Λ ∧ (L j : ℝ) ≤ Λ ∧ (M j : ℝ) ≤ Λ := by
    have h1 := (single_le_sum (f := fun k : ℕ => (k : ℝ) * L k + L k + M k)
      (fun _ _ => by positivity) (mem_range.2 hj)).trans hfΛ
    have h2 : (0 : ℝ) ≤ j * L j := by positivity
    have h3 := (L j).coe_nonneg
    have h4 := (M j).coe_nonneg
    exact ⟨by linarith, by linarith, by linarith⟩
  have hyg (j : Fin K) := average_truncation_error_le h hT he hBΛ hB hLT hW hE j
  have hys : ∀ (j : ℕ) (i : ι) (hj : j ≤ K),
      (fun a : Fin j => ampMemField lam (fun k i x => T * Real.arctan (f k (s i) x / T))
        (fun k i x a => (1 + (f k (s i) x / T) ^ 2)⁻¹ * f' k (s i) x a) A v (a + 1) i) =
      fun a => y i (Fin.castLE hj a) := fun j i hj => funext fun a => (hy i (Fin.castLE hj a)).symm
  refine norm_ampMemField_sub_le hΛ he hlam hv hA (fun k hk i x z => ?_)
    (fun k hk i x j => (h.abs_deriv_le _ _ _ _).trans (hsum k hk).2.1)
    (fun k hk i x z j => ?_) (fun j hj => ?_) (fun j hj => ?_) (fun k hk j => ?_) hk
  · have h1 := (h.lipschitzWith k (s i)).dist_le_mul x z
    rw [Real.dist_eq, dist_eq_norm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (hsum k hk).1)
      (norm_nonneg _))
  · have h1 := (h.lipschitzWith_deriv k (s i)).dist_le_mul x z
    rw [dist_eq_norm, dist_eq_norm] at h1
    exact ((norm_le_pi_norm (f' k (s i) x - f' k (s i) z) j).trans h1).trans
      (mul_le_mul_of_nonneg_right (hsum k hk).2.2 (norm_nonneg _))
  · simp only [fun i => hys j i hj.le]
    exact (hyg ⟨j, hj⟩).1
  · simp only [fun i => hys j i hj.le]
    exact (hyg ⟨j, hj⟩).2.1
  · simp only [fun i => hys k i hk.le]
    exact (hyg ⟨k, hk⟩).2.2 j

/-- **The averages of the Lipschitz iterates are close to the state evolution value** on the
event where the noise map is Lipschitz, the signal is bounded and the truncated iteration has
small squares and truncation errors and is close to its own state evolution. -/
private theorem abs_average_ampMemField_sub_lt (h : IsAmpLipschitzDenoisers f f' C L M)
    {s : ι → S} {lam B e T Λ ε I I' : ℝ} {v : EuclideanSpace ℝ ι}
    {A : ℕ → (ℕ → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι} (hT : 0 < T) (he : 0 ≤ e)
    (hΛ : 0 ≤ Λ) (hBΛ : √B ≤ Λ) (hB : 0 ≤ B) (hlam : √lam ≤ Λ)
    (hfΛ : ∑ k ∈ range K, ((k : ℝ) * L k + L k + M k) ≤ Λ)
    (hv : ‖v‖ ≤ Λ * √(Fintype.card ι))
    (hA : ∀ m m' k, ‖A k m - A k m'‖ ≤ Λ * ‖m k - m' k‖)
    (hLT : (∑ k ∈ range K, (L k : ℝ)) * B / T ^ 2 ≤ e) {y : ι → Fin K → ℝ}
    (hy : ∀ i a, y i a = ampMemField lam (fun k i x => T * Real.arctan (f k (s i) x / T))
      (fun k i x a => (1 + (f k (s i) x / T) ^ 2)⁻¹ * f' k (s i) x a) A v (a + 1) i)
    (hW : (Fintype.card ι : ℝ)⁻¹ * ∑ i, (∑ a, y i a ^ 2 +
      ∑ j : Fin K, f j (s i) (fun a => y i (Fin.castLE j.isLt.le a)) ^ 2) ≤ B)
    (hE : (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∑ j : Fin K,
      (f j (s i) (fun a => y i (Fin.castLE j.isLt.le a)) - T * Real.arctan
        (f j (s i) (fun a => y i (Fin.castLE j.isLt.le a)) / T)) ^ 2 ≤ e ^ 2)
    {ψ : (Fin K → ℝ) × S → ℝ} {Lψ : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖)
    (hsmall : √K * ((2 + 2 * ((Λ + Λ ^ 3 + 2 * K * Λ) * (Λ * K + 1))) ^ K * e) ≤ 1)
    (hεe : Lψ * √(3 * (2 + 4 * B)) *
      (√K * ((2 + 2 * ((Λ + Λ ^ 3 + 2 * K * Λ) * (Λ * K + 1))) ^ K * e)) ≤ ε / 3)
    (h2 : |(Fintype.card ι : ℝ)⁻¹ * ∑ i, ψ (y i, s i) - I'| < ε / 3) (h3 : |I' - I| < ε / 3) :
    |(Fintype.card ι : ℝ)⁻¹ * ∑ i, ψ (fun a => ampMemField lam (fun k i => f k (s i))
      (fun k i => f' k (s i)) A v (a + 1) i, s i) - I| < ε := by
  set c := (2 + 2 * ((Λ + Λ ^ 3 + 2 * K * Λ) * (Λ * K + 1))) ^ K
  have hc : 0 ≤ c := by positivity
  have hmono {u w : ι → ℝ} (huw : ∀ i, u i ≤ w i) {a : ℝ}
      (hw : (Fintype.card ι : ℝ)⁻¹ * ∑ i, w i ≤ a) : (Fintype.card ι : ℝ)⁻¹ * ∑ i, u i ≤ a :=
    (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => huw i) (by positivity)).trans hw
  have hdist (a : Fin K) := norm_ampMemField_truncation_sub_le h (K := K) hT he hΛ hBΛ hB hlam
    hfΛ hv hA hLT hy
    (fun j => hmono (fun i => (single_le_sum (f := fun j : Fin K =>
      f j (s i) (fun a => y i (Fin.castLE j.isLt.le a)) ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ j)).trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _))) hW)
    (fun j => hmono (fun i => single_le_sum (f := fun j : Fin K =>
      (f j (s i) (fun a => y i (Fin.castLE j.isLt.le a)) - T * Real.arctan
        (f j (s i) (fun a => y i (Fin.castLE j.isLt.le a)) / T)) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ j)) hE) (k := a + 1) a.isLt
  have hy' (a : Fin K) : (fun i => y i a) = fun i =>
      ampMemField lam (fun k i x => T * Real.arctan (f k (s i) x / T))
        (fun k i x a => (1 + (f k (s i) x / T) ^ 2)⁻¹ * f' k (s i) x a) A v (a + 1) i :=
    funext fun i => hy i a
  have h1 := abs_average_sub_le_of_norm_sub_le hψL
    (fun a : Fin K => ampMemField lam (fun k i => f k (s i)) (fun k i => f' k (s i)) A v (a + 1))
    (fun a : Fin K => WithLp.toLp 2 fun i => y i a) s hB (d := c * e) (by positivity)
    (by rwa [Fintype.card_fin])
    (by
      refine le_trans (le_of_eq ?_) (hmono (fun i => le_add_of_nonneg_right
        (sum_nonneg fun _ _ => sq_nonneg _)) hW)
      rfl)
    (fun a => by rw [hy' a, WithLp.toLp_ofLp]; exact hdist a)
  rw [Fintype.card_fin] at h1
  refine (abs_sub_le _ ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ψ (y i, s i)) _).trans_lt ?_
  have h4 := abs_sub_le ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ψ (y i, s i)) I' I
  linarith [h1.trans hεe]

end Compare

/-! ### State evolution -/

/-- An average of numbers which are at most `B` is at most `B`. -/
private theorem average_le_of_forall_le {ι : Type*} [Fintype ι] {u : ι → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, u i ≤ B) : (Fintype.card ι : ℝ)⁻¹ * ∑ i, u i ≤ B := by
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h i) (by positivity)).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_of_le_one_left hB inv_mul_le_one

/-- A small positive number which is small against two constants. -/
private theorem exists_pos_mul_le_mul_le (a b : ℝ) {c d : ℝ} (hc : 0 < c)
    (hd : 0 < d) : ∃ e : ℝ, 0 < e ∧ a * e ≤ c ∧ b * e ≤ d := by
  have h : ∀ᶠ e in 𝓝[>] (0 : ℝ), a * e ≤ c ∧ b * e ≤ d := by
    refine nhdsWithin_le_nhds (Filter.Eventually.and ?_ ?_)
    · exact ((continuous_const_mul a).tendsto' 0 0 (mul_zero a)).eventually_le_const hc
    · exact ((continuous_const_mul b).tendsto' 0 0 (mul_zero b)).eventually_le_const hd
  obtain ⟨e, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨e, h2, h1⟩

/-- A set covered by four events, the first depending on the noise only, outside a null set. -/
private theorem measureReal_le_of_subset_union₄ {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ] {ν : Measure β}
    [IsProbabilityMeasure ν] {s : Set (α × β)} {t : Set β} {u v w : Set (α × β)}
    {P : α × β → Prop} (h : ∀ p ∈ s, p.2 ∉ t → p ∉ u → p ∉ v → p ∉ w → P p → False)
    (hP : ∀ᵐ p ∂μ.prod ν, P p) :
    (μ.prod ν).real s ≤ ν.real t + (μ.prod ν).real u + (μ.prod ν).real v +
      (μ.prod ν).real w := by
  have h1 : (μ.prod ν).real (Set.univ ×ˢ t) = ν.real t := by
    rw [measureReal_prod_prod, probReal_univ, one_mul]
  have h2 : (μ.prod ν).real {p | ¬P p} = 0 := by rw [measureReal_def, ae_iff.1 hP]; rfl
  have h3 : s ⊆ Set.univ ×ˢ t ∪ u ∪ v ∪ w ∪ {p | ¬P p} := by
    intro p hp
    by_contra hc
    simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, true_and, Set.mem_ofPred_eq, not_or,
      not_not] at hc
    exact h p hp hc.1.1.1.1 hc.1.1.1.2 hc.1.1.2 hc.1.2 hc.2
  have h4 := measureReal_mono (μ := μ.prod ν) h3
  have h5 := measureReal_union_le (μ := μ.prod ν) (Set.univ ×ˢ t ∪ u ∪ v ∪ w) {p | ¬P p}
  have h6 := measureReal_union_le (μ := μ.prod ν) (Set.univ ×ˢ t ∪ u ∪ v) w
  have h7 := measureReal_union_le (μ := μ.prod ν) (Set.univ ×ˢ t ∪ u) v
  have h8 := measureReal_union_le (μ := μ.prod ν) (Set.univ ×ˢ t) u
  linarith

section Evolution

variable {J S : Type*} [Fintype J] [DecidableEq J] [Nonempty J] [MeasurableSpace S]
  {ν : J → Measure S} [∀ j, IsProbabilityMeasure (ν j)] {σ : S → ℝ} {R : ℝ}
  {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {b : ∀ n, ι n → J} {c : J → ℝ≥0}
  {lam : ℝ} {lamSeq : ℕ → ℝ} {f : ∀ k, S → (Fin k → ℝ) → ℝ}
  {f' : ∀ k, S → (Fin k → ℝ) → Fin k → ℝ} {C L M : ℕ → ℝ≥0}

/-- The law of the side information of a coordinate drawn uniformly. -/
local notation "ν̄" => ∑ j, c j • ν j

omit [Fintype J] [DecidableEq J] [Nonempty J] in
/-- The signals of all coordinates are bounded, almost surely. -/
private theorem ae_forall_abs_signal_le {ι : Type*} [Fintype ι] {b : ι → J} {Ω : Type*}
    [MeasurableSpace Ω] {γ : Measure Ω} [SFinite γ] (hR : ∀ j, ∀ᵐ s ∂ν j, |σ s| ≤ R) :
    ∀ᵐ p ∂(Measure.pi fun i => ν (b i)).prod γ, ∀ i, |σ (p.1 i)| ≤ R :=
  Measure.quasiMeasurePreserving_fst.ae (eventually_all.2 fun i =>
    (Measure.quasiMeasurePreserving_eval _ i).ae (hR (b i)))

/-- State evolution for the squares of the history of the truncated denoisers and of its values
under the Lipschitz denoisers, and for the squares of the truncation errors. -/
private theorem tendsto_measureReal_truncation_history (hσ : Measurable σ)
    (hR : ∀ j, ∀ᵐ s ∂ν j, |σ s| ≤ R)
    (hcard : ∀ j, Tendsto (fun n => Fintype.card {i // b n i = j}) atTop atTop)
    (hc : ∀ j, Tendsto (fun n => (Fintype.card {i // b n i = j} : ℝ) / Fintype.card (ι n))
      atTop (𝓝 (c j)))
    (h : IsAmpLipschitzDenoisers f f' C L M) (hlam : Tendsto lamSeq atTop (𝓝 lam)) (K t : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    let y := fun n (p : (ι n → S) × EuclideanSpace ℝ (ι n × ι n)) i (a : Fin K) =>
      ampMemField (lamSeq n)
        (fun k i x => ((t : ℝ) + 1) * Real.arctan (f k (p.1 i) x / ((t : ℝ) + 1)))
        (fun k i x a => (1 + (f k (p.1 i) x / ((t : ℝ) + 1)) ^ 2)⁻¹ * f' k (p.1 i) x a)
        (goeAction p.2) (WithLp.toLp 2 fun i => σ (p.1 i)) (a + 1) i
    let W := fun (q : S) (x : Fin K → ℝ) => ∑ a, x a ^ 2 +
      ∑ j : Fin K, f j q (fun a => x (Fin.castLE j.isLt.le a)) ^ 2
    let E := fun (q : S) (x : Fin K → ℝ) => ∑ j : Fin K,
      (f j q (fun a => x (Fin.castLE j.isLt.le a)) - ((t : ℝ) + 1) * Real.arctan
        (f j q (fun a => x (Fin.castLE j.isLt.le a)) / ((t : ℝ) + 1))) ^ 2
    let X := fun (g : ∀ k, S → (Fin k → ℝ) → ℝ) (q : S × EuclideanSpace ℝ (Fin K)) (a : Fin K) =>
      ampMemMean (ν̄) σ lam g a * σ q.1 + q.2 a
    let I := fun (F : S → (Fin K → ℝ) → ℝ) => ∫ q, F q.1
      (X (fun k s x => ((t : ℝ) + 1) * Real.arctan (f k s x / ((t : ℝ) + 1))) q)
      ∂(ν̄).prod (multivariateGaussian 0 (Matrix.of fun a a' : Fin K =>
        ampMemCov (ν̄) σ lam (fun k s x => ((t : ℝ) + 1) *
          Real.arctan (f k s x / ((t : ℝ) + 1))) a a'))
    let P := fun n (F : S → (Fin K → ℝ) → ℝ) (δ : ℝ) => ((Measure.pi fun i => ν (b n i)).prod
      (stdGaussian (EuclideanSpace ℝ (ι n × ι n)))).real
        {p | δ ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, F (p.1 i) (y n p i) - I F|}
    Tendsto (fun n => P n W δ) atTop (𝓝 0) ∧ Tendsto (fun n => P n E δ) atTop (𝓝 0) := by
  intro y W E X I P
  obtain ⟨Cq, hCq, Lq, hq⟩ := exists_pseudoLipschitz_history h K
  have hT : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hp := h.isAmpMemParameters_truncation hlam hT
  have hmeas (j : Fin K) : Measurable fun p : (Fin K → ℝ) × S =>
      f j p.2 fun a => p.1 (Fin.castLE j.isLt.le a) := by
    exact (h.measurable j).comp ((by fun_prop : Measurable fun p : (Fin K → ℝ) × S =>
      fun a : Fin j => p.1 (Fin.castLE j.isLt.le a)).prodMk measurable_snd)
  have htr := hq (fun u => u - ((t : ℝ) + 1) * Real.arctan (u / ((t : ℝ) + 1)))
    (fun u v => Real.abs_sub_mul_arctan_div_sub_le hT u v)
    (fun u => Real.abs_sub_mul_arctan_div_le_abs hT u)
  have hid := hq id (fun _ _ => le_rfl) fun _ => le_rfl
  refine ⟨?_, ?_⟩
  · refine tendsto_measureReal_ampMemField_goeAction_of_pseudoLipschitz (ν := ν) (b := b)
      (c := c) hσ hR hcard hc hp (K := K) (ψ := fun p => W p.2 p.1) ?_ (C := 1 + Cq)
      (by positivity) (fun x s => abs_sum_sq_add_le (hid.1 x s)) (Lψ := K + Lq)
      (fun x x' s => ?_) hδ
    · exact (by fun_prop : Measurable fun p : (Fin K → ℝ) × S => ∑ a, p.1 a ^ 2).add
        (Finset.measurable_fun_sum _ fun j _ => (hmeas j).pow_const 2)
    · simpa only [Fintype.card_fin, id_eq] using abs_sum_sq_add_sub_le (hid.2 x x' s)
  · refine tendsto_measureReal_ampMemField_goeAction_of_pseudoLipschitz (ν := ν) (b := b)
      (c := c) hσ hR hcard hc hp (K := K) (ψ := fun p => E p.2 p.1) ?_ (C := Cq) hCq htr.1
      (Lψ := Lq) htr.2 hδ
    exact Finset.measurable_fun_sum univ fun j _ => ((hmeas j).sub
      ((Real.continuous_arctan.measurable.comp ((hmeas j).div_const ((t : ℝ) + 1))).const_mul
        ((t : ℝ) + 1))).pow_const 2

/-- State evolution for Lipschitz denoisers, given a level of truncation at which the errors are
small. -/
private theorem tendsto_measureReal_lipschitz_of_level (hσ : Measurable σ)
    (hR : ∀ j, ∀ᵐ s ∂ν j, |σ s| ≤ R)
    (hcard : ∀ j, Tendsto (fun n => Fintype.card {i // b n i = j}) atTop atTop)
    (hc : ∀ j, Tendsto (fun n => (Fintype.card {i // b n i = j} : ℝ) / Fintype.card (ι n))
      atTop (𝓝 (c j)))
    (h : IsAmpLipschitzDenoisers f f' C L M) (hlam : Tendsto lamSeq atTop (𝓝 lam)) {K : ℕ}
    {ψ : (Fin K → ℝ) × S → ℝ} (hψm : Measurable ψ) {Cψ : ℝ} (hC : 0 ≤ Cψ)
    (hψC : ∀ x v, |ψ (x, v)| ≤ Cψ * (1 + ∑ a, x a ^ 2)) {Lψ : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖) {ε : ℝ}
    (hε : 0 < ε) [∀ n, DecidableEq (ι n)] {Λ B e Lop : ℝ} {t : ℕ} (hLop : 0 ≤ Lop)
    (hop : Tendsto (fun n => (stdGaussian (EuclideanSpace ℝ (ι n × ι n))).real
      {G | Lop * √(Fintype.card (ι n)) < ‖Matrix.of fun i j => G (i, j)‖}) atTop (𝓝 0))
    (hΛop : √2 * Lop ≤ Λ) (hΛlam : √|lam| + 1 ≤ Λ) (hΛR : |R| ≤ Λ)
    (hΛf : ∑ k ∈ range K, ((k : ℝ) * L k + L k + M k) ≤ Λ) (hΛB : √B ≤ Λ) (hB : 0 ≤ B)
    (he : 0 < e)
    (hsmall : √K * ((2 + 2 * ((Λ + Λ ^ 3 + 2 * K * Λ) * (Λ * K + 1))) ^ K * e) ≤ 1)
    (hεe : Lψ * √(3 * (2 + 4 * B)) *
      (√K * ((2 + 2 * ((Λ + Λ ^ 3 + 2 * K * Λ) * (Λ * K + 1))) ^ K * e)) ≤ ε / 3)
    (htE : (∫ q, ∑ j : Fin K, (f j q.1 (fun a => ampMemMean (ν̄) σ lam
          (fun k s x => ((t : ℝ) + 1) * Real.arctan (f k s x / ((t : ℝ) + 1))) a * σ q.1 +
            q.2 (Fin.castLE j.isLt.le a)) - ((t : ℝ) + 1) * Real.arctan (f j q.1 (fun a =>
          ampMemMean (ν̄) σ lam (fun k s x => ((t : ℝ) + 1) *
            Real.arctan (f k s x / ((t : ℝ) + 1))) a * σ q.1 + q.2 (Fin.castLE j.isLt.le a)) /
          ((t : ℝ) + 1))) ^ 2 ∂(ν̄).prod (multivariateGaussian 0 (Matrix.of fun a a' : Fin K =>
        ampMemCov (ν̄) σ lam (fun k s x => ((t : ℝ) + 1) *
          Real.arctan (f k s x / ((t : ℝ) + 1))) a a'))) < e ^ 2 / 8)
    (htW : (∫ q, (∑ a : Fin K, (ampMemMean (ν̄) σ lam (fun k s x => ((t : ℝ) + 1) *
            Real.arctan (f k s x / ((t : ℝ) + 1))) a * σ q.1 + q.2 a) ^ 2 +
        ∑ j : Fin K, f j q.1 (fun a => ampMemMean (ν̄) σ lam (fun k s x => ((t : ℝ) + 1) *
            Real.arctan (f k s x / ((t : ℝ) + 1))) a * σ q.1 +
          q.2 (Fin.castLE j.isLt.le a)) ^ 2) ∂(ν̄).prod (multivariateGaussian 0
            (Matrix.of fun a a' : Fin K => ampMemCov (ν̄) σ lam (fun k s x => ((t : ℝ) + 1) *
              Real.arctan (f k s x / ((t : ℝ) + 1))) a a'))) < B - 1 / 2)
    (htψ : |(∫ q, ψ (fun a => ampMemMean (ν̄) σ lam (fun k s x => ((t : ℝ) + 1) *
          Real.arctan (f k s x / ((t : ℝ) + 1))) a * σ q.1 + q.2 a, q.1)
        ∂(ν̄).prod (multivariateGaussian 0 (Matrix.of fun a a' : Fin K => ampMemCov (ν̄) σ lam
          (fun k s x => ((t : ℝ) + 1) * Real.arctan (f k s x / ((t : ℝ) + 1))) a a'))) -
        ∫ q, ψ (fun a => ampMemMean (ν̄) σ lam f a * σ q.1 + q.2 a, q.1)
          ∂(ν̄).prod (multivariateGaussian 0
            (Matrix.of fun a a' : Fin K => ampMemCov (ν̄) σ lam f a a'))| < ε / 3)
    (htL : (∑ k ∈ range K, (L k : ℝ)) * B / ((t : ℝ) + 1) ^ 2 ≤ e) :
    Tendsto (fun n : ℕ => ((Measure.pi fun i => ν (b n i)).prod
        (stdGaussian (EuclideanSpace ℝ (ι n × ι n)))).real
          {p | ε ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ψ (fun a =>
              ampMemField (lamSeq n) (fun k i => f k (p.1 i)) (fun k i => f' k (p.1 i))
                (goeAction p.2) (WithLp.toLp 2 fun i => σ (p.1 i)) (a + 1) i, p.1 i) -
            ∫ q, ψ (fun a => ampMemMean (ν̄) σ lam f a * σ q.1 + q.2 a, q.1)
              ∂(ν̄).prod (multivariateGaussian 0
                (Matrix.of fun a a' : Fin K => ampMemCov (ν̄) σ lam f a a'))|}) atTop (𝓝 0) := by
  classical
  have hT : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hΛ : 0 ≤ Λ := (abs_nonneg R).trans hΛR
  have hW := (tendsto_measureReal_truncation_history (ν := ν) (b := b) (c := c) hσ hR hcard hc h
    hlam K t one_half_pos).1
  have hE := (tendsto_measureReal_truncation_history (ν := ν) (b := b) (c := c) hσ hR hcard hc h
    hlam K t (show 0 < e ^ 2 / 8 by positivity)).2
  have hψ := tendsto_measureReal_ampMemField_goeAction_of_pseudoLipschitz (ν := ν) (b := b)
    (c := c) hσ hR hcard hc (h.isAmpMemParameters_truncation hlam hT) (K := K) hψm hC hψC hψL
    (div_pos hε three_pos)
  have hlamev : ∀ᶠ n in atTop, √(lamSeq n) ≤ Λ := by
    have h1 : √lam < √|lam| + 1 :=
      (Real.sqrt_le_sqrt (le_abs_self lam)).trans_lt (lt_add_one _)
    filter_upwards [(Real.continuous_sqrt.tendsto lam |>.comp hlam).eventually_le_const h1]
      with n hn
    exact hn.trans hΛlam
  have hsq := ((hop.add hW).add hE).add hψ
  rw [add_zero, add_zero, add_zero] at hsq
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hsq
  filter_upwards [hlamev] with n hn
  refine measureReal_le_of_subset_union₄ (fun p hp => ?_)
    (ae_forall_abs_signal_le (ν := ν) (b := b n) hR)
  intro hop' hW' hE' hψ' hσ'
  simp only [Set.mem_ofPred_eq, not_le, not_lt] at hp hop' hW' hE' hψ'
  refine absurd hp (not_le.2 ?_)
  refine abs_average_ampMemField_sub_lt h (B := B) (Λ := Λ) (e := e) hT he.le hΛ hΛB hB hn hΛf ?_
    (fun m m' k => (norm_goeAction_sub_le hLop hop' m m' k).trans
      (mul_le_mul_of_nonneg_right hΛop (norm_nonneg _)))
    htL (fun _ _ => rfl) ?_ ?_ hψL hsmall hεe hψ' htψ
  · refine (EuclideanSpace.norm_toLp_le_of_average_sq_le (abs_nonneg R)
      (average_le_of_forall_le (sq_nonneg _) fun i => sq_le_sq.2 ?_)).trans
      (mul_le_mul_of_nonneg_right hΛR (Real.sqrt_nonneg _))
    rw [abs_abs]
    exact (hσ' i).trans (le_abs_self R)
  · have h1 := (abs_lt.1 hW').2
    refine (sub_lt_iff_lt_add.1 h1).le.trans ((add_le_add_right htW.le _).trans ?_)
    linarith
  · have h1 := (abs_lt.1 hE').2
    have h2 := sq_nonneg e
    refine (sub_lt_iff_lt_add.1 h1).le.trans ((add_le_add_right htE.le _).trans ?_)
    linarith

/-- **State evolution for Lipschitz denoisers**: for denoisers of the whole history which are
Lipschitz, of linear growth, with bounded Lipschitz partial derivatives, the empirical average of a
pseudo-Lipschitz function of order `2` of the iterates converges in probability to its state
evolution value. -/
theorem tendsto_measureReal_ampMemField_goeAction_of_lipschitz (hσ : Measurable σ)
    (hR : ∀ j, ∀ᵐ s ∂ν j, |σ s| ≤ R)
    (hcard : ∀ j, Tendsto (fun n => Fintype.card {i // b n i = j}) atTop atTop)
    (hc : ∀ j, Tendsto (fun n => (Fintype.card {i // b n i = j} : ℝ) / Fintype.card (ι n))
      atTop (𝓝 (c j)))
    (h : IsAmpLipschitzDenoisers f f' C L M) (hlam : Tendsto lamSeq atTop (𝓝 lam)) {K : ℕ}
    {ψ : (Fin K → ℝ) × S → ℝ} (hψm : Measurable ψ) {Cψ : ℝ} (hC : 0 ≤ Cψ)
    (hψC : ∀ x v, |ψ (x, v)| ≤ Cψ * (1 + ∑ a, x a ^ 2)) {Lψ : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ((Measure.pi fun i => ν (b n i)).prod
        (stdGaussian (EuclideanSpace ℝ (ι n × ι n)))).real
          {p | ε ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ψ (fun a =>
              ampMemField (lamSeq n) (fun k i => f k (p.1 i)) (fun k i => f' k (p.1 i))
                (goeAction p.2) (WithLp.toLp 2 fun i => σ (p.1 i)) (a + 1) i, p.1 i) -
            ∫ q, ψ (fun a => ampMemMean (ν̄) σ lam f a * σ q.1 + q.2 a, q.1)
              ∂(ν̄).prod (multivariateGaussian 0
                (Matrix.of fun a a' : Fin K => ampMemCov (ν̄) σ lam f a a'))|}) atTop (𝓝 0) := by
  classical
  have := isProbabilityMeasure_mixture (ν := ν) hcard hc
  have hRm : ∀ᵐ s ∂ν̄, |σ s| ≤ R :=
    ae_finsetSum_measure_iff.2 fun j _ => Measure.ae_smul_measure (hR j) (c j)
  obtain ⟨j₀⟩ := ‹Nonempty J›
  obtain ⟨Lop, hLop, hop⟩ := exists_tendsto_measureReal_opNorm_gt (ι := ι)
    (tendsto_atTop_mono (fun n => Fintype.card_subtype_le _) (hcard j₀))
  set x := fun (q : S × EuclideanSpace ℝ (Fin K)) (a : Fin K) =>
    ampMemMean (ν̄) σ lam f a * σ q.1 + q.2 a with hx
  set B := (∫ q, (∑ a, x q a ^ 2 + ∑ j : Fin K,
    f j q.1 (fun a => x q (Fin.castLE j.isLt.le a)) ^ 2) ∂(ν̄).prod (multivariateGaussian 0
      (Matrix.of fun a a' : Fin K => ampMemCov (ν̄) σ lam f a a'))) + 1
  have hB : 0 ≤ B := add_nonneg (integral_nonneg fun q => add_nonneg
    (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)) zero_le_one
  set F := ∑ k ∈ range K, ((k : ℝ) * L k + L k + M k) with hF
  have hF0 : 0 ≤ F := sum_nonneg fun _ _ => by positivity
  set Λ := √2 * Lop + (√|lam| + 1) + |R| + F + √B with hΛd
  have h0 : 0 ≤ √2 * Lop ∧ 0 ≤ √|lam| ∧ 0 ≤ |R| ∧ 0 ≤ √B :=
    ⟨by positivity, Real.sqrt_nonneg _, abs_nonneg _, Real.sqrt_nonneg _⟩
  have hΛ : 0 ≤ Λ := by positivity
  set cst := (2 + 2 * ((Λ + Λ ^ 3 + 2 * K * Λ) * (Λ * K + 1))) ^ K with hcst
  have hcst0 : 0 ≤ cst := by positivity
  obtain ⟨e, he, hsmall, hεe⟩ := exists_pos_mul_le_mul_le (√K * cst)
    (Lψ * √(3 * (2 + 4 * B)) * (√K * cst)) one_pos (div_pos hε three_pos)
  obtain ⟨t, htE, htW, htψ, htL⟩ := exists_truncation_level (ν := ν̄) (lam := lam) h hσ hRm hψm hC
    hψC hψL B he (div_pos hε three_pos)
  refine tendsto_measureReal_lipschitz_of_level (ν := ν) (b := b) (c := c) hσ hR hcard hc h hlam
    hψm hC hψC hψL hε (Λ := Λ) (B := B) (e := e) (t := t) hLop.le hop (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) hB he (by linear_combination hsmall)
    (by linear_combination hεe) htE (htW.trans_eq (by ring)) htψ htL

end Evolution

end ProbabilityTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPLipschitz

/-!
# Stability of state evolution in the denoisers

Approximate message passing is often run with denoisers which depend on the size of the matrix, for
instance through a normalisation. If Lipschitz denoisers converge to a limit, the iteration
satisfies the state evolution of the limit.

## Main results

* `ProbabilityTheory.tendsto_measureReal_ampMemField_goeAction_of_tendsto_lipschitz`: state
  evolution for Lipschitz denoisers which depend on the size of the matrix and converge.
* `ProbabilityTheory.tendsto_measureReal_ampDelayField_goeAction_joint_of_lipschitz`: joint state
  evolution for Lipschitz denoisers of one earlier iterate, multiplied by factors `r n → 1`.

## References

This perturbation form is proved here from the stability of the iteration. Theorem 1 of Bayati and
Montanari and Theorem 1 of Javanmard and Montanari treat denoisers which do not depend on the size.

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

/-! ### Elementary bounds -/

/-- The squared sup norm of an initial segment of a vector is at most the sum of all squares. -/
private theorem norm_sq_castLE_le_sum_sq {j K : ℕ} (hj : j ≤ K) (y : Fin K → ℝ) :
    ‖fun a : Fin j => y (Fin.castLE hj a)‖ ^ 2 ≤ ∑ a, y a ^ 2 := by
  have h : ‖fun a : Fin j => y (Fin.castLE hj a)‖ ≤ √(∑ a, y a ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun a => ?_
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt
      (single_le_sum (f := fun a => y a ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq
    (Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _))

/-- Two vectors whose coordinates differ by at most `E (1 + r i)`, where `r i ^ 2` has a bounded
average, are close. -/
private theorem norm_toLp_sub_toLp_le {ι : Type*} [Fintype ι] {u w r : ι → ℝ} {q : ι → ℝ}
    {e E B : ℝ} (he : 0 ≤ e) (hB : 0 ≤ B) (hE : |E| ≤ e)
    (h : ∀ i, |u i - w i| ≤ E * (1 + r i)) (hr : ∀ i, r i ^ 2 ≤ q i)
    (hq : (Fintype.card ι : ℝ)⁻¹ * ∑ i, q i ≤ B) :
    ‖(WithLp.toLp 2 u : EuclideanSpace ℝ ι) - WithLp.toLp 2 w‖ ≤
      e * √(2 + 2 * B) * √(Fintype.card ι) := by
  rw [← WithLp.toLp_sub]
  refine EuclideanSpace.norm_toLp_le_of_average_sq_le (by positivity) ?_
  have h1 (i : ι) : (u - w) i ^ 2 ≤ e ^ 2 * (2 + 2 * q i) := by
    have h2 : |u i - w i| ≤ e * |1 + r i| := (h i).trans ((le_abs_self _).trans
      ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right hE (abs_nonneg _))))
    have h3 : (u i - w i) ^ 2 ≤ e ^ 2 * (1 + r i) ^ 2 := by
      rw [← mul_pow]
      exact sq_le_sq.2 (h2.trans_eq (by rw [abs_mul, abs_of_nonneg he]))
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    nlinarith [hr i, sq_nonneg (1 - r i)]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h1 i) (by positivity)).trans ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_sum, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [sum_add_distrib, ← mul_sum, mul_add, mul_left_comm (_⁻¹) 2]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left hq zero_le_two)
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_of_le_one_left zero_le_two inv_mul_le_one

/-! ### Perturbations of the denoisers -/

section Perturbation

variable {ι S : Type*} [Fintype ι] [MeasurableSpace S]
  {f g : ∀ k, S → (Fin k → ℝ) → ℝ} {f' g' : ∀ k, S → (Fin k → ℝ) → Fin k → ℝ}
  {C L M C' L' M' : ℕ → ℝ≥0} {K : ℕ}

/-- **Lipschitz denoisers close to each other give close iterates**: if `g` and its derivatives are
within `e (1 + ‖x‖)` and `e` of `f` and its derivatives, and the history of the iteration of `f` has
small squares on average, then the two iterations are within a constant multiple of `e`. -/
private theorem norm_ampMemField_perturb_sub_le
    (h' : IsAmpLipschitzDenoisers g g' C' L' M') {s : ι → S} {lam B e Λ : ℝ}
    {v : EuclideanSpace ℝ ι} {A : ℕ → (ℕ → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι}
    {E : ℕ → ℝ} (hE : ∀ j < K, |E j| ≤ e) (he : 0 ≤ e) (hΛ : 0 ≤ Λ) (hB : 0 ≤ B)
    (hBΛ : √B ≤ Λ) (hlam : √lam ≤ Λ)
    (hfΛ : ∑ k ∈ range K, ((k : ℝ) * L' k + L' k + M' k) ≤ Λ)
    (hfg : ∀ k s x, |g k s x - f k s x| ≤ E k * (1 + ‖x‖))
    (hfg' : ∀ k s x a, |g' k s x a - f' k s x a| ≤ E k)
    (hv : ‖v‖ ≤ Λ * √(Fintype.card ι))
    (hA : ∀ m m' k, ‖A k m - A k m'‖ ≤ Λ * ‖m k - m' k‖) {y : ι → Fin K → ℝ}
    (hy : ∀ i a, y i a =
      ampMemField lam (fun k i => f k (s i)) (fun k i => f' k (s i)) A v (a + 1) i)
    (hW : (Fintype.card ι : ℝ)⁻¹ * ∑ i, (∑ a, y i a ^ 2 +
      ∑ j : Fin K, f j (s i) (fun a => y i (Fin.castLE j.isLt.le a)) ^ 2) ≤ B)
    {k : ℕ} (hk : k ≤ K) :
    ‖ampMemField lam (fun k i => g k (s i)) (fun k i => g' k (s i)) A v k -
        ampMemField lam (fun k i => f k (s i)) (fun k i => f' k (s i)) A v k‖ ≤
      (2 + 2 * ((Λ + Λ ^ 3 + 2 * K * Λ) * (Λ * K + 1))) ^ K * (e * (√(2 + 2 * B) + 1)) *
        √(Fintype.card ι) := by
  have hsum (j : ℕ) (hj : j < K) : (j : ℝ) * L' j ≤ Λ ∧ (L' j : ℝ) ≤ Λ ∧ (M' j : ℝ) ≤ Λ := by
    have h1 := (single_le_sum (f := fun k : ℕ => (k : ℝ) * L' k + L' k + M' k)
      (fun _ _ => by positivity) (mem_range.2 hj)).trans hfΛ
    have h2 : (0 : ℝ) ≤ j * L' j := by positivity
    have h3 := (L' j).coe_nonneg
    have h4 := (M' j).coe_nonneg
    exact ⟨by linarith, by linarith, by linarith⟩
  have hys : ∀ (j : ℕ) (i : ι) (hj : j ≤ K),
      (fun a : Fin j =>
        ampMemField lam (fun k i => f k (s i)) (fun k i => f' k (s i)) A v (a + 1) i) =
      fun a => y i (Fin.castLE hj a) := fun j i hj => funext fun a => (hy i (Fin.castLE hj a)).symm
  refine norm_ampMemField_sub_le hΛ (by positivity) hlam hv hA (fun k hk i x z => ?_)
    (fun k hk i x j => (h'.abs_deriv_le _ _ _ _).trans (hsum k hk).2.1)
    (fun k hk i x z j => ?_) (fun j hj => ?_) (fun j hj => ?_) (fun k hk j => ?_) hk
  · have h1 := (h'.lipschitzWith k (s i)).dist_le_mul x z
    rw [Real.dist_eq, dist_eq_norm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (hsum k hk).1)
      (norm_nonneg _))
  · have h1 := (h'.lipschitzWith_deriv k (s i)).dist_le_mul x z
    rw [dist_eq_norm, dist_eq_norm] at h1
    exact ((norm_le_pi_norm (g' k (s i) x - g' k (s i) z) j).trans h1).trans
      (mul_le_mul_of_nonneg_right (hsum k hk).2.2 (norm_nonneg _))
  · simp only [fun i => hys j i hj.le]
    refine (EuclideanSpace.norm_toLp_le_of_average_sq_le (Real.sqrt_nonneg B) ?_).trans
      (mul_le_mul_of_nonneg_right hBΛ (Real.sqrt_nonneg _))
    rw [Real.sq_sqrt hB]
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)).trans hW
    exact (single_le_sum (f := fun j : Fin K =>
      f j (s i) (fun a => y i (Fin.castLE j.isLt.le a)) ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ ⟨j, hj⟩)).trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _))
  · simp only [fun i => hys j i hj.le]
    have hyB : (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∑ a, y i a ^ 2 ≤ B :=
      (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => le_add_of_nonneg_right
        (sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)).trans hW
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right zero_le_one) he) (Real.sqrt_nonneg _))
    exact norm_toLp_sub_toLp_le he hB (hE j hj) (fun i => hfg _ _ _)
      (fun i => norm_sq_castLE_le_sum_sq hj.le (y i)) hyB
  · simp only [fun i => hys k i hk.le]
    refine (Finset.inv_card_mul_sum_le he fun i => (hfg' _ _ _ _).trans
      ((le_abs_self _).trans (hE k hk))).trans (le_mul_of_one_le_right he ?_)
    exact le_add_of_nonneg_left (Real.sqrt_nonneg _)

/-- **Lipschitz denoisers close to each other give close empirical averages** of pseudo-Lipschitz
functions of the history. -/
private theorem abs_average_ampMemField_perturb_sub_le (h' : IsAmpLipschitzDenoisers g g' C' L' M')
    {s : ι → S} {lam B e Λ : ℝ} {v : EuclideanSpace ℝ ι}
    {A : ℕ → (ℕ → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι}
    {E : ℕ → ℝ} (hE : ∀ j < K, |E j| ≤ e) (he : 0 ≤ e) (hΛ : 0 ≤ Λ) (hB : 0 ≤ B)
    (hBΛ : √B ≤ Λ) (hlam : √lam ≤ Λ)
    (hfΛ : ∑ k ∈ range K, ((k : ℝ) * L' k + L' k + M' k) ≤ Λ)
    (hfg : ∀ k s x, |g k s x - f k s x| ≤ E k * (1 + ‖x‖))
    (hfg' : ∀ k s x a, |g' k s x a - f' k s x a| ≤ E k)
    (hv : ‖v‖ ≤ Λ * √(Fintype.card ι))
    (hA : ∀ m m' k, ‖A k m - A k m'‖ ≤ Λ * ‖m k - m' k‖) {y : ι → Fin K → ℝ}
    (hy : ∀ i a, y i a =
      ampMemField lam (fun k i => f k (s i)) (fun k i => f' k (s i)) A v (a + 1) i)
    (hW : (Fintype.card ι : ℝ)⁻¹ * ∑ i, (∑ a, y i a ^ 2 +
      ∑ j : Fin K, f j (s i) (fun a => y i (Fin.castLE j.isLt.le a)) ^ 2) ≤ B)
    {ψ : (Fin K → ℝ) × S → ℝ} {Lψ : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖)
    (hsmall : √K * ((2 + 2 * ((Λ + Λ ^ 3 + 2 * K * Λ) * (Λ * K + 1))) ^ K *
      (e * (√(2 + 2 * B) + 1))) ≤ 1) :
    |(Fintype.card ι : ℝ)⁻¹ * ∑ i, ψ (fun a => ampMemField lam (fun k i => g k (s i))
        (fun k i => g' k (s i)) A v (a + 1) i, s i) -
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, ψ (y i, s i)| ≤
      Lψ * √(3 * (2 + 4 * B)) * (√K * ((2 + 2 * ((Λ + Λ ^ 3 + 2 * K * Λ) * (Λ * K + 1))) ^ K *
        (e * (√(2 + 2 * B) + 1)))) := by
  have hdist (a : Fin K) := norm_ampMemField_perturb_sub_le (K := K) h' hE he hΛ hB hBΛ hlam hfΛ
    hfg hfg' hv hA hy hW (k := a + 1) a.isLt
  have hy' (a : Fin K) : (fun i => y i a) = fun i =>
      ampMemField lam (fun k i => f k (s i)) (fun k i => f' k (s i)) A v (a + 1) i :=
    funext fun i => hy i a
  have h1 := abs_average_sub_le_of_norm_sub_le hψL
    (fun a : Fin K => ampMemField lam (fun k i => g k (s i)) (fun k i => g' k (s i)) A v (a + 1))
    (fun a : Fin K => WithLp.toLp 2 fun i => y i a) s hB
    (d := (2 + 2 * ((Λ + Λ ^ 3 + 2 * K * Λ) * (Λ * K + 1))) ^ K * (e * (√(2 + 2 * B) + 1)))
    (mul_nonneg (by positivity) (mul_nonneg he (by positivity)))
    (by rwa [Fintype.card_fin])
    (by
      refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
        le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)).trans hW)
      rfl)
    (fun a => by rw [hy' a, WithLp.toLp_ofLp]; exact hdist a)
  rw [Fintype.card_fin] at h1
  exact h1

end Perturbation

/-- The vector of bounded signals has norm of order `√N`. -/
private theorem norm_toLp_signal_le {S ι : Type*} [Fintype ι] {s : ι → S} {σ : S → ℝ} {R Λ : ℝ}
    (hs : ∀ i, |σ (s i)| ≤ R) (hΛ : |R| ≤ Λ) :
    ‖(WithLp.toLp 2 fun i => σ (s i) : EuclideanSpace ℝ ι)‖ ≤ Λ * √(Fintype.card ι) := by
  refine (EuclideanSpace.norm_toLp_le_of_average_sq_le (abs_nonneg R)
    (Finset.inv_card_mul_sum_le (sq_nonneg _) fun i => sq_le_sq.2 ?_)).trans
    (mul_le_mul_of_nonneg_right hΛ (Real.sqrt_nonneg _))
  rw [abs_abs]
  exact (hs i).trans (le_abs_self R)

/-- Eventually the signal-to-noise ratios are bounded and the errors are small. -/
private theorem eventually_small {lamSeq d : ℕ → ℝ} {lam Λ η : ℝ}
    (hlam : Tendsto lamSeq atTop (𝓝 lam)) (hd : Tendsto d atTop (𝓝 0)) (c : ℝ) (hη : 0 < η)
    (hΛ : √|lam| + 1 ≤ Λ) :
    ∀ᶠ n in atTop, √(lamSeq n) ≤ Λ ∧ d n ≤ 1 ∧ c * d n < η := by
  have h1 : √lam < √|lam| + 1 :=
    (Real.sqrt_le_sqrt (le_abs_self lam)).trans_lt (lt_add_one _)
  refine (((Real.continuous_sqrt.tendsto lam |>.comp hlam).eventually_le_const h1).mono
    fun n hn => hn.trans hΛ).and ((hd.eventually_le_const one_pos).and ?_)
  have h2 := hd.const_mul c
  rw [mul_zero] at h2
  exact h2.eventually_lt_const hη

/-- Reading selected entries of a history which starts with a bounded signal preserves the
quadratic growth and the pseudo-Lipschitz bound of a test function. -/
private theorem pseudoLipschitz_comp_cons {S A : Type*} [Fintype A] {K : ℕ} (τ : A → Fin (K + 1))
    {σ : S → ℝ} {R : ℝ} (hR : ∀ s, |σ s| ≤ R) {ψ : (A → ℝ) × S → ℝ} {Cψ : ℝ} (hC : 0 ≤ Cψ)
    (hψC : ∀ x v, |ψ (x, v)| ≤ Cψ * (1 + ∑ a, x a ^ 2)) {Lψ : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖) :
    let Φ := fun q : (Fin K → ℝ) × S =>
      ψ (fun a => Fin.cons (α := fun _ => ℝ) (σ q.2) q.1 (τ a), q.2)
    (∀ x v, |Φ (x, v)| ≤ Cψ * (1 + Fintype.card A * (R ^ 2 + 1)) * (1 + ∑ a, x a ^ 2)) ∧
      ∀ x x' v, |Φ (x, v) - Φ (x', v)| ≤
        (Lψ * (1 + 2 * |R|).toNNReal : ℝ≥0) * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖ := by
  intro Φ
  refine ⟨fun x v => ?_, fun x x' v => ?_⟩
  · have h1 (a : A) : Fin.cons (α := fun _ => ℝ) (σ v) x (τ a) ^ 2 ≤ R ^ 2 + ∑ a, x a ^ 2 := by
      induction τ a using Fin.cases with
      | zero =>
        refine le_add_of_le_of_nonneg (sq_le_sq.2 ?_) (sum_nonneg fun _ _ => sq_nonneg _)
        exact (hR v).trans (le_abs_self R)
      | succ j =>
        exact le_add_of_nonneg_of_le (sq_nonneg R)
          (single_le_sum (f := fun a => x a ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j))
    refine (hψC _ _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have h2 := (sum_le_sum fun a (_ : a ∈ univ) => h1 a).trans_eq
      (by rw [sum_const, card_univ, nsmul_eq_mul])
    have h3 : 0 ≤ ∑ a, x a ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have h4 : (0 : ℝ) ≤ Fintype.card A := Nat.cast_nonneg _
    nlinarith [mul_nonneg h4 (mul_nonneg (sq_nonneg R) h3)]
  · set u := fun (x : Fin K → ℝ) (a : A) => Fin.cons (α := fun _ => ℝ) (σ v) x (τ a) with hu
    have hu1 (x : Fin K → ℝ) : ‖u x‖ ≤ |R| + ‖x‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
      simp only [hu]
      induction τ a using Fin.cases with
      | zero => exact le_add_of_le_of_nonneg ((hR v).trans (le_abs_self R)) (norm_nonneg _)
      | succ j => exact le_add_of_nonneg_of_le (abs_nonneg R) (norm_le_pi_norm x j)
    have hu2 : ‖u x - u x'‖ ≤ ‖x - x'‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => ?_
      simp only [hu, Pi.sub_apply]
      induction τ a using Fin.cases with
      | zero => simp
      | succ j =>
        simp only [Fin.cons_succ]
        exact norm_le_pi_norm (x - x') j
    refine (hψL (u x) (u x') v).trans ?_
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), mul_assoc (Lψ : ℝ) (1 + 2 * |R|)]
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ Lψ.coe_nonneg) hu2 (norm_nonneg _)
      (by positivity)
    nlinarith [hu1 x, hu1 x', mul_nonneg (abs_nonneg R) (add_nonneg (norm_nonneg x)
      (norm_nonneg x'))]

/-! ### State evolution -/

section Evolution

variable {J S : Type*} [Fintype J] [DecidableEq J] [Nonempty J] [MeasurableSpace S]
  {ν : J → Measure S} [∀ j, IsProbabilityMeasure (ν j)] {σ : S → ℝ} {R : ℝ}
  {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {b : ∀ n, ι n → J} {c : J → ℝ≥0}
  {lam : ℝ} {lamSeq : ℕ → ℝ} {f : ∀ k, S → (Fin k → ℝ) → ℝ}
  {f' : ∀ k, S → (Fin k → ℝ) → Fin k → ℝ} {C L M : ℕ → ℝ≥0}

/-- The law of the side information of a coordinate drawn uniformly. -/
local notation "ν̄" => ∑ j, c j • ν j

omit [Fintype J] in
/-- The average of the squares of the history and of its denoised values is bounded with high
probability. -/
private theorem exists_tendsto_measureReal_history_gt [Finite J] (hσ : Measurable σ)
    (hR : ∀ j, ∀ᵐ s ∂ν j, |σ s| ≤ R)
    (hcard : ∀ j, Tendsto (fun n => Fintype.card {i // b n i = j}) atTop atTop)
    (hc : ∀ j, Tendsto (fun n => (Fintype.card {i // b n i = j} : ℝ) / Fintype.card (ι n))
      atTop (𝓝 (c j)))
    (h : IsAmpLipschitzDenoisers f f' C L M) (hlam : Tendsto lamSeq atTop (𝓝 lam)) (K : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ Tendsto (fun n : ℕ => ((Measure.pi fun i => ν (b n i)).prod
        (stdGaussian (EuclideanSpace ℝ (ι n × ι n)))).real
      {p | B < (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i,
        let y := fun a : Fin K => ampMemField (lamSeq n) (fun k i => f k (p.1 i))
          (fun k i => f' k (p.1 i)) (goeAction p.2) (WithLp.toLp 2 fun i => σ (p.1 i)) (a + 1) i
        (∑ a, y a ^ 2 + ∑ j : Fin K, f j (p.1 i) (fun a => y (Fin.castLE j.isLt.le a)) ^ 2)})
      atTop (𝓝 0) := by
  classical
  have := Fintype.ofFinite J
  obtain ⟨Cq, hCq, Lq, hq⟩ := exists_pseudoLipschitz_history h K
  have hid := hq id (fun _ _ => le_rfl) fun _ => le_rfl
  have hmeas (j : Fin K) : Measurable fun p : (Fin K → ℝ) × S =>
      f j p.2 fun a => p.1 (Fin.castLE j.isLt.le a) := by
    exact (h.measurable j).comp ((by fun_prop : Measurable fun p : (Fin K → ℝ) × S =>
      fun a : Fin j => p.1 (Fin.castLE j.isLt.le a)).prodMk measurable_snd)
  set W := fun p : (Fin K → ℝ) × S => ∑ a, p.1 a ^ 2 +
    ∑ j : Fin K, f j p.2 (fun a => p.1 (Fin.castLE j.isLt.le a)) ^ 2 with hWdef
  set I := ∫ q, W (fun a => ampMemMean (ν̄) σ lam f a * σ q.1 + q.2 a, q.1)
    ∂(ν̄).prod (multivariateGaussian 0
      (Matrix.of fun a a' : Fin K => ampMemCov (ν̄) σ lam f a a'))
  have hI : 0 ≤ I := integral_nonneg fun q => add_nonneg
    (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨I + 1, by positivity, ?_⟩
  have hW := tendsto_measureReal_ampMemField_goeAction_of_lipschitz (ν := ν) (b := b) (c := c)
    hσ hR hcard hc h hlam (K := K) (ψ := W)
    ((by fun_prop : Measurable fun p : (Fin K → ℝ) × S => ∑ a, p.1 a ^ 2).add
      (Finset.measurable_fun_sum _ fun j _ => (hmeas j).pow_const 2))
    (Cψ := 1 + Cq) (by positivity) (fun x s => abs_sum_sq_add_le (hid.1 x s)) (Lψ := K + Lq)
    (fun x x' s => by
      simpa only [Fintype.card_fin, id_eq] using abs_sum_sq_add_sub_le (hid.2 x x' s)) one_pos
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono fun p hp => ?_) hW
  exact (lt_sub_iff_add_lt'.2 hp).le.trans (le_abs_self _)

/-- **State evolution is stable in the denoisers**: if the Lipschitz denoisers `g n` and their
derivatives are within `E n (1 + ‖x‖)` and `E n` of `f` and `f'`, with `E n → 0`, then the
iteration of `g n` satisfies the state evolution of `f`. -/
theorem tendsto_measureReal_ampMemField_goeAction_of_tendsto_lipschitz (hσ : Measurable σ)
    (hR : ∀ j, ∀ᵐ s ∂ν j, |σ s| ≤ R)
    (hcard : ∀ j, Tendsto (fun n => Fintype.card {i // b n i = j}) atTop atTop)
    (hc : ∀ j, Tendsto (fun n => (Fintype.card {i // b n i = j} : ℝ) / Fintype.card (ι n))
      atTop (𝓝 (c j)))
    (h : IsAmpLipschitzDenoisers f f' C L M) (hlam : Tendsto lamSeq atTop (𝓝 lam))
    {g : ℕ → ∀ k, S → (Fin k → ℝ) → ℝ} {g' : ℕ → ∀ k, S → (Fin k → ℝ) → Fin k → ℝ}
    {C' L' M' : ℕ → ℝ≥0} (hg : ∀ n, IsAmpLipschitzDenoisers (g n) (g' n) C' L' M')
    {E : ℕ → ℕ → ℝ} (hE : ∀ k, Tendsto (fun n => E n k) atTop (𝓝 0))
    (hfg : ∀ n k s x, |g n k s x - f k s x| ≤ E n k * (1 + ‖x‖))
    (hfg' : ∀ n k s x a, |g' n k s x a - f' k s x a| ≤ E n k) {K : ℕ}
    {ψ : (Fin K → ℝ) × S → ℝ} (hψm : Measurable ψ) {Cψ : ℝ} (hC : 0 ≤ Cψ)
    (hψC : ∀ x v, |ψ (x, v)| ≤ Cψ * (1 + ∑ a, x a ^ 2)) {Lψ : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ((Measure.pi fun i => ν (b n i)).prod
        (stdGaussian (EuclideanSpace ℝ (ι n × ι n)))).real
          {p | ε ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ψ (fun a =>
              ampMemField (lamSeq n) (fun k i => g n k (p.1 i)) (fun k i => g' n k (p.1 i))
                (goeAction p.2) (WithLp.toLp 2 fun i => σ (p.1 i)) (a + 1) i, p.1 i) -
            ∫ q, ψ (fun a => ampMemMean (ν̄) σ lam f a * σ q.1 + q.2 a, q.1)
              ∂(ν̄).prod (multivariateGaussian 0
                (Matrix.of fun a a' : Fin K => ampMemCov (ν̄) σ lam f a a'))|}) atTop (𝓝 0) := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty J›
  obtain ⟨Lop, hLop, hop⟩ := exists_tendsto_measureReal_opNorm_gt (ι := ι)
    (tendsto_atTop_mono (fun n => Fintype.card_subtype_le _) (hcard j₀))
  obtain ⟨B, hB, hW⟩ := exists_tendsto_measureReal_history_gt (ν := ν) (b := b) (c := c) hσ hR
    hcard hc h hlam K
  have hψ := tendsto_measureReal_ampMemField_goeAction_of_lipschitz (ν := ν) (b := b) (c := c)
    hσ hR hcard hc h hlam (K := K) hψm hC hψC hψL (half_pos hε)
  set F := ∑ k ∈ range K, ((k : ℝ) * L' k + L' k + M' k) with hF
  have hF0 : 0 ≤ F := sum_nonneg fun _ _ => by positivity
  set Λ := √2 * Lop + (√|lam| + 1) + |R| + F + √B with hΛd
  have h0 : 0 ≤ √2 * Lop ∧ 0 ≤ √|lam| ∧ 0 ≤ |R| ∧ 0 ≤ √B :=
    ⟨by positivity, Real.sqrt_nonneg _, abs_nonneg _, Real.sqrt_nonneg _⟩
  have hΛ : 0 ≤ Λ := by positivity
  set cst := (2 + 2 * ((Λ + Λ ^ 3 + 2 * K * Λ) * (Λ * K + 1))) ^ K with hcst
  have hcst0 : 0 ≤ cst := by positivity
  set e := fun n => ∑ k ∈ range K, |E n k|
  have he (n) : 0 ≤ e n := sum_nonneg fun _ _ => abs_nonneg _
  set d := fun n => cst * (e n * (√(2 + 2 * B) + 1))
  have hd : Tendsto (fun n => √K * d n) atTop (𝓝 0) := by
    have h1 : Tendsto e atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (range K) fun k _ => (hE k).abs
    simpa [d] using ((h1.mul_const (√(2 + 2 * B) + 1)).const_mul cst).const_mul √K
  have hsmall := eventually_small (Λ := Λ) hlam hd (Lψ * √(3 * (2 + 4 * B))) (half_pos hε)
    (by linarith)
  have hsq := (hop.add hW).add hψ
  rw [add_zero, add_zero] at hsq
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hsq
  filter_upwards [hsmall] with n hn
  rw [← add_zero ((_ : ℝ) + _ + _), ← measureReal_empty
    (μ := (Measure.pi fun i => ν (b n i)).prod (stdGaussian (EuclideanSpace ℝ (ι n × ι n))))]
  refine measureReal_prod_le_of_subset_union₄ (w := ∅) (fun p hp => ?_)
    (ae_forall_abs_signal_le (ν := ν) (b := b n) hR)
  intro hop' hW' hψ' _ hσ'
  simp only [Set.mem_ofPred_eq, not_le, not_lt] at hp hop' hW' hψ'
  refine absurd hp (not_le.2 ?_)
  have hv := norm_toLp_signal_le (s := p.1) hσ' (show |R| ≤ Λ by linarith)
  have h1 := abs_average_ampMemField_perturb_sub_le (K := K) (hg n) (B := B) (Λ := Λ)
    (e := e n) (E := E n) (lam := lamSeq n) (A := goeAction p.2) (s := p.1)
    (fun j hj => single_le_sum (f := fun k => |E n k|) (fun _ _ => abs_nonneg _)
      (mem_range.2 hj)) (he n) hΛ hB (by linarith) hn.1 (by linarith) (hfg n) (hfg' n) hv
    (fun m m' k => (norm_goeAction_sub_le hLop.le hop' m m' k).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
    (fun _ _ => rfl) hW' hψL hn.2.1
  refine (abs_sub_le _ ((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ψ (fun a => ampMemField (lamSeq n)
    (fun k i => f k (p.1 i)) (fun k i => f' k (p.1 i)) (goeAction p.2)
    (WithLp.toLp 2 fun i => σ (p.1 i)) (a + 1) i, p.1 i)) _).trans_lt ?_
  linarith [h1.trans_lt hn.2.2]


/-- State evolution for Lipschitz denoisers of the history multiplied by factors `r n → 1`. -/
private theorem tendsto_measureReal_ampMemField_goeAction_of_scaled (hσ : Measurable σ)
    (hR : ∀ j, ∀ᵐ s ∂ν j, |σ s| ≤ R)
    (hcard : ∀ j, Tendsto (fun n => Fintype.card {i // b n i = j}) atTop atTop)
    (hc : ∀ j, Tendsto (fun n => (Fintype.card {i // b n i = j} : ℝ) / Fintype.card (ι n))
      atTop (𝓝 (c j)))
    (h : IsAmpLipschitzDenoisers f f' C L M) (hlam : Tendsto lamSeq atTop (𝓝 lam))
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 1)) {ρ : ℝ≥0} (hρ : ∀ n, |r n| ≤ ρ) {K : ℕ}
    {ψ : (Fin K → ℝ) × S → ℝ} (hψm : Measurable ψ) {Cψ : ℝ} (hC : 0 ≤ Cψ)
    (hψC : ∀ x v, |ψ (x, v)| ≤ Cψ * (1 + ∑ a, x a ^ 2)) {Lψ : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ((Measure.pi fun i => ν (b n i)).prod
        (stdGaussian (EuclideanSpace ℝ (ι n × ι n)))).real
          {p | ε ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ψ (fun a =>
              ampMemField (lamSeq n) (fun k i x => r n * f k (p.1 i) x)
                (fun k i x a => r n * f' k (p.1 i) x a)
                (goeAction p.2) (WithLp.toLp 2 fun i => σ (p.1 i)) (a + 1) i, p.1 i) -
            ∫ q, ψ (fun a => ampMemMean (ν̄) σ lam f a * σ q.1 + q.2 a, q.1)
              ∂(ν̄).prod (multivariateGaussian 0
                (Matrix.of fun a a' : Fin K => ampMemCov (ν̄) σ lam f a a'))|}) atTop (𝓝 0) := by
  refine tendsto_measureReal_ampMemField_goeAction_of_tendsto_lipschitz (ν := ν) (b := b) (c := c)
    hσ hR hcard hc h hlam (g := fun n k s x => r n * f k s x)
    (g' := fun n k s x a => r n * f' k s x a) (fun n => h.const_mul (hρ n))
    (E := fun n k => |r n - 1| * (C k + (k + 1) * L k)) (fun k => ?_) (fun n k s x => ?_)
    (fun n k s x a => ?_) hψm hC hψC hψL hε
  · simpa using ((hr.sub_const 1).abs).mul_const ((C k : ℝ) + (k + 1) * L k)
  · rw [← sub_one_mul, abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((h.abs_le _ _ _).trans ?_) (abs_nonneg _)
    have h1 := norm_nonneg x
    have h2 := (C k).coe_nonneg
    have h3 := (L k).coe_nonneg
    have h4 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [mul_nonneg h2 h1, mul_nonneg h3 h1, mul_nonneg h4 h3]
  · rw [← sub_one_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ((h.abs_deriv_le _ _ _ _).trans ?_) (abs_nonneg _)
    have h1 := (C k).coe_nonneg
    have h2 := (L k).coe_nonneg
    have h3 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [mul_nonneg h3 h2]

/-- **State evolution for Lipschitz denoisers of one earlier iterate**, jointly for the iterates at
finitely many times `τ a`, for denoisers multiplied by factors `r n → 1`: the empirical average of a
pseudo-Lipschitz function of order `2` of the iterates and of the side information converges in
probability to its expectation under `μ_{τ a} σ(s) + Z_a`. -/
theorem tendsto_measureReal_ampDelayField_goeAction_joint_of_lipschitz
    (d : ∀ k : ℕ, Fin (k + 1)) (hσ : Measurable σ) (hR : ∀ s, |σ s| ≤ R)
    (hcard : ∀ j, Tendsto (fun n => Fintype.card {i // b n i = j}) atTop atTop)
    (hc : ∀ j, Tendsto (fun n => (Fintype.card {i // b n i = j} : ℝ) / Fintype.card (ι n))
      atTop (𝓝 (c j)))
    {f f' : ℕ → S → ℝ → ℝ} (hfm : ∀ k, Measurable fun q : ℝ × S => f k q.2 q.1)
    (hf0 : ∀ k s, |f k s 0| ≤ C k) (hfd : ∀ k s x, HasDerivAt (f k s) (f' k s x) x)
    (hfb : ∀ k s x, |f' k s x| ≤ L k) (hfl : ∀ k s, LipschitzWith (M k) (f' k s))
    (hlam : Tendsto lamSeq atTop (𝓝 lam)) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 1))
    {A : Type*} [Fintype A] [DecidableEq A] (τ : A → ℕ) {ψ : (A → ℝ) × S → ℝ}
    (hψm : Measurable ψ) {Cψ : ℝ} (hC : 0 ≤ Cψ)
    (hψC : ∀ x v, |ψ (x, v)| ≤ Cψ * (1 + ∑ a, x a ^ 2)) {Lψ : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ((Measure.pi fun i => ν (b n i)).prod
        (stdGaussian (EuclideanSpace ℝ (ι n × ι n)))).real
          {p | ε ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ψ (fun a =>
              ampDelayField d (lamSeq n) (fun k i x => r n * f k (p.1 i) x)
                (fun k i x => r n * f' k (p.1 i) x)
                (goeAction p.2) (WithLp.toLp 2 fun i => σ (p.1 i)) (τ a) i, p.1 i) -
            ∫ q, ψ (fun a => (ampStateEvolutionAt d (ν̄) σ lam f (τ a)).1 * σ q.1 + q.2 a, q.1)
              ∂(ν̄).prod (multivariateGaussian 0 (Matrix.of fun a a' =>
                ampCovarianceAt d (ν̄) σ lam f (τ a) (τ a')))|}) atTop (𝓝 0) := by
  set K := univ.sup τ
  have hτ (a) : τ a < K + 1 := Nat.lt_succ_of_le (le_sup (mem_univ a))
  have := isProbabilityMeasure_mixture (ν := ν) hcard hc
  have h := isAmpLipschitzDenoisers_ampAt d hσ hR hfm hf0 hfd hfb hfl
  obtain ⟨ρ, hρ⟩ := (Metric.isBounded_range_of_tendsto r hr).exists_norm_le
  have hρ' (n) : |r n| ≤ ρ.toNNReal :=
    (hρ _ (Set.mem_range_self n)).trans (Real.le_coe_toNNReal ρ)
  have hcons : Measurable fun q : (Fin K → ℝ) × S =>
      (Fin.cons (α := fun _ => ℝ) (σ q.2) q.1 : Fin (K + 1) → ℝ) := by
    refine Measurable.of_eval fun t => ?_
    induction t using Fin.cases with
    | zero => exact hσ.comp measurable_snd
    | succ j => exact (measurable_pi_apply j).comp measurable_fst
  have hΦ := pseudoLipschitz_comp_cons (fun a => (⟨τ a, hτ a⟩ : Fin (K + 1))) hR hC hψC hψL
  have hsym := tendsto_measureReal_ampMemField_goeAction_of_scaled (ν := ν) (b := b) (c := c)
    hσ (fun j => ae_of_all _ hR) hcard hc h hlam hr hρ' (K := K)
    (ψ := fun q => ψ (fun a => Fin.cons (α := fun _ => ℝ) (σ q.2) q.1 ⟨τ a, hτ a⟩, q.2))
    (hψm.comp ((Measurable.of_eval fun a =>
      (measurable_pi_apply _).comp hcons).prodMk measurable_snd)) (by positivity) hΦ.1 hΦ.2 hε
  have hE := integral_prod_ampMemCov_ampAt (p := d) (ν := ν̄) (σ := σ) (lam := lam) (g := f)
    (n := K) hσ hfm (fun m => h.posSemidef_ampMemCov hσ (ae_of_all _ hR) m)
    (fun a => ⟨τ a, hτ a⟩) hψm
  simp only [mul_ite, mul_zero] at hsym
  refine hsym.congr fun n => congrArg _ (Set.ext fun p => ?_)
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← hE]
  refine iff_of_eq (congrArg (fun y => ε ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * y - _|)
    (sum_congr rfl fun i _ => congrArg ψ (Prod.ext (funext fun a => ?_) rfl)))
  exact cons_iterate_apply (h := ampDelayField d (lamSeq n) (fun k i x => r n * f k (p.1 i) x)
    (fun k i x => r n * f' k (p.1 i) x) (goeAction p.2) (WithLp.toLp 2 fun i => σ (p.1 i)))
    ampMemField_zero i ⟨τ a, hτ a⟩

end Evolution

end ProbabilityTheory

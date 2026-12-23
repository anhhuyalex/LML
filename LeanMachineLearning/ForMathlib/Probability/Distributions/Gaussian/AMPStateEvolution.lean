/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiTranspose
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AMPAverages
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AMPStep

/-!
# State evolution of approximate message passing for the spiked Gaussian matrix

For a bounded i.i.d. signal and denoisers that are bounded with bounded Lipschitz derivative, the
empirical averages of the message passing iterates converge in probability to the expectations
given by the state evolution recursion, for every fixed number of iterations.

## Main results

* `ProbabilityTheory.ampStateEvolution`: the state evolution recursion.
* `ProbabilityTheory.tendsto_measureReal_ampField_goeAction`: state evolution.

## References

* E. Bolthausen, *An iterative construction of solutions of the TAP equations for the
  Sherrington-Kirkpatrick model*, Comm. Math. Phys. 325 (2014).
* M. Bayati and A. Montanari, *The dynamics of message passing on dense graphs*, IEEE Trans.
  Inform. Theory 57 (2011).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InnerProductSpace Finset Filter Topology
open scoped RealInnerProductSpace NNReal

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

/-! ### The limit along one realisation -/

section Path

variable {K : ℕ}

/-- The signal of size `n` read off a sequence of samples. -/
private def ampSignal (x : ℕ → ℝ × (Fin K → ℝ)) (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => (x i).1

/-- The noise vectors of size `n` read off a sequence of samples. -/
private def ampNoise (x : ℕ → ℝ × (Fin K → ℝ)) (n : ℕ) (j : Fin K) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => (x i).2 j

/-- Replacing the iterates by their Gaussian approximation in a weighted average is harmless when
the two are close in normalised norm. -/
private theorem tendsto_average_sub {x : ℕ → ℝ × (Fin K → ℝ)} {h : ∀ n, Fin n → ℝ}
    {wt : ℝ × (Fin K → ℝ) → ℝ} {Ψ : ℝ × ℝ → ℝ} {L : ℝ≥0}
    (hL : ∀ v, LipschitzWith L fun t => Ψ (t, v)) {c : ℝ} {θ : ℕ → Fin K → ℝ} {E : ℕ → ℝ}
    (hclose : Tendsto (fun n : ℕ => √((n : ℝ)⁻¹ * ∑ i : Fin n,
      (h n i - (c * (x i).1 + ∑ j, θ n j * (x i).2 j)) ^ 2)) atTop (𝓝 0)) {C : ℝ}
    (hwt : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * ∑ i : Fin n, wt (x i) ^ 2 ≤ C)
    (hunif : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (∑ i ∈ range n,
      wt (x i) * Ψ (c * (x i).1 + ∑ j, θ n j * (x i).2 j, (x i).1)) - E n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (∑ i : Fin n, wt (x i) * Ψ (h n i, (x i).1)) - E n)
      atTop (𝓝 0) := by
  set h' := fun (n : ℕ) (i : Fin n) => c * (x i).1 + ∑ j, θ n j * (x i).2 j with hh'
  have hdiff : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ i : Fin n, wt (x i) * (Ψ (h n i, (x i).1) - Ψ (h' n i, (x i).1))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ => √C * L *
      √((n : ℝ)⁻¹ * ∑ i : Fin n, (h n i - h' n i) ^ 2)) ?_ ?_
    · filter_upwards [hwt] with n hn
      have hn0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
      have h1 : |∑ i : Fin n, wt (x i) * (Ψ (h n i, (x i).1) - Ψ (h' n i, (x i).1))| ≤
          √(∑ i : Fin n, wt (x i) ^ 2) * (L * √(∑ i : Fin n, (h n i - h' n i) ^ 2)) := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have h2 := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i : Fin n => |wt (x i)|)
          fun i => L * |h n i - h' n i|
        simp only [mul_pow, sq_abs, ← mul_sum] at h2
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq L.coe_nonneg] at h2
        refine le_trans (sum_le_sum fun i _ => ?_) h2
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        simpa only [Real.dist_eq] using (hL (x i).1).dist_le_mul (h n i) (h' n i)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hn0]
      refine (mul_le_mul_of_nonneg_left h1 hn0).trans ?_
      have h3 : √C * L * √((n : ℝ)⁻¹ * ∑ i : Fin n, (h n i - h' n i) ^ 2) ≥
          √((n : ℝ)⁻¹ * ∑ i : Fin n, wt (x i) ^ 2) * L *
            √((n : ℝ)⁻¹ * ∑ i : Fin n, (h n i - h' n i) ^ 2) := by
        gcongr
      refine le_trans (le_of_eq ?_) h3
      rw [Real.sqrt_mul hn0, Real.sqrt_mul hn0]
      linear_combination (-(√(∑ i : Fin n, wt (x i) ^ 2) * L *
        √(∑ i : Fin n, (h n i - h' n i) ^ 2))) * Real.mul_self_sqrt hn0
    · simpa using hclose.const_mul (√C * L)
  have := hdiff.add hunif
  rw [add_zero] at this
  refine this.congr fun n => ?_
  rw [← Fin.sum_univ_eq_sum_range fun i => wt (x i) *
    Ψ (c * (x i).1 + ∑ j, θ n j * (x i).2 j, (x i).1), ← add_sub_assoc, ← mul_add,
    ← sum_add_distrib]
  exact congrArg (fun y => (n : ℝ)⁻¹ * y - E n)
    (sum_congr rfl fun i _ => by simp only [hh']; ring)

/-- The coefficients of the noises in the Gaussian approximation of the `k`-th iterate. -/
private def ampCoeff (lam : ℝ) (f f' : ℕ → ℝ → ℝ) (x : ℕ → ℝ × (Fin K → ℝ))
    (w : ∀ n, ℕ → EuclideanSpace ℝ (Fin n)) (k n : ℕ) : Fin K → ℝ := fun j =>
  if (j : ℕ) < k then
    ⟪ampQuery lam f f' (ampSignal x n) (w n) j,
      ampDrive f (k - 1)
        (ampField lam f f' (answerAction (w n)) (ampSignal x n) (k - 1))⟫ / √n
  else 0

/-- The properties of a realisation of the signal and the noises used in the induction. -/
private structure IsTypical (μ : Measure ℝ) (lam R : ℝ) (f f' : ℕ → ℝ → ℝ) (B : ℕ → ℝ≥0)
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
private def IsClose (μ : Measure ℝ) (lam : ℝ) (f f' : ℕ → ℝ → ℝ) (x : ℕ → ℝ × (Fin K → ℝ))
    (w : ∀ n, ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : Prop :=
  Tendsto (fun n : ℕ => √((n : ℝ)⁻¹ * ∑ i : Fin n,
      (ampField lam f f' (answerAction (w n)) (ampSignal x n) k i -
        ((ampStateEvolution μ lam f k).1 * (x i).1 +
          ∑ j, ampCoeff lam f f' x w k n j * (x i).2 j)) ^ 2)) atTop (𝓝 0) ∧
    Tendsto (fun n => √(∑ j, ampCoeff lam f f' x w k n j ^ 2)) atTop
      (𝓝 (ampStateEvolution μ lam f k).2)

/-- The normalised norm of a bounded signal is bounded. -/
private theorem norm_ampSignal_div_le {x : ℕ → ℝ × (Fin K → ℝ)} {R : ℝ}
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
private theorem sum_ampCoeff_succ_mul {lam : ℝ} {f f' : ℕ → ℝ → ℝ}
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
private theorem isClose_zero : IsClose μ lam f f' x w 0 := by
  have hc (n : ℕ) : ampCoeff lam f f' x w 0 n = 0 := by
    funext j
    simp [ampCoeff]
  refine ⟨tendsto_const_nhds.congr fun n => ?_, tendsto_const_nhds.congr fun n => by simp [hc]⟩
  simp [hc, ampField_zero, ampSignal]

omit [IsProbabilityMeasure μ] in
private theorem abs_ampCoeff_le (hB : ∀ k x, |f k x| ≤ B k) {k : ℕ} (hk : k ≤ K) (n : ℕ) :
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
private theorem tendsto_of_isClose (ht : IsTypical μ lam R f f' B x w)
    (hB : ∀ k x, |f k x| ≤ B k) {k : ℕ} (hk : k < K) (hc : IsClose μ lam f f' x w k)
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
  exact tendsto_average_sub (h := fun n i =>
      ampField lam f f' (answerAction (w n)) (ampSignal x n) k i)
    hLc hc.1 hC (ht.average k hk.le wt Ψ hwt hΨ hk _ fun n => abs_ampCoeff_le hB hk.le n)

omit [IsProbabilityMeasure μ] in
/-- Weighted averages with a weight depending on the signal converge to their state evolution
values. -/
private theorem tendsto_signal_average (ht : IsTypical μ lam R f f' B x w)
    (hB : ∀ k x, |f k x| ≤ B k) {k : ℕ} (hk : k < K) (hc : IsClose μ lam f f' x w k)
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
  have h := tendsto_of_isClose ht hB hk hc hwt hΨ hLc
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
private theorem tendsto_onsager (ht : IsTypical μ lam R f f' B x w)
    (hB : ∀ k x, |f k x| ≤ B k) (hf : ∀ k x, HasDerivAt (f k) (f' k x) x)
    (hL : ∀ k x, |f' k x| ≤ L k) (hM : ∀ k, LipschitzWith (M k) (f' k)) {k : ℕ} (hk : k < K)
    (hc : IsClose μ lam f f' x w k) (j : Fin K) :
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
  have h1 := tendsto_of_isClose ht hB hk hc (wt := fun y => y.2 j) (Ψ := fun p => f k p.1)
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
private theorem lipschitzWith_denoiser (hB : ∀ k x, |f k x| ≤ B k)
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

/-- One step of the induction: the squared size of the noise coefficients converges. -/
private theorem tendsto_ampCoeff_norm (ht : IsTypical μ lam R f f' B x w)
    (hB : ∀ k x, |f k x| ≤ B k) (hf : ∀ k x, HasDerivAt (f k) (f' k x) x)
    (hL : ∀ k x, |f' k x| ≤ L k) {k : ℕ} (hk : k < K) (hc : IsClose μ lam f f' x w k) :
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
  set h' := ampField lam f f' (answerAction (w n)) (ampSignal x n) k with hh'
  set q := ampQuery lam f f' (ampSignal x n) (w n) with hq
  have hP := sum_sq_inner_gramSchmidtNormed (f := fun j => ampDrive f j
    (ampField lam f f' (answerAction (w n)) (ampSignal x n) j)) k.lt_succ_self
  rw [← ampQuery_def, ← hq, EuclideanSpace.real_norm_sq_eq] at hP
  simp only [ampDrive_apply, ← hh'] at hP
  rw [← hP, mul_sum]
  have hsum : ∑ j : Fin K, ampCoeff lam f f' x w (k + 1) n j ^ 2 =
      ∑ j ∈ range (k + 1), (⟪q j, ampDrive f k h'⟫ / √n) ^ 2 := by
    have h1 (j : Fin K) : ampCoeff lam f f' x w (k + 1) n j ^ 2 =
        if (j : ℕ) < k + 1 then (⟪q j, ampDrive f k h'⟫ / √n) ^ 2 else 0 := by
      rw [ampCoeff]
      split_ifs <;> simp [hq, hh']
    rw [sum_congr rfl fun j _ => h1 j, Fin.sum_univ_eq_sum_range fun j =>
      if j < k + 1 then (⟪q j, ampDrive f k h'⟫ / √n) ^ 2 else 0, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [hsum]
  exact sum_congr rfl fun j _ => by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), inv_mul_eq_div]

omit [IsProbabilityMeasure μ] in
/-- The distance of the next iterate to its Gaussian approximation, at a fixed size. -/
private theorem sqrt_mean_sq_ampField_succ_le (ht : IsTypical μ lam R f f' B x w)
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
private theorem tendsto_ampField_succ (ht : IsTypical μ lam R f f' B x w)
    (hR : ∀ᵐ v ∂μ, |v| ≤ R)
    (hB : ∀ k x, |f k x| ≤ B k) (hf : ∀ k x, HasDerivAt (f k) (f' k x) x)
    (hL : ∀ k x, |f' k x| ≤ L k) (hM : ∀ k, LipschitzWith (M k) (f' k)) {k : ℕ} (hk : k < K)
    (hc : IsClose μ lam f f' x w k) :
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
private theorem isClose_of_isTypical (ht : IsTypical μ lam R f f' B x w)
    (hR : ∀ᵐ v ∂μ, |v| ≤ R)
    (hB : ∀ k x, |f k x| ≤ B k) (hf : ∀ k x, HasDerivAt (f k) (f' k x) x)
    (hL : ∀ k x, |f' k x| ≤ L k) (hM : ∀ k, LipschitzWith (M k) (f' k)) :
    ∀ k ≤ K, IsClose μ lam f f' x w k := by
  intro k
  induction k with
  | zero => exact fun _ => isClose_zero
  | succ k ih =>
    intro hk
    have hk' : k < K := hk
    have hc := ih hk'.le
    exact ⟨tendsto_ampField_succ ht hR hB hf hL hM hk' hc,
      tendsto_ampCoeff_norm ht hB hf hL hk' hc⟩

end Induction

end Path

/-! ### Typical realisations -/

section Random

variable {K : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {lam R : ℝ} {f f' : ℕ → ℝ → ℝ}
  {B L M : ℕ → ℝ≥0}

local notation "γK" => Measure.pi fun _ : Fin K => gaussianReal 0 1

local notation "𝐏" => Measure.infinitePi fun _ : ℕ => μ.prod γK

/-- The first `n` samples are a signal of i.i.d. entries and independent standard Gaussian
vectors. -/
private theorem measurePreserving_ampSample (n : ℕ) :
    MeasurePreserving (fun x : ℕ → ℝ × (Fin K → ℝ) => (ampSignal x n, ampNoise x n)) 𝐏
      (((Measure.pi fun _ : Fin n => μ).map (WithLp.toLp 2)).prod
        (Measure.pi fun _ : Fin K => stdGaussian (EuclideanSpace ℝ (Fin n)))) := by
  have h1 : MeasurePreserving (fun (x : ℕ → ℝ × (Fin K → ℝ)) (i : Fin n) => x i) 𝐏
      (Measure.pi fun _ : Fin n => μ.prod γK) := by
    refine ⟨by fun_prop, ?_⟩
    have hind : iIndepFun (fun (i : ℕ) (x : ℕ → ℝ × (Fin K → ℝ)) => x i) 𝐏 :=
      iIndepFun_infinitePi fun _ => measurable_id
    have h := (iIndepFun_iff_map_fun_eq_pi_map
      fun i : Fin n => (measurable_pi_apply (i : ℕ)).aemeasurable).1
      (hind.precomp (g := fun i : Fin n => (i : ℕ)) Fin.val_injective)
    rw [h]
    exact congrArg _ (funext fun i => (measurePreserving_eval_infinitePi _ _).map_eq)
  have h2 := measurePreserving_arrowProdEquivProdArrow ℝ (Fin K → ℝ) (Fin n) (fun _ => μ)
    fun _ => γK
  have h3 := (MeasurePreserving.id (Measure.pi fun _ : Fin n => μ)).prod
    (measurePreserving_pi_pi_swap fun (_ : Fin n) (_ : Fin K) => gaussianReal 0 1)
  have h4 : MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
      (Measure.pi fun _ : Fin n => μ) ((Measure.pi fun _ : Fin n => μ).map (WithLp.toLp 2)) :=
    ⟨by fun_prop, rfl⟩
  have h5 : MeasurePreserving
      (fun (g : Fin K → Fin n → ℝ) j => (WithLp.toLp 2 (g j) : EuclideanSpace ℝ (Fin n)))
      (Measure.pi fun _ : Fin K => Measure.pi fun _ : Fin n => gaussianReal 0 1)
      (Measure.pi fun _ : Fin K => stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    measurePreserving_pi _ _ fun _ => ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  exact (h4.prod h5).comp (h3.comp (h2.comp h1))

/-- The signal entries are almost surely bounded. -/
private theorem ae_abs_signal_le (hR : ∀ᵐ v ∂μ, |v| ≤ R) :
    ∀ᵐ x ∂𝐏, ∀ i, |(x i).1| ≤ R := by
  refine ae_all_iff.2 fun i => ?_
  have h : MeasurePreserving (fun x : ℕ → ℝ × (Fin K → ℝ) => (x i).1) 𝐏 μ :=
    measurePreserving_fst.comp (measurePreserving_eval_infinitePi _ i)
  exact ae_of_ae_map h.aemeasurable (h.map_eq.symm ▸ hR)

/-- The strong law for the squared norms of the noise vectors. -/
private theorem ae_noise_sq_le :
    ∀ᵐ x ∂𝐏, ∀ j : Fin K, ∃ C, ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ∑ i : Fin n, (x i).2 j ^ 2 ≤ C := by
  refine ae_all_iff.2 fun j => ?_
  set F := fun y : ℝ × (Fin K → ℝ) => y.2 j ^ 2 with hF
  have hFm : Measurable F := by fun_prop
  have hFi : Integrable F (μ.prod γK) := (memLp_snd_apply_prod_pi_gaussianReal j).integrable_sq
  have heval (i : ℕ) : MeasurePreserving (fun x : ℕ → ℝ × (Fin K → ℝ) => x i) 𝐏 (μ.prod γK) :=
    measurePreserving_eval_infinitePi _ i
  have hind : iIndepFun (fun (i : ℕ) (x : ℕ → ℝ × (Fin K → ℝ)) => x i) 𝐏 :=
    iIndepFun_infinitePi fun _ => measurable_id
  have h := strong_law_ae_real (μ := 𝐏) (fun i x => F (x i))
    ((heval 0).integrable_comp_of_integrable hFi)
    (fun i j' hij => (hind.indepFun hij).comp hFm hFm)
    fun i => IdentDistrib.comp ⟨(heval i).aemeasurable, (heval 0).aemeasurable,
      by rw [(heval i).map_eq, (heval 0).map_eq]⟩ hFm
  filter_upwards [h] with x hx
  refine ⟨(∫ y, F (y 0) ∂𝐏) + 1,
    (hx.eventually_le_const (lt_add_one _)).mono fun n hn => ?_⟩
  rw [Fin.sum_univ_eq_sum_range fun i => (x i).2 j ^ 2, inv_mul_eq_div]
  exact hn

/-- The queries of the iteration have overlaps with the noises tending to zero. -/
private theorem ae_tendsto_overlap (hf : ∀ k, Measurable (f k)) (hf' : ∀ k, Measurable (f' k))
    {Z : ∀ n, EuclideanSpace ℝ (Fin n) × (Fin K → EuclideanSpace ℝ (Fin n)) →
      Fin K → EuclideanSpace ℝ (Fin n)} (hZm : ∀ n, Measurable (Z n))
    (hZ : ∀ n v g (k : Fin K), ampQuery lam f f' v (zeroExt (Z n (v, g))) k ≠ 0 →
      Z n (v, g) k = g k -
        ∑ l ∈ range k, ⟪ampQuery lam f f' v (zeroExt (Z n (v, g))) l, g k⟫ •
          ampQuery lam f f' v (zeroExt (Z n (v, g))) l +
        (√2 - 1) • ⟪ampQuery lam f f' v (zeroExt (Z n (v, g))) k, g k⟫ •
          ampQuery lam f f' v (zeroExt (Z n (v, g))) k +
        ∑ l ∈ range k, ⟪zeroExt (Z n (v, g)) l, ampQuery lam f f' v (zeroExt (Z n (v, g))) k⟫ •
          ampQuery lam f f' v (zeroExt (Z n (v, g))) l) (j : Fin K) {l : ℕ} (hl : l ≤ (j : ℕ)) :
    ∀ᵐ x ∂𝐏, Tendsto (fun n => ⟪ampQuery lam f f' (ampSignal x n)
        (zeroExt (Z n (ampSignal x n, ampNoise x n))) l, ampNoise x n j⟫ / √n) atTop (𝓝 0) := by
  set F := fun (n : ℕ) (p : EuclideanSpace ℝ (Fin n) × (Fin K → EuclideanSpace ℝ (Fin n))) =>
    ampQuery lam f f' p.1 (zeroExt (Z n p)) l with hF
  have hFm (n) : Measurable (F n) :=
    measurable_ampQuery hf hf' measurable_fst (hZm n) l
  have hXm (n) : Measurable fun p : EuclideanSpace ℝ (Fin n) × (Fin K → EuclideanSpace ℝ (Fin n))
      => ⟪F n p, p.2 j⟫ / √n := by
    have h : Measurable fun p : EuclideanSpace ℝ (Fin n) ×
        (Fin K → EuclideanSpace ℝ (Fin n)) => ⟪F n p, p.2 j⟫ :=
      Measurable.inner (hFm n) ((measurable_pi_apply j).comp measurable_snd)
    exact h.div_const _
  have hcausal (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) (g) (y) :
      F n (v, Function.update g j y) = F n (v, g) := by
    have hw (g' : Fin K → EuclideanSpace ℝ (Fin n)) (i : ℕ) (hi : i < (j : ℕ)) :=
      zeroExt_recursion (hZ n v g') i (hi.trans j.isLt)
    refine (ampQuery_eq_of_recursion (j := j) (hw g) (hw (Function.update g j y))
      (fun i hi => ?_) l hl).symm
    have hiK : i < K := hi.trans j.isLt
    have h1 : zeroExt g i = g ⟨i, hiK⟩ := zeroExt_apply g ⟨i, hiK⟩
    have h2 : zeroExt (Function.update g j y) i = Function.update g j y ⟨i, hiK⟩ :=
      zeroExt_apply (Function.update g j y) ⟨i, hiK⟩
    rw [h1, h2, Function.update_of_ne (Fin.ne_of_val_ne hi.ne)]
  refine ae_tendsto_zero_of_lintegral_pow_four_le (C := 3) (fun n => ?_) fun n => ?_
  · exact (hXm n).comp (measurePreserving_ampSample (μ := μ) n).measurable
  have hm : Measurable fun p : EuclideanSpace ℝ (Fin n) × (Fin K → EuclideanSpace ℝ (Fin n)) =>
      ENNReal.ofReal ((⟪F n p, p.2 j⟫ / √n) ^ 4) := ((hXm n).pow_const 4).ennreal_ofReal
  have : IsProbabilityMeasure ((Measure.pi fun _ : Fin n => μ).map (WithLp.toLp 2)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  refine ((measurePreserving_ampSample (μ := μ) n).lintegral_comp hm).trans_le ?_
  rw [lintegral_prod _ hm.aemeasurable]
  refine (lintegral_mono fun v => ?_).trans
    ((lintegral_const _).trans_le (by rw [measure_univ, mul_one]))
  have hpow (g : Fin K → EuclideanSpace ℝ (Fin n)) :
      ENNReal.ofReal ((⟪F n (v, g), g j⟫ / √n) ^ 4) =
        ENNReal.ofReal (⟪F n (v, g), g j⟫ ^ 4) * ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity), div_pow, show (√(n : ℝ)) ^ 4 = (n : ℝ) ^ 2 by
      rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)], mul_one_div]
  have hFv : Measurable fun g => F n (v, g) := (hFm n).comp measurable_prodMk_left
  simp only [hpow]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  gcongr
  refine lintegral_inner_pow_four_pi_stdGaussian_le j hFv (hcausal n v) fun g => ?_
  simp only [hF, ampQuery_def]
  exact norm_gramSchmidtNormed_le _

/-- The empirical averages needed in the induction converge uniformly. -/
private theorem ae_average (hR : ∀ᵐ v ∂μ, |v| ≤ R) (hB : ∀ k x, |f k x| ≤ B k)
    (hf : ∀ k x, HasDerivAt (f k) (f' k x) x) (hL : ∀ k x, |f' k x| ≤ L k)
    (hM : ∀ k, LipschitzWith (M k) (f' k)) :
    ∀ᵐ x ∂𝐏, ∀ k ≤ K, ∀ (wt : ℝ × (Fin K → ℝ) → ℝ) (Ψ : ℝ × ℝ → ℝ),
      (wt = (fun _ => 1) ∨ wt = Prod.fst ∨ ∃ j, wt = fun y => y.2 j) →
      (Ψ = (fun p => f k p.1) ∨ Ψ = (fun p => f k p.1 ^ 2) ∨ Ψ = fun p => f' k p.1) → k < K →
      ∀ r : ℕ → Fin K → ℝ, (∀ n, r n ∈ Metric.closedBall 0 (∑ i ∈ range K, (B i : ℝ))) →
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (∑ i ∈ range n,
          wt (x i) * Ψ ((ampStateEvolution μ lam f k).1 * (x i).1 + ∑ j, r n j * (x i).2 j,
            (x i).1)) -
        ∫ y, wt y * Ψ ((ampStateEvolution μ lam f k).1 * y.1 + ∑ j, r n j * y.2 j, y.1)
          ∂μ.prod γK) atTop (𝓝 0) := by
  refine ae_all_iff.2 fun k => eventually_imp_distrib_left.2 fun _ => ?_
  have hS : ({fun _ => 1, Prod.fst} ∪ Set.range fun (j : Fin K) (y : ℝ × (Fin K → ℝ)) =>
      y.2 j).Countable := ((Set.toFinite _).union (Set.finite_range _)).countable
  have hT : ({fun p => f k p.1, fun p => f k p.1 ^ 2, fun p => f' k p.1} :
      Set (ℝ × ℝ → ℝ)).Countable := (Set.toFinite _).countable
  have hfm : Measurable (f k) := (lipschitzWith_denoiser hB hf hL k).1.continuous.measurable
  have hf'm : Measurable (f' k) := (hM k).continuous.measurable
  have h := (ae_ball_iff hS).2 fun wt hwt => (ae_ball_iff hT).2 fun Ψ hΨ =>
    show ∀ᵐ x ∂𝐏, ∀ r : ℕ → Fin K → ℝ,
        (∀ n, r n ∈ Metric.closedBall 0 (∑ i ∈ range K, (B i : ℝ))) →
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (∑ i ∈ range n,
            wt (x i) * Ψ ((ampStateEvolution μ lam f k).1 * (x i).1 + ∑ j, r n j * (x i).2 j,
              (x i).1)) -
          ∫ y, wt y * Ψ ((ampStateEvolution μ lam f k).1 * y.1 + ∑ j, r n j * y.2 j, y.1)
            ∂μ.prod γK) atTop (𝓝 0) by
      have hwt' : Measurable wt ∧ MemLp wt 2 (μ.prod γK) := by
        rcases hwt with (rfl | rfl) | ⟨j, rfl⟩
        · exact ⟨measurable_const, memLp_const 1⟩
        · exact ⟨measurable_fst, MemLp.of_bound measurable_fst.aestronglyMeasurable R
            (Measure.quasiMeasurePreserving_fst.ae hR)⟩
        · exact ⟨by fun_prop, memLp_snd_apply_prod_pi_gaussianReal j⟩
      rcases hΨ with rfl | rfl | rfl
      · exact ae_tendsto_average_comp_sum_mul hwt'.1 hwt'.2 (hfm.comp measurable_fst) (C := B k)
          (L := L k) (fun p => hB k _) (fun _ => (lipschitzWith_denoiser hB hf hL k).1) _ _
      · exact ae_tendsto_average_comp_sum_mul hwt'.1 hwt'.2 ((hfm.comp measurable_fst).pow_const 2)
          (C := (B k : ℝ) ^ 2) (L := 2 * B k * L k) (fun p => by
            rw [abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hB k _) 2)
          (fun _ => (lipschitzWith_denoiser hB hf hL k).2) _ _
      · exact ae_tendsto_average_comp_sum_mul hwt'.1 hwt'.2 (hf'm.comp measurable_fst) (C := L k)
          (L := M k) (fun p => hL k _) (fun _ => hM k) _ _
  filter_upwards [h] with x hx wt Ψ hwt hΨ _ r hr
  refine hx wt ?_ Ψ ?_ r hr
  · rcases hwt with rfl | rfl | ⟨j, rfl⟩
    exacts [Or.inl (Or.inl rfl), Or.inl (Or.inr rfl), Or.inr ⟨j, rfl⟩]
  · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hΨ

/-- Along a typical realisation, the average of a test function converges to its state evolution
value. -/
private theorem tendsto_test_average {x : ℕ → ℝ × (Fin K → ℝ)}
    {w : ∀ n, ℕ → EuclideanSpace ℝ (Fin n)} (hB : ∀ k x, |f k x| ≤ B k) {k : ℕ} (hk : k ≤ K)
    (hc : IsClose μ lam f f' x w k) {ψ : ℝ × ℝ → ℝ} (hψm : Measurable ψ) {C : ℝ}
    (hψC : ∀ p, |ψ p| ≤ C) {Lψ : ℝ≥0} (hψL : ∀ v, LipschitzWith Lψ fun t => ψ (t, v))
    (hu : ∀ r : ℕ → Fin K → ℝ, (∀ n, r n ∈ Metric.closedBall 0 (∑ i ∈ range K, (B i : ℝ))) →
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (∑ i ∈ range n,
          1 * ψ ((ampStateEvolution μ lam f k).1 * (x i).1 + ∑ j, r n j * (x i).2 j,
            (x i).1)) -
        ∫ y, 1 * ψ ((ampStateEvolution μ lam f k).1 * y.1 + ∑ j, r n j * y.2 j, y.1)
          ∂μ.prod γK) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n,
        ψ (ampField lam f f' (answerAction (w n)) (ampSignal x n) k i, (x i).1)) atTop
      (𝓝 (∫ q, ψ ((ampStateEvolution μ lam f k).1 * q.1 +
        (ampStateEvolution μ lam f k).2 * q.2, q.1) ∂μ.prod (gaussianReal 0 1))) := by
  set c := (ampStateEvolution μ lam f k).1 with hcdef
  have hbound : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * ∑ _i : Fin n, (1 : ℝ) ^ 2 ≤ 1 := by
    refine Eventually.of_forall fun n => ?_
    simp [inv_mul_le_one]
  have h1 := tendsto_average_sub (wt := fun _ => 1) (h := fun n i =>
      ampField lam f f' (answerAction (w n)) (ampSignal x n) k i) hψL hc.1 hbound
    (hu _ fun n => abs_ampCoeff_le hB hk n)
  have hcont := continuous_integral_mul_comp_const_mul_prod_gaussianReal (μ := μ) (h := fun _ =>
      1) (integrable_const 1)
    measurable_const hψm (fun v => (hψL v).continuous) hψC c
  have h2 := h1.add ((hcont.tendsto _).comp hc.2)
  rw [zero_add] at h2
  simp only [one_mul] at h2
  refine h2.congr fun n => ?_
  rw [Function.comp_apply, ← integral_prod_pi_gaussianReal_comp_sum_mul (μ := μ) (ampCoeff lam f
      f' x w k n)
    (F := fun p => ψ (c * p.1 + p.2, p.1)) (hψm.comp (by fun_prop))]
  exact sub_add_cancel _ _

/-- Almost surely, the average of a test function of the simulated iteration converges to its
state evolution value. -/
private theorem ae_tendsto_test_average (hR : ∀ᵐ v ∂μ, |v| ≤ R) (hB : ∀ k x, |f k x| ≤ B k)
    (hf : ∀ k x, HasDerivAt (f k) (f' k x) x) (hL : ∀ k x, |f' k x| ≤ L k)
    (hM : ∀ k, LipschitzWith (M k) (f' k))
    {Z : ∀ n, EuclideanSpace ℝ (Fin n) × (Fin K → EuclideanSpace ℝ (Fin n)) →
      Fin K → EuclideanSpace ℝ (Fin n)} (hZm : ∀ n, Measurable (Z n))
    (hZ : ∀ n v g (k : Fin K), ampQuery lam f f' v (zeroExt (Z n (v, g))) k ≠ 0 →
      Z n (v, g) k = g k -
        ∑ l ∈ range k, ⟪ampQuery lam f f' v (zeroExt (Z n (v, g))) l, g k⟫ •
          ampQuery lam f f' v (zeroExt (Z n (v, g))) l +
        (√2 - 1) • ⟪ampQuery lam f f' v (zeroExt (Z n (v, g))) k, g k⟫ •
          ampQuery lam f f' v (zeroExt (Z n (v, g))) k +
        ∑ l ∈ range k, ⟪zeroExt (Z n (v, g)) l, ampQuery lam f f' v (zeroExt (Z n (v, g))) k⟫ •
          ampQuery lam f f' v (zeroExt (Z n (v, g))) l)
    {ψ : ℝ × ℝ → ℝ} (hψm : Measurable ψ) {C : ℝ} (hψC : ∀ p, |ψ p| ≤ C) {Lψ : ℝ≥0}
    (hψL : ∀ v, LipschitzWith Lψ fun t => ψ (t, v)) :
    ∀ᵐ x ∂𝐏, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n,
        ψ (ampField lam f f' (answerAction (zeroExt (Z n (ampSignal x n, ampNoise x n))))
          (ampSignal x n) K i, (x i).1)) atTop
      (𝓝 (∫ q, ψ ((ampStateEvolution μ lam f K).1 * q.1 +
        (ampStateEvolution μ lam f K).2 * q.2, q.1) ∂μ.prod (gaussianReal 0 1))) := by
  have hfm (k) : Measurable (f k) := (lipschitzWith_denoiser hB hf hL k).1.continuous.measurable
  have hf'm (k) : Measurable (f' k) := (hM k).continuous.measurable
  set w := fun (x : ℕ → ℝ × (Fin K → ℝ)) (n : ℕ) =>
    zeroExt (Z n (ampSignal x n, ampNoise x n)) with hw
  have hov : ∀ᵐ x ∂𝐏, ∀ j : Fin K, ∀ l ≤ (j : ℕ), Tendsto (fun n =>
      ⟪ampQuery lam f f' (ampSignal x n) (w x n) l, ampNoise x n j⟫ / √n) atTop (𝓝 0) := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun l => eventually_imp_distrib_left.2 fun hl => ?_
    exact ae_tendsto_overlap hfm hf'm hZm hZ j hl
  filter_upwards [ae_abs_signal_le (K := K) hR, ae_noise_sq_le (K := K) (μ := μ), hov,
    ae_average (K := K) (lam := lam) hR hB hf hL hM,
    ae_tendsto_average_comp_sum_mul (K := K) (μ := μ) (wt := fun _ => 1) measurable_const
      (memLp_const 1) hψm hψC hψL (ampStateEvolution μ lam f K).1 (∑ i ∈ range K, (B i : ℝ))]
    with x h1 h2 h3 h4 h5
  have ht : IsTypical μ lam R f f' B x (w x) := by
    refine ⟨h1, h2, h3, fun n j h0 => ?_, h4⟩
    rw [hw]
    simp only [zeroExt_apply (Z n (ampSignal x n, ampNoise x n)) j]
    exact hZ n (ampSignal x n) (ampNoise x n) j h0
  exact tendsto_test_average hB le_rfl (isClose_of_isTypical ht hR hB hf hL hM K le_rfl)
      hψm hψC hψL h5

end Random

/-! ### State evolution -/

/-- Events about the last iterate have the same probability for the matrix iteration and for its
Gaussian representation. -/
private theorem prod_stdGaussian_ampField_eq {lam : ℝ} {f f' : ℕ → ℝ → ℝ}
    (hf : ∀ k, Measurable (f k)) (hf' : ∀ k, Measurable (f' k)) {n k : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin n)))
    {Z : EuclideanSpace ℝ (Fin n) × (Fin k → EuclideanSpace ℝ (Fin n)) →
      Fin k → EuclideanSpace ℝ (Fin n)} (hZm : Measurable Z)
    (hmap : ∀ v, (stdGaussian (EuclideanSpace ℝ (Fin n × Fin n))).map
        (fun G (j : Fin (k + 1)) => ampField lam f f' (goeAction G) v j) =
      (Measure.pi fun _ : Fin k => stdGaussian (EuclideanSpace ℝ (Fin n))).map
        fun g (j : Fin (k + 1)) => ampField lam f f' (answerAction (zeroExt (Z (v, g)))) v j)
    {S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S) :
    (ν.prod (stdGaussian (EuclideanSpace ℝ (Fin n × Fin n))))
        {p | (p.1, ampField lam f f' (goeAction p.2) p.1 k) ∈ S} =
      (ν.prod (Measure.pi fun _ : Fin k => stdGaussian (EuclideanSpace ℝ (Fin n))))
        {p | (p.1, ampField lam f f' (answerAction (zeroExt (Z p))) p.1 k) ∈ S} := by
  have hgoe : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n × Fin n) =>
      ampField lam f f' (goeAction p.2) p.1 k := by
    refine measurable_ampField hf hf' measurable_fst (fun m hm j => ?_) k
    simp only [goeAction_apply]
    exact (measurable_goeMul measurable_snd (hm j)).const_smul (√(Fintype.card (Fin n)))⁻¹
  have hans := measurable_ampField_answerAction (lam := lam) (f := f) (f' := f') hf hf'
    (x := Prod.fst) measurable_fst hZm k
  refine (Measure.prod_apply ((measurable_fst.prodMk hgoe) hS)).trans
    ((lintegral_congr fun v => ?_).trans
      (Measure.prod_apply ((measurable_fst.prodMk hans) hS)).symm)
  set T := {h : Fin (k + 1) → EuclideanSpace ℝ (Fin n) | (v, h (Fin.last k)) ∈ S} with hT
  have hTm : MeasurableSet T :=
    (measurable_const.prodMk (measurable_pi_apply (Fin.last k))) hS
  have h1 : Measurable fun G (j : Fin (k + 1)) => ampField lam f f' (goeAction G) v j := by
    refine Measurable.of_eval fun j => ?_
    refine measurable_ampField hf hf' measurable_const (fun m hm i => ?_) j
    simp only [goeAction_apply]
    exact (measurable_goeMul measurable_id (hm i)).const_smul (√(Fintype.card (Fin n)))⁻¹
  have h2 : Measurable fun g (j : Fin (k + 1)) =>
      ampField lam f f' (answerAction (zeroExt (Z (v, g)))) v j :=
    Measurable.of_eval fun j => measurable_ampField_answerAction hf hf' measurable_const
      (hZm.comp measurable_prodMk_left) j
  have h := congrArg (fun m => m T) (hmap v)
  simp only [Measure.map_apply h1 hTm, Measure.map_apply h2 hTm] at h
  exact h

/-- **State evolution** for approximate message passing with the spiked Gaussian matrix: for a
bounded i.i.d. signal and bounded denoisers with bounded Lipschitz derivatives, the empirical
average of a test function of the `k`-th iterate and the signal converges in probability to its
expectation under `μ_k V + τ_k Z`. -/
theorem tendsto_measureReal_ampField_goeAction {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {lam R : ℝ} {f f' : ℕ → ℝ → ℝ} {B L M : ℕ → ℝ≥0} (hR : ∀ᵐ v ∂μ, |v| ≤ R)
    (hB : ∀ k x, |f k x| ≤ B k) (hf : ∀ k x, HasDerivAt (f k) (f' k x) x)
    (hL : ∀ k x, |f' k x| ≤ L k) (hM : ∀ k, LipschitzWith (M k) (f' k)) (k : ℕ)
    {ψ : ℝ × ℝ → ℝ} (hψm : Measurable ψ) {C : ℝ} (hψC : ∀ p, |ψ p| ≤ C) {Lψ : ℝ≥0}
    (hψL : ∀ v, LipschitzWith Lψ fun t => ψ (t, v)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (((Measure.pi fun _ : Fin n => μ).map (WithLp.toLp 2)).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n × Fin n)))).real
          {p | ε ≤ |(n : ℝ)⁻¹ * ∑ i, ψ (ampField lam f f' (goeAction p.2) p.1 k i, p.1 i) -
            ∫ q, ψ ((ampStateEvolution μ lam f k).1 * q.1 +
              (ampStateEvolution μ lam f k).2 * q.2, q.1) ∂μ.prod (gaussianReal 0 1)|})
      atTop (𝓝 0) := by
  have hfm (k) : Measurable (f k) := (lipschitzWith_denoiser hB hf hL k).1.continuous.measurable
  have hf'm (k) : Measurable (f' k) := (hM k).continuous.measurable
  choose Z hZm hZ hmap using fun n =>
    exists_ampField_representation (ι := Fin n) (lam := lam) hfm hf'm k
  set E := ∫ q, ψ ((ampStateEvolution μ lam f k).1 * q.1 +
    (ampStateEvolution μ lam f k).2 * q.2, q.1) ∂μ.prod (gaussianReal 0 1)
  set P := Measure.infinitePi fun _ : ℕ => μ.prod (Measure.pi fun _ : Fin k => gaussianReal 0 1)
  set w := fun (x : ℕ → ℝ × (Fin k → ℝ)) (n : ℕ) =>
    zeroExt (Z n (ampSignal x n, ampNoise x n)) with hw
  set X := fun (n : ℕ) (x : ℕ → ℝ × (Fin k → ℝ)) => (n : ℝ)⁻¹ * ∑ i : Fin n,
    ψ (ampField lam f f' (answerAction (w x n)) (ampSignal x n) k i, (x i).1) with hX
  have hXae : ∀ᵐ x ∂P, Tendsto (fun n => X n x) atTop (𝓝 E) :=
    ae_tendsto_test_average hR hB hf hL hM hZm hZ hψm hψC hψL
  have hXm (n) : Measurable (X n) := by
    have h := measurable_ampField_answerAction (lam := lam) (f := f) (f' := f') hfm hf'm
      (x := fun x => ampSignal x n) (w := fun x => Z n (ampSignal x n, ampNoise x n))
      (measurePreserving_ampSample (μ := μ) n).measurable.fst
      ((hZm n).comp (measurePreserving_ampSample (μ := μ) n).measurable) k
    refine (Finset.measurable_sum _ fun i _ => hψm.comp ?_).const_mul _
    exact ((PiLp.continuous_apply 2 _ i).measurable.comp h).prodMk (by fun_prop)
  have hmeas := tendstoInMeasure_iff_norm.1 (tendstoInMeasure_of_tendsto_ae
    (fun n => (hXm n).aestronglyMeasurable) hXae) ε hε
  have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmeas
  refine h0.congr fun n => ?_
  have : IsProbabilityMeasure ((Measure.pi fun _ : Fin n => μ).map (WithLp.toLp 2)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  set S := {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
    ε ≤ |(n : ℝ)⁻¹ * ∑ i, ψ (q.2 i, q.1 i) - E|} with hS
  have hSm : MeasurableSet S := by
    refine measurableSet_le measurable_const
      (continuous_abs.measurable.comp (Measurable.sub_const ?_ _))
    refine (Finset.measurable_sum _ fun i _ => hψm.comp ?_).const_mul _
    have h : Measurable fun y : EuclideanSpace ℝ (Fin n) => y i :=
      (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).measurable
    exact (h.comp measurable_snd).prodMk (h.comp measurable_fst)
  have h1 := prod_stdGaussian_ampField_eq hfm hf'm
    ((Measure.pi fun _ : Fin n => μ).map (WithLp.toLp 2)) (hZm n) (hmap n) hSm
  have hans := measurable_ampField_answerAction (lam := lam) (f := f) (f' := f') hfm hf'm
    (x := Prod.fst) measurable_fst (hZm n) k
  have h2 := (measurePreserving_ampSample (μ := μ) (K := k) n).measure_preimage
    (((measurable_fst.prodMk hans) hSm).nullMeasurableSet)
  exact congrArg ENNReal.toReal (h2.trans h1.symm)

end ProbabilityTheory

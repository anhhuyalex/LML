/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module


public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.BipartiteChannel
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SideChannelVariance
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SideChannelConcentrationLimit

/-!
# Overlap concentration in the bipartite Gaussian channel

For a product prior on `ι₁ ⊕ ι₂` and bounded features `f k (x k)` of the coordinates, the
log-partition function of the bipartite channel has a variance of order `|ι₁|`, as long as the
aspect ratio `|ι₁| / |ι₂|` and the signal-to-noise ratios are bounded. The overlap of the features
of `ι₁` therefore concentrates on average over the signal-to-noise ratio of its side channel. This
bounds the error in the sum rule of the adaptive interpolation method. The coordinates need not be
identically distributed.

## Main results

* `ProbabilityTheory.variance_bipartite_le`: the variance of the log-partition function.
* `ProbabilityTheory.exists_forall_lintegral_bipartiteError_le`: the error of the sum rule tends
  to zero on average, uniformly in time and in the prior.

## References

* J. Barbier and N. Macris, *The adaptive interpolation method: a simple scheme to prove replica
  formulas in Bayesian inference*, arXiv:1705.02780.
-/

@[expose] public section

open MeasureTheory Real Set
open scoped ENNReal

namespace ProbabilityTheory

variable {S ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- The signal-to-noise ratios of the bipartite channel are nonnegative. -/
theorem bipartiteRatio_nonneg {lam : ℝ} (hlam : 0 ≤ lam) {θ : ℝ × ℝ × ℝ} (ht : θ.1 ≤ 1)
    (ha : 0 ≤ θ.2.1) (hb : 0 ≤ θ.2.2) (k : (ι₁ × ι₂ ⊕ ι₂) ⊕ ι₁) :
    0 ≤ bipartiteRatio ι₁ ι₂ lam θ k := by
  have := sub_nonneg.2 ht
  rcases k with (p | i) | j <;> simp only [bipartiteRatio_def, Sum.elim_inl, Sum.elim_inr] <;>
    positivity

/-- The sum of the signal-to-noise ratios. -/
private theorem sum_bipartiteRatio_le [Nonempty ι₂] {lam T M : ℝ} (hlam : 0 ≤ lam)
    {θ : ℝ × ℝ × ℝ} (ht : θ.1 ∈ Icc (0 : ℝ) 1) (ha : θ.2.1 ≤ T) (hb : θ.2.2 ≤ M) :
    ∑ k, bipartiteRatio ι₁ ι₂ lam θ k ≤ (lam + lam * T + M) * Fintype.card ι₁ := by
  have hn : (0 : ℝ) < Fintype.card ι₂ := Nat.cast_pos.2 Fintype.card_pos
  have h : ∑ k, bipartiteRatio ι₁ ι₂ lam θ k =
      (lam * (1 - θ.1) + lam * θ.2.1 + θ.2.2) * Fintype.card ι₁ := by
    simp only [bipartiteRatio_def, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
    field_simp
  rw [h]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  linarith [mul_nonneg hlam ht.1, mul_le_mul_of_nonneg_left ha hlam]

/-- The bound of one term of the energy. -/
private theorem abs_sq_sqrt_mul_sub_mul_le {r B p q w : ℝ} (hr : 0 ≤ r) (hp : |p| ≤ B ^ 2)
    (hq : |q| ≤ B ^ 2) (hw : |w| ≤ B ^ 2) : |√r ^ 2 * (p - q) * w| ≤ r * (2 * B ^ 4) := by
  have h : |(p - q) * w| ≤ 2 * B ^ 4 := by
    rw [abs_mul]
    exact (mul_le_mul ((abs_sub _ _).trans (add_le_add hp hq)) hw (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  rw [sq_sqrt hr, mul_assoc, abs_mul, abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left h hr

/-- The energy at one coordinate of `ι₂`, for `m` products and one side observation. -/
private theorem card_mul_add_mul_le {m n lam t a T D : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t)
    (ha : a ≤ T) (hD : 0 ≤ D) (hn : 0 < n) (hm : 0 ≤ m) :
    m * (lam * (1 - t) / n * D) + lam * (m / n) * a * D ≤ lam * (m / n) * (1 + T) * D := by
  have h := mul_le_mul_of_nonneg_left (show 1 - t + a ≤ 1 + T by linarith)
    (mul_nonneg (mul_nonneg hlam (div_nonneg hm hn.le)) hD)
  refine (le_of_eq ?_).trans (h.trans_eq (by ring))
  field_simp

/-- One term of the effect of a change of the signal on the energy. -/
private theorem abs_bipartite_term_le {f : ι₁ ⊕ ι₂ → S → ℝ} {B : ℝ} (hB : 1 ≤ B)
    (hfb : ∀ k x, |f k x| ≤ B) {lam : ℝ} {θ : ℝ × ℝ × ℝ} (k)
    (hr : 0 ≤ bipartiteRatio ι₁ ι₂ lam θ k) (ξ ξ' x : ι₁ ⊕ ι₂ → S) :
    |√(bipartiteRatio ι₁ ι₂ lam θ k) ^ 2 *
        (bipartiteFeature (fun j x => f (.inl j) (x (.inl j))) (fun i x => f (.inr i) (x (.inr i)))
          k ξ - bipartiteFeature (fun j x => f (.inl j) (x (.inl j)))
            (fun i x => f (.inr i) (x (.inr i))) k ξ') *
        bipartiteFeature (fun j x => f (.inl j) (x (.inl j))) (fun i x => f (.inr i) (x (.inr i)))
          k x| ≤ bipartiteRatio ι₁ ι₂ lam θ k * (2 * B ^ 4) := by
  have hub := abs_bipartiteFeature_le hB (v₁ := fun j (x : ι₁ ⊕ ι₂ → S) => f (.inl j) (x (.inl j)))
    (v₂ := fun i (x : ι₁ ⊕ ι₂ → S) => f (.inr i) (x (.inr i))) (fun j x => hfb _ _)
    fun i x => hfb _ _
  exact abs_sq_sqrt_mul_sub_mul_le hr (hub k _) (hub k _) (hub k _)

/-- The effect of one coordinate of the signal on the energy. -/
private theorem abs_sum_bipartite_update_le [DecidableEq ι₁] [DecidableEq ι₂] [Nonempty ι₂]
    {f : ι₁ ⊕ ι₂ → S → ℝ} {B : ℝ} (hB : 1 ≤ B) (hfb : ∀ k x, |f k x| ≤ B) {lam T M : ℝ}
    (hlam : 0 ≤ lam) {θ : ℝ × ℝ × ℝ} (ht : θ.1 ∈ Icc (0 : ℝ) 1) (ha : θ.2.1 ∈ Icc 0 T)
    (hb : θ.2.2 ∈ Icc 0 M) (c : ι₁ ⊕ ι₂) (ξ : ι₁ ⊕ ι₂ → S) (y : S) (x : ι₁ ⊕ ι₂ → S) :
    |∑ k, √(bipartiteRatio ι₁ ι₂ lam θ k) ^ 2 *
        (bipartiteFeature (fun j x => f (.inl j) (x (.inl j))) (fun i x => f (.inr i) (x (.inr i)))
          k ξ - bipartiteFeature (fun j x => f (.inl j) (x (.inl j)))
            (fun i x => f (.inr i) (x (.inr i))) k (Function.update ξ c y)) *
        bipartiteFeature (fun j x => f (.inl j) (x (.inl j))) (fun i x => f (.inr i) (x (.inr i)))
          k x| ≤
      Sum.elim (fun _ => (lam + M) * (2 * B ^ 4))
        (fun _ => lam * (Fintype.card ι₁ / Fintype.card ι₂) * (1 + T) * (2 * B ^ 4)) c := by
  have hn : (0 : ℝ) < Fintype.card ι₂ := Nat.cast_pos.2 Fintype.card_pos
  have hr := bipartiteRatio_nonneg (ι₁ := ι₁) (ι₂ := ι₂) hlam ht.2 ha.1 hb.1
  have hk (k) := abs_bipartite_term_le hB hfb k (hr k) ξ (Function.update ξ c y) x
  set u := bipartiteFeature (fun j (x : ι₁ ⊕ ι₂ → S) => f (.inl j) (x (.inl j)))
    (fun i x => f (.inr i) (x (.inr i))) with hu
  have hB4 : (0 : ℝ) ≤ 2 * B ^ 4 := by positivity
  have h1 : lam * (1 - θ.1) ≤ lam := mul_le_of_le_one_right hlam (sub_le_self _ ht.1)
  rcases c with j₀ | i₀
  · have h (k) : |√(bipartiteRatio ι₁ ι₂ lam θ k) ^ 2 * (u k ξ -
        u k (Function.update ξ (.inl j₀) y)) * u k x| ≤
        Sum.elim (Sum.elim (fun p => if p.1 = j₀ then
          lam * (1 - θ.1) / Fintype.card ι₂ * (2 * B ^ 4) else 0) fun _ => 0)
          (fun j => if j = j₀ then θ.2.2 * (2 * B ^ 4) else 0) k := by
      rcases k with (p | i) | j
      · by_cases hp : p.1 = j₀
        · simpa [hp, bipartiteRatio_def] using hk (.inl (.inl p))
        · simp [hu, bipartiteFeature_def, hp]
      · simp [hu, bipartiteFeature_def]
      · by_cases hp : j = j₀
        · simpa [hp, bipartiteRatio_def] using hk (.inr j)
        · simp [hu, bipartiteFeature_def, hp]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => h k).trans ?_)
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type_right, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, add_zero]
    rw [← mul_assoc, mul_div_cancel₀ _ hn.ne', ← add_mul]
    exact mul_le_mul_of_nonneg_right (add_le_add h1 hb.2) hB4
  · have h (k) : |√(bipartiteRatio ι₁ ι₂ lam θ k) ^ 2 * (u k ξ -
        u k (Function.update ξ (.inr i₀) y)) * u k x| ≤
        Sum.elim (Sum.elim (fun p => if p.2 = i₀ then
          lam * (1 - θ.1) / Fintype.card ι₂ * (2 * B ^ 4) else 0) fun i => if i = i₀ then
          lam * (Fintype.card ι₁ / Fintype.card ι₂) * θ.2.1 * (2 * B ^ 4) else 0)
          (fun _ => 0) k := by
      rcases k with (p | i) | j
      · by_cases hp : p.2 = i₀
        · simpa [hp, bipartiteRatio_def] using hk (.inl (.inl p))
        · simp [hu, bipartiteFeature_def, hp]
      · by_cases hp : i = i₀
        · simpa [hp, bipartiteRatio_def] using hk (.inl (.inr i))
        · simp [hu, bipartiteFeature_def, hp]
      · simp [hu, bipartiteFeature_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => h k).trans ?_)
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, mul_zero, add_zero]
    exact card_mul_add_mul_le hlam ht.1 ha.2 hB4 hn (Nat.cast_nonneg _)

variable [MeasurableSpace S] {μ : ι₁ ⊕ ι₂ → Measure S} [∀ k, IsProbabilityMeasure (μ k)]
  {f : ι₁ ⊕ ι₂ → S → ℝ} {B : ℝ}

/-- **The variance of the log-partition function of the bipartite channel** is of order `|ι₁|`, for
every product prior and bounded features of the coordinates. -/
theorem variance_bipartite_le [Nonempty S] [Nonempty ι₂] (hf : ∀ k, Measurable (f k)) (hB : 1 ≤ B)
    (hfb : ∀ k x, |f k x| ≤ B) {lam A T M : ℝ} (hlam : 0 ≤ lam)
    (hA : (Fintype.card ι₁ : ℝ) ≤ A * Fintype.card ι₂) {θ : ℝ × ℝ × ℝ}
    (ht : θ.1 ∈ Icc (0 : ℝ) 1) (ha : θ.2.1 ∈ Icc 0 T) (hb : θ.2.2 ∈ Icc 0 M) :
    Var[fun p => separableLogZ (Measure.pi μ) (fun k => √(bipartiteRatio ι₁ ι₂ lam θ k))
        (bipartiteFeature (fun j x => f (.inl j) (x (.inl j)))
          fun i x => f (.inr i) (x (.inr i))) p.1 p.2;
      (Measure.pi μ).prod (Measure.pi fun _ : (ι₁ × ι₂ ⊕ ι₂) ⊕ ι₁ => gaussianReal 0 1)] ≤
      (2 * B ^ 4 * (lam + lam * T + M) + ((lam + M) * (2 * B ^ 4)) ^ 2 +
        A * (lam * (1 + T) * (2 * B ^ 4)) ^ 2) * Fintype.card ι₁ := by
  classical
  have hn : (0 : ℝ) < Fintype.card ι₂ := Nat.cast_pos.2 Fintype.card_pos
  refine (variance_separableLogZ_pi_le μ (measurable_bipartiteFeature
    (fun j => (hf _).comp (measurable_pi_apply _)) fun i => (hf _).comp (measurable_pi_apply _))
    (abs_bipartiteFeature_le hB (fun j x => hfb _ _) fun i x => hfb _ _) _
    (abs_sum_bipartite_update_le hB hfb hlam ht ha hb)).trans ?_
  simp only [sq_sqrt (bipartiteRatio_nonneg hlam ht.2 ha.1 hb.1 _), Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (sum_bipartiteRatio_le (ι₁ := ι₁) (ι₂ := ι₂) hlam ht ha.2
    hb.2) (show 0 ≤ 2 * (B ^ 2) ^ 2 by positivity)
  have h2 : (Fintype.card ι₂ : ℝ) * (lam * (Fintype.card ι₁ / Fintype.card ι₂) * (1 + T) *
      (2 * B ^ 4)) ^ 2 ≤ A * (lam * (1 + T) * (2 * B ^ 4)) ^ 2 * Fintype.card ι₁ := by
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hn).2 hA)
      (show 0 ≤ (lam * (1 + T) * (2 * B ^ 4)) ^ 2 * Fintype.card ι₁ by positivity)
    refine (le_of_eq ?_).trans (h.trans_eq (by ring))
    field_simp
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h1
  linear_combination h1 + h2

/-- The posterior variance of the overlap in the bipartite channel is that of the side channel. -/
private theorem bipartiteAverage_sq_sub_eq_sideOverlapVariance {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (v₁ : ι₁ → α → ℝ) (v₂ : ι₂ → α → ℝ) (lam t a b : ℝ) :
    bipartiteAverage ν v₁ v₂ lam (t, a, b) (fun ξ x => (meanOverlap v₁ ξ x -
        bipartiteAverage ν v₁ v₂ lam (t, a, b) (meanOverlap v₁)) ^ 2) =
      sideOverlapVariance ν (fun k => √(Sum.elim (fun _ => lam * (1 - t) / Fintype.card ι₂)
        (fun _ => lam * (Fintype.card ι₁ / Fintype.card ι₂) * a) k))
        (Sum.elim (fun (p : ι₁ × ι₂) x => v₁ p.1 x * v₂ p.2 x) v₂) v₁ b := by
  have h : (fun k => √(bipartiteRatio ι₁ ι₂ lam (t, a, b) k)) =
      Sum.elim (fun k => √(Sum.elim (fun _ => lam * (1 - t) / Fintype.card ι₂)
        (fun _ => lam * (Fintype.card ι₁ / Fintype.card ι₂) * a) k)) fun _ => √b :=
    funext fun k => by cases k <;> rfl
  simp only [bipartiteAverage_def, sideOverlapVariance_def, h, bipartiteFeature_def,
    meanOverlap_def, quenchedPosterior_def, integral_div, ← sub_div, div_pow]

/-- **The error of the sum rule is small on average.** For bounded aspect ratios, the integral
over `(a, b) ∈ [s, T] ^ 2` of the error of the sum rule is at most `η` as soon as `|ι₁|` is large,
uniformly in the time `t`, the product prior and the features of the coordinates. -/
theorem exists_forall_lintegral_bipartiteError_le {lam A s η : ℝ} (hB : 1 ≤ B) (hlam : 0 ≤ lam)
    (hs : 0 < s) (T : ℝ) (hη : 0 < η) : ∃ n₀ : ℕ, ∀ (S ι₁ ι₂ : Type*) [MeasurableSpace S]
      [StandardBorelSpace S] [Nonempty S] [Fintype ι₁] [Fintype ι₂] [Nonempty ι₂]
      (μ : ι₁ ⊕ ι₂ → Measure S) [∀ k, IsProbabilityMeasure (μ k)] (f : ι₁ ⊕ ι₂ → S → ℝ),
      n₀ ≤ Fintype.card ι₁ → (Fintype.card ι₁ : ℝ) ≤ A * Fintype.card ι₂ →
      (∀ k, Measurable (f k)) → (∀ k x, |f k x| ≤ B) → ∀ t ∈ Icc (0 : ℝ) 1,
      ∫⁻ p in Icc s T ×ˢ Icc s T, ENNReal.ofReal (Fintype.card ι₁ / (2 * Fintype.card ι₂) * lam *
        B ^ 2 * √(bipartiteAverage (Measure.pi μ) (fun j x => f (.inl j) (x (.inl j)))
          (fun i x => f (.inr i) (x (.inr i))) lam (t, p) fun ξ x =>
            (meanOverlap (fun j x => f (.inl j) (x (.inl j))) ξ x -
              bipartiteAverage (Measure.pi μ) (fun j x => f (.inl j) (x (.inl j)))
                (fun i x => f (.inr i) (x (.inr i))) lam (t, p)
                (meanOverlap fun j x => f (.inl j) (x (.inl j)))) ^ 2)) ≤ ENNReal.ofReal η := by
  have hC : 0 < |A| / 2 * lam * B ^ 2 * (|T - s| + 1) + 1 := by positivity
  obtain ⟨n₀, hn₀⟩ := exists_forall_lintegral_sqrt_sideOverlap_le (B ^ 2)
    (fun M => 2 * B ^ 4 * (lam + lam * T + M) + ((lam + M) * (2 * B ^ 4)) ^ 2 +
        A * (lam * (1 + T) * (2 * B ^ 4)) ^ 2) hs T (div_pos hη hC)
  refine ⟨n₀, fun S ι₁ ι₂ _ _ _ _ _ _ μ _ f hn hA hf hfb t ht => ?_⟩
  have hn₂ : (0 : ℝ) < Fintype.card ι₂ := Nat.cast_pos.2 Fintype.card_pos
  have hv₁ (j : ι₁) : Measurable fun x : ι₁ ⊕ ι₂ → S => f (.inl j) (x (.inl j)) :=
    (hf _).comp (measurable_pi_apply _)
  have hv₂ (i : ι₂) : Measurable fun x : ι₁ ⊕ ι₂ → S => f (.inr i) (x (.inr i)) :=
    (hf _).comp (measurable_pi_apply _)
  have hu := measurable_bipartiteFeature hv₁ hv₂
  have hub := abs_bipartiteFeature_le hB (v₁ := fun j (x : ι₁ ⊕ ι₂ → S) => f (.inl j) (x (.inl j)))
    (v₂ := fun i (x : ι₁ ⊕ ι₂ → S) => f (.inr i) (x (.inr i))) (fun j x => hfb _ _)
    fun i x => hfb _ _
  set K := (Fintype.card ι₁ : ℝ) / (2 * Fintype.card ι₂) * lam * B ^ 2 with hK
  have hKC : K ≤ |A| / 2 * lam * B ^ 2 := by
    rw [hK]
    gcongr ?_ * lam * B ^ 2
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right (le_abs_self A) hn₂.le]
  have hinner (a) (ha : a ∈ Icc s T) : ∫⁻ b in Icc s T, ENNReal.ofReal (K * √(bipartiteAverage
      (Measure.pi μ) (fun j x => f (.inl j) (x (.inl j))) (fun i x => f (.inr i) (x (.inr i))) lam
        (t, a, b) fun ξ x => (meanOverlap (fun j x => f (.inl j) (x (.inl j))) ξ x -
          bipartiteAverage (Measure.pi μ) (fun j x => f (.inl j) (x (.inl j)))
            (fun i x => f (.inr i) (x (.inr i))) lam (t, a, b)
            (meanOverlap fun j x => f (.inl j) (x (.inl j)))) ^ 2)) ≤
      ENNReal.ofReal K * ENNReal.ofReal (η / (|A| / 2 * lam * B ^ 2 * (|T - s| + 1) + 1)) := by
    simp only [bipartiteAverage_sq_sub_eq_sideOverlapVariance,
      ENNReal.ofReal_mul (show 0 ≤ K by positivity)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_right (hn₀ _ _ _ _ _ _ _ hn (fun k => hu (.inl k)) hv₁ (fun k => hub (.inl k))
      (fun j => hub (.inr j)) fun M b hb => ?_) _
    have h := variance_bipartite_le (μ := μ) hf hB hfb hlam hA (θ := (t, a, b)) ht
      ⟨hs.le.trans ha.1, ha.2⟩ hb
    have he : (fun k => √(bipartiteRatio ι₁ ι₂ lam (t, a, b) k)) =
      Sum.elim (fun k => √(Sum.elim (fun _ => lam * (1 - t) / Fintype.card ι₂)
        (fun _ => lam * (Fintype.card ι₁ / Fintype.card ι₂) * a) k)) fun _ => √b :=
      funext fun k => by cases k <;> rfl
    rw [he] at h
    exact h
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  refine (lintegral_prod_le _).trans ((setLIntegral_mono' measurableSet_Icc hinner).trans ?_)
  rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hC]
  have h1 : K * (T - s) ≤ |A| / 2 * lam * B ^ 2 * (|T - s| + 1) :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
      (by positivity)).trans (mul_le_mul_of_nonneg_right hKC (by positivity))
  linarith [mul_le_mul_of_nonneg_right h1 hη.le]

end ProbabilityTheory

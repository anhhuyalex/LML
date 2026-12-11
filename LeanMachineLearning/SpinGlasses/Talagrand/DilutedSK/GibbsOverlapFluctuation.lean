/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaFreeEnergyVariance

/-!
# Lemma 6.7.7 and Proposition 6.7.5: fluctuations of the overlap

Talagrand's Lemma 6.7.7 (6.184) states `E (⟨R⟩ - E ⟨R⟩)² ≤ K / √N`. The conditional form, in
terms of the fluctuation (4.138) of the free energy, is in `ReplicaOverlapFluctuation.lean`, and
that fluctuation is bounded in `ReplicaFreeEnergyVariance.lean`. Here the two are combined
(`exists_integral_sq_sub_integral_gibbs_overlap_le_div_sqrt`): for `N` large the conditional form
applies with `lam₀ = 1 / (2 (w M + 1))`; for `N` small the bound `|⟨R⟩| ≤ D ^ n` gives
`E (⟨R⟩ - E ⟨R⟩)² ≤ D ^ {2 n}`, which is at most `K / √N` for the constant `K`.

Proposition 6.7.5 (6.181) follows (`exists_integral_integral_sq_sub_integral_overlap_le_div_sqrt`):
`⟨(R - E ⟨R⟩)²⟩ = ⟨(R - ⟨R⟩)²⟩ + (⟨R⟩ - E ⟨R⟩)²`, the first term is at most `w D^{2n} n / N` by
Lemma 6.7.6 and the expectation of the second is Lemma 6.7.7.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Function Set

universe u1 u2 u3 v

namespace SpinGlasses

variable {ι : Type u1} {κ : Type u2} {T : Type v} [Fintype ι] [LinearOrder ι] [Fintype κ]

open scoped NNReal

/-- **The Gibbs average of the overlap is bounded by `D ^ n`.** -/
theorem abs_integral_overlap_tilted_le {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ} (hθ0 : ∀ t s, θ t s ≤ 0)
    {w : ℝ≥0} {f : κ → ℝ → ℝ} {D : ℝ} (hb : ∀ l x, |f l x| ≤ D) (hN : 0 < Fintype.card ι)
    (hθm : ∀ t, Measurable (θ t))
    (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) :
    |∫ σ, (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (σ i l)
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w).tilted
          (replicaEnergy p θ ω)| ≤ D ^ Fintype.card κ := by
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have hp : IsProbabilityMeasure ((Measure.pi fun _ : ι => Measure.pi fun _ : κ =>
      gaussianReal 0 w).tilted (replicaEnergy p θ ω)) :=
    isProbabilityMeasure_tilted_of_ae_le (measurable_replicaEnergy hθm ω).aemeasurable
      (ae_of_all _ (replicaEnergy_nonpos hθ0 ω))
  have h := norm_integral_le_of_norm_le_const (μ := (Measure.pi fun _ : ι => Measure.pi fun _ : κ =>
      gaussianReal 0 w).tilted (replicaEnergy p θ ω))
    (f := fun σ : ι → κ → ℝ => (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (σ i l))
    (C := D ^ Fintype.card κ) (ae_of_all _ fun σ => by
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hNr]
      calc (Fintype.card ι : ℝ)⁻¹ * |∑ i, ∏ l, f l (σ i l)|
          ≤ (Fintype.card ι : ℝ)⁻¹ * (Fintype.card ι * D ^ Fintype.card κ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc |∑ i, ∏ l, f l (σ i l)| ≤ ∑ i, |∏ l, f l (σ i l)| :=
                Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _i : ι, D ^ Fintype.card κ :=
                Finset.sum_le_sum fun i _ => abs_prod_le_pow_card_of_abs_le hb (σ i)
              _ = _ := by simp
        _ = _ := by field_simp)
  simpa using h

/-- **Lemma 6.7.7 (6.184), unconditional.** Let `θ t` be concave and non positive, `A`-Lipschitz
for the `ℓ¹` distance (6.173), `E θ(0)² < ∞` (6.178), `f_l` of class `C²` with
`|f_l^{(j)}| ≤ D` for `j ≤ 2` (6.179), `w ≠ 0` the variance of the Gaussian reference measure
(`w = 1 / (2 κ)`), and `lam binom(N - 1, p - 1) ≤ γ₀`. Then there is `K`, depending only on
`w, A, n, D, p, γ₀` and `E θ(0)²` but not on `N`, such that
`E (⟨R⟩ - E ⟨R⟩)² ≤ K / √N`. -/
theorem exists_integral_sq_sub_integral_gibbs_overlap_le_div_sqrt {p : ℕ} (hp : 1 ≤ p)
    [MeasurableSpace T] {θ : T → (Fin p → ℝ) → ℝ} {A : ℝ≥0} (hθm : Measurable (Function.uncurry θ))
    (hθc : ∀ t, ConcaveOn ℝ Set.univ (θ t))
    (hA : ∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0) (ν : Measure T) [IsProbabilityMeasure ν]
    (hM : Integrable (fun t => θ t 0 ^ 2) ν) {w : ℝ≥0} (hw : w ≠ 0) {f : κ → ℝ → ℝ} {D : ℝ}
    (hf : ∀ l, ContDiff ℝ 2 (f l)) (hb : ∀ l x, |f l x| ≤ D) (hd : ∀ l x, |deriv (f l) x| ≤ D)
    (hdd : ∀ l x, |deriv (deriv (f l)) x| ≤ D) {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ι : Type u1) [Fintype ι] [LinearOrder ι], 0 < Fintype.card ι →
      ∀ lam : ℝ≥0, (lam : ℝ) * ((Fintype.card ι - 1).choose (p - 1) : ℝ) ≤ γ₀ →
      ∫ ω, ((∫ σ, (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (σ i l)
            ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w).tilted
              fun σ => ∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
                fun j => σ j l) -
          ∫ ω', ∫ σ, (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (σ i l)
            ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w).tilted
              fun σ => ∑ l, dilutedEnergy p θ (fun I => (ω' I).1) (fun I => (ω' I).2)
                fun j => σ j l
            ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
              (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))) ^ 2
        ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
        K / √(Fintype.card ι) := by
  have hL : ∀ l x y, |f l x - f l y| ≤ D * |x - y| := fun l x y => by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := f l) (s := Set.univ) (C := D)
      (fun x _ => ((hf l).differentiable (by norm_num)) x) (fun x _ => by
        simpa [Real.norm_eq_abs] using hd l x) convex_univ (Set.mem_univ y) (Set.mem_univ x)
    simpa [Real.norm_eq_abs] using this
  have hDn : 0 ≤ D ^ Fintype.card κ := pow_card_nonneg_of_abs_le hb
  set M : ℝ := D ^ Fintype.card κ * (Fintype.card κ + 1) with hMdef
  have hM0 : 0 ≤ M := mul_nonneg hDn (by positivity)
  have hw0 : (0 : ℝ) < w := by positivity
  set lam₀ : ℝ := 1 / (2 * (w * M + 1)) with hlam₀
  have hwM : 0 ≤ (w : ℝ) * M := by positivity
  have hlam₀0 : 0 < lam₀ := by positivity
  have hlam₀w : lam₀ * (D ^ Fintype.card κ * (Fintype.card κ + 1)) * w ≤ 1 / 2 := by
    rw [hlam₀, ← hMdef]
    rw [show 1 / (2 * ((w : ℝ) * M + 1)) * M * w = (w * M) / (2 * (w * M + 1)) by
      field_simp]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set Kv : ℝ := 2 * w * (D ^ (2 * Fintype.card κ) * Fintype.card κ) + 1 with hKv
  have hKv0 : 0 < Kv := by
    have : 0 ≤ D ^ (2 * Fintype.card κ) * Fintype.card κ := by rw [pow_mul]; positivity
    rw [hKv]; positivity
  have hfm : ∀ l, Measurable (f l) := fun l => (hf l).continuous.measurable
  obtain ⟨Kφ, hKφ0, hKφ⟩ := exists_integral_sq_sub_integral_replicaFreeEnergy_le hp hθm hA hθ0 ν
    hM hw hfm hb hL (lam₀ := lam₀) hγ₀
  set N₀ : ℝ := Kφ / (lam₀ ^ 4 * Kv ^ 2) with hN₀
  have hN₀0 : 0 ≤ N₀ := by positivity
  have hD2 : 0 ≤ D ^ (2 * Fintype.card κ) := by rw [pow_mul]; positivity
  refine ⟨9 * Kv * √Kφ + D ^ (2 * Fintype.card κ) * √N₀, by positivity,
    fun ι _ _ hN lam hlam => ?_⟩
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have hsN : 0 < √(Fintype.card ι : ℝ) := Real.sqrt_pos.2 hNr
  by_cases hbig : N₀ ≤ Fintype.card ι
  · have hC₂ : Kφ / Fintype.card ι ≤ lam₀ ^ 4 * Kv ^ 2 := by
      rw [div_le_iff₀ hNr]
      rw [hN₀, div_le_iff₀ (by positivity)] at hbig
      linarith
    have key := integral_sq_sub_integral_gibbs_overlap_le hθm hθc hθ0 ν lam hw hN f hf hb hd hdd
      hlam₀0 hlam₀w (div_nonneg hKφ0 hNr.le) (fun x hx => hKφ ι hN lam hlam x hx)
      (le_add_of_nonneg_right zero_le_one) hC₂
    have e1 : √(Kφ / Fintype.card ι) = √Kφ / √(Fintype.card ι) := Real.sqrt_div hKφ0 _
    rw [e1] at key
    refine key.trans ?_
    have e2 : 9 * (Kv * (√Kφ / √(Fintype.card ι : ℝ))) = 9 * Kv * √Kφ / √(Fintype.card ι) := by
      ring
    rw [e2]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hD2 (Real.sqrt_nonneg _)))
      hsN.le
  · replace hbig := not_le.1 hbig
    set P := Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
      (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) with hP
    set a : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) → ℝ := fun ω =>
      ∫ σ, (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (σ i l)
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w).tilted
          (replicaEnergy p θ ω) with ha
    have hθm' : ∀ t, Measurable (θ t) := fun t =>
      (continuous_of_abs_sub_le_mul_sum_dist (hA t)).measurable
    have ham : Measurable a := by
      have hXm : Measurable fun σ : ι → κ → ℝ => (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (σ i l) :=
        (Finset.measurable_sum _ fun i _ => Finset.measurable_prod _ fun m _ =>
          (hfm m).comp ((measurable_pi_apply m).comp (measurable_pi_apply i))).const_mul _
      exact measurable_integral_tilted_disorder (measurable_replicaEnergy_uncurry hθm) hXm
    have hab : ∀ ω, |a ω| ≤ D ^ Fintype.card κ := fun ω =>
      abs_integral_overlap_tilted_le hθ0 hb hN hθm' ω
    have hv := variance_le_sq_of_bounded (μ := P) (a := -D ^ Fintype.card κ)
      (b := D ^ Fintype.card κ) (ae_of_all _ fun ω => ?_) ham.aemeasurable
    · rw [variance_eq_integral ham.aemeasurable] at hv
      have hLHS : ∫ ω, (a ω - ∫ ω', a ω' ∂P) ^ 2 ∂P ≤ D ^ (2 * Fintype.card κ) := by
        refine le_trans (le_of_eq ?_) (hv.trans (le_of_eq ?_))
        · simp
        · rw [pow_mul]; ring
      have : D ^ (2 * Fintype.card κ) ≤ (9 * Kv * √Kφ + D ^ (2 * Fintype.card κ) * √N₀) /
          √(Fintype.card ι) := by
        rw [le_div_iff₀ hsN]
        have h1 : √(Fintype.card ι : ℝ) ≤ √N₀ := Real.sqrt_le_sqrt hbig.le
        nlinarith [mul_nonneg hD2 (Real.sqrt_nonneg N₀), mul_nonneg (mul_nonneg
          (by norm_num : (0 : ℝ) ≤ 9) hKv0.le) (Real.sqrt_nonneg Kφ),
          mul_le_mul_of_nonneg_left h1 hD2]
      exact hLHS.trans this
    · exact abs_le.1 (hab ω)

/-- **Proposition 6.7.5 (6.181).** Under the hypotheses of Lemma 6.7.7, with `R σ = N⁻¹ ∑_i ∏_l
f_l (σ i l)` the overlap of `n` replicas, `E ⟨(R - E ⟨R⟩)²⟩ ≤ K / √N`. -/
theorem exists_integral_integral_sq_sub_integral_overlap_le_div_sqrt {p : ℕ} (hp : 1 ≤ p)
    [MeasurableSpace T] {θ : T → (Fin p → ℝ) → ℝ} {A : ℝ≥0} (hθm : Measurable (Function.uncurry θ))
    (hθc : ∀ t, ConcaveOn ℝ Set.univ (θ t))
    (hA : ∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0) (ν : Measure T) [IsProbabilityMeasure ν]
    (hM : Integrable (fun t => θ t 0 ^ 2) ν) {w : ℝ≥0} (hw : w ≠ 0) {f : κ → ℝ → ℝ} {D : ℝ}
    (hf : ∀ l, ContDiff ℝ 2 (f l)) (hb : ∀ l x, |f l x| ≤ D) (hd : ∀ l x, |deriv (f l) x| ≤ D)
    (hdd : ∀ l x, |deriv (deriv (f l)) x| ≤ D) {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ι : Type u1) [Fintype ι] [LinearOrder ι], 0 < Fintype.card ι →
      ∀ lam : ℝ≥0, (lam : ℝ) * ((Fintype.card ι - 1).choose (p - 1) : ℝ) ≤ γ₀ →
      ∫ ω, ∫ σ, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (σ i l) -
          ∫ ω', ∫ τ, (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (τ i l)
            ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w).tilted
              (replicaEnergy p θ ω')
            ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
              (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))) ^ 2
          ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w).tilted
            (replicaEnergy p θ ω)
        ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
        K / √(Fintype.card ι) := by
  have hL : ∀ l x y, |f l x - f l y| ≤ D * |x - y| := fun l x y => by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := f l) (s := Set.univ) (C := D)
      (fun x _ => ((hf l).differentiable (by norm_num)) x) (fun x _ => by
        simpa [Real.norm_eq_abs] using hd l x) convex_univ (Set.mem_univ y) (Set.mem_univ x)
    simpa [Real.norm_eq_abs] using this
  have hfm : ∀ l, Measurable (f l) := fun l => (hf l).continuous.measurable
  have hθm' : ∀ t, Measurable (θ t) := fun t =>
    (continuous_of_abs_sub_le_mul_sum_dist (hA t)).measurable
  obtain ⟨K, hK0, hK⟩ := exists_integral_sq_sub_integral_gibbs_overlap_le_div_sqrt.{u1, u2, v} hp
    hθm hθc hA hθ0 ν hM hw hf hb hd hdd hγ₀
  have hD2 : 0 ≤ w * (D ^ (2 * Fintype.card κ) * Fintype.card κ) := by
    rw [pow_mul]; positivity
  refine ⟨K + w * (D ^ (2 * Fintype.card κ) * Fintype.card κ), by positivity,
    fun ι _ _ hN lam hlam => ?_⟩
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hN
  have hsN : 0 < √(Fintype.card ι : ℝ) := Real.sqrt_pos.2 hNr
  have hsN1 : √(Fintype.card ι : ℝ) ≤ Fintype.card ι := by
    calc √(Fintype.card ι : ℝ) ≤ √(Fintype.card ι : ℝ) * √(Fintype.card ι : ℝ) :=
          le_mul_of_one_le_right (Real.sqrt_nonneg _) (by
            rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hN1)
      _ = _ := Real.mul_self_sqrt hNr.le
  set P := Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
    (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) with hP
  set μ₀ : Measure (ι → κ → ℝ) := Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w
    with hμ₀
  set R : (ι → κ → ℝ) → ℝ := fun σ => (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (σ i l) with hR
  set a : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) → ℝ := fun ω =>
    ∫ σ, R σ ∂(μ₀.tilted (replicaEnergy p θ ω)) with ha
  set c : ℝ := w * (D ^ (2 * Fintype.card κ) * Fintype.card κ / Fintype.card ι) with hc
  have hRm : Measurable R := (Finset.measurable_sum _ fun i _ => Finset.measurable_prod _
    fun m _ => (hfm m).comp ((measurable_pi_apply m).comp (measurable_pi_apply i))).const_mul _
  have hRb : ∀ σ, |R σ| ≤ D ^ Fintype.card κ := fun σ => by
    rw [hR, abs_mul, abs_inv, abs_of_pos hNr]
    calc (Fintype.card ι : ℝ)⁻¹ * |∑ i, ∏ l, f l (σ i l)|
        ≤ (Fintype.card ι : ℝ)⁻¹ * (Fintype.card ι * D ^ Fintype.card κ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc |∑ i, ∏ l, f l (σ i l)| ≤ ∑ i, |∏ l, f l (σ i l)| :=
              Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : ι, D ^ Fintype.card κ :=
              Finset.sum_le_sum fun i _ => abs_prod_le_pow_card_of_abs_le hb (σ i)
            _ = _ := by simp
      _ = _ := by field_simp
  have ham : Measurable a :=
    measurable_integral_tilted_disorder (measurable_replicaEnergy_uncurry hθm) hRm
  have hab : ∀ ω, |a ω| ≤ D ^ Fintype.card κ := fun ω =>
    abs_integral_overlap_tilted_le hθ0 hb hN hθm' ω
  have hpt : ∀ ω, ∫ σ, (R σ - ∫ ω', a ω' ∂P) ^ 2 ∂(μ₀.tilted (replicaEnergy p θ ω)) ≤
      c + (a ω - ∫ ω', a ω' ∂P) ^ 2 := fun ω => by
    have hprob : IsProbabilityMeasure (μ₀.tilted (replicaEnergy p θ ω)) :=
      isProbabilityMeasure_tilted_of_ae_le (measurable_replicaEnergy hθm' ω).aemeasurable
        (ae_of_all _ (replicaEnergy_nonpos hθ0 ω))
    have hmem : MemLp R 2 (μ₀.tilted (replicaEnergy p θ ω)) :=
      memLp_of_bounded (a := -D ^ Fintype.card κ) (b := D ^ Fintype.card κ)
        (ae_of_all _ fun σ => abs_le.1 (hRb σ)) hRm.aestronglyMeasurable 2
    rw [integral_sq_sub_const_eq hmem]
    have h67 := (integral_sub_integral_sq_overlap_le hθc hw (fun I => (ω I).1)
      (fun I => (ω I).2) f hb hL (G := μ₀.tilted (replicaEnergy p θ ω)) rfl).2
    exact add_le_add h67 le_rfl
  have hgi : Integrable (fun ω => c + (a ω - ∫ ω', a ω' ∂P) ^ 2) P := by
    refine (integrable_const c).add (Integrable.of_bound ((ham.sub measurable_const).pow_const 2
      |>.aestronglyMeasurable) ((2 * D ^ Fintype.card κ) ^ 2) (ae_of_all _ fun ω => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : |∫ ω', a ω' ∂P| ≤ D ^ Fintype.card κ := by
      have := norm_integral_le_of_norm_le_const (μ := P) (f := a) (C := D ^ Fintype.card κ)
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hab ω)
      simpa using this
    have h2 : |a ω - ∫ ω', a ω' ∂P| ≤ 2 * D ^ Fintype.card κ := by
      have := abs_sub (a ω) (∫ ω', a ω' ∂P)
      linarith [hab ω]
    nlinarith [abs_nonneg (a ω - ∫ ω', a ω' ∂P), sq_abs (a ω - ∫ ω', a ω' ∂P)]
  have hnn : 0 ≤ᵐ[P] fun ω => ∫ σ, (R σ - ∫ ω', a ω' ∂P) ^ 2
      ∂(μ₀.tilted (replicaEnergy p θ ω)) :=
    ae_of_all _ fun ω => integral_nonneg fun σ => sq_nonneg _
  refine (integral_mono_of_nonneg hnn hgi (ae_of_all _ hpt)).trans ?_
  have hvar := hK ι hN lam hlam
  rw [integral_add (integrable_const c) ((hgi.sub (integrable_const c)).congr
    (ae_of_all _ fun ω => by simp)), integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  have hc' : c ≤ w * (D ^ (2 * Fintype.card κ) * Fintype.card κ) / √(Fintype.card ι) := by
    rw [hc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) hsN hsN1
  calc c + ∫ ω, (a ω - ∫ ω', a ω' ∂P) ^ 2 ∂P ≤
      w * (D ^ (2 * Fintype.card κ) * Fintype.card κ) / √(Fintype.card ι) +
        K / √(Fintype.card ι) := add_le_add hc' hvar
    _ = _ := by ring

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ClauseMagnetizationComparison

/-!
# The Gibbs average of a local observable seen through the magnetizations

For a positive observable `F` of the spins that depends only on the spins of a set `K` of sites
and `⟨F⟩_y = ∑_ρ ∏_i (1 + y_i ρ_i) / 2 · F(ρ)` (the average of `F` for independent spins of means
`y_i`), the Gibbs average `⟨F⟩` of the diluted model is close to `⟨F⟩_Y`, `Y_i = ⟨σ_i⟩` (the chain
(6.44) of Proposition 6.2.7 with the replicas of the `|K|` sites,
`integral_abs_gibbs_sub_average_le`), and `y ↦ log ⟨F⟩_y` is Lipschitz for the `ℓ¹` distance on `K`
(Lemma 6.3.3), so its mean for the law of the magnetizations is within the transport cost of its
mean for `ρ₀` (`abs_integral_log_gibbs_sub_le`). This is the form of (6.113) used for the cavity
observable of Lemma 6.4.9, whose set `K` is the union of the blocks of the terms.

## Main declarations

* `SpinGlasses.integral_diag_gibbs_eq_average`: the replica diagonal is `⟨F⟩_Y`.
* `SpinGlasses.integral_abs_gibbs_sub_average_le`: `E |⟨F⟩ - ⟨F⟩_Y| ≤ 2 |K| (|K| + 1) K₀ e^s / N`.
* `SpinGlasses.abs_integral_log_average_sub_le_of_transportCost`: the transport step.
* `SpinGlasses.abs_integral_log_gibbs_sub_le`: `E log ⟨F⟩` against `∫ log ⟨F⟩_y dρ₀`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.4, (6.113).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

variable {T : Type*} [MeasurableSpace T] {p : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι]
  [DecidableEq ι]

omit [MeasurableSpace T] in
/-- **The replica diagonal of a Gibbs observable is the average for independent spins of the
magnetizations.** For independent replicas `τ k ~ G` of the Gibbs measure `G` and any observable
`F`, `∫ F (τ k k)_k = ∑_ρ ∏_i (1 + Y_i ρ_i) / 2 · F ρ`, `Y_i = ⟨σ_i⟩`. -/
theorem integral_diag_gibbs_eq_average (θ : T → (Fin p → ℤˣ) → ℝ)
    (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) (F : (ι → ℤˣ) → ℝ) :
    ∫ τ : ι → ι → ℤˣ, F (fun k => τ k k) ∂Measure.pi (fun _ : ι =>
        (Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
          (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) =
      ∑ ρ : ι → ℤˣ, (∏ i, (1 + (∫ σ, ((σ i : ℤ) : ℝ) ∂(Measure.pi fun _ : ι =>
          uniformOn (Set.univ : Set ℤˣ)).tilted (dilutedEnergy p θ (fun I => (ω I).1)
          (fun I => (ω I).2))) * ((ρ i : ℤ) : ℝ)) / 2) * F ρ := by
  classical
  set G := (Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
    (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)) with hG
  have hGp : IsProbabilityMeasure G := isProbabilityMeasure_tilted Integrable.of_finite
  have hY1 : ∀ k, |∫ σ, ((σ k : ℤ) : ℝ) ∂G| ≤ 1 := fun k =>
    abs_integral_tilted_dilutedEnergy_le_one p ω k
  rw [integral_diag_pi G (Φ := F) (measurable_of_finite _).stronglyMeasurable]
  have h2 : ∀ k, G.map (fun σ : ι → ℤˣ => σ k) = spinLaw[∫ σ, ((σ k : ℤ) : ℝ) ∂G] := fun k =>
    map_tilted_dilutedEnergy_eq_spinLaw p ω k
  simp only [h2]
  have : ∀ k, IsProbabilityMeasure (spinLaw[∫ σ, ((σ k : ℤ) : ℝ) ∂G]) :=
    fun k => isProbabilityMeasure_spinLaw (hY1 k)
  exact integral_pi_spinLaw hY1 F

/-- **(6.113), first step, for a local observable.** Let `F > 0` depend only on the spins of the
set `K` of sites, with `e^{-s} ≤ F ≤ e^s`. Under Property `C(N, γ₀, K₀, K₀)` (Theorem 6.2.2), for a
system of `N` sites and rate `lam`,
`E |⟨F⟩ - ∑_ρ ∏_i (1 + Y_i ρ_i) / 2 · F ρ| ≤ 2 |K| (|K| + 1) K₀ e^s / N`, `Y_i = ⟨σ_i⟩`. This is the
chain (6.44) of Proposition 6.2.7 for `f = 1`, `f' = F / e^s`. -/
theorem integral_abs_gibbs_sub_average_le [Nonempty ι] {θ : T → (Fin p → ℤˣ) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] {N : ℕ} {γ₀ K₀ : ℝ}
    (h : DilutedPropertyC.{0, 0} p θ ν (uniformOn (Set.univ : Set ℤˣ)) N γ₀ K₀ K₀)
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (hN : Fintype.card ι = N) (lam : ℝ≥0)
    (hlam : (lam : ℝ) * (N - 1).choose (p - 1) ≤ γ₀) (K : Finset ι) {F : (ι → ℤˣ) → ℝ} {s : ℝ}
    (hloc : ∀ ρ ρ', (∀ i ∈ K, ρ i = ρ' i) → F ρ = F ρ') (hF0 : ∀ ρ, exp (-s) ≤ F ρ)
    (hFs : ∀ ρ, F ρ ≤ exp s) :
    ∫ ω, |(∫ ρ, F ρ ∂(Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) -
        ∑ ρ : ι → ℤˣ, (∏ i, (1 + (∫ σ, ((σ i : ℤ) : ℝ) ∂(Measure.pi fun _ : ι =>
          uniformOn (Set.univ : Set ℤˣ)).tilted (dilutedEnergy p θ (fun I => (ω I).1)
          (fun I => (ω I).2))) * ((ρ i : ℤ) : ℝ)) / 2) * F ρ|
      ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
      2 * K.card * (K.card + 1) * K₀ * exp s / N := by
  classical
  have hM : 0 < exp s := exp_pos s
  have hF0' : ∀ ρ, 0 < F ρ := fun ρ => (exp_pos _).trans_le (hF0 ρ)
  have hf'm : Measurable fun ρ : ι → ℤˣ => F ρ / exp s := (measurable_of_finite _).div_const _
  have key := h.integral_abs_gibbs_ratio_sub_diag_le hθm hθ hN lam hlam (K := K)
    (f := fun _ => 1) (f' := fun ρ => F ρ / exp s) measurable_const hf'm
    (M := 1) (fun _ => le_rfl) (fun _ => zero_le_one) (fun ρ => by
      rw [abs_of_nonneg (div_nonneg (hF0' _).le hM.le), div_le_one hM]; exact hFs _)
    (fun _ _ _ => rfl) (fun ρ ρ' hρ => by rw [hloc ρ ρ' hρ])
    (Q := fun _ => 1) (fun _ _ => zero_le_one) (fun i hi ρ ρ' hρ => by
      refine ⟨?_, by simp⟩
      have h1 : 0 ≤ F ρ / exp s := div_nonneg (hF0' _).le hM.le
      have h2 : 0 ≤ F ρ' / exp s := div_nonneg (hF0' _).le hM.le
      have h3 : F ρ / exp s ≤ 1 := (div_le_one hM).2 (hFs _)
      have h4 : F ρ' / exp s ≤ 1 := (div_le_one hM).2 (hFs _)
      rw [abs_le]; constructor <;> simp <;> linarith)
  have hGp : ∀ ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
      IsProbabilityMeasure ((Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
        (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) := fun ω =>
    isProbabilityMeasure_tilted Integrable.of_finite
  have e1 : ∀ ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
      (∫ ρ, F ρ / exp s ∂(Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
          (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
        (∫ _ρ, (1 : ℝ) ∂(Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
          (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) =
      (∫ ρ, F ρ ∂(Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
          (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) / exp s := fun ω => by
    have := hGp ω
    simp [integral_div]
  have e2 : ∀ ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
      (∫ τ : ι → ι → ℤˣ, F (fun k => τ k k) / exp s ∂Measure.pi fun _ : ι =>
        (Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
          (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
        (∫ _τ : ι → ι → ℤˣ, (1 : ℝ) ∂Measure.pi fun _ : ι =>
        (Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
          (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) =
      (∑ ρ : ι → ℤˣ, (∏ i, (1 + (∫ σ, ((σ i : ℤ) : ℝ) ∂(Measure.pi fun _ : ι =>
          uniformOn (Set.univ : Set ℤˣ)).tilted (dilutedEnergy p θ (fun I => (ω I).1)
          (fun I => (ω I).2))) * ((ρ i : ℤ) : ℝ)) / 2) * F ρ) / exp s := fun ω => by
    have := hGp ω
    simp only [integral_div, integral_const, probReal_univ, one_smul, div_one]
    rw [integral_diag_gibbs_eq_average θ ω F]
  simp only [e1, e2] at key
  have hsum : ∑ _i ∈ K, 2 * ((K.card : ℝ) * K₀ + K₀) * 1 / N =
      2 * K.card * (K.card + 1) * K₀ / N := by
    rw [sum_const, nsmul_eq_mul]
    ring
  rw [hsum] at key
  have hpt : ∀ a b : ℝ, |a / exp s - b / exp s| = |a - b| / exp s := fun a b => by
    rw [← sub_div, abs_div, abs_of_pos hM]
  simp only [hpt, integral_div] at key
  rw [div_le_iff₀ hM] at key
  refine key.trans (le_of_eq ?_)
  ring

/-- **`y ↦ log ⟨F⟩_y` is Lipschitz for the `ℓ¹` distance on `K`, so its mean is controlled by a
transport cost.** Let `F` depend only on the spins of `K` with `e^{-s} ≤ F ≤ e^s`, and
`⟨F⟩_y = ∑_ρ ∏_i (1 + y_i ρ_i) / 2 · F ρ`. For two probability measures `L`, `ρ₀` on `ι → ℝ`
concentrated on `[-1, 1]^ι`, with `ℓ¹` transport cost on `K` at most `c₀`,
`|∫ log ⟨F⟩_m dL - ∫ log ⟨F⟩_m dρ₀| ≤ 2 e^{2s} c₀` (Lemma 6.3.3). -/
theorem abs_integral_log_average_sub_le_of_transportCost (K : Finset ι) {F : (ι → ℤˣ) → ℝ} {s : ℝ}
    (hloc : ∀ ρ ρ', (∀ i ∈ K, ρ i = ρ' i) → F ρ = F ρ') (hF0 : ∀ ρ, exp (-s) ≤ F ρ)
    (hFs : ∀ ρ, F ρ ≤ exp s) {L ρ₀ : Measure (ι → ℝ)} [IsProbabilityMeasure L]
    [IsProbabilityMeasure ρ₀] (hL : ∀ᵐ m ∂L, ∀ i, |m i| ≤ 1) (hρ₀ : ∀ᵐ m ∂ρ₀, ∀ i, |m i| ≤ 1)
    {c₀ : ℝ} (hc : transportCost (fun x y : ι → ℝ => ∑ i ∈ K, edist (x i) (y i)) L ρ₀ ≤
      ENNReal.ofReal c₀) (hc₀ : 0 ≤ c₀) :
    |∫ m, log (∑ ρ : ι → ℤˣ, (∏ i, (1 + m i * ((ρ i : ℤ) : ℝ)) / 2) * F ρ) ∂L -
      ∫ m, log (∑ ρ : ι → ℤˣ, (∏ i, (1 + m i * ((ρ i : ℤ) : ℝ)) / 2) * F ρ) ∂ρ₀| ≤
      2 * exp (2 * s) * c₀ := by
  classical
  set Φ : (ι → ℝ) → ℝ := fun y => ∑ ρ : ι → ℤˣ,
    (∏ i, (1 + y i * ((ρ i : ℤ) : ℝ)) / 2) * F ρ with hΦ
  have hS0 : 0 ≤ s := by
    have h1 := (hF0 fun _ => 1).trans (hFs fun _ => 1)
    linarith [Real.exp_le_exp.1 h1]
  have hM : 0 < exp s := exp_pos s
  have hFabs : ∀ ρ, |F ρ| ≤ exp s := fun ρ => by
    rw [abs_of_pos ((exp_pos _).trans_le (hF0 ρ))]; exact hFs ρ
  have hrange : ∀ y : ι → ℝ, (∀ i, |y i| ≤ 1) → exp (-s) ≤ Φ y ∧ Φ y ≤ exp s :=
    fun y hy => sum_prod_mul_mem_Icc hy hF0 hFs
  have hlog : ∀ y y' : ι → ℝ, (∀ i, |y i| ≤ 1) → (∀ i, |y' i| ≤ 1) →
      |log (Φ y) - log (Φ y')| ≤ 2 * exp (2 * s) * ∑ i ∈ K, |y i - y' i| := fun y y' hy hy' => by
    have h1 := abs_sum_prod_mul_sub_le_of_flip hy hy' hM hFabs
      (c := fun i => if i ∈ K then 1 else 0) (fun i => by split_ifs <;> norm_num)
      (fun i η => by
        by_cases hi : i ∈ K
        · simp only [hi, if_true, mul_one]
          calc |F (Function.update η i 1) - F (Function.update η i (-1))|
              ≤ |F (Function.update η i 1)| + |F (Function.update η i (-1))| := abs_sub _ _
            _ ≤ 2 * exp s := by
              linarith [hFabs (Function.update η i 1), hFabs (Function.update η i (-1))]
        · simp only [hi, if_false, mul_zero]
          rw [hloc (Function.update η i 1) (Function.update η i (-1)) (fun j hj => by
            have : j ≠ i := fun h => hi (h ▸ hj)
            simp [Function.update_of_ne this]), sub_self, abs_zero])
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter] at h1
    have h2 := Real.mul_abs_log_sub_log_le (hrange y hy).1 (hrange y' hy').1
    have h3 : |log (Φ y) - log (Φ y')| ≤ exp s * |Φ y - Φ y'| := by
      have : exp (-s) * |log (Φ y) - log (Φ y')| ≤ |Φ y - Φ y'| := h2
      rw [Real.exp_neg, inv_mul_le_iff₀ hM] at this
      linarith
    calc _ ≤ exp s * |Φ y - Φ y'| := h3
      _ ≤ exp s * (2 * exp s * ∑ i ∈ K, |y i - y' i|) := mul_le_mul_of_nonneg_left h1 hM.le
      _ = 2 * exp (2 * s) * ∑ i ∈ K, |y i - y' i| := by
        rw [show (2 : ℝ) * s = s + s by ring, Real.exp_add]; ring
  set G : (ι → ℝ) → ℝ := fun m => log (Φ m) with hG
  have hΦm : Measurable Φ := Finset.measurable_sum _ fun ρ _ => (Finset.measurable_prod _
    fun i _ => (measurable_const.add ((measurable_pi_apply i).mul measurable_const)).div_const
      _).mul measurable_const
  have hGm : Measurable G := Real.measurable_log.comp hΦm
  have hGb : ∀ m : ι → ℝ, (∀ i, |m i| ≤ 1) → |G m| ≤ s := fun m hm => by
    obtain ⟨h1, h2⟩ := hrange m hm
    rw [abs_le]
    constructor
    · have := Real.log_le_log (exp_pos _) h1
      rw [Real.log_exp] at this; linarith
    · have := Real.log_le_log ((exp_pos _).trans_le h1) h2
      rw [Real.log_exp] at this; exact this
  have hIntL : Integrable G L :=
    Integrable.mono' (integrable_const s) hGm.aestronglyMeasurable
      (hL.mono fun m hm => by rw [Real.norm_eq_abs]; exact hGb m hm)
  have hIntρ : Integrable G ρ₀ :=
    Integrable.mono' (integrable_const s) hGm.aestronglyMeasurable
      (hρ₀.mono fun m hm => by rw [Real.norm_eq_abs]; exact hGb m hm)
  have hK0 : (0 : ℝ) < 2 * exp (2 * s) := by positivity
  have hK : ((2 * exp (2 * s)).toNNReal : ℝ≥0) ≠ 0 := by simpa using hK0
  have hlip : ∀ m ∈ {m : ι → ℝ | ∀ i, |m i| ≤ 1}, ∀ m' ∈ {m : ι → ℝ | ∀ i, |m i| ≤ 1},
      ‖G m - G m'‖ₑ ≤ ((2 * exp (2 * s)).toNNReal : ℝ≥0∞) *
        ∑ i ∈ K, edist (m i) (m' i) := fun m hm m' hm' => by
    have h1 := hlog m m' hm hm'
    rw [Real.enorm_eq_ofReal_abs]
    simp only [edist_dist, Real.dist_eq]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
    change ENNReal.ofReal |G m - G m'| ≤ ENNReal.ofReal (2 * exp (2 * s)) * _
    rw [← ENNReal.ofReal_mul hK0.le]
    exact ENNReal.ofReal_le_ofReal h1
  have hmain := enorm_integral_sub_le_transportCost_of_lipschitzOn hK hL hρ₀ hlip hIntL hIntρ
  have hmain' : ‖∫ m, G m ∂L - ∫ m, G m ∂ρ₀‖ₑ ≤ ENNReal.ofReal (2 * exp (2 * s) * c₀) := by
    refine hmain.trans ?_
    rw [ENNReal.ofReal_mul hK0.le]
    exact mul_le_mul' le_rfl hc
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← Real.enorm_eq_ofReal_abs]
  exact hmain'

section Combination

variable {q : ℕ} {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} {ν : Measure T}

/-- **(6.113) for a local observable.** Let `F > 0` depend only on the spins of `K`, with
`e^{-s} ≤ F ≤ e^s`, Property `C(N, γ₀, K₀, K₀)` hold, and the `ℓ¹` transport cost on `K` between
the law of the magnetizations and `μ^{⊗ι}` be at most `c₀`. Then
`|E log ⟨F⟩ - ∫ log ⟨F⟩_y dμ^{⊗ι}(y)| ≤ 2 |K| (|K| + 1) K₀ e^{2s} / N + 2 e^{2s} c₀`, with
`⟨F⟩_y = ∑_ρ ∏_i (1 + y_i ρ_i) / 2 · F ρ`. -/
theorem abs_integral_log_gibbs_sub_le [Nonempty ι] [IsProbabilityMeasure ν] {N : ℕ}
    {γ₀ K₀ : ℝ}
    (h : DilutedPropertyC.{0, 0} (q + 1) θ ν (uniformOn (Set.univ : Set ℤˣ)) N γ₀ K₀ K₀)
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (hN : Fintype.card ι = N) (lam : ℝ≥0)
    (hlam : (lam : ℝ) * (N - 1).choose q ≤ γ₀) (K : Finset ι) {F : (ι → ℤˣ) → ℝ} {s : ℝ}
    (hloc : ∀ ρ ρ', (∀ i ∈ K, ρ i = ρ' i) → F ρ = F ρ') (hF0 : ∀ ρ, exp (-s) ≤ F ρ)
    (hFs : ∀ ρ, F ρ ≤ exp s) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) {c₀ : ℝ}
    (hc : (transportCost (fun x y : ι → ℝ => ∑ i ∈ K, edist (x i) (y i))
      (magnetizationLaw q (ι := ι) θ ν lam) (Measure.pi fun _ : ι => μ)).toReal ≤ c₀) :
    |∫ ω, log (∫ ρ, F ρ ∂(Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
            (dilutedEnergy (q + 1) θ (fun I => (ω I).1) (fun I => (ω I).2)))
        ∂Measure.pi (fun _ : {I : Finset ι // I.card = q + 1} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) -
      ∫ y : ι → ℝ, log (∑ ρ : ι → ℤˣ, (∏ i, (1 + y i * ((ρ i : ℤ) : ℝ)) / 2) * F ρ)
        ∂Measure.pi (fun _ : ι => μ)| ≤
      2 * K.card * (K.card + 1) * K₀ * exp (2 * s) / N + 2 * exp (2 * s) * c₀ := by
  classical
  have hM : 0 < exp s := exp_pos s
  set G : ({I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T)) → Measure (ι → ℤˣ) := fun ω =>
    (Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
      (dilutedEnergy (q + 1) θ (fun I => (ω I).1) (fun I => (ω I).2)) with hGdef
  have hGp : ∀ ω, IsProbabilityMeasure (G ω) := fun ω =>
    isProbabilityMeasure_tilted Integrable.of_finite
  set Y : ({I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T)) → ι → ℝ := fun ω i =>
    ∫ σ, ((σ i : ℤ) : ℝ) ∂G ω with hY
  have hY1 : ∀ ω i, |Y ω i| ≤ 1 := fun ω i => abs_integral_tilted_dilutedEnergy_le_one (q + 1) ω i
  set a : ({I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T)) → ℝ := fun ω =>
    ∫ ρ, F ρ ∂G ω with ha
  set b : ({I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T)) → ℝ := fun ω =>
    ∑ ρ : ι → ℤˣ, (∏ i, (1 + Y ω i * ((ρ i : ℤ) : ℝ)) / 2) * F ρ with hb
  have har : ∀ ω, exp (-s) ≤ a ω ∧ a ω ≤ exp s := fun ω => by
    have := hGp ω
    constructor
    · calc exp (-s) = ∫ _ρ, exp (-s) ∂G ω := by simp
        _ ≤ a ω := integral_mono (integrable_const _) Integrable.of_finite fun ρ => hF0 _
    · calc a ω ≤ ∫ _ρ, exp s ∂G ω :=
          integral_mono Integrable.of_finite (integrable_const _) fun ρ => hFs _
        _ = exp s := by simp
  have hbr : ∀ ω, exp (-s) ≤ b ω ∧ b ω ≤ exp s := fun ω =>
    sum_prod_mul_mem_Icc (fun i => hY1 ω i) hF0 hFs
  have hlogab : ∀ ω, |log (a ω) - log (b ω)| ≤ exp s * |a ω - b ω| := fun ω => by
    have h2 := Real.mul_abs_log_sub_log_le (har ω).1 (hbr ω).1
    rw [Real.exp_neg, inv_mul_le_iff₀ hM] at h2
    exact h2
  have hS0 : 0 ≤ s := by
    have h1 := (hF0 fun _ => 1).trans (hFs fun _ => 1)
    linarith [Real.exp_le_exp.1 h1]
  have ham : Measurable a :=
    measurable_integral_tilted_dilutedEnergy (q + 1) hθm (f := F) (measurable_of_finite _)
      (Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ))
  have hYm : ∀ i, Measurable fun ω => Y ω i := fun i =>
    (measurable_pi_apply i).comp (measurable_magnetizations (q := q) hθm)
  have hbm : Measurable b := Finset.measurable_sum _ fun ρ _ => (Finset.measurable_prod _
    fun i _ => (measurable_const.add ((hYm i).mul measurable_const)).div_const _).mul
      measurable_const
  have hlogbd : ∀ (f : ({I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T)) → ℝ),
      (∀ ω, exp (-s) ≤ f ω ∧ f ω ≤ exp s) → ∀ ω, |log (f ω)| ≤ s := fun f hf ω => by
    obtain ⟨h1, h2⟩ := hf ω
    rw [abs_le]
    constructor
    · have := Real.log_le_log (exp_pos _) h1
      rw [Real.log_exp] at this; linarith
    · have := Real.log_le_log ((exp_pos _).trans_le h1) h2
      rw [Real.log_exp] at this; exact this
  set P : Measure ({I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T)) :=
    Measure.pi (fun _ : {I : Finset ι // I.card = q + 1} =>
      (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) with hPdef
  have hPprob : IsProbabilityMeasure P := by rw [hPdef]; infer_instance
  have hlogam : Integrable (fun ω => log (a ω)) P :=
    Integrable.mono' (integrable_const s)
      (Real.measurable_log.comp ham).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hlogbd a har ω)
  have hlogbm : Integrable (fun ω => log (b ω)) P :=
    Integrable.mono' (integrable_const s)
      (Real.measurable_log.comp hbm).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hlogbd b hbr ω)
  have hlam' : (lam : ℝ) * (N - 1).choose (q + 1 - 1) ≤ γ₀ := by simpa using hlam
  have hab := integral_abs_gibbs_sub_average_le h hθm hθ hN lam hlam' K hloc hF0 hFs
  have habint : Integrable (fun ω => |a ω - b ω|) P :=
    Integrable.mono' (integrable_const (2 * exp s))
      (continuous_abs.measurable.comp (ham.sub hbm)).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_abs, abs_le]
        constructor <;> linarith [(har ω).1, (har ω).2, (hbr ω).1, (hbr ω).2, exp_pos (-s)] )
  have h1 : |∫ ω, log (a ω) ∂P - ∫ ω, log (b ω) ∂P| ≤
      2 * K.card * (K.card + 1) * K₀ * exp (2 * s) / N := by
    rw [← integral_sub hlogam hlogbm]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ ω, |log (a ω) - log (b ω)| ∂P ≤ ∫ ω, exp s * |a ω - b ω| ∂P :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
            (habint.const_mul _) (ae_of_all _ hlogab)
      _ = exp s * ∫ ω, |a ω - b ω| ∂P := integral_const_mul _ _
      _ ≤ exp s * (2 * K.card * (K.card + 1) * K₀ * exp s / N) :=
          mul_le_mul_of_nonneg_left (by simpa [ha, hb, hY, hGdef] using hab) hM.le
      _ = 2 * K.card * (K.card + 1) * K₀ * exp (2 * s) / N := by
          rw [show (2 : ℝ) * s = s + s by ring, Real.exp_add]
          ring
  have hbox_L : ∀ᵐ m ∂(magnetizationLaw q (ι := ι) θ ν lam), ∀ i, |m i| ≤ 1 := by
    have h1 : ∀ᵐ m ∂(magnetizationLaw q (ι := ι) θ ν lam),
        m ∈ Set.univ.pi fun _ : ι => Set.Icc (-1 : ℝ) 1 :=
      (ae_map_iff (measurable_magnetizations hθm).aemeasurable
        (MeasurableSet.univ_pi fun i => measurableSet_Icc)).2 (ae_of_all _ fun ω =>
          Set.mem_univ_pi.2 fun i => abs_le.1 (hY1 ω i))
    exact h1.mono fun m hm i => abs_le.2 (Set.mem_univ_pi.1 hm i)
  have hbox_μ : ∀ᵐ m ∂(Measure.pi fun _ : ι => μ), ∀ i, |m i| ≤ 1 := by
    rw [ae_all_iff]
    intro i
    have : ∀ᵐ x ∂μ, |x| ≤ 1 :=
      (ae_iff.2 ((prob_compl_eq_zero_iff measurableSet_Icc).2 hμ)).mono fun x hx => abs_le.2 hx
    exact (measurePreserving_eval (fun _ : ι => μ) i).quasiMeasurePreserving.ae
      (p := fun x : ℝ => |x| ≤ 1) this
  have hLp := isProbabilityMeasure_magnetizationLaw (ι := ι) hθm ν lam (q := q)
  have hc₀ : 0 ≤ c₀ := (ENNReal.toReal_nonneg).trans hc
  have hcost : transportCost (fun x y : ι → ℝ => ∑ i ∈ K, edist (x i) (y i))
      (magnetizationLaw q (ι := ι) θ ν lam) (Measure.pi fun _ : ι => μ) ≤ ENNReal.ofReal c₀ := by
    have hfin : transportCost (fun x y : ι → ℝ => ∑ i ∈ K, edist (x i) (y i))
        (magnetizationLaw q (ι := ι) θ ν lam) (Measure.pi fun _ : ι => μ) ≠ ⊤ :=
      ne_top_of_le_ne_top (by finiteness)
        (transportCost_magnetizationLaw_le (ι := ι) hθm ν lam K μ hμ)
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hc
  have h2 := abs_integral_log_average_sub_le_of_transportCost K hloc hF0 hFs hbox_L hbox_μ hcost
    hc₀
  have hLeq : ∫ m, log (∑ ρ : ι → ℤˣ, (∏ i, (1 + m i * ((ρ i : ℤ) : ℝ)) / 2) * F ρ)
        ∂(magnetizationLaw q (ι := ι) θ ν lam) = ∫ ω, log (b ω) ∂P := by
    refine integral_map (measurable_magnetizations hθm).aemeasurable
      (Real.measurable_log.comp ?_).aestronglyMeasurable
    exact Finset.measurable_sum _ fun ρ _ => (Finset.measurable_prod _
      fun i _ => (measurable_const.add ((measurable_pi_apply i).mul measurable_const)).div_const
        _).mul measurable_const
  rw [hLeq] at h2
  exact (abs_sub_le (∫ ω, log (a ω) ∂P) (∫ ω, log (b ω) ∂P) _).trans (add_le_add h1 h2)

end Combination

end SpinGlasses

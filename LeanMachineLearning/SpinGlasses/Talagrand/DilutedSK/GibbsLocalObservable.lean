/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricCost
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ProductApproximation
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostLipschitzOn
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeAverageLipschitz
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogRatio
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiAeMem
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralBounds
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.PropertyC
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiDiagonal
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityGibbsAverage
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesMagnetizationLaw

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
* `SpinGlasses.abs_integral_log_sub_le_of_transportCost`: the transport step for a function that is
  Lipschitz on the cube.
* `SpinGlasses.abs_integral_log_average_sub_le_of_transportCost`: the transport step for `⟨F⟩_y`.
* `SpinGlasses.abs_integral_log_gibbs_sub_le`: `E log ⟨F⟩` against `∫ log ⟨F⟩_y dρ₀`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.4, (6.113).
-/

@[expose] public section

open TauCeti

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
  set G := (Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
    (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)) with hG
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
      ∂dilutedDisorder ι p ν lam ≤
      2 * K.card * (K.card + 1) * K₀ * exp s / N := by
  have hF : ∀ ρ, |F ρ| ≤ exp s := fun ρ => abs_le.2
    ⟨by linarith [hF0 ρ, exp_pos s, exp_pos (-s)], hFs ρ⟩
  have key := h.integral_abs_gibbs_ratio_sub_diag_le hθm hθ hN lam hlam (K := K)
    (f := fun _ => exp s) (f' := F) measurable_const (measurable_of_finite _) (fun _ => le_rfl)
    (fun _ => (exp_pos s).le) hF (fun _ _ _ => rfl) hloc (Q := fun _ => 1)
    (fun _ _ => zero_le_one) (fun i hi ρ ρ' hρ => by
      refine ⟨?_, by simp [(exp_pos s).le]⟩
      rw [abs_le]
      constructor <;> linarith [hF0 ρ, hFs ρ, hF0 ρ', hFs ρ', exp_pos (-s)])
  have hGp : ∀ ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
      IsProbabilityMeasure ((Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
        (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) := fun ω =>
    isProbabilityMeasure_tilted Integrable.of_finite
  simp only [integral_const, probReal_univ, one_smul, integral_diag_gibbs_eq_average, ← sub_div,
    abs_div, abs_exp, integral_div, div_le_iff₀ (exp_pos s)] at key
  refine key.trans (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul]
  ring

/-- **A function that is Lipschitz on the cube, and a transport cost.** Let `e^{-s} ≤ Φ ≤ e^s` on
`[-1, 1]^ι` and `|Φ y - Φ y'| ≤ C ∑_{i ∈ K} |y_i - y'_i|` there. For two probability measures `L`,
`ρ₀` concentrated on `[-1, 1]^ι`, with `ℓ¹` transport cost on `K` at most `c₀`,
`|∫ log Φ dL - ∫ log Φ dρ₀| ≤ e^s C c₀`. -/
theorem abs_integral_log_sub_le_of_transportCost {ι : Type*} (K : Finset ι) {Φ : (ι → ℝ) → ℝ}
    (hΦm : Measurable Φ) {s C : ℝ} (hC : 0 < C)
    (hΦ : ∀ y : ι → ℝ, (∀ i, |y i| ≤ 1) → exp (-s) ≤ Φ y ∧ Φ y ≤ exp s)
    (hlip : ∀ y y' : ι → ℝ, (∀ i, |y i| ≤ 1) → (∀ i, |y' i| ≤ 1) →
      |Φ y - Φ y'| ≤ C * ∑ i ∈ K, |y i - y' i|)
    {L ρ₀ : Measure (ι → ℝ)} [IsProbabilityMeasure L] [IsProbabilityMeasure ρ₀]
    (hL : ∀ᵐ m ∂L, ∀ i, |m i| ≤ 1) (hρ₀ : ∀ᵐ m ∂ρ₀, ∀ i, |m i| ≤ 1) {c₀ : ℝ}
    (hc : transportCost (fun z : (ι → ℝ) × (ι → ℝ) => ∑ i ∈ K, edist (z.1 i) (z.2 i)) L ρ₀ ≤
      ENNReal.ofReal c₀) (hc₀ : 0 ≤ c₀) :
    |∫ m, log (Φ m) ∂L - ∫ m, log (Φ m) ∂ρ₀| ≤ exp s * C * c₀ := by
  have hint : ∀ {ρ : Measure (ι → ℝ)} [IsProbabilityMeasure ρ], (∀ᵐ m ∂ρ, ∀ i, |m i| ≤ 1) →
      Integrable (fun m => log (Φ m)) ρ := fun h =>
    .of_bound (measurable_log.comp hΦm).aestronglyMeasurable s
      (h.mono fun m hm => abs_log_le_of_exp_neg_le_of_le_exp (hΦ m hm).1 (hΦ m hm).2)
  refine norm_integral_sub_le_of_transportCost_le (mul_pos (exp_pos s) hC) hc₀
    (s := {m : ι → ℝ | ∀ i, |m i| ≤ 1}) hL hρ₀ (fun m hm m' hm' => ?_) (hint hL) (hint hρ₀) hc
  simp only [edist_dist, Real.dist_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _),
    ← ENNReal.ofReal_mul (mul_pos (exp_pos s) hC).le, mul_assoc]
  exact ENNReal.ofReal_le_ofReal ((abs_log_sub_log_le_exp_mul (hΦ m hm).1 (hΦ m' hm').1).trans
    (mul_le_mul_of_nonneg_left (hlip m m' hm hm') (exp_pos s).le))

omit [LinearOrder ι] in
/-- **`y ↦ log ⟨F⟩_y` is Lipschitz for the `ℓ¹` distance on `K`, so its mean is controlled by a
transport cost.** Let `F` depend only on the spins of `K` with `e^{-s} ≤ F ≤ e^s`, and
`⟨F⟩_y = ∑_ρ ∏_i (1 + y_i ρ_i) / 2 · F ρ`. For two probability measures `L`, `ρ₀` on `ι → ℝ`
concentrated on `[-1, 1]^ι`, with `ℓ¹` transport cost on `K` at most `c₀`,
`|∫ log ⟨F⟩_m dL - ∫ log ⟨F⟩_m dρ₀| ≤ 2 e^{2s} c₀` (Lemma 6.3.3). -/
theorem abs_integral_log_average_sub_le_of_transportCost (K : Finset ι) {F : (ι → ℤˣ) → ℝ} {s : ℝ}
    (hloc : ∀ ρ ρ', (∀ i ∈ K, ρ i = ρ' i) → F ρ = F ρ') (hF0 : ∀ ρ, exp (-s) ≤ F ρ)
    (hFs : ∀ ρ, F ρ ≤ exp s) {L ρ₀ : Measure (ι → ℝ)} [IsProbabilityMeasure L]
    [IsProbabilityMeasure ρ₀] (hL : ∀ᵐ m ∂L, ∀ i, |m i| ≤ 1) (hρ₀ : ∀ᵐ m ∂ρ₀, ∀ i, |m i| ≤ 1)
    {c₀ : ℝ} (hc : transportCost (fun z : (ι → ℝ) × (ι → ℝ) => ∑ i ∈ K,
        edist (z.1 i) (z.2 i)) L ρ₀ ≤
      ENNReal.ofReal c₀) (hc₀ : 0 ≤ c₀) :
    |∫ m, log (∑ ρ : ι → ℤˣ, (∏ i, (1 + m i * ((ρ i : ℤ) : ℝ)) / 2) * F ρ) ∂L -
      ∫ m, log (∑ ρ : ι → ℤˣ, (∏ i, (1 + m i * ((ρ i : ℤ) : ℝ)) / 2) * F ρ) ∂ρ₀| ≤
      2 * exp (2 * s) * c₀ := by
  have hFabs : ∀ ρ, |F ρ| ≤ exp s := fun ρ => abs_le.2
    ⟨by linarith [hF0 ρ, exp_pos s, exp_pos (-s)], hFs ρ⟩
  refine (abs_integral_log_sub_le_of_transportCost K (C := 2 * exp s) (by fun_prop)
    (by positivity) (fun y hy => sum_prod_mul_mem_Icc hy hF0 hFs) (fun y y' hy hy' => ?_) hL hρ₀
    hc hc₀).trans_eq (by rw [two_mul s, exp_add]; ring)
  have h1 := abs_sum_prod_mul_sub_le_of_flip hy hy' (exp_pos s) hFabs
    (c := fun i => if i ∈ K then 1 else 0) (fun i => by split_ifs <;> norm_num) (fun i η => by
      by_cases hi : i ∈ K
      · simp only [hi, ite_true, mul_one]
        rw [two_mul]
        exact (abs_sub _ _).trans (add_le_add (hFabs _) (hFabs _))
      · simp only [hi, ite_false, mul_zero]
        rw [hloc (Function.update η i 1) (Function.update η i (-1)) (fun j hj => by
          have : j ≠ i := fun h => hi (h ▸ hj)
          simp [Function.update_of_ne this]), sub_self, abs_zero])
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter] using h1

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
    (hc : (transportCost (fun z : (ι → ℝ) × (ι → ℝ) => ∑ i ∈ K, edist (z.1 i) (z.2 i))
      (magnetizationLaw q (ι := ι) θ ν lam) (Measure.pi fun _ : ι => μ)).toReal ≤ c₀) :
    |∫ ω, log (∫ ρ, F ρ ∂(Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
            (dilutedEnergy (q + 1) θ (fun I => (ω I).1) (fun I => (ω I).2)))
        ∂dilutedDisorder ι (q + 1) ν lam -
      ∫ y : ι → ℝ, log (∑ ρ : ι → ℤˣ, (∏ i, (1 + y i * ((ρ i : ℤ) : ℝ)) / 2) * F ρ)
        ∂Measure.pi (fun _ : ι => μ)| ≤
      2 * K.card * (K.card + 1) * K₀ * exp (2 * s) / N + 2 * exp (2 * s) * c₀ := by
  have hLp := isProbabilityMeasure_magnetizationLaw (ι := ι) hθm ν lam (q := q)
  have hG : ∀ ω : {I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T),
      IsProbabilityMeasure ((Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
        (dilutedEnergy (q + 1) θ (fun I => (ω I).1) (fun I => (ω I).2))) := fun ω =>
    isProbabilityMeasure_tilted Integrable.of_finite
  have hΦm : Measurable fun m : ι → ℝ =>
      ∑ ρ : ι → ℤˣ, (∏ i, (1 + m i * ((ρ i : ℤ) : ℝ)) / 2) * F ρ := by fun_prop
  have hlogm : Measurable fun m : ι → ℝ =>
      log (∑ ρ : ι → ℤˣ, (∏ i, (1 + m i * ((ρ i : ℤ) : ℝ)) / 2) * F ρ) := hΦm.log
  -- the Gibbs average against the average for the magnetizations
  have h1 := abs_integral_log_sub_integral_log_le (G := dilutedDisorder ι (q + 1) ν lam) (S := s)
    (measurable_integral_tilted_dilutedEnergy (q + 1) hθm (f := F) (measurable_of_finite _)
      (Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ))).aemeasurable
    (hΦm.comp (measurable_magnetizations hθm)).aemeasurable
    (fun ω => integral_mem_Icc_exp_of_bounds hF0 hFs Integrable.of_finite)
    (fun ω => sum_prod_mul_mem_Icc
      (fun i => abs_integral_tilted_dilutedEnergy_le_one (q + 1) ω i) hF0 hFs)
  have hab := integral_abs_gibbs_sub_average_le h hθm hθ hN lam hlam K hloc hF0 hFs
  -- the law of the magnetizations against the product measure
  have hcost := (ENNReal.le_ofReal_iff_toReal_le (ne_top_of_le_ne_top (by finiteness)
    (transportCost_magnetizationLaw_le (ι := ι) hθm ν lam K μ hμ))
    (ENNReal.toReal_nonneg.trans hc)).2 hc
  have h2 := abs_integral_log_average_sub_le_of_transportCost K hloc hF0 hFs
    ((ae_magnetizationLaw_mem_Icc hθm ν lam).mono fun _ hm i => abs_le.2 (hm i))
    ((Measure.ae_forall_pi_of_ae μ ((mem_ae_iff_prob_eq_one measurableSet_Icc).2 hμ)).mono
      fun _ hm i => abs_le.2 (hm i)) hcost (ENNReal.toReal_nonneg.trans hc)
  rw [magnetizationLaw, integral_map (measurable_magnetizations hθm).aemeasurable
    hlogm.aestronglyMeasurable] at h2
  refine (abs_sub_le _ _ _).trans (add_le_add (h1.trans ?_) h2)
  refine (mul_le_mul_of_nonneg_left hab (exp_pos s).le).trans_eq ?_
  rw [two_mul s, exp_add]
  ring

end Combination

end SpinGlasses

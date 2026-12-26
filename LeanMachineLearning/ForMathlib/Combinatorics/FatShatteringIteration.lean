/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.FatShatteringCovering
public import LeanMachineLearning.ForMathlib.Data.Finset.MaximalPairwise
public import LeanMachineLearning.ForMathlib.Probability.Moments.LpSampleExtraction
public import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# The iteration method for covering numbers

The bound of `FatShatteringCovering.lean` needs functions bounded by `1`. A bound in `L^{2p}` is
enough (Rudelson and Vershynin): a packing of `(F, L^p(μ))` of functions bounded by `a` in
`L^{2p}(μ)` has `log #G ≤ 205 p² d log (2 a / ε)`, where `d` bounds the sets shattered at scale
`ε / 153`. Iterating this through the norms `L^2, L^4, L^8, …` at the scales `ε, α ε, α² ε, …`
gives a bound with no assumption on the size of the functions,

`log #G ≤ 820 log (2 α) ∑ k < n, 4^k d k`,

where `d k` bounds the sets shattered at scale `α^k ε / 153` and `d n = 0`. So if the
combinatorial dimension decays fast enough there is no logarithmic factor, and in any case there is
none in the entropy integral: the integral of `sqrt (log N(F, L^2(μ), ε))`, uniformly in `μ`, is
equivalent to the integral of `sqrt (d ε)`.

## Main results

* `FunctionClass.log_card_le_of_separated_of_moment_le`: the bound under an `L^{2p}` bound.
* `FunctionClass.log_card_le_of_separated_iterate`: the iterated bound.
* `FunctionClass.log_card_le_of_separated_of_decay`: the bound for a fast decaying dimension.
* `FunctionClass.lintegral_sqrt_log_card_le`, `FunctionClass.lintegral_sqrt_dim_le`: the two
  halves of the entropy integral equivalence.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Theorem 7.45 and
  Corollaries 7.47, 7.48 and 7.49.
* M. Rudelson and R. Vershynin, *Combinatorics of random processes and sections of convex bodies*,
  Ann. of Math. 164 (2006).
-/

public section

open Finset MeasureTheory Real TauCeti.Probability
open scoped ENNReal

namespace FunctionClass

variable {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} {F : Set (X → ℝ)}
  {G : Finset (X → ℝ)} {p a ε : ℝ} {d : ℕ}

/-- If no point is shattered at scale `δ ≤ ε`, then two functions of the class are within `ε` of
each other in `L^p(μ)`. -/
private lemma lintegral_le_of_forall_not_shatters [IsProbabilityMeasure μ] {δ : ℝ} (hp : 0 ≤ p)
    (hδε : δ ≤ ε) (hd : ∀ I : Finset X, Shatters F δ I → #I ≤ 0) {f g : X → ℝ} (hf : f ∈ F)
    (hg : g ∈ F) :
    ∫⁻ x, ENNReal.ofReal (|f x - g x| ^ p) ∂μ ≤ ENNReal.ofReal (ε ^ p) := by
  have h (x : X) : |f x - g x| ≤ ε := by
    have key (u v : X → ℝ) (hu : u ∈ F) (hv : v ∈ F) : v x - u x ≤ ε := by
      by_contra! hlt
      have h := hd {x} (shatters_singleton_of_add_le hu hv
        (show u x + δ ≤ v x by linarith only [hlt, hδε]))
      simp at h
    exact abs_sub_le_iff.2 ⟨key g f hg hf, key f g hf hg⟩
  refine (lintegral_mono fun x => ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  exact ENNReal.ofReal_le_ofReal (rpow_le_rpow (abs_nonneg _) (h x) hp)

private lemma log_six_mul_le {p Λ : ℝ} (hp : 2 ≤ p) (hΛ : log 2 ≤ Λ) :
    log (6 * p) ≤ 2 * p * Λ := by
  have hlog2 : (0.69 : ℝ) < log 2 := lt_trans (by norm_num) log_two_gt_d9
  have hlog2' : log 2 < (0.694 : ℝ) := lt_trans log_two_lt_d9 (by norm_num)
  have h1 : log (6 * p) = log 12 + log (p / 2) := by
    rw [← log_mul (by norm_num) (by positivity)]
    congr 1
    ring
  have h2 := log_le_sub_one_of_pos (show 0 < p / 2 by positivity)
  have h3 : log 12 ≤ 2.6 := by
    have h4 : (12 : ℝ) = 2 ^ 3 * (3 / 2) := by norm_num
    rw [h4, log_mul (by norm_num) (by norm_num), log_pow]
    have h5 := log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    push_cast
    linarith only [h5, hlog2']
  have h4 : p * log 2 ≤ p * Λ := mul_le_mul_of_nonneg_left hΛ (by linarith)
  have h5 : p * 0.69 ≤ p * log 2 := mul_le_mul_of_nonneg_left hlog2.le (by linarith)
  linarith only [h1, h2, h3, h4, h5, hp]

/-- The arithmetic of the sample of Theorem 7.45. -/
private lemma le_of_sample_le_moment {L p Λ J : ℝ} {d r : ℕ} (hp : 2 ≤ p) (hΛ : log 2 ≤ Λ)
    (hd : 0 < d) (hr : 0 < r) (hL : log 2 ≤ L) (hrL : (r : ℝ) ≤ 3 ^ 16 * exp (12 * p * Λ) * L)
    {b : ℝ} (hb : log b ≤ 39 * Λ - 16 * log 3) (hb0 : 0 < b) (hLJ : L ≤ log 2 + J)
    (hJ : ∀ d' : ℕ, 0 < d' → d' ≤ r → d' = min d r → J ≤ 3 * p * d' * log (b * r / d')) :
    L ≤ 205 * p ^ 2 * d * Λ := by
  have hlog2 : (0.69 : ℝ) < log 2 := lt_trans (by norm_num) log_two_gt_d9
  have hlog2' : log 2 < (0.694 : ℝ) := lt_trans log_two_lt_d9 (by norm_num)
  have hΛ0 : 0 < Λ := lt_of_lt_of_le (by linarith only [hlog2]) hΛ
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hL0 : 0 < L := lt_of_lt_of_le (by linarith only [hlog2]) hL
  have h3 : 0 ≤ log 3 := log_nonneg (by norm_num)
  have hpd : 2 ≤ p * d := le_trans (by linarith) (mul_le_mul hp hdR zero_le_one (by linarith))
  have hpΛ : 2 * Λ ≤ p * Λ := mul_le_mul_of_nonneg_right hp hΛ0.le
  have hJ' := hJ (min d r) (lt_min hd hr) (min_le_right _ _) rfl
  rcases le_total d r with hcase | hcase
  swap
  · rw [min_eq_right hcase, mul_div_cancel_right₀ _ (by positivity : (r : ℝ) ≠ 0)] at hJ'
    have hrd : (r : ℝ) ≤ d := by exact_mod_cast hcase
    have h2 : 3 * p * r * log b ≤ 3 * p * d * (39 * Λ) := by
      have h4 : log b ≤ 39 * Λ := by linarith only [hb, h3]
      refine le_trans (mul_le_mul_of_nonneg_left h4 (by positivity)) ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrd (by positivity)) (by positivity)
    have h5 : p * d * (2 * Λ) ≤ p * d * (p * Λ) :=
      mul_le_mul_of_nonneg_left hpΛ (by positivity)
    have h6 : 2 * (2 * log 2) ≤ p * d * (p * Λ) := by
      exact mul_le_mul hpd (le_trans (by linarith only [hΛ]) hpΛ) (by positivity) (by positivity)
    linarith only [hLJ, hJ', h2, h5, h6, hlog2]
  rw [min_eq_left hcase] at hJ'
  have hd0 : (0 : ℝ) < d := by linarith
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hlogr : log r ≤ 16 * log 3 + 12 * p * Λ + log L := by
    refine (log_le_log hrR hrL).trans_eq ?_
    rw [log_mul (by positivity) hL0.ne', log_mul (by positivity) (exp_pos _).ne', log_exp,
      log_pow]
    push_cast
    ring
  have h6p := log_six_mul_le hp hΛ
  have hlogu : log (L / d) ≤ log (6 * p) + (L / (6 * p * d) - 1) := by
    have h := log_le_sub_one_of_pos (show 0 < L / (6 * p * d) by positivity)
    have e : L / d = 6 * p * (L / (6 * p * d)) := by field_simp
    rw [e, log_mul (by positivity) (by positivity)]
    linarith only [h]
  have hinner : log (b * r / d) ≤ 39 * Λ + 12 * p * Λ + log (L / d) := by
    rw [log_div (by positivity) hd0.ne', log_mul hb0.ne' hrR.ne', log_div hL0.ne' hd0.ne']
    linarith only [hb, hlogr]
  have h1 : J ≤ 3 * p * d * (39 * Λ + 12 * p * Λ + 2 * p * Λ + (L / (6 * p * d) - 1)) :=
    hJ'.trans (mul_le_mul_of_nonneg_left (by linarith only [hinner, hlogu, h6p])
      (by positivity))
  have h2 : 3 * p * d * (L / (6 * p * d)) = L / 2 := by
    field_simp
    ring
  have h5 : p * d * (2 * Λ) ≤ p * d * (p * Λ) := mul_le_mul_of_nonneg_left hpΛ (by positivity)
  have h6 : 0 ≤ p * d * (p * Λ) := by positivity
  linarith only [hLJ, h1, h2, h5, h6, hlog2', hpd]

/-- The sample of Theorem 7.45: a separated family bounded in `L^{2p}` gives a family on finitely
many points, bounded in `L^1` and separated in `L^{3p/2}`. -/
private lemma exists_sample_of_moment_le [IsProbabilityMeasure μ] (hp : 2 ≤ p) (hε : 0 < ε)
    (hεa : ε ≤ a) (hm : ∀ f ∈ G, AEMeasurable f μ)
    (hb : ∀ f ∈ G, ∫⁻ x, ENNReal.ofReal (|f x| ^ (2 * p)) ∂μ ≤ ENNReal.ofReal (a ^ (2 * p)))
    (hsep : ∀ f ∈ G, ∀ g ∈ G, f ≠ g →
      ENNReal.ofReal (ε ^ p) < ∫⁻ x, ENNReal.ofReal (|f x - g x| ^ p) ∂μ)
    (hG : 2 ≤ #G) :
    ∃ r : ℕ, 0 < r ∧ (r : ℝ) ≤ 3 ^ 16 * (2 * a / ε) ^ (12 * p) * log #G ∧
      ∃ x : Fin r → X, ∃ H : Finset (X → ℝ), H ⊆ G ∧ #G ≤ 2 * #H ∧
        (∀ f ∈ H, ∑ k, |f (x k)| ≤ 2 * a * r) ∧
        ∀ f ∈ H, ∀ g ∈ H, f ≠ g →
          (ε / 9) ^ (3 * p / 2) * r < ∑ k, |f (x k) - g (x k)| ^ (3 * p / 2) := by
  classical
  have ha : 0 < a := hε.trans_le hεa
  have h := exists_sample_lp_separated (μ := μ) (f := fun (g : G) (x : X) => g.val x) (p := p)
    (a := a) (ε := ε) (by linarith) hε (by linarith)
    (fun g => (hm _ g.property).aestronglyMeasurable)
    (fun g => by simpa only [Real.norm_eq_abs] using hb _ g.property)
    (fun f g hfg => by
      simpa only [Real.norm_eq_abs] using
        hsep _ f.property _ g.property fun h => hfg (Subtype.ext h))
    (by rwa [Fintype.card_coe])
  simp only [Fintype.card_coe, Real.norm_eq_abs] at h
  obtain ⟨r, hr0, hr, x, J, hJ, hbdd, hsepJ⟩ := h
  refine ⟨r, hr0, hr, x, J.image Subtype.val, fun f hf => ?_, ?_, fun f hf => ?_,
    fun f hf g hg hfg => ?_⟩
  · obtain ⟨g, -, rfl⟩ := mem_image.1 hf
    exact g.property
  · rwa [card_image_of_injective _ Subtype.val_injective]
  · obtain ⟨g, hg, rfl⟩ := mem_image.1 hf
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr0
    have hmean := rpow_arith_mean_le_arith_mean_rpow univ (fun _ : Fin r => (r : ℝ)⁻¹)
      (fun k => |g.val (x k)|) (fun _ _ => by positivity)
      (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hrR.ne'])
      (fun _ _ => abs_nonneg _) (p := 2 * p) (by linarith)
    rw [← mul_sum, ← mul_sum] at hmean
    have h1 : (r : ℝ)⁻¹ * ∑ k, |g.val (x k)| ^ (2 * p) ≤ (2 * a) ^ (2 * p) := by
      rw [inv_mul_le_iff₀ hrR]
      exact (hbdd g hg).trans_eq (mul_comm _ _)
    have h2 := (rpow_le_rpow_iff (by positivity) (by positivity) (by linarith : 0 < 2 * p)).1
      (hmean.trans h1)
    rw [inv_mul_le_iff₀ hrR] at h2
    exact h2.trans_eq (mul_comm _ _)
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hf
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hg
  exact hsepJ u hu v hv fun h => hfg (by rw [h])

private lemma one_le_sample_ratio {a ε : ℝ} {r d' : ℕ} (hε : 0 < ε) (hεa : ε ≤ a) (hd'0 : 0 < d')
    (hd'r : d' ≤ r) : 1 ≤ 1224 * exp 1 ^ 2 * a / ε * r / d' := by
  have h2 : (1 : ℝ) ≤ a / ε := (one_le_div hε).2 hεa
  have h3 : (1 : ℝ) ≤ exp 1 ^ 2 := one_le_pow₀ (one_le_exp zero_le_one)
  have h4 : (1 : ℝ) ≤ r / d' := (one_le_div (by exact_mod_cast hd'0)).2 (by exact_mod_cast hd'r)
  have h5 : (1 : ℝ) ≤ 1224 * exp 1 ^ 2 * (a / ε) := by
    refine le_trans h2 (le_mul_of_one_le_left (zero_le_one.trans h2) ?_)
    linarith only [h3]
  refine le_trans (one_le_mul_of_one_le_of_one_le h5 h4) (le_of_eq ?_)
  ring

/-- The counting bound on the sample of Theorem 7.45. -/
private lemma log_card_le_of_moment_sample {H : Finset (X → ℝ)} {r d' : ℕ} (hp : 2 ≤ p)
    (hε : 0 < ε) (hεa : ε ≤ a) (hr0 : 0 < r) {x : Fin r → X} (hd'0 : 0 < d') (hd'r : d' ≤ r)
    (hd : ∀ I : Finset (Fin r),
      Shatters ((H.image fun f => f ∘ x : Finset (Fin r → ℝ)) : Set (Fin r → ℝ)) (ε / 153) I →
        #I ≤ d')
    (hbdd : ∀ f ∈ H, ∑ k, |f (x k)| ≤ 2 * a * r)
    (hsep : ∀ f ∈ H, ∀ g ∈ H, f ≠ g →
      (ε / 9) ^ (3 * p / 2) * r < ∑ k, |f (x k) - g (x k)| ^ (3 * p / 2)) :
    log #H ≤ 3 * p * d' * log (1224 * exp 1 ^ 2 * a / ε * r / d') := by
  have ha : 0 < a := hε.trans_le hεa
  set s := 3 * p / 2 with hs
  have hs2 : 2 ≤ s := by rw [hs]; linarith
  have hs0 : 0 < s := by linarith
  set H' := H.image (fun f => f ∘ x) with hH'
  have hinj : Set.InjOn (fun f : X → ℝ => f ∘ x) H := fun f hf g hg hfg => by
    by_contra hne
    refine (hsep f hf g hg hne).not_ge ?_
    refine le_of_eq_of_le (sum_eq_zero fun k _ => ?_) (by positivity)
    rw [show f (x k) = g (x k) from congrFun hfg k, sub_self, abs_zero, zero_rpow hs0.ne']
  have hcard : #H' = #H := card_image_of_injOn hinj
  rcases Nat.eq_zero_or_pos #H with h0 | h0
  · rw [h0, Nat.cast_zero, log_zero]
    have := log_nonneg (one_le_sample_ratio hε hεa hd'0 hd'r)
    positivity
  have : Nonempty (Fin r) := ⟨⟨0, hr0⟩⟩
  set ν : Measure (Fin r) := (empiricalFiniteMeasure (id : Fin r → Fin r) : Measure (Fin r))
  have hint (φ : Fin r → ℝ≥0∞) : ∫⁻ k, φ k ∂ν = (r : ℝ≥0∞)⁻¹ * ∑ k, φ k := by
    rw [lintegral_empiricalFiniteMeasure_of_measurableSingletonClass, Fintype.card_fin]
    rfl
  have hsep' : ∀ f ∈ H', ∀ g ∈ H', f ≠ g →
      ENNReal.ofReal ((17 * (ε / 153)) ^ s) ≤ ∫⁻ k, ENNReal.ofReal (|f k - g k| ^ s) ∂ν := by
    simp only [hH', mem_image]
    rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ hne
    have h := (hsep f hf g hg fun h => hne (by rw [h])).le
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr0
    rw [show 17 * (ε / 153) = ε / 9 by ring, hint,
      ← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hrR,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((le_inv_mul_iff₀ hrR).2 (by
      simpa only [mul_comm, Function.comp_apply] using h))
  have hbdd' : ∀ f ∈ H', ∑ k, |f k| ≤ 2 * a * Fintype.card (Fin r) := by
    simp only [hH', mem_image, Fintype.card_fin]
    rintro _ ⟨f, hf, rfl⟩
    exact hbdd f hf
  have h := card_rpow_le_of_separated_of_sum_abs_le (μ := ν) (d := d') (a := 2 * a) hs2
    (by positivity : (0 : ℝ) < ε / 153) (by linarith) (by rwa [Fintype.card_fin]) hbdd' hsep' hd
  rw [hcard, Fintype.card_fin] at h
  have hHR : (0 : ℝ) < #H := by exact_mod_cast h0
  have hlog := log_le_log (rpow_pos_of_pos hHR _) h
  have e : 4 * exp 1 ^ 2 * (2 * a) * r / (ε / 153 * d') =
      1224 * exp 1 ^ 2 * a / ε * r / d' := by
    field_simp
    ring
  rw [log_rpow hHR, log_pow, e, inv_mul_le_iff₀ hs0] at hlog
  refine hlog.trans_eq ?_
  rw [hs]
  push_cast
  ring

private lemma log_sample_const_le {a ε : ℝ} (hε : 0 < ε) (ha : 0 < a)
    (hΛ : log 2 ≤ log (2 * a / ε)) :
    log (1224 * exp 1 ^ 2 * a / ε) ≤ 39 * log (2 * a / ε) - 16 * log 3 := by
  set Λ := log (2 * a / ε) with hΛ'
  have h1 : log (1224 * exp 1 ^ 2 * a / ε) = log 1224 + 2 + (Λ - log 2) := by
    have e : 1224 * exp 1 ^ 2 * a / ε = 1224 * exp 1 ^ 2 * ((2 * a / ε) / 2) := by ring
    rw [e, log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
      log_pow, log_exp, log_div (by positivity) two_ne_zero]
    push_cast
    ring
  have h3 : log 1224 ≤ 10 * log 2 + 0.2 := by
    have e : (1224 : ℝ) = 2 ^ 10 * (1224 / 1024) := by norm_num
    rw [e, log_mul (by norm_num) (by norm_num), log_pow]
    have h := log_le_sub_one_of_pos (show (0 : ℝ) < 1224 / 1024 by norm_num)
    push_cast
    linarith only [h]
  have h4 : 16 * log 3 ≤ 25.6 * log 2 := by
    have h := log_le_log (by norm_num) (show (3 : ℝ) ^ 5 ≤ 2 ^ 8 by norm_num)
    rw [log_pow, log_pow] at h
    push_cast at h
    linarith only [h]
  have hlog2 : (0.693 : ℝ) < log 2 := lt_trans (by norm_num) log_two_gt_d9
  linarith only [h1, h3, h4, hΛ, hlog2]

/-- **Covering numbers under an `L^{2p}` bound** ([van Handel], Theorem 7.45; Rudelson and
Vershynin): let the functions of `G` be bounded by `a` in `L^{2p}(μ)`, `p ≥ 2`, and pairwise more
than `ε ≤ a` apart in `L^p(μ)`, and let every set which `G` shatters at scale `ε / 153` have at most
`d` points. Then `log #G ≤ 205 p² d log (2 a / ε)`. -/
theorem log_card_le_of_separated_of_moment_le [IsProbabilityMeasure μ] (hp : 2 ≤ p) (hε : 0 < ε)
    (hεa : ε ≤ a) (hm : ∀ f ∈ G, AEMeasurable f μ)
    (hb : ∀ f ∈ G, ∫⁻ x, ENNReal.ofReal (|f x| ^ (2 * p)) ∂μ ≤ ENNReal.ofReal (a ^ (2 * p)))
    (hsep : ∀ f ∈ G, ∀ g ∈ G, f ≠ g →
      ENNReal.ofReal (ε ^ p) < ∫⁻ x, ENNReal.ofReal (|f x - g x| ^ p) ∂μ)
    (hd : ∀ I : Finset X, Shatters (G : Set (X → ℝ)) (ε / 153) I → #I ≤ d) :
    log #G ≤ 205 * p ^ 2 * d * log (2 * a / ε) := by
  have ha : 0 < a := hε.trans_le hεa
  set Λ := log (2 * a / ε) with hΛ
  have h2 : 2 ≤ 2 * a / ε := by
    rw [le_div_iff₀ hε]
    linarith only [hεa]
  have hΛ2 : log 2 ≤ Λ := log_le_log two_pos h2
  have hΛ0 : 0 ≤ Λ := (log_nonneg one_le_two).trans hΛ2
  rcases le_or_gt #G 1 with hG | hG
  · exact (log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast hG)).trans (by positivity)
  have hd0 : 0 < d := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    obtain ⟨f, hf, g, hg, hfg⟩ := one_lt_card.1 hG
    exact (hsep f hf g hg hfg).not_ge (lintegral_le_of_forall_not_shatters (by linarith)
      (by linarith) (h0 ▸ hd) (mem_coe.2 hf) (mem_coe.2 hg))
  obtain ⟨r, hr0, hr, x, H, hHG, hH, hbdd, hsepH⟩ :=
    exists_sample_of_moment_le hp hε hεa hm hb hsep hG
  set L := log #G with hL
  have hL2 : log 2 ≤ L := log_le_log two_pos (by exact_mod_cast hG)
  set b := 1224 * exp 1 ^ 2 * a / ε with hb'
  have hb0 : 0 < b := by positivity
  have hLH : L ≤ log 2 + log #H := by
    have hH0 : 0 < #H := by omega
    rw [hL, ← log_mul two_ne_zero (by positivity)]
    exact log_le_log (by positivity) (by exact_mod_cast hH)
  have hlogb : log b ≤ 39 * Λ - 16 * log 3 := log_sample_const_le hε ha hΛ2
  have hrL : (r : ℝ) ≤ 3 ^ 16 * exp (12 * p * Λ) * L := by
    refine hr.trans_eq ?_
    rw [rpow_def_of_pos (by positivity), ← hΛ, mul_comm Λ]
  refine le_of_sample_le_moment hp hΛ2 hd0 hr0 hL2 hrL hlogb hb0 hLH
    fun d' hd'0 hd'r hd' => ?_
  refine log_card_le_of_moment_sample hp hε hεa hr0 hd'0 hd'r (fun I hI => ?_) hbdd hsepH
  obtain ⟨I', hI', h⟩ := hI.exists_of_comp (F := (G : Set (X → ℝ))) (x := x) (by positivity)
    fun g hg => by
      obtain ⟨f, hf, rfl⟩ := mem_image.1 (mem_coe.1 hg)
      exact ⟨f, hHG hf, rfl⟩
  rw [hd']
  exact le_min (hI' ▸ hd I' h) (by simpa using card_le_univ I)

/-- A packing inside a ball of `L^{2p}` is bounded by Theorem 7.45. -/
private lemma card_le_exp_of_ball [IsProbabilityMeasure μ] {α : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (hα : 1 ≤ α) (hm : ∀ f ∈ F, AEMeasurable f μ)
    (hd : ∀ I : Finset X, Shatters F (ε / 153) I → #I ≤ d) {g : X → ℝ} (hgF : g ∈ F)
    {K : Finset (X → ℝ)} (hKF : ∀ f ∈ K, f ∈ F)
    (hball : ∀ f ∈ K, ∫⁻ x, ENNReal.ofReal (|f x - g x| ^ (2 * p)) ∂μ ≤
      ENNReal.ofReal ((α * ε) ^ (2 * p)))
    (hsep : (K : Set (X → ℝ)).Pairwise fun f g =>
      ENNReal.ofReal (ε ^ p) < ∫⁻ x, ENNReal.ofReal (|f x - g x| ^ p) ∂μ) :
    (#K : ℝ) ≤ exp (205 * p ^ 2 * d * log (2 * α)) := by
  classical
  rcases K.eq_empty_or_nonempty with h | h
  · simp [h, (exp_pos _).le]
  have hKcard : #(K.image (· - g)) = #K := card_image_of_injective _ sub_left_injective
  have hlog : log #(K.image (· - g)) ≤ 205 * p ^ 2 * d * log (2 * α) := by
    refine (log_card_le_of_separated_of_moment_le (a := α * ε) (ε := ε) (μ := μ) (d := d) hp hε
      (le_mul_of_one_le_left hε.le hα) ?_ ?_ ?_ ?_).trans_eq ?_
    · simp only [mem_image]
      rintro _ ⟨f, hf, rfl⟩
      exact (hm f (hKF f hf)).sub (hm g hgF)
    · simp only [mem_image]
      rintro _ ⟨f, hf, rfl⟩
      exact hball f hf
    · simp only [mem_image]
      rintro _ ⟨f, hf, rfl⟩ _ ⟨f', hf', rfl⟩ hne
      have h := hsep (mem_coe.2 hf) (mem_coe.2 hf') fun h => hne (by rw [h])
      simpa only [Pi.sub_apply, sub_sub_sub_cancel_right] using h
    · intro I hI
      refine hd I (Shatters.of_image_sub (g := g) (hI.mono ?_))
      rw [coe_image]
      exact Set.image_mono fun f hf => hKF f hf
    · rw [show 2 * (α * ε) / ε = 2 * α by field_simp]
  rw [hKcard] at hlog
  exact (log_le_iff_le_exp (by exact_mod_cast h.card_pos)).1 hlog

/-- One step of the iteration: a packing in `L^p` is at most a packing in `L^{2p}` at a coarser
scale times a bound for the packings of its balls. -/
private lemma log_card_le_of_moment_step [IsProbabilityMeasure μ] {α : ℝ} (hp : 2 ≤ p)
    (hε : 0 < ε) (hα : 1 ≤ α) (hGF : (G : Set (X → ℝ)) ⊆ F) (hm : ∀ f ∈ F, AEMeasurable f μ)
    (hsep : (G : Set (X → ℝ)).Pairwise fun f g =>
      ENNReal.ofReal (ε ^ p) < ∫⁻ x, ENNReal.ofReal (|f x - g x| ^ p) ∂μ)
    (hd : ∀ I : Finset X, Shatters F (ε / 153) I → #I ≤ d) {B : ℝ}
    (hB : ∀ H : Finset (X → ℝ), (H : Set (X → ℝ)) ⊆ F → ((H : Set (X → ℝ)).Pairwise fun f g =>
      ENNReal.ofReal ((α * ε) ^ (2 * p)) < ∫⁻ x, ENNReal.ofReal (|f x - g x| ^ (2 * p)) ∂μ) →
      log #H ≤ B) :
    log #G ≤ B + 205 * p ^ 2 * d * log (2 * α) := by
  classical
  have hα0 : 0 < α := one_pos.trans_le hα
  set C := 205 * p ^ 2 * d * log (2 * α) with hC
  have hC0 : 0 ≤ C := by
    have := log_nonneg (show (1 : ℝ) ≤ 2 * α by linarith)
    positivity
  set R : (X → ℝ) → (X → ℝ) → Prop := fun f g =>
    ENNReal.ofReal ((α * ε) ^ (2 * p)) < ∫⁻ x, ENNReal.ofReal (|f x - g x| ^ (2 * p)) ∂μ with hR
  have hsymm (f g) (h : R f g) : R g f := by
    simpa only [hR, abs_sub_comm (g _)] using h
  have hirr (f) : ¬ R f f := by
    simp [hR, zero_rpow (show 2 * p ≠ 0 by positivity)]
  obtain ⟨H, hHG, hHB, hcov⟩ := exists_finset_cover_of_log_card_le (B := B) (F := (G : Set (X → ℝ)))
    hsymm hirr fun H hH hHR => hB H (hH.trans hGF) hHR
  rcases G.eq_empty_or_nonempty with h0 | h0
  · have hB0 : 0 ≤ B := by simpa using hB ∅ (by simp) (by simp)
    simp [h0, add_nonneg hB0 hC0]
  choose! c hcH hc using fun f (hf : f ∈ (G : Set (X → ℝ))) => hcov f hf
  have hfib (g) (hg : g ∈ H) : (#{f ∈ G | c f = g} : ℝ) ≤ exp C := by
    have hgF : g ∈ F := hGF (hHG (mem_coe.2 hg))
    refine card_le_exp_of_ball hp hε hα hm hd hgF (K := {f ∈ G | c f = g})
      (fun f hf => hGF (mem_coe.2 (mem_filter.1 hf).1)) (fun f hf => ?_)
      (hsep.mono (coe_subset.2 (filter_subset _ _)))
    obtain ⟨hfG, hfg⟩ := mem_filter.1 hf
    exact hfg ▸ not_lt.1 (hc f (mem_coe.2 hfG))
  have hsum : (#G : ℝ) ≤ #H * exp C := by
    have h := card_eq_sum_card_fiberwise (s := G) (t := H) (f := c)
      fun f hf => hcH f (mem_coe.2 hf)
    rw [h]
    push_cast
    exact (sum_le_card_nsmul _ _ (exp C) hfib).trans_eq (nsmul_eq_mul _ _)
  have hG0 : (0 : ℝ) < #G := by exact_mod_cast h0.card_pos
  have hH0 : (0 : ℝ) < #H := pos_of_mul_pos_left (hG0.trans_le hsum) (exp_pos C).le
  refine (log_le_log hG0 hsum).trans ?_
  rw [log_mul hH0.ne' (exp_pos C).ne', log_exp]
  exact add_le_add_left hHB C

/-- **The iteration method** ([van Handel], Corollary 7.47): let `d k` bound the sets which `F`
shatters at scale `α ^ k ε / 153`, for `α ≥ 1` and `k ≤ n`, with `d n = 0`. Then a finite `G ⊆ F`
whose elements are pairwise more than `ε` apart in `L^2(μ)` has
`log #G ≤ 820 log (2 α) ∑ k < n, 4 ^ k d k`. No bound on the functions is needed. -/
theorem log_card_le_of_separated_iterate [IsProbabilityMeasure μ] {α : ℝ} (hε : 0 < ε)
    (hα : 1 ≤ α) (hm : ∀ f ∈ F, AEMeasurable f μ) {n : ℕ} {d : ℕ → ℕ}
    (hd : ∀ k ≤ n, ∀ I : Finset X, Shatters F (α ^ k * ε / 153) I → #I ≤ d k) (hn : d n = 0)
    (hGF : (G : Set (X → ℝ)) ⊆ F) (hsep : (G : Set (X → ℝ)).Pairwise fun f g =>
      ENNReal.ofReal (ε ^ (2 : ℝ)) < ∫⁻ x, ENNReal.ofReal (|f x - g x| ^ (2 : ℝ)) ∂μ) :
    log #G ≤ 820 * log (2 * α) * ∑ k ∈ range n, 4 ^ k * (d k : ℝ) := by
  have hα0 : 0 < α := one_pos.trans_le hα
  have key : ∀ m k, k + m = n → ∀ G : Finset (X → ℝ), (G : Set (X → ℝ)) ⊆ F →
      ((G : Set (X → ℝ)).Pairwise fun f g =>
        ENNReal.ofReal ((α ^ k * ε) ^ (2 ^ (k + 1) : ℝ)) <
          ∫⁻ x, ENNReal.ofReal (|f x - g x| ^ (2 ^ (k + 1) : ℝ)) ∂μ) →
      log #G ≤ 820 * log (2 * α) * ∑ j ∈ Ico k n, 4 ^ j * (d j : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro k hk G hGF hsep
      obtain rfl : k = n := by omega
      rw [Ico_self, sum_empty, mul_zero]
      have h1 : #G ≤ 1 := card_le_one.2 fun f hf g hg => by
        by_contra hne
        refine (hsep (mem_coe.2 hf) (mem_coe.2 hg) hne).not_ge
          (lintegral_le_of_forall_not_shatters (by positivity) ?_ (hn ▸ hd k le_rfl)
            (hGF (mem_coe.2 hf)) (hGF (mem_coe.2 hg)))
        have : 0 ≤ α ^ k * ε := by positivity
        linarith only [this]
      exact log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast h1)
    | succ m ih =>
      intro k hk G hGF hsep
      have hp : (2 : ℝ) ≤ 2 ^ (k + 1) := le_self_pow₀ one_le_two (Nat.succ_ne_zero k)
      have h := log_card_le_of_moment_step (α := α) (B := 820 * log (2 * α) *
        ∑ j ∈ Ico (k + 1) n, 4 ^ j * (d j : ℝ)) hp (by positivity) hα hGF hm hsep
        (hd k (by omega)) fun H hH hHsep => ih (k + 1) (by omega) H hH (by
          have e1 : α ^ (k + 1) * ε = α * (α ^ k * ε) := by ring
          have e2 : (2 : ℝ) ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
          rwa [e1, e2])
      refine h.trans_eq ?_
      rw [sum_eq_sum_Ico_succ_bot (show k < n by omega)]
      have e : ((2 : ℝ) ^ (k + 1)) ^ 2 = 4 * 4 ^ k := by
        rw [← pow_mul, mul_comm, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, pow_succ']
      rw [e]
      ring
  rw [range_eq_Ico]
  refine key n 0 (zero_add n) G hGF ?_
  norm_num
  simpa using hsep

/-- **Fast decaying dimension** ([van Handel], Corollary 7.48): let `ξ δ ≥ 0` bound the sets which
`F` shatters at scale `δ`, with `ξ (α δ) ≤ ξ δ / 8` for some `α ≥ 1`. Then a finite `G ⊆ F` whose
elements are pairwise more than `ε` apart in `L^2(μ)` has `log #G ≤ 1640 log (2 α) ξ (ε / 153)`,
with no logarithmic factor in `ε`. -/
theorem log_card_le_of_separated_of_decay [IsProbabilityMeasure μ] {α : ℝ} (hε : 0 < ε)
    (hα : 1 ≤ α) (hm : ∀ f ∈ F, AEMeasurable f μ) {ξ : ℝ → ℝ} (hξ0 : ∀ δ, 0 < δ → 0 ≤ ξ δ)
    (hξ : ∀ δ, 0 < δ → ξ (α * δ) ≤ ξ δ / 8)
    (hd : ∀ δ, 0 < δ → ∀ I : Finset X, Shatters F δ I → (#I : ℝ) ≤ ξ δ)
    (hGF : (G : Set (X → ℝ)) ⊆ F) (hsep : (G : Set (X → ℝ)).Pairwise fun f g =>
      ENNReal.ofReal (ε ^ (2 : ℝ)) < ∫⁻ x, ENNReal.ofReal (|f x - g x| ^ (2 : ℝ)) ∂μ) :
    log #G ≤ 1640 * log (2 * α) * ξ (ε / 153) := by
  have hα0 : 0 < α := one_pos.trans_le hα
  have hε' : 0 < ε / 153 := by positivity
  set δ := ε / 153 with hδ
  have hpos (k : ℕ) : 0 < α ^ k * δ := by positivity
  have hdecay (k : ℕ) : ξ (α ^ k * δ) ≤ 8⁻¹ ^ k * ξ δ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show α ^ (k + 1) * δ = α * (α ^ k * δ) by ring, pow_succ]
      refine (hξ _ (hpos k)).trans ?_
      linarith only [ih]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 8⁻¹ ^ n * ξ δ < 1 := by
    have h0 := hξ0 δ hε'
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < (ξ δ + 1)⁻¹ by positivity)
      (show (8⁻¹ : ℝ) < 1 by norm_num)
    refine ⟨n, (mul_le_mul_of_nonneg_right hn.le h0).trans_lt ?_⟩
    rw [inv_mul_lt_iff₀ (by positivity)]
    linarith only
  set d : ℕ → ℕ := fun k => ⌊ξ (α ^ k * δ)⌋₊ with hdd
  have hdk (k : ℕ) : (d k : ℝ) ≤ 8⁻¹ ^ k * ξ δ :=
    (Nat.floor_le (hξ0 _ (hpos k))).trans (hdecay k)
  have h := log_card_le_of_separated_iterate (d := d) (n := n) hε hα hm
    (fun k _ I hI => by
      have e : α ^ k * ε / 153 = α ^ k * δ := by rw [hδ]; ring
      rw [e] at hI
      exact Nat.le_floor (hd _ (hpos k) I hI))
    (Nat.floor_eq_zero.2 ((hdecay n).trans_lt hn)) hGF hsep
  refine h.trans ?_
  have hlog : 0 ≤ log (2 * α) := log_nonneg (by linarith)
  have hsum : ∑ k ∈ range n, 4 ^ k * (d k : ℝ) ≤ 2 * ξ δ := by
    have h1 : ∑ k ∈ range n, 4 ^ k * (d k : ℝ) ≤ ∑ k ∈ range n, (1 / 2) ^ k * ξ δ := by
      refine sum_le_sum fun k _ =>
        (mul_le_mul_of_nonneg_left (hdk k) (by positivity)).trans_eq ?_
      rw [← mul_assoc, ← mul_pow]
      norm_num
    refine h1.trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_geometric_two_le n) (hξ0 δ hε')
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  ring

/-- The largest `sqrt (log #G)` over finite `G ⊆ F` whose elements are pairwise more than `ε`
apart in `L^2(μ)`, uniformly over probability measures `μ`. -/
local notation "packingEntropy" F:max ε:max =>
  ⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (G : Finset (X → ℝ))
    (_ : (G : Set (X → ℝ)) ⊆ F) (_ : (G : Set (X → ℝ)).Pairwise fun f g =>
      ENNReal.ofReal (ε ^ (2 : ℝ)) < ∫⁻ x, ENNReal.ofReal (|f x - g x| ^ (2 : ℝ)) ∂μ),
    ENNReal.ofReal (√(log #G))

private lemma sqrt_sum_le_sum_sqrt {ι : Type*} (s : Finset ι) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    √(∑ i ∈ s, x i) ≤ ∑ i ∈ s, √(x i) := by
  refine (sqrt_le_left (sum_nonneg fun i _ => sqrt_nonneg _)).2 ?_
  refine le_of_eq_of_le (sum_congr rfl fun i _ => (sq_sqrt (hx i)).symm)
    (sum_sq_le_sq_sum_of_nonneg fun i _ => sqrt_nonneg _)

/-- The substitution `t = c ε` in an integral over `(0, ∞)`. -/
private lemma setLIntegral_Ioi_comp_mul (g : ℝ → ℝ≥0∞) {c : ℝ} (hc : 0 < c) :
    ∫⁻ ε in Set.Ioi (0 : ℝ), g (c * ε) = ENNReal.ofReal c⁻¹ * ∫⁻ t in Set.Ioi (0 : ℝ), g t := by
  have h := TauCeti.setLIntegral_comp_mul_left_mul_rpow g hc (S := Set.Ioi (0 : ℝ))
    (T := Set.Ioi (0 : ℝ)) (fun s => (mul_pos_iff_of_pos_left hc).symm) 0
  simpa [rpow_neg_one] using h

/-- The packing entropy at one scale, from the iteration with `α = 4`. -/
private lemma ofReal_sqrt_log_card_le [IsProbabilityMeasure μ] (hm : ∀ f ∈ F, Measurable f)
    {d : ℝ → ℕ} (hanti : Antitone d)
    (hd : ∀ δ, 0 < δ → ∀ I : Finset X, Shatters F δ I → #I ≤ d δ) {D : ℝ}
    (hdD : d D = 0) (hε : 0 < ε) (hGF : (G : Set (X → ℝ)) ⊆ F)
    (hsep : (G : Set (X → ℝ)).Pairwise fun f g =>
      ENNReal.ofReal (ε ^ (2 : ℝ)) < ∫⁻ x, ENNReal.ofReal (|f x - g x| ^ (2 : ℝ)) ∂μ) :
    ENNReal.ofReal (√(log #G)) ≤ ENNReal.ofReal (√(820 * log 8)) *
      ∑' k : ℕ, ENNReal.ofReal (2 ^ k * √(d (4 ^ k / 153 * ε))) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, D ≤ 4 ^ n / 153 * ε := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (D * 153 / ε) (show (1 : ℝ) < 4 by norm_num)
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ hε] at hn
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
    exact hn.le
  have e (k : ℕ) : 4 ^ k * ε / 153 = 4 ^ k / 153 * ε := by ring
  have h := log_card_le_of_separated_iterate (α := 4) (n := n)
    (d := fun k => d (4 ^ k / 153 * ε)) hε (by norm_num) (fun f hf => (hm f hf).aemeasurable)
    (μ := μ) (fun k _ J hJ => hd _ (by positivity) J (e k ▸ hJ))
    (Nat.le_zero.1 (hdD ▸ hanti hn)) hGF hsep
  rw [show (2 : ℝ) * 4 = 8 by norm_num] at h
  have hsqrt : √(log #G) ≤ √(820 * log 8) * ∑ k ∈ range n, 2 ^ k * √(d (4 ^ k / 153 * ε)) := by
    have h8 : 0 ≤ log 8 := log_nonneg (by norm_num)
    refine (sqrt_le_sqrt h).trans ?_
    rw [sqrt_mul (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
    refine (sqrt_sum_le_sum_sqrt _ fun k => by positivity).trans_eq (sum_congr rfl fun k _ => ?_)
    rw [sqrt_mul (by positivity), show (4 : ℝ) ^ k = (2 ^ k) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num, sqrt_sq (by positivity)]
  refine (ENNReal.ofReal_le_ofReal hsqrt).trans ?_
  rw [ENNReal.ofReal_mul (sqrt_nonneg _), ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
  exact mul_le_mul_right (sum_le_tsum _) _

/-- **The entropy integral is bounded by the combinatorial dimension** ([van Handel],
Corollary 7.49): no logarithmic factor appears. -/
theorem lintegral_sqrt_log_card_le (hm : ∀ f ∈ F, Measurable f) {d : ℝ → ℕ} (hanti : Antitone d)
    (hd : ∀ δ, 0 < δ → ∀ I : Finset X, Shatters F δ I → #I ≤ d δ) :
    ∫⁻ ε in Set.Ioi (0 : ℝ), packingEntropy F ε ≤
      13000 * ∫⁻ ε in Set.Ioi (0 : ℝ), ENNReal.ofReal (√(d ε)) := by
  set I := ∫⁻ ε in Set.Ioi (0 : ℝ), ENNReal.ofReal (√(d ε)) with hI
  rcases eq_or_ne I ⊤ with htop | htop
  · rw [htop, ENNReal.mul_top (by norm_num)]
    exact le_top
  obtain ⟨D, hdD⟩ : ∃ D : ℝ, d D = 0 := by
    by_contra! hcon
    refine htop (top_unique (le_trans ?_ (lintegral_mono_ae (f := fun _ => 1) ?_)))
    · simp
    filter_upwards with ε
    have h1 : (1 : ℝ) ≤ d ε := by exact_mod_cast Nat.pos_of_ne_zero (hcon ε)
    exact ENNReal.one_le_ofReal.2 (one_le_sqrt.2 h1)
  set C := √(820 * log 8) with hC
  have hdm : Measurable d := hanti.measurable
  have hpt : ∀ᵐ ε ∂volume.restrict (Set.Ioi (0 : ℝ)), packingEntropy F ε ≤
      ENNReal.ofReal C * ∑' k : ℕ, ENNReal.ofReal (2 ^ k * √(d (4 ^ k / 153 * ε))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ε hε
    refine iSup_le fun μ => iSup_le fun _ => iSup_le fun G => iSup_le fun hGF =>
      iSup_le fun hsep => ?_
    exact ofReal_sqrt_log_card_le (μ := μ) hm hanti hd hdD hε hGF hsep
  have hterm (k : ℕ) :
      ∫⁻ ε in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 ^ k * √(d (4 ^ k / 153 * ε))) =
        ENNReal.ofReal (153 * (1 / 2) ^ k) * I := by
    simp only [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 ^ k by positivity)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      setLIntegral_Ioi_comp_mul (fun t => ENNReal.ofReal (√(d t))) (by positivity), ← hI,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [inv_div, div_pow, one_pow, show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
    field_simp
  have hmeas (k : ℕ) : Measurable fun ε => ENNReal.ofReal (2 ^ k * √(d (4 ^ k / 153 * ε))) := by
    have : Measurable fun ε : ℝ => (d (4 ^ k / 153 * ε) : ℝ) :=
      (measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp
        (hdm.comp (measurable_id.const_mul _))
    fun_prop
  have hsum : ∑' k : ℕ, ENNReal.ofReal (153 * (1 / 2) ^ k) = 306 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two]
    norm_num
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_tsum fun k => (hmeas k).aemeasurable, tsum_congr hterm, ENNReal.tsum_mul_right, hsum,
    ← mul_assoc]
  refine mul_le_mul_left ?_ _
  have hC42 : C ≤ 42 := by
    rw [hC, sqrt_le_left (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
    have := log_two_lt_d9
    push_cast
    linarith only [this]
  refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC42) _).trans ?_
  norm_num

/-- A shattered set of `n` points at scale `4 ε` gives a packing at scale `ε` in `L^2` of its
uniform measure with `log` of the cardinality at least `n log 2 / 8`. -/
private lemma ofReal_sqrt_le_packingEntropy (hm : ∀ f ∈ F, Measurable f) (hε : 0 < ε)
    {J : Finset X} (hJ : Shatters F (4 * ε) J) {n : ℕ} (hn : n ≤ #J) :
    ENNReal.ofReal (√n) ≤ ENNReal.ofReal (√(8 / log 2)) * packingEntropy F ε := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · simp [h0]
  have hJ0 : 0 < #J := h0.trans_le hn
  have : Nonempty J := (card_pos.1 hJ0).to_subtype
  obtain ⟨G, hGF, hcard, hsep⟩ :=
    exists_finset_separated_of_shatters (p := 2) hJ (by positivity) zero_le_two
  set μ : Measure X := (empiricalFiniteMeasure (fun i : J => (i : X)) : Measure X) with hμ
  have hμp : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  have hsep' : (G : Set (X → ℝ)).Pairwise fun f g =>
      ENNReal.ofReal (ε ^ (2 : ℝ)) < ∫⁻ x, ENNReal.ofReal (|f x - g x| ^ (2 : ℝ)) ∂μ := by
    intro f hf g hg hfg
    have hfm := hm f (hGF hf)
    have hgm := hm g (hGF hg)
    have hJR : (0 : ℝ) < #J := by exact_mod_cast hJ0
    have h := hsep f hf g hg hfg
    rw [hμ, lintegral_empiricalFiniteMeasure (by fun_prop), Fintype.card_coe]
    rw [sum_coe_sort J fun x => ENNReal.ofReal (|f x - g x| ^ (2 : ℝ)),
      ← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_inv_of_pos hJR, ← ENNReal.ofReal_mul (by positivity)]
    have hε2 : 0 < ε ^ (2 : ℝ) := rpow_pos_of_pos hε _
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε2.le).2 ((lt_inv_mul_iff₀ hJR).2 ?_)
    rw [mul_rpow (by norm_num) hε.le, show (4 : ℝ) ^ (2 : ℝ) = 16 by norm_num] at h
    have := mul_pos hJR hε2
    linarith only [h, this]
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  have hlogG : (n : ℝ) * (log 2 / 8) ≤ log #G := by
    have h := log_le_log (rpow_pos_of_pos two_pos _) hcard
    rw [log_rpow two_pos] at h
    refine le_trans ?_ h
    have h1 : (n : ℝ) ≤ #J := by exact_mod_cast hn
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ log 2 / 8 by positivity)
    linarith only [h2]
  have hsqrt : √n ≤ √(8 / log 2) * √(log #G) := by
    rw [← sqrt_mul (by positivity)]
    refine sqrt_le_sqrt ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    linarith only [hlogG]
  refine (ENNReal.ofReal_le_ofReal hsqrt).trans ?_
  rw [ENNReal.ofReal_mul (sqrt_nonneg _)]
  refine mul_le_mul_right ?_ _
  exact le_iSup_of_le μ (le_iSup_of_le hμp (le_iSup_of_le G (le_iSup_of_le hGF
    (le_iSup_of_le hsep' le_rfl))))

/-- **The combinatorial dimension is bounded by the entropy integral** ([van Handel],
Corollary 7.49, from the lower bound of Lemma 7.40). -/
theorem lintegral_sqrt_dim_le (hm : ∀ f ∈ F, Measurable f) {d : ℝ → ℕ}
    (hd : ∀ δ, 0 < δ → ∃ I : Finset X, Shatters F δ I ∧ d δ ≤ #I) :
    ∫⁻ ε in Set.Ioi (0 : ℝ), ENNReal.ofReal (√(d ε)) ≤
      14 * ∫⁻ ε in Set.Ioi (0 : ℝ), packingEntropy F ε := by
  set C := √(8 / log 2) with hC
  have hlog2 : (0.69 : ℝ) < log 2 := lt_trans (by norm_num) log_two_gt_d9
  have hpt : ∀ᵐ ε ∂volume.restrict (Set.Ioi (0 : ℝ)),
      ENNReal.ofReal (√(d (4 * ε))) ≤ ENNReal.ofReal C * packingEntropy F ε := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ε hε
    obtain ⟨J, hJ, hdJ⟩ := hd (4 * ε) (mul_pos four_pos hε)
    exact ofReal_sqrt_le_packingEntropy hm hε hJ hdJ
  have h := lintegral_mono_ae hpt
  rw [setLIntegral_Ioi_comp_mul (fun t => ENNReal.ofReal (√(d t))) four_pos,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  have h4 : ENNReal.ofReal 4 * ENNReal.ofReal (4 : ℝ)⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have h' := mul_le_mul_right h (ENNReal.ofReal 4)
  rw [← mul_assoc, ← mul_assoc, h4, one_mul, ← ENNReal.ofReal_mul (by norm_num)] at h'
  refine h'.trans (mul_le_mul_left ?_ _)
  have hC' : C ≤ 3.5 := by
    rw [hC, sqrt_le_left (by norm_num), div_le_iff₀ (by positivity)]
    linarith only [hlog2]
  refine (ENNReal.ofReal_le_ofReal (show 4 * C ≤ 14 by linarith only [hC'])).trans ?_
  norm_num

end FunctionClass

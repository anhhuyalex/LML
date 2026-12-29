/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Combinatorics.FatShatteringCovering
import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp
public import LeanMachineLearning.ForMathlib.Combinatorics.FatShattering
public import Mathlib.Probability.UniformOn
import Mathlib.Probability.Moments.Variance

/-!
# Covering numbers of classes bounded in `L^{β p}`

The bound `log #G ≤ 15 s p d log (2 (m + 1) / ε)` of `FatShatteringCovering.lean` needs functions
bounded by `1`. Rudelson and Vershynin replaced the uniform bound by a bound in `L^{β p}`, `β > 1`,
while the separation is in `L^p`. The proof here truncates the functions at the level
`M = a (4 a / ε) ^ (1 / (β - 1))`. This moves them by at most `ε / 4` in `L^p`, so they stay
separated, and a truncation shatters nothing new. The bound for functions bounded by `M` gives the
result, since `log (4 (m + 1) M / ε) ≤ β / (β - 1) log (4 (m + 1) a / ε)`.

## Main results

* `FunctionClass.log_card_le_of_separated_of_moment_le`: the bound for every `p ≥ 1` and `β > 1`.
* `FunctionClass.exists_card_eq_of_separated_of_moment_eq`: there is no such bound for `β = 1`.

## Implementation notes

The notes prove the case `p ≥ 2`, `β = 2` with a sample extraction principle for functions
bounded in `L^{2 p}`, which is `MeasureTheory.exists_sample_lp_separated`. The truncation makes it
unnecessary, and the scale at which the shattered sets are counted does not depend on `β`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Theorem 7.45,
  Remark 7.46, Example 7.44, Problems 7.15 and 7.16(e).
* M. Rudelson and R. Vershynin, *Combinatorics of random processes and sections of convex bodies*,
  Ann. of Math. 164 (2006).
-/

public section

open Finset MeasureTheory Real
open scoped ENNReal

namespace FunctionClass

variable {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} {G : Finset (X → ℝ)}
  {p q a ε β M : ℝ} {d : ℕ}

/-- The error of a truncation at the level `M` in `L^p`, from a bound in `L^q`, `q ≥ p`. -/
private lemma lintegral_abs_sub_truncate_rpow_le (hp : 0 < p) (hpq : p ≤ q) (hM : 0 < M)
    (f : X → ℝ) :
    ∫⁻ x, ENNReal.ofReal (|f x - max (-M) (min M (f x))| ^ p) ∂μ ≤
      ENNReal.ofReal (M ^ (p - q)) * ∫⁻ x, ENNReal.ofReal (|f x| ^ q) ∂μ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_or_gt |f x| M with h | h
  · rw [TauCeti.max_neg_min_eq_self_of_abs_le h, sub_self, abs_zero, zero_rpow hp.ne']
    positivity
  have hf : 0 < |f x| := hM.trans h
  refine (rpow_le_rpow (abs_nonneg _) (abs_sub_max_neg_min_left_le_abs hM.le _) hp.le).trans ?_
  rw [show p = (p - q) + q by ring, rpow_add hf, sub_add_cancel]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos hM h.le (by linarith)) (by positivity)

private lemma eLpNorm_ofReal_eq (hp : 0 < p) {f : X → ℝ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal p) μ = (∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂μ) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]

private lemma ofReal_eq_rpow (hp : 0 < p) {c : ℝ} (hc : 0 ≤ c) :
    ENNReal.ofReal c = ENNReal.ofReal (c ^ p) ^ (1 / p) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← rpow_mul hc,
    mul_one_div_cancel hp.ne', rpow_one]

/-- Truncated functions stay separated, also in a larger exponent. -/
private lemma ofReal_rpow_le_lintegral_truncate [IsProbabilityMeasure μ] (hp : 1 ≤ p) (hpq : p ≤ q)
    (hε : 0 < ε) (hM : 0 < M) {f g : X → ℝ} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hfM : ∫⁻ x, ENNReal.ofReal (|f x - max (-M) (min M (f x))| ^ p) ∂μ ≤
      ENNReal.ofReal ((ε / 4) ^ p))
    (hgM : ∫⁻ x, ENNReal.ofReal (|g x - max (-M) (min M (g x))| ^ p) ∂μ ≤
      ENNReal.ofReal ((ε / 4) ^ p))
    (h : ENNReal.ofReal (ε ^ p) ≤ ∫⁻ x, ENNReal.ofReal (|f x - g x| ^ p) ∂μ) :
    ENNReal.ofReal ((ε / (2 * M)) ^ q) ≤ ∫⁻ x, ENNReal.ofReal
      (|M⁻¹ * max (-M) (min M (f x)) - M⁻¹ * max (-M) (min M (g x))| ^ q) ∂μ := by
  have hp0 : 0 < p := one_pos.trans_le hp
  have hq0 : 0 < q := hp0.trans_le hpq
  set T : (X → ℝ) → X → ℝ := fun f x => max (-M) (min M (f x)) with hT
  have hTm {f : X → ℝ} (hf : AEMeasurable f μ) : AEStronglyMeasurable (T f) μ :=
    (aemeasurable_const.max (aemeasurable_const.min hf)).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun x => M⁻¹ * T f x - M⁻¹ * T g x) μ :=
    ((hTm hf).const_mul _).sub ((hTm hg).const_mul _)
  by_contra! hlt
  have h1 : eLpNorm (fun x => M⁻¹ * T f x - M⁻¹ * T g x) (ENNReal.ofReal q) μ <
      ENNReal.ofReal (ε / (2 * M)) := by
    rw [eLpNorm_ofReal_eq hq0 hmeas, ofReal_eq_rpow hq0 (by positivity)]
    exact ENNReal.rpow_lt_rpow hlt (by positivity)
  have h2 : eLpNorm (T f - T g) (ENNReal.ofReal p) μ < ENNReal.ofReal (ε / 2) := by
    have e : T f - T g = M • fun x => M⁻¹ * T f x - M⁻¹ * T g x := by
      ext x
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
    have hε2 : ENNReal.ofReal (ε / 2) = ENNReal.ofReal M * ENNReal.ofReal (ε / (2 * M)) := by
      rw [← ENNReal.ofReal_mul hM.le]
      congr 1
      field_simp
    rw [e, eLpNorm_const_smul, Real.eNorm_eq_ofReal hM.le, hε2]
    refine ENNReal.mul_lt_mul_right (by simpa using hM) ENNReal.ofReal_ne_top ?_
    exact (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpq)).trans_lt h1
  have h4 {f : X → ℝ} (hf : AEMeasurable f μ) (hfM : ∫⁻ x, ENNReal.ofReal (|f x - T f x| ^ p) ∂μ ≤
      ENNReal.ofReal ((ε / 4) ^ p)) :
      eLpNorm (f - T f) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (ε / 4) := by
    rw [eLpNorm_ofReal_eq hp0 (hf.aestronglyMeasurable.sub (hTm hf)),
      ofReal_eq_rpow hp0 (by positivity)]
    exact ENNReal.rpow_le_rpow hfM (by positivity)
  have h5 : ENNReal.ofReal ε ≤ eLpNorm (f - g) (ENNReal.ofReal p) μ := by
    rw [eLpNorm_ofReal_eq hp0 (hf.sub hg).aestronglyMeasurable, ofReal_eq_rpow hp0 hε.le]
    exact ENNReal.rpow_le_rpow h (by positivity)
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  have e : f - g = (f - T f) + (T f - T g) - (g - T g) := by abel
  refine h5.not_gt ?_
  rw [e]
  refine (eLpNorm_sub_le hp1).trans_lt ?_
  refine (add_le_add (eLpNorm_add_le hp1) (h4 hg hgM)).trans_lt ?_
  have hsum : ENNReal.ofReal ε =
      ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 4) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [hsum]
  exact ENNReal.add_lt_add_right ENNReal.ofReal_ne_top
    (ENNReal.add_lt_add_of_le_of_lt ((h4 hf hfM).trans_lt ENNReal.ofReal_lt_top).ne (h4 hf hfM) h2)

/-- A class shatters whatever its truncation, scaled to values in `[-1, 1]`, shatters. -/
private lemma Shatters.of_image_truncate {F : Set (X → ℝ)} {I : Finset X} (hM : 0 < M)
    (hε : 0 < ε) (hI : Shatters
      ((fun (f : X → ℝ) x => M⁻¹ * max (-M) (min M (f x))) '' F) (M⁻¹ * ε) I) :
    Shatters F ε I := by
  refine Shatters.of_image_comp (φ := fun _ v => M⁻¹ * max (-M) (min M v)) (fun _ u v h => ?_) hI
  replace h := le_of_mul_le_mul_left (h.trans_eq (mul_sub _ _ _).symm) (inv_pos.2 hM)
  rcases le_total u v with huv | huv
  · refine h.trans ((le_abs_self _).trans ?_)
    rw [max_comm (-M), max_comm (-M), min_comm M, min_comm M]
    refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans_eq ?_)
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), abs_of_nonneg (sub_nonneg.2 huv)]
  have := max_le_max_left (-M) (min_le_min_left M huv)
  linarith

/-- The truncation at the level `a (4 a / ε) ^ (1 / (β - 1))` moves a function bounded by `a` in
`L^{β p}` by at most `ε / 4` in `L^p`. -/
private lemma lintegral_abs_sub_truncate_rpow_le_of_moment_le (hp : 0 < p) (hβ : 1 < β)
    (hε : 0 < ε) (ha : 0 < a) (hM : M = a * (4 * a / ε) ^ (1 / (β - 1))) {f : X → ℝ}
    (hb : ∫⁻ x, ENNReal.ofReal (|f x| ^ (β * p)) ∂μ ≤ ENNReal.ofReal (a ^ (β * p))) :
    ∫⁻ x, ENNReal.ofReal (|f x - max (-M) (min M (f x))| ^ p) ∂μ ≤
      ENNReal.ofReal ((ε / 4) ^ p) := by
  have hβ0 : β - 1 ≠ 0 := by linarith
  set s := (4 * a / ε) ^ (1 / (β - 1)) with hs
  have hs0 : 0 < s := by positivity
  have hM0 : 0 < M := by rw [hM]; positivity
  refine (lintegral_abs_sub_truncate_rpow_le (q := β * p) hp
    (le_mul_of_one_le_left hp.le hβ.le) hM0 f).trans ((mul_le_mul_right hb _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have e : s ^ (1 - β) = ε / (4 * a) := by
    have hexp : 1 / (β - 1) * (1 - β) = -1 := by
      field_simp
      ring
    rw [hs, ← rpow_mul (by positivity), hexp]
    simp only [rpow_neg_one, inv_div]
  rw [show p - β * p = (1 - β) * p by ring, rpow_mul hM0.le, rpow_mul ha.le,
    ← mul_rpow (by positivity) (by positivity)]
  congr 1
  rw [hM, mul_rpow ha.le hs0.le, e, mul_right_comm]
  rw [← rpow_add ha, sub_add_cancel, rpow_one]
  field_simp

/-- The logarithm for functions bounded by the level of the truncation. -/
private lemma log_div_truncate_le {m : ℕ} (hβ : 1 < β) (hε : 0 < ε) (ha : 0 < a)
    (hM : M = a * (4 * a / ε) ^ (1 / (β - 1))) :
    log (2 * (m + 1) / (ε / (2 * M))) ≤ β / (β - 1) * log (4 * (m + 1) * a / ε) := by
  have hβ0 : 0 < β - 1 := by linarith
  have e : 2 * (m + 1) / (ε / (2 * M)) = 4 * (m + 1) * a / ε * (4 * a / ε) ^ (1 / (β - 1)) := by
    rw [hM]
    field_simp
    ring
  have h8 : log (4 * a / ε) ≤ log (4 * (m + 1) * a / ε) := by
    refine log_le_log (by positivity) ?_
    gcongr
    linarith only [Nat.cast_nonneg (α := ℝ) m]
  rw [e, log_mul (by positivity) (by positivity), log_rpow (by positivity)]
  refine (add_le_add_right (mul_le_mul_of_nonneg_left h8 (by positivity)) _).trans_eq ?_
  field_simp
  ring

/-- **Covering numbers under an `L^{β p}` bound** ([van Handel], Theorem 7.45, Remark 7.46 and
Problems 7.15 and 7.16(e); Rudelson and Vershynin): let the functions of `G` be bounded by `a` in
`L^{β p}(μ)`, `p ≥ 1`, `β > 1`, and pairwise at least `ε ≤ 4 a` apart in `L^p(μ)`. Let
`2 ≤ s ≤ max(p, 2) ≤ s ^ m`, and let every set which `G` shatters at scale `ε / (34 (m + 1))` have
at most `d` points. Then `log #G ≤ 15 s max(p, 2) d β / (β - 1) log (4 (m + 1) a / ε)`. The main
case is `s = max(p, 2)`, `m = 1`; for `s = max(p, 2) ^ (1 / m)` the bound grows like
`p ^ (1 + 1 / m)`. -/
theorem log_card_le_of_separated_of_moment_le [IsProbabilityMeasure μ] {s : ℝ} {m : ℕ}
    (hp : 1 ≤ p) (hβ : 1 < β) (hs : 2 ≤ s) (hsp : s ≤ max p 2) (hps : max p 2 ≤ s ^ m)
    (hε : 0 < ε) (hεa : ε ≤ 4 * a) (hm : ∀ f ∈ G, AEMeasurable f μ)
    (hb : ∀ f ∈ G, ∫⁻ x, ENNReal.ofReal (|f x| ^ (β * p)) ∂μ ≤ ENNReal.ofReal (a ^ (β * p)))
    (hsep : ∀ f ∈ G, ∀ g ∈ G, f ≠ g →
      ENNReal.ofReal (ε ^ p) ≤ ∫⁻ x, ENNReal.ofReal (|f x - g x| ^ p) ∂μ)
    (hd : ∀ I : Finset X, Shatters (G : Set (X → ℝ)) (ε / (34 * (m + 1))) I → #I ≤ d) :
    log #G ≤ 15 * s * max p 2 * d * (β / (β - 1) * log (4 * (m + 1) * a / ε)) := by
  classical
  have ha : 0 < a := by linarith
  have hp0 : 0 < p := by linarith
  have hβ0 : 0 < β - 1 := by linarith
  have h4 : 1 ≤ 4 * a / ε := (one_le_div hε).2 hεa
  set M := a * (4 * a / ε) ^ (1 / (β - 1)) with hM'
  have hM : 0 < M := by positivity
  have haM : a ≤ M := le_mul_of_one_le_right ha.le (one_le_rpow h4 (by positivity))
  have herr (f) (hf : f ∈ G) :=
    lintegral_abs_sub_truncate_rpow_le_of_moment_le hp0 hβ hε ha hM' (hb f hf)
  set S : (X → ℝ) → X → ℝ := fun f x => M⁻¹ * max (-M) (min M (f x)) with hS
  have hsep' (f) (hf : f ∈ G) (g) (hg : g ∈ G) (hne : f ≠ g) :=
    ofReal_rpow_le_lintegral_truncate hp (le_max_left p 2) hε hM (hm f hf) (hm g hg) (herr f hf)
      (herr g hg) (hsep f hf g hg hne)
  have hinj : Set.InjOn S G := fun f hf g hg hfg => by
    by_contra hne
    refine (hsep' f hf g hg hne).not_gt ?_
    have e (x : X) : S f x - S g x = 0 := by rw [hfg, sub_self]
    simp only [hS] at e
    simp only [e, abs_zero, zero_rpow (show max p 2 ≠ 0 by positivity), ENNReal.ofReal_zero,
      lintegral_zero]
    simpa using rpow_pos_of_pos (show 0 < ε / (2 * M) by positivity) _
  have h := log_card_le_of_separated (G := G.image S) (μ := μ) (d := d) hs hsp hps
    (show 0 < ε / (2 * M) by positivity) ?_ ?_ ?_ ?_ ?_
  · rw [card_image_of_injOn hinj] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact log_div_truncate_le hβ hε ha hM'
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · simp only [mem_image]
    rintro _ ⟨f, hf, rfl⟩
    exact (aemeasurable_const.max (aemeasurable_const.min (hm f hf))).const_mul _
  · simp only [mem_image]
    rintro _ ⟨f, -, rfl⟩ x
    rw [hS, abs_mul, abs_of_pos (inv_pos.2 hM)]
    exact inv_mul_le_one_of_le₀ (abs_max_neg_min_left_le hM.le _) hM.le
  · simp only [mem_image]
    rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ hne
    exact hsep' f hf g hg fun h => hne (by rw [h])
  · intro I hI
    rw [coe_image, show ε / (2 * M) / (17 * (m + 1)) =
      M⁻¹ * (ε / (34 * (m + 1))) by field_simp; ring] at hI
    exact hd I (Shatters.of_image_truncate hM (by positivity) hI)

/-- Two distinct points are not shattered by the indicators of single points. -/
private lemma card_le_one_of_shatters_single [DecidableEq X] {S : Finset X} {I : Finset X}
    (hε : 0 < ε) (hI : Shatters ((fun x : X => Pi.single x (1 : ℝ)) '' S) ε I) : #I ≤ 1 := by
  refine card_le_one.2 fun x hx y hy => by_contra fun hxy => ?_
  obtain ⟨h, hh⟩ := shatters_iff.1 hI
  obtain ⟨_, ⟨u, -, rfl⟩, -, h1⟩ := hh ∅ (empty_subset I)
  obtain ⟨_, ⟨v, -, rfl⟩, h2, -⟩ := hh I Subset.rfl
  have key (z) (hz : z ∈ I) : u = z := by
    by_contra hne
    have h3 := h1 z hz (notMem_empty z)
    have h4 := h2 z hz
    have h5 : (0 : ℝ) ≤ Pi.single (M := fun _ => ℝ) v 1 z := by
      rw [Pi.single_apply]
      positivity
    simp only [Pi.single_apply, Ne.symm hne, ite_false] at h3
    linarith
  exact hxy ((key x hx).symm.trans (key y hy))

/-- **An `L^p` bound does not suffice** ([van Handel], Example 7.44, for the uniform distribution on
a finite set): the indicators of the `n` points of `X` have `∫ |f| ^ p = 1 / n` and mutual distances
`∫ |f - g| ^ p = 2 / n`, and they shatter no set of two points at any scale. So with `β = 1` the
theorem `log_card_le_of_separated_of_moment_le` fails with any constants: `a / ε ≤ 1` and `d = 1`,
but `#G = n` is arbitrary. -/
theorem exists_card_eq_of_separated_of_moment_eq [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (hp : 0 < p) :
    ∃ G : Finset (X → ℝ), #G = Fintype.card X ∧
      (∀ f ∈ G, ∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂(ProbabilityTheory.uniformOn Set.univ) =
        (Fintype.card X : ℝ≥0∞)⁻¹) ∧
      (∀ f ∈ G, ∀ g ∈ G, f ≠ g →
        ∫⁻ x, ENNReal.ofReal (|f x - g x| ^ p) ∂(ProbabilityTheory.uniformOn Set.univ) =
          2 * (Fintype.card X : ℝ≥0∞)⁻¹) ∧
      ∀ δ, 0 < δ → ∀ I : Finset X, Shatters (G : Set (X → ℝ)) δ I → #I ≤ 1 := by
  classical
  have hint (φ : X → ℝ≥0∞) : ∫⁻ x, φ x ∂(ProbabilityTheory.uniformOn Set.univ) =
      (∑ x, φ x) * (Fintype.card X : ℝ≥0∞)⁻¹ := by
    simp only [lintegral_fintype, ProbabilityTheory.uniformOn_univ, Measure.count_singleton,
      one_div, sum_mul]
  have hinj : Function.Injective fun x : X => Pi.single (M := fun _ => ℝ) x 1 := fun x y h => by
    by_contra hne
    simpa [Pi.single_apply, hne] using congrFun h x
  refine ⟨univ.image fun x => Pi.single x 1, ?_, ?_, ?_, fun δ hδ I hI => ?_⟩
  · rw [card_image_of_injective _ hinj, card_univ]
  · simp only [mem_image, mem_univ, true_and]
    rintro _ ⟨u, rfl⟩
    have h (x : X) : ENNReal.ofReal (|Pi.single (M := fun _ => ℝ) u 1 x| ^ p) =
        if x = u then 1 else 0 := by
      by_cases hx : x = u <;> simp [hx, zero_rpow hp.ne']
    simp only [hint, h, sum_ite_eq', mem_univ, ite_true, one_mul]
  · simp only [mem_image, mem_univ, true_and]
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ hne
    have huv : u ≠ v := fun h => hne (by rw [h])
    have h (x : X) : ENNReal.ofReal (|Pi.single (M := fun _ => ℝ) u 1 x -
        Pi.single (M := fun _ => ℝ) v 1 x| ^ p) =
          (if x = u then 1 else 0) + if x = v then 1 else 0 := by
      by_cases hx : x = u
      · subst hx
        simp [huv]
      by_cases hy : x = v <;> simp [hx, hy, huv.symm, zero_rpow hp.ne']
    simp only [hint, h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, one_add_one_eq_two]
  rw [coe_image] at hI
  exact card_le_one_of_shatters_single hδ hI

end FunctionClass

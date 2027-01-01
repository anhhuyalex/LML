/-
Copyright (c) 2027 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/

module

public import Mathlib.Analysis.Complex.JensenFormula
public import TauCeti.Analysis.Complex.Annulus.ThreeCircles

/-!
# Two inequalities for bounded holomorphic functions on a disk

* `Complex.norm_le_sqrt_of_norm_le_on_small_disk`: if `‖g‖ ≤ 1` on the disk of radius `R` and
  `‖g‖ ≤ m` on the disk of radius `R / 8`, then `‖g‖ ≤ √m` on the disk of radius `R / 4`. This is a
  case of Hadamard's three-circle theorem, which Tau Ceti proves.
* `Complex.exists_forall_norm_le_of_norm_prod_le`: if finitely many holomorphic functions are
  bounded by `1` and their product is bounded by `ε` on the circle of radius `R`, then one of them
  is at most `ε ^ (1 / (3 n))` on the whole disk of radius `R / 2`. The proof averages
  `log ‖gᵢ‖` over the circle and uses the Poisson–Jensen formula.
-/

@[expose] public section

open Metric Real Set Complex

namespace Complex

/-- A case of the three-circle theorem: smallness on the disk of radius `R / 8` gives smallness,
with
exponent `1 / 2`, on the disk of radius `R / 4`. -/
theorem norm_le_sqrt_of_norm_le_on_small_disk {g : ℂ → ℂ} {c z : ℂ} {R m : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (ball c R)) (h1 : ∀ w ∈ ball c R, ‖g w‖ ≤ 1) (hm : 0 < m)
    (hm1 : m ≤ 1) (hsmall : ∀ w ∈ closedBall c (R / 8), ‖g w‖ ≤ m) (hz : z ∈ closedBall c (R / 4)) :
    ‖g z‖ ≤ √m := by
  by_cases hin : z ∈ closedBall c (R / 8)
  · refine (hsmall z hin).trans ?_
    calc m = √m * √m := (mul_self_sqrt hm.le).symm
      _ ≤ √m * 1 := by gcongr; exact sqrt_le_one.2 hm1
      _ = √m := mul_one _
  rw [mem_closedBall, dist_eq_norm] at hz
  rw [mem_closedBall, dist_eq_norm, not_le] at hin
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hsub : closure (ball c (R / 2) \ closedBall c (R / 8)) ⊆ ball c R :=
    (closure_mono sdiff_subset).trans (closure_ball_subset_closedBall.trans
      (closedBall_subset_ball (by linarith)))
  have h := TauCeti.Complex.norm_le_rpow_mul_rpow_of_diffContOnCl_annulus (f := g) (z₀ := c)
    (z := z) (r₁ := R / 8) (r₃ := R / 2) (a := m) (b := 1) (by positivity)
    (hg.mono hsub).diffContOnCl
    (fun w hw => hsmall w (sphere_subset_closedBall hw))
    (fun w hw => h1 w (sphere_subset_closedBall.trans (closedBall_subset_ball (by linarith)) hw))
    hin.le (by linarith)
  rw [show R / 2 / (R / 8) = 4 by field_simp; norm_num, Real.one_rpow, mul_one] at h
  have hθ : Real.log (‖z - c‖ / (R / 8)) / Real.log 4 ≤ 1 / 2 := by
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [div_le_iff₀ hl4, h2]
    refine (Real.log_le_log (div_pos (lt_trans (by positivity) hin) (by positivity))
      ?_).trans_eq (by ring : Real.log 2 = 1 / 2 * (2 * Real.log 2))
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine h.trans ?_
  rw [sqrt_eq_rpow]
  exact rpow_le_rpow_of_exponent_ge hm hm1 (by linarith)

/-- Inside the disk, the canonical (Blaschke) factor of a point of the disk has norm at least
`1`. -/
private lemma one_le_norm_canonicalFactor {R : ℝ} {u z : ℂ} (hR : 0 < R) (hu : ‖u‖ ≤ R)
    (hz : ‖z‖ ≤ R) (hne : z ≠ u) : 1 ≤ ‖canonicalFactor R u z‖ := by
  have hden : 0 < ‖(R : ℂ) * (z - u)‖ := norm_pos_iff.2
    (mul_ne_zero (ofReal_ne_zero.2 hR.ne') (sub_ne_zero.2 hne))
  rw [canonicalFactor_apply, norm_div, one_le_div hden]
  have hu2 : normSq u ≤ R ^ 2 := by
    rw [normSq_eq_norm_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hu 2
  have hz2 : normSq z ≤ R ^ 2 := by
    rw [normSq_eq_norm_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hz 2
  -- `‖R² - ū z‖² - R² ‖z - u‖² = (R² - ‖u‖²) (R² - ‖z‖²)`.
  have key : normSq ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * z) - normSq ((R : ℂ) * (z - u))
      = (R ^ 2 - normSq u) * (R ^ 2 - normSq z) := by
    simp only [normSq_apply, sq, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, conj_re,
      conj_im]
    ring
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, ← normSq_eq_norm_sq,
    ← normSq_eq_norm_sq]
  nlinarith [mul_nonneg (sub_nonneg.2 hu2) (sub_nonneg.2 hz2)]

/-- **Poisson–Jensen inequality** for a function bounded by `1`: inside the half disk, `log ‖g
w‖` is
at most a third of the circle average of `log ‖g‖`. -/
theorem log_norm_le_circleAverage_log_norm_div_three {g : ℂ → ℂ} {c w : ℂ} {R : ℝ} (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (closedBall c R)) (h1 : ∀ z ∈ closedBall c R, ‖g z‖ ≤ 1)
    (hw : w ∈ closedBall c (R / 2)) (hgw : g w ≠ 0) :
    Real.log ‖g w‖ ≤ Real.circleAverage (fun z => Real.log ‖g z‖) c R / 3 := by
  have hw' : w ∈ ball c R := closedBall_subset_ball (by linarith) hw
  have hwc : w ∈ closedBall c R := ball_subset_closedBall hw'
  have han : AnalyticAt ℂ g w := hg w hwc
  have hor : meromorphicOrderAt g w = 0 := by
    rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.2 hgw]
    rfl
  have h := MeromorphicOn.log_norm_meromorphicTrailingCoeffAt hw' hor hg.meromorphicOn
  rw [han.meromorphicTrailingCoeffAt_of_ne_zero hgw] at h
  have hsum : 0 ≤ ∑ᶠ i, (MeromorphicOn.divisor g (ball c R) i : ℝ)
      * Real.log ‖Complex.canonicalFactor R (i - c) (w - c)‖ := by
    refine finsum_nonneg fun i => ?_
    have hD : 0 ≤ MeromorphicOn.divisor g (ball c R) i :=
      (MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hg.mono ball_subset_closedBall)) i
    by_cases hi : i ∈ ball c R
    swap
    · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hi]
    refine mul_nonneg (by exact_mod_cast hD) ?_
    by_cases hiw : i = w
    · simp [hiw, Complex.canonicalFactor]
    refine Real.log_nonneg (one_le_norm_canonicalFactor hR ?_ ?_ ?_)
    · rw [← dist_eq_norm]; exact (mem_ball.1 hi).le
    · rw [← dist_eq_norm]; exact (mem_ball.1 hw').le
    · exact fun h => hiw (sub_left_inj.1 h).symm
  have hint : CircleIntegrable (fun z => Real.log ‖g z‖) c R :=
    (hg.meromorphicOn.mono_set (by
      rw [abs_of_pos hR]; exact sphere_subset_closedBall)).circleIntegrable_log_norm
  have hP : ∀ z ∈ sphere c |R|, poissonKernel c w z * Real.log ‖g z‖ ≤ Real.log ‖g z‖ / 3 := by
    intro z hz
    rw [abs_of_pos hR] at hz
    have hlog : Real.log ‖g z‖ ≤ 0 :=
      Real.log_nonpos (norm_nonneg _) (h1 z (sphere_subset_closedBall hz))
    have hlow : 1 / 3 ≤ poissonKernel c w z := by
      rw [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply, herglotzRieszKernel_def]
      refine le_trans ?_ (le_re_herglotzRieszKernel hz hw')
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    nlinarith
  have hmono : Real.circleAverage (poissonKernel c w • fun z => Real.log ‖g z‖) c R
      ≤ Real.circleAverage ((3 : ℝ)⁻¹ • fun z => Real.log ‖g z‖) c R := by
    refine Real.circleAverage_mono ?_ (hint.const_smul) fun z hz => ?_
    · exact hint.continuousOn_smul (continuousOn_poissonKernel_sphere (by
        rw [abs_of_pos hR]
        exact fun h => (mem_sphere.1 h ▸ mem_ball.1 hw').false))
    · simpa [div_eq_inv_mul] using hP z hz
  rw [Real.circleAverage_smul, smul_eq_mul] at hmono
  rw [h]
  have := hmono.trans_eq (inv_mul_eq_div _ _)
  exact le_trans (sub_le_self _ hsum) this

/-- Functions which are not identically zero and whose product is at most `ε` on the circle have
logarithmic means adding up to at most `log ε`. -/
private theorem sum_circleAverage_log_norm_le {ι : Type*} [Fintype ι] {g : ι → ℂ → ℂ} {c : ℂ}
    {R ε : ℝ} (hR : 0 < R) (hg : ∀ i, AnalyticOnNhd ℂ (g i) (closedBall c R))
    (hzero : ∀ i, ∃ w ∈ closedBall c R, g i w ≠ 0) (hprod : ∀ z ∈ sphere c R, ‖∏ i, g i z‖ ≤ ε) :
    ∑ i, Real.circleAverage (fun z => Real.log ‖g i z‖) c R ≤ Real.log ε := by
  -- Off a discrete set of the circle no factor vanishes.
  have hint (i : ι) : CircleIntegrable (fun z => Real.log ‖g i z‖) c R :=
    ((hg i).meromorphicOn.mono_set (by
      rw [abs_of_pos hR]; exact sphere_subset_closedBall)).circleIntegrable_log_norm
  have hne : ∀ᶠ z in Filter.codiscreteWithin (sphere c |R|), ∀ i, g i z ≠ 0 := by
    rw [abs_of_pos hR]
    refine Filter.eventually_all.2 fun i => ?_
    obtain ⟨w, hw, hgw⟩ := hzero i
    refine Filter.codiscreteWithin_mono sphere_subset_closedBall ?_
    exact (hg i).preimage_zero_mem_codiscreteWithin hgw hw
      ⟨nonempty_closedBall.2 hR.le, (convex_closedBall _ _).isPreconnected⟩
  set F : ℂ → ℝ := fun z => ∑ i, Real.log ‖g i z‖ with hF
  have hFint : CircleIntegrable F c R := by
    have := CircleIntegrable.sum Finset.univ (f := fun i z => Real.log ‖g i z‖) (c := c) (R := R)
      fun i _ => hint i
    simpa only [hF, Finset.sum_fn] using this
  have hae : F =ᶠ[Filter.codiscreteWithin (sphere c |R|)] fun z => min (F z) (Real.log ε) := by
    filter_upwards [hne, Filter.self_mem_codiscreteWithin _] with z hz hzs
    rw [abs_of_pos hR] at hzs
    refine (min_eq_left ?_).symm
    have hn (i : ι) : ‖g i z‖ ≠ 0 := norm_ne_zero_iff.2 (hz i)
    rw [hF]
    dsimp only
    rw [← Real.log_prod fun i _ => hn i, ← norm_prod]
    exact Real.log_le_log (norm_pos_iff.2 (Finset.prod_ne_zero_iff.2 fun i _ => hz i))
      (hprod z hzs)
  have hmin : CircleIntegrable (fun z => min (F z) (Real.log ε)) c R :=
    hFint.congr_codiscreteWithin hae
  rw [← Real.circleAverage_fun_sum fun i _ => hint i]
  change Real.circleAverage F c R ≤ _
  rw [Real.circleAverage_congr_codiscreteWithin hae hR.ne']
  exact Real.circleAverage_mono_on_of_le_circle hmin fun z _ => min_le_right _ _

/-- If the product of `n` functions bounded by `1` is at most `ε` on the circle, then one of the
factors is at most `ε ^ (1 / (3 n))` on the whole disk of half the radius. -/
theorem exists_forall_norm_le_of_norm_prod_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {g : ι → ℂ → ℂ} {c : ℂ} {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hg : ∀ i, AnalyticOnNhd ℂ (g i) (closedBall c R))
    (h1 : ∀ i, ∀ z ∈ closedBall c R, ‖g i z‖ ≤ 1) (hprod : ∀ z ∈ sphere c R, ‖∏ i, g i z‖ ≤ ε) :
    ∃ i, ∀ w ∈ closedBall c (R / 2), ‖g i w‖ ≤ ε ^ (1 / (3 * Fintype.card ι : ℝ)) := by
  by_cases hzero : ∃ i, ∀ w ∈ closedBall c R, g i w = 0
  · obtain ⟨i, hi⟩ := hzero
    refine ⟨i, fun w hw => ?_⟩
    rw [hi w (closedBall_subset_closedBall (by linarith) hw), norm_zero]
    positivity
  push Not at hzero
  have hsum := sum_circleAverage_log_norm_le hR hg hzero hprod
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ,
      Real.circleAverage (fun z => Real.log ‖g i z‖) c R ≤ Real.log ε / Fintype.card ι := by
    refine Finset.exists_le_of_sum_le Finset.univ_nonempty (hsum.trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  refine ⟨i, fun w hw => ?_⟩
  rcases eq_or_ne (g i w) 0 with h0 | h0
  · rw [h0, norm_zero]; positivity
  have h := log_norm_le_circleAverage_log_norm_div_three hR (hg i) (h1 i) hw h0
  rw [← Real.log_le_log_iff (norm_pos_iff.2 h0) (by positivity), Real.log_rpow hε]
  refine h.trans ((div_le_div_of_nonneg_right hi (by norm_num)).trans_eq ?_)
  ring

end Complex

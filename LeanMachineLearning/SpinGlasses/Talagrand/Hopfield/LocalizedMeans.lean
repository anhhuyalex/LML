/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalizedCavity
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.OverlapSecondMoments
public import LeanMachineLearning.ForMathlib.MeasureTheory.Group.ConvolutionJensen

/-!
# Means for the localized and for the smoothed Gibbs measure

The smoothed Gibbs measure gives a mass of at most `K exp (-N / K)` to the complement of the ball of
the localization theorem, outside an event of probability at most `K exp (-N / K)`. So the means of
the overlaps for the Gibbs measure of the Hopfield model and for the localized Gibbs measure differ
by at most `K / N`.

## Main results

* `SpinGlasses.exists_const_abs_smoothedGibbs_prod_sub_localizedGibbs_prod_le`: functions of two
  replicas.
* `SpinGlasses.integral_clm_smoothedGibbs_eq`: means of linear functions of the smoothed field.
* `SpinGlasses.overlap_means_eq_smoothedGibbs`: the mean overlaps in terms of the smoothed measure.
* `SpinGlasses.exists_const_abs_overlap_means_sub_localizedGibbs_le`: the comparison of the mean
  overlaps.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume I, Theorem 4.2.2 and Section 4.5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace SpinGlasses

universe u v w

/-- The smoothed Hopfield Gibbs measure for the rows `pivotRow k₀ (e j)`. -/
scoped notation "hopfieldSmoothedRowGibbs[" ι ", " β ", " h ", " k₀ "; " e "]" =>
  hopfieldSmoothedGibbs β (fun _ : ι => h) (fun j : ι => pivotRow k₀ (e j))

section Moments

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The second moment of `6 + ‖z‖²` for the smoothed Gibbs measure is bounded. -/
private theorem integral_integral_sq_add_norm_sq_smoothedRowGibbs_le (k₀ : κ)
    (hN : 0 < Fintype.card ι) (hM : Fintype.card κ ≤ Fintype.card ι) {β : ℝ} (hβ : 1 ≤ β) (h : ℝ) :
    (∀ e : ι → κ → ℤˣ,
      MemLp (fun z => 6 + ‖z‖ ^ 2) 2 hopfieldSmoothedRowGibbs[ι, β, h, k₀; e]) ∧
    ∫ e, ∫ z, (6 + ‖z‖ ^ 2) ^ 2 ∂hopfieldSmoothedRowGibbs[ι, β, h, k₀; e] ∂signMatrixLaw[ι, κ] ≤
      10753 ^ 4 := by
  have : Nonempty κ := ⟨k₀⟩
  have hβ0 : 0 < β := one_pos.trans_le hβ
  have hgm : Measurable fun z : EuclideanSpace ℝ κ => ‖z‖ ^ 2 :=
    Continuous.measurable (by fun_prop)
  have hg (z : EuclideanSpace ℝ κ) : |‖z‖ ^ 2| ≤ 1 * (1 + ‖z‖ ^ 2) := by
    rw [abs_of_nonneg (sq_nonneg _)]
    linarith
  have hi (e : ι → κ → ℤˣ) (n : ℕ) := integrable_sub_pow_hopfieldSmoothedGibbs
    (fun j : ι => pivotRow k₀ (e j)) hβ0 hN (fun _ => h) hgm hg (-6) n
  have he (z : EuclideanSpace ℝ κ) (n : ℕ) : (‖z‖ ^ 2 - -6) ^ n = (6 + ‖z‖ ^ 2) ^ n := by ring
  simp only [he] at hi
  refine ⟨fun e => (memLp_two_iff_integrable_sq (hgm.const_add 6).aestronglyMeasurable).2 (hi e 2),
    ?_⟩
  obtain ⟨ζ, hpiv, hind, hlaw⟩ := exists_pivot_array (ι := ι) k₀
  have h1 := (integral_integral_sub_pow_hopfieldSmoothedGibbs_le k₀ hN hpiv hind hlaw hM hβ
    (fun _ => h) hgm hg (-6) (j := 1) hN).2
  simp only [he] at h1
  rw [integral_comp_pivot_rows_eq k₀ hpiv hind hlaw fun x => ∫ z, (6 + ‖z‖ ^ 2) ^ (4 * 1)
    ∂hopfieldSmoothedGibbs β (fun _ => h) x] at h1
  calc ∫ e, ∫ z, (6 + ‖z‖ ^ 2) ^ 2 ∂hopfieldSmoothedRowGibbs[ι, β, h, k₀; e] ∂signMatrixLaw[ι, κ]
      ≤ ∫ e, (1 + ∫ z, (6 + ‖z‖ ^ 2) ^ (4 * 1) ∂hopfieldSmoothedRowGibbs[ι, β, h, k₀; e])
          ∂signMatrixLaw[ι, κ] := by
        refine integral_mono .of_finite .of_finite fun e => ?_
        have h2 := integral_mono (hi e 2) ((integrable_const (1 : ℝ)).add (hi e (4 * 1)))
          fun z => by
            have h3 (t : ℝ) : t ^ 2 ≤ 1 + t ^ (4 * 1) := by
              rw [mul_one]
              nlinarith [sq_nonneg (t ^ 2 - 1), sq_nonneg t]
            exact h3 _
        rwa [integral_add' (integrable_const _) (hi e (4 * 1)), integral_const, probReal_univ,
          one_smul] at h2
    _ = 1 + ∫ e, ∫ z, (6 + ‖z‖ ^ 2) ^ (4 * 1) ∂hopfieldSmoothedRowGibbs[ι, β, h, k₀; e]
          ∂signMatrixLaw[ι, κ] := by
        rw [integral_add .of_finite .of_finite]
        simp
    _ ≤ 1 + (1536 * (1 + |(-6 : ℝ)|)) ^ (4 * 1) := by gcongr
    _ ≤ _ := by norm_num

/-- Second moments of functions of two replicas with quadratic growth. -/
private theorem integral_integral_sq_le_of_growth (k₀ : κ)
    (hN : 0 < Fintype.card ι) (hM : Fintype.card κ ≤ Fintype.card ι) {β : ℝ} (hβ : 1 ≤ β) (h : ℝ)
    {F : (ι → κ → ℤˣ) → EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ} (hFc : ∀ e, Continuous (F e))
    (hF : ∀ e p, |F e p| ≤ 6 + (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2) :
    (∀ e, MemLp (F e) 2 ((hopfieldSmoothedRowGibbs[ι, β, h, k₀; e]).prod
      hopfieldSmoothedRowGibbs[ι, β, h, k₀; e])) ∧
    ∫ e, ∫ p, F e p ^ 2 ∂(hopfieldSmoothedRowGibbs[ι, β, h, k₀; e]).prod
      hopfieldSmoothedRowGibbs[ι, β, h, k₀; e] ∂signMatrixLaw[ι, κ] ≤ 10753 ^ 4 := by
  obtain ⟨h1, h2⟩ := integral_integral_sq_add_norm_sq_smoothedRowGibbs_le k₀ hN hM hβ h
  have a1 (e : ι → κ → ℤˣ) := (h1 e).comp_fst (ν := hopfieldSmoothedRowGibbs[ι, β, h, k₀; e])
  have a2 (e : ι → κ → ℤˣ) := (h1 e).comp_snd (μ := hopfieldSmoothedRowGibbs[ι, β, h, k₀; e])
  have hm (e : ι → κ → ℤˣ) : MemLp (F e) 2 ((hopfieldSmoothedRowGibbs[ι, β, h, k₀; e]).prod
      hopfieldSmoothedRowGibbs[ι, β, h, k₀; e]) := by
    refine ((a1 e).add (a2 e)).mono (hFc e).aestronglyMeasurable (.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    refine (hF e p).trans (le_trans ?_ (le_abs_self _))
    simp only [Pi.add_apply]
    linarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]
  refine ⟨hm, le_trans (integral_mono .of_finite .of_finite fun e => ?_) h2⟩
  have i1 := (a1 e).integrable_sq
  have i2 := (a2 e).integrable_sq
  have h3 := integral_mono (hm e).integrable_sq ((i1.add i2).div_const 2) fun p => ?_
  · refine h3.trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_div, integral_add i1 i2, integral_fun_fst (fun z => (6 + ‖z‖ ^ 2) ^ 2),
      integral_fun_snd (fun z => (6 + ‖z‖ ^ 2) ^ 2)]
    simp
  · have h4 := pow_le_pow_left₀ (abs_nonneg _) (hF e p) 2
    rw [sq_abs] at h4
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖p.1‖ ^ 2 - ‖p.2‖ ^ 2)]

end Moments

/-- Removing the positive part from above, for a function of two replicas that is integrable for
the smoothed Gibbs measure. -/
private theorem add_integral_smoothedGibbs_le_integral_max {ι : Type u} {κ : Type v} [Fintype ι]
    [Fintype κ] [DecidableEq κ] (k₀ : κ) {β h : ℝ}
    {f : (ι → κ → ℤˣ) → EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ}
    [∀ e : ι → κ → ℤˣ, IsProbabilityMeasure hopfieldSmoothedRowGibbs[ι, β, h, k₀; e]]
    (i1 : ∀ e, Integrable (f e)
      ((hopfieldSmoothedRowGibbs[ι, β, h, k₀; e]).prod hopfieldSmoothedRowGibbs[ι, β, h, k₀; e]))
    (i2 : ∀ e, Integrable (fun p => max (5 + f e p) 0)
      ((hopfieldSmoothedRowGibbs[ι, β, h, k₀; e]).prod hopfieldSmoothedRowGibbs[ι, β, h, k₀; e])) :
    5 + ∫ e, ∫ p, f e p
        ∂(hopfieldSmoothedRowGibbs[ι, β, h, k₀; e]).prod hopfieldSmoothedRowGibbs[ι, β, h, k₀; e]
        ∂signMatrixLaw[ι, κ] ≤ ∫ e, ∫ p, max (5 + f e p) 0
        ∂(hopfieldSmoothedRowGibbs[ι, β, h, k₀; e]).prod hopfieldSmoothedRowGibbs[ι, β, h, k₀; e]
        ∂signMatrixLaw[ι, κ] := by
  have hc5 (G : (ι → κ → ℤˣ) → ℝ) : 5 + ∫ e, G e ∂signMatrixLaw[ι, κ] =
      ∫ e, (5 + G e) ∂signMatrixLaw[ι, κ] := by
    rw [integral_add .of_finite .of_finite]
    simp
  rw [hc5]
  refine integral_mono .of_finite .of_finite fun e => ?_
  have h7 := integral_mono ((integrable_const (5 : ℝ)).add (i1 e)) (i2 e) fun p => le_max_left _ _
  rw [integral_add' (integrable_const _) (i1 e)] at h7
  simpa using h7

/-- Removing the positive part for the localized Gibbs measure, where `f ≥ -5`. -/
private theorem integral_localizedGibbs_max_eq {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (k₀ : κ) {L β h m : ℝ} (hL : 1 ≤ L) (hβ : 1 ≤ β) (hm : 0 < m) (hm1 : m ≤ 1)
    {f : (ι → κ → ℤˣ) → EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ}
    (hfc : ∀ e, Continuous (f e)) (hf : ∀ e p, |f e p| ≤ 1 + (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2) :
    ∫ e, ∫ p, max (5 + f e p) 0
        ∂(hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀; e].prod
          hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀; e])
        ∂signMatrixLaw[ι, κ] = 5 + ∫ e, ∫ p, f e p
        ∂(hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀; e].prod
          hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀; e])
        ∂signMatrixLaw[ι, κ] := by
  have hB : IsCompact hopfieldBall[L, β, m; k₀] := isCompact_closedBall _ _
  have hB0 : volume hopfieldBall[L, β, m; k₀] ≠ 0 :=
    (Metric.measure_closedBall_pos _ _ (by positivity)).ne'
  have hprob' (e : ι → κ → ℤˣ) : IsProbabilityMeasure
      hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀; e] :=
    isProbabilityMeasure_localizedGibbs hB hB0
  have hc5 (G : (ι → κ → ℤˣ) → ℝ) : 5 + ∫ e, G e ∂signMatrixLaw[ι, κ] =
      ∫ e, (5 + G e) ∂signMatrixLaw[ι, κ] := by
    rw [integral_add .of_finite .of_finite]
    simp
  rw [hc5]
  refine integral_congr_ae (.of_forall fun e => ?_)
  have i1 := integrable_localizedGibbs_prod (β := β) (a := β * Fintype.card ι) (h := h) hB hB0
    Finset.univ (fun j => pivotRow k₀ (e j)) (hfc e)
  have hmem := ae_mem_localizedGibbs (β := β) (a := β * Fintype.card ι) (h := h)
    (s := Finset.univ) (x := fun j => pivotRow k₀ (e j)) hB
  calc _ = ∫ p, (5 + f e p)
        ∂(hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀; e].prod
        hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀; e]) := by
        refine integral_congr_ae ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hmem,
          Measure.quasiMeasurePreserving_snd.ae hmem] with p h1 h2
        refine max_eq_left ?_
        have b1 := norm_le_two_of_mem_hopfieldBall hL hβ hm.le hm1 h1
        have b2 := norm_le_two_of_mem_hopfieldBall hL hβ hm.le hm1 h2
        have := (abs_le.1 (hf e p)).1
        nlinarith [norm_nonneg p.1, norm_nonneg p.2]
    _ = _ := by
        rw [integral_add (integrable_const _) i1]
        simp

/-- **Means for the smoothed and for the localized Gibbs measure.** Let `f` be a continuous function
of two replicas, which may depend on the rows, with `|f| ≤ 1 + (‖z¹‖² + ‖z²‖²) / 2`. In the region
of the localization theorem its means for the two measures differ by at most `K / N`, with a
constant that depends only on `L`, `β`, `h` and `m`. -/
theorem exists_const_abs_smoothedGibbs_prod_sub_localizedGibbs_prod_le :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ {L : ℝ}, 1 ≤ L → ∀ {β h m : ℝ}, 1 ≤ β → 0 < h → 0 < m →
      Real.tanh (β * m + h) = m → ∃ K : ℝ, 0 < K ∧
      ∀ {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ),
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ Fintype.card ι * m ^ 4 / (L₀ * L ^ 2 * β) →
      Fintype.card κ ≤ Fintype.card ι →
      ∀ f : (ι → EuclideanSpace ℝ κ) → EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ,
      (∀ x, Continuous (f x)) → (∀ x p, |f x p| ≤ 1 + (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2) →
      |∫ e, ∫ p, f (fun i => pivotRow k₀ (e i)) p
          ∂(hopfieldSmoothedRowGibbs[ι, β, h, k₀; e]).prod hopfieldSmoothedRowGibbs[ι, β, h, k₀; e]
          ∂signMatrixLaw[ι, κ] -
        ∫ e, ∫ p, f (fun i => pivotRow k₀ (e i)) p
          ∂(hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀; e].prod
            hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀; e])
          ∂signMatrixLaw[ι, κ]| ≤ K / Fintype.card ι := by
  obtain ⟨L₀, hL₀, H⟩ := exists_const_smoothedGibbs_prod_le_localizedGibbs_prod.{u, v, max u v}
  refine ⟨L₀, hL₀, fun {L} hL {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨D, hD, H⟩ := H hL hβ hh hm hroot
  refine ⟨D ^ 2 * 10753 ^ 2, by positivity, ?_⟩
  intro ι κ _ _ _ k₀ hN hM hMN f hfc hf
  have hNr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  have hm1 : m ≤ 1 := hroot ▸ (Real.tanh_lt_one _).le
  obtain ⟨ζ, hpiv, hind, hlaw⟩ := exists_pivot_array (ι := ι) k₀
  -- the bound from above
  have main (f : (ι → EuclideanSpace ℝ κ) → EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ)
      (hfc : ∀ x, Continuous (f x)) (hf : ∀ x p, |f x p| ≤ 1 + (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2) :
      ∫ e, ∫ p, f (fun i => pivotRow k₀ (e i)) p
          ∂(hopfieldSmoothedRowGibbs[ι, β, h, k₀; e]).prod hopfieldSmoothedRowGibbs[ι, β, h, k₀; e]
          ∂signMatrixLaw[ι, κ] ≤
        ∫ e, ∫ p, f (fun i => pivotRow k₀ (e i)) p
          ∂(hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀; e].prod
            hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀; e])
          ∂signMatrixLaw[ι, κ] + D ^ 2 * 10753 ^ 2 / Fintype.card ι := by
    have hF1 (x p) : |max (5 + f x p) 0| ≤ 6 + (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2 := by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [(abs_le.1 (hf x p)).2]) (by positivity)
    have hF0 (x) : Continuous fun p => max (5 + f x p) 0 :=
      (continuous_const.add (hfc x)).max continuous_const
    obtain ⟨hF2, hF3⟩ := integral_integral_sq_le_of_growth k₀ hN hMN hβ h
      (fun e => hF0 fun i => pivotRow k₀ (e i)) fun e p => hF1 _ p
    have hf2 := (integral_integral_sq_le_of_growth k₀ hN hMN hβ h
      (fun e => hfc fun i => pivotRow k₀ (e i))
      fun e p => (hf _ p).trans (by linarith)).1
    have hrow (ω) : patternRows[ζ, ω] = fun i => pivotRow k₀ fun k => ζ (i, k) ω := by
      ext i k
      by_cases hk : k = k₀ <;> simp [hk, hpiv]
    have ht := H k₀ hpiv hind hlaw hN hM (fun x p => max (5 + f x p) 0)
      (fun _ _ => le_max_right _ _) fun ω => by
        rw [hrow ω]
        exact hF2 fun i k => ζ (i, k) ω
    rw [integral_comp_pivot_rows_eq k₀ hpiv hind hlaw fun x => ∫ p, max (5 + f x p) 0
        ∂(hopfieldSmoothedGibbs β (fun _ => h) x).prod (hopfieldSmoothedGibbs β (fun _ => h) x),
      integral_comp_pivot_rows_eq k₀ hpiv hind hlaw fun x => ∫ p, max (5 + f x p) 0 ^ 2
        ∂(hopfieldSmoothedGibbs β (fun _ => h) x).prod (hopfieldSmoothedGibbs β (fun _ => h) x)]
      at ht
    have h5 := ht.trans (add_le_add_right (mul_exp_mul_sqrt_le (one_pos.trans_le hD) hNr hF3) _)
    have h6 := add_integral_smoothedGibbs_le_integral_max k₀
      (fun e => (hf2 e).integrable one_le_two) fun e => (hF2 e).integrable one_le_two
    have h7 := integral_localizedGibbs_max_eq k₀ hL hβ hm hm1
      (f := fun e => f fun i => pivotRow k₀ (e i)) (h := h) (fun e => hfc _) fun e p => hf _ p
    linarith
  have h2 := main (fun x p => -f x p) (fun x => (hfc x).neg) fun x p =>
    (abs_neg _).trans_le (hf x p)
  simp only [integral_neg] at h2
  exact abs_le.2 ⟨by linarith, by linarith [main f hfc hf]⟩

section Spins

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **The noise does not move the means of linear functions.** The mean of a linear function of `z`
for the smoothed Gibbs measure is its mean for the magnetization under the Gibbs measure. -/
theorem integral_clm_smoothedGibbs_eq [Nonempty κ] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (T : EuclideanSpace ℝ κ →L[ℝ] F) (η : ι → κ → ℤˣ) {β : ℝ}
    (hβ : 0 < β) (hN : 0 < Fintype.card ι) (h : ι → ℝ) :
    ∫ z, T z ∂hopfieldSmoothedGibbs β h
        (fun i => (WithLp.toLp 2 fun k => ((η i k : ℤ) : ℝ) : EuclideanSpace ℝ κ)) =
      ∫ σ, T (hopfieldMagnetization η σ) ∂hopfieldGibbs[β, h, η] := by
  have hid : Integrable (fun z : EuclideanSpace ℝ κ => z) (hopfieldSmoothedGibbs β h
      (fun i => (WithLp.toLp 2 fun k => ((η i k : ℤ) : ℝ) : EuclideanSpace ℝ κ))) := by
    refine (integrable_norm_iff (by fun_prop)).1 ?_
    refine integrable_hopfieldSmoothedGibbs_of_abs_le _ hβ hN h
      (continuous_norm.aestronglyMeasurable) (C := 1) 1 fun z => ?_
    rw [abs_norm, mul_one, one_mul]
    nlinarith [sq_nonneg (‖z‖ - 1), norm_nonneg z]
  have hT := T.integrable_comp hid
  rw [← integral_hopfieldMagnetizationGibbs_eq_spin β h η hN T.continuous.stronglyMeasurable]
  rw [hopfieldSmoothedGibbs_def] at hT ⊢
  have hg : Integrable (fun y : EuclideanSpace ℝ κ => y) ((stdGaussian (EuclideanSpace ℝ κ)).map
      fun g => (√(β * Fintype.card ι))⁻¹ • g) := by
    refine (integrable_map_measure (by fun_prop) (by fun_prop)).2 ?_
    exact (IsGaussian.integrable_id (μ := stdGaussian (EuclideanSpace ℝ κ))).smul
      (√(β * Fintype.card ι))⁻¹
  refine ((integral_conv_eq_integral_add (C := 0) (fun x => ?_) hT).2).trans (add_zero _)
  have h0 : ∫ y : EuclideanSpace ℝ κ, y ∂((stdGaussian (EuclideanSpace ℝ κ)).map
      fun g => (√(β * Fintype.card ι))⁻¹ • g) = 0 := by
    rw [integral_map (by fun_prop) (by fun_prop), integral_smul, integral_id_stdGaussian,
      smul_zero]
  simp only [map_add]
  rw [integral_add (integrable_const _) (T.integrable_comp hg), T.integral_comp_comm hg, h0]
  simp

/-- **The mean overlaps of a pattern matrix** in terms of the smoothed Gibbs measure: the
magnetizations, their overlap off the pattern `k₀`, the mean spin if the pattern `k₀` is one, and
the overlap of the spins. -/
theorem overlap_means_eq_smoothedGibbs [DecidableEq κ] (k₀ : κ) (η : ι → κ → ℤˣ)
    (hη : ∀ i, η i k₀ = 1) {β : ℝ} (hβ : 0 < β) (hN : 0 < Fintype.card ι) (h : ι → ℝ)
    {r : ι → EuclideanSpace ℝ κ} (hr : r = fun i => WithLp.toLp 2 fun k => ((η i k : ℤ) : ℝ)) :
    (∀ k, ∫ σ, hopfieldMagnetization η σ k ∂hopfieldGibbs[β, h, η] =
      ∫ p, p.1 k ∂(hopfieldSmoothedGibbs β h r).prod (hopfieldSmoothedGibbs β h r)) ∧
    ∫ x, ∑ k ∈ Finset.univ.filter (· ≠ k₀), hopfieldMagnetization η x.1 k *
        hopfieldMagnetization η x.2 k ∂(hopfieldGibbs[β, h, η].prod hopfieldGibbs[β, h, η]) =
      ∫ p, ⟪offPivotProj k₀ p.1, offPivotProj k₀ p.2⟫
        ∂(hopfieldSmoothedGibbs β h r).prod (hopfieldSmoothedGibbs β h r) ∧
    ∫ σ, hopfieldMagnetization η σ k₀ ∂hopfieldGibbs[β, h, η] =
      ∫ p, (Fintype.card ι : ℝ)⁻¹ * ∑ i, Real.tanh (β * ⟪r i, p.1⟫ + h i)
        ∂(hopfieldSmoothedGibbs β h r).prod (hopfieldSmoothedGibbs β h r) ∧
    ∫ x, (Fintype.card ι : ℝ)⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ)
        ∂(hopfieldGibbs[β, h, η].prod hopfieldGibbs[β, h, η]) =
      ∫ p, (Fintype.card ι : ℝ)⁻¹ * ∑ i, Real.tanh (β * ⟪r i, p.1⟫ + h i) *
          Real.tanh (β * ⟪r i, p.2⟫ + h i)
        ∂(hopfieldSmoothedGibbs β h r).prod (hopfieldSmoothedGibbs β h r) := by
  have : Nonempty κ := ⟨k₀⟩
  have hprob : IsProbabilityMeasure hopfieldGibbs[β, h, η] := isProbabilityMeasure_tilted .of_finite
  have hfst (f : EuclideanSpace ℝ κ → ℝ) :
      ∫ p, f p.1 ∂(hopfieldSmoothedGibbs β h r).prod (hopfieldSmoothedGibbs β h r) =
        ∫ z, f z ∂hopfieldSmoothedGibbs β h r := by simp [integral_fun_fst]
  have hrk (i k) : r i k = ((η i k : ℤ) : ℝ) := by rw [hr]
  have hS := (integral_spin_eq_and_integral_spin_mul_spin_eq η hβ hN h hrk).1
  refine ⟨fun k => ?_, ?_, ?_, ?_⟩
  · rw [hfst fun z => z k, hr]
    exact (integral_clm_smoothedGibbs_eq (EuclideanSpace.proj k) η hβ hN h).symm
  · have h1 := integral_clm_smoothedGibbs_eq (offPivotProj k₀).toContinuousLinearMap η hβ hN h
    simp only [LinearMap.coe_toContinuousLinearMap'] at h1
    simp only [← inner_offPivotProj_eq]
    have hT : Integrable (fun z => offPivotProj k₀ z) (hopfieldSmoothedGibbs β h r) := by
      refine (integrable_norm_iff
        (offPivotProj k₀).continuous_of_finiteDimensional.aestronglyMeasurable).1 ?_
      refine integrable_hopfieldSmoothedGibbs_of_abs_le _ hβ hN h
        (offPivotProj k₀).continuous_of_finiteDimensional.norm.aestronglyMeasurable (C := 1) 1
        fun z => ?_
      rw [abs_norm, mul_one, one_mul]
      nlinarith [sq_nonneg (‖z‖ - 1), norm_nonneg z, norm_offPivotProj_le k₀ z]
    have h2 := integral_prod_inner_eq_norm_integral_sq (𝕜 := ℝ) (μ := hopfieldGibbs[β, h, η])
      (X := fun σ => offPivotProj k₀ (hopfieldMagnetization η σ)) .of_finite
    rw [h2, ← h1, ← hr]
    exact (integral_prod_inner_eq_norm_integral_sq (𝕜 := ℝ) hT).symm
  · rw [hfst fun z => (Fintype.card ι : ℝ)⁻¹ * ∑ i, Real.tanh (β * ⟪r i, z⟫ + h i)]
    simp only [hopfieldMagnetization_apply, hη, Units.val_one, Int.cast_one, one_mul,
      integral_const_mul]
    rw [integral_finsetSum _ fun i _ => .of_finite, integral_finsetSum _ fun i _ => ?_]
    · simp only [hS]
    · exact .of_bound (Real.continuous_tanh.comp (by fun_prop)).aestronglyMeasurable 1
        (.of_forall fun _ => (Real.norm_eq_abs _).trans_le (Real.abs_tanh_lt_one _).le)
  · rw [integral_const_mul, integral_const_mul,
      integral_prod_overlap_eq_integral_smoothedGibbs η hβ hN h hrk]

end Spins

/-- The first three estimates of `exists_const_abs_overlap_means_sub_localizedGibbs_le`, from the
comparison of the two measures. -/
private theorem abs_magnetization_means_sub_localizedGibbs_le
    {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    {β h : ℝ} (hβ0 : 0 < β) (hN : 0 < Fintype.card ι) {B : Set (EuclideanSpace ℝ κ)}
    (hB : IsCompact B) (hB0 : volume B ≠ 0)
    {C : ℝ} (H : ∀ f : (ι → EuclideanSpace ℝ κ) → EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ,
      (∀ x, Continuous (f x)) → (∀ x p, |f x p| ≤ 1 + (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2) →
      |∫ e, ∫ p, f (fun i => pivotRow k₀ (e i)) p
          ∂(hopfieldSmoothedRowGibbs[ι, β, h, k₀; e]).prod hopfieldSmoothedRowGibbs[ι, β, h, k₀; e]
          ∂signMatrixLaw[ι, κ] -
        ∫ e, ∫ p, f (fun i => pivotRow k₀ (e i)) p
          ∂(hopfieldLocalizedGibbs[ι, β, h, B, k₀; e].prod hopfieldLocalizedGibbs[ι, β, h, B,
              k₀; e])
          ∂signMatrixLaw[ι, κ]| ≤ C) :
    |hopfieldMeanMagnetization[P, β, fun _ => h, ζ; k₀] - ∫ e, ∫ z, z k₀
          ∂hopfieldLocalizedGibbs[ι, β, h, B, k₀; e] ∂signMatrixLaw[ι, κ]| ≤
        C ∧
      |hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀] - ∫ e, ‖∫ z, offPivotProj k₀ z
          ∂hopfieldLocalizedGibbs[ι, β, h, B, k₀; e]‖ ^ 2
          ∂signMatrixLaw[ι, κ]| ≤ C ∧
      (∀ k ≠ k₀, |∫ e, ∫ z, z k ∂hopfieldLocalizedGibbs[ι, β, h, B, k₀; e]
          ∂signMatrixLaw[ι, κ]| ≤ C) := by
  have hprob (e : ι → κ → ℤˣ) : IsProbabilityMeasure
      hopfieldLocalizedGibbs[ι, β, h, B, k₀; e] :=
    isProbabilityMeasure_localizedGibbs hB hB0
  have hfst (e : ι → κ → ℤˣ) (f : EuclideanSpace ℝ κ → ℝ) :
      ∫ p, f p.1 ∂(hopfieldLocalizedGibbs[ι, β, h, B, k₀; e]).prod
        hopfieldLocalizedGibbs[ι, β, h, B, k₀; e] =
      ∫ z, f z ∂hopfieldLocalizedGibbs[ι, β, h, B, k₀; e] := by
    simp [integral_fun_fst]
  have hη (ω) := overlap_means_eq_smoothedGibbs k₀ (fun i k => ζ (i, k) ω) (hpiv · ω) hβ0 hN
    (fun _ => h) rfl
  have hlin (k : κ) (p : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ) :
      |p.1 k| ≤ 1 + (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2 := by
    have := PiLp.norm_apply_le p.1 k
    rw [Real.norm_eq_abs] at this
    nlinarith [sq_nonneg (‖p.1‖ - 1), sq_nonneg ‖p.2‖]
  have hmag (k : κ) : |hopfieldMeanMagnetization[P, β, fun _ => h, ζ; k] - ∫ e, ∫ z, z k
      ∂hopfieldLocalizedGibbs[ι, β, h, B, k₀; e] ∂signMatrixLaw[ι, κ]| ≤
        C := by
    have h1 := H (fun _ p => p.1 k) (fun _ => by fun_prop) fun _ p => hlin k p
    simp only [(hη _).1, hfst _ fun z => z k] at h1 ⊢
    rwa [integral_comp_pivot_rows_eq k₀ hpiv hind hlaw fun x => ∫ p, p.1 k
      ∂(hopfieldSmoothedGibbs β (fun _ => h) x).prod (hopfieldSmoothedGibbs β (fun _ => h) x)]
  refine ⟨hmag k₀, ?_, fun k hk => ?_⟩
  · have h1 := H (fun _ p => ⟪offPivotProj k₀ p.1, offPivotProj k₀ p.2⟫)
      (fun _ => by
        have := (offPivotProj k₀).continuous_of_finiteDimensional
        fun_prop) fun _ p => by
        have a1 := abs_real_inner_le_norm (offPivotProj k₀ p.1) (offPivotProj k₀ p.2)
        have a2 := mul_le_mul (norm_offPivotProj_le k₀ p.1) (norm_offPivotProj_le k₀ p.2)
          (norm_nonneg _) (norm_nonneg _)
        linarith [sq_nonneg (‖p.1‖ - ‖p.2‖)]
    have hT (e : ι → κ → ℤˣ) := integral_prod_inner_eq_norm_integral_sq (𝕜 := ℝ)
      ((memLp_localizedGibbs (β := β) (a := β * Fintype.card ι) (h := h) (s := Finset.univ)
        (x := fun j : ι => pivotRow k₀ (e j)) hB hB0
        (offPivotProj k₀).continuous_of_finiteDimensional 1).integrable le_rfl)
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hT
    simp only [hT] at h1
    simp only [(hη _).2.1]
    rwa [integral_comp_pivot_rows_eq k₀ hpiv hind hlaw fun x => ∫ p,
      ⟪offPivotProj k₀ p.1, offPivotProj k₀ p.2⟫
      ∂(hopfieldSmoothedGibbs β (fun _ => h) x).prod (hopfieldSmoothedGibbs β (fun _ => h) x)]
  · have h1 := hmag k
    rwa [hopfieldMeanMagnetization_eq_zero k₀ hN hpiv hind hlaw β (fun _ => h) hk, zero_sub,
      abs_neg] at h1

/-- An average of numbers in `[-1, 1]` satisfies the growth condition of the comparison. -/
private theorem abs_average_le_growth {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (hN : 0 < Fintype.card ι) (x : ι → ℝ) (hx : ∀ i, |x i| ≤ 1) (p : E × E) :
    |(Fintype.card ι : ℝ)⁻¹ * ∑ i, x i| ≤ 1 + (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2 := by
  have h1 : |∑ i, x i| ≤ Fintype.card ι := (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => hx i).trans_eq (by simp))
  rw [abs_mul, abs_of_nonneg (by positivity), inv_mul_eq_div]
  have h2 : |∑ i, x i| / Fintype.card ι ≤ 1 := (div_le_one (Nat.cast_pos.2 hN)).2 h1
  linarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]

/-- The last two estimates of `exists_const_abs_overlap_means_sub_localizedGibbs_le`, from the
comparison of the two measures. -/
private theorem abs_spin_means_sub_localizedGibbs_le
    {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    {β h : ℝ} (hβ0 : 0 < β) (hN : 0 < Fintype.card ι) {B : Set (EuclideanSpace ℝ κ)}
    (hB : IsCompact B) (hB0 : volume B ≠ 0)
    {C : ℝ} (H : ∀ f : (ι → EuclideanSpace ℝ κ) → EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ,
      (∀ x, Continuous (f x)) → (∀ x p, |f x p| ≤ 1 + (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2) →
      |∫ e, ∫ p, f (fun i => pivotRow k₀ (e i)) p
          ∂(hopfieldSmoothedRowGibbs[ι, β, h, k₀; e]).prod hopfieldSmoothedRowGibbs[ι, β, h, k₀; e]
          ∂signMatrixLaw[ι, κ] -
        ∫ e, ∫ p, f (fun i => pivotRow k₀ (e i)) p
          ∂(hopfieldLocalizedGibbs[ι, β, h, B, k₀; e].prod hopfieldLocalizedGibbs[ι, β, h, B,
              k₀; e])
          ∂signMatrixLaw[ι, κ]| ≤ C) :
    |hopfieldMeanMagnetization[P, β, fun _ => h, ζ; k₀] - (Fintype.card ι : ℝ)⁻¹ *
          ∑ i, ∫ e, ∫ z, Real.tanh (β * ⟪pivotRow k₀ (e i), z⟫ + h)
            ∂hopfieldLocalizedGibbs[ι, β, h, B, k₀; e]
            ∂signMatrixLaw[ι, κ]| ≤ C ∧
      |hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)] - (Fintype.card ι : ℝ)⁻¹ *
          ∑ i, ∫ e, (∫ z, Real.tanh (β * ⟪pivotRow k₀ (e i), z⟫ + h)
            ∂hopfieldLocalizedGibbs[ι, β, h, B, k₀; e]) ^ 2
            ∂signMatrixLaw[ι, κ]| ≤ C := by
  have hprob (e : ι → κ → ℤˣ) : IsProbabilityMeasure
      hopfieldLocalizedGibbs[ι, β, h, B, k₀; e] :=
    isProbabilityMeasure_localizedGibbs hB hB0
  have hfst (e : ι → κ → ℤˣ) (f : EuclideanSpace ℝ κ → ℝ) :
      ∫ p, f p.1 ∂(hopfieldLocalizedGibbs[ι, β, h, B, k₀; e]).prod
        hopfieldLocalizedGibbs[ι, β, h, B, k₀; e] =
      ∫ z, f z ∂hopfieldLocalizedGibbs[ι, β, h, B, k₀; e] := by
    simp [integral_fun_fst]
  have hη (ω) := overlap_means_eq_smoothedGibbs k₀ (fun i k => ζ (i, k) ω) (hpiv · ω) hβ0 hN
    (fun _ => h) rfl
  have htc (x : ι → EuclideanSpace ℝ κ) (i) : Continuous fun z => Real.tanh (β * ⟪x i, z⟫ + h) :=
    Real.continuous_tanh.comp (by fun_prop)
  have hti (e : ι → κ → ℤˣ) (i : ι) : Integrable
      (fun z => Real.tanh (β * ⟪pivotRow k₀ (e i), z⟫ + h))
      hopfieldLocalizedGibbs[ι, β, h, B, k₀; e] :=
    .of_bound (htc (fun i => pivotRow k₀ (e i)) i).aestronglyMeasurable 1
        (.of_forall fun _ => (Real.norm_eq_abs _).trans_le (Real.abs_tanh_lt_one _).le)
  refine ⟨?_, ?_⟩
  · have h1 := H (fun x p => (Fintype.card ι : ℝ)⁻¹ * ∑ i, Real.tanh (β * ⟪x i, p.1⟫ + h))
      (fun x => continuous_const.mul (continuous_finsetSum _ fun i _ =>
        (htc x i).comp continuous_fst)) fun x p =>
          abs_average_le_growth hN _
          (fun i => (Real.abs_tanh_lt_one _).le) p
    have h2 (e : ι → κ → ℤˣ) := (hfst e fun z => (Fintype.card ι : ℝ)⁻¹ *
      ∑ i, Real.tanh (β * ⟪pivotRow k₀ (e i), z⟫ + h)).trans ((integral_const_mul _ _).trans
        (congrArg _ (integral_finsetSum _ fun i _ => hti e i)))
    simp only [h2] at h1
    rw [integral_const_mul, integral_finsetSum _ fun i _ => .of_finite] at h1
    simp only [(hη _).2.2.1]
    rwa [integral_comp_pivot_rows_eq k₀ hpiv hind hlaw fun x => ∫ p,
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, Real.tanh (β * ⟪x i, p.1⟫ + h)
      ∂(hopfieldSmoothedGibbs β (fun _ => h) x).prod (hopfieldSmoothedGibbs β (fun _ => h) x)]
  · have h1 := H (fun x p => (Fintype.card ι : ℝ)⁻¹ * ∑ i, Real.tanh (β * ⟪x i, p.1⟫ + h) *
        Real.tanh (β * ⟪x i, p.2⟫ + h))
      (fun x => continuous_const.mul (continuous_finsetSum _ fun i _ =>
        ((htc x i).comp continuous_fst).mul ((htc x i).comp continuous_snd))) fun x p =>
          abs_average_le_growth hN _
          (fun i => (abs_mul _ _).trans_le ((mul_le_mul (Real.abs_tanh_lt_one _).le
            (Real.abs_tanh_lt_one _).le (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))) p
    have h2 (e : ι → κ → ℤˣ) := (integral_const_mul (Fintype.card ι : ℝ)⁻¹ _).trans
      (congrArg _ (integral_prod_sum_mul_eq_sum_sq_integral_of_integrable
        hopfieldLocalizedGibbs[ι, β, h, B, k₀; e] Finset.univ
        (fun i z => Real.tanh (β * ⟪pivotRow k₀ (e i), z⟫ + h)) fun i _ => hti e i))
    simp only [h2] at h1
    rw [integral_const_mul, integral_finsetSum _ fun i _ => .of_finite] at h1
    simp only [(hη _).2.2.2]
    rwa [integral_comp_pivot_rows_eq k₀ hpiv hind hlaw fun x => ∫ p,
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, Real.tanh (β * ⟪x i, p.1⟫ + h) *
        Real.tanh (β * ⟪x i, p.2⟫ + h)
      ∂(hopfieldSmoothedGibbs β (fun _ => h) x).prod (hopfieldSmoothedGibbs β (fun _ => h) x)]

/-- **The means of the overlaps for the Gibbs measure and for the localized Gibbs measure differ by
`K / N`.** The five estimates concern the magnetization along `k₀`, the overlap of the other
magnetizations, the magnetization along `k ≠ k₀` (which has mean zero for the Gibbs measure), the
mean spin and the overlap of the spins. The last two are averages over the sites of the means of
`tanh (β ⟪x i, z⟫ + h)` and of its square. -/
theorem exists_const_abs_overlap_means_sub_localizedGibbs_le :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ {L : ℝ}, 1 ≤ L → ∀ {β h m : ℝ}, 1 ≤ β → 0 < h → 0 < m →
      Real.tanh (β * m + h) = m → ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ Fintype.card ι * m ^ 4 / (L₀ * L ^ 2 * β) →
      Fintype.card κ ≤ Fintype.card ι →
      |hopfieldMeanMagnetization[P, β, fun _ => h, ζ; k₀] - ∫ e, ∫ z, z k₀
          ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀; e] ∂signMatrixLaw[ι, κ]| ≤
        K / Fintype.card ι ∧
      |hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀] - ∫ e, ‖∫ z, offPivotProj k₀ z
          ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀; e]‖ ^ 2
          ∂signMatrixLaw[ι, κ]| ≤ K / Fintype.card ι ∧
      (∀ k ≠ k₀, |∫ e, ∫ z, z k ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀; e]
          ∂signMatrixLaw[ι, κ]| ≤ K / Fintype.card ι) ∧
      |hopfieldMeanMagnetization[P, β, fun _ => h, ζ; k₀] - (Fintype.card ι : ℝ)⁻¹ *
          ∑ i, ∫ e, ∫ z, Real.tanh (β * ⟪pivotRow k₀ (e i), z⟫ + h)
            ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀; e]
            ∂signMatrixLaw[ι, κ]| ≤ K / Fintype.card ι ∧
      |hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)] - (Fintype.card ι : ℝ)⁻¹ *
          ∑ i, ∫ e, (∫ z, Real.tanh (β * ⟪pivotRow k₀ (e i), z⟫ + h)
            ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀; e]) ^ 2
            ∂signMatrixLaw[ι, κ]| ≤ K / Fintype.card ι := by
  obtain ⟨L₀, hL₀, H⟩ := exists_const_abs_smoothedGibbs_prod_sub_localizedGibbs_prod_le.{u, v}
  refine ⟨L₀, hL₀, fun {L} hL {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨K, hK, H⟩ := H hL hβ hh hm hroot
  refine ⟨K, hK, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hpiv hind hlaw hN hM hMN
  have hβ0 : 0 < β := one_pos.trans_le hβ
  have hB : IsCompact hopfieldBall[L, β, m; k₀] := isCompact_closedBall _ _
  have hB0 : volume hopfieldBall[L, β, m; k₀] ≠ 0 :=
    (Metric.measure_closedBall_pos _ _ (by positivity)).ne'
  obtain ⟨h1, h2, h3⟩ := abs_magnetization_means_sub_localizedGibbs_le k₀ hpiv hind hlaw hβ0 hN hB
    hB0 (H k₀ hN hM hMN)
  exact ⟨h1, h2, h3, abs_spin_means_sub_localizedGibbs_le k₀ hpiv hind hlaw hβ0 hN hB hB0
    (H k₀ hN hM hMN)⟩

end SpinGlasses

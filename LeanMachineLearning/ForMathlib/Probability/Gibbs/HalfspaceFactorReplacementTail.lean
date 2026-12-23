/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.TruncatedTailMean
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.HalfspaceFactorReplacement
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.HalfspaceMassLowerTail

/-!
# Replacing the factors of a partition function, for rows with a general law

Let `Z(w) = ∫ t, ∏ k, w (a t ⬝ᵥ x k) ∂ν`, where the rows `x k` are independent and
`1_[τ, ∞) ≤ w' ≤ w ≤ w' + ε ≤ 1 + ε`. This file bounds the change of the mean of `log (max b Z(w))`,
if `w` is replaced by `w'`. For Gaussian rows this is in `HalfspaceFactorReplacement.lean`, with a
negative moment of the mass of a random half-space. Here the rows have independent coordinates of
any laws with mean `0`, variance `1` and a bounded third absolute moment, and only a polynomial
bound of the lower tail of this mass is known.

Consider one factor. The other factors and `ν` give a probability measure `G`. Let `Y` be the mass
of the half-space for `G`. If `Y` is larger than `exp (-L)`, then the logarithm changes by at most
`ε exp L`, for every value of the row. Otherwise it changes by at most the smaller one of `log Y⁻¹`
and `log b⁻¹`. The mean of this number on the event `Y ≤ exp (-L)` is small, if the tail of
`log Y⁻¹` decays faster than the first power.

## Main results

* `Real.log_max_mul_sub_log_max_mul_le_indicator`: the pointwise bound for one factor.
* `ProbabilityTheory.integral_log_max_sub_log_max_le_of_tail_le`: one factor, from a tail bound.
* `ProbabilityTheory.exists_forall_integral_log_max_sub_log_max_le_of_moments`: one factor, for a
  row with independent coordinates.
* `ProbabilityTheory.exists_forall_integral_log_max_sub_log_max_prod_le_of_moments`: all factors.

## References

* D. Fu, Y. Sohn, *Parisi formula for Ising and spherical perceptrons*, 2026, Proposition 8.6, for
  the condition on the overlap with each configuration.
-/

public section

open MeasureTheory Set
open scoped Matrix

/-- **Two truncated logarithms with a common factor, if a lower bound of the smaller number is
known.** Let `0 ≤ u ≤ x ≤ y ≤ 1` and `y ≤ x + ε`, and let `V = -log (max b u)`. The logarithms of
`Z y` and `Z x`, truncated at `b`, differ by at most `ε exp L` if `V < L`, and by at most `V` in any
case. -/
theorem Real.log_max_mul_sub_log_max_mul_le_indicator {b Z u x y ε L : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hZ : 0 < Z) (hZ1 : Z ≤ 1) (hux : u ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (hε : 0 ≤ ε)
    (hyx : y ≤ x + ε) : Real.log (max b (Z * y)) - Real.log (max b (Z * x)) ≤
      ε * Real.exp L + if L ≤ -Real.log (max b u) then -Real.log (max b u) else 0 := by
  have hu0 : 0 < max b u := hb.trans_le (le_max_left _ _)
  have hux' : max b u ≤ max b x := max_le_max le_rfl hux
  split_ifs with h
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have h1 : max b u * max b (Z * y) ≤ max b (Z * x) := by
      have hy1 : max b (Z * y) ≤ 1 :=
        max_le hb1 ((mul_le_of_le_one_right hZ.le hy).trans hZ1)
      rcases le_total u b with hub | hub
      · rw [max_eq_left hub]
        exact (mul_le_of_le_one_right hb.le hy1).trans (le_max_left _ _)
      · rw [max_eq_right hub, mul_max_of_nonneg _ _ (hb.le.trans hub)]
        refine max_le_max (mul_le_of_le_one_left hb.le (hux.trans (hxy.trans hy))) ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_of_le_one_right (hb.le.trans hub) hy).trans hux) hZ.le
    have h2 := Real.log_le_log (mul_pos hu0 (hb.trans_le (le_max_left _ _))) h1
    rw [Real.log_mul hu0.ne' (hb.trans_le (le_max_left _ _)).ne'] at h2
    linarith
  · rw [add_zero]
    refine (Real.log_max_mul_sub_log_max_mul_le hb hZ hZ1 hxy one_pos le_rfl).trans ?_
    rw [Real.rpow_one, Real.rpow_neg_one, div_one]
    refine mul_le_mul (by linarith) ?_ (inv_nonneg.2 (hu0.le.trans hux')) hε
    rw [← neg_neg L, Real.exp_neg, inv_le_inv₀ (hu0.trans_le hux') (Real.exp_pos _)]
    exact ((Real.lt_log_iff_exp_lt hu0).1 (by linarith)).le.trans hux'

namespace ProbabilityTheory

variable {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω] {ν : Measure T}
  [IsProbabilityMeasure ν] {P : Measure Ω} [IsProbabilityMeasure P] {u : T → Ω → ℝ}
  {b ε τ C L A r : ℝ} {W : T → ℝ} {w w' : ℝ → ℝ}

/-- **The replacement of one factor, from the lower tail of the mass of a half-space.** Let
`1_[τ, ∞) ≤ w' ≤ w ≤ 1` and `w ≤ w' + ε`. Suppose that for every probability measure `G ≤ ν / b` the
mass `G {τ ≤ u}` is at most `exp (-l)` with a probability of at most `C l ^ (-r)`, for
`L ≤ l ≤ A`, where `r > 1`. If `w` is replaced by `w'` in a factor with an arbitrary weight `W`,
then the mean of the logarithm, truncated at `b`, changes by at most `ε exp L`, plus a term of order
`L ^ (1 - r)`, plus the product of `log b⁻¹` and `C A ^ (-r)`. -/
theorem integral_log_max_sub_log_max_le_of_tail_le (hum : Measurable fun z : T × Ω => u z.1 z.2)
    (hb : 0 < b) (hb1 : b ≤ 1) (hw : Measurable w) (hw' : Measurable w') (hw0 : ∀ x, 0 ≤ w' x)
    (hww : ∀ x, w' x ≤ w x) (hw1 : ∀ x, w x ≤ 1) (hwτ : ∀ x, τ ≤ x → w' x = 1) (hε : 0 ≤ ε)
    (hwε : ∀ x, w x ≤ w' x + ε) (hC : 0 ≤ C) (hL : 0 < L) (hLA : L ≤ A) (hr : 1 < r)
    (htail : ∀ G : Measure T, IsProbabilityMeasure G → (∀ S, G.real S ≤ ν.real S / b) →
      ∀ l ∈ Icc L A, P.real {ω | G.real {t | τ ≤ u t ω} ≤ Real.exp (-l)} ≤ C * l ^ (-r))
    (hW : Measurable W) (hW0 : ∀ t, 0 ≤ W t) (hW1 : ∀ t, W t ≤ 1) :
    ∫ ω, (Real.log (max b (∫ t, W t * w (u t ω) ∂ν)) -
        Real.log (max b (∫ t, W t * w' (u t ω) ∂ν))) ∂P ≤
      ε * Real.exp L +
        (C * (r / (r - 1) * L ^ (1 - r)) + -Real.log b * (C * A ^ (-r))) := by
  have hlog : 0 ≤ -Real.log b := neg_nonneg.2 (Real.log_nonpos hb.le hb1)
  have hr1 : 0 < r - 1 := sub_pos.2 hr
  have hA : 0 < A := hL.trans_le hLA
  refine integral_log_max_sub_log_max_le_of_forall_isProbabilityMeasure hb hW hW0 hW1 hw0 hww hw1
    (by positivity) fun G Z hG hZb hZ1 hG1 _ => ?_
  have hZ : 0 < Z := hb.trans_le hZb
  set V : Ω → ℝ := fun ω => -Real.log (max b (G.real {t | τ ≤ u t ω})) with hV
  have hVm : Measurable V :=
    (measurable_const.max (measurable_measureReal_setOf_le (G := G) hum τ)).log.neg
  have hVb (ω : Ω) : V ω ≤ -Real.log b := neg_le_neg (Real.log_le_log hb (le_max_left _ _))
  have hV0 (ω : Ω) : 0 ≤ V ω := neg_nonneg.2 (Real.log_nonpos (hb.le.trans (le_max_left _ _))
    (max_le hb1 measureReal_le_one))
  have hLm : MeasurableSet {ω | L ≤ V ω} := measurableSet_le measurable_const hVm
  have hVi : Integrable V P := .of_bound hVm.aestronglyMeasurable (-Real.log b)
    (.of_forall fun ω => by rw [Real.norm_of_nonneg (hV0 ω)]; exact hVb ω)
  have htV : ∀ l ∈ Icc L A, P.real {ω | l ≤ V ω} ≤ C * l ^ (-r) := fun l hl =>
    (measureReal_mono fun ω hω => (le_max_right b _).trans
      ((Real.log_le_iff_le_exp (hb.trans_le (le_max_left _ _))).1 (le_neg_of_le_neg hω))).trans
        (htail G hG (fun S => (hG1 S).trans
          (div_le_div_of_nonneg_left measureReal_nonneg hb hZb)) l hl)
  have ht := setIntegral_min_le_of_tail_le (P := P) hVm hC hlog hL hLA hr htV
  simp only [min_eq_right (hVb _)] at ht
  refine le_trans ?_ (add_le_add_right ht _)
  rw [← integral_indicator hLm]
  have hB := integral_comp_bounds (G := G) hum hw hw' hw0 hww hw1
  refine (integral_mono_of_nonneg (.of_forall fun ω => sub_nonneg.2 (Real.log_le_log
    (hb.trans_le (le_max_left _ _)) (max_le_max le_rfl (mul_le_mul_of_nonneg_left (hB ω).2.1
      hZ.le)))) ((integrable_const (ε * Real.exp L)).add (hVi.indicator hLm))
        (.of_forall fun ω => ?_)).trans_eq ?_
  · have hωm {S : Set ℝ} (hS : MeasurableSet S) : MeasurableSet {t | u t ω ∈ S} :=
      (hum.comp measurable_prodMk_right) hS
    refine Real.log_max_mul_sub_log_max_mul_le_indicator hb hb1 hZ hZ1 ?_ (hB ω).2.1 (hB ω).2.2.1
      hε ?_
    · rw [← integral_indicator_one
        (show MeasurableSet {t | τ ≤ u t ω} from hωm measurableSet_Ici)]
      refine integral_mono_of_nonneg
        (.of_forall fun t => indicator_nonneg (fun _ _ => zero_le_one) t)
        (.of_bound (hw'.comp (hum.comp measurable_prodMk_right)).aestronglyMeasurable 1
          (.of_forall fun t => ?_)) (.of_forall fun t => ?_)
      · rw [Real.norm_of_nonneg (hw0 _)]
        exact (hww _).trans (hw1 _)
      · exact indicator_apply_le' (fun ht => (hwτ _ ht).ge) fun _ => hw0 _
    · have h := integral_mono_of_nonneg (μ := G) (g := fun _ => ε)
        (.of_forall fun t => sub_nonneg.2 (hww (u t ω))) (integrable_const ε)
        (.of_forall fun t => sub_le_iff_le_add'.2 (hwε (u t ω)))
      rw [← (hB ω).2.2.2, integral_const, probReal_univ, one_smul] at h
      linarith
  · rw [integral_add' (integrable_const _) (hVi.indicator hLm), integral_const, probReal_univ,
      one_smul]

section LinearForms

/-- **The replacement of one factor, for a row with independent coordinates.** Consider the forms
`a t ⬝ᵥ x`, where the `a t` are unit vectors with entries of order `n ^ (-1/2)`, and the `n`
coordinates of `x` are independent with mean `0`, variance `1` and third absolute moments at most
`m`. Let the `ν`-mass of the `t'` with `c < a t ⬝ᵥ a t'` be at most `b exp (-δ n)`, where
`b ≥ exp (-κ n)`. For every `η > 0` there is an `ε > 0` such that, for all large `n`, the
replacement of a function `w` by a function `w'` with `1_[τ, ∞) ≤ w' ≤ w ≤ min 1 (w' + ε)` changes
the mean of the logarithm, truncated at `b`, by at most `η`. The laws of the coordinates may differ,
and the bounds for `ε` and `n` do not depend on them. -/
theorem exists_forall_integral_log_max_sub_log_max_le_of_moments {c δ η : ℝ} (τ R m κ : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ ε > 0, ∃ n₀ : ℕ, ∀ {T : Type*} [MeasurableSpace T] {ν : Measure T} [IsProbabilityMeasure ν]
      {ι : Type*} [Fintype ι] {a : T → ι → ℝ} {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
      {b : ℝ} {W : T → ℝ} {w w' : ℝ → ℝ}, n₀ ≤ Fintype.card ι → Measurable a →
      (∀ t, a t ⬝ᵥ a t = 1) → (∀ t i, |a t i| ≤ R / √(Fintype.card ι)) →
      (∀ i, Integrable (fun x => |x| ^ 3) (μ i)) → (∀ i, ∫ x, x ∂μ i = 0) →
      (∀ i, ∫ x, x ^ 2 ∂μ i = 1) → (∀ i, ∫ x, |x| ^ 3 ∂μ i ≤ m) →
      0 < b → b ≤ 1 → -Real.log b ≤ κ * Fintype.card ι →
      (∀ t, ν.real {t' | c < a t ⬝ᵥ a t'} ≤ b * Real.exp (-(δ * Fintype.card ι))) →
      Measurable w → Measurable w' → (∀ x, 0 ≤ w' x) → (∀ x, w' x ≤ w x) → (∀ x, w x ≤ 1) →
      (∀ x, τ ≤ x → w' x = 1) → (∀ x, w x ≤ w' x + ε) →
      Measurable W → (∀ t, 0 ≤ W t) → (∀ t, W t ≤ 1) →
      ∫ x, (Real.log (max b (∫ t, W t * w (a t ⬝ᵥ x) ∂ν)) -
        Real.log (max b (∫ t, W t * w' (a t ⬝ᵥ x) ∂ν))) ∂Measure.pi μ ≤ η := by
  obtain ⟨K, hK1, hK⟩ := exists_forall_measureReal_halfspace_le τ R m hc0 hc1 hδ
  have hK0 : 0 < K := one_pos.trans_le hK1
  have hη3 : 0 < η / 3 := by positivity
  have hpow : Filter.Tendsto (fun l : ℝ => l ^ (-(1 / 2) : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have h1 := hpow.const_mul (K * 3)
  have h2 := (hpow.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const hK0)).const_mul
    (κ * K ^ 2)
  rw [mul_zero] at h1 h2
  obtain ⟨L, hL1, hKL⟩ := ((h1.eventually_le_const hη3).and (Filter.eventually_ge_atTop K)).exists
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 ((h2.eventually_le_const hη3).and
    (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const hK0).eventually_ge_atTop L))
  have hL0 : 0 < L := hK0.trans_le hKL
  refine ⟨η / 3 * Real.exp (-L), by positivity, n₀, ?_⟩
  intro T _ ν _ ι _ a μ _ b W w w' hn ha ha1 hR hμ hμ1 hμ2 hμ3 hb hb1 hbκ hcov hw hw' hw0 hww hw1
    hwτ hwε hW hW0 hW1
  obtain ⟨hA1, hLA⟩ := hn₀ _ hn
  have hA0 : 0 < (Fintype.card ι : ℝ) / K := hL0.trans_le hLA
  have hum : Measurable fun z : T × (ι → ℝ) => a z.1 ⬝ᵥ z.2 :=
    (ha.comp measurable_fst).dotProduct measurable_snd
  have hcm : MeasurableSet {q : T × T | c < a q.1 ⬝ᵥ a q.2} :=
    measurableSet_lt measurable_const (hum.comp (measurable_fst.prodMk (ha.comp measurable_snd)))
  refine (integral_log_max_sub_log_max_le_of_tail_le (τ := τ) (C := K) (L := L)
    (A := Fintype.card ι / K) (r := 3 / 2) hum hb hb1 hw hw' hw0 hww hw1 hwτ (by positivity) hwε
    hK0.le hL0 hLA (by norm_num) (fun G _ hG l hl => ?_) hW hW0 hW1).trans ?_
  · refine hK ha ha1 hR hμ hμ1 hμ2 hμ3 (measureReal_prod_le_of_forall_measureReal_le hcm fun t =>
      (hG _).trans ((div_le_iff₀' hb).2 (hcov t))) l ⟨hKL.trans hl.1, hl.2⟩
  · have h3 : -Real.log b * (K * (Fintype.card ι / K : ℝ) ^ (-(3 / 2) : ℝ)) ≤ η / 3 := by
      refine (mul_le_mul_of_nonneg_right hbκ (by positivity)).trans (le_trans (le_of_eq ?_) hA1)
      rw [Function.comp_apply, show (-(1 / 2) : ℝ) = -(3 / 2) + 1 by norm_num,
        Real.rpow_add_one hA0.ne']
      field_simp
    have h4 : η / 3 * Real.exp (-L) * Real.exp L = η / 3 := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have h5 : K * (3 / 2 / (3 / 2 - 1) * L ^ (1 - 3 / 2 : ℝ)) ≤ η / 3 := by
      refine le_trans (le_of_eq ?_) hL1
      rw [show (1 - 3 / 2 : ℝ) = -(1 / 2) by norm_num]
      ring
    linarith

/-- **The replacement of all factors, for independent rows with independent coordinates.** This is
`exists_forall_integral_log_max_sub_log_max_le_of_moments` for a product over the rows `x j`. The
mean of the logarithm changes by at most `η` for every row. The entries of the rows may have
different laws. -/
theorem exists_forall_integral_log_max_sub_log_max_prod_le_of_moments {c δ η : ℝ} (τ R m κ : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ ε > 0, ∃ n₀ : ℕ, ∀ {T : Type*} [MeasurableSpace T] {ν : Measure T} [IsProbabilityMeasure ν]
      {ι : Type*} [Fintype ι] {J : Type*} [Fintype J] {a : T → ι → ℝ} {μ : J → ι → Measure ℝ}
      [∀ j i, IsProbabilityMeasure (μ j i)]
      {b : ℝ} {W : T → ℝ} {w w' : ℝ → ℝ}, n₀ ≤ Fintype.card ι → Measurable a →
      (∀ t, a t ⬝ᵥ a t = 1) → (∀ t i, |a t i| ≤ R / √(Fintype.card ι)) →
      (∀ j i, Integrable (fun x => |x| ^ 3) (μ j i)) → (∀ j i, ∫ x, x ∂μ j i = 0) →
      (∀ j i, ∫ x, x ^ 2 ∂μ j i = 1) → (∀ j i, ∫ x, |x| ^ 3 ∂μ j i ≤ m) →
      0 < b → b ≤ 1 → -Real.log b ≤ κ * Fintype.card ι →
      (∀ t, ν.real {t' | c < a t ⬝ᵥ a t'} ≤ b * Real.exp (-(δ * Fintype.card ι))) →
      Measurable w → Measurable w' → (∀ x, 0 ≤ w' x) → (∀ x, w' x ≤ w x) → (∀ x, w x ≤ 1) →
      (∀ x, τ ≤ x → w' x = 1) → (∀ x, w x ≤ w' x + ε) →
      Measurable W → (∀ t, 0 ≤ W t) → (∀ t, W t ≤ 1) →
      ∫ x, (Real.log (max b (∫ t, W t * ∏ j, w (a t ⬝ᵥ x j) ∂ν)) -
        Real.log (max b (∫ t, W t * ∏ j, w' (a t ⬝ᵥ x j) ∂ν)))
          ∂Measure.pi (fun j => Measure.pi (μ j)) ≤ Fintype.card J * η := by
  obtain ⟨ε, hε, n₀, h⟩ :=
    exists_forall_integral_log_max_sub_log_max_le_of_moments τ R m κ hc0 hc1 hδ hη
  refine ⟨ε, hε, n₀, ?_⟩
  intro T _ ν _ ι _ J _ a μ _ b W w w' hn ha ha1 hR hμ hμ1 hμ2 hμ3 hb hb1 hbκ hcov hw hw' hw0 hww
    hw1 hwτ hwε hW hW0 hW1
  have hum : Measurable fun z : T × (ι → ℝ) => a z.1 ⬝ᵥ z.2 :=
    (ha.comp measurable_fst).dotProduct measurable_snd
  refine (integral_log_max_sub_log_max_prod_le_sum (g := fun _ t y => w (a t ⬝ᵥ y))
    (g' := fun _ t y => w' (a t ⬝ᵥ y)) hb hb1 (fun _ => hw.comp hum)
    (fun _ _ _ => (hw0 _).trans (hww _)) (fun _ _ _ => hw1 _) (fun _ => hw'.comp hum)
    (fun _ _ _ => hw0 _) (fun _ _ _ => (hww _).trans (hw1 _)) (K := fun _ => η)
    (fun j _ hW hW0 hW1 => h hn ha ha1 hR (hμ j) (hμ1 j) (hμ2 j) (hμ3 j) hb hb1 hbκ hcov hw hw' hw0
      hww hw1 hwτ hwε hW hW0 hW1) hW hW0 hW1).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end LinearForms

end ProbabilityTheory

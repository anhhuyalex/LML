/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.InformationTheory.KullbackLeibler.Bernoulli
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Birgé's inequality

Suppose that a test between `N + 1` laws is correct with probability at least `a` under every law.
Then the laws cannot be close to each other: the mean of the divergences of `N` of them from the
last one is at least the binary divergence of `a` from `(1 - a) / N`. This is Birgé's inequality. It
follows from data processing for one event and the joint convexity of the binary divergence.

## Main results

* `TauCeti.klBin_le_klBin`: the binary divergence `klBin a b`, for `b ≤ a`, increases if `a`
  increases and `b` decreases.
* `InformationTheory.ofReal_klBin_le_sum_klDiv`: the binary divergence of two bounds for the means
  of the probabilities of events is at most the mean of the divergences.
* `InformationTheory.ofReal_klBin_le_inv_mul_sum_klDiv`: Birgé's inequality.
* `InformationTheory.ofReal_mul_log_le_inv_mul_sum_klDiv`: the mean of the divergences is at least
  `a * log (N + 1)`, if `a ≥ 2e / (2e + 1)`.

## References

* L. Birgé, *A new lower bound for multiple hypothesis testing*, IEEE Trans. Inform. Theory 51
  (2005), 1611–1615.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 4.21.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

open Set

/-- The binary divergence `klBin a b`, for `b ≤ a`, increases if `a` increases and `b`
decreases. -/
theorem klBin_le_klBin {a b a' b' : ℝ} (h : (a', b') ∈ Icc 0 1 ×ˢ Ioo 0 1 ∪ {(0, 0), (1, 1)})
    (hb : b' ≤ b) (hba : b ≤ a) (ha : a ≤ a') : klBin a b ≤ klBin a' b' := by
  rcases h with ⟨ha', hb'⟩ | h | h
  · have hba' := hba.trans ha
    have hb0 := hb'.1.trans_le hb
    -- Both sections of the convex function `klBin` vanish on the diagonal.
    have h0 : 0 ≤ klBin a' b' := klBin_nonneg ha' hb'
    have hdiag : (a', a') ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∪ {(0, 0), (1, 1)} := by
      rcases ha'.2.lt_or_eq with h | h
      · exact .inl ⟨ha', hb0.trans_le hba', h⟩
      · exact .inr (.inr (Prod.ext h h))
    have h1 := (convexOn_klBin_left b).le_max_of_mem_Icc ⟨hb0.le, hba'.trans ha'.2⟩ ha' ⟨hba, ha⟩
    have h2 : klBin a' b ≤ max (klBin a' b') (klBin a' a') :=
      (convexOn_klBin.comp_affineMap ((AffineMap.const ℝ ℝ a').prod
        (AffineMap.id ℝ ℝ))).le_max_of_mem_Icc (.inl ⟨ha', hb'⟩) hdiag ⟨hb, hba'⟩
    rw [klBin_self, max_eq_left h0] at h2
    rw [klBin_self] at h1
    exact h1.trans (max_le h0 h2)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    obtain rfl := ha.antisymm (hb.trans hba)
    obtain rfl := hba.antisymm hb
    exact le_rfl
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    obtain rfl := ha.antisymm (hb.trans hba)
    obtain rfl := hba.antisymm hb
    exact le_rfl

/-- For `a = 1 / (N + 1)` the binary divergence of `a` from `(1 - a) / N` vanishes. So the
inequality `a ≤ klBin a ((1 - a) / N)`, which is a part of Theorem 4.21 of Boucheron, Lugosi and
Massart, is false for this `a`. -/
theorem klBin_inv_natCast_add_one {N : ℕ} (hN : N ≠ 0) :
    klBin ((N : ℝ) + 1)⁻¹ ((1 - ((N : ℝ) + 1)⁻¹) / N) = 0 := by
  have h : (1 - ((N : ℝ) + 1)⁻¹) / N = ((N : ℝ) + 1)⁻¹ := by
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
    field_simp
    ring
  rw [h, klBin_self]

/-- The lower bound `a * log (N + 1)` for the binary divergence of `a` from `(1 - a) / N`, for
`2e / (2e + 1) ≤ a < 1`. -/
theorem mul_log_add_one_le_klBin {a : ℝ} (ha : 2 * Real.exp 1 / (2 * Real.exp 1 + 1) ≤ a)
    (ha1 : a < 1) {N : ℕ} (hN : N ≠ 0) :
    a * Real.log (N + 1) ≤ klBin a ((1 - a) / N) := by
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hN)
  have he := Real.exp_one_gt_two
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have h1a := sub_pos.2 ha1
  have hN0 : (0 : ℝ) < N := by linarith
  rw [div_le_iff₀ (by positivity)] at ha
  have h1 : 1 + Real.log 2 ≤ Real.log a - Real.log (1 - a) := by
    have h := Real.log_mul (Real.exp_ne_zero 1) two_ne_zero
    rw [Real.log_exp] at h
    rw [← h, ← Real.log_div ha0.ne' h1a.ne']
    refine Real.log_le_log (by positivity) ((le_div_iff₀ h1a).2 ?_)
    linarith
  -- The entropy term `(1 - a) * log (1 - a)` is at least `-1 / e`, which is at least `-a`.
  have h2 : -a ≤ (1 - a) * Real.log (1 - a) := by
    have h := Real.one_sub_inv_le_log_of_pos (mul_pos (Real.exp_pos 1) h1a)
    rw [Real.log_mul (Real.exp_ne_zero _) h1a.ne', Real.log_exp] at h
    have h' := mul_le_mul_of_nonneg_left h h1a.le
    have h3 : (1 - a) * (Real.exp 1 * (1 - a))⁻¹ = (Real.exp 1)⁻¹ := by
      field_simp
    have h4 : (Real.exp 1)⁻¹ ≤ a := by
      rw [inv_le_iff_one_le_mul₀ (Real.exp_pos 1)]
      nlinarith
    linarith
  have h3 : Real.log (N + 1) ≤ Real.log N + Real.log 2 := by
    rw [← Real.log_mul hN0.ne' two_ne_zero]
    exact Real.log_le_log (by positivity) (by linarith)
  have h4 : Real.log (1 - (1 - a) / N) ≤ 0 :=
    Real.log_nonpos (sub_nonneg.2 ((div_le_one hN0).2 (by linarith)))
      (sub_le_self 1 (by positivity))
  have h5 : (1 - a) / N < 1 := (div_lt_one hN0).2 (by linarith)
  rw [klBin_def, Real.log_div ha0.ne' (by positivity), Real.log_div h1a.ne' hN0.ne',
    Real.log_div h1a.ne' (sub_pos.2 h5).ne']
  nlinarith [mul_le_mul_of_nonneg_left h1 ha0.le, mul_le_mul_of_nonneg_left h3 ha0.le,
    mul_nonneg h1a.le (neg_nonneg.2 h4)]

end TauCeti

namespace InformationTheory

open Finset TauCeti

variable {ι Ω : Type*} [MeasurableSpace Ω] {P Q : ι → Measure Ω} [∀ i, IsProbabilityMeasure (P i)]
  [∀ i, IsProbabilityMeasure (Q i)]

/-- **The binary divergence of mean probabilities.** Let `A i` be events with
`∑ i, w i * Q i (A i) ≤ b ≤ a ≤ ∑ i, w i * P i (A i)`, for weights `w i` with the sum `1`. Then the
binary divergence of `a` from `b` is at most the weighted mean of the divergences of `P i` from
`Q i`. -/
theorem ofReal_klBin_le_sum_klDiv {s : Finset ι} {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) (A : ι → Set Ω) {a b : ℝ} (hb : ∑ i ∈ s, w i * (Q i).real (A i) ≤ b)
    (hba : b ≤ a) (ha : a ≤ ∑ i ∈ s, w i * (P i).real (A i)) :
    ENNReal.ofReal (klBin a b) ≤ ∑ i ∈ s, ENNReal.ofReal (w i) * klDiv (P i) (Q i) := by
  by_cases h : ∀ i ∈ s, w i ≠ 0 → klDiv (P i) (Q i) ≠ ∞
  swap
  · push Not at h
    obtain ⟨i, hi, hwi, htop⟩ := h
    have h0 : ENNReal.ofReal (w i) ≠ 0 :=
      (ENNReal.ofReal_pos.2 ((hw i hi).lt_of_ne' hwi)).ne'
    exact le_top.trans ((ENNReal.mul_top h0).symm.trans_le (htop ▸
      single_le_sum (f := fun i ↦ ENNReal.ofReal (w i) * klDiv (P i) (Q i))
        (fun _ _ ↦ zero_le) hi))
  -- The indices with weight `0` do not contribute.
  have hsum (f : ι → ℝ) : ∑ i ∈ s with w i ≠ 0, w i • f i = ∑ i ∈ s, w i * f i :=
    sum_filter_of_ne fun i _ hi ↦ left_ne_zero_of_mul hi
  have hmem : ∀ i ∈ s.filter (w · ≠ 0), ((P i).real (A i), (Q i).real (A i)) ∈
      Set.Icc (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ∪ {(0, 0), (1, 1)} := fun i hi ↦
    Measure.mem_klBin_domain_of_absolutelyContinuous
      (klDiv_ne_top_iff.1 (h i (mem_filter.1 hi).1 (mem_filter.1 hi).2)).1 _
  have hw0 : ∀ i ∈ s.filter (w · ≠ 0), 0 ≤ w i := fun i hi ↦ hw i (mem_filter.1 hi).1
  have hw1' : ∑ i ∈ s with w i ≠ 0, w i = 1 := (sum_filter_ne_zero s).trans hw1
  have hdom := convexOn_klBin.1.sum_mem hw0 hw1' hmem
  have hconv := convexOn_klBin.map_sum_le hw0 hw1' hmem
  have hpair : ∑ i ∈ s with w i ≠ 0, w i • ((P i).real (A i), (Q i).real (A i)) =
      (∑ i ∈ s, w i * (P i).real (A i), ∑ i ∈ s, w i * (Q i).real (A i)) :=
    Prod.ext (by rw [Prod.fst_sum]; exact hsum _) (by rw [Prod.snd_sum]; exact hsum _)
  rw [hpair] at hdom hconv
  rw [hsum fun i ↦ klBin ((P i).real (A i)) ((Q i).real (A i))] at hconv
  refine (ENNReal.ofReal_le_ofReal ((klBin_le_klBin hdom hb hba ha).trans hconv)).trans ?_
  refine (le_sum_of_subadditive _ ENNReal.ofReal_zero.le (fun _ _ ↦ ENNReal.ofReal_add_le) _
    _).trans (sum_le_sum fun i hi ↦ ?_)
  rw [ENNReal.ofReal_mul (hw i hi)]
  gcongr
  exact Measure.ofReal_klBin_le_klDiv (P i) (Q i) (A i)

variable [Fintype ι] {Q : Measure Ω} [IsProbabilityMeasure Q] {A : ι → Set Ω} {B : Set Ω} {a : ℝ}

/-- **Birgé's inequality** (Boucheron, Lugosi and Massart, Theorem 4.21). Let `B` and `A i` for the
`N` indices `i` be disjoint events, such that `B` has probability at least `a` under `Q`, and the
mean of the probabilities of `A i` under `P i` is at least `a`. If `a ≥ 1 / (N + 1)`, then the
binary divergence of `a` from `(1 - a) / N` is at most the mean of the divergences of `P i` from
`Q`. -/
theorem ofReal_klBin_le_inv_mul_sum_klDiv (hA : ∀ i, MeasurableSet (A i)) (hB : MeasurableSet B)
    (hAA : Pairwise fun i j ↦ Disjoint (A i) (A j)) (hAB : ∀ i, Disjoint (A i) B)
    (ha : a * Fintype.card ι ≤ ∑ i, (P i).real (A i)) (haB : a ≤ Q.real B)
    (hN : 1 ≤ a * (Fintype.card ι + 1)) :
    ENNReal.ofReal (klBin a ((1 - a) / Fintype.card ι)) ≤
      (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, klDiv (P i) Q := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h1 : a = 1 := (haB.trans measureReal_le_one).antisymm (by simpa using hN)
    simp [h1]
  have hN0 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hQ : ∑ i, Q.real (A i) ≤ 1 - a := by
    have h1 : Q.real (⋃ i, A i) + Q.real B ≤ 1 := by
      rw [← measureReal_union (Set.disjoint_iUnion_left.2 hAB) hB]
      exact measureReal_le_one
    rw [measureReal_iUnion_fintype hAA hA] at h1
    linarith
  have h := ofReal_klBin_le_sum_klDiv (P := P) (Q := fun _ ↦ Q) (s := univ)
    (w := fun _ ↦ (Fintype.card ι : ℝ)⁻¹) (a := a) (b := (1 - a) / Fintype.card ι)
    (fun _ _ ↦ by positivity) (by simp [hN0.ne']) A ?_ ?_ ?_
  · rwa [← mul_sum, ENNReal.ofReal_inv_of_pos hN0, ENNReal.ofReal_natCast] at h
  · rw [← mul_sum, div_eq_inv_mul]
    gcongr
  · rw [div_le_iff₀ hN0]
    linarith
  · rwa [← mul_sum, ← div_eq_inv_mul, le_div_iff₀ hN0]

/-- **Birgé's inequality in logarithmic form.** In the situation of
`ofReal_klBin_le_inv_mul_sum_klDiv`, if `a ≥ 2e / (2e + 1)`, then the mean of the divergences is at
least `a * log (N + 1)`. -/
theorem ofReal_mul_log_le_inv_mul_sum_klDiv [Nonempty ι] (hA : ∀ i, MeasurableSet (A i))
    (hB : MeasurableSet B) (hAA : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (hAB : ∀ i, Disjoint (A i) B) (ha : a * Fintype.card ι ≤ ∑ i, (P i).real (A i))
    (haB : a ≤ Q.real B) (hae : 2 * Real.exp 1 / (2 * Real.exp 1 + 1) ≤ a) :
    ENNReal.ofReal (a * Real.log (Fintype.card ι + 1)) ≤
      (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, klDiv (P i) Q := by
  have hN1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
  have he : 1 / 2 ≤ 2 * Real.exp 1 / (2 * Real.exp 1 + 1) := by
    rw [div_le_div_iff₀ two_pos (by positivity)]
    linarith [Real.exp_one_gt_two]
  -- The bound for every smaller value `c < 1` in place of `a`.
  have key (c : ℝ) (hc : 2 * Real.exp 1 / (2 * Real.exp 1 + 1) ≤ c) (hca : c ≤ a) (hc1 : c < 1) :
      ENNReal.ofReal (c * Real.log (Fintype.card ι + 1)) ≤
        (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, klDiv (P i) Q :=
    (ENNReal.ofReal_le_ofReal (mul_log_add_one_le_klBin hc hc1 Fintype.card_ne_zero)).trans
      (ofReal_klBin_le_inv_mul_sum_klDiv hA hB hAA hAB
        ((mul_le_mul_of_nonneg_right hca (Nat.cast_nonneg _)).trans ha) (hca.trans haB)
        (by nlinarith))
  rcases (haB.trans measureReal_le_one).lt_or_eq with ha1 | rfl
  · exact key a hae le_rfl ha1
  · have hκ : 2 * Real.exp 1 / (2 * Real.exp 1 + 1) < 1 :=
      (div_lt_one (by positivity)).2 (lt_add_one _)
    have hlim : Filter.Tendsto (fun c ↦ ENNReal.ofReal (c * Real.log (Fintype.card ι + 1)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (ENNReal.ofReal (1 * Real.log (Fintype.card ι + 1)))) :=
      ((ENNReal.continuous_ofReal.comp (continuous_mul_const _)).tendsto 1).mono_left
        nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hκ] with c hc
    exact key c hc.1.le hc.2.le hc.2

end InformationTheory

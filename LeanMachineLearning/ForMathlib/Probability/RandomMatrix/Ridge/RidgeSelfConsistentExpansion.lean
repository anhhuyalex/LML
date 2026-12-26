/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Asymptotics.ProdOneAdd
public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.Ridge.RidgeSelfConsistentLargeLoad

/-!
# Large width expansions of the variance equation of deep linear Bayesian networks

For a bounded spectrum `ξ ≥ 0` with `m₁ = ∫ ξ > 0` and `m₂ = ∫ ξ²`, every root `ν` of
`∫ ξ / (ξ + ν) = y` far from the spectrum, of either sign, satisfies
`y ν = m₁ - (m₂ / m₁) y + O(y²)`. This gives the large width expansion of the self-consistent
equation (13.2) of Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in
neural networks* (2024), Section 13.3, and Corollary 13.1.1: the thermal variance of the Bayesian
network and the corresponding term of the Gibbs estimator of the random feature model differ by
`O(w⁻²)`.

## Main results

* `exists_abs_mul_sub_le_of_integral_div_add_eq`: the expansion of `y ν`.
* `isBigO_sub_of_selfConsistentVariance`: (13.99) with its remainder.
* `isBigO_selfConsistentVariance_sub_gibbs`: Corollary 13.1.1.
* `pow_selfConsistentVariance_le_prod_scale`: at small prior scale every solution has
  `q ^ (L + 1) ≤ K ∏ τ`.
* `le_mul_of_neg_root_of_integral_div_sub`: with a thin upper spectral edge there is no solution.
-/

public section

open MeasureTheory Filter Set Asymptotics
open scoped Topology

section Pointwise

private lemma two_thirds_le_div_add {s ν B : ℝ} (hs : 0 ≤ s) (hsB : s ≤ B) (hB : 0 < B)
    (hν : 2 * B ≤ |ν|) : 2 / 3 ≤ ν / (s + ν) ∧ ν / (s + ν) ≤ 2 ∧ |(s + ν)⁻¹| ≤ 2 / |ν| := by
  have hν0 : 0 < |ν| := (mul_pos two_pos hB).trans_le hν
  have hhalf : |ν| / 2 ≤ |s + ν| := by
    have h := abs_sub_abs_le_abs_add ν s
    rw [abs_of_nonneg hs, add_comm ν] at h
    exact (by linarith : |ν| / 2 ≤ |ν| - s).trans h
  have hinv : |(s + ν)⁻¹| ≤ 2 / |ν| := by
    rw [abs_inv, ← inv_div]
    exact inv_anti₀ (half_pos hν0) hhalf
  refine ⟨?_, ?_, hinv⟩ <;> rcases le_abs.1 hν with h | h
  · rw [le_div_iff₀ (by linarith)]
    linarith
  · rw [le_div_iff_of_neg (by linarith)]
    linarith
  · rw [div_le_iff₀ (by linarith)]
    linarith
  · rw [div_le_iff_of_neg (by linarith)]
    linarith

end Pointwise

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → ℝ} {B : ℝ}

private lemma integrable_pow_of_le (hξ : 0 ≤ᵐ[μ] ξ) (hB : ∀ᵐ x ∂μ, ξ x ≤ B)
    (h1 : Integrable ξ μ) (k : ℕ) : Integrable (fun x => ξ x ^ (k + 1)) μ := by
  refine (h1.bdd_mul (c := B ^ k) (h1.aestronglyMeasurable.pow k) ?_).congr
    (.of_forall fun x => (pow_succ (ξ x) k).symm)
  filter_upwards [hξ, hB] with x hx hxB
  rw [Pi.pow_apply, Real.norm_of_nonneg (pow_nonneg hx k)]
  exact pow_le_pow_left₀ hx hxB k

private lemma abs_integral_pow_div_add_le (hξ : 0 ≤ᵐ[μ] ξ) (hB : ∀ᵐ x ∂μ, ξ x ≤ B)
    (h1 : Integrable ξ μ) (hB0 : 0 < B) {ν : ℝ} (hν : 2 * B ≤ |ν|) (k : ℕ) :
    Integrable (fun x => ξ x ^ (k + 1) / (ξ x + ν)) μ ∧
      |∫ x, ξ x ^ (k + 1) / (ξ x + ν) ∂μ| ≤ 2 / |ν| * ∫ x, ξ x ^ (k + 1) ∂μ := by
  have hk := integrable_pow_of_le hξ hB h1 k
  have hb : ∀ᵐ x ∂μ, ‖ξ x ^ (k + 1) / (ξ x + ν)‖ ≤ 2 / |ν| * ξ x ^ (k + 1) := by
    filter_upwards [hξ, hB] with x hx hxB
    rw [Real.norm_eq_abs, div_eq_mul_inv, abs_mul]
    rw [abs_of_nonneg (pow_nonneg hx _), mul_comm]
    exact mul_le_mul_of_nonneg_right (two_thirds_le_div_add hx hxB hB0 hν).2.2 (pow_nonneg hx _)
  have hm : AEStronglyMeasurable (fun x => ξ x ^ (k + 1) / (ξ x + ν)) μ :=
    (hk.aemeasurable.div (h1.aemeasurable.add_const ν)).aestronglyMeasurable
  refine ⟨(hk.const_mul _).mono' hm hb, ?_⟩
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hk.const_mul _) hb

private lemma abs_sub_le_of_root {m₁ m₂ m₃ D E ν y : ℝ} (hm : 0 < m₁) (hm₂ : 0 ≤ m₂)
    (hν : ν ≠ 0) (hg : y * ν = m₁ - D) (hDE : D = m₂ / ν - E / ν) (hlow : 2 / 3 * m₁ ≤ y * ν)
    (hD : |D| ≤ 2 / |ν| * m₂) (hE : |E| ≤ 2 / |ν| * m₃) :
    |y * ν - (m₁ - m₂ / m₁ * y)| ≤ (2 * m₃ + 2 * m₂ ^ 2 / m₁) * (3 / (2 * m₁)) ^ 2 * y ^ 2 := by
  have hν0 : 0 < |ν| := abs_pos.2 hν
  have hm₃ : 0 ≤ m₃ :=
    nonneg_of_mul_nonneg_right ((abs_nonneg E).trans hE) (div_pos two_pos hν0)
  have e : y * ν - (m₁ - m₂ / m₁ * y) = (E - m₂ / m₁ * D) / ν := by
    have hy : y = (m₁ - D) / ν := by rw [← hg, mul_div_cancel_right₀ _ hν]
    have hE' : E = m₂ - D * ν := by
      rw [hDE]
      field_simp
      ring
    rw [hg, hy, hE']
    field_simp
    ring
  have hinv : |ν|⁻¹ ≤ 3 / (2 * m₁) * |y| := by
    have h := hlow.trans (le_abs_self _)
    rw [abs_mul] at h
    rw [inv_le_iff_one_le_mul₀ hν0, div_mul_eq_mul_div, div_mul_eq_mul_div,
      one_le_div (mul_pos two_pos hm)]
    linarith
  have hK : 0 ≤ 2 * m₃ + 2 * m₂ ^ 2 / m₁ := by positivity
  have hnum : |E - m₂ / m₁ * D| ≤ (2 * m₃ + 2 * m₂ ^ 2 / m₁) * |ν|⁻¹ := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (div_nonneg hm₂ hm.le)]
    refine (add_le_add hE (mul_le_mul_of_nonneg_left hD (div_nonneg hm₂ hm.le))).trans_eq ?_
    ring
  rw [e, abs_div, div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_right hnum (inv_nonneg.2 (abs_nonneg _))).trans ?_
  rw [mul_assoc, ← sq, mul_assoc]
  rw [← sq_abs y, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.2 (abs_nonneg _)) hinv 2) hK

/-- **A root far from a bounded spectrum**: if `2B ≤ |ν|` and `∫ ξ / (ξ + ν) = y`, then
`y ν = m₁ - (m₂ / m₁) y + O(y²)`, uniformly and for either sign of `ν`. -/
theorem exists_abs_mul_sub_le_of_integral_div_add_eq (hξ : 0 ≤ᵐ[μ] ξ) (hB : ∀ᵐ x ∂μ, ξ x ≤ B)
    (h1 : Integrable ξ μ) (hm : 0 < ∫ x, ξ x ∂μ) :
    ∃ C, ∀ ν y : ℝ, 2 * B ≤ |ν| → ∫ x, ξ x / (ξ x + ν) ∂μ = y →
      y * ν ∈ Icc (2 / 3 * ∫ x, ξ x ∂μ) (2 * ∫ x, ξ x ∂μ) ∧
      |y * ν - (∫ x, ξ x ∂μ - (∫ x, ξ x ^ 2 ∂μ) / (∫ x, ξ x ∂μ) * y)| ≤ C * y ^ 2 := by
  have hB0 : 0 < B := by
    by_contra h
    refine hm.not_ge (integral_nonpos_of_ae ?_)
    filter_upwards [hB] with x hx using hx.trans (not_lt.1 h)
  set m₁ := ∫ x, ξ x ∂μ with hm₁
  set m₂ := ∫ x, ξ x ^ 2 ∂μ with hm₂
  set m₃ := ∫ x, ξ x ^ 3 ∂μ with hm₃
  refine ⟨(2 * m₃ + 2 * m₂ ^ 2 / m₁) * (3 / (2 * m₁)) ^ 2, fun ν y hν hy => ?_⟩
  have hν0 : 0 < |ν| := (mul_pos two_pos hB0).trans_le hν
  have hν' : ν ≠ 0 := abs_pos.1 hν0
  have hD := abs_integral_pow_div_add_le hξ hB h1 hB0 hν 1
  have hE := abs_integral_pow_div_add_le hξ hB h1 hB0 hν 2
  have hI : Integrable (fun x => ξ x / (ξ x + ν)) μ := by
    simpa using (abs_integral_pow_div_add_le hξ hB h1 hB0 hν 0).1
  set D := ∫ x, ξ x ^ 2 / (ξ x + ν) ∂μ with hDd
  set E := ∫ x, ξ x ^ 3 / (ξ x + ν) ∂μ with hEd
  have hne : ∀ᵐ x ∂μ, ξ x + ν ≠ 0 := by
    filter_upwards [hξ, hB] with x hx hxB h0
    have h := (two_thirds_le_div_add hx hxB hB0 hν).1
    rw [h0, div_zero] at h
    norm_num at h
  have hg : y * ν = m₁ - D := by
    rw [← hy, ← integral_mul_const, hm₁]
    rw [hDd, ← integral_sub h1 hD.1]
    refine integral_congr_ae (hne.mono fun x hx => ?_)
    field_simp
    ring
  have hDE : D = m₂ / ν - E / ν := by
    rw [hm₂, hEd, ← integral_div]
    rw [← integral_div, hDd,
      ← integral_sub       ((integrable_pow_of_le hξ hB h1 1).div_const _) (hE.1.div_const _)]
    refine integral_congr_ae (hne.mono fun x hx => ?_)
    field_simp
    ring
  have hlow : 2 / 3 * m₁ ≤ y * ν := by
    rw [← hy, ← integral_mul_const, hm₁, ← integral_const_mul]
    refine integral_mono_ae (h1.const_mul _) (hI.mul_const _) ?_
    filter_upwards [hξ, hB] with x hx hxB
    rw [mul_comm, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (two_thirds_le_div_add hx hxB hB0 hν).1 hx
  have hup : y * ν ≤ 2 * m₁ := by
    rw [← hy, ← integral_mul_const, hm₁, ← integral_const_mul]
    refine integral_mono_ae (hI.mul_const _) (h1.const_mul _) ?_
    filter_upwards [hξ, hB] with x hx hxB
    rw [mul_comm (2 : ℝ), div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (two_thirds_le_div_add hx hxB hB0 hν).2.1 hx
  exact ⟨⟨hlow, hup⟩, abs_sub_le_of_root hm (integral_nonneg_of_ae (hξ.mono fun x _ =>
    sq_nonneg _)) hν' hg hDE hlow hD.2 hE.2⟩

/-- Corollary-free form of (13.93): the product of the normalized roots over finitely many spectra
has a first order expansion. -/
private lemma isBigO_prod_sub {ι β : Type*} [Fintype ι] {l : Filter β} {b : β → ι → ℝ}
    (hb : Tendsto b l (𝓝 0)) {t : β → ℝ} (ht : t =O[l] fun _ => (1 : ℝ)) {m r C : ι → ℝ}
    (hm : ∀ i, m i ≠ 0) {g : ι → β → ℝ}
    (hg : ∀ i, ∀ᶠ n in l, |g i n - (m i - m i * r i * (t n * b n i))| ≤ C i * (t n * b n i) ^ 2) :
    (fun n => ∏ i, g i n - (∏ i, m i) * (1 - t n * ∑ i, r i * b n i)) =O[l]
      fun n => ‖b n‖ ^ 2 := by
  have hbi (i : ι) : (fun n => b n i) =O[l] b :=
    .of_bound 1 (.of_forall fun n => by simpa using norm_le_pi_norm (b n) i)
  have htb (i : ι) : (fun n => t n * b n i) =O[l] b :=
    (ht.mul (hbi i).norm_right).trans (by simpa using (isBigO_refl b l).norm_left) |>.congr_left
      fun _ => rfl
  have h := isBigO_finset_prod_sub_one_add (hb.isBigO_one ℝ) Finset.univ
    (h := fun i n => -r i * (t n * b n i)) (f := fun i n => g i n / m i)
    (fun i _ => (htb i).const_mul_left _) fun i _ => by
      have hsq : (fun n => (t n * b n i) ^ 2) =O[l] fun n => ‖b n‖ ^ 2 :=
        ((htb i).norm_right.pow 2).congr_left fun _ => rfl
      refine (IsBigO.of_bound (C i / |m i|) ((hg i).mono fun n hn => ?_)).trans hsq
      have e : g i n / m i - (1 + -r i * (t n * b n i)) =
          (g i n - (m i - m i * r i * (t n * b n i))) / m i := by
        have := hm i
        field_simp
        ring
      rw [e, norm_div, Real.norm_eq_abs]
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hn (abs_nonneg _)
  refine (h.const_mul_left (∏ i, m i)).congr_left fun n => ?_
  have hsum : ∑ i, -r i * (t n * b n i) = -(t n * ∑ i, r i * b n i) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, mul_sub, Finset.prod_div_distrib]
  rw [mul_div_cancel₀ _     (Finset.prod_ne_zero_iff.2 fun i _ => hm i), ← sub_eq_add_neg]

/-- The algebraic step of (13.95)-(13.99): solve the expanded equation for `q` to first order. -/
private lemma isBigO_variance_of_isBigO_prod {ι β : Type*} [Fintype ι] {l : Filter β}
    {b : β → ι → ℝ} (hb : Tendsto b l (𝓝 0)) {a c q₁ : ℝ} (hq₁ : 0 < q₁)
    {m r : ι → ℝ} {q : β → ℝ} {g : ι → β → ℝ}
    (hq : ∀ᶠ n in l, q₁ ≤ q n ∧ q n = a * ∏ i, g i n)
    (hprod : (fun n => ∏ i, g i n - (∏ i, m i) * (1 - (1 - c / q n) * ∑ i, r i * b n i))
      =O[l] fun n => ‖b n‖ ^ 2) :
    (fun n => q n - (a * ∏ i, m i + (c - a * ∏ i, m i) * ∑ i, r i * b n i))
      =O[l] fun n => ‖b n‖ ^ 2 := by
  set P := a * ∏ i, m i with hP
  set S := fun n => ∑ i, r i * b n i with hS
  have hSb : S =O[l] b := by
    refine (IsBigO.sum (s := Finset.univ) (A := fun i n => r i * b n i) fun i _ =>
      .const_mul_left ?_ _).congr_left fun n => Finset.sum_apply ..
    exact .of_bound 1 (.of_forall fun n => by simpa using norm_le_pi_norm (b n) i)
  have hR : (fun n => q n - P * (1 - (1 - c / q n) * S n)) =O[l] fun n => ‖b n‖ ^ 2 := by
    refine (hprod.const_mul_left a).congr' (hq.mono fun n hn => ?_) .rfl
    simp only [hP, hS]
    linear_combination hn.2.symm
  have hsq : (fun n => ‖b n‖ ^ 2) =O[l] b := by
    have h := (isBigO_refl (fun n => ‖b n‖) l).mul (hb.norm.isBigO_one ℝ)
    simp only [mul_one, ← sq] at h
    exact h.of_norm_right
  have hinv : (fun n => (q n)⁻¹) =O[l] fun _ => (1 : ℝ) := by
    refine .of_bound q₁⁻¹ (hq.mono fun n hn => ?_)
    rw [norm_one, mul_one, norm_inv, Real.norm_of_nonneg (hq₁.le.trans hn.1)]
    exact inv_anti₀ hq₁ hn.1
  have hqt : (fun n => (1 - c / q n) * S n) =O[l] b := by
    have ht : (fun n => 1 - c / q n) =O[l] fun _ => (1 : ℝ) := by
      simpa only [div_eq_mul_inv] using
        (isBigO_const_const (1 : ℝ) one_ne_zero l).sub (hinv.const_mul_left c)
    exact ((ht.mul hSb.norm_right).trans (by simpa using (isBigO_refl b l).norm_left))
  have hqP : (fun n => q n - P) =O[l] b :=
    ((hR.trans hsq).sub (hqt.const_mul_left P)).congr_left fun n => by ring
  have hcor : (fun n => c * (q n)⁻¹ * (q n - P) * S n) =O[l] fun n => ‖b n‖ ^ 2 := by
    have h := ((hinv.const_mul_left c).mul hqP.norm_right).mul hSb.norm_right
    simpa only [one_mul, sq] using h
  refine (hR.sub hcor).congr' (hq.mono fun n hn => ?_) .rfl
  have hq0 : q n ≠ 0 := (hq₁.trans_le hn.1).ne'
  simp only [hS]
  field_simp
  ring

section Variance

variable {ι β : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)} {ξ : ∀ i, X i → ℝ} {B : ι → ℝ} {l : Filter β} {α : ι → β → ℝ}

/-- **Large width expansion of the variance equation**, (13.99) of Zavatone-Veth with its
remainder. Let `q` and `ν i` solve `∫ ξ i / (ξ i + ν i) = (1 - c / q) / α i` with `ν i` far from
the spectrum and `q = a ∏ i, ((1 - c / q) / α i) ν i`. Then, as all loads `α i` diverge,
`q = P + (c - P) ∑ i, (m₂ / m₁²) i / α i + O(w⁻²)` where `P = a ∏ i, m₁ i`. -/
theorem isBigO_sub_of_selfConsistentVariance (hξ : ∀ i, 0 ≤ᵐ[μ i] ξ i)
    (hB : ∀ i, ∀ᵐ x ∂μ i, ξ i x ≤ B i) (h1 : ∀ i, Integrable (ξ i) (μ i))
    (hm : ∀ i, 0 < ∫ x, ξ i x ∂μ i) (hα : ∀ i, Tendsto (α i) l atTop) {a c : ℝ} (ha : 0 < a)
    {q : β → ℝ} {ν : ι → β → ℝ}
    (h : ∀ᶠ n in l, (∀ i, 2 * B i ≤ |ν i n| ∧
        ∫ x, ξ i x / (ξ i x + ν i n) ∂μ i = (1 - c / q n) / α i n) ∧
      q n = a * ∏ i, (1 - c / q n) / α i n * ν i n) :
    (fun n => q n - (a * ∏ i, ∫ x, ξ i x ∂μ i + (c - a * ∏ i, ∫ x, ξ i x ∂μ i) *
        ∑ i, (∫ x, ξ i x ^ 2 ∂μ i) / (∫ x, ξ i x ∂μ i) ^ 2 / α i n))
      =O[l] fun n => ‖fun i => (α i n)⁻¹‖ ^ 2 := by
  choose C hC using fun i =>
    exists_abs_mul_sub_le_of_integral_div_add_eq (hξ i) (hB i) (h1 i) (hm i)
  set m := fun i => ∫ x, ξ i x ∂μ i with hmd
  set r := fun i => (∫ x, ξ i x ^ 2 ∂μ i) / m i ^ 2 with hr
  set b : β → ι → ℝ := fun n i => (α i n)⁻¹ with hbd
  set t : β → ℝ := fun n => 1 - c / q n with htd
  set g : ι → β → ℝ := fun i n => t n / α i n * ν i n with hgd
  have hb : Tendsto b l (𝓝 0) := tendsto_pi_nhds.2 fun i => (hα i).inv_tendsto_atTop
  set q₁ := a * ∏ i, 2 / 3 * m i with hq₁d
  have hq₁ : 0 < q₁ := mul_pos ha (Finset.prod_pos fun i _ => mul_pos (by norm_num) (hm i))
  have hfacts : ∀ᶠ n in l, q n ∈ Icc q₁ (a * ∏ i, 2 * m i) ∧ q n = a * ∏ i, g i n := by
    filter_upwards [h] with n ⟨hν, hq⟩
    have hg (i : ι) := (hC i _ _ (hν i).1 (hν i).2).1
    refine ⟨?_, hq⟩
    have h0 (i : ι) : 0 ≤ 2 / 3 * m i := (mul_pos (by norm_num) (hm i)).le
    rw [hq]
    exact ⟨mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun i _ => h0 i) fun i _ => (hg i).1) ha.le,
      mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun i _ => (h0 i).trans (hg i).1) fun i _ => (hg i).2) ha.le⟩
  have ht : t =O[l] fun _ => (1 : ℝ) := by
    refine .of_bound (1 + |c| / q₁) (hfacts.mono fun n hn => ?_)
    rw [norm_one, mul_one, Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_one, abs_div, abs_of_pos (hq₁.trans_le hn.1.1)]
    exact add_le_add le_rfl (div_le_div_of_nonneg_left (abs_nonneg _) hq₁ hn.1.1)
  have hprod := isBigO_prod_sub (C := C) (m := m) (r := r) (g := g) hb ht
    (fun i => (hm i).ne') fun i => by
      filter_upwards [h] with n ⟨hν, _⟩
      have h' := (hC i _ _ (hν i).1 (hν i).2).2
      have e : m i * r i = (∫ x, ξ i x ^ 2 ∂μ i) / m i := by
        simp only [hr]
        rw [sq, ← div_div, mul_div_cancel₀ _ (hm i).ne']
      rw [e]
      exact h'
  exact isBigO_variance_of_isBigO_prod hb hq₁ (hfacts.mono fun n hn => ⟨hn.1.1, hn.2⟩)
    hprod

/-- At large load the effective weight `α S / (1 - α S)`, `S = ∫ (ξ / (ξ + κ))²`, of the ridgeless
random feature model is `(m₂ / m₁²) / α + O(α⁻²)`. -/
private lemma isBigO_width_weight {X : Type*} [MeasurableSpace X] {μ : Measure X} {ξ : X → ℝ}
    {B : ℝ} (hξ : 0 ≤ᵐ[μ] ξ) (hB : ∀ᵐ x ∂μ, ξ x ≤ B) (h1 : Integrable ξ μ)
    (hm : 0 < ∫ x, ξ x ∂μ) {α κ : β → ℝ} (hα : Tendsto α l atTop)
    (h : ∀ᶠ n in l, 0 < κ n ∧ α n * ∫ x, ξ x / (ξ x + κ n) ∂μ = 1)
    (hlow : ∀ᶠ n in l, 2 / 3 * (∫ x, ξ x ∂μ) * α n ≤ κ n) :
    (fun n => α n * (∫ x, (ξ x / (ξ x + κ n)) ^ 2 ∂μ) /
        (1 - α n * ∫ x, (ξ x / (ξ x + κ n)) ^ 2 ∂μ) -
      (∫ x, ξ x ^ 2 ∂μ) / (∫ x, ξ x ∂μ) ^ 2 / α n) =O[l] fun n => (α n)⁻¹ ^ 2 := by
  set m₁ := ∫ x, ξ x ∂μ with hm₁
  set m₂ := ∫ x, ξ x ^ 2 ∂μ with hm₂
  set m₃ := ∫ x, ξ x ^ 3 ∂μ with hm₃
  set w := fun n => α n * ∫ x, (ξ x / (ξ x + κ n)) ^ 2 ∂μ with hw
  have h2 : Integrable (fun x => ξ x ^ 2) μ := integrable_pow_of_le hξ hB h1 1
  have h3 : Integrable (fun x => ξ x ^ 3) μ := integrable_pow_of_le hξ hB h1 2
  have hm₃0 : 0 ≤ m₃ := integral_nonneg_of_ae (hξ.mono fun x hx => pow_nonneg hx 3)
  have herr : (fun n => w n - m₂ / m₁ ^ 2 / α n) =O[l] fun n => (α n)⁻¹ ^ 2 := by
    refine .of_bound (2 * (m₃ + m₂ ^ 2 / m₁) * (3 / (2 * m₁)) ^ 3) ?_
    filter_upwards [h, hlow, hα.eventually_gt_atTop 0] with n hn hκ hαn
    have hb := abs_mul_integral_sq_sub_div_le_of_ridgeless_selfConsistent hξ h1 h2 h3 hm hn.1
      hn.2
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
    refine hb.trans ?_
    simp only [← hm₁, ← hm₂, ← hm₃]
    have hpow := pow_le_pow_left₀ (by positivity) hκ 3
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow).trans_eq ?_
    field_simp
  have hinv : Tendsto (fun n => (α n)⁻¹) l (𝓝 0) := hα.inv_tendsto_atTop
  have hsq : (fun n => (α n)⁻¹ ^ 2) =O[l] fun n => (α n)⁻¹ := by
    simpa [sq] using (isBigO_refl (fun n => (α n)⁻¹) l).mul (hinv.isBigO_one ℝ)
  have hwO : w =O[l] fun n => (α n)⁻¹ := by
    refine ((herr.trans hsq).add ((isBigO_refl (fun n => (α n)⁻¹) l).const_mul_left
      (m₂ / m₁ ^ 2))).congr_left fun n => ?_
    ring
  have hw0 : Tendsto w l (𝓝 0) := hwO.trans_tendsto hinv
  have hden : (fun n => (1 - w n)⁻¹) =O[l] fun _ => (1 : ℝ) :=
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hw0).inv₀ (by norm_num)).isBigO_one ℝ
  have hnum : (fun n => w n - m₂ / m₁ ^ 2 / α n + m₂ / m₁ ^ 2 * (α n)⁻¹ * w n)
      =O[l] fun n => (α n)⁻¹ ^ 2 := by
    exact herr.add ((((isBigO_refl (fun n => (α n)⁻¹) l).mul hwO).const_mul_left
      (m₂ / m₁ ^ 2)).congr (fun n => (mul_assoc _ _ _).symm) fun n => (sq _).symm)
  have hprod := hnum.mul hden
  simp only [mul_one] at hprod
  refine hprod.congr' ?_ .rfl
  filter_upwards [hw0.eventually_lt_const one_pos] with n hn
  have : 1 - w n ≠ 0 := (sub_pos.2 hn).ne'
  change _ = w n / (1 - w n) - m₂ / m₁ ^ 2 / α n
  generalize w n = z at this ⊢
  field_simp
  ring

/-- **Corollary 13.1.1 of Zavatone-Veth** at the level of the replica formulas. Let `q` solve the
variance equation (13.2) of the Bayesian network, and let `κ i` solve the ridgeless equation
`α i ∫ ξ i / (ξ i + κ i) = 1` of the random feature model. Then, as all loads diverge, `q` differs
from `a ∏ i, κ i / α i + c ∑ i, (1 - μ i) / μ i`, `μ i = 1 - α i ∫ (ξ i / (ξ i + κ i))²`, by
`O(w⁻²)`. -/
theorem isBigO_selfConsistentVariance_sub_gibbs (hξ : ∀ i, 0 ≤ᵐ[μ i] ξ i)
    (hB : ∀ i, ∀ᵐ x ∂μ i, ξ i x ≤ B i) (h1 : ∀ i, Integrable (ξ i) (μ i))
    (hm : ∀ i, 0 < ∫ x, ξ i x ∂μ i) (hα : ∀ i, Tendsto (α i) l atTop) {a c : ℝ} (ha : 0 < a)
    {q : β → ℝ} {ν κ : ι → β → ℝ}
    (h : ∀ᶠ n in l, (∀ i, 2 * B i ≤ |ν i n| ∧
        ∫ x, ξ i x / (ξ i x + ν i n) ∂μ i = (1 - c / q n) / α i n) ∧
      q n = a * ∏ i, (1 - c / q n) / α i n * ν i n)
    (hκ : ∀ i, ∀ᶠ n in l, 0 < κ i n ∧ α i n * ∫ x, ξ i x / (ξ i x + κ i n) ∂μ i = 1) :
    (fun n => q n - (a * ∏ i, κ i n / α i n + c * ∑ i,
        α i n * (∫ x, (ξ i x / (ξ i x + κ i n)) ^ 2 ∂μ i) /
          (1 - α i n * ∫ x, (ξ i x / (ξ i x + κ i n)) ^ 2 ∂μ i)))
      =O[l] fun n => ‖fun i => (α i n)⁻¹‖ ^ 2 := by
  choose C hC using fun i =>
    exists_abs_mul_sub_le_of_integral_div_add_eq (hξ i) (hB i) (h1 i) (hm i)
  set b : β → ι → ℝ := fun n i => (α i n)⁻¹ with hbd
  have hb : Tendsto b l (𝓝 0) := tendsto_pi_nhds.2 fun i => (hα i).inv_tendsto_atTop
  have hroot (i : ι) : ∀ᶠ n in l,
      κ i n / α i n ∈ Icc (2 / 3 * ∫ x, ξ i x ∂μ i) (2 * ∫ x, ξ i x ∂μ i) ∧
      |κ i n / α i n - (∫ x, ξ i x ∂μ i -
        (∫ x, ξ i x ^ 2 ∂μ i) / (∫ x, ξ i x ∂μ i) * (α i n)⁻¹)| ≤ C i * (α i n)⁻¹ ^ 2 := by
    have htop := tendsto_atTop_of_ridgeless_selfConsistent (hξ i) (h1 i) (hm i) (hα i)
      ((hκ i).mono fun n hn => hn.1) ((hκ i).mono fun n hn => hn.2)
    filter_upwards [hκ i, htop.eventually_ge_atTop (2 * B i)] with n hn hB'
    have := hC i (κ i n) (α i n)⁻¹ (hB'.trans (le_abs_self _))
      (eq_inv_of_mul_eq_one_right hn.2)
    simpa only [inv_mul_eq_div] using this
  set m := fun i => ∫ x, ξ i x ∂μ i with hmd
  set r := fun i => (∫ x, ξ i x ^ 2 ∂μ i) / m i ^ 2 with hr
  have hprod := isBigO_prod_sub (C := C) (m := m) (r := r) (t := fun _ => (1 : ℝ))
    (g := fun i n => κ i n / α i n) hb (isBigO_refl _ _) (fun i => (hm i).ne') fun i => by
      filter_upwards [hroot i] with n hn
      have e : m i * r i = (∫ x, ξ i x ^ 2 ∂μ i) / m i := by
        simp only [hr]
        rw [sq, ← div_div, mul_div_cancel₀ _ (hm i).ne']
      simpa only [e, one_mul, hbd] using hn.2
  have hweight : (fun n => ∑ i, (α i n * (∫ x, (ξ i x / (ξ i x + κ i n)) ^ 2 ∂μ i) /
        (1 - α i n * ∫ x, (ξ i x / (ξ i x + κ i n)) ^ 2 ∂μ i) - r i / α i n))
      =O[l] fun n => ‖b n‖ ^ 2 := by
    refine (IsBigO.sum (s := Finset.univ) (A := fun i n =>
      α i n * (∫ x, (ξ i x / (ξ i x + κ i n)) ^ 2 ∂μ i) /
        (1 - α i n * ∫ x, (ξ i x / (ξ i x + κ i n)) ^ 2 ∂μ i) - r i / α i n)
      fun i _ => ?_).congr_left fun n => Finset.sum_apply ..
    have hlow : ∀ᶠ n in l, 2 / 3 * m i * α i n ≤ κ i n := by
      filter_upwards [hroot i, (hα i).eventually_gt_atTop 0] with n hn hn0
      exact (le_div_iff₀ hn0).1 hn.1.1
    refine (isBigO_width_weight (hξ i) (hB i) (h1 i) (hm i) (hα i) (hκ i) hlow).trans ?_
    have hbi : (fun n => (α i n)⁻¹) =O[l] b :=
      .of_bound 1 (.of_forall fun n => by
        rw [one_mul]
        exact norm_le_pi_norm (b n) i)
    exact hbi.norm_right.pow 2
  refine (((isBigO_sub_of_selfConsistentVariance hξ hB h1 hm hα ha h).sub
    (hprod.const_mul_left a)).sub (hweight.const_mul_left c)).congr_left fun n => ?_
  simp only [Finset.sum_sub_distrib, hbd, ← hmd, hr, div_eq_mul_inv, one_mul]
  ring

end Variance

section SmallScale

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → ℝ} {τ B ν y : ℝ}

/-- A positive root: `0 ≤ y` and `y ν ≤ τ ∫ ξ`. -/
private lemma mul_le_of_pos_root (hξ : 0 ≤ᵐ[μ] ξ) (h1 : Integrable ξ μ) (hτ : 0 ≤ τ) (hν : 0 < ν)
    (h : ∫ x, τ * ξ x / (τ * ξ x + ν) ∂μ = y) : 0 ≤ y ∧ y * ν ≤ τ * ∫ x, ξ x ∂μ := by
  have hnn : ∀ᵐ x ∂μ, 0 ≤ τ * ξ x := hξ.mono fun x hx => mul_nonneg hτ hx
  refine ⟨h ▸ integral_nonneg_of_ae (hnn.mono fun x hx =>
    div_nonneg hx (add_nonneg hx hν.le)), ?_⟩
  have hle : ∀ᵐ x ∂μ, τ * ξ x / (τ * ξ x + ν) * ν ≤ τ * ξ x := by
    filter_upwards [hnn] with x hx
    rw [div_mul_eq_mul_div, div_le_iff₀ (add_pos_of_nonneg_of_pos hx hν)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hx) hx
  rw [← h, ← integral_mul_const, ← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (h1.const_mul _) hle
  filter_upwards [hnn] with x hx
  exact mul_nonneg (div_nonneg hx (add_nonneg hx hν.le)) hν.le

/-- A root below the spectrum, (13.86)-(13.89): `y ≤ 0` and `y ν ≤ τ (∫ ξ + B |y|)`. -/
private lemma mul_le_of_neg_root (hξ : 0 ≤ᵐ[μ] ξ) (hB : ∀ᵐ x ∂μ, ξ x ≤ B) (h1 : Integrable ξ μ)
    (hτ : 0 < τ) (hν : ν < -(τ * B))
    (h : ∫ x, τ * ξ x / (τ * ξ x + ν) ∂μ = y) :
    y ≤ 0 ∧ y * ν ≤ τ * (∫ x, ξ x ∂μ + B * -y) := by
  have hd : 0 < -ν - τ * B := by linarith
  have hb : ∀ᵐ x ∂μ, τ * ξ x / (τ * ξ x + ν) ≤ 0 ∧
      -(τ * ξ x / (τ * ξ x + ν)) ≤ τ * ξ x / (-ν - τ * B) := by
    filter_upwards [hξ, hB] with x hx hxB
    have hle : τ * ξ x ≤ τ * B := mul_le_mul_of_nonneg_left hxB hτ.le
    refine ⟨div_nonpos_of_nonneg_of_nonpos (mul_nonneg hτ.le hx) (by linarith), ?_⟩
    rw [← div_neg]
    exact div_le_div_of_nonneg_left (mul_nonneg hτ.le hx) hd (by linarith)
  have hy : y ≤ 0 := h ▸ integral_nonpos_of_ae (hb.mono fun x hx => hx.1)
  have hbound : -y ≤ τ * (∫ x, ξ x ∂μ) / (-ν - τ * B) := by
    rw [← h, ← integral_neg, ← integral_const_mul, ← integral_div]
    refine integral_mono_of_nonneg (hb.mono fun x hx => neg_nonneg.2 hx.1)
      ((h1.const_mul _).div_const _) (hb.mono fun x hx => hx.2)
  refine ⟨hy, ?_⟩
  rw [le_div_iff₀ hd] at hbound
  linarith

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)} {ξ : ∀ i, X i → ℝ} {B τ α ν : ι → ℝ}

/-- **Small prior scale**, Section 13.2.2 of Zavatone-Veth. If `a ∏ i, τ i ∫ ξ i < c`, every
solution of the variance equation on the branches `ν i > 0` or `ν i < -τ i B i` has `q < c` and
`q ^ (L + 1) ≤ a ∏ i, τ i c (∫ ξ i + B i / α i)`; hence `q → 0` as `∏ i, τ i → 0`. -/
theorem pow_selfConsistentVariance_le_prod_scale (hξ : ∀ i, 0 ≤ᵐ[μ i] ξ i)
    (hB : ∀ i, ∀ᵐ x ∂μ i, ξ i x ≤ B i) (h1 : ∀ i, Integrable (ξ i) (μ i)) (hB0 : ∀ i, 0 < B i)
    (hτ : ∀ i, 0 < τ i) (hα : ∀ i, 0 < α i) {a c q : ℝ} (ha : 0 < a) (hq : 0 < q)
    (hsmall : a * ∏ i, τ i * ∫ x, ξ i x ∂μ i < c)
    (hν : ∀ i, 0 < ν i ∨ ν i < -(τ i * B i))
    (h : ∀ i, ∫ x, τ i * ξ i x / (τ i * ξ i x + ν i) ∂μ i = (1 - c / q) / α i)
    (hfix : q = a * ∏ i, (1 - c / q) / α i * ν i) :
    q < c ∧ q ^ (Fintype.card ι + 1) ≤
      a * ∏ i, τ i * (c * (∫ x, ξ i x ∂μ i + B i / α i)) := by
  set y := fun i => (1 - c / q) / α i with hy
  have hm (i : ι) : 0 ≤ ∫ x, ξ i x ∂μ i := integral_nonneg_of_ae (hξ i)
  have hpos (i : ι) (hi : 0 < ν i) := mul_le_of_pos_root (hξ i) (h1 i) (hτ i).le hi (h i)
  have hneg (i : ι) (hi : ν i < -(τ i * B i)) :=
    mul_le_of_neg_root (hξ i) (hB i) (h1 i) (hτ i) hi (h i)
  have hνneg (i : ι) (hi : ν i < -(τ i * B i)) : ν i ≤ 0 :=
    hi.le.trans (neg_nonpos.2 (mul_pos (hτ i) (hB0 i)).le)
  have hqc : q < c := by
    by_contra hcq
    have hy0 (i : ι) : 0 ≤ y i :=
      div_nonneg (sub_nonneg.2 ((div_le_one hq).2 (not_lt.1 hcq))) (hα i).le
    have hf (i : ι) : 0 ≤ y i * ν i ∧ y i * ν i ≤ τ i * ∫ x, ξ i x ∂μ i := by
      rcases hν i with hi | hi
      · exact ⟨mul_nonneg (hy0 i) hi.le, (hpos i hi).2⟩
      · have h0 : y i = 0 := le_antisymm (hneg i hi).1 (hy0 i)
        rw [h0, zero_mul]
        exact ⟨le_rfl, mul_nonneg (hτ i).le (hm i)⟩
    refine (hcq ?_)
    refine lt_of_le_of_lt ?_ hsmall
    rw [hfix]
    exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun i _ => (hf i).1) fun i _ => (hf i).2) ha.le
  have hf (i : ι) : 0 ≤ y i * ν i ∧ y i * ν i ≤ τ i * (c * (∫ x, ξ i x ∂μ i + B i / α i)) / q := by
    have hylt : y i < 0 :=
      div_neg_of_neg_of_pos (sub_neg.2 ((one_lt_div hq).2 hqc)) (hα i)
    have hi : ν i < -(τ i * B i) :=
      (hν i).resolve_left fun hi => hylt.not_ge (hpos i hi).1
    refine ⟨mul_nonneg_of_nonpos_of_nonpos hylt.le (hνneg i hi), (hneg i hi).2.trans ?_⟩
    rw [le_div_iff₀ hq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hτ i).le
    have hyq : -y i * q = (c - q) / α i := by
      simp only [hy]
      field_simp
      ring
    rw [add_mul, mul_assoc, hyq, mul_add]
    refine add_le_add ?_ ?_
    · rw [mul_comm c]
      exact mul_le_mul_of_nonneg_left hqc.le (hm i)
    · rw [mul_div_assoc', mul_div_assoc', mul_comm c]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_self c hq.le) (hB0 i).le) (hα i).le
  refine ⟨hqc, ?_⟩
  have hprod : q ≤ a * ∏ i, τ i * (c * (∫ x, ξ i x ∂μ i + B i / α i)) / q := by
    conv_lhs => rw [hfix]
    exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun i _ => (hf i).1) fun i _ => (hf i).2) ha.le
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ] at hprod
  rw [mul_div_assoc', le_div_iff₀ (pow_pos hq _), ← pow_succ'] at hprod
  exact hprod

/-- If moreover `∫ ξ i / (B i - ξ i)` is finite, the equation for `ν i` has no root below the
spectrum at a large negative level, so `q` stays away from `0`: together with
`pow_selfConsistentVariance_le_prod_scale` there is no solution at small scale. -/
theorem le_mul_of_neg_root_of_integral_div_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ
  : Ω → ℝ}
    {τ B ν α c q : ℝ} (hξ : 0 ≤ᵐ[μ] ξ) (hB : ∀ᵐ x ∂μ, ξ x < B)
    (hG : Integrable (fun x => ξ x / (B - ξ x)) μ) (hτ : 0 < τ) (hα : 0 < α) (hq : 0 < q)
    (hν : ν < -(τ * B)) (h : ∫ x, τ * ξ x / (τ * ξ x + ν) ∂μ = (1 - c / q) / α) :
    c ≤ q * (1 + α * ∫ x, ξ x / (B - ξ x) ∂μ) := by
  have hb : ∀ᵐ x ∂μ, 0 ≤ -(τ * ξ x / (τ * ξ x + ν)) ∧
      -(τ * ξ x / (τ * ξ x + ν)) ≤ ξ x / (B - ξ x) := by
    filter_upwards [hξ, hB] with x hx hxB
    have hle : τ * ξ x < τ * B := mul_lt_mul_of_pos_left hxB hτ
    refine ⟨neg_nonneg.2 (div_nonpos_of_nonneg_of_nonpos (mul_nonneg hτ.le hx) (by linarith)), ?_⟩
    rw [← div_neg]
    have e : ξ x / (B - ξ x) = τ * ξ x / (τ * (B - ξ x)) := by
      rw [mul_div_mul_left _ _ hτ.ne']
    rw [e]
    exact div_le_div_of_nonneg_left (mul_nonneg hτ.le hx) (mul_pos hτ (sub_pos.2 hxB))
      (by linarith)
  have hle : -((1 - c / q) / α) ≤ ∫ x, ξ x / (B - ξ x) ∂μ := by
    rw [← h, ← integral_neg]
    exact integral_mono_of_nonneg (hb.mono fun x hx => hx.1) hG (hb.mono fun x hx => hx.2)
  have e : -((1 - c / q) / α) = (c - q) / (q * α) := by
    field_simp
    ring
  rw [e, div_le_iff₀ (mul_pos hq hα)] at hle
  linarith

end SmallScale

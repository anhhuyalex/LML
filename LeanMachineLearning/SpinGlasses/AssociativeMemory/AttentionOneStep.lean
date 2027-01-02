/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.UnionBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.ExpSq
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
import LeanMachineLearning.SpinGlasses.AssociativeMemory.SignRetrievalThreshold
import LeanMachineLearning.SpinGlasses.AssociativeMemory.SimultaneousRetrieval
import TauCeti.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.SpinGlasses.AssociativeMemory.AttentionEnergy
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.Softmax.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# One attention step retrieves every stored pattern exponentially closely

This file combines `SpinGlasses.norm_attentionUpdate_sub_le` with the simultaneous softmax
retrieval bounds to show that a single step of the attention update moves every cue to within
`exp (-c N)` of its stored pattern, with probability tending to `1`.

## Main results

* `SpinGlasses.exists_tendsto_measureReal_exists_lt_norm_attentionUpdate_sub`: general result in
  any family of real inner product spaces whose patterns have squared norms at most `K N` with
  probability tending to `1`.
* `SpinGlasses.exists_tendsto_measureReal_pi_exists_lt_norm_attentionUpdate_sub_rademacher`: sign
  patterns (squared norm `N`), for `2 a < log 2 - H(ρ)` and sufficiently large `λ`.
* `SpinGlasses.exists_tendsto_measureReal_pi_exists_lt_norm_attentionUpdate_sub_gaussian`: Gaussian
  patterns, for `a < log 2 / 4` and `λ ≥ 1`.

## References

* H. Ramsauer et al., *Hopfield networks is all you need*, ICLR 2021, Lemma A4.
* C. Lucibello and M. Mézard, *Exponential capacity of dense associative memories*, Phys. Rev.
  Lett. 132 (2024), 077301.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Real Function TauCeti TauCeti.Probability
open scoped Topology RealInnerProductSpace

namespace SpinGlasses

/-- **General one-step attention retrieval.** Suppose the patterns `ξ μ` lie in real inner product
spaces `E n`, all have squared norms at most `K * N n` with probability tending to `1`, and every
pattern in `A n` has softmax weight greater than `1 - exp (-c₁ * N n)` for its cue with probability
tending to `1` (`c₁ > 0`, `N n → ∞`). Then there exists `c > 0` such that one attention step moves
every cue in `A n` to within `exp (-c * N n)` of its pattern, with probability tending to `1`. -/
theorem exists_tendsto_measureReal_exists_lt_norm_attentionUpdate_sub {β : Type*} {l : Filter β}
    {κ E : β → Type*} [∀ n, Fintype (κ n)] [∀ n, NormedAddCommGroup (E n)]
    [∀ n, InnerProductSpace ℝ (E n)] {Ω : β → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {N : β → ℝ}
    (hN : Tendsto N l atTop) {lam K c₁ : ℝ} (hK : 0 ≤ K) (hc₁ : 0 < c₁)
    (A : ∀ n, Finset (κ n)) (ξ x : ∀ n, Ω n → κ n → E n)
    (hnorm : Tendsto (fun n => (P n).real {ω | ∃ μ, K * N n < ‖ξ n ω μ‖ ^ 2}) l (𝓝 0))
    (hsoft : Tendsto (fun n => (P n).real {ω | ∃ ν ∈ A n,
      softmax (fun μ => lam * ⟪ξ n ω μ, x n ω ν⟫) ν ≤ 1 - exp (-(c₁ * N n))}) l (𝓝 0)) :
    ∃ c > 0, Tendsto (fun n => (P n).real {ω | ∃ ν ∈ A n,
      exp (-(c * N n)) < ‖attentionUpdate lam (ξ n ω) (x n ω ν) - ξ n ω ν‖}) l (𝓝 0) := by
  refine ⟨c₁ / 2, by linarith, ?_⟩
  have hsmall : ∀ᶠ n in l, 2 * √(K * N n) * exp (-(c₁ * N n)) ≤ exp (-(c₁ / 2 * N n)) := by
    have hlim : Tendsto (fun n => 2 * √(K * N n) * exp (-(c₁ / 2 * N n))) l (𝓝 0) := by
      have hsq : Tendsto (fun n => 2 * (1 + K * N n) * exp (-(c₁ / 2 * N n))) l (𝓝 0) := by
        have h1 : Tendsto (fun n => exp (-(c₁ / 2 * N n))) l (𝓝 0) :=
          tendsto_exp_atBot.comp ((hN.const_mul_atTop_of_neg
            (neg_neg_of_pos (half_pos hc₁))).congr fun n => by ring)
        have h2 : Tendsto (fun n => (c₁ / 2 * N n) * exp (-(c₁ / 2 * N n))) l (𝓝 0) := by
          have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
            (hN.const_mul_atTop (half_pos hc₁))
          exact ht.congr fun n => by simp only [Function.comp_def, pow_one]
        have hsum : Tendsto (fun n => 2 * exp (-(c₁ / 2 * N n)) +
            (4 * K / c₁) * ((c₁ / 2 * N n) * exp (-(c₁ / 2 * N n)))) l (𝓝 0) := by
          simpa using (h1.const_mul 2).add (h2.const_mul (4 * K / c₁))
        refine hsum.congr fun n => ?_
        field_simp; ring
      refine squeeze_zero' ?_ ?_ hsq
      · filter_upwards [hN.eventually (eventually_ge_atTop 0)] with n hn
        positivity
      · filter_upwards [hN.eventually (eventually_ge_atTop 0)] with n hn
        have hsqrt : √(K * N n) ≤ 1 + K * N n := by
          nlinarith [sq_nonneg (√(K * N n) - 1), sq_sqrt (mul_nonneg hK hn)]
        gcongr
    filter_upwards [hlim.eventually (Iic_mem_nhds one_pos)] with n hn
    have hmul := mul_le_mul_of_nonneg_right hn (exp_pos (-(c₁ / 2 * N n))).le
    rw [one_mul, mul_assoc, ← exp_add] at hmul
    simpa only [show -(c₁ / 2 * N n) + -(c₁ / 2 * N n) = -(c₁ * N n) by ring] using hmul
  have hunion := tendsto_measureReal_union_zero hnorm hsoft
  refine tendsto_measureReal_zero_of_subset hunion ?_
  filter_upwards [hsmall, hN.eventually (eventually_ge_atTop 0)] with n hsm _hNn ω hω
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_lt, not_and] at hnot
  obtain ⟨ν, hνA, hν⟩ := hω
  have : Nonempty (κ n) := ⟨ν⟩
  have hle_norm (μ : κ n) : ‖ξ n ω μ‖ ≤ √(K * N n) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (hnot.1 μ)
  have hstep := norm_attentionUpdate_sub_le lam hle_norm (x n ω ν) ν
  have hsoft_ν : 1 - exp (-(c₁ * N n)) < softmax (fun μ => lam * ⟪ξ n ω μ, x n ω ν⟫) ν :=
    lt_of_not_ge (hnot.2 ν hνA)
  have hbound : ‖attentionUpdate lam (ξ n ω) (x n ω ν) - ξ n ω ν‖ ≤ exp (-(c₁ / 2 * N n)) :=
    calc ‖attentionUpdate lam (ξ n ω) (x n ω ν) - ξ n ω ν‖
        ≤ 2 * √(K * N n) * (1 - softmax (fun μ => lam * ⟪ξ n ω μ, x n ω ν⟫) ν) := hstep
      _ ≤ 2 * √(K * N n) * exp (-(c₁ * N n)) := by
          have h1 : 1 - softmax (fun μ => lam * ⟪ξ n ω μ, x n ω ν⟫) ν ≤ exp (-(c₁ * N n)) := by
            linarith [hsoft_ν]
          gcongr
      _ ≤ exp (-(c₁ / 2 * N n)) := hsm
  exact hν.not_ge hbound

/-- **One attention step retrieves all sign patterns.** Under the assumptions of
`SpinGlasses.exists_tendsto_measureReal_pi_exists_softmax_le_rademacher_of_lt_binEntropy`, there
exists `λ₀ > 0` such that for every `λ ≥ λ₀`, there exists `c > 0` with the probability tending to
`0` that one attention step moves some cue further than `exp (-c N)` from its pattern. -/
theorem exists_tendsto_measureReal_pi_exists_lt_norm_attentionUpdate_sub_rademacher
    {β : Type*} {l : Filter β} {κ ι : β → Type*} [∀ n, Fintype (κ n)] [∀ n, Fintype (ι n)]
    (hN : Tendsto (fun n => Fintype.card (ι n)) l atTop) {a ρ : ℝ}
    (hρ : ρ ∈ Set.Ico (0 : ℝ) (1 / 2))
    (hκ : ∀ᶠ n in l, (Fintype.card (κ n) : ℝ) ≤ exp (a * Fintype.card (ι n)))
    (ha : 2 * a < log 2 - Real.binEntropy ρ)
    {d : ∀ n, κ n → ι n → ℝ} (hd : ∀ n ν j, d n ν j = 1 ∨ d n ν j = -1)
    (hm : ∀ n ν, (1 - 2 * ρ) * Fintype.card (ι n) ≤ ∑ j, d n ν j) :
    ∃ lam₀ > 0, ∀ lam ≥ lam₀, ∃ c > 0, Tendsto (fun n =>
      (Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => rademacherMeasure).real
        {ξ | ∃ ν, exp (-(c * Fintype.card (ι n))) <
          ‖attentionUpdate lam (fun μ => WithLp.toLp 2 (ξ μ))
              (WithLp.toLp 2 (fun j => d n ν j * ξ ν j)) - WithLp.toLp 2 (ξ ν)‖}) l (𝓝 0) := by
  obtain ⟨lam₀, hlam₀, hret⟩ :=
    exists_tendsto_measureReal_pi_exists_softmax_le_rademacher_of_lt_binEntropy
      hN hρ hκ ha hd hm
  refine ⟨lam₀, hlam₀, fun lam hlam => ?_⟩
  obtain ⟨c₁, hc₁, hsoft⟩ := hret lam hlam
  have hnorm (n : β) : (Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => rademacherMeasure).real
      {ξ | ∃ μ, 1 * (Fintype.card (ι n) : ℝ) < ‖(WithLp.toLp 2 (ξ μ) : EuclideanSpace ℝ (ι n))‖ ^ 2}
      = 0 := by
    have hzero : ∀ᵐ ξ ∂(Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => rademacherMeasure),
        ¬∃ μ, 1 * (Fintype.card (ι n) : ℝ) <
          ‖(WithLp.toLp 2 (ξ μ) : EuclideanSpace ℝ (ι n))‖ ^ 2 := by
      have hae : ∀ᵐ ξ ∂(Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => rademacherMeasure),
          ∀ μ j, ξ μ j = 1 ∨ ξ μ j = -1 :=
        Measure.ae_pi_of_ae fun _ => ae_eq_one_or_eq_neg_one_pi_rademacherMeasure
      filter_upwards [hae] with ξ hξ
      rintro ⟨μ, hμ⟩
      have hsq : ‖(WithLp.toLp 2 (ξ μ) : EuclideanSpace ℝ (ι n))‖ ^ 2 = Fintype.card (ι n) := by
        have h1 := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (ξ μ) : EuclideanSpace ℝ (ι n))
        rw [h1]
        have h2 (j : ι n) : ‖ξ μ j‖ ^ 2 = 1 := by
          rcases hξ μ j with h | h <;> simp [h]
        simp only [h2, sum_const, card_univ, nsmul_eq_mul, mul_one]
      linarith
    rw [measureReal_def, measure_eq_zero_iff_ae_notMem.2 hzero, ENNReal.toReal_zero]
  have hinner (n : β) (ξ : κ n → ι n → ℝ) (μ ν : κ n) :
      ⟪(WithLp.toLp 2 (ξ μ) : EuclideanSpace ℝ (ι n)),
        WithLp.toLp 2 (fun j => d n ν j * ξ ν j)⟫ = ∑ j, ξ μ j * (d n ν j * ξ ν j) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    exact sum_congr rfl fun j _ => mul_comm _ _
  have hsoft' : Tendsto (fun n =>
      (Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => rademacherMeasure).real
        {ξ | ∃ ν ∈ (univ : Finset (κ n)), softmax (fun μ => lam *
          ⟪(WithLp.toLp 2 (ξ μ) : EuclideanSpace ℝ (ι n)),
            WithLp.toLp 2 (fun j => d n ν j * ξ ν j)⟫) ν ≤
          1 - exp (-(c₁ * Fintype.card (ι n)))}) l (𝓝 0) := by
    refine hsoft.congr fun n => ?_
    congr 1; ext ξ
    simp only [Set.mem_ofPred_eq, mem_univ, true_and, hinner]
  have hnorm_zero : Tendsto (fun n =>
      (Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => rademacherMeasure).real
        {ξ | ∃ μ, 1 * (Fintype.card (ι n) : ℝ) <
          ‖(WithLp.toLp 2 (ξ μ) : EuclideanSpace ℝ (ι n))‖ ^ 2}) l (𝓝 0) :=
    tendsto_const_nhds.congr fun n => (hnorm n).symm
  obtain ⟨c, hc, hlim⟩ := exists_tendsto_measureReal_exists_lt_norm_attentionUpdate_sub
    (E := fun n => EuclideanSpace ℝ (ι n))
    (P := fun n => Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => rademacherMeasure)
    (tendsto_natCast_atTop_atTop.comp hN) zero_le_one hc₁ (fun _ => univ)
    (fun n ξ μ => WithLp.toLp 2 (ξ μ))
    (fun n ξ ν => WithLp.toLp 2 (fun j => d n ν j * ξ ν j)) hnorm_zero hsoft'
  refine ⟨c, hc, hlim.congr fun n => ?_⟩
  refine congrArg _ (Set.ext fun ξ => ?_)
  exact ⟨fun ⟨ν, _, h⟩ => ⟨ν, h⟩, fun ⟨ν, h⟩ => ⟨ν, mem_univ ν, h⟩⟩

/-- **One attention step retrieves all Gaussian patterns.** If `|κ n| ≤ exp (a N)` eventually with
`a < log 2 / 4` and `λ ≥ 1`, then there exists `c > 0` such that one attention step moves every
pattern's cue (the pattern itself) to within `exp (-c N)` of the pattern, with probability tending
to `1`. -/
theorem exists_tendsto_measureReal_pi_exists_lt_norm_attentionUpdate_sub_gaussian
    {β : Type*} {l : Filter β} {κ ι : β → Type*} [∀ n, Fintype (κ n)] [∀ n, Fintype (ι n)]
    (hN : Tendsto (fun n => Fintype.card (ι n)) l atTop) {a : ℝ}
    (hκ : ∀ᶠ n in l, (Fintype.card (κ n) : ℝ) ≤ exp (a * Fintype.card (ι n)))
    {lam : ℝ} (hlam : 1 ≤ lam) (ha : a < log 2 / 4) :
    ∃ c > 0, Tendsto (fun n =>
      (Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => gaussianReal 0 1).real
        {ξ | ∃ ν, exp (-(c * Fintype.card (ι n))) <
          ‖attentionUpdate lam (fun μ => WithLp.toLp 2 (ξ μ)) (WithLp.toLp 2 (ξ ν)) -
            WithLp.toLp 2 (ξ ν)‖}) l (𝓝 0) := by
  obtain ⟨c₁, hc₁, hsoft⟩ :=
    exists_tendsto_measureReal_pi_exists_softmax_le_gaussian_of_one_le hN hκ hlam ha
  set b := max a 0
  set K := 4 * b + 4
  have hK : 0 ≤ K := by positivity
  have hnorm : Tendsto (fun n =>
      (Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => gaussianReal 0 1).real
        {ξ | ∃ μ, K * Fintype.card (ι n) <
          ‖(WithLp.toLp 2 (ξ μ) : EuclideanSpace ℝ (ι n))‖ ^ 2}) l (𝓝 0) := by
    have hexp0 : Tendsto (fun n => exp (-(1 / 2 : ℝ) * Fintype.card (ι n))) l (𝓝 0) :=
      tendsto_exp_atBot.comp ((tendsto_natCast_atTop_atTop.comp hN).const_mul_atTop_of_neg
        (by norm_num))
    refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hexp0
    filter_upwards [hκ] with n hκn
    set Q := Measure.pi fun _ : ι n => gaussianReal 0 1
    set P := Measure.pi fun _ : κ n => Q
    have hsingle (μ : κ n) : P.real {ξ | K * Fintype.card (ι n) <
        ‖(WithLp.toLp 2 (ξ μ) : EuclideanSpace ℝ (ι n))‖ ^ 2} ≤
        exp (-(b + 1 / 2) * Fintype.card (ι n)) := by
      have hsq_eq (y : ι n → ℝ) : ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (ι n))‖ ^ 2 =
          ∑ j, y j ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact sum_congr rfl fun j _ => by simp [sq_abs]
      have hmp := measurePreserving_eval (fun _ : κ n => Q) μ
      have hpre : P.real {ξ | K * Fintype.card (ι n) < ∑ j, ξ μ j ^ 2} =
          Q.real {y | K * Fintype.card (ι n) < ∑ j, y j ^ 2} := by
        have hm : MeasurableSet {y : ι n → ℝ | K * Fintype.card (ι n) < ∑ j, y j ^ 2} :=
          measurableSet_lt measurable_const (by fun_prop)
        rw [measureReal_def, measureReal_def,
          ← hmp.measure_preimage hm.nullMeasurableSet]
        rfl
      simp_rw [hsq_eq]
      rw [hpre]
      obtain ⟨hint, hle⟩ := integrable_exp_mul_sum_sq_pi_gaussianReal_and_le
        (ι := ι n) (t := 1 / 4) (by norm_num) (by norm_num)
      have hS : MeasurableSet {y : ι n → ℝ | K * Fintype.card (ι n) < ∑ j, y j ^ 2} :=
        measurableSet_lt measurable_const (by fun_prop)
      have hmarkov : Q.real {y | K * Fintype.card (ι n) < ∑ j, y j ^ 2} *
          exp ((1 / 4 : ℝ) * (K * Fintype.card (ι n))) ≤
          exp (2 * (1 / 4 : ℝ) * Fintype.card (ι n)) :=
        calc Q.real {y | K * Fintype.card (ι n) < ∑ j, y j ^ 2} *
                exp ((1 / 4 : ℝ) * (K * Fintype.card (ι n)))
            = ∫ _y in {y | K * Fintype.card (ι n) < ∑ j, y j ^ 2},
                exp ((1 / 4 : ℝ) * (K * Fintype.card (ι n))) ∂Q := by
              rw [setIntegral_const, smul_eq_mul]
          _ ≤ ∫ y in {y | K * Fintype.card (ι n) < ∑ j, y j ^ 2},
                exp ((1 / 4 : ℝ) * ∑ j, y j ^ 2) ∂Q :=
              setIntegral_mono_on (integrable_const _) hint.integrableOn hS fun y hy =>
                exp_le_exp.2 (by linarith [show K * Fintype.card (ι n) < ∑ j, y j ^ 2 from hy])
          _ ≤ ∫ y, exp ((1 / 4 : ℝ) * ∑ j, y j ^ 2) ∂Q :=
              setIntegral_le_integral hint (.of_forall fun _ => (exp_pos _).le)
          _ ≤ exp (2 * (1 / 4 : ℝ) * Fintype.card (ι n)) := hle
      rw [← le_div_iff₀ (exp_pos _), div_eq_mul_inv, ← exp_neg, ← exp_add] at hmarkov
      refine hmarkov.trans_eq ?_
      congr 1; dsimp [K]; ring
    have hunion := measureReal_le_card_mul_of_forall_exists (univ : Finset (κ n))
      (s := {ξ : κ n → ι n → ℝ | ∃ μ, K * Fintype.card (ι n) <
        ‖(WithLp.toLp 2 (ξ μ) : EuclideanSpace ℝ (ι n))‖ ^ 2})
      (t := fun μ => {ξ | K * Fintype.card (ι n) <
        ‖(WithLp.toLp 2 (ξ μ) : EuclideanSpace ℝ (ι n))‖ ^ 2})
      (fun _ ⟨μ, hμ⟩ => ⟨μ, mem_univ μ, hμ⟩) fun μ _ => hsingle μ
    rw [card_univ] at hunion
    have hκb : (Fintype.card (κ n) : ℝ) ≤ exp (b * Fintype.card (ι n)) :=
      hκn.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left a 0) (Nat.cast_nonneg _)))
    calc P.real {ξ | ∃ μ, K * Fintype.card (ι n) <
            ‖(WithLp.toLp 2 (ξ μ) : EuclideanSpace ℝ (ι n))‖ ^ 2}
        ≤ (Fintype.card (κ n) : ℝ) * exp (-(b + 1 / 2) * Fintype.card (ι n)) := hunion
      _ ≤ exp (b * Fintype.card (ι n)) * exp (-(b + 1 / 2) * Fintype.card (ι n)) := by gcongr
      _ = exp (-(1 / 2 : ℝ) * Fintype.card (ι n)) := by rw [← exp_add]; congr 1; ring
  have hinner (n : β) (ξ : κ n → ι n → ℝ) (μ ν : κ n) :
      ⟪(WithLp.toLp 2 (ξ μ) : EuclideanSpace ℝ (ι n)),
        WithLp.toLp 2 (ξ ν)⟫ = ∑ j, ξ μ j * ξ ν j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    exact sum_congr rfl fun j _ => mul_comm _ _
  have hsoft' : Tendsto (fun n =>
      (Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => gaussianReal 0 1).real
        {ξ | ∃ ν ∈ (univ : Finset (κ n)), softmax (fun μ => lam *
          ⟪(WithLp.toLp 2 (ξ μ) : EuclideanSpace ℝ (ι n)),
            WithLp.toLp 2 (ξ ν)⟫) ν ≤ 1 - exp (-(c₁ * Fintype.card (ι n)))}) l (𝓝 0) := by
    refine hsoft.congr fun n => ?_
    congr 1; ext ξ
    simp only [Set.mem_ofPred_eq, mem_univ, true_and, hinner]
  obtain ⟨c, hc, hlim⟩ := exists_tendsto_measureReal_exists_lt_norm_attentionUpdate_sub
    (E := fun n => EuclideanSpace ℝ (ι n))
    (P := fun n => Measure.pi fun _ : κ n => Measure.pi fun _ : ι n => gaussianReal 0 1)
    (tendsto_natCast_atTop_atTop.comp hN) hK hc₁ (fun _ => univ)
    (fun n ξ μ => WithLp.toLp 2 (ξ μ)) (fun n ξ ν => WithLp.toLp 2 (ξ ν)) hnorm hsoft'
  refine ⟨c, hc, hlim.congr fun n => ?_⟩
  refine congrArg _ (Set.ext fun ξ => ?_)
  exact ⟨fun ⟨ν, _, h⟩ => ⟨ν, h⟩, fun ⟨ν, h⟩ => ⟨ν, mem_univ ν, h⟩⟩

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.ExpNegUniformMoments
public import LeanMachineLearning.ForMathlib.Probability.Moments.RandomWeightedSum
public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The minimum coupling of uniform random variables

Let `X₁, …, X_R` (`R ≥ 1`) be i.i.d. uniform on `[0, 1]` and `m = min_ℓ X_ℓ`. Then
`V = 1 - (1 - m) ^ R` is again uniform on `[0, 1]` (`map_one_sub_pow_min_unif`). Coupling
`exp (-γ V)` with `∑_ℓ exp (-γ R X_ℓ)` on the same `X` shows that a weight `exp (-γ X)` and the sum
of `R` weights at scale `γ R` are close in `L¹` and `L²`
(`map_exp_neg_min_coupling_and_integral_abs_sub_le`): both are squeezed between
`exp (-γ R m)` and a function of `V` whose moments are explicit.

This is Lemma 7.6.9 of Talagrand's *Mean Field Models for Spin Glasses* (Vol. I), with explicit
constants and for every `γ > 0` (the book needs `γ ≥ 2` and uses a quantile coupling).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 7.6.9.
-/

@[expose] public section

open Finset MeasureTheory Real Set

namespace ProbabilityTheory

local notation "unifLaw" => (volume.restrict (Icc (0 : ℝ) 1))

local notation "weightLaw[" γ "]" =>
  Measure.map (fun x : ℝ => exp (-(γ * x))) (volume.restrict (Icc (0 : ℝ) 1))

/-- The uniform measure on `[0, 1]` is a probability measure. -/
private theorem isProbabilityMeasure_unifLaw : IsProbabilityMeasure unifLaw :=
  ⟨by simp⟩

/-- `unifLaw (Ioi x) = ENNReal.ofReal (1 - x)` for `x ∈ [0, 1]`. -/
private theorem unifLaw_Ioi {x : ℝ} (hx0 : 0 ≤ x) :
    unifLaw (Ioi x) = ENNReal.ofReal (1 - x) := by
  rw [Measure.restrict_apply measurableSet_Ioi, show Ioi x ∩ Icc 0 1 = Ioc x 1 by
    ext y; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]; constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, hx0.trans h1.le, h2⟩, Real.volume_Ioc]

/-- `unifLaw (Iic x) = ENNReal.ofReal x` for `x ∈ [0, 1]`. -/
private theorem unifLaw_Iic {x : ℝ} (hx1 : x ≤ 1) :
    unifLaw (Iic x) = ENNReal.ofReal x := by
  rw [Measure.restrict_apply measurableSet_Iic, show Iic x ∩ Icc 0 1 = Icc 0 x by
    ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]; constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hx1⟩, Real.volume_Icc, sub_zero]

/-- For i.i.d. uniform `[0, 1]` coordinates `x : Fin R → ℝ` (`R ≥ 1`), the transformation
`V(x) = 1 - (1 - min_ℓ x_ℓ)^R` is uniform on `[0, 1]`. -/
theorem map_one_sub_pow_min_unif {R : ℕ} (hR : 0 < R) :
    let _ : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
    let m : (Fin R → ℝ) → ℝ := fun x => univ.inf' univ_nonempty x
    Measure.map (fun x => 1 - (1 - m x) ^ R) (Measure.pi fun _ : Fin R => unifLaw) = unifLaw := by
  intro hne m
  have : IsProbabilityMeasure unifLaw := isProbabilityMeasure_unifLaw
  set P := Measure.pi fun _ : Fin R => unifLaw
  have hm_meas : Measurable m := measurable_min
  have hV_meas : Measurable (fun x : Fin R → ℝ => 1 - (1 - m x) ^ R) :=
    measurable_const.sub ((measurable_const.sub hm_meas).pow_const R)
  have : IsProbabilityMeasure (Measure.map (fun x => 1 - (1 - m x) ^ R) P) :=
    ⟨by rw [Measure.map_apply hV_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine Measure.ext_of_Iic _ _ fun v => ?_
  rw [Measure.map_apply hV_meas measurableSet_Iic]
  -- Support of `P` is `[0, 1]^R`
  have hbox : ∀ᵐ x ∂P, ∀ i : Fin R, x i ∈ Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin R => unifLaw) i).quasiMeasurePreserving.ae
      (ae_restrict_mem measurableSet_Icc)
  have hm_box : ∀ᵐ x ∂P, m x ∈ Icc (0 : ℝ) 1 := hbox.mono fun x hx =>
    ⟨(le_inf'_iff _ _).2 fun i _ => (hx i).1,
      (inf'_le _ (Finset.mem_univ ⟨0, hR⟩)).trans (hx ⟨0, hR⟩).2⟩
  have hV_box : ∀ᵐ x ∂P, 1 - (1 - m x) ^ R ∈ Icc (0 : ℝ) 1 := hm_box.mono fun x hx => by
    have h1 : 0 ≤ 1 - m x := sub_nonneg.2 hx.2
    have h2 : 1 - m x ≤ 1 := by linarith [hx.1]
    exact ⟨sub_nonneg.2 (pow_le_one₀ h1 h2), by linarith [pow_nonneg h1 R]⟩
  rcases lt_or_ge v 0 with hv | hv0
  · -- `v < 0`: both measures give 0
    have hL : P ((fun x => 1 - (1 - m x) ^ R) ⁻¹' Iic v) = 0 := by
      refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hV_box)
      simp only [Set.mem_preimage, Set.mem_Iic] at hx
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, not_and_or, not_le]
      exact Or.inl (hx.trans_lt hv)
    have hR0 : unifLaw (Iic v) = 0 := by
      rw [Measure.restrict_apply measurableSet_Iic, show Iic v ∩ Icc 0 1 = ∅ by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro h1 h2; linarith, measure_empty]
    rw [hL, hR0]
  · rcases le_or_gt v 1 with hv1 | hv1
    · -- `0 ≤ v ≤ 1`: compute via the complement `P(V > v) = P(∀ i, x i > 1 - (1 - v)^(1/R))`
      rw [unifLaw_Iic hv1]
      set t : ℝ := 1 - (1 - v) ^ ((R : ℝ)⁻¹) with ht
      have h1v0 : 0 ≤ 1 - v := sub_nonneg.2 hv1
      have h1v1 : 1 - v ≤ 1 := by linarith
      have ht0 : 0 ≤ t := by
        rw [ht, sub_nonneg]
        exact rpow_le_one h1v0 h1v1 (by positivity)
      have ht1 : t ≤ 1 := by
        rw [ht]; linarith [rpow_nonneg h1v0 ((R : ℝ)⁻¹)]
      have ht_pow : (1 - t) ^ R = 1 - v := by
        rw [ht, sub_sub_cancel, ← rpow_natCast, ← rpow_mul h1v0,
          inv_mul_cancel₀ (Nat.cast_ne_zero.2 hR.ne'), rpow_one]
      -- On `m x ∈ [0, 1]`, `1 - (1 - m x)^R > v ↔ m x > t ↔ ∀ i, x i > t`
      have hcompl_eq : P ((fun x => 1 - (1 - m x) ^ R) ⁻¹' Ioi v) =
          P (Set.univ.pi fun _ : Fin R => Ioi t) := by
        refine measure_congr ?_
        filter_upwards [hm_box] with x hx
        simp only [eq_iff_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_univ_pi]
        have h1m0 : 0 ≤ 1 - m x := sub_nonneg.2 hx.2
        have h1t0 : 0 ≤ 1 - t := sub_nonneg.2 ht1
        constructor
        · intro h i
          have hlt : (1 - m x) ^ R < (1 - t) ^ R := by linarith
          have hlt' : 1 - m x < 1 - t := by
            by_contra! hle
            exact hlt.not_ge (pow_le_pow_left₀ h1t0 hle R)
          exact (by linarith : t < m x).trans_le (inf'_le _ (Finset.mem_univ i))
        · intro hall
          have htm : t < m x := (lt_inf'_iff _).2 fun i _ => hall i
          have hlt : (1 - m x) ^ R < (1 - t) ^ R :=
            pow_lt_pow_left₀ (by linarith) h1m0 hR.ne'
          linarith
      have hprod : P (Set.univ.pi fun _ : Fin R => Ioi t) = ENNReal.ofReal (1 - v) := by
        rw [Measure.pi_pi]
        simp_rw [unifLaw_Ioi ht0, prod_const, card_univ, Fintype.card_fin,
          ← ENNReal.ofReal_pow (sub_nonneg.2 ht1), ht_pow]
      have hcompl : P ((fun x => 1 - (1 - m x) ^ R) ⁻¹' Iic v) +
          P ((fun x => 1 - (1 - m x) ^ R) ⁻¹' Ioi v) = 1 := by
        have hdisj : Disjoint (Iic v) (Ioi v) :=
          Set.disjoint_left.2 fun _ h1 h2 => not_lt.2 h1 h2
        rw [← measure_union (hdisj.preimage _) (hV_meas measurableSet_Ioi),
          ← Set.preimage_union, Iic_union_Ioi, Set.preimage_univ, measure_univ]
      rw [hcompl_eq, hprod] at hcompl
      have hsum : ENNReal.ofReal v + ENNReal.ofReal (1 - v) = 1 := by
        rw [← ENNReal.ofReal_add hv0 h1v0, add_sub_cancel, ENNReal.ofReal_one]
      exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (hcompl.trans hsum.symm)
    · -- `1 < v`: both measures give 1
      have hL : P ((fun x => 1 - (1 - m x) ^ R) ⁻¹' Iic v) = 1 := by
        rw [← measure_univ (μ := P)]
        refine measure_congr ?_
        filter_upwards [hV_box] with x hx
        simp only [eq_iff_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
        exact hx.2.trans hv1.le
      have hR1 : unifLaw (Iic v) = 1 := by
        rw [Measure.restrict_apply measurableSet_Iic,
          show Iic v ∩ Icc 0 1 = Icc (0 : ℝ) 1 by
            ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, and_iff_right_iff_imp]
            intro hy; exact hy.2.trans hv1.le, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
      rw [hL, hR1]

/-- **The minimum coupling (Talagrand, Lemma 7.6.9).**
Let `X₁, …, X_R` (`R ≥ 1`) be i.i.d. uniform on `[0, 1]` and `γ > 0`. Let
`m(x) = min_ℓ x_ℓ`, `V(x) = 1 - (1 - m(x))^R`, `Y(x) = exp (-γ V(x))`, and
`Y'(x) = ∑_ℓ exp (-γ R x_ℓ)`. Then:
1. `Y` has the law `weightLaw[γ]` of `exp (-γ X)`;
2. `E |Y - Y'| ≤ 2 / (γ (γ + 1))` (hence `≤ 2 / γ²`);
3. `E (Y - Y')² ≤ 9 / (4 γ²)`.

This holds for every `γ > 0` and `R ≥ 1` (the book requires `γ ≥ 2`), with explicit constants,
and avoids the quantile coupling and area-exchange argument. -/
theorem map_exp_neg_min_coupling_and_integral_abs_sub_le {R : ℕ} (hR : 0 < R) {γ : ℝ} (hγ : 0 < γ) :
    let _ : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
    let P := Measure.pi fun _ : Fin R => unifLaw
    let Y : (Fin R → ℝ) → ℝ := fun x => exp (-(γ * (1 - (1 - univ.inf' univ_nonempty x) ^ R)))
    let Y' : (Fin R → ℝ) → ℝ := fun x => ∑ l : Fin R, exp (-(γ * R * x l))
    Measure.map Y P = weightLaw[γ] ∧
      Integrable (fun x => |Y x - Y' x|) P ∧
      ∫ x, |Y x - Y' x| ∂P ≤ 2 / (γ * (γ + 1)) ∧
      Integrable (fun x => (Y x - Y' x) ^ 2) P ∧
      ∫ x, (Y x - Y' x) ^ 2 ∂P ≤ 9 / (4 * γ ^ 2) := by
  intro hne P Y Y'
  have : IsProbabilityMeasure unifLaw := isProbabilityMeasure_unifLaw
  set m : (Fin R → ℝ) → ℝ := fun x => univ.inf' univ_nonempty x with hm_def
  set V : (Fin R → ℝ) → ℝ := fun x => 1 - (1 - m x) ^ R with hV_def
  set bstar : (Fin R → ℝ) → ℝ := fun x => exp (-(γ * R * m x)) with hbstar_def
  have hm_meas : Measurable m := measurable_min
  have hV_meas : Measurable V := measurable_const.sub ((measurable_const.sub hm_meas).pow_const R)
  have hY_meas : Measurable Y := (measurable_const.mul hV_meas).neg.exp
  have hY'_meas : Measurable Y' :=
    Finset.measurable_sum _ fun l _ => (measurable_const.mul (measurable_pi_apply l)).neg.exp
  have hbstar_meas : Measurable bstar := (measurable_const.mul hm_meas).neg.exp
  -- Law of `V` is uniform on `[0, 1]`, hence law of `Y` is `weightLaw[γ]`
  have hV_law : Measure.map V P = unifLaw := map_one_sub_pow_min_unif hR
  have hY_law : Measure.map Y P = weightLaw[γ] := by
    have : Y = (fun v => exp (-(γ * v))) ∘ V := rfl
    rw [this, ← Measure.map_map (by fun_prop) hV_meas, hV_law]
  -- Support `[0, 1]^R` a.s.
  have hbox : ∀ᵐ x ∂P, ∀ i : Fin R, x i ∈ Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin R => unifLaw) i).quasiMeasurePreserving.ae
      (ae_restrict_mem measurableSet_Icc)
  have hm_box : ∀ᵐ x ∂P, m x ∈ Icc (0 : ℝ) 1 := hbox.mono fun x hx =>
    ⟨(le_inf'_iff _ _).2 fun i _ => (hx i).1,
      (inf'_le _ (Finset.mem_univ ⟨0, hR⟩)).trans (hx ⟨0, hR⟩).2⟩
  have hV_box : ∀ᵐ x ∂P, V x ∈ Icc (0 : ℝ) 1 := hm_box.mono fun x hx => by
    have h1 : 0 ≤ 1 - m x := sub_nonneg.2 hx.2
    have h2 : 1 - m x ≤ 1 := by linarith [hx.1]
    exact ⟨sub_nonneg.2 (pow_le_one₀ h1 h2), by linarith [pow_nonneg h1 R]⟩
  -- Pointwise bounds on `[0, 1]^R`
  have hY_bd : ∀ᵐ x ∂P, Y x ∈ Icc (0 : ℝ) 1 := hV_box.mono fun x hx =>
    ⟨(exp_pos _).le, exp_le_one_iff.2 (by nlinarith [hx.1])⟩
  have hY'_bd : ∀ᵐ x ∂P, Y' x ∈ Icc (0 : ℝ) R := hbox.mono fun x hx => by
    refine ⟨sum_nonneg fun l _ => (exp_pos _).le, ?_⟩
    calc ∑ l : Fin R, exp (-(γ * R * x l)) ≤ ∑ _l : Fin R, (1 : ℝ) :=
          sum_le_sum fun l _ => exp_le_one_iff.2 (neg_nonpos.2 (by
            have h1 := (hx l).1; positivity))
      _ = R := by simp
  have hbstar_bd : ∀ᵐ x ∂P, bstar x ∈ Icc (0 : ℝ) 1 := hm_box.mono fun x hx =>
    ⟨(exp_pos _).le, exp_le_one_iff.2 (neg_nonpos.2 (by have h1 := hx.1; positivity))⟩
  -- Integrability of all bounded functions
  have hY_int : Integrable Y P := Integrable.of_bound hY_meas.aestronglyMeasurable 1
    (hY_bd.mono fun x hx => by rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
  have hY'_int : Integrable Y' P := Integrable.of_bound hY'_meas.aestronglyMeasurable R
    (hY'_bd.mono fun x hx => by rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
  have hbstar_int : Integrable bstar P := Integrable.of_bound hbstar_meas.aestronglyMeasurable 1
    (hbstar_bd.mono fun x hx => by rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
  have hY'_sq_int : Integrable (fun x => Y' x ^ 2) P :=
    Integrable.of_bound (hY'_meas.pow_const 2).aestronglyMeasurable (R ^ 2)
      (hY'_bd.mono fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ hx.1 hx.2 2)
  have hbstar_sq_int : Integrable (fun x => bstar x ^ 2) P :=
    Integrable.of_bound (hbstar_meas.pow_const 2).aestronglyMeasurable 1
      (hbstar_bd.mono fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [hx.1, hx.2])
  have habs_int : Integrable (fun x => |Y x - Y' x|) P := (hY_int.sub hY'_int).abs
  have hsq_int : Integrable (fun x => (Y x - Y' x) ^ 2) P :=
    Integrable.of_bound ((hY_meas.sub hY'_meas).pow_const 2).aestronglyMeasurable ((1 + R : ℝ) ^ 2)
      ((hY_bd.and hY'_bd).mono fun x ⟨hy, hy'⟩ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have : |Y x - Y' x| ≤ 1 + R := by
          rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hy'.1, hy'.2]
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) this 2)
  -- Key pointwise comparison: `bstar x ≤ Y x`, `bstar x ≤ Y' x`, and `(1 - V x)^γ ≤ bstar x`
  have hkey_pt : ∀ᵐ x ∂P,
      bstar x ≤ Y x ∧ bstar x ≤ Y' x ∧ (1 - V x) ^ γ ≤ bstar x ∧
      (1 - V x) ^ (2 * γ) ≤ bstar x ^ 2 := by
    filter_upwards [hbox, hm_box, hV_box] with x hx hm hv
    have h1m0 : 0 ≤ 1 - m x := sub_nonneg.2 hm.2
    -- Bernoulli: `1 - R * m x ≤ (1 - m x)^R`, hence `V x ≤ R * m x`
    have hbern : 1 - (R : ℝ) * m x ≤ (1 - m x) ^ R := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -m x by linarith [hm.2]) R
      simpa [sub_eq_add_neg, mul_neg] using this
    have hVRm : V x ≤ R * m x := by rw [hV_def]; linarith
    have hb_le_Y : bstar x ≤ Y x := by
      refine exp_le_exp.2 ?_
      have : γ * V x ≤ γ * (R * m x) := mul_le_mul_of_nonneg_left hVRm hγ.le
      linarith
    -- `bstar x ≤ Y' x` since `m x = x l₀` for some `l₀`
    have hb_le_Y' : bstar x ≤ Y' x := by
      obtain ⟨l₀, -, hl₀⟩ := Finset.exists_mem_eq_inf' univ_nonempty x
      calc bstar x = exp (-(γ * R * x l₀)) := by rw [hbstar_def, hm_def, ← hl₀]
        _ ≤ ∑ l : Fin R, exp (-(γ * R * x l)) :=
            single_le_sum (f := fun l : Fin R => exp (-(γ * R * x l)))
              (fun l _ => (exp_pos _).le) (Finset.mem_univ l₀)
    -- `(1 - V x)^γ = (1 - m x)^(γ R) ≤ exp (-γ R m x) = bstar x`
    have hpow_le_b : (1 - V x) ^ γ ≤ bstar x := by
      have h1V : 1 - V x = (1 - m x) ^ R := by rw [hV_def]; ring
      rw [h1V, ← rpow_natCast (1 - m x) R, ← rpow_mul h1m0, hbstar_def]
      rcases eq_or_lt_of_le h1m0 with h0 | hpos
      · rw [← h0, zero_rpow (by positivity)]
        exact (exp_pos _).le
      · rw [rpow_def_of_pos hpos]
        refine exp_le_exp.2 ?_
        have hlog : log (1 - m x) ≤ -m x := by
          rw [log_le_iff_le_exp hpos]
          linarith [add_one_le_exp (-m x)]
        have hmul : log (1 - m x) * ((R : ℝ) * γ) ≤ (-m x) * ((R : ℝ) * γ) :=
          mul_le_mul_of_nonneg_right hlog (by positivity)
        linarith
    have hpow2_le_b2 : (1 - V x) ^ (2 * γ) ≤ bstar x ^ 2 := by
      have h1V0 : 0 ≤ 1 - V x := sub_nonneg.2 hv.2
      rw [show (2 * γ : ℝ) = γ * (2 : ℕ) by norm_num; ring, rpow_mul h1V0, rpow_natCast]
      exact pow_le_pow_left₀ (rpow_nonneg h1V0 γ) hpow_le_b 2
    exact ⟨hb_le_Y, hb_le_Y', hpow_le_b, hpow2_le_b2⟩
  -- Explicit expectations of `Y`, `Y'`, `Y'^2`, `(1 - V)^γ`, `(1 - V)^(2γ)`
  have hEY : ∫ x, Y x ∂P ≤ 1 / γ := by
    have : ∫ x, Y x ∂P = ∫ a, a ∂weightLaw[γ] := by
      rw [← hY_law]
      exact (integral_map hY_meas.aemeasurable (f := fun a : ℝ => a)
        measurable_id.aestronglyMeasurable).symm
    rw [this]
    exact integral_map_exp_neg_mul_le hγ
  have hEY' : ∫ x, Y' x ∂P ≤ 1 / γ := by
    have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 hR
    have h1 : ∀ l : Fin R, ∫ x, exp (-(γ * R * x l)) ∂P = ∫ a, a ∂weightLaw[γ * R] := fun l => by
      have hmp := measurePreserving_eval (fun _ : Fin R => unifLaw) l
      rw [integral_map (by fun_prop) (f := fun a : ℝ => a) measurable_id.aestronglyMeasurable,
        ← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by fun_prop)]
    have hint_l : ∀ l : Fin R, Integrable (fun x : Fin R → ℝ => exp (-(γ * R * x l))) P := fun l =>
      Integrable.of_bound
        ((measurable_const.mul (measurable_pi_apply l)).neg.exp).aestronglyMeasurable
        1 (hbox.mono fun x hx => by
          rw [Real.norm_eq_abs, abs_of_nonneg (exp_pos _).le, exp_le_one_iff]
          exact neg_nonpos.2 (by have h1 := (hx l).1; positivity))
    rw [show ∫ x, Y' x ∂P = ∑ l : Fin R, ∫ x, exp (-(γ * R * x l)) ∂P from
      integral_finsetSum _ fun l _ => hint_l l]
    simp_rw [h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (R : ℝ) * ∫ a, a ∂weightLaw[γ * R] ≤ (R : ℝ) * (1 / (γ * R)) :=
          mul_le_mul_of_nonneg_left (integral_map_exp_neg_mul_le (by positivity)) hR0.le
      _ = 1 / γ := by field_simp
  have hEpow : ∀ p : ℝ, 0 < p → ∫ x, (1 - V x) ^ p ∂P = 1 / (p + 1) := by
    intro p hp
    have hg_meas : Measurable (fun v : ℝ => (1 - v) ^ p) :=
      (measurable_const.sub measurable_id).pow_const p
    have hmap : ∫ x, (1 - V x) ^ p ∂P = ∫ v, (1 - v) ^ p ∂unifLaw := by
      rw [← hV_law, integral_map hV_meas.aemeasurable hg_meas.aestronglyMeasurable]
    rw [hmap, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_left (fun u => u ^ p) 1]
    simp only [sub_self, sub_zero]
    rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < p))]
    simp [zero_rpow (by linarith : p + 1 ≠ 0)]
  have hpow_int : ∀ p : ℝ, 0 < p → Integrable (fun x => (1 - V x) ^ p) P := fun p hp =>
    Integrable.of_bound (((measurable_const.sub hV_meas).pow_const p)).aestronglyMeasurable 1
      (hV_box.mono fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (sub_nonneg.2 hx.2) p)]
        exact rpow_le_one (sub_nonneg.2 hx.2) (by linarith [hx.1]) hp.le)
  have hEbstar : 1 / (γ + 1) ≤ ∫ x, bstar x ∂P := by
    rw [← hEpow γ hγ]
    exact integral_mono_ae (hpow_int γ hγ) hbstar_int (hkey_pt.mono fun _ h => h.2.2.1)
  have hEbstar2 : 1 / (2 * γ + 1) ≤ ∫ x, bstar x ^ 2 ∂P := by
    rw [← hEpow (2 * γ) (by positivity)]
    exact integral_mono_ae (hpow_int (2 * γ) (by positivity)) hbstar_sq_int
      (hkey_pt.mono fun _ h => h.2.2.2)
  -- First moment bound: `E |Y - Y'| ≤ E(Y - b*) + E(Y' - b*) ≤ 2 / (γ(γ+1))`
  have hL1 : ∫ x, |Y x - Y' x| ∂P ≤ 2 / (γ * (γ + 1)) := by
    have hpt_abs : ∀ᵐ x ∂P, |Y x - Y' x| ≤ (Y x - bstar x) + (Y' x - bstar x) :=
      hkey_pt.mono fun x ⟨h1, h2, _, _⟩ => by
        rw [abs_le]; constructor <;> linarith
    have hint_rhs1 : Integrable (fun x => Y x - bstar x) P := hY_int.sub hbstar_int
    have hint_rhs2 : Integrable (fun x => Y' x - bstar x) P := hY'_int.sub hbstar_int
    calc ∫ x, |Y x - Y' x| ∂P ≤ ∫ x, ((Y x - bstar x) + (Y' x - bstar x)) ∂P :=
          integral_mono_ae habs_int (hint_rhs1.add hint_rhs2) hpt_abs
      _ = (∫ x, Y x ∂P - ∫ x, bstar x ∂P) + (∫ x, Y' x ∂P - ∫ x, bstar x ∂P) := by
          rw [integral_add hint_rhs1 hint_rhs2, integral_sub hY_int hbstar_int,
            integral_sub hY'_int hbstar_int]
      _ ≤ (1 / γ - 1 / (γ + 1)) + (1 / γ - 1 / (γ + 1)) := by linarith
      _ = 2 / (γ * (γ + 1)) := by field_simp; ring
  -- Second moment of `Y'`: `E Y'^2 ≤ 1/(2γ) + 1/γ²` via `integral_sq_sum_mul_le`
  have hEY'2 : ∫ x, Y' x ^ 2 ∂P ≤ 1 / (2 * γ) + 1 / γ ^ 2 := by
    have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 hR
    set ε : Fin R → (Fin R → ℝ) → ℝ := fun l x => exp (-(γ * R * x l))
    have hεm : ∀ l, Measurable (ε l) := fun l =>
      (measurable_const.mul (measurable_pi_apply l)).neg.exp
    have hind : Pairwise fun k l : Fin R => IndepFun (ε k) (ε l) P :=
      fun k l hkl => (iIndepFun_pi (μ := fun _ : Fin R => unifLaw)
        (X := fun _ t => exp (-(γ * R * t)))
        fun _ => (by fun_prop : Measurable fun t : ℝ =>
          exp (-(γ * R * t))).aemeasurable).indepFun hkl
    have hL2 : ∀ l, MemLp (ε l) 2 P := fun l =>
      MemLp.of_bound (hεm l).aestronglyMeasurable 1 (hbox.mono fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (exp_pos _).le, exp_le_one_iff]
        exact neg_nonpos.2 (by have h1 := (hx l).1; positivity))
    have hlaw : ∀ l, Measure.map (ε l) P = weightLaw[γ * R] := fun l => by
      have hmp := measurePreserving_eval (fun _ : Fin R => unifLaw) l
      have hcomp : ε l = (fun t => exp (-(γ * R * t))) ∘ Function.eval l := rfl
      rw [hcomp, ← Measure.map_map (by fun_prop) hmp.measurable, hmp.map_eq]
    have hmean_eq : ∀ l, ∫ x, ε l x ∂P = ∫ a, a ∂weightLaw[γ * R] := fun l => by
      rw [← hlaw l]
      exact (integral_map (hεm l).aemeasurable (f := fun a : ℝ => a)
        measurable_id.aestronglyMeasurable).symm
    have hmean_le : ∫ a, a ∂weightLaw[γ * R] ≤ 1 / (γ * R) :=
      integral_map_exp_neg_mul_le (by positivity)
    have hmean_nn : 0 ≤ ∫ a, a ∂weightLaw[γ * R] := by
      rw [← hmean_eq ⟨0, hR⟩]
      exact integral_nonneg fun _ => (exp_pos _).le
    have hvar : ∀ l, Var[ε l; P] ≤ 1 / (2 * (γ * R)) := fun l => by
      refine (variance_le_expectation_sq (hεm l).aestronglyMeasurable).trans ?_
      have hsq_eq : ∫ x, (ε l ^ 2) x ∂P = ∫ a, a ^ 2 ∂weightLaw[γ * R] := by
        rw [← hlaw l, integral_map (hεm l).aemeasurable (by fun_prop)]
        rfl
      rw [hsq_eq]
      exact integral_sq_map_exp_neg_mul_le (by positivity)
    have hkey := integral_sq_sum_mul_le hind hL2 hmean_eq hvar (fun _ : Fin R => (1 : ℝ))
    simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hkey
    have hsq_m : (∫ a, a ∂weightLaw[γ * R]) ^ 2 ≤ (1 / (γ * R)) ^ 2 :=
      pow_le_pow_left₀ hmean_nn hmean_le 2
    calc ∫ x, Y' x ^ 2 ∂P ≤ 1 / (2 * (γ * R)) * R + (∫ a, a ∂weightLaw[γ * R]) ^ 2 * (R : ℝ) ^ 2 :=
          hkey
      _ ≤ 1 / (2 * (γ * R)) * R + (1 / (γ * R)) ^ 2 * (R : ℝ) ^ 2 := by gcongr
      _ = 1 / (2 * γ) + 1 / γ ^ 2 := by field_simp
  -- Second moment bound: `E (Y - Y')² ≤ E(Y - b*) + E(Y'² - b*²) ≤ 9 / (4 γ²)`
  have hL2 : ∫ x, (Y x - Y' x) ^ 2 ∂P ≤ 9 / (4 * γ ^ 2) := by
    have hpt_sq : ∀ᵐ x ∂P, (Y x - Y' x) ^ 2 ≤ (Y x - bstar x) + (Y' x ^ 2 - bstar x ^ 2) := by
      filter_upwards [hY_bd, hbstar_bd, hkey_pt] with x hY hB ⟨h1, h2, _, _⟩
      have hsub1 : (Y x - bstar x) ^ 2 ≤ Y x - bstar x := by nlinarith [hY.2, hB.1, h1]
      have hsub2 : (Y' x - bstar x) ^ 2 ≤ Y' x ^ 2 - bstar x ^ 2 := by nlinarith [hB.1, h2]
      have hcross : 0 ≤ (Y x - bstar x) * (Y' x - bstar x) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hcalc1 : 1 / γ - 1 / (γ + 1) ≤ 1 / γ ^ 2 := by
      rw [show 1 / γ - 1 / (γ + 1) = 1 / (γ * (γ + 1)) by field_simp; ring]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hcalc2 : 1 / (2 * γ) - 1 / (2 * γ + 1) ≤ 1 / (4 * γ ^ 2) := by
      rw [show 1 / (2 * γ) - 1 / (2 * γ + 1) = 1 / (2 * γ * (2 * γ + 1)) by field_simp; ring]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hint_rhs1 : Integrable (fun x => Y x - bstar x) P := hY_int.sub hbstar_int
    have hint_rhs2 : Integrable (fun x => Y' x ^ 2 - bstar x ^ 2) P := hY'_sq_int.sub hbstar_sq_int
    calc ∫ x, (Y x - Y' x) ^ 2 ∂P
        ≤ ∫ x, ((Y x - bstar x) + (Y' x ^ 2 - bstar x ^ 2)) ∂P :=
          integral_mono_ae hsq_int (hint_rhs1.add hint_rhs2) hpt_sq
      _ = (∫ x, Y x ∂P - ∫ x, bstar x ∂P) + (∫ x, Y' x ^ 2 ∂P - ∫ x, bstar x ^ 2 ∂P) := by
          rw [integral_add hint_rhs1 hint_rhs2, integral_sub hY_int hbstar_int,
            integral_sub hY'_sq_int hbstar_sq_int]
      _ ≤ (1 / γ - 1 / (γ + 1)) + (1 / (2 * γ) + 1 / γ ^ 2 - 1 / (2 * γ + 1)) := by linarith
      _ ≤ 1 / γ ^ 2 + (1 / (4 * γ ^ 2) + 1 / γ ^ 2) := by linarith
      _ = 9 / (4 * γ ^ 2) := by ring
  exact ⟨hY_law, habs_int, hL1, hsq_int, hL2⟩

end ProbabilityTheory

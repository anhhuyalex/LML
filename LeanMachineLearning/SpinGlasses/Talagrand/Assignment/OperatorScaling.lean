/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Empirical
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCost
public import LeanMachineLearning.ForMathlib.Probability.Moments.RandomWeightedSum
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.UniformCostWeights
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostEmpirical
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostQuadratic
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Operator scaling estimates for the assignment problem (Talagrand, Section 7.6)

We formalize the technical scaling estimates of Section 7.6 of Talagrand's
*Mean Field Models for Spin Glasses* (Volume I):

1. **Lemma 7.6.9 (minimum coupling, gate G7):** Given i.i.d. uniform `[0, 1]` random variables
   `X₁, …, X_R` (`R ≥ 1`), setting `m = min_ℓ X_ℓ` and `V = 1 - (1 - m)^R`, the variable `V` is
   uniform on `[0, 1]` and the coupled variables `Y = exp (-γ V)` and
   `Y' = ∑_ℓ exp (-γ R X_ℓ)` satisfy, for every `γ > 0`:
   * `E |Y - Y'| ≤ 2 / (γ (γ + 1)) ≤ 2 / γ²`,
   * `E (Y - Y')² ≤ 9 / (4 γ²)`.
2. **Proposition 7.6.8 (block repetition):** Repeating each term of `u : Fin M → [0, 1]` exactly
   `R` times and scaling `N` to `N * R` changes the law of `(∑ a_N(ℓ) u(ℓ))⁻¹` by at most
   `K(α, κ) / N` in the quadratic transport cost `Δ`.
3. **Proposition 7.6.7 (equal column count, repaired term I):** When `M = M'`, comparing
   `(∑ a_N(ℓ) u(ℓ))⁻¹` and `(∑ a_{N'}(ℓ) u'(ℓ))⁻¹` by coupling on the same uniforms `X_ℓ`
   splits into a weight-difference term `I` (repaired by expanding the square into diagonal and
   off-diagonal parts, avoiding the book's lost factor `M`) and a coefficient-difference term `II`
   (bounded by Proposition 7.4.5).
4. **Proposition 7.6.1 (general scaling comparison):** Combining Propositions 7.6.8 and 7.6.7
   by passing to `M * M'` columns, for any `N ≤ M ≤ κ N` and `N' ≤ M' ≤ κ N'`, `β ≤ α / 160`
   (in fact `β ≤ α / 96` in the three-term form).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 7.6,
  Propositions 7.6.1, 7.6.7, 7.6.8, and Lemma 7.6.9.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace SpinGlasses

local notation "unifLaw" => (volume.restrict (Icc (0 : ℝ) 1))

local notation "weightLaw[" γ "]" =>
  Measure.map (fun x : ℝ => exp (-(γ * x))) (volume.restrict (Icc (0 : ℝ) 1))

/-! ### Section 1: Minimum coupling (Talagrand, Lemma 7.6.9) -/

section MinCoupling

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

/-- **Talagrand, Lemma 7.6.9 (minimum coupling, gate G7).**
Let `X₁, …, X_R` (`R ≥ 1`) be i.i.d. uniform on `[0, 1]` and `γ > 0`. Let
`m(x) = min_ℓ x_ℓ`, `V(x) = 1 - (1 - m(x))^R`, `Y(x) = exp (-γ V(x))`, and
`Y'(x) = ∑_ℓ exp (-γ R x_ℓ)`. Then:
1. `Y` has the law `weightLaw[γ]` of `exp (-γ X)`;
2. `E |Y - Y'| ≤ 2 / (γ (γ + 1))` (hence `≤ 2 / γ²`);
3. `E (Y - Y')² ≤ 9 / (4 γ²)`.

This holds for every `γ > 0` and `R ≥ 1` (the book requires `γ ≥ 2`), with explicit constants,
and avoids the quantile coupling and area-exchange argument. -/
theorem lemma_7_6_9_minCoupling {R : ℕ} (hR : 0 < R) {γ : ℝ} (hγ : 0 < γ) :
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

end MinCoupling

/-! ### Section 2: Mean difference of uniform-cost weights and block repetition (Prop 7.6.8) -/

section WeightDiffAndBlockRepetition

/-- **Exact mean-difference bound for uniform-cost weights** (notes Section 4, refuting the
`N/N'` side claim of F9): for `0 < γ₁ ≤ γ₂`,
`0 ≤ E[exp (-γ₁ X) - exp (-γ₂ X)] ≤ 1 / γ₁ - 1 / γ₂`.
Indeed `g(γ) = (1 - exp (-γ)) / γ` has derivative `(γ e^{-γ} - 1 + e^{-γ}) / γ² ∈ [-1/γ², 0]`. -/
theorem integral_sub_exp_neg_mul_le {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (h12 : γ₁ ≤ γ₂) :
    0 ≤ ∫ x in (0 : ℝ)..1, (exp (-(γ₁ * x)) - exp (-(γ₂ * x))) ∧
      ∫ x in (0 : ℝ)..1, (exp (-(γ₁ * x)) - exp (-(γ₂ * x))) ≤ 1 / γ₁ - 1 / γ₂ := by
  have hγ₂ : 0 < γ₂ := hγ₁.trans_le h12
  have hcont₁ : Continuous fun x : ℝ => exp (-(γ₁ * x)) := by fun_prop
  have hcont₂ : Continuous fun x : ℝ => exp (-(γ₂ * x)) := by fun_prop
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..1, (exp (-(γ₁ * x)) - exp (-(γ₂ * x))) := by
    refine intervalIntegral.integral_nonneg zero_le_one fun x hx => ?_
    rw [sub_nonneg]
    exact exp_le_exp.2 (by nlinarith [hx.1])
  refine ⟨hnn, ?_⟩
  rw [intervalIntegral.integral_sub (hcont₁.intervalIntegrable _ _) (hcont₂.intervalIntegrable _ _),
    integral_exp_neg_mul hγ₁.ne', integral_exp_neg_mul hγ₂.ne']
  -- `(1 - e^{-γ₁})/γ₁ - (1 - e^{-γ₂})/γ₂ = (1/γ₁ - 1/γ₂) - (e^{-γ₁}/γ₁ - e^{-γ₂}/γ₂)`
  -- and `e^{-γ}/γ` is decreasing on `(0, ∞)`.
  have hdec : exp (-γ₂) / γ₂ ≤ exp (-γ₁) / γ₁ := by
    refine div_le_div₀ (exp_pos _).le (exp_le_exp.2 (by linarith)) hγ₁ h12
  have hrewrite : (1 - exp (-γ₁)) / γ₁ - (1 - exp (-γ₂)) / γ₂ =
      (1 / γ₁ - 1 / γ₂) - (exp (-γ₁) / γ₁ - exp (-γ₂) / γ₂) := by ring
  linarith

/-- Factoring a `lintegral` on `Measure.pi (fun _ => ν)` when `g` does not depend on coordinate
`k`: `∫⁻ x, f (x k) * g x = (∫⁻ y, f y ∂ν) * ∫⁻ x, g x ∂P`. -/
private theorem lintegral_pi_mul_of_update_eq
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (k : ι)
    {f : Ω → ℝ≥0∞} (hf : Measurable f) {g : (ι → Ω) → ℝ≥0∞} (hg : Measurable g)
    (hupd : ∀ x y, g (Function.update x k y) = g x) :
    ∫⁻ x, f (x k) * g x ∂(Measure.pi fun _ : ι => ν) =
      (∫⁻ y, f y ∂ν) * ∫⁻ x, g x ∂(Measure.pi fun _ : ι => ν) := by
  set P := Measure.pi fun _ : ι => ν
  have hmp := measurePreserving_update_pi (fun _ : ι => ν) k
  have hfg : Measurable (fun x : ι → Ω => f (x k) * g x) :=
    (hf.comp (measurable_pi_apply k)).mul hg
  rw [← hmp.lintegral_comp hfg,
    lintegral_prod (f := fun p : (ι → Ω) × Ω => f (Function.update p.1 k p.2 k) *
      g (Function.update p.1 k p.2)) (hfg.comp hmp.measurable).aemeasurable]
  have hinner : ∀ x : ι → Ω, ∫⁻ y, f (Function.update x k y k) * g (Function.update x k y) ∂ν =
      (∫⁻ y, f y ∂ν) * g x := fun x => by
    simp_rw [Function.update_self, hupd]
    exact lintegral_mul_const (g x) hf
  simp_rw [hinner]
  exact lintegral_const_mul _ hg

/-- Generic diagonal + off-diagonal second-moment bound for `(∑_k D (x k))^2 / (S x ^ 2 * S' x ^ 2)`
under an independent product measure `P = Measure.pi (fun _ : ι => ν)`.
Suppose `0 ≤ D` a.e. with `D, D^2 ∈ L^1(ν)`, and `S, S'` have lower bounds `S_k, S'_k`
(independent of coordinate `k`) and `S_{kl}, S'_{kl}` (independent of coordinates `k ≠ l`) with
`E [S_k^{-4}], E [S'_k^{-4}], E [S_{kl}^{-4}], E [S'_{kl}^{-4}] ≤ M4`.
Then
`∫⁻ x, ENNReal.ofReal ((∑ k, D (x k)) ^ 2 / (S x ^ 2 * S' x ^ 2)) ∂P ≤
  ENNReal.ofReal (|ι| * (∫ D^2 dν) * M4 + |ι|^2 * (∫ D dν)^2 * M4)`.

This single lemma handles both Proposition 7.6.7 (repaired term I) and Proposition 7.6.8. -/
theorem lintegral_sq_sum_div_sq_mul_sq_le_of_indep
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (D : Ω → ℝ) (hDm : Measurable D) (hD0 : ∀ᵐ y ∂ν, 0 ≤ D y)
    (hD1 : Integrable D ν) (hD2 : Integrable (fun y => D y ^ 2) ν)
    (S S' : (ι → Ω) → ℝ)
    {M4 : ℝ} (hM4 : 0 ≤ M4)
    (h1 : ∀ k : ι, ∃ (Sk Sk' : (ι → Ω) → ℝ),
      Measurable Sk ∧ Measurable Sk' ∧
      (∀ x y, Sk (Function.update x k y) = Sk x) ∧
      (∀ x y, Sk' (Function.update x k y) = Sk' x) ∧
      (∀ᵐ x ∂(Measure.pi fun _ : ι => ν), 0 < Sk x ∧ Sk x ≤ S x ∧ 0 < Sk' x ∧ Sk' x ≤ S' x) ∧
      Integrable (fun x => Sk x ^ (-4 : ℝ)) (Measure.pi fun _ : ι => ν) ∧
      Integrable (fun x => Sk' x ^ (-4 : ℝ)) (Measure.pi fun _ : ι => ν) ∧
      ∫ x, Sk x ^ (-4 : ℝ) ∂(Measure.pi fun _ : ι => ν) ≤ M4 ∧
      ∫ x, Sk' x ^ (-4 : ℝ) ∂(Measure.pi fun _ : ι => ν) ≤ M4)
    (h2 : ∀ k l : ι, k ≠ l → ∃ (Skl Skl' : (ι → Ω) → ℝ),
      Measurable Skl ∧ Measurable Skl' ∧
      (∀ x y, Skl (Function.update x k y) = Skl x) ∧
      (∀ x y, Skl (Function.update x l y) = Skl x) ∧
      (∀ x y, Skl' (Function.update x k y) = Skl' x) ∧
      (∀ x y, Skl' (Function.update x l y) = Skl' x) ∧
      (∀ᵐ x ∂(Measure.pi fun _ : ι => ν),
        0 < Skl x ∧ Skl x ≤ S x ∧ 0 < Skl' x ∧ Skl' x ≤ S' x) ∧
      Integrable (fun x => Skl x ^ (-4 : ℝ)) (Measure.pi fun _ : ι => ν) ∧
      Integrable (fun x => Skl' x ^ (-4 : ℝ)) (Measure.pi fun _ : ι => ν) ∧
      ∫ x, Skl x ^ (-4 : ℝ) ∂(Measure.pi fun _ : ι => ν) ≤ M4 ∧
      ∫ x, Skl' x ^ (-4 : ℝ) ∂(Measure.pi fun _ : ι => ν) ≤ M4) :
    let P := Measure.pi fun _ : ι => ν
    ∫⁻ x, ENNReal.ofReal ((∑ k : ι, D (x k)) ^ 2 / (S x ^ 2 * S' x ^ 2)) ∂P ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) * (∫ y, D y ^ 2 ∂ν) * M4 +
        (Fintype.card ι : ℝ) ^ 2 * (∫ y, D y ∂ν) ^ 2 * M4) := by
  intro P
  have hD0_pi : ∀ᵐ x ∂P, ∀ k : ι, 0 ≤ D (x k) := by
    rw [ae_all_iff]
    intro k
    exact (measurePreserving_eval (fun _ : ι => ν) k).quasiMeasurePreserving.ae hD0
  -- Helper: `1 / (a^2 * b^2) ≤ (a^{-4} + b^{-4}) / 2` for `a, b > 0`
  have hAMGM : ∀ {a b : ℝ}, 0 < a → 0 < b →
      (a ^ 2 * b ^ 2)⁻¹ ≤ (a ^ (-4 : ℝ) + b ^ (-4 : ℝ)) / 2 := fun {a b} ha hb => by
    have ha4 : a ^ (-4 : ℝ) = (a ^ 2)⁻¹ ^ 2 := by
      rw [rpow_neg ha.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast, inv_pow]; ring
    have hb4 : b ^ (-4 : ℝ) = (b ^ 2)⁻¹ ^ 2 := by
      rw [rpow_neg hb.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast, inv_pow]; ring
    rw [ha4, hb4, mul_inv]
    nlinarith [sq_nonneg ((a ^ 2)⁻¹ - (b ^ 2)⁻¹)]
  -- Helper: bound `∫⁻ x, ENNReal.ofReal ((A x ^ (-4) + B x ^ (-4)) / 2) ∂P ≤ ENNReal.ofReal M4`
  have hM4_bound : ∀ {A B : (ι → Ω) → ℝ},
      (∀ᵐ x ∂P, 0 < A x ∧ 0 < B x) →
      Integrable (fun x => A x ^ (-4 : ℝ)) P →
      Integrable (fun x => B x ^ (-4 : ℝ)) P →
      ∫ x, A x ^ (-4 : ℝ) ∂P ≤ M4 → ∫ x, B x ^ (-4 : ℝ) ∂P ≤ M4 →
      ∫⁻ x, ENNReal.ofReal ((A x ^ (-4 : ℝ) + B x ^ (-4 : ℝ)) / 2) ∂P ≤ ENNReal.ofReal M4 := by
    intro A B hpos hAint hBint hAle hBle
    have hsum_int : Integrable (fun x => (A x ^ (-4 : ℝ) + B x ^ (-4 : ℝ)) / 2) P :=
      (hAint.add hBint).div_const 2
    have hnn : ∀ᵐ x ∂P, 0 ≤ (A x ^ (-4 : ℝ) + B x ^ (-4 : ℝ)) / 2 :=
      hpos.mono fun x ⟨ha, hb⟩ => by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hsum_int hnn]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_div, integral_add hAint hBint]
    linarith
  -- Choose a measurable upper bound `G k l` for each term `D (x k) * D (x l) / (S^2 S'^2)`
  have hterm : ∀ k l : ι, ∃ G : (ι → Ω) → ℝ≥0∞,
      Measurable G ∧
      (∀ᵐ x ∂P, ENNReal.ofReal (D (x k) * D (x l) / (S x ^ 2 * S' x ^ 2)) ≤ G x) ∧
      ∫⁻ x, G x ∂P ≤ if k = l then ENNReal.ofReal ((∫ y, D y ^ 2 ∂ν) * M4)
        else ENNReal.ofReal ((∫ y, D y ∂ν) ^ 2 * M4) := by
    intro k l
    by_cases hkl : k = l
    · subst hkl
      obtain ⟨Sk, Sk', hSkm, hSk'm, hSk_u, hSk'_u, hSk_ae, hSk_int, hSk'_int, hSk_le, hSk'_le⟩ :=
        h1 k
      let g : (ι → Ω) → ℝ≥0∞ := fun x =>
        ENNReal.ofReal ((Sk x ^ (-4 : ℝ) + Sk' x ^ (-4 : ℝ)) / 2)
      have hgm : Measurable g :=
        (((hSkm.pow_const (-4 : ℝ)).add (hSk'm.pow_const (-4 : ℝ))).div_const 2).ennreal_ofReal
      refine ⟨fun x => ENNReal.ofReal (D (x k) ^ 2) * g x,
        ((hDm.comp (measurable_pi_apply k)).pow_const 2).ennreal_ofReal.mul hgm, ?_, ?_⟩
      · filter_upwards [hD0_pi, hSk_ae] with x hD ⟨hSk0, hSkS, hSk'0, hSk'S⟩
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← sq (D (x k)), div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hS2 : Sk x ^ 2 * Sk' x ^ 2 ≤ S x ^ 2 * S' x ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ hSk0.le hSkS 2) (pow_le_pow_left₀ hSk'0.le hSk'S 2)
            (sq_nonneg _) (sq_nonneg _)
        exact (inv_anti₀ (by positivity) hS2).trans (hAMGM hSk0 hSk'0)
      · simp only [↓reduceIte]
        rw [lintegral_pi_mul_of_update_eq ν k (hDm.pow_const 2).ennreal_ofReal hgm
          (fun x y => by simp only [g, hSk_u, hSk'_u])]
        rw [← ofReal_integral_eq_lintegral_ofReal hD2
          (Filter.Eventually.of_forall fun _ => sq_nonneg _),
          ENNReal.ofReal_mul (integral_nonneg fun _ => sq_nonneg _)]
        exact mul_le_mul_right (hM4_bound (hSk_ae.mono fun _ h => ⟨h.1, h.2.2.1⟩)
          hSk_int hSk'_int hSk_le hSk'_le) _
    · obtain ⟨Skl, Skl', hSklm, hSkl'm, hSkl_uk, hSkl_ul, hSkl'_uk, hSkl'_ul, hSkl_ae,
        hSkl_int, hSkl'_int, hSkl_le, hSkl'_le⟩ := h2 k l hkl
      let g : (ι → Ω) → ℝ≥0∞ := fun x =>
        ENNReal.ofReal ((Skl x ^ (-4 : ℝ) + Skl' x ^ (-4 : ℝ)) / 2)
      have hgm : Measurable g :=
        (((hSklm.pow_const (-4 : ℝ)).add (hSkl'm.pow_const (-4 : ℝ))).div_const 2).ennreal_ofReal
      refine ⟨fun x => ENNReal.ofReal (D (x k)) * (ENNReal.ofReal (D (x l)) * g x),
        (hDm.comp (measurable_pi_apply k)).ennreal_ofReal.mul
          ((hDm.comp (measurable_pi_apply l)).ennreal_ofReal.mul hgm), ?_, ?_⟩
      · filter_upwards [hD0_pi, hSkl_ae] with x hD ⟨hS0, hSS, hS'0, hS'S⟩
        rw [← mul_assoc, ← ENNReal.ofReal_mul (hD k),
          ← ENNReal.ofReal_mul (mul_nonneg (hD k) (hD l))]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hD k) (hD l))
        have hS2 : Skl x ^ 2 * Skl' x ^ 2 ≤ S x ^ 2 * S' x ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ hS0.le hSS 2) (pow_le_pow_left₀ hS'0.le hS'S 2)
            (sq_nonneg _) (sq_nonneg _)
        exact (inv_anti₀ (by positivity) hS2).trans (hAMGM hS0 hS'0)
      · simp only [hkl, ↓reduceIte]
        rw [lintegral_pi_mul_of_update_eq ν k hDm.ennreal_ofReal
          (g := fun x => ENNReal.ofReal (D (x l)) * g x)
          ((hDm.comp (measurable_pi_apply l)).ennreal_ofReal.mul hgm)
          (fun x y => by
            dsimp only [g]; rw [Function.update_of_ne (Ne.symm hkl), hSkl_uk, hSkl'_uk]),
          lintegral_pi_mul_of_update_eq ν l hDm.ennreal_ofReal hgm
          (fun x y => by dsimp only [g]; rw [hSkl_ul, hSkl'_ul])]
        rw [← ofReal_integral_eq_lintegral_ofReal hD1 hD0]
        have hED0 : 0 ≤ ∫ y, D y ∂ν := integral_nonneg_of_ae hD0
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hED0, sq, mul_assoc]
        exact mul_le_mul_right (mul_le_mul_right
          (hM4_bound (hSkl_ae.mono fun _ h => ⟨h.1, h.2.2.1⟩)
            hSkl_int hSkl'_int hSkl_le hSkl'_le) _) _
  choose G hGm hGae hGle using hterm
  have hpt : ∀ᵐ x ∂P,
      ENNReal.ofReal ((∑ k : ι, D (x k)) ^ 2 / (S x ^ 2 * S' x ^ 2)) ≤
        ∑ k : ι, ∑ l : ι, G k l x := by
    have hall : ∀ᵐ x ∂P, ∀ k l : ι,
        ENNReal.ofReal (D (x k) * D (x l) / (S x ^ 2 * S' x ^ 2)) ≤ G k l x := by
      rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro l; exact hGae k l
    filter_upwards [hD0_pi, hall] with x hD hG
    rw [sq, sum_mul_sum, sum_div]
    have hsum_eq : (∑ k : ι, ∑ l : ι, D (x k) * D (x l)) / (S x ^ 2 * S' x ^ 2) =
        ∑ k : ι, ∑ l : ι, D (x k) * D (x l) / (S x ^ 2 * S' x ^ 2) := by
      rw [sum_div]; exact sum_congr rfl fun k _ => sum_div _ _ _
    rw [← sum_div, hsum_eq,
      ENNReal.ofReal_sum_of_nonneg fun k _ => sum_nonneg fun l _ =>
        div_nonneg (mul_nonneg (hD k) (hD l)) (by positivity)]
    refine sum_le_sum fun k _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun l _ =>
      div_nonneg (mul_nonneg (hD k) (hD l)) (by positivity)]
    exact sum_le_sum fun l _ => hG k l
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_finsetSum _ fun k _ => Finset.measurable_sum _ fun l _ => hGm k l]
  have hsum_le : ∑ k : ι, ∫⁻ x, ∑ l : ι, G k l x ∂P ≤
      ∑ k : ι, ∑ l : ι,
        (if k = l then ENNReal.ofReal ((∫ y, D y ^ 2 ∂ν) * M4)
          else ENNReal.ofReal ((∫ y, D y ∂ν) ^ 2 * M4)) := by
    refine sum_le_sum fun k _ => ?_
    rw [lintegral_finsetSum _ fun l _ => hGm k l]
    exact sum_le_sum fun l _ => hGle k l
  refine hsum_le.trans ?_
  -- Split `if k = l` into diagonal (`card ι` terms) + off-diagonal (`≤ (card ι)^2` terms)
  have hsplit : ∀ k : ι,
      ∑ l : ι, (if k = l then ENNReal.ofReal ((∫ y, D y ^ 2 ∂ν) * M4)
        else ENNReal.ofReal ((∫ y, D y ∂ν) ^ 2 * M4)) ≤
        ENNReal.ofReal ((∫ y, D y ^ 2 ∂ν) * M4) +
          (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal ((∫ y, D y ∂ν) ^ 2 * M4) := fun k => by
    calc ∑ l : ι, (if k = l then ENNReal.ofReal ((∫ y, D y ^ 2 ∂ν) * M4)
            else ENNReal.ofReal ((∫ y, D y ∂ν) ^ 2 * M4))
        ≤ ∑ l : ι, ((if k = l then ENNReal.ofReal ((∫ y, D y ^ 2 ∂ν) * M4) else 0) +
            ENNReal.ofReal ((∫ y, D y ∂ν) ^ 2 * M4)) :=
          sum_le_sum fun l _ => by split_ifs <;> simp
      _ = ENNReal.ofReal ((∫ y, D y ^ 2 ∂ν) * M4) +
            (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal ((∫ y, D y ∂ν) ^ 2 * M4) := by
          rw [sum_add_distrib, sum_ite_eq, ite_eq_left (Finset.mem_univ k), sum_const, card_univ,
            nsmul_eq_mul]
  refine (sum_le_sum fun k _ => hsplit k).trans ?_
  rw [sum_add_distrib, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc]
  have h1nn : 0 ≤ (Fintype.card ι : ℝ) * (∫ y, D y ^ 2 ∂ν) * M4 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => sq_nonneg _)) hM4
  have h2nn : 0 ≤ (Fintype.card ι : ℝ) ^ 2 * (∫ y, D y ∂ν) ^ 2 * M4 :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hM4
  rw [ENNReal.ofReal_add h1nn h2nn, mul_assoc (Fintype.card ι : ℝ),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    mul_assoc ((Fintype.card ι : ℝ) ^ 2),
    ENNReal.ofReal_mul (sq_nonneg (Fintype.card ι : ℝ)),
    ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast, sq (Fintype.card ι : ℝ≥0∞)]

/-- **Negative fourth moment for a uniform-cost weighted sum** (helper for Propositions 7.6.7 and
7.6.8). For `γ ≥ 1`, `u : ι → [0, 1]`, `s > 0` with `s ≤ ∑ u` and `16 γ ≤ s`, writing
`S(x) = ∑ l, u l * exp (-(γ * x l))` under `P = Measure.pi (fun _ : ι => unifLaw)`:
`0 < S` a.e., `S^{-4}` is integrable, and `∫ S^{-4} ∂P ≤ 2 * (2 e γ / s)^4`. -/
private theorem integral_rpow_neg_four_unif_weighted_sum_le
    {ι : Type*} [Fintype ι] {γ : ℝ} (hγ : 1 ≤ γ) {u : ι → ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {s : ℝ} (hs : s ≤ ∑ l, u l) (hγs : 16 * γ ≤ s) :
    let P := Measure.pi fun _ : ι => unifLaw
    let S : (ι → ℝ) → ℝ := fun x => ∑ l, u l * exp (-(γ * x l))
    (∀ᵐ x ∂P, 0 < S x) ∧
      Integrable (fun x => S x ^ (-4 : ℝ)) P ∧
      ∫ x, S x ^ (-4 : ℝ) ∂P ≤ 2 * (2 * exp 1 * γ / s) ^ 4 := by
  intro P S
  have : IsProbabilityMeasure unifLaw := isProbabilityMeasure_unifLaw
  have : IsProbabilityMeasure weightLaw[γ] := isProbabilityMeasure_map_exp_neg_mul γ
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hθs : 8 ≤ (2 * γ)⁻¹ * s := by
    rw [← div_eq_inv_mul]; exact (le_div_iff₀ (by positivity)).2 (by linarith)
  have h01 : ∀ᵐ t ∂weightLaw[γ], t ∈ Icc (0 : ℝ) 1 :=
    (ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ ht => ⟨(exp_pos (-γ)).le.trans ht.1, ht.2⟩
  obtain ⟨hpos_w, hint_w, hle_w⟩ := integral_rpow_neg_sum_mul_pi_le (ι := ι) h01
    (by positivity : (0 : ℝ) ≤ (2 * γ)⁻¹)
    (fun t ht => integral_exp_neg_mul_map_exp_neg_mul_le hγ ht) hu0 hu1 hs (q := 4)
    (by norm_num) (by linarith)
  -- Pushforward `P` along `φ x l = exp (-(γ * x l))` is `Measure.pi (fun _ => weightLaw[γ])`
  let φ : (ι → ℝ) → (ι → ℝ) := fun x l => exp (-(γ * x l))
  have hφm : Measurable φ := measurable_pi_iff.2 fun l =>
    (measurable_const.mul (measurable_pi_apply l)).neg.exp
  have hφ_map : Measure.map φ P = Measure.pi fun _ : ι => weightLaw[γ] := by
    rw [Measure.pi_map_pi fun _ =>
      (by fun_prop : Measurable fun t : ℝ => exp (-(γ * t))).aemeasurable]
  have hmp : MeasurePreserving φ P (Measure.pi fun _ : ι => weightLaw[γ]) := ⟨hφm, hφ_map⟩
  have hS_eq : S = (fun a : ι → ℝ => ∑ l, u l * a l) ∘ φ := rfl
  refine ⟨hmp.quasiMeasurePreserving.ae hpos_w, ?_, ?_⟩
  · exact hmp.integrable_comp_of_integrable hint_w
  · rw [show ∫ x, S x ^ (-4 : ℝ) ∂P = ∫ a, (∑ l, u l * a l) ^ (-4 : ℝ)
        ∂(Measure.pi fun _ : ι => weightLaw[γ]) from by
      rw [← hφ_map, integral_map hφm.aemeasurable (by fun_prop : Measurable fun a : ι → ℝ =>
        (∑ l, u l * a l) ^ (-4 : ℝ)).aestronglyMeasurable]]
    refine hle_w.trans_eq ?_
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]
    congr 2
    field_simp

/-- **Talagrand, Proposition 7.6.8 (block repetition).**
Given `γ ≥ 1`, `R ≥ 1`, and `u : Fin M → [0, 1]` with `s + 2 ≤ ∑ u` and `16 γ ≤ s`, let
`uRep : Fin M × Fin R → ℝ` repeat each `u(l)` `R` times (`uRep (l, r) = u l`). Then the laws of
`(∑_{l : Fin M} a_γ(l) u(l))⁻¹` and `(∑_{p : Fin M × Fin R} a_{γ R}(p) uRep(p))⁻¹` satisfy
`Δ(L₁, L₂) ≤ ENNReal.ofReal ((9 / 4 * M / γ^2 + 4 * M^2 / γ^4) * 2 * (2 e γ / s)^4)`.

With `γ = β N`, `M ≤ κ N`, `s = α N / 8` (so `γ / s = 8 β / α`), the right-hand side is at most
`K(α, κ) / N` (in fact `O(β² / N + 1 / N²)`). -/
theorem transportCost_edist_sq_inv_sum_blockRepeat_le
    {M R : ℕ} (hR : 0 < R) {γ : ℝ} (hγ : 1 ≤ γ)
    {u : Fin M → ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {s : ℝ} (hs : s + 2 ≤ ∑ l : Fin M, u l) (hγs : 16 * γ ≤ s) :
    let Q₁ := Measure.pi fun _ : Fin M => weightLaw[γ]
    let Q₂ := Measure.pi fun _ : Fin M × Fin R => weightLaw[γ * R]
    transportCost (fun x y : ℝ => edist x y ^ 2)
        (Q₁.map fun a => (∑ l : Fin M, a l * u l)⁻¹)
        (Q₂.map fun b => (∑ p : Fin M × Fin R, b p * u p.1)⁻¹) ≤
      ENNReal.ofReal (((9 / 4) * (M : ℝ) / γ ^ 2 + 4 * (M : ℝ) ^ 2 / γ ^ 4) *
        (2 * (2 * exp 1 * γ / s) ^ 4)) := by
  intro Q₁ Q₂
  have : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  have : IsProbabilityMeasure unifLaw := isProbabilityMeasure_unifLaw
  have : IsProbabilityMeasure weightLaw[γ] := isProbabilityMeasure_map_exp_neg_mul γ
  have : IsProbabilityMeasure weightLaw[γ * R] := isProbabilityMeasure_map_exp_neg_mul (γ * R)
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 hR
  set ν := Measure.pi fun _ : Fin R => unifLaw
  set P := Measure.pi fun _ : Fin M => ν
  -- Coupled weights `Y, Y' : (Fin R → ℝ) → ℝ` from Lemma 7.6.9
  let Y : (Fin R → ℝ) → ℝ := fun x => exp (-(γ * (1 - (1 - univ.inf' univ_nonempty x) ^ R)))
  let Y' : (Fin R → ℝ) → ℝ := fun x => ∑ r : Fin R, exp (-(γ * R * x r))
  have hYm : Measurable Y :=
    (measurable_const.mul
      (measurable_const.sub ((measurable_const.sub measurable_min).pow_const R))).neg.exp
  have hY'm : Measurable Y' :=
    Finset.measurable_sum _ fun r _ => (measurable_const.mul (measurable_pi_apply r)).neg.exp
  obtain ⟨hY_law, hD1_int, hD1_le, hD2_int, hD2_le⟩ := lemma_7_6_9_minCoupling hR hγ0
  -- Coupled sums `S, S' : (Fin M → Fin R → ℝ) → ℝ`
  let S : (Fin M → Fin R → ℝ) → ℝ := fun x => ∑ l : Fin M, Y (x l) * u l
  let S' : (Fin M → Fin R → ℝ) → ℝ := fun x => ∑ l : Fin M, Y' (x l) * u l
  have hSm : Measurable S :=
    Finset.measurable_sum _ fun l _ => (hYm.comp (measurable_pi_apply l)).mul measurable_const
  have hS'm : Measurable S' :=
    Finset.measurable_sum _ fun l _ => (hY'm.comp (measurable_pi_apply l)).mul measurable_const
  -- Marginal 1: `P.map (fun x => (S x)⁻¹) = Q₁.map (fun a => (∑ l, a l * u l)⁻¹)`
  have hS_law : P.map (fun x => (S x)⁻¹) = Q₁.map (fun a => (∑ l : Fin M, a l * u l)⁻¹) := by
    let Φ₁ : (Fin M → Fin R → ℝ) → (Fin M → ℝ) := fun x l => Y (x l)
    have hΦ₁m : Measurable Φ₁ := measurable_pi_iff.2 fun l => hYm.comp (measurable_pi_apply l)
    have hΦ₁_map : P.map Φ₁ = Q₁ := by
      rw [Measure.pi_map_pi fun _ => hYm.aemeasurable]
      congr 1; funext _; exact hY_law
    have hcomp : (fun x => (S x)⁻¹) = (fun a : Fin M → ℝ => (∑ l : Fin M, a l * u l)⁻¹) ∘ Φ₁ := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) hΦ₁m, hΦ₁_map]
  -- Marginal 2: `P.map (fun x => (S' x)⁻¹) = Q₂.map (fun b => (∑ p, b p * u p.1)⁻¹)`
  have hmp_e : MeasurePreserving (MeasurableEquiv.curry (Fin M) (Fin R) ℝ).symm P
      (Measure.pi fun _ : Fin M × Fin R => unifLaw) :=
    measurePreserving_curry_symm (fun (_ : Fin M) (_ : Fin R) => unifLaw)
  let Φ₂ : (Fin M → Fin R → ℝ) → (Fin M × Fin R → ℝ) :=
    fun x p => exp (-(γ * R * x p.1 p.2))
  have hΦ₂m : Measurable Φ₂ := measurable_pi_iff.2 fun p => by
    have hcoord : Measurable (fun x : Fin M → Fin R → ℝ => x p.1 p.2) :=
      (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
    exact (measurable_const.mul hcoord).neg.exp
  have hΦ₂_map : P.map Φ₂ = Q₂ := by
    let ψ : (Fin M × Fin R → ℝ) → (Fin M × Fin R → ℝ) := fun z p => exp (-(γ * R * z p))
    have hψm : Measurable ψ := measurable_pi_iff.2 fun p =>
      (measurable_const.mul (measurable_pi_apply p)).neg.exp
    have hcomp : Φ₂ = ψ ∘ (MeasurableEquiv.curry (Fin M) (Fin R) ℝ).symm := rfl
    rw [hcomp, ← Measure.map_map hψm hmp_e.measurable, hmp_e.map_eq,
      Measure.pi_map_pi fun _ => (by fun_prop : Measurable fun t : ℝ =>
        exp (-(γ * R * t))).aemeasurable]
  have hS'_eq : ∀ x, S' x = ∑ p : Fin M × Fin R, Φ₂ x p * u p.1 := fun x => by
    simp only [S', Y', Φ₂, sum_mul, Fintype.sum_prod_type]
  have hS'_law : P.map (fun x => (S' x)⁻¹) =
      Q₂.map (fun b => (∑ p : Fin M × Fin R, b p * u p.1)⁻¹) := by
    have hcomp : (fun x => (S' x)⁻¹) =
        (fun b : Fin M × Fin R → ℝ => (∑ p : Fin M × Fin R, b p * u p.1)⁻¹) ∘ Φ₂ := by
      funext x; exact congrArg Inv.inv (hS'_eq x)
    rw [hcomp, ← Measure.map_map (by fun_prop) hΦ₂m, hΦ₂_map]
  -- Apply `transportCost_le_lintegral` to the coupling `(S⁻¹, S'⁻¹)`
  refine (transportCost_le_lintegral (P := P) (X := fun x => (S x)⁻¹) (Y := fun x => (S' x)⁻¹)
    ⟨(hSm.inv).aemeasurable, hS_law⟩ ⟨(hS'm.inv).aemeasurable, hS'_law⟩
    (measurable_edist.pow_const 2)).trans ?_
  -- Set up negative-fourth-moment helpers for `S` and `S'` with 1 or 2 blocks removed
  set M4 : ℝ := 2 * (2 * exp 1 * γ / s) ^ 4 with hM4_def
  have hM4_nn : 0 ≤ M4 := by positivity
  -- Helper for `v : Fin M → [0, 1]` with `s ≤ ∑ v`
  have hS_neg4 : ∀ v : Fin M → ℝ, 0 ≤ v → v ≤ 1 → s ≤ ∑ l, v l →
      (∀ᵐ x ∂P, 0 < ∑ l, Y (x l) * v l) ∧
      Integrable (fun x => (∑ l, Y (x l) * v l) ^ (-4 : ℝ)) P ∧
      ∫ x, (∑ l, Y (x l) * v l) ^ (-4 : ℝ) ∂P ≤ M4 := by
    intro v hv0 hv1 hsv
    let Φ₁ : (Fin M → Fin R → ℝ) → (Fin M → ℝ) := fun x l => Y (x l)
    have hΦ₁m : Measurable Φ₁ := measurable_pi_iff.2 fun l => hYm.comp (measurable_pi_apply l)
    have hΦ₁_map : P.map Φ₁ = Q₁ := by
      rw [Measure.pi_map_pi fun _ => hYm.aemeasurable]
      congr 1; funext _; exact hY_law
    have hmp₁ : MeasurePreserving Φ₁ P Q₁ := ⟨hΦ₁m, hΦ₁_map⟩
    have h01 : ∀ᵐ t ∂weightLaw[γ], t ∈ Icc (0 : ℝ) 1 :=
      (ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ ht => ⟨(exp_pos (-γ)).le.trans ht.1, ht.2⟩
    have hθs : 8 ≤ (2 * γ)⁻¹ * s := by
      rw [← div_eq_inv_mul]; exact (le_div_iff₀ (by positivity)).2 (by linarith)
    obtain ⟨hpos_w, hint_w, hle_w⟩ := integral_rpow_neg_sum_mul_pi_le (ι := Fin M) h01
      (by positivity : (0 : ℝ) ≤ (2 * γ)⁻¹)
      (fun t ht => integral_exp_neg_mul_map_exp_neg_mul_le hγ ht) hv0 hv1 hsv (q := 4)
      (by norm_num) (by linarith)
    have hcomm : ∀ a : Fin M → ℝ, ∑ l, a l * v l = ∑ l, v l * a l := fun a =>
      sum_congr rfl fun l _ => mul_comm _ _
    refine ⟨(hmp₁.quasiMeasurePreserving.ae hpos_w).mono fun x hx => by rwa [hcomm (Φ₁ x)], ?_, ?_⟩
    · exact (hmp₁.integrable_comp_of_integrable hint_w).congr
        (Filter.Eventually.of_forall fun x => by simp only [Function.comp_apply, Φ₁, hcomm])
    · rw [show ∫ x, (∑ l, Y (x l) * v l) ^ (-4 : ℝ) ∂P =
          ∫ a, (∑ l, v l * a l) ^ (-4 : ℝ) ∂Q₁ from by
        rw [← hΦ₁_map, integral_map hΦ₁m.aemeasurable
          (by fun_prop : Measurable fun a : Fin M → ℝ =>
            (∑ l, v l * a l) ^ (-4 : ℝ)).aestronglyMeasurable]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only [Φ₁, hcomm])]
      refine hle_w.trans_eq ?_
      rw [hM4_def, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]
      congr 2
      field_simp
  have hS'_neg4 : ∀ v : Fin M → ℝ, 0 ≤ v → v ≤ 1 → s ≤ ∑ l, v l →
      (∀ᵐ x ∂P, 0 < ∑ l, Y' (x l) * v l) ∧
      Integrable (fun x => (∑ l, Y' (x l) * v l) ^ (-4 : ℝ)) P ∧
      ∫ x, (∑ l, Y' (x l) * v l) ^ (-4 : ℝ) ∂P ≤ M4 := by
    intro v hv0 hv1 hsv
    have hmp₂ : MeasurePreserving Φ₂ P Q₂ := ⟨hΦ₂m, hΦ₂_map⟩
    have hγR : 1 ≤ γ * R := one_le_mul_of_one_le_of_one_le hγ (Nat.one_le_cast.2 hR)
    have h01 : ∀ᵐ t ∂weightLaw[γ * R], t ∈ Icc (0 : ℝ) 1 :=
      (ae_map_exp_neg_mul_mem_Icc (by positivity)).mono fun _ ht =>
        ⟨(exp_pos (-(γ * R))).le.trans ht.1, ht.2⟩
    have hv_sum : s * R ≤ ∑ p : Fin M × Fin R, v p.1 := by
      rw [Fintype.sum_prod_type]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_sum, mul_comm (R : ℝ)]
      exact mul_le_mul_of_nonneg_right hsv hR0.le
    have hθs : 8 ≤ (2 * (γ * R))⁻¹ * (s * R) := by
      rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      nlinarith
    obtain ⟨hpos_w, hint_w, hle_w⟩ := integral_rpow_neg_sum_mul_pi_le (ι := Fin M × Fin R) h01
      (by positivity : (0 : ℝ) ≤ (2 * (γ * R))⁻¹)
      (fun t ht => integral_exp_neg_mul_map_exp_neg_mul_le hγR ht)
      (fun p => hv0 p.1) (fun p => hv1 p.1) hv_sum (q := 4) (by norm_num) (by linarith)
    have hsum_v : ∀ x : Fin M → Fin R → ℝ,
        ∑ l : Fin M, Y' (x l) * v l = ∑ p : Fin M × Fin R, v p.1 * Φ₂ x p := fun x => by
      simp only [Y', Φ₂, sum_mul, Fintype.sum_prod_type]
      exact sum_congr rfl fun l _ => sum_congr rfl fun r _ => mul_comm _ _
    refine ⟨(hmp₂.quasiMeasurePreserving.ae hpos_w).mono fun x hx => by rwa [hsum_v], ?_, ?_⟩
    · exact (hmp₂.integrable_comp_of_integrable hint_w).congr
        (Filter.Eventually.of_forall fun x => by simp only [Function.comp_apply, hsum_v])
    · rw [show ∫ x, (∑ l, Y' (x l) * v l) ^ (-4 : ℝ) ∂P =
          ∫ b, (∑ p : Fin M × Fin R, v p.1 * b p) ^ (-4 : ℝ) ∂Q₂ from by
        rw [← hΦ₂_map, integral_map hΦ₂m.aemeasurable
          (by fun_prop : Measurable fun b : Fin M × Fin R → ℝ =>
            (∑ p, v p.1 * b p) ^ (-4 : ℝ)).aestronglyMeasurable]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only [hsum_v])]
      refine hle_w.trans_eq ?_
      rw [hM4_def, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]
      congr 2
      field_simp
  -- Pointwise bound: `edist (S⁻¹) (S'⁻¹) ^ 2 ≤ ENNReal.ofReal ((∑ |Y - Y'|)^2 / (S^2 S'^2))`
  let D : (Fin R → ℝ) → ℝ := fun z => |Y z - Y' z|
  have hDm : Measurable D := continuous_abs.measurable.comp (hYm.sub hY'm)
  have hSpos : ∀ᵐ x ∂P, 0 < S x := (hS_neg4 u hu0 hu1 (by linarith)).1
  have hS'pos : ∀ᵐ x ∂P, 0 < S' x := (hS'_neg4 u hu0 hu1 (by linarith)).1
  have hpt_edist : ∀ᵐ x ∂P,
      edist ((S x)⁻¹) ((S' x)⁻¹) ^ 2 ≤
        ENNReal.ofReal ((∑ l : Fin M, D (x l)) ^ 2 / (S x ^ 2 * S' x ^ 2)) := by
    filter_upwards [hSpos, hS'pos] with x hS0 hS'0
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiff : (S x)⁻¹ - (S' x)⁻¹ = (S' x - S x) / (S x * S' x) := by
      field_simp
    rw [hdiff, div_pow, mul_pow]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have habs : |S' x - S x| ≤ ∑ l : Fin M, D (x l) := by
      rw [show S' x - S x = ∑ l : Fin M, (Y' (x l) - Y (x l)) * u l by
        simp only [S', S, ← sum_sub_distrib, sub_mul]]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
      rw [abs_mul, abs_of_nonneg (hu0 l), abs_sub_comm]
      exact mul_le_of_le_one_right (abs_nonneg _) (hu1 l)
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  refine (lintegral_mono_ae hpt_edist).trans ?_
  -- Apply `lintegral_sq_sum_div_sq_mul_sq_le_of_indep`
  have hY0 : ∀ l : Fin M, ∀ x : Fin M → Fin R → ℝ, 0 ≤ Y (x l) := fun _ _ => (exp_pos _).le
  have hY'0 : ∀ l : Fin M, ∀ x : Fin M → Fin R → ℝ, 0 ≤ Y' (x l) := fun _ _ =>
    sum_nonneg fun _ _ => (exp_pos _).le
  have hmain := lintegral_sq_sum_div_sq_mul_sq_le_of_indep ν D hDm
    (Filter.Eventually.of_forall fun _ => abs_nonneg _) hD1_int
    (hD2_int.congr (Filter.Eventually.of_forall fun z => (sq_abs _).symm))
    S S' hM4_nn
    (fun k => by
      let v := Function.update u k 0
      have hv0 : 0 ≤ v := fun j => by
        simp only [v, Function.update_apply]; split_ifs <;> [exact le_rfl; exact hu0 j]
      have hv1 : v ≤ 1 := fun j => by
        simp only [v, Function.update_apply]; split_ifs <;> [exact zero_le_one; exact hu1 j]
      have hsv : s ≤ ∑ j, v j := by
        have h1 : ∑ j, u j = ∑ j, v j + u k := by
          have := sum_update_zero_mul u (fun _ => (1 : ℝ)) k
          simp only [mul_one] at this; linarith
        have huk : u k ≤ 1 := hu1 k
        linarith
      obtain ⟨h1p, h1i, h1l⟩ := hS_neg4 v hv0 hv1 hsv
      obtain ⟨h2p, h2i, h2l⟩ := hS'_neg4 v hv0 hv1 hsv
      refine ⟨fun x => ∑ j, Y (x j) * v j, fun x => ∑ j, Y' (x j) * v j,
        Finset.measurable_sum _ fun j _ => (hYm.comp (measurable_pi_apply j)).mul measurable_const,
        Finset.measurable_sum _ fun j _ => (hY'm.comp (measurable_pi_apply j)).mul measurable_const,
        fun x y => sum_congr rfl fun j _ => by
          by_cases hjk : j = k
          · subst hjk; simp [v]
          · simp [Function.update_of_ne hjk],
        fun x y => sum_congr rfl fun j _ => by
          by_cases hjk : j = k
          · subst hjk; simp [v]
          · simp [Function.update_of_ne hjk],
        ?_, h1i, h2i, h1l, h2l⟩
      filter_upwards [h1p, h2p] with x hp1 hp2
      refine ⟨hp1, sum_le_sum fun j _ => ?_, hp2, sum_le_sum fun j _ => ?_⟩
      · by_cases hjk : j = k
        · subst hjk; simp only [v, Function.update_self, mul_zero]
          exact mul_nonneg (hY0 j x) (hu0 j)
        · simp only [v, Function.update_of_ne hjk, le_refl]
      · by_cases hjk : j = k
        · subst hjk; simp only [v, Function.update_self, mul_zero]
          exact mul_nonneg (hY'0 j x) (hu0 j)
        · simp only [v, Function.update_of_ne hjk, le_refl])
    (fun k l hkl => by
      let v := Function.update (Function.update u k 0) l 0
      have hvk : v k = 0 := by simp [v, Function.update_of_ne hkl]
      have hvl : v l = 0 := by simp [v]
      have hv0 : 0 ≤ v := fun j => by
        simp only [v, Function.update_apply]; split_ifs <;> first | exact le_rfl | exact hu0 j
      have hv1 : v ≤ 1 := fun j => by
        simp only [v, Function.update_apply]; split_ifs <;> first | exact zero_le_one | exact hu1 j
      have hsv : s ≤ ∑ j, v j := by
        have h1 : ∑ j, u j = ∑ j, v j + u k + u l := by
          have ha := sum_update_zero_mul u (fun _ => (1 : ℝ)) k
          have hb := sum_update_zero_mul (Function.update u k 0) (fun _ => (1 : ℝ)) l
          simp only [mul_one, Function.update_of_ne hkl.symm] at ha hb
          linarith
        have huk : u k ≤ 1 := hu1 k
        have hul : u l ≤ 1 := hu1 l
        linarith
      obtain ⟨h1p, h1i, h1l⟩ := hS_neg4 v hv0 hv1 hsv
      obtain ⟨h2p, h2i, h2l⟩ := hS'_neg4 v hv0 hv1 hsv
      refine ⟨fun x => ∑ j, Y (x j) * v j, fun x => ∑ j, Y' (x j) * v j,
        Finset.measurable_sum _ fun j _ => (hYm.comp (measurable_pi_apply j)).mul measurable_const,
        Finset.measurable_sum _ fun j _ => (hY'm.comp (measurable_pi_apply j)).mul measurable_const,
        fun x y => sum_congr rfl fun j _ => by
          by_cases hjk : j = k
          · subst hjk; simp [hvk]
          · simp [Function.update_of_ne hjk],
        fun x y => sum_congr rfl fun j _ => by
          by_cases hjl : j = l
          · subst hjl; simp [hvl]
          · simp [Function.update_of_ne hjl],
        fun x y => sum_congr rfl fun j _ => by
          by_cases hjk : j = k
          · subst hjk; simp [hvk]
          · simp [Function.update_of_ne hjk],
        fun x y => sum_congr rfl fun j _ => by
          by_cases hjl : j = l
          · subst hjl; simp [hvl]
          · simp [Function.update_of_ne hjl],
        ?_, h1i, h2i, h1l, h2l⟩
      filter_upwards [h1p, h2p] with x hp1 hp2
      refine ⟨hp1, sum_le_sum fun j _ => ?_, hp2, sum_le_sum fun j _ => ?_⟩
      · simp only [v, Function.update_apply]; split_ifs
        · simp only [mul_zero]; exact mul_nonneg (hY0 j x) (hu0 j)
        · simp only [mul_zero]; exact mul_nonneg (hY0 j x) (hu0 j)
        · exact le_rfl
      · simp only [v, Function.update_apply]; split_ifs
        · simp only [mul_zero]; exact mul_nonneg (hY'0 j x) (hu0 j)
        · simp only [mul_zero]; exact mul_nonneg (hY'0 j x) (hu0 j)
        · exact le_rfl)
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  simp only [Fintype.card_fin]
  have hD1_le' : ∫ z, D z ∂ν ≤ 2 / γ ^ 2 := hD1_le.trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith)
  have hD1_nn : 0 ≤ ∫ z, D z ∂ν := integral_nonneg fun _ => abs_nonneg _
  have hD2_le' : ∫ z, D z ^ 2 ∂ν ≤ 9 / (4 * γ ^ 2) := by
    simpa only [D, sq_abs] using hD2_le
  have hD1_sq : (∫ z, D z ∂ν) ^ 2 ≤ (2 / γ ^ 2) ^ 2 := pow_le_pow_left₀ hD1_nn hD1_le' 2
  calc (M : ℝ) * (∫ z, D z ^ 2 ∂ν) * M4 + (M : ℝ) ^ 2 * (∫ z, D z ∂ν) ^ 2 * M4
      ≤ (M : ℝ) * (9 / (4 * γ ^ 2)) * M4 + (M : ℝ) ^ 2 * (2 / γ ^ 2) ^ 2 * M4 := by gcongr
    _ = ((9 / 4) * (M : ℝ) / γ ^ 2 + 4 * (M : ℝ) ^ 2 / γ ^ 4) * M4 := by ring

end WeightDiffAndBlockRepetition

/-! ### Section 3: Equal column count (Proposition 7.6.7, repaired term I) -/

section EqualColumns

/-- **Talagrand, Proposition 7.6.7 (equal column count, repaired term I), scale-free form.**
Given `1 ≤ γ' ≤ γ`, `u, u' : Fin M → [0, 1]`, and `s > 0` with `s + 2 ≤ ∑ u`, `s + 2 ≤ ∑ u'`,
and `24 γ ≤ s`, let `Q = (weightLaw[γ])^M` and `Q' = (weightLaw[γ'])^M`. Then, writing
`d_mean = 1 / γ' - 1 / γ` and `M4 = 2 * (2 e γ / s)^4`,
```
Δ(L((∑ a_γ u)⁻¹), L((∑ a_{γ'} u')⁻¹))
  ≤ 2 * (M * d_mean + M^2 * d_mean^2) * M4
    + 2 * (4 * (2 e γ / s)^4 * (γ⁻² (∑ (u - u'))² + (2 γ)⁻¹ ∑ (u - u')²)
           + 80 * γ⁻² * (2 e γ / s)^6 * (∑ |u - u'|)²).
```
This repairs term I (notes Section 4, finding F9) by splitting `(∑ (a' - a) u')²` into diagonal
and off-diagonal parts, avoiding the book's lost factor `M`. -/
theorem transportCost_edist_sq_inv_sum_sameCard_le
    {M : ℕ} {γ γ' : ℝ} (hγ' : 1 ≤ γ') (hγ'γ : γ' ≤ γ)
    {u u' : Fin M → ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hu0' : 0 ≤ u') (hu1' : u' ≤ 1)
    {s : ℝ} (hs : s + 2 ≤ ∑ l : Fin M, u l) (hs' : s + 2 ≤ ∑ l : Fin M, u' l)
    (hγs : 24 * γ ≤ s) :
    let Q := Measure.pi fun _ : Fin M => weightLaw[γ]
    let Q' := Measure.pi fun _ : Fin M => weightLaw[γ']
    let d := 1 / γ' - 1 / γ
    let M4 := 2 * (2 * exp 1 * γ / s) ^ 4
    transportCost (fun x y : ℝ => edist x y ^ 2)
        (Q.map fun a => (∑ l : Fin M, a l * u l)⁻¹)
        (Q'.map fun a => (∑ l : Fin M, a l * u' l)⁻¹) ≤
      ENNReal.ofReal (2 * ((M : ℝ) * d * M4 + (M : ℝ) ^ 2 * d ^ 2 * M4) +
        2 * (4 * (2 * exp 1 * γ / s) ^ 4 *
              ((1 / γ) ^ 2 * (∑ l : Fin M, (u l - u' l)) ^ 2 +
                (1 / (2 * γ)) * ∑ l : Fin M, (u l - u' l) ^ 2) +
            80 * (1 / γ) ^ 2 * (2 * exp 1 * γ / s) ^ 6 *
              (∑ l : Fin M, |u l - u' l|) ^ 2)) := by
  intro Q Q' d M4
  have : IsProbabilityMeasure unifLaw := isProbabilityMeasure_unifLaw
  have : IsProbabilityMeasure weightLaw[γ] := isProbabilityMeasure_map_exp_neg_mul γ
  have : IsProbabilityMeasure weightLaw[γ'] := isProbabilityMeasure_map_exp_neg_mul γ'
  have hγ'0 : 0 < γ' := zero_lt_one.trans_le hγ'
  have hγ : 1 ≤ γ := hγ'.trans hγ'γ
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hs0 : 0 < s := by linarith
  have hM4_nn : 0 ≤ M4 := by positivity
  set P := Measure.pi fun _ : Fin M => unifLaw
  -- Couple both sums on the same uniform vector `x : Fin M → ℝ`
  let φ : (Fin M → ℝ) → (Fin M → ℝ) := fun x l => exp (-(γ * x l))
  let φ' : (Fin M → ℝ) → (Fin M → ℝ) := fun x l => exp (-(γ' * x l))
  have hφm : Measurable φ := measurable_pi_iff.2 fun l =>
    (measurable_const.mul (measurable_pi_apply l)).neg.exp
  have hφ'm : Measurable φ' := measurable_pi_iff.2 fun l =>
    (measurable_const.mul (measurable_pi_apply l)).neg.exp
  have hφ_map : P.map φ = Q := by
    rw [Measure.pi_map_pi fun _ =>
      (by fun_prop : Measurable fun t : ℝ => exp (-(γ * t))).aemeasurable]
  have hφ'_map : P.map φ' = Q' := by
    rw [Measure.pi_map_pi fun _ =>
      (by fun_prop : Measurable fun t : ℝ => exp (-(γ' * t))).aemeasurable]
  let S : (Fin M → ℝ) → ℝ := fun x => ∑ l : Fin M, u l * exp (-(γ * x l))
  let S' : (Fin M → ℝ) → ℝ := fun x => ∑ l : Fin M, u' l * exp (-(γ' * x l))
  let Stilde : (Fin M → ℝ) → ℝ := fun x => ∑ l : Fin M, u' l * exp (-(γ * x l))
  have hSm : Measurable S :=
    Finset.measurable_sum _ fun l _ =>
      measurable_const.mul (measurable_const.mul (measurable_pi_apply l)).neg.exp
  have hS'm : Measurable S' :=
    Finset.measurable_sum _ fun l _ =>
      measurable_const.mul (measurable_const.mul (measurable_pi_apply l)).neg.exp
  have hStm : Measurable Stilde :=
    Finset.measurable_sum _ fun l _ =>
      measurable_const.mul (measurable_const.mul (measurable_pi_apply l)).neg.exp
  have hS_law : P.map (fun x => (S x)⁻¹) = Q.map (fun a => (∑ l : Fin M, a l * u l)⁻¹) := by
    have hcomp : (fun x => (S x)⁻¹) = (fun a : Fin M → ℝ => (∑ l : Fin M, a l * u l)⁻¹) ∘ φ := by
      funext x; congr 1; exact sum_congr rfl fun l _ => mul_comm _ _
    rw [hcomp, ← Measure.map_map (by fun_prop) hφm, hφ_map]
  have hS'_law : P.map (fun x => (S' x)⁻¹) = Q'.map (fun a => (∑ l : Fin M, a l * u' l)⁻¹) := by
    have hcomp : (fun x => (S' x)⁻¹) = (fun a : Fin M → ℝ => (∑ l : Fin M, a l * u' l)⁻¹) ∘ φ' := by
      funext x; congr 1; exact sum_congr rfl fun l _ => mul_comm _ _
    rw [hcomp, ← Measure.map_map (by fun_prop) hφ'm, hφ'_map]
  -- Apply `transportCost_le_lintegral` to the coupling `(S⁻¹, S'⁻¹)`
  refine (transportCost_le_lintegral (P := P) (X := fun x => (S x)⁻¹) (Y := fun x => (S' x)⁻¹)
    ⟨hSm.inv.aemeasurable, hS_law⟩ ⟨hS'm.inv.aemeasurable, hS'_law⟩
    (measurable_edist.pow_const 2)).trans ?_
  -- Support `[0, 1]^M` a.s.
  have hbox : ∀ᵐ x ∂P, ∀ l : Fin M, x l ∈ Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro l
    exact (measurePreserving_eval (fun _ : Fin M => unifLaw) l).quasiMeasurePreserving.ae
      (ae_restrict_mem measurableSet_Icc)
  have hSpos : ∀ᵐ x ∂P, 0 < S x :=
    (integral_rpow_neg_four_unif_weighted_sum_le hγ hu0 hu1 (s := s) (by linarith) (by linarith)).1
  have hStpos : ∀ᵐ x ∂P, 0 < Stilde x :=
    (integral_rpow_neg_four_unif_weighted_sum_le hγ hu0' hu1'
      (s := s) (by linarith) (by linarith)).1
  have hSt_le_S' : ∀ᵐ x ∂P, Stilde x ≤ S' x := hbox.mono fun x hx =>
    sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
      (exp_le_exp.2 (by nlinarith [(hx l).1])) (hu0' l)
  -- Split `edist (S⁻¹) (S'⁻¹)^2 ≤ 2 * I_pt + 2 * II_pt`
  let D : ℝ → ℝ := fun t => exp (-(γ' * t)) - exp (-(γ * t))
  have hDm : Measurable D :=
    (measurable_const.mul measurable_id).neg.exp.sub (measurable_const.mul measurable_id).neg.exp
  have hD_box : ∀ᵐ t ∂unifLaw, D t ∈ Icc (0 : ℝ) 1 :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => by
      refine ⟨sub_nonneg.2 (exp_le_exp.2 (by nlinarith [ht.1])), ?_⟩
      have h1 : exp (-(γ' * t)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [ht.1])
      linarith [exp_pos (-(γ * t))]
  have hpt_split : ∀ᵐ x ∂P,
      edist ((S x)⁻¹) ((S' x)⁻¹) ^ 2 ≤
        2 * ENNReal.ofReal ((∑ l : Fin M, D (x l)) ^ 2 / (S x ^ 2 * S' x ^ 2)) +
        2 * ENNReal.ofReal ((∑ l : Fin M, (u l - u' l) * exp (-(γ * x l))) ^ 2 /
          (S x ^ 2 * Stilde x ^ 2)) := by
    filter_upwards [hbox, hSpos, hStpos, hSt_le_S'] with x hx hS0 hSt0 hStS'
    have hS'0 : 0 < S' x := hSt0.trans_le hStS'
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiff : (S x)⁻¹ - (S' x)⁻¹ = (S' x - S x) / (S x * S' x) := by field_simp
    rw [hdiff, div_pow, mul_pow]
    have hsplit_num : S' x - S x =
        ∑ l : Fin M, D (x l) * u' l - ∑ l : Fin M, (u l - u' l) * exp (-(γ * x l)) := by
      simp only [S', S, D, ← sum_sub_distrib]; refine sum_congr rfl fun l _ => by ring
    have hsq_le : (S' x - S x) ^ 2 ≤
        2 * (∑ l : Fin M, D (x l) * u' l) ^ 2 +
          2 * (∑ l : Fin M, (u l - u' l) * exp (-(γ * x l))) ^ 2 := by
      rw [hsplit_num]
      nlinarith [sq_nonneg ((∑ l : Fin M, D (x l) * u' l) +
        ∑ l : Fin M, (u l - u' l) * exp (-(γ * x l)))]
    have hD_le : (∑ l : Fin M, D (x l) * u' l) ^ 2 ≤ (∑ l : Fin M, D (x l)) ^ 2 := by
      have hnn : ∀ l : Fin M, 0 ≤ D (x l) := fun l =>
        sub_nonneg.2 (exp_le_exp.2 (by nlinarith [(hx l).1]))
      exact pow_le_pow_left₀ (sum_nonneg fun l _ => mul_nonneg (hnn l) (hu0' l))
        (sum_le_sum fun l _ => mul_le_of_le_one_right (hnn l) (hu1' l)) 2
    have hdenom : S x ^ 2 * Stilde x ^ 2 ≤ S x ^ 2 * S' x ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hSt0.le hStS' 2) (sq_nonneg _)
    calc (S' x - S x) ^ 2 / (S x ^ 2 * S' x ^ 2)
        ≤ (2 * (∑ l : Fin M, D (x l) * u' l) ^ 2 +
            2 * (∑ l : Fin M, (u l - u' l) * exp (-(γ * x l))) ^ 2) / (S x ^ 2 * S' x ^ 2) :=
          div_le_div_of_nonneg_right hsq_le (by positivity)
      _ = 2 * ((∑ l : Fin M, D (x l) * u' l) ^ 2 / (S x ^ 2 * S' x ^ 2)) +
            2 * ((∑ l : Fin M, (u l - u' l) * exp (-(γ * x l))) ^ 2 / (S x ^ 2 * S' x ^ 2)) := by
          ring
      _ ≤ 2 * ((∑ l : Fin M, D (x l)) ^ 2 / (S x ^ 2 * S' x ^ 2)) +
            2 * ((∑ l : Fin M, (u l - u' l) * exp (-(γ * x l))) ^ 2 /
              (S x ^ 2 * Stilde x ^ 2)) := by
          gcongr
  refine (lintegral_mono_ae hpt_split).trans ?_
  have hI_meas : Measurable fun x : Fin M → ℝ =>
      ENNReal.ofReal ((∑ l : Fin M, D (x l)) ^ 2 / (S x ^ 2 * S' x ^ 2)) :=
    (((Finset.measurable_sum _ fun l _ => hDm.comp (measurable_pi_apply l)).pow_const 2).div
      ((hSm.pow_const 2).mul (hS'm.pow_const 2))).ennreal_ofReal
  have hII_meas : Measurable fun x : Fin M → ℝ =>
      ENNReal.ofReal ((∑ l : Fin M, (u l - u' l) * exp (-(γ * x l))) ^ 2 /
        (S x ^ 2 * Stilde x ^ 2)) :=
    (((Finset.measurable_sum _ fun l _ => measurable_const.mul
      (measurable_const.mul (measurable_pi_apply l)).neg.exp).pow_const 2).div
      ((hSm.pow_const 2).mul (hStm.pow_const 2))).ennreal_ofReal
  rw [lintegral_add_left (hI_meas.const_mul 2), lintegral_const_mul 2 hI_meas,
    lintegral_const_mul 2 hII_meas]
  -- Term I: apply `lintegral_sq_sum_div_sq_mul_sq_le_of_indep`
  have hD1_int : Integrable D unifLaw := Integrable.of_bound hDm.aestronglyMeasurable 1
    (hD_box.mono fun t ht => by rw [Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2)
  have hD2_int : Integrable (fun t => D t ^ 2) unifLaw :=
    Integrable.of_bound (hDm.pow_const 2).aestronglyMeasurable 1
      (hD_box.mono fun t ht => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith [ht.1, ht.2])
  have hED_le : ∫ t, D t ∂unifLaw ≤ d := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact (integral_sub_exp_neg_mul_le hγ'0 hγ'γ).2
  have hED_nn : 0 ≤ ∫ t, D t ∂unifLaw := integral_nonneg_of_ae (hD_box.mono fun _ h => h.1)
  have hED2_le : ∫ t, D t ^ 2 ∂unifLaw ≤ d := by
    calc ∫ t, D t ^ 2 ∂unifLaw ≤ ∫ t, D t ∂unifLaw :=
          integral_mono_ae hD2_int hD1_int (hD_box.mono fun t ht => by nlinarith [ht.1, ht.2])
      _ ≤ d := hED_le
  have htermI : ∫⁻ x, ENNReal.ofReal ((∑ l : Fin M, D (x l)) ^ 2 / (S x ^ 2 * S' x ^ 2)) ∂P ≤
      ENNReal.ofReal ((M : ℝ) * d * M4 + (M : ℝ) ^ 2 * d ^ 2 * M4) := by
    have hmain := lintegral_sq_sum_div_sq_mul_sq_le_of_indep unifLaw D hDm
      (hD_box.mono fun _ h => h.1) hD1_int hD2_int S S' hM4_nn
      (fun k => by
        let v := Function.update u k 0
        let v' := Function.update u' k 0
        have hv0 : 0 ≤ v := fun j => by
          simp only [v, Function.update_apply]; split_ifs <;> [exact le_rfl; exact hu0 j]
        have hv1 : v ≤ 1 := fun j => by
          simp only [v, Function.update_apply]; split_ifs <;> [exact zero_le_one; exact hu1 j]
        have hv0' : 0 ≤ v' := fun j => by
          simp only [v', Function.update_apply]; split_ifs <;> [exact le_rfl; exact hu0' j]
        have hv1' : v' ≤ 1 := fun j => by
          simp only [v', Function.update_apply]; split_ifs <;> [exact zero_le_one; exact hu1' j]
        have hsv : s ≤ ∑ j, v j := by
          have h1 := sum_update_zero_mul u (fun _ => (1 : ℝ)) k
          simp only [mul_one] at h1; have huk : u k ≤ 1 := hu1 k; linarith
        have hsv' : s ≤ ∑ j, v' j := by
          have h1 := sum_update_zero_mul u' (fun _ => (1 : ℝ)) k
          simp only [mul_one] at h1; have huk : u' k ≤ 1 := hu1' k; linarith
        obtain ⟨h1p, h1i, h1l⟩ :=
          integral_rpow_neg_four_unif_weighted_sum_le hγ hv0 hv1 hsv (by linarith)
        obtain ⟨h2p, h2i, h2l⟩ :=
          integral_rpow_neg_four_unif_weighted_sum_le hγ hv0' hv1' hsv' (by linarith)
        refine ⟨fun x => ∑ j, v j * exp (-(γ * x j)), fun x => ∑ j, v' j * exp (-(γ * x j)),
          Finset.measurable_sum _ fun j _ =>
            measurable_const.mul (measurable_const.mul (measurable_pi_apply j)).neg.exp,
          Finset.measurable_sum _ fun j _ =>
            measurable_const.mul (measurable_const.mul (measurable_pi_apply j)).neg.exp,
          fun x y => sum_congr rfl fun j _ => by
            by_cases hjk : j = k
            · subst hjk; simp [v]
            · simp [Function.update_of_ne hjk],
          fun x y => sum_congr rfl fun j _ => by
            by_cases hjk : j = k
            · subst hjk; simp [v']
            · simp [Function.update_of_ne hjk],
          ?_, h1i, h2i, h1l, h2l⟩
        filter_upwards [hbox, h1p, h2p] with x hx hp1 hp2
        refine ⟨hp1, sum_le_sum fun j _ => ?_, hp2, sum_le_sum fun j _ => ?_⟩
        · by_cases hjk : j = k
          · subst hjk; simp only [v, Function.update_self, zero_mul]
            exact mul_nonneg (hu0 j) (exp_pos _).le
          · simp only [v, Function.update_of_ne hjk, le_refl]
        · by_cases hjk : j = k
          · subst hjk; simp only [v', Function.update_self, zero_mul]
            exact mul_nonneg (hu0' j) (exp_pos _).le
          · simp only [v', Function.update_of_ne hjk]
            exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith [(hx j).1])) (hu0' j))
      (fun k l hkl => by
        let v := Function.update (Function.update u k 0) l 0
        let v' := Function.update (Function.update u' k 0) l 0
        have hvk : v k = 0 := by simp [v, Function.update_of_ne hkl]
        have hvl : v l = 0 := by simp [v]
        have hvk' : v' k = 0 := by simp [v', Function.update_of_ne hkl]
        have hvl' : v' l = 0 := by simp [v']
        have hv0 : 0 ≤ v := fun j => by
          simp only [v, Function.update_apply]; split_ifs <;> first | exact le_rfl | exact hu0 j
        have hv1 : v ≤ 1 := fun j => by
          simp only [v, Function.update_apply]
          split_ifs <;> first | exact zero_le_one | exact hu1 j
        have hv0' : 0 ≤ v' := fun j => by
          simp only [v', Function.update_apply]; split_ifs <;> first | exact le_rfl | exact hu0' j
        have hv1' : v' ≤ 1 := fun j => by
          simp only [v', Function.update_apply]
          split_ifs <;> first | exact zero_le_one | exact hu1' j
        have hsv : s ≤ ∑ j, v j := by
          have ha := sum_update_zero_mul u (fun _ => (1 : ℝ)) k
          have hb := sum_update_zero_mul (Function.update u k 0) (fun _ => (1 : ℝ)) l
          simp only [mul_one, Function.update_of_ne hkl.symm] at ha hb
          have huk : u k ≤ 1 := hu1 k; have hul : u l ≤ 1 := hu1 l; linarith
        have hsv' : s ≤ ∑ j, v' j := by
          have ha := sum_update_zero_mul u' (fun _ => (1 : ℝ)) k
          have hb := sum_update_zero_mul (Function.update u' k 0) (fun _ => (1 : ℝ)) l
          simp only [mul_one, Function.update_of_ne hkl.symm] at ha hb
          have huk : u' k ≤ 1 := hu1' k; have hul : u' l ≤ 1 := hu1' l; linarith
        obtain ⟨h1p, h1i, h1l⟩ :=
          integral_rpow_neg_four_unif_weighted_sum_le hγ hv0 hv1 hsv (by linarith)
        obtain ⟨h2p, h2i, h2l⟩ :=
          integral_rpow_neg_four_unif_weighted_sum_le hγ hv0' hv1' hsv' (by linarith)
        refine ⟨fun x => ∑ j, v j * exp (-(γ * x j)), fun x => ∑ j, v' j * exp (-(γ * x j)),
          Finset.measurable_sum _ fun j _ =>
            measurable_const.mul (measurable_const.mul (measurable_pi_apply j)).neg.exp,
          Finset.measurable_sum _ fun j _ =>
            measurable_const.mul (measurable_const.mul (measurable_pi_apply j)).neg.exp,
          fun x y => sum_congr rfl fun j _ => by
            by_cases hjk : j = k; · subst hjk; simp [hvk]
            · simp [Function.update_of_ne hjk],
          fun x y => sum_congr rfl fun j _ => by
            by_cases hjl : j = l; · subst hjl; simp [hvl]
            · simp [Function.update_of_ne hjl],
          fun x y => sum_congr rfl fun j _ => by
            by_cases hjk : j = k; · subst hjk; simp [hvk']
            · simp [Function.update_of_ne hjk],
          fun x y => sum_congr rfl fun j _ => by
            by_cases hjl : j = l; · subst hjl; simp [hvl']
            · simp [Function.update_of_ne hjl],
          ?_, h1i, h2i, h1l, h2l⟩
        filter_upwards [hbox, h1p, h2p] with x hx hp1 hp2
        refine ⟨hp1, sum_le_sum fun j _ => ?_, hp2, sum_le_sum fun j _ => ?_⟩
        · simp only [v, Function.update_apply]; split_ifs
          · simp only [zero_mul]; exact mul_nonneg (hu0 j) (exp_pos _).le
          · simp only [zero_mul]; exact mul_nonneg (hu0 j) (exp_pos _).le
          · exact le_rfl
        · simp only [v', Function.update_apply]; split_ifs
          · simp only [zero_mul]; exact mul_nonneg (hu0' j) (exp_pos _).le
          · simp only [zero_mul]; exact mul_nonneg (hu0' j) (exp_pos _).le
          · exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith [(hx j).1])) (hu0' j))
    refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [Fintype.card_fin]
    have hd_sq : (∫ t, D t ∂unifLaw) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hED_nn hED_le 2
    gcongr
  -- Term II: apply `integral_sq_div_sq_mul_sq_le` (Proposition 7.4.5, three-term form)
  have htermII :
      ∫⁻ x, ENNReal.ofReal ((∑ l : Fin M, (u l - u' l) * exp (-(γ * x l))) ^ 2 /
          (S x ^ 2 * Stilde x ^ 2)) ∂P ≤
        ENNReal.ofReal (4 * (2 * exp 1 * γ / s) ^ 4 *
              ((1 / γ) ^ 2 * (∑ l : Fin M, (u l - u' l)) ^ 2 +
                (1 / (2 * γ)) * ∑ l : Fin M, (u l - u' l) ^ 2) +
            80 * (1 / γ) ^ 2 * (2 * exp 1 * γ / s) ^ 6 *
              (∑ l : Fin M, |u l - u' l|) ^ 2) := by
    have h01 : ∀ᵐ t ∂weightLaw[γ], t ∈ Icc (0 : ℝ) 1 :=
      (ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ ht => ⟨(exp_pos (-γ)).le.trans ht.1, ht.2⟩
    have hθs : 12 ≤ (2 * γ)⁻¹ * s := by
      rw [← div_eq_inv_mul]; exact (le_div_iff₀ (by positivity)).2 (by linarith)
    have hprop := integral_sq_div_sq_mul_sq_le (ι := Fin M) h01
      (integral_map_exp_neg_mul_le hγ0) (integral_sq_map_exp_neg_mul_le hγ0)
      (by positivity : (0 : ℝ) ≤ (2 * γ)⁻¹)
      (fun t ht => integral_exp_neg_mul_map_exp_neg_mul_le hγ ht)
      hu0 hu1 hu0' hu1' hs hs' hθs (fun l => u l - u' l)
    -- Rewrite lintegral under `P` as lintegral under `Q = P.map φ`
    let g : (Fin M → ℝ) → ℝ := fun a =>
      (∑ l : Fin M, (u l - u' l) * a l) ^ 2 /
        ((∑ l : Fin M, u l * a l) ^ 2 * (∑ l : Fin M, u' l * a l) ^ 2)
    have hgm : Measurable g :=
      by fun_prop
    have hmp : MeasurePreserving φ P Q := ⟨hφm, hφ_map⟩
    rw [show ∫⁻ x, ENNReal.ofReal ((∑ l : Fin M, (u l - u' l) * exp (-(γ * x l))) ^ 2 /
          (S x ^ 2 * Stilde x ^ 2)) ∂P =
        ∫⁻ a, ENNReal.ofReal (g a) ∂Q from hmp.lintegral_comp hgm.ennreal_ofReal]
    -- Show `g` is integrable under `Q`
    obtain ⟨hpu, hiu, _⟩ := integral_rpow_neg_sum_mul_pi_le (ι := Fin M) h01
      (by positivity : (0 : ℝ) ≤ (2 * γ)⁻¹)
      (fun t ht => integral_exp_neg_mul_map_exp_neg_mul_le hγ ht) hu0 hu1 (s := s) (by linarith)
      (q := 4) (by norm_num) (by linarith)
    obtain ⟨hpu', hiu', _⟩ := integral_rpow_neg_sum_mul_pi_le (ι := Fin M) h01
      (by positivity : (0 : ℝ) ≤ (2 * γ)⁻¹)
      (fun t ht => integral_exp_neg_mul_map_exp_neg_mul_le hγ ht) hu0' hu1' (s := s) (by linarith)
      (q := 4) (by norm_num) (by linarith)
    have hbox_Q := ae_forall_mem_Icc_pi (ι := Fin M) h01
    have hg_int : Integrable g Q := by
      refine ((hiu.add hiu').const_mul ((M : ℝ) ^ 2 / 2)).mono' hgm.aestronglyMeasurable ?_
      filter_upwards [hbox_Q, hpu, hpu'] with a ha h1 h2
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hnum : (∑ l : Fin M, (u l - u' l) * a l) ^ 2 ≤ (M : ℝ) ^ 2 := by
        have habs : |∑ l : Fin M, (u l - u' l) * a l| ≤ M := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ l : Fin M, |(u l - u' l) * a l| ≤ ∑ _l : Fin M, (1 : ℝ) :=
                sum_le_sum fun l _ => by
                  rw [abs_mul, abs_of_nonneg (ha l).1]
                  have hu0l : 0 ≤ u l := hu0 l
                  have hu1l : u l ≤ 1 := hu1 l
                  have hu0'l : 0 ≤ u' l := hu0' l
                  have hu1'l : u' l ≤ 1 := hu1' l
                  have h1u : |u l - u' l| ≤ 1 := by rw [abs_le]; constructor <;> linarith
                  nlinarith [(ha l).1, (ha l).2]
            _ = M := by simp
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hinv : ((∑ l : Fin M, u l * a l) ^ 2 * (∑ l : Fin M, u' l * a l) ^ 2)⁻¹ ≤
          ((∑ l : Fin M, u l * a l) ^ (-4 : ℝ) + (∑ l : Fin M, u' l * a l) ^ (-4 : ℝ)) / 2 := by
        have e1 : (∑ l : Fin M, u l * a l) ^ (-4 : ℝ) = ((∑ l : Fin M, u l * a l) ^ 2)⁻¹ ^ 2 := by
          rw [rpow_neg h1.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]; ring
        have e2 : (∑ l : Fin M, u' l * a l) ^ (-4 : ℝ) = ((∑ l : Fin M, u' l * a l) ^ 2)⁻¹ ^ 2 := by
          rw [rpow_neg h2.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]; ring
        rw [e1, e2, mul_inv]
        nlinarith [sq_nonneg (((∑ l : Fin M, u l * a l) ^ 2)⁻¹ - ((∑ l : Fin M, u' l * a l) ^ 2)⁻¹)]
      calc g a = (∑ l : Fin M, (u l - u' l) * a l) ^ 2 *
            ((∑ l : Fin M, u l * a l) ^ 2 * (∑ l : Fin M, u' l * a l) ^ 2)⁻¹ := div_eq_mul_inv _ _
        _ ≤ (M : ℝ) ^ 2 *
            (((∑ l : Fin M, u l * a l) ^ (-4 : ℝ) + (∑ l : Fin M, u' l * a l) ^ (-4 : ℝ)) / 2) :=
          mul_le_mul hnum hinv (by positivity) (by positivity)
        _ = (M : ℝ) ^ 2 / 2 *
            ((∑ l : Fin M, u l * a l) ^ (-4 : ℝ) + (∑ l : Fin M, u' l * a l) ^ (-4 : ℝ)) := by ring
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int
      (Filter.Eventually.of_forall fun a => by positivity)]
    refine ENNReal.ofReal_le_ofReal (hprop.trans_eq ?_)
    have heq : exp 1 / ((2 * γ)⁻¹ * s) = 2 * exp 1 * γ / s := by field_simp
    rw [heq]
  -- Combine Term I and Term II
  have hI_nn : 0 ≤ (M : ℝ) * d * M4 + (M : ℝ) ^ 2 * d ^ 2 * M4 := by
    have hd_nn : 0 ≤ d := hED_nn.trans hED_le
    positivity
  have hII_nn : 0 ≤ 4 * (2 * exp 1 * γ / s) ^ 4 *
        ((1 / γ) ^ 2 * (∑ l : Fin M, (u l - u' l)) ^ 2 +
          (1 / (2 * γ)) * ∑ l : Fin M, (u l - u' l) ^ 2) +
      80 * (1 / γ) ^ 2 * (2 * exp 1 * γ / s) ^ 6 * (∑ l : Fin M, |u l - u' l|) ^ 2 := by
    have h1 : 0 ≤ ∑ l : Fin M, (u l - u' l) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    positivity
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  exact add_le_add (mul_le_mul_right htermI 2) (mul_le_mul_right htermII 2)

/-- The empirical measure of a block-repeated vector `fun (p : Fin M × Fin R) => u p.1` equals the
empirical measure of `u : Fin M → ℝ`. -/
private theorem empiricalMeasure_blockRepeat {M R : ℕ} (hM : 0 < M) (hR : 0 < R) (u : Fin M → ℝ) :
    empiricalMeasure (fun p : Fin M × Fin R => u p.1) = empiricalMeasure u := by
  have hM0 : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hR0 : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
  have hRt : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
  ext s hs
  rw [empiricalMeasure_apply _ hs, empiricalMeasure_apply _ hs, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl hM0) (Or.inl (ENNReal.natCast_ne_top M)),
    Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  rw [mul_comm ((M : ℝ≥0∞)⁻¹), mul_comm ((R : ℝ≥0∞)⁻¹), mul_assoc, ← mul_assoc ((R : ℝ≥0∞)⁻¹),
    ENNReal.inv_mul_cancel hR0 hRt, one_mul]

/-- The law of `(∑_{p : Fin M × Fin R} b p * u p.1)⁻¹` equals the law of
`(∑_{k : Fin (M * R)} a k * u ((finProdFinEquiv.symm k).1))⁻¹` under i.i.d. `weightLaw[γ]`. -/
private theorem map_inv_sum_prod_eq_fin {M R : ℕ} (γ : ℝ) (u : Fin M → ℝ) :
    let Qp := Measure.pi fun _ : Fin M × Fin R => weightLaw[γ]
    let Qf := Measure.pi fun _ : Fin (M * R) => weightLaw[γ]
    Qp.map (fun b => (∑ p : Fin M × Fin R, b p * u p.1)⁻¹) =
      Qf.map (fun a => (∑ k : Fin (M * R), a k * u (finProdFinEquiv.symm k).1)⁻¹) := by
  intro Qp Qf
  have : IsProbabilityMeasure weightLaw[γ] := isProbabilityMeasure_map_exp_neg_mul γ
  let e : Fin M × Fin R ≃ Fin (M * R) := finProdFinEquiv
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e) Qp Qf :=
    measurePreserving_piCongrLeft (fun _ : Fin (M * R) => weightLaw[γ]) e
  have hcomp : (fun b : Fin M × Fin R → ℝ => (∑ p : Fin M × Fin R, b p * u p.1)⁻¹) =
      (fun a : Fin (M * R) → ℝ => (∑ k : Fin (M * R), a k * u (e.symm k).1)⁻¹) ∘
        MeasurableEquiv.piCongrLeft (fun _ => ℝ) e := by
    funext b
    congr 1
    exact Fintype.sum_equiv e _ _ fun p => by
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rw [hcomp, ← Measure.map_map (by fun_prop) hmp.measurable, hmp.map_eq]

/-- Middle equal-column comparison helper for Proposition 7.6.1 (extracted to keep elaboration
fast). -/
private theorem transportCost_edist_sq_inv_sum_mid_aux
    {α κ β : ℝ} (hα : 0 < α) (hκ : 1 ≤ κ) (hβ0 : 0 < β) (hβ : β ≤ α / 160)
    {K n_hi m_hi n_lo m_lo : ℕ} {γ_hi γ_lo : ℝ} {v_hi v_lo : Fin K → ℝ}
    (hγlo : 1 ≤ γ_lo) (hle : γ_lo ≤ γ_hi)
    (hγhi_eq : γ_hi = β * n_hi * m_lo) (hγlo_eq : γ_lo = β * n_lo * m_hi)
    (hK : K = m_hi * m_lo)
    (hnh0 : 0 < (n_hi : ℝ)) (hmh0 : 0 < (m_hi : ℝ))
    (hnl0 : 0 < (n_lo : ℝ)) (hml0 : 0 < (m_lo : ℝ))
    (hnmh : (n_hi : ℝ) ≤ m_hi) (hκh : (m_hi : ℝ) / n_hi ≤ κ)
    (hκl : (m_lo : ℝ) / n_lo ≤ κ)
    (hv0 : 0 ≤ v_hi) (hv1 : v_hi ≤ 1) (hv0' : 0 ≤ v_lo) (hv1' : v_lo ≤ 1)
    (hsumh : α / 4 * (m_hi * m_lo : ℝ) ≤ ∑ k, v_hi k)
    (hsuml : α / 4 * (m_hi * m_lo : ℝ) ≤ ∑ k, v_lo k) :
    let C4 : ℝ := (16 * exp 1 / α) ^ 4
    let C6 : ℝ := (16 * exp 1 / α) ^ 6
    let K_diff : ℝ := 2 * ((α / 160) ^ 3 + 2 * κ * (α / 160) ^ 2) * (2 * C4)
    let L₁ : ℝ := 32 * C4 * κ ^ 2
    let L₂ : ℝ := 4 * (16 * C4 * κ + 160 * C6 * (α / 160) * κ ^ 2)
    let Q_hi := Measure.pi fun _ : Fin K => weightLaw[γ_hi]
    let Q_lo := Measure.pi fun _ : Fin K => weightLaw[γ_lo]
    transportCost (fun x y : ℝ => edist x y ^ 2)
        (Q_hi.map fun a => (∑ k, a k * v_hi k)⁻¹)
        (Q_lo.map fun a => (∑ k, a k * v_lo k)⁻¹) ≤
      ENNReal.ofReal (K_diff * |(m_hi : ℝ) / n_hi - (m_lo : ℝ) / n_lo| +
        (L₁ / 4) * β ^ 2 *
          ((K : ℝ)⁻¹ * ∑ k, v_hi k - (K : ℝ)⁻¹ * ∑ k, v_lo k) ^ 2 +
        (L₂ / 4) * β ^ 3 * ((K : ℝ)⁻¹ * ∑ k, (v_hi k - v_lo k) ^ 2)) := by
  intro C4 C6 K_diff L₁ L₂ Q_hi Q_lo
  set s_hi : ℝ := 3 * (α * n_hi * m_lo) / 16 with hs_hi_def
  have hK_r : (K : ℝ) = m_hi * m_lo := by exact_mod_cast hK
  have hγhi_ge : 1 ≤ γ_hi := hγlo.trans hle
  have hnhml_pos : 0 < (n_hi : ℝ) * m_lo := mul_pos hnh0 hml0
  have h160 : 160 ≤ α * n_hi * m_lo := by
    have h1 : 1 ≤ β * n_hi * m_lo := hγhi_eq ▸ hγhi_ge
    have h2 : β * (n_hi * m_lo) ≤ (α / 160) * (n_hi * m_lo) :=
      mul_le_mul_of_nonneg_right hβ hnhml_pos.le
    linarith [show β * (n_hi * m_lo) = β * n_hi * m_lo by ring,
      show (α / 160) * (n_hi * m_lo) = α * n_hi * m_lo / 160 by ring]
  have h4le : α * n_hi * m_lo / 4 ≤ α / 4 * (m_hi * m_lo) := by
    have : (n_hi : ℝ) * m_lo ≤ m_hi * m_lo := mul_le_mul_of_nonneg_right hnmh hml0.le
    have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ α / 4 by positivity)
    linarith [show α / 4 * (n_hi * m_lo) = α * n_hi * m_lo / 4 by ring]
  have hs_hi_sum : s_hi + 2 ≤ ∑ k, v_hi k := by rw [hs_hi_def]; linarith
  have hs_lo_sum : s_hi + 2 ≤ ∑ k, v_lo k := by rw [hs_hi_def]; linarith
  have h24 : 24 * γ_hi ≤ s_hi := by
    rw [hγhi_eq, hs_hi_def]
    have h2 : β * (n_hi * m_lo) ≤ (α / 160) * (n_hi * m_lo) :=
      mul_le_mul_of_nonneg_right hβ hnhml_pos.le
    have h3 : 0 ≤ α * n_hi * m_lo := by positivity
    have h4 : 24 * (β * (n_hi * m_lo)) ≤ 24 * ((α / 160) * (n_hi * m_lo)) :=
      mul_le_mul_of_nonneg_left h2 (by norm_num)
    linarith [show β * (n_hi * m_lo) = β * n_hi * m_lo by ring,
      show 24 * ((α / 160) * (n_hi * m_lo)) = 3 * (α * n_hi * m_lo) / 20 by ring]
  have h767 := transportCost_edist_sq_inv_sum_sameCard_le hγlo hle hv0 hv1 hv0' hv1'
    hs_hi_sum hs_lo_sum h24
  refine h767.trans (ENNReal.ofReal_le_ofReal ?_)
  have hratio_le : 2 * exp 1 * γ_hi / s_hi ≤ (16 * exp 1 / α) * β := by
    have h1 : 2 * exp 1 * γ_hi / s_hi = (32 / 3 * exp 1 / α) * β := by
      rw [hγhi_eq, hs_hi_def]; field_simp; ring
    rw [h1]
    have : 0 ≤ exp 1 / α * β := by positivity
    linarith [show 32 / 3 * exp 1 / α * β = (32 / 3) * (exp 1 / α * β) by ring,
      show 16 * exp 1 / α * β = 16 * (exp 1 / α * β) by ring]
  have hpow4 : (2 * exp 1 * γ_hi / s_hi) ^ 4 ≤ C4 * β ^ 4 := by
    have hnn : 0 ≤ 2 * exp 1 * γ_hi / s_hi := by rw [hs_hi_def]; positivity
    simpa only [C4, mul_pow] using pow_le_pow_left₀ hnn hratio_le 4
  have hpow6 : (2 * exp 1 * γ_hi / s_hi) ^ 6 ≤ C6 * β ^ 6 := by
    have hnn : 0 ≤ 2 * exp 1 * γ_hi / s_hi := by rw [hs_hi_def]; positivity
    simpa only [C6, mul_pow] using pow_le_pow_left₀ hnn hratio_le 6
  have hmono_767 :
      2 * ((K : ℝ) * (1 / γ_lo - 1 / γ_hi) * (2 * (2 * exp 1 * γ_hi / s_hi) ^ 4) +
          (K : ℝ) ^ 2 * (1 / γ_lo - 1 / γ_hi) ^ 2 * (2 * (2 * exp 1 * γ_hi / s_hi) ^ 4)) +
        2 * (4 * (2 * exp 1 * γ_hi / s_hi) ^ 4 *
              ((1 / γ_hi) ^ 2 * (∑ l, (v_hi l - v_lo l)) ^ 2 +
                1 / (2 * γ_hi) * ∑ l, (v_hi l - v_lo l) ^ 2) +
            80 * (1 / γ_hi) ^ 2 * (2 * exp 1 * γ_hi / s_hi) ^ 6 *
              (∑ l, |v_hi l - v_lo l|) ^ 2) ≤
      2 * ((K : ℝ) * (1 / γ_lo - 1 / γ_hi) * (2 * (C4 * β ^ 4)) +
          (K : ℝ) ^ 2 * (1 / γ_lo - 1 / γ_hi) ^ 2 * (2 * (C4 * β ^ 4))) +
        2 * (4 * (C4 * β ^ 4) *
              ((1 / γ_hi) ^ 2 * (∑ l, (v_hi l - v_lo l)) ^ 2 +
                1 / (2 * γ_hi) * ∑ l, (v_hi l - v_lo l) ^ 2) +
            80 * (1 / γ_hi) ^ 2 * (C6 * β ^ 6) *
              (∑ l, |v_hi l - v_lo l|) ^ 2) := by
    have hd_nn : 0 ≤ 1 / γ_lo - 1 / γ_hi :=
      sub_nonneg.2 (one_div_le_one_div_of_le (by linarith) hle)
    have hsum_nn : 0 ≤ ∑ l : Fin K, (v_hi l - v_lo l) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    gcongr
  refine hmono_767.trans ?_
  have hMd : (K : ℝ) * (1 / γ_lo - 1 / γ_hi) = β⁻¹ * ((m_lo : ℝ) / n_lo - (m_hi : ℝ) / n_hi) := by
    rw [hK_r, hγlo_eq, hγhi_eq]; field_simp
  have hMd_nn : 0 ≤ (m_lo : ℝ) / n_lo - (m_hi : ℝ) / n_hi := by
    have h1 : 0 ≤ 1 / γ_lo - 1 / γ_hi :=
      sub_nonneg.2 (one_div_le_one_div_of_le (by linarith) hle)
    have h2 : 0 ≤ (K : ℝ) * (1 / γ_lo - 1 / γ_hi) := by positivity
    rw [hMd] at h2
    exact nonneg_of_mul_nonneg_right h2 (inv_pos.2 hβ0)
  have hMd_abs : (m_lo : ℝ) / n_lo - (m_hi : ℝ) / n_hi =
      |(m_hi : ℝ) / n_hi - (m_lo : ℝ) / n_lo| := by
    rw [abs_sub_comm, abs_of_nonneg hMd_nn]
  have hMd_le_2κ : |(m_hi : ℝ) / n_hi - (m_lo : ℝ) / n_lo| ≤ 2 * κ := by
    rw [← hMd_abs]; linarith [div_nonneg hmh0.le hnh0.le]
  -- Term I
  have htermI : 2 * ((K : ℝ) * (1 / γ_lo - 1 / γ_hi) * (2 * (C4 * β ^ 4)) +
        (K : ℝ) ^ 2 * (1 / γ_lo - 1 / γ_hi) ^ 2 * (2 * (C4 * β ^ 4))) ≤
      K_diff * |(m_hi : ℝ) / n_hi - (m_lo : ℝ) / n_lo| := by
    have h1 : (K : ℝ) * (1 / γ_lo - 1 / γ_hi) * (2 * (C4 * β ^ 4)) =
        |(m_hi : ℝ) / n_hi - (m_lo : ℝ) / n_lo| * β ^ 3 * (2 * C4) := by
      rw [hMd, hMd_abs]; field_simp
    have h2 : (K : ℝ) ^ 2 * (1 / γ_lo - 1 / γ_hi) ^ 2 * (2 * (C4 * β ^ 4)) =
        |(m_hi : ℝ) / n_hi - (m_lo : ℝ) / n_lo| ^ 2 * β ^ 2 * (2 * C4) := by
      rw [← mul_pow, hMd, hMd_abs, mul_pow]; field_simp
    rw [h1, h2]
    have hβ3 : β ^ 3 ≤ (α / 160) ^ 3 := pow_le_pow_left₀ hβ0.le hβ 3
    have hβ2 : β ^ 2 ≤ (α / 160) ^ 2 := pow_le_pow_left₀ hβ0.le hβ 2
    have hsq : |(m_hi : ℝ) / n_hi - (m_lo : ℝ) / n_lo| ^ 2 ≤
        2 * κ * |(m_hi : ℝ) / n_hi - (m_lo : ℝ) / n_lo| := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hMd_le_2κ (abs_nonneg _)
    have ha : |(m_hi : ℝ) / n_hi - (m_lo : ℝ) / n_lo| * β ^ 3 ≤
        |(m_hi : ℝ) / n_hi - (m_lo : ℝ) / n_lo| * (α / 160) ^ 3 :=
      mul_le_mul_of_nonneg_left hβ3 (abs_nonneg _)
    have hb : |(m_hi : ℝ) / n_hi - (m_lo : ℝ) / n_lo| ^ 2 * β ^ 2 ≤
        2 * κ * |(m_hi : ℝ) / n_hi - (m_lo : ℝ) / n_lo| * (α / 160) ^ 2 :=
      mul_le_mul hsq hβ2 (by positivity) (by positivity)
    have hC4 : 0 ≤ 2 * C4 := by positivity
    calc 2 * (|(m_hi : ℝ) / n_hi - (m_lo : ℝ) / n_lo| * β ^ 3 * (2 * C4) +
            |(m_hi : ℝ) / n_hi - (m_lo : ℝ) / n_lo| ^ 2 * β ^ 2 * (2 * C4))
        ≤ 2 * (|(m_hi : ℝ) / n_hi - (m_lo : ℝ) / n_lo| * (α / 160) ^ 3 * (2 * C4) +
            2 * κ * |(m_hi : ℝ) / n_hi - (m_lo : ℝ) / n_lo| * (α / 160) ^ 2 * (2 * C4)) := by
          gcongr
      _ = K_diff * |(m_hi : ℝ) / n_hi - (m_lo : ℝ) / n_lo| := by simp only [K_diff]; ring
  -- Term II
  have hKpos : 0 < (K : ℝ) := by rw [hK_r]; positivity
  have hCS : (∑ k : Fin K, |v_hi k - v_lo k|) ^ 2 ≤
      (K : ℝ) * ∑ k : Fin K, (v_hi k - v_lo k) ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin K)) (fun _ => (1 : ℝ))
      (fun k => |v_hi k - v_lo k|)
    simpa only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      sq_abs] using h
  have hmean_rew : (∑ k : Fin K, (v_hi k - v_lo k)) ^ 2 =
      (K : ℝ) ^ 2 * ((K : ℝ)⁻¹ * ∑ k, v_hi k - (K : ℝ)⁻¹ * ∑ k, v_lo k) ^ 2 := by
    rw [sum_sub_distrib, ← mul_sub, ← mul_pow, ← mul_assoc,
      mul_inv_cancel₀ hKpos.ne', one_mul]
  have hsum_sq_nn : 0 ≤ ∑ k : Fin K, (v_hi k - v_lo k) ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hκ_ratio : (K : ℝ) / (n_hi * m_lo) ≤ κ := by
    rw [hK_r, mul_div_mul_right _ _ hml0.ne']; exact hκh
  have hκ_sq : ((K : ℝ) / (n_hi * m_lo)) ^ 2 ≤ κ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hκ_ratio 2
  have hp1 : 2 * (4 * (C4 * β ^ 4) * ((1 / γ_hi) ^ 2 * (∑ k : Fin K, (v_hi k - v_lo k)) ^ 2)) ≤
      (L₁ / 4) * β ^ 2 * ((K : ℝ)⁻¹ * ∑ k, v_hi k - (K : ℝ)⁻¹ * ∑ k, v_lo k) ^ 2 := by
    rw [hmean_rew, hγhi_eq]
    have h1 : 2 * (4 * (C4 * β ^ 4) * ((1 / (β * n_hi * m_lo)) ^ 2 *
          ((K : ℝ) ^ 2 * ((K : ℝ)⁻¹ * ∑ k, v_hi k - (K : ℝ)⁻¹ * ∑ k, v_lo k) ^ 2))) =
        8 * C4 * ((K : ℝ) / (n_hi * m_lo)) ^ 2 * β ^ 2 *
          ((K : ℝ)⁻¹ * ∑ k, v_hi k - (K : ℝ)⁻¹ * ∑ k, v_lo k) ^ 2 := by
      field_simp; ring
    rw [h1]
    have hcoef : 8 * C4 * ((K : ℝ) / (n_hi * m_lo)) ^ 2 ≤ L₁ / 4 := by
      rw [show L₁ / 4 = 8 * C4 * κ ^ 2 by simp only [L₁]; ring]
      exact mul_le_mul_of_nonneg_left hκ_sq (by positivity)
    gcongr
  have hp2 : 2 * (4 * (C4 * β ^ 4) * ((1 / (2 * γ_hi)) * ∑ k : Fin K, (v_hi k - v_lo k) ^ 2)) ≤
      16 * C4 * κ * β ^ 3 * ((K : ℝ)⁻¹ * ∑ k, (v_hi k - v_lo k) ^ 2) := by
    rw [hγhi_eq]
    have h1 : 2 * (4 * (C4 * β ^ 4) * ((1 / (2 * (β * n_hi * m_lo))) *
          ∑ k : Fin K, (v_hi k - v_lo k) ^ 2)) =
        4 * C4 * ((K : ℝ) / (n_hi * m_lo)) * β ^ 3 * ((K : ℝ)⁻¹ * ∑ k, (v_hi k - v_lo k) ^ 2) := by
      field_simp
    rw [h1]
    have hcoef : 4 * C4 * ((K : ℝ) / (n_hi * m_lo)) ≤ 16 * C4 * κ :=
      (mul_le_mul_of_nonneg_left hκ_ratio (by positivity)).trans (by
        have : 0 ≤ C4 * κ := by positivity
        linarith)
    gcongr
  have hp3 : 2 * (80 * (1 / γ_hi) ^ 2 * (C6 * β ^ 6) * (∑ k : Fin K, |v_hi k - v_lo k|) ^ 2) ≤
      160 * C6 * (α / 160) * κ ^ 2 * β ^ 3 * ((K : ℝ)⁻¹ * ∑ k, (v_hi k - v_lo k) ^ 2) := by
    calc 2 * (80 * (1 / γ_hi) ^ 2 * (C6 * β ^ 6) * (∑ k : Fin K, |v_hi k - v_lo k|) ^ 2)
        ≤ 2 * (80 * (1 / γ_hi) ^ 2 * (C6 * β ^ 6) *
            ((K : ℝ) * ∑ k : Fin K, (v_hi k - v_lo k) ^ 2)) := by gcongr
      _ = 160 * C6 * β * ((K : ℝ) / (n_hi * m_lo)) ^ 2 * β ^ 3 *
            ((K : ℝ)⁻¹ * ∑ k, (v_hi k - v_lo k) ^ 2) := by
          rw [hγhi_eq]; field_simp; ring
      _ ≤ 160 * C6 * (α / 160) * κ ^ 2 * β ^ 3 * ((K : ℝ)⁻¹ * ∑ k, (v_hi k - v_lo k) ^ 2) := by
          gcongr
  have hL2_eq : L₂ / 4 = 16 * C4 * κ + 160 * C6 * (α / 160) * κ ^ 2 := by
    simp only [L₂]; ring
  have htermII : 2 * (4 * (C4 * β ^ 4) *
        ((1 / γ_hi) ^ 2 * (∑ k : Fin K, (v_hi k - v_lo k)) ^ 2 +
          (1 / (2 * γ_hi)) * ∑ k : Fin K, (v_hi k - v_lo k) ^ 2) +
        80 * (1 / γ_hi) ^ 2 * (C6 * β ^ 6) * (∑ k : Fin K, |v_hi k - v_lo k|) ^ 2) ≤
      (L₁ / 4) * β ^ 2 * ((K : ℝ)⁻¹ * ∑ k, v_hi k - (K : ℝ)⁻¹ * ∑ k, v_lo k) ^ 2 +
      (L₂ / 4) * β ^ 3 * ((K : ℝ)⁻¹ * ∑ k, (v_hi k - v_lo k) ^ 2) := by
    rw [hL2_eq]; linarith
  linarith

/-- **Talagrand, Proposition 7.6.1 (general scaling comparison), explicit form.**
Consider `α > 0`, `κ ≥ 1`, `β > 0`, and positive integers `N, M, N', M'` with
`N ≤ M ≤ κ N`, `N' ≤ M' ≤ κ N'`, `β N ≥ 1`, `β N' ≥ 1`, and `β ≤ α / 160`.
Let `u : Fin M → [0, 1]` and `u' : Fin M' → [0, 1]` have empirical means at least `α / 4`:
`M⁻¹ ∑ u ≥ α / 4` and `M'⁻¹ ∑ u' ≥ α / 4`. Let `η = empiricalMeasure u`,
`η' = empiricalMeasure u'`, and let `L, L'` be the laws of
`(∑_{l : Fin M} a_N(l) u(l))⁻¹` and `(∑_{l : Fin M'} a_{N'}(l) u'(l))⁻¹` with
`a_N(l) ∼ weightLaw[β N]`, `a_{N'}(l) ∼ weightLaw[β N']`.

Then there exist explicit constants `K₁(α, κ), L₁(α, κ), L₂(α, κ) ≥ 0` (independent of `β, N, M,
N', M', u, u'`) such that
```
Δ(L, L') ≤ ENNReal.ofReal (K₁ * (1 / N + 1 / N' + |M / N - M' / N'|)
  + L₁ * β^2 * (M⁻¹ ∑ u - M'⁻¹ ∑ u')^2)
  + ENNReal.ofReal (L₂ * β^3) * Δ(η, η').
```
Note: we assume `β ≤ α / 160` (finding F9, notes Section 7.2) and allow any aspect ratio bound
`κ ≥ 1` (gate G3, removing the book's `α ≤ 1` / `M ≤ 2N` restriction). -/
theorem exists_transportCost_edist_sq_inv_sum_le (α κ : ℝ) (hα : 0 < α) (hκ : 1 ≤ κ) :
    ∃ K₁ L₁ L₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ L₁ ∧ 0 ≤ L₂ ∧
      ∀ {β : ℝ} (_hβ0 : 0 < β) (_hβ : β ≤ α / 160)
        {N M N' M' : ℕ}
        (_hN : 1 ≤ β * N) (_hN' : 1 ≤ β * N')
        (_hNM : N ≤ M) (_hMκ : (M : ℝ) ≤ κ * N)
        (_hN'M' : N' ≤ M') (_hM'κ : (M' : ℝ) ≤ κ * N')
        {u : Fin M → ℝ} (_hu0 : 0 ≤ u) (_hu1 : u ≤ 1)
        {u' : Fin M' → ℝ} (_hu0' : 0 ≤ u') (_hu1' : u' ≤ 1)
        (_hmean : α / 4 ≤ (M : ℝ)⁻¹ * ∑ l : Fin M, u l)
        (_hmean' : α / 4 ≤ (M' : ℝ)⁻¹ * ∑ l : Fin M', u' l),
        let Q := Measure.pi fun _ : Fin M => weightLaw[β * N]
        let Q' := Measure.pi fun _ : Fin M' => weightLaw[β * N']
        transportCost (fun x y : ℝ => edist x y ^ 2)
            (Q.map fun a => (∑ l : Fin M, a l * u l)⁻¹)
            (Q'.map fun a => (∑ l : Fin M', a l * u' l)⁻¹) ≤
          ENNReal.ofReal (K₁ * (1 / (N : ℝ) + 1 / (N' : ℝ) + |(M : ℝ) / N - (M' : ℝ) / N'|) +
            L₁ * β ^ 2 * ((M : ℝ)⁻¹ * ∑ l : Fin M, u l - (M' : ℝ)⁻¹ * ∑ l : Fin M', u' l) ^ 2) +
          ENNReal.ofReal (L₂ * β ^ 3) *
            transportCost (fun x y : ℝ => edist x y ^ 2)
              (empiricalMeasure u) (empiricalMeasure u') := by
  -- Define explicit constants depending only on `α` and `κ`
  let C4 : ℝ := (16 * exp 1 / α) ^ 4
  let C6 : ℝ := (16 * exp 1 / α) ^ 6
  let K_blk : ℝ := (9 / 4 * κ * (α / 160) ^ 2 + 4 * κ ^ 2) * (2 * C4)
  let K_diff : ℝ := 2 * ((α / 160) ^ 3 + 2 * κ * (α / 160) ^ 2) * (2 * C4)
  let K₁ : ℝ := 4 * max K_blk (2 * K_diff)
  let L₁ : ℝ := 32 * C4 * κ ^ 2
  let L₂ : ℝ := 4 * (16 * C4 * κ + 160 * C6 * (α / 160) * κ ^ 2)
  refine ⟨K₁, L₁, L₂, by positivity, by positivity, by positivity, ?_⟩
  intro β hβ0 hβ N M N' M' hN hN' hNM hMκ hN'M' hM'κ u hu0 hu1 u' hu0' hu1' hmean hmean' Q Q'
  have : IsProbabilityMeasure weightLaw[β * N] := isProbabilityMeasure_map_exp_neg_mul (β * N)
  have : IsProbabilityMeasure weightLaw[β * N'] := isProbabilityMeasure_map_exp_neg_mul (β * N')
  have hN0 : 0 < (N : ℝ) := by
    by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hβ0.le h]
  have hN'0 : 0 < (N' : ℝ) := by
    by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hβ0.le h]
  have hNpos : 0 < N := Nat.cast_pos.1 hN0
  have hN'pos : 0 < N' := Nat.cast_pos.1 hN'0
  have hMpos : 0 < M := hNpos.trans_le hNM
  have hM'pos : 0 < M' := hN'pos.trans_le hN'M'
  have hM0 : 0 < (M : ℝ) := Nat.cast_pos.2 hMpos
  have hM'0 : 0 < (M' : ℝ) := Nat.cast_pos.2 hM'pos
  have hNM_r : (N : ℝ) ≤ M := Nat.cast_le.2 hNM
  have hN'M'_r : (N' : ℝ) ≤ M' := Nat.cast_le.2 hN'M'
  have hMN_κ : (M : ℝ) / N ≤ κ := (div_le_iff₀ hN0).2 hMκ
  have hM'N'_κ : (M' : ℝ) / N' ≤ κ := (div_le_iff₀ hN'0).2 hM'κ
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hNpos
  have hN'_ge1 : (1 : ℝ) ≤ N' := Nat.one_le_cast.2 hN'pos
  -- Slack bounds: `α N / 8 + 2 ≤ ∑ u` since `∑ u ≥ α M / 4 ≥ α N / 4` and `α N / 8 ≥ 20 β N ≥ 20`
  have hsum_u : α * N / 4 ≤ ∑ l : Fin M, u l := by
    have h1 : (M : ℝ) * (α / 4) ≤ ∑ l : Fin M, u l := by
      have := mul_le_mul_of_nonneg_left hmean hM0.le
      rwa [mul_inv_cancel_left₀ hM0.ne'] at this
    nlinarith
  have hsum_u' : α * N' / 4 ≤ ∑ l : Fin M', u' l := by
    have h1 : (M' : ℝ) * (α / 4) ≤ ∑ l : Fin M', u' l := by
      have := mul_le_mul_of_nonneg_left hmean' hM'0.le
      rwa [mul_inv_cancel_left₀ hM'0.ne'] at this
    nlinarith
  have hs_u : α * N / 8 + 2 ≤ ∑ l : Fin M, u l := by nlinarith
  have hs_u' : α * N' / 8 + 2 ≤ ∑ l : Fin M', u' l := by nlinarith
  have hγs_u : 16 * (β * N) ≤ α * N / 8 := by nlinarith
  have hγs_u' : 16 * (β * N') ≤ α * N' / 8 := by nlinarith
  -- Step 1: Block repetition for `(N, M, u)` with `R = M'` and `(N', M', u')` with `R = M`
  let Q₁₂ := Measure.pi fun _ : Fin (M * M') => weightLaw[β * N * M']
  let Q₂₁ := Measure.pi fun _ : Fin (M * M') => weightLaw[β * N' * M]
  have : IsProbabilityMeasure weightLaw[β * N * M'] :=
    isProbabilityMeasure_map_exp_neg_mul (β * N * M')
  have : IsProbabilityMeasure weightLaw[β * N' * M] :=
    isProbabilityMeasure_map_exp_neg_mul (β * N' * M)
  let eMM' : Fin M × Fin M' ≃ Fin (M * M') := finProdFinEquiv
  let eM'M : Fin M' × Fin M ≃ Fin (M * M') :=
    (Equiv.prodComm (Fin M') (Fin M)).trans finProdFinEquiv
  let uRep : Fin (M * M') → ℝ := fun k => u (eMM'.symm k).1
  let uRep' : Fin (M * M') → ℝ := fun k => u' (eM'M.symm k).1
  have huRep0 : 0 ≤ uRep := fun k => hu0 _
  have huRep1 : uRep ≤ 1 := fun k => hu1 _
  have huRep'0 : 0 ≤ uRep' := fun k => hu0' _
  have huRep'1 : uRep' ≤ 1 := fun k => hu1' _
  -- Laws of the original and block-repeated sums
  let L := Q.map fun a => (∑ l : Fin M, a l * u l)⁻¹
  let L' := Q'.map fun a => (∑ l : Fin M', a l * u' l)⁻¹
  let LRep := Q₁₂.map fun a => (∑ k : Fin (M * M'), a k * uRep k)⁻¹
  let LRep' := Q₂₁.map fun a => (∑ k : Fin (M * M'), a k * uRep' k)⁻¹
  have hLRep_prob : IsProbabilityMeasure LRep := ⟨by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hLRep'_prob : IsProbabilityMeasure LRep' := ⟨by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  -- Helper for block-repetition arithmetic
  have hblk_arith : ∀ (n m : ℕ), 0 < (n : ℝ) → (1 : ℝ) ≤ n → (m : ℝ) / n ≤ κ →
      ((9 / 4) * (m : ℝ) / (β * n) ^ 2 + 4 * (m : ℝ) ^ 2 / (β * n) ^ 4) *
        (2 * (2 * exp 1 * (β * n) / (α * n / 8)) ^ 4) ≤ K_blk / n := by
    intro n m hn0 hn1 hmn
    have hratio : 2 * exp 1 * (β * n) / (α * n / 8) = (16 * exp 1 / α) * β := by field_simp; ring
    have hpow : (2 * exp 1 * (β * n) / (α * n / 8)) ^ 4 = C4 * β ^ 4 := by
      rw [hratio, mul_pow]
    rw [hpow]
    have hrew : ((9 / 4) * (m : ℝ) / (β * n) ^ 2 + 4 * (m : ℝ) ^ 2 / (β * n) ^ 4) *
          (2 * (C4 * β ^ 4)) =
        ((9 / 4) * ((m : ℝ) / n) * β ^ 2 + 4 * (((m : ℝ) / n) ^ 2 / n)) * (2 * C4) / n := by
      field_simp
    rw [hrew]
    have hβ2 : β ^ 2 ≤ (α / 160) ^ 2 := pow_le_pow_left₀ hβ0.le hβ 2
    have hmn2 : ((m : ℝ) / n) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (by positivity) hmn 2
    have hdiv1 : ((m : ℝ) / n) ^ 2 / n ≤ κ ^ 2 :=
      (div_le_self (by positivity) hn1).trans hmn2
    have h1 : (9 / 4) * ((m : ℝ) / n) * β ^ 2 ≤ (9 / 4) * κ * (α / 160) ^ 2 := by
      have : (m : ℝ) / n * β ^ 2 ≤ κ * (α / 160) ^ 2 :=
        mul_le_mul hmn hβ2 (by positivity) (by positivity)
      linarith
    have h2 : 4 * (((m : ℝ) / n) ^ 2 / n) ≤ 4 * κ ^ 2 := by linarith
    have h3 : (9 / 4) * ((m : ℝ) / n) * β ^ 2 + 4 * (((m : ℝ) / n) ^ 2 / n) ≤
        9 / 4 * κ * (α / 160) ^ 2 + 4 * κ ^ 2 := add_le_add h1 h2
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (by positivity)) hn0.le
  -- Bound `Δ(L, LRep) ≤ K_blk / N`
  have hblk1 : transportCost (fun x y : ℝ => edist x y ^ 2) L LRep ≤
      ENNReal.ofReal (K_blk / (N : ℝ)) := by
    have h1 := transportCost_edist_sq_inv_sum_blockRepeat_le hM'pos hN hu0 hu1 hs_u hγs_u
    dsimp only at h1
    have hreidx := map_inv_sum_prod_eq_fin (R := M') (β * N * M') u
    dsimp only at hreidx
    rw [hreidx] at h1
    exact h1.trans (ENNReal.ofReal_le_ofReal (hblk_arith N M hN0 hN_ge1 hMN_κ))
  -- Bound `Δ(L', LRep') ≤ K_blk / N'`
  have hblk2 : transportCost (fun x y : ℝ => edist x y ^ 2) L' LRep' ≤
      ENNReal.ofReal (K_blk / (N' : ℝ)) := by
    have h1 := transportCost_edist_sq_inv_sum_blockRepeat_le hMpos hN' hu0' hu1' hs_u' hγs_u'
    dsimp only at h1
    -- Reindex `Fin M' × Fin M` to `Fin (M * M')` via `eM'M`
    have hreidx : (Measure.pi fun _ : Fin M' × Fin M => weightLaw[β * N' * M]).map
        (fun b => (∑ p : Fin M' × Fin M, b p * u' p.1)⁻¹) = LRep' := by
      have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eM'M)
          (Measure.pi fun _ : Fin M' × Fin M => weightLaw[β * N' * M]) Q₂₁ :=
        measurePreserving_piCongrLeft (fun _ : Fin (M * M') => weightLaw[β * N' * M]) eM'M
      have hcomp : (fun b : Fin M' × Fin M → ℝ => (∑ p : Fin M' × Fin M, b p * u' p.1)⁻¹) =
          (fun a : Fin (M * M') → ℝ => (∑ k : Fin (M * M'), a k * uRep' k)⁻¹) ∘
            MeasurableEquiv.piCongrLeft (fun _ => ℝ) eM'M := by
        funext b; congr 1
        exact Fintype.sum_equiv eM'M _ _ fun p => by
          simp [uRep', MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      rw [hcomp, ← Measure.map_map (by fun_prop) hmp.measurable, hmp.map_eq]
    rw [hreidx] at h1
    exact h1.trans (ENNReal.ofReal_le_ofReal (hblk_arith N' M' hN'0 hN'_ge1 hM'N'_κ))
  -- Step 2: Compare `LRep` and `LRep'` using Prop 7.6.7 + optimal permutation (Lemma 7.5.2)
  have hemp1 : empiricalMeasure uRep = empiricalMeasure u := by
    have h1 : empiricalMeasure uRep = empiricalMeasure (fun p : Fin M × Fin M' => u p.1) := by
      have hcomp : (fun p : Fin M × Fin M' => u p.1) = uRep ∘ eMM' := by
        funext p; simp [uRep]
      rw [hcomp, empiricalMeasure_comp_equiv]
    rw [h1, empiricalMeasure_blockRepeat hMpos hM'pos u]
  have hemp2 : empiricalMeasure uRep' = empiricalMeasure u' := by
    have h1 : empiricalMeasure uRep' = empiricalMeasure (fun p : Fin M' × Fin M => u' p.1) := by
      have hcomp : (fun p : Fin M' × Fin M => u' p.1) = uRep' ∘ eM'M := by
        funext p; simp [uRep']
      rw [hcomp, empiricalMeasure_comp_equiv]
    rw [h1, empiricalMeasure_blockRepeat hM'pos hMpos u']
  have hsum_uRep : ∑ k : Fin (M * M'), uRep k = M' * ∑ l : Fin M, u l := by
    rw [Fintype.sum_equiv eMM'.symm _ (fun p : Fin M × Fin M' => u p.1) (fun _ => rfl),
      Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  have hsum_uRep' : ∑ k : Fin (M * M'), uRep' k = M * ∑ l : Fin M', u' l := by
    rw [Fintype.sum_equiv eM'M.symm _ (fun p : Fin M' × Fin M => u' p.1) (fun _ => rfl),
      Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  -- Pick an optimal permutation `σ : Equiv.Perm (Fin (M * M'))` matching `uRep` and `uRep'`
  obtain ⟨σ, hσ⟩ := exists_perm_transportCost_empiricalMeasure_eq
    (c := fun x y : ℝ => edist x y ^ 2) (measurable_edist.pow_const 2) uRep uRep'
  -- `LRep'` is unchanged by replacing `uRep'` with `uRep' ∘ σ` (i.i.d. weights)
  have hLRep'_perm : ∀ (τ : Equiv.Perm (Fin (M * M'))) (γ₀ : ℝ) (v : Fin (M * M') → ℝ),
      let Q₀ := Measure.pi fun _ : Fin (M * M') => weightLaw[γ₀]
      Q₀.map (fun a => (∑ k : Fin (M * M'), a k * v (τ k))⁻¹) =
        Q₀.map (fun a => (∑ k : Fin (M * M'), a k * v k)⁻¹) := by
    intro τ γ₀ v Q₀
    have : IsProbabilityMeasure weightLaw[γ₀] := isProbabilityMeasure_map_exp_neg_mul γ₀
    have hmp := measurePreserving_piCongrLeft (fun _ : Fin (M * M') => weightLaw[γ₀]) τ
    have hcomp : (fun a : Fin (M * M') → ℝ => (∑ k : Fin (M * M'), a k * v (τ k))⁻¹) =
        (fun a : Fin (M * M') → ℝ => (∑ k : Fin (M * M'), a k * v k)⁻¹) ∘
          MeasurableEquiv.piCongrLeft (fun _ => ℝ) τ := by
      funext a; congr 1
      exact Fintype.sum_equiv τ _ _ fun k => by
        simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rw [hcomp, ← Measure.map_map (by fun_prop) hmp.measurable, hmp.map_eq]
  -- Core middle comparison for `γ_hi ≥ γ_lo`, symmetric in `(N, M, u)` and `(N', M', u')`
  have hmid_aux := fun {γ_hi γ_lo : ℝ} {n_hi m_hi n_lo m_lo : ℕ}
      {v_hi v_lo : Fin (M * M') → ℝ} =>
    transportCost_edist_sq_inv_sum_mid_aux hα hκ hβ0 hβ (K := M * M')
      (γ_hi := γ_hi) (γ_lo := γ_lo) (n_hi := n_hi) (m_hi := m_hi) (n_lo := n_lo) (m_lo := m_lo)
      (v_hi := v_hi) (v_lo := v_lo)
  -- Step 3: Apply `hmid_aux` to `(uRep, uRep' ∘ σ)` (in whichever order `β N M' ≥ β N' M` holds)
  have hsum_uRep_mean : ((M * M' : ℕ) : ℝ)⁻¹ * ∑ k : Fin (M * M'), uRep k =
      (M : ℝ)⁻¹ * ∑ l : Fin M, u l := by
    rw [hsum_uRep, Nat.cast_mul]; field_simp
  have hsum_uRep'σ : ∑ k : Fin (M * M'), uRep' (σ k) = ∑ k : Fin (M * M'), uRep' k :=
    Fintype.sum_equiv σ _ _ fun _ => rfl
  have hsum_uRep'_mean : ((M * M' : ℕ) : ℝ)⁻¹ * ∑ k : Fin (M * M'), uRep' (σ k) =
      (M' : ℝ)⁻¹ * ∑ l : Fin M', u' l := by
    rw [hsum_uRep'σ, hsum_uRep', Nat.cast_mul]; field_simp
  have hsum_uRep_ge : α / 4 * (M * M' : ℝ) ≤ ∑ k : Fin (M * M'), uRep k := by
    have h1 := mul_le_mul_of_nonneg_right hmean (show (0 : ℝ) ≤ M * M' by positivity)
    rw [← hsum_uRep_mean, Nat.cast_mul, mul_comm ((M * M' : ℝ)⁻¹),
      inv_mul_cancel_right₀ (show (M * M' : ℝ) ≠ 0 by positivity)] at h1
    exact h1
  have hsum_uRep'σ_ge : α / 4 * (M * M' : ℝ) ≤ ∑ k : Fin (M * M'), uRep' (σ k) := by
    have h1 := mul_le_mul_of_nonneg_right hmean' (show (0 : ℝ) ≤ M * M' by positivity)
    rw [← hsum_uRep'_mean, Nat.cast_mul, mul_comm ((M * M' : ℝ)⁻¹),
      inv_mul_cancel_right₀ (show (M * M' : ℝ) ≠ 0 by positivity)] at h1
    exact h1
  have hσ_eq : ENNReal.ofReal
      (((M * M' : ℕ) : ℝ)⁻¹ * ∑ k : Fin (M * M'), (uRep k - uRep' (σ k)) ^ 2) =
      transportCost (fun x y : ℝ => edist x y ^ 2) (empiricalMeasure u) (empiricalMeasure u') := by
    rw [← hemp1, ← hemp2, hσ, Fintype.card_fin]
    have hMM'pos : (0 : ℝ) < (M * M' : ℕ) := by positivity
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hMM'pos,
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    congr 1; refine sum_congr rfl fun k _ => ?_
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hγ12 : 1 ≤ β * N * M' :=
    one_le_mul_of_one_le_of_one_le hN (Nat.one_le_cast.2 hM'pos)
  have hγ21 : 1 ≤ β * N' * M :=
    one_le_mul_of_one_le_of_one_le hN' (Nat.one_le_cast.2 hMpos)
  have hmid : transportCost (fun x y : ℝ => edist x y ^ 2) LRep LRep' ≤
      ENNReal.ofReal (K_diff * |(M : ℝ) / N - (M' : ℝ) / N'| +
        (L₁ / 4) * β ^ 2 * ((M : ℝ)⁻¹ * ∑ l : Fin M, u l - (M' : ℝ)⁻¹ * ∑ l : Fin M', u' l) ^ 2) +
      ENNReal.ofReal ((L₂ / 4) * β ^ 3) *
        transportCost (fun x y : ℝ => edist x y ^ 2)
          (empiricalMeasure u) (empiricalMeasure u') := by
    have hsplit_ofReal :
        ENNReal.ofReal (K_diff * |(M : ℝ) / N - (M' : ℝ) / N'| +
          (L₁ / 4) * β ^ 2 *
            ((M : ℝ)⁻¹ * ∑ l : Fin M, u l - (M' : ℝ)⁻¹ * ∑ l : Fin M', u' l) ^ 2 +
          (L₂ / 4) * β ^ 3 * (((M * M' : ℕ) : ℝ)⁻¹ * ∑ k, (uRep k - uRep' (σ k)) ^ 2)) =
        ENNReal.ofReal (K_diff * |(M : ℝ) / N - (M' : ℝ) / N'| +
          (L₁ / 4) * β ^ 2 *
            ((M : ℝ)⁻¹ * ∑ l : Fin M, u l - (M' : ℝ)⁻¹ * ∑ l : Fin M', u' l) ^ 2) +
        ENNReal.ofReal ((L₂ / 4) * β ^ 3) *
          transportCost (fun x y : ℝ => edist x y ^ 2)
          (empiricalMeasure u) (empiricalMeasure u') := by
      have hsq_nn : 0 ≤ ((M * M' : ℕ) : ℝ)⁻¹ * ∑ k : Fin (M * M'), (uRep k - uRep' (σ k)) ^ 2 :=
        mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by positivity), hσ_eq]
    rw [← hsplit_ofReal]
    rcases le_total (β * N' * M) (β * N * M') with hle | hle
    · have h := hmid_aux (v_hi := uRep) (v_lo := fun k => uRep' (σ k)) hγ21 hle rfl rfl rfl
        hN0 hM0 hN'0 hM'0 hNM_r hMN_κ hM'N'_κ huRep0 huRep1
        (fun k => huRep'0 (σ k)) (fun k => huRep'1 (σ k)) hsum_uRep_ge hsum_uRep'σ_ge
      dsimp only at h
      rw [hLRep'_perm σ (β * N' * M) uRep', hsum_uRep_mean, hsum_uRep'_mean] at h
      exact h
    · have h := hmid_aux (v_hi := fun k => uRep' (σ k)) (v_lo := uRep) hγ12 hle rfl rfl
        (mul_comm M M') hN'0 hM'0 hN0 hM0 hN'M'_r hM'N'_κ hMN_κ
        (fun k => huRep'0 (σ k)) (fun k => huRep'1 (σ k)) huRep0 huRep1
        (by rw [mul_comm (M' : ℝ)]; exact hsum_uRep'σ_ge)
        (by rw [mul_comm (M' : ℝ)]; exact hsum_uRep_ge)
      dsimp only at h
      rw [hLRep'_perm σ (β * N' * M) uRep', hsum_uRep_mean, hsum_uRep'_mean,
        transportCost_swap] at h
      simp_rw [edist_comm] at h
      refine h.trans_eq ?_
      congr 1
      rw [abs_sub_comm, sub_sq_comm ((M' : ℝ)⁻¹ * ∑ l, u' l)]
      congr 3; exact sum_congr rfl fun k _ => sub_sq_comm _ _
  -- Step 4: Glue `L - LRep - LRep' - L'` via `transportCost_edist_sq_le_two_mul_add` twice
  have hsymm : transportCost (fun x y : ℝ => edist x y ^ 2) LRep' L' =
      transportCost (fun x y : ℝ => edist x y ^ 2) L' LRep' := by
    rw [transportCost_swap]; simp_rw [edist_comm]
  have hglue : transportCost (fun x y : ℝ => edist x y ^ 2) L L' ≤
      2 * transportCost (fun x y : ℝ => edist x y ^ 2) L LRep +
      4 * transportCost (fun x y : ℝ => edist x y ^ 2) LRep LRep' +
      4 * transportCost (fun x y : ℝ => edist x y ^ 2) L' LRep' := by
    calc transportCost (fun x y : ℝ => edist x y ^ 2) L L'
        ≤ 2 * (transportCost (fun x y : ℝ => edist x y ^ 2) L LRep +
            transportCost (fun x y : ℝ => edist x y ^ 2) LRep L') :=
          transportCost_edist_sq_le_two_mul_add L LRep L'
      _ ≤ 2 * (transportCost (fun x y : ℝ => edist x y ^ 2) L LRep +
            2 * (transportCost (fun x y : ℝ => edist x y ^ 2) LRep LRep' +
              transportCost (fun x y : ℝ => edist x y ^ 2) LRep' L')) := by
          gcongr; exact transportCost_edist_sq_le_two_mul_add LRep LRep' L'
      _ = 2 * transportCost (fun x y : ℝ => edist x y ^ 2) L LRep +
            4 * transportCost (fun x y : ℝ => edist x y ^ 2) LRep LRep' +
            4 * transportCost (fun x y : ℝ => edist x y ^ 2) L' LRep' := by
          rw [hsymm]; ring
  refine hglue.trans ?_
  calc 2 * transportCost (fun x y : ℝ => edist x y ^ 2) L LRep +
        4 * transportCost (fun x y : ℝ => edist x y ^ 2) LRep LRep' +
        4 * transportCost (fun x y : ℝ => edist x y ^ 2) L' LRep'
      ≤ 2 * ENNReal.ofReal (K_blk / (N : ℝ)) +
        4 * (ENNReal.ofReal (K_diff * |(M : ℝ) / N - (M' : ℝ) / N'| +
          (L₁ / 4) * β ^ 2 *
            ((M : ℝ)⁻¹ * ∑ l : Fin M, u l - (M' : ℝ)⁻¹ * ∑ l : Fin M', u' l) ^ 2) +
          ENNReal.ofReal ((L₂ / 4) * β ^ 3) *
            transportCost (fun x y : ℝ => edist x y ^ 2)
              (empiricalMeasure u) (empiricalMeasure u')) +
        4 * ENNReal.ofReal (K_blk / (N' : ℝ)) := by gcongr
    _ = (2 * ENNReal.ofReal (K_blk / (N : ℝ)) + 4 * ENNReal.ofReal (K_blk / (N' : ℝ)) +
          4 * ENNReal.ofReal (K_diff * |(M : ℝ) / N - (M' : ℝ) / N'| +
            (L₁ / 4) * β ^ 2 *
              ((M : ℝ)⁻¹ * ∑ l : Fin M, u l - (M' : ℝ)⁻¹ * ∑ l : Fin M', u' l) ^ 2)) +
        (4 * ENNReal.ofReal ((L₂ / 4) * β ^ 3)) *
          transportCost (fun x y : ℝ => edist x y ^ 2)
            (empiricalMeasure u) (empiricalMeasure u') := by ring
    _ ≤ ENNReal.ofReal (K₁ * (1 / (N : ℝ) + 1 / (N' : ℝ) + |(M : ℝ) / N - (M' : ℝ) / N'|) +
          L₁ * β ^ 2 * ((M : ℝ)⁻¹ * ∑ l : Fin M, u l - (M' : ℝ)⁻¹ * ∑ l : Fin M', u' l) ^ 2) +
        ENNReal.ofReal (L₂ * β ^ 3) *
          transportCost (fun x y : ℝ => edist x y ^ 2)
            (empiricalMeasure u) (empiricalMeasure u') := by
      refine add_le_add ?_ ?_
      · rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_ofNat 4,
          ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hKblk_nn : 0 ≤ K_blk := by positivity
        have hKdiff_nn : 0 ≤ K_diff := by positivity
        have hKblk_le : 4 * K_blk ≤ K₁ := by
          simp only [K₁]; linarith [le_max_left K_blk (2 * K_diff)]
        have hKdiff_le : 4 * K_diff ≤ K₁ := by
          simp only [K₁]; linarith [le_max_right K_blk (2 * K_diff)]
        have h1 : 2 * (K_blk / (N : ℝ)) ≤ K₁ * (1 / (N : ℝ)) := by
          rw [mul_one_div, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right (by linarith) hN0.le
        have h2 : 4 * (K_blk / (N' : ℝ)) ≤ K₁ * (1 / (N' : ℝ)) := by
          rw [mul_one_div, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right hKblk_le hN'0.le
        have h3 : 4 * (K_diff * |(M : ℝ) / N - (M' : ℝ) / N'|) ≤
            K₁ * |(M : ℝ) / N - (M' : ℝ) / N'| := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hKdiff_le (abs_nonneg _)
        linarith
      · rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        linarith

end EqualColumns

end SpinGlasses

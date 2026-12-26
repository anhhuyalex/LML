/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Limits of normalized logarithms

Let `v z ∈ [0, ∞]` and let `n z : ℕ` tend to infinity along a filter `F`. The number `A ∈ [-∞, ∞]`
is the limit of `log (v z) / n z` if and only if `v z ≥ exp (n z c)` eventually for every real `c <
A`, and `v z ≤ exp (n z c)` eventually for every real `c > A`. The values `0` and `∞` of `v` are
allowed. Mathlib has the upper and lower rate `expGrowthSup` and `expGrowthInf` for sequences. Here
the filter is arbitrary, which is needed for random sequences.

## Main results

* `ENNReal.tendsto_log_div_natCast_iff`: the characterization.
* `ENNReal.tendsto_log_mul_div_natCast`, `ENNReal.tendsto_log_div_div_natCast`: products and
  quotients, if one of the two limits is a real number.
-/

public section

open Filter
open scoped ENNReal Topology

/-- A real number is less than `A + b` if and only if its difference with `b` is less than `A`. -/
theorem EReal.coe_lt_add_coe_iff {A : EReal} {c b : ℝ} :
    (c : EReal) < A + b ↔ ((c - b : ℝ) : EReal) < A := by
  induction A with
  | bot => simp only [EReal.bot_add, not_lt_bot]
  | top => simp only [EReal.top_add_coe, EReal.coe_lt_top]
  | coe a => rw [← EReal.coe_add, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff, sub_lt_iff_lt_add]

/-- The sum `A + b` is less than a real number if and only if `A` is less than the difference. -/
theorem EReal.add_coe_lt_coe_iff {A : EReal} {c b : ℝ} :
    A + b < (c : EReal) ↔ A < ((c - b : ℝ) : EReal) := by
  induction A with
  | bot => simp only [EReal.bot_add, EReal.bot_lt_coe]
  | top => simp only [EReal.top_add_coe, not_top_lt]
  | coe a => rw [← EReal.coe_add, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff, lt_sub_iff_add_lt]

/-- Adding a real number commutes with a supremum. -/
theorem EReal.biSup_add_coe {X : Type*} (J : Set X) (φ : X → EReal) (b : ℝ) :
    ⨆ x ∈ J, (φ x + b) = (⨆ x ∈ J, φ x) + b := by
  refine le_antisymm (iSup₂_le fun x hx => add_le_add_left (le_iSup₂ (f := fun x _ => φ x) x hx) _)
    ?_
  have hle {A B : EReal} : A + b ≤ B ↔ A ≤ B - b :=
    (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot b)) (Or.inl (EReal.coe_ne_top b))).symm
  exact hle.2 (iSup₂_le fun x hx => hle.1 (le_iSup₂ (f := fun x _ => φ x + (b : EReal)) x hx))

namespace ENNReal

variable {Z : Type*} {F : Filter Z} {n : Z → ℕ} {v u w : Z → ℝ≥0∞} {A : EReal}

private theorem log_ofReal_exp_natCast_mul (n : ℕ) (c : ℝ) :
    log (ENNReal.ofReal (Real.exp (n * c))) = n * c := by
  rw [log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, EReal.coe_mul, EReal.coe_natCast]

/-- A lower bound for a normalized logarithm. -/
theorem le_log_div_natCast_iff {n : ℕ} (hn : 0 < n) {c : ℝ} {v : ℝ≥0∞} :
    (c : EReal) ≤ log v / n ↔ ENNReal.ofReal (Real.exp (n * c)) ≤ v := by
  rw [EReal.le_div_iff_mul_le (by exact_mod_cast hn) (EReal.natCast_ne_top n),
    ← log_le_log_iff (x := ENNReal.ofReal _), log_ofReal_exp_natCast_mul, mul_comm]

/-- An upper bound for a normalized logarithm. -/
theorem log_div_natCast_le_iff {n : ℕ} (hn : 0 < n) {c : ℝ} {v : ℝ≥0∞} :
    log v / n ≤ (c : EReal) ↔ v ≤ ENNReal.ofReal (Real.exp (n * c)) := by
  rw [EReal.div_le_iff_le_mul (by exact_mod_cast hn) (EReal.natCast_ne_top n),
    ← log_le_log_iff (y := ENNReal.ofReal _), log_ofReal_exp_natCast_mul]

/-- **The limit of a normalized logarithm by exponential bounds**, with real rates. -/
theorem tendsto_log_div_natCast_iff (hn : Tendsto n F atTop) :
    Tendsto (fun z => log (v z) / n z) F (𝓝 A) ↔
      (∀ c : ℝ, (c : EReal) < A → ∀ᶠ z in F, ENNReal.ofReal (Real.exp (n z * c)) ≤ v z) ∧
      ∀ c : ℝ, A < c → ∀ᶠ z in F, v z ≤ ENNReal.ofReal (Real.exp (n z * c)) := by
  have hpos := hn.eventually (eventually_gt_atTop 0)
  rw [tendsto_order]
  refine ⟨fun h => ⟨fun c hc => ?_, fun c hc => ?_⟩, fun h => ⟨fun b hb => ?_, fun b hb => ?_⟩⟩
  · filter_upwards [hpos, h.1 _ hc] with z hz h1
    exact (le_log_div_natCast_iff hz).1 h1.le
  · filter_upwards [hpos, h.2 _ hc] with z hz h1
    exact (log_div_natCast_le_iff hz).1 h1.le
  · obtain ⟨c, hbc, hcA⟩ := EReal.lt_iff_exists_real_btwn.1 hb
    filter_upwards [hpos, h.1 c hcA] with z hz h1
    exact hbc.trans_le ((le_log_div_natCast_iff hz).2 h1)
  · obtain ⟨c, hAc, hcb⟩ := EReal.lt_iff_exists_real_btwn.1 hb
    filter_upwards [hpos, h.2 c hAc] with z hz h1
    exact ((log_div_natCast_le_iff hz).2 h1).trans_lt hcb

/-- The normalized logarithm of a product, if one limit is a real number. -/
theorem tendsto_log_mul_div_natCast {B : ℝ}
    (hv : Tendsto (fun z => log (v z) / n z) F (𝓝 A))
    (hu : Tendsto (fun z => log (u z) / n z) F (𝓝 (B : EReal))) :
    Tendsto (fun z => log (v z * u z) / n z) F (𝓝 (A + B)) := by
  have h := (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot B))
    (Or.inr (EReal.coe_ne_top B))).tendsto.comp (hv.prodMk_nhds hu)
  refine h.congr fun z => ?_
  simp only [Function.comp_apply]
  rw [log_mul_add, EReal.add_div_of_nonneg_right (by exact_mod_cast Nat.zero_le _)]

/-- The normalized logarithm of a quotient, if the limit for the denominator is a real number. -/
theorem tendsto_log_div_div_natCast {B : ℝ}
    (hv : Tendsto (fun z => log (v z) / n z) F (𝓝 A))
    (hu : Tendsto (fun z => log (u z) / n z) F (𝓝 (B : EReal))) :
    Tendsto (fun z => log (v z / u z) / n z) F (𝓝 (A - B)) := by
  have h1 : Tendsto (fun z => log (u z)⁻¹ / n z) F (𝓝 ((-B : ℝ) : EReal)) := by
    simp only [log_inv, div_eq_mul_inv, neg_mul, EReal.coe_neg]
    simp only [div_eq_mul_inv] at hu
    exact (continuous_neg.tendsto _).comp hu
  simpa only [div_eq_mul_inv, sub_eq_add_neg, EReal.coe_neg] using
    tendsto_log_mul_div_natCast hv h1

/-- A constant factor is smaller than every exponential gain. -/
theorem eventually_mul_exp_le (hn : Tendsto n F atTop) {c c' : ℝ} (hc : c < c') {V : ℝ≥0∞}
    (hV : V ≠ ∞) : ∀ᶠ z in F, V * ENNReal.ofReal (Real.exp (n z * c)) ≤
      ENNReal.ofReal (Real.exp (n z * c')) := by
  have h1 : Tendsto (fun z => Real.exp (n z * (c' - c))) F atTop :=
    Real.tendsto_exp_atTop.comp
      ((tendsto_natCast_atTop_atTop.comp hn).atTop_mul_const (sub_pos.2 hc))
  filter_upwards [h1.eventually_ge_atTop V.toReal] with z hz
  calc V * ENNReal.ofReal (Real.exp (n z * c))
      ≤ ENNReal.ofReal (Real.exp (n z * (c' - c))) * ENNReal.ofReal (Real.exp (n z * c)) := by
        gcongr
        exact (ENNReal.le_ofReal_iff_toReal_le hV (Real.exp_pos _).le).2 hz
    _ = ENNReal.ofReal (Real.exp (n z * c')) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        ring

/-- **A term with a smaller rate can be dropped.** If `u ≤ v + w` and the rate of `w` is smaller
than the rate `A` of `u`, then `v` is at least `exp (n c)` for every `c < A`. -/
theorem eventually_exp_le_of_le_add {B : EReal} (hn : Tendsto n F atTop)
    (hu : Tendsto (fun z => log (u z) / n z) F (𝓝 A))
    (hw : Tendsto (fun z => log (w z) / n z) F (𝓝 B)) (hBA : B < A)
    (h : ∀ᶠ z in F, u z ≤ v z + w z) {c : ℝ} (hc : (c : EReal) < A) :
    ∀ᶠ z in F, ENNReal.ofReal (Real.exp (n z * c)) ≤ v z := by
  obtain ⟨c₁, hc₁, hA₁⟩ := EReal.lt_iff_exists_real_btwn.1 (max_lt hc hBA)
  obtain ⟨c₂, hc₂, hA₂⟩ := EReal.lt_iff_exists_real_btwn.1 hA₁
  obtain ⟨hcc, hBc⟩ := max_lt_iff.1 hc₁
  filter_upwards [h, ((tendsto_log_div_natCast_iff hn).1 hu).1 c₂ hA₂,
    ((tendsto_log_div_natCast_iff hn).1 hw).2 c₁ hBc,
    eventually_mul_exp_le hn (EReal.coe_lt_coe_iff.1 hc₂) ENNReal.ofNat_ne_top (V := 2)]
    with z hz hzu hzw hz2
  have h1 : ENNReal.ofReal (Real.exp (n z * c₁)) ≤ v z := by
    refine (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal (Real.exp (n z * c₁)))
      ENNReal.ofReal_ne_top).1 ?_
    rw [← two_mul]
    exact hz2.trans (hzu.trans (hz.trans (by gcongr)))
  refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) h1
  exact mul_le_mul_of_nonneg_left (EReal.coe_lt_coe_iff.1 hcc).le (Nat.cast_nonneg _)

end ENNReal

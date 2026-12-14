/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Empirical
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCost
public import LeanMachineLearning.ForMathlib.Probability.Distributions.UniformMinimumCoupling
public import LeanMachineLearning.ForMathlib.Probability.Moments.RandomWeightedSum
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.UniformCostWeights
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostEmpirical
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostQuadratic
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Operator scaling estimates for the assignment problem (Talagrand, Section 7.6)

We formalize the technical scaling estimates of Section 7.6 of Talagrand's
*Mean Field Models for Spin Glasses* (Volume I):

1. **Proposition 7.6.8 (block repetition):** Repeating each term of `u : Fin M → [0, 1]` exactly
   `R` times and scaling `N` to `N * R` changes the law of `(∑ a_N(ℓ) u(ℓ))⁻¹` by at most
   `K(α, κ) / N` in the quadratic transport cost `Δ`. The proof couples each weight with the sum of
   its `R` repetitions by the minimum coupling of Lemma 7.6.9
   (`ProbabilityTheory.map_exp_neg_min_coupling_and_integral_abs_sub_le`) and bounds the second
   moment by `ProbabilityTheory.lintegral_sq_sum_div_sq_mul_sq_le_of_indep`.
2. **Proposition 7.6.7 (equal column count, repaired term I):** When `M = M'`, comparing
   `(∑ a_N(ℓ) u(ℓ))⁻¹` and `(∑ a_{N'}(ℓ) u'(ℓ))⁻¹` by coupling on the same uniforms `X_ℓ`
   splits into a weight-difference term `I` (repaired by expanding the square into diagonal and
   off-diagonal parts, avoiding the book's lost factor `M`) and a coefficient-difference term `II`
   (bounded by Proposition 7.4.5).
3. **Proposition 7.6.1 (general scaling comparison):** Combining Propositions 7.6.8 and 7.6.7
   by passing to `M * M'` columns, for any `N ≤ M ≤ κ N` and `N' ≤ M' ≤ κ N'` and `β ≤ α / 160`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 7.6,
  Propositions 7.6.1, 7.6.7 and 7.6.8.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal SpinGlasses.Assignment

namespace SpinGlasses

local notation "unifLaw" => (volume.restrict (Icc (0 : ℝ) 1))

/-! ### Section 1: Block repetition (Proposition 7.6.8) -/

section BlockRepetition

/-- **Negative fourth moment for a uniform-cost weighted sum** (used in Propositions 7.6.7 and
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
  have : IsProbabilityMeasure unifLaw := ⟨by simp⟩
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
Given `γ ≥ 1`, `R ≥ 1`, and `u : ι → [0, 1]` on a finite index type `ι` with `s + 2 ≤ ∑ u` and
`16 γ ≤ s`, let `uRep : ι × Fin R → ℝ` repeat each `u(l)` `R` times (`uRep (l, r) = u l`). Then
the laws of `(∑_{l : ι} a_γ(l) u(l))⁻¹` and `(∑_{p : ι × Fin R} a_{γ R}(p) uRep(p))⁻¹` satisfy
`Δ(L₁, L₂) ≤ ENNReal.ofReal ((9 / 4 * |ι| / γ^2 + 4 * |ι|^2 / γ^4) * 2 * (2 e γ / s)^4)`.

With `γ = β N`, `|ι| ≤ κ N`, `s = α N / 8` (so `γ / s = 8 β / α`), the right-hand side is at most
`K(α, κ) / N` (more precisely, of order `β² / N + 1 / N²`). -/
theorem transportCost_edist_sq_inv_sum_blockRepeat_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ℕ} (hR : 0 < R) {γ : ℝ} (hγ : 1 ≤ γ)
    {u : ι → ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {s : ℝ} (hs : s + 2 ≤ ∑ l : ι, u l) (hγs : 16 * γ ≤ s) :
    let Q₁ := Measure.pi fun _ : ι => weightLaw[γ]
    let Q₂ := Measure.pi fun _ : ι × Fin R => weightLaw[γ * R]
    transportCost (fun x y : ℝ => edist x y ^ 2)
        (Q₁.map fun a => (∑ l : ι, a l * u l)⁻¹)
        (Q₂.map fun b => (∑ p : ι × Fin R, b p * u p.1)⁻¹) ≤
      ENNReal.ofReal (((9 / 4) * (Fintype.card ι : ℝ) / γ ^ 2 +
          4 * (Fintype.card ι : ℝ) ^ 2 / γ ^ 4) *
        (2 * (2 * exp 1 * γ / s) ^ 4)) := by
  intro Q₁ Q₂
  have : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  have : IsProbabilityMeasure unifLaw := ⟨by simp⟩
  have : IsProbabilityMeasure weightLaw[γ] := isProbabilityMeasure_map_exp_neg_mul γ
  have : IsProbabilityMeasure weightLaw[γ * R] := isProbabilityMeasure_map_exp_neg_mul (γ * R)
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 hR
  set ν := Measure.pi fun _ : Fin R => unifLaw
  set P := Measure.pi fun _ : ι => ν
  -- Coupled weights `Y, Y' : (Fin R → ℝ) → ℝ` from Lemma 7.6.9
  let Y : (Fin R → ℝ) → ℝ := fun x => exp (-(γ * (1 - (1 - univ.inf' univ_nonempty x) ^ R)))
  let Y' : (Fin R → ℝ) → ℝ := fun x => ∑ r : Fin R, exp (-(γ * R * x r))
  have hYm : Measurable Y :=
    (measurable_const.mul
      (measurable_const.sub ((measurable_const.sub measurable_min).pow_const R))).neg.exp
  have hY'm : Measurable Y' :=
    Finset.measurable_sum _ fun r _ => (measurable_const.mul (measurable_pi_apply r)).neg.exp
  obtain ⟨hY_law, hD1_int, hD1_le, hD2_int, hD2_le⟩ :=
    map_exp_neg_min_coupling_and_integral_abs_sub_le hR hγ0
  -- Coupled sums `S, S' : (ι → Fin R → ℝ) → ℝ`
  let S : (ι → Fin R → ℝ) → ℝ := fun x => ∑ l : ι, Y (x l) * u l
  let S' : (ι → Fin R → ℝ) → ℝ := fun x => ∑ l : ι, Y' (x l) * u l
  have hSm : Measurable S :=
    Finset.measurable_sum _ fun l _ => (hYm.comp (measurable_pi_apply l)).mul measurable_const
  have hS'm : Measurable S' :=
    Finset.measurable_sum _ fun l _ => (hY'm.comp (measurable_pi_apply l)).mul measurable_const
  -- Marginal 1: `P.map (fun x => (S x)⁻¹) = Q₁.map (fun a => (∑ l, a l * u l)⁻¹)`
  have hS_law : P.map (fun x => (S x)⁻¹) = Q₁.map (fun a => (∑ l : ι, a l * u l)⁻¹) := by
    let Φ₁ : (ι → Fin R → ℝ) → (ι → ℝ) := fun x l => Y (x l)
    have hΦ₁m : Measurable Φ₁ := measurable_pi_iff.2 fun l => hYm.comp (measurable_pi_apply l)
    have hΦ₁_map : P.map Φ₁ = Q₁ := by
      rw [Measure.pi_map_pi fun _ => hYm.aemeasurable]
      congr 1; funext _; exact hY_law
    have hcomp : (fun x => (S x)⁻¹) = (fun a : ι → ℝ => (∑ l : ι, a l * u l)⁻¹) ∘ Φ₁ := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) hΦ₁m, hΦ₁_map]
  -- Marginal 2: `P.map (fun x => (S' x)⁻¹) = Q₂.map (fun b => (∑ p, b p * u p.1)⁻¹)`
  have hmp_e : MeasurePreserving (MeasurableEquiv.curry ι (Fin R) ℝ).symm P
      (Measure.pi fun _ : ι × Fin R => unifLaw) :=
    measurePreserving_curry_symm (fun (_ : ι) (_ : Fin R) => unifLaw)
  let Φ₂ : (ι → Fin R → ℝ) → (ι × Fin R → ℝ) :=
    fun x p => exp (-(γ * R * x p.1 p.2))
  have hΦ₂m : Measurable Φ₂ := measurable_pi_iff.2 fun p => by
    have hcoord : Measurable (fun x : ι → Fin R → ℝ => x p.1 p.2) :=
      (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
    exact (measurable_const.mul hcoord).neg.exp
  have hΦ₂_map : P.map Φ₂ = Q₂ := by
    let ψ : (ι × Fin R → ℝ) → (ι × Fin R → ℝ) := fun z p => exp (-(γ * R * z p))
    have hψm : Measurable ψ := measurable_pi_iff.2 fun p =>
      (measurable_const.mul (measurable_pi_apply p)).neg.exp
    have hcomp : Φ₂ = ψ ∘ (MeasurableEquiv.curry ι (Fin R) ℝ).symm := rfl
    rw [hcomp, ← Measure.map_map hψm hmp_e.measurable, hmp_e.map_eq,
      Measure.pi_map_pi fun _ => (by fun_prop : Measurable fun t : ℝ =>
        exp (-(γ * R * t))).aemeasurable]
  have hS'_eq : ∀ x, S' x = ∑ p : ι × Fin R, Φ₂ x p * u p.1 := fun x => by
    simp only [S', Y', Φ₂, sum_mul, Fintype.sum_prod_type]
  have hS'_law : P.map (fun x => (S' x)⁻¹) =
      Q₂.map (fun b => (∑ p : ι × Fin R, b p * u p.1)⁻¹) := by
    have hcomp : (fun x => (S' x)⁻¹) =
        (fun b : ι × Fin R → ℝ => (∑ p : ι × Fin R, b p * u p.1)⁻¹) ∘ Φ₂ := by
      funext x; exact congrArg Inv.inv (hS'_eq x)
    rw [hcomp, ← Measure.map_map (by fun_prop) hΦ₂m, hΦ₂_map]
  -- Apply `transportCost_le_lintegral` to the coupling `(S⁻¹, S'⁻¹)`
  refine (transportCost_le_lintegral (P := P) (X := fun x => (S x)⁻¹) (Y := fun x => (S' x)⁻¹)
    ⟨(hSm.inv).aemeasurable, hS_law⟩ ⟨(hS'm.inv).aemeasurable, hS'_law⟩
    (measurable_edist.pow_const 2)).trans ?_
  -- Set up negative-fourth-moment helpers for `S` and `S'` with 1 or 2 blocks removed
  set M4 : ℝ := 2 * (2 * exp 1 * γ / s) ^ 4 with hM4_def
  have hM4_nn : 0 ≤ M4 := by positivity
  -- Helper for `v : ι → [0, 1]` with `s ≤ ∑ v`
  have hS_neg4 : ∀ v : ι → ℝ, 0 ≤ v → v ≤ 1 → s ≤ ∑ l, v l →
      (∀ᵐ x ∂P, 0 < ∑ l, Y (x l) * v l) ∧
      Integrable (fun x => (∑ l, Y (x l) * v l) ^ (-4 : ℝ)) P ∧
      ∫ x, (∑ l, Y (x l) * v l) ^ (-4 : ℝ) ∂P ≤ M4 := by
    intro v hv0 hv1 hsv
    let Φ₁ : (ι → Fin R → ℝ) → (ι → ℝ) := fun x l => Y (x l)
    have hΦ₁m : Measurable Φ₁ := measurable_pi_iff.2 fun l => hYm.comp (measurable_pi_apply l)
    have hΦ₁_map : P.map Φ₁ = Q₁ := by
      rw [Measure.pi_map_pi fun _ => hYm.aemeasurable]
      congr 1; funext _; exact hY_law
    have hmp₁ : MeasurePreserving Φ₁ P Q₁ := ⟨hΦ₁m, hΦ₁_map⟩
    have h01 : ∀ᵐ t ∂weightLaw[γ], t ∈ Icc (0 : ℝ) 1 :=
      (ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ ht => ⟨(exp_pos (-γ)).le.trans ht.1, ht.2⟩
    have hθs : 8 ≤ (2 * γ)⁻¹ * s := by
      rw [← div_eq_inv_mul]; exact (le_div_iff₀ (by positivity)).2 (by linarith)
    obtain ⟨hpos_w, hint_w, hle_w⟩ := integral_rpow_neg_sum_mul_pi_le (ι := ι) h01
      (by positivity : (0 : ℝ) ≤ (2 * γ)⁻¹)
      (fun t ht => integral_exp_neg_mul_map_exp_neg_mul_le hγ ht) hv0 hv1 hsv (q := 4)
      (by norm_num) (by linarith)
    have hcomm : ∀ a : ι → ℝ, ∑ l, a l * v l = ∑ l, v l * a l := fun a =>
      sum_congr rfl fun l _ => mul_comm _ _
    refine ⟨(hmp₁.quasiMeasurePreserving.ae hpos_w).mono fun x hx => by rwa [hcomm (Φ₁ x)], ?_, ?_⟩
    · exact (hmp₁.integrable_comp_of_integrable hint_w).congr
        (Filter.Eventually.of_forall fun x => by simp only [Function.comp_apply, Φ₁, hcomm])
    · rw [show ∫ x, (∑ l, Y (x l) * v l) ^ (-4 : ℝ) ∂P =
          ∫ a, (∑ l, v l * a l) ^ (-4 : ℝ) ∂Q₁ from by
        rw [← hΦ₁_map, integral_map hΦ₁m.aemeasurable
          (by fun_prop : Measurable fun a : ι → ℝ =>
            (∑ l, v l * a l) ^ (-4 : ℝ)).aestronglyMeasurable]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only [Φ₁, hcomm])]
      refine hle_w.trans_eq ?_
      rw [hM4_def, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]
      congr 2
      field_simp
  have hS'_neg4 : ∀ v : ι → ℝ, 0 ≤ v → v ≤ 1 → s ≤ ∑ l, v l →
      (∀ᵐ x ∂P, 0 < ∑ l, Y' (x l) * v l) ∧
      Integrable (fun x => (∑ l, Y' (x l) * v l) ^ (-4 : ℝ)) P ∧
      ∫ x, (∑ l, Y' (x l) * v l) ^ (-4 : ℝ) ∂P ≤ M4 := by
    intro v hv0 hv1 hsv
    have hmp₂ : MeasurePreserving Φ₂ P Q₂ := ⟨hΦ₂m, hΦ₂_map⟩
    have hγR : 1 ≤ γ * R := one_le_mul_of_one_le_of_one_le hγ (Nat.one_le_cast.2 hR)
    have h01 : ∀ᵐ t ∂weightLaw[γ * R], t ∈ Icc (0 : ℝ) 1 :=
      (ae_map_exp_neg_mul_mem_Icc (by positivity)).mono fun _ ht =>
        ⟨(exp_pos (-(γ * R))).le.trans ht.1, ht.2⟩
    have hv_sum : s * R ≤ ∑ p : ι × Fin R, v p.1 := by
      rw [Fintype.sum_prod_type]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_sum, mul_comm (R : ℝ)]
      exact mul_le_mul_of_nonneg_right hsv hR0.le
    have hθs : 8 ≤ (2 * (γ * R))⁻¹ * (s * R) := by
      rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      nlinarith
    obtain ⟨hpos_w, hint_w, hle_w⟩ := integral_rpow_neg_sum_mul_pi_le (ι := ι × Fin R) h01
      (by positivity : (0 : ℝ) ≤ (2 * (γ * R))⁻¹)
      (fun t ht => integral_exp_neg_mul_map_exp_neg_mul_le hγR ht)
      (fun p => hv0 p.1) (fun p => hv1 p.1) hv_sum (q := 4) (by norm_num) (by linarith)
    have hsum_v : ∀ x : ι → Fin R → ℝ,
        ∑ l : ι, Y' (x l) * v l = ∑ p : ι × Fin R, v p.1 * Φ₂ x p := fun x => by
      simp only [Y', Φ₂, sum_mul, Fintype.sum_prod_type]
      exact sum_congr rfl fun l _ => sum_congr rfl fun r _ => mul_comm _ _
    refine ⟨(hmp₂.quasiMeasurePreserving.ae hpos_w).mono fun x hx => by rwa [hsum_v], ?_, ?_⟩
    · exact (hmp₂.integrable_comp_of_integrable hint_w).congr
        (Filter.Eventually.of_forall fun x => by simp only [Function.comp_apply, hsum_v])
    · rw [show ∫ x, (∑ l, Y' (x l) * v l) ^ (-4 : ℝ) ∂P =
          ∫ b, (∑ p : ι × Fin R, v p.1 * b p) ^ (-4 : ℝ) ∂Q₂ from by
        rw [← hΦ₂_map, integral_map hΦ₂m.aemeasurable
          (by fun_prop : Measurable fun b : ι × Fin R → ℝ =>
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
        ENNReal.ofReal ((∑ l : ι, D (x l)) ^ 2 / (S x ^ 2 * S' x ^ 2)) := by
    filter_upwards [hSpos, hS'pos] with x hS0 hS'0
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiff : (S x)⁻¹ - (S' x)⁻¹ = (S' x - S x) / (S x * S' x) := by
      field_simp
    rw [hdiff, div_pow, mul_pow]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have habs : |S' x - S x| ≤ ∑ l : ι, D (x l) := by
      rw [show S' x - S x = ∑ l : ι, (Y' (x l) - Y (x l)) * u l by
        simp only [S', S, ← sum_sub_distrib, sub_mul]]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
      rw [abs_mul, abs_of_nonneg (hu0 l), abs_sub_comm]
      exact mul_le_of_le_one_right (abs_nonneg _) (hu1 l)
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  refine (lintegral_mono_ae hpt_edist).trans ?_
  -- Apply `lintegral_sq_sum_div_sq_mul_sq_le_of_indep`
  have hY0 : ∀ l : ι, ∀ x : ι → Fin R → ℝ, 0 ≤ Y (x l) := fun _ _ => (exp_pos _).le
  have hY'0 : ∀ l : ι, ∀ x : ι → Fin R → ℝ, 0 ≤ Y' (x l) := fun _ _ =>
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
  have hD1_le' : ∫ z, D z ∂ν ≤ 2 / γ ^ 2 := hD1_le.trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith)
  have hD1_nn : 0 ≤ ∫ z, D z ∂ν := integral_nonneg fun _ => abs_nonneg _
  have hD2_le' : ∫ z, D z ^ 2 ∂ν ≤ 9 / (4 * γ ^ 2) := by
    simpa only [D, sq_abs] using hD2_le
  have hD1_sq : (∫ z, D z ∂ν) ^ 2 ≤ (2 / γ ^ 2) ^ 2 := pow_le_pow_left₀ hD1_nn hD1_le' 2
  calc (Fintype.card ι : ℝ) * (∫ z, D z ^ 2 ∂ν) * M4 +
          (Fintype.card ι : ℝ) ^ 2 * (∫ z, D z ∂ν) ^ 2 * M4
      ≤ (Fintype.card ι : ℝ) * (9 / (4 * γ ^ 2)) * M4 +
          (Fintype.card ι : ℝ) ^ 2 * (2 / γ ^ 2) ^ 2 * M4 := by gcongr
    _ = ((9 / 4) * (Fintype.card ι : ℝ) / γ ^ 2 +
          4 * (Fintype.card ι : ℝ) ^ 2 / γ ^ 4) * M4 := by ring

end BlockRepetition

/-! ### Section 2: Equal column count (Proposition 7.6.7, repaired term I) -/

section EqualColumns

/-- **Term I of Proposition 7.6.7 (repaired):** for `1 ≤ γ' ≤ γ`, `u, u' : ι → [0, 1]` with
`s + 2 ≤ ∑ u, ∑ u'` and `16 γ ≤ s`, bounding the `L²` integral of
`(∑ (exp (-γ' xₗ) - exp (-γ xₗ))) / (S(x) S'(x))` by splitting into diagonal and off-diagonal
parts via `lintegral_sq_sum_div_sq_mul_sq_le_of_indep`. -/
private theorem lintegral_sq_sum_exp_sub_div_sq_mul_sq_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {γ γ' : ℝ} (hγ' : 1 ≤ γ') (hγ'γ : γ' ≤ γ)
    {u u' : ι → ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hu0' : 0 ≤ u') (hu1' : u' ≤ 1)
    {s : ℝ} (hs : s + 2 ≤ ∑ l : ι, u l) (hs' : s + 2 ≤ ∑ l : ι, u' l)
    (hγs : 16 * γ ≤ s) :
    let P := Measure.pi fun _ : ι => unifLaw
    let D : ℝ → ℝ := fun t => exp (-(γ' * t)) - exp (-(γ * t))
    let S : (ι → ℝ) → ℝ := fun x => ∑ l : ι, u l * exp (-(γ * x l))
    let S' : (ι → ℝ) → ℝ := fun x => ∑ l : ι, u' l * exp (-(γ' * x l))
    let d := 1 / γ' - 1 / γ
    let M4 := 2 * (2 * exp 1 * γ / s) ^ 4
    ∫⁻ x, ENNReal.ofReal ((∑ l : ι, D (x l)) ^ 2 / (S x ^ 2 * S' x ^ 2)) ∂P ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) * d * M4 + (Fintype.card ι : ℝ) ^ 2 * d ^ 2 * M4) := by
  intro P D S S' d M4
  have : IsProbabilityMeasure unifLaw := ⟨by simp⟩
  have hγ'0 : 0 < γ' := zero_lt_one.trans_le hγ'
  have hγ : 1 ≤ γ := hγ'.trans hγ'γ
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hs0 : 0 < s := by linarith
  have hM4_nn : 0 ≤ M4 := by positivity
  have hDm : Measurable D :=
    (measurable_const.mul measurable_id).neg.exp.sub (measurable_const.mul measurable_id).neg.exp
  have hbox : ∀ᵐ x ∂P, ∀ l : ι, x l ∈ Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro l
    exact (measurePreserving_eval (fun _ : ι => unifLaw) l).quasiMeasurePreserving.ae
      (ae_restrict_mem measurableSet_Icc)
  have hD_box : ∀ᵐ t ∂unifLaw, D t ∈ Icc (0 : ℝ) 1 :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => by
      refine ⟨sub_nonneg.2 (exp_le_exp.2 (by nlinarith [ht.1])), ?_⟩
      have h1 : exp (-(γ' * t)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [ht.1])
      linarith [exp_pos (-(γ * t))]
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
        integral_rpow_neg_four_unif_weighted_sum_le hγ hv0 hv1 hsv hγs
      obtain ⟨h2p, h2i, h2l⟩ :=
        integral_rpow_neg_four_unif_weighted_sum_le hγ hv0' hv1' hsv' hγs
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
        integral_rpow_neg_four_unif_weighted_sum_le hγ hv0 hv1 hsv hγs
      obtain ⟨h2p, h2i, h2l⟩ :=
        integral_rpow_neg_four_unif_weighted_sum_le hγ hv0' hv1' hsv' hγs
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
  have hd_sq : (∫ t, D t ∂unifLaw) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hED_nn hED_le 2
  gcongr

/-- **Term II of Proposition 7.6.7:** applying the three-term Proposition 7.4.5 bound
(`integral_sq_div_sq_mul_sq_le`) to the uniform-cost weight law `weightLaw[γ]`. -/
private theorem lintegral_sq_sum_sub_mul_div_sq_mul_sq_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {γ : ℝ} (hγ : 1 ≤ γ)
    {u u' : ι → ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hu0' : 0 ≤ u') (hu1' : u' ≤ 1)
    {s : ℝ} (hs : s + 2 ≤ ∑ l : ι, u l) (hs' : s + 2 ≤ ∑ l : ι, u' l)
    (hγs : 24 * γ ≤ s) :
    let P := Measure.pi fun _ : ι => unifLaw
    let S : (ι → ℝ) → ℝ := fun x => ∑ l : ι, u l * exp (-(γ * x l))
    let Stilde : (ι → ℝ) → ℝ := fun x => ∑ l : ι, u' l * exp (-(γ * x l))
    ∫⁻ x, ENNReal.ofReal ((∑ l : ι, (u l - u' l) * exp (-(γ * x l))) ^ 2 /
        (S x ^ 2 * Stilde x ^ 2)) ∂P ≤
      ENNReal.ofReal (4 * (2 * exp 1 * γ / s) ^ 4 *
            ((1 / γ) ^ 2 * (∑ l : ι, (u l - u' l)) ^ 2 +
              (1 / (2 * γ)) * ∑ l : ι, (u l - u' l) ^ 2) +
          80 * (1 / γ) ^ 2 * (2 * exp 1 * γ / s) ^ 6 *
            (∑ l : ι, |u l - u' l|) ^ 2) := by
  intro P S Stilde
  have : IsProbabilityMeasure unifLaw := ⟨by simp⟩
  have : IsProbabilityMeasure weightLaw[γ] := isProbabilityMeasure_map_exp_neg_mul γ
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hs0 : 0 < s := by linarith
  let Q := Measure.pi fun _ : ι => weightLaw[γ]
  let φ : (ι → ℝ) → (ι → ℝ) := fun x l => exp (-(γ * x l))
  have hφm : Measurable φ := measurable_pi_iff.2 fun l =>
    (measurable_const.mul (measurable_pi_apply l)).neg.exp
  have hφ_map : P.map φ = Q := by
    rw [Measure.pi_map_pi fun _ =>
      (by fun_prop : Measurable fun t : ℝ => exp (-(γ * t))).aemeasurable]
  have h01 : ∀ᵐ t ∂weightLaw[γ], t ∈ Icc (0 : ℝ) 1 :=
    (ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ ht => ⟨(exp_pos (-γ)).le.trans ht.1, ht.2⟩
  have hθs : 12 ≤ (2 * γ)⁻¹ * s := by
    rw [← div_eq_inv_mul]; exact (le_div_iff₀ (by positivity)).2 (by linarith)
  have hprop := integral_sq_div_sq_mul_sq_le (ι := ι) h01
    (integral_map_exp_neg_mul_le hγ0) (integral_sq_map_exp_neg_mul_le hγ0)
    (by positivity : (0 : ℝ) ≤ (2 * γ)⁻¹)
    (fun t ht => integral_exp_neg_mul_map_exp_neg_mul_le hγ ht)
    hu0 hu1 hu0' hu1' hs hs' hθs (fun l => u l - u' l)
  let g : (ι → ℝ) → ℝ := fun a =>
    (∑ l : ι, (u l - u' l) * a l) ^ 2 /
      ((∑ l : ι, u l * a l) ^ 2 * (∑ l : ι, u' l * a l) ^ 2)
  have hgm : Measurable g := by fun_prop
  have hmp : MeasurePreserving φ P Q := ⟨hφm, hφ_map⟩
  rw [show ∫⁻ x, ENNReal.ofReal ((∑ l : ι, (u l - u' l) * exp (-(γ * x l))) ^ 2 /
        (S x ^ 2 * Stilde x ^ 2)) ∂P =
      ∫⁻ a, ENNReal.ofReal (g a) ∂Q from hmp.lintegral_comp hgm.ennreal_ofReal]
  obtain ⟨hpu, hiu, _⟩ := integral_rpow_neg_sum_mul_pi_le (ι := ι) h01
    (by positivity : (0 : ℝ) ≤ (2 * γ)⁻¹)
    (fun t ht => integral_exp_neg_mul_map_exp_neg_mul_le hγ ht) hu0 hu1 (s := s) (by linarith)
    (q := 4) (by norm_num) (by linarith)
  obtain ⟨hpu', hiu', _⟩ := integral_rpow_neg_sum_mul_pi_le (ι := ι) h01
    (by positivity : (0 : ℝ) ≤ (2 * γ)⁻¹)
    (fun t ht => integral_exp_neg_mul_map_exp_neg_mul_le hγ ht) hu0' hu1' (s := s) (by linarith)
    (q := 4) (by norm_num) (by linarith)
  have hbox_Q := ae_forall_mem_Icc_pi (ι := ι) h01
  have hg_int : Integrable g Q := by
    refine ((hiu.add hiu').const_mul ((Fintype.card ι : ℝ) ^ 2 / 2)).mono'
      hgm.aestronglyMeasurable ?_
    filter_upwards [hbox_Q, hpu, hpu'] with a ha h1 h2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hnum : (∑ l : ι, (u l - u' l) * a l) ^ 2 ≤ (Fintype.card ι : ℝ) ^ 2 := by
      have habs : |∑ l : ι, (u l - u' l) * a l| ≤ Fintype.card ι := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ l : ι, |(u l - u' l) * a l| ≤ ∑ _l : ι, (1 : ℝ) :=
              sum_le_sum fun l _ => by
                rw [abs_mul, abs_of_nonneg (ha l).1]
                have hu0l : 0 ≤ u l := hu0 l
                have hu1l : u l ≤ 1 := hu1 l
                have hu0'l : 0 ≤ u' l := hu0' l
                have hu1'l : u' l ≤ 1 := hu1' l
                have h1u : |u l - u' l| ≤ 1 := by rw [abs_le]; constructor <;> linarith
                nlinarith [(ha l).1, (ha l).2]
          _ = Fintype.card ι := by simp
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hinv : ((∑ l : ι, u l * a l) ^ 2 * (∑ l : ι, u' l * a l) ^ 2)⁻¹ ≤
        ((∑ l : ι, u l * a l) ^ (-4 : ℝ) + (∑ l : ι, u' l * a l) ^ (-4 : ℝ)) / 2 := by
      have e1 : (∑ l : ι, u l * a l) ^ (-4 : ℝ) = ((∑ l : ι, u l * a l) ^ 2)⁻¹ ^ 2 := by
        rw [rpow_neg h1.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]; ring
      have e2 : (∑ l : ι, u' l * a l) ^ (-4 : ℝ) = ((∑ l : ι, u' l * a l) ^ 2)⁻¹ ^ 2 := by
        rw [rpow_neg h2.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]; ring
      rw [e1, e2, mul_inv]
      nlinarith [sq_nonneg (((∑ l : ι, u l * a l) ^ 2)⁻¹ - ((∑ l : ι, u' l * a l) ^ 2)⁻¹)]
    calc g a = (∑ l : ι, (u l - u' l) * a l) ^ 2 *
          ((∑ l : ι, u l * a l) ^ 2 * (∑ l : ι, u' l * a l) ^ 2)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (Fintype.card ι : ℝ) ^ 2 *
          (((∑ l : ι, u l * a l) ^ (-4 : ℝ) + (∑ l : ι, u' l * a l) ^ (-4 : ℝ)) / 2) :=
        mul_le_mul hnum hinv (by positivity) (by positivity)
      _ = (Fintype.card ι : ℝ) ^ 2 / 2 *
          ((∑ l : ι, u l * a l) ^ (-4 : ℝ) + (∑ l : ι, u' l * a l) ^ (-4 : ℝ)) := by ring
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int
    (Filter.Eventually.of_forall fun a => by positivity)]
  refine ENNReal.ofReal_le_ofReal (hprop.trans_eq ?_)
  have heq : exp 1 / ((2 * γ)⁻¹ * s) = 2 * exp 1 * γ / s := by field_simp
  rw [heq]

/-- **Talagrand, Proposition 7.6.7 (equal column count, repaired term I), scale-free form.**
Given `1 ≤ γ' ≤ γ`, `u, u' : ι → [0, 1]` on a finite index type `ι`, and `s > 0` with
`s + 2 ≤ ∑ u`, `s + 2 ≤ ∑ u'`, and `24 γ ≤ s`, let `Q = (weightLaw[γ])^ι` and
`Q' = (weightLaw[γ'])^ι`. Then, writing `d_mean = 1 / γ' - 1 / γ` and
`M4 = 2 * (2 e γ / s)^4`,
```
Δ(L((∑ a_γ u)⁻¹), L((∑ a_{γ'} u')⁻¹))
  ≤ 2 * (|ι| * d_mean + |ι|^2 * d_mean^2) * M4
    + 2 * (4 * (2 e γ / s)^4 * (γ⁻² (∑ (u - u'))² + (2 γ)⁻¹ ∑ (u - u')²)
           + 80 * γ⁻² * (2 e γ / s)^6 * (∑ |u - u'|)²).
```
This repairs term I (notes Section 4, finding F9) by splitting `(∑ (a' - a) u')²` into diagonal
and off-diagonal parts, avoiding the book's lost factor `|ι|`. -/
theorem transportCost_edist_sq_inv_sum_sameCard_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {γ γ' : ℝ} (hγ' : 1 ≤ γ') (hγ'γ : γ' ≤ γ)
    {u u' : ι → ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hu0' : 0 ≤ u') (hu1' : u' ≤ 1)
    {s : ℝ} (hs : s + 2 ≤ ∑ l : ι, u l) (hs' : s + 2 ≤ ∑ l : ι, u' l)
    (hγs : 24 * γ ≤ s) :
    let Q := Measure.pi fun _ : ι => weightLaw[γ]
    let Q' := Measure.pi fun _ : ι => weightLaw[γ']
    let d := 1 / γ' - 1 / γ
    let M4 := 2 * (2 * exp 1 * γ / s) ^ 4
    transportCost (fun x y : ℝ => edist x y ^ 2)
        (Q.map fun a => (∑ l : ι, a l * u l)⁻¹)
        (Q'.map fun a => (∑ l : ι, a l * u' l)⁻¹) ≤
      ENNReal.ofReal (2 * ((Fintype.card ι : ℝ) * d * M4 +
          (Fintype.card ι : ℝ) ^ 2 * d ^ 2 * M4) +
        2 * (4 * (2 * exp 1 * γ / s) ^ 4 *
              ((1 / γ) ^ 2 * (∑ l : ι, (u l - u' l)) ^ 2 +
                (1 / (2 * γ)) * ∑ l : ι, (u l - u' l) ^ 2) +
            80 * (1 / γ) ^ 2 * (2 * exp 1 * γ / s) ^ 6 *
              (∑ l : ι, |u l - u' l|) ^ 2)) := by
  intro Q Q' d M4
  have : IsProbabilityMeasure unifLaw := ⟨by simp⟩
  have : IsProbabilityMeasure weightLaw[γ] := isProbabilityMeasure_map_exp_neg_mul γ
  have : IsProbabilityMeasure weightLaw[γ'] := isProbabilityMeasure_map_exp_neg_mul γ'
  have hγ'0 : 0 < γ' := zero_lt_one.trans_le hγ'
  have hγ : 1 ≤ γ := hγ'.trans hγ'γ
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hs0 : 0 < s := by linarith
  have hd_nn : 0 ≤ d := sub_nonneg.2 (one_div_le_one_div_of_le hγ'0 hγ'γ)
  set P := Measure.pi fun _ : ι => unifLaw
  let φ : (ι → ℝ) → (ι → ℝ) := fun x l => exp (-(γ * x l))
  let φ' : (ι → ℝ) → (ι → ℝ) := fun x l => exp (-(γ' * x l))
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
  let S : (ι → ℝ) → ℝ := fun x => ∑ l : ι, u l * exp (-(γ * x l))
  let S' : (ι → ℝ) → ℝ := fun x => ∑ l : ι, u' l * exp (-(γ' * x l))
  let Stilde : (ι → ℝ) → ℝ := fun x => ∑ l : ι, u' l * exp (-(γ * x l))
  have hSm : Measurable S :=
    Finset.measurable_sum _ fun l _ =>
      measurable_const.mul (measurable_const.mul (measurable_pi_apply l)).neg.exp
  have hS'm : Measurable S' :=
    Finset.measurable_sum _ fun l _ =>
      measurable_const.mul (measurable_const.mul (measurable_pi_apply l)).neg.exp
  have hStm : Measurable Stilde :=
    Finset.measurable_sum _ fun l _ =>
      measurable_const.mul (measurable_const.mul (measurable_pi_apply l)).neg.exp
  have hS_law : P.map (fun x => (S x)⁻¹) = Q.map (fun a => (∑ l : ι, a l * u l)⁻¹) := by
    have hcomp : (fun x => (S x)⁻¹) = (fun a : ι → ℝ => (∑ l : ι, a l * u l)⁻¹) ∘ φ := by
      funext x; congr 1; exact sum_congr rfl fun l _ => mul_comm _ _
    rw [hcomp, ← Measure.map_map (by fun_prop) hφm, hφ_map]
  have hS'_law : P.map (fun x => (S' x)⁻¹) = Q'.map (fun a => (∑ l : ι, a l * u' l)⁻¹) := by
    have hcomp : (fun x => (S' x)⁻¹) = (fun a : ι → ℝ => (∑ l : ι, a l * u' l)⁻¹) ∘ φ' := by
      funext x; congr 1; exact sum_congr rfl fun l _ => mul_comm _ _
    rw [hcomp, ← Measure.map_map (by fun_prop) hφ'm, hφ'_map]
  refine (transportCost_le_lintegral (P := P) (X := fun x => (S x)⁻¹) (Y := fun x => (S' x)⁻¹)
    ⟨hSm.inv.aemeasurable, hS_law⟩ ⟨hS'm.inv.aemeasurable, hS'_law⟩
    (measurable_edist.pow_const 2)).trans ?_
  have hbox : ∀ᵐ x ∂P, ∀ l : ι, x l ∈ Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro l
    exact (measurePreserving_eval (fun _ : ι => unifLaw) l).quasiMeasurePreserving.ae
      (ae_restrict_mem measurableSet_Icc)
  have hSpos : ∀ᵐ x ∂P, 0 < S x :=
    (integral_rpow_neg_four_unif_weighted_sum_le hγ hu0 hu1 (s := s) (by linarith) (by linarith)).1
  have hStpos : ∀ᵐ x ∂P, 0 < Stilde x :=
    (integral_rpow_neg_four_unif_weighted_sum_le hγ hu0' hu1'
      (s := s) (by linarith) (by linarith)).1
  have hSt_le_S' : ∀ᵐ x ∂P, Stilde x ≤ S' x := hbox.mono fun x hx =>
    sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
      (exp_le_exp.2 (by nlinarith [(hx l).1])) (hu0' l)
  let D : ℝ → ℝ := fun t => exp (-(γ' * t)) - exp (-(γ * t))
  have hDm : Measurable D :=
    (measurable_const.mul measurable_id).neg.exp.sub (measurable_const.mul measurable_id).neg.exp
  have hpt_split : ∀ᵐ x ∂P,
      edist ((S x)⁻¹) ((S' x)⁻¹) ^ 2 ≤
        2 * ENNReal.ofReal ((∑ l : ι, D (x l)) ^ 2 / (S x ^ 2 * S' x ^ 2)) +
        2 * ENNReal.ofReal ((∑ l : ι, (u l - u' l) * exp (-(γ * x l))) ^ 2 /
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
        ∑ l : ι, D (x l) * u' l - ∑ l : ι, (u l - u' l) * exp (-(γ * x l)) := by
      simp only [S', S, D, ← sum_sub_distrib]; refine sum_congr rfl fun l _ => by ring
    have hsq_le : (S' x - S x) ^ 2 ≤
        2 * (∑ l : ι, D (x l) * u' l) ^ 2 +
          2 * (∑ l : ι, (u l - u' l) * exp (-(γ * x l))) ^ 2 := by
      rw [hsplit_num]
      nlinarith [sq_nonneg ((∑ l : ι, D (x l) * u' l) +
        ∑ l : ι, (u l - u' l) * exp (-(γ * x l)))]
    have hD_le : (∑ l : ι, D (x l) * u' l) ^ 2 ≤ (∑ l : ι, D (x l)) ^ 2 := by
      have hnn : ∀ l : ι, 0 ≤ D (x l) := fun l =>
        sub_nonneg.2 (exp_le_exp.2 (by nlinarith [(hx l).1]))
      exact pow_le_pow_left₀ (sum_nonneg fun l _ => mul_nonneg (hnn l) (hu0' l))
        (sum_le_sum fun l _ => mul_le_of_le_one_right (hnn l) (hu1' l)) 2
    have hdenom : S x ^ 2 * Stilde x ^ 2 ≤ S x ^ 2 * S' x ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hSt0.le hStS' 2) (sq_nonneg _)
    calc (S' x - S x) ^ 2 / (S x ^ 2 * S' x ^ 2)
        ≤ (2 * (∑ l : ι, D (x l) * u' l) ^ 2 +
            2 * (∑ l : ι, (u l - u' l) * exp (-(γ * x l))) ^ 2) / (S x ^ 2 * S' x ^ 2) :=
          div_le_div_of_nonneg_right hsq_le (by positivity)
      _ = 2 * ((∑ l : ι, D (x l) * u' l) ^ 2 / (S x ^ 2 * S' x ^ 2)) +
            2 * ((∑ l : ι, (u l - u' l) * exp (-(γ * x l))) ^ 2 / (S x ^ 2 * S' x ^ 2)) := by
          ring
      _ ≤ 2 * ((∑ l : ι, D (x l)) ^ 2 / (S x ^ 2 * S' x ^ 2)) +
            2 * ((∑ l : ι, (u l - u' l) * exp (-(γ * x l))) ^ 2 /
              (S x ^ 2 * Stilde x ^ 2)) := by
          gcongr
  refine (lintegral_mono_ae hpt_split).trans ?_
  have hI_meas : Measurable fun x : ι → ℝ =>
      ENNReal.ofReal ((∑ l : ι, D (x l)) ^ 2 / (S x ^ 2 * S' x ^ 2)) :=
    (((Finset.measurable_sum _ fun l _ => hDm.comp (measurable_pi_apply l)).pow_const 2).div
      ((hSm.pow_const 2).mul (hS'm.pow_const 2))).ennreal_ofReal
  have hII_meas : Measurable fun x : ι → ℝ =>
      ENNReal.ofReal ((∑ l : ι, (u l - u' l) * exp (-(γ * x l))) ^ 2 /
        (S x ^ 2 * Stilde x ^ 2)) :=
    (((Finset.measurable_sum _ fun l _ => measurable_const.mul
      (measurable_const.mul (measurable_pi_apply l)).neg.exp).pow_const 2).div
      ((hSm.pow_const 2).mul (hStm.pow_const 2))).ennreal_ofReal
  rw [lintegral_add_left (hI_meas.const_mul 2), lintegral_const_mul 2 hI_meas,
    lintegral_const_mul 2 hII_meas]
  have htermI := lintegral_sq_sum_exp_sub_div_sq_mul_sq_le hγ' hγ'γ hu0 hu1 hu0' hu1' hs hs'
    (by linarith)
  have htermII := lintegral_sq_sum_sub_mul_div_sq_mul_sq_le hγ hu0 hu1 hu0' hu1' hs hs' hγs
  have hI_nn : 0 ≤ (Fintype.card ι : ℝ) * d * M4 + (Fintype.card ι : ℝ) ^ 2 * d ^ 2 * M4 := by
    positivity
  have hII_nn : 0 ≤ 4 * (2 * exp 1 * γ / s) ^ 4 *
        ((1 / γ) ^ 2 * (∑ l : ι, (u l - u' l)) ^ 2 +
          (1 / (2 * γ)) * ∑ l : ι, (u l - u' l) ^ 2) +
      80 * (1 / γ) ^ 2 * (2 * exp 1 * γ / s) ^ 6 * (∑ l : ι, |u l - u' l|) ^ 2 := by
    have h1 : 0 ≤ ∑ l : ι, (u l - u' l) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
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

/-- **Equal column counts with ordered weight scales** (the middle step of Proposition 7.6.1).
Two systems with the same number `K = m_hi m_lo` of columns, weight scales
`γ_lo = β n_lo m_hi ≤ γ_hi = β n_hi m_lo` and coefficients `v_hi`, `v_lo` in `[0, 1]` with means at
least `α / 4` satisfy (7.92) with the explicit constants `K_diff`, `L₁ / 4`, `L₂ / 4`. -/
private theorem transportCost_edist_sq_inv_sum_sameCard_le_of_scale_le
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
  simp only [Fintype.card_fin] at h767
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
      ∀ {β : ℝ}, 0 < β → β ≤ α / 160 →
        ∀ {N M N' M' : ℕ}, 1 ≤ β * N → 1 ≤ β * N' →
        N ≤ M → (M : ℝ) ≤ κ * N → N' ≤ M' → (M' : ℝ) ≤ κ * N' →
        ∀ {u : Fin M → ℝ}, 0 ≤ u → u ≤ 1 → ∀ {u' : Fin M' → ℝ}, 0 ≤ u' → u' ≤ 1 →
        α / 4 ≤ (M : ℝ)⁻¹ * ∑ l : Fin M, u l → α / 4 ≤ (M' : ℝ)⁻¹ * ∑ l : Fin M', u' l →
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
    simp only [Fintype.card_fin] at h1
    have hreidx := map_inv_sum_prod_eq_fin (R := M') (β * N * M') u
    dsimp only at hreidx
    rw [hreidx] at h1
    exact h1.trans (ENNReal.ofReal_le_ofReal (hblk_arith N M hN0 hN_ge1 hMN_κ))
  -- Bound `Δ(L', LRep') ≤ K_blk / N'`
  have hblk2 : transportCost (fun x y : ℝ => edist x y ^ 2) L' LRep' ≤
      ENNReal.ofReal (K_blk / (N' : ℝ)) := by
    have h1 := transportCost_edist_sq_inv_sum_blockRepeat_le hMpos hN' hu0' hu1' hs_u' hγs_u'
    simp only [Fintype.card_fin] at h1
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
  have hmid := fun {γ_hi γ_lo : ℝ} {n_hi m_hi n_lo m_lo : ℕ}
      {v_hi v_lo : Fin (M * M') → ℝ} =>
    transportCost_edist_sq_inv_sum_sameCard_le_of_scale_le hα hκ hβ0 hβ (K := M * M')
      (γ_hi := γ_hi) (γ_lo := γ_lo) (n_hi := n_hi) (m_hi := m_hi) (n_lo := n_lo) (m_lo := m_lo)
      (v_hi := v_hi) (v_lo := v_lo)
  -- Step 3: Apply `hmid` to `(uRep, uRep' ∘ σ)` (in whichever order `β N M' ≥ β N' M` holds)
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
    · have h := hmid (v_hi := uRep) (v_lo := fun k => uRep' (σ k)) hγ21 hle rfl rfl rfl
        hN0 hM0 hN'0 hM'0 hNM_r hMN_κ hM'N'_κ huRep0 huRep1
        (fun k => huRep'0 (σ k)) (fun k => huRep'1 (σ k)) hsum_uRep_ge hsum_uRep'σ_ge
      dsimp only at h
      rw [hLRep'_perm σ (β * N' * M) uRep', hsum_uRep_mean, hsum_uRep'_mean] at h
      exact h
    · have h := hmid (v_hi := fun k => uRep' (σ k)) (v_lo := uRep) hγ12 hle rfl rfl
        (mul_comm M M') hN'0 hM'0 hN0 hM0 hN'M'_r hM'N'_κ hMN_κ
        (fun k => huRep'0 (σ k)) (fun k => huRep'1 (σ k)) huRep0 huRep1
        (by rw [mul_comm (M' : ℝ)]; exact hsum_uRep'σ_ge)
        (by rw [mul_comm (M' : ℝ)]; exact hsum_uRep_ge)
      dsimp only at h
      rw [hLRep'_perm σ (β * N' * M) uRep', hsum_uRep_mean, hsum_uRep'_mean,
        transportCost_edist_sq_comm] at h
      refine h.trans_eq ?_
      congr 1
      rw [abs_sub_comm, sub_sq_comm ((M' : ℝ)⁻¹ * ∑ l, u' l)]
      congr 3; exact sum_congr rfl fun k _ => sub_sq_comm _ _
  -- Step 4: Glue `L - LRep - LRep' - L'` via `transportCost_edist_sq_le_two_mul_add` twice
  have hsymm : transportCost (fun x y : ℝ => edist x y ^ 2) LRep' L' =
      transportCost (fun x y : ℝ => edist x y ^ 2) L' LRep' := by
    rw [transportCost_edist_sq_comm]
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

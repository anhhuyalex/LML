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
import LeanMachineLearning.ForMathlib.Probability.IdentDistrib
import Mathlib.Algebra.Order.Chebyshev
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

/-! ### Section 1: Coupling one family of weights with its repetition -/

section Coupling

/-- The law of a function of a measure-preserving map is the law of the function. -/
theorem map_comp_eq_of_measurePreserving {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace F] {P : Measure Ω} {Q : Measure E} {Φ : Ω → E} (h : MeasurePreserving Φ P Q)
    {g : E → F} (hg : Measurable g) {f : Ω → F} (hf : ∀ x, f x = g (Φ x)) : P.map f = Q.map g := by
  rw [funext hf, ← h.map_eq, Measure.map_map hg h.measurable]; rfl

/-- If `xₗ` are independent uniform variables, then `exp (-(γ xₗ))` are independent weights of
law `weightLaw[γ]`. -/
theorem measurePreserving_exp_neg_mul_pi (ι : Type*) [Fintype ι] (γ : ℝ) :
    MeasurePreserving (fun (x : ι → ℝ) l => exp (-(γ * x l))) (Measure.pi fun _ : ι => unifLaw)
      (Measure.pi fun _ : ι => weightLaw[γ]) := by
  have : IsProbabilityMeasure unifLaw := ⟨by simp⟩
  exact ⟨measurable_pi_iff.2 fun l => (measurable_const.mul (measurable_pi_apply l)).neg.exp,
    by rw [Measure.pi_map_pi fun _ =>
      (by fun_prop : Measurable fun t : ℝ => exp (-(γ * t))).aemeasurable]⟩

/-- **Coupling of a family of weights with the sums of their repetitions** (Lemma 7.6.9 for
families). There are independent variables `x l`, `l : ι`, of some law `ν` and two nonnegative
functions `Y`, `Y'` such that the `Y (x l)` are independent weights at scale `γ`, the `Y' (x l)`
are the sums of `R` independent weights at scale `γ R` (the family `Φ x`), and `|Y - Y'|` has mean
at most `2 / γ²` and second moment at most `9 / (4 γ²)`. -/
theorem exists_coupling_weightLaw_blockRepeat (ι : Type*) [Fintype ι] {R : ℕ} (hR : 0 < R)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ (ν : Measure (Fin R → ℝ)) (Y Y' : (Fin R → ℝ) → ℝ)
      (Φ : (ι → Fin R → ℝ) → ι × Fin R → ℝ),
      IsProbabilityMeasure ν ∧ Measurable Y ∧ Measurable Y' ∧ 0 ≤ Y ∧ 0 ≤ Y' ∧
      MeasurePreserving (fun x l => Y (x l)) (Measure.pi fun _ : ι => ν)
        (Measure.pi fun _ : ι => weightLaw[γ]) ∧
      MeasurePreserving Φ (Measure.pi fun _ : ι => ν)
        (Measure.pi fun _ : ι × Fin R => weightLaw[γ * R]) ∧
      (∀ x (v : ι → ℝ), ∑ l, Y' (x l) * v l = ∑ p, Φ x p * v p.1) ∧
      Integrable (fun z => |Y z - Y' z|) ν ∧ ∫ z, |Y z - Y' z| ∂ν ≤ 2 / γ ^ 2 ∧
      Integrable (fun z => |Y z - Y' z| ^ 2) ν ∧ ∫ z, |Y z - Y' z| ^ 2 ∂ν ≤ 9 / (4 * γ ^ 2) := by
  have : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  have : IsProbabilityMeasure unifLaw := ⟨by simp⟩
  obtain ⟨hY_law, hD1_int, hD1_le, hD2_int, hD2_le⟩ :=
    map_exp_neg_min_coupling_and_integral_abs_sub_le hR hγ
  have hYm : Measurable fun x : Fin R → ℝ =>
      exp (-(γ * (1 - (1 - univ.inf' univ_nonempty x) ^ R))) :=
    (measurable_const.mul
      (measurable_const.sub ((measurable_const.sub measurable_min).pow_const R))).neg.exp
  refine ⟨Measure.pi fun _ => unifLaw, _, fun x => ∑ r : Fin R, exp (-(γ * R * x r)),
    fun x p => exp (-(γ * R * x p.1 p.2)), inferInstance, hYm,
    Finset.measurable_sum _ fun r _ => (measurable_const.mul (measurable_pi_apply r)).neg.exp,
    fun _ => (exp_pos _).le, fun _ => sum_nonneg fun _ _ => (exp_pos _).le,
    ⟨measurable_pi_iff.2 fun l => hYm.comp (measurable_pi_apply l), ?_⟩,
    (measurePreserving_exp_neg_mul_pi (ι × Fin R) (γ * R)).comp
      (measurePreserving_curry_symm fun (_ : ι) (_ : Fin R) => unifLaw),
    fun x v => by simp only [sum_mul, Fintype.sum_prod_type],
    hD1_int, hD1_le.trans ?_, by simpa only [sq_abs] using hD2_int,
    by simpa only [sq_abs] using hD2_le⟩
  · rw [Measure.pi_map_pi fun _ => hYm.aemeasurable]
    congr 1; funext _; exact hY_law
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

/-- The squared distance of two inverses, when the two numbers differ by at most `B`. -/
theorem edist_inv_inv_sq_le {s t B : ℝ} (hs : 0 < s) (ht : 0 < t) (h : |t - s| ≤ B) :
    edist s⁻¹ t⁻¹ ^ 2 ≤ ENNReal.ofReal (B ^ 2 / (s ^ 2 * t ^ 2)) := by
  rw [Real.edist_sq_eq_ofReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show s⁻¹ - t⁻¹ = (t - s) / (s * t) by field_simp, div_pow, mul_pow]
  exact div_le_div_of_nonneg_right
    (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2) (by positivity)

/-- Two weighted sums with the same coefficients `v ≥ 0` differ by at most
`∑ |Yₗ - Y'ₗ| vₗ`. -/
theorem abs_sum_mul_sub_sum_mul_le {ι : Type*} [Fintype ι] (y y' : ι → ℝ) {v : ι → ℝ}
    (hv : 0 ≤ v) : |∑ l, y' l * v l - ∑ l, y l * v l| ≤ ∑ l, |y l - y' l| * v l := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun l _ => ?_)
  rw [← sub_mul, abs_mul, abs_of_nonneg (hv l), abs_sub_comm]

end Coupling

/-! ### Section 2: Block repetition (Proposition 7.6.8) -/

section BlockRepetition

/-- **Negative fourth moment for a uniform-cost weighted sum** pushed forward along a
measure-preserving map `Φ : Ω → (ι → ℝ)` into `Measure.pi (fun _ : ι => weightLaw[γ])`. -/
private theorem integral_rpow_neg_four_of_measurePreserving_weightLaw
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    {γ : ℝ} (hγ : 1 ≤ γ) {Φ : Ω → ι → ℝ}
    (hmp : MeasurePreserving Φ P (Measure.pi fun _ : ι => weightLaw[γ]))
    {u : ι → ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {s : ℝ} (hs : s ≤ ∑ l, u l) (hγs : 16 * γ ≤ s) :
    (∀ᵐ x ∂P, 0 < ∑ l, Φ x l * u l) ∧
      Integrable (fun x => (∑ l, Φ x l * u l) ^ (-4 : ℝ)) P ∧
      ∫ x, (∑ l, Φ x l * u l) ^ (-4 : ℝ) ∂P ≤ 2 * (2 * exp 1 * γ / s) ^ 4 := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hθs : 8 ≤ (2 * γ)⁻¹ * s := by
    rw [← div_eq_inv_mul]; exact (le_div_iff₀ (by positivity)).2 (by linarith)
  have h01 : ∀ᵐ t ∂weightLaw[γ], t ∈ Icc (0 : ℝ) 1 :=
    (ae_map_exp_neg_mul hγ0.le).mono fun _ ht => Ioc_subset_Icc_self ht
  obtain ⟨hpos_w, hint_w, hle_w⟩ := integral_rpow_neg_sum_mul_pi_le (ι := ι) h01
    (by positivity : (0 : ℝ) ≤ (2 * γ)⁻¹)
    (fun t ht => integral_exp_neg_mul_map_exp_neg_mul_le hγ ht) hu0 hu1 hs (q := 4)
    (by norm_num) (by linarith)
  have hcomm : ∀ a : ι → ℝ, ∑ l, a l * u l = ∑ l, u l * a l := fun a =>
    sum_congr rfl fun l _ => mul_comm _ _
  refine ⟨(hmp.quasiMeasurePreserving.ae hpos_w).mono fun x hx => by rwa [hcomm], ?_, ?_⟩
  · exact (hmp.integrable_comp_of_integrable hint_w).congr
      (Filter.Eventually.of_forall fun x => by simp only [Function.comp_apply, hcomm])
  · rw [show ∫ x, (∑ l, Φ x l * u l) ^ (-4 : ℝ) ∂P =
        ∫ a, (∑ l, u l * a l) ^ (-4 : ℝ) ∂(Measure.pi fun _ : ι => weightLaw[γ]) from by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        (by fun_prop : Measurable fun a : ι → ℝ =>
          (∑ l, u l * a l) ^ (-4 : ℝ)).aestronglyMeasurable]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only [hcomm])]
    refine hle_w.trans_eq ?_
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]
    congr 2; field_simp

/-- **Weighted-sum lower-bound specialization of `lintegral_sq_sum_div_sq_mul_sq_le_of_indep`.**
Given i.i.d. coordinates `x : ι → Ω` under `P = Measure.pi (fun _ => ν)`, two nonnegative weight
maps `W, W' : Ω → ℝ` and coefficients `u, u' : ι → [0, 1]` with `s + 2 ≤ ∑ u, ∑ u'`, if removing
any 1 or 2 coefficients leaves weighted sums whose `-4`th moments are at most `M4`, and `W, W'`
dominate the weighted sums `S, S'`, then the diagonal/off-diagonal bound applies directly. -/
private theorem lintegral_sq_sum_div_sq_mul_sq_weighted_le
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν]
    {D : Ω → ℝ} (hDm : Measurable D) (hD0 : ∀ᵐ y ∂ν, 0 ≤ D y)
    (hD1 : Integrable D ν) (hD2 : Integrable (fun y => D y ^ 2) ν)
    {W W' : Ω → ℝ} (hWm : Measurable W) (hW'm : Measurable W')
    {S S' : (ι → Ω) → ℝ}
    {u u' : ι → ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hu0' : 0 ≤ u') (hu1' : u' ≤ 1)
    {s M4 : ℝ} (hs : s + 2 ≤ ∑ l, u l) (hs' : s + 2 ≤ ∑ l, u' l) (hM4 : 0 ≤ M4)
    (hdom : ∀ᵐ x ∂(Measure.pi fun _ : ι => ν), ∀ v : ι → ℝ, 0 ≤ v → v ≤ u →
      ∑ l, W (x l) * v l ≤ S x)
    (hdom' : ∀ᵐ x ∂(Measure.pi fun _ : ι => ν), ∀ v : ι → ℝ, 0 ≤ v → v ≤ u' →
      ∑ l, W' (x l) * v l ≤ S' x)
    (hneg4 : ∀ v : ι → ℝ, 0 ≤ v → v ≤ 1 → s ≤ ∑ l, v l →
      (∀ᵐ x ∂(Measure.pi fun _ : ι => ν), 0 < ∑ l, W (x l) * v l) ∧
      Integrable (fun x => (∑ l, W (x l) * v l) ^ (-4 : ℝ)) (Measure.pi fun _ : ι => ν) ∧
      ∫ x, (∑ l, W (x l) * v l) ^ (-4 : ℝ) ∂(Measure.pi fun _ : ι => ν) ≤ M4)
    (hneg4' : ∀ v : ι → ℝ, 0 ≤ v → v ≤ 1 → s ≤ ∑ l, v l →
      (∀ᵐ x ∂(Measure.pi fun _ : ι => ν), 0 < ∑ l, W' (x l) * v l) ∧
      Integrable (fun x => (∑ l, W' (x l) * v l) ^ (-4 : ℝ)) (Measure.pi fun _ : ι => ν) ∧
      ∫ x, (∑ l, W' (x l) * v l) ^ (-4 : ℝ) ∂(Measure.pi fun _ : ι => ν) ≤ M4) :
    let P := Measure.pi fun _ : ι => ν
    ∫⁻ x, ENNReal.ofReal ((∑ l : ι, D (x l)) ^ 2 / (S x ^ 2 * S' x ^ 2)) ∂P ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) * (∫ y, D y ^ 2 ∂ν) * M4 +
        (Fintype.card ι : ℝ) ^ 2 * (∫ y, D y ∂ν) ^ 2 * M4) := by
  classical
  have hsum_m (f : Ω → ℝ) (hf : Measurable f) (v : ι → ℝ) :
      Measurable (fun x : ι → Ω => ∑ j, f (x j) * v j) :=
    Finset.measurable_sum _ fun j _ => (hf.comp (measurable_pi_apply j)).mul measurable_const
  have hupd (f : Ω → ℝ) {v : ι → ℝ} {k : ι} (hvk : v k = 0) (x : ι → Ω) (y : Ω) :
      ∑ j, f (Function.update x k y j) * v j = ∑ j, f (x j) * v j :=
    sum_congr rfl fun j _ => by
      by_cases hjk : j = k
      · subst hjk; simp [hvk]
      · simp [Function.update_of_ne hjk]
  refine lintegral_sq_sum_div_sq_mul_sq_le_of_indep ν D hDm hD0 hD1 hD2 S S' hM4 (fun k => ?_)
    (fun k l hkl => ?_)
  · have ⟨hv0, hv1, hsv⟩ := update_zero_bounds_and_sum hu0 hu1 (s := s) (by linarith) k
    have ⟨hv0', hv1', hsv'⟩ := update_zero_bounds_and_sum hu0' hu1' (s := s) (by linarith) k
    have hvu : Function.update u k 0 ≤ u := fun j => by
      simp only [Function.update_apply]; split_ifs <;> [exact hu0 j; exact le_rfl]
    have hvu' : Function.update u' k 0 ≤ u' := fun j => by
      simp only [Function.update_apply]; split_ifs <;> [exact hu0' j; exact le_rfl]
    obtain ⟨h1p, h1i, h1l⟩ := hneg4 _ hv0 hv1 hsv
    obtain ⟨h2p, h2i, h2l⟩ := hneg4' _ hv0' hv1' hsv'
    refine ⟨_, _, hsum_m W hWm _, hsum_m W' hW'm _, hupd W (Function.update_self k 0 u),
      hupd W' (Function.update_self k 0 u'), ?_, h1i, h2i, h1l, h2l⟩
    filter_upwards [hdom, hdom', h1p, h2p] with x hd hd' hp1 hp2
    exact ⟨hp1, hd _ hv0 hvu, hp2, hd' _ hv0' hvu'⟩
  · have ⟨hvk, hvl, hv0, hv1, hsv⟩ := update_zero_two_bounds_and_sum hu0 hu1 hs hkl
    have ⟨hvk', hvl', hv0', hv1', hsv'⟩ := update_zero_two_bounds_and_sum hu0' hu1' hs' hkl
    have hvu : Function.update (Function.update u k 0) l 0 ≤ u := fun j => by
      simp only [Function.update_apply]; split_ifs <;> first | exact hu0 j | exact le_rfl
    have hvu' : Function.update (Function.update u' k 0) l 0 ≤ u' := fun j => by
      simp only [Function.update_apply]; split_ifs <;> first | exact hu0' j | exact le_rfl
    obtain ⟨h1p, h1i, h1l⟩ := hneg4 _ hv0 hv1 hsv
    obtain ⟨h2p, h2i, h2l⟩ := hneg4' _ hv0' hv1' hsv'
    refine ⟨_, _, hsum_m W hWm _, hsum_m W' hW'm _, hupd W hvk, hupd W hvl, hupd W' hvk',
      hupd W' hvl', ?_, h1i, h2i, h1l, h2l⟩
    filter_upwards [hdom, hdom', h1p, h2p] with x hd hd' hp1 hp2
    exact ⟨hp1, hd _ hv0 hvu, hp2, hd' _ hv0' hvu'⟩

/-- **Negative fourth moment for repeated weights.** If `T x v = ∑ₗ Y'ₗ vₗ` is a weighted sum of
`|ι| R` independent weights at scale `γ R`, in which each coefficient `vₗ` is repeated `R` times,
then it satisfies the same bound as a sum of `|ι|` weights at scale `γ`. -/
private theorem integral_rpow_neg_four_blockRepeat_le
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω} {R : ℕ} (hR : 0 < R)
    {γ : ℝ} (hγ : 1 ≤ γ) {Φ : Ω → ι × Fin R → ℝ}
    (hmp : MeasurePreserving Φ P (Measure.pi fun _ : ι × Fin R => weightLaw[γ * R]))
    {v : ι → ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) {s : ℝ} (hs : s ≤ ∑ l, v l) (hγs : 16 * γ ≤ s)
    {T : Ω → ℝ} (hT : ∀ x, T x = ∑ p, Φ x p * v p.1) :
    (∀ᵐ x ∂P, 0 < T x) ∧ Integrable (fun x => T x ^ (-4 : ℝ)) P ∧
      ∫ x, T x ^ (-4 : ℝ) ∂P ≤ 2 * (2 * exp 1 * γ / s) ^ 4 := by
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 hR
  have hsum : s * R ≤ ∑ p : ι × Fin R, v p.1 := by
    rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    rw [mul_comm (R : ℝ)]; exact mul_le_mul_of_nonneg_right hs hR0.le
  have ⟨h1, h2, h3⟩ := integral_rpow_neg_four_of_measurePreserving_weightLaw
    (one_le_mul_of_one_le_of_one_le hγ (Nat.one_le_cast.2 hR)) hmp
    (u := fun p => v p.1) (fun p => hv0 p.1) (fun p => hv1 p.1) hsum (by nlinarith)
  simp only [← hT] at h1 h2 h3
  exact ⟨h1, h2, h3.trans_eq (by congr 2; field_simp)⟩

/-- **Talagrand, Proposition 7.6.8 (block repetition).**
Given `γ ≥ 1`, `R ≥ 1`, and `u : ι → [0, 1]` on a finite index type `ι` with `s + 2 ≤ ∑ u` and
`16 γ ≤ s`, let `uRep : ι × Fin R → ℝ` repeat each `u(l)` `R` times (`uRep (l, r) = u l`). Then
the laws of `(∑_{l : ι} a_γ(l) u(l))⁻¹` and `(∑_{p : ι × Fin R} a_{γ R}(p) uRep(p))⁻¹` satisfy
`Δ(L₁, L₂) ≤ ENNReal.ofReal ((9 / 4 * |ι| / γ^2 + 4 * |ι|^2 / γ^4) * 2 * (2 e γ / s)^4)`.

With `γ = β N`, `|ι| ≤ κ N`, `s = α N / 8` (so `γ / s = 8 β / α`), the right-hand side is at most
`K(α, κ) / N` (more precisely, of order `β² / N + 1 / N²`). -/
theorem transportCost_edist_sq_inv_sum_blockRepeat_le
    {ι : Type*} [Fintype ι] {R : ℕ} (hR : 0 < R) {γ : ℝ} (hγ : 1 ≤ γ)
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
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  obtain ⟨ν, Y, Y', Φ, _, hYm, hY'm, hY0, hY'0, hmp₁, hmp₂, hΦ, hD1_int, hD1_le, hD2_int, hD2_le⟩ :=
    exists_coupling_weightLaw_blockRepeat ι hR hγ0
  set P := Measure.pi fun _ : ι => ν
  set M4 : ℝ := 2 * (2 * exp 1 * γ / s) ^ 4
  have hM4_nn : 0 ≤ M4 := by positivity
  let S : (ι → Fin R → ℝ) → ℝ := fun x => ∑ l, Y (x l) * u l
  let S' : (ι → Fin R → ℝ) → ℝ := fun x => ∑ l, Y' (x l) * u l
  have hSm : Measurable S :=
    Finset.measurable_sum _ fun l _ => (hYm.comp (measurable_pi_apply l)).mul_const _
  have hS'm : Measurable S' :=
    Finset.measurable_sum _ fun l _ => (hY'm.comp (measurable_pi_apply l)).mul_const _
  refine (transportCost_le_lintegral (P := P) (X := fun x => (S x)⁻¹) (Y := fun x => (S' x)⁻¹)
    ⟨hSm.inv.aemeasurable, map_comp_eq_of_measurePreserving hmp₁
      (g := fun a => (∑ l, a l * u l)⁻¹) (by fun_prop) fun _ => rfl⟩
    ⟨hS'm.inv.aemeasurable, map_comp_eq_of_measurePreserving hmp₂
      (g := fun b => (∑ p, b p * u p.1)⁻¹) (by fun_prop) fun x => congrArg _ (hΦ x u)⟩
    (measurable_edist.pow_const 2)).trans ?_
  have hneg4 := fun (v : ι → ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hsv : s ≤ ∑ l, v l) =>
    integral_rpow_neg_four_of_measurePreserving_weightLaw hγ hmp₁ hv0 hv1 hsv hγs
  have hneg4' := fun (v : ι → ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hsv : s ≤ ∑ l, v l) =>
    integral_rpow_neg_four_blockRepeat_le hR hγ hmp₂ hv0 hv1 hsv hγs fun x => hΦ x v
  have hpt : ∀ᵐ x ∂P, edist ((S x)⁻¹) ((S' x)⁻¹) ^ 2 ≤
      ENNReal.ofReal ((∑ l, |Y (x l) - Y' (x l)|) ^ 2 / (S x ^ 2 * S' x ^ 2)) := by
    filter_upwards [(hneg4 u hu0 hu1 (by linarith)).1, (hneg4' u hu0 hu1 (by linarith)).1]
      with x hS0 hS'0
    exact edist_inv_inv_sq_le hS0 hS'0 ((abs_sum_mul_sub_sum_mul_le _ _ hu0).trans
      (sum_le_sum fun l _ => mul_le_of_le_one_right (abs_nonneg _) (hu1 l)))
  refine (lintegral_mono_ae hpt).trans ((lintegral_sq_sum_div_sq_mul_sq_weighted_le
    (continuous_abs.measurable.comp (hYm.sub hY'm))
    (Filter.Eventually.of_forall fun _ => abs_nonneg _) hD1_int hD2_int
    hYm hY'm hu0 hu1 hu0 hu1 hs hs hM4_nn
    (Filter.Eventually.of_forall fun x v _ hvu => sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_left (hvu l) (hY0 _))
    (Filter.Eventually.of_forall fun x v _ hvu => sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_left (hvu l) (hY'0 _))
    hneg4 hneg4').trans (ENNReal.ofReal_le_ofReal ?_))
  have hD1_sq : (∫ z, |Y z - Y' z| ∂ν) ^ 2 ≤ (2 / γ ^ 2) ^ 2 :=
    pow_le_pow_left₀ (integral_nonneg fun _ => abs_nonneg _) hD1_le 2
  calc (Fintype.card ι : ℝ) * (∫ z, |Y z - Y' z| ^ 2 ∂ν) * M4 +
          (Fintype.card ι : ℝ) ^ 2 * (∫ z, |Y z - Y' z| ∂ν) ^ 2 * M4
      ≤ (Fintype.card ι : ℝ) * (9 / (4 * γ ^ 2)) * M4 +
          (Fintype.card ι : ℝ) ^ 2 * (2 / γ ^ 2) ^ 2 * M4 := by gcongr
    _ = ((9 / 4) * (Fintype.card ι : ℝ) / γ ^ 2 +
          4 * (Fintype.card ι : ℝ) ^ 2 / γ ^ 4) * M4 := by ring

end BlockRepetition

/-! ### Section 3: Equal column count (Proposition 7.6.7, repaired term I) -/

section EqualColumns

/-- **Term I of Proposition 7.6.7 (repaired):** for `1 ≤ γ' ≤ γ`, `u, u' : ι → [0, 1]` with
`s + 2 ≤ ∑ u, ∑ u'` and `16 γ ≤ s`, bounding the `L²` integral of
`(∑ (exp (-γ' xₗ) - exp (-γ xₗ))) / (S(x) S'(x))` by splitting into diagonal and off-diagonal
parts via `lintegral_sq_sum_div_sq_mul_sq_le_of_indep`. -/
private theorem lintegral_sq_sum_exp_sub_div_sq_mul_sq_le
    {ι : Type*} [Fintype ι] {γ γ' : ℝ} (hγ' : 1 ≤ γ') (hγ'γ : γ' ≤ γ)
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
  have hbox : ∀ᵐ x ∂P, ∀ l : ι, x l ∈ Icc (0 : ℝ) 1 :=
    Measure.ae_forall_pi_of_ae _ (ae_restrict_mem measurableSet_Icc)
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
  let W : ℝ → ℝ := fun t => exp (-(γ * t))
  have hWm : Measurable W := (measurable_const.mul measurable_id).neg.exp
  have hneg4 := fun (v : ι → ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hsv : s ≤ ∑ l, v l) =>
    integral_rpow_neg_four_of_measurePreserving_weightLaw hγ
      (measurePreserving_exp_neg_mul_pi ι γ) hv0 hv1 hsv hγs
  have hmain := lintegral_sq_sum_div_sq_mul_sq_weighted_le (S := S) (S' := S')
    hDm (hD_box.mono fun _ h => h.1) hD1_int hD2_int hWm hWm hu0 hu1 hu0' hu1' hs hs' hM4_nn
    (Filter.Eventually.of_forall fun x v _ hvu => sum_le_sum fun l _ => by
      rw [mul_comm (W (x l))]; exact mul_le_mul_of_nonneg_right (hvu l) (exp_pos _).le)
    (hbox.mono fun x hx v hv0 hvu' => sum_le_sum fun l _ => by
      rw [mul_comm (W (x l))]
      exact mul_le_mul (hvu' l) (exp_le_exp.2 (by nlinarith [(hx l).1])) (exp_pos _).le (hu0' l))
    hneg4 hneg4
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  have hd_sq : (∫ t, D t ∂unifLaw) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hED_nn hED_le 2
  gcongr

/-- `1 / (x² y²)` is at most the mean of `x⁻⁴` and `y⁻⁴`. -/
private theorem inv_sq_mul_sq_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x ^ 2 * y ^ 2)⁻¹ ≤ (x ^ (-4 : ℝ) + y ^ (-4 : ℝ)) / 2 := by
  have h : ∀ {z : ℝ}, 0 < z → z ^ (-4 : ℝ) = (z ^ 2)⁻¹ ^ 2 := fun {z} hz => by
    rw [rpow_neg hz.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]; ring
  rw [h hx, h hy, mul_inv]
  nlinarith [sq_nonneg ((x ^ 2)⁻¹ - (y ^ 2)⁻¹)]

/-- `(∑ (uₗ - u'ₗ) aₗ)² ≤ |ι|²` when all the numbers lie in `[0, 1]`. -/
private theorem sq_sum_sub_mul_le_card_sq {ι : Type*} [Fintype ι] {u u' a : ι → ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) (hu0' : 0 ≤ u') (hu1' : u' ≤ 1) (ha : ∀ l, a l ∈ Icc (0 : ℝ) 1) :
    (∑ l, (u l - u' l) * a l) ^ 2 ≤ (Fintype.card ι : ℝ) ^ 2 := by
  have hterm : ∀ l, |(u l - u' l) * a l| ≤ 1 := fun l => by
    have h1 : |u l - u' l| ≤ 1 := abs_sub_le_iff.2
      ⟨(sub_le_self _ (hu0' l)).trans (hu1 l), (sub_le_self _ (hu0 l)).trans (hu1' l)⟩
    rw [abs_mul, abs_of_nonneg (ha l).1]
    exact (mul_le_mul h1 (ha l).2 (ha l).1 zero_le_one).trans_eq (one_mul 1)
  have habs : |∑ l, (u l - u' l) * a l| ≤ Fintype.card ι :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun l _ => hterm l).trans_eq (by simp))
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- The integrand of term II is integrable: it is at most a multiple of the sum of the negative
fourth powers of the two weighted sums. -/
private theorem integrable_sq_sum_sub_mul_div {ι : Type*} [Fintype ι] {Q : Measure (ι → ℝ)}
    {u u' : ι → ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hu0' : 0 ≤ u') (hu1' : u' ≤ 1)
    (hbox : ∀ᵐ a ∂Q, ∀ l, a l ∈ Icc (0 : ℝ) 1)
    (hpos : ∀ᵐ a ∂Q, 0 < ∑ l, u l * a l) (hpos' : ∀ᵐ a ∂Q, 0 < ∑ l, u' l * a l)
    (hint : Integrable (fun a => (∑ l, u l * a l) ^ (-4 : ℝ)) Q)
    (hint' : Integrable (fun a => (∑ l, u' l * a l) ^ (-4 : ℝ)) Q) :
    Integrable (fun a => (∑ l, (u l - u' l) * a l) ^ 2 /
      ((∑ l, u l * a l) ^ 2 * (∑ l, u' l * a l) ^ 2)) Q := by
  refine ((hint.add hint').const_mul ((Fintype.card ι : ℝ) ^ 2 / 2)).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [hbox, hpos, hpos'] with a ha h1 h2
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_mul_inv]
  refine (mul_le_mul (sq_sum_sub_mul_le_card_sq hu0 hu1 hu0' hu1' ha) (inv_sq_mul_sq_le h1 h2)
    (by positivity) (by positivity)).trans_eq ?_
  simp only [Pi.add_apply]; ring

/-- **Term II of Proposition 7.6.7:** applying the three-term Proposition 7.4.5 bound
(`integral_sq_div_sq_mul_sq_le`) to the uniform-cost weight law `weightLaw[γ]`. -/
private theorem lintegral_sq_sum_sub_mul_div_sq_mul_sq_le
    {ι : Type*} [Fintype ι] {γ : ℝ} (hγ : 1 ≤ γ)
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
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hs0 : 0 < s := by linarith
  let Q := Measure.pi fun _ : ι => weightLaw[γ]
  have h01 : ∀ᵐ t ∂weightLaw[γ], t ∈ Icc (0 : ℝ) 1 :=
    (ae_map_exp_neg_mul hγ0.le).mono fun _ ht => Ioc_subset_Icc_self ht
  have hθ : (0 : ℝ) ≤ (2 * γ)⁻¹ := by positivity
  have hθs : 12 ≤ (2 * γ)⁻¹ * s := by
    rw [← div_eq_inv_mul]; exact (le_div_iff₀ (by positivity)).2 (by linarith)
  have hlap := fun (t : ℝ) ht => integral_exp_neg_mul_map_exp_neg_mul_le (l := t) hγ ht
  obtain ⟨hpu, hiu, _⟩ := integral_rpow_neg_sum_mul_pi_le (ι := ι) h01 hθ hlap hu0 hu1 (s := s)
    (by linarith) (q := 4) (by norm_num) (by linarith)
  obtain ⟨hpu', hiu', _⟩ := integral_rpow_neg_sum_mul_pi_le (ι := ι) h01 hθ hlap hu0' hu1' (s := s)
    (by linarith) (q := 4) (by norm_num) (by linarith)
  let g : (ι → ℝ) → ℝ := fun a =>
    (∑ l : ι, (u l - u' l) * a l) ^ 2 /
      ((∑ l : ι, u l * a l) ^ 2 * (∑ l : ι, u' l * a l) ^ 2)
  rw [show ∫⁻ x, ENNReal.ofReal ((∑ l : ι, (u l - u' l) * exp (-(γ * x l))) ^ 2 /
        (S x ^ 2 * Stilde x ^ 2)) ∂P = ∫⁻ a, ENNReal.ofReal (g a) ∂Q from
      (measurePreserving_exp_neg_mul_pi ι γ).lintegral_comp
        (by fun_prop : Measurable g).ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_sq_sum_sub_mul_div hu0 hu1 hu0' hu1'
      (Measure.ae_forall_pi_of_ae _ h01) hpu hpu' hiu hiu')
      (Filter.Eventually.of_forall fun a => by positivity)]
  refine ENNReal.ofReal_le_ofReal ((integral_sq_div_sq_mul_sq_le (ι := ι) h01
    (integral_map_exp_neg_mul_le hγ0) (integral_sq_map_exp_neg_mul_le hγ0) hθ hlap
    hu0 hu1 hu0' hu1' hs hs' hθs (fun l => u l - u' l)).trans_eq ?_)
  rw [show exp 1 / ((2 * γ)⁻¹ * s) = 2 * exp 1 * γ / s by field_simp]

/-- **The splitting of Proposition 7.6.7.** If `s' - s = a - b`, `|a| ≤ A` and `0 < t ≤ s'`, then
the squared distance of `1 / s` and `1 / s'` is at most `2 A² / (s² s'²) + 2 b² / (s² t²)`. -/
theorem edist_inv_inv_sq_le_two_mul_add {s s' t a b A : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hts : t ≤ s') (h : s' - s = a - b) (ha : |a| ≤ A) :
    edist s⁻¹ s'⁻¹ ^ 2 ≤ 2 * ENNReal.ofReal (A ^ 2 / (s ^ 2 * s' ^ 2)) +
      2 * ENNReal.ofReal (b ^ 2 / (s ^ 2 * t ^ 2)) := by
  have hs' : 0 < s' := ht.trans_le hts
  have haA : a ^ 2 ≤ A ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [Real.edist_sq_eq_ofReal, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (s⁻¹ - s'⁻¹) ^ 2 = (a - b) ^ 2 / (s ^ 2 * s' ^ 2) := by
        rw [← h, show s⁻¹ - s'⁻¹ = (s' - s) / (s * s') by field_simp, div_pow, mul_pow]
    _ ≤ (2 * A ^ 2 + 2 * b ^ 2) / (s ^ 2 * s' ^ 2) :=
        div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (a + b)]) (by positivity)
    _ = 2 * (A ^ 2 / (s ^ 2 * s' ^ 2)) + 2 * (b ^ 2 / (s ^ 2 * s' ^ 2)) := by ring
    _ ≤ 2 * (A ^ 2 / (s ^ 2 * s' ^ 2)) + 2 * (b ^ 2 / (s ^ 2 * t ^ 2)) := by gcongr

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
    {ι : Type*} [Fintype ι] {γ γ' : ℝ} (hγ' : 1 ≤ γ') (hγ'γ : γ' ≤ γ)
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
  have hγ'0 : 0 < γ' := zero_lt_one.trans_le hγ'
  have hγ : 1 ≤ γ := hγ'.trans hγ'γ
  have hs0 : 0 < s := by linarith
  have hd_nn : 0 ≤ d := sub_nonneg.2 (one_div_le_one_div_of_le hγ'0 hγ'γ)
  set P := Measure.pi fun _ : ι => unifLaw
  let S : (ι → ℝ) → ℝ := fun x => ∑ l : ι, u l * exp (-(γ * x l))
  let S' : (ι → ℝ) → ℝ := fun x => ∑ l : ι, u' l * exp (-(γ' * x l))
  let Stilde : (ι → ℝ) → ℝ := fun x => ∑ l : ι, u' l * exp (-(γ * x l))
  let D : ℝ → ℝ := fun t => exp (-(γ' * t)) - exp (-(γ * t))
  have hlaw : ∀ (c : ℝ) (v : ι → ℝ), P.map (fun x => (∑ l, v l * exp (-(c * x l)))⁻¹) =
      (Measure.pi fun _ : ι => weightLaw[c]).map fun a => (∑ l, a l * v l)⁻¹ := fun c v =>
    map_comp_eq_of_measurePreserving (measurePreserving_exp_neg_mul_pi ι c) (by fun_prop)
      fun _ => by simp only [mul_comm]
  refine (transportCost_le_lintegral (P := P) (X := fun x => (S x)⁻¹) (Y := fun x => (S' x)⁻¹)
    ⟨(by fun_prop : Measurable _).aemeasurable, hlaw γ u⟩
    ⟨(by fun_prop : Measurable _).aemeasurable, hlaw γ' u'⟩ (measurable_edist.pow_const 2)).trans ?_
  have hpos : ∀ v : ι → ℝ, 0 ≤ v → v ≤ 1 → s + 2 ≤ ∑ l, v l →
      ∀ᵐ x ∂P, 0 < ∑ l, v l * exp (-(γ * x l)) := fun v hv0 hv1 hv => by
    simpa only [mul_comm] using (integral_rpow_neg_four_of_measurePreserving_weightLaw hγ
      (measurePreserving_exp_neg_mul_pi ι γ) hv0 hv1 (s := s) (by linarith) (by linarith)).1
  have hpt_split : ∀ᵐ x ∂P, edist ((S x)⁻¹) ((S' x)⁻¹) ^ 2 ≤
        2 * ENNReal.ofReal ((∑ l : ι, D (x l)) ^ 2 / (S x ^ 2 * S' x ^ 2)) +
        2 * ENNReal.ofReal ((∑ l : ι, (u l - u' l) * exp (-(γ * x l))) ^ 2 /
          (S x ^ 2 * Stilde x ^ 2)) := by
    filter_upwards [Measure.ae_forall_pi_of_ae (ι := ι) _ (ae_restrict_mem measurableSet_Icc),
      hpos u hu0 hu1 hs, hpos u' hu0' hu1' hs'] with x hx hS0 hSt0
    have hexp : ∀ l, exp (-(γ * x l)) ≤ exp (-(γ' * x l)) := fun l =>
      exp_le_exp.2 (by nlinarith [(hx l).1])
    refine edist_inv_inv_sq_le_two_mul_add (a := ∑ l, D (x l) * u' l) hS0 hSt0
      (sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hexp l) (hu0' l)) ?_ ?_
    · simp only [S', S, D, ← sum_sub_distrib]; exact sum_congr rfl fun l _ => by ring
    · rw [abs_of_nonneg (sum_nonneg fun l _ => mul_nonneg (sub_nonneg.2 (hexp l)) (hu0' l))]
      exact sum_le_sum fun l _ => mul_le_of_le_one_right (sub_nonneg.2 (hexp l)) (hu1' l)
  refine (lintegral_mono_ae hpt_split).trans ?_
  have hsq_nn : 0 ≤ ∑ l : ι, (u l - u' l) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [lintegral_add_left (by fun_prop), lintegral_const_mul 2 (by fun_prop),
    lintegral_const_mul 2 (by fun_prop), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  exact add_le_add
    (mul_le_mul_right (lintegral_sq_sum_exp_sub_div_sq_mul_sq_le hγ' hγ'γ hu0 hu1 hu0' hu1' hs hs'
      (by linarith)) 2)
    (mul_le_mul_right (lintegral_sq_sum_sub_mul_div_sq_mul_sq_le hγ hu0 hu1 hu0' hu1' hs hs' hγs) 2)

/-- Reindexing i.i.d. weights along an equivalence `e : ι ≃ κ` preserves the law of any measurable
function `φ` of the weighted sum `∑ i, a i * v (e i)`. -/
theorem map_sum_mul_piCongrLeft {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {φ : ℝ → ℝ} (hφ : Measurable φ) (v : κ → ℝ) :
    (Measure.pi fun _ : ι => ρ).map (fun a => φ (∑ i : ι, a i * v (e i))) =
      (Measure.pi fun _ : κ => ρ).map (fun b => φ (∑ k : κ, b k * v k)) := by
  have hmp := measurePreserving_piCongrLeft (fun _ : κ => ρ) e
  have hcomp : (fun a : ι → ℝ => φ (∑ i : ι, a i * v (e i))) =
      (fun b : κ → ℝ => φ (∑ k : κ, b k * v k)) ∘
        MeasurableEquiv.piCongrLeft (fun _ => ℝ) e := by
    funext a; congr 1
    exact Fintype.sum_equiv e _ _ fun i => by
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hψm : Measurable (fun b : κ → ℝ => φ (∑ k : κ, b k * v k)) :=
    hφ.comp (Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).mul_const _)
  rw [hcomp, (hmp.identDistrib_comp hψm).map_eq]

/-- The size conditions of Proposition 7.6.7 for the threshold `s = 3 α g / 16`, where `γ = β g` is
the larger weight scale. -/
private theorem scale_slack {α β g : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ : β ≤ α / 160)
    (hγ : 1 ≤ β * g) :
    0 < 3 * (α * g) / 16 ∧ 3 * (α * g) / 16 + 2 ≤ α / 4 * g ∧ 24 * (β * g) ≤ 3 * (α * g) / 16 ∧
      2 * exp 1 * (β * g) / (3 * (α * g) / 16) ≤ 16 * exp 1 / α * β := by
  have hg : 0 < g := (mul_pos_iff_of_pos_left hβ0).1 (one_pos.trans_le hγ)
  have h1 : β * g ≤ α / 160 * g := mul_le_mul_of_nonneg_right hβ hg.le
  refine ⟨by positivity, by linarith, by linarith, ?_⟩
  rw [show 2 * exp 1 * (β * g) / (3 * (α * g) / 16) = 32 / 3 * (exp 1 / α * β) by field_simp; ring,
    show 16 * exp 1 / α * β = 16 * (exp 1 / α * β) by ring]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- **Term I with the constants of Proposition 7.6.1.** Here `d = 1 / γ' - 1 / γ`, and
`K d = β⁻¹ δ` with `δ = |M / N - M' / N'| ≤ 2 κ`. -/
private theorem sameCard_termI_le {C β b κ K d δ : ℝ} (hC : 0 ≤ C) (hβ0 : 0 < β) (hβ : β ≤ b)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 2 * κ) (hd : K * d = β⁻¹ * δ) :
    2 * (K * d * (2 * (C * β ^ 4)) + K ^ 2 * d ^ 2 * (2 * (C * β ^ 4))) ≤
      2 * (b ^ 3 + 2 * κ * b ^ 2) * (2 * C) * δ := by
  have hb : 0 ≤ b := hβ0.le.trans hβ
  have hκ : 0 ≤ κ := by linarith
  calc 2 * (K * d * (2 * (C * β ^ 4)) + K ^ 2 * d ^ 2 * (2 * (C * β ^ 4)))
      = 2 * (β ^ 3 + δ * β ^ 2) * (2 * C) * δ := by rw [← mul_pow, hd]; field_simp
    _ ≤ 2 * (b ^ 3 + 2 * κ * b ^ 2) * (2 * C) * δ := by gcongr

/-- **Term II with the constants of Proposition 7.6.1.** Here `z = u - u'` has `K` entries,
`γ = β g` is the larger weight scale, and `K / g ≤ κ`. -/
private theorem sameCard_termII_le {K : ℕ} (z : Fin K → ℝ) {C₄ C₆ β b κ g : ℝ} (hC₄ : 0 ≤ C₄)
    (hC₆ : 0 ≤ C₆) (hβ0 : 0 < β) (hβ : β ≤ b) (hg : 0 < g) (hK : 0 < (K : ℝ)) (hκ : K / g ≤ κ) :
    2 * (4 * (C₄ * β ^ 4) * ((1 / (β * g)) ^ 2 * (∑ k, z k) ^ 2 +
        1 / (2 * (β * g)) * ∑ k, z k ^ 2) +
      80 * (1 / (β * g)) ^ 2 * (C₆ * β ^ 6) * (∑ k, |z k|) ^ 2) ≤
      8 * C₄ * κ ^ 2 * β ^ 2 * ((K : ℝ)⁻¹ * ∑ k, z k) ^ 2 +
        (16 * C₄ * κ + 160 * C₆ * b * κ ^ 2) * β ^ 3 * ((K : ℝ)⁻¹ * ∑ k, z k ^ 2) := by
  have hb : 0 ≤ b := hβ0.le.trans hβ
  have hκ0 : 0 ≤ κ := le_trans (by positivity) hκ
  have hz : 0 ≤ ∑ k, z k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hCS : (∑ k, |z k|) ^ 2 ≤ (K : ℝ) * ∑ k, z k ^ 2 := by
    simpa only [card_univ, Fintype.card_fin, sq_abs] using
      sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin K))) (f := fun k => |z k|)
  calc _ ≤ 2 * (4 * (C₄ * β ^ 4) * ((1 / (β * g)) ^ 2 * (∑ k, z k) ^ 2 +
          1 / (2 * (β * g)) * ∑ k, z k ^ 2) +
        80 * (1 / (β * g)) ^ 2 * (C₆ * β ^ 6) * ((K : ℝ) * ∑ k, z k ^ 2)) := by gcongr
    _ = 8 * C₄ * (K / g) ^ 2 * β ^ 2 * ((K : ℝ)⁻¹ * ∑ k, z k) ^ 2 +
        (4 * C₄ * (K / g) + 160 * C₆ * β * (K / g) ^ 2) * β ^ 3 *
          ((K : ℝ)⁻¹ * ∑ k, z k ^ 2) := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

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
  have hg0 : 0 < (n_hi : ℝ) * m_lo := mul_pos hnh0 hml0
  have hK_r : (K : ℝ) = m_hi * m_lo := by exact_mod_cast hK
  have hKpos : 0 < (K : ℝ) := by rw [hK_r]; positivity
  have hγhi : γ_hi = β * (n_hi * m_lo) := by rw [hγhi_eq, mul_assoc]
  obtain ⟨hs0, hs2, h24, hratio⟩ := scale_slack hα hβ0 hβ (hγhi ▸ hγlo.trans hle)
  set s : ℝ := 3 * (α * (n_hi * m_lo)) / 16
  have hs : s + 2 ≤ α / 4 * (m_hi * m_lo) := hs2.trans (by gcongr)
  refine (transportCost_edist_sq_inv_sum_sameCard_le hγlo hle hv0 hv1 hv0' hv1'
    (hs.trans hsumh) (hs.trans hsuml) (hγhi ▸ h24)).trans (ENNReal.ofReal_le_ofReal ?_)
  simp only [Fintype.card_fin]
  have hd_nn : 0 ≤ 1 / γ_lo - 1 / γ_hi :=
    sub_nonneg.2 (one_div_le_one_div_of_le (by linarith) hle)
  -- `K (1 / γ_lo - 1 / γ_hi) = β⁻¹ |m_hi / n_hi - m_lo / n_lo|`
  have hMd : (K : ℝ) * (1 / γ_lo - 1 / γ_hi) = β⁻¹ * ((m_lo : ℝ) / n_lo - (m_hi : ℝ) / n_hi) := by
    rw [hK_r, hγlo_eq, hγhi_eq]; field_simp
  have hδ_nn : 0 ≤ (m_lo : ℝ) / n_lo - (m_hi : ℝ) / n_hi :=
    nonneg_of_mul_nonneg_right (hMd ▸ mul_nonneg hKpos.le hd_nn) (inv_pos.2 hβ0)
  have hδ_abs : |(m_hi : ℝ) / n_hi - (m_lo : ℝ) / n_lo| =
      (m_lo : ℝ) / n_lo - (m_hi : ℝ) / n_hi := by rw [abs_sub_comm, abs_of_nonneg hδ_nn]
  have hx : 0 ≤ 2 * exp 1 * γ_hi / s := by rw [hγhi]; positivity
  have hpow4 : (2 * exp 1 * γ_hi / s) ^ 4 ≤ C4 * β ^ 4 := by
    exact (pow_le_pow_left₀ hx (hγhi ▸ hratio) 4).trans_eq (mul_pow _ _ _)
  have hpow6 : (2 * exp 1 * γ_hi / s) ^ 6 ≤ C6 * β ^ 6 := by
    exact (pow_le_pow_left₀ hx (hγhi ▸ hratio) 6).trans_eq (mul_pow _ _ _)
  have hsq : 0 ≤ ∑ k, (v_hi k - v_lo k) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  calc _ ≤ 2 * ((K : ℝ) * (1 / γ_lo - 1 / γ_hi) * (2 * (C4 * β ^ 4)) +
            (K : ℝ) ^ 2 * (1 / γ_lo - 1 / γ_hi) ^ 2 * (2 * (C4 * β ^ 4))) +
          2 * (4 * (C4 * β ^ 4) * ((1 / γ_hi) ^ 2 * (∑ k, (v_hi k - v_lo k)) ^ 2 +
              1 / (2 * γ_hi) * ∑ k, (v_hi k - v_lo k) ^ 2) +
            80 * (1 / γ_hi) ^ 2 * (C6 * β ^ 6) * (∑ k, |v_hi k - v_lo k|) ^ 2) := by
        have hγ0 : 0 < γ_hi := one_pos.trans_le (hγlo.trans hle)
        gcongr
    _ ≤ K_diff * |(m_hi : ℝ) / n_hi - (m_lo : ℝ) / n_lo| +
          (8 * C4 * κ ^ 2 * β ^ 2 * ((K : ℝ)⁻¹ * ∑ k, (v_hi k - v_lo k)) ^ 2 +
            (16 * C4 * κ + 160 * C6 * (α / 160) * κ ^ 2) * β ^ 3 *
              ((K : ℝ)⁻¹ * ∑ k, (v_hi k - v_lo k) ^ 2)) := by
        refine add_le_add ?_ ?_
        · exact sameCard_termI_le (by positivity) hβ0 hβ (abs_nonneg _)
            (by rw [hδ_abs]; linarith [div_nonneg hmh0.le hnh0.le]) (by rw [hMd, hδ_abs])
        · rw [hγhi]
          exact sameCard_termII_le (fun k => v_hi k - v_lo k) (by positivity) (by positivity) hβ0
            hβ hg0 hKpos (by rw [hK_r, mul_div_mul_right _ _ hml0.ne']; exact hκh)
    _ = _ := by rw [sum_sub_distrib]; simp only [L₁, L₂]; ring

/-- Repeating each entry of a finite family the same number of times does not change its
empirical measure. -/
theorem empiricalMeasure_blockRepeat {ι κ τ : Type*} [Fintype ι] [Finite κ] [Fintype τ]
    [Nonempty ι] [Nonempty κ] (e : ι × κ ≃ τ) (u : ι → ℝ) :
    empiricalMeasure (fun k => u (e.symm k).1) = empiricalMeasure u := by
  have := Fintype.ofFinite κ
  rw [← empiricalMeasure_comp_equiv e,
    show (fun k => u (e.symm k).1) ∘ e = fun p : ι × κ => u p.1 from funext fun p => by simp]
  exact empiricalMeasure_comp_fst u

/-- Repeating each entry of a finite family the same number of times does not change its mean. -/
theorem mean_blockRepeat {ι κ τ : Type*} [Fintype ι] [Finite κ] [Fintype τ] [Nonempty κ]
    (e : ι × κ ≃ τ) (u : ι → ℝ) :
    (Fintype.card τ : ℝ)⁻¹ * ∑ k, u (e.symm k).1 = (Fintype.card ι : ℝ)⁻¹ * ∑ l, u l := by
  have := Fintype.ofFinite κ
  rw [Fintype.sum_equiv e.symm _ (fun p : ι × κ => u p.1) (fun _ => rfl), Fintype.sum_prod_type,
    ← Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  have : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp

/-- **Equal column counts, with the optimal pairing** (the middle step of Proposition 7.6.1). The
two families `v`, `v'` have `M M'` entries each, and the weight scales are `β N M'` and `β N' M`.
Pairing the entries by a permutation that is optimal for the quadratic cost turns the mean squared
difference into `Δ` of the two empirical measures. -/
private theorem transportCost_edist_sq_inv_sum_sameCard_le_transportCost
    {α κ β : ℝ} (hα : 0 < α) (hκ : 1 ≤ κ) (hβ0 : 0 < β) (hβ : β ≤ α / 160)
    {N M N' M' : ℕ} (hN : 1 ≤ β * N) (hN' : 1 ≤ β * N') (hNM : N ≤ M) (hMκ : (M : ℝ) / N ≤ κ)
    (hN'M' : N' ≤ M') (hM'κ : (M' : ℝ) / N' ≤ κ) (hM : 0 < M) (hM' : 0 < M')
    {v v' : Fin (M * M') → ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hv0' : 0 ≤ v') (hv1' : v' ≤ 1)
    (hmean : α / 4 ≤ ((M * M' : ℕ) : ℝ)⁻¹ * ∑ k, v k)
    (hmean' : α / 4 ≤ ((M * M' : ℕ) : ℝ)⁻¹ * ∑ k, v' k) :
    let C4 : ℝ := (16 * exp 1 / α) ^ 4
    let C6 : ℝ := (16 * exp 1 / α) ^ 6
    let K_diff : ℝ := 2 * ((α / 160) ^ 3 + 2 * κ * (α / 160) ^ 2) * (2 * C4)
    let L₁ : ℝ := 32 * C4 * κ ^ 2
    let L₂ : ℝ := 4 * (16 * C4 * κ + 160 * C6 * (α / 160) * κ ^ 2)
    transportCost (fun x y : ℝ => edist x y ^ 2)
        ((Measure.pi fun _ => weightLaw[β * N * M']).map fun a => (∑ k, a k * v k)⁻¹)
        ((Measure.pi fun _ => weightLaw[β * N' * M]).map fun a => (∑ k, a k * v' k)⁻¹) ≤
      ENNReal.ofReal (K_diff * |(M : ℝ) / N - (M' : ℝ) / N'| + (L₁ / 4) * β ^ 2 *
          (((M * M' : ℕ) : ℝ)⁻¹ * ∑ k, v k - ((M * M' : ℕ) : ℝ)⁻¹ * ∑ k, v' k) ^ 2) +
        ENNReal.ofReal ((L₂ / 4) * β ^ 3) *
          transportCost (fun x y : ℝ => edist x y ^ 2)
            (empiricalMeasure v) (empiricalMeasure v') := by
  intro C4 C6 K_diff L₁ L₂
  have hN0 : 0 < (N : ℝ) := (mul_pos_iff_of_pos_left hβ0).1 (one_pos.trans_le hN)
  have hN'0 : 0 < (N' : ℝ) := (mul_pos_iff_of_pos_left hβ0).1 (one_pos.trans_le hN')
  have hM0 : 0 < (M : ℝ) := Nat.cast_pos.2 hM
  have hM'0 : 0 < (M' : ℝ) := Nat.cast_pos.2 hM'
  have hMM' : 0 < ((M * M' : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos hM hM')
  have : Nonempty (Fin (M * M')) := ⟨⟨0, Nat.mul_pos hM hM'⟩⟩
  obtain ⟨σ, hσ⟩ := exists_perm_transportCost_empiricalMeasure_eq
    (c := fun x y : ℝ => edist x y ^ 2) (measurable_edist.pow_const 2) v v'
  have hσ_sum : ∑ k, v' (σ k) = ∑ k, v' k := Fintype.sum_equiv σ _ _ fun _ => rfl
  have hσ_eq : transportCost (fun x y : ℝ => edist x y ^ 2) (empiricalMeasure v)
      (empiricalMeasure v') =
        ENNReal.ofReal (((M * M' : ℕ) : ℝ)⁻¹ * ∑ k, (v k - v' (σ k)) ^ 2) := by
    rw [hσ, Fintype.card_fin, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hMM',
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    simp only [Real.edist_sq_eq_ofReal]
  have hsum : ∀ {S : ℝ}, α / 4 ≤ ((M * M' : ℕ) : ℝ)⁻¹ * S → α / 4 * (M * M' : ℝ) ≤ S := fun h => by
    have := (le_inv_mul_iff₀ hMM').1 h
    rwa [Nat.cast_mul, mul_comm] at this
  have hsq : 0 ≤ ((M * M' : ℕ) : ℝ)⁻¹ * ∑ k, (v k - v' (σ k)) ^ 2 :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  rw [hσ_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
    (by positivity), ← map_sum_mul_piCongrLeft σ weightLaw[β * N' * M] measurable_inv v',
    ← hσ_sum]
  have hmid := fun {γ_hi γ_lo : ℝ} {n_hi m_hi n_lo m_lo : ℕ} {v_hi v_lo : Fin (M * M') → ℝ} =>
    transportCost_edist_sq_inv_sum_sameCard_le_of_scale_le hα hκ hβ0 hβ (K := M * M')
      (γ_hi := γ_hi) (γ_lo := γ_lo) (n_hi := n_hi) (m_hi := m_hi) (n_lo := n_lo) (m_lo := m_lo)
      (v_hi := v_hi) (v_lo := v_lo)
  rcases le_total (β * N' * M) (β * N * M') with hle | hle
  · exact hmid (one_le_mul_of_one_le_of_one_le hN' (Nat.one_le_cast.2 hM)) hle rfl rfl rfl
      hN0 hM0 hN'0 hM'0 (Nat.cast_le.2 hNM) hMκ hM'κ hv0 hv1 (fun k => hv0' (σ k))
      (fun k => hv1' (σ k)) (hsum hmean) (by rw [hσ_sum]; exact hsum hmean')
  · rw [transportCost_edist_sq_comm]
    refine (hmid (v_hi := fun k => v' (σ k)) (v_lo := v)
      (one_le_mul_of_one_le_of_one_le hN (Nat.one_le_cast.2 hM')) hle rfl rfl (mul_comm M M')
      hN'0 hM'0 hN0 hM0 (Nat.cast_le.2 hN'M') hM'κ hMκ (fun k => hv0' (σ k)) (fun k => hv1' (σ k))
      hv0 hv1 (by rw [mul_comm (M' : ℝ), hσ_sum]; exact hsum hmean')
      (by rw [mul_comm (M' : ℝ)]; exact hsum hmean)).trans_eq ?_
    rw [abs_sub_comm, sub_sq_comm (_ * ∑ k, v' (σ k))]
    simp only [sub_sq_comm (v' _)]
    rfl

/-- The three-step bound with one Lipschitz term in the middle, written as one constant and one
multiple of `x`. -/
theorem two_mul_ofReal_add_four_mul_add_four_mul_ofReal {a p b c : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p)
    (hc : 0 ≤ c) (x : ℝ≥0∞) :
    2 * ENNReal.ofReal a + 4 * (ENNReal.ofReal p + ENNReal.ofReal b * x) + 4 * ENNReal.ofReal c =
      ENNReal.ofReal (2 * a + 4 * p + 4 * c) + ENNReal.ofReal (4 * b) * x := by
  have h4 : (0 : ℝ) ≤ 4 := by norm_num
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity)
    (by positivity), ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul h4, ENNReal.ofReal_mul h4,
    ENNReal.ofReal_mul h4, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  ring

/-- Block-repetition bound specialized to the parameters of Proposition 7.6.1: repeating each
entry of `u : Fin M → [0, 1]` `R ≥ 1` times and scaling `β N` to `β N R` moves the law of
`(∑ a u)⁻¹` by at most `K_blk / N` in `Δ`. -/
private theorem transportCost_edist_sq_inv_sum_blockRepeat_le_const
    {α κ β : ℝ} (hα : 0 < α) (hκ : 1 ≤ κ) (hβ0 : 0 < β) (hβ : β ≤ α / 160)
    {N M R K : ℕ} (hR : 0 < R) (hN : 1 ≤ β * N) (hNM : N ≤ M) (hMκ : (M : ℝ) ≤ κ * N)
    {u : Fin M → ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hmean : α / 4 ≤ (M : ℝ)⁻¹ * ∑ l : Fin M, u l)
    (e : Fin M × Fin R ≃ Fin K) :
    let C4 : ℝ := (16 * exp 1 / α) ^ 4
    let K_blk : ℝ := (9 / 4 * κ * (α / 160) ^ 2 + 4 * κ ^ 2) * (2 * C4)
    let Q := Measure.pi fun _ : Fin M => weightLaw[β * N]
    let QRep := Measure.pi fun _ : Fin K => weightLaw[β * N * R]
    transportCost (fun x y : ℝ => edist x y ^ 2)
        (Q.map fun a => (∑ l : Fin M, a l * u l)⁻¹)
        (QRep.map fun a => (∑ k : Fin K, a k * u (e.symm k).1)⁻¹) ≤
      ENNReal.ofReal (K_blk / (N : ℝ)) := by
  intro C4 K_blk Q QRep
  have hN0 : 0 < (N : ℝ) := (mul_pos_iff_of_pos_left hβ0).1 (one_pos.trans_le hN)
  have hNpos : 0 < N := Nat.cast_pos.1 hN0
  have hMpos : 0 < M := hNpos.trans_le hNM
  have hM0 : 0 < (M : ℝ) := Nat.cast_pos.2 hMpos
  have hNM_r : (N : ℝ) ≤ M := Nat.cast_le.2 hNM
  have hMN_κ : (M : ℝ) / N ≤ κ := (div_le_iff₀ hN0).2 hMκ
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hNpos
  have hsum_u : α * N / 4 ≤ ∑ l : Fin M, u l := by
    have h1 : (M : ℝ) * (α / 4) ≤ ∑ l : Fin M, u l := by
      have := mul_le_mul_of_nonneg_left hmean hM0.le
      rwa [mul_inv_cancel_left₀ hM0.ne'] at this
    nlinarith
  have hs_u : α * N / 8 + 2 ≤ ∑ l : Fin M, u l := by nlinarith
  have hγs_u : 16 * (β * N) ≤ α * N / 8 := by nlinarith
  have h1 := transportCost_edist_sq_inv_sum_blockRepeat_le hR hN hu0 hu1 hs_u hγs_u
  simp only [Fintype.card_fin] at h1
  have hreidx := map_sum_mul_piCongrLeft e weightLaw[β * N * R] measurable_inv
    (fun k => u (e.symm k).1)
  simp only [Equiv.symm_apply_apply] at hreidx
  rw [hreidx] at h1
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  have hratio : 2 * exp 1 * (β * N) / (α * N / 8) = (16 * exp 1 / α) * β := by field_simp; ring
  have hpow : (2 * exp 1 * (β * N) / (α * N / 8)) ^ 4 = C4 * β ^ 4 := by rw [hratio, mul_pow]
  rw [hpow]
  have hrew : ((9 / 4) * (M : ℝ) / (β * N) ^ 2 + 4 * (M : ℝ) ^ 2 / (β * N) ^ 4) *
        (2 * (C4 * β ^ 4)) =
      ((9 / 4) * ((M : ℝ) / N) * β ^ 2 + 4 * (((M : ℝ) / N) ^ 2 / N)) * (2 * C4) / N := by
    field_simp
  rw [hrew]
  have hβ2 : β ^ 2 ≤ (α / 160) ^ 2 := pow_le_pow_left₀ hβ0.le hβ 2
  have hmn2 : ((M : ℝ) / N) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (by positivity) hMN_κ 2
  have hdiv1 : ((M : ℝ) / N) ^ 2 / N ≤ κ ^ 2 :=
    (div_le_self (by positivity) hN_ge1).trans hmn2
  have h1' : (9 / 4) * ((M : ℝ) / N) * β ^ 2 ≤ (9 / 4) * κ * (α / 160) ^ 2 := by
    have : (M : ℝ) / N * β ^ 2 ≤ κ * (α / 160) ^ 2 :=
      mul_le_mul hMN_κ hβ2 (by positivity) (by linarith)
    linarith
  have h2' : 4 * (((M : ℝ) / N) ^ 2 / N) ≤ 4 * κ ^ 2 := by linarith
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add h1' h2') (by positivity)) hN0.le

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
  have hN0 : 0 < (N : ℝ) := (mul_pos_iff_of_pos_left hβ0).1 (one_pos.trans_le hN)
  have hN'0 : 0 < (N' : ℝ) := (mul_pos_iff_of_pos_left hβ0).1 (one_pos.trans_le hN')
  have hM : 0 < M := (Nat.cast_pos.1 hN0).trans_le hNM
  have hM' : 0 < M' := (Nat.cast_pos.1 hN'0).trans_le hN'M'
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have : Nonempty (Fin M') := ⟨⟨0, hM'⟩⟩
  -- Repeat `u` `M'` times and `u'` `M` times, so that both families have `M M'` entries
  let e : Fin M × Fin M' ≃ Fin (M * M') := finProdFinEquiv
  let e' : Fin M' × Fin M ≃ Fin (M * M') := (Equiv.prodComm (Fin M') (Fin M)).trans finProdFinEquiv
  have hm := mean_blockRepeat e u
  have hm' := mean_blockRepeat e' u'
  simp only [Fintype.card_fin] at hm hm'
  have hmid := transportCost_edist_sq_inv_sum_sameCard_le_transportCost hα hκ hβ0 hβ hN hN' hNM
    ((div_le_iff₀ hN0).2 hMκ) hN'M' ((div_le_iff₀ hN'0).2 hM'κ) hM hM'
    (v := fun k => u (e.symm k).1) (v' := fun k => u' (e'.symm k).1)
    (fun _ => hu0 _) (fun _ => hu1 _) (fun _ => hu0' _) (fun _ => hu1' _)
    (hm ▸ hmean) (hm' ▸ hmean')
  dsimp only at hmid
  rw [hm, hm', empiricalMeasure_blockRepeat, empiricalMeasure_blockRepeat] at hmid
  refine (transportCost_edist_sq_le_three_step _ _ _ _).trans ((add_le_add (add_le_add
    (mul_le_mul_right (transportCost_edist_sq_inv_sum_blockRepeat_le_const hα hκ hβ0 hβ hM' hN hNM
      hMκ hu0 hu1 hmean e) 2) (mul_le_mul_right hmid 4))
    (mul_le_mul_right (transportCost_edist_sq_inv_sum_blockRepeat_le_const hα hκ hβ0 hβ hM hN' hN'M'
      hM'κ hu0' hu1' hmean' e') 4)).trans ?_)
  rw [two_mul_ofReal_add_four_mul_add_four_mul_ofReal (by positivity) (by positivity)
    (by positivity)]
  refine add_le_add (ENNReal.ofReal_le_ofReal ?_) (le_of_eq (by congr 2; ring))
  have hKblk : K_blk ≤ K₁ / 4 := by simp only [K₁]; linarith [le_max_left K_blk (2 * K_diff)]
  have hKdiff0 : 0 ≤ K_diff := by positivity
  have hKdiff : 4 * K_diff ≤ K₁ := by simp only [K₁]; linarith [le_max_right K_blk (2 * K_diff)]
  have h1 : K_blk / N ≤ K₁ / 4 / N := by gcongr
  have h2 : K_blk / N' ≤ K₁ / 4 / N' := by gcongr
  have h3 := mul_le_mul_of_nonneg_right hKdiff (abs_nonneg ((M : ℝ) / N - (M' : ℝ) / N'))
  have h4 : 0 ≤ K₁ / 4 / N := by positivity
  linear_combination 2 * h1 + 4 * h2 + h3 + 2 * h4

end EqualColumns

end SpinGlasses

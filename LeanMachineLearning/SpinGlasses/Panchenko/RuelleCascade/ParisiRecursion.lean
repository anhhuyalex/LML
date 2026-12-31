/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiFinConsSnoc
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.LintegralPowJensen
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Constructions
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.CGFConvex
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.CascadeTotalMass
public import TauCeti.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.Probability.Moments.ConvexDerivative.ConvexDerivativeVariance
import Statlib.ForMathlib.MeasureTheory.Integral.Pi
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.CascadeLaw
import LeanMachineLearning.ForMathlib.Probability.HasLaw
import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.RankedPointsMarks

/-!
# The Parisi recursion for a Ruelle probability cascade

Let `w α = ∏ i, leafLabel u α i` be the weights of a Ruelle cascade of depth `r` with the parameters
`ζ 0, …, ζ (r - 1)`. Let the children of the vertices carry independent labels, with the law `τ p`
for a vertex of level `p`, and let `Y r` be a function of the `r` labels on the path to a leaf. The
recursion

`Y l θ = (∫ Y (l + 1) (θ, ξ) ^ ζ l dτ l(ξ)) ^ (1 / ζ l)`

gives a number `Y 0`. Theorem 2.9 of Panchenko's book is the identity
`E log ∑ α, v α Y r(labels of α) = log Y 0` for the normalized weights `v`, with `Y l = exp (X l)`.

It follows from a stronger statement: `∑ α, w α Y r(labels of α)` has the law of `Y 0 ∑ α, w α`.
This equality in law holds for every measurable function `Y r` with values in `[0, ∞]`, without any
assumption on moments or on the order of the parameters. The proof is a short induction on the
depth: the sum over the children of the root is a sum over the points of one Poisson process with
i.i.d. marks.

## Main results

* `SpinGlasses.identDistrib_tsum_cascade_mul`: the equality in law.
* `SpinGlasses.identDistrib_log_tsum_cascade_mul_and_ae_eq`: the logarithm of the weighted sum.
* `SpinGlasses.integral_log_tsum_cascade_mul`, `SpinGlasses.integral_log_tsum_cascade_exp`:
  Theorem 2.9, for `Y l` and for `X l = log (Y l)`.
* `SpinGlasses.memLp_two_and_variance_log_tsum_cascade_mul_le`: the variance, with a bound that does
  not depend on the labels.
* `SpinGlasses.ae_integrable_exp_parisi_recursion`: the functions `X l` are well defined if
  `E exp (ζ (r - 1) X r) < ∞`.
* `SpinGlasses.ae_prod_parisi_recursion`, `SpinGlasses.integral_log_tsum_cascade_prod`,
  `SpinGlasses.integral_log_tsum_cascade_exp_sum`: the recursion and Theorem 2.9 for finitely many
  independent families of labels, (2.59) and (2.60).

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 2.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SpinGlasses

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T] {P : Measure Ω} {r : ℕ} {ζ : ℕ → ℝ}
  {τ : ℕ → Measure T} [∀ p, IsProbabilityMeasure (τ p)]
  {u : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞} {η : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → T}

/-- `cascadeSample[T]`: weights and labels (with values in `T`) at the vertices of the tree. -/
local notation "cascadeSample[" T "]" =>
  ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → T)

/-- The functions defined by the Parisi recursion are almost everywhere measurable. -/
theorem aemeasurable_parisi_recursion {Y : (l : ℕ) → (Fin l → T) → ℝ≥0∞} (hYr : Measurable (Y r))
    (hY : ∀ l < r, ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i,
      Y l θ = (∫⁻ ξ, Y (l + 1) (Fin.snoc θ ξ) ^ ζ l ∂τ l) ^ (ζ l)⁻¹) {l : ℕ} (hl : l ≤ r) :
    AEMeasurable (Y l) (Measure.pi fun i : Fin l => τ i) := by
  induction hl using Nat.decreasingInduction with
  | self => exact hYr.aemeasurable
  | of_succ l hl ih =>
    have h := ih.comp_quasiMeasurePreserving
      (Measure.measurePreserving_finSnoc_castSucc fun i : Fin (l + 1) => τ i).quasiMeasurePreserving
    exact ((h.pow_const (ζ l)).lintegral_prod_right'.pow_const _).congr
      ((hY l hl).mono fun _ h => h.symm)

/-- For almost every label of a child of the root, the functions `Y (l + 1) (ξ, ·)` satisfy the
recursion for the tree below that child. -/
theorem ae_parisi_recursion_cons {Y : (l : ℕ) → (Fin l → T) → ℝ≥0∞}
    (hY : ∀ l < r + 1, ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i,
      Y l θ = (∫⁻ ξ, Y (l + 1) (Fin.snoc θ ξ) ^ ζ l ∂τ l) ^ (ζ l)⁻¹) :
    ∀ᵐ ξ ∂τ 0, ∀ l < r, ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ (i + 1),
      Y (l + 1) (Fin.cons ξ θ) = (∫⁻ ξ', Y (l + 2) (Fin.cons ξ
        (Fin.snoc θ ξ' : Fin (l + 1) → T)) ^ ζ (l + 1) ∂τ (l + 1)) ^ (ζ (l + 1))⁻¹ := by
  refine ae_all_iff.2 fun l => ae_all_iff.2 fun hl => ?_
  have h := (Measure.measurePreserving_finCons_succ fun i : Fin (l + 1) =>
    τ i).quasiMeasurePreserving.ae (hY (l + 1) (by omega))
  exact (Measure.ae_ae_of_ae_prod h).mono fun ξ hξ => hξ.mono fun θ hθ => by
    simpa only [Fin.cons_snoc_eq_snoc_cons] using hθ

omit [∀ p, IsProbabilityMeasure (τ p)] in
/-- The first step of the recursion, as a function of the label of a child of the root. -/
theorem parisi_recursion_zero_rpow {Y : (l : ℕ) → (Fin l → T) → ℝ≥0∞} (h0 : 0 < ζ 0)
    (hY : ∀ᵐ θ ∂Measure.pi fun i : Fin 0 => τ i,
      Y 0 θ = (∫⁻ ξ, Y 1 (Fin.snoc θ ξ) ^ ζ 0 ∂τ 0) ^ (ζ 0)⁻¹) :
    Y 0 Fin.elim0 ^ ζ 0 = ∫⁻ ξ, Y 1 (Fin.cons ξ Fin.elim0) ^ ζ 0 ∂τ 0 := by
  rw [Measure.pi_of_empty _ Fin.elim0, ae_dirac_eq] at hY
  rw [show Y 0 Fin.elim0 = _ from hY, ENNReal.rpow_inv_rpow h0.ne']
  congr! 3 with ξ
  exact congrArg _ (funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl)

/-- The function of the label of a child of the root is almost everywhere measurable. -/
theorem aemeasurable_parisi_recursion_one {Y : (l : ℕ) → (Fin l → T) → ℝ≥0∞}
    (hYr : Measurable (Y (r + 1)))
    (hY : ∀ l < r + 1, ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i,
      Y l θ = (∫⁻ ξ, Y (l + 1) (Fin.snoc θ ξ) ^ ζ l ∂τ l) ^ (ζ l)⁻¹) :
    AEMeasurable (fun ξ => Y 1 (Fin.cons ξ Fin.elim0)) (τ 0) := by
  have h : AEMeasurable (Y 1) (Measure.pi fun i : Fin 1 => τ i) :=
    aemeasurable_parisi_recursion hYr hY (by omega)
  have h' := h.comp_quasiMeasurePreserving
    (Measure.measurePreserving_finCons_succ fun i : Fin 1 => τ i).quasiMeasurePreserving
  rw [Measure.pi_of_empty _ Fin.elim0, Measure.prod_dirac] at h'
  exact h'.comp_measurable measurable_prodMk_right

/-- The equality in law on the product space. -/
private theorem identDistrib_tsum_cascade_mul_prod (r : ℕ) (ζ : ℕ → ℝ) (hζ0 : ∀ p < r, 0 < ζ p)
    (hζ1 : ∀ p < r, ζ p < 1) (τ : ℕ → Measure T) [∀ p, IsProbabilityMeasure (τ p)]
    (Y : (l : ℕ) → (Fin l → T) → ℝ≥0∞) (hYr : Measurable (Y r))
    (hY : ∀ l < r, ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i,
      Y l θ = (∫⁻ ξ, Y (l + 1) (Fin.snoc θ ξ) ^ ζ l ∂τ l) ^ (ζ l)⁻¹) :
    IdentDistrib (fun z : cascadeSample[T] =>
        ∑' α : Fin r → ℕ, (∏ i, leafLabel z.1 α i) * Y r (leafLabel z.2 α))
      (fun z => Y 0 Fin.elim0 * ∑' α : Fin r → ℕ, ∏ i, leafLabel z.1 α i)
      (cascadeLaw(ζ).prod labelLaw(τ)) (cascadeLaw(ζ).prod labelLaw(τ)) := by
  induction r generalizing ζ τ Y with
  | zero =>
    refine .of_ae_eq (by fun_prop) (.of_forall fun z => ?_)
    simp [tsum_fintype, Subsingleton.elim (leafLabel z.2 _) (Fin.elim0 : Fin 0 → T)]
  | succ r ih =>
    have hroot := hasLaw_cascade_root_subtrees (ζ := ζ) (τ := τ) HasLaw.id
    -- the sum over the leaves below a child of the root, with and without the function `Y`
    let X : T × cascadeSample[T] → ℝ≥0∞ :=
      fun p => ∑' β : Fin r → ℕ, (∏ i, leafLabel p.2.1 β i) *
        Y (r + 1) (Fin.cons p.1 (leafLabel p.2.2 β))
    let V : cascadeSample[T] → ℝ≥0∞ :=
      fun s => ∑' β : Fin r → ℕ, ∏ i, leafLabel s.1 β i
    have hcons := Measure.measurePreserving_finCons_succ fun i : Fin (r + 1) => τ i
    have hX : Measurable X := Measurable.tsum fun β => Measurable.mul (by fun_prop)
      (hYr.comp (hcons.measurable.comp (measurable_fst.prodMk (by fun_prop))))
    have hV : Measurable V := by fun_prop
    have hsum (F : (Fin (r + 1) → T) → ℝ≥0∞) (z : cascadeSample[T]) :=
      tsum_prod_leafLabel_mul_cons z.1 z.2 F
    have h1 (z : cascadeSample[T]) := hsum (fun _ => 1) z
    simp only [mul_one] at h1
    simp only [hsum, h1]
    refine identDistrib_tsum_ranked_of_rescaled (hζ0 0 r.succ_pos) (hζ1 0 r.succ_pos) hroot hX hV
      (aemeasurable_parisi_recursion_one hYr hY)
      (parisi_recursion_zero_rpow (hζ0 0 r.succ_pos) (hY 0 r.succ_pos)) ?_
    filter_upwards [ae_parisi_recursion_cons hY] with ξ hξ
    exact ih (fun p => ζ (p + 1)) (fun p hp => hζ0 _ (by omega))
      (fun p hp => hζ1 _ (by omega)) (fun p => τ (p + 1)) (fun l θ => Y (l + 1) (Fin.cons ξ θ))
      (hYr.comp (hcons.measurable.comp measurable_prodMk_left)) hξ

/-- **The Parisi recursion for a Ruelle cascade, in law.** Let `w α` be the weights of the cascade
and let `Y r` be a measurable function, with values in `[0, ∞]`, of the labels on the path to a
leaf. If `Y l θ = (∫ Y (l + 1) (θ, ξ) ^ ζ l dτ l(ξ)) ^ (1 / ζ l)` for almost every `θ` and all `l <
r`, then `∑ α, w α Y r(labels of α)` has the law of `Y 0 ∑ α, w α`. -/
theorem identDistrib_tsum_cascade_mul (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    {Y : (l : ℕ) → (Fin l → T) → ℝ≥0∞} (hYr : Measurable (Y r))
    (hY : ∀ l < r, ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i,
      Y l θ = (∫⁻ ξ, Y (l + 1) (Fin.snoc θ ξ) ^ ζ l ∂τ l) ^ (ζ l)⁻¹)
    (h : HasLaw (fun ω => (u ω, η ω)) (cascadeLaw(ζ).prod labelLaw(τ)) P) :
    IdentDistrib (fun ω => ∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) * Y r (leafLabel (η ω) α))
      (fun ω => Y 0 Fin.elim0 * ∑' α : Fin r → ℕ, ∏ i, leafLabel (u ω) α i) P P := by
  have hid := h.identDistrib HasLaw.id
  have h1 : Measurable
      fun z : cascadeSample[T] =>
        ∑' α : Fin r → ℕ, (∏ i, leafLabel z.1 α i) * Y r (leafLabel z.2 α) := by fun_prop
  have h2 : Measurable
      fun z : cascadeSample[T] =>
        Y 0 Fin.elim0 * ∑' α : Fin r → ℕ, ∏ i, leafLabel z.1 α i := by fun_prop
  exact (hid.comp h1).trans ((identDistrib_tsum_cascade_mul_prod r ζ hζ0 hζ1 τ Y hYr hY).trans
    (hid.comp h2).symm)

/-! ### The logarithm of the weighted sum -/

/-- The logarithm of the weighted sum has the law of `log Y 0` plus the logarithm of the total mass.
The logarithm of the normalized weighted sum is the difference of the logarithms of the weighted sum
and of the total mass. -/
theorem identDistrib_log_tsum_cascade_mul_and_ae_eq (hζ0 : ∀ p < r, 0 < ζ p)
    (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {Y : (l : ℕ) → (Fin l → T) → ℝ≥0∞}
    (hYr : Measurable (Y r)) (hY : ∀ l < r, ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i,
      Y l θ = (∫⁻ ξ, Y (l + 1) (Fin.snoc θ ξ) ^ ζ l ∂τ l) ^ (ζ l)⁻¹)
    (h0 : Y 0 Fin.elim0 ≠ 0) (htop : Y 0 Fin.elim0 ≠ ∞)
    (h : HasLaw (fun ω => (u ω, η ω)) (cascadeLaw(ζ).prod labelLaw(τ)) P) :
    IdentDistrib (fun ω => Real.log (∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) *
        Y r (leafLabel (η ω) α)).toReal) (fun ω => Real.log (Y 0 Fin.elim0).toReal +
          Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel (u ω) α i).toReal) P P ∧
      (fun ω => Real.log (∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) /
        (∑' β : Fin r → ℕ, ∏ i, leafLabel (u ω) β i) * Y r (leafLabel (η ω) α)).toReal) =ᵐ[P]
        fun ω => Real.log (∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) *
          Y r (leafLabel (η ω) α)).toReal -
            Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel (u ω) α i).toReal := by
  have hid := identDistrib_tsum_cascade_mul hζ0 hζ1 hYr hY h
  have hW : ∀ᵐ ω ∂P, ∑' α : Fin r → ℕ, ∏ i, leafLabel (u ω) α i ≠ 0 ∧
      ∑' α : Fin r → ℕ, ∏ i, leafLabel (u ω) α i ≠ ∞ :=
    (ae_cascade_pos_and_tsum_lt_top hζ0 hζ1 hmono h.fst_snd_indepFun_of_prod.1).mono fun ω hω =>
      ⟨fun h => hω.1 0 (tsum_eq_zero_iff.1 h 0), hω.2.ne⟩
  -- the weighted sum is positive and finite, because it has the law of `Y 0 ∑ α, w α`
  have hS := hid.symm.ae_snd (p := fun x => x ≠ 0 ∧ x ≠ ∞)
    ((measurableSet_singleton 0).compl.inter (measurableSet_singleton ∞).compl)
    (hW.mono fun ω hω => ⟨mul_ne_zero h0 hω.1, ENNReal.mul_ne_top htop hω.2⟩)
  have hidlog := hid.comp (u := fun x : ℝ≥0∞ => Real.log x.toReal) (by fun_prop)
  refine ⟨hidlog.trans (.of_ae_eq hidlog.aemeasurable_snd (hW.mono fun ω hω => ?_)), ?_⟩
  · simp only [Function.comp_apply, ENNReal.toReal_mul]
    exact Real.log_mul (ENNReal.toReal_ne_zero.2 ⟨h0, htop⟩) (ENNReal.toReal_ne_zero.2 hω)
  · filter_upwards [hW, hS] with ω h1 h2
    simp only [ENNReal.div_eq_inv_mul, mul_assoc]
    rw [ENNReal.tsum_mul_left, ← ENNReal.div_eq_inv_mul, ENNReal.toReal_div,
      Real.log_div (ENNReal.toReal_ne_zero.2 h2) (ENNReal.toReal_ne_zero.2 h1)]

/-- **Theorem 2.9 (Panchenko), in multiplicative form.** Let `v α` be the normalized weights of a
Ruelle cascade, and let the functions `Y l` satisfy the recursion
`Y l θ = (∫ Y (l + 1) (θ, ξ) ^ ζ l dτ l(ξ)) ^ (1 / ζ l)`, with `0 < Y 0 < ∞`. Then
`E log ∑ α, v α Y r(labels of α) = log Y 0`. -/
theorem integral_log_tsum_cascade_mul (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {Y : (l : ℕ) → (Fin l → T) → ℝ≥0∞}
    (hYr : Measurable (Y r)) (hY : ∀ l < r, ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i,
      Y l θ = (∫⁻ ξ, Y (l + 1) (Fin.snoc θ ξ) ^ ζ l ∂τ l) ^ (ζ l)⁻¹)
    (h0 : Y 0 Fin.elim0 ≠ 0) (htop : Y 0 Fin.elim0 ≠ ∞)
    (h : HasLaw (fun ω => (u ω, η ω)) (cascadeLaw(ζ).prod labelLaw(τ)) P) :
    Integrable (fun ω => Real.log (∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) /
      (∑' β : Fin r → ℕ, ∏ i, leafLabel (u ω) β i) * Y r (leafLabel (η ω) α)).toReal) P ∧
    ∫ ω, Real.log (∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) /
      (∑' β : Fin r → ℕ, ∏ i, leafLabel (u ω) β i) * Y r (leafLabel (η ω) α)).toReal ∂P =
        Real.log (Y 0 Fin.elim0).toReal := by
  have hu := h.fst_snd_indepFun_of_prod.1
  have := hu.isProbabilityMeasure
  have hlog := integrable_log_tsum_cascade hζ0 hζ1 hmono hu
  obtain ⟨hid, hsub⟩ := identDistrib_log_tsum_cascade_mul_and_ae_eq hζ0 hζ1 hmono hYr hY h0 htop h
  have hint := hid.integrable_iff.2 ((integrable_const _).add hlog)
  refine ⟨(hint.sub hlog).congr hsub.symm, ?_⟩
  rw [integral_congr_ae hsub, integral_sub hint hlog, hid.integral_eq,
    integral_add (integrable_const _) hlog]
  simp

/-- **Variance of the log-weighted sum of a marked Ruelle cascade** (OpenAI, proof of Lemma 5.2):
under the hypotheses of `integral_log_tsum_cascade_mul`, the log-weighted sum is in `L²` and its
variance is at most `4 Var[log ∑ α, ∏ i, u_i(α)]`, a constant depending only on the cascade
parameters `ζ` and depth `r`, independent of the marks `Y`. -/
theorem memLp_two_and_variance_log_tsum_cascade_mul_le (hζ0 : ∀ p < r, 0 < ζ p)
    (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {Y : (l : ℕ) → (Fin l → T) → ℝ≥0∞} (hYr : Measurable (Y r))
    (hY : ∀ l < r, ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i,
      Y l θ = (∫⁻ ξ, Y (l + 1) (Fin.snoc θ ξ) ^ ζ l ∂τ l) ^ (ζ l)⁻¹)
    (h0 : Y 0 Fin.elim0 ≠ 0) (htop : Y 0 Fin.elim0 ≠ ∞)
    (h : HasLaw (fun ω => (u ω, η ω)) (cascadeLaw(ζ).prod labelLaw(τ)) P) :
    MemLp (fun ω => Real.log (∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) /
      (∑' β : Fin r → ℕ, ∏ i, leafLabel (u ω) β i) * Y r (leafLabel (η ω) α)).toReal) 2 P ∧
    Var[fun ω => Real.log (∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) /
      (∑' β : Fin r → ℕ, ∏ i, leafLabel (u ω) β i) * Y r (leafLabel (η ω) α)).toReal; P] ≤
        4 * Var[fun ω => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel (u ω) α i).toReal; P] := by
  have hu := h.fst_snd_indepFun_of_prod.1
  have := hu.isProbabilityMeasure
  have hlog := memLp_two_log_tsum_cascade hζ0 hζ1 hmono hu
  obtain ⟨hid, hsub⟩ := identDistrib_log_tsum_cascade_mul_and_ae_eq hζ0 hζ1 hmono hYr hY h0 htop h
  have hmem := hid.memLp_iff.2 ((memLp_const _).add hlog)
  refine ⟨(hmem.sub hlog).ae_eq hsub.symm, ?_⟩
  rw [variance_congr hsub]
  refine (variance_fun_sub_le_two_mul hmem hlog).trans_eq ?_
  rw [hid.variance_eq, variance_const_add hlog.aestronglyMeasurable]
  ring

/-- Backward `ℝ≥0∞`-valued Parisi recursion `Y l θ = (∫⁻ ξ, Y (l + 1) (θ, ξ) ^ ζ l ∂τ l) ^ (ζ l)⁻¹`
starting from a terminal function `Y_r : (Fin r → T) → ℝ≥0∞`.

This is the multiplicative form of the recursion of Theorem 2.9, for arbitrary measures `τ p` on
the labels and values in `[0, ∞]`, so it needs no integrability. The real recursion
`parisiRecursion` (`ParisiFormula/WeightedGaussianRecursion.lean`, built from `logMeanExp`) is its
logarithm in the Gaussian case: for `τ p = gaussianReal 0 1`, `0 < ζ p` and
`Y_r θ = exp (f (x + ∑ i, δ i * θ i))`, the value `Y_l θ` is the exponential of
`parisiRecursion f (r - l) ζ' δ' x'` with the shifted
parameters `ζ' p = ζ (l + p)`, `δ' p = δ (l + p)` and `x' = x + ∑ i : Fin l, δ i * θ i`
(compare `parisiRecursion_path`) when the exponential moments are finite. That identification is
not formalized, because no result needs it: `integral_tilted_cascade_overlap_ge` takes the
recursion as a hypothesis. -/
noncomputable def parisiRecursionENNReal (ζ : ℕ → ℝ) (τ : ℕ → Measure T)
    (Y_r : (Fin r → T) → ℝ≥0∞) : (l : ℕ) → (Fin l → T) → ℝ≥0∞
  | l, θ =>
    if l < r then
      (∫⁻ ξ, parisiRecursionENNReal ζ τ Y_r (l + 1) (Fin.snoc θ ξ) ^ ζ l ∂τ l) ^ (ζ l)⁻¹
    else if heq : l = r then
      Y_r (heq ▸ θ)
    else
      1
termination_by l => r - l

theorem parisiRecursionENNReal_self (ζ : ℕ → ℝ) (τ : ℕ → Measure T)
    (Y_r : (Fin r → T) → ℝ≥0∞) (θ : Fin r → T) :
    parisiRecursionENNReal ζ τ Y_r r θ = Y_r θ := by
  rw [parisiRecursionENNReal]; simp

theorem parisiRecursionENNReal_lt (ζ : ℕ → ℝ) (τ : ℕ → Measure T)
    (Y_r : (Fin r → T) → ℝ≥0∞) {l : ℕ} (hl : l < r) (θ : Fin l → T) :
    parisiRecursionENNReal ζ τ Y_r l θ =
      (∫⁻ ξ, parisiRecursionENNReal ζ τ Y_r (l + 1) (Fin.snoc θ ξ) ^ ζ l ∂τ l) ^ (ζ l)⁻¹ := by
  rw [parisiRecursionENNReal]; simp [hl]

theorem measurable_parisiRecursionENNReal (ζ : ℕ → ℝ) (τ : ℕ → Measure T) [∀ p, SFinite (τ p)]
    {Y_r : (Fin r → T) → ℝ≥0∞} (hYr : Measurable Y_r) :
    ∀ l ≤ r, Measurable (parisiRecursionENNReal ζ τ Y_r l) := by
  intro l hl
  induction hl using Nat.decreasingInduction with
  | self =>
    have heq : parisiRecursionENNReal ζ τ Y_r r = Y_r :=
      funext (parisiRecursionENNReal_self ζ τ Y_r)
    rwa [heq]
  | of_succ l hl ih =>
    have heq : parisiRecursionENNReal ζ τ Y_r l = fun θ =>
        (∫⁻ ξ, parisiRecursionENNReal ζ τ Y_r (l + 1) (Fin.snoc θ ξ) ^ ζ l ∂τ l) ^ (ζ l)⁻¹ :=
      funext (parisiRecursionENNReal_lt ζ τ Y_r hl)
    rw [heq]
    exact ((ih.comp (measurable_fin_snoc_pair (α := fun _ : Fin (l + 1) => T))).pow_const
      (ζ l)).lintegral_prod_right'.pow_const (ζ l)⁻¹

/-- If `Y_r` is measurable, strictly positive, and has finite `L¹`-integral under `Measure.pi τ`,
then for `0 < ζ p ≤ 1` the root value `parisiRecursionENNReal ζ τ Y_r 0 Fin.elim0` is strictly
positive and finite. -/
theorem parisiRecursionENNReal_pos_and_lt_top (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p ≤ 1)
    {Y_r : (Fin r → T) → ℝ≥0∞} (hYr : Measurable Y_r) (hpos : ∀ θ, 0 < Y_r θ)
    (hfin : ∫⁻ θ, Y_r θ ∂(Measure.pi fun i : Fin r => τ i) < ∞) :
    0 < parisiRecursionENNReal ζ τ Y_r 0 Fin.elim0 ∧
    parisiRecursionENNReal ζ τ Y_r 0 Fin.elim0 < ∞ := by
  let Y := parisiRecursionENNReal ζ τ Y_r
  have hYmeas : ∀ l ≤ r, Measurable (Y l) := measurable_parisiRecursionENNReal ζ τ hYr
  have hmain : ∀ l ≤ r, (∀ θ, 0 < Y l θ) ∧
      ∫⁻ θ, Y l θ ∂(Measure.pi fun i : Fin l => τ i) < ∞ := by
    intro l hl
    induction hl using Nat.decreasingInduction with
    | self =>
      refine ⟨fun θ => ?_, ?_⟩
      · simpa only [Y, parisiRecursionENNReal_self] using hpos θ
      · simpa only [Y, parisiRecursionENNReal_self] using hfin
    | of_succ l hl ih =>
      obtain ⟨ih_pos, ih_fin⟩ := ih
      have hζl0 : 0 < ζ l := hζ0 l hl
      have hζl1 : ζ l ≤ 1 := hζ1 l hl
      have hmp := Measure.measurePreserving_finSnoc_castSucc (fun i : Fin (l + 1) => τ i)
      have hmeas_l1 : Measurable (Y (l + 1)) := hYmeas (l + 1) (by omega)
      have hmeas_prod : Measurable (fun p : (Fin l → T) × T => Y (l + 1) (Fin.snoc p.1 p.2)) :=
        hmeas_l1.comp hmp.measurable
      constructor
      · intro θ
        rw [show Y l θ = (∫⁻ ξ, Y (l + 1) (Fin.snoc θ ξ) ^ ζ l ∂τ l) ^ (ζ l)⁻¹ from
          parisiRecursionENNReal_lt ζ τ Y_r hl θ]
        refine ENNReal.rpow_pos_of_nonneg ?_ (inv_nonneg.2 hζl0.le)
        have hm_sec : Measurable fun ξ => Y (l + 1) (Fin.snoc θ ξ) ^ ζ l :=
          (hmeas_prod.comp measurable_prodMk_left).pow_const (ζ l)
        refine (lintegral_pos_iff_support hm_sec).2 ?_
        rw [show Function.support (fun ξ => Y (l + 1) (Fin.snoc θ ξ) ^ ζ l) = Set.univ from
          Set.eq_univ_of_forall fun ξ => (ENNReal.rpow_pos_of_nonneg (ih_pos _) hζl0.le).ne']
        simp
      · have hle : ∀ θ, Y l θ ≤ ∫⁻ ξ, Y (l + 1) (Fin.snoc θ ξ) ∂τ l := fun θ => by
          rw [show Y l θ = (∫⁻ ξ, Y (l + 1) (Fin.snoc θ ξ) ^ ζ l ∂τ l) ^ (ζ l)⁻¹ from
            parisiRecursionENNReal_lt ζ τ Y_r hl θ]
          have hm_sec : AEMeasurable (fun ξ => Y (l + 1) (Fin.snoc θ ξ) ^ ζ l) (τ l) :=
            ((hmeas_prod.comp measurable_prodMk_left).pow_const (ζ l)).aemeasurable
          simpa only [ENNReal.rpow_rpow_inv hζl0.ne'] using
            rpow_lintegral_le_lintegral_rpow hm_sec (one_le_inv₀ hζl0 |>.2 hζl1)
        calc ∫⁻ θ, Y l θ ∂(Measure.pi fun i : Fin l => τ i)
            ≤ ∫⁻ θ, ∫⁻ ξ, Y (l + 1) (Fin.snoc θ ξ) ∂τ l ∂(Measure.pi fun i : Fin l => τ i) :=
              lintegral_mono hle
          _ = ∫⁻ p, Y (l + 1) (Fin.snoc p.1 p.2) ∂((Measure.pi fun i : Fin l => τ i).prod (τ l)) :=
              (lintegral_prod _ hmeas_prod.aemeasurable).symm
          _ = ∫⁻ θ, Y (l + 1) θ ∂(Measure.pi fun i : Fin (l + 1) => τ i) := by
              rw [← hmp.map_eq, lintegral_map hmeas_l1 hmp.measurable]
              rfl
          _ < ∞ := ih_fin
  have h0 := hmain 0 (Nat.zero_le r)
  refine ⟨h0.1 Fin.elim0, ?_⟩
  have hdirac := h0.2
  rw [Measure.pi_of_empty _ Fin.elim0, lintegral_dirac] at hdirac
  exact hdirac

/-- The recursion `X = (1 / ζ) log ∫ exp (ζ f)`, written for `exp X` and `exp f`. -/
theorem ofReal_exp_eq_lintegral_rpow {μ : Measure T} [NeZero μ] {f : T → ℝ} {z x : ℝ}
    (hf : Integrable (fun ξ => Real.exp (z * f ξ)) μ)
    (hx : x = z⁻¹ * Real.log (∫ ξ, Real.exp (z * f ξ) ∂μ)) :
    ENNReal.ofReal (Real.exp x) = (∫⁻ ξ, ENNReal.ofReal (Real.exp (f ξ)) ^ z ∂μ) ^ z⁻¹ := by
  subst hx
  have hp := integral_exp_pos hf
  simp only [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm (f _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hf (.of_forall fun _ => (Real.exp_pos _).le),
    ENNReal.ofReal_rpow_of_pos hp, Real.rpow_def_of_pos hp, mul_comm]

/-- **The Parisi recursion is well defined** (Panchenko, after Eq. (2.51)). Let the functions `X l`
satisfy the recursion `X l θ = (1 / ζ l) log ∫ exp (ζ l X (l + 1) (θ, ξ)) dτ l(ξ)`, and let `s` be
at least as large as all the parameters. If `exp (s X r)` is integrable, then all integrals in the
recursion are finite, for almost every `θ`, and `exp (s X l)` is integrable for every `l`. -/
theorem ae_integrable_exp_parisi_recursion (hζ0 : ∀ p < r, 0 < ζ p) {s : ℝ}
    (hs : ∀ p < r, ζ p ≤ s) {X : (l : ℕ) → (Fin l → T) → ℝ}
    (hXr : AEMeasurable (X r) (Measure.pi fun i : Fin r => τ i))
    (hXs : Integrable (fun θ => Real.exp (s * X r θ)) (Measure.pi fun i : Fin r => τ i))
    (hX : ∀ l < r, ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i,
      X l θ = (ζ l)⁻¹ * Real.log (∫ ξ, Real.exp (ζ l * X (l + 1) (Fin.snoc θ ξ)) ∂τ l)) :
    (∀ l < r, ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i,
      Integrable (fun ξ => Real.exp (ζ l * X (l + 1) (Fin.snoc θ ξ))) (τ l)) ∧
    ∀ l ≤ r, Integrable (fun θ => Real.exp (s * X l θ)) (Measure.pi fun i : Fin l => τ i) := by
  -- the inner integrals for one step of the recursion
  let μ (l : ℕ) : Measure (Fin l → T) := Measure.pi fun i : Fin l => τ i
  have hstep (l : ℕ) (hl : l < r)
      (h : Integrable (fun θ => Real.exp (s * X (l + 1) θ)) (μ (l + 1))) :
      Integrable (fun p : (Fin l → T) × T => Real.exp (s * X (l + 1) (Fin.snoc p.1 p.2)))
        ((Measure.pi fun i : Fin l => τ i).prod (τ l)) :=
    (Measure.measurePreserving_finSnoc_castSucc fun i : Fin (l + 1) =>
      τ i).integrable_comp_of_integrable h
  have hint (l : ℕ) (hl : l < r)
      (h : Integrable (fun θ => Real.exp (s * X (l + 1) θ)) (μ (l + 1))) :
      ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i,
        Integrable (fun ξ => Real.exp (ζ l * X (l + 1) (Fin.snoc θ ξ))) (τ l) :=
    (hstep l hl h).prod_right_ae.mono fun θ hθ =>
      integrable_exp_mul_of_nonneg_of_le hθ (hζ0 l hl).le (hs l hl)
  have hmain {l : ℕ} (hl : l ≤ r) : AEMeasurable (X l) (Measure.pi fun i : Fin l => τ i) ∧
      Integrable (fun θ => Real.exp (s * X l θ)) (Measure.pi fun i : Fin l => τ i) := by
    induction hl using Nat.decreasingInduction with
    | self => exact ⟨hXr, hXs⟩
    | of_succ l hl ih =>
      have hm : AEMeasurable (X l) (Measure.pi fun i : Fin l => τ i) := by
        have h := ih.1.comp_quasiMeasurePreserving
          (Measure.measurePreserving_finSnoc_castSucc fun i : Fin (l + 1) =>
            τ i).quasiMeasurePreserving
        have h' := (h.const_mul (ζ l)).exp.aestronglyMeasurable.integral_prod_right'
        exact ((Real.measurable_log.comp_aemeasurable h'.aemeasurable).const_mul _).congr
            ((hX l hl).mono fun _ h => h.symm)
      refine ⟨hm, (hstep l hl ih.2).integral_prod_left.mono'
        (hm.const_mul s).exp.aestronglyMeasurable ?_⟩
      filter_upwards [hX l hl, hint l hl ih.2, (hstep l hl ih.2).prod_right_ae] with θ h1 h2 h3
      have hs0 := (hζ0 l hl).trans_le (hs l hl)
      -- Lyapunov monotonicity of `t ↦ t⁻¹ log ∫ exp (t f)`
      have h4 := monotoneOn_inv_mul_cgf_sub_log_real (μ := τ l) (fun ξ => X (l + 1) (Fin.snoc θ ξ))
        ⟨h2, (hζ0 l hl).ne'⟩ ⟨h3, hs0.ne'⟩ (hs l hl)
      simp only [probReal_univ, Real.log_one, sub_zero] at h4
      have h5 : X l θ ≤ s⁻¹ * Real.log (∫ ξ, Real.exp (s * X (l + 1) (Fin.snoc θ ξ)) ∂τ l) :=
        h1.trans_le h4
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_log (integral_exp_pos h3)]
      exact Real.exp_le_exp.2 ((le_inv_mul_iff₀ hs0).1 h5)
  exact ⟨fun l hl => hint l hl (hmain hl).2, fun l hl => (hmain hl).2⟩

/-- **Theorem 2.9 (Panchenko).** Let `v α` be the normalized weights of a Ruelle cascade of depth
`r` whose vertices have children with independent labels, with the law `τ p` at level `p`. Let `X r`
be a measurable function of the labels on the path to a leaf with `E exp (ζ (r - 1) X r) < ∞`, and
let the functions `X l` satisfy the recursion
`X l θ = (1 / ζ l) log ∫ exp (ζ l X (l + 1) (θ, ξ)) dτ l(ξ)` for almost every `θ` and all `l < r`.
Then `E log ∑ α, v α exp X r(labels of α) = X 0`. The moment condition only ensures that the
integrals in the recursion are finite; `integral_log_tsum_cascade_mul` does not need it. -/
theorem integral_log_tsum_cascade_exp (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {X : (l : ℕ) → (Fin l → T) → ℝ} (hXr : Measurable (X r))
    (hXs : Integrable (fun θ => Real.exp (ζ (r - 1) * X r θ)) (Measure.pi fun i : Fin r => τ i))
    (hX : ∀ l < r, ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i,
      X l θ = (ζ l)⁻¹ * Real.log (∫ ξ, Real.exp (ζ l * X (l + 1) (Fin.snoc θ ξ)) ∂τ l))
    (h : HasLaw (fun ω => (u ω, η ω)) (cascadeLaw(ζ).prod labelLaw(τ)) P) :
    Integrable (fun ω => Real.log (∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) /
      (∑' β : Fin r → ℕ, ∏ i, leafLabel (u ω) β i) *
        ENNReal.ofReal (Real.exp (X r (leafLabel (η ω) α)))).toReal) P ∧
    ∫ ω, Real.log (∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) /
      (∑' β : Fin r → ℕ, ∏ i, leafLabel (u ω) β i) *
        ENNReal.ofReal (Real.exp (X r (leafLabel (η ω) α)))).toReal ∂P = X 0 Fin.elim0 := by
  have hY : ∀ l < r, ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i, ENNReal.ofReal (Real.exp (X l θ)) =
      (∫⁻ ξ, ENNReal.ofReal (Real.exp (X (l + 1) (Fin.snoc θ ξ))) ^ ζ l ∂τ l) ^ (ζ l)⁻¹ := by
    intro l hl
    filter_upwards [(ae_integrable_exp_parisi_recursion hζ0 (fun p hp => hmono.monotoneOn hp
      (Nat.sub_lt (by lia) one_pos : r - 1 < r) (by lia)) hXr.aemeasurable hXs hX).1 l hl,
      hX l hl] with θ h1 h2
    exact ofReal_exp_eq_lintegral_rpow h1 h2
  have hmain := integral_log_tsum_cascade_mul hζ0 hζ1 hmono
    (Y := fun l θ => ENNReal.ofReal (Real.exp (X l θ))) (by fun_prop) hY
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top h
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos (X 0 Fin.elim0)).le, Real.log_exp] using hmain

section Independent

/-! ### Several independent copies of the labels -/

variable {K : Type*} [Fintype K] {T : K → Type*} [∀ k, MeasurableSpace (T k)]
  {τ : ℕ → (k : K) → Measure (T k)} [∀ p k, IsProbabilityMeasure (τ p k)]
  {u : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞} {η : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → (k : K) → T k}

/-- **The Parisi recursion is multiplicative (Panchenko, Eq. (2.59)).** Let every label be a family
of independent labels, one for each `k` in a finite set. If the functions `Y k l` satisfy the
recursion for every `k`, then their products over `k` satisfy the recursion. -/
theorem ae_prod_parisi_recursion {Y : (k : K) → (l : ℕ) → (Fin l → T k) → ℝ≥0∞}
    (hYr : ∀ k, Measurable (Y k r)) (hζ : ∀ p < r, 0 ≤ ζ p)
    (hY : ∀ k, ∀ l < r, ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i k,
      Y k l θ = (∫⁻ ξ, Y k (l + 1) (Fin.snoc θ ξ) ^ ζ l ∂τ l k) ^ (ζ l)⁻¹) {l : ℕ} (hl : l < r) :
    ∀ᵐ θ ∂Measure.pi fun i : Fin l => Measure.pi (τ i),
      ∏ k, Y k l (fun i => θ i k) =
        (∫⁻ ξ, (∏ k, Y k (l + 1) fun i => (Fin.snoc θ ξ : Fin (l + 1) → (k : K) → T k) i k) ^ ζ l
          ∂Measure.pi (τ l)) ^ (ζ l)⁻¹ := by
  have hcoord (k : K) : MeasurePreserving (fun (θ : Fin l → (k : K) → T k) i => θ i k)
      (Measure.pi fun i : Fin l => Measure.pi (τ i)) (Measure.pi fun i : Fin l => τ i k) :=
    measurePreserving_pi _ _ fun i : Fin l => measurePreserving_eval (τ i) k
  have hsec (k : K) : ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i k,
      AEMeasurable (fun ξ => Y k (l + 1) (Fin.snoc θ ξ)) (τ l k) :=
    (((aemeasurable_parisi_recursion (hYr k) (hY k) hl).comp_quasiMeasurePreserving
      (Measure.measurePreserving_finSnoc_castSucc fun i : Fin (l + 1) =>
        τ i k).quasiMeasurePreserving).aestronglyMeasurable.prodMk_left).mono
          fun _ h => h.aemeasurable
  filter_upwards [ae_all_iff.2 fun k => (hcoord k).quasiMeasurePreserving.ae (hY k l hl),
    ae_all_iff.2 fun k => (hcoord k).quasiMeasurePreserving.ae (hsec k)] with θ h1 h2
  have hsnoc (ξ : (k : K) → T k) (k : K) :
      (fun i => (Fin.snoc θ ξ : Fin (l + 1) → (k : K) → T k) i k) =
        Fin.snoc (fun i => θ i k) (ξ k) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  simp only [hsnoc, h1, ← ENNReal.prod_rpow_of_nonneg (hζ l hl)]
  rw [lintegral_fintype_prod_eq_prod (μ := τ l) fun k => (h2 k).pow_const (ζ l),
    ENNReal.prod_rpow_of_nonneg (inv_nonneg.2 (hζ l hl))]

/-- **Theorem 2.9 for independent copies, in multiplicative form (Panchenko, Eq. (2.60)).** Let
every label of the cascade be a family of independent labels, one for each `k` in a finite set, and
let the functions `Y k l` satisfy the recursion for every `k`. Then
`E log ∑ α, v α ∏ k, Y k r(labels `k` of α) = ∑ k, log Y k 0`. -/
theorem integral_log_tsum_cascade_prod (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {Y : (k : K) → (l : ℕ) → (Fin l → T k) → ℝ≥0∞}
    (hYr : ∀ k, Measurable (Y k r)) (hY : ∀ k, ∀ l < r, ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i k,
      Y k l θ = (∫⁻ ξ, Y k (l + 1) (Fin.snoc θ ξ) ^ ζ l ∂τ l k) ^ (ζ l)⁻¹)
    (h0 : ∀ k, Y k 0 Fin.elim0 ≠ 0) (htop : ∀ k, Y k 0 Fin.elim0 ≠ ∞)
    (h : HasLaw (fun ω => (u ω, η ω)) (cascadeLaw(ζ).prod labelLaw(fun p => Measure.pi (τ p))) P) :
    Integrable (fun ω => Real.log (∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) /
      (∑' β : Fin r → ℕ, ∏ i, leafLabel (u ω) β i) *
        ∏ k, Y k r fun i => leafLabel (η ω) α i k).toReal) P ∧
    ∫ ω, Real.log (∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) /
      (∑' β : Fin r → ℕ, ∏ i, leafLabel (u ω) β i) *
        ∏ k, Y k r fun i => leafLabel (η ω) α i k).toReal ∂P =
      ∑ k, Real.log (Y k 0 Fin.elim0).toReal := by
  have h00 (k : K) : (fun i : Fin 0 => (Fin.elim0 i : (k : K) → T k) k) = Fin.elim0 :=
    Subsingleton.elim _ _
  have hmain := integral_log_tsum_cascade_mul hζ0 hζ1 hmono
    (Y := fun l (θ : Fin l → (k : K) → T k) => ∏ k, Y k l fun i => θ i k) (by fun_prop)
    (fun l hl => ae_prod_parisi_recursion hYr (fun p hp => (hζ0 p hp).le) hY hl)
    (by simpa only [h00, Finset.prod_ne_zero_iff] using fun k _ => h0 k)
    (by simpa only [h00] using ENNReal.prod_ne_top fun k _ => htop k) h
  refine ⟨hmain.1, hmain.2.trans ?_⟩
  simp only [h00, ENNReal.toReal_prod]
  exact Real.log_prod fun k _ => ENNReal.toReal_ne_zero.2 ⟨h0 k, htop k⟩

/-- **Theorem 2.9 for independent copies (Panchenko, Eq. (2.60)).** Let every label of the cascade
be a family of independent labels, one for each `k` in a finite set, and let the functions `X k l`
satisfy the recursion of Theorem 2.9 for every `k`. Then
`E log ∑ α, v α exp (∑ k, X k r(labels `k` of α)) = ∑ k, X k 0`. For `N` copies of the same label
and the same function, the right side is `N X 0`. -/
theorem integral_log_tsum_cascade_exp_sum (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {X : (k : K) → (l : ℕ) → (Fin l → T k) → ℝ}
    (hXr : ∀ k, Measurable (X k r))
    (hXs : ∀ k, Integrable (fun θ => Real.exp (ζ (r - 1) * X k r θ))
      (Measure.pi fun i : Fin r => τ i k))
    (hX : ∀ k, ∀ l < r, ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i k,
      X k l θ = (ζ l)⁻¹ * Real.log (∫ ξ, Real.exp (ζ l * X k (l + 1) (Fin.snoc θ ξ)) ∂τ l k))
    (h : HasLaw (fun ω => (u ω, η ω)) (cascadeLaw(ζ).prod labelLaw(fun p => Measure.pi (τ p))) P) :
    Integrable (fun ω => Real.log (∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) /
      (∑' β : Fin r → ℕ, ∏ i, leafLabel (u ω) β i) *
        ENNReal.ofReal (Real.exp (∑ k, X k r fun i => leafLabel (η ω) α i k))).toReal) P ∧
    ∫ ω, Real.log (∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) /
      (∑' β : Fin r → ℕ, ∏ i, leafLabel (u ω) β i) *
        ENNReal.ofReal (Real.exp (∑ k, X k r fun i => leafLabel (η ω) α i k))).toReal ∂P =
      ∑ k, X k 0 Fin.elim0 := by
  have hmain := integral_log_tsum_cascade_prod hζ0 hζ1 hmono
    (Y := fun k l θ => ENNReal.ofReal (Real.exp (X k l θ))) (fun k => by fun_prop)
    (fun k l hl => by
      filter_upwards [(ae_integrable_exp_parisi_recursion hζ0 (fun p hp => hmono.monotoneOn hp
        (Nat.sub_lt (by lia) one_pos : r - 1 < r) (by lia)) (hXr k).aemeasurable (hXs k) (hX k)).1
        l hl, hX k l hl] with θ h1 h2
      exact ofReal_exp_eq_lintegral_rpow h1 h2)
    (fun k => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne') (fun k => ENNReal.ofReal_ne_top) h
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le] using hmain

end Independent
end SpinGlasses

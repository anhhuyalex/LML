/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.Moments
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Concentration

/-!
# The prior of a deep linear network is a Gaussian scale mixture

For a bias-free deep linear network with i.i.d. Gaussian weights and any fixed input `x`, the
output has the law of a standard Gaussian vector multiplied by an independent random scale: the
square root of `C_W^d ‖x‖²/dIn` times one normalized chi-squared variable per hidden layer. This
holds at every finite depth and every finite widths, with no positivity assumption on the widths.

## Main results

* `deepLinearOutputLaw_eq_map_scaleMixture`: the representation, as an identity of measures.
* `integral_sumSq_rpow_deepLinearOutputLaw`: moments of every real order (thesis (2.17)).
* `tendsto_deepLinearOutputProbabilityMeasure_of_tendsto_sum_inv_hiddenWidths`: the output law
  is asymptotically Gaussian as soon as the sum of the inverse hidden widths vanishes; the depth,
  the input dimension, the input and the weight variance may all vary.

## References

* J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*,
  PhD thesis, Harvard University, 2024, Chapter 2, which derives the prior through its
  characteristic function and Meijer `G`-functions. The representation here is not stated there.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter
open scoped ENNReal NNReal Topology

namespace NeuralNetwork.DeepLinear

local notation "γ[" ι "]" => Measure.pi fun _ : ι => gaussianReal 0 1

/-- The normalized energy is homogeneous of degree two. -/
lemma normalizedEnergy_const_mul {ι : Type*} [Fintype ι] (c : ℝ) (g : ι → ℝ) :
    normalizedEnergy (fun i => c * g i) = c ^ 2 * normalizedEnergy g := by
  simp only [normalizedEnergy_def, mul_pow, ← Finset.mul_sum]
  ring

/-- Integrating against one layer is integrating a rescaled standard Gaussian vector. -/
lemma lintegral_oneLayerOutputLaw {ι κ : Type*} [Fintype ι] [Fintype κ] (Cw : ℝ≥0) (x : ι → ℝ)
    {F : (κ → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂oneLayerOutputLaw (κ := κ) Cw x =
      ∫⁻ g, F (fun i => √(Cw * normalizedEnergy x) * g i) ∂γ[κ] := by
  rw [oneLayerOutputLaw_eq_pi_gaussianReal, pi_gaussianReal_zero_eq_map_smul,
    lintegral_map hF (by fun_prop)]
  rfl

/-- Integrating over one block of Gaussians per entry of `k :: L` is integrating the first block
and then the remaining ones. -/
lemma lintegral_pi_pi_cons (k : ℕ) (L : List ℕ)
    {F : ((ℓ : Fin (k :: L).length) → Fin ((k :: L).get ℓ) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, F h ∂(Measure.pi fun ℓ : Fin (k :: L).length => γ[Fin ((k :: L).get ℓ)]) =
      ∫⁻ g, ∫⁻ h, F (Fin.cons (α := fun ℓ => Fin ((k :: L).get ℓ) → ℝ) g h)
        ∂(Measure.pi fun ℓ : Fin L.length => γ[Fin (L.get ℓ)]) ∂γ[Fin k] := by
  have e := (measurePreserving_piFinSuccAbove (n := L.length)
    (fun ℓ : Fin (L.length + 1) => γ[Fin ((k :: L).get ℓ)]) 0).symm
  refine (e.lintegral_comp hF).symm.trans ?_
  refine (lintegral_prod _ (by fun_prop)).trans ?_
  refine lintegral_congr fun g => lintegral_congr fun h => congrArg F ?_
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
  rfl

/-- The scale-mixture representation, tested against a nonnegative function. -/
lemma lintegral_deepLinearOutputLaw {dIn dOut : ℕ} (S : MLPShape dIn dOut) (Cw : ℝ≥0)
    (x : Fin dIn → ℝ) {F : (Fin dOut → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂S.deepLinearOutputLaw Cw x =
      ∫⁻ h, ∫⁻ g, F (fun i => √((Cw : ℝ) ^ (S.hiddenWidths.length + 1) * normalizedEnergy x
          * ∏ ℓ, normalizedEnergy (h ℓ)) * g i) ∂γ[Fin dOut]
        ∂(Measure.pi fun ℓ : Fin S.hiddenWidths.length => γ[Fin (S.hiddenWidths.get ℓ)]) := by
  induction S with
  | output =>
    rename_i m n
    have h0 : (MLPShape.output : MLPShape m n).hiddenWidths = [] := by
      simp [MLPShape.hiddenWidths, MLPShape.widths]
    have h1 : (MLPShape.output : MLPShape m n).deepLinearOutputLaw Cw x =
        oneLayerOutputLaw Cw x := rfl
    rw [h1, h0, lintegral_oneLayerOutputLaw Cw x hF]
    simp
  | @hidden m n k tail ih =>
    have hm : Measurable fun y => ∫⁻ z, F z ∂tail.deepLinearOutputLaw Cw y :=
      (Measure.measurable_lintegral hF).comp (measurable_deepLinearOutputLaw_kernel tail Cw)
    rw [deepLinearOutputLaw_hidden_eq_bind, Measure.lintegral_bind
      (measurable_deepLinearOutputLaw_kernel tail Cw).aemeasurable hF.aemeasurable,
      lintegral_oneLayerOutputLaw Cw x hm]
    simp_rw [ih _ hF]
    rw [hidden_hiddenWidths_cons, lintegral_pi_pi_cons k tail.hiddenWidths (by fun_prop)]
    refine lintegral_congr fun g => lintegral_congr fun h => lintegral_congr fun z =>
      congrArg F (funext fun i => ?_)
    have hq : (0 : ℝ) ≤ Cw * normalizedEnergy x :=
      mul_nonneg Cw.coe_nonneg (normalizedEnergy_nonneg x)
    erw [Fin.prod_univ_succ]
    simp only [List.length_cons, normalizedEnergy_const_mul, Real.sq_sqrt hq]
    change √((Cw : ℝ) ^ (tail.hiddenWidths.length + 1) * (Cw * normalizedEnergy x
          * normalizedEnergy g) * ∏ ℓ, normalizedEnergy (h ℓ)) * z i =
      √((Cw : ℝ) ^ (tail.hiddenWidths.length + 1 + 1) * normalizedEnergy x
          * (normalizedEnergy g * ∏ ℓ, normalizedEnergy (h ℓ))) * z i
    congr 2
    ring

/-- **The prior of a deep linear network is a Gaussian scale mixture.** -/
theorem deepLinearOutputLaw_eq_map_scaleMixture {dIn dOut : ℕ} (S : MLPShape dIn dOut)
    (Cw : ℝ≥0) (x : Fin dIn → ℝ) :
    S.deepLinearOutputLaw Cw x =
      ((Measure.pi fun ℓ : Fin S.hiddenWidths.length => γ[Fin (S.hiddenWidths.get ℓ)]).prod
        γ[Fin dOut]).map fun p i =>
          √((Cw : ℝ) ^ (S.hiddenWidths.length + 1) * normalizedEnergy x
            * ∏ ℓ, normalizedEnergy (p.1 ℓ)) * p.2 i := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_deepLinearOutputLaw S Cw x hF, lintegral_map hF (by fun_prop),
    lintegral_prod _ (by fun_prop)]

/-- Moments of the random factor of the output variance. -/
lemma integral_prod_normalizedEnergy_pow (L : List ℕ) (hL : ∀ n ∈ L, 0 < n) (m : ℕ) :
    ∫ h, (∏ ℓ, normalizedEnergy (h ℓ)) ^ m
        ∂(Measure.pi fun ℓ : Fin L.length => γ[Fin (L.get ℓ)]) =
      ∏ ℓ : Fin L.length, widthMomentFactor m (L.get ℓ) := by
  simp_rw [← Finset.prod_pow]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (fun (ℓ : Fin L.length) (g : Fin (L.get ℓ) → ℝ) => normalizedEnergy g ^ m)]
  refine Finset.prod_congr rfl fun ℓ _ => ?_
  rw [integral_normalizedEnergy_pow_stdGaussian, Fintype.card_fin]
  simpa using hL _ (List.get_mem L ℓ)

/-- The powers of the random factor of the output variance are integrable. -/
lemma integrable_prod_normalizedEnergy_pow (L : List ℕ) (hL : ∀ n ∈ L, 0 < n) (m : ℕ) :
    Integrable (fun h => (∏ ℓ, normalizedEnergy (h ℓ)) ^ m)
      (Measure.pi fun ℓ : Fin L.length => γ[Fin (L.get ℓ)]) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_prod_normalizedEnergy_pow L hL]
  refine (Finset.prod_pos fun ℓ _ => ?_).ne'
  exact Finset.prod_pos fun s _ => by positivity

/-- The second moment of the random factor tends to one when the inverse widths are summably
small. -/
lemma tendsto_prod_widthMomentFactor_two {α : Type*} {l : Filter α} (L : α → List ℕ)
    (hL : Tendsto (fun a => ((L a).map fun n : ℕ => (n : ℝ)⁻¹).sum) l (𝓝 0)) :
    Tendsto (fun a => ∏ ℓ : Fin (L a).length, widthMomentFactor 2 ((L a).get ℓ)) l (𝓝 1) := by
  have hsum : ∀ a, ∑ ℓ : Fin (L a).length, 2 * (((L a).get ℓ : ℕ) : ℝ)⁻¹ =
      2 * ((L a).map fun n : ℕ => (n : ℝ)⁻¹).sum := fun a => by
    rw [← Finset.mul_sum, ← Fin.sum_univ_fun_getElem]
    rfl
  have hup : Tendsto (fun a => Real.exp (2 * ((L a).map fun n : ℕ => (n : ℝ)⁻¹).sum)) l (𝓝 1) := by
    simpa using (hL.const_mul 2).rexp
  simp_rw [widthMomentFactor_two, div_eq_mul_inv]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun a => ?_) fun a => ?_
  · exact Finset.one_le_prod₀ fun ℓ _ => le_add_of_nonneg_right (by positivity)
  · rw [← hsum, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun ℓ _ => by positivity) fun ℓ _ => ?_
    rw [add_comm]
    exact Real.add_one_le_exp _

/-- The mean squared error of the output variance, in terms of the second moment. -/
lemma integral_sq_mul_prod_normalizedEnergy_sub (L : List ℕ) (hL : ∀ n ∈ L, 0 < n) (c v : ℝ) :
    ∫ h, (c * ∏ ℓ, normalizedEnergy (h ℓ) - v) ^ 2
        ∂(Measure.pi fun ℓ : Fin L.length => γ[Fin (L.get ℓ)]) =
      c ^ 2 * (∏ ℓ : Fin L.length, widthMomentFactor 2 (L.get ℓ)) - 2 * c * v + v ^ 2 := by
  have h1 := integrable_prod_normalizedEnergy_pow L hL 1
  have h2 := integrable_prod_normalizedEnergy_pow L hL 2
  have e1 := integral_prod_normalizedEnergy_pow L hL 1
  simp only [pow_one] at h1 e1
  have hw : ∀ n : ℕ, widthMomentFactor 1 n = 1 := fun n => by simp [widthMomentFactor_def]
  simp only [hw, Finset.prod_const_one] at e1
  have hexp : ∀ P : ℝ, (c * P - v) ^ 2 = c ^ 2 * P ^ 2 - 2 * c * v * P + v ^ 2 := fun P => by
    ring
  simp_rw [hexp]
  have h3 := (h2.const_mul (c ^ 2)).sub' (h1.const_mul (2 * c * v))
  rw [integral_add h3 (integrable_const _),
    integral_sub (h2.const_mul (c ^ 2)) (h1.const_mul (2 * c * v)), integral_const_mul,
    integral_const_mul, integral_prod_normalizedEnergy_pow L hL 2, e1]
  simp

/-- The output variance concentrates: its law tends to the Dirac mass at the limit `v` of the
deterministic factor. -/
lemma tendsto_dirac_mul_prod_normalizedEnergy {α : Type*} {l : Filter α} (L : α → List ℕ)
    (c : α → ℝ) {v : ℝ} (hpos : ∀ᶠ a in l, ∀ n ∈ L a, 0 < n)
    (hL : Tendsto (fun a => ((L a).map fun n : ℕ => (n : ℝ)⁻¹).sum) l (𝓝 0))
    (hc : Tendsto c l (𝓝 v)) (ρ : α → ProbabilityMeasure ℝ)
    (hρ : ∀ a, (ρ a : Measure ℝ) =
      (Measure.pi fun ℓ : Fin (L a).length => γ[Fin ((L a).get ℓ)]).map
        fun h => c a * ∏ ℓ, normalizedEnergy (h ℓ)) :
    Tendsto ρ l (𝓝 ⟨Measure.dirac v, inferInstance⟩) := by
  have hV : ∀ a, Measurable fun h : (ℓ : Fin (L a).length) → Fin ((L a).get ℓ) → ℝ =>
      c a * ∏ ℓ, normalizedEnergy (h ℓ) := fun a => by fun_prop
  refine ProbabilityMeasure.tendsto_dirac_of_eventually_integral_dist_sq_tendsto_zero ?_ ?_
  · filter_upwards [hpos] with a ha
    rw [hρ]
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
    refine (integrable_map_measure (by fun_prop) (hV a).aemeasurable).2 ?_
    simp only [Function.comp_def, Real.dist_eq, sq_abs]
    refine MemLp.integrable_sq (MemLp.sub ?_ (memLp_const _))
    refine (memLp_two_iff_integrable_sq (hV a).aestronglyMeasurable).2 ?_
    simp only [mul_pow]
    exact (integrable_prod_normalizedEnergy_pow _ ha 2).const_mul _
  · have hlim : Tendsto (fun a => c a ^ 2 * (∏ ℓ : Fin (L a).length,
        widthMomentFactor 2 ((L a).get ℓ)) - 2 * c a * v + v ^ 2) l (𝓝 0) := by
      have := (((hc.pow 2).mul (tendsto_prod_widthMomentFactor_two _ hL)).sub
        ((hc.const_mul 2).mul_const v)).add_const (v ^ 2)
      convert this using 2
      ring
    refine hlim.congr' ?_
    filter_upwards [hpos] with a ha
    rw [hρ, integral_map (hV a).aemeasurable (by fun_prop)]
    simp only [Real.dist_eq, sq_abs]
    exact (integral_sq_mul_prod_normalizedEnergy_sub _ ha _ _).symm

/-- **Gaussian limit of deep linear networks.** If the sum of the inverse hidden widths tends to
zero and `C_W^d ‖x‖² / dIn` tends to `v`, then the output law tends weakly to that of independent
`N(0, v)` coordinates. The depth `d` may grow with the widths. -/
theorem tendsto_deepLinearOutputProbabilityMeasure_of_tendsto_sum_inv_hiddenWidths
    {α : Type*} {l : Filter α} {dOut : ℕ} {dIn : α → ℕ} (S : ∀ a, MLPShape (dIn a) dOut)
    (Cw : α → ℝ≥0) (x : ∀ a, Fin (dIn a) → ℝ) {v : ℝ≥0}
    (hpos : ∀ᶠ a in l, ∀ n ∈ (S a).hiddenWidths, 0 < n)
    (hS : Tendsto (fun a => ((S a).hiddenWidths.map fun n : ℕ => (n : ℝ)⁻¹).sum) l (𝓝 0))
    (hv : Tendsto (fun a => (Cw a : ℝ) ^ ((S a).hiddenWidths.length + 1) * normalizedEnergy (x a))
      l (𝓝 v)) :
    Tendsto (fun a => (S a).deepLinearOutputProbabilityMeasure (Cw a) (x a)) l
      (𝓝 ⟨Measure.pi fun _ : Fin dOut => gaussianReal 0 v, inferInstance⟩) := by
  set c := fun a => (Cw a : ℝ) ^ ((S a).hiddenWidths.length + 1) * normalizedEnergy (x a)
  set Γ := fun a => Measure.pi fun ℓ : Fin (S a).hiddenWidths.length =>
    γ[Fin ((S a).hiddenWidths.get ℓ)]
  set V := fun a (h : (ℓ : Fin (S a).hiddenWidths.length) → Fin ((S a).hiddenWidths.get ℓ) → ℝ) =>
    c a * ∏ ℓ, normalizedEnergy (h ℓ)
  have hV : ∀ a, Measurable (V a) := fun a => by fun_prop
  let ρ : α → ProbabilityMeasure ℝ := fun a =>
    ⟨(Γ a).map (V a), (Measure.isProbabilityMeasure_map_iff (hV a).aemeasurable).mpr
      inferInstance⟩
  have hρ : Tendsto ρ l (𝓝 ⟨Measure.dirac (v : ℝ), inferInstance⟩) :=
    tendsto_dirac_mul_prod_normalizedEnergy _ c hpos hS hv ρ fun _ => rfl
  let Φ : ℝ × (Fin dOut → ℝ) → Fin dOut → ℝ := fun p i => √p.1 * p.2 i
  have hΦ : Continuous Φ := by fun_prop
  let G : ProbabilityMeasure (Fin dOut → ℝ) := ⟨γ[Fin dOut], inferInstance⟩
  have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    ((Continuous.tendsto ProbabilityMeasure.continuous_prod (_, G)).comp
      (hρ.prodMk_nhds tendsto_const_nhds)) hΦ
  convert hlim using 2 with a
  · refine Subtype.ext ?_
    change (S a).deepLinearOutputLaw (Cw a) (x a) = (((Γ a).map (V a)).prod γ[Fin dOut]).map Φ
    have h := Measure.map_prod_map (Γ a) γ[Fin dOut] (hV a) measurable_id
    rw [Measure.map_id] at h
    rw [h, Measure.map_map hΦ.measurable (by fun_prop),
      deepLinearOutputLaw_eq_map_scaleMixture]
    rfl
  · refine congrArg _ (Subtype.ext ?_)
    change (Measure.pi fun _ : Fin dOut => gaussianReal 0 v) =
      ((Measure.dirac (v : ℝ)).prod γ[Fin dOut]).map Φ
    rw [Measure.dirac_prod, Measure.map_map hΦ.measurable (by fun_prop),
      pi_gaussianReal_zero_eq_map_smul]
    rfl

/-- **Moments of every real order of the deep linear prior.** For `a` larger than minus the output
dimension and minus every hidden width, `E ‖y‖^a` factorizes into one Gamma ratio per layer. -/
theorem integral_sumSq_rpow_deepLinearOutputLaw {dIn dOut : ℕ} (S : MLPShape dIn dOut) (Cw : ℝ≥0)
    (x : Fin dIn → ℝ) {a : ℝ} (hOut : 0 < dOut) (ha : -(dOut : ℝ) < a)
    (hw : ∀ n ∈ S.hiddenWidths, 0 < n ∧ -(n : ℝ) < a) :
    ∫ y, (∑ i, y i ^ 2) ^ (a / 2) ∂S.deepLinearOutputLaw Cw x =
      ((Cw : ℝ) ^ (S.hiddenWidths.length + 1) * normalizedEnergy x) ^ (a / 2) *
        (∏ ℓ : Fin S.hiddenWidths.length, (((S.hiddenWidths.get ℓ : ℕ) : ℝ) ^ (a / 2))⁻¹ *
          (2 ^ (a / 2) * Real.Gamma (((S.hiddenWidths.get ℓ : ℕ) + a) / 2) /
            Real.Gamma ((S.hiddenWidths.get ℓ : ℕ) / 2))) *
        (2 ^ (a / 2) * Real.Gamma ((dOut + a) / 2) / Real.Gamma (dOut / 2)) := by
  set c := (Cw : ℝ) ^ (S.hiddenWidths.length + 1) * normalizedEnergy x with hc
  have hc0 : 0 ≤ c := mul_nonneg (by positivity) (normalizedEnergy_nonneg x)
  have hpt : ∀ (h : (ℓ : Fin S.hiddenWidths.length) → Fin (S.hiddenWidths.get ℓ) → ℝ)
      (g : Fin dOut → ℝ),
      (∑ i, (√(c * ∏ ℓ, normalizedEnergy (h ℓ)) * g i) ^ 2) ^ (a / 2) =
        (c ^ (a / 2) * ∏ ℓ, normalizedEnergy (h ℓ) ^ (a / 2)) * (∑ i, g i ^ 2) ^ (a / 2) := by
    intro h g
    have hP : 0 ≤ ∏ ℓ, normalizedEnergy (h ℓ) :=
      Finset.prod_nonneg fun ℓ _ => normalizedEnergy_nonneg _
    simp_rw [mul_pow, Real.sq_sqrt (mul_nonneg hc0 hP), ← Finset.mul_sum]
    rw [Real.mul_rpow (mul_nonneg hc0 hP) (by positivity), Real.mul_rpow hc0 hP,
      Real.finsetProd_rpow _ _ fun ℓ _ => normalizedEnergy_nonneg _]
  have hfac : ∀ ℓ : Fin S.hiddenWidths.length,
      ∫ g, normalizedEnergy g ^ (a / 2) ∂γ[Fin (S.hiddenWidths.get ℓ)] =
        (((S.hiddenWidths.get ℓ : ℕ) : ℝ) ^ (a / 2))⁻¹ *
          (2 ^ (a / 2) * Real.Gamma (((S.hiddenWidths.get ℓ : ℕ) + a) / 2) /
            Real.Gamma ((S.hiddenWidths.get ℓ : ℕ) / 2)) := fun ℓ => by
    obtain ⟨hpos, hlt⟩ := hw _ (List.get_mem _ ℓ)
    have : Nonempty (Fin (S.hiddenWidths.get ℓ)) := Fin.pos_iff_nonempty.1 hpos
    simp_rw [normalizedEnergy_def, Fintype.card_fin]
    have h0 : ∀ g : Fin (S.hiddenWidths.get ℓ) → ℝ, 0 ≤ ∑ i, g i ^ 2 := fun g => by positivity
    simp_rw [Real.mul_rpow (inv_nonneg.2 (Nat.cast_nonneg _)) (h0 _),
      Real.inv_rpow (Nat.cast_nonneg _)]
    rw [integral_const_mul, integral_sumSq_rpow_pi_gaussianReal (by simpa using hlt),
      Fintype.card_fin]
  have : Nonempty (Fin dOut) := Fin.pos_iff_nonempty.1 hOut
  rw [deepLinearOutputLaw_eq_map_scaleMixture,
    integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))]
  simp_rw [← hc, hpt]
  refine (integral_prod_mul
    (fun h : (ℓ : Fin S.hiddenWidths.length) → Fin (S.hiddenWidths.get ℓ) → ℝ =>
      c ^ (a / 2) * ∏ ℓ, normalizedEnergy (h ℓ) ^ (a / 2))
    (fun g : Fin dOut → ℝ => (∑ i, g i ^ 2) ^ (a / 2))).trans ?_
  rw [integral_const_mul,
    integral_fintype_prod_eq_prod (𝕜 := ℝ)
      (fun (ℓ : Fin S.hiddenWidths.length) (g : Fin (S.hiddenWidths.get ℓ) → ℝ) =>
        normalizedEnergy g ^ (a / 2)),
    integral_sumSq_rpow_pi_gaussianReal (by simpa using ha), Fintype.card_fin]
  simp_rw [hfac]

end NeuralNetwork.DeepLinear

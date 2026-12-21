/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.Order.BigOperators.MonomialBound
public import LeanMachineLearning.ForMathlib.Probability.Independence.IntegralTsumMul
public import LeanMachineLearning.ForMathlib.Topology.Algebra.InfiniteSum.PiProd
public import LeanMachineLearning.ForMathlib.Topology.Algebra.InfiniteSum.PiProdENNReal
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib

/-!
# Averages of a function of replicas under a random measure on a countable set

Let `V a`, `a ∈ A`, be the random masses of the points of a countable set `A`. The average of a
function of finitely many points `τ k`, `k ∈ K`, which are chosen independently with these masses
(the *replicas*), is the series `∑ τ : K → A, (∏ k, V (τ k)) * Φ τ`. If the total mass is at most
one, the average of a bounded function is bounded by the same constant
(`ProbabilityTheory.abs_tsum_prod_mul_le_of_tsum_enorm_le_one`). This file has two more facts on
such series.

* The order of the points does not matter. If a random permutation `π` of `A` preserves a function
  `κ a b` of two points, and the masses and marks `(V (π a), y (π a))` have the law of
  `(V' a, y' a)`, then the averages of a function of the values `κ (τ k) (τ l)` and of the marks of
  the replicas have the same law (`ProbabilityTheory.identDistrib_tsum_prod_mul_of_perm`).
* If random weights `p i` with total mass at most one are independent of the random variables `X i`,
  then `∑ i, p i * X i` converges absolutely and is integrable as soon as the first moments of the
  `X i` are bounded (`ProbabilityTheory.lintegral_tsum_enorm_mul_le_of_indepFun`), and its mean is
  zero if all `X i` have mean zero (`ProbabilityTheory.integral_tsum_mul_eq_zero_of_indepFun`).

Together they give the expectations of the replica averages for the permuted family
(`ProbabilityTheory.integral_tsum_prod_mul_of_perm`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-- Weights in `[0, ∞]`, divided by their sum, have total mass at most one. The sum of the weights
can be zero or infinite. -/
theorem tsum_enorm_toReal_div_tsum_le_one {A : Type*} (w : A → ℝ≥0∞) :
    ∑' a, ‖(w a / ∑' b, w b).toReal‖ₑ ≤ 1 :=
  calc ∑' a, ‖(w a / ∑' b, w b).toReal‖ₑ
      ≤ ∑' a, w a / ∑' b, w b := tsum_le_tsum fun a => by
        rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_toReal_le
    _ = (∑' a, w a) / ∑' b, w b := by simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
    _ ≤ 1 := ENNReal.div_self_le_one

/-- **Replica averages of a bounded function are bounded,** if the total mass of the weights is at
most one (`norm_tsum_prod_pi_smul_le`, with the total mass in `[0, ∞]`). -/
theorem abs_tsum_prod_mul_le_of_tsum_enorm_le_one {A K : Type*} [Fintype K] {w : A → ℝ}
    (hw : ∑' a, ‖w a‖ₑ ≤ 1) {Φ : (K → A) → ℝ} {C : ℝ} (hC : 0 ≤ C) (hΦ : ∀ τ, |Φ τ| ≤ C) :
    |∑' τ : K → A, (∏ k, w (τ k)) * Φ τ| ≤ C := by
  have hs : Summable fun a => ‖w a‖ :=
    tsum_eNorm_ne_top_iff_summable_norm.1 (hw.trans_lt ENNReal.one_lt_top).ne
  refine norm_tsum_prod_pi_smul_le hs ?_ hC fun τ => (Real.norm_eq_abs _).trans_le (hΦ τ)
  rw [← ENNReal.ofReal_le_one, ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hs]
  simpa only [ofReal_norm] using hw

/-- Replica averages of bounded measurable functions, with normalized random weights, are
integrable. -/
theorem integrable_tsum_prod_div_tsum_mul {Z A K : Type*} [MeasurableSpace Z] [Countable A]
    [Fintype K] {Q : Measure Z} [IsFiniteMeasure Q] {w : A → Z → ℝ≥0∞} (hw : ∀ a, Measurable (w a))
    {Φ : (K → A) → Z → ℝ} (hΦm : ∀ τ, Measurable (Φ τ)) {C : ℝ} (hC : 0 ≤ C)
    (hΦ : ∀ τ z, |Φ τ z| ≤ C) :
    Integrable (fun z => ∑' τ : K → A, (∏ k, (w (τ k) z / ∑' b, w b z).toReal) * Φ τ z) Q :=
  .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) C (.of_forall fun z =>
    abs_tsum_prod_mul_le_of_tsum_enorm_le_one (tsum_enorm_toReal_div_tsum_le_one fun a => w a z) hC
      fun τ => hΦ τ z)

/-- **Mixed moments of variables with the same law.** If the variables `X a` have the same law, with
a finite moment of the order `∑ k, e k`, then the mixed moments `E ∏ k, |X (τ k)| ^ e k` are
bounded, uniformly in the choice of the variables. -/
theorem exists_lintegral_prod_pow_enorm_le {Ω A K : Type*} [MeasurableSpace Ω] [Fintype K]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : A → Ω → ℝ} {μ : Measure ℝ}
    (hX : ∀ a, HasLaw (X a) μ P) (e : K → ℕ) (hμ : ∫⁻ x, ‖x‖ₑ ^ (∑ k, e k) ∂μ ≠ ∞) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ τ : K → A, ∫⁻ ω, ∏ k, ‖X (τ k) ω‖ₑ ^ e k ∂P ≤ C := by
  refine ⟨1 + Fintype.card K * ∫⁻ x, ‖x‖ₑ ^ (∑ k, e k) ∂μ, by finiteness, fun τ => ?_⟩
  refine (lintegral_mono fun ω => Finset.prod_pow_le_one_add_sum_pow _ e
    fun _ _ => zero_le).trans_eq ?_
  rw [lintegral_add_left measurable_const, lintegral_finsetSum' _ fun k _ =>
      (hX (τ k)).aemeasurable.eNorm.pow_const _,
    Finset.sum_congr rfl fun k _ => (hX (τ k)).lintegral_comp
      (f := fun x => ‖x‖ₑ ^ ∑ k, e k) (by fun_prop)]
  simp

section Permutation

variable {Ω Ω' A K L C : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace L]
  [Countable A] [Fintype K] {P : Measure Ω} {P' : Measure Ω'} {κ : A → A → C}
  {π : Ω → Equiv.Perm A} {V : Ω → A → ℝ} {y : Ω → A → L} {V' : Ω' → A → ℝ} {y' : Ω' → A → L}
  {H : (K → K → C) → (K → L) → ℝ}

/-- **Replica averages do not depend on the order of the points.** The average of the function `H`
of the values `κ (τ k) (τ l)` and of the marks of the replicas has the same law for two random
families of masses and marks, if they have the same law after a random permutation of the points
that preserves `κ`. The same holds for the series of the absolute values. -/
theorem identDistrib_tsum_prod_mul_of_perm (hπ : ∀ ω a b, κ (π ω a) (π ω b) = κ a b)
    (h : IdentDistrib (fun ω a => (V ω (π ω a), y ω (π ω a))) (fun ω a => (V' ω a, y' ω a)) P P')
    (hH : ∀ Q, Measurable (H Q)) :
    IdentDistrib
      (fun ω => ∑' τ : K → A, (∏ k, V ω (τ k)) * H (fun k l => κ (τ k) (τ l)) fun k => y ω (τ k))
      (fun ω => ∑' τ : K → A, (∏ k, V' ω (τ k)) * H (fun k l => κ (τ k) (τ l)) fun k => y' ω (τ k))
      P P' ∧
    IdentDistrib
      (fun ω => ∑' τ : K → A, ‖(∏ k, V ω (τ k)) * H (fun k l => κ (τ k) (τ l)) fun k => y ω (τ k)‖ₑ)
      (fun ω => ∑' τ : K → A,
        ‖(∏ k, V' ω (τ k)) * H (fun k l => κ (τ k) (τ l)) fun k => y' ω (τ k)‖ₑ) P P' := by
  have hterm (τ : K → A) : Measurable fun x : A → ℝ × L =>
      (∏ k, (x (τ k)).1) * H (fun k l => κ (τ k) (τ l)) fun k => (x (τ k)).2 := by fun_prop
  constructor
  · convert h.comp (u := fun x : A → ℝ × L => ∑' τ : K → A,
      (∏ k, (x (τ k)).1) * H (fun k l => κ (τ k) (τ l)) fun k => (x (τ k)).2)
      (Measurable.tsum hterm) using 1
    · funext ω
      rw [← (Equiv.arrowCongr (Equiv.refl K) (π ω)).tsum_eq]
      exact tsum_congr fun τ => by simp [Equiv.arrowCongr, hπ ω]
    · rfl
  · convert h.comp (u := fun x : A → ℝ × L => ∑' τ : K → A,
      ‖(∏ k, (x (τ k)).1) * H (fun k l => κ (τ k) (τ l)) fun k => (x (τ k)).2‖ₑ)
      (Measurable.tsum fun τ => (hterm τ).eNorm) using 1
    · funext ω
      rw [← (Equiv.arrowCongr (Equiv.refl K) (π ω)).tsum_eq]
      exact tsum_congr fun τ => by simp [Equiv.arrowCongr, hπ ω]
    · rfl

end Permutation

section Independence

variable {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {P : Measure Ω} [IsProbabilityMeasure P]
  {p X : Ω → ι → ℝ} (hp : AEMeasurable p P) (hX : AEMeasurable X P) (hind : IndepFun p X P)
  (hp1 : ∀ᵐ ω ∂P, ∑' i, ‖p ω i‖ₑ ≤ 1)

include hp hX hind hp1

/-- **A series with independent random weights of total mass at most one.** If the first moments of
the variables `X i` are at most `C`, then `E ∑ i, |p i * X i| ≤ C`. -/
theorem lintegral_tsum_enorm_mul_le_of_indepFun {C : ℝ≥0∞} (hC : ∀ i, ∫⁻ ω, ‖X ω i‖ₑ ∂P ≤ C) :
    ∫⁻ ω, ∑' i, ‖p ω i * X ω i‖ₑ ∂P ≤ C := by
  have hpi (i : ι) : AEMeasurable (fun ω => ‖p ω i‖ₑ) P :=
    ((measurable_pi_apply i).comp_aemeasurable hp).eNorm
  have hXi (i : ι) : AEMeasurable (fun ω => ‖X ω i‖ₑ) P :=
    ((measurable_pi_apply i).comp_aemeasurable hX).eNorm
  have hm (i : ι) : AEMeasurable (fun ω => ‖p ω i‖ₑ * ‖X ω i‖ₑ) P := (hpi i).mul (hXi i)
  simp only [eNorm_mul]
  rw [lintegral_tsum hm]
  calc ∑' i, ∫⁻ ω, ‖p ω i‖ₑ * ‖X ω i‖ₑ ∂P
      ≤ ∑' i, (∫⁻ ω, ‖p ω i‖ₑ ∂P) * C := tsum_le_tsum fun i => by
        rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' (hpi i) (hXi i)
          (hind.comp (φ := fun x : ι → ℝ => ‖x i‖ₑ) (ψ := fun x : ι → ℝ => ‖x i‖ₑ)
            (by fun_prop) (by fun_prop))]
        exact mul_le_mul_right (hC i) _
    _ = (∫⁻ ω, ∑' i, ‖p ω i‖ₑ ∂P) * C := by rw [ENNReal.tsum_mul_right, lintegral_tsum hpi]
    _ ≤ 1 * C := mul_le_mul_left ((lintegral_mono_ae hp1).trans (by simp)) _
    _ = C := one_mul C

/-- A series with independent random weights of total mass at most one has mean zero, if its terms
have mean zero and bounded first moments. -/
theorem integral_tsum_mul_eq_zero_of_indepFun {C : ℝ≥0∞} (hCt : C ≠ ∞)
    (hC : ∀ i, ∫⁻ ω, ‖X ω i‖ₑ ∂P ≤ C) (h0 : ∀ i, ∫ ω, X ω i ∂P = 0) :
    ∫ ω, ∑' i, p ω i * X ω i ∂P = 0 := by
  have hpi (i : ι) := (measurable_pi_apply i).comp_aemeasurable hp
  have hXi (i : ι) := (measurable_pi_apply i).comp_aemeasurable hX
  have hm (i : ι) : AEMeasurable (fun ω => p ω i * X ω i) P := (hpi i).mul (hXi i)
  rw [integral_tsum (fun i => (hm i).aestronglyMeasurable)]
  · refine (tsum_congr fun i => ?_).trans tsum_zero
    have h := (hind.comp (φ := fun x => x i) (ψ := fun x => x i) (by fun_prop)
      (by fun_prop)).integral_fun_mul_eq_mul_integral (hpi i).aestronglyMeasurable
        (hXi i).aestronglyMeasurable
    exact h.trans (by rw [show ∫ ω, ((fun x : ι → ℝ => x i) ∘ X) ω ∂P = 0 from h0 i, mul_zero])
  · rw [← lintegral_tsum fun i => (hm i).eNorm]
    exact ((lintegral_tsum_enorm_mul_le_of_indepFun hp hX hind hp1 hC).trans_lt hCt.lt_top).ne

end Independence

section Permutation

variable {Ω Ω' A K L C : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace L]
  [Countable A] [Fintype K] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P']
  {κ : A → A → C} {π : Ω → Equiv.Perm A} {V : Ω → A → ℝ} {y : Ω → A → L} {V' : Ω' → A → ℝ}
  {y' : Ω' → A → L} {H : (K → K → C) → (K → L) → ℝ}

/-- **The expectation of a replica average does not depend on the order of the points.** In the
setting of `identDistrib_tsum_prod_mul_of_perm`, let the masses `V'` have total mass at most one and
be independent of the marks `y'`. If the first moments of the terms `H` are bounded for the marks
`y'`, then the replica average for the family `(V, y)` converges absolutely almost surely, is
integrable, and has the same expectation as the replica average for the family `(V', y')`. This
expectation is zero if all the terms have mean zero for the marks `y'`. -/
theorem integral_tsum_prod_mul_of_perm (hπ : ∀ ω a b, κ (π ω a) (π ω b) = κ a b)
    (h : IdentDistrib (fun ω a => (V ω (π ω a), y ω (π ω a))) (fun ω a => (V' ω a, y' ω a)) P P')
    (hH : ∀ Q, Measurable (H Q)) (hind : IndepFun V' y' P')
    (hV : ∀ᵐ ω ∂P', ∑' a, ‖V' ω a‖ₑ ≤ 1) {B : ℝ≥0∞} (hBt : B ≠ ∞)
    (hB : ∀ τ : K → A, ∫⁻ ω, ‖H (fun k l => κ (τ k) (τ l)) fun k => y' ω (τ k)‖ₑ ∂P' ≤ B) :
    (∀ᵐ ω ∂P, Summable fun τ : K → A =>
      (∏ k, V ω (τ k)) * H (fun k l => κ (τ k) (τ l)) fun k => y ω (τ k)) ∧
    Integrable (fun ω => ∑' τ : K → A,
      (∏ k, V ω (τ k)) * H (fun k l => κ (τ k) (τ l)) fun k => y ω (τ k)) P ∧
    ∫ ω, ∑' τ : K → A, (∏ k, V ω (τ k)) * H (fun k l => κ (τ k) (τ l)) (fun k => y ω (τ k)) ∂P =
      ∫ ω, ∑' τ : K → A,
        (∏ k, V' ω (τ k)) * H (fun k l => κ (τ k) (τ l)) (fun k => y' ω (τ k)) ∂P' ∧
    ((∀ τ : K → A, ∫ ω, H (fun k l => κ (τ k) (τ l)) (fun k => y' ω (τ k)) ∂P' = 0) →
      ∫ ω, ∑' τ : K → A,
        (∏ k, V ω (τ k)) * H (fun k l => κ (τ k) (τ l)) (fun k => y ω (τ k)) ∂P = 0) := by
  obtain ⟨h1, h2⟩ := identDistrib_tsum_prod_mul_of_perm hπ h hH
  have hVm : AEMeasurable V' P' := (by fun_prop :
    Measurable fun (x : A → ℝ × L) a => (x a).1).comp_aemeasurable h.aemeasurable_snd
  have hym : AEMeasurable y' P' := (by fun_prop :
    Measurable fun (x : A → ℝ × L) a => (x a).2).comp_aemeasurable h.aemeasurable_snd
  have hφ : Measurable fun (v : A → ℝ) (τ : K → A) => ∏ k, v (τ k) := by fun_prop
  have hψ : Measurable fun (z : A → L) (τ : K → A) =>
      H (fun k l => κ (τ k) (τ l)) fun k => z (τ k) := by fun_prop
  have hi := hind.comp hφ hψ
  have hle : ∀ᵐ ω ∂P', ∑' τ : K → A, ‖∏ k, V' ω (τ k)‖ₑ ≤ 1 := hV.mono fun ω hω => by
    have hs : Summable fun a => ‖V' ω a‖ :=
      (Summable.of_eNorm (f := V' ω) (hω.trans_lt ENNReal.one_lt_top).ne).norm
    simp only [← ofReal_norm] at hω
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hs, ENNReal.ofReal_le_one] at hω
    simp only [← ofReal_norm, norm_prod]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (summable_prod_pi fun _ => hs),
      tsum_prod_pi fun _ => hs, ENNReal.ofReal_le_one]
    exact Finset.prod_le_one₀ (fun _ _ => tsum_nonneg fun _ => norm_nonneg _) fun _ _ => hω
  have hfin := (lintegral_tsum_enorm_mul_le_of_indepFun (hφ.comp_aemeasurable hVm)
    (hψ.comp_aemeasurable hym) hi hle hB).trans_lt hBt.lt_top
  have hfin' := h2.lintegral_eq.trans_lt hfin
  refine ⟨(ae_lt_top' h2.aemeasurable_fst hfin'.ne).mono fun ω hω => .of_eNorm hω.ne,
    ⟨h1.aemeasurable_fst.aestronglyMeasurable, ?_⟩, h1.integral_eq,
    fun h0 => h1.integral_eq.trans ?_⟩
  · exact (lintegral_mono fun ω => eNorm_tsum_le_tsum_eNorm).trans_lt hfin'
  · exact integral_tsum_mul_eq_zero_of_indepFun (hφ.comp_aemeasurable hVm)
      (hψ.comp_aemeasurable hym) hi hle hBt hB h0

end Permutation

end ProbabilityTheory

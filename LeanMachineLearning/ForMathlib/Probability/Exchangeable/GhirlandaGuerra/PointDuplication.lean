/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IndicatorConst
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.PartitionWeights
import TauCeti.MeasureTheory.Measure.Tilted
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.Identities
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.ProductMeasure
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.DensityInvariance
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.RandomMeasure
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePiResample
import Mathlib.MeasureTheory.Covering.Besicovitch

/-!
# Duplication of a point of a sample

Let `σ` be an i.i.d. sample from a random measure, and suppose that its array satisfies the
Ghirlanda–Guerra identities.  If an event for the overlaps of `n` points has positive probability,
then with positive probability one of the points can be duplicated: there is a further point with
the same relation to the other `n - 1` points, whose overlap with the original point is not larger
than the overlaps of the original point with the others.

## Main declarations

* `ProbabilityTheory.GhirlandaGuerra.measure_mem_inter_le_exp_mul`: the effect of the density of
  Theorem 2.18 on the probability that the weight `G {y | K (σ k) y ∈ S}` is small.
* `ProbabilityTheory.GhirlandaGuerra.measure_duplicate_ne_zero`: Theorem 2.20.

## Proof

Let `W = G {y | K (σ k) y ∈ S}`, and let `O` be the set of the points that can replace `σ k` in the
event `D`.  If the theorem is false, then `G O ≤ W` almost surely on `D`.  Since `σ k` is a sample
from `G` that is independent of the other points, the event `D ∩ {W ≤ δ}` has probability at most
`δ`.  The density of Theorem 2.18 gives
`P(D, W ≤ p) ≤ exp (t γ) P(D, W ≤ exp (-t) p / (1 - p)) ≤ exp (-t (1 - γ)) p / (1 - p)`,
where `γ < 1` is the probability of `R 0 1 ∈ S`.  With `t → ∞` this shows `W = 1` almost surely on
`D`.  But `W < 1` almost surely by Lemma 2.7.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 2.5, Theorem 2.20.
-/

@[expose] public section

open MeasureTheory Function Finset Filter Topology
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω X E : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → Measure X} [∀ ω, IsProbabilityMeasure (G ω)]
  {K : X → X → E} {Λ : Measure (ℕ → ℕ → E)}

/-- The exponential integral of a multiple of an indicator. -/
theorem integral_exp_indicator_const {μ : Measure X} [IsProbabilityMeasure μ] {A : Set X}
    (hA : MeasurableSet A) (t : ℝ) :
    ∫ x, Real.exp (A.indicator (fun _ => t) x) ∂μ = 1 + (Real.exp t - 1) * μ.real A := by
  rw [integral_comp_indicator_const hA Real.exp, probReal_compl_eq_one_sub hA, Real.exp_zero,
    smul_eq_mul, smul_eq_mul]
  ring

/-- For the tilt `t 1_A` of a probability measure `μ`, `t ≥ 0`: if the tilted measure of `A` is at
most `p < 1`, then `μ A ≤ exp (-t) * p / (1 - p)`. -/
theorem measureReal_le_of_integral_tilted_indicator_le {μ : Measure X} [IsProbabilityMeasure μ]
    {A : Set X} (hA : MeasurableSet A) {t p : ℝ} (hp : p < 1)
    (h : ∫ x, A.indicator 1 x ∂μ.tilted (A.indicator fun _ => t) ≤ p) :
    μ.real A ≤ Real.exp (-t) * (p / (1 - p)) := by
  have h1 : ∀ x, (Real.exp (A.indicator (fun _ => t) x) /
      (1 + (Real.exp t - 1) * μ.real A)) • A.indicator (1 : X → ℝ) x =
        Real.exp t / (1 + (Real.exp t - 1) * μ.real A) * A.indicator 1 x := fun x => by
    by_cases hx : x ∈ A <;> simp [hx]
  have h2 : 0 < 1 + (Real.exp t - 1) * μ.real A := by
    have h3 := measureReal_le_one (μ := μ) (s := A)
    rcases (measureReal_nonneg (μ := μ) (s := A)).eq_or_lt with h4 | h4
    · simp [← h4]
    · linarith [mul_pos (Real.exp_pos t) h4]
  have hp0 : 0 ≤ p :=
    (integral_nonneg fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x).trans h
  rw [integral_tilted, integral_exp_indicator_const hA] at h
  simp only [h1] at h
  rw [integral_const_mul, integral_indicator_one hA, div_mul_eq_mul_div, div_le_iff₀ h2] at h
  rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos t), le_div_iff₀ (by linarith)]
  nlinarith [mul_nonneg hp0 (measureReal_nonneg (μ := μ) (s := A))]

/-- If no other replica has its overlap with replica `k` in `S`, then the density of Theorem 2.18
for the function `t 1_S` of the overlap with replica `k` is at most `exp (t γ)`, where `γ` is the
probability of `R 0 1 ∈ S`. -/
private theorem exp_sum_indicator_sub_mul_cgf_le {μ : Measure X} [IsProbabilityMeasure μ] {n : ℕ}
    (k : Fin n) {S : Set E} (hS : MeasurableSet S) {t : ℝ} (ht : 0 ≤ t) {f : Fin n → E → ℝ}
    (hfk : f k = S.indicator fun _ => t) (hf0 : ∀ j, j ≠ k → f j = 0) {σ : ℕ → X}
    (hσ : MeasurableSet {y | K (σ k) y ∈ S}) (hσk : ∀ l : Fin n, l ≠ k → K (σ k) (σ l) ∉ S) :
    Real.exp ((∑ l ∈ range n, ∑ j : Fin n, if (j : ℕ) = l then ∫ R, f j (R 0 1) ∂Λ else
      f j (K (σ j) (σ l))) - n * cgf (fun x => S.indicator (fun _ => t) (K (σ k) x)) μ 1) ≤
        Real.exp (t * Λ.real {R | R 0 1 ∈ S}) := by
  have hj : ∀ l ∈ range n, (∑ j : Fin n, if (j : ℕ) = l then ∫ R, f j (R 0 1) ∂Λ else
      f j (K (σ j) (σ l))) = if (k : ℕ) = l then t * Λ.real {R | R 0 1 ∈ S} else 0 :=
    fun l hl => by
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [hf0 j hj]) (by simp), hfk]
      split_ifs with hkl
      · have (R : ℕ → ℕ → E) : S.indicator (fun _ => t) (R 0 1) =
            t * {R : ℕ → ℕ → E | R 0 1 ∈ S}.indicator 1 R := by
          by_cases hR : R 0 1 ∈ S <;> simp [hR]
        simp only [this]
        rw [integral_const_mul]
        exact congrArg _ (integral_indicator_one
          ((show Measurable fun R : ℕ → ℕ → E => R 0 1 by fun_prop) hS))
      · exact Set.indicator_of_notMem
          (hσk ⟨l, mem_range.1 hl⟩ fun h => hkl (congrArg Fin.val h).symm) _
  have hcgf : 0 ≤ cgf (fun x => S.indicator (fun _ => t) (K (σ k) x)) μ 1 := by
    refine Real.log_nonneg ?_
    simp only [mgf, one_mul]
    refine (le_add_of_nonneg_right ?_).trans_eq (integral_exp_indicator_const hσ t).symm
    exact mul_nonneg (sub_nonneg.2 (Real.one_le_exp ht)) measureReal_nonneg
  rw [sum_congr rfl hj, Finset.sum_ite_eq, ite_eq_left (mem_range.2 k.isLt)]
  exact Real.exp_le_exp.2 (sub_le_self _ (by positivity))

/-- **The effect of the density on a small weight.**  Suppose that on the event `R^n ∈ D` no
other replica has its overlap with replica `k` in `S`, and let `W = G {y | K (σ k) y ∈ S}`.  The
density of Theorem 2.18 for the function `t 1_S` of the overlap with replica `k` is at most
`exp (t γ)` on `D`, where `γ` is the probability of `R 0 1 ∈ S`, and it replaces `W` by
`W e^t / (1 - W + W e^t)`.  So `W ≤ p` becomes `W ≤ e^{-t} p / (1 - p)`. -/
theorem GhirlandaGuerra.measure_mem_inter_le_exp_mul {κ : Kernel Ω (ℕ → X)}
    [IsMarkovKernel κ] (hκ : ∀ ω, κ ω = Measure.infinitePi fun _ : ℕ => G ω) (hG : Measurable G)
    (hK : Measurable (uncurry K)) [IsProbabilityMeasure Λ]
    (hΛ : (P ⊗ₘ κ).map (fun w l l' => K (w.2 l) (w.2 l')) = Λ) (h : GhirlandaGuerra Λ) {n : ℕ}
    (k : Fin n) {S : Set E} (hS : MeasurableSet S)
    {D : Set ({p : Fin n × Fin n // p.1 ≠ p.2} → E)} (hD : MeasurableSet D)
    (hDS : ∀ R : ℕ → ℕ → E, offDiag[n, R] ∈ D → ∀ l : Fin n, l ≠ k → R k l ∉ S) {t : ℝ}
    (ht : 0 ≤ t) {p : ℝ} (hp : p < 1) :
    (P ⊗ₘ κ) {w | (fun p : {p : Fin n × Fin n // p.1 ≠ p.2} => K (w.2 p.val.1) (w.2 p.val.2)) ∈ D ∧
        (G w.1).real {y | K (w.2 k) y ∈ S} ≤ p} ≤
      ENNReal.ofReal (Real.exp (t * Λ.real {R | R 0 1 ∈ S})) * (P ⊗ₘ κ)
        {w | (fun p : {p : Fin n × Fin n // p.1 ≠ p.2} => K (w.2 p.val.1) (w.2 p.val.2)) ∈ D ∧
          (G w.1).real {y | K (w.2 k) y ∈ S} ≤ Real.exp (-t) * (p / (1 - p))} := by
  let η : Kernel (Ω × (ℕ → X)) X := ⟨fun w => G w.1, hG.comp measurable_fst⟩
  have hη : IsMarkovKernel η := ⟨fun w => inferInstanceAs (IsProbabilityMeasure (G w.1))⟩
  let f : Fin n → E → ℝ := fun j => if j = k then S.indicator fun _ => t else 0
  have hf : ∀ j, Measurable (f j) := fun j => by
    by_cases hj : j = k <;> simp only [f, hj, ite_true, ite_false]
    exacts [measurable_const.indicator hS, measurable_zero]
  have hL : ∀ j x, |f j x| ≤ t := fun j x => by
    by_cases hj : j = k <;> by_cases hx : x ∈ S <;> simp [f, hj, hx, abs_of_nonneg ht, ht]
  have hFs : ∀ (w : Ω × (ℕ → X)) x, ∑ j : Fin n, f j (K (w.2 j) x) =
      S.indicator (fun _ => t) (K (w.2 k) x) := fun w x => by
    rw [Finset.sum_eq_single k (fun j _ hj => by simp [f, hj]) (by simp)]
    simp [f]
  have hu : ∀ _ : Unit, Measurable (uncurry fun (_ : {p : Fin n × Fin n // p.1 ≠ p.2} → E)
      (y : Fin n → E) => S.indicator (1 : E → ℝ) (y k)) := fun _ =>
    (measurable_one.indicator hS).comp ((measurable_pi_apply k).comp measurable_snd)
  have hlaw := h.map_prodMk_integral_eq_map_withDensity (P := P) hκ hG hK (η := η) (fun w => rfl)
    hΛ hf hL hu (D := 1) fun _ _ y => by by_cases hy : y k ∈ S <;> simp [hy]
  have hs : MeasurableSet {q : ({p : Fin n × Fin n // p.1 ≠ p.2} → E) × (Unit → ℝ) |
      q.1 ∈ D ∧ q.2 () ≤ p} := (measurable_fst hD).inter
    (measurableSet_le ((measurable_pi_apply ()).comp measurable_snd) measurable_const)
  have hSm : ∀ x, MeasurableSet {y | K x y ∈ S} := fun x => hK.of_uncurry_left hS
  simp only [hFs] at hlaw
  have hmeas := congrArg (· {q | q.1 ∈ D ∧ q.2 () ≤ p}) hlaw
  have hσ : Measurable fun (w : Ω × (ℕ → X)) (j : Fin n) => w.2 j := by fun_prop
  have hF : Measurable
      (uncurry fun (w : Ω × (ℕ → X)) x => S.indicator (fun _ => t) (K (w.2 k) x)) :=
    (measurable_const.indicator hS).comp (hK.comp
      (show Measurable fun q : (Ω × (ℕ → X)) × X => (q.1.2 k, q.2) by fun_prop))
  let θ : Kernel (Ω × (ℕ → X)) X := ⟨fun w => (η w).tilted fun x =>
    S.indicator (fun _ => t) (K (w.2 k) x), TauCeti.measurable_tilted η hF⟩
  have hθ : IsFiniteKernel θ := ⟨1, ENNReal.one_lt_top, fun w =>
    prob_le_one (μ := (η w).tilted fun x => S.indicator (fun _ => t) (K (w.2 k) x))⟩
  have hm1 := measurable_prodMk_integral_row (η := η) hK hσ hu
  have hm2 := measurable_prodMk_integral_row (η := θ) hK hσ hu
  replace hmeas := (Measure.map_apply hm1 hs).symm.trans (hmeas.trans
    ((Measure.map_apply hm2 hs).trans (withDensity_apply _ (hm2 hs))))
  calc _ = _ := by
        refine congrArg _ (Set.ext fun w => and_congr_right fun _ => ?_)
        rw [← integral_indicator_one (hSm _)]
        rfl
    _ = _ := hmeas
    _ ≤ ∫⁻ w in _, ENNReal.ofReal (Real.exp (t * Λ.real {R | R 0 1 ∈ S})) ∂(P ⊗ₘ κ) :=
        setLIntegral_mono measurable_const fun w hw => ENNReal.ofReal_le_ofReal ?_
    _ ≤ _ := by
        rw [setLIntegral_const]
        refine mul_le_mul' le_rfl (measure_mono fun w hw => ⟨hw.1, ?_⟩)
        exact measureReal_le_of_integral_tilted_indicator_le (hSm _) hp hw.2
  -- the bound for the density on `D`
  exact exp_sum_indicator_sub_mul_cgf_le k hS ht (ite_eq_left rfl) (fun j hj => ite_eq_right hj)
    (hSm _) fun l hl => hDS (fun l l' => K (w.2 l) (w.2 l')) hw.1 l hl

/-- Suppose that almost surely one of the following fails: `R^n ∈ D`, the array with replica `k`
replaced by replica `n` is in `D`, and `R k n ∉ S`.  Then, almost surely on `R^n ∈ D`, the points
that can replace `σ k` are, up to a null set, in `{y | K (σ k) y ∈ S}`. -/
private theorem ae_measure_update_mem_le {κ : Kernel Ω (ℕ → X)} [IsMarkovKernel κ]
    (hκ : ∀ ω, κ ω = Measure.infinitePi fun _ : ℕ => G ω) (hG : Measurable G)
    (hK : Measurable (uncurry K))
    (hΛ : (P ⊗ₘ κ).map (fun w l l' => K (w.2 l) (w.2 l')) = Λ) {n : ℕ} (k : Fin n)
    {S : Set E} (hS : MeasurableSet S) {D : Set ({p : Fin n × Fin n // p.1 ≠ p.2} → E)}
    (hD : MeasurableSet D) (hzero : Λ {R | offDiag[n, R] ∈ D ∧ offDiag[n, fun l l' =>
      R (update id (k : ℕ) n l) (update id (k : ℕ) n l')] ∈ D ∧ R k n ∉ S} = 0) :
    ∀ᵐ w ∂(P ⊗ₘ κ), offDiag[n, fun l l' => K (w.2 l) (w.2 l')] ∈ D →
      G w.1 {x | offDiag[n, fun l l' => K (update w.2 (k : ℕ) x l) (update w.2 (k : ℕ) x l')] ∈ D} ≤
        G w.1 {y | K (w.2 k) y ∈ S} := by
  let η : Kernel (Ω × (ℕ → X)) X := ⟨fun w => G w.1, hG.comp measurable_fst⟩
  have hη : IsMarkovKernel η := ⟨fun w => inferInstanceAs (IsProbabilityMeasure (G w.1))⟩
  have harr : Measurable fun (w : Ω × (ℕ → X)) l l' => K (w.2 l) (w.2 l') :=
    (measurable_array_of_uncurry hK).comp measurable_snd
  let B : Set (Ω × (ℕ → X)) := {w | offDiag[n, fun l l' => K (w.2 l) (w.2 l')] ∈ D}
  have hoff : Measurable fun R : ℕ → ℕ → E => offDiag[n, R] := by fun_prop
  have hB : MeasurableSet B := (hoff.comp harr) hD
  have hBn : ∀ ω σ y, (ω, update σ n y) ∈ B ↔ (ω, σ) ∈ B := fun ω σ y => by
    have : ∀ l : Fin n, update σ n y l = σ l := fun l => update_of_ne (by omega) _ _
    simp only [B, Set.mem_ofPred_eq, this]
  have hm : Measurable fun q : (Ω × (ℕ → X)) × X => (q.1.1, update q.1.2 k q.2) := by fun_prop
  have hC : MeasurableSet {q : (Ω × (ℕ → X)) × X | q.1 ∈ B ∧ (q.1.1, update q.1.2 k q.2) ∈ B ∧
      K (q.1.2 k) q.2 ∉ S} := (measurable_fst hB).inter ((hm hB).inter ((hK.comp
    (show Measurable fun q : (Ω × (ℕ → X)) × X => (q.1.2 k, q.2) by fun_prop)) hS.compl))
  have h1 := measure_compProd_infinitePi_apply_coord (P := P) (X := fun _ : ℕ => X)
    (G := fun _ => G) hκ n hG hC
    fun ω σ y x => by
      have hkn : (k : ℕ) ≠ n := k.isLt.ne
      simp only [Set.mem_ofPred_eq, hBn, update_comm hkn.symm, update_of_ne hkn]
  have h2 : (P ⊗ₘ κ) {w | w ∈ B ∧ (w.1, update w.2 k (w.2 n)) ∈ B ∧
      K (w.2 k) (w.2 n) ∉ S} = 0 := by
    have hT : MeasurableSet {R : ℕ → ℕ → E | offDiag[n, R] ∈ D ∧ offDiag[n, fun l l' =>
        R (update id (k : ℕ) n l) (update id (k : ℕ) n l')] ∈ D ∧ R k n ∉ S} :=
      (hoff hD).inter (((show Measurable fun R : ℕ → ℕ → E => offDiag[n, fun l l' =>
        R (update id (k : ℕ) n l) (update id (k : ℕ) n l')] by fun_prop) hD).inter
          ((show Measurable fun R : ℕ → ℕ → E => R k n by fun_prop) hS.compl))
    rw [← hΛ] at hzero
    refine (congrArg _ (Set.ext fun w => ?_)).trans ((Measure.map_apply harr hT).symm.trans hzero)
    have hup : ∀ l, w.2 (update id (k : ℕ) n l) = update w.2 k (w.2 n) l := fun l =>
      congrFun (comp_update w.2 id (k : ℕ) n) l
    simp only [B, Set.mem_ofPred_eq, Set.mem_preimage, hup]
  have h3 := (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left (κ := η) hC)).1
    (h1.symm.trans h2)
  filter_upwards [h3] with w hw hwB
  refine measure_mono_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hw] with x hx hxB
  exact not_not.1 fun hxS => hx ⟨hwB, hxB, hxS⟩

/-- If on the event `D` the points that can replace `σ k` are, up to a null set, in
`{y | K (σ k) y ∈ S}`, and if `R 0 1 ∉ S` has positive probability, then the measure of this set is
at least `p` almost surely on `D`, for every `p < 1`. -/
private theorem GhirlandaGuerra.measure_mem_inter_row_le_eq_zero {κ : Kernel Ω (ℕ → X)}
    [IsMarkovKernel κ] (hκ : ∀ ω, κ ω = Measure.infinitePi fun _ : ℕ => G ω) (hG : Measurable G)
    (hK : Measurable (uncurry K)) [IsProbabilityMeasure Λ]
    (hΛ : (P ⊗ₘ κ).map (fun w l l' => K (w.2 l) (w.2 l')) = Λ) (h : GhirlandaGuerra Λ) {n : ℕ}
    (k : Fin n) {S : Set E} (hS : MeasurableSet S)
    {D : Set ({p : Fin n × Fin n // p.1 ≠ p.2} → E)} (hD : MeasurableSet D)
    (hDS : ∀ R : ℕ → ℕ → E, offDiag[n, R] ∈ D → ∀ l : Fin n, l ≠ k → R k l ∉ S)
    {B : Set (Ω × (ℕ → X))} (hB : B = {w | offDiag[n, fun l l' => K (w.2 l) (w.2 l')] ∈ D})
    (hBm : MeasurableSet B)
    (hBW : ∀ᵐ w ∂(P ⊗ₘ κ), w ∈ B →
      G w.1 {x | (w.1, update w.2 k x) ∈ B} ≤ G w.1 {y | K (w.2 k) y ∈ S})
    (hγ : Λ.real {R | R 0 1 ∈ S} < 1) {p : ℝ} (hp : p < 1) :
    (P ⊗ₘ κ) {w | w ∈ B ∧ (G w.1).real {y | K (w.2 k) y ∈ S} ≤ p} = 0 := by
  have hle : ∀ t : ℝ, 0 ≤ t → (P ⊗ₘ κ) {w | w ∈ B ∧ (G w.1).real {y | K (w.2 k) y ∈ S} ≤ p} ≤
      ENNReal.ofReal (Real.exp (-((1 - Λ.real {R | R 0 1 ∈ S}) * t)) * (p / (1 - p))) :=
    fun t ht => by
      subst hB
      refine (h.measure_mem_inter_le_exp_mul (P := P) hκ hG hK hΛ k hS hD hDS ht hp).trans ?_
      have h1 := measure_inter_le_of_measure_update_mem_le (P := P) (κ := κ)
        (X := fun _ : ℕ => X) (G := fun _ => G) hκ k hG hBm hBW
        (ENNReal.ofReal (Real.exp (-t) * (p / (1 - p))))
      refine (mul_le_mul' le_rfl (le_trans (measure_mono fun w hw => ?_) h1)).trans_eq ?_
      · exact ⟨hw.1, (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
          (measureReal_nonneg.trans hw.2)).2 hw.2⟩
      · rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← mul_assoc, ← Real.exp_add]
        congr 3
        ring
  have ht : Tendsto (fun t : ℝ => ENNReal.ofReal
      (Real.exp (-((1 - Λ.real {R | R 0 1 ∈ S}) * t)) * (p / (1 - p)))) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (sub_pos.2 hγ))).mul_const (p / (1 - p))
    rw [zero_mul] at h1
    simpa using ENNReal.tendsto_ofReal h1
  exact le_antisymm (ge_of_tendsto ht ((eventually_ge_atTop 0).mono hle)) zero_le

/-- If `R 0 1 ∈ S` has positive probability, then almost surely the points whose overlap with
`σ k` is in `S` have positive measure. -/
private theorem GhirlandaGuerra.ae_measure_row_ne_zero {κ : Kernel Ω (ℕ → X)}
    (hκ : ∀ ω, κ ω = Measure.infinitePi fun _ : ℕ => G ω) (hG : Measurable G)
    (hK : Measurable (uncurry K))
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => K (σ l) (σ l')) (h : GhirlandaGuerra Λ) (k : ℕ) {S : Set E}
    (hS : MeasurableSet S) (h0 : Λ {R | R 0 1 ∈ S} ≠ 0) :
    ∀ᵐ w ∂(P ⊗ₘ κ), G w.1 {y | K (w.2 k) y ∈ S} ≠ 0 := by
  have hm : MeasurableSet {q : Ω × X | G q.1 {y | K q.2 y ∈ S} ≠ 0} := by
    let ν : Kernel (Ω × X) X := ⟨fun q => G q.1, hG.comp measurable_fst⟩
    have hν : IsMarkovKernel ν := ⟨fun q => inferInstanceAs (IsProbabilityMeasure (G q.1))⟩
    exact (Kernel.measurable_kernel_prodMk_left (κ := ν) (t := {q | K q.1.2 q.2 ∈ S})
      ((hK.comp (show Measurable fun q : (Ω × X) × X => (q.1.2, q.2) by fun_prop)) hS))
      (measurableSet_singleton 0).compl
  refine Measure.ae_compProd_of_ae_ae ((show Measurable fun w : Ω × (ℕ → X) => (w.1, w.2 k) by
    fun_prop) hm) ?_
  filter_upwards [h.ae_ae_measure_ne_zero hG hK hΛ hS h0] with ω hω
  rw [hκ]
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => G ω) k).quasiMeasurePreserving.ae hω

/-- **Theorem 2.20 (Panchenko): duplication of a point.**  Let `σ` be an i.i.d. sample from the
random measure `G`, and suppose that the law `Λ` of the array `R l l' = K (σ l) (σ l')` satisfies
the Ghirlanda–Guerra identities.  Let `D` be an event for the entries off the diagonal of the first
`n ≥ 2` replicas that has positive probability, and suppose that on `D` no overlap of replica `k`
with another one of these replicas is in `S`.  Then with positive probability there is a new replica
whose overlap with replica `k` is not in `S` either, such that `D` holds both for the first `n`
replicas and for the replicas with `k` replaced by the new one.

In the book `D` is a neighborhood of a point in the support of the law of `R^n`, `S = [a + ε, ∞)`,
where `a` is the largest entry of the row of the last replica, and the probability of `R 0 1 ∈ S` is
assumed to be positive. -/
theorem GhirlandaGuerra.measure_duplicate_ne_zero (hG : Measurable G)
    (hK : Measurable (uncurry K))
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => K (σ l) (σ l')) (h : GhirlandaGuerra Λ) {n : ℕ} (hn : 2 ≤ n) (k : Fin n)
    {S : Set E} (hS : MeasurableSet S) {D : Set ({p : Fin n × Fin n // p.1 ≠ p.2} → E)}
    (hD : MeasurableSet D) (hDS : ∀ R : ℕ → ℕ → E, offDiag[n, R] ∈ D → ∀ l : Fin n, l ≠ k →
      R k l ∉ S) (hpos : Λ {R | offDiag[n, R] ∈ D} ≠ 0) :
    Λ {R | offDiag[n, R] ∈ D ∧ offDiag[n, fun l l' => R (update id (k : ℕ) n l)
      (update id (k : ℕ) n l')] ∈ D ∧ R k n ∉ S} ≠ 0 := by
  intro hzero
  have hΛp := isProbabilityMeasure_of_eq_map_bind hG hΛ
  let κ : Kernel Ω (ℕ → X) :=
    ⟨fun ω => Measure.infinitePi fun _ : ℕ => G ω, Measure.measurable_infinitePi_const hG⟩
  have hκ : IsMarkovKernel κ :=
    ⟨fun ω => inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))⟩
  let η : Kernel (Ω × (ℕ → X)) X := ⟨fun w => G w.1, hG.comp measurable_fst⟩
  have hmap := map_compProd_array_eq (P := P) (κ := κ) (fun ω => rfl) hK hΛ
  have harr : Measurable fun (w : Ω × (ℕ → X)) l l' => K (w.2 l) (w.2 l') :=
    (measurable_array_of_uncurry hK).comp measurable_snd
  let B : Set (Ω × (ℕ → X)) := {w | offDiag[n, fun l l' => K (w.2 l) (w.2 l')] ∈ D}
  have hoff : Measurable fun R : ℕ → ℕ → E => offDiag[n, R] := by fun_prop
  have hB : MeasurableSet B := (hoff.comp harr) hD
  have hMB : (P ⊗ₘ κ) B ≠ 0 := by
    rw [← hmap] at hpos
    exact fun h0 => hpos ((Measure.map_apply harr (hoff hD)).trans h0)
  let W : Ω × (ℕ → X) → ℝ≥0∞ := fun w => G w.1 {y | K (w.2 k) y ∈ S}
  -- almost surely the points that can replace `σ k` have their overlap with `σ k` in `S`
  have hBW : ∀ᵐ w ∂(P ⊗ₘ κ), w ∈ B → G w.1 {x | (w.1, update w.2 k x) ∈ B} ≤ W w :=
    ae_measure_update_mem_le (P := P) (κ := κ) (fun ω => rfl) hG hK hmap k hS hD hzero
  -- an overlap is outside `S` with positive probability
  have hSc : Λ {R | R 0 1 ∈ Sᶜ} ≠ 0 := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    obtain ⟨l, hl⟩ := exists_ne k
    rw [← measure_apply_mem_eq_of_eq_map_bind hG hK hΛ (i := k) (j := l)
      (fun h => hl (Fin.ext h).symm) hS.compl]
    exact fun h0 => hpos (measure_mono_null (fun R hR => hDS R hR l hl) h0)
  have hγ : Λ.real {R | R 0 1 ∈ S} < 1 := by
    have h01 : MeasurableSet {R : ℕ → ℕ → E | R 0 1 ∈ S} :=
      (show Measurable fun R : ℕ → ℕ → E => R 0 1 by fun_prop) hS
    have h1 := probReal_compl_eq_one_sub (μ := Λ) h01
    have h2 : 0 < Λ.real {R | R 0 1 ∈ S}ᶜ := ENNReal.toReal_pos hSc (measure_ne_top _ _)
    linarith
  refine hMB (measure_eq_zero_iff_ae_notMem.2 ?_)
  have hne' := h.ae_measure_row_ne_zero (P := P) (κ := κ) (fun ω => rfl) hG hK hΛ k hS.compl hSc
  have hW : ∀ m : ℕ, ∀ᵐ w ∂(P ⊗ₘ κ), w ∈ B → 1 - 1 / ((m : ℝ) + 1) < (W w).toReal := fun m => by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h.measure_mem_inter_row_le_eq_zero (P := P)
      (κ := κ) (fun ω => rfl) hG hK hmap k hS hD hDS rfl hB hBW hγ
        (sub_lt_self 1 (by positivity : 0 < 1 / ((m : ℝ) + 1))))] with w hw hwB
    exact not_le.1 fun hle => hw ⟨hwB, hle⟩
  filter_upwards [hne', ae_all_iff.2 hW] with w hw1 hw2 hwB
  have h1 : (1 : ℝ) ≤ (W w).toReal := le_of_tendsto (by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat)
    (Eventually.of_forall fun m => (hw2 m hwB).le)
  have h2 : MeasurableSet {y | K (w.2 k) y ∈ S} := hK.of_uncurry_left hS
  refine hw1 ((prob_compl_eq_zero_iff h2).2 (le_antisymm prob_le_one ?_))
  rwa [← ENNReal.toReal_one, ENNReal.toReal_le_toReal ENNReal.one_ne_top (measure_ne_top _ _)] at h1

end ProbabilityTheory

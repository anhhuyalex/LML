/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Topology.MetricSpace.SeparatedBumps
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule
public import TauCeti.InformationTheory.KullbackLeibler.Pi
public import TauCeti.Statistics.Minimax.Assouad

/-!
# A minimax lower bound for regression from bumps with disjoint supports

A sample is `(x, f x + ε)` with `x` of law `μ` and an independent noise `ε` of law `ρ` in a
normed space, where shifting `ρ` by `a` and by `b` gives laws with Kullback–Leibler divergence
at most `K ‖a - b‖²`.
Let `φₖ`, `k : ι`, be square-integrable functions with disjoint supports and
`b ≤ ∫ φₖ² ∂μ ≤ B`. Then every estimator `g` from `n` samples has, for some vertex `ω` of the cube
and `f = ∑ₖ ωₖ φₖ`,
`E ∫ (g - f)² ∂μ ≥ (b / 4) (|ι| / 2) (1 - √(n K B / 2))`.
This is Assouad's method; it uses nothing about the domain of the regression function.

## Main results

* `ProbabilityTheory.exists_le_lintegral_sq_sub_of_disjoint_bumps`
* `ProbabilityTheory.exists_lipschitzWith_le_lintegral_sq_sub_of_separated`: Lipschitz
  regression on a metric measure space.

## References

* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer (2009), Theorem 2.12 and
  Section 2.7: Assouad's lemma and its application to nonparametric regression.
-/

public section

open MeasureTheory InformationTheory Function Metric
open scoped ENNReal

namespace ProbabilityTheory

variable {X ι E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {μ : Measure X} {ρ : Measure E}

/-- The law of a sample is the composition of the design law with the shifted noise. -/
private lemma map_prod_add_eq_compProd [SFinite μ] [IsProbabilityMeasure ρ] {f : X → E}
    (hf : Measurable f) :
    ∃ κ : Kernel X E, IsMarkovKernel κ ∧ (∀ x, κ x = ρ.map (f x + ·)) ∧ ((μ.prod ρ).map (fun p
      => (p.1, f p.1 + p.2))) = μ ⊗ₘ κ := by
  have hg : Measurable fun p : X × E => f p.1 + p.2 := by fun_prop
  set κ := (Kernel.id ×ₖ Kernel.const X ρ).map (fun p : X × E => f p.1 + p.2) with hκ
  have hap (x : X) : κ x = ρ.map (f x + ·) := by
    rw [hκ, Kernel.map_apply _ hg, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map hg measurable_prodMk_left]
    rfl
  have : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ hg
  refine ⟨κ, this, hap, Measure.ext fun s hs => ?_⟩
  have hm : Measurable fun p : X × E => (p.1, f p.1 + p.2) := by fun_prop
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs), Measure.compProd_apply hs]
  refine lintegral_congr fun x => ?_
  rw [hap, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
  rfl

/-- The divergence of `n` samples from two regression functions. -/
private lemma klDiv_pi_map_prod_add_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    {K : ℝ} (hρ : ∀ a b : E, klDiv (ρ.map (a + ·)) (ρ.map (b + ·)) ≤
      ENNReal.ofReal (K * ‖a - b‖ ^ 2))
    {f g : X → E} (hf : Measurable f) (hg : Measurable g) {c : ℝ≥0∞}
    (hc : ∫⁻ x, ENNReal.ofReal (K * ‖f x - g x‖ ^ 2) ∂μ ≤ c) (n : ℕ) :
    klDiv (Measure.pi fun _ : Fin n => ((μ.prod ρ).map (fun p => (p.1, f p.1 + p.2))))
      (Measure.pi fun _ : Fin n => ((μ.prod ρ).map (fun p => (p.1, g p.1 + p.2)))) ≤ n * c := by
  obtain ⟨κ, _, hκ, hPf⟩ := map_prod_add_eq_compProd (μ := μ) (ρ := ρ) hf
  obtain ⟨η, _, hη, hPg⟩ := map_prod_add_eq_compProd (μ := μ) (ρ := ρ) hg
  rw [hPf, hPg, MeasureTheory.Measure.klDiv_pi_const, TauCeti.klDiv_compProd_right]
  refine mul_le_mul_right (le_trans (lintegral_mono fun x => ?_) hc) _
  rw [hκ, hη]
  exact hρ _ _

omit [SecondCountableTopology E] in
/-- If `g` is closer to `0` than to `φ` on `S`, or the other way round, then its distance to the
farther one is at least a quarter of `∫ φ²`. -/
private lemma lintegral_sq_le_four_mul {φ g : X → E} (hg : Measurable g) (ν : Measure X) :
    ∫⁻ x, ENNReal.ofReal (‖φ x‖ ^ 2) ∂ν ≤
      2 * ∫⁻ x, ENNReal.ofReal (‖g x - φ x‖ ^ 2) ∂ν + 2 * ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂ν := by
  rw [← lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top,
    ← lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top,
    ← lintegral_add_right _ (by fun_prop)]
  refine lintegral_mono fun x => ?_
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have h : ‖φ x‖ ≤ ‖g x - φ x‖ + ‖g x‖ := by
    rw [norm_sub_rev]
    exact norm_le_norm_sub_add _ _
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [norm_nonneg (φ x), sq_nonneg (‖g x - φ x‖ - ‖g x‖)]

/-- **Decoding.** A function `g` determines a vertex `v` of the cube such that
`∫ (g - fω)²` is at least `b / 4` times the number of coordinates where `v` and `ω` differ. -/
private lemma mul_hammingDist_le_lintegral [Fintype ι] {φ : ι → X → E} {g : X → E}
    (hg : Measurable g) (hφ : ∀ k, Measurable (φ k))
    (hdisj : Pairwise fun j k => ∀ x, φ j x = 0 ∨ φ k x = 0) {b : ℝ}
    (hb : ∀ k, ENNReal.ofReal b ≤ ∫⁻ x in support (φ k), ENNReal.ofReal (‖φ k x‖ ^ 2) ∂μ)
    (ω v : ι → Bool)
    (hv : ∀ k, v k = decide (∫⁻ x in support (φ k), ENNReal.ofReal (‖g x - φ k x‖ ^ 2) ∂μ <
      ∫⁻ x in support (φ k), ENNReal.ofReal (‖g x‖ ^ 2) ∂μ)) :
    ENNReal.ofReal b / 4 * (hammingDist v ω : ℝ≥0∞) ≤
      ∫⁻ x, ENNReal.ofReal (‖g x - ∑ k, if ω k then φ k x else 0‖ ^ 2) ∂μ := by
  classical
  set F := fun x => ∑ k, if ω k then φ k x else 0 with hF
  have hS (k : ι) : MeasurableSet (support (φ k)) := measurableSet_support (hφ k)
  have hd : Pairwise (Disjoint on fun k => support (φ k)) := fun j k hjk =>
    Set.disjoint_left.2 fun x hj hk => (hdisj hjk x).elim hj hk
  have hFk (k : ι) : ∀ x ∈ support (φ k), F x = if ω k then φ k x else 0 := fun x hx => by
    refine Finset.sum_eq_single k (fun j _ hj => ?_) (by simp)
    rw [(hdisj hj x).resolve_right hx, ite_self]
  have hloss (k : ι) (hk : v k ≠ ω k) : ENNReal.ofReal b / 4 ≤
      ∫⁻ x in support (φ k), ENNReal.ofReal (‖g x - F x‖ ^ 2) ∂μ := by
    have h4 := (hb k).trans (lintegral_sq_le_four_mul (φ := φ k) hg _)
    rw [setLIntegral_congr_fun (hS k) fun x hx => by rw [hFk k x hx]]
    refine ENNReal.div_le_of_le_mul' (h4.trans ?_)
    have h22 (a : ℝ≥0∞) : 2 * a + 2 * a = 4 * a := by rw [← add_mul]; norm_num
    rw [hv k] at hk
    cases hω : ω k
    · rw [hω, ne_eq, decide_eq_false_iff_not, not_not] at hk
      simp only [Bool.false_eq_true, ite_false, sub_zero]
      exact (add_le_add (mul_le_mul_right hk.le 2) le_rfl).trans_eq (h22 _)
    · rw [hω, ne_eq, decide_eq_true_eq] at hk
      simp only [ite_true]
      exact (add_le_add le_rfl (mul_le_mul_right (not_lt.1 hk) 2)).trans_eq (h22 _)
  set D := Finset.univ.filter fun k => v k ≠ ω k with hD
  calc ENNReal.ofReal b / 4 * (hammingDist v ω : ℝ≥0∞)
      = ∑ _k ∈ D, ENNReal.ofReal b / 4 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
    _ ≤ ∑ k ∈ D, ∫⁻ x in support (φ k), ENNReal.ofReal (‖g x - F x‖ ^ 2) ∂μ :=
        Finset.sum_le_sum fun k hk => hloss k (Finset.mem_filter.1 hk).2
    _ = ∫⁻ x in ⋃ k ∈ D, support (φ k), ENNReal.ofReal (‖g x - F x‖ ^ 2) ∂μ :=
        (lintegral_biUnion_finset (hd.set_pairwise _) (fun k _ => hS k) _).symm
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- The decoded vertex is a measurable function of the data. -/
private lemma measurable_decoder {D : Type*} [MeasurableSpace D] [SFinite μ] {φ : ι → X → E}
    {g : D → X → E} (hg : Measurable (uncurry g)) (hφ : ∀ k, Measurable (φ k)) :
    Measurable fun (z : D) (k : ι) =>
      decide (∫⁻ x in support (φ k), ENNReal.ofReal (‖g z x - φ k x‖ ^ 2) ∂μ <
        ∫⁻ x in support (φ k), ENNReal.ofReal (‖g z x‖ ^ 2) ∂μ) := by
  refine Measurable.of_eval fun k => ?_
  have h1 : Measurable fun p : D × X => ‖g p.1 p.2 - φ k p.2‖ ^ 2 :=
    (hg.sub ((hφ k).comp measurable_snd)).norm.pow_const 2
  have h2 : Measurable fun p : D × X => ‖g p.1 p.2‖ ^ 2 := hg.norm.pow_const 2
  exact measurable_to_bool (by
    simpa [Set.preimage] using measurableSet_lt
      h1.ennreal_ofReal.lintegral_prod_right' h2.ennreal_ofReal.lintegral_prod_right')

/-- Neighbouring vertices of the cube give samples at divergence at most `n K B`. -/
private lemma klDiv_pi_map_prod_add_neighbour_le [Fintype ι] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ρ] {K : ℝ} (hK : 0 ≤ K)
    (hρ : ∀ a b : E, klDiv (ρ.map (a + ·)) (ρ.map (b + ·)) ≤ ENNReal.ofReal (K * ‖a - b‖ ^ 2))
    {φ : ι → X → E} (hφ : ∀ k, Measurable (φ k)) {B : ℝ}
    (hB : ∀ k, ∫⁻ x, ENNReal.ofReal (‖φ k x‖ ^ 2) ∂μ ≤ ENNReal.ofReal B)
    {ω ω' : ι → Bool} (h : hammingDist ω ω' = 1) (n : ℕ) :
    klDiv (Measure.pi fun _ : Fin n => (μ.prod ρ).map fun p =>
          (p.1, (∑ k, if ω k then φ k p.1 else 0) + p.2))
        (Measure.pi fun _ : Fin n => (μ.prod ρ).map fun p =>
          (p.1, (∑ k, if ω' k then φ k p.1 else 0) + p.2)) ≤ ENNReal.ofReal (n * K * B) := by
  have hFm (ω : ι → Bool) : Measurable fun x => ∑ k, if ω k then φ k x else 0 :=
    Finset.measurable_sum _ fun k _ => by by_cases h : ω k <;> simp [h, hφ k]
  obtain ⟨k, hk⟩ := Finset.card_eq_one.1 h
  have hne (j : ι) (hj : j ≠ k) : ω j = ω' j := by
    by_contra h'
    exact hj (Finset.mem_singleton.1 (hk ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩))
  have hsq (x : X) : ‖(∑ k, if ω k then φ k x else 0) - ∑ k, if ω' k then φ k x else 0‖ ^ 2
      ≤ ‖φ k x‖ ^ 2 := by
    have e : ((∑ k, if ω k then φ k x else 0) - ∑ k, if ω' k then φ k x else 0) =
        (if ω k then φ k x else 0) - (if ω' k then φ k x else 0) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_eq_single k (fun j _ hj => by rw [hne j hj, sub_self]) (by simp)
    rw [e]
    split_ifs <;> simp
  have hle : ∫⁻ x, ENNReal.ofReal (K * ‖(∑ k, if ω k then φ k x else 0) -
      ∑ k, if ω' k then φ k x else 0‖ ^ 2) ∂μ ≤ ENNReal.ofReal (K * B) := by
    refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hsq x) hK)).trans ?_
    simp_rw [ENNReal.ofReal_mul hK]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (hB _) _
  refine (klDiv_pi_map_prod_add_le hρ (hFm ω) (hFm ω') hle n).trans_eq ?_
  rw [mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]

/-- **Minimax lower bound for regression** from bumps with disjoint supports: every estimator
from `n` samples fails on one of the functions `∑ₖ ωₖ φₖ`. -/
theorem exists_le_lintegral_sq_sub_of_disjoint_bumps [Fintype ι] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ρ] {K : ℝ} (hK : 0 ≤ K)
    (hρ : ∀ a b : E, klDiv (ρ.map (a + ·)) (ρ.map (b + ·)) ≤ ENNReal.ofReal (K * ‖a - b‖ ^ 2))
    {φ : ι → X → E} (hφ : ∀ k, Measurable (φ k))
    (hdisj : Pairwise fun j k => ∀ x, φ j x = 0 ∨ φ k x = 0) {b B : ℝ} (hB0 : 0 ≤ B)
    (hb : ∀ k, ENNReal.ofReal b ≤ ∫⁻ x, ENNReal.ofReal (‖φ k x‖ ^ 2) ∂μ)
    (hB : ∀ k, ∫⁻ x, ENNReal.ofReal (‖φ k x‖ ^ 2) ∂μ ≤ ENNReal.ofReal B)
    {n : ℕ} {g : (Fin n → X × E) → X → E} (hg : Measurable (uncurry g)) :
    ∃ ω : ι → Bool,
      ENNReal.ofReal b / 4 * ENNReal.ofReal (Fintype.card ι / 2 * (1 - √(n * K * B / 2))) ≤
        ∫⁻ D, ∫⁻ x, ENNReal.ofReal (‖g D x - ∑ k, if ω k then φ k x else 0‖ ^ 2) ∂μ
          ∂Measure.pi fun _ : Fin n => ((μ.prod ρ).map fun p =>
            (p.1, (∑ k, if ω k then φ k p.1 else 0) + p.2)) := by
  classical
  set F := fun (ω : ι → Bool) (x : X) => ∑ k, if ω k then φ k x else 0 with hF
  have hFm (ω : ι → Bool) : Measurable (F ω) :=
    Finset.measurable_sum _ fun k _ => by by_cases h : ω k <;> simp [h, hφ k]
  set P := fun ω => Measure.pi fun _ : Fin n => ((μ.prod ρ).map (fun p => (p.1, F ω p.1 +
      p.2))) with hP
  have _ (ω : ι → Bool) : IsProbabilityMeasure ((μ.prod ρ).map (fun p => (p.1, F ω p.1 + p.2))) :=
    (Measure.isProbabilityMeasure_map_iff (by have := hFm ω; fun_prop)).2 inferInstance
  have hsupp (k : ι) : ∫⁻ x in support (φ k), ENNReal.ofReal (‖φ k x‖ ^ 2) ∂μ =
      ∫⁻ x, ENNReal.ofReal (‖φ k x‖ ^ 2) ∂μ :=
    setLIntegral_eq_of_support_subset fun x hx => by
      simp only [mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le] at hx ⊢
      exact fun h => by simp [h] at hx
  set v := fun (D : Fin n → X × E) (k : ι) =>
    decide (∫⁻ x in support (φ k), ENNReal.ofReal (‖g D x - φ k x‖ ^ 2) ∂μ <
      ∫⁻ x in support (φ k), ENNReal.ofReal (‖g D x‖ ^ 2) ∂μ) with hv
  have hvm : Measurable v := measurable_decoder hg hφ
  have hKL (ω ω' : ι → Bool) (h : hammingDist ω ω' = 1) :
      klDiv (P ω) (P ω') ≤ ENNReal.ofReal (n * K * B) :=
    klDiv_pi_map_prod_add_neighbour_le hK hρ hφ hB h n
  have hA := TauCeti.assouad_klDiv P (by positivity) hKL (Kernel.deterministic v hvm)
  obtain ⟨ω, hω⟩ := exists_eq_ciSup_of_finite
    (f := fun ω => ∫ ω', (hammingDist ω' ω : ℝ) ∂(Kernel.deterministic v hvm ∘ₘ P ω))
  rw [← hω, Measure.deterministic_comp_eq_map, integral_map hvm.aemeasurable
    (measurable_of_countable _).aestronglyMeasurable] at hA
  have hint : Integrable (fun D => (hammingDist (v D) ω : ℝ)) (P ω) :=
    (Integrable.of_finite (μ := (P ω).map v)
      (f := fun w => (hammingDist w ω : ℝ))).comp_measurable hvm
  refine ⟨ω, ?_⟩
  calc ENNReal.ofReal b / 4 * ENNReal.ofReal (Fintype.card ι / 2 * (1 - √(n * K * B / 2)))
      ≤ ENNReal.ofReal b / 4 * ENNReal.ofReal (∫ D, (hammingDist (v D) ω : ℝ) ∂P ω) :=
        mul_le_mul_right (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
          (le_max_right _ _) (by positivity)).trans hA)) _
    _ = ∫⁻ D, ENNReal.ofReal b / 4 * (hammingDist (v D) ω : ℝ≥0∞) ∂P ω := by
        rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => Nat.cast_nonneg _)]
        simp_rw [ENNReal.ofReal_natCast]
        rw [lintegral_const_mul' _ _ (ENNReal.div_ne_top ENNReal.ofReal_ne_top (by norm_num))]
    _ ≤ _ := lintegral_mono fun D => mul_hammingDist_le_lintegral
        (hg.comp measurable_prodMk_left) hφ hdisj (fun k => (hb k).trans_eq (hsupp k).symm)
        ω (v D) fun _ => rfl

/-- **Lipschitz regression on a metric measure space:** bumps at `2 r`-separated centres give a
lower bound in terms of the masses of the balls of radius `r / 2` and `r` around the centres. -/
theorem exists_lipschitzWith_le_lintegral_sq_sub_of_separated {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ] [Fintype ι] {K : ℝ} (hK : 0 ≤ K)
    (hρ : ∀ a b : ℝ, klDiv (ρ.map (a + ·)) (ρ.map (b + ·)) ≤ ENNReal.ofReal (K * ‖a - b‖ ^ 2))
    {c : ι → X} {r L w W : ℝ} (hr : 0 ≤ r) (hL : 0 ≤ L) (hW0 : 0 ≤ W)
    (hsep : Pairwise fun j k => 2 * r ≤ dist (c j) (c k))
    (hw : ∀ k, ENNReal.ofReal w ≤ μ (closedBall (c k) (r / 2)))
    (hW : ∀ k, μ (closedBall (c k) r) ≤ ENNReal.ofReal W)
    {n : ℕ} {g : (Fin n → X × ℝ) → X → ℝ} (hg : Measurable (uncurry g)) :
    ∃ f : X → ℝ, LipschitzWith L.toNNReal f ∧
      ENNReal.ofReal ((L * (r / 2)) ^ 2 * w) / 4 *
          ENNReal.ofReal (Fintype.card ι / 2 * (1 - √(n * K * ((L * r) ^ 2 * W) / 2))) ≤
        ∫⁻ D, (∫⁻ x, ENNReal.ofReal (‖g D x - f x‖ ^ 2) ∂μ)
          ∂Measure.pi fun _ : Fin n => (μ.prod ρ).map fun p => (p.1, f p.1 + p.2) := by
  set φ := fun (k : ι) (x : X) => L * max (r - dist x (c k)) 0 with hφ
  have hφm (k : ι) : Measurable (φ k) :=
    (by fun_prop : Continuous fun x => L * max (r - dist x (c k)) 0).measurable
  have h0 (k : ι) (x : X) : 0 ≤ φ k x := mul_nonneg hL (le_max_right _ _)
  have hlow (k : ι) : ENNReal.ofReal ((L * (r / 2)) ^ 2 * w) ≤
      ∫⁻ x, ENNReal.ofReal (‖φ k x‖ ^ 2) ∂μ := by
    calc ENNReal.ofReal ((L * (r / 2)) ^ 2 * w)
        ≤ ∫⁻ _ in closedBall (c k) (r / 2), ENNReal.ofReal ((L * (r / 2)) ^ 2) ∂μ := by
          rw [setLIntegral_const, ENNReal.ofReal_mul (sq_nonneg _)]
          exact mul_le_mul_right (hw k) _
      _ ≤ ∫⁻ x in closedBall (c k) (r / 2), ENNReal.ofReal (‖φ k x‖ ^ 2) ∂μ := by
          refine setLIntegral_mono (((hφm k).norm.pow_const 2).ennreal_ofReal) fun x hx =>
            ENNReal.ofReal_le_ofReal ?_
          rw [Real.norm_of_nonneg (h0 k x)]
          refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ hL) 2
          exact le_max_of_le_left (by linarith [mem_closedBall.1 hx])
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hup (k : ι) : ∫⁻ x, ENNReal.ofReal (‖φ k x‖ ^ 2) ∂μ ≤
      ENNReal.ofReal ((L * r) ^ 2 * W) := by
    refine (lintegral_mono (g := (closedBall (c k) r).indicator fun _ =>
      ENNReal.ofReal ((L * r) ^ 2)) fun x => ?_).trans ?_
    · by_cases hx : x ∈ closedBall (c k) r
      · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (h0 k x)]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (h0 k x) (mul_le_mul_of_nonneg_left
          (max_le (by linarith [dist_nonneg (x := x) (y := c k)]) hr) hL) 2)
      · rw [mem_closedBall, not_le] at hx
        simp only [hφ, max_eq_right (by linarith : r - dist x (c k) ≤ 0), mul_zero, norm_zero,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ENNReal.ofReal_zero, zero_le]
    · rw [lintegral_indicator_const measurableSet_closedBall,
        ENNReal.ofReal_mul (sq_nonneg _)]
      exact mul_le_mul_right (hW k) _
  obtain ⟨ω, hω⟩ := exists_le_lintegral_sq_sub_of_disjoint_bumps (μ := μ) (ρ := ρ) (φ := φ) hK
    hρ hφm (fun j k hjk x => Metric.bump_eq_zero_or hsep hjk x) (by positivity) hlow hup hg
  exact ⟨_, Metric.lipschitzWith_sum_ite_bump hL hsep ω, hω⟩

end ProbabilityTheory

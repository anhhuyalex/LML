/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.Optimization.Renormalization.DeepLinear.HomogeneousScaleMixture
import LeanMachineLearning.ForMathlib.Analysis.Asymptotics.WeibullTail
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.MeasurableExpect

/-!
# Tails of the prior of a network with homogeneous activation

One output coordinate of a bias-free Gaussian network of depth `d` with positively homogeneous
activation is a product of `d` Gaussian-sized factors. Its tail is therefore `exp (-c ρ ^ (2 / d))`
from above and, for a nonzero activation and input, from below, at every finite width.

## Main results

* `measureReal_le_abs_eval_le`, `le_measureReal_le_abs_eval`: the two bounds.
* `exists_forall_measureReal_le_abs_eval_le_iff`: a bound `C exp (-(ρ / K) ^ (1 / θ))` holds if and
  only if `d / 2 ≤ θ` (thesis (2.19)).

## References

* J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*,
  PhD thesis, Harvard University, 2024, (2.19), after M. Vladimirova, J. Verbeek, P. Mesejo,
  J. Arbel, ICML 2019. The thesis writes `exp (-ρ ^ (1 / θ))`; a rate constant `K` is needed. The
  proof here is a union bound on the scale mixture, not the moment comparison of the source.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace NeuralNetwork.DeepLinear

local notation "γ[" ι "]" => Measure.pi fun _ : ι => gaussianReal 0 1

/-- The tail of one output coordinate, computed on the scale mixture. -/
private lemma measureReal_le_abs_eval_eq {dIn dOut : ℕ} (S : MLPShape dIn dOut) (Cw : ℝ≥0)
    {σ : ℝ → ℝ} (hσ : PosHomogeneous σ) (x : Fin dIn → ℝ) (j : Fin dOut) (ρ : ℝ) :
    ((S.gaussianInit (S.layerwiseHyperparams fun _ => ⟨0, Cw⟩)).map fun θ => S.eval σ θ x).real
        {y | ρ ≤ |y j|} =
      ((Measure.pi fun ℓ : Fin S.hiddenWidths.length => γ[Fin (S.hiddenWidths.get ℓ)]).prod
        γ[Fin dOut]).real {p | ρ ≤ √((Cw : ℝ) ^ (S.hiddenWidths.length + 1) * (𝔼 i, x i ^ 2)
          * ∏ ℓ, (𝔼 i, σ (p.1 ℓ i) ^ 2)) * |p.2 j|} := by
  have hmeas := hσ.measurable
  have hcomp : ∀ ℓ : Fin S.hiddenWidths.length, Measurable
      fun p : ((ℓ : Fin S.hiddenWidths.length) → Fin (S.hiddenWidths.get ℓ) → ℝ) ×
        (Fin dOut → ℝ) => (𝔼 i, σ (p.1 ℓ i) ^ 2) := fun ℓ =>
    Finset.measurable_expect _ fun i _ => (hmeas.comp (by fun_prop)).pow_const 2
  rw [map_eval_gaussianInit_eq_map_scaleMixture S Cw hσ,
    map_measureReal_apply (by fun_prop) (measurableSet_le measurable_const (by fun_prop))]
  simp only [Set.preimage_ofPred_eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Under a hidden layer of i.i.d. standard Gaussians, one coordinate has the standard law. -/
private lemma measurePreserving_eval_layers {κ : Type*} [Fintype κ] (n : κ → ℕ) (ℓ : κ)
    (i : Fin (n ℓ)) :
    MeasurePreserving (fun h => h ℓ i) (Measure.pi fun ℓ => γ[Fin (n ℓ)]) (gaussianReal 0 1) :=
  (measurePreserving_eval (fun _ => gaussianReal 0 1) i).comp
    (measurePreserving_eval (fun ℓ => γ[Fin (n ℓ)]) ℓ)

/-- Gaussian tail of the absolute value. -/
private lemma measureReal_le_abs_gaussianReal_le {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 1).real {u | t ≤ |u|} ≤ 2 * Real.exp (-t ^ 2 / 2) := by
  have hset : {u : ℝ | t ≤ |u|} = Set.Ici t ∪ Set.Iic (-t) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ici, Set.mem_Iic, le_abs, le_neg]
  have h1 := measureReal_Ici_gaussianReal_le 1 ht
  have h2 := measureReal_Iic_gaussianReal_le 1 (neg_nonpos.2 ht)
  rw [neg_sq] at h2
  rw [hset, two_mul]
  exact (measureReal_union_le _ _).trans (add_le_add (by simpa using h1) (by simpa using h2))

/-- A standard Gaussian exceeds `t` in either direction with probability of order at least
`exp (-t ^ 2)`. -/
private lemma le_measureReal_le_mul_gaussianReal {s t : ℝ} (hs : s * s = 1) (ht : 0 ≤ t) :
    (√(2 * Real.pi))⁻¹ / 2 * Real.exp (-1) * Real.exp (-t ^ 2) ≤
      (gaussianReal 0 1).real {u | t ≤ s * u} := by
  have hflip : (gaussianReal 0 1).real {u | t ≤ s * u} = (gaussianReal 0 1).real (Set.Ici t) := by
    rcases mul_self_eq_one_iff.1 hs with rfl | rfl
    · simp only [one_mul]
      rfl
    have h : MeasurePreserving (fun u : ℝ => -u) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
    simp only [neg_one_mul]
    exact h.measureReal_preimage (s := Set.Ici t) measurableSet_Ici.nullMeasurableSet
  have htwo : (gaussianReal 0 1).real {u | t ≤ |u|} ≤ 2 * (gaussianReal 0 1).real (Set.Ici t) := by
    have hset : {u : ℝ | t ≤ |u|} = Set.Ici t ∪ (fun u => -u) ⁻¹' Set.Ici t := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ici, Set.mem_preimage, le_abs]
    have h : MeasurePreserving (fun u : ℝ => -u) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
    rw [hset, two_mul]
    refine (measureReal_union_le _ _).trans_eq (congrArg _ ?_)
    exact h.measureReal_preimage measurableSet_Ici.nullMeasurableSet
  have hlow : gaussianPDFReal 0 1 (t + 1) ≤ (gaussianReal 0 1).real {u | t ≤ |u|} := by
    refine (gaussianPDFReal_add_one_le_measureReal_map_abs_Ioi ht).trans ?_
    rw [map_measureReal_apply continuous_abs.measurable measurableSet_Ioi]
    exact measureReal_mono fun u (hu : t < |u|) => hu.le
  have hpdf : (√(2 * Real.pi))⁻¹ * Real.exp (-1) * Real.exp (-t ^ 2) ≤
      gaussianPDFReal 0 1 (t + 1) := by
    rw [gaussianPDFReal, mul_assoc, ← Real.exp_add]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    nlinarith [sq_nonneg (t - 1)]
  rw [hflip]
  linarith

/-- The random output scale is at most `√c (M t) ^ depth` when every hidden preactivation is at
most `t` in absolute value. -/
private lemma sqrt_mul_prod_normalizedEnergy_le {κ : Type*} [Fintype κ] {ι : κ → Type*}
    [∀ k, Fintype (ι k)] {σ : ℝ → ℝ} (hσ : PosHomogeneous σ) {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (h : (k : κ) → ι k → ℝ) (hh : ∀ k i, |h k i| ≤ t) :
    √(c * ∏ k, (𝔼 i, σ (h k i) ^ 2)) ≤
      √c * ((|σ 1| + |σ (-1)|) * t) ^ Fintype.card κ := by
  set M := |σ 1| + |σ (-1)| with hM
  have hM0 : 0 ≤ M := by positivity
  have hen : ∀ k, (𝔼 i, σ (h k i) ^ 2) ≤ (M * t) ^ 2 := fun k => by
    have hi : ∀ i, σ (h k i) ^ 2 ≤ (M * t) ^ 2 := fun i => by
      refine sq_le_sq.2 ((hσ.abs_le _).trans ?_)
      rw [abs_of_nonneg (mul_nonneg hM0 ht)]
      exact mul_le_mul_of_nonneg_left (hh k i) hM0
    rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul _ ((Fintype.card _ : ℕ) : ℝ), inv_mul_eq_div]
    refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
    exact (Finset.sum_le_card_nsmul _ _ _ fun i _ => hi i).trans_eq (by simp [mul_comm])
  rw [Real.sqrt_mul hc]
  refine mul_le_mul_of_nonneg_left ((Real.sqrt_le_left (by positivity)).2 ?_) (Real.sqrt_nonneg _)
  refine (Finset.prod_le_prod₀ (fun k _ => (Finset.expect_nonneg fun _ _ => sq_nonneg _)) fun k _
    => hen k).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, ← pow_mul, ← pow_mul, mul_comm 2]

/-- The random output scale is large when one preactivation of every hidden layer is large. -/
private lemma le_sqrt_mul_prod_normalizedEnergy {κ : Type*} [Fintype κ] {ι : κ → Type*}
    [∀ k, Fintype (ι k)] {σ : ℝ → ℝ} (hσ : PosHomogeneous σ) {c s t : ℝ} (hc : 0 ≤ c)
    (hs : s * s = 1) (ht : 0 ≤ t) (h : (k : κ) → ι k → ℝ) (i : (k : κ) → ι k)
    (hi : ∀ k, t ≤ s * h k (i k)) :
    √c * ∏ k, t * (|σ s| / √(Fintype.card (ι k))) ≤ √(c * ∏ k, (𝔼 i, σ (h k i) ^ 2)) := by
  have hen : ∀ k, (t * (|σ s| / √(Fintype.card (ι k)))) ^ 2 ≤ (𝔼 i, σ (h k i) ^ 2) :=
    fun k => by
      set u := h k (i k) with hu
      have hσu : σ u = s * u * σ s := by
        rw [← hσ.map_mul_of_nonneg (ht.trans (hi k)), mul_right_comm, hs, one_mul]
      have hle : (t * |σ s|) ^ 2 ≤ σ u ^ 2 := by
        rw [hσu, mul_pow, mul_pow (s * u), sq_abs]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht (hi k) 2) (sq_nonneg _)
      rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul _ ((Fintype.card _ : ℕ) : ℝ),
        ← mul_div_assoc, div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        inv_mul_eq_div]
      refine div_le_div_of_nonneg_right (hle.trans ?_) (Nat.cast_nonneg _)
      exact Finset.single_le_sum (f := fun j => (σ ∘ h k) j ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ (i k))
  rw [Real.sqrt_mul hc]
  refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (Real.sqrt_nonneg _)
  rw [← Finset.prod_pow]
  exact Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun k _ => hen k

/-- Union bound: some hidden preactivation or the chosen output coordinate exceeds `t`. -/
private lemma measureReal_iUnion_le_abs_coord_le {κ : Type*} [Fintype κ] (n : κ → ℕ) {dOut : ℕ}
    (j : Fin dOut) {t : ℝ} (ht : 0 ≤ t) :
    ((Measure.pi fun ℓ => γ[Fin (n ℓ)]).prod γ[Fin dOut]).real
        ((⋃ q : Σ ℓ, Fin (n ℓ), (fun p => p.1 q.1 q.2) ⁻¹' {u | t ≤ |u|}) ∪
          (fun p => p.2 j) ⁻¹' {u | t ≤ |u|}) ≤
      2 * (∑ ℓ, (n ℓ : ℝ) + 1) * Real.exp (-t ^ 2 / 2) := by
  have hset : MeasurableSet {u : ℝ | t ≤ |u|} :=
    measurableSet_le measurable_const (by fun_prop)
  refine (measureReal_union_le _ _).trans ?_
  have hE : ∀ q : Σ ℓ, Fin (n ℓ), ((Measure.pi fun ℓ => γ[Fin (n ℓ)]).prod γ[Fin dOut]).real
      ((fun p => p.1 q.1 q.2) ⁻¹' {u | t ≤ |u|}) ≤ 2 * Real.exp (-t ^ 2 / 2) := fun q => by
    have h := (measurePreserving_eval_layers n q.1 q.2).comp
      (measurePreserving_fst (μ := Measure.pi fun ℓ => γ[Fin (n ℓ)]) (ν := γ[Fin dOut]))
    exact (h.measureReal_preimage hset.nullMeasurableSet).trans_le
      (measureReal_le_abs_gaussianReal_le ht)
  have hF : ((Measure.pi fun ℓ => γ[Fin (n ℓ)]).prod γ[Fin dOut]).real
      ((fun p => p.2 j) ⁻¹' {u | t ≤ |u|}) ≤ 2 * Real.exp (-t ^ 2 / 2) := by
    have h := (measurePreserving_eval (fun _ : Fin dOut => gaussianReal 0 1) j).comp
      (measurePreserving_snd (μ := Measure.pi fun ℓ => γ[Fin (n ℓ)]) (ν := γ[Fin dOut]))
    exact (h.measureReal_preimage hset.nullMeasurableSet).trans_le
      (measureReal_le_abs_gaussianReal_le ht)
  refine (add_le_add ((measureReal_iUnion_fintype_le _).trans
    (Finset.sum_le_sum fun q _ => hE q)) hF).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_sigma, nsmul_eq_mul]
  simp only [Fintype.card_fin, Nat.cast_sum]
  ring

/-- Independence: one preactivation of every hidden layer and the chosen output coordinate are all
large. -/
private lemma pow_le_measureReal_pi_coord {κ : Type*} [Fintype κ] (n : κ → ℕ)
    (i : (ℓ : κ) → Fin (n ℓ)) {dOut : ℕ} (j : Fin dOut) {s t a : ℝ} (hs : s * s = 1)
    (ha : 0 ≤ a) (haI : a ≤ (gaussianReal 0 1).real {u | t ≤ s * u}) :
    a ^ (Fintype.card κ + 1) ≤
      ((Measure.pi fun ℓ => γ[Fin (n ℓ)]).prod γ[Fin dOut]).real
        ((Set.pi Set.univ fun ℓ => (fun g : Fin (n ℓ) → ℝ => g (i ℓ)) ⁻¹' {u | t ≤ s * u}) ×ˢ
          ((fun g : Fin dOut → ℝ => g j) ⁻¹' {u | t ≤ |u|})) := by
  have haJ : a ≤ (gaussianReal 0 1).real {u | t ≤ |u|} := by
    refine haI.trans (measureReal_mono fun u (hu : t ≤ s * u) => hu.trans ?_)
    refine (le_abs_self _).trans_eq ?_
    rcases mul_self_eq_one_iff.1 hs with rfl | rfl <;> simp
  have hcoord : ∀ ℓ, (γ[Fin (n ℓ)]
      ((fun g : Fin (n ℓ) → ℝ => g (i ℓ)) ⁻¹' {u | t ≤ s * u})).toReal =
      (gaussianReal 0 1).real {u | t ≤ s * u} := fun ℓ =>
    (measurePreserving_eval _ _).measureReal_preimage
      (measurableSet_le measurable_const
        (by fun_prop : Measurable fun u => s * u)).nullMeasurableSet
  have hout : (γ[Fin dOut]).real ((fun g => g j) ⁻¹' {u | t ≤ |u|}) =
      (gaussianReal 0 1).real {u | t ≤ |u|} :=
    (measurePreserving_eval _ _).measureReal_preimage
      (measurableSet_le measurable_const
        (by fun_prop : Measurable fun u : ℝ => |u|)).nullMeasurableSet
  rw [measureReal_prod_prod, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, pow_succ]
  simp_rw [hcoord]
  rw [hout, Finset.prod_const, Finset.card_univ]
  exact mul_le_mul (pow_le_pow_left₀ ha haI _) haJ ha (by positivity)

/-- **Upper tail bound** for one output coordinate of a network with positively homogeneous
activation, at all finite widths. -/
theorem measureReal_le_abs_eval_le {dIn dOut : ℕ} (S : MLPShape dIn dOut) (Cw : ℝ≥0)
    {σ : ℝ → ℝ} (hσ : PosHomogeneous σ) (x : Fin dIn → ℝ) (j : Fin dOut) :
    ∃ K : ℝ, 0 < K ∧ ∀ ρ, 0 ≤ ρ →
      ((S.gaussianInit (S.layerwiseHyperparams fun _ => ⟨0, Cw⟩)).map fun θ => S.eval σ θ x).real
          {y | ρ ≤ |y j|} ≤
        2 * (∑ ℓ : Fin S.hiddenWidths.length, (S.hiddenWidths.get ℓ : ℝ) + 1) *
          Real.exp (-(ρ / K) ^ (2 / (S.hiddenWidths.length + 1 : ℝ)) / 2) := by
  set d := S.hiddenWidths.length with hd
  set c := (Cw : ℝ) ^ (d + 1) * (𝔼 i, x i ^ 2) with hc
  set M := |σ 1| + |σ (-1)| with hM
  have hc0 : 0 ≤ c := mul_nonneg (by positivity) (Finset.expect_nonneg fun _ _ => sq_nonneg _)
  have hM0 : 0 ≤ M := by positivity
  refine ⟨√c * M ^ d + 1, by positivity, fun ρ hρ => ?_⟩
  set K := √c * M ^ d + 1 with hK
  have hK0 : 0 < K := by positivity
  set t := (ρ / K) ^ (((d + 1 : ℕ) : ℝ)⁻¹) with ht
  have ht0 : 0 ≤ t := by positivity
  have htd : K * t ^ (d + 1) = ρ := by
    rw [ht, Real.rpow_inv_natCast_pow (by positivity) d.succ_ne_zero, mul_div_cancel₀ _ hK0.ne']
  have htsq : t ^ 2 = (ρ / K) ^ (2 / (d + 1 : ℝ)) := by
    rw [ht, ← Real.rpow_mul_natCast (by positivity)]
    congr 1
    push_cast
    ring
  rw [← htsq]
  have hN : (0 : ℝ) ≤ ∑ ℓ : Fin d, (S.hiddenWidths.get ℓ : ℝ) := by positivity
  rcases hρ.eq_or_lt with h0 | h0
  · have : t = 0 := by
      rw [ht, ← h0, zero_div, Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.2 d.succ_ne_zero))]
    rw [this, show Real.exp (-(0 : ℝ) ^ 2 / 2) = 1 by norm_num]
    exact measureReal_le_one.trans (by linarith)
  have htpos : 0 < t := by
    rw [ht]
    exact Real.rpow_pos_of_pos (div_pos h0 hK0) _
  refine (measureReal_le_abs_eval_eq S Cw hσ x j ρ).trans_le ?_
  have hcover : {p : ((ℓ : Fin d) → Fin (S.hiddenWidths.get ℓ) → ℝ) × (Fin dOut → ℝ) |
      ρ ≤ √(c * ∏ ℓ, (𝔼 i, σ (p.1 ℓ i) ^ 2)) * |p.2 j|} ⊆
      (⋃ q : Σ ℓ : Fin d, Fin (S.hiddenWidths.get ℓ), (fun p => p.1 q.1 q.2) ⁻¹' {u | t ≤ |u|}) ∪
        (fun p => p.2 j) ⁻¹' {u | t ≤ |u|} := by
    intro p hp
    by_contra hcon
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq,
      not_or, not_exists, not_le] at hcon
    have hsqrt := sqrt_mul_prod_normalizedEnergy_le hσ hc0 ht0 p.1 fun ℓ i => (hcon.1 ⟨ℓ, i⟩).le
    rw [Fintype.card_fin, ← hM] at hsqrt
    have hlt : √(c * ∏ ℓ, (𝔼 i, σ (p.1 ℓ i) ^ 2)) * |p.2 j| < ρ := by
      refine (mul_le_mul hsqrt hcon.2.le (abs_nonneg _) (by positivity)).trans_lt ?_
      rw [← htd, mul_pow, mul_assoc, mul_assoc, ← pow_succ, ← mul_assoc]
      exact mul_lt_mul_of_pos_right (by rw [hK]; linarith) (pow_pos htpos _)
    exact absurd hp (not_le.2 hlt)
  exact (measureReal_mono hcover).trans (measureReal_iUnion_le_abs_coord_le _ j ht0)

/-- **Lower tail bound**: for a nonzero activation and output scale, the tail of one output
coordinate is at least `A exp (-B ρ ^ (2 / d))`. -/
theorem le_measureReal_le_abs_eval {dIn dOut : ℕ} (S : MLPShape dIn dOut) {Cw : ℝ≥0}
    (hCw : Cw ≠ 0) {σ : ℝ → ℝ} (hσ : PosHomogeneous σ) (hσ0 : σ ≠ 0) {x : Fin dIn → ℝ}
    (hx : (𝔼 i, x i ^ 2) ≠ 0) (hw : ∀ n ∈ S.hiddenWidths, 0 < n) (j : Fin dOut) :
    ∃ A B : ℝ, 0 < A ∧ ∀ ρ, 0 ≤ ρ →
      A * Real.exp (-(B * ρ ^ (2 / (S.hiddenWidths.length + 1 : ℝ)))) ≤
        ((S.gaussianInit (S.layerwiseHyperparams fun _ => ⟨0, Cw⟩)).map fun θ => S.eval σ θ x).real
          {y | ρ ≤ |y j|} := by
  obtain ⟨s, hs, hσs⟩ : ∃ s : ℝ, s * s = 1 ∧ σ s ≠ 0 := by
    by_contra! h
    refine hσ0 (funext fun u => abs_nonpos_iff.1 ((hσ.abs_le u).trans_eq ?_))
    rw [h 1 (by norm_num), h (-1) (by norm_num), abs_zero, add_zero, zero_mul]
  set d := S.hiddenWidths.length with hd
  set c := (Cw : ℝ) ^ (d + 1) * (𝔼 i, x i ^ 2) with hc
  have hc0 : 0 < c := mul_pos (pow_pos (by positivity) _)
    ((Finset.expect_nonneg fun _ _ => sq_nonneg _).lt_of_ne' hx)
  have hn : ∀ ℓ : Fin d, 0 < S.hiddenWidths.get ℓ := fun ℓ => hw _ (List.get_mem _ ℓ)
  set K := √c * ∏ ℓ : Fin d, |σ s| / √(S.hiddenWidths.get ℓ) with hK
  have hK0 : 0 < K := mul_pos (Real.sqrt_pos.2 hc0) (Finset.prod_pos fun ℓ _ =>
    div_pos (abs_pos.2 hσs) (Real.sqrt_pos.2 (Nat.cast_pos.2 (hn ℓ))))
  set φ := (√(2 * Real.pi))⁻¹ / 2 with hφ
  have hφ0 : 0 < φ := by positivity
  refine ⟨(φ * Real.exp (-1)) ^ (d + 1), (d + 1) * (K⁻¹) ^ (2 / (d + 1 : ℝ)),
    by positivity, fun ρ hρ => ?_⟩
  set t := (ρ / K) ^ (((d + 1 : ℕ) : ℝ)⁻¹) with ht
  have ht0 : 0 ≤ t := by positivity
  have htd : K * t ^ (d + 1) = ρ := by
    rw [ht, Real.rpow_inv_natCast_pow (by positivity) d.succ_ne_zero, mul_div_cancel₀ _ hK0.ne']
  have htsq : t ^ 2 = (K⁻¹) ^ (2 / (d + 1 : ℝ)) * ρ ^ (2 / (d + 1 : ℝ)) := by
    rw [← Real.mul_rpow (by positivity) hρ, inv_mul_eq_div, ht,
      ← Real.rpow_mul_natCast (by positivity)]
    congr 1
    push_cast
    ring
  -- the event that every factor is at least `t`
  have hsub : (Set.pi Set.univ fun ℓ : Fin d =>
        (fun g : Fin (S.hiddenWidths.get ℓ) → ℝ => g ⟨0, hn ℓ⟩) ⁻¹' {u | t ≤ s * u}) ×ˢ
        ((fun g : Fin dOut → ℝ => g j) ⁻¹' {u | t ≤ |u|}) ⊆
      {p | ρ ≤ √(c * ∏ ℓ, (𝔼 i, σ (p.1 ℓ i) ^ 2)) * |p.2 j|} := by
    rintro ⟨h, g⟩ ⟨h1, h2⟩
    have h1' : ∀ ℓ : Fin d, t ≤ s * h ℓ ⟨0, hn ℓ⟩ := fun ℓ => h1 ℓ trivial
    have hsqrt := le_sqrt_mul_prod_normalizedEnergy hσ hc0.le hs ht0 h (fun ℓ => ⟨0, hn ℓ⟩) h1'
    simp only [Fintype.card_fin] at hsqrt
    refine le_trans (le_of_eq ?_) (mul_le_mul hsqrt h2 ht0 (Real.sqrt_nonneg _))
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← htd, hK]
    ring
  refine le_trans (le_trans (le_trans (le_of_eq ?_)
    (pow_le_measureReal_pi_coord _ (fun ℓ => ⟨0, hn ℓ⟩) j hs (by positivity)
      (le_measureReal_le_mul_gaussianReal hs ht0))) (measureReal_mono hsub))
    (measureReal_le_abs_eval_eq S Cw hσ x j ρ).ge
  rw [Fintype.card_fin, ← hφ, mul_pow (φ * Real.exp (-1)), ← Real.exp_natCast_mul, htsq]
  congr 2
  push_cast
  ring

/-- **The optimal sub-Weibull tail parameter of the prior** (thesis (2.19)). For a network of depth
`d` with nonzero homogeneous activation, one output coordinate satisfies
`ℙ(|y_j| ≥ ρ) ≤ C exp (-(ρ / K) ^ (1 / θ))` for some constants if and only if `d / 2 ≤ θ`. -/
theorem exists_forall_measureReal_le_abs_eval_le_iff {dIn dOut : ℕ} (S : MLPShape dIn dOut)
    {Cw : ℝ≥0} (hCw : Cw ≠ 0) {σ : ℝ → ℝ} (hσ : PosHomogeneous σ) (hσ0 : σ ≠ 0)
    {x : Fin dIn → ℝ} (hx : (𝔼 i, x i ^ 2) ≠ 0) (hw : ∀ n ∈ S.hiddenWidths, 0 < n)
    (j : Fin dOut) {θ : ℝ} (hθ : 0 < θ) :
    (∃ C K : ℝ, 0 < K ∧ ∀ ρ, 0 ≤ ρ →
      ((S.gaussianInit (S.layerwiseHyperparams fun _ => ⟨0, Cw⟩)).map fun w => S.eval σ w x).real
          {y | ρ ≤ |y j|} ≤ C * Real.exp (-(ρ / K) ^ (1 / θ))) ↔
      (S.hiddenWidths.length + 1 : ℝ) / 2 ≤ θ := by
  set r := 2 / (S.hiddenWidths.length + 1 : ℝ) with hr
  obtain ⟨K, hK, hup⟩ := measureReal_le_abs_eval_le S Cw hσ x j
  obtain ⟨A, B, hA, hlow⟩ := le_measureReal_le_abs_eval S hCw hσ hσ0 hx hw j
  rw [Real.exists_forall_le_mul_exp_neg_rpow_iff (r := r) (a := (K⁻¹) ^ r / 2) (A := A) (B := B)
    (C₁ := 2 * (∑ ℓ : Fin S.hiddenWidths.length, (S.hiddenWidths.get ℓ : ℝ) + 1))
    (by positivity) (by positivity) (by positivity) hA (fun ρ hρ => (hup ρ hρ).trans_eq ?_) hlow,
    hr, div_le_div_iff₀ hθ (by positivity), div_le_iff₀ two_pos, one_mul, mul_comm θ]
  rw [← hr, div_eq_inv_mul ρ, Real.mul_rpow (by positivity) hρ]
  congr 2
  ring

end NeuralNetwork.DeepLinear

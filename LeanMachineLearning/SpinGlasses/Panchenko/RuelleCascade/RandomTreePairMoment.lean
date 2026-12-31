/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.PrefixSecondMoment
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.FiniteProduct
import LeanMachineLearning.ForMathlib.Order.MonotoneExtension
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
public import TauCeti.MeasureTheory.Integral.Bind
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiSum
import LeanMachineLearning.ForMathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Pair moments of path labels on a random tree

Replicas are sampled from a random measure `G a` on the leaves `Fin r → ℕ` of a tree of depth `r`,
and the children of every vertex carry independent labels of law `τ`, one component for each field
`i ∈ ι`. For bounded measurable functions `H i` of the labels along a path, the product over a set
`s` of fields of the values of `H i` at two replicas has the mean `∏ i ∈ s, d i`, where `d i` is the
prefix second moment of `H i` at the overlap of the two replicas.

If the function `H (t i)` of the field `i` depends on an independent random type `t i` with the law
`ν`, then the mean is `d ^ |s|`, where `d` is the average over the types of the prefix second
moments. So one nondecreasing function of the overlap gives the moments for all sets `s`. This is
the cascade form of the restored pair moments used for Proposition 6.2 of the Ising perceptron
notes, where all types are equal.

## Main results

* `SpinGlasses.integral_integral_prod_labelLaw_pi_pair_eq`,
  `SpinGlasses.integral_integral_prod_labelLaw_pi_visit_eq`: products at two replicas and at one
  replica, for given functions of the fields.
* `SpinGlasses.exists_monotone_integral_prod_labelLaw_pi_pair_eq`: products at two replicas for
  random types, as moments of one nondecreasing function of the overlap.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function

namespace SpinGlasses

variable {E : Type*} [MeasurableSpace E] (τ : Measure E) [IsProbabilityMeasure τ]
  {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]

/-- **Restored pair moments on a random tree.** Sample replicas from a random measure `G a` on the
leaves of depth `r`, and label the children of all vertices independently with the law `τ`, with
one independent component for each field `i ∈ ι`. For bounded measurable functions `H i` of the
labels on a path, the weighted pair moment `∏_{i ∈ s} H i (labels to σ k) H i (labels to σ k')` has
the mean `∏_{i ∈ s} d i (σ k ∧ σ k')`, where `d i` is the prefix second moment of `H i`. The weight
`D` is any function of the number of common vertices. -/
theorem integral_integral_prod_labelLaw_pi_pair_eq {A : Type*} [MeasurableSpace A] {P : Measure A}
    [IsProbabilityMeasure P] {r : ℕ} {G : A → Measure (Fin r → ℕ)} [∀ a, IsProbabilityMeasure (G a)]
    (hG : Measurable G) {K ι : Type*} [Fintype K] [Fintype ι] (k k' : K) (D : Fin (r + 1) → ℝ)
    {H : ι → (Fin r → E) → ℝ} (hH : ∀ i, Measurable (H i)) {M : ℝ} (hM : ∀ i x, |H i x| ≤ M)
    (s : Finset ι) :
    ∫ z, ∫ σ : K → Fin r → ℕ, D (Fin.prefixOverlap (σ k) (σ k')) *
        ∏ i ∈ s, H i (fun p => leafLabel z.2 (σ k) p i) * H i (fun p => leafLabel z.2 (σ k') p i)
        ∂Measure.pi (fun _ => G z.1) ∂(P.prod labelLaw(fun _ => Measure.pi fun _ : ι => τ)) =
      ∫ a, ∫ σ : K → Fin r → ℕ, D (Fin.prefixOverlap (σ k) (σ k')) *
        ∏ i ∈ s, prefixSecondMoment τ r (H i) (Fin.prefixOverlap (σ k) (σ k'))
        ∂Measure.pi (fun _ => G a) ∂P := by
  have hDb (j : Fin (r + 1)) : |D j| ≤ ∑ j', |D j'| :=
    Finset.single_le_sum (f := fun j' => |D j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have hlab (α : Fin r → ℕ) (i : ι) : Measurable fun x : (Σ p : ℕ, Fin p → ℕ) → ℕ → ι → E =>
      H i (fun p => leafLabel x α p i) := (hH i).comp (by simp only [leafLabel_def]; fun_prop)
  have hFm : StronglyMeasurable (uncurry fun (x : (Σ p : ℕ, Fin p → ℕ) → ℕ → ι → E)
      (σ : K → Fin r → ℕ) => D (Fin.prefixOverlap (σ k) (σ k')) *
        ∏ i ∈ s, H i (fun p => leafLabel x (σ k) p i) * H i (fun p => leafLabel x (σ k') p i)) :=
    (measurable_from_prod_countable_left fun σ => by
      dsimp only [uncurry]
      exact measurable_const.mul (Finset.measurable_fun_prod _ fun i _ =>
        (hlab (σ k) i).mul (hlab (σ k') i))).stronglyMeasurable
  rw [integral_prod_integral_eq_integral_integral_integral
    (Measure.measurable_pi_family fun _ => hG) hFm
    (C := (∑ j, |D j|) * ∏ _i ∈ s, M * M) fun x σ => ?_]
  · refine integral_congr_ae (.of_forall fun a => ?_)
    exact integral_integral_labelLaw_pi_pair_eq_prefixSecondMoment τ
      (Measure.pi fun _ : K => G a) s (measurable_pi_apply k) (measurable_pi_apply k')
      (D := fun σ : K → Fin r → ℕ => D (Fin.prefixOverlap (σ k) (σ k')))
      (measurable_of_countable _) (fun σ => hDb _) hH hM
  rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
  refine mul_le_mul (hDb _) (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_)
    (Finset.prod_nonneg fun _ _ => abs_nonneg _) ((abs_nonneg _).trans (hDb 0))
  exact abs_mul_le_mul_of_abs_le (hM _ _) (hM _ _)

/-- **Restored one-visit moments on a random tree.** In the setting of
`integral_integral_prod_labelLaw_pi_pair_eq`, the product over a set `s` of fields of
`H i` at one sampled leaf has the mean `∏_{i ∈ s} ∫ H i dτ^r`, whatever the random measure on the
leaves. -/
theorem integral_integral_prod_labelLaw_pi_visit_eq {A : Type*} [MeasurableSpace A]
    {P : Measure A} [IsProbabilityMeasure P] {r : ℕ} {G : A → Measure (Fin r → ℕ)}
    [∀ a, IsProbabilityMeasure (G a)] (hG : Measurable G) {K ι : Type*} [Fintype K] [Fintype ι]
    (k : K) {H : ι → (Fin r → E) → ℝ} (hH : ∀ i, Measurable (H i)) {M : ℝ}
    (hM : ∀ i x, |H i x| ≤ M) (s : Finset ι) :
    ∫ z, ∫ σ : K → Fin r → ℕ, ∏ i ∈ s, H i (fun p => leafLabel z.2 (σ k) p i)
        ∂Measure.pi (fun _ => G z.1) ∂(P.prod labelLaw(fun _ => Measure.pi fun _ : ι => τ)) =
      ∏ i ∈ s, ∫ y, H i y ∂Measure.pi (fun _ : Fin r => τ) := by
  have hlab (α : Fin r → ℕ) (i : ι) : Measurable fun x : (Σ p : ℕ, Fin p → ℕ) → ℕ → ι → E =>
      H i (fun p => leafLabel x α p i) := (hH i).comp (by simp only [leafLabel_def]; fun_prop)
  have hFm : StronglyMeasurable (uncurry fun (x : (Σ p : ℕ, Fin p → ℕ) → ℕ → ι → E)
      (σ : K → Fin r → ℕ) => ∏ i ∈ s, H i (fun p => leafLabel x (σ k) p i)) :=
    (measurable_from_prod_countable_left fun σ => by
      dsimp only [uncurry]
      exact Finset.measurable_fun_prod _ fun i _ => hlab (σ k) i).stronglyMeasurable
  rw [integral_prod_integral_eq_integral_integral_integral
    (Measure.measurable_pi_family fun _ => hG) hFm (C := ∏ _i ∈ s, M) fun x σ => ?_]
  · have hpt (a : A) := integral_integral_labelLaw_pi_visit_eq_prod_integral τ
      (Measure.pi fun _ : K => G a) s (measurable_pi_apply k) (D := fun _ => 1) measurable_const
      (C := 1) (fun _ => by simp) hH hM
    simp only [one_mul, integral_const, probReal_univ, one_smul] at hpt
    simp only [hpt, integral_const, probReal_univ, one_smul]
  rw [Real.norm_eq_abs, Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hM _ _

/-- **Restored pair moments for random types.** In the setting of
`integral_integral_prod_labelLaw_pi_pair_eq`, let the function of the field `i` be `H (t i)`, for
independent types `t i` with the law `ν`. The mean of the pair moment over the types is the power
`|s|` of the mean over the types of the prefix second moment. -/
theorem integral_integral_integral_prod_labelLaw_pi_pair_eq {A : Type*} [MeasurableSpace A]
    {P : Measure A} [IsProbabilityMeasure P] {r : ℕ} {G : A → Measure (Fin r → ℕ)}
    [∀ a, IsProbabilityMeasure (G a)] (hG : Measurable G) {K ι : Type*} [Fintype K] [Fintype ι]
    (k k' : K) (D : Fin (r + 1) → ℝ) {H : Θ → (Fin r → E) → ℝ} (hH : Measurable (uncurry H))
    {M : ℝ} (hM : ∀ θ x, |H θ x| ≤ M) (s : Finset ι) :
    ∫ t : ι → Θ, ∫ z, ∫ σ : K → Fin r → ℕ, D (Fin.prefixOverlap (σ k) (σ k')) * ∏ i ∈ s,
        H (t i) (fun p => leafLabel z.2 (σ k) p i) * H (t i) (fun p => leafLabel z.2 (σ k') p i)
        ∂Measure.pi (fun _ => G z.1) ∂(P.prod labelLaw(fun _ => Measure.pi fun _ : ι => τ))
        ∂(Measure.pi fun _ => ν) =
      ∫ a, ∫ σ : K → Fin r → ℕ, D (Fin.prefixOverlap (σ k) (σ k')) *
        (∫ θ, prefixSecondMoment τ r (H θ) (Fin.prefixOverlap (σ k) (σ k')) ∂ν) ^ s.card
        ∂Measure.pi (fun _ => G a) ∂P := by
  have hDb (j : Fin (r + 1)) : ‖D j‖ ≤ ∑ j', ‖D j'‖ :=
    Finset.single_le_sum (f := fun j' => ‖D j'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  have hmom (θ : Θ) (j : Fin (r + 1)) : ‖prefixSecondMoment τ r (H θ) j‖ ≤ M ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (prefixSecondMoment_nonneg τ r _ j)]
    exact prefixSecondMoment_le τ (hM θ) j
  have hm := measurable_prefixSecondMoment τ hH
  have hGK := Measure.measurable_pi_family fun _ : K => hG
  have : IsProbabilityMeasure (P.bind fun a => Measure.pi fun _ : K => G a) :=
    isProbabilityMeasure_bind hGK.aemeasurable (.of_forall fun _ => inferInstance)
  let F (t : ι → Θ) (σ : K → Fin r → ℕ) : ℝ := D (Fin.prefixOverlap (σ k) (σ k')) *
    ∏ i ∈ s, prefixSecondMoment τ r (H (t i)) (Fin.prefixOverlap (σ k) (σ k'))
  have hF (t : ι → Θ) (σ : K → Fin r → ℕ) : ‖F t σ‖ ≤ (∑ j, ‖D j‖) * ∏ _i ∈ s, M ^ 2 := by
    rw [norm_mul, norm_prod]
    exact mul_le_mul (hDb _) (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hmom _ _)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans (hDb 0))
  have hFm : Measurable (uncurry F) := measurable_from_prod_countable_left fun σ => by
    dsimp only [uncurry, F]
    exact measurable_const.mul (Finset.measurable_fun_prod s fun i _ =>
      (hm (Fin.prefixOverlap (σ k) (σ k'))).comp (measurable_pi_apply i))
  have hint (t : ι → Θ) : ∫ a, ∫ σ, F t σ ∂Measure.pi (fun _ => G a) ∂P =
      ∫ σ, F t σ ∂P.bind fun a => Measure.pi fun _ : K => G a :=
    (Measure.integral_bind hGK.aemeasurable (.of_bound
      (measurable_of_countable _).aestronglyMeasurable _ (.of_forall (hF t)))).symm
  refine (integral_congr_ae (.of_forall fun t : ι → Θ =>
    (integral_integral_prod_labelLaw_pi_pair_eq τ hG k k' D (H := fun i => H (t i))
      (fun i => hH.comp measurable_prodMk_left) (fun i => hM _) s).trans
        (hint t))).trans ((integral_integral_swap (.of_bound hFm.aestronglyMeasurable _
          (.of_forall fun p => hF p.1 p.2))).trans ?_)
  refine (integral_congr_ae (.of_forall fun σ => (integral_const_mul _ _).trans (congrArg _
    ((TauCeti.integral_finset_prod_eq_prod (μ := fun _ : ι => ν) s
      fun _ θ => prefixSecondMoment τ r (H θ) _).trans
      (Finset.prod_const _))))).trans ?_
  refine Measure.integral_bind hGK.aemeasurable (.of_bound
    (measurable_of_countable _).aestronglyMeasurable ((∑ j, ‖D j‖) * (M ^ 2) ^ s.card)
      (.of_forall fun σ => ?_))
  rw [norm_mul, norm_pow]
  exact mul_le_mul (hDb _) (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_integral_le_of_norm_le_const (.of_forall fun θ => hmom θ _)).trans_eq (by simp)) _)
      (by positivity) ((norm_nonneg _).trans (hDb 0))

/-- **Restored one-visit moments for random types.** In the setting of
`integral_integral_integral_prod_labelLaw_pi_pair_eq`, the product over a set `s` of fields of
`H (t i)` at one sampled leaf has the mean `(∫∫ H θ y dτ^r(y) dν(θ)) ^ |s|`. -/
theorem integral_integral_integral_prod_labelLaw_pi_visit_eq {A : Type*} [MeasurableSpace A]
    {P : Measure A} [IsProbabilityMeasure P] {r : ℕ} {G : A → Measure (Fin r → ℕ)}
    [∀ a, IsProbabilityMeasure (G a)] (hG : Measurable G) {K ι : Type*} [Fintype K] [Fintype ι]
    (k : K) {H : Θ → (Fin r → E) → ℝ} (hH : Measurable (uncurry H)) {M : ℝ}
    (hM : ∀ θ x, |H θ x| ≤ M) (s : Finset ι) :
    ∫ t : ι → Θ, ∫ z, ∫ σ : K → Fin r → ℕ, ∏ i ∈ s, H (t i) (fun p => leafLabel z.2 (σ k) p i)
        ∂Measure.pi (fun _ => G z.1) ∂(P.prod labelLaw(fun _ => Measure.pi fun _ : ι => τ))
        ∂(Measure.pi fun _ => ν) =
      (∫ θ, ∫ y, H θ y ∂Measure.pi (fun _ : Fin r => τ) ∂ν) ^ s.card := by
  refine (integral_congr_ae (.of_forall fun t : ι → Θ =>
    integral_integral_prod_labelLaw_pi_visit_eq τ hG k
    (H := fun i => H (t i)) (fun i => hH.comp measurable_prodMk_left) (fun i => hM _) s)).trans ?_
  exact (TauCeti.integral_finset_prod_eq_prod (μ := fun _ : ι => ν) s
    fun _ θ => ∫ y, H θ y ∂Measure.pi (fun _ : Fin r => τ)).trans (Finset.prod_const _)

/-- **Restored pair moments as a monotone function of the overlap.** In the setting of
`integral_integral_integral_prod_labelLaw_pi_pair_eq`, let the overlap of two leaves be `q` of
the number of their common vertices, with `q` strictly increasing. There is one nondecreasing `φ`
with values in
`[0, M ^ 2]`, not depending on the weight `D` or the set `s`, such that the restored pair moment
weighted by `D` of the overlap is `∫ D(x) φ(x) ^ |s|` against the law of the overlap of two
replicas. For two visits of the same replica the moment is `D(q r) φ(q r) ^ |s|`. On the overlap
values, `φ` is the mean over the types of the prefix second moment of `H θ`. -/
theorem exists_monotone_integral_prod_labelLaw_pi_pair_eq {A : Type*} [MeasurableSpace A]
    {P : Measure A} [IsProbabilityMeasure P] {r : ℕ} {G : A → Measure (Fin r → ℕ)}
    [∀ a, IsProbabilityMeasure (G a)] (hG : Measurable G) {q : ℕ → ℝ}
    (hq : StrictMonoOn q (Iic r)) {H : Θ → (Fin r → E) → ℝ} (hH : Measurable (uncurry H))
    {M : ℝ} (hM : ∀ θ x, |H θ x| ≤ M) (ι : Type*) [Fintype ι] :
    ∃ φ : ℝ → ℝ, Monotone φ ∧ (∀ x, φ x ∈ Icc 0 (M ^ 2)) ∧
      ∀ D : ℝ → ℝ, Measurable D → (∃ C, ∀ x, |D x| ≤ C) → ∀ s : Finset ι,
        ∫ t : ι → Θ, ∫ z, ∫ σ : Fin 2 → Fin r → ℕ, D (q (Fin.prefixOverlap (σ 0) (σ 1))) *
          ∏ i ∈ s, H (t i) (fun p => leafLabel z.2 (σ 0) p i) *
            H (t i) (fun p => leafLabel z.2 (σ 1) p i)
          ∂Measure.pi (fun _ => G z.1) ∂(P.prod labelLaw(fun _ => Measure.pi fun _ : ι => τ))
          ∂(Measure.pi fun _ => ν) =
        ∫ x, D x * φ x ^ s.card ∂(((P.bind fun a => Measure.infinitePi fun _ : ℕ => G a).map
          fun σ k k' => q (Fin.prefixOverlap (σ k) (σ k'))).map fun R => R 0 1) ∧
        ∫ t : ι → Θ, ∫ z, ∫ σ : Fin 2 → Fin r → ℕ, D (q (Fin.prefixOverlap (σ 0) (σ 0))) *
          ∏ i ∈ s, H (t i) (fun p => leafLabel z.2 (σ 0) p i) *
            H (t i) (fun p => leafLabel z.2 (σ 0) p i)
          ∂Measure.pi (fun _ => G z.1) ∂(P.prod labelLaw(fun _ => Measure.pi fun _ : ι => τ))
          ∂(Measure.pi fun _ => ν) =
        D (q r) * φ (q r) ^ s.card := by
  let d (j : Fin (r + 1)) : ℝ := ∫ θ, prefixSecondMoment τ r (H θ) j ∂ν
  have hd (j : Fin (r + 1)) : Integrable (fun θ => prefixSecondMoment τ r (H θ) j) ν :=
    .of_bound (measurable_prefixSecondMoment τ hH j).aestronglyMeasurable (M ^ 2) <|
      .of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (prefixSecondMoment_nonneg τ r _ j)]
        exact prefixSecondMoment_le τ (hM θ) j
  have hd0 (j : Fin (r + 1)) : 0 ≤ d j := integral_nonneg fun θ => prefixSecondMoment_nonneg τ r _ j
  have hd1 (j : Fin (r + 1)) : d j ≤ M ^ 2 :=
    (integral_mono (hd j) (integrable_const _) fun θ => prefixSecondMoment_le τ (hM θ) j).trans_eq
      (by simp)
  have hdm : Monotone d := fun i j hij => integral_mono (hd i) (hd j) fun θ =>
    monotone_prefixSecondMoment τ (hH.comp measurable_prodMk_left) (hM θ) hij
  have hq' : StrictMono fun p : Fin (r + 1) => q p := fun a b hab =>
    hq (mem_Iic.2 (Nat.lt_succ_iff.1 a.isLt)) (mem_Iic.2 (Nat.lt_succ_iff.1 b.isLt)) hab
  obtain ⟨φ, hφ, hφq, hφv⟩ := hq'.exists_monotone_comp_eq hdm
  refine ⟨φ, hφ, fun x => ?_, fun D hD ⟨C, hC⟩ s => ⟨?_, ?_⟩⟩
  · obtain ⟨k, hk⟩ := hφv x
    rw [hk]
    exact ⟨hd0 k, hd1 k⟩
  swap
  · rw [integral_integral_integral_prod_labelLaw_pi_pair_eq τ hG 0 0 (fun p => D (q p)) hH hM s]
    simp only [Fin.prefixOverlap_self, Fin.val_last, integral_const, probReal_univ, one_smul]
    exact congrArg (fun x => D (q r) * x ^ s.card) (hφq (Fin.last r)).symm
  have hpair (k k' : ℕ) :
      Measurable fun σ : ℕ → Fin r → ℕ => q (Fin.prefixOverlap (σ k) (σ k')) :=
    (measurable_of_countable fun w : (Fin r → ℕ) × (Fin r → ℕ) =>
      q (Fin.prefixOverlap w.1 w.2)).comp
      (by fun_prop : Measurable fun σ : ℕ → Fin r → ℕ => (σ k, σ k'))
  have hT : Measurable fun (σ : ℕ → Fin r → ℕ) (k k' : ℕ) => q (Fin.prefixOverlap (σ k) (σ k')) :=
    measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun k' => hpair k k'
  rw [integral_integral_integral_prod_labelLaw_pi_pair_eq τ hG 0 1 (fun p => D (q p)) hH hM s,
    Measure.map_map (by fun_prop) hT, comp_def,
    integral_map (hpair 0 1).aemeasurable
      (hD.mul (hφ.measurable.pow_const _)).aestronglyMeasurable (f := fun x => D x * φ x ^ s.card)]
  have hb : ∀ σ : Fin 2 → Fin r → ℕ,
      ‖D (q (Fin.prefixOverlap (σ 0) (σ 1))) *
        d (Fin.prefixOverlap (σ 0) (σ 1)) ^ s.card‖ ≤ C * (M ^ 2) ^ s.card :=
    fun σ => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul (hC _) (pow_le_pow_left₀ (abs_nonneg _)
        ((abs_of_nonneg (hd0 _)).trans_le (hd1 _)) _) (by positivity) ((abs_nonneg _).trans (hC 0))
  refine (Measure.integral_bind_infinitePi_comp hG (e := fun i : Fin 2 => (i : ℕ)) Fin.val_injective
    (measurable_of_countable _).stronglyMeasurable hb).symm.trans ?_
  simp only [hφq, d]
  rfl

end SpinGlasses

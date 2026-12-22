/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.PrefixSecondMoment
public import LeanMachineLearning.ForMathlib.Order.MonotoneExtension
public import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture

/-!
# Pair moments of path labels on a random tree

Replicas are sampled from a random measure `G a` on the leaves `Fin r → ℕ` of a tree of depth `r`,
and the children of every vertex carry independent labels of law `τ`, one component for each field
`i ∈ ι`. For a bounded measurable `H` of the labels along a path, a product over a set `s` of fields
of `H` at two replicas has mean `d ^ |s|`, where `d` is the prefix second moment of `H` at the
overlap of the two replicas. This is the cascade form of the restored pair moments used for
Proposition 6.2 of the Ising perceptron notes.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function

namespace SpinGlasses

variable {E : Type*} [MeasurableSpace E] (τ : Measure E) [IsProbabilityMeasure τ]

/-- **Restored pair moments on a random tree.** Sample replicas from a random measure `G a` on the
leaves of depth `r`, and label the children of all vertices independently with the law `τ`, with
one independent component for each field `i ∈ ι`. For a bounded measurable `H` of the labels on a
path, the weighted pair moment `∏_{i ∈ s} H(labels to σ k, component i) H(labels to σ k', …)` has
the mean `d(σ k ∧ σ k') ^ |s|`, where `d` is the prefix second moment of `H`. The weight `D` is any
function of the number of common vertices. -/
theorem integral_integral_prod_labelLaw_pi_pair_eq {A : Type*} [MeasurableSpace A] {P : Measure A}
    [IsProbabilityMeasure P] {r : ℕ} {G : A → Measure (Fin r → ℕ)} [∀ a, IsProbabilityMeasure (G a)]
    (hG : Measurable G) {K ι : Type*} [Fintype K] [Fintype ι] (k k' : K) (D : Fin (r + 1) → ℝ)
    {H : (Fin r → E) → ℝ} (hH : Measurable H) {M : ℝ} (hM : ∀ x, |H x| ≤ M) (s : Finset ι) :
    ∫ z, ∫ σ : K → Fin r → ℕ, D (Fin.prefixOverlap (σ k) (σ k')) *
        ∏ i ∈ s, H (fun p => leafLabel z.2 (σ k) p i) * H (fun p => leafLabel z.2 (σ k') p i)
        ∂Measure.pi (fun _ => G z.1) ∂(P.prod labelLaw(fun _ => Measure.pi fun _ : ι => τ)) =
      ∫ a, ∫ σ : K → Fin r → ℕ, D (Fin.prefixOverlap (σ k) (σ k')) *
        prefixSecondMoment τ r H (Fin.prefixOverlap (σ k) (σ k')) ^ s.card
        ∂Measure.pi (fun _ => G a) ∂P := by
  classical
  set h : ι → (Fin r → E) → ℝ := fun i => if i ∈ s then H else fun _ => 1 with hdef
  have hh (i : ι) : Measurable (h i) := by
    simp only [hdef]; split_ifs; exacts [hH, measurable_const]
  have hhM (i : ι) (x : Fin r → E) : |h i x| ≤ if i ∈ s then M else 1 := by
    simp only [hdef]; split_ifs; exacts [hM x, by simp]
  have hF (x : (Σ p : ℕ, Fin p → ℕ) → ℕ → ι → E) (σ : K → Fin r → ℕ) :
      ∏ i ∈ s, H (fun p => leafLabel x (σ k) p i) * H (fun p => leafLabel x (σ k') p i) =
        ∏ i, (h i (fun p => leafLabel x (σ k) p i) * h i (fun p => leafLabel x (σ k') p i)) := by
    rw [← Fintype.prod_ite_mem s]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [hdef]; split_ifs <;> simp
  have hd (j : Fin (r + 1)) : ∏ i, prefixSecondMoment τ r (h i) j =
      prefixSecondMoment τ r H j ^ s.card := by
    rw [← Finset.prod_const, ← Fintype.prod_ite_mem s]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [hdef]; split_ifs <;> simp [prefixSecondMoment_const_one]
  have hDb (j : Fin (r + 1)) : |D j| ≤ ∑ j', |D j'| :=
    Finset.single_le_sum (f := fun j' => |D j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  -- the pair moment for a fixed realisation of the random measure
  have hpt (a : A) := integral_integral_labelLaw_pi_pair_eq_prefixSecondMoment τ
    (Measure.pi fun _ : K => G a) (measurable_pi_apply k) (measurable_pi_apply k')
    (D := fun σ : K → Fin r → ℕ => D (Fin.prefixOverlap (σ k) (σ k'))) (measurable_of_countable _)
    (fun σ => hDb _) hh hhM
  have hlab (α : Fin r → ℕ) (i : ι) : Measurable fun x : (Σ p : ℕ, Fin p → ℕ) → ℕ → ι → E =>
      h i (fun p => leafLabel x α p i) := (hh i).comp (by simp only [leafLabel_def]; fun_prop)
  have hFm : StronglyMeasurable (uncurry fun (x : (Σ p : ℕ, Fin p → ℕ) → ℕ → ι → E)
      (σ : K → Fin r → ℕ) => D (Fin.prefixOverlap (σ k) (σ k')) *
        ∏ i, (h i (fun p => leafLabel x (σ k) p i) * h i (fun p => leafLabel x (σ k') p i))) :=
    (measurable_from_prod_countable_left fun σ => by
      dsimp only [uncurry]
      exact measurable_const.mul (Finset.measurable_fun_prod _ fun i _ =>
        (hlab (σ k) i).mul (hlab (σ k') i))).stronglyMeasurable
  simp_rw [hF]
  rw [integral_prod_integral_eq_integral_integral_integral (Measure.measurable_pi_const hG) hFm
    (C := (∑ j, |D j|) * ∏ i, (|if i ∈ s then M else 1| * |if i ∈ s then M else 1|)) fun x σ => ?_]
  · refine integral_congr_ae (.of_forall fun a => ?_)
    simp only [hpt a, hd]
  rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
  refine mul_le_mul (hDb _) (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_)
    (Finset.prod_nonneg fun _ _ => abs_nonneg _) ((abs_nonneg _).trans (hDb 0))
  rw [abs_mul]
  exact mul_le_mul ((hhM i _).trans (le_abs_self _)) ((hhM i _).trans (le_abs_self _))
    (abs_nonneg _) (abs_nonneg _)

/-- **Restored one-visit moments on a random tree.** In the setting of
`integral_integral_prod_labelLaw_pi_pair_eq`, a product over a set `s` of fields of `H` at one
sampled leaf has the mean `(∫ H dτ^r) ^ |s|`, whatever the random measure on the leaves. -/
theorem integral_integral_prod_labelLaw_pi_visit_eq {A : Type*} [MeasurableSpace A]
    {P : Measure A} [IsProbabilityMeasure P] {r : ℕ} {G : A → Measure (Fin r → ℕ)}
    [∀ a, IsProbabilityMeasure (G a)] (hG : Measurable G) {K ι : Type*} [Fintype K] [Fintype ι]
    (k : K) {H : (Fin r → E) → ℝ} (hH : Measurable H) {M : ℝ} (hM : ∀ x, |H x| ≤ M)
    (s : Finset ι) :
    ∫ z, ∫ σ : K → Fin r → ℕ, ∏ i ∈ s, H (fun p => leafLabel z.2 (σ k) p i)
        ∂Measure.pi (fun _ => G z.1) ∂(P.prod labelLaw(fun _ => Measure.pi fun _ : ι => τ)) =
      (∫ y, H y ∂Measure.pi (fun _ : Fin r => τ)) ^ s.card := by
  classical
  set h : ι → (Fin r → E) → ℝ := fun i => if i ∈ s then H else fun _ => 1 with hdef
  have hh (i : ι) : Measurable (h i) := by
    simp only [hdef]; split_ifs; exacts [hH, measurable_const]
  have hhM (i : ι) (x : Fin r → E) : |h i x| ≤ if i ∈ s then M else 1 := by
    simp only [hdef]; split_ifs; exacts [hM x, by simp]
  have hF (x : (Σ p : ℕ, Fin p → ℕ) → ℕ → ι → E) (σ : K → Fin r → ℕ) :
      ∏ i ∈ s, H (fun p => leafLabel x (σ k) p i) = ∏ i, h i (fun p => leafLabel x (σ k) p i) := by
    rw [← Fintype.prod_ite_mem s]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [hdef]; split_ifs <;> simp
  have hd : ∏ i, ∫ y, h i y ∂Measure.pi (fun _ : Fin r => τ) =
      (∫ y, H y ∂Measure.pi (fun _ : Fin r => τ)) ^ s.card := by
    rw [← Finset.prod_const, ← Fintype.prod_ite_mem s]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [hdef]; split_ifs <;> simp
  have hlab (α : Fin r → ℕ) (i : ι) : Measurable fun x : (Σ p : ℕ, Fin p → ℕ) → ℕ → ι → E =>
      h i (fun p => leafLabel x α p i) := (hh i).comp (by simp only [leafLabel_def]; fun_prop)
  have hFm : StronglyMeasurable (uncurry fun (x : (Σ p : ℕ, Fin p → ℕ) → ℕ → ι → E)
      (σ : K → Fin r → ℕ) => ∏ i, h i (fun p => leafLabel x (σ k) p i)) :=
    (measurable_from_prod_countable_left fun σ => by
      dsimp only [uncurry]
      exact Finset.measurable_fun_prod _ fun i _ => hlab (σ k) i).stronglyMeasurable
  simp_rw [hF]
  rw [integral_prod_integral_eq_integral_integral_integral (Measure.measurable_pi_const hG) hFm
    (C := ∏ i, |if i ∈ s then M else 1|) fun x σ => ?_]
  · have hpt (a : A) := integral_integral_labelLaw_pi_visit_eq_prod_integral τ
      (Measure.pi fun _ : K => G a) (measurable_pi_apply k) (D := fun _ => 1) measurable_const
      (C := 1) (fun _ => by simp) hh hhM
    simp only [one_mul, integral_const, probReal_univ, one_smul] at hpt
    simp only [hpt, hd, integral_const, probReal_univ, one_smul]
  rw [Real.norm_eq_abs, Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => (hhM i _).trans (le_abs_self _)

/-- **Restored pair moments as a monotone function of the overlap.** In the setting of
`integral_integral_prod_labelLaw_pi_pair_eq`, let the overlap of two leaves be `q` of the number of
their common vertices, with `q` strictly increasing. There is one nondecreasing `φ` with values in
`[0, M ^ 2]`, not depending on the weight `D` or the set `s`, such that the restored pair moment
weighted by `D` of the overlap is `∫ D(x) φ(x) ^ |s|` against the law of the overlap of two
replicas. For two visits of the same replica the moment is `D(q r) φ(q r) ^ |s|`. On the overlap
values, `φ` is the prefix second moment of `H`. -/
theorem exists_monotone_integral_prod_labelLaw_pi_pair_eq {A : Type*} [MeasurableSpace A]
    {P : Measure A} [IsProbabilityMeasure P] {r : ℕ} {G : A → Measure (Fin r → ℕ)}
    [∀ a, IsProbabilityMeasure (G a)] (hG : Measurable G) {q : ℕ → ℝ}
    (hq : StrictMonoOn q (Iic r)) {H : (Fin r → E) → ℝ} (hH : Measurable H) {M : ℝ}
    (hM : ∀ x, |H x| ≤ M) (ι : Type*) [Fintype ι] :
    ∃ φ : ℝ → ℝ, Monotone φ ∧ (∀ x, φ x ∈ Icc 0 (M ^ 2)) ∧
      ∀ D : ℝ → ℝ, Measurable D → (∃ C, ∀ x, |D x| ≤ C) → ∀ s : Finset ι,
        ∫ z, ∫ σ : Fin 2 → Fin r → ℕ, D (q (Fin.prefixOverlap (σ 0) (σ 1))) *
          ∏ i ∈ s, H (fun p => leafLabel z.2 (σ 0) p i) * H (fun p => leafLabel z.2 (σ 1) p i)
          ∂Measure.pi (fun _ => G z.1) ∂(P.prod labelLaw(fun _ => Measure.pi fun _ : ι => τ)) =
        ∫ x, D x * φ x ^ s.card ∂(((P.bind fun a => Measure.infinitePi fun _ : ℕ => G a).map
          fun σ k k' => q (Fin.prefixOverlap (σ k) (σ k'))).map fun R => R 0 1) ∧
        ∫ z, ∫ σ : Fin 2 → Fin r → ℕ, D (q (Fin.prefixOverlap (σ 0) (σ 0))) *
          ∏ i ∈ s, H (fun p => leafLabel z.2 (σ 0) p i) * H (fun p => leafLabel z.2 (σ 0) p i)
          ∂Measure.pi (fun _ => G z.1) ∂(P.prod labelLaw(fun _ => Measure.pi fun _ : ι => τ)) =
        D (q r) * φ (q r) ^ s.card := by
  have hq' : StrictMono fun p : Fin (r + 1) => q p := fun a b hab =>
    hq (mem_Iic.2 (Nat.lt_succ_iff.1 a.isLt)) (mem_Iic.2 (Nat.lt_succ_iff.1 b.isLt)) hab
  obtain ⟨φ, hφ, hφq, hφv⟩ := hq'.exists_monotone_comp_eq (monotone_prefixSecondMoment τ hH hM)
  refine ⟨φ, hφ, fun x => ?_, fun D hD ⟨C, hC⟩ s => ⟨?_, ?_⟩⟩
  · obtain ⟨k, hk⟩ := hφv x
    rw [hk]
    exact ⟨prefixSecondMoment_nonneg τ r H k, prefixSecondMoment_le τ hM k⟩
  swap
  · rw [integral_integral_prod_labelLaw_pi_pair_eq τ hG 0 0 (fun p => D (q p)) hH hM s]
    simp only [Fin.prefixOverlap_self, Fin.val_last, ← hφq (Fin.last r), integral_const,
      probReal_univ, one_smul]
  have hpair (k k' : ℕ) :
      Measurable fun σ : ℕ → Fin r → ℕ => q (Fin.prefixOverlap (σ k) (σ k')) :=
    (measurable_of_countable fun w : (Fin r → ℕ) × (Fin r → ℕ) =>
      q (Fin.prefixOverlap w.1 w.2)).comp
      (by fun_prop : Measurable fun σ : ℕ → Fin r → ℕ => (σ k, σ k'))
  have hT : Measurable fun (σ : ℕ → Fin r → ℕ) (k k' : ℕ) => q (Fin.prefixOverlap (σ k) (σ k')) :=
    measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun k' => hpair k k'
  rw [integral_integral_prod_labelLaw_pi_pair_eq τ hG 0 1 (fun p => D (q p)) hH hM s,
    Measure.map_map (by fun_prop) hT, comp_def,
    integral_map (hpair 0 1).aemeasurable
      (hD.mul (hφ.measurable.pow_const _)).aestronglyMeasurable (f := fun x => D x * φ x ^ s.card)]
  have hb : ∀ σ : Fin 2 → Fin r → ℕ,
      ‖D (q (Fin.prefixOverlap (σ 0) (σ 1))) *
        prefixSecondMoment τ r H (Fin.prefixOverlap (σ 0) (σ 1)) ^ s.card‖ ≤ C * (M ^ 2) ^ s.card :=
    fun σ => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul (hC _) (pow_le_pow_left₀ (abs_nonneg _)
        ((abs_of_nonneg (prefixSecondMoment_nonneg τ r H _)).trans_le
          (prefixSecondMoment_le τ hM _)) _) (by positivity) ((abs_nonneg _).trans (hC 0))
  refine (Measure.integral_bind_infinitePi_comp hG (e := fun i : Fin 2 => (i : ℕ)) Fin.val_injective
    (measurable_of_countable _).stronglyMeasurable hb).symm.trans ?_
  simp only [hφq]
  rfl

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.Probability.Moments.SubGamma
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableISup
import LeanMachineLearning.ForMathlib.Probability.Moments.CountableSupremum
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGammaRelativeTail
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Concentration.EntropyMethod.BoundedProcess
import TauCeti.Probability.Concentration.EntropyMethod.Bousquet

/-!
# Bernstein's and Bousquet's inequalities for countable families

Let `Z` be the supremum of the sums `∑ i, f t (x i)` over a countable set of parameters `t`, for
independent `x i`. Tau Ceti has exponential inequalities for `Z` if the set of parameters is finite.
Here they are extended to countable sets, by a passage to the limit along finite subsets.

## Main results

* `ProbabilityTheory.hasSubgammaMGF_iSup_sum_of_abs_le`: a Bernstein-type inequality with the weak
  variance, for variables that need not have the same law.
* `ProbabilityTheory.mgf_iSup_sum_sub_integral_le`: Bousquet's inequality.
* `ProbabilityTheory.hasSubgammaMGF_iSup_sum_sub_integral`: Bousquet's inequality in Bernstein's
  form, for functions with any upper bound `b > 0`.
* `ProbabilityTheory.measureReal_one_add_mul_integral_add_le_iSup_sum_le`: the tail relative to the
  mean, as the maximum of a Gaussian and an exponential tail.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorems 12.2 and 12.5 and Corollary 12.12 and Exercise 15.9.
* O. Bousquet, *A Bennett concentration inequality and its application to suprema of empirical
  processes*, C. R. Math. Acad. Sci. Paris 334 (2002).
-/

public section

open MeasureTheory Set Filter Topology Real TauCeti
open scoped NNReal

namespace ProbabilityTheory

variable {ι T β : Type*} [Fintype ι] [Countable T] [Nonempty T] [MeasurableSpace β] {f : T → β → ℝ}

/-- The largest coordinate of a finite family as a supremum. -/
private theorem maxCoord_eq_iSup {S : Type*} [Fintype S] [Nonempty S] (a : S → ℝ) :
    maxCoord a = ⨆ s, a s :=
  le_antisymm (maxCoord_le_iff.2 fun s ↦ le_ciSup (finite_range a).bddAbove s)
    (ciSup_le fun s ↦ le_maxCoord a s)

/-- A sub-gamma variable on the image of a measure is sub-gamma on the source. -/
private theorem hasSubgammaMGF_of_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {φ : Ω → Ω'} (hφ : AEMeasurable φ μ) {X : Ω' → ℝ} {v c : ℝ≥0}
    (h : HasSubgammaMGF X v c (μ.map φ)) : HasSubgammaMGF (X ∘ φ) v c μ where
  integrable_exp_mul s hs hc := (h.integrable_exp_mul hs hc).comp_aemeasurable hφ
  mgf_le s hs hc := by
    rw [← mgf_map hφ (h.integrable_exp_mul hs hc).aestronglyMeasurable]
    exact h.mgf_le hs hc

omit [Countable T] [Nonempty T] in
/-- An upper bound for the functions gives an upper bound for their sums. -/
private theorem ae_sum_le_card_mul {P : ι → Measure β}
    {g : T → ι → β → ℝ} {b : ℝ} (hle : ∀ i, ∀ᵐ x ∂P i, ∀ t, g t i x ≤ b) :
    ∀ᵐ x ∂Measure.pi P, ∀ t, ∑ i, g t i (x i) ≤ Fintype.card ι * b := by
  filter_upwards [Measure.ae_pi_of_ae hle] with x hx t
  exact (Finset.sum_le_sum fun i _ ↦ hx i t).trans (by simp)

section Bernstein

variable {P : ι → Measure β} [∀ i, IsProbabilityMeasure (P i)]

/-- The Bernstein-type inequality for a finite family. -/
private theorem hasSubgammaMGF_iSup_sum_of_fintype {S : Type*} [Finite S] [Nonempty S]
    {g : S → ι → β → ℝ} (hgm : ∀ s i, Measurable (g s i)) (hmean : ∀ s i, ∫ x, g s i x ∂P i = 0)
    (hg : ∀ i, ∀ᵐ x ∂P i, ∀ s, |g s i x| ≤ 1) {v : ℝ≥0}
    (hv : ∀ s, ∑ i, ∫ x, g s i x ^ 2 ∂P i ≤ v) :
    HasSubgammaMGF (fun x ↦ (⨆ s, ∑ i, g s i (x i)) - ∫ y, ⨆ s, ∑ i, g s i (y i) ∂Measure.pi P)
      (2 * ((∫ x, ⨆ s, ∑ i, g s i (x i) ^ 2 ∂Measure.pi P).toNNReal + v)) 2 (Measure.pi P) := by
  have := Fintype.ofFinite S
  have hm (i : ι) : Measurable fun x s ↦ g s i x := Measurable.of_eval fun s ↦ hgm s i
  have hmp : MeasurePreserving (fun (x : ι → β) i s ↦ g s i (x i)) (Measure.pi P)
      (Measure.pi fun i ↦ (P i).map fun x s ↦ g s i x) :=
    measurePreserving_pi _ _ fun i ↦ (hm i).measurePreserving (P i)
  have hsup : Measurable fun y : ι → S → ℝ ↦ ⨆ s, ∑ i, y i s := by fun_prop
  have hsup2 : Measurable fun y : ι → S → ℝ ↦ ⨆ s, ∑ i, y i s ^ 2 := by fun_prop
  have hev (i : ι) (s : S) :
      AEStronglyMeasurable (fun y : S → ℝ ↦ y s) ((P i).map fun x s ↦ g s i x) :=
    (measurable_pi_apply s).aestronglyMeasurable
  have h := hasSubgammaMGF_maxCoord_sum (Q := fun i ↦ (P i).map fun x s ↦ g s i x)
    (fun i s ↦ ?_) fun i ↦ ?_
  · simp only [maxCoord_eq_iSup, Finset.sum_apply] at h
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hsup.aestronglyMeasurable,
      integral_map hmp.measurable.aemeasurable hsup2.aestronglyMeasurable] at h
    have h2 : HasSubgammaMGF (fun x ↦ (⨆ s, ∑ i, g s i (x i)) -
        ∫ y, ⨆ s, ∑ i, g s i (y i) ∂Measure.pi P) _ 2 (Measure.pi P) :=
      hasSubgammaMGF_of_map hmp.measurable.aemeasurable h
    refine h2.mono ?_ le_rfl
    rw [Real.toNNReal_mul zero_le_two, Real.toNNReal_ofNat]
    gcongr
    refine Real.toNNReal_add_le.trans (add_le_add_right (Real.toNNReal_le_iff_le_coe.2 ?_) _)
    refine ciSup_le fun s ↦ (hv s).trans_eq' (Finset.sum_congr rfl fun i _ ↦ ?_)
    exact (integral_map (hm i).aemeasurable (f := fun y : S → ℝ ↦ y s ^ 2) ((hev i s).pow 2)).symm
  · rw [integral_map (hm i).aemeasurable (hev i s)]
    exact hmean s i
  · refine (ae_map_iff (hm i).aemeasurable (p := fun y ↦ ∀ s, |y s| ≤ 1) ?_).2 (hg i)
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun s ↦ measurableSet_le
      (f := fun y : S → ℝ ↦ |y s|) (by fun_prop) measurable_const

/-- **A Bernstein-type inequality for the supremum of a bounded process** (Boucheron, Lugosi and
Massart, Theorem 12.2) for a countable family: let `Z = ⨆ t, ∑ i, g t i (x i)` for independent
`x i`, with centered `g t i` bounded by `1`. With `Σ² = 𝔼 ⨆ t, ∑ i, g t i (x i) ^ 2` and a bound `v`
for the variances `∑ i, 𝔼 (g t i) ^ 2`, the variable `Z - 𝔼 Z` is sub-gamma on the right with the
variance factor `2 (Σ² + v)` and the scale parameter `2`. -/
theorem hasSubgammaMGF_iSup_sum_of_abs_le {g : T → ι → β → ℝ} (hgm : ∀ t i, Measurable (g t i))
    (hmean : ∀ t i, ∫ x, g t i x ∂P i = 0) (hg : ∀ i, ∀ᵐ x ∂P i, ∀ t, |g t i x| ≤ 1) {v : ℝ≥0}
    (hv : ∀ t, ∑ i, ∫ x, g t i x ^ 2 ∂P i ≤ v) :
    HasSubgammaMGF (fun x ↦ (⨆ t, ∑ i, g t i (x i)) - ∫ y, ⨆ t, ∑ i, g t i (y i) ∂Measure.pi P)
      (2 * ((∫ x, ⨆ t, ∑ i, g t i (x i) ^ 2 ∂Measure.pi P).toNNReal + v)) 2 (Measure.pi P) := by
  obtain ⟨e, he⟩ := exists_surjective_nat T
  have hF (t : T) : AEMeasurable (fun x : ι → β ↦ ∑ i, g t i (x i)) (Measure.pi P) :=
    Measurable.aemeasurable (by have := hgm t; fun_prop)
  have hG (t : T) : AEMeasurable (fun x : ι → β ↦ ∑ i, g t i (x i) ^ 2) (Measure.pi P) :=
    Measurable.aemeasurable (by have := hgm t; fun_prop)
  have hae := Measure.ae_pi_of_ae hg
  have hC : ∀ᵐ x ∂Measure.pi P, ∀ t, |∑ i, g t i (x i)| ≤ Fintype.card ι := hae.mono fun x hx t ↦
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hx i t)).trans (by simp)
  have hC2 : ∀ᵐ x ∂Measure.pi P, ∀ t, |∑ i, g t i (x i) ^ 2| ≤ Fintype.card ι :=
    hae.mono fun x hx t ↦ by
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
      exact (Finset.sum_le_sum fun i _ ↦ (sq_le_one_iff_abs_le_one _).2 (hx i t)).trans (by simp)
  have hmono (k : ℕ) : ∫ x, ⨆ j : Fin (k + 1), ∑ i, g (e j) i (x i) ^ 2 ∂Measure.pi P ≤
      ∫ x, ⨆ t, ∑ i, g t i (x i) ^ 2 ∂Measure.pi P := by
    refine integral_mono_ae (integrable_iSup_of_abs_le (fun j ↦ hG _) (integrable_const _)
      (hC2.mono fun x hx j ↦ hx _)) (integrable_iSup_of_abs_le hG (integrable_const _) hC2) ?_
    filter_upwards [hC2] with x hx
    exact ciSup_le fun j ↦ le_ciSup (f := fun t ↦ ∑ i, g t i (x i) ^ 2)
      ⟨_, forall_mem_range.2 fun t ↦ (le_abs_self _).trans (hx t)⟩ _
  have hfin (k : ℕ) := (hasSubgammaMGF_iSup_sum_of_fintype (g := fun j : Fin (k + 1) ↦ g (e j))
    (fun j ↦ hgm _) (fun j ↦ hmean _) (fun i ↦ (hg i).mono fun x hx j ↦ hx _) fun j ↦ hv _).mono
      (mul_le_mul_right (add_le_add_left (Real.toNNReal_le_toNNReal (hmono k)) v) 2) le_rfl
  have hZ (x : ι → β) : ⨆ n, ∑ i, g (e n) i (x i) = ⨆ t, ∑ i, g t i (x i) :=
    he.iSup_comp fun t ↦ ∑ i, g t i (x i)
  refine ⟨fun s hs _ ↦ integrable_exp_mul_of_le s (Fintype.card ι - ∫ y, ⨆ t, ∑ i, g t i (y i)
    ∂Measure.pi P) hs ((AEMeasurable.iSup hF).sub_const _) (hC.mono fun x hx ↦ sub_le_sub_right
      (ciSup_le fun t ↦ (le_abs_self _).trans (hx t)) _), fun s hs hs1 ↦ ?_⟩
  have h1 := tendsto_mgf_iSup_fin_succ_sub_integral (fun n ↦ hF (e n))
    ((integrable_const (Fintype.card ι : ℝ)).mono' (hF (e 0)).aestronglyMeasurable
      (hC.mono fun x hx ↦ hx _)) (hC.mono fun x hx n ↦ (le_abs_self _).trans (hx (e n))) hs
  simp only [hZ] at h1
  exact le_of_tendsto' h1 fun k ↦ (hfin k).mgf_le hs hs1

end Bernstein

section Bousquet

variable {P : Measure β} [IsProbabilityMeasure P]

/-- Bousquet's inequality for a finite family. -/
private theorem mgf_iSup_sum_sub_integral_le_of_fintype {S : Type*} [Finite S] [Nonempty S]
    {f : S → β → ℝ} (hfm : ∀ s, Measurable (f s)) (hmean : ∀ s, 0 ≤ ∫ x, f s x ∂P)
    (hle : ∀ᵐ x ∂P, ∀ s, f s x ≤ 1) (hL : ∀ s, MemLp (f s) 2 P) {v : ℝ}
    (hv : ∀ s, Fintype.card ι * ∫ x, f s x ^ 2 ∂P ≤ v) {t : ℝ} (ht : 0 ≤ t) :
    mgf (fun x : ι → β ↦ (⨆ s, ∑ i, f s (x i)) -
        ∫ y : ι → β, ⨆ s, ∑ i, f s (y i) ∂Measure.pi fun _ ↦ P) (Measure.pi fun _ ↦ P) t ≤
      exp ((2 * (∫ y : ι → β, ⨆ s, ∑ i, f s (y i) ∂Measure.pi fun _ ↦ P) + v) *
        (exp t - t - 1)) := by
  have := Fintype.ofFinite S
  have hm : Measurable fun x s ↦ f s x := Measurable.of_eval hfm
  have hmp : MeasurePreserving (fun (x : ι → β) i s ↦ f s (x i)) (Measure.pi fun _ ↦ P)
      (Measure.pi fun _ : ι ↦ P.map fun x s ↦ f s x) :=
    measurePreserving_pi _ _ fun _ ↦ hm.measurePreserving P
  have hsup : Measurable fun y : ι → S → ℝ ↦ ⨆ s, ∑ i, y i s := by fun_prop
  have hev (s : S) : AEStronglyMeasurable (fun y : S → ℝ ↦ y s) (P.map fun x s ↦ f s x) :=
    (measurable_pi_apply s).aestronglyMeasurable
  have h := bousquet_mgf_le ι (Q := P.map fun x s ↦ f s x) (t := t) (fun s ↦ ?_) ?_ (fun s ↦ ?_) ht
  · simp only [maxCoord_eq_iSup, Finset.sum_apply] at h
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hsup.aestronglyMeasurable, mgf,
      integral_map hmp.measurable.aemeasurable
        ((hsup.sub_const _).const_mul t).exp.aestronglyMeasurable] at h
    refine h.trans (exp_le_exp.2 ?_)
    have h1 : Fintype.card ι * ⨆ s, ∫ y, y s ^ 2 ∂(P.map fun x s ↦ f s x) ≤ v := by
      rw [Real.mul_iSup_of_nonneg (Nat.cast_nonneg _)]
      refine ciSup_le fun s ↦ ?_
      rw [integral_map hm.aemeasurable (f := fun y : S → ℝ ↦ y s ^ 2) ((hev s).pow 2)]
      exact hv s
    gcongr
    linarith only [add_one_le_exp t]
  · rw [integral_map hm.aemeasurable (hev s)]
    exact hmean s
  · refine (ae_map_iff hm.aemeasurable (p := fun y ↦ ∀ s, y s ≤ 1) ?_).2 hle
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun s ↦ measurableSet_le (measurable_pi_apply s) measurable_const
  · exact (memLp_map_measure_iff (hev s) hm.aemeasurable).2 (hL s)

/-- **Bousquet's inequality** (Boucheron, Lugosi and Massart, Theorem 12.5) for a countable family:
let `Z = ⨆ t, ∑ i, f t (x i)` for independent `x i` with the same law, with `f t ≤ 1` and
`𝔼 f t ≥ 0`. If `v` is a bound for the variances `n 𝔼 (f t) ^ 2`, then for `s ≥ 0` the exponential
moment `𝔼 exp (s (Z - 𝔼 Z))` is at most `exp ((2 𝔼 Z + v) (exp s - s - 1))`. -/
theorem mgf_iSup_sum_sub_integral_le (hfm : ∀ t, Measurable (f t)) (hmean : ∀ t, 0 ≤ ∫ x, f t x ∂P)
    (hle : ∀ᵐ x ∂P, ∀ t, f t x ≤ 1) (hL : ∀ t, MemLp (f t) 2 P) {v : ℝ}
    (hv : ∀ t, Fintype.card ι * ∫ x, f t x ^ 2 ∂P ≤ v) {s : ℝ} (hs : 0 ≤ s) :
    mgf (fun x : ι → β ↦ (⨆ t, ∑ i, f t (x i)) -
        ∫ y : ι → β, ⨆ t, ∑ i, f t (y i) ∂Measure.pi fun _ ↦ P) (Measure.pi fun _ ↦ P) s ≤
      exp ((2 * (∫ y : ι → β, ⨆ t, ∑ i, f t (y i) ∂Measure.pi fun _ ↦ P) + v) *
        (exp s - s - 1)) := by
  obtain ⟨e, he⟩ := exists_surjective_nat T
  have hF (n : ℕ) : AEMeasurable (fun x : ι → β ↦ ∑ i, f (e n) (x i)) (Measure.pi fun _ ↦ P) :=
    Measurable.aemeasurable (by have := hfm (e n); fun_prop)
  have h0 : Integrable (fun x : ι → β ↦ ∑ i, f (e 0) (x i)) (Measure.pi fun _ ↦ P) :=
    integrable_finsetSum _ fun i _ ↦
      integrable_comp_eval (μ := fun _ : ι ↦ P) ((hL _).integrable one_le_two)
  have hC : ∀ᵐ x : ι → β ∂Measure.pi fun _ ↦ P, ∀ n, ∑ i, f (e n) (x i) ≤ Fintype.card ι * 1 :=
    (ae_sum_le_card_mul (g := fun t _ ↦ f t) fun _ ↦ hle).mono fun x hx n ↦ hx (e n)
  have h1 := tendsto_mgf_iSup_fin_succ_sub_integral hF h0 hC hs
  have h2 := tendsto_integral_iSup_fin_succ hF h0 (integrable_const _) hC
  have hs' (x : ι → β) : ⨆ n, ∑ i, f (e n) (x i) = ⨆ t, ∑ i, f t (x i) :=
    he.iSup_comp fun t ↦ ∑ i, f t (x i)
  simp only [hs'] at h1 h2
  refine le_of_tendsto_of_tendsto' h1 ((((h2.const_mul 2).add_const v).mul_const _).rexp) fun k ↦ ?_
  exact mgf_iSup_sum_sub_integral_le_of_fintype (fun j ↦ hfm _) (fun j ↦ hmean _)
    (hle.mono fun x hx j ↦ hx _) (fun j ↦ hL _) (fun j ↦ hv _) hs

/-- The supremum of the sums has a nonnegative mean. -/
private theorem integral_iSup_sum_nonneg (hfm : ∀ t, Measurable (f t))
    (hmean : ∀ t, 0 ≤ ∫ x, f t x ∂P) {b : ℝ} (hle : ∀ᵐ x ∂P, ∀ t, f t x ≤ b)
    (hL : ∀ t, MemLp (f t) 2 P) :
    0 ≤ ∫ y : ι → β, ⨆ t, ∑ i, f t (y i) ∂Measure.pi fun _ ↦ P := by
  obtain ⟨t⟩ := ‹Nonempty T›
  have hC := ae_sum_le_card_mul (g := fun t _ ↦ f t) fun _ : ι ↦ hle
  have h1 (i : ι) : Integrable (fun x : ι → β ↦ f t (x i)) (Measure.pi fun _ ↦ P) :=
    integrable_comp_eval (μ := fun _ : ι ↦ P) ((hL t).integrable one_le_two)
  have h0 := integrable_finsetSum Finset.univ fun i _ ↦ h1 i
  have hZ := integrable_iSup_of_le (μ := Measure.pi fun _ : ι ↦ P)
    (f := fun t x ↦ ∑ i, f t (x i)) (fun t ↦ Measurable.aemeasurable (by have := hfm t; fun_prop))
    h0 (integrable_const _) hC
  refine le_trans ?_ (integral_mono_ae h0 hZ (hC.mono fun x hx ↦
    le_ciSup (f := fun t ↦ ∑ i, f t (x i)) ⟨_, forall_mem_range.2 hx⟩ t))
  rw [integral_finsetSum _ fun i _ ↦ h1 i]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [integral_comp_eval (μ := fun _ : ι ↦ P) (hfm t).aestronglyMeasurable]
  exact hmean t

/-- **Bousquet's inequality in Bernstein's form**: if `f t ≤ b` in place of `f t ≤ 1`, then the
centered supremum `Z - 𝔼 Z` is sub-gamma on the right with the variance factor `v + 2 b 𝔼 Z` and the
scale parameter `b / 3`. -/
theorem hasSubgammaMGF_iSup_sum_sub_integral (hfm : ∀ t, Measurable (f t))
    (hmean : ∀ t, 0 ≤ ∫ x, f t x ∂P) {b : ℝ≥0} (hb : 0 < b) (hle : ∀ᵐ x ∂P, ∀ t, f t x ≤ b)
    (hL : ∀ t, MemLp (f t) 2 P) {v : ℝ≥0}
    (hv : ∀ t, Fintype.card ι * ∫ x, f t x ^ 2 ∂P ≤ v) :
    HasSubgammaMGF (fun x : ι → β ↦ (⨆ t, ∑ i, f t (x i)) -
        ∫ y : ι → β, ⨆ t, ∑ i, f t (y i) ∂Measure.pi fun _ ↦ P)
      (v + 2 * b * (∫ y : ι → β, ⨆ t, ∑ i, f t (y i) ∂Measure.pi fun _ ↦ P).toNNReal) (b / 3)
      (Measure.pi fun _ ↦ P) := by
  have hb' : (0 : ℝ) < b := hb
  have hC := ae_sum_le_card_mul (g := fun t _ ↦ f t) fun _ : ι ↦ hle
  have hbz : ∀ᵐ x : ι → β ∂Measure.pi fun _ ↦ P, ⨆ t, ∑ i, f t (x i) ≤ Fintype.card ι * b :=
    hC.mono fun x hx ↦ ciSup_le hx
  have hm : Measurable fun x : ι → β ↦ ⨆ t, ∑ i, f t (x i) := by fun_prop
  set m := ∫ y : ι → β, ⨆ t, ∑ i, f t (y i) ∂Measure.pi fun _ ↦ P with hmdef
  refine ⟨fun s hs _ ↦ integrable_exp_mul_of_le s (Fintype.card ι * b - m) hs
    (hm.sub_const _).aemeasurable (hbz.mono fun x hx ↦ sub_le_sub_right hx m), fun s hs hs1 ↦ ?_⟩
  -- Apply the bound for `b = 1` to `f / b` at the rate `b s`.
  have h := mgf_iSup_sum_sub_integral_le (ι := ι) (P := P) (f := fun t x ↦ (b : ℝ)⁻¹ * f t x)
    (fun t ↦ (hfm t).const_mul _)
    (fun t ↦ by rw [integral_const_mul]; exact mul_nonneg (by positivity) (hmean t))
    (hle.mono fun x hx t ↦ by rw [inv_mul_le_iff₀ hb', mul_one]; exact hx t)
    (fun t ↦ (hL t).const_mul _) (v := v / b ^ 2) (fun t ↦ ?_) (mul_nonneg hb'.le hs)
  · have hZ (x : ι → β) : ⨆ t, ∑ i, (b : ℝ)⁻¹ * f t (x i) = (b : ℝ)⁻¹ * ⨆ t, ∑ i, f t (x i) := by
      rw [Real.mul_iSup_of_nonneg (by positivity)]
      simp only [Finset.mul_sum]
    simp only [hZ, integral_const_mul, ← hmdef, ← mul_sub, mgf_const_mul] at h
    rw [inv_mul_cancel_left₀ hb'.ne'] at h
    refine h.trans (exp_le_exp.2 ?_)
    have hm0 : 0 ≤ m := integral_iSup_sum_nonneg hfm hmean hle hL
    push_cast [Real.coe_toNNReal _ hm0] at hs1 ⊢
    have hexp := exp_mul_le_one_add_mul_add_mul_sq_of_le (x := (b : ℝ)) le_rfl hs
      (by linarith only [hs1])
    have h1 : 0 < 1 - s * b / 3 := by linarith only [hs1]
    calc (2 * ((b : ℝ)⁻¹ * m) + v / b ^ 2) * (exp (b * s) - b * s - 1)
        ≤ (2 * ((b : ℝ)⁻¹ * m) + v / b ^ 2) * (s ^ 2 / (2 * (1 - s * b / 3)) * b ^ 2) := by
          gcongr
          rw [mul_comm (b : ℝ) s]
          linarith only [hexp]
      _ = _ := by
          rw [show (b : ℝ) / 3 * s = s * b / 3 by ring]
          field_simp
          ring
  · simp only [mul_pow, integral_const_mul]
    rw [mul_left_comm, inv_pow, inv_mul_eq_div]
    gcongr
    exact hv t

/-- **Deviations of the supremum relative to its mean** (Boucheron, Lugosi and Massart,
Exercise 15.9, for the supremum `Z` in Bousquet's inequality). For `θ > 0`, `t ≥ 0` and
`q ∈ [0, 1]`, the probability of `Z ≥ (1 + θ) 𝔼 Z + t` is at most the maximum of
`exp (-q t² / (2 v))` and `exp (-(1 - q) t / (2 b (1 / 3 + 2 / θ)))`. -/
theorem measureReal_one_add_mul_integral_add_le_iSup_sum_le (hfm : ∀ t, Measurable (f t))
    (hmean : ∀ t, 0 ≤ ∫ x, f t x ∂P) {b : ℝ≥0} (hb : 0 < b) (hle : ∀ᵐ x ∂P, ∀ t, f t x ≤ b)
    (hL : ∀ t, MemLp (f t) 2 P) {v : ℝ≥0} (hv : ∀ t, Fintype.card ι * ∫ x, f t x ^ 2 ∂P ≤ v)
    {θ q t : ℝ} (hθ : 0 < θ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ht : 0 ≤ t) :
    (Measure.pi fun _ : ι ↦ P).real {x | (1 + θ) * (∫ y : ι → β, ⨆ t, ∑ i, f t (y i)
        ∂Measure.pi fun _ ↦ P) + t ≤ ⨆ t, ∑ i, f t (x i)} ≤
      max (exp (-(q * t ^ 2 / (2 * v)))) (exp (-((1 - q) * t / (2 * (b * (1 / 3 + 2 / θ)))))) := by
  have h := (hasSubgammaMGF_iSup_sum_sub_integral (ι := ι) hfm hmean hb hle hL
    hv).measureReal_mul_add_le_le_max hθ hq0 hq1 ht
  rw [Real.coe_toNNReal _ (integral_iSup_sum_nonneg hfm hmean hle hL)] at h
  convert h using 4
  · rw [le_sub_iff_add_le]
    ring_nf
  · push_cast
    ring

end Bousquet

end ProbabilityTheory

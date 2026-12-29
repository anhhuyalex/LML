/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.EqOffSet
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.PartitionSums
import LeanMachineLearning.ForMathlib.Probability.Independence.PiProdInfinitePiCurry
import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePiCompInjective
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProductMeasure

/-!
# The first marks of a selection of blocks of an i.i.d. family of counts and marks

Let `ω = (n_m, (τ_{m j})_j)_{m ∈ M}` be i.i.d. pairs of a count `n_m ~ μ` and an i.i.d. sequence of
marks of law `ν`. Select, as a function of the counts only, an injective list `ϕ n` of `k n`
blocks, and read the first mark of each selected block. Given the counts the selected marks are
i.i.d. of law `ν`, whatever the selection
(`integral_comp_firstMarks_eq_integral_integral`). For Poisson counts, the blocks with a nonzero
count number `∑_m n_m ~ Po(|M| λ)` off the event that some count is at least two; so an average
over the selected marks of the active blocks differs from the average over a Poisson number of
i.i.d. marks by at most the probability of the selection being wrong
(`abs_integral_ite_sub_integral_poissonMeasure_le`). Hence a bounded function of the family which
is, on a good event, a function of the first marks of the active blocks has almost the mean of
that function over a Poisson number of i.i.d. marks
(`abs_integral_sub_integral_poissonMeasure_marks_le`).

This is the law of the cloud of Talagrand's cavity method in Section 6.7 (the clauses through the
new spin, their number `r'` and their marks `θ_j`), in the per-clause model of Exercise 6.2.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProbabilityTheory

variable {M A T : Type*} [Fintype M] [MeasurableSpace A] [MeasurableSpace T]

omit [Fintype M] in
/-- A family `H n` of measurable functions of the first marks of the blocks `ϕ n`, evaluated at
the counts `n` of the configuration, is measurable: the counts take countably many values. -/
theorem measurable_comp_firstMarks [Finite M] [Countable A] [MeasurableSingletonClass A]
    (k : (M → A) → ℕ) (ϕ : ∀ n, Fin (k n) → M) (H : ∀ n : M → A, (Fin (k n) → T) → ℝ)
    (hH : ∀ n, Measurable (H n)) :
    Measurable fun ω : M → A × (ℕ → T) =>
      H (fun m => (ω m).1) (fun j => (ω (ϕ (fun m => (ω m).1) j)).2 0) := by
  have hΦ : Measurable fun z : (M → A × (ℕ → T)) × (M → A) =>
      H z.2 (fun j => (z.1 (ϕ z.2 j)).2 0) := by
    refine measurable_from_prod_countable_left fun n => (hH n).comp ?_
    exact measurable_pi_iff.2 fun j => (measurable_pi_apply 0).comp
      (measurable_snd.comp (measurable_pi_apply (ϕ n j)))
  exact hΦ.comp (measurable_id.prodMk
    (measurable_pi_iff.2 fun m => measurable_fst.comp (measurable_pi_apply m)))

/-- **The first marks of selected blocks are i.i.d. given the counts.** For an i.i.d. family of
pairs `(n_m, (τ_{m j})_j)` of law `μ ⊗ ν^ℕ`, a list `ϕ n : Fin (k n) → M` of distinct blocks
chosen from the counts `n`, and a bounded family `H n` of measurable functions of `k n` marks,
the mean of `H n (τ_{ϕ n 0, 0}, …)` is the mean over the counts of the mean of `H n` under
`ν^{k n}`. The counts take countably many values; no measurability of `k`, `ϕ`, `H` in `n` is
needed. -/
theorem integral_comp_firstMarks_eq_integral_integral [Countable A]
    [MeasurableSingletonClass A] (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure T)
    [IsProbabilityMeasure ν] (k : (M → A) → ℕ) (ϕ : ∀ n, Fin (k n) → M)
    (hϕ : ∀ n, Function.Injective (ϕ n)) (H : ∀ n : M → A, (Fin (k n) → T) → ℝ)
    (hH : ∀ n, Measurable (H n)) {C : ℝ} (hC : ∀ n u, |H n u| ≤ C) :
    ∫ ω, H (fun m => (ω m).1) (fun j => (ω (ϕ (fun m => (ω m).1) j)).2 0)
        ∂Measure.pi (fun _ : M => μ.prod (Measure.infinitePi fun _ : ℕ => ν)) =
      ∫ n, ∫ u, H n u ∂Measure.pi (fun _ : Fin (k n) => ν) ∂Measure.pi (fun _ : M => μ) := by
  set F : (M → A × (ℕ → T)) → ℝ := fun ω =>
    H (fun m => (ω m).1) (fun j => (ω (ϕ (fun m => (ω m).1) j)).2 0) with hF
  have hFm : Measurable F := measurable_comp_firstMarks k ϕ H hH
  have hFi : Integrable F (Measure.pi fun _ : M => μ.prod (Measure.infinitePi fun _ : ℕ => ν)) :=
    Integrable.of_bound hFm.aestronglyMeasurable C
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).le.trans (hC _ _))
  rw [← Measure.integral_integral_infinitePi_curry μ ν F hFi]
  refine integral_congr_ae (ae_of_all _ fun n => ?_)
  have hinj : Function.Injective fun j : Fin (k n) => (ϕ n j, (0 : ℕ)) := fun j j' h =>
    hϕ n (Prod.mk.inj h).1
  have hmap := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => ν) hinj
  rw [show Measure.infinitePi (fun _ : Fin (k n) => ν) = Measure.pi fun _ => ν from
    Measure.infinitePi_eq_pi _] at hmap
  simp only
  rw [← hmap, integral_map (measurable_pi_iff.2 fun j => measurable_pi_apply _).aemeasurable
    (hH n).aestronglyMeasurable]

/-- **Selected marks of the active blocks against a Poisson number of i.i.d. marks.** For Poisson
counts `n_m ~ Po(λ)` and a set `G` of count vectors on which the number `k n` of selected blocks
is the total count `∑_m n_m`, the mean of a function `h` bounded by `C`, evaluated at `k n` on
`G` and `0` off `G`, differs from its mean under `Po(|M| λ)` by at most `C P(n ∉ G)`. -/
theorem abs_integral_ite_sub_integral_poissonMeasure_le (lam : ℝ≥0) (G : Set (M → ℕ))
    (k : (M → ℕ) → ℕ) (hk : ∀ n ∈ G, k n = ∑ m, n m) {h : ℕ → ℝ} {C : ℝ}
    (hC : ∀ r, |h r| ≤ C) :
    |∫ n, G.indicator (fun n => h (k n)) n ∂Measure.pi (fun _ : M => poissonMeasure lam) -
        ∫ r, h r ∂poissonMeasure (Fintype.card M * lam)| ≤
      C * (Measure.pi fun _ : M => poissonMeasure lam).real Gᶜ := by
  set P := Measure.pi fun _ : M => poissonMeasure lam with hP
  have hsum := map_pi_poissonMeasure_sum_groups (M := M) (L := Unit) (fun _ => lam)
    (fun _ => Finset.univ) (fun a b hab => (hab (Subsingleton.elim a b)).elim)
  have hpu : (Measure.pi fun _ : Unit => poissonMeasure (∑ _m : M, lam)).map
      (fun x => x ()) = poissonMeasure (Fintype.card M * lam) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (MeasureTheory.measurePreserving_eval (fun _ : Unit => poissonMeasure _) ()).map_eq
  have hlaw : P.map (fun n => ∑ m, n m) = poissonMeasure (Fintype.card M * lam) := by
    rw [← hpu, ← hsum, Measure.map_map (measurable_pi_apply ()) (measurable_of_countable _)]
    rfl
  have hint : ∀ f : (M → ℕ) → ℝ, (∀ n, |f n| ≤ C) → Integrable f P := fun f hf =>
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable C
      (ae_of_all _ fun n => (Real.norm_eq_abs _).le.trans (hf n))
  have hC0 : ∀ r, 0 ≤ C := fun r => (abs_nonneg _).trans (hC r)
  rw [← hlaw, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable, ← integral_sub
      (hint _ fun n => ?_) (hint _ fun n => hC _)]
  swap
  · by_cases hn : n ∈ G
    · simp [hn, hC]
    · simp [hn, hC0 0]
  have hpt : ∀ n, G.indicator (fun n => h (k n)) n - h (∑ m, n m) =
      Gᶜ.indicator (fun n => -h (∑ m, n m)) n := fun n => by
    by_cases hn : n ∈ G
    · simp [hn, hk n hn]
    · simp [hn]
  simp_rw [hpt]
  rw [integral_indicator (Set.to_countable _).measurableSet]
  have := norm_setIntegral_le_of_norm_le_const (μ := P) (s := Gᶜ)
    (f := fun n => -h (∑ m, n m)) (measure_lt_top _ _) fun n _ => by
      rw [norm_neg, Real.norm_eq_abs]
      exact hC _
  rwa [Real.norm_eq_abs] at this

/-- **A function of the marks of the active blocks against a Poisson number of i.i.d. marks.** Let
`F` be a function, bounded by `C`, of the i.i.d. family of Poisson counts and marks. If on a set
`G` of count vectors with values in `{0, 1}` it is the function `h r` of the first marks of the `r`
blocks with a nonzero count, then its mean differs from the mean of `h r (u₁, …, u_r)` over
`r ~ Po(|M| λ)` and i.i.d. marks `u ~ ν^r` by at most `2 C` times the probability that the counts
are not in `G`. -/
theorem abs_integral_sub_integral_poissonMeasure_marks_le (lam : ℝ≥0) (ν : Measure T)
    [IsProbabilityMeasure ν] (G : Set (M → ℕ)) (hG : ∀ n ∈ G, ∀ m, n m ≤ 1)
    {h : ∀ r, (Fin r → T) → ℝ} (hh : ∀ r, Measurable (h r)) {C : ℝ} (hC : ∀ r u, |h r u| ≤ C)
    {F : (M → ℕ × (ℕ → T)) → ℝ}
    (hF : Integrable F (Measure.pi fun _ : M =>
      (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)))
    (hFC : ∀ ω, |F ω| ≤ C)
    (hFG : ∀ ω, (fun m => (ω m).1) ∈ G → F ω = h (Fintype.card {m // (ω m).1 ≠ 0})
      fun j => (ω ((Fintype.equivFin {m // (ω m).1 ≠ 0}).symm j).val).2 0) :
    |∫ ω, F ω ∂(Measure.pi fun _ : M =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) -
        ∫ r, ∫ u, h r u ∂Measure.pi (fun _ : Fin r => ν)
          ∂poissonMeasure (Fintype.card M * lam)| ≤
      2 * C * (Measure.pi fun _ : M =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).real
          {ω | (fun m => (ω m).1) ∉ G} := by
  classical
  set P := Measure.pi fun _ : M => (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)
    with hP
  -- the selected blocks, and the function of their marks cut off outside `G`
  set k : (M → ℕ) → ℕ := fun n => Fintype.card {m // n m ≠ 0}
  set ϕ : ∀ n, Fin (k n) → M := fun n j => ((Fintype.equivFin {m // n m ≠ 0}).symm j).val
  have hϕ (n) : Function.Injective (ϕ n) :=
    Subtype.val_injective.comp (Fintype.equivFin {m // n m ≠ 0}).symm.injective
  set H : ∀ n : M → ℕ, (Fin (k n) → T) → ℝ := fun n u => if n ∈ G then h (k n) u else 0 with hH
  have hHm (n) : Measurable (H n) := by
    by_cases hn : n ∈ G <;> simp only [hH, hn, ↓reduceIte, measurable_const, hh]
  have hHC (n u) : |H n u| ≤ C := by
    by_cases hn : n ∈ G <;>
      simp only [hH, hn, ↓reduceIte, abs_zero, (abs_nonneg _).trans (hC 0 Fin.elim0), hC]
  have hcnt : Measurable fun ω : M → ℕ × (ℕ → T) => fun m => (ω m).1 := by fun_prop
  have hlaw : P.map (fun ω : M → ℕ × (ℕ → T) => fun m => (ω m).1) =
      Measure.pi fun _ : M => poissonMeasure lam := by
    rw [hP, Measure.pi_map_pi (fun _ => measurable_fst.aemeasurable)]
    simp
  have hPG : (Measure.pi fun _ : M => poissonMeasure lam).real Gᶜ =
      P.real {ω | (fun m => (ω m).1) ∉ G} := by
    rw [← hlaw, map_measureReal_apply hcnt (Set.to_countable _).measurableSet]
    rfl
  have h1 := norm_integral_sub_integral_le_of_ae_eq_off hF (Integrable.of_bound
    (measurable_comp_firstMarks k ϕ H hHm).aestronglyMeasurable C (ae_of_all _ fun ω => hHC _ _))
    (s := {ω | (fun m => (ω m).1) ∉ G}) (measure_lt_top _ _) (C := C)
    (ae_of_all _ fun ω hω => by
      have hω' : (fun m => (ω m).1) ∈ G := not_not.1 hω
      rw [hFG ω hω']
      simp only [hH, hω', ↓reduceIte]
      rfl)
    (ae_of_all _ fun ω hω => by
      have hω' : (fun m => (ω m).1) ∉ G := hω
      simpa only [hH, hω', ↓reduceIte, sub_zero, Real.norm_eq_abs] using hFC ω)
  have h2 := abs_integral_ite_sub_integral_poissonMeasure_le lam G k (fun n hn => by
      simp only [k, Fintype.card_subtype, Finset.card_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      have := hG n hn m
      split_ifs <;> omega)
    (h := fun r => ∫ u, h r u ∂Measure.pi (fun _ : Fin r => ν)) (C := C) fun r => by
      simpa using norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin r => ν)
        (ae_of_all _ fun u => (Real.norm_eq_abs _).le.trans (hC r u))
  rw [integral_comp_firstMarks_eq_integral_integral (poissonMeasure lam) ν k ϕ hϕ H hHm hHC,
    Real.norm_eq_abs] at h1
  rw [hPG] at h2
  have h3 (n) : ∫ u, H n u ∂Measure.pi (fun _ : Fin (k n) => ν) = G.indicator (fun n =>
      ∫ u, h (k n) u ∂Measure.pi (fun _ : Fin (k n) => ν)) n := by
    by_cases hn : n ∈ G <;> simp [hH, hn]
  simp only [h3] at h1
  linarith [abs_sub_le _ _ _ |>.trans (add_le_add h1 h2)]

end ProbabilityTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableISup
import LeanMachineLearning.ForMathlib.Order.ConditionallyCompleteLattice.RealSupBounds
import LeanMachineLearning.ForMathlib.Probability.Moments.Symmetrization
import LeanMachineLearning.ForMathlib.Probability.OneSidedEfronStein
import Mathlib.Algebra.Order.Chebyshev
public import TauCeti.Statistics.Learning.Risk.Basic
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Topology.Order.IsLUB

/-!
# The variance of the supremum of an empirical process

Let `x i` be independent and let `Z = ⨆ t, ∑ i, f t i (x i)` for a countable family of functions.
The Efron-Stein inequality bounds the variance of `Z` by three quantities:

* the strong variance `V = ∑ i, 𝔼 ⨆ t, f t i (x i) ^ 2`,
* the weak variance `Σ² = 𝔼 ⨆ t, ∑ i, f t i (x i) ^ 2`,
* the wimpy variance `σ² = ⨆ t, ∑ i, 𝔼 f t i (x i) ^ 2`.

The suprema need not be attained. In the first two theorems both sides may be infinite, and no
integrability is assumed.

## Main results

* `ProbabilityTheory.evariance_iSup_sum_pi_le_sum_lintegral_iSup_sq`: `Var Z ≤ V`.
* `ProbabilityTheory.evariance_iSup_sum_pi_le_of_mem_closure`: the same for a separable family.
* `ProbabilityTheory.evariance_iSup_sum_pi_le`: `Var Z ≤ Σ² + σ²` for centered functions.
* `ProbabilityTheory.memLp_and_variance_iSup_sum_pi_le_of_abs_le`: the same bound for real numbers.
* `ProbabilityTheory.variance_iSup_sum_pi_le_add_average_labelSign`: the same with random signs.
* `ProbabilityTheory.integral_sq_le_of_le_of_le`: the second moment of a bounded increment.
* `ProbabilityTheory.memLp_and_variance_iSup_sum_pi_le`:
  `Var Z ≤ (2 b - 𝔼 Z / n) 𝔼 Z + ∑ i, v i` for functions bounded above by `b`, with nonnegative
  means and with second moments at most `v i`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorems 11.1 and 11.10, Lemma 11.11.
-/

open Function MeasureTheory Set
open scoped ENNReal

public section

namespace ProbabilityTheory

variable {ι T : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (P i)] {f : T → ∀ i, α i → ℝ}

/-- If the supremum of the sums of squares is finite, it bounds the sums of squares. -/
private theorem sum_sq_le_toReal_iSup {κ : Type*} [Fintype κ] {u : T → κ → ℝ}
    (h : ⨆ t, ∑ i, ENNReal.ofReal (u t i ^ 2) ≠ ⊤) (t : T) :
    ∑ i, u t i ^ 2 ≤ (⨆ t, ∑ i, ENNReal.ofReal (u t i ^ 2)).toReal := by
  rw [← ENNReal.ofReal_le_iff_le_toReal h, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact le_iSup (fun t ↦ ∑ i, ENNReal.ofReal (u t i ^ 2)) t

/-- If the supremum of the sums of squares is finite, it bounds the sums. -/
private theorem abs_sum_le_sqrt {κ : Type*} [Fintype κ] {u : T → κ → ℝ}
    (h : ⨆ t, ∑ i, ENNReal.ofReal (u t i ^ 2) ≠ ⊤) (t : T) :
    |∑ i, u t i| ≤
      √(Fintype.card κ * (⨆ t, ∑ i, ENNReal.ofReal (u t i ^ 2)).toReal) :=
  Real.abs_le_sqrt (sq_sum_le_card_mul_sum_sq.trans
    (mul_le_mul_of_nonneg_left (sum_sq_le_toReal_iSup h t) (Nat.cast_nonneg _)))

variable [Countable T]

private theorem measurable_iSup_sum_sq (hf : ∀ t i, Measurable (f t i)) :
    Measurable fun x : ∀ i, α i ↦ ⨆ t, ∑ i, ENNReal.ofReal (f t i (x i) ^ 2) :=
  .iSup fun t ↦ Finset.measurable_fun_sum _ fun i _ ↦
    (((hf t i).comp (measurable_pi_apply i)).pow_const 2).ennreal_ofReal

/-- **The strong variance bounds the variance of a supremum.** For independent `x i` and a countable
family, `Var (⨆ t, ∑ i, f t i (x i)) ≤ ∑ i, 𝔼 ⨆ t, f t i (x i) ^ 2`. Both sides may be infinite. -/
theorem evariance_iSup_sum_pi_le_sum_lintegral_iSup_sq (hf : ∀ t i, Measurable (f t i)) :
    evariance (fun x ↦ ⨆ t, ∑ i, f t i (x i)) (Measure.pi P) ≤
      ∑ i, ∫⁻ y, ⨆ t, ENNReal.ofReal (f t i y ^ 2) ∂P i := by
  classical
  rcases isEmpty_or_nonempty T with hT | hT
  · simp [evariance]
  have hm (i : ι) : Measurable fun y ↦ ⨆ t, ENNReal.ofReal (f t i y ^ 2) :=
    .iSup fun t ↦ ((hf t i).pow_const 2).ennreal_ofReal
  by_cases htop : ∑ i, ∫⁻ y, ⨆ t, ENNReal.ofReal (f t i y ^ 2) ∂P i = ⊤
  · exact htop ▸ le_top
  have hfin (i : ι) : ∀ᵐ y ∂P i, ⨆ t, ENNReal.ofReal (f t i y ^ 2) ≠ ⊤ :=
    (ae_lt_top (hm i) (ENNReal.sum_ne_top.1 htop i (Finset.mem_univ i))).mono fun _ h ↦ h.ne
  refine (evariance_pi_le_sum_lintegral_sub_sq (measurable_iSup_sum_pi hf Finset.univ)
    (a := fun i x ↦ ⨆ t, ∑ j ∈ Finset.univ.erase i, f t j (x j)) (fun i ↦ .iSup fun t ↦
      Finset.measurable_fun_sum _ fun j _ ↦ (hf t j).comp (measurable_pi_apply j))
    fun i x y ↦ iSup_congr fun t ↦ Finset.sum_congr rfl fun j hj ↦ ?_).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)
  · rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [← (measurePreserving_eval P i).lintegral_comp (hm i)]
  refine lintegral_mono_ae ?_
  filter_upwards [(measurePreserving_eval P i).quasiMeasurePreserving.ae (hfin i)] with x hx
  refine ENNReal.ofReal_le_of_le_toReal ?_
  rw [← sq_abs]
  refine (Real.le_sqrt (abs_nonneg _) ENNReal.toReal_nonneg).1 (abs_iSup_sub_iSup_le fun t ↦ ?_)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_right]
  refine Real.abs_le_sqrt ((ENNReal.ofReal_le_iff_le_toReal hx).1 ?_)
  exact le_iSup (fun t ↦ ENNReal.ofReal (f t i (x i) ^ 2)) t

omit [Countable T] in
/-- **The strong variance bounds the variance of a supremum**, for a separable family (Boucheron,
Lugosi and Massart, Exercise 11.3): the index set may be uncountable, if almost surely the values of
the process on a fixed countable set `S` are dense among all its values. -/
theorem evariance_iSup_sum_pi_le_of_mem_closure {S : Set T} (hS : S.Countable)
    (hf : ∀ t ∈ S, ∀ i, Measurable (f t i))
    (hsep : ∀ᵐ x ∂Measure.pi P, ∀ t,
      ∑ i, f t i (x i) ∈ closure ((fun t => ∑ i, f t i (x i)) '' S)) :
    evariance (fun x ↦ ⨆ t, ∑ i, f t i (x i)) (Measure.pi P) ≤
      ∑ i, ∫⁻ y, ⨆ t, ENNReal.ofReal (f t i y ^ 2) ∂P i := by
  have := hS.to_subtype
  have hsup : (fun x : ∀ i, α i ↦ ⨆ t, ∑ i, f t i (x i)) =ᵐ[Measure.pi P]
      fun x ↦ ⨆ s : S, ∑ i, f s i (x i) := hsep.mono fun x hx => by
    have h := TauCeti.csSup_eq_of_subset_of_subset_closure (Set.image_subset_range _ S)
      (Set.range_subset_iff.2 hx)
    rw [Set.image_eq_range] at h
    exact h
  rw [evariance_congr hsup]
  refine (evariance_iSup_sum_pi_le_sum_lintegral_iSup_sq (f := fun s : S => f s)
    fun s i => hf s s.property i).trans (Finset.sum_le_sum fun i _ => lintegral_mono fun y => ?_)
  exact iSup_le fun s => le_iSup (fun t => ENNReal.ofReal (f t i y ^ 2)) s.val

omit [Countable T] in
/-- The mean squared drops of the supremum under resampling, for one member `t` of the family
that is `δ`-close to the supremum. -/
private theorem sum_lintegral_sq_drop_le [DecidableEq ι] {x : ∀ i, α i} {δ : ℝ} {t : T}
    (h2 : ∀ i, MemLp (f t i) 2 (P i)) (h0 : ∀ i, ∫ y, f t i y ∂P i = 0)
    (hb : ∀ i, ∀ᵐ y ∂P i, BddAbove (range fun t ↦ ∑ j, f t j (update x i y j)))
    (ht : (⨆ t, ∑ i, f t i (x i)) ≤ ∑ i, f t i (x i) + δ) :
    ∑ i, ∫⁻ y, ENNReal.ofReal (max ((⨆ t, ∑ j, f t j (x j)) -
      ⨆ t, ∑ j, f t j (update x i y j)) 0 ^ 2) ∂P i ≤
      ENNReal.ofReal (∑ i, (δ + f t i (x i)) ^ 2) +
        ∑ i, ∫⁻ y, ENNReal.ofReal (f t i y ^ 2) ∂P i := by
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi : Integrable (f t i) (P i) := (h2 i).integrable one_le_two
  have hs : Integrable (fun y ↦ f t i y ^ 2) (P i) := (h2 i).integrable_sq
  calc ∫⁻ y, ENNReal.ofReal (max ((⨆ t, ∑ j, f t j (x j)) -
        ⨆ t, ∑ j, f t j (update x i y j)) 0 ^ 2) ∂P i
      ≤ ∫⁻ y, ENNReal.ofReal ((δ + f t i (x i) - f t i y) ^ 2) ∂P i := by
        refine lintegral_mono_ae ((hb i).mono fun y hy ↦ ENNReal.ofReal_le_ofReal ?_)
        have h1 := le_ciSup hy t
        have h3 : ∑ j, f t j (update x i y j) =
            f t i y + ∑ j ∈ Finset.univ.erase i, f t j (x j) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), update_self]
          exact congrArg _ (Finset.sum_congr rfl fun j hj ↦ by
            rw [update_of_ne (Finset.ne_of_mem_erase hj)])
        have h4 := Finset.add_sum_erase _ (fun j ↦ f t j (x j)) (Finset.mem_univ i)
        rw [← sq_abs (δ + _ - _)]
        refine pow_le_pow_left₀ (le_max_right _ _) (max_le (le_trans ?_ (le_abs_self _))
          (abs_nonneg _)) 2
        linarith
    _ = ENNReal.ofReal ((δ + f t i (x i)) ^ 2 + ∫ y, f t i y ^ 2 ∂P i) := by
        set c := δ + f t i (x i)
        have hc : Integrable (fun y ↦ c ^ 2 - 2 * c * f t i y) (P i) :=
          (integrable_const _).sub (hi.const_mul _)
        rw [← ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun _ ↦ sq_nonneg _)]
        · simp only [sub_sq]
          rw [integral_add hc hs, integral_sub (integrable_const _) (hi.const_mul _),
            integral_const_mul, h0 i]
          simp
        · simp only [sub_sq]
          exact hc.add hs
    _ = _ := by
        rw [ENNReal.ofReal_add (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _),
          ofReal_integral_eq_lintegral_ofReal hs (ae_of_all _ fun _ ↦ sq_nonneg _)]

/-- **The weak and the wimpy variance bound the variance of a supremum.** For independent `x i` and
a countable family of centered functions, `Var (⨆ t, ∑ i, f t i (x i))` is at most
`𝔼 ⨆ t, ∑ i, f t i (x i) ^ 2 + ⨆ t, ∑ i, 𝔼 f t i (x i) ^ 2`. Both sides may be infinite. -/
theorem evariance_iSup_sum_pi_le (hf : ∀ t i, Measurable (f t i))
    (h0 : ∀ t i, ∫ y, f t i y ∂P i = 0) :
    evariance (fun x ↦ ⨆ t, ∑ i, f t i (x i)) (Measure.pi P) ≤
      ∫⁻ x, ⨆ t, ∑ i, ENNReal.ofReal (f t i (x i) ^ 2) ∂Measure.pi P +
        ⨆ t, ∑ i, ∫⁻ y, ENNReal.ofReal (f t i y ^ 2) ∂P i := by
  classical
  rcases isEmpty_or_nonempty T with hT | hT
  · simp [evariance]
  set σ := ⨆ t, ∑ i, ∫⁻ y, ENNReal.ofReal (f t i y ^ 2) ∂P i with hσ
  by_cases htop : ∫⁻ x, ⨆ t, ∑ i, ENNReal.ofReal (f t i (x i) ^ 2) ∂Measure.pi P = ⊤
  · simp [htop]
  by_cases hσt : σ = ⊤
  · simp [hσt]
  have hS := measurable_iSup_sum_sq hf
  have hfin := (ae_lt_top hS htop).mono fun _ h ↦ h.ne
  have h2 (t : T) (i : ι) : MemLp (f t i) 2 (P i) := by
    rw [memLp_two_iff_integrable_sq (hf t i).aestronglyMeasurable]
    refine (lintegral_ofReal_ne_top_iff_integrable ((hf t i).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ sq_nonneg _)).1 (ne_top_of_le_ne_top hσt ?_)
    exact (Finset.single_le_sum (f := fun i ↦ ∫⁻ y, ENNReal.ofReal (f t i y ^ 2) ∂P i)
      (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans
        (le_iSup (fun t ↦ ∑ i, ∫⁻ y, ENNReal.ofReal (f t i y ^ 2) ∂P i) t)
  have hW : ∫⁻ x, (⨆ t, ∑ i, ENNReal.ofReal (f t i (x i) ^ 2)) + σ ∂Measure.pi P =
      ∫⁻ x, ⨆ t, ∑ i, ENNReal.ofReal (f t i (x i) ^ 2) ∂Measure.pi P + σ := by
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  rw [← hW]
  refine evariance_pi_le_lintegral_of_sum_lintegral_le (measurable_iSup_sum_pi hf Finset.univ) ?_
  filter_upwards [hfin, ae_all_iff.2 fun i ↦ TauCeti.ae_ae_pi_update P i hfin] with x hx hy
  set M := (⨆ t, ∑ i, ENNReal.ofReal (f t i (x i) ^ 2)).toReal with hM
  have hb (i : ι) : ∀ᵐ y ∂P i, BddAbove (range fun t ↦ ∑ j, f t j (update x i y j)) :=
    (hy i).mono fun y h ↦ bddAbove_range_of_abs_le (abs_sum_le_sqrt h)
  have hlim : Filter.Tendsto (fun δ : ℝ ↦ ENNReal.ofReal
      (Fintype.card ι * δ ^ 2 + 2 * δ * √(Fintype.card ι * M) + M) + σ) (nhdsWithin 0 (Ioi 0))
      (nhds ((⨆ t, ∑ i, ENNReal.ofReal (f t i (x i) ^ 2)) + σ)) := by
    have h : Continuous fun δ : ℝ ↦ ENNReal.ofReal
      (Fintype.card ι * δ ^ 2 + 2 * δ * √(Fintype.card ι * M) + M) + σ :=
      (ENNReal.continuous_ofReal.comp (by fun_prop)).add continuous_const
    convert (h.tendsto 0).mono_left nhdsWithin_le_nhds using 2
    simp [M, ENNReal.ofReal_toReal hx]
  refine ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦ ?_)
  obtain ⟨t, ht⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ t, ∑ i, f t i (x i)) hδ)
  refine (sum_lintegral_sq_drop_le (h2 t) (h0 t) hb (sub_le_iff_le_add.1 ht.le)).trans
    (add_le_add (ENNReal.ofReal_le_ofReal ?_)
      (le_iSup (fun t ↦ ∑ i, ∫⁻ y, ENNReal.ofReal (f t i y ^ 2) ∂P i) t))
  have h3 : ∑ i, (δ + f t i (x i)) ^ 2 =
      Fintype.card ι * δ ^ 2 + 2 * δ * ∑ i, f t i (x i) + ∑ i, f t i (x i) ^ 2 := by
    simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  rw [h3]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (abs_sum_le_sqrt hx t)) (mul_nonneg zero_le_two (le_of_lt hδ))))
    (sum_sq_le_toReal_iSup (u := fun t i ↦ f t i (x i)) hx t)

/-- **The weak and the wimpy variance bound the variance of a supremum**, for centered functions
with square integrable envelopes `F i` and `∑ i, 𝔼 f t i (x i) ^ 2 ≤ v`. -/
theorem memLp_and_variance_iSup_sum_pi_le_of_abs_le [Nonempty T] (hf : ∀ t i, Measurable (f t i))
    (h0 : ∀ t i, ∫ y, f t i y ∂P i = 0) {F : ∀ i, α i → ℝ} (hF : ∀ i, MemLp (F i) 2 (P i))
    (hfF : ∀ i, ∀ᵐ y ∂P i, ∀ t, |f t i y| ≤ F i y) {v : ℝ}
    (hv : ∀ t, ∑ i, ∫ y, f t i y ^ 2 ∂P i ≤ v) :
    MemLp (fun x ↦ ⨆ t, ∑ i, f t i (x i)) 2 (Measure.pi P) ∧
      Var[fun x ↦ ⨆ t, ∑ i, f t i (x i); Measure.pi P] ≤
        ∫ x, ⨆ t, ∑ i, f t i (x i) ^ 2 ∂Measure.pi P + v := by
  have hle : ∀ᵐ x ∂Measure.pi P, ∀ t, ∑ i, f t i (x i) ^ 2 ≤ ∑ i, F i (x i) ^ 2 :=
    (Measure.ae_pi_of_ae hfF).mono fun x hx t ↦ Finset.sum_le_sum fun i _ ↦
      sq_le_sq.2 ((hx i t).trans (le_abs_self _))
  have h2 (t : T) (i : ι) : Integrable (fun y ↦ f t i y ^ 2) (P i) :=
    ((hF i).mono' (hf t i).aestronglyMeasurable ((hfF i).mono fun y hy ↦ hy t)).integrable_sq
  have hS0 (x : ∀ i, α i) : 0 ≤ ⨆ t, ∑ i, f t i (x i) ^ 2 :=
    Real.iSup_nonneg fun t ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hSi : Integrable (fun x ↦ ⨆ t, ∑ i, f t i (x i) ^ 2) (Measure.pi P) := by
    refine Integrable.mono' (g := fun x ↦ ∑ i, F i (x i) ^ 2) (integrable_finsetSum _ fun i _ ↦
      ((hF i).comp_measurePreserving (measurePreserving_eval P i)).integrable_sq)
      (Measurable.iSup fun t ↦ Finset.measurable_fun_sum _ fun i _ ↦
        ((hf t i).comp (measurable_pi_apply i)).pow_const 2).aestronglyMeasurable
      (hle.mono fun x hx ↦ ?_)
    rw [Real.norm_of_nonneg (hS0 x)]
    exact ciSup_le hx
  have hv0 : 0 ≤ v := (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _).trans
    (hv (Classical.arbitrary T))
  have h : evariance (fun x ↦ ⨆ t, ∑ i, f t i (x i)) (Measure.pi P) ≤
      ENNReal.ofReal (∫ x, ⨆ t, ∑ i, f t i (x i) ^ 2 ∂Measure.pi P + v) := by
    refine (evariance_iSup_sum_pi_le hf h0).trans ?_
    rw [ENNReal.ofReal_add (integral_nonneg hS0) hv0,
      ofReal_integral_eq_lintegral_ofReal hSi (ae_of_all _ hS0)]
    refine add_le_add (lintegral_mono_ae (hle.mono fun x hx ↦ iSup_le fun t ↦ ?_))
      (iSup_le fun t ↦ ?_)
    · rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
      exact ENNReal.ofReal_le_ofReal (le_ciSup ⟨_, forall_mem_range.2 hx⟩ t)
    · refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (hv t))
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _]
      exact Finset.sum_congr rfl fun i _ ↦
        (ofReal_integral_eq_lintegral_ofReal (h2 t i) (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
  exact ⟨(evariance_lt_top_iff_memLp (measurable_iSup_sum_pi hf Finset.univ).aestronglyMeasurable).1
    (h.trans_lt ENNReal.ofReal_lt_top),
    ENNReal.toReal_le_of_le_ofReal (add_nonneg (integral_nonneg hS0) hv0) h⟩

/-- **The second moment of a bounded increment.** If `Y ≤ D ≤ b`, `Y ≤ a` and `0 ≤ 𝔼 Y`, then
`𝔼 D² ≤ (a + b) 𝔼 D + 𝔼 Y²`. -/
theorem integral_sq_le_of_le_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {D Y : Ω → ℝ} {a b : ℝ} (hab : 0 ≤ a + b) (hD : MemLp D 2 μ)
    (hY : MemLp Y 2 μ) (hYD : Y ≤ᵐ[μ] D) (hDb : ∀ᵐ ω ∂μ, D ω ≤ b) (hYa : ∀ᵐ ω ∂μ, Y ω ≤ a)
    (hY0 : 0 ≤ ∫ ω, Y ω ∂μ) :
    ∫ ω, D ω ^ 2 ∂μ ≤ (a + b) * ∫ ω, D ω ∂μ + ∫ ω, Y ω ^ 2 ∂μ := by
  have hD1 := (hD.integrable one_le_two).const_mul (a + b)
  have hY1 := (hY.integrable one_le_two).const_mul (a + b)
  have h : ∫ ω, (D ω ^ 2 - (a + b) * D ω) ∂μ ≤ ∫ ω, (Y ω ^ 2 - (a + b) * Y ω) ∂μ := by
    refine integral_mono_ae (hD.integrable_sq.sub hD1) (hY.integrable_sq.sub hY1) ?_
    filter_upwards [hYD, hDb, hYa] with ω h1 h2 h3
    have := mul_nonneg (sub_nonneg.2 h1) (add_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3))
    linarith
  rw [integral_sub hD.integrable_sq hD1, integral_sub hY.integrable_sq hY1, integral_const_mul,
    integral_const_mul] at h
  linarith [mul_nonneg hab hY0]

omit [Countable T] [Fintype ι] in
/-- The increment of the supremum in one coordinate, as a function of this coordinate. -/
private theorem integral_sq_increment_le [Nonempty T] {i : ι} {A b v : ℝ} {c : T → ℝ}
    {D : α i → ℝ} (hb0 : 0 ≤ b) (hDL : MemLp D 2 (P i)) (h2 : ∀ t, MemLp (f t i) 2 (P i))
    (h0 : ∀ t, 0 ≤ ∫ y, f t i y ∂P i) (hv : ∀ t, ∫ y, f t i y ^ 2 ∂P i ≤ v)
    (hb : ∀ᵐ y ∂P i, ∀ t, f t i y ≤ b) (hDb : ∀ᵐ y ∂P i, D y ≤ b) (hA : A = ⨆ t, c t)
    (hD : ∀ᵐ y ∂P i, ∀ t, f t i y + c t - A ≤ D y) :
    ∫ y, D y ^ 2 ∂P i ≤ 2 * b * ∫ y, D y ∂P i + v := by
  have hD1 := hDL.integrable one_le_two
  have hlim : Filter.Tendsto (fun δ : ℝ ↦ (b + (b + δ)) * (∫ y, D y ∂P i + δ) + v -
      2 * δ * (∫ y, D y ∂P i) - δ ^ 2) (nhdsWithin 0 (Ioi 0))
      (nhds (2 * b * ∫ y, D y ∂P i + v)) := by
    have h : Continuous fun δ : ℝ ↦ (b + (b + δ)) * (∫ y, D y ∂P i + δ) + v -
      2 * δ * (∫ y, D y ∂P i) - δ ^ 2 := by fun_prop
    convert (h.tendsto 0).mono_left nhdsWithin_le_nhds using 2
    ring
  refine ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun δ (hδ : 0 < δ) ↦ ?_)
  obtain ⟨t, ht⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ t, c t) hδ)
  have h := integral_sq_le_of_le_of_le (D := fun y ↦ D y + δ) (a := b) (b := b + δ)
    (by positivity) (hDL.add (memLp_const δ)) (h2 t)
    (hD.mono fun y hy ↦ by have := hy t; simp only; linarith)
    (hDb.mono fun y hy ↦ by linarith) (hb.mono fun y hy ↦ hy t) (h0 t)
  have h3 : ∫ y, (D y + δ) ^ 2 ∂P i =
      ∫ y, D y ^ 2 ∂P i + 2 * δ * ∫ y, D y ∂P i + δ ^ 2 := by
    have h4 : Integrable (fun y ↦ 2 * δ * D y) (P i) := hD1.const_mul _
    have h5 : Integrable (fun y ↦ D y ^ 2 + 2 * δ * D y) (P i) := hDL.integrable_sq.add h4
    simp_rw [show ∀ y, (D y + δ) ^ 2 = D y ^ 2 + 2 * δ * D y + δ ^ 2 from fun y ↦ by ring]
    rw [integral_add h5 (integrable_const _), integral_add hDL.integrable_sq h4,
      integral_const_mul]
    simp
  rw [h3, integral_add hD1 (integrable_const _)] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  linarith [hv t]

section Bounded

variable [Nonempty T] {b : ℝ}

omit [∀ i, MeasurableSpace (α i)] [Fintype ι] [Countable T] [Nonempty T] in
private theorem bddAbove_range_sum {x : ∀ i, α i} (h : ∀ i t, f t i (x i) ≤ b) (u : Finset ι) :
    BddAbove (range fun t ↦ ∑ j ∈ u, f t j (x j)) :=
  ⟨∑ _j ∈ u, b, forall_mem_range.2 fun t ↦ Finset.sum_le_sum fun j _ ↦ h j t⟩

private theorem memLp_iSup_sum (hf : ∀ t i, Measurable (f t i))
    (hb : ∀ i, ∀ᵐ y ∂P i, ∀ t, f t i y ≤ b) (h2 : ∀ t i, MemLp (f t i) 2 (P i)) (u : Finset ι) :
    MemLp (fun x : ∀ i, α i ↦ ⨆ t, ∑ j ∈ u, f t j (x j)) 2 (Measure.pi P) := by
  obtain ⟨t₀⟩ := ‹Nonempty T›
  have h : MemLp (fun x : ∀ i, α i ↦ ∑ j ∈ u, f t₀ j (x j)) 2 (Measure.pi P) :=
    memLp_finsetSum _ fun j _ ↦ (h2 t₀ j).comp_measurePreserving (measurePreserving_eval P j)
  refine (h.norm.add (memLp_const |∑ _j ∈ u, b|)).mono' (Measurable.iSup fun t ↦
    Finset.measurable_fun_sum _ fun j _ ↦
      (hf t j).comp (measurable_pi_apply j)).aestronglyMeasurable ?_
  filter_upwards [Measure.ae_pi_of_ae hb] with x hx
  have h1 := le_ciSup (bddAbove_range_sum hx u) t₀
  have h2 : ⨆ t, ∑ j ∈ u, f t j (x j) ≤ ∑ _j ∈ u, b :=
    ciSup_le fun t ↦ Finset.sum_le_sum fun j _ ↦ hx j t
  simp only [Pi.add_apply, Real.norm_eq_abs]
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith [neg_abs_le (∑ j ∈ u, f t₀ j (x j)), abs_nonneg (∑ _j ∈ u, b)]
  · linarith [le_abs_self (∑ _j ∈ u, b), abs_nonneg (∑ j ∈ u, f t₀ j (x j))]

omit [∀ i, MeasurableSpace (α i)] [Countable T] in
/-- The increments of the supremum add up to at most the supremum. -/
private theorem sum_iSup_sub_iSup_le [DecidableEq ι] {x : ∀ i, α i} (h : ∀ i t, f t i (x i) ≤ b) :
    ∑ i, ((⨆ t, ∑ j, f t j (x j)) - ⨆ t, ∑ j ∈ Finset.univ.erase i, f t j (x j)) ≤
      ⨆ t, ∑ j, f t j (x j) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hδ : 0 < ε / (Fintype.card ι + 1) := by positivity
  obtain ⟨t, ht⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ t, ∑ j, f t j (x j)) hδ)
  calc _ ≤ ∑ i, (f t i (x i) + ε / (Fintype.card ι + 1)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 := le_ciSup (bddAbove_range_sum h (Finset.univ.erase i)) t
        have h2 := Finset.add_sum_erase _ (fun j ↦ f t j (x j)) (Finset.mem_univ i)
        linarith
    _ = ∑ i, f t i (x i) + Fintype.card ι * (ε / (Fintype.card ι + 1)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := by
        refine add_le_add (le_ciSup (bddAbove_range_sum h Finset.univ) t) ?_
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        linarith

/-- The mean squared increment of the supremum in one coordinate. -/
private theorem integral_sq_iSup_sub_iSup_le [DecidableEq ι] (hf : ∀ t i, Measurable (f t i))
    (hb0 : 0 ≤ b) (hb : ∀ i, ∀ᵐ y ∂P i, ∀ t, f t i y ≤ b) (h2 : ∀ t i, MemLp (f t i) 2 (P i))
    (h0 : ∀ t i, 0 ≤ ∫ y, f t i y ∂P i) {v : ℝ} (i : ι) (hv : ∀ t, ∫ y, f t i y ^ 2 ∂P i ≤ v) :
    ∫ x, ((⨆ t, ∑ j, f t j (x j)) - ⨆ t, ∑ j ∈ Finset.univ.erase i, f t j (x j)) ^ 2
      ∂Measure.pi P ≤ 2 * b * ∫ x, ((⨆ t, ∑ j, f t j (x j)) -
        ⨆ t, ∑ j ∈ Finset.univ.erase i, f t j (x j)) ∂Measure.pi P + v := by
  set D : (∀ i, α i) → ℝ := fun x ↦
    (⨆ t, ∑ j, f t j (x j)) - ⨆ t, ∑ j ∈ Finset.univ.erase i, f t j (x j) with hD
  have hDL : MemLp D 2 (Measure.pi P) :=
    (memLp_iSup_sum hf hb h2 Finset.univ).sub (memLp_iSup_sum hf hb h2 (Finset.univ.erase i))
  have hD1 := hDL.integrable one_le_two
  have hi := (TauCeti.integrable_comp_update_prod P i hD1)
  rw [← TauCeti.integral_integral_update_pi P i hDL.integrable_sq,
    ← TauCeti.integral_integral_update_pi P i hD1]
  have hrhs : ∫ x, (2 * b * ∫ y, D (update x i y) ∂P i + v) ∂Measure.pi P =
      2 * b * ∫ x, ∫ y, D (update x i y) ∂P i ∂Measure.pi P + v := by
    rw [integral_add (hi.integral_prod_left.const_mul _) (integrable_const _), integral_const_mul]
    simp
  rw [← hrhs]
  refine integral_mono_ae (TauCeti.integrable_comp_update_prod P i hDL.integrable_sq
    ).integral_prod_left ((hi.integral_prod_left.const_mul _).add (integrable_const _)) ?_
  filter_upwards [Measure.ae_pi_of_ae hb, TauCeti.ae_memLp_pi_update P i hDL] with x hx hxL
  set c : T → ℝ := fun t ↦ ∑ j ∈ Finset.univ.erase i, f t j (x j) with hc
  have hsum (t : T) (y : α i) : ∑ j, f t j (update x i y j) = f t i y + c t := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), update_self]
    exact congrArg _ (Finset.sum_congr rfl fun j hj ↦ by
      rw [update_of_ne (Finset.ne_of_mem_erase hj)])
  have hDu (y : α i) : D (update x i y) = (⨆ t, (f t i y + c t)) - ⨆ t, c t := by
    simp only [hD, hsum]
    exact congrArg _ (iSup_congr fun t ↦ Finset.sum_congr rfl fun j hj ↦ by
      rw [update_of_ne (Finset.ne_of_mem_erase hj)])
  have hcb : BddAbove (range c) := bddAbove_range_sum hx _
  refine integral_sq_increment_le (c := c) hb0 hxL (fun t ↦ h2 t i) (fun t ↦ h0 t i) hv (hb i)
    ?_ rfl ?_
  · refine (hb i).mono fun y hy ↦ ?_
    rw [hDu, sub_le_iff_le_add]
    exact ciSup_le fun t ↦ add_le_add (hy t) (le_ciSup hcb t)
  · refine (hb i).mono fun y hy t ↦ ?_
    rw [hDu]
    refine sub_le_sub_right (le_ciSup (f := fun t ↦ f t i y + c t) ?_ t) _
    exact ⟨b + ⨆ t, c t, forall_mem_range.2 fun t ↦ add_le_add (hy t) (le_ciSup hcb t)⟩

/-- A bound for `𝔼 D²` gives one for `𝔼 (D - c)²`. -/
private theorem integral_sub_const_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {D : Ω → ℝ} (hD : MemLp D 2 μ) (c : ℝ) {B v : ℝ}
    (h : ∫ ω, D ω ^ 2 ∂μ ≤ B * ∫ ω, D ω ∂μ + v) :
    ∫ ω, (D ω - c) ^ 2 ∂μ ≤ (B - 2 * c) * ∫ ω, D ω ∂μ + v + c ^ 2 := by
  have h1 (ω : Ω) : (D ω - c) ^ 2 = D ω ^ 2 - 2 * c * D ω + c ^ 2 := by ring
  simp only [h1]
  rw [integral_add (by exact hD.integrable_sq.sub ((hD.integrable one_le_two).const_mul _))
    (integrable_const _), integral_sub hD.integrable_sq
    ((hD.integrable one_le_two).const_mul _), integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  linarith

/-- **The variance of the supremum of a bounded process** (Boucheron, Lugosi and Massart,
Theorem 11.10 and Exercise 11.17). Let `x i` be independent for the `n` indices `i`, and let the
members of a countable family satisfy `f t i ≤ b` and `0 ≤ 𝔼 f t i (x i)`. For the supremum
`Z = ⨆ t, ∑ i, f t i (x i)` we have `Var Z ≤ (2 b - 𝔼 Z / n) 𝔼 Z + ∑ i, v i` if
`𝔼 f t i (x i) ^ 2 ≤ v i` for all `t`. -/
theorem memLp_and_variance_iSup_sum_pi_le (hf : ∀ t i, Measurable (f t i)) (hb0 : 0 ≤ b)
    (hb : ∀ i, ∀ᵐ y ∂P i, ∀ t, f t i y ≤ b) (h2 : ∀ t i, MemLp (f t i) 2 (P i))
    (h0 : ∀ t i, 0 ≤ ∫ y, f t i y ∂P i) {v : ι → ℝ}
    (hv : ∀ t i, ∫ y, f t i y ^ 2 ∂P i ≤ v i) :
    MemLp (fun x ↦ ⨆ t, ∑ i, f t i (x i)) 2 (Measure.pi P) ∧
      Var[fun x ↦ ⨆ t, ∑ i, f t i (x i); Measure.pi P] ≤
        (2 * b - (∫ x, ⨆ t, ∑ i, f t i (x i) ∂Measure.pi P) / Fintype.card ι) *
          ∫ x, ⨆ t, ∑ i, f t i (x i) ∂Measure.pi P + ∑ i, v i := by
  classical
  have hZ := memLp_iSup_sum hf hb h2 Finset.univ
  have hD (i : ι) : MemLp (fun x : ∀ i, α i ↦ (⨆ t, ∑ j, f t j (x j)) -
      ⨆ t, ∑ j ∈ Finset.univ.erase i, f t j (x j)) 2 (Measure.pi P) :=
    hZ.sub (memLp_iSup_sum hf hb h2 (Finset.univ.erase i))
  have hD1 (i : ι) := (hD i).integrable one_le_two
  refine ⟨hZ, ?_⟩
  set m := ∫ x, ⨆ t, ∑ i, f t i (x i) ∂Measure.pi P with hm
  set c := m / Fintype.card ι with hc
  have hmb : m ≤ Fintype.card ι * b := by
    refine (integral_mono_ae (hZ.integrable one_le_two) (integrable_const (Fintype.card ι * b))
      ((Measure.ae_pi_of_ae hb).mono fun x hx ↦ ciSup_le fun t ↦ ?_)).trans_eq (by simp)
    exact (Finset.sum_le_sum fun i _ ↦ hx i t).trans_eq (by simp)
  have hcb : c ≤ b := div_le_of_le_mul₀ (Nat.cast_nonneg _) hb0 (by rwa [mul_comm])
  have hDc (i : ι) := ((hD i).sub (memLp_const c)).integrable_sq
  have hDi (i : ι) := integral_sq_iSup_sub_iSup_le hf hb0 hb h2 h0 i fun t ↦ hv t i
  have hsum : ∑ i, ∫ x, ((⨆ t, ∑ j, f t j (x j)) -
      ⨆ t, ∑ j ∈ Finset.univ.erase i, f t j (x j)) ∂Measure.pi P ≤ m := by
    rw [← integral_finsetSum _ fun i _ ↦ hD1 i]
    exact integral_mono_ae (integrable_finsetSum _ fun i _ ↦ hD1 i) (hZ.integrable one_le_two)
      ((Measure.ae_pi_of_ae hb).mono fun x hx ↦ sum_iSup_sub_iSup_le hx)
  refine (memLp_and_variance_pi_le_integral_of_sum_sq_sub_le (measurable_iSup_sum_pi hf Finset.univ)
    (a := fun i x ↦ (⨆ t, ∑ j ∈ Finset.univ.erase i, f t j (x j)) + c)
    (integrable_finsetSum _ fun i _ ↦ hDc i) (fun i ↦ (Measurable.iSup fun t ↦
      Finset.measurable_fun_sum _ fun j _ ↦ (hf t j).comp (measurable_pi_apply j)).add_const c)
    (fun i x y ↦ congrArg (· + c) (iSup_congr fun t ↦ Finset.sum_congr rfl fun j hj ↦ by
      rw [update_of_ne (Finset.ne_of_mem_erase hj)]))
    (ae_of_all _ fun x ↦ Finset.sum_le_sum fun i _ ↦
      (congrArg (· ^ 2) (sub_sub _ _ _).symm).le)).2.trans ?_
  rw [integral_finsetSum _ fun i _ ↦ hDc i]
  refine (Finset.sum_le_sum fun i _ ↦ (integral_sub_const_sq_le (hD i) c (hDi i))).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ]
  have hcm : Fintype.card ι * c ^ 2 = c * m := by
    rcases eq_or_ne (Fintype.card ι : ℝ) 0 with h | h
    · simp [hc, h]
    · rw [hc]
      field_simp
  nlinarith [mul_le_mul_of_nonneg_left hsum (sub_nonneg.2 hcb)]

end Bounded

section Symmetrized

open Finset TauCeti

variable {Z : Type*} [MeasurableSpace Z] (μ : ι → Measure Z) [∀ i, IsProbabilityMeasure (μ i)]
  [Nonempty T] {f : T → ι → Z → ℝ} {F : ι → Z → ℝ}

/-- **The variance of a supremum and the symmetrized squares** (Boucheron, Lugosi and Massart,
Exercise 11.19, last inequality, for any independent variables): for centered functions with square
integrable envelopes and `∑ i, 𝔼 f t i (x i) ^ 2 ≤ v`, the variance of `⨆ t, ∑ i, f t i (x i)` is at
most `2 v` plus twice the mean of `⨆ t, ∑ i, σ i * f t i (x i) ^ 2` with independent uniform
signs. -/
theorem variance_iSup_sum_pi_le_add_average_labelSign [DecidableEq ι]
    (hf : ∀ t i, Measurable (f t i)) (h0 : ∀ t i, ∫ y, f t i y ∂μ i = 0)
    (hF : ∀ i, MemLp (F i) 2 (μ i)) (hfF : ∀ i, ∀ᵐ y ∂μ i, ∀ t, |f t i y| ≤ F i y) {v : ℝ}
    (hv : ∀ t, ∑ i, ∫ y, f t i y ^ 2 ∂μ i ≤ v) :
    Var[fun x ↦ ⨆ t, ∑ i, f t i (x i); Measure.pi μ] ≤
      2 * v + 2 * (((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool,
        ∫ x, ⨆ t, ∑ i, labelSign (σ i) * f t i (x i) ^ 2 ∂Measure.pi μ) := by
  have hsq (i : ι) : ∀ᵐ y ∂μ i, ∀ t, |f t i y ^ 2| ≤ F i y ^ 2 := (hfF i).mono fun y hy t => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hy t) 2
  have hFi (i : ι) : Integrable (fun y => F i y ^ 2) (μ i) := (hF i).integrable_sq
  have hm (t : T) (i : ι) : Measurable fun y => f t i y ^ 2 := (hf t i).pow_const 2
  have hs (σ : ι → Bool) := integrable_iSup_sum_labelSign_mul μ (f := fun t i y => f t i y ^ 2)
    hm hFi hsq σ
  have h1 := integral_comp_iSup_sum_sub_integral_le μ (f := fun t i y => f t i y ^ 2) hm hFi hsq
    (convexOn_id convex_univ) monotone_id fun σ => (hs σ).const_mul 2
  have h2 := integrable_comp_iSup_sum_sub_integral μ (f := fun t i y => f t i y ^ 2) hm hFi hsq
    (convexOn_id convex_univ) monotone_id fun σ => (hs σ).const_mul 2
  simp only [id, integral_const_mul, ← mul_sum, mul_left_comm _ (2 : ℝ)] at h1 h2
  have h3 : ∫ x, ⨆ t, ∑ i, f t i (x i) ^ 2 ∂Measure.pi μ ≤
      ∫ x, ⨆ t, ∑ i, (f t i (x i) ^ 2 - ∫ y, f t i y ^ 2 ∂μ i) ∂Measure.pi μ + v := by
    have h4 : Integrable (fun x : ι → Z => ⨆ t, ∑ i, f t i (x i) ^ 2) (Measure.pi μ) := by
      simpa using hs fun _ => true
    have h5 : ∫ x, (⨆ t, ∑ i, (f t i (x i) ^ 2 - ∫ y, f t i y ^ 2 ∂μ i)) + v ∂Measure.pi μ =
        ∫ x, ⨆ t, ∑ i, (f t i (x i) ^ 2 - ∫ y, f t i y ^ 2 ∂μ i) ∂Measure.pi μ + v := by
      rw [integral_add h2 (integrable_const v)]
      simp
    rw [← h5]
    refine integral_mono_ae h4 (h2.add (integrable_const v)) ?_
    filter_upwards [Measure.ae_pi_of_ae hsq] with x hx
    refine ciSup_le fun t => ?_
    have hb : BddAbove (Set.range fun t => ∑ i, (f t i (x i) ^ 2 - ∫ y, f t i y ^ 2 ∂μ i)) :=
      ⟨∑ i, F i (x i) ^ 2, Set.forall_mem_range.2 fun t => sum_le_sum fun i _ =>
        (sub_le_self _ (integral_nonneg fun y => sq_nonneg _)).trans
          ((le_abs_self _).trans (hx i t))⟩
    have h6 := le_ciSup hb t
    rw [sum_sub_distrib] at h6
    linarith [hv t]
  have h7 := (memLp_and_variance_iSup_sum_pi_le_of_abs_le hf h0 hF hfF hv).2
  linarith

end Symmetrized

end ProbabilityTheory

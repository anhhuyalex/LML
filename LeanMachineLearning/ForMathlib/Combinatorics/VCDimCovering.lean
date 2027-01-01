/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import TauCeti.Combinatorics.SetFamily.VCDimSet
import LeanMachineLearning.ForMathlib.Combinatorics.SetFamily.CubeEdges
import LeanMachineLearning.ForMathlib.Combinatorics.VCDimImage
import LeanMachineLearning.ForMathlib.Data.Finset.MaximalPairwise
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.SpecialFunctions.Choose
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Haussler's bound for the packing numbers of a VC class

Let `C` be a class of sets of VC dimension at most `d`, and let `μ` be a probability measure. If
finitely many sets of `C` have symmetric differences of measure at least `ρ`, then there are at most
`e (d + 1) (2 e / ρ) ^ d` of them. So `C` has an `ε`-net in `L²(μ)` with at most `(2 e / ε) ^ (2 d)`
elements. The exponent `2 d` is the best possible; see `Combinatorics/SmallSetsCovering.lean`.

The proof is the one of Haussler in the form of Chazelle, for independent points of law `μ` in
place of a random subset of a finite set. Let `m` sets `A k` be given, and let `x 1, …, x n` be
independent points of law `μ`. Give each set `t` of indices the weight `w t`, the number of the sets
`A k` with the trace `t`, and give each edge of the cube the smaller weight of its two ends. The
weight of all edges is at most `d m`, by the bound for the density of a one-inclusion graph. For a
lower bound fix all points but `x i`. The sets with a common trace on the other points are split by
`x i`, and since their distances are at least `ρ`, the smaller part has on average at least
`ρ (b - 1) / 2` elements if there are `b` of these sets. By the Sauer–Shelah lemma there are at most
`M = ∑ k ≤ d, (n - 1).choose k` traces on the other points. So `n ρ (m - M) / 2 ≤ d m`, and the
result follows with `n` about `2 (d + 1) / ρ`.

## Main results

* `Set.card_le_of_vcDimSet_le_of_separated`: Haussler's packing lemma.
* `Set.log_card_le_of_vcDimSet_le_of_separated`: the bound `(2 e / ε) ^ (2 d)` for `ρ = ε ^ 2`.
* `Set.exists_finset_cover_of_vcDimSet_le`: covering numbers.

## References

* D. Haussler, *Sphere packing numbers for subsets of the Boolean `n`-cube with bounded
  Vapnik–Chervonenkis dimension*, Journal of Combinatorial Theory, Series A 69 (1995), 217–232.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Lemma 13.6.
* R. van Handel, *Probability in High Dimension*, version of December 2016, Theorem 7.16 and
  Problem 7.6(c).
-/

public section

open Finset MeasureTheory Real
open scoped symmDiff

variable {X κ ι : Type*} {mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ] {ρ : ℝ}
  {A : κ → Set X}

omit [IsProbabilityMeasure μ] in
private theorem nullMeasurableSet_symmDiff {s t : Set X} (hs : NullMeasurableSet s μ)
    (ht : NullMeasurableSet t μ) : NullMeasurableSet (s ∆ t) μ :=
  (hs.diff ht).union (ht.diff hs)

/-- A function of the truth of finitely many statements `y ∈ A k` is integrable. -/
private theorem integrable_comp_mem [Finite κ] (hA : ∀ k, NullMeasurableSet (A k) μ)
    (F : (κ → Prop) → ℝ) : Integrable (fun y ↦ F fun k ↦ y ∈ A k) μ :=
  Integrable.of_finite.comp_aemeasurable (.of_eval fun k ↦ (hA k).mem)

private theorem integrable_min_card_filter [Finite κ] (hA : ∀ k, NullMeasurableSet (A k) μ)
    (C : Finset κ) [∀ y k, Decidable (y ∈ A k)] :
    Integrable (fun y ↦ ((min #{k ∈ C | y ∉ A k} #{k ∈ C | y ∈ A k} : ℕ) : ℝ)) μ := by
  classical
  convert integrable_comp_mem hA fun p ↦ ((min #{k ∈ C | ¬p k} #{k ∈ C | p k} : ℕ) : ℝ)

/-- Of `b` sets with pairwise distances at least `ρ`, a random point separates on average at least
`ρ (b - 1) / 2` from the others. -/
private theorem mul_card_sub_one_le_integral_min [Finite κ]
    (hA : ∀ k, NullMeasurableSet (A k) μ) (hsep : Pairwise fun k l ↦ ρ ≤ μ.real (A k ∆ A l))
    [∀ y k, Decidable (y ∈ A k)] {C : Finset κ} (hC : C.Nonempty) :
    ρ / 2 * (#C - 1) ≤
      ∫ y, ((min #{k ∈ C | y ∉ A k} #{k ∈ C | y ∈ A k} : ℕ) : ℝ) ∂μ := by
  classical
  have hb : (0 : ℝ) < #C := Nat.cast_pos.2 hC.card_pos
  have hind (k l : κ) : Integrable ((A k ∆ A l).indicator fun _ ↦ (1 : ℝ)) μ :=
    (integrable_const _).indicator₀ (nullMeasurableSet_symmDiff (hA k) (hA l))
  have hpt (y : X) : ∑ k ∈ C, ∑ l ∈ C, (A k ∆ A l).indicator (fun _ ↦ (1 : ℝ)) y =
      2 * (#{k ∈ C | y ∉ A k} * #{k ∈ C | y ∈ A k}) := by
    have h (k l : κ) : (A k ∆ A l).indicator (fun _ ↦ (1 : ℝ)) y =
        (if y ∈ A k then 1 else 0) * (if y ∉ A l then 1 else 0) +
          (if y ∉ A k then 1 else 0) * (if y ∈ A l then 1 else 0) := by
      by_cases h1 : y ∈ A k <;> by_cases h2 : y ∈ A l <;>
        simp [Set.indicator, Set.mem_symmDiff, h1, h2]
    simp_rw [h, sum_add_distrib, ← mul_sum]
    simp_rw [← sum_mul, sum_boole]
    ring
  have hle (y : X) : 2 * ((#{k ∈ C | y ∉ A k} : ℝ) * #{k ∈ C | y ∈ A k}) ≤
      2 * #C * (min #{k ∈ C | y ∉ A k} #{k ∈ C | y ∈ A k} : ℕ) := by
    have h : #{k ∈ C | y ∈ A k} + #{k ∈ C | y ∉ A k} = #C := card_filter_add_card_filter_not _
    have h1 : #{k ∈ C | y ∉ A k} * #{k ∈ C | y ∈ A k} ≤
        #C * min #{k ∈ C | y ∉ A k} #{k ∈ C | y ∈ A k} := by
      rw [← min_mul_max, mul_comm]
      exact Nat.mul_le_mul_right _ (max_le (by omega) (by omega))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) zero_le_two
  have hmeas := integrable_min_card_filter hA C
  have hind' (k : κ) : Integrable (fun y ↦ ∑ l ∈ C, (A k ∆ A l).indicator (fun _ ↦ (1 : ℝ)) y) μ :=
    integrable_finsetSum _ fun l _ ↦ hind k l
  have hint := integral_mono (integrable_finsetSum _ fun k _ ↦ hind' k)
    (hmeas.const_mul (2 * #C)) fun y ↦ (hpt y).trans_le (hle y)
  rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hind' k] at hint
  have hlow : ρ * (#C * (#C - 1)) ≤ ∑ k ∈ C, ∫ y, ∑ l ∈ C, (A k ∆ A l).indicator (fun _ ↦ 1) y ∂μ :=
    calc ρ * (#C * (#C - 1)) = ∑ k ∈ C, ∑ l ∈ C.erase k, ρ := by
          have h (k) (hk : k ∈ C) : ∑ l ∈ C.erase k, ρ = (#C - 1) * ρ := by
            rw [sum_const, card_erase_of_mem hk, nsmul_eq_mul, Nat.cast_pred hC.card_pos]
          rw [sum_congr rfl h, sum_const, nsmul_eq_mul]
          ring
      _ ≤ _ := by
          refine sum_le_sum fun k hk ↦ ?_
          rw [integral_finsetSum _ fun l _ ↦ hind k l]
          refine (sum_le_sum fun l hl ↦ ?_).trans
            (sum_le_sum_of_subset_of_nonneg (erase_subset k C) fun l hl _ ↦
              integral_nonneg fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)
          rw [integral_indicator₀ (nullMeasurableSet_symmDiff (hA k) (hA l)), setIntegral_const,
            smul_eq_mul, mul_one]
          exact hsep (ne_of_mem_erase hl).symm
  have h := hlow.trans hint
  have h' : #C * (ρ / 2 * (#C - 1)) ≤
      #C * ∫ y, ((min #{k ∈ C | y ∉ A k} #{k ∈ C | y ∈ A k} : ℕ) : ℝ) ∂μ := by linarith
  exact le_of_mul_le_mul_left h' hb

/-- The average weight of the edges in the direction of one sample point `y`: the sets `A k` are
divided into classes by a label `e k`, and `y` splits each class. -/
private theorem mul_card_sub_card_image_le_integral_sum_min [Fintype ι] [Fintype κ]
    [DecidableEq ι] [∀ y k, Decidable (y ∈ A k)]
    (hA : ∀ k, NullMeasurableSet (A k) μ) (hsep : Pairwise fun k l ↦ ρ ≤ μ.real (A k ∆ A l))
    {i : ι} {e : κ → Finset ι} (he : ∀ k, i ∉ e k) :
    ρ / 2 * (Fintype.card κ - #(univ.image e)) ≤ ∫ y, ((∑ t with i ∉ t,
      min #{k ∈ ({k | e k = t} : Finset κ) | y ∉ A k}
        #{k ∈ ({k | e k = t} : Finset κ) | y ∈ A k} : ℕ) : ℝ) ∂μ := by
  simp_rw [Nat.cast_sum]
  rw [integral_finsetSum _ fun t _ ↦ integrable_min_card_filter hA _]
  have hsub : univ.image e ⊆ ({t | i ∉ t} : Finset (Finset ι)) := by
    intro t ht
    obtain ⟨k, -, rfl⟩ := mem_image.1 ht
    simp [he]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦
    integral_nonneg fun y ↦ Nat.cast_nonneg _)
  refine le_trans ?_ (sum_le_sum fun t ht ↦ mul_card_sub_one_le_integral_min hA hsep ?_)
  · rw [← mul_sum, sum_sub_distrib, ← Nat.cast_sum]
    rw [sum_const, nsmul_eq_mul, mul_one]
    rw [← card_eq_sum_card_image e univ, card_univ]
  · obtain ⟨k, -, rfl⟩ := mem_image.1 ht
    exact ⟨k, by simp⟩

/-- The numbers of the sets `A k` with the traces `t` and `insert i t` on a sample `x`, in terms of
the traces on the other points and of the point `x i = y`. -/
private theorem card_filter_trace_update [Fintype ι] [Fintype κ] [DecidableEq ι]
    [∀ y k, Decidable (y ∈ A k)] (x : ι → X) {i : ι} (y : X) {t : Finset ι} (hi : i ∉ t) :
    #{k | ({j | Function.update x i y j ∈ A k} : Finset ι) = t} =
        #{k ∈ ({k | ({j ∈ univ.erase i | x j ∈ A k} : Finset ι) = t} : Finset κ) | y ∉ A k} ∧
      #{k | ({j | Function.update x i y j ∈ A k} : Finset ι) = insert i t} =
        #{k ∈ ({k | ({j ∈ univ.erase i | x j ∈ A k} : Finset ι) = t} : Finset κ) | y ∈ A k} := by
  set e : κ → Finset ι := fun k ↦ {j ∈ univ.erase i | x j ∈ A k}
  have hie (k) : i ∉ e k := by simp [e]
  have hu (k) : ({j | Function.update x i y j ∈ A k} : Finset ι) =
      if y ∈ A k then insert i (e k) else e k := by
    ext j
    by_cases hk : y ∈ A k <;> rcases eq_or_ne j i with rfl | hj <;> simp [e, *]
  have h1 (k) : insert i (e k) ≠ t := fun h ↦ hi (h ▸ mem_insert_self i _)
  have h2 (k) : e k ≠ insert i t := fun h ↦ hie k (h ▸ mem_insert_self i _)
  have h3 (k) : insert i (e k) = insert i t ↔ e k = t :=
    ⟨fun h ↦ by rw [← erase_insert (hie k), h, erase_insert hi], fun h ↦ h ▸ rfl⟩
  simp only [hu, filter_filter]
  constructor <;> congr 1 <;> ext k <;> by_cases hk : y ∈ A k <;>
    simp [hk, h1, h2, h3] <;> rfl

/-- The traces `{j ∈ I | x j ∈ A k}` are traces of the class of the sets `x ⁻¹' A k`. -/
private theorem image_trace_subset_traceFinset [Fintype κ] [DecidableEq ι]
    [∀ y k, Decidable (y ∈ A k)] (x : ι → X) (I : Finset ι) :
    univ.image (fun k ↦ ({j ∈ I | x j ∈ A k} : Finset ι)) ⊆
      ((fun A : Set X ↦ x ⁻¹' A) '' Set.range A).traceFinset I := by
  intro t ht
  obtain ⟨k, -, rfl⟩ := mem_image.1 ht
  exact Set.mem_traceFinset.2 ⟨filter_subset _ _, _, ⟨_, ⟨k, rfl⟩, rfl⟩, fun j hj ↦ by simp [hj]⟩

/-- **The double count behind Haussler's packing lemma**, for a sample of `n = card ι` points. -/
private theorem card_mul_card_sub_le [Fintype ι] [Fintype κ]
    (hA : ∀ k, NullMeasurableSet (A k) μ) (hρ : 0 ≤ ρ)
    (hsep : Pairwise fun k l ↦ ρ ≤ μ.real (A k ∆ A l)) {d : ℕ}
    (hd : (Set.range A).vcDimSet ≤ d) :
    Fintype.card ι * (ρ / 2 * (Fintype.card κ -
      (∑ k ∈ range (d + 1), (Fintype.card ι - 1).choose k : ℕ))) ≤ d * Fintype.card κ := by
  classical
  have hvc (x : ι → X) : ((fun A : Set X ↦ x ⁻¹' A) '' Set.range A).vcDimSet ≤ d :=
    (Set.vcDimSet_image_setOf_le x (fun _ p ↦ p) _).trans hd
  -- The number of sets with a given trace on a sample, and the weight of the edges in a direction.
  let w (x : ι → X) (t : Finset ι) : ℕ := #{k | ({j | x j ∈ A k} : Finset ι) = t}
  let F (i : ι) (x : ι → X) : ℕ := ∑ t with i ∉ t, min (w x t) (w x (insert i t))
  have hup (x) : ∑ i, F i x ≤ d * Fintype.card κ := by
    have hw : ∑ t, w x t = Fintype.card κ :=
      (card_eq_sum_card_fiberwise fun _ _ ↦ mem_coe.2 (mem_univ _)).symm
    rw [← hw]
    refine sum_sum_min_insert_le_mul_sum (w x) fun s hs ↦ ?_
    have hs' := hs.mono_left (ℬ := ((fun A : Set X ↦ x ⁻¹' A) '' Set.range A).traceFinset univ)
      fun t ht ↦ image_trace_subset_traceFinset x univ <| by
        simp only [mem_filter, mem_univ, true_and, w, Finset.card_ne_zero] at ht
        obtain ⟨k, hk⟩ := ht
        exact mem_image.2 ⟨k, mem_univ k, (mem_filter.1 hk).2⟩
    exact Nat.cast_le.1 ((Nat.cast_le.2 hs'.card_le_vcDim).trans
      ((Set.vcDim_traceFinset_le _ _).trans (hvc x)))
  have hint (i) : Integrable (fun x ↦ (F i x : ℝ)) (Measure.pi fun _ : ι ↦ μ) := by
    have hZ : AEMeasurable (fun (x : ι → X) j k ↦ x j ∈ A k) (Measure.pi fun _ : ι ↦ μ) :=
      .of_eval fun j ↦ .of_eval fun k ↦
        (hA k).mem.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ j)
    exact (Integrable.of_finite (f := fun z : ι → κ → Prop ↦ ((∑ t with i ∉ t,
      min #{k | ({j | z j k} : Finset ι) = t} #{k | ({j | z j k} : Finset ι) = insert i t} : ℕ) :
        ℝ))).comp_aemeasurable hZ
  have hlow (i) : ρ / 2 * (Fintype.card κ -
      (∑ k ∈ range (d + 1), (Fintype.card ι - 1).choose k : ℕ)) ≤
      ∫ x, (F i x : ℝ) ∂Measure.pi fun _ : ι ↦ μ := by
    rw [← TauCeti.integral_integral_update_pi (fun _ : ι ↦ μ) i (hint i)]
    have h := integral_mono (integrable_const (ρ / 2 * (Fintype.card κ -
      (∑ k ∈ range (d + 1), (Fintype.card ι - 1).choose k : ℕ))))
      (TauCeti.integrable_comp_update_prod (fun _ : ι ↦ μ) i (hint i)).integral_prod_left fun x ↦ ?_
    · simpa using h
    have hF (y) : F i (Function.update x i y) = _ := sum_congr rfl fun t ht ↦ by
      have h := card_filter_trace_update (A := A) x y (mem_filter.1 ht).2
      exact congrArg₂ min h.1 h.2
    simp_rw [hF]
    refine le_trans ?_ (mul_card_sub_card_image_le_integral_sum_min hA hsep fun k ↦ by simp)
    refine mul_le_mul_of_nonneg_left (sub_le_sub_left (Nat.cast_le.2 ?_) _) (by positivity)
    refine (card_le_card (image_trace_subset_traceFinset x _)).trans
      ((Set.card_traceFinset_le (hvc x) _).trans_eq ?_)
    rw [card_erase_of_mem (mem_univ i), card_univ]
  have h := integral_mono (integrable_finsetSum univ fun i _ ↦ hint i)
    (integrable_const (d * Fintype.card κ : ℝ)) fun x ↦ by exact_mod_cast hup x
  rw [integral_finsetSum _ fun i _ ↦ hint i] at h
  have h' := (sum_le_sum fun i (_ : i ∈ univ) ↦ hlow i).trans h
  simpa using h'

namespace Set

variable {C : Set (Set X)} {d : ℕ}

/-- Haussler's packing lemma before the estimate of the number of traces. -/
private theorem exists_card_le_mul_sum_choose (hvc : C.vcDimSet ≤ d) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {G : Finset (Set X)} (hG : (G : Set (Set X)) ⊆ C) (hm : ∀ A ∈ G, NullMeasurableSet A μ)
    (hsep : (G : Set (Set X)).Pairwise fun A B ↦ ρ ≤ μ.real (A ∆ B)) :
    ∃ n : ℕ, d ≤ n ∧ n < 2 * (d + 1) / ρ ∧
      #G ≤ (d + 1) * ∑ k ∈ Finset.range (d + 1), n.choose k := by
  classical
  have hx0 : 0 < 2 * (d + 1) / ρ := by positivity
  obtain ⟨n, hn⟩ : ∃ n, ⌈2 * (d + 1) / ρ⌉₊ = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.2 hx0).ne'
  have hn1 : 2 * (d + 1) / ρ ≤ (n + 1 : ℕ) := hn ▸ Nat.le_ceil _
  have hn2 := Nat.ceil_lt_add_one hx0.le
  rw [hn, Nat.cast_add_one, add_lt_add_iff_right] at hn2
  refine ⟨n, ?_, hn2, ?_⟩
  · have h : (2 * (d + 1) : ℝ) ≤ 2 * (d + 1) / ρ := le_div_self (by positivity) hρ hρ1
    have h' := h.trans hn1
    push_cast at h'
    exact_mod_cast (by linarith [d.cast_nonneg (α := ℝ)] : (d : ℝ) ≤ n)
  have h := card_mul_card_sub_le (ι := Fin (n + 1)) (μ := μ) (A := fun A : G ↦ A.val)
    (fun A ↦ hm A A.property) hρ.le
    (fun A B hAB ↦ hsep A.property B.property (Subtype.coe_injective.ne hAB))
    ((Set.vcDimSet_mono (by rintro _ ⟨A, rfl⟩; exact hG A.property)).trans hvc)
  rw [Fintype.card_fin, Fintype.card_coe, Nat.add_sub_cancel] at h
  set M := ∑ k ∈ Finset.range (d + 1), n.choose k
  have hnρ : 2 * (d + 1) ≤ (n + 1 : ℕ) * ρ := (div_le_iff₀ hρ).1 hn1
  by_contra! hlt
  have hlt' : (d + 1 : ℝ) * M < #G := by exact_mod_cast hlt
  have h1 : 0 < (#G : ℝ) - M := by nlinarith [M.cast_nonneg (α := ℝ), d.cast_nonneg (α := ℝ)]
  have h2 := mul_le_mul_of_nonneg_right hnρ h1.le
  nlinarith

/-- **Haussler's packing lemma**: let `C` be a class of VC dimension at most `d`. At most
`e (d + 1) (2 e / ρ) ^ d` sets of `C` have pairwise symmetric differences of measure at least
`ρ`. -/
theorem card_le_of_vcDimSet_le_of_separated (hvc : C.vcDimSet ≤ d) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {G : Finset (Set X)} (hG : (G : Set (Set X)) ⊆ C) (hm : ∀ A ∈ G, NullMeasurableSet A μ)
    (hsep : (G : Set (Set X)).Pairwise fun A B ↦ ρ ≤ μ.real (A ∆ B)) :
    (#G : ℝ) ≤ exp 1 * (d + 1) * (2 * exp 1 / ρ) ^ d := by
  obtain ⟨n, hdn, hn, hGM⟩ := exists_card_le_mul_sum_choose hvc hρ hρ1 hG hm hsep
  have hM : ((∑ k ∈ Finset.range (d + 1), n.choose k : ℕ) : ℝ) ≤ exp 1 * (2 * exp 1 / ρ) ^ d := by
    rw [Nat.cast_sum]
    refine (sum_choose_le_exp_pow hdn).trans ?_
    rcases d.eq_zero_or_pos with rfl | hd
    · simp
    have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
    calc (exp 1 / d * n) ^ d ≤ (exp 1 / d * (2 * (d + 1) / ρ)) ^ d := by gcongr
      _ = ((d : ℝ)⁻¹ + 1) ^ d * (2 * exp 1 / ρ) ^ d := by
          rw [← mul_pow]
          congr 1
          field_simp
          ring
      _ ≤ exp (d : ℝ)⁻¹ ^ d * (2 * exp 1 / ρ) ^ d := by
          gcongr
          exact add_one_le_exp _
      _ = exp 1 * (2 * exp 1 / ρ) ^ d := by
          rw [← exp_natCast_mul, mul_inv_cancel₀ hd'.ne']
  calc (#G : ℝ) ≤ (d + 1) * (exp 1 * (2 * exp 1 / ρ) ^ d) := by
        refine (Nat.cast_le.2 hGM).trans ?_
        rw [Nat.cast_mul, Nat.cast_add_one]
        gcongr
    _ = _ := by ring

variable {ε : ℝ}

/-- **Packing numbers of a VC class in `L²(μ)`**: finitely many sets of a class of VC dimension at
most `d`, with pairwise distances at least `ε` in `L²(μ)`, are at most `(2 e / ε) ^ (2 d)`. -/
theorem log_card_le_of_vcDimSet_le_of_separated (hvc : C.vcDimSet ≤ d) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {G : Finset (Set X)} (hG : (G : Set (Set X)) ⊆ C) (hm : ∀ A ∈ G, NullMeasurableSet A μ)
    (hsep : (G : Set (Set X)).Pairwise fun A B ↦ ε ^ 2 ≤ μ.real (A ∆ B)) :
    log #G ≤ 2 * d * log (2 * exp 1 / ε) := by
  have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
  rcases d.eq_zero_or_pos with rfl | hd
  · obtain ⟨n, -, -, h⟩ := exists_card_le_mul_sum_choose hvc (by positivity) hε2 hG hm hsep
    have h1 : (#G : ℝ) ≤ 1 := by exact_mod_cast (by simpa using h : #G ≤ 1)
    simpa using log_nonpos (Nat.cast_nonneg _) h1
  have h := card_le_of_vcDimSet_le_of_separated hvc (by positivity) hε2 hG hm hsep
  have hd1 : exp 1 * (d + 1) ≤ (2 * exp 1) ^ d := by
    have h2 : (d + 1 : ℝ) ≤ 2 ^ d := by exact_mod_cast Nat.lt_two_pow_self
    have h3 : exp 1 ≤ exp 1 ^ d := le_self_pow₀ (one_le_exp zero_le_one) hd.ne'
    rw [mul_pow, mul_comm]
    gcongr
  have h4 : (#G : ℝ) ≤ (2 * exp 1 / ε) ^ (2 * d) := by
    refine h.trans ((mul_le_mul_of_nonneg_right hd1 (by positivity)).trans_eq ?_)
    rw [← mul_pow, pow_mul]
    congr 1
    ring
  rcases G.eq_empty_or_nonempty with rfl | hne
  · have : 1 ≤ 2 * exp 1 / ε := by
      rw [one_le_div hε]
      linarith [one_le_exp (zero_le_one (α := ℝ))]
    simpa using mul_nonneg (by positivity) (log_nonneg this)
  · refine (log_le_log (Nat.cast_pos.2 hne.card_pos) h4).trans_eq ?_
    rw [log_pow]
    push_cast
    rfl

/-- **Covering numbers of a VC class** (Dudley; van Handel, Theorem 7.16), with the optimal exponent
`2 d` of Haussler: for every probability measure `μ` and `0 < ε ≤ 2`, a class `C` of sets of VC
dimension at most `d` has an `ε`-net in `L²(μ)` of at most `(2 e / ε) ^ (2 d)` of its elements. -/
theorem exists_finset_cover_of_vcDimSet_le (hC : ∀ s ∈ C, NullMeasurableSet s μ)
    (hvc : C.vcDimSet ≤ d) (hε : 0 < ε) (hε2 : ε ≤ 2) :
    ∃ G : Finset (Set X), (G : Set (Set X)) ⊆ C ∧ log #G ≤ 2 * d * log (2 * exp 1 / ε) ∧
      ∀ s ∈ C, ∃ t ∈ G, μ.real (s ∆ t) < ε ^ 2 := by
  have hlog : 0 ≤ 2 * d * log (2 * exp 1 / ε) := by
    refine mul_nonneg (by positivity) (log_nonneg ((one_le_div hε).2 ?_))
    linarith [one_le_exp (zero_le_one (α := ℝ))]
  rcases lt_or_ge 1 ε with hε1 | hε1
  · -- one set is a net
    rcases C.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
    · exact ⟨∅, by simp, by simpa using hlog, by simp⟩
    refine ⟨{t}, by simpa using ht, by simpa using hlog, fun s _ ↦
      ⟨t, Finset.mem_singleton_self t, measureReal_le_one.trans_lt ?_⟩⟩
    exact one_lt_pow₀ hε1 two_ne_zero
  obtain ⟨G, hGC, hcard, hcov⟩ := exists_finset_cover_of_log_card_le (F := C)
    (R := fun s t ↦ ε ^ 2 ≤ μ.real (s ∆ t)) (fun s t h ↦ by rwa [symmDiff_comm])
    (fun s ↦ by simp [symmDiff_self, hε.ne']) fun G hG hsep ↦
      log_card_le_of_vcDimSet_le_of_separated hvc hε hε1 hG (fun A hA ↦ hC A (hG hA)) hsep
  exact ⟨G, hGC, hcard, fun s hs ↦ (hcov s hs).imp fun t ht ↦ ⟨ht.1, not_le.1 ht.2⟩⟩

end Set

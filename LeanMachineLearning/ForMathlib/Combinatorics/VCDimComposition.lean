/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Combinatorics.SetFamily.VCDimSet
import LeanMachineLearning.ForMathlib.Combinatorics.VCDimLevelSets
import LeanMachineLearning.ForMathlib.Combinatorics.VCDimTraces
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The VC dimension of classes which are computed in several stages

Let the output for a parameter `ω` be computed in stages, where each stage uses the results of the
previous ones. If, for fixed results of the previous stages, the stage `i` has at most `N i`
results, then there are at most `∏ i, N i` results of all stages together.

A threshold network is an example. Each node decides whether a linear combination of features of
the input and of the outputs of the previous nodes is nonnegative. On a sample of size `n` a node
with `p` weights has at most `(n + 1) ^ p` results for fixed inputs, by the Sauer–Shelah lemma. So
a network with `p` weights has at most `(n + 1) ^ p` activation patterns on the sample, and its VC
dimension is at most `6 * p * log p`.

## Main results

* `Set.encard_range_pi_le_prod`: the number of results of all stages.
* `Set.vcDimSet_le_of_encard_lt`: a bound for the VC dimension from the number of traces on samples
  of one size.
* `Set.encard_image_preimage_le_pow_of_vcDimSet_le`: the Sauer–Shelah lemma in the form
  `(n + 1) ^ d`.
* `ThresholdNetwork.encard_range_activation_le`: activation patterns of threshold networks.
* `ThresholdNetwork.encard_image_preimage_range_le`: the shatter coefficient of threshold networks.
* `ThresholdNetwork.vcDimSet_le`: the VC dimension of threshold networks.

## References

* M. Telgarsky, *Deep learning theory lecture notes* (2021), Theorem 17.3.
* M. Anthony and P. L. Bartlett, *Neural Network Learning: Theoretical Foundations*, Cambridge
  University Press (1999), Chapter 6.
-/

public section

open Finset Set

namespace Set

/-- Counting in stages, for stages which are numbered in their order. -/
private theorem encard_range_pi_le_prod_fin {Ω : Type*} {m : ℕ} {B : Fin m → Type*}
    {z : ∀ i, Ω → B i} {N : Fin m → ℕ}
    (h : ∀ i ω₀, (z i '' {ω | ∀ j < i, z j ω = z j ω₀}).encard ≤ N i) :
    (range fun ω i ↦ z i ω).encard ≤ ((∏ i, N i : ℕ) : ℕ∞) := by
  classical
  induction m with
  | zero => simpa using encard_le_one_iff_subsingleton.2 (subsingleton_of_subsingleton)
  | succ m ih =>
    have hprev := ih (z := fun i ↦ z i.castSucc) (N := fun i ↦ N i.castSucc) fun i ω₀ ↦ by
      refine (encard_le_encard (image_mono ?_)).trans (h i.castSucc ω₀)
      intro ω hω j hj
      have hjm : j.val < m := (Fin.lt_def.1 hj).trans i.isLt
      exact hω (j.castLT hjm) hj
    obtain ⟨F, hF⟩ := (finite_of_encard_le_coe hprev).exists_finset_coe
    have hFcard : F.card ≤ ∏ i : Fin m, N i.castSucc := by
      rw [← hF, encard_coe_eq_coe_finsetCard] at hprev
      exact_mod_cast hprev
    have hfib (a : ∀ i : Fin m, B i.castSucc) : ∃ G : Finset (B (Fin.last m)),
        G.card ≤ N (Fin.last m) ∧
          ∀ ω, (fun i : Fin m ↦ z i.castSucc ω) = a → z (Fin.last m) ω ∈ G := by
      by_cases ha : ∃ ω₀, (fun i : Fin m ↦ z i.castSucc ω₀) = a
      · obtain ⟨ω₀, rfl⟩ := ha
        have hlast := h (Fin.last m) ω₀
        obtain ⟨G, hG⟩ := (finite_of_encard_le_coe hlast).exists_finset_coe
        refine ⟨G, ?_, fun ω hω ↦ ?_⟩
        · rw [← hG, encard_coe_eq_coe_finsetCard] at hlast
          exact_mod_cast hlast
        · rw [← Finset.mem_coe, hG]
          exact ⟨ω, fun j hj ↦ congrFun hω (j.castLT hj), rfl⟩
      · exact ⟨∅, by simp, fun ω hω ↦ absurd ⟨ω, hω⟩ ha⟩
    choose G hGcard hG using hfib
    have hsub : (range fun ω i ↦ z i ω) ⊆
        ((F.biUnion fun a ↦ (G a).image fun b ↦ (Fin.snoc a b : ∀ i, B i) : Finset (∀ i, B i)) :
          Set (∀ i, B i)) := by
      rintro _ ⟨ω, rfl⟩
      simp only [coe_biUnion, mem_iUnion, Finset.coe_image]
      refine ⟨fun i ↦ z i.castSucc ω, by rw [hF]; exact mem_range_self ω, z (Fin.last m) ω,
        hG _ ω rfl, ?_⟩
      exact Fin.snoc_init_self fun i ↦ z i ω
    refine (encard_le_encard hsub).trans ?_
    rw [encard_coe_eq_coe_finsetCard, Fin.prod_univ_castSucc]
    exact_mod_cast (card_biUnion_le_card_mul F _ _ fun a _ ↦ card_image_le.trans (hGcard a)).trans
      (Nat.mul_le_mul_right _ hFcard)

/-- **Counting in stages.** Let `z i ω` be the result of the stage `i` for the parameter `ω`, and
let `ℓ i` be the level of the stage. If for every `ω₀` the stage `i` has at most `N i` results for
the parameters which have the same results as `ω₀` in the stages of lower levels, then there are at
most `∏ i, N i` results of all stages together. Several stages can have the same level. -/
theorem encard_range_pi_le_prod {Ω ι α : Type*} [Fintype ι] [LinearOrder α] (ℓ : ι → α)
    {B : ι → Type*} {z : ∀ i, Ω → B i} {N : ι → ℕ}
    (h : ∀ i ω₀, (z i '' {ω | ∀ j, ℓ j < ℓ i → z j ω = z j ω₀}).encard ≤ N i) :
    (range fun ω i ↦ z i ω).encard ≤ ((∏ i, N i : ℕ) : ℕ∞) := by
  let e₀ := (Fintype.equivFin ι).symm
  let e : Fin (Fintype.card ι) ≃ ι := (Tuple.sort (ℓ ∘ e₀)).trans e₀
  have hmono : Monotone (ℓ ∘ e) := Tuple.monotone_sort (ℓ ∘ e₀)
  have hfin := encard_range_pi_le_prod_fin (z := fun i ↦ z (e i)) (N := fun i ↦ N (e i))
    fun i ω₀ ↦ (encard_le_encard (image_mono ?_)).trans (h (e i) ω₀)
  · rw [e.prod_comp] at hfin
    have hrange : (range fun ω i ↦ z (e i) ω) =
        (Equiv.piCongrLeft B e).symm '' range fun ω i ↦ z i ω := by
      rw [← range_comp]
      rfl
    rwa [hrange, (Equiv.injective _).encard_image] at hfin
  · intro ω hω j hj
    obtain ⟨k, rfl⟩ := e.surjective j
    exact hω k (hmono.reflect_lt hj)

variable {X : Type*} {C : Set (Set X)}

/-- If a class has fewer than `2 ^ (d + 1)` traces on every sample of `d + 1` different points, then
its VC dimension is at most `d`. Larger samples need not be considered. -/
theorem vcDimSet_le_of_encard_lt {d : ℕ} (h : ∀ z : Fin (d + 1) → X, z.Injective →
    ((fun A : Set X ↦ z ⁻¹' A) '' C).encard < 2 ^ (d + 1)) : C.vcDimSet ≤ d := by
  classical
  by_contra! hlt
  obtain ⟨s, hs, hsh⟩ := natCast_lt_vcDimSet_iff.1 hlt
  let e : Fin (d + 1) ≃ s := (s.equivFinOfCardEq hs).symm
  have hz : Function.Injective fun i ↦ (e i : X) := Subtype.val_injective.comp e.injective
  have huniv : ((fun A : Set X ↦ (fun i ↦ (e i : X)) ⁻¹' A) '' C) = univ := by
    refine eq_univ_of_forall fun t ↦ ?_
    obtain ⟨A, hA, hAt⟩ := hsh (s.filter fun x ↦ ∃ i ∈ t, (e i : X) = x) (filter_subset _ _)
    refine ⟨A, hA, Set.ext fun i ↦ ?_⟩
    rw [mem_preimage, hAt _ (e i).property, Finset.mem_filter]
    exact ⟨fun ⟨_, j, hj, hij⟩ ↦ hz hij ▸ hj, fun hi ↦ ⟨(e i).property, i, hi, rfl⟩⟩
  have hlt' := h _ hz
  rw [huniv, encard_univ, ENat.card_eq_coe_fintype_card] at hlt'
  exact absurd hlt' (by simp)

/-- A set of `n` elements has at most `n ^ d + 1` subsets with at most `d` elements. -/
theorem _root_.Nat.sum_range_choose_le_pow_add_one (n d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), n.choose k ≤ n ^ d + 1 := by
  rcases n with _ | m
  · simp [Finset.sum_range_succ']
  rcases d with _ | d
  · simp
  induction d with
  | zero => simp [Finset.sum_range_succ, add_comm]
  | succ d ih =>
    have h : (m + 1).choose (d + 2) ≤ (m + 1) ^ (d + 1) * m :=
      calc (m + 1).choose (d + 2) ≤ (m + 1).choose (d + 2) * (d + 2) :=
            Nat.le_mul_of_pos_right _ (by omega)
        _ = (m + 1) * m.choose (d + 1) := (Nat.add_one_mul_choose_eq m (d + 1)).symm
        _ ≤ (m + 1) * (m ^ d * m) := by
            gcongr
            exact (Nat.choose_le_pow _ _).trans_eq (pow_succ _ _)
        _ ≤ (m + 1) * ((m + 1) ^ d * m) := by gcongr; omega
        _ = (m + 1) ^ (d + 1) * m := by ring
    rw [Finset.sum_range_succ]
    calc _ ≤ (m + 1) ^ (d + 1) + 1 + (m + 1) ^ (d + 1) * m := add_le_add ih h
      _ = (m + 1) ^ (d + 2) + 1 := by ring

/-- A set of `n` elements has at most `(n + 1) ^ d` subsets with at most `d` elements. -/
theorem _root_.Nat.sum_range_choose_le_add_one_pow (n d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), n.choose k ≤ (n + 1) ^ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · refine (Nat.sum_range_choose_le_pow_add_one n d).trans ?_
    simpa using pow_add_pow_le (Nat.zero_le n) zero_le_one hd.ne'

/-- **The Sauer–Shelah lemma** for a sample of size `n`, with possible repetitions, in a simple
form: a class of VC dimension at most `d` has at most `(n + 1) ^ d` traces on the sample. -/
theorem encard_image_preimage_le_pow_of_vcDimSet_le {κ : Type*} [Fintype κ] {d : ℕ}
    (hC : C.vcDimSet ≤ d) (z : κ → X) :
    ((fun A : Set X ↦ z ⁻¹' A) '' C).encard ≤ (((Fintype.card κ + 1) ^ d : ℕ) : ℕ∞) := by
  classical
  refine (encard_image_preimage_le_card_traceFinset C z).trans (Nat.cast_le.2 ?_)
  refine (card_traceFinset_le hC _).trans ((Nat.sum_range_choose_le_add_one_pow _ d).trans ?_)
  gcongr
  exact card_image_le

/-- The class of the sets `{y | 0 ≤ ∑ a, w a * φ y a}`, for the weights `w` and a fixed feature map
`φ`, has at most the number of weights as its VC dimension. -/
theorem vcDimSet_range_setOf_nonneg_sum_le {K Y P : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype P] (φ : Y → P → K) :
    (range fun w : P → K ↦ {y | 0 ≤ ∑ a, w a * φ y a}).vcDimSet ≤ Fintype.card P := by
  let T : (P → K) →ₗ[K] Y → K := LinearMap.pi fun y ↦ Fintype.linearCombination K (φ y)
  have h := vcDimSet_image_setOf_nonneg_add (LinearMap.range T) (0 : Y → K)
  have hrange : (range fun w : P → K ↦ {y | 0 ≤ ∑ a, w a * φ y a}) =
      (fun f : Y → K ↦ {y | 0 ≤ (0 : Y → K) y + f y}) '' LinearMap.range T := by
    rw [LinearMap.coe_range, ← range_comp]
    refine congrArg range (funext fun w ↦ Set.ext fun y ↦ ?_)
    simp [T, Fintype.linearCombination_apply]
  rw [hrange, h]
  exact Nat.cast_le.2 ((LinearMap.finrank_range_le T).trans_eq
    (Module.finrank_fintype_fun_eq_card K))

end Set

namespace ThresholdNetwork

/-- If `p ≥ 2` and `n > 6 * p * log p`, then `(n + 1) ^ p < 2 ^ n`. -/
theorem add_one_pow_lt_two_pow {p n : ℕ} (hp : 2 ≤ p) (hn : 6 * p * Real.log p < n) :
    (n + 1) ^ p < 2 ^ n := by
  have hp₀ : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hlog2 := Real.log_two_gt_d9
  have hlogp : Real.log 2 ≤ Real.log p := Real.log_le_log two_pos hp₀
  have hlog4 : Real.log (4 * p) = 2 * Real.log 2 + Real.log p := by
    have h4 : (4 : ℝ) * p = 2 ^ 2 * p := by norm_num
    rw [h4, Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat]
  have h1 : Real.log (n + 1) ≤ (n + 1) / (4 * p) + Real.log (4 * p) - 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n + 1) / (4 * p) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h
    linarith
  have h2 : p * Real.log (n + 1) ≤ (n + 1) / 4 + p * (2 * Real.log 2 + Real.log p - 1) := by
    calc p * Real.log (n + 1) ≤ p * ((n + 1) / (4 * p) + Real.log (4 * p) - 1) := by gcongr
      _ = _ := by rw [hlog4]; field_simp; ring
  have h3 : p * Real.log (n + 1) < n * Real.log 2 := by
    have hlt := Real.log_two_lt_d9
    nlinarith [mul_le_mul_of_nonneg_left hlogp (by positivity : (0 : ℝ) ≤ p)]
  have h4 : ((n : ℝ) + 1) ^ p < 2 ^ n := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    exact h3
  exact_mod_cast h4

variable {K X T ι α : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι]
  [LinearOrder α] {ℓ : ι → α} {P : ι → Type*} [∀ j, Fintype (P j)]
  {φ : ∀ j, X × (ι → Prop) → P j → K} {w : T → ∀ j, P j → K} {o : T → ι → Set X}

/-- **Activation patterns of threshold networks.** The node `j` of the network is active for the
input `x` if the linear combination of the features `φ j`, with the weights `w t j`, is nonnegative.
The features are any functions of the input and of the activations of the nodes of lower levels `ℓ`.
Then there are at most `(n + 1) ^ p` activation patterns of all nodes on a sample of size `n`, where
`p` is the number of weights. -/
theorem encard_range_activation_le
    (ho : ∀ t j x, x ∈ o t j ↔ 0 ≤ ∑ a, w t j a * φ j (x, fun i ↦ ℓ i < ℓ j ∧ x ∈ o t i) a)
    {κ : Type*} [Fintype κ] (z : κ → X) :
    (range fun t j ↦ z ⁻¹' o t j).encard ≤
      (((Fintype.card κ + 1) ^ ∑ j, Fintype.card (P j) : ℕ) : ℕ∞) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  refine encard_range_pi_le_prod ℓ (z := fun j t ↦ z ⁻¹' o t j) fun j t₀ ↦ ?_
  let y (k : κ) : X × (ι → Prop) := (z k, fun i ↦ ℓ i < ℓ j ∧ z k ∈ o t₀ i)
  refine (encard_le_encard ?_).trans (encard_image_preimage_le_pow_of_vcDimSet_le
    (vcDimSet_range_setOf_nonneg_sum_le (φ j)) y)
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨_, mem_range_self (w t j), Set.ext fun k ↦ ?_⟩
  have hprev : (fun i ↦ ℓ i < ℓ j ∧ z k ∈ o t i) = fun i ↦ ℓ i < ℓ j ∧ z k ∈ o t₀ i := by
    ext i
    exact and_congr_right fun hi ↦ Set.ext_iff.1 (ht i hi) k
  have h := ho t j (z k)
  rw [hprev] at h
  exact h.symm

/-- **The shatter coefficient of threshold networks.** The sets of the inputs for which the node `j`
is active have at most `(n + 1) ^ p` traces on a sample of size `n`, where `p` is the number of
weights. -/
theorem encard_image_preimage_range_le
    (ho : ∀ t j x, x ∈ o t j ↔ 0 ≤ ∑ a, w t j a * φ j (x, fun i ↦ ℓ i < ℓ j ∧ x ∈ o t i) a)
    {κ : Type*} [Fintype κ] (z : κ → X) (j : ι) :
    ((fun A : Set X ↦ z ⁻¹' A) '' range fun t ↦ o t j).encard ≤
      (((Fintype.card κ + 1) ^ ∑ j, Fintype.card (P j) : ℕ) : ℕ∞) := by
  have himage : (fun A : Set X ↦ z ⁻¹' A) '' (range fun t ↦ o t j) =
      (fun a : ι → Set κ ↦ a j) '' range fun t j ↦ z ⁻¹' o t j := by
    rw [← range_comp, ← range_comp]
    rfl
  rw [himage]
  exact (encard_image_le _ _).trans (encard_range_activation_le ho z)

/-- **The VC dimension of threshold networks** with `p ≥ 2` weights is at most `6 * p * log p`. The
class consists of the sets of the inputs for which the node `j` is active. -/
theorem vcDimSet_le
    (ho : ∀ t j x, x ∈ o t j ↔ 0 ≤ ∑ a, w t j a * φ j (x, fun i ↦ ℓ i < ℓ j ∧ x ∈ o t i) a)
    {p : ℕ} (hp : 2 ≤ p) (hP : ∑ j, Fintype.card (P j) ≤ p) (j : ι) :
    (range fun t ↦ o t j).vcDimSet ≤ ⌊6 * p * Real.log p⌋₊ := by
  refine vcDimSet_le_of_encard_lt fun z _ ↦ (encard_image_preimage_range_le ho z j).trans_lt ?_
  rw [Fintype.card_fin]
  exact_mod_cast (Nat.pow_le_pow_right (Nat.succ_pos _) hP).trans_lt
    (add_one_pow_lt_two_pow hp (by exact_mod_cast Nat.lt_floor_add_one _))

end ThresholdNetwork

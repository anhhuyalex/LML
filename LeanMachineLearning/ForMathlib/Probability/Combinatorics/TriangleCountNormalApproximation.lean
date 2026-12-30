/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Combinatorics.CliqueCount
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.OverlappingProductsNormalApproximation
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.SeparatedSupport
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.WassersteinWeakConvergence
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import TauCeti.Data.Finset.Sym
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# Normal approximation of the number of triangles of the binomial random graph

The standardized number of triangles of the binomial random graph `G(V, p)` with `n = |V|` vertices
is within a constant times `1 / (n p)` of the standard Gaussian law, in the `1`-Wasserstein
distance, if `p` is bounded away from `1`. Hence it satisfies the central limit theorem if
`n p → ∞`. This condition is also necessary: if `n p` is bounded, then so is the variance, and a
standardized integer-valued variable with bounded variance stays away from the Gaussian law.

## Main results

* `SimpleGraph.wassersteinEDist_ncard_cliqueSet_three_le`: the rate of convergence, with an
  explicit constant.
* `SimpleGraph.tendstoInDistribution_ncard_cliqueSet_three_iff`: the central limit theorem holds if
  and only if `n p → ∞`.

## References

* R. van Handel, *Probability in High Dimension*, Problem 9.8.
-/

open MeasureTheory ProbabilityTheory Finset Filter unitInterval
open scoped Topology

public section

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {E : Finset V → Finset (Sym2 V)}

/-- The sets of three vertices containing `a ≠ b` are the sets `{v, a, b}`, for the other
vertices `v`. -/
private theorem sum_powersetCard_three_le {a b : V} (hab : a ≠ b) {g : Finset V → ℝ}
    (hg : ∀ τ, 0 ≤ g τ) (hE : ∀ τ, s(a, b) ∈ E τ → {a, b} ⊆ τ) :
    ∑ τ ∈ powersetCard 3 univ with s(a, b) ∈ E τ, g τ ≤
      ∑ v ∈ ({a, b}ᶜ : Finset V), g (insert v {a, b}) := by
  have hinj : Set.InjOn (fun v ↦ insert v ({a, b} : Finset V)) ({a, b}ᶜ : Finset V) := by
    intro v hv w hw h
    have h' : v ∈ insert w ({a, b} : Finset V) := by
      rw [← show insert v ({a, b} : Finset V) = insert w {a, b} from h]
      exact mem_insert_self _ _
    rw [mem_coe, mem_compl] at hv
    exact (mem_insert.1 h').resolve_right hv
  rw [← sum_image hinj]
  refine sum_le_sum_of_subset_of_nonneg (fun τ hτ ↦ ?_) fun _ _ _ ↦ hg _
  obtain ⟨hc, he⟩ := mem_filter.1 hτ
  have hsub := hE τ he
  obtain ⟨v, hv⟩ := card_eq_one.1 (show #(τ \ {a, b}) = 1 by
    rw [card_sdiff_of_subset hsub, (mem_powersetCard.1 hc).2, card_pair hab])
  have hvm : v ∈ τ \ {a, b} := by simp [hv]
  refine mem_image.2 ⟨v, mem_compl.2 (mem_sdiff.1 hvm).2, ?_⟩
  rw [insert_eq, ← hv, sdiff_union_of_subset hsub]

/-- The triangles that contain a given edge, weighted by their edges outside `H`. -/
private theorem sum_triangle_of_mem_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hE : ∀ τ e, e ∈ E τ ↔ (∀ a ∈ e, a ∈ τ) ∧ ¬e.IsDiag) (H : Finset (Sym2 V)) (e : Sym2 V) :
    ∑ τ ∈ powersetCard 3 univ with e ∈ E τ, p ^ #(E τ \ H) ≤
      2 * #H + Fintype.card V * p ^ 2 := by
  induction e with
  | _ a b =>
  by_cases hab : a = b
  · rw [filter_false_of_mem fun τ _ h ↦ ((hE _ _).1 h).2 (by simp [hab]), sum_empty]
    positivity
  set W : Finset V := H.biUnion Sym2.toFinset with hW
  have hWcard : #W ≤ 2 * #H := by
    rw [mul_comm]
    refine card_biUnion_le_card_mul _ _ _ fun e _ ↦ ?_
    rw [Sym2.card_toFinset]
    split_ifs <;> norm_num
  have hterm : ∀ v ∈ ({a, b}ᶜ : Finset V),
      p ^ #(E (insert v {a, b}) \ H) ≤ (if v ∈ W then 1 else 0) + p ^ 2 := by
    intro v hv
    split_ifs with hvW
    · exact (pow_le_one₀ hp0 hp1).trans (le_add_of_nonneg_right (sq_nonneg p))
    · rw [zero_add]
      refine pow_le_pow_of_le_one hp0 hp1 ?_
      have hnot (c : V) : s(v, c) ∉ H := fun h ↦
        hvW (mem_biUnion.2 ⟨_, h, by simp [Sym2.mem_toFinset]⟩)
      simp only [mem_compl, mem_insert, mem_singleton, not_or] at hv
      have hne : s(v, a) ≠ s(v, b) := fun h ↦ hab (Sym2.congr_right.1 h)
      rw [← card_pair hne]
      refine card_le_card fun e he ↦ mem_sdiff.2 ?_
      rcases mem_insert.1 he with rfl | he
      · exact ⟨(hE _ _).2 ⟨by simp, by simpa using hv.1⟩, hnot a⟩
      · rw [mem_singleton.1 he]
        exact ⟨(hE _ _).2 ⟨by simp, by simpa using hv.2⟩, hnot b⟩
  calc _ ≤ ∑ v ∈ ({a, b}ᶜ : Finset V), p ^ #(E (insert v {a, b}) \ H) :=
        sum_powersetCard_three_le hab (g := fun τ ↦ p ^ #(E τ \ H)) (fun _ ↦ pow_nonneg hp0 _)
          fun τ h ↦ by simpa [insert_subset_iff] using ((hE _ _).1 h).1
    _ ≤ ∑ v ∈ ({a, b}ᶜ : Finset V), ((if v ∈ W then 1 else 0) + p ^ 2) := sum_le_sum hterm
    _ ≤ ∑ v : V, ((if v ∈ W then 1 else 0) + p ^ 2) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ by positivity
    _ = #W + Fintype.card V * p ^ 2 := by simp [sum_add_distrib]
    _ ≤ _ := by
        gcongr
        exact_mod_cast hWcard

/-- **Triangles that share an edge with a given graph**: the sum of `p ^ k`, over the triangles
with an edge in the finite set `H`, where `k` is the number of the other edges, is at most
`|H| (2 |H| + n p²)`. -/
private theorem sum_triangle_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hE : ∀ τ e, e ∈ E τ ↔ (∀ a ∈ e, a ∈ τ) ∧ ¬e.IsDiag) (H : Finset (Sym2 V)) :
    ∑ τ ∈ powersetCard 3 univ with ¬Disjoint (E τ) H, p ^ #(E τ \ H) ≤
      #H * (2 * #H + Fintype.card V * p ^ 2) := by
  calc _ ≤ ∑ τ ∈ powersetCard 3 (univ : Finset V), ∑ e ∈ H,
          if e ∈ E τ then p ^ #(E τ \ H) else 0 := by
        rw [sum_filter]
        refine sum_le_sum fun τ _ ↦ ?_
        have h0 : ∀ e ∈ H, 0 ≤ if e ∈ E τ then p ^ #(E τ \ H) else 0 :=
          fun e _ ↦ by positivity
        by_cases h : Disjoint (E τ) H
        · rw [ite_eq_right (not_not.2 h)]
          exact sum_nonneg h0
        · obtain ⟨e, he, heH⟩ := not_disjoint_iff.1 h
          rw [ite_eq_left h]
          exact (ite_eq_left he).ge.trans (single_le_sum h0 heH)
    _ = ∑ e ∈ H, ∑ τ ∈ powersetCard 3 univ with e ∈ E τ, p ^ #(E τ \ H) := by
        rw [sum_comm]
        simp only [sum_filter]
    _ ≤ _ := by
        rw [← nsmul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun e _ ↦ sum_triangle_of_mem_le hp0 hp1 hE H e

/-- `n ^ 3 / 27 ≤ n.choose 3` for `n ≥ 3`. -/
private theorem pow_three_le_choose_three {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ) ^ 3 ≤ 27 * n.choose 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := Nat.descFactorial_eq_factorial_mul_choose (k + 3) 3
  have h' : ((k : ℝ) + 1) * (k + 2) * (k + 3) = 6 * (k + 3).choose 3 := by
    exact_mod_cast (by simpa [Nat.descFactorial, Nat.factorial, mul_comm, mul_assoc,
      mul_left_comm, add_assoc] using h : (k + 1) * (k + 2) * (k + 3) = 6 * (k + 3).choose 3)
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  push_cast
  nlinarith [mul_nonneg hk hk, mul_nonneg (mul_nonneg hk hk) hk]

/-- The lower bound for the variance of the number of triangles:
`n.choose 3 * p ^ 3 * (1 - p) * (1 + n * p ^ 2) / 4`. -/
private theorem variance_formula_lower_bound {n : ℕ} (hn : 3 ≤ n) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    p ^ 3 * (1 - p) * (1 + n * p ^ 2) / 4 ≤
      p ^ 3 - p ^ 6 + 3 * (n - 3 : ℕ) * (p ^ 5 - p ^ 6) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Nat.cast_sub hn]
  have h1 : 0 ≤ p ^ 3 * (1 - p) := mul_nonneg (pow_nonneg hp0 3) (sub_nonneg.2 hp1)
  have h2 : p ^ 2 ≤ 1 := pow_le_one₀ hp0 hp1
  have h3 : 0 ≤ (3 + (11 * n - 36) * p ^ 2) / 4 + p + p ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hn') (sq_nonneg p)]
  have h := mul_nonneg h1 h3
  push_cast
  linear_combination h

/-- The constants in the normal approximation: here `x ^ 2`, `y ^ 2`, `z ^ 2` are the expected
number of triangles, `1 + n p²` and `1 - p`. -/
private theorem error_le_of_sq_bounds {x y z s u D : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hz1 : z ≤ 1) (hu : 0 < u) (hs : x * y * z / 2 ≤ s) (hD0 : 0 ≤ D) (hD : D ≤ 162 * y ^ 2)
    (hxy : y * u ≤ 7.36 * x) :
    8 * (x ^ 2 * D ^ 2) / s ^ 3 + 8 * √(x ^ 2 * D ^ 3) / s ^ 2 ≤ 1.3e7 / (z ^ 3 * u) := by
  have hs0 : 0 < x * y * z / 2 := by positivity
  have h1 : 8 * (x ^ 2 * D ^ 2) / s ^ 3 ≤
      8 * (x ^ 2 * (162 * y ^ 2) ^ 2) / (x * y * z / 2) ^ 3 := by gcongr
  have hsqrt : √(x ^ 2 * D ^ 3) ≤ 2062 * (x * y ^ 3) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc x ^ 2 * D ^ 3 ≤ x ^ 2 * (162 * y ^ 2) ^ 3 := by gcongr
      _ = 162 ^ 3 * (x * y ^ 3) ^ 2 := by ring
      _ ≤ 2062 ^ 2 * (x * y ^ 3) ^ 2 := by gcongr; norm_num
      _ = _ := by ring
  have h2 : 8 * √(x ^ 2 * D ^ 3) / s ^ 2 ≤ 8 * (2062 * (x * y ^ 3)) / (x * y * z / 2) ^ 2 := by
    gcongr
  have h3 : 8 * (2062 * (x * y ^ 3)) / (x * y * z / 2) ^ 2 ≤ 65984 * (y / (x * z ^ 3)) := by
    have he : 8 * (2062 * (x * y ^ 3)) / (x * y * z / 2) ^ 2 = 65984 * (y / (x * z ^ 2)) := by
      field_simp
      norm_num
    rw [he]
    have : z ^ 3 ≤ z ^ 2 := pow_le_pow_of_le_one hz.le hz1 (by norm_num)
    gcongr
  have h4 : 8 * (x ^ 2 * (162 * y ^ 2) ^ 2) / (x * y * z / 2) ^ 3 =
      1679616 * (y / (x * z ^ 3)) := by
    field_simp
    norm_num
  have h5 : y / (x * z ^ 3) ≤ 7.36 / (z ^ 3 * u) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc y * (z ^ 3 * u) = z ^ 3 * (y * u) := by ring
      _ ≤ z ^ 3 * (7.36 * x) := by gcongr
      _ = _ := by ring
  have h6 : (0 : ℝ) < 1 / (z ^ 3 * u) := by positivity
  rw [div_eq_mul_one_div (7.36 : ℝ)] at h5
  rw [div_eq_mul_one_div (1.3e7 : ℝ)]
  linarith

/-- The error of the normal approximation of the number of triangles, for the exact mean and
variance. -/
private theorem triangle_error_le {n : ℕ} (hn : 3 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hnp : 1 ≤ n * p) {v : ℝ}
    (hv : v = n.choose 3 * (p ^ 3 - p ^ 6 + 3 * (n - 3 : ℕ) * (p ^ 5 - p ^ 6))) :
    0 < v ∧ 8 * (n.choose 3 * p ^ 3 * (9 * (18 + n * p ^ 2)) ^ 2) / √v ^ 3 +
      8 * √(n.choose 3 * p ^ 3 * (9 * (18 + n * p ^ 2)) ^ 3) / √v ^ 2 ≤
        1.3e7 / (√(1 - p) ^ 3 * (n * p)) := by
  have hc : (0 : ℝ) < n.choose 3 := by exact_mod_cast Nat.choose_pos hn
  have hz : 0 < 1 - p := sub_pos.2 hp1
  have hx0 : 0 < n.choose 3 * p ^ 3 := by positivity
  have hy0 : 0 < 1 + n * p ^ 2 := by positivity
  have hlow : n.choose 3 * p ^ 3 * (1 + n * p ^ 2) * (1 - p) / 4 ≤ v := by
    rw [hv]
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (variance_formula_lower_bound hn hp0.le hp1.le) hc.le)
    ring
  refine ⟨lt_of_lt_of_le (by positivity) hlow, ?_⟩
  have h := error_le_of_sq_bounds (x := √(n.choose 3 * p ^ 3)) (y := √(1 + n * p ^ 2))
    (z := √(1 - p)) (s := √v) (u := n * p) (D := 9 * (18 + n * p ^ 2)) (by positivity)
    (by positivity) (by positivity) (Real.sqrt_le_one.2 (by linarith)) (by positivity) ?_
    (by positivity) ?_ ?_
  · rwa [Real.sq_sqrt hx0.le] at h
  · refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) hlow)
    rw [div_pow, mul_pow, mul_pow]
    rw [Real.sq_sqrt hx0.le, Real.sq_sqrt hy0.le, Real.sq_sqrt hz.le]
    norm_num
  · rw [Real.sq_sqrt hy0.le]
    nlinarith [mul_nonneg (n.cast_nonneg (α := ℝ)) (sq_nonneg p)]
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow (√(1 + n * p ^ 2)), mul_pow (7.36 : ℝ), Real.sq_sqrt hx0.le,
      Real.sq_sqrt hy0.le]
    have h1 : 1 + n * p ^ 2 ≤ 2 * (n * p) := by nlinarith
    calc (1 + n * p ^ 2) * (n * p) ^ 2 ≤ 2 * (n * p) * (n * p) ^ 2 := by gcongr
      _ = 2 * p ^ 3 * (n : ℝ) ^ 3 := by ring
      _ ≤ 2 * p ^ 3 * (27 * n.choose 3) := by
          gcongr
          exact pow_three_le_choose_three hn
      _ ≤ 7.36 ^ 2 * (n.choose 3 * p ^ 3) := by nlinarith

/-- **The central limit theorem for the number of triangles** of `G(V, p)`, with `n = |V| ≥ 3`
vertices and `0 < p < 1` (van Handel, Problem 9.8(b)–(f)): if `n p ≥ 1`, then the law of the
standardized number of triangles is within `C / ((1 - p) ^ (3 / 2) n p)` of the standard Gaussian
law, in the `1`-Wasserstein distance. -/
theorem wassersteinEDist_ncard_cliqueSet_three_le {V : Type*} [Finite V] {p : I}
    (hn : 3 ≤ Nat.card V) (hp1 : (p : ℝ) < 1) (hnp : 1 ≤ Nat.card V * (p : ℝ)) :
    TauCeti.wassersteinEDist 1
        (G(V, p).map fun G ↦ (((G.cliqueSet 3).ncard : ℝ) - (Nat.card V).choose 3 * (p : ℝ) ^ 3) /
          √(Var[fun G ↦ ((G.cliqueSet 3).ncard : ℝ); G(V, p)]))
        (gaussianReal 0 1) ≤
      ENNReal.ofReal (1.3e7 / (√(1 - p) ^ 3 * (Nat.card V * p))) := by
  classical
  have := Fintype.ofFinite V
  set n := Nat.card V with hndef
  have hn0 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hp0 : 0 < (p : ℝ) := pos_of_mul_pos_right (zero_lt_one.trans_le hnp) (by positivity)
  let T := {τ // τ ∈ powersetCard 3 (univ : Finset V)}
  let E (τ : Finset V) : Finset (Sym2 V) := {e ∈ τ.sym2 | ¬e.IsDiag}
  have hE (τ : Finset V) (e : Sym2 V) : e ∈ E τ ↔ (∀ a ∈ e, a ∈ τ) ∧ ¬e.IsDiag := by
    simp [E, mem_sym2_iff]
  have hprod {F : Finset (Sym2 V)} (τ : T) (hF : F ⊆ E τ) :=
    prod_integral_indicator_edgeSet_binomialRandom (p := p) (F := F) fun e he ↦
      ((hE τ e).1 (hF he)).2
  have hcard (τ : T) : #(E τ) = 3 := by
    rw [card_sym2_filter_not_isDiag, (mem_powersetCard.1 τ.property).2]
    rfl
  have hcount (G : SimpleGraph V) : ((G.cliqueSet 3).ncard : ℝ) =
      ∑ τ : T, ∏ e ∈ E τ, G.edgeSet.indicator 1 e := by
    rw [ncard_cliqueSet_eq_sum_prod]
    exact (sum_coe_sort _ fun τ ↦ ∏ e ∈ E τ, G.edgeSet.indicator (1 : Sym2 V → ℝ) e).symm
  have hmean : ∑ τ : T, ∏ e ∈ E τ, ∫ G, G.edgeSet.indicator (1 : Sym2 V → ℝ) e ∂G(V, p) =
      n.choose 3 * (p : ℝ) ^ 3 := by
    simp only [hprod _ Subset.rfl, hcard]
    simp [T, hndef]
  have hD (H : Finset (Sym2 V)) (hH : #H ≤ 3 * 3) :
      ∑ τ : T with ¬Disjoint (E (τ : T)) H,
        ∏ e ∈ E τ \ H, ∫ G, G.edgeSet.indicator (1 : Sym2 V → ℝ) e ∂G(V, p) ≤
          9 * (18 + n * (p : ℝ) ^ 2) := by
    simp only [hprod _ sdiff_subset]
    have hT := sum_coe_sort (powersetCard 3 (univ : Finset V)) fun τ ↦
      if ¬Disjoint (E τ) H then (p : ℝ) ^ #(E τ \ H) else 0
    rw [sum_filter, hT, ← sum_filter]
    have hH' : (#H : ℝ) ≤ 9 := by exact_mod_cast hH
    refine (sum_triangle_le p.property.1 p.property.2 hE H).trans ?_
    rw [← Nat.card_eq_fintype_card, ← hndef]
    gcongr
    linarith
  obtain ⟨hvpos, hbound⟩ := triangle_error_le hn hp0 hp1 hnp
    (variance_ncard_cliqueSet_three_binomialRandom (V := V))
  have h := iIndepFun_indicator_edgeSet_binomialRandom.wassersteinEDist_map_sum_prod_le
    (E := fun τ : T ↦ E τ) (fun _ ↦ Measurable.of_discrete.aemeasurable)
    (fun e ↦ .of_forall fun G ↦ by by_cases h : e ∈ G.edgeSet <;> simp [h])
    (fun τ ↦ (hcard τ).le) hD (Real.sqrt_pos.2 hvpos)
    (by simp only [← hcount]; exact (Real.sq_sqrt hvpos.le).symm)
  simp only [← hcount, hmean] at h
  exact h.trans (ENNReal.ofReal_le_ofReal hbound)

/-- The variance of the number of triangles is bounded if `n p` is bounded. -/
private theorem variance_ncard_cliqueSet_three_le {V : Type*} [Finite V] {p : I} {K : ℝ}
    (hK : Nat.card V * (p : ℝ) ≤ K) :
    Var[fun G ↦ ((G.cliqueSet 3).ncard : ℝ); G(V, p)] ≤ K ^ 3 * (1 + 3 * K) := by
  rw [variance_ncard_cliqueSet_three_binomialRandom]
  set n := Nat.card V
  obtain ⟨hp0, hp1⟩ := p.property
  have hnp : 0 ≤ n * (p : ℝ) := by positivity
  have hK0 : 0 ≤ K := hnp.trans hK
  have hc : (n.choose 3 : ℝ) ≤ n ^ 3 := by exact_mod_cast Nat.choose_le_pow n 3
  have hsub : ((n - 3 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 3
  have h5 : (p : ℝ) ^ 5 ≤ (p : ℝ) ^ 3 * p := by
    rw [← pow_succ]
    exact pow_le_pow_of_le_one hp0 hp1 (by norm_num)
  have h56 : 0 ≤ (p : ℝ) ^ 5 - (p : ℝ) ^ 6 :=
    sub_nonneg.2 (pow_le_pow_of_le_one hp0 hp1 (by norm_num))
  calc _ ≤ (n : ℝ) ^ 3 * ((p : ℝ) ^ 3 + 3 * n * ((p : ℝ) ^ 3 * p)) := by
        have h36 : 0 ≤ (p : ℝ) ^ 3 - (p : ℝ) ^ 6 :=
          sub_nonneg.2 (pow_le_pow_of_le_one hp0 hp1 (by norm_num))
        gcongr
        · exact sub_le_self _ (by positivity)
        · exact (sub_le_self _ (by positivity)).trans h5
    _ = (n * (p : ℝ)) ^ 3 * (1 + 3 * (n * (p : ℝ))) := by ring
    _ ≤ _ := by gcongr

/-- The values of an integer, centred by `a` and divided by `s ≤ r`, are at distance at least
`1 / r` from each other. -/
private theorem pairwise_le_edist_range_sub_div {a s r : ℝ} (hs : 0 ≤ s) (hr : s ≤ r) :
    (Set.range fun m : ℕ ↦ ((m : ℝ) - a) / s).Pairwise
      fun x y ↦ ENNReal.ofReal (1 / r) ≤ edist x y := by
  rintro _ ⟨m, rfl⟩ _ ⟨m', rfl⟩ hne
  have hs0 : 0 < s := hs.lt_of_ne' fun h ↦ hne (by simp [h])
  have hm : (m : ℤ) - m' ≠ 0 := fun h ↦ hne (by
    have : m = m' := by omega
    simp [this])
  have h1 : (1 : ℝ) ≤ |(m : ℝ) - m'| := by exact_mod_cast Int.one_le_abs hm
  rw [edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hs0]
  gcongr

/-- **The central limit theorem for the number of triangles holds if and only if `n p → ∞`**
(van Handel, Problem 9.8(f) and (g)), for binomial random graphs `G(V j, p j)` with
`n = |V j|` and with `p j` bounded away from `1`: the standardized number of triangles converges
in distribution to a standard Gaussian variable if and only if `|V j| * p j → ∞`. -/
theorem tendstoInDistribution_ncard_cliqueSet_three_iff {α : Type*} {l : Filter α} {V : α → Type*}
    [∀ j, Finite (V j)] {p : α → I} {c : ℝ} (hc : c < 1) (hp : ∀ᶠ j in l, (p j : ℝ) ≤ c) :
    TendstoInDistribution (fun j (G : SimpleGraph (V j)) ↦
        (((G.cliqueSet 3).ncard : ℝ) - (Nat.card (V j)).choose 3 * (p j : ℝ) ^ 3) /
          √(Var[fun G ↦ ((G.cliqueSet 3).ncard : ℝ); G(V j, p j)]))
        l (id : ℝ → ℝ) (fun j ↦ G(V j, p j)) (gaussianReal 0 1) ↔
      Tendsto (fun j ↦ Nat.card (V j) * (p j : ℝ)) l atTop := by
  have hm (j : α) (f : SimpleGraph (V j) → ℝ) : AEMeasurable f G(V j, p j) :=
    Measurable.of_discrete.aemeasurable
  have hlim : ((gaussianReal 0 1).map id).toProbabilityMeasure =
      ⟨gaussianReal 0 1, inferInstance⟩ :=
    Subtype.ext Measure.map_id
  constructor
  · intro h
    by_contra hnot
    simp only [tendsto_atTop, not_forall, not_eventually, not_le] at hnot
    obtain ⟨K, hK⟩ := hnot
    set r := √(K ^ 3 * (1 + 3 * K)) + 1 with hr
    have hr0 : 0 < 1 / r := by positivity
    have h' := h.tendsto
    rw [hlim] at h'
    have hsupp (x : ℝ) : x ∈ (gaussianReal 0 1).support := by simp [Measure.support_eq_univ]
    refine absurd h' (ProbabilityMeasure.not_tendsto_of_pairwise_le_edist (x := (0 : ℝ))
      (y := 1 / r / 2) (ε := ENNReal.ofReal (1 / r)) (S := fun j ↦ Set.range fun m : ℕ ↦
        ((m : ℝ) - (Nat.card (V j)).choose 3 * (p j : ℝ) ^ 3) /
          √(Var[fun G ↦ ((G.cliqueSet 3).ncard : ℝ); G(V j, p j)])) (hsupp _) (hsupp _)
      (half_pos hr0).ne ?_
      (hK.mono fun j hj ↦ ⟨pairwise_le_edist_range_sub_div (Real.sqrt_nonneg _)
        ((Real.sqrt_le_sqrt (variance_ncard_cliqueSet_three_le hj.le)).trans
          (le_add_of_nonneg_right zero_le_one)),
        (ae_map_iff (hm _ _) (Set.countable_range _).measurableSet).2
          (.of_forall fun G ↦ ⟨_, rfl⟩)⟩))
    rw [edist_comm, edist_dist, Real.dist_0_eq_abs]
    rw [abs_of_pos (half_pos hr0), ENNReal.ofReal_lt_ofReal_iff hr0]
    exact half_lt_self hr0
  · intro h
    refine ⟨fun j ↦ hm j _, aemeasurable_id, ?_⟩
    rw [hlim]
    refine tendsto_probabilityMeasure_of_tendsto_wassersteinEDist le_rfl ?_
    have hc0 : 0 < √(1 - c) ^ 3 := pow_pos (Real.sqrt_pos.2 (sub_pos.2 hc)) 3
    have hbound : Tendsto (fun j ↦ ENNReal.ofReal
        (1.3e7 / (√(1 - c) ^ 3 * (Nat.card (V j) * (p j : ℝ))))) l (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp ((h.const_mul_atTop hc0).const_div_atTop _)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hp, h.eventually_ge_atTop 3] with j hpj hj
    have hn : 3 ≤ Nat.card (V j) := by
      exact_mod_cast hj.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (p j).property.2)
    refine (wassersteinEDist_ncard_cliqueSet_three_le hn (hpj.trans_lt hc)
      (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr

end SimpleGraph

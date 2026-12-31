/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Complex.PolydiscTaylor
public import LeanMachineLearning.ForMathlib.Analysis.Complex.VitaliPolydisc
public import LeanMachineLearning.ForMathlib.Analysis.NearlyAdditive
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.BoxContours
import Mathlib.Analysis.Analytic.Polynomial
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.Peierls
public import TauCeti.Combinatorics.SimpleGraph.LatticeGraph
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# The free energy per site of a box with plus boundary

For translation invariant nonnegative bond weights, in every dimension and at every temperature,
the logarithm of the plus boundary partition function of the cube of side `n`, divided by `n ^ d`,
converges. The cube of side `N` contains `(N / n) ^ d` disjoint copies of the cube of side `n`, so
the partition functions are supermultiplicative.

## Main results

* `TauCeti.exists_tendsto_log_sum_prod_boundary_div`: convergence at nonnegative weights.
* `TauCeti.exists_tendstoLocallyUniformlyOn_log_sum_prod_boundary`: for `d ≥ 2`, the analytic
  logarithms of the boxes, per site, converge locally uniformly on a polydisc of complex low
  temperature weights.
* `TauCeti.tendsto_log_sum_exp_boundary_div`: the plus boundary pressure of the Ising model is the
  sum of the couplings per site plus the free energy of the contour gas.
* `TauCeti.exists_analyticOnNhd_tendsto_log_sum_exp_boundary_div`: hence at low temperature the
  pressure is analytic in the variables `exp (-4 K)`.
* `TauCeti.exists_hasSum_formal_log_sum_prod_boundary`: the analytic free energy sums the
  coefficientwise limit of the formal logarithms per site.

## References

* S. Friedli, Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press
  (2017), Section 3.2.
* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, Theorem 3.1.
-/

public section

open Finset Real SimpleGraph Filter Topology

namespace TauCeti

variable {d : ℕ}

/-- The unit vector. -/
local notation "𝕖 " i:max => (Pi.single i 1 : Fin _ → ℤ)

/-- The sites of the cube of side `n`. -/
local notation "Λ " n:max =>
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (0 : ℤ) ((n : ℕ) : ℤ))

/-- The nearest-neighbour graph of the cube of side `n`. -/
local notation "𝔾 " n:max =>
  (SimpleGraph.comap (Subtype.val : (Λ n) → Fin d → ℤ) (latticeGraph d))

/-- The sites on the boundary of the cube of side `n`. -/
local notation "𝔅 " n:max => (Finset.filter (fun x : (Λ n) ↦
  ∃ i, (x : Fin d → ℤ) i = 0 ∨ (x : Fin d → ℤ) i = ((n : ℕ) : ℤ) - 1) Finset.univ)

private lemma mem_cube {n : ℕ} {x : Fin d → ℤ} : x ∈ Λ n ↔ ∀ i, 0 ≤ x i ∧ x i < n := by
  simp [Fintype.mem_piFinset]

private lemma card_edgeFinset_cube_le (n : ℕ) : #(SimpleGraph.edgeFinset (𝔾 n)) ≤ d * n ^ d := by
  have hdeg (v : (Λ n)) : (𝔾 n).degree v ≤ 2 * d := by
    rw [← latticeGraph_degree v.val, ← card_neighborFinset_eq_degree,
      ← card_neighborFinset_eq_degree]
    refine card_le_card_of_injOn Subtype.val (fun w hw ↦ ?_) Subtype.val_injective.injOn
    exact (mem_neighborFinset (latticeGraph d) _ _).2 ((mem_neighborFinset (𝔾 n) _ _).1 hw)
  have h := (𝔾 n).sum_degrees_eq_twice_card_edges
  have h' := sum_le_sum fun v (_ : v ∈ univ) ↦ hdeg v
  rw [h, sum_const, card_univ, Fintype.card_coe, Fintype.card_piFinset_const, Int.card_Ico,
    sub_zero, Int.toNat_natCast, smul_eq_mul] at h'
  exact Nat.le_of_mul_le_mul_left (h'.trans_eq (by ring)) two_pos

/-- The copies of the cube of side `n`, translated by multiples of `n`, are disjoint. -/
private lemma translate_cube_inj {n : ℕ} (hn : 0 < n) {j j' : Fin d → ℕ} {a a' : (Λ n)}
    (h : ∀ i, a.val i + (n : ℤ) * j i = a'.val i + (n : ℤ) * j' i) : j = j' ∧ a = a' := by
  have hq (j : Fin d → ℕ) (a : (Λ n)) (i : Fin d) :
      (a.val i + (n : ℤ) * j i) / (n : ℤ) = j i := by
    have ha := mem_cube.1 a.property i
    rw [Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt ha.1 ha.2, zero_add]
  have hj : j = j' := funext fun i ↦ by
    have := (hq j a i).symm.trans ((congrArg (· / (n : ℤ)) (h i)).trans (hq j' a' i))
    exact_mod_cast this
  subst hj
  exact ⟨rfl, Subtype.ext (funext fun i ↦ add_right_cancel (h i))⟩

/-- A neighbour of a translate of a site off the boundary of the cube lies in the same
translate. -/
private lemma exists_add_eq_of_adj {n : ℕ} {a : (Λ n)} (ha : a ∉ 𝔅 n) {s v : Fin d → ℤ}
    (h : (latticeGraph d).Adj (a.val + s) v) : ∃ b : (Λ n), b.val + s = v := by
  have hint (i : Fin d) : 0 < a.val i ∧ a.val i < (n : ℤ) - 1 := by
    have := mem_cube.1 a.property i
    have h : ¬(a.val i = 0 ∨ a.val i = (n : ℤ) - 1) := fun h ↦
      ha (mem_filter.2 ⟨mem_univ _, i, h⟩)
    omega
  have hstep (c : Fin d → ℤ) (hc : ∀ l, -1 ≤ c l ∧ c l ≤ 1) (h : v = a.val + s + c) :
      ∃ b : (Λ n), b.val + s = v := by
    have hb : a.val + c ∈ Λ n := mem_cube.2 fun l ↦ by
      have := hint l
      have := hc l
      rw [Pi.add_apply]
      omega
    exact ⟨⟨_, hb⟩, (add_right_comm _ _ _).trans h.symm⟩
  have hunit (i l : Fin d) : 0 ≤ (𝕖 i) l ∧ (𝕖 i) l ≤ 1 := by
    rw [Pi.single_apply]; split_ifs <;> omega
  obtain ⟨i, h | h⟩ := latticeGraph_adj_iff_exists.1 h
  · exact hstep (𝕖 i) (fun l ↦ ⟨by linarith [(hunit i l).1], (hunit i l).2⟩) h
  · refine hstep (-(𝕖 i)) (fun l ↦ ?_) (h.trans (sub_eq_add_neg _ _))
    rw [Pi.neg_apply]
    have := hunit i l
    omega

/-- **Partition functions of cubes are supermultiplicative**: the cube of side `N ≥ k n` contains
`k ^ d` disjoint copies of the cube of side `n`. -/
private lemma pow_sum_prod_cube_le {n k N : ℕ} (hn : 0 < n) (hkN : k * n ≤ N)
    {W : Sym2 (Fin d → ℤ) → ℝ} (hW : ∀ e v, W (e.map (· + v)) = W e) (hW0 : ∀ e, 0 ≤ W e) :
    (∑ f : (Λ n) → Bool with ∀ b ∈ 𝔅 n, f b = false,
        ∏ e ∈ (SimpleGraph.edgeFinset (𝔾 n)) with ¬(e.map f).IsDiag,
          W (e.map Subtype.val)) ^ (k ^ d) ≤
      ∑ g : (Λ N) → Bool with ∀ b ∈ 𝔅 N, g b = false,
        ∏ e ∈ (SimpleGraph.edgeFinset (𝔾 N)) with ¬(e.map g).IsDiag, W (e.map Subtype.val) := by
  set s : (Fin d → Fin k) → Fin d → ℤ := fun j i ↦ (n : ℤ) * (j i : ℕ) with hs
  have hblock (j : Fin d → Fin k) (i : Fin d) : 0 ≤ s j i ∧ s j i + n ≤ N := by
    refine ⟨by positivity, ?_⟩
    have h : n * ((j i : ℕ) + 1) ≤ N :=
      (Nat.mul_le_mul_left n (j i).isLt).trans ((mul_comm _ _).trans_le hkN)
    simp only [hs]
    exact_mod_cast (by rwa [Nat.mul_add, mul_one] at h : n * (j i : ℕ) + n ≤ N)
  have hmem (j : Fin d → Fin k) (a : (Λ n)) : a.val + s j ∈ Λ N := mem_cube.2 fun i ↦ by
    have ha := mem_cube.1 a.property i
    have := hblock j i
    rw [Pi.add_apply]
    omega
  set φ : (Fin d → Fin k) → (Λ n) → (Λ N) := fun j a ↦ ⟨a.val + s j, hmem j a⟩ with hφ
  have hinj : Function.Injective fun p : (Fin d → Fin k) × (Λ n) ↦ φ p.1 p.2 := by
    rintro ⟨j, a⟩ ⟨j', a'⟩ h
    obtain ⟨hj, ha⟩ := translate_cube_inj hn (j := fun i ↦ (j i : ℕ))
      (j' := fun i ↦ (j' i : ℕ)) fun i ↦ congrFun (Subtype.ext_iff.1 h) i
    exact Prod.ext (funext fun i ↦ Fin.ext (congrFun hj i)) ha
  have hadj (j) (a b : (Λ n)) : (𝔾 N).Adj (φ j a) (φ j b) ↔ (𝔾 n).Adj a b := by
    change (latticeGraph d).Adj (a.val + s j) (b.val + s j) ↔ (latticeGraph d).Adj a.val b.val
    simp only [latticeGraph_adj_iff_exists, add_right_comm _ (s j), add_sub_right_comm,
      add_left_inj]
  have hleave (j) (a : (Λ n)) (v : (Λ N)) (hv : (𝔾 N).Adj (φ j a) v) (hout : ∀ b, φ j b ≠ v) :
      a ∈ 𝔅 n := by
    by_contra ha
    obtain ⟨b, hb⟩ := exists_add_eq_of_adj ha (s := s j) (v := v.val) hv
    exact hout b (Subtype.ext hb)
  have hB (j) (a : (Λ n)) (ha : φ j a ∈ 𝔅 N) : a ∈ 𝔅 n := by
    obtain ⟨i, hi⟩ := (mem_filter.1 ha).2
    refine mem_filter.2 ⟨mem_univ _, i, ?_⟩
    have := mem_cube.1 a.property i
    have := hblock j i
    change a.val i + s j i = 0 ∨ a.val i + s j i = (N : ℤ) - 1 at hi
    omega
  have hz (j) (e : Sym2 (Λ n)) :
      W ((e.map (φ j)).map Subtype.val) = W (e.map Subtype.val) := by
    rw [← hW (e.map Subtype.val) (s j), Sym2.map_map, Sym2.map_map]
    rfl
  have h := (𝔾 N).pow_sum_prod_edgeBoundary_le (𝔅 N) (𝔾 n) (𝔅 n) φ hinj hadj hleave hB
    (z := fun e ↦ W (e.map Subtype.val)) (w := fun e ↦ W (e.map Subtype.val))
    (fun _ ↦ hW0 _) hz
  rwa [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h

/-- A crude upper bound: there are `2 ^ (n ^ d)` configurations, each with at most `d n ^ d`
disagreeing bonds, and translation invariant weights take only `d` values on the bonds. -/
private lemma sum_prod_cube_le (n : ℕ) {W : Sym2 (Fin d → ℤ) → ℝ}
    (hW : ∀ e v, W (e.map (· + v)) = W e) (hW0 : ∀ e, 0 ≤ W e) :
    ∑ f : (Λ n) → Bool with ∀ b ∈ 𝔅 n, f b = false,
        ∏ e ∈ (SimpleGraph.edgeFinset (𝔾 n)) with ¬(e.map f).IsDiag, W (e.map Subtype.val) ≤
      (2 * (1 + ∑ i, W s(0, 𝕖 i)) ^ d) ^ (n ^ d) := by
  set M := 1 + ∑ i, W s(0, 𝕖 i) with hM
  have hM1 : 1 ≤ M := le_add_of_nonneg_right (sum_nonneg fun i _ ↦ hW0 _)
  have hbond (x : Fin d → ℤ) (i : Fin d) : W s(x, x + 𝕖 i) ≤ M := by
    have h : W s(x, x + 𝕖 i) = W s(0, 𝕖 i) := by
      rw [← hW s(0, 𝕖 i) x, Sym2.map_mk, zero_add, add_comm (𝕖 i)]
    rw [h]
    exact (single_le_sum (f := fun i ↦ W s(0, 𝕖 i)) (fun i _ ↦ hW0 _) (mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hedge (e : Sym2 (Λ n)) (he : e ∈ SimpleGraph.edgeFinset (𝔾 n)) :
      W (e.map Subtype.val) ≤ M := by
    induction e using Sym2.ind with
    | _ a b =>
      have hab : (latticeGraph d).Adj a.val b.val := mem_edgeFinset.1 he
      rw [Sym2.map_mk]
      obtain ⟨i, h | h⟩ := latticeGraph_adj_iff_exists.1 hab
      · rw [h]
        exact hbond _ i
      · rw [Sym2.eq_swap, ← sub_add_cancel a.val (𝕖 i), ← h]
        exact hbond _ i
  have hterm (f : (Λ n) → Bool) :
      ∏ e ∈ (SimpleGraph.edgeFinset (𝔾 n)) with ¬(e.map f).IsDiag, W (e.map Subtype.val) ≤
        (M ^ d) ^ (n ^ d) := by
    refine (prod_le_prod₀ (fun e _ ↦ hW0 _) fun e he ↦ hedge e (mem_filter.1 he).1).trans ?_
    rw [prod_const, ← pow_mul]
    exact pow_le_pow_right₀ hM1 ((card_filter_le _ _).trans (card_edgeFinset_cube_le n))
  refine (sum_le_sum fun f _ ↦ hterm f).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h := card_filter_le univ fun f : (Λ n) → Bool ↦ ∀ b ∈ 𝔅 n, f b = false
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    Fintype.card_piFinset_const, Int.card_Ico, sub_zero, Int.toNat_natCast] at h
  exact_mod_cast h

/-- **The free energy per site of a cube with plus boundary converges**, for translation invariant
nonnegative bond weights. -/
theorem exists_tendsto_log_sum_prod_boundary_div {W : Sym2 (Fin d → ℤ) → ℝ}
    (hW : ∀ e v, W (e.map (· + v)) = W e) (hW0 : ∀ e, 0 ≤ W e) :
    ∃ L, Tendsto (fun n : ℕ ↦ Real.log (∑ f : (Λ n) → Bool with ∀ b ∈ 𝔅 n, f b = false,
      ∏ e ∈ (SimpleGraph.edgeFinset (𝔾 n)) with ¬(e.map f).IsDiag, W (e.map Subtype.val)) /
        (n : ℝ) ^ d) atTop (𝓝 L) := by
  set Z : ℕ → ℝ := fun n ↦ ∑ f : (Λ n) → Bool with ∀ b ∈ 𝔅 n, f b = false,
    ∏ e ∈ (SimpleGraph.edgeFinset (𝔾 n)) with ¬(e.map f).IsDiag, W (e.map Subtype.val) with hZ
  have h1 (n : ℕ) : 1 ≤ Z n := by
    refine le_trans (le_of_eq ?_) (single_le_sum
      (fun f _ ↦ prod_nonneg fun e _ ↦ hW0 _)
      (mem_filter.2 ⟨mem_univ (fun _ ↦ false), fun _ _ ↦ rfl⟩))
    refine (prod_eq_one fun e he ↦ absurd (mem_filter.1 he).2 (not_not.2 ?_)).symm
    induction e using Sym2.ind with
    | _ a b => exact Sym2.mk_isDiag_iff.2 rfl
  have hZ0 (n : ℕ) : 0 < Z n := one_pos.trans_le (h1 n)
  set C := 2 * (1 + ∑ i, W s(0, 𝕖 i)) ^ d with hC
  refine exists_tendsto_div_pow_of_pow_mul_le (a := fun n ↦ Real.log (Z n)) (C := Real.log C)
    (fun n ↦ Real.log_nonneg (h1 n)) (fun n hn ↦ ?_) fun n k N hn hkN ↦ ?_
  · rw [div_le_iff₀ (by positivity)]
    refine (Real.log_le_log (hZ0 n) (sum_prod_cube_le n hW hW0)).trans_eq ?_
    rw [Real.log_pow, mul_comm, Nat.cast_pow]
  · have h := Real.log_le_log (pow_pos (hZ0 n) _) (pow_sum_prod_cube_le hn hkN hW hW0)
    rw [Real.log_pow] at h
    exact_mod_cast h

open scoped Classical in
/-- Since each class contains an even number of broken bonds, the sum in the variables `x k` is the
plus boundary partition function with bond weights `√(x k)`. -/
private lemma sum_prod_class_eq_sum_prod_sqrt {κ : Type*} [Fintype κ] {n : ℕ}
    {C : Sym2 (Fin d → ℤ) → κ} (hC : ∀ e v, C (e.map (· + v)) = C e) {x : κ → ℝ}
    (hx : ∀ k, 0 ≤ x k) :
    ∑ f : (Λ (n + 1)) → Bool with ∀ b ∈ 𝔅 (n + 1), f b = false,
        ∏ k, (x k : ℂ) ^ (#{e ∈ (SimpleGraph.edgeFinset (𝔾 (n + 1))) |
          ¬(e.map f).IsDiag ∧ C (e.map Subtype.val) = k} / 2) =
      (∑ f : (Λ (n + 1)) → Bool with ∀ b ∈ 𝔅 (n + 1), f b = false,
        ∏ e ∈ (SimpleGraph.edgeFinset (𝔾 (n + 1))) with ¬(e.map f).IsDiag,
          √(x (C (e.map Subtype.val))) : ℝ) := by
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun f hf ↦ ?_
  rw [Complex.ofReal_prod]
  refine Eq.trans ?_ (prod_fiberwise' _ (fun e : Sym2 (Λ (n + 1)) ↦ C (e.map Subtype.val))
    fun k ↦ ((√(x k) : ℝ) : ℂ))
  refine prod_congr rfl fun k _ ↦ ?_
  have heven := even_card_boundary_class (fun i ↦ C s(0, 𝕖 i))
    (fun e : Sym2 (Λ (n + 1)) ↦ C (e.map Subtype.val)) (fun i a b h ↦ by
      rw [Sym2.map_mk, h, ← hC s(0, 𝕖 i) a.val, Sym2.map_mk, zero_add, add_comm (𝕖 i)])
    (mem_filter.1 hf).2 k
  rw [filter_filter] at heven
  rw [prod_const, filter_filter, ← Complex.ofReal_pow, ← Complex.ofReal_pow]
  congr 1
  conv_lhs => rw [← Real.sq_sqrt (hx k)]
  rw [← pow_mul, Nat.two_mul_div_two_of_even heven]

open scoped Classical in
/-- At positive real weights the analytic logarithm of a cube is the logarithm of the plus boundary
partition function with bond weights `√(x k)`. -/
private lemma eq_ofReal_log_sum_prod {κ : Type*} [Fintype κ] {n : ℕ}
    {C : Sym2 (Fin d → ℤ) → κ} (hC : ∀ e v, C (e.map (· + v)) = C e) {t : ℝ} (ht0 : 0 < t)
    {ℓ : (κ → ℂ) → ℂ} (hℓa : AnalyticOnNhd ℂ ℓ (Metric.ball 0 (t ^ 2))) (hℓ0 : ℓ 0 = 0)
    (hℓ : ∀ x ∈ Metric.ball (0 : κ → ℂ) (t ^ 2), Complex.exp (ℓ x) =
      ∑ f : (Λ (n + 1)) → Bool with ∀ b ∈ 𝔅 (n + 1), f b = false,
        ∏ k, x k ^ (#{e ∈ (SimpleGraph.edgeFinset (𝔾 (n + 1))) |
          ¬(e.map f).IsDiag ∧ C (e.map Subtype.val) = k} / 2))
    {x : κ → ℝ} (hx : ∀ k, 0 < x k ∧ x k < t ^ 2) :
    ℓ (fun k ↦ (x k : ℂ)) = Real.log (∑ f : (Λ (n + 1)) → Bool with ∀ b ∈ 𝔅 (n + 1), f b = false,
      ∏ e ∈ (SimpleGraph.edgeFinset (𝔾 (n + 1))) with ¬(e.map f).IsDiag,
        √(x (C (e.map Subtype.val)))) := by
  set y : κ → ℂ := fun k ↦ (x k : ℂ) with hy
  have hmem (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : s • y ∈ Metric.ball (0 : κ → ℂ) (t ^ 2) := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff (by positivity)]
    intro k
    rw [Pi.smul_apply, norm_smul, hy, Real.norm_of_nonneg hs.1, Complex.norm_of_nonneg (hx k).1.le]
    exact (mul_le_of_le_one_left (hx k).1.le hs.2).trans_lt (hx k).2
  have hpos (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      ∃ r : ℝ, 0 < r ∧ Complex.exp (ℓ (s • y)) = r := by
    refine ⟨∑ f : (Λ (n + 1)) → Bool with ∀ b ∈ 𝔅 (n + 1), f b = false,
      ∏ k, (s * x k) ^ (#{e ∈ (SimpleGraph.edgeFinset (𝔾 (n + 1))) |
        ¬(e.map f).IsDiag ∧ C (e.map Subtype.val) = k} / 2), ?_, ?_⟩
    · refine sum_pos' (fun f _ ↦ prod_nonneg fun k _ ↦
        pow_nonneg (mul_nonneg hs.1 (hx k).1.le) _)
        ⟨fun _ ↦ false, mem_filter.2 ⟨mem_univ _, fun _ _ ↦ rfl⟩, ?_⟩
      refine prod_pos fun k _ ↦ ?_
      rw [filter_false_of_mem, card_empty, Nat.zero_div, pow_zero]
      · exact one_pos
      intro e _ h
      induction e using Sym2.ind with
      | _ a b => exact h.1 (Sym2.mk_isDiag_iff.2 rfl)
    · rw [hℓ _ (hmem s hs)]
      push_cast
      rfl
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have him : (ℓ y).im = 0 := by
    have h := Complex.im_eq_zero_of_exp_eq_ofReal (f := fun s : ℝ ↦ ℓ (s • y)) isPreconnected_Icc
      (hℓa.continuousOn.comp (by fun_prop) hmem) hpos (Set.left_mem_Icc.2 zero_le_one)
      (by rw [zero_smul, hℓ0, Complex.zero_im]) h1
    rwa [one_smul] at h
  have hsqrt : Complex.exp (ℓ y) =
      (∑ f : (Λ (n + 1)) → Bool with ∀ b ∈ 𝔅 (n + 1), f b = false,
        ∏ e ∈ (SimpleGraph.edgeFinset (𝔾 (n + 1))) with ¬(e.map f).IsDiag,
          √(x (C (e.map Subtype.val))) : ℝ) := by
    have hmemy : y ∈ Metric.ball (0 : κ → ℂ) (t ^ 2) := by simpa using hmem 1 h1
    rw [hℓ y hmemy]
    exact sum_prod_class_eq_sum_prod_sqrt hC fun k ↦ (hx k).1.le
  have hre := congrArg Complex.re hsqrt
  rw [Complex.exp_re, him, Real.cos_zero, mul_one, Complex.ofReal_re] at hre
  rw [← hre, Real.log_exp]
  exact Complex.ext rfl him

open scoped Classical in
/-- **Convergence per site of the analytic free energy.** Let the bonds of `ℤ^d`, `d ≥ 2`, be
divided into translation invariant classes `C`, with one complex variable `x k` for each class. On
the polydisc of radius `t ^ 2`, where `16 (8d+1)² t ≤ 1`, the plus boundary partition function
`∑_f ∏_k x_k ^ (|∂f ∩ C⁻¹ k| / 2)` of the cube of side `n + 1` has an analytic logarithm `ℓ n`
vanishing at zero, and `ℓ n / (n + 1) ^ d` converges locally uniformly to an analytic function.
This is the convergence statement of Li, Li, Qi and Sun, Theorem 3.1. -/
theorem exists_tendstoLocallyUniformlyOn_log_sum_prod_boundary {κ : Type*} [Fintype κ]
    (hd : 2 ≤ d) {C : Sym2 (Fin d → ℤ) → κ} (hC : ∀ e v, C (e.map (· + v)) = C e) {t : ℝ}
    (ht0 : 0 < t) (ht : 16 * (8 * (d : ℝ) + 1) ^ 2 * t ≤ 1) :
    ∃ (ℓ : ℕ → (κ → ℂ) → ℂ) (g : (κ → ℂ) → ℂ),
      (∀ n, AnalyticOnNhd ℂ (ℓ n) (Metric.ball 0 (t ^ 2)) ∧ ℓ n 0 = 0 ∧
        ∀ x ∈ Metric.ball (0 : κ → ℂ) (t ^ 2), Complex.exp (ℓ n x) =
          ∑ f : (Λ (n + 1)) → Bool with ∀ b ∈ 𝔅 (n + 1), f b = false,
            ∏ k, x k ^ (#{e ∈ (SimpleGraph.edgeFinset (𝔾 (n + 1))) |
              ¬(e.map f).IsDiag ∧ C (e.map Subtype.val) = k} / 2)) ∧
      AnalyticOnNhd ℂ g (Metric.ball 0 (t ^ 2)) ∧
      TendstoLocallyUniformlyOn (fun n x ↦ ℓ n x / ((n + 1 : ℕ) : ℂ) ^ d) g atTop
        (Metric.ball 0 (t ^ 2)) := by
  have hbox (n : ℕ) := exists_analytic_log_sum_prod_boundary_sq (n := n + 1) n.succ_pos hd
    (fun i ↦ C s(0, 𝕖 i)) (fun e ↦ C (e.map Subtype.val)) (fun i a b h ↦ by
      rw [Sym2.map_mk, h, ← hC s(0, 𝕖 i) a.val, Sym2.map_mk, zero_add, add_comm (𝕖 i)]) ht0 ht
  choose ℓ hℓa hℓ0 hℓ using hbox
  simp_rw [filter_filter] at hℓ
  have hcast (n : ℕ) : ((n + 1 : ℕ) : ℂ) ^ d = (((n + 1 : ℕ) : ℝ) ^ d : ℝ) := by push_cast; rfl
  have hn0 (n : ℕ) : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ d := by positivity
  have hre (n : ℕ) (x : κ → ℂ) (hx : x ∈ Metric.ball (0 : κ → ℂ) (t ^ 2)) :
      (ℓ n x / ((n + 1 : ℕ) : ℂ) ^ d).re ≤ 8 * t * d := by
    rw [hcast, Complex.div_ofReal_re, div_le_iff₀ (hn0 n), mul_assoc _ (d : ℝ)]
    refine (le_abs_self _).trans ((hℓ n x hx).2.trans (mul_le_mul_of_nonneg_left ?_
      (by positivity)))
    exact_mod_cast card_edgeFinset_cube_le (n + 1)
  have hreal (x : κ → ℝ) (hx : ∀ k, 0 < x k ∧ x k < t ^ 2) :
      ∃ a, Tendsto (fun n ↦ ℓ n (fun k ↦ (x k : ℂ)) / ((n + 1 : ℕ) : ℂ) ^ d) atTop (𝓝 a) := by
    set W : Sym2 (Fin d → ℤ) → ℝ := fun e ↦ √(x (C e)) with hW
    obtain ⟨L, hL⟩ := exists_tendsto_log_sum_prod_boundary_div (W := W)
      (fun e v ↦ by simp only [hW, hC]) fun e ↦ Real.sqrt_nonneg _
    refine ⟨L, ((Complex.continuous_ofReal.tendsto L).comp
      (hL.comp (tendsto_add_atTop_nat 1))).congr fun n ↦ ?_⟩
    rw [Function.comp_apply, Function.comp_apply, hcast, Complex.ofReal_div]
    congr 1
    exact (eq_ofReal_log_sum_prod hC ht0 (hℓa n) (hℓ0 n) (fun y hy ↦ (hℓ n y hy).1) hx).symm
  obtain ⟨g, hg, h⟩ := Complex.exists_analyticOnNhd_tendstoLocallyUniformlyOn_of_re_le
    (f := fun n x ↦ ℓ n x / ((n + 1 : ℕ) : ℂ) ^ d) (R := t ^ 2)
    (fun n ↦ by
      simp only [div_eq_mul_inv]
      exact (hℓa n).differentiableOn.mul_const _) (fun n ↦ by rw [hℓ0, zero_div]) hre hreal
  exact ⟨ℓ, g, fun n ↦ ⟨hℓa n, hℓ0 n, fun x hx ↦ (hℓ n x hx).1⟩, hg, h⟩

private lemma card_filter_add_one_lt (n : ℕ) (i : Fin d) :
    #{a ∈ Λ n | a i + 1 < (n : ℤ)} = (n - 1) * n ^ (d - 1) := by
  have h : {a ∈ Λ n | a i + 1 < (n : ℤ)} =
      Fintype.piFinset (Function.update (fun _ : Fin d ↦ Finset.Ico (0 : ℤ) n) i
        (Finset.Ico (0 : ℤ) (n - 1 : ℕ))) := by
    ext a
    rw [mem_filter, mem_cube, Fintype.mem_piFinset]
    refine ⟨fun h j ↦ ?_, fun h ↦ ⟨fun j ↦ ?_, ?_⟩⟩
    · rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self, mem_Ico]
        have := h.1 j
        omega
      · rw [Function.update_of_ne hj, mem_Ico]
        exact h.1 j
    · have := h j
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self, mem_Ico] at this
        omega
      · rwa [Function.update_of_ne hj, mem_Ico] at this
    · have := h i
      rw [Function.update_self, mem_Ico] at this
      omega
  rw [h, Fintype.card_piFinset]
  simp_rw [Function.apply_update (fun _ (s : Finset ℤ) ↦ #s)]
  rw [prod_update_of_mem (mem_univ i), prod_const, card_sdiff_of_subset (by simp)]
  simp [Int.card_Ico]

/-- A bond of `ℤ^d` determines its lower end and its direction. -/
private lemma bond_inj {i j : Fin d} {a b : Fin d → ℤ} (h : s(a, a + 𝕖 i) = s(b, b + 𝕖 j)) :
    a = b ∧ i = j := by
  rcases Sym2.eq_iff.1 h with ⟨rfl, h⟩ | ⟨h1, h2⟩
  · refine ⟨rfl, by_contra fun hij ↦ ?_⟩
    simpa [hij] using congrFun (add_left_cancel h) i
  · rw [h1, add_assoc] at h2
    have h := congrFun (add_eq_left.1 h2) i
    rw [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply, Pi.single_apply] at h
    split_ifs at h <;> omega

/-- A sum over the bonds of a cube is a sum over directions and lower ends. -/
theorem sum_edgeFinset_cube_eq_sum_bonds {M : Type*} [AddCommMonoid M] (n : ℕ)
    (J : Sym2 (Fin d → ℤ) → M) :
    ∑ e ∈ SimpleGraph.edgeFinset (𝔾 n), J (e.map Subtype.val) =
      ∑ i, ∑ a ∈ Λ n with a i + 1 < (n : ℤ), J s(a, a + 𝕖 i) := by
  set B : Fin d → Finset (Sym2 (Fin d → ℤ)) := fun i ↦
    {a ∈ Λ n | a i + 1 < (n : ℤ)}.image fun a ↦ s(a, a + 𝕖 i) with hB
  have himage : (SimpleGraph.edgeFinset (𝔾 n)).image (Sym2.map Subtype.val) = univ.biUnion B := by
    ext e
    simp only [hB, mem_image, mem_biUnion, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨e, he, rfl⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hab : (latticeGraph d).Adj a.val b.val := mem_edgeFinset.1 he
        have key (a b : (Λ n)) (i : Fin d) (h : b.val = a.val + 𝕖 i) :
            a.val i + 1 < (n : ℤ) := by
          have := (mem_cube.1 b.property i).2
          rwa [h, Pi.add_apply, Pi.single_eq_same] at this
        obtain ⟨i, h | h⟩ := latticeGraph_adj_iff_exists.1 hab
        · exact ⟨i, a.val, ⟨a.property, key a b i h⟩, by rw [Sym2.map_mk, h]⟩
        · have h' : a.val = b.val + 𝕖 i := by rw [h, sub_add_cancel]
          exact ⟨i, b.val, ⟨b.property, key b a i h'⟩, by rw [Sym2.map_mk, ← h', Sym2.eq_swap]⟩
    · rintro ⟨i, a, ⟨ha, hai⟩, rfl⟩
      have hb : a + 𝕖 i ∈ Λ n := mem_cube.2 fun j ↦ by
        have := mem_cube.1 ha j
        rw [Pi.add_apply, Pi.single_apply]
        split_ifs with h
        · subst h; omega
        · omega
      refine ⟨s(⟨a, ha⟩, ⟨_, hb⟩), mem_edgeFinset.2 ?_, rfl⟩
      exact latticeGraph_adj_iff_exists.2 ⟨i, .inl rfl⟩
  have hdisj : ((univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint B := by
    refine fun i _ j _ hij ↦ disjoint_left.2 fun e hi hj ↦ hij ?_
    obtain ⟨a, -, rfl⟩ := mem_image.1 hi
    obtain ⟨b, -, h⟩ := mem_image.1 hj
    exact (bond_inj h.symm).2
  rw [← sum_image (f := J) (Sym2.map.injective Subtype.val_injective).injOn, himage,
    sum_biUnion hdisj]
  exact sum_congr rfl fun i _ ↦ by rw [hB, sum_image fun a _ b _ h ↦ (bond_inj h).1]

/-- The bonds of a cube, direction by direction: in the direction `i` there are
`(n - 1) n ^ (d - 1)` of them, all translates of `s(0, eᵢ)`. -/
private lemma sum_edgeFinset_cube {M : Type*} [AddCommMonoid M] (n : ℕ)
    {J : Sym2 (Fin d → ℤ) → M} (hJ : ∀ e v, J (e.map (· + v)) = J e) :
    ∑ e ∈ SimpleGraph.edgeFinset (𝔾 n), J (e.map Subtype.val) =
      ∑ i, ((n - 1) * n ^ (d - 1)) • J s(0, 𝕖 i) := by
  rw [sum_edgeFinset_cube_eq_sum_bonds]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← card_filter_add_one_lt n i, ← sum_const]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← hJ s(0, 𝕖 i) a, Sym2.map_mk, zero_add, add_comm (𝕖 i)]

/-- **The pressure of the Ising model in a cube with plus boundary** differs from the free energy of
the contour gas, with bond weights `exp (-2 J)`, by the sum of the couplings per site. -/
theorem tendsto_log_sum_exp_boundary_div {J : Sym2 (Fin d → ℤ) → ℝ}
    (hJ : ∀ e v, J (e.map (· + v)) = J e) {F : ℝ}
    (hF : Tendsto (fun n : ℕ ↦ Real.log (∑ f : (Λ n) → Bool with ∀ b ∈ 𝔅 n, f b = false,
      ∏ e ∈ (SimpleGraph.edgeFinset (𝔾 n)) with ¬(e.map f).IsDiag,
        Real.exp (-2 * J (e.map Subtype.val))) / (n : ℝ) ^ d) atTop (𝓝 F)) :
    Tendsto (fun n : ℕ ↦ Real.log (∑ f : (Λ n) → Bool with ∀ b ∈ 𝔅 n, f b = false,
      Real.exp (∑ e ∈ SimpleGraph.edgeFinset (𝔾 n),
        J (e.map Subtype.val) * if (e.map f).IsDiag then 1 else -1)) / (n : ℝ) ^ d) atTop
      (𝓝 (∑ i, J s(0, 𝕖 i) + F)) := by
  have hsum (n : ℕ) (f : (Λ n) → Bool) :
      Real.exp (∑ e ∈ SimpleGraph.edgeFinset (𝔾 n),
          J (e.map Subtype.val) * if (e.map f).IsDiag then 1 else -1) =
        Real.exp (∑ e ∈ SimpleGraph.edgeFinset (𝔾 n), J (e.map Subtype.val)) *
          ∏ e ∈ (SimpleGraph.edgeFinset (𝔾 n)) with ¬(e.map f).IsDiag,
            Real.exp (-2 * J (e.map Subtype.val)) := by
    rw [← Real.exp_sum, ← Real.exp_add, sum_filter, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> ring
  have hbonds : Tendsto (fun n : ℕ ↦
      (∑ e ∈ SimpleGraph.edgeFinset (𝔾 n), J (e.map Subtype.val)) / (n : ℝ) ^ d) atTop
      (𝓝 (∑ i, J s(0, 𝕖 i))) := by
    have h1 : Tendsto (fun n : ℕ ↦ ∑ i : Fin d, (1 - 1 / (n : ℝ)) * J s(0, 𝕖 i)) atTop
        (𝓝 (∑ i : Fin d, (1 - 0) * J s(0, 𝕖 i))) := tendsto_finsetSum _ fun i _ ↦
      (tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat).mul_const _
    simp only [sub_zero, one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [sum_edgeFinset_cube n hJ, sum_div]
    refine sum_congr rfl fun i _ ↦ ?_
    have hd : n ^ d = n * n ^ (d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel i.pos]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [nsmul_eq_mul, ← Nat.cast_pow n d, hd, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn,
      Nat.cast_pow]
    field_simp
    push_cast
    ring
  refine (hbonds.add hF).congr fun n ↦ ?_
  have hpos : 0 < ∑ f : (Λ n) → Bool with ∀ b ∈ 𝔅 n, f b = false,
      ∏ e ∈ (SimpleGraph.edgeFinset (𝔾 n)) with ¬(e.map f).IsDiag,
        Real.exp (-2 * J (e.map Subtype.val)) :=
    sum_pos (fun f _ ↦ prod_pos fun e _ ↦ Real.exp_pos _)
      ⟨fun _ ↦ false, mem_filter.2 ⟨mem_univ _, fun _ _ ↦ rfl⟩⟩
  rw [sum_congr rfl fun f _ ↦ hsum n f, ← mul_sum,
    Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp, add_div]

open scoped Classical in
/-- The pressure at couplings `K` is the sum of the couplings per site plus the value at
`exp (-4 K)` of any limit per site of analytic logarithms of the cubes. -/
private lemma tendsto_log_sum_exp_boundary_of_analytic_limit {κ : Type*} [Fintype κ]
    {C : Sym2 (Fin d → ℤ) → κ} (hC : ∀ e v, C (e.map (· + v)) = C e) {t : ℝ} (ht0 : 0 < t)
    {ℓ : ℕ → (κ → ℂ) → ℂ} {g : (κ → ℂ) → ℂ}
    (hℓ : ∀ n, AnalyticOnNhd ℂ (ℓ n) (Metric.ball 0 (t ^ 2)) ∧ ℓ n 0 = 0 ∧
      ∀ x ∈ Metric.ball (0 : κ → ℂ) (t ^ 2), Complex.exp (ℓ n x) =
        ∑ f : (Λ (n + 1)) → Bool with ∀ b ∈ 𝔅 (n + 1), f b = false,
          ∏ k, x k ^ (#{e ∈ (SimpleGraph.edgeFinset (𝔾 (n + 1))) |
            ¬(e.map f).IsDiag ∧ C (e.map Subtype.val) = k} / 2))
    (h : TendstoLocallyUniformlyOn (fun n x ↦ ℓ n x / ((n + 1 : ℕ) : ℂ) ^ d) g atTop
      (Metric.ball 0 (t ^ 2)))
    {K : κ → ℝ} (hK : ∀ k, Real.exp (-4 * K k) < t ^ 2) :
    (g fun k ↦ (Real.exp (-4 * K k) : ℂ)).im = 0 ∧
      Tendsto (fun n : ℕ ↦ Real.log (∑ f : (Λ n) → Bool with ∀ b ∈ 𝔅 n, f b = false,
        Real.exp (∑ e ∈ SimpleGraph.edgeFinset (𝔾 n),
          K (C (e.map Subtype.val)) * if (e.map f).IsDiag then 1 else -1)) / (n : ℝ) ^ d) atTop
        (𝓝 (∑ i, K (C s(0, 𝕖 i)) + (g fun k ↦ (Real.exp (-4 * K k) : ℂ)).re)) := by
  set y : κ → ℂ := fun k ↦ (Real.exp (-4 * K k) : ℂ) with hy
  have hx (k : κ) : 0 < Real.exp (-4 * K k) ∧ Real.exp (-4 * K k) < t ^ 2 :=
    ⟨Real.exp_pos _, hK k⟩
  have hmem : y ∈ Metric.ball (0 : κ → ℂ) (t ^ 2) := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff (by positivity)]
    intro k
    rw [hy, Complex.norm_of_nonneg (hx k).1.le]
    exact (hx k).2
  have hsqrt (k : κ) : √(Real.exp (-4 * K k)) = Real.exp (-2 * K k) := by
    rw [← Real.exp_half]
    ring_nf
  set u : ℕ → ℝ := fun n ↦ Real.log (∑ f : (Λ n) → Bool with ∀ b ∈ 𝔅 n, f b = false,
    ∏ e ∈ (SimpleGraph.edgeFinset (𝔾 n)) with ¬(e.map f).IsDiag,
      Real.exp (-2 * K (C (e.map Subtype.val)))) / (n : ℝ) ^ d with hu
  have hlim : Tendsto (fun n ↦ ((u (n + 1) : ℝ) : ℂ)) atTop (𝓝 (g y)) := by
    refine (h.tendsto_at hmem).congr fun n ↦ ?_
    have heq := eq_ofReal_log_sum_prod hC ht0 (hℓ n).1 (hℓ n).2.1 (hℓ n).2.2 hx
    simp only [hsqrt] at heq
    simp only [hu]
    rw [hy, heq]
    push_cast
    rfl
  have him : (g y).im = 0 := tendsto_nhds_unique
    ((Complex.continuous_im.tendsto _).comp hlim) (by simp [Function.comp_def])
  refine ⟨him, tendsto_log_sum_exp_boundary_div (J := fun e ↦ K (C e))
    (fun e v ↦ by simp only [hC]) ((tendsto_add_atTop_iff_nat 1).1 ?_)⟩
  have hre : Tendsto (fun n ↦ u (n + 1)) atTop (𝓝 (g y).re) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto _).comp hlim
  simpa only [hu] using hre

open scoped Classical in
/-- **The pressure at low temperature is analytic in `exp (-4 K)`.** With one coupling `K k` for
each translation invariant class of bonds, and `exp (-4 K k) < t ^ 2` where `16 (8d+1)² t ≤ 1`,
the plus boundary pressure of the cubes converges to the sum of the couplings per site plus a
function `g` of the variables `exp (-4 K k)` which is analytic on the polydisc of radius `t ^ 2`.
This is the pressure statement of Li, Li, Qi and Sun, Theorem 3.1. -/
theorem exists_analyticOnNhd_tendsto_log_sum_exp_boundary_div {κ : Type*} [Fintype κ]
    (hd : 2 ≤ d) {C : Sym2 (Fin d → ℤ) → κ} (hC : ∀ e v, C (e.map (· + v)) = C e) {t : ℝ}
    (ht0 : 0 < t) (ht : 16 * (8 * (d : ℝ) + 1) ^ 2 * t ≤ 1) :
    ∃ g : (κ → ℂ) → ℂ, AnalyticOnNhd ℂ g (Metric.ball 0 (t ^ 2)) ∧
      ∀ K : κ → ℝ, (∀ k, Real.exp (-4 * K k) < t ^ 2) →
        (g fun k ↦ (Real.exp (-4 * K k) : ℂ)).im = 0 ∧
        Tendsto (fun n : ℕ ↦ Real.log (∑ f : (Λ n) → Bool with ∀ b ∈ 𝔅 n, f b = false,
          Real.exp (∑ e ∈ SimpleGraph.edgeFinset (𝔾 n),
            K (C (e.map Subtype.val)) * if (e.map f).IsDiag then 1 else -1)) / (n : ℝ) ^ d) atTop
          (𝓝 (∑ i, K (C s(0, 𝕖 i)) + (g fun k ↦ (Real.exp (-4 * K k) : ℂ)).re)) := by
  obtain ⟨ℓ, g, hℓ, hg, h⟩ :=
    exists_tendstoLocallyUniformlyOn_log_sum_prod_boundary hd hC ht0 ht
  exact ⟨g, hg, fun K hK ↦
    tendsto_log_sum_exp_boundary_of_analytic_limit hC ht0 hℓ h hK⟩

open scoped Classical in
/-- **The analytic free energy sums the formal one.** Let `Ξ n` be the polynomial
`∑_f ∏_k X_k ^ (|∂f ∩ C⁻¹ k| / 2)` of the cube of side `n`. Each coefficient of the formal
logarithm of `Ξ (n + 1)`, per site, converges; the limits form a power series which converges on
the polydisc of radius `t ^ 2` to an analytic function `g`; and `g` gives the pressure. This is the
analytic part of Li, Li, Qi and Sun, Theorem 3.1, items 1 to 3. -/
theorem exists_hasSum_formal_log_sum_prod_boundary {m : ℕ} (hd : 2 ≤ d)
    {C : Sym2 (Fin d → ℤ) → Fin m} (hC : ∀ e v, C (e.map (· + v)) = C e) {t : ℝ}
    (ht0 : 0 < t) (ht : 16 * (8 * (d : ℝ) + 1) ^ 2 * t ≤ 1) :
    ∃ (F : MvPowerSeries (Fin m) ℂ) (g : (Fin m → ℂ) → ℂ),
      (∀ e, Tendsto (fun n : ℕ ↦ MvPowerSeries.coeff e ((PowerSeries.log ℂ).subst
        (((∑ f : (Λ (n + 1)) → Bool with ∀ b ∈ 𝔅 (n + 1), f b = false,
          ∏ k, MvPolynomial.X k ^ (#{e ∈ (SimpleGraph.edgeFinset (𝔾 (n + 1))) |
            ¬(e.map f).IsDiag ∧ C (e.map Subtype.val) = k} / 2) : MvPolynomial (Fin m) ℂ) :
              MvPowerSeries (Fin m) ℂ) - 1)) / ((n + 1 : ℕ) : ℂ) ^ d) atTop
        (𝓝 (MvPowerSeries.coeff e F))) ∧
      AnalyticOnNhd ℂ g (Metric.ball 0 (t ^ 2)) ∧
      (∀ x ∈ Metric.ball (0 : Fin m → ℂ) (t ^ 2),
        HasSum (fun e : Fin m →₀ ℕ ↦ MvPowerSeries.coeff e F * ∏ i, x i ^ e i) (g x)) ∧
      ∀ K : Fin m → ℝ, (∀ k, Real.exp (-4 * K k) < t ^ 2) →
        (g fun k ↦ (Real.exp (-4 * K k) : ℂ)).im = 0 ∧
        Tendsto (fun n : ℕ ↦ Real.log (∑ f : (Λ n) → Bool with ∀ b ∈ 𝔅 n, f b = false,
          Real.exp (∑ e ∈ SimpleGraph.edgeFinset (𝔾 n),
            K (C (e.map Subtype.val)) * if (e.map f).IsDiag then 1 else -1)) / (n : ℝ) ^ d) atTop
          (𝓝 (∑ i, K (C s(0, 𝕖 i)) + (g fun k ↦ (Real.exp (-4 * K k) : ℂ)).re)) := by
  obtain ⟨ℓ, g, hℓ, hg, h⟩ :=
    exists_tendstoLocallyUniformlyOn_log_sum_prod_boundary hd hC ht0 ht
  have hR : 0 < t ^ 2 := by positivity
  have h0 : (0 : Fin m → ℂ) ∈ Metric.ball (0 : Fin m → ℂ) (t ^ 2) := Metric.mem_ball_self hR
  refine ⟨fun e ↦ mvTaylorCoeff g 0 e, g, fun e ↦ ?_, hg, fun x hx ↦ ?_,
    fun K hK ↦ tendsto_log_sum_exp_boundary_of_analytic_limit hC ht0 hℓ h hK⟩
  · have hd' (n : ℕ) : DifferentiableOn ℂ (fun x ↦ ℓ n x / ((n + 1 : ℕ) : ℂ) ^ d)
        (Metric.ball 0 (t ^ 2)) := by
      simp only [div_eq_mul_inv]
      exact (hℓ n).1.differentiableOn.mul_const _
    refine (h.tendsto_mvTaylorCoeff hR (Eventually.of_forall hd') hg.differentiableOn e).congr
      fun n ↦ ?_
    have hsmul : (fun x ↦ ℓ n x / ((n + 1 : ℕ) : ℂ) ^ d) =
        (((n + 1 : ℕ) : ℂ) ^ d)⁻¹ • ℓ n := funext fun x ↦ div_eq_inv_mul _ _
    rw [hsmul, mvTaylorCoeff_const_smul, smul_eq_mul, inv_mul_eq_div]
    congr 1
    refine (coeff_log_subst_eq_mvTaylorCoeff ((hℓ n).1 0 h0)
      (AnalyticOnNhd.eval_mvPolynomial _ 0 (Set.mem_univ _)) (hℓ n).2.1 ?_
      (coeff_coe_eq_mvTaylorCoeff _) e).symm
    filter_upwards [Metric.isOpen_ball.mem_nhds h0] with x hx
    rw [(hℓ n).2.2 x hx]
    simp only [map_sum, map_prod, map_pow, MvPolynomial.eval_X]
    congr!
  · have hsum := DifferentiableOn.hasSum_mvTaylorCoeff (z := 0) hg.differentiableOn
      (w := x) (mem_ball_zero_iff.1 hx)
    rw [zero_add] at hsum
    refine (Finsupp.equivFunOnFinite.hasSum_iff.2 hsum).congr_fun fun e ↦ ?_
    rw [Function.comp_apply, smul_eq_mul, mul_comm]
    rfl

end TauCeti

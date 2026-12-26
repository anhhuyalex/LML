/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.PowersetProd
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Cast

/-!
# The annealed free entropy of the antiferromagnetic Potts model on a random graph

Krzakala–Zdeborová, Section 6.6.  The `M` edges are independent uniform ordered pairs of the `N`
vertices, and `q` is the number of colors, `θ = 1 - exp (-β) ∈ [0, 1]`.  The book's
`𝔼 Z = q ^ N (1 - θ / q) ^ M` is exact as an upper bound, and it is attained up to a factor
`exp (o(N))`, so that the annealed free entropy is `log q + (c / 2) log (1 - θ / q)`, `M ∼ c N / 2`.

## Main results

* `Potts.expect_sum_prod_eq`: the average over the edges factorizes;
* `Potts.annealed_partition_mem_Icc`: the two-sided bound on `𝔼 Z`;
* `Potts.tendsto_log_annealed_partition_div`: the annealed free entropy;
* `Potts.annealed_fixedEdges_mem_Icc`, `Potts.tendsto_log_annealed_fixedEdges_div`: the same for
  `G(N, M)`, where the `M` edges are distinct.
-/

@[expose] public section

open Finset Real Filter
open scoped BigOperators Topology

namespace Potts

variable {V Λ : Type*} [Fintype V] [DecidableEq V] [Fintype Λ]

/-- **The average over independent uniform edges**, one for each `k : κ`, of a partition function
with a pairwise weight `w` is the sum over the configurations of the `|κ|`-th power of the average
weight of one edge. -/
theorem expect_sum_prod_eq (κ : Type*) [Fintype κ] [DecidableEq κ] (w : Λ → Λ → ℝ) :
    𝔼 f : κ → V × V, ∑ s : V → Λ, ∏ k, w (s (f k).1) (s (f k).2) =
      ∑ s : V → Λ, (𝔼 e : V × V, w (s e.1) (s e.2)) ^ Fintype.card κ := by
  rw [expect_sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [expect_pow, Fintype.piFinset_univ]
  refine Fintype.expect_equiv ((Fintype.equivFin κ).arrowCongr (Equiv.refl _)) _ _ fun f => ?_
  exact ((Fintype.equivFin κ).symm.prod_comp fun k => w (s (f k).1) (s (f k).2)).symm

variable [DecidableEq Λ]

omit [DecidableEq V] in
/-- The fraction of monochromatic ordered pairs is at least `1/q`. -/
private theorem inv_card_le_expect_ite [Nonempty V] (s : V → Λ) :
    (Fintype.card Λ : ℝ)⁻¹ ≤ 𝔼 e : V × V, if s e.1 = s e.2 then (1 : ℝ) else 0 := by
  have : Nonempty Λ := .map s ‹_›
  have hq : (0 : ℝ) < Fintype.card Λ := by exact_mod_cast Fintype.card_pos
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  set n : Λ → ℝ := fun t => ∑ v : V, if s v = t then 1 else 0 with hn
  have hsum : ∑ t, n t = Fintype.card V := by
    simp only [hn]
    rw [sum_comm]
    simp
  have hpairs : ∑ e : V × V, (if s e.1 = s e.2 then (1 : ℝ) else 0) = ∑ t, n t ^ 2 := by
    have h (u v : V) : (if s u = s v then (1 : ℝ) else 0) =
        ∑ t, (if s u = t then (1 : ℝ) else 0) * (if s v = t then 1 else 0) := by
      simp [eq_comm]
    simp only [Fintype.sum_prod_type, h, sq, hn, sum_mul_sum]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_comm
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset Λ)) (f := n)
  rw [hsum, card_univ] at hcs
  rw [Fintype.expect_eq_sum_div_card, hpairs, Fintype.card_prod, Nat.cast_mul]
  refine (le_div_iff₀ (mul_pos hN hN)).2 ((inv_mul_le_iff₀ hq).2 ?_)
  linarith [sq (Fintype.card V : ℝ)]

/-- The number of colorings with two prescribed colors at two distinct vertices. -/
private theorem sum_ite_apply_eq_and {u v : V} (huv : u ≠ v) (a : Λ) :
    ∑ s : V → Λ, (if s u = a ∧ s v = a then (1 : ℝ) else 0) =
      (Fintype.card Λ : ℝ) ^ (Fintype.card V - 2) := by
  set f : V → Λ → ℝ := fun w t => if w = u ∨ w = v then (if t = a then 1 else 0) else 1 with hf
  have hprod (s : V → Λ) : ∏ w, f w (s w) = if s u = a ∧ s v = a then (1 : ℝ) else 0 := by
    rw [← prod_subset (subset_univ {u, v}) fun w _ hw => by
      rw [mem_insert, mem_singleton] at hw
      simp [hf, hw], prod_pair huv]
    by_cases hu : s u = a <;> by_cases hv : s v = a <;> simp [hf, hu, hv]
  have hsum (w : V) : ∑ t, f w t = if w = u ∨ w = v then 1 else (Fintype.card Λ : ℝ) := by
    by_cases hw : w = u ∨ w = v <;> simp [hf, hw]
  simp only [← hprod]
  have hcard : #({w | ¬(w = u ∨ w = v)} : Finset V) = Fintype.card V - 2 := by
    rw [show ({w | ¬(w = u ∨ w = v)} : Finset V) = {u, v}ᶜ by ext; simp, card_compl,
      card_pair huv]
  rw [← Fintype.prod_sum, prod_congr rfl fun w _ => hsum w, prod_ite, prod_const_one]
  simp only [one_mul, prod_const, hcard]

/-- The number of colorings giving two distinct vertices the same color is `q ^ (N - 1)`. -/
private theorem sum_ite_apply_eq_mul_card {u v : V} (huv : u ≠ v) :
    (∑ s : V → Λ, if s u = s v then (1 : ℝ) else 0) * Fintype.card Λ =
      (Fintype.card Λ : ℝ) ^ Fintype.card V := by
  have hpin := sum_ite_apply_eq_and (Λ := Λ) huv
  have h (s : V → Λ) : (if s u = s v then (1 : ℝ) else 0) =
      ∑ a, if s u = a ∧ s v = a then (1 : ℝ) else 0 := by
    simp [ite_and, eq_comm]
  have h2 : 2 ≤ Fintype.card V := by
    simpa [card_pair huv] using card_le_univ {u, v}
  simp only [h]
  rw [sum_comm, sum_congr rfl fun a _ => hpin a]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  calc _ = (Fintype.card Λ : ℝ) ^ 2 * (Fintype.card Λ : ℝ) ^ (Fintype.card V - 2) := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_cancel' h2]

/-- The average over the colorings of the fraction of monochromatic ordered pairs. -/
private theorem sum_expect_ite [Nonempty V] [Nonempty Λ] :
    ∑ s : V → Λ, (𝔼 e : V × V, if s e.1 = s e.2 then (1 : ℝ) else 0) =
      (Fintype.card Λ : ℝ) ^ Fintype.card V *
        ((Fintype.card Λ : ℝ)⁻¹ + (1 - (Fintype.card Λ : ℝ)⁻¹) / Fintype.card V) := by
  have hq : (0 : ℝ) < Fintype.card Λ := by exact_mod_cast Fintype.card_pos
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  set Q : ℝ := (Fintype.card Λ : ℝ) ^ Fintype.card V with hQ
  have hpair (u v : V) : ∑ s : V → Λ, (if s u = s v then (1 : ℝ) else 0) =
      Q / Fintype.card Λ + if u = v then Q - Q / Fintype.card Λ else 0 := by
    rcases eq_or_ne u v with rfl | h
    · simp [hQ]
    · rw [ite_eq_right_iff.2 fun h' => absurd h' h, add_zero, eq_div_iff hq.ne']
      exact sum_ite_apply_eq_mul_card h
  simp only [Fintype.expect_eq_sum_div_card]
  rw [← sum_div, sum_comm, Fintype.sum_prod_type]
  simp only [hpair, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
    nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
  field_simp

/-- Jensen's inequality for `x ↦ x ^ M`: the sum of the `M`-th powers of nonnegative numbers is at
least their number times the `M`-th power of their mean. -/
private theorem card_mul_le_sum_pow_of_le_mean {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) {μ : ℝ} (hμ : (∑ i, f i) / Fintype.card ι = μ) (M : ℕ) :
    (Fintype.card ι : ℝ) * μ ^ M ≤ ∑ i, f i ^ M := by
  have hQ : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hJ := (convexOn_pow M).map_sum_le (t := (univ : Finset ι))
    (w := fun _ => (Fintype.card ι : ℝ)⁻¹) (p := f) (fun _ _ => by positivity) (by simp)
    fun i _ => hf i
  simp only [smul_eq_mul, ← mul_sum] at hJ
  rw [le_inv_mul_iff₀ hQ, ← div_eq_inv_mul, hμ] at hJ
  exact hJ

/-- **The annealed partition function** of the antiferromagnetic Potts model with `M = |κ|`
independent uniform edges:
`q ^ N (1 - θ (1/q + (1 - 1/q)/N)) ^ M ≤ 𝔼 Z ≤ q ^ N (1 - θ/q) ^ M`. -/
theorem annealed_partition_mem_Icc [Nonempty V] [Nonempty Λ] (κ : Type*) [Fintype κ]
    [DecidableEq κ] {β : ℝ} (hβ : 0 ≤ β) :
    𝔼 f : κ → V × V, ∑ s : V → Λ,
        ∏ k, exp (-(β * if s (f k).1 = s (f k).2 then 1 else 0)) ∈
      Set.Icc
        ((Fintype.card Λ : ℝ) ^ Fintype.card V *
          (1 - (1 - exp (-β)) * ((Fintype.card Λ : ℝ)⁻¹ +
            (1 - (Fintype.card Λ : ℝ)⁻¹) / Fintype.card V)) ^ Fintype.card κ)
        ((Fintype.card Λ : ℝ) ^ Fintype.card V *
          (1 - (1 - exp (-β)) / Fintype.card Λ) ^ Fintype.card κ) := by
  set θ := 1 - exp (-β) with hθ
  have hθ0 : 0 ≤ θ := sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 hβ))
  have hθ1 : θ ≤ 1 := sub_le_self _ (exp_pos _).le
  set S : (V → Λ) → ℝ := fun s => 𝔼 e : V × V, if s e.1 = s e.2 then 1 else 0 with hS
  have hedge (s : V → Λ) :
      (𝔼 e : V × V, exp (-(β * if s e.1 = s e.2 then 1 else 0))) = 1 - θ * S s := by
    have h (e : V × V) : exp (-(β * if s e.1 = s e.2 then 1 else 0)) =
        1 - θ * if s e.1 = s e.2 then 1 else 0 := by
      split_ifs <;> simp [hθ]
    simp only [h, hS, expect_sub_distrib, ← mul_expect, Fintype.expect_const]
  have hS1 (s : V → Λ) : S s ≤ 1 :=
    expect_le univ_nonempty fun e _ => by split_ifs <;> norm_num
  have h0 (s : V → Λ) : 0 ≤ 1 - θ * S s := by
    have hS0 : 0 ≤ S s := expect_nonneg fun e _ => by positivity
    linarith only [mul_nonneg (sub_nonneg.2 hθ1) hS0, hS1 s]
  rw [expect_sum_prod_eq κ (fun a b => exp (-(β * if a = b then 1 else 0)))]
  simp only [hedge]
  have hcard : ((univ : Finset (V → Λ)).card : ℝ) =
      (Fintype.card Λ : ℝ) ^ Fintype.card V := by
    rw [card_univ, Fintype.card_fun, Nat.cast_pow]
  have hQ : (0 : ℝ) < (Fintype.card Λ : ℝ) ^ Fintype.card V := by
    have : (0 : ℝ) < Fintype.card Λ := by exact_mod_cast Fintype.card_pos
    positivity
  constructor
  · have hmean : (∑ s : V → Λ, (1 - θ * S s)) / Fintype.card (V → Λ) =
        1 - θ * ((Fintype.card Λ : ℝ)⁻¹ + (1 - (Fintype.card Λ : ℝ)⁻¹) / Fintype.card V) := by
      rw [sum_sub_distrib, sum_const, ← mul_sum, sum_expect_ite]
      simp only [nsmul_eq_mul, card_univ, Fintype.card_fun, Nat.cast_pow]
      field_simp
    have hJ := card_mul_le_sum_pow_of_le_mean h0 hmean (Fintype.card κ)
    rwa [Fintype.card_fun, Nat.cast_pow] at hJ
  · rw [← hcard, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun s _ => pow_le_pow_left₀ (h0 s) ?_ _
    exact sub_le_sub_left (by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_card_le_expect_ite s) hθ0) _

/-- A partition function squeezed between `q ^ N x_N ^ M_N` and `q ^ N y_N ^ M_N`, with
`x_N, y_N → b > 0` and `M_N / N → c / 2`, has free entropy `log q + (c / 2) log b`. -/
private theorem tendsto_log_div_of_mem_Icc_pow {q b c : ℝ} (hq : 0 < q) (hb : 0 < b) {M : ℕ → ℕ}
    (hM : Tendsto (fun N => (M N : ℝ) / N) atTop (𝓝 (c / 2))) {x y Z : ℕ → ℝ}
    (hx : Tendsto x atTop (𝓝 b)) (hy : Tendsto y atTop (𝓝 b))
    (h : ∀ᶠ N in atTop, Z N ∈ Set.Icc (q ^ N * x N ^ M N) (q ^ N * y N ^ M N)) :
    Tendsto (fun N : ℕ => log (Z N) / N) atTop (𝓝 (log q + c / 2 * log b)) := by
  have hlim (z : ℕ → ℝ) (hz : Tendsto z atTop (𝓝 b)) :
      Tendsto (fun N => log q + (M N : ℝ) / N * log (z N)) atTop (𝓝 (log q + c / 2 * log b)) :=
    (hM.mul (hz.log hb.ne')).const_add _
  have hval (N : ℕ) (hN : 1 ≤ N) (z : ℝ) (hz : 0 < z) :
      log (q ^ N * z ^ M N) / N = log q + (M N : ℝ) / N * log z := by
    have hN' : (N : ℝ) ≠ 0 := by positivity
    rw [log_mul (pow_ne_zero _ hq.ne') (pow_ne_zero _ hz.ne'), log_pow, log_pow]
    field_simp
  have hev : ∀ᶠ N in atTop, 1 ≤ N ∧ 0 < x N ∧ 0 < y N :=
    (eventually_ge_atTop 1).and ((hx.eventually_const_lt hb).and (hy.eventually_const_lt hb))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim x hx) (hlim y hy) ?_ ?_ <;>
  · filter_upwards [h, hev] with N hN ⟨h1, hxN, hyN⟩
    have hlow : 0 < q ^ N * x N ^ M N := mul_pos (pow_pos hq _) (pow_pos hxN _)
    first
    | rw [← hval N h1 _ hxN]
      gcongr
      exact hN.1
    | rw [← hval N h1 _ hyN]
      gcongr
      · exact hlow.trans_le hN.1
      · exact hN.2

/-- **The annealed free entropy** (Section 6.6): with `N → ∞` vertices and `M ∼ c N / 2` uniform
edges, `(1/N) log 𝔼 Z → log q + (c/2) log (1 - θ/q)`. -/
theorem tendsto_log_annealed_partition_div [Nonempty Λ] {β c : ℝ} (hβ : 0 ≤ β) (M : ℕ → ℕ)
    (hM : Tendsto (fun N => (M N : ℝ) / N) atTop (𝓝 (c / 2))) :
    Tendsto (fun N : ℕ => log (𝔼 f : Fin (M N) → Fin N × Fin N, ∑ s : Fin N → Λ,
        ∏ k, exp (-(β * if s (f k).1 = s (f k).2 then 1 else 0))) / N) atTop
      (𝓝 (log (Fintype.card Λ : ℝ) + c / 2 * log (1 - (1 - exp (-β)) / Fintype.card Λ))) := by
  set q : ℝ := (Fintype.card Λ : ℝ) with hq
  set θ := 1 - exp (-β) with hθ
  have hq1 : 1 ≤ q := by
    rw [hq]
    exact_mod_cast Fintype.card_pos (α := Λ)
  have hθ0 : 0 ≤ θ := sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 hβ))
  have hθ1 : θ < 1 := sub_lt_self _ (exp_pos _)
  have hblim : Tendsto (fun N : ℕ => 1 - θ * (q⁻¹ + (1 - q⁻¹) / N)) atTop (𝓝 (1 - θ / q)) := by
    have h := ((tendsto_const_div_atTop_nhds_zero_nat (1 - q⁻¹)).const_add q⁻¹).const_mul θ
    simpa [div_eq_mul_inv] using h.const_sub 1
  refine tendsto_log_div_of_mem_Icc_pow (one_pos.trans_le hq1)
    (sub_pos.2 ((div_le_self hθ0 hq1).trans_lt hθ1)) hM hblim tendsto_const_nhds ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.1 hN
  have h := annealed_partition_mem_Icc (V := Fin N) (Λ := Λ) (Fin (M N)) hβ
  simpa only [Fintype.card_fin, ← hq, ← hθ] using h

/-! ### A fixed number of distinct edges: the ensemble `G(N, M)` -/

omit [Fintype Λ] in
/-- Twice the number of monochromatic edges of the complete graph, plus the number of vertices, is
the number of monochromatic ordered pairs. -/
private theorem two_mul_card_filter_isDiag_add (s : V → Λ) :
    2 * ((((⊤ : SimpleGraph V).edgeFinset.filter fun e => (e.map s).IsDiag).card : ℕ) : ℝ) +
        Fintype.card V = ∑ e : V × V, if s e.1 = s e.2 then (1 : ℝ) else 0 := by
  set H : SimpleGraph V :=
    { Adj := fun u v => u ≠ v ∧ s u = s v
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ } with hH
  have hE : ((⊤ : SimpleGraph V).edgeFinset.filter fun e => (e.map s).IsDiag) = H.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v => simp [hH]
  have hdeg (u : V) : (H.degree u : ℝ) + 1 = ∑ v, if s u = s v then (1 : ℝ) else 0 := by
    have hN : H.neighborFinset u = ({v | s u = s v} : Finset V).erase u := by
      ext v
      simp [hH, eq_comm]
    rw [← H.card_neighborFinset_eq_degree, hN, sum_boole]
    exact_mod_cast card_erase_add_one (s := ({v | s u = s v} : Finset V)) (a := u) (by simp)
  rw [hE, Fintype.sum_prod_type]
  simp only [← hdeg, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact_mod_cast congrArg (fun k : ℕ => (k : ℝ) + Fintype.card V)
    H.sum_degrees_eq_twice_card_edges.symm

omit [Fintype Λ] in
/-- The total weight of the edges of the complete graph under the coloring `s`. -/
private theorem sum_edgeFinset_weight [Nonempty V] (θ : ℝ) (s : V → Λ) :
    ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset, (1 - θ * if (e.map s).IsDiag then 1 else 0) =
      (Fintype.card V).choose 2 - θ * (((Fintype.card V : ℝ) ^ 2 *
        (𝔼 e : V × V, if s e.1 = s e.2 then (1 : ℝ) else 0) - Fintype.card V) / 2) := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h := two_mul_card_filter_isDiag_add s
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.expect_eq_sum_div_card,
    Fintype.card_prod, Nat.cast_mul]
  rw [← h, sum_boole]
  congr 2
  field_simp
  ring

/-- The total edge weight summed over the colorings: each edge is monochromatic with probability
`1/q`. -/
private theorem sum_sum_edgeFinset_weight [Nonempty V] [Nonempty Λ] (θ : ℝ) :
    ∑ s : V → Λ, ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset,
        (1 - θ * if (e.map s).IsDiag then 1 else 0) =
      (Fintype.card Λ : ℝ) ^ Fintype.card V *
        ((Fintype.card V).choose 2 * (1 - θ / Fintype.card Λ)) := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hq : (Fintype.card Λ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [sum_edgeFinset_weight]
  simp only [sum_sub_distrib, sum_const, ← mul_sum, ← sum_div, sum_expect_ite, card_univ,
    Fintype.card_fun, nsmul_eq_mul, Nat.cast_pow, Nat.cast_choose_two]
  field_simp
  ring

/-- **The annealed partition function of `G(N, M)`:** the `M` edges are a uniform `M`-subset of the
edges of the complete graph. With `n = N (N - 1) / 2` and `M ≤ exp (-β) n`, `M < n`,
`q ^ N (1 - θ/q - M/n) ^ M ≤ 𝔼 Z ≤ q ^ N ((n - θ (N²/q - N) / 2) / (n - M)) ^ M`. -/
theorem annealed_fixedEdges_mem_Icc [Nonempty V] [Nonempty Λ] {β : ℝ} (hβ : 0 ≤ β) {M : ℕ}
    (hM : M < (Fintype.card V).choose 2)
    (hMβ : (M : ℝ) ≤ exp (-β) * (Fintype.card V).choose 2) :
    𝔼 S ∈ (⊤ : SimpleGraph V).edgeFinset.powersetCard M, ∑ s : V → Λ,
        ∏ e ∈ S, exp (-(β * if (e.map s).IsDiag then 1 else 0)) ∈
      Set.Icc
        ((Fintype.card Λ : ℝ) ^ Fintype.card V *
          (1 - (1 - exp (-β)) / Fintype.card Λ - M / (Fintype.card V).choose 2) ^ M)
        ((Fintype.card Λ : ℝ) ^ Fintype.card V *
          ((((Fintype.card V).choose 2 : ℝ) - (1 - exp (-β)) *
              (((Fintype.card V : ℝ) ^ 2 / Fintype.card Λ - Fintype.card V) / 2)) /
            ((Fintype.card V).choose 2 - M)) ^ M) := by
  set θ := 1 - exp (-β) with hθ
  set n := (Fintype.card V).choose 2 with hn
  set E := (⊤ : SimpleGraph V).edgeFinset with hE
  have hEn : #E = n := by rw [hE, hn, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  have hθ0 : 0 ≤ θ := sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 hβ))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le M).trans_lt hM
  have hQ : ((univ : Finset (V → Λ)).card : ℝ) = (Fintype.card Λ : ℝ) ^ Fintype.card V := by
    rw [card_univ, Fintype.card_fun, Nat.cast_pow]
  have hweight (s : V → Λ) (e : Sym2 V) : exp (-(β * if (e.map s).IsDiag then 1 else 0)) =
      1 - θ * if (e.map s).IsDiag then 1 else 0 := by
    split_ifs <;> simp [hθ]
  set A : (V → Λ) → ℝ := fun s => ∑ e ∈ E, (1 - θ * if (e.map s).IsDiag then 1 else 0) with hA
  have hAlow (s : V → Λ) : exp (-β) * n ≤ A s := by
    rw [← hEn, mul_comm, ← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun e _ => ?_
    rw [← hweight s e, exp_le_exp, neg_le_neg_iff]
    split_ifs <;> simp [hβ]
  have hbounds (s : V → Λ) := expect_powersetCard_prod_mem_Icc (E := E)
    (a := fun e => 1 - θ * if (e.map s).IsDiag then 1 else 0)
    (fun e _ => hweight s e ▸ (exp_pos _).le) (b := 1)
    (fun e _ => sub_le_self _ (mul_nonneg hθ0 (by positivity))) zero_le_one (m := M)
    (hEn ▸ hM) (by rw [mul_one]; exact hMβ.trans (hAlow s))
  simp only [hweight]
  rw [expect_sum_comm]
  simp only [hEn, mul_one] at hbounds
  constructor
  · have hmean : ∑ s : V → Λ, A s =
        (Fintype.card Λ : ℝ) ^ Fintype.card V * (n * (1 - θ / Fintype.card Λ)) :=
      sum_sum_edgeFinset_weight θ
    have hbase : (∑ s : V → Λ, (A s - M) / n) / Fintype.card (V → Λ) =
        1 - θ / Fintype.card Λ - M / n := by
      have hQ0 : (Fintype.card Λ : ℝ) ^ Fintype.card V ≠ 0 :=
        pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)
      rw [← sum_div, sum_sub_distrib, sum_const, hmean]
      simp only [nsmul_eq_mul, hQ, Fintype.card_fun, Nat.cast_pow]
      field_simp
    have hJ := card_mul_le_sum_pow_of_le_mean
      (fun s => div_nonneg (sub_nonneg.2 (hMβ.trans (hAlow s))) hn0.le) hbase M
    rw [Fintype.card_fun, Nat.cast_pow] at hJ
    exact hJ.trans (sum_le_sum fun s _ => (hbounds s).1)
  · rw [← hQ, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun s _ => (hbounds s).2.trans ?_
    have hnM : (0 : ℝ) < n - M := sub_pos.2 (by exact_mod_cast hM)
    have hA0 : 0 ≤ A s := (mul_nonneg (exp_pos _).le hn0.le).trans (hAlow s)
    refine pow_le_pow_left₀ (div_nonneg hA0 hnM.le) (div_le_div_of_nonneg_right ?_ hnM.le) M
    simp only [hA, hE, sum_edgeFinset_weight, ← hn]
    refine sub_le_sub_left (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (sub_le_sub_right ?_ _) zero_le_two) hθ0) _
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_card_le_expect_ite s) (by positivity)

/-- The guaranteed fraction of monochromatic edges, `(N²/q - N) / (2 n)`, tends to `1/q`. -/
private theorem tendsto_monochromatic_bound {q : ℝ} :
    Tendsto (fun N : ℕ => (((N : ℝ) ^ 2 / q - N) / 2) / N.choose 2) atTop (𝓝 q⁻¹) := by
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := (tendsto_const_nhds (x := q⁻¹ - 1)).div_atTop h1 |>.const_add q⁻¹
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  rw [Nat.cast_choose_two]
  field_simp
  ring

/-- **The annealed free entropy of `G(N, M)`** (Section 6.6): with `M ∼ c N / 2` distinct edges,
`(1/N) log 𝔼 Z → log q + (c/2) log (1 - θ/q)`, as for independent uniform pairs. -/
theorem tendsto_log_annealed_fixedEdges_div [Nonempty Λ] {β c : ℝ} (hβ : 0 ≤ β) (M : ℕ → ℕ)
    (hM : Tendsto (fun N => (M N : ℝ) / N) atTop (𝓝 (c / 2))) :
    Tendsto (fun N : ℕ => log (𝔼 S ∈ (⊤ : SimpleGraph (Fin N)).edgeFinset.powersetCard (M N),
        ∑ s : Fin N → Λ, ∏ e ∈ S, exp (-(β * if (e.map s).IsDiag then 1 else 0))) / N) atTop
      (𝓝 (log (Fintype.card Λ : ℝ) + c / 2 * log (1 - (1 - exp (-β)) / Fintype.card Λ))) := by
  set q : ℝ := (Fintype.card Λ : ℝ) with hq
  set θ := 1 - exp (-β) with hθ
  have hq1 : 1 ≤ q := by
    rw [hq]
    exact_mod_cast Fintype.card_pos (α := Λ)
  have hθ0 : 0 ≤ θ := sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 hβ))
  have hθ1 : θ < 1 := sub_lt_self _ (exp_pos _)
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hMn : Tendsto (fun N : ℕ => (M N : ℝ) / N.choose 2) atTop (𝓝 0) := by
    have h := (hM.const_mul 2).div_atTop h1
    refine h.congr fun N => ?_
    rw [Nat.cast_choose_two]
    field_simp
  have hmono := tendsto_monochromatic_bound (q := q)
  have hx : Tendsto (fun N : ℕ => 1 - θ / q - (M N : ℝ) / N.choose 2) atTop (𝓝 (1 - θ / q)) := by
    simpa using (tendsto_const_nhds (x := 1 - θ / q)).sub hMn
  have hy : Tendsto (fun N : ℕ => (1 - θ * ((((N : ℝ) ^ 2 / q - N) / 2) / N.choose 2)) /
      (1 - (M N : ℝ) / N.choose 2)) atTop (𝓝 (1 - θ / q)) := by
    have h := ((hmono.const_mul θ).const_sub 1).div (hMn.const_sub 1)
      (by rw [sub_zero]; exact one_ne_zero)
    rw [sub_zero, div_one, ← div_eq_mul_inv] at h
    exact h
  refine tendsto_log_div_of_mem_Icc_pow (one_pos.trans_le hq1)
    (sub_pos.2 ((div_le_self hθ0 hq1).trans_lt hθ1)) hM hx hy ?_
  filter_upwards [eventually_ge_atTop 2,
    hMn.eventually_lt_const (lt_min one_pos (exp_pos (-β)))] with N hN hsmall
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.1 (by omega)
  have hn0 : (0 : ℝ) < N.choose 2 := by exact_mod_cast Nat.choose_pos hN
  have hlt : M N < N.choose 2 := by
    have h := (div_lt_one hn0).1 (hsmall.trans_le (min_le_left _ _))
    exact_mod_cast h
  have h := annealed_fixedEdges_mem_Icc (V := Fin N) (Λ := Λ) hβ (M := M N)
    (by rwa [Fintype.card_fin])
    (by
      rw [Fintype.card_fin]
      exact ((div_lt_iff₀ hn0).1 (hsmall.trans_le (min_le_right _ _))).le)
  rw [Fintype.card_fin, ← hq, ← hθ] at h
  have hnM : (N.choose 2 : ℝ) - M N ≠ 0 := (sub_pos.2 (by exact_mod_cast hlt)).ne'
  have hrw : (1 - θ * ((((N : ℝ) ^ 2 / q - N) / 2) / N.choose 2)) /
      (1 - (M N : ℝ) / N.choose 2) =
      ((N.choose 2 : ℝ) - θ * (((N : ℝ) ^ 2 / q - N) / 2)) / (N.choose 2 - M N) := by
    field_simp
  rwa [hrw]

end Potts

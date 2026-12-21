/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.BallCard
public import LeanMachineLearning.ForMathlib.Probability.Combinatorics.ConfigurationModelGraph
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingRecursionBounds
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.RegularBethe

/-!
# The free entropy of the ferromagnet on random regular graphs

For the ferromagnetic Ising model with field `B > 0` and coupling `J > 0` on the graph of a uniform
pairing of a `d`-regular configuration model with `n → ∞` vertices, `E[log Z] / n` converges to the
Bethe free entropy of the uniform belief propagation messages (the replica symmetric formula of
Krzakala–Zdeborová, on the random regular graphs of Exercise 4.2).

## Main results

* `SimpleGraph.hasDerivAt_log_sum_exp_isingEnergy_const`: the derivative of `log Z` in a uniform
  field is the sum of the magnetizations;
* `SimpleGraph.log_sum_exp_isingEnergy_const_mem_Icc`: the all-up configuration and independent
  spins bound `log Z`;
* `SimpleGraph.abs_log_sum_exp_isingEnergy_const_sub_le` and
  `SimpleGraph.abs_sum_integral_tilted_isingEnergy_sub_le`: on a graph with degrees at most `d`,
  the distance of `log Z` and of the total magnetization from their `d`-regular tree values;
* `Finpartition.Pairing.tendsto_sum_card_degree_graph_lt_div`: the graph of a uniform pairing of a
  `d`-regular configuration model has `o(n)` vertices of degree less than `d`;
* `Finpartition.Pairing.tendsto_sum_integral_tilted_graph_div`: the limit of the magnetization;
* `Finpartition.Pairing.tendsto_sum_log_partition_graph_div`: the limit of the free entropy.
-/

@[expose] public section

open Finset Filter MeasureTheory Real
open scoped Topology

namespace SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- **The derivative of `log Z` in a uniform field** is the sum of the magnetizations. -/
theorem hasDerivAt_log_sum_exp_isingEnergy_const [DecidableEq V] [Fintype G.edgeSet]
    (J : Sym2 V → ℝ) (B : ℝ) :
    HasDerivAt (fun b => log (∑ x, exp (G.isingEnergy (fun _ => b) J x)))
      (∑ v, ∫ x, ((x v : ℤˣ) : ℝ) ∂Measure.count.tilted (G.isingEnergy (fun _ => B) J)) B := by
  classical
  have h (x : V → ℤˣ) : HasDerivAt (fun b => G.isingEnergy (fun _ => b) J x)
      (∑ v, ((x v : ℤˣ) : ℝ)) B := by
    simp only [isingEnergy_apply]
    simp only [← mul_sum]
    simpa using ((hasDerivAt_id B).mul_const (∑ v, ((x v : ℤˣ) : ℝ))).add_const
      (∑ e ∈ G.edgeFinset, J e * (e.map fun v => ((x v : ℤˣ) : ℝ)).mul)
  refine (hasDerivAt_log_sum_exp_path h).congr_deriv ?_
  exact integral_finsetSum _ fun _ _ => .of_finite

/-- **Bounds on `log Z`** for a uniform field and a uniform ferromagnetic coupling: the all-up
configuration below, independent spins above. -/
theorem log_sum_exp_isingEnergy_const_mem_Icc [DecidableEq V] [Fintype G.edgeSet]
    {B J : ℝ} (hJ : 0 ≤ J) :
    log (∑ x, exp (G.isingEnergy (fun _ => B) (fun _ => J) x)) ∈
      Set.Icc (B * Fintype.card V + J * #G.edgeFinset)
        (Fintype.card V * log (2 * cosh B) + J * #G.edgeFinset) := by
  classical
  have hpos : 0 < ∑ x, exp (G.isingEnergy (fun _ => B) (fun _ => J) x) :=
    sum_pos (fun _ _ => exp_pos _) univ_nonempty
  constructor
  · rw [le_log_iff_exp_le hpos]
    refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => (exp_pos _).le)
      (mem_univ fun _ : V => (1 : ℤˣ)))
    have hedge (e : Sym2 V) : (e.map fun _ : V => (1 : ℝ)).mul = 1 := by
      induction e using Sym2.ind with
      | _ a b => simp
    simp [isingEnergy_apply, hedge, mul_comm]
  · have hle (x : V → ℤˣ) : exp (G.isingEnergy (fun _ => B) (fun _ => J) x) ≤
        (∏ v, exp (B * ((x v : ℤˣ) : ℝ))) * exp (J * #G.edgeFinset) := by
      rw [← exp_sum, ← exp_add, exp_le_exp, isingEnergy_apply]
      refine add_le_add le_rfl ?_
      rw [mul_comm, ← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun e _ => mul_le_of_le_one_right hJ ?_
      induction e using Sym2.ind with
      | _ a b =>
        rw [Sym2.map_mk, Sym2.mul_mk]
        rcases Int.units_eq_one_or (x a) with ha | ha <;>
          rcases Int.units_eq_one_or (x b) with hb | hb <;> simp [ha, hb]
    have hsum : ∑ x : V → ℤˣ, ∏ v, exp (B * ((x v : ℤˣ) : ℝ)) =
        (2 * cosh B) ^ Fintype.card V := by
      rw [← Fintype.prod_sum fun (_ : V) (s : ℤˣ) => exp (B * ((s : ℤ) : ℝ)), prod_const,
        card_univ]
      congr 1
      rw [show (univ : Finset ℤˣ) = {1, -1} from rfl, sum_pair (by decide), cosh_eq]
      simp
      ring
    refine (log_le_log hpos ((sum_le_sum fun x _ => hle x).trans_eq
      (by rw [← sum_mul, hsum]))).trans_eq ?_
    rw [log_mul (pow_ne_zero _ (by positivity)) (exp_pos _).ne', log_pow, log_exp]

/-- **`log Z` of a graph with degrees at most `d`** differs from `(B + J d / 2) |V|`, the value of
a `d`-regular graph at large field, by the field error `log (1 + e^{-2B})` per vertex and `J d / 2`
per vertex of degree less than `d`. -/
theorem abs_log_sum_exp_isingEnergy_const_sub_le [DecidableEq V] [DecidableRel G.Adj]
    {B J : ℝ} (hJ : 0 ≤ J) {d : ℕ} (hd : ∀ v, G.degree v ≤ d) :
    |log (∑ x, exp (G.isingEnergy (fun _ => B) (fun _ => J) x)) -
        (B + J * d / 2) * Fintype.card V| ≤
      Fintype.card V * log (1 + exp (-(2 * B))) + J * d / 2 * #{v | G.degree v < d} := by
  have hlog : log (2 * cosh B) = B + log (1 + exp (-(2 * B))) := by
    have h : 2 * cosh B = exp B * (1 + exp (-(2 * B))) := by
      rw [cosh_eq, mul_add, mul_one, ← exp_add, show B + -(2 * B) = -B by ring]
      ring
    rw [h, log_mul (exp_pos _).ne' (by positivity), log_exp]
  have hmem := G.log_sum_exp_isingEnergy_const_mem_Icc (B := B) hJ
  rw [hlog] at hmem
  have h1 : 2 * #G.edgeFinset ≤ Fintype.card V * d := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    exact (sum_le_card_nsmul _ _ _ fun v _ => hd v).trans_eq (by rw [card_univ, smul_eq_mul])
  have h2 : Fintype.card V * d ≤ 2 * #G.edgeFinset + d * #{v | G.degree v < d} := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    have h (v : V) : d ≤ G.degree v + if G.degree v < d then d else 0 := by
      split_ifs <;> omega
    refine le_trans (le_of_eq (by rw [sum_const, card_univ, smul_eq_mul]))
      ((sum_le_sum fun v _ => h v).trans_eq ?_)
    rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_comm d]
  have h1' : (2 : ℝ) * #G.edgeFinset ≤ Fintype.card V * d := by exact_mod_cast h1
  have h2' : (Fintype.card V : ℝ) * d ≤ 2 * #G.edgeFinset + d * #{v | G.degree v < d} := by
    exact_mod_cast h2
  have hL : 0 ≤ (Fintype.card V : ℝ) * log (1 + exp (-(2 * B))) :=
    mul_nonneg (Nat.cast_nonneg _) (log_nonneg (le_add_of_nonneg_right (exp_pos _).le))
  have h1J := mul_le_mul_of_nonneg_left h1' hJ
  have h2J := mul_le_mul_of_nonneg_left h2' hJ
  have hbad : 0 ≤ J * d / 2 * #{v | G.degree v < d} := by positivity
  rw [abs_le]
  constructor <;> nlinarith [hmem.1, hmem.2]

/-- **The total magnetization of a graph with degrees at most `d`** is close to that of the
`d`-regular tree.  Let `u ∈ [0, J]` solve the cavity equation
`u = artanh (tanh J tanh (B + (d - 1) u))`.  A vertex whose ball of radius `k + 1` is a tree with
all degrees `d` within distance `k` has a magnetization between those of the tree recursions
started at `0` and `J`; the other vertices are counted by the balls which are not trees and by the
balls around the vertices of degree less than `d`. -/
theorem abs_sum_integral_tilted_isingEnergy_sub_le [Fintype G.edgeSet] [DecidableRel G.Adj]
    {B J u : ℝ} (hB : 0 ≤ B) (hJ : 0 ≤ J) {d : ℕ} (hd1 : 1 ≤ d) (hd : ∀ v, G.degree v ≤ d)
    (hu : u ∈ Set.Icc 0 J)
    (hfix : artanh (tanh J * tanh (B + ((d : ℝ) - 1) * u)) = u) (k : ℕ) :
    |∑ v, ∫ x, ((x v : ℤˣ) : ℝ) ∂Measure.count.tilted (G.isingEnergy (fun _ => B) fun _ => J) -
        Fintype.card V * tanh (B + d * u)| ≤
      Fintype.card V *
          (tanh (B + d * (fun y => artanh (tanh J * tanh (B + ((d : ℝ) - 1) * y)))^[k] J) -
            tanh (B + d * (fun y => artanh (tanh J * tanh (B + ((d : ℝ) - 1) * y)))^[k] 0)) +
        2 * {v | ¬(G.induce {w | G.edist v w ≤ ((k + 1 : ℕ) : ℕ∞)}).IsTree}.ncard +
        2 * (∑ i ∈ range (k + 1), d ^ i : ℕ) * #{v | G.degree v < d} := by
  classical
  set T : ℝ → ℝ := fun y => artanh (tanh J * tanh (B + ((d : ℝ) - 1) * y)) with hT
  set m : V → ℝ := fun v =>
    ∫ x, ((x v : ℤˣ) : ℝ) ∂Measure.count.tilted (G.isingEnergy (fun _ => B) fun _ => J) with hm
  have ha : (0 : ℝ) ≤ (d : ℝ) - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hd1)
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd1, Nat.cast_one]
  have hTmono : Monotone T := (monotone_artanh_mul_tanh (tanh_nonneg hJ)
    (abs_lt.1 (abs_tanh_lt_one _)).2.le).comp ((monotone_id.const_mul ha).const_add B)
  have hfixk : T^[k] u = u := Function.iterate_fixed hfix k
  have hlow : T^[k] 0 ≤ u := (hTmono.iterate k hu.1).trans_eq hfixk
  have hhigh : u ≤ T^[k] J := hfixk.symm.le.trans (hTmono.iterate k hu.2)
  have htm {x y : ℝ} (h : x ≤ y) : tanh (B + d * x) ≤ tanh (B + d * y) :=
    monotone_tanh (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)))
  set gap : ℝ := tanh (B + d * T^[k] J) - tanh (B + d * T^[k] 0) with hgap
  have hgap0 : 0 ≤ gap := sub_nonneg.2 (htm (hlow.trans hhigh))
  have hm1 (v : V) : |m v| ≤ 1 := by
    have : IsProbabilityMeasure (Measure.count.tilted
        (G.isingEnergy (fun _ => B) fun _ => J)) := isProbabilityMeasure_tilted .of_finite
    have h := norm_integral_le_of_norm_le_const (C := 1)
      (μ := Measure.count.tilted (G.isingEnergy (fun _ => B) fun _ => J))
      (f := fun x => ((x v : ℤˣ) : ℝ)) (.of_forall fun x => by
        rcases Int.units_eq_one_or (x v) with h | h <;> simp [h])
    simpa using h
  set bad : Finset V := {v | G.degree v < d} with hbad
  set tree : V → Prop := fun v => (G.induce {w | G.edist v w ≤ ((k + 1 : ℕ) : ℕ∞)}).IsTree
    with htree
  have hv (v : V) : |m v - tanh (B + d * u)| ≤ gap + 2 * (if ¬tree v then 1 else 0) +
      2 * (if ∃ w ∈ bad, G.edist w v ≤ (k : ℕ∞) then 1 else 0) := by
    have htwo : |m v - tanh (B + d * u)| ≤ 2 := by
      refine (abs_sub _ _).trans ?_
      linarith [hm1 v, (abs_tanh_lt_one (B + d * u)).le]
    have hite (p : Prop) [Decidable p] : (0 : ℝ) ≤ if p then 1 else 0 := by
      split_ifs <;> norm_num
    by_cases htr : tree v
    swap
    · rw [ite_eq_left htr]
      linarith [hite (∃ w ∈ bad, G.edist w v ≤ (k : ℕ∞))]
    by_cases hw : ∃ w ∈ bad, G.edist w v ≤ (k : ℕ∞)
    · rw [ite_eq_left hw]
      linarith [hite (¬tree v)]
    rw [ite_eq_right (not_not_intro htr), ite_eq_right hw, mul_zero, add_zero, add_zero]
    have hdeg (w : V) (hw' : G.edist v w ≤ (k : ℕ∞)) : G.degree w = d := by
      refine le_antisymm (hd w) (not_lt.1 fun h => hw ⟨w, ?_, by rwa [edist_comm]⟩)
      exact mem_filter.2 ⟨mem_univ _, h⟩
    have hmem := G.integral_tilted_isingEnergy_mem_Icc_of_isRegular hB hJ k v htr hdeg
    rw [hcast] at hmem
    have h1 : tanh (B + d * T^[k] 0) ≤ m v := by convert hmem.1
    have h2 : m v ≤ tanh (B + d * T^[k] J) := by convert hmem.2
    have h3 := htm hlow
    have h4 := htm hhigh
    exact abs_sub_le_iff.2 ⟨by rw [hgap]; linarith, by rw [hgap]; linarith⟩
  have hball : #{v | ∃ w ∈ bad, G.edist w v ≤ (k : ℕ∞)} ≤ #bad * ∑ i ∈ range (k + 1), d ^ i :=
    G.card_filter_exists_edist_le_le hd _ k
  have hsub : ∑ v, m v - Fintype.card V * tanh (B + d * u) =
      ∑ v, (m v - tanh (B + d * u)) := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  have hncard : {v | ¬tree v}.ncard = #{v | ¬tree v} := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  change |∑ v, m v - _| ≤ Fintype.card V * gap + 2 * {v | ¬tree v}.ncard + _
  rw [hsub, hncard]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun v _ => hv v).trans ?_)
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
    ← mul_sum, sum_boole, sum_boole, mul_assoc (2 : ℝ)]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  rw [mul_comm]
  exact_mod_cast hball

end SimpleGraph

namespace Finpartition.Pairing

variable {I : Type*} {l : Filter I} {V H : I → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

/-- **The graph of a pairing is nearly regular**: for `d`-regular configuration models with
`n → ∞` vertices, the expected proportion of vertices of degree less than `d` in the graph of a
uniform pairing tends to `0`, since there are `O(1)` loops and double edges. -/
theorem tendsto_sum_card_degree_graph_lt_div (vert : ∀ i, H i → V i) {d : ℕ}
    (hd : ∀ i v, #{h | vert i h = v} = d) (hd1 : 1 ≤ d)
    (hn : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hH : ∀ᶠ i in l, Even (Fintype.card (H i))) :
    Tendsto (fun i => (∑ P : Pairing (univ : Finset (H i)),
          (#{v | (graph (vert i) P).degree v < d} : ℝ)) /
        (Fintype.card (Pairing (univ : Finset (H i))) * Fintype.card (V i))) l (𝓝 0) := by
  have h1 := tendsto_sum_card_loops_div_card (vert := vert) (n := fun i => Fintype.card (V i)) hd
    (fun _ => rfl) hn hd1 hH
  have h2 := tendsto_sum_card_parallel_div_card (vert := vert) (n := fun i => Fintype.card (V i)) hd
    (fun _ => rfl) hn hd1 hH
  have hinv : Tendsto (fun i => (Fintype.card (V i) : ℝ)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)
  have h3 := (h1.add (h2.const_mul 2)).mul hinv
  rw [mul_zero] at h3
  refine squeeze_zero (fun i => by positivity) (fun i => ?_) h3
  rw [← mul_div_assoc, ← add_div, ← div_eq_mul_inv, div_div, mul_sum, ← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun P _ => ?_) (by positivity)
  have h := card_filter_degree_graph_lt_le (vert i) P
  simp only [hd] at h
  exact_mod_cast h

omit [∀ i, DecidableEq (V i)] in
/-- Eventually there is a pairing and a vertex. -/
private theorem eventually_card_pos (hn : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hH : ∀ᶠ i in l, Even (Fintype.card (H i))) :
    ∀ᶠ i in l, (0 : ℝ) < Fintype.card (Pairing (univ : Finset (H i))) ∧
      (0 : ℝ) < Fintype.card (V i) := by
  filter_upwards [hH, hn.eventually_gt_atTop 0] with i hi hni
  exact ⟨Nat.cast_pos.2 (Nat.pos_of_ne_zero (card_ne_zero_of_even (by rwa [card_univ]))),
    Nat.cast_pos.2 hni⟩

/-- **The magnetization of the ferromagnet on random regular graphs**: for `d`-regular
configuration models, `d ≥ 1`, with `n → ∞` vertices, field `B > 0` and coupling `J > 0`, the
expected mean magnetization on the graph of a uniform pairing tends to `tanh (B + d u)`, where
`u ≥ 0` solves `u = artanh (tanh J tanh (B + (d - 1) u))`: the magnetization of the root of the
`d`-regular tree. -/
theorem tendsto_sum_integral_tilted_graph_div (vert : ∀ i, H i → V i) {d : ℕ}
    (hd : ∀ i v, #{h | vert i h = v} = d) (hd1 : 1 ≤ d)
    (hn : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hH : ∀ᶠ i in l, Even (Fintype.card (H i))) {J B u : ℝ} (hJ : 0 < J) (hB : 0 < B)
    (hu : 0 ≤ u) (hfix : artanh (tanh J * tanh (B + ((d : ℝ) - 1) * u)) = u) :
    Tendsto (fun i => (∑ P : Pairing (univ : Finset (H i)), ∑ v, ∫ x, ((x v : ℤˣ) : ℝ)
          ∂Measure.count.tilted ((graph (vert i) P).isingEnergy (fun _ => B) fun _ => J)) /
        (Fintype.card (Pairing (univ : Finset (H i))) * Fintype.card (V i)))
      l (𝓝 (tanh (B + d * u))) := by
  have ha : (0 : ℝ) ≤ (d : ℝ) - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hd1)
  obtain ⟨u', hu', -, -, hiter⟩ := exists_isFixedPt_regularCavity hJ hB ha
  obtain rfl : u = u' := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun k => (Function.iterate_fixed hfix k).symm) (hiter u hu)
  have huJ : u ∈ Set.Icc 0 J := ⟨hu, hu'.2⟩
  set T : ℝ → ℝ := fun y => artanh (tanh J * tanh (B + ((d : ℝ) - 1) * y)) with hT
  set gap : ℕ → ℝ := fun k => tanh (B + d * T^[k] J) - tanh (B + d * T^[k] 0) with hgap
  have hgap0 : Tendsto gap atTop (𝓝 0) := by
    have h (c : ℝ) (hc : 0 ≤ c) :
        Tendsto (fun k => tanh (B + d * T^[k] c)) atTop (𝓝 (tanh (B + d * u))) :=
      (continuous_tanh.tendsto _).comp (((hiter c hc).const_mul _).const_add _)
    have h' := (h J hJ.le).sub (h 0 le_rfl)
    rwa [sub_self] at h'
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨k, hk⟩ := (hgap0.eventually_lt_const (by positivity : (0 : ℝ) < ε / 4)).exists
  set S : ℕ := ∑ j ∈ range (k + 1), d ^ j with hS
  have hHn (i : I) : Fintype.card (V i) ≤ Fintype.card (H i) := by
    rw [card_eq_mul_of_regular (vert i) (hd i)]
    exact Nat.le_mul_of_pos_right _ hd1
  have htree := eventually_forall_ncard_not_isTree_ball_div_card_lt (l := l) vert
    (fun i v => (hd i v).le) (k + 1) (C := 1) (.of_forall fun i => by
      rw [one_mul, Nat.card_eq_fintype_card]
      exact_mod_cast hHn i) (tendsto_atTop_mono hHn hn) (by positivity : (0 : ℝ) < ε / 8)
  have hdef := (tendsto_sum_card_degree_graph_lt_div vert hd hd1 hn hH).const_mul (2 * (S : ℝ))
  rw [mul_zero] at hdef
  filter_upwards [eventually_card_pos hn hH, htree,
    hdef.eventually_lt_const (by positivity : (0 : ℝ) < ε / 4)] with i ⟨hN, hni⟩ htreei hdefi
  classical
  set N : ℕ := Fintype.card (Pairing (univ : Finset (H i))) with hNdef
  set n : ℕ := Fintype.card (V i) with hndef
  set bad : Pairing (univ : Finset (H i)) → ℝ := fun P =>
    #{v | (graph (vert i) P).degree v < d} with hbad
  set nt : Pairing (univ : Finset (H i)) → ℝ := fun P =>
    {v | ¬((graph (vert i) P).induce
      {w | (graph (vert i) P).edist v w ≤ ((k + 1 : ℕ) : ℕ∞)}).IsTree}.ncard with hnt
  set m : Pairing (univ : Finset (H i)) → ℝ := fun P => ∑ v, ∫ x, ((x v : ℤˣ) : ℝ)
    ∂Measure.count.tilted ((graph (vert i) P).isingEnergy (fun _ => B) fun _ => J) with hm
  have hP (P : Pairing (univ : Finset (H i))) :
      |m P - n * tanh (B + d * u)| ≤ n * gap k + 2 * nt P + 2 * S * bad P :=
    (graph (vert i) P).abs_sum_integral_tilted_isingEnergy_sub_le hB.le hJ.le hd1
      (fun v => (degree_graph_le (vert i) P v).trans_eq (hd i v)) huJ hfix k
  have htrees : ∑ P, nt P ≤ ε / 8 * (N * n) := by
    have hswap : ∑ P : Pairing (univ : Finset (H i)), {v | ¬((graph (vert i) P).induce
          {w | (graph (vert i) P).edist v w ≤ ((k + 1 : ℕ) : ℕ∞)}).IsTree}.ncard =
        ∑ v, {P : Pairing (univ : Finset (H i)) | ¬((graph (vert i) P).induce
          {w | (graph (vert i) P).edist v w ≤ ((k + 1 : ℕ) : ℕ∞)}).IsTree}.ncard := by
      simp only [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, card_filter]
      exact sum_comm
    simp only [hnt]
    rw [← Nat.cast_sum, hswap, Nat.cast_sum]
    refine (sum_le_card_nsmul _ _ (ε / 8 * N) fun v _ => ?_).trans_eq
      (by rw [card_univ, nsmul_eq_mul, ← hndef]; ring)
    exact ((div_lt_iff₀ hN).1 (htreei v)).le
  have hsum : |∑ P, m P - N * (n * tanh (B + d * u))| ≤
      N * (n * gap k) + 2 * ∑ P, nt P + 2 * S * ∑ P, bad P := by
    have h : ∑ P, m P - N * (n * tanh (B + d * u)) = ∑ P, (m P - n * tanh (B + d * u)) := by
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    rw [h]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun P _ => hP P).trans_eq ?_)
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
      ← mul_sum]
  have hNn : (0 : ℝ) < N * n := mul_pos hN hni
  have hbadle : 2 * S * ∑ P, bad P ≤ ε / 4 * (N * n) := by
    rw [← mul_div_assoc, div_lt_iff₀ hNn] at hdefi
    exact hdefi.le
  have hgapk : N * (n * gap k) ≤ ε / 4 * (N * n) := by
    have h := mul_le_mul_of_nonneg_left hk.le hNn.le
    linarith
  change Dist.dist ((∑ P, m P) / (N * n)) (tanh (B + d * u)) < ε
  have heq : (∑ P, m P) / (N * n) - tanh (B + d * u) =
      (∑ P, m P - N * (n * tanh (B + d * u))) / (N * n) := by
    rw [sub_div, ← mul_assoc, mul_div_cancel_left₀ _ hNn.ne']
  rw [dist_eq, heq, abs_div, abs_of_pos hNn, div_lt_iff₀ hNn]
  have h58 : ε / 4 * (N * n) + 2 * (ε / 8 * (N * n)) + ε / 4 * (N * n) < ε * (N * n) := by
    have := mul_pos hε hNn
    linarith
  linarith

/-- **The free entropy of the ferromagnet on random regular graphs**: take `d`-regular
configuration models, `d ≥ 1`, with `n → ∞` vertices, and the Ising model with field `B > 0` and
coupling `J > 0` on the graph of a uniform pairing.  Then `E[log Z] / n` converges to
`Real.regularBethe J d B (B + (d - 1) u)`, where `u ≥ 0` solves
`u = artanh (tanh J tanh (B + (d - 1) u))`.

Informal proof: the derivative in `B` of the left side is the mean magnetization, which tends to the
derivative `tanh (B + d u)` of the Bethe free entropy (`tendsto_sum_integral_tilted_graph_div` and
`Real.hasDerivAt_regularBethe`).  Integrate from `B` to a large field `B₁`, where both sides are
`B₁ + d J / 2 + o(1)`. -/
theorem tendsto_sum_log_partition_graph_div [l.IsCountablyGenerated] (vert : ∀ i, H i → V i)
    {d : ℕ} (hd : ∀ i v, #{h | vert i h = v} = d) (hd1 : 1 ≤ d)
    (hn : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hH : ∀ᶠ i in l, Even (Fintype.card (H i))) {J B u : ℝ} (hJ : 0 < J) (hB : 0 < B)
    (hu : 0 ≤ u) (hfix : artanh (tanh J * tanh (B + ((d : ℝ) - 1) * u)) = u) :
    Tendsto (fun i => (∑ P : Pairing (univ : Finset (H i)),
          log (∑ x, exp ((graph (vert i) P).isingEnergy (fun _ => B) (fun _ => J) x))) /
        (Fintype.card (Pairing (univ : Finset (H i))) * Fintype.card (V i)))
      l (𝓝 (regularBethe J d B (B + ((d : ℝ) - 1) * u))) := by
  have ha : (0 : ℝ) ≤ (d : ℝ) - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hd1)
  -- the cavity bias at every positive field
  have hex (b : ℝ) (hb : 0 < b) := exists_isFixedPt_regularCavity hJ hb ha
  choose! U hUmem hUfix _ hUiter using hex
  obtain rfl : u = U B := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun k => (Function.iterate_fixed hfix k).symm) (hUiter B hB u hu)
  set Φ : ℝ → ℝ := fun b => regularBethe J d b (b + ((d : ℝ) - 1) * U b) with hΦ
  have hΦ' (b : ℝ) (hb : 0 < b) : HasDerivAt Φ (tanh (b + d * U b)) b := by
    have h := hasDerivAt_regularBethe (d := d) (h := fun b => b + ((d : ℝ) - 1) * U b) hJ
      (Nat.one_le_cast.2 hd1) (fun b hb => by rw [hUfix b hb])
      (fun b hb => by rw [hUfix b hb]; exact (hUmem b hb).1.le) hb
    rwa [hUfix b hb] at h
  -- free entropy and mean magnetization
  set F : I → ℝ → ℝ := fun i b => (∑ P : Pairing (univ : Finset (H i)),
      log (∑ x, exp ((graph (vert i) P).isingEnergy (fun _ => b) (fun _ => J) x))) /
    (Fintype.card (Pairing (univ : Finset (H i))) * Fintype.card (V i)) with hF
  set M : I → ℝ → ℝ := fun i b => (∑ P : Pairing (univ : Finset (H i)), ∑ v, ∫ x,
      ((x v : ℤˣ) : ℝ) ∂Measure.count.tilted
        ((graph (vert i) P).isingEnergy (fun _ => b) fun _ => J)) /
    (Fintype.card (Pairing (univ : Finset (H i))) * Fintype.card (V i)) with hM
  have hF' (i : I) (b : ℝ) : HasDerivAt (F i) (M i b) b :=
    (HasDerivAt.fun_sum fun P _ =>
      (graph (vert i) P).hasDerivAt_log_sum_exp_isingEnergy_const (fun _ => J) b).div_const _
  have hM1 (i b) : |M i b| ≤ 1 := by
    have h (P : Pairing (univ : Finset (H i))) (v : V i) : |∫ x, ((x v : ℤˣ) : ℝ)
        ∂Measure.count.tilted ((graph (vert i) P).isingEnergy (fun _ => b) fun _ => J)| ≤ 1 := by
      have : IsProbabilityMeasure (Measure.count.tilted
          ((graph (vert i) P).isingEnergy (fun _ => b) fun _ => J)) :=
        isProbabilityMeasure_tilted .of_finite
      have h := norm_integral_le_of_norm_le_const (C := 1)
        (μ := Measure.count.tilted ((graph (vert i) P).isingEnergy (fun _ => b) fun _ => J))
        (f := fun x => ((x v : ℤˣ) : ℝ)) (.of_forall fun x => by
          rcases Int.units_eq_one_or (x v) with h | h <;> simp [h])
      simpa using h
    simp only [hM]
    rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤
      Fintype.card (Pairing (univ : Finset (H i))) * Fintype.card (V i))]
    refine div_le_one_of_le₀ ?_ (by positivity)
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (Fintype.card (V i) : ℝ)
      fun P _ => ?_).trans_eq (by rw [card_univ, nsmul_eq_mul]))
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun v _ => h P v).trans_eq
      (by rw [card_univ, nsmul_eq_mul, mul_one]))
  have hdef := tendsto_sum_card_degree_graph_lt_div vert hd hd1 hn hH
  -- both sides at a large field
  have hlarge (b : ℝ) : ∀ᶠ i in l, |F i b - b - J * d / 2| ≤ log (1 + exp (-(2 * b))) +
      J * d / 2 * ((∑ P : Pairing (univ : Finset (H i)),
        (#{v | (graph (vert i) P).degree v < d} : ℝ)) /
          (Fintype.card (Pairing (univ : Finset (H i))) * Fintype.card (V i))) := by
    filter_upwards [eventually_card_pos hn hH] with i ⟨hN, hni⟩
    have hP (P : Pairing (univ : Finset (H i))) :=
      (graph (vert i) P).abs_log_sum_exp_isingEnergy_const_sub_le (B := b) hJ.le
        (fun v => (degree_graph_le (vert i) P v).trans_eq (hd i v))
    have hsum := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun P _ => hP P)
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sum_add_distrib, sum_const,
      card_univ, nsmul_eq_mul, ← mul_sum] at hsum
    simp only [hF]
    set N : ℝ := (Fintype.card (Pairing (univ : Finset (H i))) : ℝ)
    set n : ℝ := (Fintype.card (V i) : ℝ)
    set Z : ℝ := ∑ P : Pairing (univ : Finset (H i)),
      log (∑ x, exp ((graph (vert i) P).isingEnergy (fun _ => b) (fun _ => J) x))
    set D : ℝ := ∑ P : Pairing (univ : Finset (H i)),
      (#{v | (graph (vert i) P).degree v < d} : ℝ)
    have hNn : 0 < N * n := mul_pos hN hni
    have heq : Z / (N * n) - b - J * d / 2 = (Z - N * ((b + J * d / 2) * n)) / (N * n) := by
      rw [sub_sub, sub_div, show N * ((b + J * d / 2) * n) = (b + J * d / 2) * (N * n) by ring,
        mul_div_cancel_right₀ _ hNn.ne']
    have hrhs : log (1 + exp (-(2 * b))) + J * d / 2 * (D / (N * n)) =
        (N * (n * log (1 + exp (-(2 * b)))) + J * d / 2 * D) / (N * n) := by
      have hN0 : N ≠ 0 := hN.ne'
      have hn0 : n ≠ 0 := hni.ne'
      field_simp
    rw [heq, hrhs, abs_div, abs_of_pos hNn]
    exact div_le_div_of_nonneg_right hsum hNn.le
  -- integrate from `B` to a large field
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h1 : Tendsto (fun b : ℝ => log (1 + exp (-(2 * b)))) atTop (𝓝 0) := by
    have h : Tendsto (fun b : ℝ => 1 + exp (-(2 * b))) atTop (𝓝 1) := by
      simpa using (tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop two_pos)).const_add 1
    simpa only [log_one, Function.comp_def] using (continuousAt_log one_ne_zero).tendsto.comp h
  have h2 : Tendsto (fun b => Φ b - b) atTop (𝓝 (d * J / 2)) := by
    refine tendsto_regularBethe_sub_atTop hJ.le (Nat.cast_nonneg _) ?_
    filter_upwards [eventually_gt_atTop 0] with b hb
    exact le_add_of_nonneg_right (mul_nonneg ha (hUmem b hb).1.le)
  obtain ⟨B₁, hB₁, hlog₁, hΦ₁⟩ : ∃ B₁, B ≤ B₁ ∧ log (1 + exp (-(2 * B₁))) < ε / 8 ∧
      |Φ B₁ - B₁ - d * J / 2| < ε / 8 := by
    have h3 := (h2.sub_const (d * J / 2)).abs
    rw [sub_self, abs_zero] at h3
    obtain ⟨B₁, h⟩ := ((eventually_ge_atTop B).and ((h1.eventually_lt_const
      (by positivity : (0 : ℝ) < ε / 8)).and
        (h3.eventually_lt_const (by positivity : (0 : ℝ) < ε / 8)))).exists
    exact ⟨B₁, h⟩
  have hIcc : ∀ b ∈ Set.uIcc B B₁, 0 < b := fun b hb => by
    rw [Set.uIcc_of_le hB₁] at hb
    exact hB.trans_le hb.1
  have hMint (i : I) : IntervalIntegrable (M i) volume B B₁ := by
    have hM' : M i = deriv (F i) := funext fun b => (hF' i b).deriv.symm
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
      (hM' ▸ (measurable_deriv _).aestronglyMeasurable) (.of_forall fun b => ?_)
    exact hM1 i b
  have hΦint : IntervalIntegrable (deriv Φ) volume B B₁ := by
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
      (measurable_deriv _).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_uIoc fun b hb => ?_)
    have hb0 := hIcc b (Set.uIoc_subset_uIcc hb)
    simp only [(hΦ' b hb0).deriv, norm_eq_abs]
    exact (abs_tanh_lt_one _).le
  have hint : Tendsto (fun i => ∫ b in B..B₁, M i b) l (𝓝 (∫ b in B..B₁, deriv Φ b)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (.of_forall fun i => (hMint i).def'.aestronglyMeasurable)
      (.of_forall fun i => .of_forall fun b _ => hM1 i b) intervalIntegrable_const
      (.of_forall fun b hb => ?_)
    have hb0 := hIcc b (Set.uIoc_subset_uIcc hb)
    rw [(hΦ' b hb0).deriv]
    exact tendsto_sum_integral_tilted_graph_div vert hd hd1 hn hH hJ hb0 (hUmem b hb0).1.le
      (hUfix b hb0)
  have hint' := (tendsto_sub_nhds_zero_iff.2 hint).abs
  rw [abs_zero] at hint'
  have hdef' := hdef.const_mul (J * d / 2)
  rw [mul_zero] at hdef'
  filter_upwards [hlarge B₁, hint'.eventually_lt_const (by positivity : (0 : ℝ) < ε / 8),
    hdef'.eventually_lt_const (by positivity : (0 : ℝ) < ε / 8)] with i hi hii hdi
  have hFTC : ∫ b in B..B₁, M i b = F i B₁ - F i B :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun b _ => hF' i b) (hMint i)
  have hΦFTC : ∫ b in B..B₁, deriv Φ b = Φ B₁ - Φ B :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun b hb => (hΦ' b (hIcc b hb)).differentiableAt.hasDerivAt) hΦint
  rw [hFTC, hΦFTC] at hii
  change Dist.dist (F i B) (Φ B) < ε
  rw [dist_eq]
  have h4 := abs_lt.1 hii
  have h5 := abs_lt.1 hΦ₁
  have h6 := abs_le.1 hi
  have h7 : J * d / 2 = d * J / 2 := by ring
  exact abs_lt.2 ⟨by linarith [h4.1, h4.2, h5.1, h5.2, h6.1, h6.2],
    by linarith [h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]⟩

end Finpartition.Pairing

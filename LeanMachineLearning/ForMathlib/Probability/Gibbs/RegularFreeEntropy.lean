/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.TendstoOfTendstoDeriv
public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.BallCard
public import LeanMachineLearning.ForMathlib.Probability.Combinatorics.ConfigurationModelAverage
public import LeanMachineLearning.ForMathlib.Probability.Combinatorics.ConfigurationModelSimple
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
* `SimpleGraph.abs_log_sum_exp_isingEnergy_const_sub_le`: on a graph with degrees at most `d`,
  the distance of `log Z` from its `d`-regular value at a large field;
* `Finpartition.Pairing.tendsto_sum_integral_tilted_graph_div`: the limit of the magnetization;
* `Finpartition.Pairing.tendsto_sum_log_partition_graph_div`: the limit of the free entropy;
* `SimpleGraph.tendsto_sum_isRegularOfDegree_integral_tilted_div`,
  `SimpleGraph.tendsto_sum_isRegularOfDegree_log_partition_div`: the same limits for uniform random
  regular graphs.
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

end SimpleGraph

namespace Finpartition.Pairing

variable {I : Type*} {l : Filter I} {V H : I → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

/-- **The magnetization of the ferromagnet on random regular graphs**: for `d`-regular
configuration models, `d ≥ 1`, with `n → ∞` vertices, field `B > 0` and coupling `J > 0`, the
mean magnetization on the graph of a pairing drawn uniformly from sets `S i` of density at least
`c > 0` tends to `tanh (B + d u)`, where `u ≥ 0` solves
`u = artanh (tanh J tanh (B + (d - 1) u))`: the magnetization of the root of the `d`-regular tree.
With `S i` all the pairings this is the expectation over the configuration model. -/
theorem tendsto_sum_integral_tilted_graph_div (vert : ∀ i, H i → V i) {d : ℕ}
    (hd : ∀ i v, #{h | vert i h = v} = d) (hd1 : 1 ≤ d)
    (hn : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hH : ∀ᶠ i in l, Even (Fintype.card (H i)))
    (S : ∀ i, Finset (Pairing (univ : Finset (H i)))) {c : ℝ} (hc : 0 < c)
    (hS : ∀ᶠ i in l, c * Fintype.card (Pairing (univ : Finset (H i))) ≤ #(S i))
    {J B u : ℝ} (hJ : 0 < J) (hB : 0 < B)
    (hu : 0 ≤ u) (hfix : artanh (tanh J * tanh (B + ((d : ℝ) - 1) * u)) = u) :
    Tendsto (fun i => (∑ P ∈ S i, ∑ v, ∫ x, ((x v : ℤˣ) : ℝ)
          ∂Measure.count.tilted ((graph (vert i) P).isingEnergy (fun _ => B) fun _ => J)) /
        (#(S i) * Fintype.card (V i)))
      l (𝓝 (tanh (B + d * u))) := by
  classical
  have ha : (0 : ℝ) ≤ (d : ℝ) - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hd1)
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd1, Nat.cast_one]
  obtain ⟨u', hu', -, -, hiter⟩ := exists_isFixedPt_regularCavity hJ hB ha
  obtain rfl : u = u' := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun k => (Function.iterate_fixed hfix k).symm) (hiter u hu)
  have huJ : u ∈ Set.Icc 0 J := ⟨hu, hu'.2⟩
  set T : ℝ → ℝ := fun y => artanh (tanh J * tanh (B + ((d : ℝ) - 1) * y)) with hT
  set gap : ℕ → ℝ := fun k => tanh (B + d * T^[k] J) - tanh (B + d * T^[k] 0) with hgap
  have hgap0 : Tendsto gap atTop (𝓝 0) := by
    have h (a : ℝ) (ha0 : 0 ≤ a) :
        Tendsto (fun k => tanh (B + d * T^[k] a)) atTop (𝓝 (tanh (B + d * u))) :=
      (continuous_tanh.tendsto _).comp (((hiter a ha0).const_mul _).const_add _)
    have h' := (h J hJ.le).sub (h 0 le_rfl)
    rwa [sub_self] at h'
  have hTmono : Monotone T := (monotone_artanh_mul_tanh (tanh_nonneg_iff.2 hJ.le)
    (abs_lt.1 (abs_tanh_lt_one _)).2.le).comp ((monotone_id.const_mul ha).const_add B)
  have htm {x y : ℝ} (h : x ≤ y) : tanh (B + d * x) ≤ tanh (B + d * y) :=
    tanh_strictMono.monotone (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)))
  -- the local quantity: the magnetization of the root
  set f : ∀ i, SimpleGraph (V i) → V i → ℝ := fun _ G v => ∫ x, ((x v : ℤˣ) : ℝ)
    ∂Measure.count.tilted (G.isingEnergy (fun _ => B) fun _ => J) with hf
  have hC (i : I) (G : SimpleGraph (V i)) (v : V i) : |f i G v - tanh (B + d * u)| ≤ 2 := by
    have h : |f i G v| ≤ 1 := abs_integral_units_cast_le _ fun x : V i → ℤˣ => x v
    exact (abs_sub _ _).trans (by linarith [(abs_tanh_lt_one (B + d * u)).le])
  have hloc (ε : ℝ) (hε : 0 < ε) : ∃ k : ℕ, ∀ i (G : SimpleGraph (V i)) [DecidableRel G.Adj]
      (v : V i), (∀ w, G.degree w ≤ d) →
      (G.induce {w | G.edist v w ≤ ((k + 1 : ℕ) : ℕ∞)}).IsTree →
      (∀ w, G.edist v w ≤ (k : ℕ∞) → G.degree w = d) → |f i G v - tanh (B + d * u)| ≤ ε := by
    obtain ⟨k, hk⟩ := (hgap0.eventually_le_const hε).exists
    refine ⟨k, fun i G _ v _ htree hdeg => ?_⟩
    have hmem := G.integral_tilted_isingEnergy_mem_Icc_of_isRegular hB.le hJ.le k v htree hdeg
    rw [hcast] at hmem
    change _ ∈ Set.Icc (tanh (B + d * T^[k] 0)) (tanh (B + d * T^[k] J)) at hmem
    have hfixk : T^[k] u = u := Function.iterate_fixed hfix k
    have h3 := htm ((hTmono.iterate k huJ.1).trans_eq hfixk)
    have h4 := htm (hfixk.symm.le.trans (hTmono.iterate k huJ.2))
    have h1 : tanh (B + d * T^[k] 0) ≤ f i G v := by
      simp only [hf]
      convert hmem.1 using 8
    have h2 : f i G v ≤ tanh (B + d * T^[k] J) := by
      simp only [hf]
      convert hmem.2 using 8
    have hk' : tanh (B + d * T^[k] J) - tanh (B + d * T^[k] 0) ≤ ε := hk
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have h := tendsto_sum_sum_graph_div vert hd hd1 hn hH S hc hS f
    (fun i P v => hC i (graph (vert i) P) v) hloc
  convert h using 8

/-- At a large field the mean of `log Z / n` is close to `b + J d / 2`, with an error given by
the field term and by the mean proportion of vertices of degree less than `d`. -/
private theorem eventually_abs_sum_log_partition_div_sub_le (vert : ∀ i, H i → V i) {d : ℕ}
    (hd : ∀ i v, #{h | vert i h = v} = d)
    (hn : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hH : ∀ᶠ i in l, Even (Fintype.card (H i)))
    (S : ∀ i, Finset (Pairing (univ : Finset (H i)))) {c : ℝ} (hc : 0 < c)
    (hS : ∀ᶠ i in l, c * Fintype.card (Pairing (univ : Finset (H i))) ≤ #(S i))
    {J : ℝ} (hJ : 0 ≤ J) (b : ℝ) :
    ∀ᶠ i in l, |(∑ P ∈ S i,
          log (∑ x, exp ((graph (vert i) P).isingEnergy (fun _ => b) (fun _ => J) x))) /
        (#(S i) * Fintype.card (V i)) - b - J * d / 2| ≤ log (1 + exp (-(2 * b))) +
      J * d / 2 * ((∑ P ∈ S i, (#{v | (graph (vert i) P).degree v < d} : ℝ)) /
        (#(S i) * Fintype.card (V i))) := by
  filter_upwards [eventually_card_pos hn hH, hS] with i ⟨hN, hni⟩ hSi
  have hP (P : Pairing (univ : Finset (H i))) :=
    (graph (vert i) P).abs_log_sum_exp_isingEnergy_const_sub_le (B := b) hJ
      (fun v => (degree_graph_le (vert i) P v).trans_eq (hd i v))
  have hsum := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := S i) fun P _ => hP P)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_add_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum] at hsum
  set N : ℝ := (#(S i) : ℝ)
  set n : ℝ := (Fintype.card (V i) : ℝ)
  set Z : ℝ := ∑ P ∈ S i,
    log (∑ x, exp ((graph (vert i) P).isingEnergy (fun _ => b) (fun _ => J) x))
  set D : ℝ := ∑ P ∈ S i, (#{v | (graph (vert i) P).degree v < d} : ℝ)
  have hN' : 0 < N := (mul_pos hc hN).trans_le hSi
  have hNn : 0 < N * n := mul_pos hN' hni
  have heq : Z / (N * n) - b - J * d / 2 = (Z - N * ((b + J * d / 2) * n)) / (N * n) := by
    rw [sub_sub, sub_div, show N * ((b + J * d / 2) * n) = (b + J * d / 2) * (N * n) by ring,
      mul_div_cancel_right₀ _ hNn.ne']
  have hrhs : log (1 + exp (-(2 * b))) + J * d / 2 * (D / (N * n)) =
      (N * (n * log (1 + exp (-(2 * b)))) + J * d / 2 * D) / (N * n) := by
    have hN0 : N ≠ 0 := hN'.ne'
    have hn0 : n ≠ 0 := hni.ne'
    field_simp
  rw [heq, hrhs, abs_div, abs_of_pos hNn]
  exact div_le_div_of_nonneg_right hsum hNn.le

/-- The average over a finite family of Ising models of the mean magnetization per vertex is at
most `1` in absolute value. -/
private theorem abs_sum_integral_tilted_units_div_le_one {ι W : Type*} [Fintype W]
    (S : Finset ι) (E : ι → (W → ℤˣ) → ℝ) :
    |(∑ P ∈ S, ∑ v, ∫ x, ((x v : ℤˣ) : ℝ) ∂Measure.count.tilted (E P)) /
        (#S * Fintype.card W)| ≤ 1 := by
  rw [← sum_product', ← card_univ (α := W), ← Nat.cast_mul, ← card_product, abs_div,
    Nat.abs_cast]
  refine div_le_one_of_le₀ ((abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (1 : ℝ)
    fun p _ => abs_integral_units_cast_le _ fun x : W → ℤˣ => x p.2).trans_eq
      (by rw [nsmul_eq_mul, mul_one]))) (Nat.cast_nonneg _)

/-- **The free entropy of the ferromagnet on random regular graphs**: take `d`-regular
configuration models, `d ≥ 1`, with `n → ∞` vertices, and the Ising model with field `B > 0` and
coupling `J > 0` on the graph of a pairing drawn uniformly from sets `S i` of density at least
`c > 0`.  Then `E[log Z] / n` converges to
`Real.regularBethe J d B (B + (d - 1) u)`, where `u ≥ 0` solves
`u = artanh (tanh J tanh (B + (d - 1) u))`.

Informal proof: the derivative in `B` of the left side is the mean magnetization, which tends to the
derivative `tanh (B + d u)` of the Bethe free entropy (`tendsto_sum_integral_tilted_graph_div` and
`Real.hasDerivAt_regularBethe`).  Integrate from `B` to a large field `B₁`, where both sides are
`B₁ + d J / 2 + o(1)`. -/
theorem tendsto_sum_log_partition_graph_div [l.IsCountablyGenerated] (vert : ∀ i, H i → V i)
    {d : ℕ} (hd : ∀ i v, #{h | vert i h = v} = d) (hd1 : 1 ≤ d)
    (hn : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hH : ∀ᶠ i in l, Even (Fintype.card (H i)))
    (S : ∀ i, Finset (Pairing (univ : Finset (H i)))) {c : ℝ} (hc : 0 < c)
    (hS : ∀ᶠ i in l, c * Fintype.card (Pairing (univ : Finset (H i))) ≤ #(S i))
    {J B u : ℝ} (hJ : 0 < J) (hB : 0 < B)
    (hu : 0 ≤ u) (hfix : artanh (tanh J * tanh (B + ((d : ℝ) - 1) * u)) = u) :
    Tendsto (fun i => (∑ P ∈ S i,
          log (∑ x, exp ((graph (vert i) P).isingEnergy (fun _ => B) (fun _ => J) x))) /
        (#(S i) * Fintype.card (V i)))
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
  set F : I → ℝ → ℝ := fun i b => (∑ P ∈ S i,
      log (∑ x, exp ((graph (vert i) P).isingEnergy (fun _ => b) (fun _ => J) x))) /
    (#(S i) * Fintype.card (V i)) with hF
  set M : I → ℝ → ℝ := fun i b => (∑ P ∈ S i, ∑ v, ∫ x,
      ((x v : ℤˣ) : ℝ) ∂Measure.count.tilted
        ((graph (vert i) P).isingEnergy (fun _ => b) fun _ => J)) /
    (#(S i) * Fintype.card (V i)) with hM
  have hF' (i : I) (b : ℝ) : HasDerivAt (F i) (M i b) b :=
    (HasDerivAt.fun_sum fun P _ =>
      (graph (vert i) P).hasDerivAt_log_sum_exp_isingEnergy_const (fun _ => J) b).div_const _
  have hM1 (i b) : |M i b| ≤ 1 := abs_sum_integral_tilted_units_div_le_one _ _
  have hdef := tendsto_sum_div_card_mul_of_mul_card_le (l := l)
    (h := fun i P => (#{v | (graph (vert i) P).degree v < d} : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (a := fun i => (Fintype.card (V i) : ℝ))
    (fun _ => Nat.cast_nonneg _) hc hS (tendsto_sum_card_degree_graph_lt_div vert hd hd1 hn hH)
  -- both sides at a large field
  have hlarge (b : ℝ) : ∀ᶠ i in l, |F i b - b - J * d / 2| ≤ log (1 + exp (-(2 * b))) +
      J * d / 2 * ((∑ P ∈ S i, (#{v | (graph (vert i) P).degree v < d} : ℝ)) /
        (#(S i) * Fintype.card (V i))) :=
    eventually_abs_sum_log_partition_div_sub_le vert hd hn hH S hc hS hJ.le b
  -- integrate from `B` to a large field
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h1 : Tendsto (fun b : ℝ => log (1 + exp (-(2 * b)))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop two_pos)).const_add 1).log (by norm_num)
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
  have hint : Tendsto (fun i => F i B₁ - F i B) l (𝓝 (Φ B₁ - Φ B)) :=
    tendsto_sub_of_tendsto_hasDerivAt (.of_forall fun i b _ => hF' i b)
      (fun b hb => hΦ' b (hIcc b hb)) (intervalIntegrable_const (c := (1 : ℝ)))
      (.of_forall fun i b _ => hM1 i b) fun b hb => by
        have hb0 := hIcc b (Set.uIoc_subset_uIcc hb)
        exact tendsto_sum_integral_tilted_graph_div vert hd hd1 hn hH S hc hS hJ hb0
          (hUmem b hb0).1.le (hUfix b hb0)
  have hint' := (tendsto_sub_nhds_zero_iff.2 hint).abs
  rw [abs_zero] at hint'
  have hdef' := hdef.const_mul (J * d / 2)
  rw [mul_zero] at hdef'
  filter_upwards [hlarge B₁, hint'.eventually_lt_const (by positivity : (0 : ℝ) < ε / 8),
    hdef'.eventually_lt_const (by positivity : (0 : ℝ) < ε / 8)] with i hi hii hdi
  change Dist.dist (F i B) (Φ B) < ε
  rw [dist_eq]
  have h4 := abs_lt.1 hii
  have h5 := abs_lt.1 hΦ₁
  have h6 := abs_le.1 hi
  have h7 : J * d / 2 = d * J / 2 := by ring
  exact abs_lt.2 ⟨by linarith [h4.1, h4.2, h5.1, h5.2, h6.1, h6.2],
    by linarith [h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]⟩

end Finpartition.Pairing

namespace SimpleGraph

variable {I : Type*} {l : Filter I} {V : I → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

open Classical in
/-- **The magnetization of the ferromagnet on uniform random regular graphs**: the statement of
`Finpartition.Pairing.tendsto_sum_integral_tilted_graph_div` averaged over all `d`-regular graphs
on the vertex set. -/
theorem tendsto_sum_isRegularOfDegree_integral_tilted_div {d : ℕ} (hd1 : 1 ≤ d)
    (hn : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hev : ∀ᶠ i in l, Even (Fintype.card (V i) * d)) {J B u : ℝ} (hJ : 0 < J) (hB : 0 < B)
    (hu : 0 ≤ u) (hfix : artanh (tanh J * tanh (B + ((d : ℝ) - 1) * u)) = u) :
    Tendsto (fun i => (∑ G : SimpleGraph (V i) with G.IsRegularOfDegree d, ∑ v, ∫ x,
          ((x v : ℤˣ) : ℝ) ∂Measure.count.tilted (G.isingEnergy (fun _ => B) fun _ => J)) /
        (#{G : SimpleGraph (V i) | G.IsRegularOfDegree d} * Fintype.card (V i)))
      l (𝓝 (tanh (B + d * u))) :=
  Finpartition.Pairing.tendsto_sum_isRegularOfDegree_div hd1 hn hev _ _ fun S c hc hS => by
    convert Finpartition.Pairing.tendsto_sum_integral_tilted_graph_div
      (fun i => (Prod.fst : V i × Fin d → V i))
      (fun i v => by rw [card_filter_univ_fst_eq, Fintype.card_fin]) hd1 hn
      (by simpa using hev) S hc hS hJ hB hu hfix using 8

open Classical in
/-- **The free entropy of the ferromagnet on uniform random regular graphs**: the average of
`log Z / n` over all `d`-regular graphs on `n` vertices tends to the Bethe free entropy of the
`d`-regular tree. -/
theorem tendsto_sum_isRegularOfDegree_log_partition_div [l.IsCountablyGenerated] {d : ℕ}
    (hd1 : 1 ≤ d) (hn : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hev : ∀ᶠ i in l, Even (Fintype.card (V i) * d)) {J B u : ℝ} (hJ : 0 < J) (hB : 0 < B)
    (hu : 0 ≤ u) (hfix : artanh (tanh J * tanh (B + ((d : ℝ) - 1) * u)) = u) :
    Tendsto (fun i => (∑ G : SimpleGraph (V i) with G.IsRegularOfDegree d,
          log (∑ x, exp (G.isingEnergy (fun _ => B) (fun _ => J) x))) /
        (#{G : SimpleGraph (V i) | G.IsRegularOfDegree d} * Fintype.card (V i)))
      l (𝓝 (regularBethe J d B (B + ((d : ℝ) - 1) * u))) :=
  Finpartition.Pairing.tendsto_sum_isRegularOfDegree_div hd1 hn hev _ _ fun S c hc hS => by
    convert Finpartition.Pairing.tendsto_sum_log_partition_graph_div
      (fun i => (Prod.fst : V i × Fin d → V i))
      (fun i v => by rw [card_filter_univ_fst_eq, Fintype.card_fin]) hd1 hn
      (by simpa using hev) S hc hS hJ hB hu hfix using 8

end SimpleGraph

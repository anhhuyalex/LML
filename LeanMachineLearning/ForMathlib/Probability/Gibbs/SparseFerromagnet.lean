/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Combinatorics.SparseLocalLimit
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.SumCountable
import LeanMachineLearning.ForMathlib.Probability.Gibbs.CavityPopulation
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FerromagneticCavity
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingRecursionBounds
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.LipschitzPi
import LeanMachineLearning.ForMathlib.Topology.UniformSpace.LimitInterchange
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Measure.Portmanteau
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.SelfAvoidingRecursion
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingEnergy
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Artanh
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormSubLe
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCost
import LeanMachineLearning.ForMathlib.Probability.Combinatorics.BinomialRandomGraph

/-!
# The ferromagnet on a sparse random graph

The Ising model on `G(n, p)` with `n p → c`, i.i.d. nonnegative fields `f (ω v)` and a coupling
`J > 0`. Write `𝒯` for the cavity recursion on a Poisson(`c`) number of messages,
`ν ↦ law (artanh (tanh J * tanh (f ω + ∑ i < d, u i)))`, `d ∼ Poisson c`, `u i ∼ ν` i.i.d.
If the iterates of `𝒯` from the free boundary `δ 0` and from the plus boundary `δ J` converge to
the same law `ν`, then the magnetizations of finitely many distinct vertices become i.i.d. with
the law of `tanh z / tanh J`, `z ∼ ν`, and the correlations of two distinct vertices vanish
(Krzakala–Zdeborová, Sections 4.3.2–4.3.4: the replica symmetric solution is exact).

The proof sandwiches each magnetization between the recursions from the two boundaries on the
ball around the vertex, which is a tree with high probability, and takes first `n → ∞` (the local
limit of the graph) and then the radius to infinity.

## Main results

* `SimpleGraph.exists_forall_eventually_integral_abs_magnetization_sub_lt`: belief propagation
  from the free boundary gives the magnetization of a vertex up to a small error in mean;
* `SimpleGraph.tendsto_integral_magnetization_binomialRandom`;
* `SimpleGraph.tendsto_integral_covariance_binomialRandom`;
* `SimpleGraph.exists_isFixedPt_tendsto_iterate_of_pos`: the hypothesis of the theorems holds
  for fields bounded below by a positive constant.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter unitInterval Finset Function Real
open scoped Topology ENNReal NNReal

namespace SimpleGraph

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ] {f : Ω → ℝ}
  {J : ℝ}

/-- The cavity recursion on a Poisson(`c`) number of messages. -/
scoped notation "𝒯[" c ", " ρ ", " f ", " J "]" =>
  fun ν : MeasureTheory.Measure ℝ => MeasureTheory.Measure.map
    (fun q => Real.artanh (Real.tanh J *
      Real.tanh (f (Prod.snd (Prod.fst q)) +
        Finset.sum (Finset.range (Prod.fst (Prod.fst q))) fun i => (Prod.snd q : ℕ → ℝ) i)))
    (MeasureTheory.Measure.prod
      (MeasureTheory.Measure.prod (ProbabilityTheory.poissonMeasure c) ρ)
      (MeasureTheory.Measure.infinitePi fun _ : ℕ => ν))

/-- The depth `l` recursion at `v` from the boundary value `b`. -/
scoped notation "rec[" G ", " f ", " J ", " ω ", " b ", " l ", " v "]" =>
  SimpleGraph.selfAvoidingRecursion G
    (fun w y => Real.artanh (Real.tanh J * Real.tanh (f (ω w) + y))) b l ∅ v

/-- The Gibbs average of `g` in the Ising model on `G` with the fields `f (ω ·)`. -/
scoped notation "⟪" g "⟫[" G ", " f ", " J ", " ω "]" =>
  ∫ x, g x ∂MeasureTheory.Measure.count.tilted
    (SimpleGraph.isingEnergy G (fun w => f (ω w)) fun _ => J)

omit [IsProbabilityMeasure ρ] in
private theorem measurable_cavityNode (hf : Measurable f) (J : ℝ) :
    Measurable (uncurry fun (ω : Ω) (y : ℝ) => artanh (tanh J * tanh (f ω + y))) := by
  exact measurable_artanh.comp (by fun_prop)

private theorem isProbabilityMeasure_iterate (hf : Measurable f) (c : ℝ≥0) (J b : ℝ) (l : ℕ) :
    IsProbabilityMeasure (𝒯[c, ρ, f, J]^[l] (Measure.dirac b)) := by
  induction l with
  | zero => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac b))
  | succ l ih =>
    rw [iterate_succ_apply']
    refine (Measure.isProbabilityMeasure_map_iff ?_).2 inferInstance
    have := measurable_sum_range_comp (Ω := ℕ × Ω) (d := Prod.fst) measurable_fst
    exact ((measurable_cavityNode hf J).comp
      ((measurable_snd.comp measurable_fst).prodMk this)).aemeasurable

open Classical in
/-- The recursion at depth `n + 1` gives the magnetization built from the depth `n` recursions of
the neighbours. -/
private theorem tanh_selfAvoidingRecursion_succ {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : V → ℝ) (J b : ℝ) (n : ℕ) (v : V) :
    tanh (G.selfAvoidingRecursion (fun w y => artanh (tanh J * tanh (h w + y))) b (n + 1) ∅ v) =
      tanh J * tanh (h v + ∑ k ∈ G.neighborFinset v,
        G.selfAvoidingRecursion (fun w y => artanh (tanh J * tanh (h w + y))) b n {v} k) := by
  have habs : ∀ z, |tanh J * tanh z| < 1 := fun z => by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_tanh_lt_one _).le).trans_lt
      (abs_tanh_lt_one _)
  rw [selfAvoidingRecursion_succ, tanh_artanh (abs_lt.1 (habs _))]
  congr 3
  exact sum_congr (by ext; simp) fun k _ => by simp

omit [MeasurableSpace Ω] in
open Classical in
/-- On a ball which is a tree, the magnetization is between the recursions from the two
boundaries. -/
private theorem magnetization_mem_Icc_of_isTree {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hf0 : ∀ ω, 0 ≤ f ω) (hJ : 0 < J) (ω : V → Ω) (l : ℕ) (v : V)
    (hT : (G.induce {w | G.edist v w ≤ (l + 1 : ℕ)}).IsTree) :
    ⟪fun x => ((x v : ℤˣ) : ℝ)⟫[G, f, J, ω] ∈
      Set.Icc (tanh rec[G, f, J, ω, 0, l + 1, v] / tanh J)
        (tanh rec[G, f, J, ω, J, l + 1, v] / tanh J) := by
  have htJ : 0 < tanh J := Real.tanh_pos_iff.2 hJ
  rw [G.tanh_selfAvoidingRecursion_succ (fun w => f (ω w)),
    G.tanh_selfAvoidingRecursion_succ (fun w => f (ω w)), mul_div_cancel_left₀ _ htJ.ne',
    mul_div_cancel_left₀ _ htJ.ne']
  refine ⟨G.tanh_le_integral_tilted_isingEnergy (h := fun w => f (ω w)) (fun w => hf0 _) hJ.le l v
    hT, ?_⟩
  have := G.integral_tilted_isingEnergy_mul_le_tanh (h := fun w => f (ω w)) (fun w => hf0 _) hJ.le
    l v hT (φ := fun _ => 1) (fun _ _ _ => rfl) fun _ => zero_le_one
  simpa [isProbabilityMeasure_tilted (μ := Measure.count) (f := G.isingEnergy
    (fun w => f (ω w)) fun _ => J) Integrable.of_finite] using this

/-- The Gibbs averages are measurable functions of the fields. -/
private theorem measurable_integral_tilted_fields (hf : Measurable f) (J : ℝ) {V : Type*}
    [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] (g : (V → ℤˣ) → ℝ) :
    Measurable fun ω : V → Ω => ⟪g⟫[G, f, J, ω] :=
  G.measurable_integral_tilted_isingEnergy (h := fun (ω : V → Ω) w => f (ω w))
    (fun w => hf.comp (measurable_pi_apply w)) (fun _ => J) g

open Classical in
omit [MeasurableSpace Ω] in
/-- **The covariance of a spin of a tree ball with a spin outside it** is at most twice the gap
between the recursions from the two boundaries. -/
private theorem covariance_le_of_isTree {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hf0 : ∀ ω, 0 ≤ f ω) (hJ : 0 < J) (ω : V → Ω) (l : ℕ) {i k : V}
    (hT : (G.induce {w | G.edist i w ≤ (l + 1 : ℕ)}).IsTree)
    (hfar : ¬G.edist i k ≤ (l + 1 : ℕ)) :
    ⟪fun x => ((x i : ℤˣ) : ℝ) * ((x k : ℤˣ) : ℝ)⟫[G, f, J, ω] -
        ⟪fun x => ((x i : ℤˣ) : ℝ)⟫[G, f, J, ω] * ⟪fun x => ((x k : ℤˣ) : ℝ)⟫[G, f, J, ω] ≤
      2 * (tanh rec[G, f, J, ω, J, l + 1, i] / tanh J -
        tanh rec[G, f, J, ω, 0, l + 1, i] / tanh J) := by
  have htJ : 0 < tanh J := Real.tanh_pos_iff.2 hJ
  have hsign := abs_unit_intCast (α := ℝ)
  have hmem := G.magnetization_mem_Icc_of_isTree hf0 hJ ω l i hT
  have hfar' : k ∈ ({w | G.edist i w ≤ (l + 1 : ℕ)} : Set V)ᶜ := hfar
  have hup := G.integral_tilted_isingEnergy_mul_le_tanh (h := fun w => f (ω w)) (fun w => hf0 _)
    hJ.le l i hT (φ := fun x => 1 + ((x k : ℤˣ) : ℝ)) (fun x y hxy => by simp only [hxy _ hfar'])
    fun x => by linarith [(abs_le.1 (hsign (x k)).le).1]
  have hUeq : tanh (f (ω i) + ∑ v ∈ G.neighborFinset i, G.selfAvoidingRecursion
      (fun w y => artanh (tanh J * tanh (f (ω w) + y))) J l {i} v) =
      tanh rec[G, f, J, ω, J, l + 1, i] / tanh J := by
    rw [G.tanh_selfAvoidingRecursion_succ (fun w => f (ω w)), mul_div_cancel_left₀ _ htJ.ne']
  have : IsProbabilityMeasure (Measure.count.tilted
      (G.isingEnergy (fun w => f (ω w)) fun _ => J)) :=
    isProbabilityMeasure_tilted Integrable.of_finite
  rw [hUeq] at hup
  simp only [mul_add, mul_one] at hup
  rw [integral_add .of_finite .of_finite, integral_add .of_finite .of_finite] at hup
  simp only [integral_const, probReal_univ, one_smul] at hup
  have hk : |⟪fun x => ((x k : ℤˣ) : ℝ)⟫[G, f, J, ω]| ≤ 1 :=
    abs_integral_count_tilted_le_of_forall _ _ fun x => (hsign _).le
  nlinarith [mul_nonneg (sub_nonneg.2 hmem.2) (sub_nonneg.2 (abs_le.1 hk).2), hmem.1]

/-- A pointwise bound `F ≤ K * (U - B) + D * I` between functions of a finite random object and of
independent noise, integrated over both. -/
private theorem integral_integral_le_mul_sub_add {α Ω' : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace Ω'] {γ : Measure α} [IsFiniteMeasure γ]
    {μ : Measure Ω'} [IsProbabilityMeasure μ] {F U B : α → Ω' → ℝ} {E : α → ℝ} {K D : ℝ}
    (hF0 : ∀ a ω, 0 ≤ F a ω) (hU : ∀ a, Integrable (U a) μ) (hB : ∀ a, Integrable (B a) μ)
    (h : ∀ a ω, F a ω ≤ K * (U a ω - B a ω) + D * E a) :
    ∫ a, ∫ ω, F a ω ∂μ ∂γ ≤
      K * ((∫ a, ∫ ω, U a ω ∂μ ∂γ) - ∫ a, ∫ ω, B a ω ∂μ ∂γ) + D * ∫ a, E a ∂γ := by
  have hin (a : α) : ∫ ω, F a ω ∂μ ≤ K * ((∫ ω, U a ω ∂μ) - ∫ ω, B a ω ∂μ) + D * E a := by
    have hH : Integrable (fun ω => K * (U a ω - B a ω) + D * E a) μ :=
      (((hU a).sub (hB a)).const_mul _).add (integrable_const _)
    refine (integral_mono_of_nonneg (.of_forall (hF0 a)) hH (.of_forall (h a))).trans_eq ?_
    rw [integral_add (f := fun ω => K * (U a ω - B a ω)) (((hU a).sub (hB a)).const_mul _)
      (integrable_const _), integral_const_mul, integral_sub (hU a) (hB a)]
    simp only [integral_const, probReal_univ, one_smul]
  refine (integral_mono .of_finite .of_finite hin).trans_eq ?_
  rw [integral_add .of_finite .of_finite, integral_const_mul, integral_const_mul,
    integral_sub .of_finite .of_finite]

/-- **Lipschitz functions of finitely many averages.** For functions `X`, `Y` of a finite random
object and of independent noise, the means of `Φ X` and `Φ Y` differ by at most the Lipschitz
constant of `Φ` times the sum over the coordinates of the mean distances of `X` and `Y`. -/
private theorem abs_integral_integral_comp_sub_le {α Ω' : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace Ω'] {γ : Measure α} [IsFiniteMeasure γ]
    {μ : Measure Ω'} {m : ℕ} {Φ : (Fin m → ℝ) → ℝ} {K : ℝ≥0} (hΦ : LipschitzWith K Φ)
    {X Y : α → Ω' → Fin m → ℝ} (hX : ∀ a, Integrable (fun ω => Φ (X a ω)) μ)
    (hY : ∀ a, Integrable (fun ω => Φ (Y a ω)) μ)
    (hXY : ∀ a j, Integrable (fun ω => |X a ω j - Y a ω j|) μ) :
    |(∫ a, ∫ ω, Φ (X a ω) ∂μ ∂γ) - ∫ a, ∫ ω, Φ (Y a ω) ∂μ ∂γ| ≤
      K * ∑ j, ∫ a, ∫ ω, |X a ω j - Y a ω j| ∂μ ∂γ := by
  have hin (a : α) : ‖(∫ ω, Φ (X a ω) ∂μ) - ∫ ω, Φ (Y a ω) ∂μ‖ ≤
      K * ∑ j, ∫ ω, |X a ω j - Y a ω j| ∂μ := by
    refine (norm_integral_sub_integral_le_of_norm_sub_le (hX a) (hY a)
      ((integrable_finsetSum univ fun j _ => hXY a j).const_mul (K : ℝ))
      (.of_forall fun ω => hΦ.dist_le_mul_sum_dist _ _)).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum _ fun j _ => hXY a j]
  refine (norm_integral_sub_integral_le_of_norm_sub_le .of_finite .of_finite .of_finite
    (.of_forall hin)).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum _ fun _ _ => .of_finite]

/-- In `G(n + 1, p (n + 1))` with `n p n → c` the mean degree is eventually at most `c + 1`. -/
private theorem eventually_card_mul_le {p : ℕ → I} {c : ℝ≥0}
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 c)) :
    ∀ᶠ n : ℕ in atTop, Nat.card (Fin (n + 1)) * (p (n + 1) : ℝ) ≤ c + 1 := by
  simpa using (hp.comp (tendsto_add_atTop_nat 1)).eventually_le_const (lt_add_one (c : ℝ))

/-- The ball of radius `ℓ` around a vertex of a sparse random graph is rarely not a tree. -/
private theorem tendsto_not_isTree_ball {p : ℕ → I} {c : ℝ≥0}
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 c)) (i : ∀ n, Fin (n + 1)) (ℓ : ℕ) :
    Tendsto (fun n => (G(Fin (n + 1), p (n + 1))).real
      {G | ¬(G.induce {w | G.edist (i n) w ≤ ℓ}).IsTree}) atTop (𝓝 0) :=
  tendsto_binomialRandom_not_isTree_ball (by simpa using tendsto_add_atTop_nat 1)
    (eventually_card_mul_le hp) i ℓ

private theorem measurable_recursion (hf : Measurable f) {V : Type*} [Fintype V]
    (G : SimpleGraph V) (J b : ℝ) (l : ℕ) (v : V) :
    Measurable fun ω : V → Ω => rec[G, f, J, ω, b, l, v] := by
  refine G.measurable_selfAvoidingRecursion
    (g := fun (ω : V → Ω) w y => artanh (tanh J * tanh (f (ω w) + y))) b (fun w => ?_) l ∅ v
  exact measurable_artanh.comp (by fun_prop)

/-- Bounded continuous functions of i.i.d. variables converge when the bounded Lipschitz
functions of one of them do. -/
private theorem tendsto_integral_pi_of_lipschitz {α : Type*} [Fintype α] {μ : ℕ → Measure ℝ}
    [∀ l, IsProbabilityMeasure (μ l)] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : ∀ φ : ℝ → ℝ, (∃ C : ℝ, ∀ x y, Dist.dist (φ x) (φ y) ≤ C) → (∃ L, LipschitzWith L φ) →
      Tendsto (fun l => ∫ z, φ z ∂μ l) atTop (𝓝 (∫ z, φ z ∂ν)))
    {g : (α → ℝ) → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ z, |g z| ≤ C) :
    Tendsto (fun l => ∫ z, g z ∂Measure.pi fun _ : α => μ l) atTop
      (𝓝 (∫ z, g z ∂Measure.pi fun _ : α => ν)) := by
  set μ' : ℕ → ProbabilityMeasure ℝ := fun l => ⟨μ l, inferInstance⟩ with hμ'
  set ν' : ProbabilityMeasure ℝ := ⟨ν, inferInstance⟩ with hν'
  have hw : Tendsto μ' atTop (𝓝 ν') := tendsto_iff_forall_lipschitz_integral_tendsto.2 h
  have hpi := (ProbabilityMeasure.continuous_pi.tendsto _).comp
    (tendsto_pi_nhds.2 fun _ : α => hw)
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hpi
    (BoundedContinuousFunction.ofNormedAddCommGroup g hg C hC)

private theorem abs_tanh_div_le (x y : ℝ) : |tanh x / y| ≤ 1 / |y| := by
  rw [abs_div]
  exact div_le_div_of_nonneg_right (abs_tanh_lt_one x).le (abs_nonneg _)

private theorem abs_tanh_div_tanh_le (hJ : 0 < J) (x : ℝ) :
    |tanh x / tanh J| ≤ 1 / tanh J := by
  simpa only [abs_of_pos (Real.tanh_pos_iff.2 hJ)] using abs_tanh_div_le x (tanh J)

open Classical in
omit [MeasurableSpace Ω] in
/-- **The covariance of two spins without any hypothesis on the graph**: the gap between the
recursions is at least `-2 / tanh J`, and the covariance at most `2`. -/
private theorem covariance_le_two_mul_sub_add {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hJ : 0 < J) (ω : V → Ω) (l : ℕ) (i k : V) :
    ⟪fun x => ((x i : ℤˣ) : ℝ) * ((x k : ℤˣ) : ℝ)⟫[G, f, J, ω] -
        ⟪fun x => ((x i : ℤˣ) : ℝ)⟫[G, f, J, ω] * ⟪fun x => ((x k : ℤˣ) : ℝ)⟫[G, f, J, ω] ≤
      2 * (tanh rec[G, f, J, ω, J, l + 1, i] / tanh J -
        tanh rec[G, f, J, ω, 0, l + 1, i] / tanh J) + (2 + 4 / tanh J) := by
  have habs : ∀ x, |tanh x / tanh J| ≤ 1 / tanh J := abs_tanh_div_tanh_le hJ
  have hle1 : ∀ v, |⟪fun x => ((x v : ℤˣ) : ℝ)⟫[G, f, J, ω]| ≤ 1 := fun v =>
    abs_integral_count_tilted_le_of_forall _ _ fun x => (abs_unit_intCast _).le
  have h2 : |⟪fun x => ((x i : ℤˣ) : ℝ) * ((x k : ℤˣ) : ℝ)⟫[G, f, J, ω]| ≤ 1 :=
    abs_integral_count_tilted_le_of_forall _ _ fun x => by
      rw [abs_mul, abs_unit_intCast, abs_unit_intCast, one_mul]
  have h3 := (abs_le.1 (habs rec[G, f, J, ω, J, l + 1, i])).1
  have h4 := (abs_le.1 (habs rec[G, f, J, ω, 0, l + 1, i])).2
  have h5 : -1 ≤ ⟪fun x => ((x i : ℤˣ) : ℝ)⟫[G, f, J, ω] *
      ⟪fun x => ((x k : ℤˣ) : ℝ)⟫[G, f, J, ω] := by
    refine (abs_le.1 ?_).1
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hle1 _)).trans (hle1 _)
  have h6 : (4 : ℝ) / tanh J = 2 * (1 / tanh J + 1 / tanh J) := by ring
  linarith [(abs_le.1 h2).2]

private theorem measurable_tanh_recursion_div (hf : Measurable f) {V : Type*} [Fintype V]
    (G : SimpleGraph V) (J b : ℝ) (l : ℕ) (v : V) :
    Measurable fun ω : V → Ω => tanh rec[G, f, J, ω, b, l, v] / tanh J :=
  (by fun_prop : Measurable fun y : ℝ => tanh y / tanh J).comp
    (measurable_recursion hf G J b l v)

/-- The expected value at one vertex of the recursion from the boundary `b` converges as
`n → ∞`. -/
private theorem tendsto_integral_boundary (hf : Measurable f) (J b : ℝ) {c : ℝ≥0} {p : ℕ → I}
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 c)) (i : ∀ n, Fin (n + 1)) (l : ℕ) :
    Tendsto (fun n => ∫ G, ∫ ω : Fin (n + 1) → Ω, tanh rec[G, f, J, ω, b, l, i n] / tanh J
        ∂(Measure.pi fun _ => ρ) ∂G(Fin (n + 1), p (n + 1))) atTop
      (𝓝 (∫ z, tanh z / tanh J ∂(𝒯[c, ρ, f, J]^[l] (Measure.dirac b)))) := by
  have := isProbabilityMeasure_iterate (ρ := ρ) hf c J b l
  have h := tendsto_integral_selfAvoidingRecursion_binomialRandom (ρ := ρ) (m₀ := b)
    (measurable_cavityNode hf J) hp (fun n (_ : Fin 1) => i n)
    (.of_forall fun _ => injective_of_subsingleton _) l (Φ := fun y => tanh (y 0) / tanh J)
    (by fun_prop) (fun y => abs_tanh_div_le _ _)
  rwa [integral_comp_eval (μ := fun _ : Fin 1 => 𝒯[c, ρ, f, J]^[l] (Measure.dirac b))
    (i := 0) (f := fun z => tanh z / tanh J) (by fun_prop)] at h

/-- **The error of the recursion at one vertex**: the mean gap between the recursions from the two
boundaries, plus the probability that the ball is not a tree, has a limit in `n`. -/
private theorem tendsto_gap_add_not_isTree (hf : Measurable f) (J : ℝ) {c : ℝ≥0} {p : ℕ → I}
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 c)) (i : ∀ n, Fin (n + 1)) (K D : ℝ)
    (l : ℕ) :
    Tendsto (fun n => K * ((∫ G, ∫ ω : Fin (n + 1) → Ω, tanh rec[G, f, J, ω, J, l, i n] / tanh J
            ∂(Measure.pi fun _ => ρ) ∂G(Fin (n + 1), p (n + 1))) -
          ∫ G, ∫ ω : Fin (n + 1) → Ω, tanh rec[G, f, J, ω, 0, l, i n] / tanh J
            ∂(Measure.pi fun _ => ρ) ∂G(Fin (n + 1), p (n + 1))) +
        D * (G(Fin (n + 1), p (n + 1))).real
          {G | ¬(G.induce {w | G.edist (i n) w ≤ l}).IsTree}) atTop
      (𝓝 (K * (∫ z, tanh z / tanh J ∂(𝒯[c, ρ, f, J]^[l] (Measure.dirac J)) -
        ∫ z, tanh z / tanh J ∂(𝒯[c, ρ, f, J]^[l] (Measure.dirac 0))))) := by
  simpa only [mul_zero, add_zero] using
    (((tendsto_integral_boundary (ρ := ρ) hf J J hp i l).sub
      (tendsto_integral_boundary (ρ := ρ) hf J 0 hp i l)).const_mul K).add
      ((tendsto_not_isTree_ball hp i l).const_mul D)

/-- **The two boundaries agree in the limit** of large depth. -/
private theorem tendsto_boundary_gap (hf : Measurable f) (J : ℝ) (c : ℝ≥0) {ν : Measure ℝ}
    [IsProbabilityMeasure ν]
    (h : ∀ b ∈ ({0, J} : Set ℝ), ∀ φ : ℝ → ℝ, (∃ C : ℝ, ∀ x y, Dist.dist (φ x) (φ y) ≤ C) →
      (∃ L, LipschitzWith L φ) → Tendsto (fun l => ∫ z, φ z ∂(𝒯[c, ρ, f, J]^[l]
        (Measure.dirac b))) atTop (𝓝 (∫ z, φ z ∂ν))) :
    Tendsto (fun l => ∫ z, tanh z / tanh J ∂(𝒯[c, ρ, f, J]^[l + 1] (Measure.dirac J)) -
      ∫ z, tanh z / tanh J ∂(𝒯[c, ρ, f, J]^[l + 1] (Measure.dirac 0))) atTop (𝓝 0) := by
  have key : ∀ b ∈ ({0, J} : Set ℝ), Tendsto
      (fun l => ∫ z, tanh z / tanh J ∂(𝒯[c, ρ, f, J]^[l] (Measure.dirac b))) atTop
      (𝓝 (∫ z, tanh z / tanh J ∂ν)) := fun b hb => by
    have := fun l => isProbabilityMeasure_iterate (ρ := ρ) hf c J b l
    have h1 := tendsto_integral_pi_of_lipschitz (α := Unit) (h b hb)
      (g := fun z => tanh (z ()) / tanh J) (by fun_prop) (fun z => abs_tanh_div_le _ _)
    have h2 : ∀ (κ : Measure ℝ) [IsProbabilityMeasure κ],
        ∫ z, tanh (z ()) / tanh J ∂Measure.pi (fun _ : Unit => κ) = ∫ z, tanh z / tanh J ∂κ :=
      fun κ _ => integral_comp_eval (μ := fun _ : Unit => κ) (i := ())
        (f := fun z => tanh z / tanh J) (by fun_prop)
    simpa only [h2] using h1
  simpa using ((key J (by simp)).comp (tendsto_add_atTop_nat 1)).sub
    ((key 0 (by simp)).comp (tendsto_add_atTop_nat 1))

open Classical in
/-- **The mean error of the recursion from the free boundary** at one vertex is at most the mean gap
between the recursions from the two boundaries, plus a constant times the probability that the ball
around the vertex is not a tree. -/
private theorem integral_integral_abs_magnetization_sub_le (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω)
    (hJ : 0 < J) {n : ℕ} (p : I) (l : ℕ) (v : Fin n) :
    ∫ G, ∫ ω : Fin n → Ω,
        |⟪fun x => ((x v : ℤˣ) : ℝ)⟫[G, f, J, ω] - tanh rec[G, f, J, ω, 0, l + 1, v] / tanh J|
          ∂(Measure.pi fun _ => ρ) ∂G(Fin n, p) ≤
      1 * ((∫ G, ∫ ω : Fin n → Ω, tanh rec[G, f, J, ω, J, l + 1, v] / tanh J
            ∂(Measure.pi fun _ => ρ) ∂G(Fin n, p)) -
          ∫ G, ∫ ω : Fin n → Ω, tanh rec[G, f, J, ω, 0, l + 1, v] / tanh J
            ∂(Measure.pi fun _ => ρ) ∂G(Fin n, p)) +
        (1 + 3 / tanh J) * (G(Fin n, p)).real
          {G | ¬(G.induce {w | G.edist v w ≤ (l + 1 : ℕ)}).IsTree} := by
  have habs := abs_tanh_div_tanh_le hJ
  have hi (b : ℝ) (G : SimpleGraph (Fin n)) : Integrable
      (fun ω : Fin n → Ω => tanh rec[G, f, J, ω, b, l + 1, v] / tanh J) (Measure.pi fun _ => ρ) :=
    .of_bound (measurable_tanh_recursion_div hf G J b _ _).aestronglyMeasurable _
      (.of_forall fun _ => habs _)
  rw [← integral_indicator_one (Set.toFinite _).measurableSet]
  refine integral_integral_le_mul_sub_add (fun G ω => abs_nonneg _) (hi J) (hi 0) fun G ω => ?_
  rw [one_mul]
  by_cases hT : (G.induce {w | G.edist v w ≤ (l + 1 : ℕ)}).IsTree
  · have hmem := G.magnetization_mem_Icc_of_isTree hf0 hJ ω l v hT
    rw [Set.indicator_of_notMem (not_not.2 hT), mul_zero, add_zero,
      abs_of_nonneg (sub_nonneg.2 hmem.1)]
    exact sub_le_sub_right hmem.2 _
  · rw [Set.indicator_of_mem hT, Pi.one_apply, mul_one]
    have h1 : |⟪fun x => ((x v : ℤˣ) : ℝ)⟫[G, f, J, ω]| ≤ 1 :=
      abs_integral_count_tilted_le_of_forall _ _ fun x => (abs_unit_intCast _).le
    have h2 := (abs_le.1 (habs rec[G, f, J, ω, J, l + 1, v])).1
    have h3 := habs rec[G, f, J, ω, 0, l + 1, v]
    have h4 : 3 / tanh J = 3 * (1 / tanh J) := by ring
    linarith [abs_sub ⟪fun x => ((x v : ℤˣ) : ℝ)⟫[G, f, J, ω]
      (tanh rec[G, f, J, ω, 0, l + 1, v] / tanh J), (abs_le.1 h3).2]

open Classical in
/-- **Belief propagation is correct on a sparse ferromagnet** (Krzakala–Zdeborová,
Section 4.3.5): if the cavity recursion on Poisson(`c`) messages converges to the same law `ν` from
the free and from the plus boundary, the belief propagation magnetization of a vertex `i n` after
`l + 1` iterations from the free boundary differs from its magnetization in `G(n, p n)` by at most
`ε` in mean, for `n` large and then `l` large. -/
theorem exists_forall_eventually_integral_abs_magnetization_sub_lt (hf : Measurable f)
    (hf0 : ∀ ω, 0 ≤ f ω) (hJ : 0 < J) {c : ℝ≥0} {p : ℕ → I}
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 c)) {ν : Measure ℝ}
    [IsProbabilityMeasure ν]
    (h : ∀ b ∈ ({0, J} : Set ℝ), ∀ φ : ℝ → ℝ, (∃ C : ℝ, ∀ x y, Dist.dist (φ x) (φ y) ≤ C) →
      (∃ L, LipschitzWith L φ) → Tendsto (fun l => ∫ z, φ z ∂(𝒯[c, ρ, f, J]^[l]
        (Measure.dirac b))) atTop (𝓝 (∫ z, φ z ∂ν))) (i : ∀ n, Fin (n + 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, ∀ l ≥ L, ∀ᶠ n in atTop, ∫ G, ∫ ω : Fin (n + 1) → Ω,
        |⟪fun x => ((x (i n) : ℤˣ) : ℝ)⟫[G, f, J, ω] -
            tanh rec[G, f, J, ω, 0, l + 1, i n] / tanh J|
          ∂(Measure.pi fun _ => ρ) ∂G(Fin (n + 1), p (n + 1)) < ε := by
  obtain ⟨L, hL⟩ := eventually_atTop.1
    (((tendsto_boundary_gap (ρ := ρ) hf J c h).const_mul 1).eventually_lt_const
      ((mul_zero (1 : ℝ)).trans_lt hε))
  refine ⟨L, fun l hl => ?_⟩
  filter_upwards [(tendsto_gap_add_not_isTree (ρ := ρ) hf J hp i 1 (1 + 3 / tanh J)
    (l + 1)).eventually_lt_const (hL l hl)] with n hn
  exact (integral_integral_abs_magnetization_sub_le hf hf0 hJ _ l (i n)).trans_lt hn

open Classical in
/-- **The magnetizations of a sparse ferromagnet become i.i.d.** (Krzakala–Zdeborová,
Section 4.3): if the cavity recursion on Poisson(`c`) messages converges to the same law `ν` from
the free and from the plus boundary, then in `G(n, p n)` with `n p n → c` the magnetizations of
finitely many distinct vertices converge in law to independent copies of `tanh z / tanh J`,
`z ∼ ν`. -/
theorem tendsto_integral_magnetization_binomialRandom (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω)
    (hJ : 0 < J) {c : ℝ≥0} {p : ℕ → I} (hp : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 c))
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : ∀ b ∈ ({0, J} : Set ℝ), ∀ φ : ℝ → ℝ, (∃ C : ℝ, ∀ x y, Dist.dist (φ x) (φ y) ≤ C) →
      (∃ L, LipschitzWith L φ) → Tendsto (fun l => ∫ z, φ z ∂(𝒯[c, ρ, f, J]^[l]
        (Measure.dirac b))) atTop (𝓝 (∫ z, φ z ∂ν)))
    {m : ℕ} (e : ∀ n, Fin m → Fin (n + 1)) (he : ∀ᶠ n in atTop, Injective (e n))
    {Φ : (Fin m → ℝ) → ℝ} {K : ℝ≥0} (hΦ : LipschitzWith K Φ) {C : ℝ} (hC : ∀ y, |Φ y| ≤ C) :
    Tendsto (fun n => ∫ G, ∫ ω : Fin (n + 1) → Ω,
        Φ (fun j => ⟪fun x => ((x (e n j) : ℤˣ) : ℝ)⟫[G, f, J, ω])
          ∂(Measure.pi fun _ => ρ) ∂G(Fin (n + 1), p (n + 1))) atTop
      (𝓝 (∫ z, Φ (fun j => tanh (z j) / tanh J) ∂Measure.pi fun _ : Fin m => ν)) := by
  have hΦT : Continuous fun z : Fin m → ℝ => Φ fun j => tanh (z j) / tanh J :=
    hΦ.continuous.comp (by fun_prop)
  have hit := fun b l => isProbabilityMeasure_iterate (ρ := ρ) hf c J b l
  have h3 := (tendsto_integral_pi_of_lipschitz (h 0 (Set.mem_insert _ _)) hΦT
    fun _ => hC _).comp (tendsto_add_atTop_nat 1)
  refine tendsto_iff_dist_tendsto_zero.2 (tendsto_dist_of_tendsto_dist_of_forall_dist_le
    (p := atTop) (a := fun l n => ∫ G, ∫ ω : Fin (n + 1) → Ω,
      Φ (fun j => tanh rec[G, f, J, ω, 0, l + 1, e n j] / tanh J)
        ∂(Measure.pi fun _ => ρ) ∂G(Fin (n + 1), p (n + 1)))
    (b := fun l => ∫ z, Φ (fun j => tanh (z j) / tanh J)
      ∂Measure.pi fun _ : Fin m => 𝒯[c, ρ, f, J]^[l + 1] (Measure.dirac 0))
    (.of_forall fun l => tendsto_iff_dist_tendsto_zero.1 <|
      tendsto_integral_selfAvoidingRecursion_binomialRandom (ρ := ρ) (m₀ := 0)
        (measurable_cavityNode hf J) hp e he (l + 1) hΦT.measurable fun _ => hC _)
    (fun ε hε => ?_) h3)
  -- the magnetizations are close to the recursions from the free boundary, in mean
  have hKm : 0 < (K : ℝ) * m + 1 := by positivity
  choose L hL using fun j => exists_forall_eventually_integral_abs_magnetization_sub_lt hf hf0 hJ
    hp h (fun n => e n j) (div_pos hε hKm)
  filter_upwards [eventually_all.2 fun j => eventually_ge_atTop (L j)] with l hl
  filter_upwards [eventually_all.2 fun j => hL j l (hl j)] with n hn
  have hM (G : SimpleGraph (Fin (n + 1))) (j : Fin m) :
      Measurable fun ω : Fin (n + 1) → Ω => ⟪fun x => ((x (e n j) : ℤˣ) : ℝ)⟫[G, f, J, ω] :=
    measurable_integral_tilted_fields hf J G _
  have hB (G : SimpleGraph (Fin (n + 1))) (j : Fin m) :=
    measurable_tanh_recursion_div hf G J 0 (l + 1) (e n j)
  have hi {X : (Fin (n + 1) → Ω) → Fin m → ℝ} (hX : ∀ j, Measurable fun ω => X ω j) :
      Integrable (fun ω => Φ (X ω)) (Measure.pi fun _ => ρ) :=
    .of_bound (hΦ.continuous.measurable.comp (.of_eval hX)).aestronglyMeasurable C
      (.of_forall fun _ => hC _)
  rw [_root_.dist_comm, Real.dist_eq]
  refine (abs_integral_integral_comp_sub_le hΦ (fun G => hi (hM G)) (fun G => hi (hB G))
    fun G j => ?_).trans ?_
  · refine .of_bound ((hM G j).sub (hB G j)).norm.aestronglyMeasurable (1 + 1 / tanh J)
      (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans (add_le_add (abs_integral_count_tilted_le_of_forall _ _
      fun x => (abs_unit_intCast _).le) (abs_tanh_div_tanh_le hJ _))
  · calc _ ≤ (K : ℝ) * ∑ _ : Fin m, ε / (K * m + 1) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => (hn j).le) K.coe_nonneg
      _ = K * m / (K * m + 1) * ε := by simp; ring
      _ ≤ ε := mul_le_of_le_one_left hε.le ((div_le_one hKm).2 (le_add_of_nonneg_right zero_le_one))

open Classical in
/-- **Correlations vanish in a sparse ferromagnet** (Krzakala–Zdeborová, Section 4.3): under the
same condition on the cavity recursion, the covariance of two distinct spins of `G(n, p n)`, which
is nonnegative, tends to `0` in mean. -/
theorem tendsto_integral_covariance_binomialRandom (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω)
    (hJ : 0 < J) {c : ℝ≥0} {p : ℕ → I} (hp : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 c))
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : ∀ b ∈ ({0, J} : Set ℝ), ∀ φ : ℝ → ℝ, (∃ C : ℝ, ∀ x y, Dist.dist (φ x) (φ y) ≤ C) →
      (∃ L, LipschitzWith L φ) → Tendsto (fun l => ∫ z, φ z ∂(𝒯[c, ρ, f, J]^[l]
        (Measure.dirac b))) atTop (𝓝 (∫ z, φ z ∂ν)))
    (i k : ∀ n, Fin (n + 1)) (hik : ∀ᶠ n in atTop, i n ≠ k n) :
    Tendsto (fun n => ∫ G, ∫ ω : Fin (n + 1) → Ω,
        (⟪fun x => ((x (i n) : ℤˣ) : ℝ) * ((x (k n) : ℤˣ) : ℝ)⟫[G, f, J, ω] -
          ⟪fun x => ((x (i n) : ℤˣ) : ℝ)⟫[G, f, J, ω] *
            ⟪fun x => ((x (k n) : ℤˣ) : ℝ)⟫[G, f, J, ω])
          ∂(Measure.pi fun _ => ρ) ∂G(Fin (n + 1), p (n + 1))) atTop (𝓝 0) := by
  have htJ : 0 < tanh J := Real.tanh_pos_iff.2 hJ
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨l, hl⟩ := (((tendsto_boundary_gap (ρ := ρ) hf J c h).const_mul 2).eventually_lt_const
    ((mul_zero (2 : ℝ)).trans_lt hε)).exists
  set D : ℝ := 2 + 4 / tanh J with hD
  have hD0 : 0 ≤ D := by positivity
  have hi (n : ℕ) (b : ℝ) (G : SimpleGraph (Fin (n + 1))) : Integrable
      (fun ω : Fin (n + 1) → Ω => tanh rec[G, f, J, ω, b, l + 1, i n] / tanh J)
      (Measure.pi fun _ => ρ) :=
    .of_bound (measurable_tanh_recursion_div hf G J b _ _).aestronglyMeasurable _
      (.of_forall fun _ => abs_tanh_div_tanh_le hJ _)
  -- the graphs on which the sandwich applies fail to have small probability
  have herr := (tendsto_gap_add_not_isTree (ρ := ρ) hf J hp i 2 D (l + 1)).add
    ((tendsto_binomialRandom_real_edist_le (by simpa using tendsto_add_atTop_nat 1)
      (eventually_card_mul_le hp) i k hik (l + 1)).const_mul D)
  rw [mul_zero, add_zero] at herr
  filter_upwards [herr.eventually_lt_const hl] with n hn
  -- Griffiths' inequality: the covariance is nonnegative
  have hgks (G : SimpleGraph (Fin (n + 1))) (ω : Fin (n + 1) → Ω) :=
    G.integral_spin_mul_integral_spin_le (h := fun w => f (ω w)) (J := fun _ => J)
      (fun w => hf0 _) (fun _ _ => hJ.le) (i n) (k n)
  rw [Real.dist_0_eq_abs, abs_of_nonneg
    (integral_nonneg fun G => integral_nonneg fun ω => sub_nonneg.2 (hgks G ω))]
  refine lt_of_le_of_lt ?_ hn
  simp only [add_assoc, ← mul_add, ← integral_indicator_one (Set.toFinite _).measurableSet]
  rw [← integral_add .of_finite .of_finite]
  refine integral_integral_le_mul_sub_add (fun G ω => sub_nonneg.2 (hgks G ω)) (hi n J) (hi n 0)
    fun G ω => ?_
  have h0 {s : Set (SimpleGraph (Fin (n + 1)))} :
      0 ≤ s.indicator (1 : SimpleGraph (Fin (n + 1)) → ℝ) G :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have h1 {s : Set (SimpleGraph (Fin (n + 1)))} (hs : G ∈ s) :
      s.indicator (1 : SimpleGraph (Fin (n + 1)) → ℝ) G = 1 := Set.indicator_of_mem hs _
  by_cases hT : (G.induce {w | G.edist (i n) w ≤ (l + 1 : ℕ)}).IsTree
  · by_cases hfar : G.edist (i n) (k n) ≤ (l + 1 : ℕ)
    · refine (G.covariance_le_two_mul_sub_add hJ ω l (i n) (k n)).trans
        (add_le_add le_rfl (le_mul_of_one_le_right hD0 ?_))
      exact le_add_of_nonneg_of_le h0 (h1 (by exact hfar)).ge
    · exact (G.covariance_le_of_isTree hf0 hJ ω l hT hfar).trans
        (le_add_of_nonneg_right (mul_nonneg hD0 (add_nonneg h0 h0)))
  · refine (G.covariance_le_two_mul_sub_add hJ ω l (i n) (k n)).trans
      (add_le_add le_rfl (le_mul_of_one_le_right hD0 ?_))
    exact le_add_of_le_of_nonneg (h1 (by exact hT)).ge h0

/-- **Positive fields satisfy the hypothesis**: if the fields are bounded below by a positive
constant, the cavity recursion has an invariant law on `[0, J]`, to which it converges from both
boundaries, at every temperature and every mean degree. So the theorems above apply. -/
theorem exists_isFixedPt_tendsto_iterate_of_pos (hf : Measurable f) {hmin : ℝ} (hmin0 : 0 < hmin)
    (hfmin : ∀ ω, hmin ≤ f ω) (hJ : 0 < J) (c : ℝ≥0) :
    ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν), ν (Set.Icc 0 J) = 1 ∧
      IsFixedPt 𝒯[c, ρ, f, J] ν ∧ ∀ b ∈ ({0, J} : Set ℝ), ∀ φ : ℝ → ℝ,
        (∃ C : ℝ, ∀ x y, Dist.dist (φ x) (φ y) ≤ C) → (∃ L, LipschitzWith L φ) →
          Tendsto (fun l => ∫ z, φ z ∂(𝒯[c, ρ, f, J]^[l] (Measure.dirac b))) atTop
            (𝓝 (∫ z, φ z ∂ν)) := by
  set ρ' := (poissonMeasure c).prod ρ with hρ'
  have hfm : Measurable fun q : ℕ × Ω => f q.2 := hf.comp measurable_snd
  have hd : ∫⁻ q : ℕ × Ω, (q.1 : ℝ≥0∞) ∂ρ' ≠ ∞ := by
    rw [hρ', lintegral_prod _ (by fun_prop)]
    simp [TauCeti.Probability.lintegral_natCast_poissonMeasure]
  obtain ⟨ν, ⟨⟨hν, hνI⟩, hfix⟩, -⟩ := existsUnique_isFixedPt_ferromagnet (ρ := ρ')
    (h := fun q => f q.2) (d := Prod.fst) hJ hmin0 hfm (fun q => hfmin q.2) measurable_fst hd
  refine ⟨ν, hν, hνI, hfix, fun b hb φ ⟨C, hC⟩ ⟨L, hL⟩ => ?_⟩
  have hbI : Measure.dirac b (Set.Icc 0 J) = 1 := by
    refine Measure.dirac_apply_of_mem ?_
    rcases hb with rfl | rfl
    exacts [⟨le_rfl, hJ.le⟩, ⟨hJ.le, le_rfl⟩]
  have hint : ∀ (κ : Measure ℝ) [IsProbabilityMeasure κ], Integrable φ κ := fun κ _ => by
    refine .of_bound hL.continuous.aestronglyMeasurable (‖φ 0‖ + C) (.of_forall fun x => ?_)
    refine (norm_le_norm_add_norm_sub' (φ x) (φ 0)).trans (add_le_add le_rfl ?_)
    rw [← dist_eq_norm]
    exact hC _ _
  have := fun l => isProbabilityMeasure_iterate (ρ := ρ) hf c J b l
  exact tendsto_integral_of_tendsto_transportCost
    (tendsto_transportCost_iterate_ferromagnet (ρ := ρ') (h := fun q => f q.2) (d := Prod.fst) hJ
      hmin0 hfm (fun q => hfmin q.2) measurable_fst hbI hνI hfix) hL (fun l => hint _)
    (hint _)


open Classical in
/-- **Belief propagation is correct on a sparse ferromagnet with positive fields**
(Krzakala–Zdeborová, Section 4.3.5): if the fields are bounded below by a positive constant, the
belief propagation magnetization of a vertex after `l + 1` iterations differs from its
magnetization in `G(n, p n)` by at most `ε` in mean, for `n` large and then `l` large. This is
`exists_forall_eventually_integral_abs_magnetization_sub_lt` with its hypothesis on the cavity
recursion proved by `exists_isFixedPt_tendsto_iterate_of_pos`. -/
theorem exists_forall_eventually_integral_abs_magnetization_sub_lt_of_pos (hf : Measurable f)
    {hmin : ℝ} (hmin0 : 0 < hmin) (hfmin : ∀ ω, hmin ≤ f ω) (hJ : 0 < J) {c : ℝ≥0} {p : ℕ → I}
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 c)) (i : ∀ n, Fin (n + 1)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ L : ℕ, ∀ l ≥ L, ∀ᶠ n in atTop, ∫ G, ∫ ω : Fin (n + 1) → Ω,
        |⟪fun x => ((x (i n) : ℤˣ) : ℝ)⟫[G, f, J, ω] -
            tanh rec[G, f, J, ω, 0, l + 1, i n] / tanh J|
          ∂(Measure.pi fun _ => ρ) ∂G(Fin (n + 1), p (n + 1)) < ε := by
  obtain ⟨ν, hν, -, -, h⟩ := exists_isFixedPt_tendsto_iterate_of_pos (ρ := ρ) hf hmin0 hfmin hJ c
  exact exists_forall_eventually_integral_abs_magnetization_sub_lt hf
    (fun ω => hmin0.le.trans (hfmin ω)) hJ hp h i hε

end SimpleGraph

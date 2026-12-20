/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Combinatorics.SparseLocalLimit
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.SumCountable
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.CavityPopulation
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.FerromagneticCavity
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingRecursionBounds
public import LeanMachineLearning.ForMathlib.Topology.UniformSpace.LimitInterchange
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Measure.Portmanteau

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

* `SimpleGraph.tendsto_integral_magnetization_binomialRandom`;
* `SimpleGraph.tendsto_integral_covariance_binomialRandom`;
* `SimpleGraph.exists_isFixedPt_tendsto_iterate_of_pos`: the hypothesis of the two theorems holds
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
  have htJ : 0 < tanh J := Real.tanh_pos hJ
  rw [G.tanh_selfAvoidingRecursion_succ (fun w => f (ω w)),
    G.tanh_selfAvoidingRecursion_succ (fun w => f (ω w)), mul_div_cancel_left₀ _ htJ.ne',
    mul_div_cancel_left₀ _ htJ.ne']
  refine ⟨G.tanh_le_integral_tilted_isingEnergy (h := fun w => f (ω w)) (fun w => hf0 _) hJ.le l v
    hT, ?_⟩
  have := G.integral_tilted_isingEnergy_mul_le_tanh (h := fun w => f (ω w)) (fun w => hf0 _) hJ.le
    l v hT (φ := fun _ => 1) (fun _ _ _ => rfl) fun _ => zero_le_one
  simpa [isProbabilityMeasure_tilted (μ := Measure.count) (f := G.isingEnergy
    (fun w => f (ω w)) fun _ => J) Integrable.of_finite] using this

/-- The ball of radius `ℓ` around a vertex of a sparse random graph is rarely not a tree. -/
private theorem tendsto_not_isTree_ball {p : ℕ → I} {c : ℝ≥0}
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 c)) {m : ℕ}
    (e : ∀ n, Fin m → Fin (n + 1)) (j : Fin m) (ℓ : ℕ) :
    Tendsto (fun n => (G(Fin (n + 1), p (n + 1))).real
      {G | ¬(G.induce {w | G.edist (e n j) w ≤ ℓ}).IsTree}) atTop (𝓝 0) := by
  refine tendsto_binomialRandom_not_isTree_ball (p := fun n => p (n + 1)) (c := c + 1) ?_
    (fun n => e n j) ℓ
  filter_upwards [(hp.comp (tendsto_add_atTop_nat 1)).eventually_le_const
    (lt_add_one (c : ℝ))] with n hn
  refine le_trans ?_ hn
  exact mul_le_mul_of_nonneg_right (by simp) (p (n + 1)).2.1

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
  simpa only [abs_of_pos (Real.tanh_pos hJ)] using abs_tanh_div_le x (tanh J)

private theorem measurable_tanh_recursion_div (hf : Measurable f) {V : Type*} [Fintype V]
    (G : SimpleGraph V) (J b : ℝ) (l : ℕ) (v : V) :
    Measurable fun ω : V → Ω => tanh rec[G, f, J, ω, b, l, v] / tanh J :=
  (by fun_prop : Measurable fun y : ℝ => tanh y / tanh J).comp
    (measurable_recursion hf G J b l v)

/-- The expected value of the recursion from the boundary `b` converges as `n → ∞`. -/
private theorem tendsto_integral_boundary (hf : Measurable f) (J b : ℝ) {c : ℝ≥0} {p : ℕ → I}
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 c)) {m : ℕ} (e : ∀ n, Fin m → Fin (n + 1))
    (he : ∀ᶠ n in atTop, Injective (e n)) (j : Fin m) (l : ℕ) :
    Tendsto (fun n => ∫ G, ∫ ω : Fin (n + 1) → Ω, tanh rec[G, f, J, ω, b, l, e n j] / tanh J
        ∂(Measure.pi fun _ => ρ) ∂G(Fin (n + 1), p (n + 1))) atTop
      (𝓝 (∫ z, tanh z / tanh J ∂(𝒯[c, ρ, f, J]^[l] (Measure.dirac b)))) := by
  have := isProbabilityMeasure_iterate (ρ := ρ) hf c J b l
  have h := tendsto_integral_selfAvoidingRecursion_binomialRandom (ρ := ρ) (m₀ := b)
    (measurable_cavityNode hf J) hp e he l (Φ := fun y => tanh (y j) / tanh J)
    (by fun_prop) (fun y => abs_tanh_div_le _ _)
  rwa [integral_comp_eval (μ := fun _ : Fin m => 𝒯[c, ρ, f, J]^[l] (Measure.dirac b))
    (i := j) (f := fun z => tanh z / tanh J) (by fun_prop)] at h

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
/-- **The bracket error of the recursion**: the mean gap between the recursions from the two
boundaries, plus the probability that a ball is not a tree, has a limit in `n`. -/
private theorem tendsto_integral_integral_bracket (hf : Measurable f) (hJ : 0 < J) {c : ℝ≥0}
    {p : ℕ → I} (hp : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 c)) {m : ℕ}
    (e : ∀ n, Fin m → Fin (n + 1)) (he : ∀ᶠ n in atTop, Injective (e n)) (K D : ℝ) (l : ℕ) :
    Tendsto (fun n => ∫ G, ∫ ω : Fin (n + 1) → Ω,
        (K * ∑ j, (tanh rec[G, f, J, ω, J, l + 1, e n j] / tanh J -
            tanh rec[G, f, J, ω, 0, l + 1, e n j] / tanh J) +
          D * ∑ j, {G : SimpleGraph (Fin (n + 1)) |
            ¬(G.induce {w | G.edist (e n j) w ≤ (l + 1 : ℕ)}).IsTree}.indicator 1 G)
        ∂(Measure.pi fun _ => ρ) ∂G(Fin (n + 1), p (n + 1))) atTop
      (𝓝 (K * m * (∫ z, tanh z / tanh J ∂(𝒯[c, ρ, f, J]^[l + 1] (Measure.dirac J)) -
        ∫ z, tanh z / tanh J ∂(𝒯[c, ρ, f, J]^[l + 1] (Measure.dirac 0))))) := by
  have htJ : 0 < tanh J := Real.tanh_pos hJ
  set B : (n : ℕ) → SimpleGraph (Fin (n + 1)) → (Fin (n + 1) → Ω) → Fin m → ℝ :=
    fun n G ω j => tanh rec[G, f, J, ω, 0, l + 1, e n j] / tanh J with hB
  set U : (n : ℕ) → SimpleGraph (Fin (n + 1)) → (Fin (n + 1) → Ω) → Fin m → ℝ :=
    fun n G ω j => tanh rec[G, f, J, ω, J, l + 1, e n j] / tanh J with hU
  set bad : (n : ℕ) → Fin m → Set (SimpleGraph (Fin (n + 1))) :=
    fun n j => {G | ¬(G.induce {w | G.edist (e n j) w ≤ (l + 1 : ℕ)}).IsTree} with hbad
  have hBm : ∀ n G j, Measurable fun ω => B n G ω j := fun n G j =>
    measurable_tanh_recursion_div hf G J 0 _ _
  have hUm : ∀ n G j, Measurable fun ω => U n G ω j := fun n G j =>
    measurable_tanh_recursion_div hf G J J _ _
  set H : (n : ℕ) → SimpleGraph (Fin (n + 1)) → (Fin (n + 1) → Ω) → ℝ := fun n G ω =>
    K * (∑ j, (U n G ω j - B n G ω j)) + D * ∑ j, (bad n j).indicator 1 G with hH
  have herr : Tendsto (fun n =>
      ∫ G, ∫ ω, H n G ω ∂(Measure.pi fun _ => ρ) ∂G(Fin (n + 1), p (n + 1))) atTop
      (𝓝 (K * m * (∫ z, tanh z / tanh J ∂(𝒯[c, ρ, f, J]^[l + 1] (Measure.dirac J)) -
        ∫ z, tanh z / tanh J ∂(𝒯[c, ρ, f, J]^[l + 1] (Measure.dirac 0))))) := by
    have hint : ∀ {n : ℕ} {g : (Fin (n + 1) → Ω) → ℝ}, Measurable g → (∀ ω, |g ω| ≤ 1 / tanh J) →
        Integrable g (Measure.pi fun _ => ρ) := fun hg hgC =>
      .of_bound hg.aestronglyMeasurable _ (.of_forall hgC)
    have habs : ∀ x, |tanh x / tanh J| ≤ 1 / tanh J := abs_tanh_div_tanh_le hJ
    have heq : ∀ n, ∫ G, ∫ ω, H n G ω ∂(Measure.pi fun _ => ρ) ∂G(Fin (n + 1), p (n + 1)) =
        K * ∑ j, ((∫ G, ∫ ω, U n G ω j ∂(Measure.pi fun _ => ρ) ∂G(Fin (n + 1), p (n + 1))) -
            ∫ G, ∫ ω, B n G ω j ∂(Measure.pi fun _ => ρ) ∂G(Fin (n + 1), p (n + 1))) +
          D * ∑ j, (G(Fin (n + 1), p (n + 1))).real (bad n j) := fun n => by
      have hUi : ∀ G j, Integrable (fun ω => U n G ω j) (Measure.pi fun _ => ρ) := fun G j =>
        hint (hUm n G j) fun _ => habs _
      have hBi : ∀ G j, Integrable (fun ω => B n G ω j) (Measure.pi fun _ => ρ) := fun G j =>
        hint (hBm n G j) fun _ => habs _
      have hin : ∀ G, ∫ ω, H n G ω ∂(Measure.pi fun _ => ρ) =
          K * ∑ j, ((∫ ω, U n G ω j ∂(Measure.pi fun _ => ρ)) -
              ∫ ω, B n G ω j ∂(Measure.pi fun _ => ρ)) +
            D * ∑ j, (bad n j).indicator 1 G := fun G => by
        have hUB : ∀ j, Integrable (fun ω => U n G ω j - B n G ω j) (Measure.pi fun _ => ρ) :=
          fun j => (hUi G j).sub (hBi G j)
        simp only [hH]
        rw [integral_add ((integrable_finsetSum _ fun j _ => hUB j).const_mul _)
          (integrable_const _), integral_const_mul, integral_finsetSum _ fun j _ => hUB j,
          integral_const, probReal_univ, one_smul]
        congr 2
        exact sum_congr rfl fun j _ => integral_sub (hUi G j) (hBi G j)
      simp only [hin]
      rw [integral_add .of_finite .of_finite, integral_const_mul, integral_const_mul,
        integral_finsetSum _ fun _ _ => .of_finite, integral_finsetSum _ fun _ _ => .of_finite]
      congr 2
      · exact sum_congr rfl fun j _ => integral_sub .of_finite .of_finite
      · exact sum_congr rfl fun j _ => integral_indicator_one (Set.toFinite _).measurableSet
    simp only [heq]
    have h1 := tendsto_finsetSum univ fun j (_ : j ∈ univ) =>
      (tendsto_integral_boundary (ρ := ρ) hf J J hp e he j (l + 1)).sub
        (tendsto_integral_boundary (ρ := ρ) hf J 0 hp e he j (l + 1))
    have h2 := tendsto_finsetSum univ fun j (_ : j ∈ univ) =>
      tendsto_not_isTree_ball hp e j (l + 1)
    convert (h1.const_mul (K : ℝ)).add (h2.const_mul D) using 2
    rw [sum_const_zero, mul_zero, add_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_assoc]
  exact herr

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
  have htJ : 0 < tanh J := Real.tanh_pos hJ
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hΦm := hΦ.continuous.measurable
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
  -- the error of replacing the magnetizations by the recursions from the free boundary
  set D : ℝ := 2 * C + K * (m * (2 / tanh J)) with hD
  have hD0 : 0 ≤ D := by positivity
  have hgap := (tendsto_boundary_gap (ρ := ρ) hf J c h).const_mul (K * m : ℝ)
  rw [mul_zero] at hgap
  filter_upwards [hgap.eventually_lt_const hε] with l hl
  set B : (n : ℕ) → SimpleGraph (Fin (n + 1)) → (Fin (n + 1) → Ω) → Fin m → ℝ :=
    fun n G ω j => tanh rec[G, f, J, ω, 0, l + 1, e n j] / tanh J with hB
  set U : (n : ℕ) → SimpleGraph (Fin (n + 1)) → (Fin (n + 1) → Ω) → Fin m → ℝ :=
    fun n G ω j => tanh rec[G, f, J, ω, J, l + 1, e n j] / tanh J with hU
  set bad : (n : ℕ) → Fin m → Set (SimpleGraph (Fin (n + 1))) :=
    fun n j => {G | ¬(G.induce {w | G.edist (e n j) w ≤ (l + 1 : ℕ)}).IsTree} with hbad
  have hBU : ∀ n G ω j, |U n G ω j - B n G ω j| ≤ 2 / tanh J := fun n G ω j => by
    refine (abs_sub _ _).trans ?_
    calc _ ≤ 1 / tanh J + 1 / tanh J :=
          add_le_add (abs_tanh_div_tanh_le hJ _) (abs_tanh_div_tanh_le hJ _)
      _ = 2 / tanh J := by ring
  have hBm : ∀ n G j, Measurable fun ω => B n G ω j := fun n G j =>
    measurable_tanh_recursion_div hf G J 0 _ _
  have hUm : ∀ n G j, Measurable fun ω => U n G ω j := fun n G j =>
    measurable_tanh_recursion_div hf G J J _ _
  set H : (n : ℕ) → SimpleGraph (Fin (n + 1)) → (Fin (n + 1) → Ω) → ℝ := fun n G ω =>
    K * (∑ j, (U n G ω j - B n G ω j)) + D * ∑ j, (bad n j).indicator 1 G with hH
  have hsum : ∀ n G ω, |∑ j, (U n G ω j - B n G ω j)| ≤ m * (2 / tanh J) := fun n G ω =>
    (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum fun j _ => hBU n G ω j).trans_eq (by simp)
  have hind : ∀ n (G : SimpleGraph (Fin (n + 1))),
      0 ≤ ∑ j, (bad n j).indicator (1 : SimpleGraph (Fin (n + 1)) → ℝ) G ∧
        ∑ j, (bad n j).indicator (1 : SimpleGraph (Fin (n + 1)) → ℝ) G ≤ m := fun n G => by
    refine ⟨sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _, ?_⟩
    refine (sum_le_sum fun j _ => Set.indicator_le_self' (fun _ _ => zero_le_one) G).trans_eq ?_
    simp
  have herr := tendsto_integral_integral_bracket (ρ := ρ) hf hJ hp e he (K : ℝ) D l
  filter_upwards [herr.eventually_lt_const hl] with n hn
  refine le_trans ?_ hn.le
  rw [_root_.dist_comm, Real.dist_eq]
  refine abs_integral_integral_sub_le (ρ := ρ) (p (n + 1)) (H := H n)
    (C := C + (K * (m * (2 / tanh J)) + D * m))
    (fun G => hΦm.comp (.of_eval fun j => G.measurable_integral_tilted_isingEnergy
      (h := fun (ω : Fin (n + 1) → Ω) w => f (ω w)) (fun w => hf.comp (measurable_pi_apply w))
      (fun _ => J) _))
    (fun G => hΦm.comp (.of_eval fun j => hBm n G j))
    (fun G => (((Finset.measurable_sum _ fun j _ => (hUm n G j).sub (hBm n G j)).const_mul
      _).add_const _)) (fun G ω => (hC _).trans (le_add_of_nonneg_right (by positivity)))
    (fun G ω => (hC _).trans (le_add_of_nonneg_right (by positivity))) (fun G ω => ?_)
    fun G ω => ?_
  · refine (abs_add_le _ _).trans (le_add_of_nonneg_of_le hC0 (add_le_add ?_ ?_))
    · rw [abs_mul, NNReal.abs_eq]
      exact mul_le_mul_of_nonneg_left (hsum n G ω) K.coe_nonneg
    · rw [abs_of_nonneg (mul_nonneg hD0 (hind n G).1)]
      exact mul_le_mul_of_nonneg_left (hind n G).2 hD0
  set M : Fin m → ℝ := fun j => ⟪fun x => ((x (e n j) : ℤˣ) : ℝ)⟫[G, f, J, ω] with hM
  by_cases hgood : ∀ j, G ∉ bad n j
  · have hmem : ∀ j, M j ∈ Set.Icc (B n G ω j) (U n G ω j) := fun j =>
      G.magnetization_mem_Icc_of_isTree hf0 hJ ω l (e n j) (not_not.1 (hgood j))
    have h0 : ∀ j, 0 ≤ U n G ω j - B n G ω j := fun j =>
      sub_nonneg.2 ((hmem j).1.trans (hmem j).2)
    have hdist : Dist.dist M (B n G ω) ≤ ∑ j, (U n G ω j - B n G ω j) := by
      refine (dist_pi_le_iff (sum_nonneg fun j _ => h0 j)).2 fun j => ?_
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hmem j).1)]
      exact (sub_le_sub_right (hmem j).2 _).trans
        (single_le_sum (fun j _ => h0 j) (mem_univ j))
    have h1 := (hΦ.dist_le_mul M (B n G ω)).trans (mul_le_mul_of_nonneg_left hdist K.2)
    rw [Real.dist_eq] at h1
    exact h1.trans (le_add_of_nonneg_right (mul_nonneg hD0 (hind n G).1))
  · obtain ⟨j, hj⟩ := not_forall.1 hgood
    have h1 : 1 ≤ ∑ j, (bad n j).indicator (1 : SimpleGraph (Fin (n + 1)) → ℝ) G := by
      refine le_trans ?_ (single_le_sum
        (fun j _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) (mem_univ j))
      rw [Set.indicator_of_mem (not_not.1 hj)]
    have h2 := (abs_le.1 (hsum n G ω)).1
    calc |Φ M - Φ (B n G ω)| ≤ C + C := (abs_sub _ _).trans (add_le_add (hC _) (hC _))
      _ = K * -(m * (2 / tanh J)) + D * 1 := by rw [hD]; ring
      _ ≤ H n G ω := add_le_add (mul_le_mul_of_nonneg_left h2 K.2)
          (mul_le_mul_of_nonneg_left h1 hD0)

open Classical in
/-- **Belief propagation is correct on a sparse ferromagnet** (Krzakala–Zdeborová,
Section 4.3.5): under the same condition on the cavity recursion, the belief propagation
magnetization of a vertex after `l + 1` iterations from the free boundary differs from its
magnetization in `G(n, p n)` by at most `ε` in mean, for `n` large and then `l` large. -/
theorem exists_forall_eventually_integral_abs_magnetization_sub_lt (hf : Measurable f)
    (hf0 : ∀ ω, 0 ≤ f ω) (hJ : 0 < J) {c : ℝ≥0} {p : ℕ → I}
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 c)) {ν : Measure ℝ}
    [IsProbabilityMeasure ν]
    (h : ∀ b ∈ ({0, J} : Set ℝ), ∀ φ : ℝ → ℝ, (∃ C : ℝ, ∀ x y, Dist.dist (φ x) (φ y) ≤ C) →
      (∃ L, LipschitzWith L φ) → Tendsto (fun l => ∫ z, φ z ∂(𝒯[c, ρ, f, J]^[l]
        (Measure.dirac b))) atTop (𝓝 (∫ z, φ z ∂ν))) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, ∀ l ≥ L, ∀ᶠ n in atTop, ∫ G, ∫ ω : Fin (n + 1) → Ω,
        |⟪fun x => ((x 0 : ℤˣ) : ℝ)⟫[G, f, J, ω] - tanh rec[G, f, J, ω, 0, l + 1, 0] / tanh J|
          ∂(Measure.pi fun _ => ρ) ∂G(Fin (n + 1), p (n + 1)) < ε := by
  have htJ : 0 < tanh J := Real.tanh_pos hJ
  obtain ⟨L, hL⟩ := eventually_atTop.1
    ((tendsto_boundary_gap (ρ := ρ) hf J c h).eventually_lt_const (half_pos hε))
  refine ⟨L, fun l hl => ?_⟩
  set e : ∀ n : ℕ, Fin 1 → Fin (n + 1) := fun n _ => 0 with he_def
  have he : ∀ᶠ n in atTop, Injective (e n) := .of_forall fun n a b _ => Subsingleton.elim a b
  set D : ℝ := 1 + 3 / tanh J with hD
  have herr := tendsto_integral_integral_bracket (ρ := ρ) hf hJ hp e he 1 D l
  have hlim : 1 * ((1 : ℕ) : ℝ) * (∫ z, tanh z / tanh J ∂(𝒯[c, ρ, f, J]^[l + 1]
      (Measure.dirac J)) -
        ∫ z, tanh z / tanh J ∂(𝒯[c, ρ, f, J]^[l + 1] (Measure.dirac 0))) < ε := by
    rw [Nat.cast_one]
    linarith [hL l hl]
  filter_upwards [herr.eventually_lt_const hlim] with n hn
  refine lt_of_le_of_lt ?_ hn
  set B : (G : SimpleGraph (Fin (n + 1))) → (Fin (n + 1) → Ω) → ℝ :=
    fun G ω => tanh rec[G, f, J, ω, 0, l + 1, 0] / tanh J with hB
  set U : (G : SimpleGraph (Fin (n + 1))) → (Fin (n + 1) → Ω) → ℝ :=
    fun G ω => tanh rec[G, f, J, ω, J, l + 1, 0] / tanh J with hU
  set M : (G : SimpleGraph (Fin (n + 1))) → (Fin (n + 1) → Ω) → ℝ :=
    fun G ω => ⟪fun x => ((x 0 : ℤˣ) : ℝ)⟫[G, f, J, ω] with hM
  set bad : Set (SimpleGraph (Fin (n + 1))) :=
    {G | ¬(G.induce {w | G.edist 0 w ≤ (l + 1 : ℕ)}).IsTree} with hbad
  have habs : ∀ x, |tanh x / tanh J| ≤ 1 / tanh J := abs_tanh_div_tanh_le hJ
  have hBm : ∀ G, Measurable (B G) := fun G => measurable_tanh_recursion_div hf G J 0 _ _
  have hUm : ∀ G, Measurable (U G) := fun G => measurable_tanh_recursion_div hf G J J _ _
  have hMm : ∀ G, Measurable (M G) := fun G =>
    G.measurable_integral_tilted_isingEnergy
      (h := fun (ω : Fin (n + 1) → Ω) w => f (ω w)) (fun w => hf.comp (measurable_pi_apply w))
      (fun _ => J) _
  have hM1 : ∀ G ω, |M G ω| ≤ 1 := fun G ω =>
    abs_integral_count_tilted_le_of_forall _ _ fun x => (abs_unit_intCast _).le
  have hBU : ∀ G ω, |U G ω - B G ω| ≤ 2 / tanh J := fun G ω => by
    refine (abs_sub _ _).trans ?_
    calc _ ≤ 1 / tanh J + 1 / tanh J := add_le_add (habs _) (habs _)
      _ = 2 / tanh J := by ring
  set H : (G : SimpleGraph (Fin (n + 1))) → (Fin (n + 1) → Ω) → ℝ := fun G ω =>
    1 * ∑ j : Fin 1, (U G ω - B G ω) + D * ∑ j : Fin 1, bad.indicator 1 G with hH
  have hD0 : 0 ≤ D := by positivity
  have hind : ∀ G, 0 ≤ bad.indicator (1 : SimpleGraph (Fin (n + 1)) → ℝ) G ∧
      bad.indicator (1 : SimpleGraph (Fin (n + 1)) → ℝ) G ≤ 1 := fun G =>
    ⟨Set.indicator_nonneg (fun _ _ => zero_le_one) G,
      Set.indicator_le_self' (fun _ _ => zero_le_one) G⟩
  have hHeq : ∀ G ω, H G ω = (U G ω - B G ω) + D * bad.indicator 1 G := fun G ω => by
    simp only [hH, Finset.univ_unique, Finset.sum_singleton, one_mul]
  have hHb : ∀ G ω, |H G ω| ≤ 1 + 5 / tanh J := fun G ω => by
    have h3 := abs_le.1 (hBU G ω)
    have p1 := mul_le_mul_of_nonneg_left (hind G).2 hD0
    have p2 := mul_nonneg hD0 (hind G).1
    have h5 : 5 / tanh J = 2 / tanh J + 3 / tanh J := by ring
    rw [hHeq, abs_le]
    constructor <;> nlinarith
  have hHm : ∀ G, Measurable (H G) := fun G => by
    have : H G = fun ω => (U G ω - B G ω) + D * bad.indicator 1 G := funext (hHeq G)
    rw [this]
    exact ((hUm G).sub (hBm G)).add_const _
  have hBb : ∀ G ω, |B G ω| ≤ 1 / tanh J := fun G ω => habs _
  have key := abs_integral_integral_sub_le (ρ := ρ) (p (n + 1))
    (F := fun G ω => |M G ω - B G ω|) (F' := fun _ _ => 0) (H := H)
    (fun G => continuous_abs.measurable.comp ((hMm G).sub (hBm G))) (fun _ => measurable_const)
    hHm (C := 1 + 5 / tanh J)
    (fun G ω => by
      rw [abs_abs]
      refine ((abs_sub _ _).trans (add_le_add (hM1 G ω) (hBb G ω))).trans ?_
      have : 1 / tanh J ≤ 5 / tanh J := div_le_div_of_nonneg_right (by norm_num) htJ.le
      linarith)
    (fun G ω => by simp only [abs_zero]; positivity) hHb (fun G ω => by
      rw [sub_zero, abs_abs, hHeq]
      by_cases hgood : G ∈ bad
      · have h3 := abs_le.1 (hBU G ω)
        have h4 := (abs_sub (M G ω) (B G ω)).trans (add_le_add (hM1 G ω) (hBb G ω))
        rw [Set.indicator_of_mem hgood, Pi.one_apply, mul_one, hD]
        have : 1 / tanh J + 2 / tanh J = 3 / tanh J := by ring
        linarith
      · have hmem := G.magnetization_mem_Icc_of_isTree hf0 hJ ω l 0 (not_not.1 hgood)
        rw [Set.indicator_of_notMem hgood, mul_zero, add_zero,
          abs_of_nonneg (sub_nonneg.2 hmem.1)]
        exact sub_le_sub_right hmem.2 _)
  simp only [integral_zero, sub_zero] at key
  exact (le_abs_self _).trans key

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
  have htJ : 0 < tanh J := Real.tanh_pos hJ
  have habs : ∀ x, |tanh x / tanh J| ≤ 1 / tanh J := abs_tanh_div_tanh_le hJ
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hgap := (tendsto_boundary_gap (ρ := ρ) hf J c h).const_mul (2 : ℝ)
  rw [mul_zero] at hgap
  obtain ⟨l, hl⟩ := (hgap.eventually_lt_const hε).exists
  set D : ℝ := 2 + 4 / tanh J with hD
  have hD0 : 0 ≤ D := by positivity
  -- the graphs on which the sandwich applies fail to have small probability
  set bad : (n : ℕ) → Set (SimpleGraph (Fin (n + 1))) :=
    fun n => {G | ¬(G.induce {w | G.edist (i n) w ≤ (l + 1 : ℕ)}).IsTree} with hbad
  set close : (n : ℕ) → Set (SimpleGraph (Fin (n + 1))) :=
    fun n => {G | G.edist (i n) (k n) ≤ (l + 1 : ℕ)} with hclose
  have hbad0 : Tendsto (fun n => (G(Fin (n + 1), p (n + 1))).real (bad n)) atTop (𝓝 0) :=
    tendsto_not_isTree_ball hp (fun n (_ : Fin 1) => i n) 0 (l + 1)
  have hp0 : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 0) := by
    refine (hp.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn)]
  have hclose0 : Tendsto (fun n => (G(Fin (n + 1), p (n + 1))).real (close n)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => ∑ t ∈ range (l + 1),
        (((n + 1 : ℕ) : ℝ) * p (n + 1)) ^ t * p (n + 1)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (range (l + 1)) fun t _ =>
        ((hp.comp (tendsto_add_atTop_nat 1)).pow t).mul (hp0.comp (tendsto_add_atTop_nat 1))
    refine squeeze_zero' (.of_forall fun n => measureReal_nonneg) ?_ hlim
    filter_upwards [hik] with n hn
    refine (binomialRandom_real_edist_le hn (l + 1)).trans_eq (sum_congr rfl fun t _ => ?_)
    rw [Nat.card_fin, pow_succ, mul_pow, mul_assoc]
  set B : (n : ℕ) → SimpleGraph (Fin (n + 1)) → (Fin (n + 1) → Ω) → ℝ :=
    fun n G ω => tanh rec[G, f, J, ω, 0, l + 1, i n] / tanh J with hB
  set U : (n : ℕ) → SimpleGraph (Fin (n + 1)) → (Fin (n + 1) → Ω) → ℝ :=
    fun n G ω => tanh rec[G, f, J, ω, J, l + 1, i n] / tanh J with hU
  have hint : ∀ {n : ℕ} {g : (Fin (n + 1) → Ω) → ℝ} {C : ℝ}, Measurable g → (∀ ω, |g ω| ≤ C) →
      Integrable g (Measure.pi fun _ => ρ) := fun hg hgC =>
    .of_bound hg.aestronglyMeasurable _ (.of_forall hgC)
  have hUi : ∀ n G, Integrable (U n G) (Measure.pi fun _ => ρ) := fun n G =>
    hint (measurable_tanh_recursion_div hf G J J _ _) fun _ => habs _
  have hBi : ∀ n G, Integrable (B n G) (Measure.pi fun _ => ρ) := fun n G =>
    hint (measurable_tanh_recursion_div hf G J 0 _ _) fun _ => habs _
  have herr : Tendsto (fun n => 2 * ((∫ G, ∫ ω, U n G ω ∂(Measure.pi fun _ => ρ)
          ∂G(Fin (n + 1), p (n + 1))) -
        ∫ G, ∫ ω, B n G ω ∂(Measure.pi fun _ => ρ) ∂G(Fin (n + 1), p (n + 1))) +
      D * ((G(Fin (n + 1), p (n + 1))).real (bad n) +
        (G(Fin (n + 1), p (n + 1))).real (close n))) atTop
      (𝓝 (2 * (∫ z, tanh z / tanh J ∂(𝒯[c, ρ, f, J]^[l + 1] (Measure.dirac J)) -
        ∫ z, tanh z / tanh J ∂(𝒯[c, ρ, f, J]^[l + 1] (Measure.dirac 0))))) := by
    have he : ∀ᶠ n in atTop, Injective fun _ : Fin 1 => i n :=
      .of_forall fun _ => injective_of_subsingleton _
    have h1 := (tendsto_integral_boundary (ρ := ρ) hf J J hp _ he 0 (l + 1)).sub
      (tendsto_integral_boundary (ρ := ρ) hf J 0 hp _ he 0 (l + 1))
    simpa using (h1.const_mul 2).add ((hbad0.add hclose0).const_mul D)
  filter_upwards [herr.eventually_lt_const hl, hik] with n hn hne
  -- Griffiths' inequality: the covariance is nonnegative
  have hgks : ∀ (G : SimpleGraph (Fin (n + 1))) (ω : Fin (n + 1) → Ω),
      ⟪fun x => ((x (i n) : ℤˣ) : ℝ)⟫[G, f, J, ω] *
          ⟪fun x => ((x (k n) : ℤˣ) : ℝ)⟫[G, f, J, ω] ≤
        ⟪fun x => ((x (i n) : ℤˣ) : ℝ) * ((x (k n) : ℤˣ) : ℝ)⟫[G, f, J, ω] := fun G ω =>
    G.integral_tilted_isingEnergy_mul_integral_le (h := fun w => f (ω w)) (fun w => hf0 _)
      (fun _ _ => hJ.le) (Pi.evalMonoidHom (fun _ => ℤˣ) (i n))
      (Pi.evalMonoidHom (fun _ => ℤˣ) (k n))
  rw [Real.dist_0_eq_abs, abs_of_nonneg
    (integral_nonneg fun G => integral_nonneg fun ω => sub_nonneg.2 (hgks G ω))]
  refine lt_of_le_of_lt ?_ hn
  -- the pointwise bound
  have hpt : ∀ (G : SimpleGraph (Fin (n + 1))) (ω : Fin (n + 1) → Ω),
      ⟪fun x => ((x (i n) : ℤˣ) : ℝ) * ((x (k n) : ℤˣ) : ℝ)⟫[G, f, J, ω] -
          ⟪fun x => ((x (i n) : ℤˣ) : ℝ)⟫[G, f, J, ω] *
            ⟪fun x => ((x (k n) : ℤˣ) : ℝ)⟫[G, f, J, ω] ≤
        2 * (U n G ω - B n G ω) +
          D * ((bad n).indicator 1 G + (close n).indicator 1 G) := fun G ω => by
    have hsign := abs_unit_intCast (α := ℝ)
    have hle1 : ∀ v, |⟪fun x => ((x v : ℤˣ) : ℝ)⟫[G, f, J, ω]| ≤ 1 := fun v =>
      abs_integral_count_tilted_le_of_forall _ _ fun x => (hsign _).le
    have h2 : |⟪fun x => ((x (i n) : ℤˣ) : ℝ) * ((x (k n) : ℤˣ) : ℝ)⟫[G, f, J, ω]| ≤ 1 :=
      abs_integral_count_tilted_le_of_forall _ _ fun x => by rw [abs_mul, hsign, hsign, one_mul]
    by_cases hgood : G ∉ bad n ∧ G ∉ close n
    · have hT := not_not.1 hgood.1
      have hmem := G.magnetization_mem_Icc_of_isTree hf0 hJ ω l (i n) hT
      have hfar : k n ∈ ({w | G.edist (i n) w ≤ (l + 1 : ℕ)} : Set (Fin (n + 1)))ᶜ := hgood.2
      have hup := G.integral_tilted_isingEnergy_mul_le_tanh (h := fun w => f (ω w))
        (fun w => hf0 _) hJ.le l (i n) hT (φ := fun x => 1 + ((x (k n) : ℤˣ) : ℝ))
        (fun x y hxy => by simp only [hxy _ hfar])
        fun x => by linarith [(abs_le.1 (hsign (x (k n))).le).1]
      have hUeq : tanh (f (ω (i n)) + ∑ v ∈ G.neighborFinset (i n), G.selfAvoidingRecursion
          (fun w y => artanh (tanh J * tanh (f (ω w) + y))) J l {i n} v) = U n G ω := by
        rw [hU]
        beta_reduce
        rw [G.tanh_selfAvoidingRecursion_succ (fun w => f (ω w)), mul_div_cancel_left₀ _ htJ.ne']
      have : IsProbabilityMeasure (Measure.count.tilted
          (G.isingEnergy (fun w => f (ω w)) fun _ => J)) :=
        isProbabilityMeasure_tilted Integrable.of_finite
      rw [hUeq] at hup
      simp only [mul_add, mul_one] at hup
      rw [integral_add .of_finite .of_finite, integral_add .of_finite .of_finite, integral_const,
        probReal_univ, one_smul] at hup
      rw [Set.indicator_of_notMem hgood.1, Set.indicator_of_notMem hgood.2, add_zero, mul_zero,
        add_zero]
      have hk := abs_le.1 (hle1 (k n))
      have hiU : ⟪fun x => ((x (i n) : ℤˣ) : ℝ)⟫[G, f, J, ω] ≤ U n G ω := hmem.2
      have hBi' : B n G ω ≤ ⟪fun x => ((x (i n) : ℤˣ) : ℝ)⟫[G, f, J, ω] := hmem.1
      nlinarith [mul_nonneg (sub_nonneg.2 hiU) (sub_nonneg.2 hk.2)]
    · have h1 : (1 : ℝ) ≤ (bad n).indicator 1 G + (close n).indicator 1 G := by
        rcases not_and_or.1 hgood with hg | hg <;> rw [not_not] at hg <;>
          rw [Set.indicator_of_mem hg, Pi.one_apply]
        · exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
        · exact le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      have hUB : -(2 / tanh J) ≤ U n G ω - B n G ω := by
        have h3 := (abs_le.1 (habs rec[G, f, J, ω, J, l + 1, i n])).1
        have h4 := (abs_le.1 (habs rec[G, f, J, ω, 0, l + 1, i n])).2
        have : (2 : ℝ) / tanh J = 1 / tanh J + 1 / tanh J := by ring
        simp only [hU, hB]
        linarith
      have h5 : ⟪fun x => ((x (i n) : ℤˣ) : ℝ)⟫[G, f, J, ω] *
          ⟪fun x => ((x (k n) : ℤˣ) : ℝ)⟫[G, f, J, ω] ≥ -1 := by
        refine (abs_le.1 ?_).1
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hle1 _)).trans (hle1 _)
      have h6 : (4 : ℝ) / tanh J = 2 * (2 / tanh J) := by ring
      nlinarith [(abs_le.1 h2).2, mul_le_mul_of_nonneg_left h1 hD0]
  have hg : ∀ (G : SimpleGraph (Fin (n + 1))) (g : (Fin (n + 1) → ℤˣ) → ℝ),
      Measurable fun ω : Fin (n + 1) → Ω => ⟪g⟫[G, f, J, ω] := fun G g =>
    G.measurable_integral_tilted_isingEnergy (h := fun (ω : Fin (n + 1) → Ω) w => f (ω w))
      (fun w => hf.comp (measurable_pi_apply w)) (fun _ => J) g
  have hcovm : ∀ G : SimpleGraph (Fin (n + 1)), Measurable fun ω : Fin (n + 1) → Ω =>
      ⟪fun x => ((x (i n) : ℤˣ) : ℝ) * ((x (k n) : ℤˣ) : ℝ)⟫[G, f, J, ω] -
        ⟪fun x => ((x (i n) : ℤˣ) : ℝ)⟫[G, f, J, ω] *
          ⟪fun x => ((x (k n) : ℤˣ) : ℝ)⟫[G, f, J, ω] := fun G =>
    (hg G _).sub ((hg G _).mul (hg G _))
  have hin : ∀ G : SimpleGraph (Fin (n + 1)),
      ∫ ω, (⟪fun x => ((x (i n) : ℤˣ) : ℝ) * ((x (k n) : ℤˣ) : ℝ)⟫[G, f, J, ω] -
          ⟪fun x => ((x (i n) : ℤˣ) : ℝ)⟫[G, f, J, ω] *
            ⟪fun x => ((x (k n) : ℤˣ) : ℝ)⟫[G, f, J, ω]) ∂(Measure.pi fun _ => ρ) ≤
        2 * ((∫ ω, U n G ω ∂(Measure.pi fun _ => ρ)) -
            ∫ ω, B n G ω ∂(Measure.pi fun _ => ρ)) +
          D * ((bad n).indicator 1 G + (close n).indicator 1 G) := fun G => by
    have hH : Integrable (fun ω => 2 * (U n G ω - B n G ω) +
        D * ((bad n).indicator 1 G + (close n).indicator 1 G)) (Measure.pi fun _ => ρ) :=
      (((hUi n G).sub (hBi n G)).const_mul _).add (integrable_const _)
    refine (integral_mono_of_nonneg (.of_forall fun ω => sub_nonneg.2 (hgks G ω)) hH
      (.of_forall (hpt G))).trans_eq ?_
    rw [integral_add (f := fun ω => 2 * (U n G ω - B n G ω))
      (((hUi n G).sub (hBi n G)).const_mul _) (integrable_const _), integral_const_mul,
      integral_sub (hUi n G) (hBi n G), integral_const, probReal_univ, one_smul]
  refine (integral_mono .of_finite .of_finite hin).trans_eq ?_
  rw [integral_add .of_finite .of_finite, integral_const_mul, integral_const_mul,
    integral_sub .of_finite .of_finite, integral_add .of_finite .of_finite,
    integral_indicator_one (Set.toFinite _).measurableSet,
    integral_indicator_one (Set.toFinite _).measurableSet]

/-- **Positive fields satisfy the hypothesis**: if the fields are bounded below by a positive
constant, the cavity recursion has an invariant law on `[0, J]`, to which it converges from both
boundaries, at every temperature and every mean degree. So the two theorems above apply. -/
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
    simp [lintegral_natCast_poissonMeasure]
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
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 c)) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, ∀ l ≥ L, ∀ᶠ n in atTop, ∫ G, ∫ ω : Fin (n + 1) → Ω,
        |⟪fun x => ((x 0 : ℤˣ) : ℝ)⟫[G, f, J, ω] - tanh rec[G, f, J, ω, 0, l + 1, 0] / tanh J|
          ∂(Measure.pi fun _ => ρ) ∂G(Fin (n + 1), p (n + 1)) < ε := by
  obtain ⟨ν, hν, -, -, h⟩ := exists_isFixedPt_tendsto_iterate_of_pos (ρ := ρ) hf hmin0 hfmin hJ c
  exact exists_forall_eventually_integral_abs_magnetization_sub_lt hf
    (fun ω => hmin0.le.trans (hfmin ω)) hJ hp h hε

end SimpleGraph

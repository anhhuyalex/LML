/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
public import LeanMachineLearning.ForMathlib.Probability.Combinatorics.BinomialRandomGraph
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingEnergy
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ObservableConcentration
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units

/-!
# Thermodynamic integration for the Ising model on `G(V, p)`

The Ising model on the random graph `G(V, p)` with i.i.d. random fields `f (ω v)` and the coupling
`J` on every edge (Krzakala–Zdeborová, Section 4.3.3).

## Main results

* `SimpleGraph.integral_tilted_isingEnergy_sup_edge`: adding the edge `ab` changes the correlation
  `⟨x a x b⟩` to `(⟨x a x b⟩ + tanh J) / (1 + ⟨x a x b⟩ tanh J)`.
* `SimpleGraph.hasDerivAt_integral_integral_log_sum_exp_isingEnergy`: the mean free energy has
  the derivative `𝔼 ⟨∑_{e ∈ E(G)} x_i x_j⟩` in the coupling.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real unitInterval

namespace SimpleGraph

variable {V : Type*} [Fintype V]

open Classical in
/-- **Adding one edge to an Ising model.** The correlation of the ends of a new edge `ab` is the
old one pushed through `c ↦ (c + tanh J) / (1 + c tanh J)`: the weight of the new edge is
`exp (J x a x b) = cosh J (1 + x a x b tanh J)`. -/
theorem integral_tilted_isingEnergy_sup_edge [DecidableEq V] (G : SimpleGraph V) {a b : V}
    (hab : a ≠ b)
    (hne : ¬G.Adj a b) (h : V → ℝ) (J : ℝ) :
    ∫ x, (x a : ℝ) * (x b : ℝ) ∂Measure.count.tilted
        ((G ⊔ fromEdgeSet {s(a, b)}).isingEnergy h fun _ => J) =
      ((∫ x, (x a : ℝ) * (x b : ℝ) ∂Measure.count.tilted (G.isingEnergy h fun _ => J)) +
          tanh J) /
        (1 + (∫ x, (x a : ℝ) * (x b : ℝ) ∂Measure.count.tilted (G.isingEnergy h fun _ => J)) *
          tanh J) := by
  have hE : (G ⊔ fromEdgeSet {s(a, b)}).isingEnergy h (fun _ => J) = fun x =>
      G.isingEnergy h (fun _ => J) x + J * ((x a : ℝ) * (x b : ℝ)) :=
    funext fun x => G.isingEnergy_sup_edge hab hne h _ x
  rw [hE]
  exact integral_count_tilted_add_mul_sign _ _ (fun x => by
    rcases Int.units_eq_one_or (x a) with ha | ha <;> rcases Int.units_eq_one_or (x b) with hb | hb
      <;> simp [ha, hb]) J

section Derivative

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ] {f : Ω → ℝ}

open Classical in
/-- **The derivative of the mean free energy in the coupling** is the mean of the Gibbs average
of the sum over the edges of `x i x j`. -/
theorem hasDerivAt_integral_integral_log_sum_exp_isingEnergy [DecidableEq V]
    (hfi : Integrable f ρ) (p : I) (J : ℝ) :
    HasDerivAt (fun J => ∫ G, ∫ ω : V → Ω, Real.log (∑ x, Real.exp
        (G.isingEnergy (fun w => f (ω w)) (fun _ => J) x)) ∂(Measure.pi fun _ => ρ) ∂G(V, p))
      (∫ G, ∫ ω : V → Ω, ∫ x, ∑ e ∈ G.edgeFinset, (e.map fun v => (x v : ℝ)).mul
        ∂Measure.count.tilted (G.isingEnergy (fun w => f (ω w)) fun _ => J)
        ∂(Measure.pi fun _ => ρ) ∂G(V, p)) J := by
  have hd : ∀ G : SimpleGraph V, HasDerivAt (fun J => ∫ ω : V → Ω, Real.log (∑ x, Real.exp
        (G.isingEnergy (fun w => f (ω w)) (fun _ => J) x)) ∂(Measure.pi fun _ => ρ))
      (∫ ω : V → Ω, ∫ x, ∑ e ∈ G.edgeFinset, (e.map fun v => (x v : ℝ)).mul
        ∂Measure.count.tilted (G.isingEnergy (fun w => f (ω w)) fun _ => J)
        ∂(Measure.pi fun _ => ρ)) J := fun G => by
    obtain ⟨X, hXdef⟩ : ∃ X : (V → Ω) → (V → ℤˣ) → ℝ, X = fun ω x =>
        G.isingEnergy (fun w => f (ω w)) (fun _ => 0) x := ⟨_, rfl⟩
    have hc : ∀ (ω : V → Ω) (t : ℝ), G.isingEnergy (fun w => f (ω w)) (fun _ => t) = fun x =>
        X ω x + t * ∑ e ∈ G.edgeFinset, (e.map fun v => (x v : ℝ)).mul := fun ω t =>
      funext fun x => by rw [hXdef]; exact G.isingEnergy_const _ _ x
    have hX : ∀ (ω : V → Ω) (x : V → ℤˣ), X ω x = ∑ v, f (ω v) * (x v : ℝ) := fun ω x => by
      simp [hXdef, isingEnergy_apply]
    have hXi : ∀ x : V → ℤˣ, Integrable (fun ω : V → Ω => X ω x) (Measure.pi fun _ => ρ) :=
      fun x => by
      simp only [hX]
      exact integrable_sum_comp_eval fun v => hfi.mul_const _
    have := (hasDerivAt_integral_log_sum_exp_add_mul_random (P := Measure.pi fun _ : V => ρ)
      (X := X) (b := fun _ x => ∑ e ∈ G.edgeFinset, (e.map fun v => (x v : ℝ)).mul)
      (fun x => (hXi x).aemeasurable) (fun _ => integrable_const _)
      (integrable_log_sum_exp hXi) J).2
    simpa only [hc] using this
  have hG : ∀ F : SimpleGraph V → ℝ, ∫ G, F G ∂G(V, p) = ∑ G, G(V, p).real {G} • F G :=
    fun F => integral_fintype .of_finite
  simp only [hG]
  exact HasDerivAt.fun_sum fun G _ => (hd G).fun_const_smul _

omit [Fintype V] in
/-- The product of the spins at the ends of a pair has absolute value `1`. -/
theorem abs_map_mul_units (e : Sym2 V) (x : V → ℤˣ) :
    |(e.map fun v => ((x v : ℤˣ) : ℝ)).mul| = 1 := by
  induction e with | _ a b => simp [abs_mul, abs_unit_intCast]

open Classical in
/-- **The derivative of the mean free energy in the coupling** is `p` times the sum over all
pairs `e` of vertices of the mean correlation of the ends of `e` after adding the edge `e`: the
presence of an edge is independent of the rest of the graph. -/
theorem hasDerivAt_integral_integral_log_sum_exp_isingEnergy_edges [DecidableEq V]
    (hf : Measurable f)
    (hfi : Integrable f ρ) (p : I) (J : ℝ) :
    HasDerivAt (fun J => ∫ G, ∫ ω : V → Ω, Real.log (∑ x, Real.exp
        (G.isingEnergy (fun w => f (ω w)) (fun _ => J) x)) ∂(Measure.pi fun _ => ρ) ∂G(V, p))
      (p * ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset, ∫ G, ∫ ω : V → Ω, ∫ x,
        (e.map fun v => (x v : ℝ)).mul ∂Measure.count.tilted
          ((G ⊔ fromEdgeSet {e}).isingEnergy (fun w => f (ω w)) fun _ => J)
        ∂(Measure.pi fun _ => ρ) ∂G(V, p)) J := by
  refine (hasDerivAt_integral_integral_log_sum_exp_isingEnergy (V := V) hfi p J).congr_deriv ?_
  rw [← integral_sum_edgeFinset_binomialRandom (V := V) (p := p)
    (fun e G => ∫ ω : V → Ω, ∫ x, (e.map fun v => (x v : ℝ)).mul ∂Measure.count.tilted
      ((G ⊔ fromEdgeSet {e}).isingEnergy (fun w => f (ω w)) fun _ => J)
        ∂(Measure.pi fun _ => ρ)) fun e G => by
      simp only [isingEnergy_congr (show G ⊔ fromEdgeSet {e} ⊔ fromEdgeSet {e} =
        G ⊔ fromEdgeSet {e} by rw [sup_assoc, sup_idem])]]
  refine integral_congr_ae (ae_of_all _ fun G => ?_)
  have hint : ∀ e : Sym2 V, Integrable (fun ω : V → Ω => ∫ x,
      (e.map fun v => (x v : ℝ)).mul ∂Measure.count.tilted
        (G.isingEnergy (fun w => f (ω w)) fun _ => J)) (Measure.pi fun _ => ρ) := fun e =>
    .of_bound (G.measurable_integral_tilted_isingEnergy (h := fun (ω : V → Ω) w => f (ω w))
      (fun w => hf.comp (measurable_pi_apply w)) (fun _ => J) _).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]
        exact abs_integral_count_tilted_le_of_forall _ _ fun x => (abs_map_mul_units e x).le)
  have hsum : ∀ ω : V → Ω, ∫ x, ∑ e ∈ G.edgeFinset, (e.map fun v => (x v : ℝ)).mul
      ∂Measure.count.tilted (G.isingEnergy (fun w => f (ω w)) fun _ => J) =
      ∑ e ∈ G.edgeFinset, ∫ x, (e.map fun v => (x v : ℝ)).mul
        ∂Measure.count.tilted (G.isingEnergy (fun w => f (ω w)) fun _ => J) := fun ω =>
    integral_finsetSum _ fun e _ => .of_finite
  simp only [hsum]
  rw [integral_finsetSum _ fun e _ => hint e]
  refine sum_congr rfl fun e he => ?_
  have hsup : G ⊔ fromEdgeSet {e} = G := by
    refine sup_eq_left.2 fun a b hab => ?_
    simp only [fromEdgeSet_adj, Set.mem_singleton_iff] at hab
    rw [← mem_edgeSet, hab.1]
    simpa using he
  simp only [isingEnergy_congr hsup]

open Classical in
/-- Without couplings the free energy is a sum over the vertices. -/
theorem integral_integral_log_sum_exp_isingEnergy_zero [DecidableEq V]
    {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ] {f : Ω → ℝ}
    (hf : Measurable f) (hfi : Integrable f ρ) (p : I) :
    ∫ G, ∫ ω : V → Ω, Real.log (∑ x, Real.exp
      (G.isingEnergy (fun w => f (ω w)) (fun _ => 0) x)) ∂(Measure.pi fun _ => ρ) ∂G(V, p) =
      Fintype.card V * ∫ ω, Real.log (2 * Real.cosh (f ω)) ∂ρ := by
  classical
  have hlog : Integrable (fun ω => Real.log (2 * Real.cosh (f ω))) ρ :=
    .mono' (hfi.abs.add (integrable_const (Real.log 2))) (by
      exact (Real.continuous_log_two_mul_cosh.measurable.comp hf).aestronglyMeasurable)
      (.of_forall fun ω => by
        simpa [add_comm] using Real.abs_log_two_mul_cosh_le (f ω))
  have h1 : ∀ (G : SimpleGraph V) (ω : V → Ω), Real.log (∑ x, Real.exp
      (G.isingEnergy (fun w => f (ω w)) (fun _ => 0) x)) =
      ∑ v, Real.log (2 * Real.cosh (f (ω v))) := fun G ω => by
    have := Real.sum_exp_sum_units_mul_eq_prod fun v => f (ω v)
    simp only [isingEnergy_apply, zero_mul, sum_const_zero, add_zero]
    simp only [mul_comm (f _)] at *
    rw [this, Real.log_prod fun v _ => (mul_pos two_pos (Real.cosh_pos _)).ne']
  have h2 : ∫ ω : V → Ω, ∑ v, Real.log (2 * Real.cosh (f (ω v))) ∂(Measure.pi fun _ => ρ) =
      Fintype.card V * ∫ ω, Real.log (2 * Real.cosh (f ω)) ∂ρ := by
    rw [integral_finsetSum _ fun v _ =>
      integrable_comp_eval (μ := fun _ : V => ρ) (i := v) (f := fun y => Real.log
        (2 * Real.cosh (f y))) hlog]
    simp only [integral_comp_eval (μ := fun _ : V => ρ) (f := fun y => Real.log
      (2 * Real.cosh (f y))) hlog.1, sum_const, card_univ, nsmul_eq_mul]
  simp only [h1, h2, integral_const, probReal_univ, smul_eq_mul, one_mul]

end Derivative

section Symmetry

omit [Fintype V] in
/-- Any ordered pair of distinct vertices can be moved to any other by a permutation. -/
theorem exists_equiv_apply_eq_of_ne {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ τ : V ≃ V, τ a = c ∧ τ b = d := by
  classical
  have hσ : Equiv.swap a c b ≠ c := fun h =>
    hab ((Equiv.swap a c).injective (h.trans (Equiv.swap_apply_left a c).symm)).symm
  refine ⟨(Equiv.swap a c).trans (Equiv.swap (Equiv.swap a c b) d), ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hσ.symm hcd]
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]

/-- **Relabelling the vertices relabels the Gibbs average.** -/
theorem integral_tilted_isingEnergy_comap {W : Type*} [Fintype W] (τ : W ≃ V) (G : SimpleGraph V)
    {_ : Fintype G.edgeSet} [Fintype (G.comap τ).edgeSet]
    (h : V → ℝ) (J : ℝ) (e : Sym2 W) :
    ∫ x, ((e.map τ).map fun v => (x v : ℝ)).mul ∂Measure.count.tilted
        (G.isingEnergy h fun _ => J) =
      ∫ y, (e.map fun w => (y w : ℝ)).mul ∂Measure.count.tilted
        ((G.comap τ).isingEnergy (h ∘ τ) fun _ => J) := by
  classical
  rw [integral_count_tilted_equiv (τ.arrowCongr (Equiv.refl ℤˣ))]
  have h1 : ∀ a : W → ℤˣ, G.isingEnergy h (fun _ => J) (τ.arrowCongr (Equiv.refl ℤˣ) a) =
      (G.comap τ).isingEnergy (h ∘ τ) (fun _ => J) a := fun a => by
    have := G.isingEnergy_comap τ h (fun _ => J) (τ.arrowCongr (Equiv.refl ℤˣ) a)
    rw [← this]
    congr
    funext w
    simp [Equiv.arrowCongr_apply]
  have h2 : ∀ a : W → ℤˣ, ((e.map τ).map fun v => ((τ.arrowCongr (Equiv.refl ℤˣ) a v : ℤˣ) :
      ℝ)).mul = (e.map fun w => (a w : ℝ)).mul := fun a => by
    induction e with | _ u v => simp [Equiv.arrowCongr_apply]
  simp only [h1, h2]

omit [Fintype V] in
/-- Relabelling the vertices commutes with adding the edge. -/
theorem comap_sup_fromEdgeSet {W : Type*} (τ : W ≃ V) (G : SimpleGraph V) (e : Sym2 W) :
    (G ⊔ fromEdgeSet {e.map τ}).comap τ = G.comap τ ⊔ fromEdgeSet {e} := by
  ext a b
  induction e with
  | _ u v =>
    simp only [comap_adj, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.map_mk,
      Sym2.eq_iff, ne_eq, EmbeddingLike.apply_eq_iff_eq]

open Classical in
/-- **The mean correlation of the ends of a new edge does not depend on the pair**: relabelling
the vertices by a permutation `τ` moves the pair `e` to `τ e`, and `G(V, p)` with i.i.d. fields is
exchangeable. -/
theorem integral_integral_integral_pair_map_equiv [DecidableEq V] {Ω : Type*}
    [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ] {f : Ω → ℝ} (hf : Measurable f)
    (p : I) (J : ℝ) (τ : V ≃ V) (e : Sym2 V) :
    ∫ G, ∫ ω : V → Ω, ∫ x, ((e.map τ).map fun v => (x v : ℝ)).mul ∂Measure.count.tilted
        ((G ⊔ fromEdgeSet {e.map τ}).isingEnergy (fun w => f (ω w)) fun _ => J)
        ∂(Measure.pi fun _ => ρ) ∂G(V, p) =
      ∫ G, ∫ ω : V → Ω, ∫ x, (e.map fun v => (x v : ℝ)).mul ∂Measure.count.tilted
        ((G ⊔ fromEdgeSet {e}).isingEnergy (fun w => f (ω w)) fun _ => J)
        ∂(Measure.pi fun _ => ρ) ∂G(V, p) := by
  have h1 : ∀ (G : SimpleGraph V) (ω : V → Ω), ∫ x, ((e.map τ).map fun v => (x v : ℝ)).mul
      ∂Measure.count.tilted
        ((G ⊔ fromEdgeSet {e.map τ}).isingEnergy (fun w => f (ω w)) fun _ => J) =
      ∫ y, (e.map fun v => (y v : ℝ)).mul ∂Measure.count.tilted
        (((G.comap τ.toEmbedding) ⊔ fromEdgeSet {e}).isingEnergy
          (fun w => f (ω (τ w))) fun _ => J) := fun G ω => by
    classical
    rw [integral_tilted_isingEnergy_comap τ, isingEnergy_congr (comap_sup_fromEdgeSet τ G e)]
    rfl
  simp only [h1]
  exact integral_integral_comap_equiv ρ τ p (fun H ξ => ∫ y, (e.map fun v => (y v : ℝ)).mul
    ∂Measure.count.tilted ((H ⊔ fromEdgeSet {e}).isingEnergy (fun w => f (ξ w)) fun _ => J))
    fun H => (H ⊔ fromEdgeSet {e}).measurable_integral_tilted_isingEnergy
      (h := fun (ξ : V → Ω) w => f (ξ w)) (fun w => hf.comp (measurable_pi_apply w))
      (fun _ => J) _


open Classical in
/-- **The derivative of the mean free energy in the coupling** is `p` times the number of pairs
of vertices times the mean correlation of the ends of one pair `ab` after adding the edge `ab`. -/
theorem hasDerivAt_integral_integral_log_sum_exp_isingEnergy_pair [DecidableEq V] {Ω : Type*}
    [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ] {f : Ω → ℝ} (hf : Measurable f)
    (hfi : Integrable f ρ) (p : I) (J : ℝ) {a b : V} (hab : a ≠ b) :
    HasDerivAt (fun J => ∫ G, ∫ ω : V → Ω, Real.log (∑ x, Real.exp
        (G.isingEnergy (fun w => f (ω w)) (fun _ => J) x)) ∂(Measure.pi fun _ => ρ) ∂G(V, p))
      (p * (Fintype.card V).choose 2 * ∫ G, ∫ ω : V → Ω, ∫ x, (x a : ℝ) * (x b : ℝ)
        ∂Measure.count.tilted
          ((G ⊔ fromEdgeSet {s(a, b)}).isingEnergy (fun w => f (ω w)) fun _ => J)
        ∂(Measure.pi fun _ => ρ) ∂G(V, p)) J := by
  refine (hasDerivAt_integral_integral_log_sum_exp_isingEnergy_edges hf hfi p J).congr_deriv ?_
  have hE : ∀ e ∈ (⊤ : SimpleGraph V).edgeFinset, ∫ G, ∫ ω : V → Ω, ∫ x,
      (e.map fun v => (x v : ℝ)).mul ∂Measure.count.tilted
        ((G ⊔ fromEdgeSet {e}).isingEnergy (fun w => f (ω w)) fun _ => J)
        ∂(Measure.pi fun _ => ρ) ∂G(V, p) = ∫ G, ∫ ω : V → Ω, ∫ x, (x a : ℝ) * (x b : ℝ)
        ∂Measure.count.tilted
          ((G ⊔ fromEdgeSet {s(a, b)}).isingEnergy (fun w => f (ω w)) fun _ => J)
        ∂(Measure.pi fun _ => ρ) ∂G(V, p) := fun e he => by
    induction e with
    | _ c d =>
      have hcd : c ≠ d := by simpa using he
      obtain ⟨τ, h1, h2⟩ := exists_equiv_apply_eq_of_ne hab hcd
      have := integral_integral_integral_pair_map_equiv hf p J τ s(a, b) (ρ := ρ)
      subst h1 h2
      exact this
  rw [sum_congr rfl hE, sum_const, card_edgeFinset_top_eq_card_choose_two, nsmul_eq_mul]
  ring

open Classical in
/-- The mean correlation of two spins is at most `1` in absolute value. -/
theorem abs_integral_integral_integral_pair_le_one [DecidableEq V] {Ω : Type*}
    [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ] {f : Ω → ℝ} (p : I) (x : ℝ)
    (a b : V) :
    |∫ G, ∫ ω : V → Ω, ∫ y, (y a : ℝ) * (y b : ℝ) ∂Measure.count.tilted
        ((G ⊔ fromEdgeSet {s(a, b)}).isingEnergy (fun w => f (ω w)) fun _ => x)
      ∂(Measure.pi fun _ => ρ) ∂G(V, p)| ≤ 1 :=
  abs_integral_le_of_forall_abs_le _ fun G => abs_integral_le_of_forall_abs_le _
    fun ω => abs_integral_count_tilted_le_of_forall _ _ fun y => by
      rw [abs_mul, abs_unit_intCast, abs_unit_intCast, one_mul]

open Classical in
/-- The mean correlation of the ends of a new edge `ab` is a measurable function of the coupling
(it is a multiple of the derivative of the mean free energy, in the coupling). -/
theorem measurable_mul_integral_integral_integral_pair [DecidableEq V] {Ω : Type*}
    [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ] {f : Ω → ℝ} (hf : Measurable f)
    (hfi : Integrable f ρ) (p : I) {a b : V} (hab : a ≠ b) :
    Measurable fun x : ℝ => (p : ℝ) * ((Fintype.card V).choose 2 : ℝ) * ∫ G, ∫ ω : V → Ω, ∫ y,
      (y a : ℝ) * (y b : ℝ) ∂Measure.count.tilted
        ((G ⊔ fromEdgeSet {s(a, b)}).isingEnergy (fun w => f (ω w)) fun _ => x)
      ∂(Measure.pi fun _ => ρ) ∂G(V, p) := by
  have := measurable_deriv fun J : ℝ => ∫ G, ∫ ω : V → Ω, Real.log (∑ x, Real.exp
    (G.isingEnergy (fun w => f (ω w)) (fun _ => J) x)) ∂(Measure.pi fun _ => ρ) ∂G(V, p)
  convert this using 1
  exact funext fun x => (hasDerivAt_integral_integral_log_sum_exp_isingEnergy_pair hf hfi p x
    hab).deriv.symm

open Classical in
/-- **Thermodynamic integration**: the mean free energy at the coupling `J` is its value at
the coupling `0` plus the integral over the couplings `x ∈ [0, J]` of `p` times the number of pairs
of vertices times the mean correlation of the ends of one pair `ab` after adding the edge `ab`. -/
theorem integral_integral_log_sum_exp_isingEnergy_eq [DecidableEq V] {Ω : Type*}
    [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ] {f : Ω → ℝ} (hf : Measurable f)
    (hfi : Integrable f ρ) (p : I) (J : ℝ) {a b : V} (hab : a ≠ b) :
    ∫ G, ∫ ω : V → Ω, Real.log (∑ x, Real.exp
        (G.isingEnergy (fun w => f (ω w)) (fun _ => J) x)) ∂(Measure.pi fun _ => ρ) ∂G(V, p) =
      (Fintype.card V : ℝ) * ∫ ω, Real.log (2 * Real.cosh (f ω)) ∂ρ +
        ∫ x in (0 : ℝ)..J, (p : ℝ) * ((Fintype.card V).choose 2 : ℝ) * ∫ G, ∫ ω : V → Ω, ∫ y,
          (y a : ℝ) * (y b : ℝ) ∂Measure.count.tilted
            ((G ⊔ fromEdgeSet {s(a, b)}).isingEnergy (fun w => f (ω w)) fun _ => x)
          ∂(Measure.pi fun _ => ρ) ∂G(V, p) := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun J => ∫ G, ∫ ω : V → Ω, Real.log (∑ x, Real.exp
      (G.isingEnergy (fun w => f (ω w)) (fun _ => J) x)) ∂(Measure.pi fun _ => ρ) ∂G(V, p) :=
    ⟨_, rfl⟩
  have hd : ∀ x, HasDerivAt F ((p : ℝ) * ((Fintype.card V).choose 2 : ℝ) * ∫ G, ∫ ω : V → Ω, ∫ y,
      (y a : ℝ) * (y b : ℝ) ∂Measure.count.tilted
        ((G ⊔ fromEdgeSet {s(a, b)}).isingEnergy (fun w => f (ω w)) fun _ => x)
      ∂(Measure.pi fun _ => ρ) ∂G(V, p)) x := fun x => by
    rw [hF]
    exact hasDerivAt_integral_integral_log_sum_exp_isingEnergy_pair hf hfi p x hab
  have hderiv : (fun x => (p : ℝ) * ((Fintype.card V).choose 2 : ℝ) * ∫ G, ∫ ω : V → Ω, ∫ y,
      (y a : ℝ) * (y b : ℝ) ∂Measure.count.tilted
        ((G ⊔ fromEdgeSet {s(a, b)}).isingEnergy (fun w => f (ω w)) fun _ => x)
      ∂(Measure.pi fun _ => ρ) ∂G(V, p)) = deriv F := funext fun x => (hd x).deriv.symm
  have hK : (0 : ℝ) ≤ (p : ℝ) * ((Fintype.card V).choose 2 : ℝ) :=
    mul_nonneg p.property.1 (Nat.cast_nonneg _)
  have hbound : ∀ x, |(p : ℝ) * ((Fintype.card V).choose 2 : ℝ) * ∫ G, ∫ ω : V → Ω, ∫ y,
      (y a : ℝ) * (y b : ℝ) ∂Measure.count.tilted
        ((G ⊔ fromEdgeSet {s(a, b)}).isingEnergy (fun w => f (ω w)) fun _ => x)
      ∂(Measure.pi fun _ => ρ) ∂G(V, p)| ≤ (p : ℝ) * ((Fintype.card V).choose 2 : ℝ) := fun x => by
    rw [abs_mul, abs_of_nonneg hK]
    refine mul_le_of_le_one_right hK ?_
    exact abs_integral_integral_integral_pair_le_one (ρ := ρ) (f := f) p x a b
  have hint : IntervalIntegrable (deriv F) MeasureTheory.volume 0 J :=
    (intervalIntegrable_const (c := (p : ℝ) * (Fintype.card V).choose 2)).mono_fun
      (measurable_deriv F).aestronglyMeasurable (.of_forall fun x => by
        simp only [Real.norm_eq_abs, abs_of_nonneg hK]
        rw [← congrFun hderiv x]
        exact hbound x)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hderiv ▸ hint)
  have h0 := integral_integral_log_sum_exp_isingEnergy_zero (V := V) hf hfi p
  rw [hF] at hftc
  simp only at hftc ⊢
  linarith

end Symmetry

end SimpleGraph

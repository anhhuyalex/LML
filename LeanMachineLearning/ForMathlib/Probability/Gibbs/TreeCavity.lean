/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteTilted
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.StarCavity
public import LeanMachineLearning.ForMathlib.Probability.GraphicalModel.PairwiseTree

/-!
# The cavity equations of the Ising model on a graph

The Ising model on a finite graph `G`, with fields `h i` and couplings `J i j`, is the pairwise
model with `ψ i s = exp (h i s)` and `Ψ i j s t = exp (J i j s t)` on `ℤˣ`
(Krzakala–Zdeborová, Section 4.2). The **cavity magnetization** of a message `m i j` is
`(m i j 1 - m i j (-1)) / (m i j 1 + m i j (-1))`; it does not depend on the normalization of
the message.

## Main results

* `SimpleGraph.cavityMagnetization_eq_tanh`: on any graph, a solution of the belief propagation
  equations, with any normalization, satisfies equation (4.2),
  `a i j = tanh (h i + ∑ k ∈ N i \ {j}, artanh (a k i tanh J i k))`;
* `SimpleGraph.IsTree.integral_tilted_ising_eq_tanh`: on a tree the true magnetization is given
  by the same expression with the sum over all neighbours, equation (4.3).
-/

@[expose] public section

open MeasureTheory Real Function Finset
open scoped ENNReal

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {h : V → ℝ} {J : V → V → ℝ} {m : ∀ _ _ : V, ℤˣ → ℝ≥0∞} {i j : V}

/-- The sum of a positive function against the Boltzmann factor `exp (J s t)`: up to a positive
constant it is `exp (s · artanh (a tanh J))`, where `a` is the magnetization of the function. -/
private theorem exists_lintegral_exp_mul_eq {p : ℤˣ → ℝ≥0∞} (hp : ∀ t, p t ≠ 0 ∧ p t ≠ ∞)
    (J : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ s : ℤˣ,
      ∫⁻ t : ℤˣ, ENNReal.ofReal (exp (J * (s : ℝ) * (t : ℝ))) * p t ∂Measure.count =
        ENNReal.ofReal (C * exp ((s : ℝ) *
          artanh (((p 1).toReal - (p (-1)).toReal) / ((p 1).toReal + (p (-1)).toReal) *
            tanh J))) := by
  set P := (p 1).toReal with hP
  set Q := (p (-1)).toReal with hQ
  have hP0 : 0 < P := ENNReal.toReal_pos (hp 1).1 (hp 1).2
  have hQ0 : 0 < Q := ENNReal.toReal_pos (hp (-1)).1 (hp (-1)).2
  have hval : ∀ t, p t = ENNReal.ofReal (p t).toReal := fun t =>
    (ENNReal.ofReal_toReal (hp t).2).symm
  -- the normalized function, as a probability measure on the signs
  set ν : Measure ℤˣ := ∑ t : ℤˣ, ENNReal.ofReal ((p t).toReal / (P + Q)) • Measure.dirac t
    with hν
  have hint : ∀ f : ℤˣ → ℝ, ∫ t, f t ∂ν = (P * f 1 + Q * f (-1)) / (P + Q) := fun f => by
    rw [hν, integral_finsetSum_measure fun t _ => Integrable.of_finite.smul_measure
      ENNReal.ofReal_ne_top, sum_units_int]
    simp only [integral_smul_measure, integral_dirac, smul_eq_mul, ← hP, ← hQ]
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    ring
  have : IsProbabilityMeasure ν := by
    constructor
    rw [hν, sum_apply, sum_units_int]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one, ← hP, ← hQ]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div,
      div_self (by positivity), ENNReal.ofReal_one]
  have hmag : ∫ t : ℤˣ, (t : ℝ) ∂ν = (P - Q) / (P + Q) := by
    rw [hint]
    simp [sub_eq_add_neg]
  set x := (P - Q) / (P + Q) * tanh J with hx
  set c := log (cosh J) + log (1 - x ^ 2) / 2 with hc
  refine ⟨(P + Q) * exp c, by positivity, fun s => ?_⟩
  have hpos : 0 < ∫ t : ℤˣ, exp (J * (s : ℝ) * (t : ℝ)) ∂ν := by
    rw [hint]
    positivity
  have hlog := MeasureTheory.log_integral_exp_mul_units ν J s
  rw [hmag, ← hx, ← hc] at hlog
  have hexp := congrArg exp hlog
  rw [exp_log hpos, exp_add, hint, div_eq_iff (by positivity)] at hexp
  rw [lintegral_count, tsum_fintype, sum_units_int, hval 1, hval (-1), ← hP, ← hQ,
    ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  linear_combination hexp

omit [Fintype V] [DecidableEq V] in
/-- **The Ising belief propagation product** is, up to a positive constant, the Boltzmann factor
of the effective field `h i + ∑ k ∈ T, artanh (a k i tanh J i k)`. -/
theorem exists_bpProduct_ising_eq {T : Finset V}
    (hm : ∀ k ∈ T, ∀ t, m k i t ≠ 0 ∧ m k i t ≠ ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℤˣ,
      bpProduct (fun i (s : ℤˣ) => ENNReal.ofReal (exp (h i * (s : ℝ))))
          (fun i j (s t : ℤˣ) => ENNReal.ofReal (exp (J i j * (s : ℝ) * (t : ℝ))))
          (fun _ => Measure.count) m i T s =
        ENNReal.ofReal (C * exp ((s : ℝ) * (h i + ∑ k ∈ T,
          artanh (((m k i 1).toReal - (m k i (-1)).toReal) /
            ((m k i 1).toReal + (m k i (-1)).toReal) * tanh (J i k))))) := by
  choose! C hC hsum using fun k (hk : k ∈ T) => exists_lintegral_exp_mul_eq (hm k hk) (J i k)
  refine ⟨∏ k ∈ T, C k, prod_pos hC, fun s => ?_⟩
  rw [bpProduct_apply, prod_congr rfl fun k hk => hsum k hk s,
    ← ENNReal.ofReal_prod_of_nonneg fun k hk => (mul_pos (hC k hk) (exp_pos _)).le,
    ← ENNReal.ofReal_mul (exp_pos _).le, prod_mul_distrib, ← exp_sum, mul_add, mul_sum,
    exp_add, mul_comm (h i)]
  congr 1
  ring

/-- The magnetization of a function proportional to `exp (s y)` is `tanh y`. -/
theorem magnetization_units_eq_tanh {f : ℤˣ → ℝ≥0∞} {C y : ℝ} (hC : 0 < C)
    (hf : ∀ s : ℤˣ, f s = ENNReal.ofReal (C * exp ((s : ℝ) * y))) :
    ((f 1).toReal - (f (-1)).toReal) / ((f 1).toReal + (f (-1)).toReal) = tanh y := by
  rw [hf, hf, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    tanh_eq]
  simp only [Units.val_one, Units.val_neg, Int.cast_neg, Int.cast_one, one_mul, neg_one_mul]
  rw [← mul_sub, ← mul_add, mul_div_mul_left _ _ hC.ne']

/-- **Equation (4.2)**, on any graph: if each message is proportional to the belief propagation
product of the messages entering its origin, then the cavity magnetizations satisfy
`a i j = tanh (h i + ∑ k ∈ N i \ {j}, artanh (a k i tanh J i k))`. -/
theorem cavityMagnetization_eq_tanh (hm0 : ∀ i j t, m i j t ≠ 0 ∧ m i j t ≠ ∞) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hc : c ≠ ∞)
    (hm : ∀ s, m i j s = c *
      bpProduct (fun i (s : ℤˣ) => ENNReal.ofReal (exp (h i * (s : ℝ))))
        (fun i j (s t : ℤˣ) => ENNReal.ofReal (exp (J i j * (s : ℝ) * (t : ℝ))))
        (fun _ => Measure.count) m i ((G.neighborFinset i).erase j) s) :
    ((m i j 1).toReal - (m i j (-1)).toReal) / ((m i j 1).toReal + (m i j (-1)).toReal) =
      tanh (h i + ∑ k ∈ (G.neighborFinset i).erase j,
        artanh (((m k i 1).toReal - (m k i (-1)).toReal) /
          ((m k i 1).toReal + (m k i (-1)).toReal) * tanh (J i k))) := by
  obtain ⟨C, hC, hbp⟩ := exists_bpProduct_ising_eq (h := h) (J := J) (i := i)
    (T := (G.neighborFinset i).erase j) fun k _ => hm0 k i
  refine magnetization_units_eq_tanh (mul_pos (ENNReal.toReal_pos hc0 hc) hC) fun s => ?_
  rw [hm, hbp, mul_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc]

/-- The weight of the Ising model, as a pairwise model, is the Boltzmann factor of its energy. -/
theorem pairWeight_univ_ising_eq (hJ : ∀ i j, J i j = J j i)
    (hΨs : ∀ (i j : V) (s t : ℤˣ), ENNReal.ofReal (exp (J i j * (s : ℝ) * (t : ℝ))) =
      ENNReal.ofReal (exp (J j i * (t : ℝ) * (s : ℝ)))) (x : V → ℤˣ) :
    G.pairWeight (fun i (s : ℤˣ) => ENNReal.ofReal (exp (h i * (s : ℝ))))
        (fun i j (s t : ℤˣ) => ENNReal.ofReal (exp (J i j * (s : ℝ) * (t : ℝ)))) hΨs univ x =
      ENNReal.ofReal (exp ((∑ v, h v * (x v : ℝ)) + ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun a b => J a b * (x a : ℝ) * (x b : ℝ),
          fun a b => by dsimp only; rw [hJ a b]; ring⟩ e)) := by
  have hsym : ∀ a b, J a b * (x a : ℝ) * (x b : ℝ) = J b a * (x b : ℝ) * (x a : ℝ) :=
    fun a b => by rw [hJ a b]; ring
  have he : ∀ e ∈ G.edgeFinset, Sym2.lift ⟨fun a b =>
        ENNReal.ofReal (exp (J a b * (x a : ℝ) * (x b : ℝ))), fun a b => hΨs a b _ _⟩ e =
      ENNReal.ofReal (exp (Sym2.lift ⟨fun a b => J a b * (x a : ℝ) * (x b : ℝ), hsym⟩ e)) := by
    intro e _
    induction e with
    | _ a b => rfl
  rw [pairWeight_apply, filter_true_of_mem fun e _ => by simp, prod_congr rfl he,
    ← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le,
    ← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le,
    ← ENNReal.ofReal_mul (prod_nonneg fun _ _ => (exp_pos _).le), ← exp_sum, ← exp_sum,
    ← exp_add]

/-- **Equation (4.3)**: on a tree, the magnetization of the Gibbs measure of the Ising model is
`tanh (h i + ∑ k ∈ N i, artanh (a k i tanh J i k))`, where the `a k i` are the cavity
magnetizations of any solution `m` of the belief propagation equations. -/
theorem IsTree.integral_tilted_ising_eq_tanh (hG : G.IsTree) (hJ : ∀ i j, J i j = J j i)
    (hm : ∀ i j, m i j =
      bpProduct (fun i (s : ℤˣ) => ENNReal.ofReal (exp (h i * (s : ℝ))))
        (fun i j (s t : ℤˣ) => ENNReal.ofReal (exp (J i j * (s : ℝ) * (t : ℝ))))
        (fun _ => Measure.count) m i ((G.neighborFinset i).erase j)) (i : V) :
    ∫ x : V → ℤˣ, ((x i : ℤˣ) : ℝ) ∂Measure.count.tilted (fun x : V → ℤˣ =>
        (∑ v, h v * (x v : ℝ)) + ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun a b => J a b * (x a : ℝ) * (x b : ℝ),
            fun a b => by dsimp only; rw [hJ a b]; ring⟩ e) =
      tanh (h i + ∑ k ∈ G.neighborFinset i,
        artanh (((m k i 1).toReal - (m k i (-1)).toReal) /
          ((m k i 1).toReal + (m k i (-1)).toReal) * tanh (J i k))) := by
  set ψ := fun i (s : ℤˣ) => ENNReal.ofReal (exp (h i * (s : ℝ))) with hψ
  set Ψ := fun i j (s t : ℤˣ) => ENNReal.ofReal (exp (J i j * (s : ℝ) * (t : ℝ))) with hΨ
  have hΨs : ∀ i j s t, Ψ i j s t = Ψ j i t s := fun i j s t => by
    simp only [hΨ, hJ i j]
    rw [mul_right_comm]
  have hsym : ∀ (x : V → ℤˣ) a b, J a b * (x a : ℝ) * (x b : ℝ) = J b a * (x b : ℝ) * (x a : ℝ) :=
    fun x a b => by rw [hJ a b]; ring
  set H := fun x : V → ℤˣ => (∑ v, h v * (x v : ℝ)) + ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun a b => J a b * (x a : ℝ) * (x b : ℝ), hsym x⟩ e with hH
  have hψm : ∀ i, Measurable (ψ i) := fun i => measurable_of_finite _
  have hΨm : ∀ i j, Measurable (uncurry (Ψ i j)) := fun i j => measurable_of_finite _
  have hW : ∀ x, G.pairWeight ψ Ψ hΨs univ x = ENNReal.ofReal (exp (H x)) :=
    pairWeight_univ_ising_eq hJ hΨs
  -- positivity of the messages and the effective field at `i`
  have hm0 : ∀ a b t, m a b t ≠ 0 ∧ m a b t ≠ ∞ :=
    hG.isAcyclic.message_ne_zero_ne_top (fun a s => ⟨by simp [exp_pos], ENNReal.ofReal_ne_top⟩)
      (fun a b s t => ⟨by simp [exp_pos], ENNReal.ofReal_ne_top⟩) hm
  obtain ⟨C, hC, hbp⟩ := exists_bpProduct_ising_eq (h := h) (J := J) (i := i)
    (T := G.neighborFinset i) fun k _ => hm0 k i
  set b := bpProduct ψ Ψ (fun _ => Measure.count) m i (G.neighborFinset i) with hb
  rw [← magnetization_units_eq_tanh hC (f := b) hbp]
  have hbtop : ∀ s, b s ≠ ∞ := fun s => by rw [hbp]; exact ENNReal.ofReal_ne_top
  -- the sums over configurations reduce to sums over the state of `i`
  have hsum : ∀ g : ℤˣ → ℝ≥0∞, ∑ x : V → ℤˣ, g (x i) * ENNReal.ofReal (exp (H x)) =
      g 1 * b 1 + g (-1) * b (-1) := fun g => by
    have := hG.lintegral_mul_pairWeight (ψ := ψ) (Ψ := Ψ) (hΨ := hΨs)
      (μ := fun _ => Measure.count) hψm hΨm hm i (g := g) (measurable_of_finite _)
    rw [Measure.pi_count, lintegral_count, tsum_fintype, lintegral_count, tsum_fintype,
      sum_units_int] at this
    simpa only [hW] using this
  have hreal : ∀ g : ℤˣ → ℝ, (∀ s, 0 ≤ g s) → ∑ x : V → ℤˣ, g (x i) * exp (H x) =
      g 1 * (b 1).toReal + g (-1) * (b (-1)).toReal := fun g hg => by
    have := congrArg ENNReal.toReal (hsum fun s => ENNReal.ofReal (g s))
    rw [ENNReal.toReal_sum fun x _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ENNReal.ofReal_ne_top,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hbtop 1))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hbtop (-1)))] at this
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg _),
      ENNReal.toReal_ofReal (exp_pos _).le] using this
  have hZ : ∑ x : V → ℤˣ, exp (H x) = (b 1).toReal + (b (-1)).toReal := by
    simpa using hreal (fun _ => 1) fun _ => zero_le_one
  have h1 : ∑ x : V → ℤˣ, (1 + ((x i : ℤˣ) : ℝ)) * exp (H x) = 2 * (b 1).toReal := by
    have := hreal (fun s => 1 + (s : ℝ)) fun s => by
      rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num
    rw [this]
    norm_num
  have hM : ∑ x : V → ℤˣ, exp (H x) * ((x i : ℤˣ) : ℝ) = (b 1).toReal - (b (-1)).toReal := by
    simp only [add_mul, one_mul, sum_add_distrib, hZ] at h1
    simp only [mul_comm (exp _)]
    linarith
  rw [integral_count_tilted]
  simp only [div_mul_eq_mul_div, ← sum_div]
  rw [hM, hZ]

end SimpleGraph

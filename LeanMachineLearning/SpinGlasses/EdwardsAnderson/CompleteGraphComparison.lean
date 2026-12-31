/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.CharacterEnergy
public import LeanMachineLearning.SpinGlasses.EdwardsAnderson.FreeEnergy
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import TauCeti.Combinatorics.SimpleGraph.Transitive.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiNeg
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.SpinGlasses.EdwardsAnderson.Superadditivity
import LeanMachineLearning.SpinGlasses.EdwardsAnderson.VarianceComparison
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# The Edwards–Anderson model on a vertex-transitive graph of large degree

Let `G` be a finite vertex-transitive graph in which every vertex has the degree `z`. The free
energy of the Edwards–Anderson model on `G` with Gaussian couplings of the strength `β / √z` is
close to the free energy of the Sherrington–Kirkpatrick model with the same number `N` of spins,
which is the model on the complete graph with the strength `β / √N`. The bounds hold for every `β`
and every such graph, and they do not depend on `N`.

## Main results

* `SpinGlasses.abs_edwardsAndersonFreeEnergy_sub_top_le_of_diagonalization`: the bound in terms of
  the eigenvalues of the adjacency matrix.
* `SpinGlasses.abs_edwardsAndersonFreeEnergy_sub_top_le_trace_pow`: the bound in terms of the return
  probability of the simple random walk.
* `SpinGlasses.abs_edwardsAndersonFreeEnergy_sub_top_le_rpow_degree`: the bound
  `(1 + 4 β²) z ^ (-1/5)`.

## References

* [E. Marinari, J.-C. Mourrat, G. Parisi, *The Edwards-Anderson model in large dimension*,
  arXiv:2612.39737, 2026], Theorem 1.2 and Proposition 5.2.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix
open SimpleGraph (edgeCharacter)

namespace SpinGlasses

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]

/-- The energy with one coupling for each unordered pair is the energy of the graph plus a part of
the diagonal pairs that does not depend on the spins. -/
private theorem characterEnergy_edgeCharacter_eq_add [DecidableRel G.Adj] {w : Sym2 V → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hw : ∀ a b, a ≠ b → w s(a, b) = if G.Adj a b then t ^ 2 else 0) (z : Sym2 V → ℝ)
    (x : V → ℤˣ) : characterEnergy edgeCharacter x (fun e => √(w e) * z e) =
      ∑ e : G.edgeSet, z e.val * (t * ((edgeCharacter e.val x : ℤ) : ℝ)) +
        ∑ e, (if e.IsDiag then √(w e) else 0) * z e := by
  rw [← Finset.sum_subtype (F := inferInstanceAs (Fintype G.edgeSet)) G.edgeFinset
    (fun _ => SimpleGraph.mem_edgeFinset) fun e => z e * (t * ((edgeCharacter e x : ℤ) : ℝ)),
    characterEnergy_apply, ← Finset.univ_inter G.edgeFinset]
  rw [← Finset.sum_ite_mem, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e with
  | _ a b =>
    by_cases hab : a = b
    · subst hab
      simp [edgeCharacter]
    · by_cases hG : G.Adj a b
      · simp only [hw a b hab, hG, ite_true, Real.sqrt_sq ht, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet, Sym2.mk_isDiag_iff, hab, ite_false, zero_mul, add_zero]
        ring
      · simp [hw a b hab, hG, hab]

/-- **The model with one coupling for each unordered pair.** If the variance of the coupling of a
pair is `t ^ 2` for the edges of `G` and `0` for the other pairs of distinct vertices, then the mean
of the logarithm of the partition function, for the uniform probability measure on the
configurations, is `-|V| (F_G(t) + log 2)`. The variances of the diagonal pairs do not matter,
because these pairs contribute a constant with mean zero. -/
theorem integral_log_eq_edwardsAndersonFreeEnergy [DecidableRel G.Adj]
    {w : Sym2 V → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hw : ∀ a b, a ≠ b → w s(a, b) = if G.Adj a b then t ^ 2 else 0) :
    ∫ z, Real.log (∫ x, Real.exp (characterEnergy edgeCharacter x fun e => √(w e) * z e)
      ∂uniformOn (Set.univ : Set (V → ℤˣ))) ∂(Measure.pi fun _ : Sym2 V => gaussianReal 0 1) =
        -(Fintype.card V * (edwardsAndersonFreeEnergy G (gaussianReal 0 1) t + Real.log 2)) := by
  have hE := characterEnergy_edgeCharacter_eq_add ht hw
  have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Sym2 V => gaussianReal 0 1)
    (Function.Embedding.subtype (· ∈ G.edgeSet))
  have hi := integrable_log_sum_exp_edgeCharacter (G := G) (μ := gaussianReal 0 1)
    ((memLp_id_gaussianReal 1).integrable le_rfl) t
  have hi' := hmp.integrable_comp_of_integrable hi
  have hZ (g : G.edgeSet → ℝ) : (∑ x : V → ℤˣ, Real.exp (∑ e : G.edgeSet,
      g e * (t * ((edgeCharacter e.val x : ℤ) : ℝ)))) ≠ 0 :=
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  have hlog (z : Sym2 V → ℝ) : Real.log (∫ x, Real.exp (characterEnergy edgeCharacter x
      fun e => √(w e) * z e) ∂uniformOn (Set.univ : Set (V → ℤˣ))) =
      Real.log (∑ x : V → ℤˣ, Real.exp (∑ e : G.edgeSet,
        z e.val * (t * ((edgeCharacter e.val x : ℤ) : ℝ)))) +
      ∑ e : Sym2 V, (if e.IsDiag then √(w e) else 0) * z e - Fintype.card V * Real.log 2 := by
    simp only [hE, Real.exp_add, integral_mul_const]
    have h2 : Real.log (Fintype.card (V → ℤˣ)) = Fintype.card V * Real.log 2 := by simp
    have hN : ((Fintype.card (V → ℤˣ) : ℝ))⁻¹ ≠ 0 := by positivity
    simp only [TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul]
    rw [Real.log_mul (mul_ne_zero hN (hZ fun e => z e.val)) (Real.exp_ne_zero _),
      Real.log_mul hN (hZ fun e => z e.val), Real.log_inv]
    rw [h2, Real.log_exp]
    ring
  have hd (e : Sym2 V) : Integrable (fun z : Sym2 V → ℝ => (if e.IsDiag then √(w e) else 0) * z e)
      (Measure.pi fun _ => gaussianReal 0 1) :=
    ((measurePreserving_eval (fun _ : Sym2 V => gaussianReal 0 1) e).integrable_comp_of_integrable
      (g := fun x : ℝ => x) ((memLp_id_gaussianReal 1).integrable le_rfl)).const_mul _
  have hd0 : ∫ z : Sym2 V → ℝ, ∑ e, (if e.IsDiag then √(w e) else 0) * z e
      ∂(Measure.pi fun _ => gaussianReal 0 1) = 0 := by
    rw [integral_finsetSum _ fun e _ => hd e]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [integral_const_mul, integral_comp_eval (μ := fun _ : Sym2 V => gaussianReal 0 1) (i := e)
      (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable, integral_id_gaussianReal, mul_zero]
  have h1 : Integrable (fun z : Sym2 V → ℝ => Real.log (∑ x : V → ℤˣ, Real.exp (∑ e : G.edgeSet,
      z e.val * (t * ((edgeCharacter e.val x : ℤ) : ℝ))))) (Measure.pi fun _ => gaussianReal 0 1) :=
    hi'
  have h2 := hmp.hasLaw.integral_comp hi.aestronglyMeasurable
  simp only [Function.comp_def] at h2
  have h3 := integrable_finsetSum Finset.univ fun e _ => hd e
  have h4 := h1.fun_add h3
  rw [integral_congr_ae (ae_of_all _ hlog), integral_sub h4 (integrable_const _),
    integral_add h1 h3, hd0]
  rw [mul_add, card_mul_edwardsAndersonFreeEnergy, ← h2]
  simp
  ring

/-- The mean log-partition function of a spin glass with independent centred Gaussian couplings of
the variances `w e`, one for each unordered pair. -/
local notation "𝐅[" w "]" => ∫ z, Real.log (∫ x, Real.exp (characterEnergy edgeCharacter x fun e =>
  √(w e) * z e) ∂uniformOn (Set.univ : Set (V → ℤˣ)))
    ∂Measure.pi fun _ : Sym2 V => gaussianReal 0 1

omit [DecidableEq V] [Fintype G.edgeSet] in
/-- **The variances of a regular graph.** The variance `1 / z` for each edge gives rows with the sum
`1`, and the symmetries of the graph preserve these variances. -/
private theorem exists_variances_of_isRegularOfDegree [DecidableRel G.Adj]
    (hG : G.IsVertexTransitive) {z : ℕ} (hd : G.IsRegularOfDegree z) (hz : 0 < z) :
    ∃ w : Sym2 V → ℝ, (∀ e, 0 ≤ w e) ∧ (∀ i, ∑ j, w s(i, j) = 1) ∧
      (∀ i j, ∃ π : Equiv.Perm V, π i = j ∧ ∀ e : Sym2 V, w (e.map π) = w e) ∧
      ∀ i j, w s(i, j) = ((z : ℝ)⁻¹ • G.adjMatrix ℝ) i j := by
  classical
  refine ⟨fun e => if e ∈ G.edgeSet then (z : ℝ)⁻¹ else 0, fun e => ?_, fun i => ?_,
    fun i j => ?_, fun i j => by simp [SimpleGraph.adjMatrix_apply]⟩
  · by_cases he : e ∈ G.edgeSet <;> simp [he]
  · have h1 := hd i
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter] at h1
    simp [Finset.sum_ite, h1, hz.ne']
  · obtain ⟨φ, hφ⟩ := SimpleGraph.isVertexTransitive_iff.1 hG i j
    refine ⟨φ.toEquiv, hφ, fun e => ?_⟩
    induction e with
    | _ a b => simp [φ.map_adj_iff]

/-- A bound for the model with one coupling for each unordered pair is a bound for the free
energies of the graph and of the complete graph. -/
private theorem abs_edwardsAndersonFreeEnergy_sub_top_le_of_abs_integral_log_sub_le [Nonempty V]
    [DecidableRel G.Adj] {z : ℕ} {w : Sym2 V → ℝ}
    (hw : ∀ i j, w s(i, j) = ((z : ℝ)⁻¹ • G.adjMatrix ℝ) i j) {β C : ℝ}
    (h : |𝐅[fun e => β ^ 2 * w e] - 𝐅[fun _ => β ^ 2 * (Fintype.card V : ℝ)⁻¹]| ≤
      Fintype.card V * C) :
    |edwardsAndersonFreeEnergy G (gaussianReal 0 1) (β / √z) -
      edwardsAndersonFreeEnergy (⊤ : SimpleGraph V) (gaussianReal 0 1) (β / √(Fintype.card V))| ≤
        C := by
  wlog hβ : 0 ≤ β generalizing β
  · have h' := this (β := -β) (by simpa only [neg_sq] using h) (by linarith)
    rwa [neg_div, neg_div, edwardsAndersonFreeEnergy_neg, edwardsAndersonFreeEnergy_neg] at h'
  have hN : (0 : ℝ) < Fintype.card V := by positivity
  rw [integral_log_eq_edwardsAndersonFreeEnergy (G := G) (t := β / √z) (by positivity)
    fun a b hab => ?_, integral_log_eq_edwardsAndersonFreeEnergy (G := ⊤)
    (t := β / √(Fintype.card V)) (by positivity) fun a b hab => ?_] at h
  · rw [abs_sub_comm] at h
    refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) h) hN
    rw [← abs_of_pos hN, ← abs_mul, abs_of_pos hN]
    congr 1
    ring
  · simp [hab, div_eq_mul_inv, mul_pow]
  · by_cases hab' : G.Adj a b <;> simp [hw, hab', div_eq_mul_inv, mul_pow]

variable {m : Type*} [Fintype m] [DecidableEq m] {U : Matrix V m ℝ} {l : m → ℝ}

/-- **The Edwards–Anderson model on a regular graph and the Sherrington–Kirkpatrick model,** in
terms of the eigenvalues `l` of the normalized adjacency matrix `z⁻¹ A`. The graph is
vertex-transitive and regular of degree `z ≥ 1`. The numbers `η > 0` and `K ≥ 1` are free
parameters, and `B` bounds the averages `|V|⁻¹ ∑ i, |l i| u i` for all weights
`0 ≤ u i ≤ 5 K² / (2 η)` with `∑ i, u i ≤ |V|`. -/
theorem abs_edwardsAndersonFreeEnergy_sub_top_le_of_diagonalization [Nonempty V]
    [DecidableRel G.Adj] (hG : G.IsVertexTransitive) {z : ℕ} (hd : G.IsRegularOfDegree z)
    (hz : 0 < z) (hU : U * Uᵀ = 1) (hU' : Uᵀ * U = 1)
    (hA : (z : ℝ)⁻¹ • G.adjMatrix ℝ = U * Matrix.diagonal l * Uᵀ) (β : ℝ) {η : ℝ}
    (hη : 0 < η) {K : ℕ} (hK : 0 < K) {B : ℝ}
    (hB : ∀ u : m → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 5 * K ^ 2 / (2 * η)) →
      ∑ i, u i ≤ Fintype.card V → ∑ i, |l i| * u i ≤ B * Fintype.card V) :
    |edwardsAndersonFreeEnergy G (gaussianReal 0 1) (β / √z) -
      edwardsAndersonFreeEnergy (⊤ : SimpleGraph V) (gaussianReal 0 1) (β / √(Fintype.card V))| ≤
        η + β ^ 2 / 4 * (13 / K + B) := by
  obtain ⟨w, h0, h1, htr, hw⟩ := exists_variances_of_isRegularOfDegree hG hd hz
  exact abs_edwardsAndersonFreeEnergy_sub_top_le_of_abs_integral_log_sub_le hw
    (abs_integral_log_sub_le_of_diagonalization h0 h1 htr hU hU'
      (hA ▸ Matrix.ext fun i j => hw i j) β hη hK hB)

/-- **The comparison in terms of return probabilities.** For a vertex-transitive graph `G` that is
regular of degree `z ≥ 1`, the number `tr ((z⁻¹ A) ^ (2 k)) / |V|` is the probability that the
simple random walk returns to its starting point after `2 k` steps. The difference between the free
energy of the Edwards–Anderson model on `G` and that of the Sherrington–Kirkpatrick model with the
same number of spins is small if this probability is small. The numbers `η > 0`, `K ≥ 1` and `k ≥ 1`
are free parameters. -/
theorem abs_edwardsAndersonFreeEnergy_sub_top_le_trace_pow [Nonempty V] [DecidableRel G.Adj]
    (hG : G.IsVertexTransitive) {z : ℕ} (hd : G.IsRegularOfDegree z)
    (hz : 0 < z) (β : ℝ) {η : ℝ} (hη : 0 < η) {K k : ℕ} (hK : 0 < K) (hk : 0 < k) :
    |edwardsAndersonFreeEnergy G (gaussianReal 0 1) (β / √z) -
      edwardsAndersonFreeEnergy (⊤ : SimpleGraph V) (gaussianReal 0 1) (β / √(Fintype.card V))| ≤
        η + β ^ 2 / 4 * (13 / K + (5 * K ^ 2 / (2 * η) *
          ((((z : ℝ)⁻¹ • G.adjMatrix ℝ) ^ (2 * k)).trace / Fintype.card V)) ^
            ((2 * k : ℕ) : ℝ)⁻¹) := by
  obtain ⟨w, h0, h1, htr, hw⟩ := exists_variances_of_isRegularOfDegree hG hd hz
  have h := abs_integral_log_sub_le_trace_pow h0 h1 htr β hη hK hk
  rw [show (Matrix.of fun i j => w s(i, j)) = (z : ℝ)⁻¹ • G.adjMatrix ℝ from
    Matrix.ext fun i j => hw i j] at h
  exact abs_edwardsAndersonFreeEnergy_sub_top_le_of_abs_integral_log_sub_le hw h

/-- **The Edwards–Anderson model is close to the Sherrington–Kirkpatrick model if the degree is
large.** For every vertex-transitive graph `G` that is regular of degree `z ≥ 1`, and every `β`, the
free energy of the Edwards–Anderson model at `β / √z` differs from the free energy of the
Sherrington–Kirkpatrick model with the same number of spins by at most `(1 + 4 β²) z ^ (-1/5)`. -/
theorem abs_edwardsAndersonFreeEnergy_sub_top_le_rpow_degree [Nonempty V] [DecidableRel G.Adj]
    (hG : G.IsVertexTransitive) {z : ℕ} (hd : G.IsRegularOfDegree z) (hz : 0 < z) (β : ℝ) :
    |edwardsAndersonFreeEnergy G (gaussianReal 0 1) (β / √z) -
      edwardsAndersonFreeEnergy (⊤ : SimpleGraph V) (gaussianReal 0 1) (β / √(Fintype.card V))| ≤
        (1 + 4 * β ^ 2) * (z : ℝ) ^ (-(1 / 5) : ℝ) := by
  obtain ⟨w, h0, h1, htr, hw⟩ := exists_variances_of_isRegularOfDegree hG hd hz
  have hs (i : V) : ∑ j, w s(i, j) ^ 2 = (z : ℝ)⁻¹ := by
    have h (j : V) : w s(i, j) ^ 2 = (z : ℝ)⁻¹ * w s(i, j) := by
      by_cases hij : G.Adj i j <;> simp [hw, SimpleGraph.adjMatrix_apply, hij, sq]
    simp only [h, ← Finset.mul_sum, h1, mul_one]
  refine abs_edwardsAndersonFreeEnergy_sub_top_le_of_abs_integral_log_sub_le hw
    ((abs_integral_log_sub_le_rpow_sum_sq h0 h1 htr (fun i => (hs i).le) β).trans_eq ?_)
  rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]

end SpinGlasses

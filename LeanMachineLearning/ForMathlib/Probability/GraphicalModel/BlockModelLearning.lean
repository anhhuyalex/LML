/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpDeriv
import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.DegreeSum
import LeanMachineLearning.ForMathlib.Probability.GraphicalModel.NormalizedProduct
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Algebra.BigOperators.Finset.NormalizeWeights
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Learning the parameters of the stochastic block model

Krzakala–Zdeborová, Exercise 10.2: at a belief propagation fixed point, stationarity of the Bethe
free entropy in the group fractions `n` and the affinities `c` gives the update rules
(10.27)–(10.28) and (10.45)–(10.46).

The messages `χ` live on the darts of a graph `G`, the field is `c *ᵥ m` with `m` the average of
the vertex marginals, and the Bethe free entropy is, up to the factor `1 / N`,
`∑ i, log Zⁱ - (1 / 2) ∑ b, log Zᵇ + (N / 2) m ⬝ᵥ c *ᵥ m`, the middle sum running over darts.
The messages, the field average `m` included, are held fixed when the parameters vary.

The global term is written with the marginal average `m`, where (10.23) has the average degree
`c / 2 = n ⬝ᵥ c *ᵥ n / 2`. The two agree at `m = n`. With `m` the stationarity identities are
exact; with `n` the derivative in `n` has the extra term `c *ᵥ n`, which is constant only for
balanced affinities.

If every label has the same average degree `d`, the constant messages `χ = n` are a fixed point
(`BlockModel.bpUpdate_const`), and the Bethe free entropy there is `-(d / 2) * (1 - log d)` per
vertex.

## Main results

* `BlockModel.betheFreeEntropy_const`: the Bethe free entropy at constant messages.
* `BlockModel.paramagnet_betheFreeEntropy`: the paramagnetic free entropy (10.31).
* `BlockModel.hasDerivAt_betheFreeEntropy_fraction`: the derivative in the group fractions.
* `BlockModel.hasDerivAt_betheFreeEntropy_affinity`: the derivative in the affinities.
-/

@[expose] public section

open Finset Matrix TauCeti

namespace BlockModel

variable {V Λ : Type*} [Fintype V] [DecidableEq V] [Fintype Λ] (G : SimpleGraph V)
  [Fintype G.Dart]

/-- The unnormalized marginal of the vertex `i`: fraction, field and incoming messages. -/
noncomputable def vertexWeight (n m : Λ → ℝ) (c : Matrix Λ Λ ℝ) (χ : G.Dart → Λ → ℝ) (i : V)
    (t : Λ) : ℝ :=
  n t * Real.exp (-(c *ᵥ m) t) * ∏ a : G.Dart with a.snd = i, (c *ᵥ χ a) t

omit [Fintype V] in
theorem vertexWeight_def (n m : Λ → ℝ) (c : Matrix Λ Λ ℝ) (χ : G.Dart → Λ → ℝ) (i : V) (t : Λ) :
    vertexWeight G n m c χ i t =
      n t * Real.exp (-(c *ᵥ m) t) * ∏ a : G.Dart with a.snd = i, (c *ᵥ χ a) t := (rfl)

/-- The Bethe free entropy (10.23), multiplied by `N`, with the global term written with the
average `m` of the vertex marginals. -/
noncomputable def betheFreeEntropy (n m : Λ → ℝ) (c : Matrix Λ Λ ℝ) (χ : G.Dart → Λ → ℝ) : ℝ :=
  ∑ i, Real.log (∑ t, vertexWeight G n m c χ i t) -
      (∑ b : G.Dart, Real.log (χ b ⬝ᵥ c *ᵥ χ b.symm)) / 2 +
    Fintype.card V / 2 * (m ⬝ᵥ c *ᵥ m)

theorem betheFreeEntropy_def (n m : Λ → ℝ) (c : Matrix Λ Λ ℝ) (χ : G.Dart → Λ → ℝ) :
    betheFreeEntropy G n m c χ =
      ∑ i, Real.log (∑ t, vertexWeight G n m c χ i t) -
          (∑ b : G.Dart, Real.log (χ b ⬝ᵥ c *ᵥ χ b.symm)) / 2 +
        Fintype.card V / 2 * (m ⬝ᵥ c *ᵥ m) := (rfl)

/-- The Bethe free entropy at the constant messages `χ = n`, when each label has the same average
degree `c *ᵥ n = d` (10.29). The site factors (10.22) are `exp (-d) * d ^ deg i`, and the edge
factors (10.20) are `d`. -/
theorem betheFreeEntropy_const [DecidableRel G.Adj] {n : Λ → ℝ} {c : Matrix Λ Λ ℝ} {d : ℝ}
    (hn : ∑ t, n t = 1) (hc : ∀ t, (c *ᵥ n) t = d) :
    betheFreeEntropy G n n c (fun _ => n) =
      ∑ i, Real.log (Real.exp (-d) * d ^ G.degree i) - G.edgeFinset.card * Real.log d +
        Fintype.card V / 2 * d := by
  have hcn : c *ᵥ n = fun _ => d := funext hc
  have hd : n ⬝ᵥ (fun _ : Λ => d) = d := by rw [dotProduct, ← sum_mul, hn, one_mul]
  have hdeg (i : V) : #{a : G.Dart | a.snd = i} = G.degree i := by
    rw [← G.dart_fst_fiber_card_eq_degree i]
    exact card_bij (fun a _ => a.symm) (by simp)
      (fun a _ b _ h => by simpa using congrArg SimpleGraph.Dart.symm h)
      fun b hb => ⟨b.symm, by simpa using hb, by simp⟩
  have hw (i : V) : ∑ t, vertexWeight G n n c (fun _ => n) i t =
      Real.exp (-d) * d ^ G.degree i := by
    simp only [vertexWeight_def, hcn, prod_const, hdeg, mul_assoc]
    rw [← sum_mul, hn, one_mul]
  have h2 : (Fintype.card G.Dart : ℝ) = 2 * G.edgeFinset.card :=
    by
    rw [← Nat.card_eq_fintype_card, @Nat.card_eq_fintype_card _ SimpleGraph.Dart.fintype]
    exact_mod_cast G.dart_card_eq_twice_card_edges
  simp only [betheFreeEntropy_def, hw, hcn, hd, sum_const, card_univ, nsmul_eq_mul, h2]
  ring

/-- **The paramagnetic Bethe free entropy** (10.31). On a graph with `N` vertices and average
degree `d`, the Bethe free entropy (10.23) at the uninformative fixed point `χ = n` is
`-(d / 2) * (1 - log d)` per vertex. -/
theorem paramagnet_betheFreeEntropy [DecidableRel G.Adj] [Nonempty V] {n : Λ → ℝ}
    {c : Matrix Λ Λ ℝ} {d : ℝ} (hn : ∑ t, n t = 1) (hc : ∀ t, (c *ᵥ n) t = d) (hd : 0 < d)
    (hdeg : (2 * G.edgeFinset.card : ℝ) = d * Fintype.card V) :
    (Fintype.card V : ℝ)⁻¹ * betheFreeEntropy G n n c (fun _ => n) =
      -(d / 2) * (1 - Real.log d) := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hM : (G.edgeFinset.card : ℝ) = d * Fintype.card V / 2 := by linarith
  rw [betheFreeEntropy_const G hn hc, G.sum_log_mul_pow_degree (Real.exp_pos _).ne' hd.ne',
    Real.log_exp, hM]
  field_simp
  ring

/-- **Stationarity in the group fractions** (10.45). If `N m` is the sum of the vertex marginals,
the derivative in the direction `δ` is `N ∑ t, m t * δ t / n t`. At `n = m` it is `N ∑ t, δ t`,
which vanishes on the directions preserving the normalization of `n`. -/
theorem hasDerivAt_betheFreeEntropy_fraction {n m δ : Λ → ℝ} {c : Matrix Λ Λ ℝ}
    {χ : G.Dart → Λ → ℝ} (hn : ∀ t, n t ≠ 0) (hZ : ∀ i, ∑ t, vertexWeight G n m c χ i t ≠ 0)
    (hm : ∀ t, ∑ i, normalizeWeights (vertexWeight G n m c χ i) t = Fintype.card V * m t) :
    HasDerivAt (fun y : ℝ => betheFreeEntropy G (n + y • δ) m c χ)
      (Fintype.card V * ∑ t, m t * δ t / n t) 0 := by
  have hw (i : V) (t : Λ) : HasDerivAt (fun y : ℝ => vertexWeight G (n + y • δ) m c χ i t)
      (vertexWeight G (n + (0 : ℝ) • δ) m c χ i t * (δ t / n t)) 0 := by
    simp only [vertexWeight_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ((((hasDerivAt_mul_const (δ t)).const_add (n t)).mul_const _).mul_const _).congr_deriv ?_
    have := hn t
    field_simp
    ring
  have h (i : V) := hasDerivAt_log_sum_of_logDeriv (hw i) (by simpa using hZ i)
  simp only [zero_smul, add_zero] at h
  simp only [betheFreeEntropy_def]
  refine (((HasDerivAt.fun_sum fun i _ => h i).sub_const _).add_const _).congr_deriv ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_mul, hm]
  ring

omit [Fintype V] in
/-- At a belief propagation fixed point the marginal of the initial vertex of a dart is the
normalized product of the two messages on its edge. -/
theorem normalizeWeights_vertexWeight_dart {n m : Λ → ℝ} {c : Matrix Λ Λ ℝ}
    {χ u : G.Dart → Λ → ℝ}
    (hu : ∀ b t, u b t = n t * Real.exp (-(c *ᵥ m) t) *
      ∏ a : G.Dart with a.snd = b.fst ∧ b ≠ a.symm, (c *ᵥ χ a) t)
    (hfix : ∀ b, χ b = normalizeWeights (u b)) {b : G.Dart} (hu0 : ∑ t, u b t ≠ 0) (t : Λ) :
    normalizeWeights (vertexWeight G n m c χ b.fst) t =
      χ b t * (c *ᵥ χ b.symm) t / (χ b ⬝ᵥ c *ᵥ χ b.symm) := by
  have hsplit (s : Λ) : vertexWeight G n m c χ b.fst s =
      (∑ r, u b r) * (χ b s * (c *ᵥ χ b.symm) s) := by
    have hset : univ.filter (fun a : G.Dart => a.snd = b.fst) =
        insert b.symm (univ.filter fun a : G.Dart => a.snd = b.fst ∧ b ≠ a.symm) := by
      ext a
      simp only [mem_insert, mem_filter, mem_univ, true_and]
      constructor
      · intro ha
        by_cases h : b = a.symm
        · exact Or.inl (by rw [h, SimpleGraph.Dart.symm_symm])
        · exact Or.inr ⟨ha, h⟩
      · rintro (rfl | ha)
        exacts [rfl, ha.1]
    have hs : (∑ r, u b r) * χ b s = u b s := by
      rw [hfix, normalizeWeights_apply, mul_div_cancel₀ _ hu0]
    calc _ = u b s * (c *ᵥ χ b.symm) s := by
          rw [vertexWeight_def, hset, prod_insert (by simp), hu]
          ring
      _ = _ := by rw [← mul_assoc, hs]
  rw [show vertexWeight G n m c χ b.fst = fun s => (∑ r, u b r) * (χ b s * (c *ᵥ χ b.symm) s)
    from funext hsplit, normalizeWeights_const_mul hu0, normalizeWeights_apply]
  rfl

omit [Fintype V] in
/-- The derivative of the vertex terms in the affinities, before summing over the vertices. -/
private theorem hasDerivAt_log_sum_vertexWeight {n m : Λ → ℝ} {c Δ : Matrix Λ Λ ℝ}
    {χ : G.Dart → Λ → ℝ} {i : V} (hpos : ∀ a t, (c *ᵥ χ a) t ≠ 0)
    (hZ : ∑ t, vertexWeight G n m c χ i t ≠ 0) :
    HasDerivAt (fun y : ℝ => Real.log (∑ t, vertexWeight G n m (c + y • Δ) χ i t))
      (∑ t, normalizeWeights (vertexWeight G n m c χ i) t *
        (∑ a : G.Dart with a.snd = i, (Δ *ᵥ χ a) t / (c *ᵥ χ a) t - (Δ *ᵥ m) t)) 0 := by
  have haff (v : Λ → ℝ) (t : Λ) (y : ℝ) :
      ((c + y • Δ) *ᵥ v) t = (c *ᵥ v) t + y * (Δ *ᵥ v) t := by
    simp [add_mulVec, smul_mulVec]
  have hlin (p q : ℝ) : HasDerivAt (fun y => p + y * q) q 0 :=
    (hasDerivAt_mul_const q).const_add p
  have hw (t : Λ) : HasDerivAt (fun y : ℝ => vertexWeight G n m (c + y • Δ) χ i t)
      (vertexWeight G n m (c + (0 : ℝ) • Δ) χ i t *
        (∑ a : G.Dart with a.snd = i, (Δ *ᵥ χ a) t / (c *ᵥ χ a) t - (Δ *ᵥ m) t)) 0 := by
    simp only [vertexWeight_def, haff]
    refine (((hlin _ _).neg.exp.const_mul (n t)).mul (HasDerivAt.fun_finsetProd fun a _ =>
      hlin ((c *ᵥ χ a) t) ((Δ *ᵥ χ a) t))).congr_deriv ?_
    have hP : ∑ a : G.Dart with a.snd = i, (∏ e ∈ (univ.filter fun a : G.Dart => a.snd = i).erase a,
          ((c *ᵥ χ e) t + 0 * (Δ *ᵥ χ e) t)) • (Δ *ᵥ χ a) t =
        (∏ a : G.Dart with a.snd = i, (c *ᵥ χ a) t) *
          ∑ a : G.Dart with a.snd = i, (Δ *ᵥ χ a) t / (c *ᵥ χ a) t := by
      rw [mul_sum]
      refine sum_congr rfl fun a ha => ?_
      simp only [zero_mul, add_zero, smul_eq_mul]
      rw [← prod_erase_mul _ (fun e => (c *ᵥ χ e) t) ha]
      field_simp [hpos a t]
    rw [hP]
    simp only [Pi.neg_apply, zero_mul, add_zero]
    ring
  simpa only [zero_smul, add_zero] using hasDerivAt_log_sum_of_logDeriv hw (by simpa using hZ)

/-- **Stationarity in the affinities** (10.46). At a belief propagation fixed point, with `N m` the
sum of the vertex marginals, the derivative of the Bethe free entropy in the symmetric direction `Δ`
is half of `∑ b, χ b ⬝ᵥ Δ *ᵥ χ b.symm / Zᵇ - N (m ⬝ᵥ Δ *ᵥ m)`. Its vanishing for the indicator of a
pair of labels is the update rule (10.28). -/
theorem hasDerivAt_betheFreeEntropy_affinity {n m : Λ → ℝ}
    {c Δ : Matrix Λ Λ ℝ} {χ u : G.Dart → Λ → ℝ}
    (hu : ∀ b t, u b t = n t * Real.exp (-(c *ᵥ m) t) *
      ∏ a : G.Dart with a.snd = b.fst ∧ b ≠ a.symm, (c *ᵥ χ a) t)
    (hfix : ∀ b, χ b = normalizeWeights (u b)) (hu0 : ∀ b, ∑ t, u b t ≠ 0)
    (hpos : ∀ a t, (c *ᵥ χ a) t ≠ 0) (hE : ∀ b : G.Dart, χ b ⬝ᵥ c *ᵥ χ b.symm ≠ 0)
    (hZ : ∀ i, ∑ t, vertexWeight G n m c χ i t ≠ 0)
    (hm : ∀ t, ∑ i, normalizeWeights (vertexWeight G n m c χ i) t = Fintype.card V * m t) :
    HasDerivAt (fun y : ℝ => betheFreeEntropy G n m (c + y • Δ) χ)
      ((∑ b : G.Dart, (χ b ⬝ᵥ Δ *ᵥ χ b.symm) / (χ b ⬝ᵥ c *ᵥ χ b.symm) -
        Fintype.card V * (m ⬝ᵥ Δ *ᵥ m)) / 2) 0 := by
  have hlin (v w : Λ → ℝ) : HasDerivAt (fun y : ℝ => v ⬝ᵥ (c + y • Δ) *ᵥ w) (v ⬝ᵥ Δ *ᵥ w) 0 := by
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact (hasDerivAt_mul_const _).const_add _
  have hedge (b : G.Dart) := (hlin (χ b) (χ b.symm)).log (by simpa using hE b)
  simp only [zero_smul, add_zero] at hedge
  simp only [betheFreeEntropy_def]
  refine (((HasDerivAt.fun_sum fun i _ => hasDerivAt_log_sum_vertexWeight G hpos (hZ i)).sub
    ((HasDerivAt.fun_sum fun b _ => hedge b).div_const 2)).add
    ((hlin m m).const_mul _)).congr_deriv ?_
  have hin : ∑ i, ∑ t, normalizeWeights (vertexWeight G n m c χ i) t *
      ∑ a : G.Dart with a.snd = i, (Δ *ᵥ χ a) t / (c *ᵥ χ a) t =
      ∑ b : G.Dart, (χ b ⬝ᵥ Δ *ᵥ χ b.symm) / (χ b ⬝ᵥ c *ᵥ χ b.symm) := by
    have h1 (i : V) : ∑ t, normalizeWeights (vertexWeight G n m c χ i) t *
        ∑ a : G.Dart with a.snd = i, (Δ *ᵥ χ a) t / (c *ᵥ χ a) t =
        ∑ a : G.Dart with a.snd = i, ∑ t, normalizeWeights (vertexWeight G n m c χ a.snd) t *
          ((Δ *ᵥ χ a) t / (c *ᵥ χ a) t) := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun a ha => by rw [(mem_filter.1 ha).2]
    simp only [h1]
    rw [sum_fiberwise]
    refine Fintype.sum_equiv (Function.Involutive.toPerm _ SimpleGraph.Dart.symm_involutive) _ _
      fun a => ?_
    have hfst : a.snd = a.symm.fst := rfl
    simp only [Function.Involutive.coe_toPerm, hfst,
      normalizeWeights_vertexWeight_dart G hu hfix (hu0 _), SimpleGraph.Dart.symm_symm]
    rw [show χ a.symm ⬝ᵥ Δ *ᵥ χ a = ∑ t, χ a.symm t * (Δ *ᵥ χ a) t from rfl, sum_div]
    refine sum_congr rfl fun t _ => ?_
    field_simp [hpos a t]
  have hfield : ∑ i, ∑ t, normalizeWeights (vertexWeight G n m c χ i) t * (Δ *ᵥ m) t =
      Fintype.card V * (m ⬝ᵥ Δ *ᵥ m) := by
    rw [sum_comm, dotProduct, mul_sum]
    exact sum_congr rfl fun t _ => by rw [← sum_mul, hm, mul_assoc]
  simp only [mul_sub, sum_sub_distrib, hin, hfield]
  ring

end BlockModel

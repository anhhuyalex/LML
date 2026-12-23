/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.DegreeSum
public import LeanMachineLearning.ForMathlib.Probability.GraphicalModel.NormalizedProduct
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Combinatorics.SimpleGraph.Hashimoto
public import TauCeti.LinearAlgebra.Matrix.Centering

/-!
# Belief propagation for the stochastic block model

Krzakala–Zdeborová, Sections 10.3 and 10.4. Labels live in a finite type `Λ`, `c : Λ → Λ → ℝ` is
the affinity matrix, `n : Λ → ℝ` the group fractions, and the update of a message with weights `w`
(the fractions times the field factor `exp (-h)`) and incoming messages `χ` indexed by `T` is
proportional to `w a * ∏ k ∈ T, ∑ b, c a b * χ k b` (10.15).

The graph is *balanced* when every label has the same average degree, `∑ b, c a b * n b = d`
(10.29). The errors made by dropping non-edge factors, (10.13)–(10.16), are bounds on
normalized weights: see `TauCeti.sum_abs_normalizeWeights_mul_prod_one_sub_sub_le`. Then constant
messages equal to `n` are a fixed point (10.30), the derivative of the
update there is `n a * (c a b / d - 1)` (10.33), and the Bethe free entropy is
`-(d / 2) * (1 - log d)` (10.31). For two affinities, equal group sizes and degree `d`, the
stability criterion `d * λ² > 1` reads `|c_in - c_out| > q * √d` (10.37).

The Potts model of Section 6 is the case `c a b = 1 - θ * [a = b]` with `n = 1 / q`, so the
Jacobian below is also (6.19).

## Main results

* `BlockModel.bpUpdate_const`: the paramagnetic fixed point (10.30).
* `BlockModel.hasDerivAt_bpUpdate_const`: the transfer matrix (10.33).
* `BlockModel.hasDerivAt_bpUpdate_dart`: belief propagation linearised around the paramagnet is
  the Kronecker product of the non-backtracking matrix and the transfer matrix (10.39)–(10.41).
* `BlockModel.transferMatrix_eq_smul_centeringMatrix`: its eigenvalues for two affinities (10.37).
* `BlockModel.one_lt_mul_sq_iff`: the Kesten–Stigum condition (10.36)–(10.37).
* `BlockModel.paramagnet_betheFreeEntropy`: the paramagnetic free entropy (10.31).
-/

@[expose] public section

open Finset Real TauCeti
open scoped Kronecker Matrix

namespace BlockModel

variable {Λ κ : Type*} [Fintype Λ]

/-- **The paramagnetic fixed point** (10.30). When each label has the same weighted row sum
`d` (10.29), a label-independent field and constant incoming messages `n` give back `n`
provided the common factor is nonzero. -/
theorem bpUpdate_const {𝕜 : Type*} [Semifield 𝕜] {n : Λ → 𝕜} {c : Λ → Λ → 𝕜} {d e : 𝕜}
    (hn : ∑ a, n a = 1) (hc : ∀ a, ∑ b, c a b * n b = d) (T : Finset κ)
    (hscale : e * d ^ T.card ≠ 0) :
    normalizeWeights (fun a => n a * e * ∏ _k ∈ T, ∑ b, c a b * n b) = n := by
  have hweight (a : Λ) : n a * e * d ^ T.card = (e * d ^ T.card) * n a := by ac_rfl
  simp only [hc, prod_const, hweight, normalizeWeights_const_mul hscale]
  funext a
  simp [hn]

/-- **The transfer matrix** (10.33). In a balanced graph, the derivative of the update at
the paramagnetic fixed point in entry `b` of incoming message `k₀` is `n a * (c a b / d - 1)`.
Only column `b` needs the corresponding weighted column sum, which follows from symmetry. -/
theorem hasDerivAt_bpUpdate_const [DecidableEq Λ] [DecidableEq κ] {n : Λ → ℝ} {c : Λ → Λ → ℝ}
    {d e : ℝ} (hn : ∑ a, n a = 1) (hc : ∀ a, ∑ b, c a b * n b = d)
    (hd : d ≠ 0) (he : e ≠ 0) {T : Finset κ} {k₀ : κ} (hk₀ : k₀ ∈ T) (a b : Λ)
    (hcol : ∑ i, n i * c i b = d) :
    HasDerivAt (fun y => normalizeWeights (fun i => n i * e * ∏ k ∈ T,
      ∑ j, c i j * (n j + if k = k₀ ∧ j = b then y else 0)) a) (n a * (c a b / d - 1)) 0 := by
  have hfactor (i : Λ) (k : κ) (y : ℝ) :
      ∑ j, c i j * (n j + if k = k₀ ∧ j = b then y else 0) =
        d + (if k = k₀ then c i b else 0) * y := by
    by_cases hk : k = k₀ <;> simp [hk, mul_add, sum_add_distrib, hc, mul_ite]
  simp only [hfactor]
  refine (hasDerivAt_normalizeWeights_mul_prod T hn (fun _ => d) (fun _ _ => hd) he
    (fun k i => if k = k₀ then c i b else 0) a).congr_deriv ?_
  have hv (k : κ) (i : Λ) : (if k = k₀ then c i b else 0) - (∑ j, n j * if k = k₀ then c j b else 0)
      = if k = k₀ then c i b - d else 0 := by
    split_ifs <;> simp [hcol]
  simp only [hv, ite_div, zero_div, sum_ite_eq' T k₀, ite_eq_left hk₀, sub_div, div_self hd]

/-- **Linearised belief propagation** (10.39)–(10.41). Perturb all messages on the darts of `G` by
`y * ε`. The derivative of the updated message on the dart `b` in label `t` is the entry `(b, t)`
of `(Bᵀ ⊗ T) ε`, where `B` is the non-backtracking matrix and `T a c = n a * (c a c / d - 1)`
is the transfer matrix (10.33). -/
theorem hasDerivAt_bpUpdate_dart {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.Dart] {n : Λ → ℝ} {c : Λ → Λ → ℝ} {d e : ℝ} (hn : ∑ a, n a = 1)
    (hc : ∀ a, ∑ b, c a b * n b = d) (hcol : ∀ b, ∑ a, n a * c a b = d) (hd : d ≠ 0)
    (he : e ≠ 0) (ε : G.Dart × Λ → ℝ) (b : G.Dart) (t : Λ) :
    HasDerivAt (fun y => normalizeWeights (fun i => n i * e *
        ∏ a : G.Dart with a.snd = b.fst ∧ b ≠ a.symm, ∑ j, c i j * (n j + y * ε (a, j))) t)
      ((((G.hashimotoMatrix ℝ)ᵀ ⊗ₖ Matrix.of fun i j => n i * (c i j / d - 1)) *ᵥ ε) (b, t)) 0 := by
  have hfactor (i : Λ) (a : G.Dart) (y : ℝ) :
      ∑ j, c i j * (n j + y * ε (a, j)) = d + (∑ j, c i j * ε (a, j)) * y := by
    simp only [mul_add, sum_add_distrib, hc, sum_mul]
    exact congrArg _ (sum_congr rfl fun j _ => by ring)
  simp only [hfactor]
  refine (hasDerivAt_normalizeWeights_mul_prod _ hn (fun _ => d) (fun _ _ => hd) he
    (fun a i => ∑ j, c i j * ε (a, j)) t).congr_deriv ?_
  have hmean (a : G.Dart) : ∑ i, n i * ∑ j, c i j * ε (a, j) = d * ∑ j, ε (a, j) := by
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by rw [← sum_mul, hcol]
  have hterm (a : G.Dart) : (∑ j, c t j * ε (a, j) - d * ∑ j, ε (a, j)) / d =
      ∑ j, (c t j / d - 1) * ε (a, j) := by
    rw [mul_sum, ← sum_sub_distrib, sum_div]
    exact sum_congr rfl fun j _ => by field_simp
  simp only [hmean, hterm]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, sum_filter,
    Matrix.kroneckerMap_apply, Matrix.transpose_apply, SimpleGraph.hashimotoMatrix_apply,
    Matrix.of_apply, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  split_ifs <;> simp [mul_assoc, mul_sum]

/-- The equal-size two-affinity transfer matrix in (10.37) is a scalar multiple of the
centering matrix. Its action on a vector follows from `Matrix.centeringMatrix_mulVec_apply`. -/
theorem transferMatrix_eq_smul_centeringMatrix [DecidableEq Λ] {cin cout d : ℝ} (hd : d ≠ 0)
    (hbal : (Fintype.card Λ : ℝ) * d = cin + (Fintype.card Λ - 1) * cout) :
    Matrix.of (fun a b : Λ =>
      (Fintype.card Λ : ℝ)⁻¹ * ((if a = b then cin else cout) / d - 1)) =
      ((cin - cout) / (Fintype.card Λ * d)) • Matrix.centeringMatrix Λ := by
  ext a b
  have hq : (Fintype.card Λ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨a⟩).ne'
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.centeringMatrix_apply]
  split_ifs <;> field_simp <;> linear_combination -hbal

/-- **The Kesten–Stigum condition** (10.36)–(10.37): with average degree `d` and second eigenvalue
`(c_in - c_out) / (q * d)`, the paramagnet is unstable exactly when `|c_in - c_out| > q * √d`. -/
theorem one_lt_mul_sq_iff {q d x : ℝ} (hq : 0 < q) (hd : 0 < d) :
    1 < d * (x / (q * d)) ^ 2 ↔ q * √d < |x| := by
  have h : d * (x / (q * d)) ^ 2 = x ^ 2 / (q * √d) ^ 2 := by
    rw [mul_pow, sq_sqrt hd.le]
    field_simp
  rw [h, one_lt_div (by positivity), sq_lt_sq, abs_of_pos (mul_pos hq (sqrt_pos.2 hd))]

/-- **The paramagnetic Bethe free entropy** (10.31). On a graph with `N` vertices and average
degree `d`, the site terms (10.22) at constant messages are `exp (-d) * d ^ deg` and the edge
terms (10.20) are `d`, so (10.23) equals `-(d / 2) * (1 - log d)`. -/
theorem paramagnet_betheFreeEntropy {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℝ} (hd : 0 < d)
    (hdeg : (2 * G.edgeFinset.card : ℝ) = d * Fintype.card V) :
    (Fintype.card V : ℝ)⁻¹ * ∑ i, log (exp (-d) * d ^ G.degree i) -
        (Fintype.card V : ℝ)⁻¹ * ∑ _e ∈ G.edgeFinset, log d + d / 2 =
      -(d / 2) * (1 - log d) := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hM : (G.edgeFinset.card : ℝ) = d * Fintype.card V / 2 := by linarith
  rw [G.sum_log_mul_pow_degree (exp_pos _).ne' hd.ne', log_exp, sum_const, nsmul_eq_mul, hM]
  field_simp
  ring

end BlockModel

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.GraphicalModel.NormalizedProduct
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Belief propagation for the stochastic block model

Krzakala–Zdeborová, Sections 10.3 and 10.4. Labels live in a finite type `Λ`, `c : Λ → Λ → ℝ` is
the affinity matrix, `n : Λ → ℝ` the group fractions, and the update of a message with weights `w`
(the fractions times the field factor `exp (-h)`) and incoming messages `χ` indexed by `T` is
proportional to `w a * ∏ k ∈ T, ∑ b, c a b * χ k b` (10.15).

The graph is *balanced* when every label has the same average degree, `∑ b, c a b * n b = d`
(10.29). Then constant messages equal to `n` are a fixed point (10.30), the derivative of the
update there is `n a * (c a b / d - 1)` (10.33), and the Bethe free entropy is
`-(d / 2) * (1 - log d)` (10.31). For two affinities, equal group sizes and degree `d`, the
stability criterion `d * λ² > 1` reads `|c_in - c_out| > q * √d` (10.37).

The Potts model of Section 6 is the case `c a b = 1 - θ * [a = b]` with `n = 1 / q`, so the
Jacobian below is also (6.19).

## Main results

* `BlockModel.bpUpdate_const`: the paramagnetic fixed point (10.30).
* `BlockModel.hasDerivAt_bpUpdate_const`: the transfer matrix (10.33).
* `BlockModel.sum_transfer_two_mul`: its eigenvalues for two affinities (10.37).
* `BlockModel.one_lt_mul_sq_iff`: the Kesten–Stigum condition (10.36)–(10.37).
* `BlockModel.paramagnet_betheFreeEntropy`: the paramagnetic free entropy (10.31).
-/

@[expose] public section

open Finset Real TauCeti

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
        d + if k = k₀ then c i b * y else 0 := by
    by_cases hk : k = k₀ <;> simp [hk, mul_add, sum_add_distrib, hc, mul_ite]
  simp only [hfactor]
  have h := hasDerivAt_normalizeWeights_mul_prod_ite hk₀ hn (fun _ => d) (fun _ _ => hd)
    he (fun i => c i b) a
  rw [hcol, mul_div_assoc, sub_div, div_self hd] at h
  exact h

/-- **Eigenvalues of the transfer matrix** for `q` groups of equal size and two affinities
(10.37): it sends `v` to `(c_in - c_out) / (q * d)` times `v` minus its mean, where
`q * d = c_in + (q - 1) * c_out`. -/
theorem sum_transfer_two_mul [DecidableEq Λ] {cin cout d : ℝ} (hd : d ≠ 0)
    (hbal : (Fintype.card Λ : ℝ) * d = cin + (Fintype.card Λ - 1) * cout) (v : Λ → ℝ) (a : Λ) :
    ∑ b, (Fintype.card Λ : ℝ)⁻¹ * ((if a = b then cin else cout) / d - 1) * v b =
      (cin - cout) / (Fintype.card Λ * d) * (v a - (Fintype.card Λ : ℝ)⁻¹ * ∑ b, v b) := by
  have hq : (Fintype.card Λ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨a⟩).ne'
  have h : ∀ b, (Fintype.card Λ : ℝ)⁻¹ * ((if a = b then cin else cout) / d - 1) * v b =
      (if a = b then (cin - cout) / (Fintype.card Λ * d) * v b else 0) +
        (Fintype.card Λ : ℝ)⁻¹ * (cout / d - 1) * v b := by
    intro b
    split_ifs <;> field_simp <;> ring
  simp only [h]
  rw [sum_add_distrib, sum_ite_eq, ← mul_sum, ite_eq_left (mem_univ a)]
  have hc : cout / d - 1 = -((cin - cout) / (Fintype.card Λ * d)) := by
    field_simp
    linear_combination -hbal
  rw [hc]
  ring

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
  have hsum : ∑ i, (G.degree i : ℝ) = 2 * G.edgeFinset.card := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have h : ∀ i, log (exp (-d) * d ^ G.degree i) = -d + G.degree i * log d := fun i => by
    rw [log_mul (exp_pos _).ne' (pow_pos hd _).ne', log_exp, log_pow]
  simp only [h, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul, hsum]
  have hM : (G.edgeFinset.card : ℝ) = d * Fintype.card V / 2 := by linarith
  rw [hM]
  field_simp
  ring

end BlockModel

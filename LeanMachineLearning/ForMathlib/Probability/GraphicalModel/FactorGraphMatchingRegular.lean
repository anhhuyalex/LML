/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.BoolPi
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.MatchingBethe
public import LeanMachineLearning.ForMathlib.Probability.GraphicalModel.BetheFreeEntropy
import LeanMachineLearning.ForMathlib.Probability.GraphicalModel.FactorGraphMatching
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Probability.Moments.Variance
import TauCeti.Combinatorics.SimpleGraph.Degree

/-!
# The Bethe free entropy of matchings on a regular graph

Krzakala–Zdeborová, Exercise 6.3 (c). On a `d`-regular graph the matching problem has a
translation-invariant belief propagation solution: every message `χ e v` (edge to vertex) puts
mass `p` on "selected" and every message `ψ v e` (vertex to edge) puts mass `q` on "selected".
The Bethe free entropy of the matching factor graph of Exercise 6.3 then has a closed form, the
estimate of `log Z(β)` (`λ = e^β`) whose Legendre transform gives the curve of the number of
matchings against their size in (c).

* `FactorGraph.betheFreeEntropy_matching_uniform`: for uniform messages
  `Φ = |E| log (λ q² + (1 - q)²) + |V| log ((1 - p)^d + d p (1 - p)^(d - 1))
      - 2 |E| log (p q + (1 - p)(1 - q))`.
* `FactorGraph.hasDerivAt_betheFreeEntropy_matching_uniform`: if `p` and `q` solve the belief
  propagation equations `p (λ q + 1 - q) = λ q` and
  `q (2 (1 - p)^(d - 1) + (d - 1) p (1 - p)^(d - 2)) = (1 - p)^(d - 1)`, every partial derivative
  of `Φ` with respect to a message vanishes (Exercise 5.2 for this factor graph).
* `FactorGraph.matching_odds_solves_bp`: the uniform solution of the belief propagation equations
  is explicit in the odds `x = p / (1 - p)`: `p = x / (1 + x)`, `q = 1 / (2 + (d - 1) x)`,
  `λ = x (1 + (d - 1) x)`.
* `FactorGraph.betheFreeEntropy_matching_odds`: there
  `Φ / |V| = (d / 2) log (1 + (d - 1) x) - (d / 2 - 1) log (1 + d x)`.
* `FactorGraph.matching_odds_edge_marginal`: an edge is selected with probability
  `x / (1 + d x)`, so the matched edges per vertex are `m (x) = d x / (2 (1 + d x))`; the Legendre
  transform of `φ` is `Real.hasDerivAt_matchingBetheEntropy` (`MatchingBethe.lean`).
* `FactorGraph.betheFreeEntropy_matching_regular`: `2 |E| = d |V|`, so `Φ / |V|` is
  `(d / 2) log (λ q² + (1 - q)²) + log ((1 - p)^d + d p (1 - p)^(d - 1))
  - d log (p q + (1 - p)(1 - q))`.
-/

@[expose] public section

open Finset Real

namespace FactorGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every edge has two endpoints: the factors whose scope contains the edge `e` form a set of two
vertices. -/
theorem card_filter_mem_scope (scope : V → Finset G.edgeFinset)
    (hscope : ∀ v e, e ∈ scope v ↔ v ∈ (e : Sym2 V)) (e : G.edgeFinset) :
    (univ.filter fun v => e ∈ scope v).card = 2 := by
  have h : (univ.filter fun v => e ∈ scope v) = (e : Sym2 V).toFinset := by
    ext v; simp [hscope]
  rw [h]
  exact SimpleGraph.card_toFinset_mem_edgeFinset e

/-- **The vertex normalization with uniform incoming messages**: at a vertex of degree `d`,
`∑_{#selected ≤ 1} ∏_j χ_j = (1 - p)^d + d p (1 - p)^(d - 1)`. -/
theorem sum_matching_vertex_uniform {S : Type*} [Fintype S] [DecidableEq S] {d : ℕ}
    (hd : Fintype.card S = d) (p : ℝ) :
    ∑ y : S → Bool, (if (univ.filter fun k : S => y k = true).card ≤ 1 then 1 else 0) *
        ∏ j : S, (if y j then p else 1 - p) = (1 - p) ^ d + d * p * (1 - p) ^ (d - 1) := by
  rw [sum_pi_bool_card_le_one (fun (_ : S) b => if b then p else 1 - p)]
  simp only [Bool.false_eq_true, ↓reduceIte, prod_const, Finset.card_univ, hd, sum_const,
    card_erase_of_mem (mem_univ _), nsmul_eq_mul]
  ring

/-- **The factor-to-edge message with uniform incoming messages**: the configurations with at most
one selected edge and with the edge `k` in the state `s` have total weight `(1 - p)^(d - 1)` for a
selected edge, and `(1 - p)^(d - 1) + (d - 1) p (1 - p)^(d - 2)` otherwise. -/
theorem sum_matching_vertex_uniform_pin {S : Type*} [Fintype S] [DecidableEq S] {d : ℕ}
    (hd : Fintype.card S = d) (p : ℝ) (k : S) (s : Bool) :
    ∑ y : S → Bool, (if y k = s then
        (if (univ.filter fun k : S => y k = true).card ≤ 1 then 1 else 0) *
          ∏ j ∈ univ.erase k, (if y j then p else 1 - p) else 0) =
      if s then (1 - p) ^ (d - 1) else
        (1 - p) ^ (d - 1) + (d - 1) * p * (1 - p) ^ (d - 2) := by
  rw [sum_pi_bool_card_le_one_pin (fun (_ : S) b => if b then p else 1 - p) k s]
  have hk : #(univ.erase k) = d - 1 := by
    rw [card_erase_of_mem (mem_univ _), Finset.card_univ, hd]
  cases s
  · have hsum : ∑ x ∈ univ.erase k, p * (1 - p) ^ #((univ.erase k).erase x) =
        (d - 1) * p * (1 - p) ^ (d - 2) := by
      have hd1 : ((d - 1 : ℕ) : ℝ) = d - 1 := Nat.cast_pred (hd ▸ Fintype.card_pos_iff.2 ⟨k⟩)
      rw [sum_congr rfl fun x hx => by
        rw [card_erase_of_mem hx, hk, show d - 1 - 1 = d - 2 by omega]]
      simp only [sum_const, hk, nsmul_eq_mul, hd1]
      ring
    simp only [Bool.false_eq_true, ↓reduceIte, prod_const, hk, hsum]
  · simp [prod_const, hk]

/-- **The Bethe free entropy of matchings with uniform messages.** The variables are the edges of
`G` with weight `lam` for "selected", the factors are the vertices (at most one selected incident
edge), every vertex has degree `d`, and the messages are `χ e v (true) = p`, `ψ v e (true) = q`
(normalized). -/
theorem betheFreeEntropy_matching_uniform (scope : V → Finset G.edgeFinset)
    (hscope : ∀ v e, e ∈ scope v ↔ v ∈ (e : Sym2 V)) {d : ℕ} (hd : ∀ v, (scope v).card = d)
    (lam p q : ℝ) :
    betheFreeEntropy (fun _ s => if s then lam else 1)
        (fun v y => if (univ.filter fun k : scope v => y k = true).card ≤ 1 then 1 else 0)
        (fun _ _ s => if s then p else 1 - p) (fun _ _ s => if s then q else 1 - q) =
      G.edgeFinset.card * log (lam * q ^ 2 + (1 - q) ^ 2) +
        Fintype.card V * log ((1 - p) ^ d + d * p * (1 - p) ^ (d - 1)) -
          2 * G.edgeFinset.card * log (p * q + (1 - p) * (1 - q)) := by
  have hdeg := card_filter_mem_scope G scope hscope
  have hvert : ∀ v, ∑ y : scope v → Bool, (if (univ.filter fun k : scope v => y k = true).card ≤ 1
      then 1 else 0) * ∏ j : scope v, (if y j then p else 1 - p) =
        (1 - p) ^ d + d * p * (1 - p) ^ (d - 1) := fun v =>
    sum_matching_vertex_uniform (by rw [Fintype.card_coe, hd]) p
  rw [betheFreeEntropy_def]
  simp only [Fintype.sum_bool, prod_const, hdeg]
  simp only [hvert, sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
    Bool.false_eq_true, ↓reduceIte]
  simp only [hdeg, one_mul, sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  push_cast
  ring

/-- **The Bethe free entropy per vertex of matchings on a `d`-regular graph** with uniform
messages (Exercise 6.3 (c)):
`Φ / |V| = (d / 2) log (λ q² + (1 - q)²) + log ((1 - p)^d + d p (1 - p)^(d - 1))
  - d log (p q + (1 - p)(1 - q))`. -/
theorem betheFreeEntropy_matching_regular (scope : V → Finset G.edgeFinset)
    (hscope : ∀ v e, e ∈ scope v ↔ v ∈ (e : Sym2 V)) {d : ℕ} (hd : ∀ v, (scope v).card = d)
    (lam p q : ℝ) :
    betheFreeEntropy (fun _ s => if s then lam else 1)
        (fun v y => if (univ.filter fun k : scope v => y k = true).card ≤ 1 then 1 else 0)
        (fun _ _ s => if s then p else 1 - p) (fun _ _ s => if s then q else 1 - q) =
      Fintype.card V * (d / 2 * log (lam * q ^ 2 + (1 - q) ^ 2) +
        log ((1 - p) ^ d + d * p * (1 - p) ^ (d - 1)) -
          d * log (p * q + (1 - p) * (1 - q))) := by
  rw [betheFreeEntropy_matching_uniform G scope hscope hd]
  have hreg : G.IsRegularOfDegree d := fun v => by
    rw [← card_scope_eq_degree G scope hscope v, hd v]
  have h2E : (2 * G.edgeFinset.card : ℝ) = d * Fintype.card V := by
    have := hreg.two_mul_card_edgeFinset
    exact_mod_cast this.trans (mul_comm _ _)
  have hE : (G.edgeFinset.card : ℝ) = d * Fintype.card V / 2 := by linarith
  rw [hE]
  ring

section Odds

/-- **The three normalizations of the uniform solution in the odds `x`**, at the degree `n + 2`:
the edge normalization `λ q² + (1 - q)²`, the edge-vertex normalization `p q + (1 - p)(1 - q)`
and the vertex normalization `(1 - p)^(n+2) + (n + 2) p (1 - p)^(n+1)`, for
`p = x / (1 + x)`, `q = 1 / (2 + (n + 1) x)` and `λ = x (1 + (n + 1) x)`. -/
theorem matching_odds_normalizations (n : ℕ) {x lam p q : ℝ} (hx : 0 ≤ x)
    (hlam : lam = x * (1 + (n + 1) * x)) (hp : p = x / (1 + x))
    (hq : q = 1 / (2 + (n + 1) * x)) :
    lam * q ^ 2 + (1 - q) ^ 2 =
      (1 + ((n : ℝ) + 1) * x) * (1 + ((n : ℝ) + 2) * x) / (2 + ((n : ℝ) + 1) * x) ^ 2 ∧
    p * q + (1 - p) * (1 - q) =
      (1 + ((n : ℝ) + 2) * x) / ((2 + ((n : ℝ) + 1) * x) * (1 + x)) ∧
    (1 - p) ^ (n + 2) + ((n : ℝ) + 2) * p * (1 - p) ^ (n + 1) =
      (1 + ((n : ℝ) + 2) * x) / (1 + x) ^ (n + 2) := by
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have h1 : 0 < 1 + x := by linarith
  have hD : 0 < 2 + ((n : ℝ) + 1) * x := by positivity
  have h1p : 1 - p = 1 / (1 + x) := by rw [hp]; field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hlam, hq]; field_simp; ring
  · rw [h1p, hp, hq]; field_simp; ring
  · rw [h1p, hp]; simp only [one_div_pow]; field_simp; ring

/-- **The uniform belief propagation solution in the odds `x`.** For `d ≥ 2` and `x ≥ 0`, the
messages `p = x / (1 + x)`, `q = 1 / (2 + (d - 1) x)` solve the belief propagation equations of
the matching problem at the fugacity `λ = x (1 + (d - 1) x)`, and the normalizations are
positive. -/
theorem matching_odds_solves_bp {d : ℕ} (hd : 2 ≤ d) {x lam p q : ℝ} (hx : 0 ≤ x)
    (hlam : lam = x * (1 + (d - 1) * x)) (hp : p = x / (1 + x))
    (hq : q = 1 / (2 + (d - 1) * x)) :
    lam * q ^ 2 + (1 - q) ^ 2 ≠ 0 ∧ p * q + (1 - p) * (1 - q) ≠ 0 ∧
      (1 - p) ^ d + d * p * (1 - p) ^ (d - 1) ≠ 0 ∧
      p * (lam * q + (1 - q)) = lam * q ∧
      q * (2 * (1 - p) ^ (d - 1) + (d - 1) * p * (1 - p) ^ (d - 2)) = (1 - p) ^ (d - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have h1 : 0 < 1 + x := by linarith
  have hc : ((n + 2 : ℕ) : ℝ) - 1 = n + 1 := by push_cast; ring
  rw [hc] at hlam hq
  have e1 : (n + 2 - 1 : ℕ) = n + 1 := rfl
  have e2 : (n + 2 - 2 : ℕ) = n := rfl
  simp only [e1, e2, Nat.cast_add, Nat.cast_ofNat]
  obtain ⟨hA, hC, hB⟩ := matching_odds_normalizations n hx hlam hp hq
  have hD : 0 < 2 + ((n : ℝ) + 1) * x := by positivity
  have h1p : 1 - p = 1 / (1 + x) := by rw [hp]; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hA]; positivity
  · rw [hC]; positivity
  · rw [hB]; positivity
  · rw [hlam, hp, hq]; field_simp; ring
  · rw [h1p, hp, hq]; simp only [one_div_pow]; field_simp; ring

/-- **The Bethe free entropy of matchings on a `d`-regular graph at the uniform solution, in the
odds `x`** (Exercise 6.3 (c)): `Φ / |V| = (d / 2) log (1 + (d - 1) x) - (d / 2 - 1) log (1 + d x)`,
with `p = x / (1 + x)`, `q = 1 / (2 + (d - 1) x)` and `λ = x (1 + (d - 1) x)`. -/
theorem betheFreeEntropy_matching_odds (scope : V → Finset G.edgeFinset)
    (hscope : ∀ v e, e ∈ scope v ↔ v ∈ (e : Sym2 V)) {d : ℕ} (hd : ∀ v, (scope v).card = d)
    (hd2 : 2 ≤ d) {x lam p q : ℝ} (hx : 0 ≤ x) (hlam : lam = x * (1 + (d - 1) * x))
    (hp : p = x / (1 + x)) (hq : q = 1 / (2 + (d - 1) * x)) :
    betheFreeEntropy (fun _ s => if s then lam else 1)
        (fun v y => if (univ.filter fun k : scope v => y k = true).card ≤ 1 then 1 else 0)
        (fun _ _ s => if s then p else 1 - p) (fun _ _ s => if s then q else 1 - q) =
      Fintype.card V * (d / 2 * log (1 + (d - 1) * x) - (d / 2 - 1) * log (1 + d * x)) := by
  rw [betheFreeEntropy_matching_regular G scope hscope hd]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd2
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hc : ((n + 2 : ℕ) : ℝ) - 1 = n + 1 := by push_cast; ring
  rw [hc] at hlam hq
  obtain ⟨hA, hC, hB⟩ := matching_odds_normalizations n hx hlam hp hq
  have e1 : (n + 2 - 1 : ℕ) = n + 1 := rfl
  simp only [e1]
  push_cast
  rw [hA, hB, hC]
  have hK : 0 < 1 + ((n : ℝ) + 1) * x := by positivity
  have hL : 0 < 1 + ((n : ℝ) + 2) * x := by positivity
  have hD : 0 < 2 + ((n : ℝ) + 1) * x := by positivity
  have h1 : 0 < 1 + x := by linarith
  have e2 : (n : ℝ) + 2 - 1 = n + 1 := by ring
  have l1 := Real.log_div (mul_pos hK hL).ne' (pow_pos hD 2).ne'
  have l2 := Real.log_div hL.ne' (pow_pos h1 (n + 2)).ne'
  have l3 := Real.log_div hL.ne' (mul_pos hD h1).ne'
  rw [Real.log_mul hK.ne' hL.ne', Real.log_pow] at l1
  rw [Real.log_pow] at l2
  rw [Real.log_mul hD.ne' h1.ne'] at l3
  rw [e2, l1, l2, l3]
  push_cast
  ring

/-- **The probability that an edge is selected** at the uniform solution in the odds `x`, at the
degree `n + 2`: `λ q² / (λ q² + (1 - q)²) = x / (1 + (n + 2) x)`. Multiplied by `d / 2` edges per
vertex it is the density `m (x) = d x / (2 (1 + d x))` of matched edges per vertex. -/
theorem matching_odds_edge_marginal (n : ℕ) {x lam q : ℝ} (hx : 0 ≤ x)
    (hlam : lam = x * (1 + (n + 1) * x)) (hq : q = 1 / (2 + (n + 1) * x)) :
    lam * q ^ 2 / (lam * q ^ 2 + (1 - q) ^ 2) = x / (1 + ((n : ℝ) + 2) * x) := by
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hK : 0 < 1 + ((n : ℝ) + 1) * x := by positivity
  have hL : 0 < 1 + ((n : ℝ) + 2) * x := by positivity
  have hD : 0 < 2 + ((n : ℝ) + 1) * x := by positivity
  obtain ⟨hA, -, -⟩ := matching_odds_normalizations n hx hlam (p := x / (1 + x)) rfl hq
  rw [hA, hlam, hq]
  field_simp

end Odds

section Stationary

variable (scope : V → Finset G.edgeFinset) (hscope : ∀ v e, e ∈ scope v ↔ v ∈ (e : Sym2 V))
  {d : ℕ} (hd : ∀ v, (scope v).card = d) {lam p q : ℝ}
  {g : G.edgeFinset → Bool → ℝ} {f : ∀ v, (scope v → Bool) → ℝ}
  {χ : G.edgeFinset → V → Bool → ℝ} {ψ : V → G.edgeFinset → Bool → ℝ}
  (hg : ∀ e s, g e s = if s then lam else 1)
  (hf : ∀ v y, f v y = if (univ.filter fun k : scope v => y k = true).card ≤ 1 then 1 else 0)
  (hχ : ∀ e v s, χ e v s = if s then p else 1 - p)
  (hψ : ∀ v e s, ψ v e s = if s then q else 1 - q)

include hscope hd hg hf hχ hψ in
/-- **The uniform belief propagation solution is stationary.** On a graph whose vertices all have
degree `d`, if the uniform messages `χ e v (true) = p`, `ψ v e (true) = q` solve the belief
propagation equations of the matching problem, the Bethe free entropy has vanishing partial
derivatives in every message `ψ v e s` and `χ e v t`. -/
theorem hasDerivAt_betheFreeEntropy_matching_uniform
    (hZ : lam * q ^ 2 + (1 - q) ^ 2 ≠ 0) (hZ' : p * q + (1 - p) * (1 - q) ≠ 0)
    (hZv : (1 - p) ^ d + d * p * (1 - p) ^ (d - 1) ≠ 0)
    (hp : p * (lam * q + (1 - q)) = lam * q)
    (hq : q * (2 * (1 - p) ^ (d - 1) + (d - 1) * p * (1 - p) ^ (d - 2)) = (1 - p) ^ (d - 1)) :
    (∀ v e (_ : e ∈ scope v) (s : Bool), HasDerivAt (fun x => betheFreeEntropy g f χ
        (Function.update ψ v (Function.update (ψ v) e (Function.update (ψ v e) s x)))) 0
        (ψ v e s)) ∧
    (∀ v e (_ : e ∈ scope v) (t : Bool), HasDerivAt (fun x => betheFreeEntropy g f
        (Function.update χ e (Function.update (χ e) v (Function.update (χ e v) t x))) ψ) 0
        (χ e v t)) := by
  have hdeg := card_filter_mem_scope G scope hscope
  have hsumχ : ∀ e v, ∑ s, χ e v s = 1 := fun e v => by simp [hχ]
  have hsumψ : ∀ v e, ∑ s, ψ v e s = 1 := fun v e => by simp [hψ]
  have hZall : ∀ e : G.edgeFinset,
      ∑ s, g e s * ∏ b ∈ univ.filter (fun b => e ∈ scope b), ψ b e s ≠ 0 := fun e => by
    simpa [Fintype.sum_bool, hg, hψ, prod_const, hdeg, add_comm] using hZ
  have hZ'all : ∀ e v, e ∈ scope v → ∑ s, χ e v s * ψ v e s ≠ 0 := fun e v _ => by
    simpa [Fintype.sum_bool, hχ, hψ, add_comm] using hZ'
  have hZvall : ∀ v, ∑ y : scope v → Bool, f v y * ∏ k : scope v, χ k v (y k) ≠ 0 := fun v => by
    have h1 : ∑ y : scope v → Bool, f v y * ∏ k : scope v, χ k v (y k) =
        (1 - p) ^ d + d * p * (1 - p) ^ (d - 1) := by
      simp only [hf, hχ]
      exact sum_matching_vertex_uniform (by rw [Fintype.card_coe, hd]) p
    rw [h1]
    exact hZv
  refine ⟨fun v e ha s => ?_, fun v e ha t => ?_⟩
  · have hc : ((univ.filter fun b => e ∈ scope b).erase v).card = 1 := by
      have hv : v ∈ univ.filter fun b => e ∈ scope b := by simp [ha]
      rw [card_erase_of_mem hv, hdeg]
    obtain ⟨b, hb⟩ := card_eq_one.1 hc
    have key := (betheFreeEntropy_psi_tfae (g := g) (f := f) (χ := χ) (ψ := ψ) ha
      (hsumχ e v) (hsumψ v e) hZall hZ'all).out 3 2
    refine (key.1 fun s => ?_) s
    rw [hb]
    cases s
    · simp only [prod_singleton, Fintype.sum_bool, hχ, hψ, hg]
      simp
      linear_combination (-1 : ℝ) * hp
    · simp only [prod_singleton, Fintype.sum_bool, hχ, hψ, hg]
      simp
      linear_combination hp
  · have key := (betheFreeEntropy_chi_tfae (g := g) (f := f) (χ := χ) (ψ := ψ) ha
      (hsumχ e v) (hsumψ v e) hZvall hZ'all).out 3 2
    refine (key.1 fun t => ?_) t
    have hcard : Fintype.card (scope v) = d := by rw [Fintype.card_coe, hd]
    simp only [hf, hχ, sum_matching_vertex_uniform_pin hcard p ⟨e, ha⟩, Fintype.sum_bool, hψ]
    cases t
    · simp
      linear_combination (-1 : ℝ) * hq
    · simp
      linear_combination hq

end Stationary

end FactorGraph

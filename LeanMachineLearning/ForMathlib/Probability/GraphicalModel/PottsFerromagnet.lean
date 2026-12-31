/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.GraphicalModel.PottsParamagnet
import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.Degree

/-!
# The ferromagnetic fixed point of the Potts model

Krzakala–Zdeborová, Section 6.5. On a graph where every vertex has degree `d`, the messages
`χ_{s₀} = a`, `χ_s = (1 - a)/(q - 1)` (`s ≠ s₀`) are a fixed point of belief propagation iff
`a = A^{d-1} / (A^{d-1} + (q-1) B^{d-1})`, `A = 1 - θ a`, `B = 1 - θ (1-a)/(q-1)`, `θ = 1 - exp(-β)`
(`Potts.ferromagnet_bp_iff`, (6.9)--(6.11)). The derivative of the right hand side at the
paramagnetic point `a = 1/q` is `-(d-1)θ/(exp(-β) + q - 1)`
(`Potts.hasDerivAt_ferromagnet_rhs`, (6.13)) and it equals `1` iff
`β = -log(1 + q/(d-2))` (`Potts.neg_div_eq_one_iff`).

## Main results

* `Potts.ferromagnet_bp_iff`: fixed-point equivalence (6.11) on `d`-regular graphs.
* `Potts.hasDerivAt_ferromagnet_rhs`: derivative at `a = 1/q` (6.13).
* `Potts.neg_div_eq_one_iff`: stability threshold `β_stab`.
* `SimpleGraph.potts_ferromagnet_bethe`: the ferromagnetic Bethe free entropy (6.12).
-/

@[expose] public section

open Finset Real

namespace Potts

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The ferromagnetic message: mass `a` on the color `s₀`, the rest spread uniformly. -/
theorem sum_ferromagnet_pow (f : ℝ → ℝ) (a : ℝ) (s₀ : Λ) (n : ℕ) :
    ∑ t, (f (if t = s₀ then a else (1 - a) / ((Fintype.card Λ : ℝ) - 1))) ^ n =
      (f a) ^ n + ((Fintype.card Λ : ℝ) - 1) * (f ((1 - a) / ((Fintype.card Λ : ℝ) - 1))) ^ n := by
  rw [← add_sum_erase _ _ (mem_univ s₀)]
  have h : ∀ t ∈ univ.erase s₀, (f (if t = s₀ then a else (1 - a) / ((Fintype.card Λ : ℝ) - 1)))
      ^ n = (f ((1 - a) / ((Fintype.card Λ : ℝ) - 1))) ^ n := fun t ht => by
    simp [ne_of_mem_erase ht]
  have : 1 ≤ Fintype.card Λ := Fintype.card_pos_iff.2 ⟨s₀⟩
  rw [sum_congr rfl h, sum_const, card_erase_of_mem (mem_univ _)]
  simp only [ite_true, card_univ, nsmul_eq_mul, Nat.cast_sub this, Nat.cast_one]

/-- **The ferromagnetic ansatz is a belief propagation fixed point iff `a = RHS(a)`** (6.9)--(6.11),
for messages updated from `n = d - 1` incoming copies of the ansatz. -/
theorem ferromagnet_bp_iff (β a : ℝ) (s₀ : Λ) (n : ℕ) (hq : 2 ≤ Fintype.card Λ) :
    (∀ s, (if s = s₀ then a else (1 - a) / ((Fintype.card Λ : ℝ) - 1)) *
        ∑ t, (1 - (1 - Real.exp (-β)) *
          (if t = s₀ then a else (1 - a) / ((Fintype.card Λ : ℝ) - 1))) ^ n =
      (1 - (1 - Real.exp (-β)) *
        (if s = s₀ then a else (1 - a) / ((Fintype.card Λ : ℝ) - 1))) ^ n) ↔
    a * ((1 - (1 - Real.exp (-β)) * a) ^ n + ((Fintype.card Λ : ℝ) - 1) *
        (1 - (1 - Real.exp (-β)) * ((1 - a) / ((Fintype.card Λ : ℝ) - 1))) ^ n) =
      (1 - (1 - Real.exp (-β)) * a) ^ n := by
  have hq1 : (Fintype.card Λ : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card Λ := by exact_mod_cast hq
    linarith
  have hs := sum_ferromagnet_pow (fun x => 1 - (1 - Real.exp (-β)) * x) a s₀ n
  rw [hs]
  set A := (1 - (1 - Real.exp (-β)) * a) ^ n with hA
  set B := (1 - (1 - Real.exp (-β)) * ((1 - a) / ((Fintype.card Λ : ℝ) - 1))) ^ n with hB
  constructor
  · intro h
    simpa using h s₀
  · intro h s
    by_cases hs0 : s = s₀
    · subst hs0
      simpa [hA] using h
    · simp only [hs0, ite_false]
      have : (1 - a) * (A + ((Fintype.card Λ : ℝ) - 1) * B) = ((Fintype.card Λ : ℝ) - 1) * B := by
        linear_combination -h
      refine (div_mul_eq_mul_div ..).trans ?_
      rw [div_eq_iff hq1, this]
      ring

/-- **The derivative of the right hand side of (6.11) at the paramagnetic point** (6.13). -/
theorem hasDerivAt_ferromagnet_rhs {q : ℝ} (hq : 2 ≤ q) (β : ℝ) (n : ℕ) :
    HasDerivAt (fun a => (1 - (1 - Real.exp (-β)) * a) ^ n /
        ((1 - (1 - Real.exp (-β)) * a) ^ n +
          (q - 1) * (1 - (1 - Real.exp (-β)) * ((1 - a) / (q - 1))) ^ n))
      (-(n * (1 - Real.exp (-β)) / ((q - 1) + Real.exp (-β)))) (1 / q) := by
  have hq0 : 0 < q := by linarith
  have hq1 : q - 1 ≠ 0 := by linarith
  have hu := one_sub_div_pos β (q := q) (by linarith)
  have he := Real.exp_pos (-β)
  set θ := 1 - Real.exp (-β) with hθ
  have hA : HasDerivAt (fun a : ℝ => 1 - θ * a) (-θ) (1 / q) := by
    simpa using ((hasDerivAt_id (1 / q)).const_mul θ).const_sub 1
  have hB : HasDerivAt (fun a : ℝ => 1 - θ * ((1 - a) / (q - 1))) (θ / (q - 1)) (1 / q) := by
    have := ((((hasDerivAt_id (1 / q)).const_sub 1).div_const (q - 1)).const_mul θ).const_sub 1
    exact this.congr_deriv (by ring)
  have hAv : 1 - θ * (1 / q) = ((q - 1) + Real.exp (-β)) / q := by
    rw [hθ]; field_simp; ring
  have hBv : 1 - θ * ((1 - 1 / q) / (q - 1)) = ((q - 1) + Real.exp (-β)) / q := by
    rw [hθ]; field_simp; ring
  have hw : 0 < (q - 1) + Real.exp (-β) := by linarith
  have hden : ((1 - θ * (1 / q)) ^ n + (q - 1) * (1 - θ * ((1 - 1 / q) / (q - 1))) ^ n) ≠ 0 := by
    rw [hAv, hBv]
    exact (add_pos (pow_pos (div_pos hw hq0) n)
      (mul_pos (by linarith) (pow_pos (div_pos hw hq0) n))).ne'
  have := ((hA.pow n).div (((hA.pow n).add ((hB.pow n).const_mul (q - 1)))) hden)
  refine this.congr_deriv ?_
  simp only [Pi.pow_apply, Pi.add_apply]
  rw [hAv, hBv]
  set w := (q - 1) + Real.exp (-β) with hw'
  have hθw : θ = q - w := by rw [hθ, hw']; ring
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]
    have : (w / q) ^ m ≠ 0 := (pow_pos (div_pos hw hq0) m).ne'
    field_simp
    have h1 : (1 : ℝ) + (q - 1) = q := by ring
    rw [h1]
    field_simp
    ring

/-- **The stability threshold of the paramagnetic fixed point** (6.13), (6.22): for `c > 1`
(`c = d - 1` on a `d`-regular graph, the mean excess degree on a random graph), the derivative
`-c θ/(exp(-β) + q - 1)` equals `1` iff `β = -log (1 + q/(c-1))`. -/
theorem neg_div_eq_one_iff {q : ℝ} (hq : 1 ≤ q) {c : ℝ} (hc : 1 < c) (β : ℝ) :
    -(c * (1 - Real.exp (-β)) / ((q - 1) + Real.exp (-β))) = 1 ↔
      β = -Real.log (1 + q / (c - 1)) := by
  have hd2 : (0 : ℝ) < c - 1 := by linarith
  have he := Real.exp_pos (-β)
  have hw : 0 < (q - 1) + Real.exp (-β) := by linarith
  have hpos : 0 < 1 + q / (c - 1) := by
    have : 0 < q / (c - 1) := div_pos (by linarith) hd2
    linarith
  have key : -(c * (1 - Real.exp (-β)) / ((q - 1) + Real.exp (-β))) = 1 ↔
      Real.exp (-β) = 1 + q / (c - 1) := by
    rw [neg_eq_iff_eq_neg, div_eq_iff hw.ne']
    constructor
    · intro h
      field_simp
      nlinarith
    · intro h
      rw [h]
      field_simp
      ring
  rw [key]
  constructor
  · intro h
    rw [← h, Real.log_exp]
    ring
  · intro h
    rw [h, neg_neg, Real.exp_log hpos]

end Potts

namespace SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- **The Bethe free entropy of the ferromagnetic ansatz on any finite graph**:
`∑ i, log (A^{deg i} + (q - 1) B^{deg i}) - |E| log (1 - θ (a² + (1 - a)² / (q - 1)))`. -/
theorem potts_ferromagnet_bethe_general (hq : 2 ≤ Fintype.card Λ) (β a : ℝ) (s₀ : Λ) :
    ∑ i : V, Real.log (∑ t, ∏ _k ∈ G.neighborFinset i, (1 - (1 - Real.exp (-β)) *
        (if t = s₀ then a else (1 - a) / ((Fintype.card Λ : ℝ) - 1)))) -
      ∑ _e ∈ G.edgeFinset, Real.log (1 - (1 - Real.exp (-β)) * ∑ s,
        (if s = s₀ then a else (1 - a) / ((Fintype.card Λ : ℝ) - 1)) *
          (if s = s₀ then a else (1 - a) / ((Fintype.card Λ : ℝ) - 1))) =
    ∑ i : V, Real.log ((1 - (1 - Real.exp (-β)) * a) ^ G.degree i + ((Fintype.card Λ : ℝ) - 1) *
        (1 - (1 - Real.exp (-β)) * ((1 - a) / ((Fintype.card Λ : ℝ) - 1))) ^ G.degree i) -
      G.edgeFinset.card * Real.log (1 - (1 - Real.exp (-β)) *
        (a ^ 2 + (1 - a) ^ 2 / ((Fintype.card Λ : ℝ) - 1))) := by
  have hsq := Potts.sum_ferromagnet_pow (fun x => x) a s₀ 2
  have hq1 : (Fintype.card Λ : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card Λ := by exact_mod_cast hq
    linarith
  have he : ((Fintype.card Λ : ℝ) - 1) * ((1 - a) / ((Fintype.card Λ : ℝ) - 1)) ^ 2 =
      (1 - a) ^ 2 / ((Fintype.card Λ : ℝ) - 1) := by field_simp
  simp only [prod_const, card_neighborFinset_eq_degree,
    Potts.sum_ferromagnet_pow (fun x => 1 - (1 - Real.exp (-β)) * x) a s₀,
    ← sq, hsq, he, sum_const, nsmul_eq_mul]

/-- **The Bethe free entropy at the ferromagnetic fixed point of a `d`-regular graph** (6.12):
`N log (A^d + (q-1) B^d) - (N d/2) log (1 - θ (a² + (1-a)²/(q-1)))`. -/
theorem potts_ferromagnet_bethe {d : ℕ} (hG : G.IsRegularOfDegree d) (hq : 2 ≤ Fintype.card Λ)
    (β a : ℝ) (s₀ : Λ) :
    ∑ _i : V, Real.log (∑ t, ∏ _k ∈ G.neighborFinset _i, (1 - (1 - Real.exp (-β)) *
        (if t = s₀ then a else (1 - a) / ((Fintype.card Λ : ℝ) - 1)))) -
      ∑ _e ∈ G.edgeFinset, Real.log (1 - (1 - Real.exp (-β)) * ∑ s,
        (if s = s₀ then a else (1 - a) / ((Fintype.card Λ : ℝ) - 1)) *
          (if s = s₀ then a else (1 - a) / ((Fintype.card Λ : ℝ) - 1))) =
    Fintype.card V * Real.log ((1 - (1 - Real.exp (-β)) * a) ^ d + ((Fintype.card Λ : ℝ) - 1) *
        (1 - (1 - Real.exp (-β)) * ((1 - a) / ((Fintype.card Λ : ℝ) - 1))) ^ d) -
      Fintype.card V * d / 2 * Real.log (1 - (1 - Real.exp (-β)) *
        (a ^ 2 + (1 - a) ^ 2 / ((Fintype.card Λ : ℝ) - 1))) := by
  rw [G.potts_ferromagnet_bethe_general hq β a s₀]
  have hE : (2 * G.edgeFinset.card : ℝ) = Fintype.card V * d := by
    exact_mod_cast hG.two_mul_card_edgeFinset
  have hE' : (G.edgeFinset.card : ℝ) = Fintype.card V * d / 2 := by linarith
  simp only [hG _, sum_const, card_univ, nsmul_eq_mul, hE']

end SimpleGraph

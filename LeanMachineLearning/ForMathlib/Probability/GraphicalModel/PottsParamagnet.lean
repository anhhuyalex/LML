/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.GraphicalModel.PottsBP
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# The paramagnetic fixed point of the Potts model

Krzakala–Zdeborová, Section 6.4. On every graph the uniform messages `χ ≡ 1/q` are a fixed point of
belief propagation (`Potts.uniform_bp_fixed_point`, (6.8)), the Bethe free entropy there is
`N log q + |E| log (1 - θ/q)` with `θ = 1 - exp(-β)` (`SimpleGraph.potts_paramagnet_bethe`), and
the energy `e* = -∂Φ/∂β = (c/2) exp(-β) / ((q-1) + exp(-β))`
(`Potts.hasDerivAt_paramagnet_freeEntropy`).

## Main results

* `Potts.uniform_bp_fixed_point`: uniform messages solve BP (6.8).
* `SimpleGraph.potts_paramagnet_bethe`: paramagnetic Bethe free entropy.
* `Potts.hasDerivAt_paramagnet_freeEntropy`: paramagnetic energy derivative.
-/

@[expose] public section

open Finset Real

namespace Potts

variable {Λ : Type*} [Fintype Λ]

/-- `1 - θ/q = (q - 1 + exp(-β))/q` is positive for `q ≥ 1`. -/
theorem one_sub_div_pos (β : ℝ) {q : ℝ} (hq : 1 ≤ q) : 0 < 1 - (1 - Real.exp (-β)) / q := by
  have h := Real.exp_pos (-β)
  have hq0 : 0 < q := by linarith
  rw [sub_pos, div_lt_one hq0]
  linarith

/-- **The uniform messages are a fixed point of belief propagation** (6.8): the update of the
uniform message is the constant `(1 - θ/q)^n`, and its normalization is `q` times it. -/
theorem uniform_bp_fixed_point [Nonempty Λ] (β : ℝ) (n : ℕ) :
    (1 / (Fintype.card Λ : ℝ)) * ∑ _s : Λ, (1 - (1 - Real.exp (-β)) / Fintype.card Λ) ^ n =
      (1 - (1 - Real.exp (-β)) / Fintype.card Λ) ^ n := by
  have hq : (Fintype.card Λ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [sum_const, card_univ, nsmul_eq_mul]
  field_simp

end Potts

namespace SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {Λ : Type*} [Fintype Λ] [Nonempty Λ]

/-- **The Bethe free entropy at the paramagnetic fixed point.** With `q = |Λ|` and the uniform
messages, `∑ᵢ log Z⁽ⁱ⁾ - ∑_{ij} log Z⁽ⁱʲ⁾ = N log q + |E| log (1 - θ/q)`. -/
theorem potts_paramagnet_bethe (β : ℝ) (hq : 1 ≤ (Fintype.card Λ : ℝ)) :
    ∑ i, Real.log (∑ _s : Λ, ∏ _k ∈ G.neighborFinset i,
        (1 - (1 - Real.exp (-β)) * (1 / (Fintype.card Λ : ℝ)))) -
      ∑ _e ∈ G.edgeFinset, Real.log (1 - (1 - Real.exp (-β)) *
        ∑ _s : Λ, (1 / (Fintype.card Λ : ℝ)) * (1 / (Fintype.card Λ : ℝ))) =
    Fintype.card V * Real.log (Fintype.card Λ) +
      G.edgeFinset.card * Real.log (1 - (1 - Real.exp (-β)) / Fintype.card Λ) := by
  have hq0 : (0 : ℝ) < Fintype.card Λ := by linarith
  have hpos := Potts.one_sub_div_pos β hq
  have hθ : 1 - (1 - Real.exp (-β)) * (1 / (Fintype.card Λ : ℝ)) =
      1 - (1 - Real.exp (-β)) / Fintype.card Λ := by rw [mul_one_div]
  simp only [prod_const, sum_const, card_univ, nsmul_eq_mul, mul_one_div,
    card_neighborFinset_eq_degree]
  have hqq : (Fintype.card Λ : ℝ) * (1 / Fintype.card Λ / Fintype.card Λ) =
      1 / Fintype.card Λ := by field_simp
  rw [sum_congr rfl fun i _ => Real.log_mul hq0.ne' (pow_pos hpos _).ne', sum_add_distrib,
    sum_const, card_univ, nsmul_eq_mul, hqq, ← hθ]
  simp only [Real.log_pow, ← sum_mul]
  rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]
  push_cast
  ring

end SimpleGraph

namespace Potts

/-- **The energy of the paramagnetic fixed point** (6.4): for `Φ(β) = log q + (c/2) log (1 - θ/q)`,
`-Φ'(β) = (c/2) exp(-β) / ((q-1) + exp(-β))`. -/
theorem hasDerivAt_paramagnet_freeEntropy {q : ℝ} (hq : 1 ≤ q) (c β : ℝ) :
    HasDerivAt (fun b => Real.log q + c / 2 * Real.log (1 - (1 - Real.exp (-b)) / q))
      (-(c / 2 * (Real.exp (-β) / ((q - 1) + Real.exp (-β))))) β := by
  have hq0 : 0 < q := by linarith
  have hpos := one_sub_div_pos β hq
  have h1 : HasDerivAt (fun b => 1 - (1 - Real.exp (-b)) / q) (-(Real.exp (-β) / q)) β := by
    have := ((((hasDerivAt_neg β).exp).const_sub 1).div_const q).const_sub 1
    convert this using 1
    simp
  have h2 := (h1.log hpos.ne').const_mul (c / 2)
  refine (h2.const_add (Real.log q)).congr_deriv ?_
  have hden : 1 - (1 - Real.exp (-β)) / q = ((q - 1) + Real.exp (-β)) / q := by
    field_simp
    ring
  have : (q - 1) + Real.exp (-β) ≠ 0 := by
    have := Real.exp_pos (-β)
    linarith
  rw [hden]
  field_simp

end Potts

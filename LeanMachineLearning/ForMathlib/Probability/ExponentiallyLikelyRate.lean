/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExponentialGrowthRate
public import LeanMachineLearning.ForMathlib.Probability.ExponentiallyLikely
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-!
# Exponential rates with explicit constants

Let `v N` be random variables with values in `[0, ∞)`, and let `log (v N) / n N` converge to `A`
outside events of exponentially small probability. This file states the convergence with explicit
constants, for all `N`: for a real `A` by upper and lower bounds `exp (n (A ± ε))`, and for `A = -∞`
by an upper bound `exp (-n B)` for every `B`.

## Main results

* `ProbabilityTheory.exists_forall_measureReal_not_exp_le_toReal_le_exp`
* `ProbabilityTheory.exists_forall_measureReal_exp_neg_lt_toReal`
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {n : ℕ → ℕ} {P : ∀ N, Measure (Ω N)}
  [∀ N, IsFiniteMeasure (P N)] {v : ∀ N, Ω N → ℝ≥0∞}

/-- **A finite exponential rate with explicit constants.** -/
theorem exists_forall_measureReal_not_exp_le_toReal_le_exp (hn : Tendsto n atTop atTop)
    (hv : ∀ N ω, v N ω ≠ ∞) {A : ℝ}
    (h : Tendsto (fun x : Σ N, Ω N => ENNReal.log (v x.1 x.2) / (n x.1 : EReal))
      (exponentiallyLikely atTop n P) (𝓝 (A : EReal))) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ N, (P N).real {ω | ¬(Real.exp (n N * (A - ε)) ≤ (v N ω).toReal ∧
      (v N ω).toReal ≤ Real.exp (n N * (A + ε)))} ≤ K * Real.exp (-n N / K) := by
  obtain ⟨h1, h2⟩ := (ENNReal.tendsto_log_div_natCast_iff
    (hn.comp tendsto_fst_exponentiallyLikely)).1 h
  refine mem_exponentiallyLikely_atTop_iff (A := {x : Σ N, Ω N |
    Real.exp (n x.1 * (A - ε)) ≤ (v x.1 x.2).toReal ∧
      (v x.1 x.2).toReal ≤ Real.exp (n x.1 * (A + ε))}) |>.1 ?_
  filter_upwards [h1 (A - ε) (EReal.coe_lt_coe_iff.2 (sub_lt_self A hε)),
    h2 (A + ε) (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right A hε))] with x hx1 hx2
  exact ⟨(ENNReal.ofReal_le_iff_le_toReal (hv _ _)).1 hx1,
    (ENNReal.le_ofReal_iff_toReal_le (hv _ _) (Real.exp_pos _).le).1 hx2⟩

/-- **The exponential rate `-∞` with explicit constants.** -/
theorem exists_forall_measureReal_exp_neg_lt_toReal (hn : Tendsto n atTop atTop)
    (hv : ∀ N ω, v N ω ≠ ∞)
    (h : Tendsto (fun x : Σ N, Ω N => ENNReal.log (v x.1 x.2) / (n x.1 : EReal))
      (exponentiallyLikely atTop n P) (𝓝 ⊥)) (B : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ N, (P N).real {ω | Real.exp (-(n N * B)) < (v N ω).toReal} ≤
      K * Real.exp (-n N / K) := by
  have h2 := ((ENNReal.tendsto_log_div_natCast_iff
    (hn.comp tendsto_fst_exponentiallyLikely)).1 h).2 (-B) (EReal.bot_lt_coe _)
  have h3 := mem_exponentiallyLikely_atTop_iff (A := {x : Σ N, Ω N |
    (v x.1 x.2).toReal ≤ Real.exp (-(n x.1 * B))}) (n := n) (P := P) |>.1 (h2.mono fun x hx => by
      rw [mul_neg] at hx
      exact (ENNReal.le_ofReal_iff_toReal_le (hv _ _) (Real.exp_pos _).le).1 hx)
  simpa only [Set.mem_ofPred_eq, not_le] using h3

end ProbabilityTheory

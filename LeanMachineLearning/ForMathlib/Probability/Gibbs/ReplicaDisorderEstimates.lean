/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEstimates
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct

/-!
# Disorder averages of replica differences and replica pair averages

For random probability measures `G ω`, a second moment `𝔼⟨f²⟩ ≤ A²` of the replica observable and
a fourth moment `𝔼⟨ε⁴⟩ ≤ S²` of the function `ε` that controls the extra observable bound the
disorder average of a `replicaDiff` or a `replicaPairAverage` by a multiple of `A S`. This is the
estimate that turns the smallness of an observable in `L²` into the smallness of its derivative
along a Gibbs path.

## Main statements

* `MeasureTheory.abs_integral_replicaDiff_le_of_le_mul_sq`
* `MeasureTheory.abs_integral_replicaPairAverage_le_of_le_mul_abs`
-/

@[expose] public section

open ProbabilityTheory

namespace MeasureTheory

variable {Ω α R : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype R] {P : Measure Ω}

/-- If `|X| ≤ a √F √E` for nonnegative integrable `F` and `E` with `𝔼 F ≤ A²` and `𝔼 E ≤ S²`, then
`|𝔼 X| ≤ a A S`. -/
theorem abs_integral_le_of_abs_le_mul_sqrt_mul_sqrt {X F E : Ω → ℝ} {a A S : ℝ} (ha : 0 ≤ a)
    (hA : 0 ≤ A) (hS : 0 ≤ S) (hX : ∀ ω, |X ω| ≤ a * √(F ω) * √(E ω)) (hF0 : ∀ ω, 0 ≤ F ω)
    (hE0 : ∀ ω, 0 ≤ E ω) (hF : Integrable F P) (hE : Integrable E P) (hFA : ∫ ω, F ω ∂P ≤ A ^ 2)
    (hES : ∫ ω, E ω ∂P ≤ S ^ 2) : |∫ ω, X ω ∂P| ≤ a * (A * S) := by
  have hL {H : Ω → ℝ} (h0 : ∀ ω, 0 ≤ H ω) (hH : Integrable H P) : MemLp (fun ω => √(H ω)) 2 P :=
    (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hH.aestronglyMeasurable)).2
      (by simpa only [Real.sq_sqrt (h0 _)] using hH)
  have hle := (le_abs_self _).trans (abs_integral_mul_le_of_integral_sq_le (hL hF0 hF) (hL hE0 hE)
    hA hS (by simpa only [Real.sq_sqrt (hF0 _)] using hFA)
    (by simpa only [Real.sq_sqrt (hE0 _)] using hES))
  refine (norm_integral_le_of_norm_le (((hL hF0 hF).integrable_mul (hL hE0 hE)).const_mul a)
    (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le
      ((hX ω).trans_eq (mul_assoc _ _ _)))).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hle ha

variable {G : Ω → Measure α} [∀ ω, IsProbabilityMeasure (G ω)] {f : (R → α) → ℝ} {ε : α → ℝ}
  {A B S : ℝ}

/-- **The disorder average of a replica difference.** If `|g_ω| ≤ B ε²`, `𝔼⟨f²⟩ ≤ A²` and
`𝔼⟨ε⁴⟩ ≤ S²`, then `|𝔼 replicaDiff f g_ω| ≤ 2 |R| B A S`. -/
theorem abs_integral_replicaDiff_le_of_le_mul_sq {g : Ω → α → ℝ} (hf : Measurable f)
    (hg : ∀ ω, Measurable (g ω)) (hB : 0 ≤ B) (hgb : ∀ ω x, |g ω x| ≤ B * ε x ^ 2)
    (hf2 : ∀ ω, Integrable (fun σ => f σ ^ 2) (Measure.pi fun _ : R => G ω))
    (hε4 : ∀ ω, Integrable (fun x => ε x ^ 4) (G ω)) (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hf2P : Integrable (fun ω => ∫ σ, f σ ^ 2 ∂(Measure.pi fun _ : R => G ω)) P)
    (hε4P : Integrable (fun ω => ∫ x, ε x ^ 4 ∂(G ω)) P)
    (hfA : ∫ ω, ∫ σ, f σ ^ 2 ∂(Measure.pi fun _ : R => G ω) ∂P ≤ A ^ 2)
    (hεS : ∫ ω, ∫ x, ε x ^ 4 ∂(G ω) ∂P ≤ S ^ 2) :
    |∫ ω, replicaDiff (G ω) f (g ω) ∂P| ≤ 2 * (Fintype.card R : ℝ) * B * (A * S) :=
  abs_integral_le_of_abs_le_mul_sqrt_mul_sqrt (by positivity) hA hS
    (fun ω => abs_replicaDiff_le_of_le_mul_sq hf (hg ω) hB (hgb ω) (hf2 ω) (hε4 ω))
    (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun _ => integral_nonneg fun _ => (even_two_mul 2).pow_nonneg _) hf2P hε4P hfA hεS

/-- **The disorder average of a replica pair average.** If `|u_ω| ≤ B |ε|`, `𝔼⟨f²⟩ ≤ A²` and
`𝔼⟨ε⁴⟩ ≤ S²`, then `|𝔼 replicaPairAverage f (u_ω ⊗ u_ω)| ≤ 3 (|R| + 1)² B² A S`. -/
theorem abs_integral_replicaPairAverage_le_of_le_mul_abs [LinearOrder R] {u : Ω → α → ℝ}
    (hf : Measurable f) (hu : ∀ ω, Measurable (u ω)) (hub : ∀ ω x, |u ω x| ≤ B * |ε x|)
    (hf2 : ∀ ω, Integrable (fun σ => f σ ^ 2) (Measure.pi fun _ : R => G ω))
    (hε4 : ∀ ω, Integrable (fun x => ε x ^ 4) (G ω)) (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hf2P : Integrable (fun ω => ∫ σ, f σ ^ 2 ∂(Measure.pi fun _ : R => G ω)) P)
    (hε4P : Integrable (fun ω => ∫ x, ε x ^ 4 ∂(G ω)) P)
    (hfA : ∫ ω, ∫ σ, f σ ^ 2 ∂(Measure.pi fun _ : R => G ω) ∂P ≤ A ^ 2)
    (hεS : ∫ ω, ∫ x, ε x ^ 4 ∂(G ω) ∂P ≤ S ^ 2) :
    |∫ ω, replicaPairAverage (G ω) f (fun a b => u ω a * u ω b) ∂P| ≤
      3 * ((Fintype.card R : ℝ) + 1) ^ 2 * B ^ 2 * (A * S) :=
  abs_integral_le_of_abs_le_mul_sqrt_mul_sqrt (by positivity) hA hS
    (fun ω => abs_replicaPairAverage_le_of_le_mul_abs hf (hu ω) (hub ω) (hf2 ω) (hε4 ω))
    (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun _ => integral_nonneg fun _ => (even_two_mul 2).pow_nonneg _) hf2P hε4P hfA hεS

end MeasureTheory

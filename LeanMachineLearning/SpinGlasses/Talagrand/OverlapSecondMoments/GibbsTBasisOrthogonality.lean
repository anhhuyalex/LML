/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.CenteredReplica
public import Mathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaMarginal
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Orthogonality of the `T`-basis (Talagrand, Proposition 1.8.8 and Eq. (1.257))

Let `μ` be a probability measure on `Ω`, let `φ_i : Ω → ℝ` (`i ∈ ι`, a finite set of sites) be
bounded coordinates with means `b_i = ∫ φ_i dμ`, and let `c` be a scale.  For replicas `σ^r ∼ μ`
(`r ∈ R`, independent) put
`T_{st} = c ∑_i (φ_i(σˢ) - b_i)(φ_i(σᵗ) - b_i)` (`s ≠ t`), `T_s = c ∑_i (φ_i(σˢ) - b_i) b_i`,
and let `T` be any constant.  Every product of two different elements of this family has
average zero, because some replica occurs in one factor only and that replica is centered
(`MeasureTheory.integral_pi_centered_replica_eq_zero`).

Talagrand's setting is the Gibbs measure `μ = count.tilted A` on `Ω = Fin M → ℤˣ`, the spins
`φ_i σ = σ_i`, `c = M⁻¹`, replicas `Fin m` and `T = M⁻¹ ∑_i b_i² - q`; boundedness is then
automatic (`MemLp.of_discrete`).

## Main declarations

* `SpinGlasses.integral_T_pair_mul_T_pair_of_share`, `..._of_disjoint`: `⟨T_{st} T_{su}⟩ = 0`
  and `⟨T_{st} T_{uv}⟩ = 0` (Proposition 1.8.8).
* `SpinGlasses.integral_T_pair_mul_T_one`, `integral_T_pair_mul_const`:
  `⟨T_{st} T_u⟩ = 0` and `⟨T_{st} T⟩ = 0`.
* `SpinGlasses.integral_T_one_mul_T_one`, `integral_T_one_mul_const`: `⟨T_s T_t⟩ = 0` and
  `⟨T_s T⟩ = 0` (Eq. (1.257)).

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Proposition 1.8.8 and
  Eq. (1.257).
-/

@[expose] public section

open MeasureTheory Finset
open scoped BigOperators ENNReal

namespace SpinGlasses

variable {Ω ι R : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (φ : ι → Ω → ℝ) (hφ : ∀ i, MemLp (φ i) ∞ μ)
  (b : ι → ℝ) (hb : ∀ i, ∫ x, φ i x ∂μ = b i) (c : ℝ)

include hφ in
/-- A centered coordinate of one replica is bounded on the replica product space. -/
theorem memLp_top_coord_sub_mean [Fintype R] (r : R) (i : ι) :
    MemLp (fun τ : R → Ω => φ i (τ r) - b i) ∞ (Measure.pi fun _ : R => μ) :=
  ((hφ i).comp_measurePreserving (measurePreserving_eval (fun _ : R => μ) r)).sub
    (memLp_const _)

include hφ in
/-- The pair term `c ∑_i (φ_i(σʳ) - b_i)(φ_i(σˢ) - b_i)` is bounded. -/
theorem memLp_top_dev_dot_dev [Fintype ι] [Fintype R] (r s : R) :
    MemLp (fun τ : R → Ω => c * ∑ i, (φ i (τ r) - b i) * (φ i (τ s) - b i)) ∞
      (Measure.pi fun _ : R => μ) :=
  (memLp_finsetSum _ fun i _ => (memLp_top_coord_sub_mean μ φ hφ b r i).mul
    (memLp_top_coord_sub_mean μ φ hφ b s i)).const_mul c

include hφ in
/-- The single term `c ∑_i (φ_i(σʳ) - b_i) b_i` is bounded. -/
theorem memLp_top_dev_dot_mean [Fintype ι] [Fintype R] (r : R) :
    MemLp (fun τ : R → Ω => c * ∑ i, (φ i (τ r) - b i) * b i) ∞ (Measure.pi fun _ : R => μ) :=
  (memLp_finsetSum _ fun i _ => (memLp_top_coord_sub_mean μ φ hφ b r i).mul_const (b i)).const_mul c

include hφ hb in
/-- **A centered replica against another replica.** If `H` is bounded and does not depend on
replica `ℓ`, and `s ≠ ℓ`, then `⟨c ∑_i (φ_i(σˡ) - b_i)(φ_i(σˢ) - b_i) · H⟩ = 0`. -/
theorem integral_dev_dot_dev_mul_eq_zero [Fintype ι] [Fintype R] [DecidableEq R] (ℓ s : R)
    (hsℓ : s ≠ ℓ) (H : (R → Ω) → ℝ)
    (hH : ∀ τ x, H (Function.update τ ℓ x) = H τ) (hHm : MemLp H ∞ (Measure.pi fun _ : R => μ)) :
    ∫ τ : R → Ω, (c * ∑ i, (φ i (τ ℓ) - b i) * (φ i (τ s) - b i)) * H τ
      ∂(Measure.pi fun _ : R => μ) = 0 := by
  have h := integral_pi_centered_replica_eq_zero μ ℓ Finset.univ (fun i x => φ i x - b i)
    (fun i _ => by rw [integral_sub ((hφ i).integrable le_top) (integrable_const _), hb i]; simp)
    H (fun i τ => c * (φ i (τ s) - b i)) hH
    (fun i _ τ x => by simp [Function.update_of_ne hsℓ])
    (fun i _ => (hHm.mul (r := ∞) ((memLp_top_coord_sub_mean μ φ hφ b ℓ i).mul (r := ∞)
      ((memLp_top_coord_sub_mean μ φ hφ b s i).const_mul c))).integrable le_top)
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

include hφ hb in
/-- **A centered replica against the mean.** If `H` is bounded and does not depend on replica
`ℓ`, then `⟨c ∑_i (φ_i(σˡ) - b_i) b_i · H⟩ = 0`. -/
theorem integral_dev_dot_mean_mul_eq_zero [Fintype ι] [Fintype R] [DecidableEq R] (ℓ : R)
    (H : (R → Ω) → ℝ)
    (hH : ∀ τ x, H (Function.update τ ℓ x) = H τ) (hHm : MemLp H ∞ (Measure.pi fun _ : R => μ)) :
    ∫ τ : R → Ω, (c * ∑ i, (φ i (τ ℓ) - b i) * b i) * H τ ∂(Measure.pi fun _ : R => μ) = 0 := by
  have h := integral_pi_centered_replica_eq_zero μ ℓ Finset.univ (fun i x => φ i x - b i)
    (fun i _ => by rw [integral_sub ((hφ i).integrable le_top) (integrable_const _), hb i]; simp)
    H (fun i _ => c * b i) hH (fun i _ τ x => rfl)
    (fun i _ => (hHm.mul (r := ∞) ((memLp_top_coord_sub_mean μ φ hφ b ℓ i).mul (r := ∞)
      (memLp_const (p := ∞) (c * b i)))).integrable le_top)
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

include hφ hb in
/-- **Proposition 1.8.8:** `⟨T_{st} T_{su}⟩ = 0` for three distinct replicas. -/
theorem integral_T_pair_mul_T_pair_of_share [Fintype ι] [Fintype R] {s t u : R} (hst : s ≠ t)
    (hut : u ≠ t) :
    ∫ τ : R → Ω, (c * ∑ i, (φ i (τ t) - b i) * (φ i (τ s) - b i)) *
      (c * ∑ i, (φ i (τ s) - b i) * (φ i (τ u) - b i)) ∂(Measure.pi fun _ : R => μ) = 0 := by
  classical
  refine integral_dev_dot_dev_mul_eq_zero μ φ hφ b hb c t s hst _ (fun τ x => ?_)
    (memLp_top_dev_dot_dev μ φ hφ b c s u)
  simp [Function.update_of_ne hst, Function.update_of_ne hut]

include hφ hb in
/-- **Proposition 1.8.8:** `⟨T_{st} T_{uv}⟩ = 0` for four distinct replicas. -/
theorem integral_T_pair_mul_T_pair_of_disjoint [Fintype ι] [Fintype R] {s t u v : R} (hst : s ≠ t)
    (hut : u ≠ t) (hvt : v ≠ t) :
    ∫ τ : R → Ω, (c * ∑ i, (φ i (τ t) - b i) * (φ i (τ s) - b i)) *
      (c * ∑ i, (φ i (τ u) - b i) * (φ i (τ v) - b i)) ∂(Measure.pi fun _ : R => μ) = 0 := by
  classical
  refine integral_dev_dot_dev_mul_eq_zero μ φ hφ b hb c t s hst _ (fun τ x => ?_)
    (memLp_top_dev_dot_dev μ φ hφ b c u v)
  simp [Function.update_of_ne hut, Function.update_of_ne hvt]

include hφ hb in
/-- **Proposition 1.8.8:** `⟨T_{st} T_u⟩ = 0` when `u ≠ t`. -/
theorem integral_T_pair_mul_T_one [Fintype ι] [Fintype R] {s t u : R} (hst : s ≠ t) (hut : u ≠ t) :
    ∫ τ : R → Ω, (c * ∑ i, (φ i (τ t) - b i) * (φ i (τ s) - b i)) *
      (c * ∑ i, (φ i (τ u) - b i) * b i) ∂(Measure.pi fun _ : R => μ) = 0 := by
  classical
  refine integral_dev_dot_dev_mul_eq_zero μ φ hφ b hb c t s hst _ (fun τ x => ?_)
    (memLp_top_dev_dot_mean μ φ hφ b c u)
  simp [Function.update_of_ne hut]

include hφ hb in
/-- **Proposition 1.8.8:** `⟨T_{st} T⟩ = 0` for any constant `T` (here `T = a`). -/
theorem integral_T_pair_mul_const [Fintype ι] [Fintype R] {s t : R} (hst : s ≠ t) (a : ℝ) :
    ∫ τ : R → Ω, (c * ∑ i, (φ i (τ t) - b i) * (φ i (τ s) - b i)) * a
      ∂(Measure.pi fun _ : R => μ) = 0 := by
  classical
  exact integral_dev_dot_dev_mul_eq_zero μ φ hφ b hb c t s hst (fun _ => a) (fun _ _ => rfl)
    (memLp_const a)

include hφ hb in
/-- **Eq. (1.257):** `⟨T_s T_t⟩ = 0` for two different replicas. -/
theorem integral_T_one_mul_T_one [Fintype ι] [Fintype R] {s t : R} (hts : t ≠ s) :
    ∫ τ : R → Ω, (c * ∑ i, (φ i (τ s) - b i) * b i) * (c * ∑ i, (φ i (τ t) - b i) * b i)
      ∂(Measure.pi fun _ : R => μ) = 0 := by
  classical
  refine integral_dev_dot_mean_mul_eq_zero μ φ hφ b hb c s _ (fun τ x => ?_)
    (memLp_top_dev_dot_mean μ φ hφ b c t)
  simp [Function.update_of_ne hts]

include hφ hb in
/-- **Eq. (1.257):** `⟨T_s T⟩ = 0` for any constant `T` (here `T = a`). -/
theorem integral_T_one_mul_const [Fintype ι] [Fintype R] (s : R) (a : ℝ) :
    ∫ τ : R → Ω, (c * ∑ i, (φ i (τ s) - b i) * b i) * a ∂(Measure.pi fun _ : R => μ) = 0 := by
  classical
  exact integral_dev_dot_mean_mul_eq_zero μ φ hφ b hb c s (fun _ => a) (fun _ _ => rfl)
    (memLp_const a)

/-- **Proposition 1.8.8 in Talagrand's setting:** for the Gibbs measure `count.tilted A` on
`Fin M → ℤˣ` with mean spins `b`, `⟨T_{12} T_{13}⟩ = 0` with `T_{st} = M⁻¹ ∑_i (σˢ_i -
b_i)(σᵗ_i - b_i)`.  The other identities specialize in the same way. -/
example {M m : ℕ} (A : (Fin M → ℤˣ) → ℝ) (b : Fin M → ℝ)
    (hb : ∀ i, ∫ y : Fin M → ℤˣ, ((y i : ℤˣ) : ℝ) ∂(Measure.count.tilted A) = b i)
    {s t u : Fin m} (hst : s ≠ t) (hut : u ≠ t) :
    ∫ τ : Fin m → Fin M → ℤˣ, ((M : ℝ)⁻¹ * ∑ i, (((τ t i : ℤˣ) : ℝ) - b i) *
        (((τ s i : ℤˣ) : ℝ) - b i)) *
      ((M : ℝ)⁻¹ * ∑ i, (((τ s i : ℤˣ) : ℝ) - b i) * (((τ u i : ℤˣ) : ℝ) - b i))
      ∂(Measure.pi fun _ : Fin m => Measure.count.tilted A) = 0 :=
  integral_T_pair_mul_T_pair_of_share _ (fun i (y : Fin M → ℤˣ) => ((y i : ℤˣ) : ℝ))
    (fun _ => MemLp.of_discrete) b hb _ hst hut

end SpinGlasses

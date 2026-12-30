/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.UniformlyBounded
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Model.Energy
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.PiStdGaussian
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaCavity
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import TauCeti.Probability.Distributions.Gaussian.Pi
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FinPairs
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Geometry
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration

/-!
# The cavity path for vector spins (Talagrand Eq. (1.375), Proposition 1.12.4)

The cavity Hamiltonian interpolates between the `(N+1)`-spin system and the system whose last
spin is decoupled and sees a Gaussian field `Y` of covariance `β² q`, with the deterministic
quadratic compensation `(β²/2)(1-t) ∑ εᵤ εᵥ (ρᵤᵥ - qᵤᵥ)`.  The spin law is an arbitrary probability
measure on a base space `α` with bounded measurable coordinates `ξ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators
namespace SpinGlasses

variable {α D : Type*} [MeasurableSpace α] [Fintype D]

/-- **The cavity Hamiltonian `-H_{N,t}` of Eq. (1.375)**, for `N + 1` spins `ξ (σ i)` (the last
one is the cavity spin), couplings `g` among the old sites, `g'` between the old sites and the
cavity spin, the Gaussian field `Y`, and the matrices `ρ`, `q`. -/
noncomputable def skVectorCavityEnergy (ξ : α → D → ℝ) (N : ℕ) (β : ℝ) (ρ q : D → D → ℝ)
    (g : FinPairs N → ℝ) (g' : Fin N → ℝ) (Y : D → ℝ) (t : ℝ) (σ : Fin (N + 1) → α) : ℝ :=
  (Real.sqrt (N + 1))⁻¹ * β * ∑ p : FinPairs N, g p *
      ∑ u, ξ (σ p.val.1.castSucc) u * ξ (σ p.val.2.castSucc) u +
    ∑ u, ξ (σ (Fin.last N)) u * (Real.sqrt t * ((Real.sqrt (N + 1))⁻¹ * β *
      ∑ i, g' i * ξ (σ i.castSucc) u) + Real.sqrt (1 - t) * Y u) +
    β ^ 2 / 2 * (1 - t) * ∑ u, ∑ v, ξ (σ (Fin.last N)) u * ξ (σ (Fin.last N)) v *
      (ρ u v - q u v)

omit [MeasurableSpace α] in
/-- The defining formula of `skVectorCavityEnergy`, for rewriting. -/
theorem skVectorCavityEnergy_def (ξ : α → D → ℝ) (N : ℕ) (β : ℝ) (ρ q : D → D → ℝ)
    (g : FinPairs N → ℝ) (g' : Fin N → ℝ) (Y : D → ℝ) (t : ℝ) (σ : Fin (N + 1) → α) :
    skVectorCavityEnergy ξ N β ρ q g g' Y t σ =
      (Real.sqrt (N + 1))⁻¹ * β * ∑ p : FinPairs N, g p *
        ∑ u, ξ (σ p.val.1.castSucc) u * ξ (σ p.val.2.castSucc) u +
      ∑ u, ξ (σ (Fin.last N)) u * (Real.sqrt t * ((Real.sqrt (N + 1))⁻¹ * β *
        ∑ i, g' i * ξ (σ i.castSucc) u) + Real.sqrt (1 - t) * Y u) +
      β ^ 2 / 2 * (1 - t) * ∑ u, ∑ v, ξ (σ (Fin.last N)) u * ξ (σ (Fin.last N)) v *
        (ρ u v - q u v) := rfl

/-- The cavity overlap `R^{-,u,v}_{σ,τ} = (N+1)⁻¹ ∑_{i<N} σ_{i,u} τ_{i,v}` omitting the last
spin, with the full-system normalization `N + 1`. -/
noncomputable def skVectorCavityOverlap (ξ : α → D → ℝ) (N : ℕ) (σ τ : Fin (N + 1) → α)
    (u v : D) : ℝ :=
  ((N : ℝ) + 1)⁻¹ * ∑ i : Fin N, ξ (σ i.castSucc) u * ξ (τ i.castSucc) v

omit [MeasurableSpace α] [Fintype D] in
/-- The defining formula of `skVectorCavityOverlap`, for rewriting. -/
theorem skVectorCavityOverlap_def (ξ : α → D → ℝ) (N : ℕ) (σ τ : Fin (N + 1) → α) (u v : D) :
    skVectorCavityOverlap ξ N σ τ u v =
      ((N : ℝ) + 1)⁻¹ * ∑ i : Fin N, ξ (σ i.castSucc) u * ξ (τ i.castSucc) v := rfl

/-- **The pair kernel of the cavity path**, `(β²/2) ∑ᵤᵥ εᵤ(x) εᵥ(y) (R⁻ᵤᵥ(x, y) - qᵤᵥ)`: the
covariance of the Gaussian field in the two configurations `x`, `y` (Eqs. (1.376)--(1.377)). -/
noncomputable def skVectorCavityKernel (ξ : α → D → ℝ) (N : ℕ) (β : ℝ) (q : D → D → ℝ)
    (x y : Fin (N + 1) → α) : ℝ :=
  β ^ 2 / 2 * ∑ u, ∑ v, ξ (x (Fin.last N)) u * ξ (y (Fin.last N)) v *
    (skVectorCavityOverlap ξ N x y u v - q u v)

omit [MeasurableSpace α] in
/-- The defining formula of `skVectorCavityKernel`, for rewriting. -/
theorem skVectorCavityKernel_def (ξ : α → D → ℝ) (N : ℕ) (β : ℝ) (q : D → D → ℝ)
    (x y : Fin (N + 1) → α) :
    skVectorCavityKernel ξ N β q x y =
      β ^ 2 / 2 * ∑ u, ∑ v, ξ (x (Fin.last N)) u * ξ (y (Fin.last N)) v *
      (skVectorCavityOverlap ξ N x y u v - q u v) := rfl

omit [MeasurableSpace α] in
/-- The cavity Hamiltonian as a combination of Gaussian coefficients times features, the form
required by the abstract cavity derivative: old couplings with coefficient `1`, new couplings
with coefficient `√t`, the field with coefficient `√(1-t)` and the compensation with `1 - t`. -/
theorem skVectorCavityEnergy_eq_sum (ξ : α → D → ℝ) (N : ℕ) (β : ℝ) (ρ q : D → D → ℝ)
    (g : FinPairs N → ℝ) (g' : Fin N → ℝ) (Y : D → ℝ) (t : ℝ) (σ : Fin (N + 1) → α) :
    skVectorCavityEnergy ξ N β ρ q g g' Y t σ =
      (∑ p : FinPairs N, g p * ((Real.sqrt (N + 1))⁻¹ * β *
          ∑ u, ξ (σ p.val.1.castSucc) u * ξ (σ p.val.2.castSucc) u)) +
        (∑ i : Fin N, Real.sqrt t * g' i * ((Real.sqrt (N + 1))⁻¹ * β *
          ∑ u, ξ (σ (Fin.last N)) u * ξ (σ i.castSucc) u)) +
        (∑ u, Real.sqrt (1 - t) * Y u * ξ (σ (Fin.last N)) u) +
        (1 - t) * (β ^ 2 / 2 * ∑ u, ∑ v, ξ (σ (Fin.last N)) u * ξ (σ (Fin.last N)) v *
          (ρ u v - q u v)) := by
  simp only [skVectorCavityEnergy_def]
  have h1 : ∑ u, ξ (σ (Fin.last N)) u * (Real.sqrt t * ((Real.sqrt (N + 1))⁻¹ * β *
      ∑ i, g' i * ξ (σ i.castSucc) u) + Real.sqrt (1 - t) * Y u) =
      (∑ i : Fin N, Real.sqrt t * g' i * ((Real.sqrt (N + 1))⁻¹ * β *
          ∑ u, ξ (σ (Fin.last N)) u * ξ (σ i.castSucc) u)) +
        ∑ u, Real.sqrt (1 - t) * Y u * ξ (σ (Fin.last N)) u := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => by ring
    · exact Finset.sum_congr rfl fun u _ => by ring
  have h3 : (Real.sqrt (N + 1))⁻¹ * β * ∑ p : FinPairs N, g p *
      ∑ u, ξ (σ p.val.1.castSucc) u * ξ (σ p.val.2.castSucc) u =
      ∑ p : FinPairs N, g p * ((Real.sqrt (N + 1))⁻¹ * β *
        ∑ u, ξ (σ p.val.1.castSucc) u * ξ (σ p.val.2.castSucc) u) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [h1, h3]
  ring

/-- `ν_t(G) = 𝔼 ⟨G⟩_t`: the expected average of a function of replicas `Option (Option R)` for
the product of the Gibbs measures of the cavity Hamiltonian (1.375). -/
noncomputable def skVectorCavityAverage {Ω R : Type*} [MeasurableSpace Ω] [Fintype R]
    (μ : Measure α) (ξ : α → D → ℝ) (N : ℕ) (β : ℝ) (ρ q : D → D → ℝ) (P : Measure Ω)
    (g : FinPairs N → Ω → ℝ) (g' : Fin N → Ω → ℝ) (Y : D → Ω → ℝ) (t : ℝ)
    (G : (Option (Option R) → Fin (N + 1) → α) → ℝ) : ℝ :=
  ∫ ω, ∫ σ, G σ ∂(Measure.pi fun _ : Option (Option R) =>
    (Measure.pi fun _ : Fin (N + 1) => μ).tilted
      (skVectorCavityEnergy ξ N β ρ q (fun p => g p ω) (fun i => g' i ω) (fun u => Y u ω) t))
    ∂P

/-- The defining formula of `skVectorCavityAverage`, for rewriting. -/
theorem skVectorCavityAverage_def {Ω R : Type*} [MeasurableSpace Ω] [Fintype R] (μ : Measure α)
    (ξ : α → D → ℝ) (N : ℕ) (β : ℝ) (ρ q : D → D → ℝ) (P : Measure Ω) (g : FinPairs N → Ω → ℝ)
    (g' : Fin N → Ω → ℝ) (Y : D → Ω → ℝ) (t : ℝ) (G : (Option (Option R) → Fin (N + 1) → α) → ℝ) :
    skVectorCavityAverage μ ξ N β ρ q P g g' Y t G =
      ∫ ω, ∫ σ, G σ ∂(Measure.pi fun _ : Option (Option R) =>
      (Measure.pi fun _ : Fin (N + 1) => μ).tilted
        (skVectorCavityEnergy ξ N β ρ q (fun p => g p ω) (fun i => g' i ω) (fun u => Y u ω) t))
      ∂P := rfl

/-- **The coupling features of the cavity Hamiltonian** (Eq. (1.375)): the coefficient of the
Gaussian variable `g_{ij}` (old couplings), `g_{iN}` (new couplings) and `Y_u` (the field). -/
noncomputable def skVectorCavityFeature (ξ : α → D → ℝ) (N : ℕ) (β : ℝ) :
    (FinPairs N ⊕ Fin N) ⊕ D → (Fin (N + 1) → α) → ℝ
  | .inl (.inl p), a => (Real.sqrt (N + 1))⁻¹ * β *
      ∑ u, ξ (a p.val.1.castSucc) u * ξ (a p.val.2.castSucc) u
  | .inl (.inr i), a => (Real.sqrt (N + 1))⁻¹ * β *
      ∑ u, ξ (a (Fin.last N)) u * ξ (a i.castSucc) u
  | .inr u, a => ξ (a (Fin.last N)) u

/-- **The deterministic compensation** `(β²/2) ∑ εᵤ εᵥ (ρᵤᵥ - qᵤᵥ)` of Eq. (1.375), without the
factor `1 - t`. -/
noncomputable def skVectorCavityCompensation (ξ : α → D → ℝ) (N : ℕ) (β : ℝ) (ρ q : D → D → ℝ)
    (a : Fin (N + 1) → α) : ℝ :=
  β ^ 2 / 2 * ∑ u, ∑ v, ξ (a (Fin.last N)) u * ξ (a (Fin.last N)) v * (ρ u v - q u v)

omit [MeasurableSpace α] in
/-- The defining formula of `skVectorCavityCompensation`, for rewriting. -/
theorem skVectorCavityCompensation_def (ξ : α → D → ℝ) (N : ℕ) (β : ℝ) (ρ q : D → D → ℝ)
    (a : Fin (N + 1) → α) :
    skVectorCavityCompensation ξ N β ρ q a =
      β ^ 2 / 2 * ∑ u, ∑ v, ξ (a (Fin.last N)) u * ξ (a (Fin.last N)) v * (ρ u v - q u v) := rfl

omit [MeasurableSpace α] in
/-- The cavity Hamiltonian in the form `∑ₖ sₖ(t) Zₖ Xₖ + c(t) X'` required by the abstract cavity
derivative. -/
theorem skVectorCavityEnergy_eq_features (ξ : α → D → ℝ) (N : ℕ) (β : ℝ) (ρ q : D → D → ℝ)
    (g : FinPairs N → ℝ) (g' : Fin N → ℝ) (Y : D → ℝ) (t : ℝ) (a : Fin (N + 1) → α) :
    skVectorCavityEnergy ξ N β ρ q g g' Y t a =
      ∑ k : (FinPairs N ⊕ Fin N) ⊕ D,
        Sum.elim (Sum.elim (fun _ => (1 : ℝ)) fun _ => Real.sqrt t) (fun _ => Real.sqrt (1 - t)) k *
          Sum.elim (Sum.elim g g') Y k * skVectorCavityFeature ξ N β k a +
        (1 - t) * skVectorCavityCompensation ξ N β ρ q a := by
  rw [skVectorCavityEnergy_eq_sum]
  simp only [Fintype.sum_sum_type, skVectorCavityFeature, skVectorCavityCompensation,
    Sum.elim_inl, Sum.elim_inr]
  have hA : ∑ p : FinPairs N, 1 * g p * ((Real.sqrt (N + 1))⁻¹ * β *
      ∑ u, ξ (a p.val.1.castSucc) u * ξ (a p.val.2.castSucc) u) =
      ∑ p : FinPairs N, g p * ((Real.sqrt (N + 1))⁻¹ * β *
        ∑ u, ξ (a p.val.1.castSucc) u * ξ (a p.val.2.castSucc) u) :=
    Finset.sum_congr rfl fun p _ => by ring
  rw [hA]

omit [MeasurableSpace α] in
/-- The new-coupling features multiply to the cavity overlap: `∑ᵢ Xᵢ(x) Xᵢ(y)` is
`β² ∑ᵤᵥ εᵤ(x) εᵥ(y) R⁻ᵤᵥ(x, y)`; the factor `(N+1)⁻¹` of the overlap is the square of the
coupling normalization. -/
theorem sum_skVectorCavityFeature_new_mul (ξ : α → D → ℝ) (N : ℕ) (β : ℝ)
    (x y : Fin (N + 1) → α) :
    ∑ i : Fin N, skVectorCavityFeature ξ N β (.inl (.inr i)) x *
        skVectorCavityFeature ξ N β (.inl (.inr i)) y =
      β ^ 2 * ∑ u, ∑ v, ξ (x (Fin.last N)) u * ξ (y (Fin.last N)) v *
        skVectorCavityOverlap ξ N x y u v := by
  have hc : (Real.sqrt ((N : ℝ) + 1))⁻¹ * (Real.sqrt ((N : ℝ) + 1))⁻¹ = ((N : ℝ) + 1)⁻¹ :=
    Real.inv_sqrt_mul_self (by positivity)
  simp only [skVectorCavityFeature, skVectorCavityOverlap]
  have h1 : ∀ i : Fin N, (Real.sqrt ((N : ℝ) + 1))⁻¹ * β *
      (∑ u, ξ (x (Fin.last N)) u * ξ (x i.castSucc) u) *
      ((Real.sqrt ((N : ℝ) + 1))⁻¹ * β * ∑ v, ξ (y (Fin.last N)) v * ξ (y i.castSucc) v) =
      β ^ 2 * ((N : ℝ) + 1)⁻¹ * ∑ u, ∑ v, ξ (x (Fin.last N)) u * ξ (y (Fin.last N)) v *
        (ξ (x i.castSucc) u * ξ (y i.castSucc) v) := by
    intro i
    have : (Real.sqrt ((N : ℝ) + 1))⁻¹ * β * (∑ u, ξ (x (Fin.last N)) u * ξ (x i.castSucc) u) *
        ((Real.sqrt ((N : ℝ) + 1))⁻¹ * β * ∑ v, ξ (y (Fin.last N)) v * ξ (y i.castSucc) v) =
        ((Real.sqrt ((N : ℝ) + 1))⁻¹ * (Real.sqrt ((N : ℝ) + 1))⁻¹) * β ^ 2 *
          ((∑ u, ξ (x (Fin.last N)) u * ξ (x i.castSucc) u) *
            ∑ v, ξ (y (Fin.last N)) v * ξ (y i.castSucc) v) := by ring
    have e : ∀ u v, ξ (x (Fin.last N)) u * ξ (x i.castSucc) u *
        (ξ (y (Fin.last N)) v * ξ (y i.castSucc) v) =
        ξ (x (Fin.last N)) u * ξ (y (Fin.last N)) v *
          (ξ (x i.castSucc) u * ξ (y i.castSucc) v) := fun u v => by ring
    rw [this, hc, Finset.sum_mul_sum]
    simp only [e]
    ring
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum]
  have hswap : ∑ i : Fin N, ∑ u, ∑ v, ξ (x (Fin.last N)) u * ξ (y (Fin.last N)) v *
      (ξ (x i.castSucc) u * ξ (y i.castSucc) v) =
      ∑ u, ∑ v, ξ (x (Fin.last N)) u * ξ (y (Fin.last N)) v *
        ∑ i : Fin N, ξ (x i.castSucc) u * ξ (y i.castSucc) v := by
    calc _ = ∑ u, ∑ i : Fin N, ∑ v, ξ (x (Fin.last N)) u * ξ (y (Fin.last N)) v *
          (ξ (x i.castSucc) u * ξ (y i.castSucc) v) := by rw [Finset.sum_comm]
      _ = ∑ u, ∑ v, ∑ i : Fin N, ξ (x (Fin.last N)) u * ξ (y (Fin.last N)) v *
          (ξ (x i.castSucc) u * ξ (y i.castSucc) v) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
        rw [Finset.mul_sum]
  rw [hswap, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

omit [MeasurableSpace α] [Fintype D] in
theorem skVectorCavityOverlap_comm (ξ : α → D → ℝ) (N : ℕ) (x y : Fin (N + 1) → α) (u v : D) :
    skVectorCavityOverlap ξ N x y u v = skVectorCavityOverlap ξ N y x v u := by
  simp only [skVectorCavityOverlap_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

omit [MeasurableSpace α] in
/-- The pair kernel is symmetric when `q` is. -/
theorem skVectorCavityKernel_comm (ξ : α → D → ℝ) (N : ℕ) (β : ℝ) (q : D → D → ℝ)
    (hq : ∀ u v, q u v = q v u) (x y : Fin (N + 1) → α) :
    skVectorCavityKernel ξ N β q x y = skVectorCavityKernel ξ N β q y x := by
  simp only [skVectorCavityKernel_def]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  rw [skVectorCavityOverlap_comm ξ N x y u v, hq u v]
  ring

omit [MeasurableSpace α] in
/-- On the diagonal the compensation turns `q` into `ρ` in the kernel: this is why the diagonal
self-overlaps of Eq. (1.376) are measured against `ρ`. -/
theorem skVectorCavityKernel_diag_sub (ξ : α → D → ℝ) (N : ℕ) (β : ℝ) (ρ q : D → D → ℝ)
    (x : Fin (N + 1) → α) :
    skVectorCavityKernel ξ N β q x x - skVectorCavityCompensation ξ N β ρ q x =
      β ^ 2 / 2 * ∑ u, ∑ v, ξ (x (Fin.last N)) u * ξ (x (Fin.last N)) v *
        (skVectorCavityOverlap ξ N x x u v - ρ u v) := by
  simp only [skVectorCavityKernel_def, skVectorCavityCompensation_def]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

/-- The Gaussian data of the cavity path (Section 1.12): jointly Gaussian centered couplings `g`,
`g'` of identity covariance and a field `Y` of covariance `β² q`, uncorrelated with the
couplings. -/
structure SKVectorCavityGaussianData {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : ℕ)
    (β : ℝ) (q : D → D → ℝ) (g : FinPairs N → Ω → ℝ) (g' : Fin N → Ω → ℝ) (Y : D → Ω → ℝ) :
    Prop where
  hasGaussianLaw : HasGaussianLaw (fun ω (k : (FinPairs N ⊕ Fin N) ⊕ D) =>
    Sum.elim (Sum.elim (fun p => g p ω) fun i => g' i ω) (fun u => Y u ω) k) P
  measurable_old_coupling : ∀ p, Measurable (g p)
  measurable_new_coupling : ∀ i, Measurable (g' i)
  measurable_field : ∀ u, Measurable (Y u)
  integral_coupling_mul_coupling : ∀ k l : FinPairs N ⊕ Fin N,
    ∫ ω, Sum.elim (fun p => g p ω) (fun i => g' i ω) k *
      Sum.elim (fun p => g p ω) (fun i => g' i ω) l ∂P = if k = l then 1 else 0
  integral_field_mul_field : ∀ u v, ∫ ω, Y u ω * Y v ω ∂P = β ^ 2 * q u v
  integral_coupling_mul_field : ∀ (k : FinPairs N ⊕ Fin N) u,
    ∫ ω, Sum.elim (fun p => g p ω) (fun i => g' i ω) k * Y u ω ∂P = 0
  integral_old_coupling : ∀ p, ∫ ω, g p ω ∂P = 0
  integral_new_coupling : ∀ i, ∫ ω, g' i ω ∂P = 0
  integral_field : ∀ u, ∫ ω, Y u ω ∂P = 0

omit [Fintype D] in
/-- **Gaussian data from independence.** If the couplings `(g, g')` have the standard Gaussian law
and the centred Gaussian field `Y` of covariance `β² q` is independent of them, then all hypotheses
of the cavity path hold. -/
theorem SKVectorCavityGaussianData.of_indepFun [Finite D] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} {β : ℝ} {q : D → D → ℝ} {g : FinPairs N → Ω → ℝ} {g' : Fin N → Ω → ℝ}
    {Y : D → Ω → ℝ} (hg : MeasurePreserving (fun ω => Sum.elim (g · ω) (g' · ω)) P
      (Measure.pi fun _ : FinPairs N ⊕ Fin N => gaussianReal 0 1))
    (hY : HasGaussianLaw (fun ω u => Y u ω) P) (hYm : ∀ u, Measurable (Y u))
    (hY0 : ∀ u, ∫ ω, Y u ω ∂P = 0) (hYY : ∀ u v, ∫ ω, Y u ω * Y v ω ∂P = β ^ 2 * q u v)
    (hind : IndepFun (fun ω => Sum.elim (g · ω) (g' · ω)) (fun ω u => Y u ω) P) :
    SKVectorCavityGaussianData P N β q g g' Y := by
  have := Fintype.ofFinite D
  have hgm (k : FinPairs N ⊕ Fin N) : Measurable fun ω => Sum.elim (g · ω) (g' · ω) k :=
    (measurable_pi_apply k).comp hg.measurable
  have hg0 (k : FinPairs N ⊕ Fin N) : ∫ ω, Sum.elim (g · ω) (g' · ω) k ∂P = 0 :=
    (hg.integral_comp_of_aestronglyMeasurable (measurable_pi_apply k).aestronglyMeasurable).trans
      (integral_pi_gaussianReal_coord k)
  have hgl : HasGaussianLaw (fun ω => Sum.elim (g · ω) (g' · ω)) P :=
    ⟨hg.aemeasurable, by rw [hg.map_eq]; infer_instance⟩
  let L : ((FinPairs N ⊕ Fin N → ℝ) × (D → ℝ)) →L[ℝ] ((FinPairs N ⊕ Fin N) ⊕ D → ℝ) :=
    .pi (Sum.elim (fun k => (ContinuousLinearMap.proj k).comp (.fst ℝ _ _))
      fun u => (ContinuousLinearMap.proj u).comp (.snd ℝ _ _))
  refine ⟨?_, fun p => hgm (.inl p), fun i => hgm (.inr i), hYm, fun k l => ?_, hYY,
    fun k u => ?_, fun p => hg0 (.inl p), fun i => hg0 (.inr i), hY0⟩
  · convert (hind.hasGaussianLaw hgl hY).map_fun L using 1
    ext ω (k | u) <;> rfl
  · exact (hg.integral_comp_of_aestronglyMeasurable
      ((measurable_pi_apply k).mul (measurable_pi_apply l)).aestronglyMeasurable).trans
        (integral_pi_gaussianReal_coord_mul k l)
  · have hku := hind.comp (measurable_pi_apply k) (measurable_pi_apply u)
    have := hku.integral_fun_mul_eq_mul_integral (hgm k).aestronglyMeasurable
      (hYm u).aestronglyMeasurable
    simpa [Function.comp_def, hY0] using this

omit [MeasurableSpace α] in
/-- **The covariance kernel of the cavity path.** With the coefficients `sₖ(t) ∈ {1, √t, √(1 - t)}`
of the cavity Hamiltonian, `∑ₖₗ sₖ'(t) sₗ(t) 𝔼[Zₖ Zₗ] Xₖ(x) Xₗ(y)` equals
`(β²/2) ∑ᵤᵥ εᵤ(x) εᵥ(y) (R⁻ᵤᵥ(x, y) - qᵤᵥ)`. -/
theorem SKVectorCavityGaussianData.sum_covariance_mul_feature_mul_feature (ξ : α → D → ℝ) {N : ℕ}
    {β : ℝ} {q : D → D → ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : FinPairs N → Ω → ℝ} {g' : Fin N → Ω → ℝ} {Y : D → Ω → ℝ}
    (hn : SKVectorCavityGaussianData P N β q g g' Y) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (x y : Fin (N + 1) → α) :
    ∑ k : (FinPairs N ⊕ Fin N) ⊕ D, ∑ l : (FinPairs N ⊕ Fin N) ⊕ D,
        Sum.elim (Sum.elim (fun _ => 0) fun _ => 1 / (2 * √t)) (fun _ => -(1 / (2 * √(1 - t)))) k *
          Sum.elim (Sum.elim (fun _ => 1) fun _ => √t) (fun _ => √(1 - t)) l *
          (∫ ω, Sum.elim (Sum.elim (fun p => g p ω) fun i => g' i ω) (fun u => Y u ω) k *
            Sum.elim (Sum.elim (fun p => g p ω) fun i => g' i ω) (fun u => Y u ω) l ∂P) *
          (skVectorCavityFeature ξ N β k x * skVectorCavityFeature ξ N β l y) =
      skVectorCavityKernel ξ N β q x y := by
  have hst : √t ≠ 0 := (Real.sqrt_pos.2 ht0).ne'
  have hst' : √(1 - t) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 ht1)).ne'
  have h1 (i : Fin N) (p : FinPairs N) : ∫ ω, g' i ω * g p ω ∂P = 0 := by
    simpa using hn.integral_coupling_mul_coupling (.inr i) (.inl p)
  have h2 (i j : Fin N) : ∫ ω, g' i ω * g' j ω ∂P = if i = j then 1 else 0 := by
    simpa using hn.integral_coupling_mul_coupling (.inr i) (.inr j)
  have h3 (i : Fin N) (u : D) : ∫ ω, g' i ω * Y u ω ∂P = 0 :=
    hn.integral_coupling_mul_field (.inr i) u
  have h4 (u : D) (p : FinPairs N) : ∫ ω, Y u ω * g p ω ∂P = 0 :=
    (integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)).trans
      (hn.integral_coupling_mul_field (.inl p) u)
  have h5 (u : D) (i : Fin N) : ∫ ω, Y u ω * g' i ω ∂P = 0 :=
    (integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)).trans
      (hn.integral_coupling_mul_field (.inr i) u)
  have hY (u : D) (a : Fin (N + 1) → α) :
      skVectorCavityFeature ξ N β (.inr u) a = ξ (a (Fin.last N)) u := rfl
  have e1 (a b : ℝ) : 1 / (2 * √t) * √t * 1 * (a * b) = 1 / 2 * (a * b) := by
    field_simp
  have e2 (a b c : ℝ) : -(1 / (2 * √(1 - t))) * √(1 - t) * (β ^ 2 * a) * (b * c) =
      -(β ^ 2 / 2 * (b * c * a)) := by
    field_simp
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, h1, h2, h3, h4, h5,
    hn.integral_field_mul_field, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
    mul_ite, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, e1, e2, ← Finset.mul_sum,
    sum_skVectorCavityFeature_new_mul, Finset.sum_neg_distrib, hY]
  simp only [skVectorCavityKernel_def, mul_sub, Finset.sum_sub_distrib]
  ring

section Features

variable {ξ : α → D → ℝ} (hξ : ∀ u, Measurable (fun a => ξ a u)) {r : ℝ}
  (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ r)
include hξ

theorem measurable_skVectorCavityFeature (N : ℕ) (β : ℝ) (k : (FinPairs N ⊕ Fin N) ⊕ D) :
    Measurable (skVectorCavityFeature ξ N β k) := by
  have hξm : ∀ (i : Fin (N + 1)) u, Measurable fun a : Fin (N + 1) → α => ξ (a i) u :=
    fun i u => (hξ u).comp (measurable_pi_apply i)
  rcases k with (p | i) | u
  · exact measurable_const.mul (Finset.measurable_sum _ fun u _ => (hξm _ u).mul (hξm _ u))
  · exact measurable_const.mul (Finset.measurable_sum _ fun u _ => (hξm _ u).mul (hξm _ u))
  · exact hξm _ u

theorem measurable_skVectorCavityCompensation (N : ℕ) (β : ℝ) (ρ q : D → D → ℝ) :
    Measurable (skVectorCavityCompensation ξ N β ρ q) := by
  have hξm : ∀ (i : Fin (N + 1)) u, Measurable fun a : Fin (N + 1) → α => ξ (a i) u :=
    fun i u => (hξ u).comp (measurable_pi_apply i)
  simp only [funext (skVectorCavityCompensation_def ξ N β ρ q)]
  exact measurable_const.mul (Finset.measurable_sum _ fun u _ => Finset.measurable_sum _
    fun v _ => ((hξm _ u).mul (hξm _ v)).mul measurable_const)

omit [Fintype D] in
theorem measurable_skVectorCavityOverlap (N : ℕ) (u v : D) :
    Measurable fun p : (Fin (N + 1) → α) × (Fin (N + 1) → α) =>
      skVectorCavityOverlap ξ N p.1 p.2 u v := by
  have hξm : ∀ (i : Fin (N + 1)) u, Measurable fun a : Fin (N + 1) → α => ξ (a i) u :=
    fun i u => (hξ u).comp (measurable_pi_apply i)
  simp only [skVectorCavityOverlap_def]
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
  exact (((hξm i.castSucc u).comp measurable_fst)).mul ((hξm i.castSucc v).comp measurable_snd)

theorem measurable_skVectorCavityKernel (N : ℕ) (β : ℝ) (q : D → D → ℝ) :
    Measurable fun p : (Fin (N + 1) → α) × (Fin (N + 1) → α) =>
      skVectorCavityKernel ξ N β q p.1 p.2 := by
  have hξm : ∀ (i : Fin (N + 1)) u, Measurable fun a : Fin (N + 1) → α => ξ (a i) u :=
    fun i u => (hξ u).comp (measurable_pi_apply i)
  simp only [skVectorCavityKernel_def, skVectorCavityOverlap_def]
  refine measurable_const.mul (Finset.measurable_sum _ fun u _ => Finset.measurable_sum _
    fun v _ => ?_)
  refine (((hξm _ u).comp measurable_fst).mul ((hξm _ v).comp measurable_snd)).mul ?_
  refine (measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)).sub measurable_const
  exact (((hξm i.castSucc u).comp measurable_fst)).mul ((hξm i.castSucc v).comp measurable_snd)

include hbound

omit [MeasurableSpace α] hξ in
private theorem exists_abs_spin_eval_le {N : ℕ} (i : Fin (N + 1)) (u : D) :
    ∃ B, ∀ a : Fin (N + 1) → α, |ξ (a i) u| ≤ B :=
  ⟨_, fun a => abs_spin_le ξ hbound (a i) u⟩

omit [MeasurableSpace α] hξ in
theorem exists_abs_skVectorCavityFeature_le (N : ℕ) (β : ℝ) (k : (FinPairs N ⊕ Fin N) ⊕ D) :
    ∃ B, ∀ a, |skVectorCavityFeature ξ N β k a| ≤ B := by
  have h := @exists_abs_spin_eval_le _ _ _ _ _ hbound N
  rcases k with (p | i) | u
  · exact exists_abs_le_mul ⟨_, fun _ ↦ le_rfl⟩
      (exists_abs_le_sum _ fun u _ => exists_abs_le_mul (h _ u) (h _ u))
  · exact exists_abs_le_mul ⟨_, fun _ ↦ le_rfl⟩
      (exists_abs_le_sum _ fun u _ => exists_abs_le_mul (h _ u) (h _ u))
  · exact h _ u

omit [MeasurableSpace α] hξ in
theorem abs_skVectorCavityOverlap_le (N : ℕ) (x y : Fin (N + 1) → α) (u v : D) :
    |skVectorCavityOverlap ξ N x y u v| ≤ r := by
  have hξξ : ∀ a b u v, |ξ a u * ξ b v| ≤ r := abs_spin_mul_le ξ hbound
  simp only [skVectorCavityOverlap_def]
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((N : ℝ) + 1)⁻¹)]
  have h1 : |∑ i : Fin N, ξ (x i.castSucc) u * ξ (y i.castSucc) v| ≤ N * r := by
    simpa using Finset.abs_sum_le_card_mul_of_abs_le
      (fun i : Fin N => ξ (x i.castSucc) u * ξ (y i.castSucc) v) fun _ => hξξ _ _ u v
  calc ((N : ℝ) + 1)⁻¹ * |∑ i : Fin N, ξ (x i.castSucc) u * ξ (y i.castSucc) v|
      ≤ ((N : ℝ) + 1)⁻¹ * (N * r) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (N / ((N : ℝ) + 1)) * r := by field_simp
    _ ≤ 1 * r := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).2 (by linarith))
        ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hbound (x 0)))
    _ = r := one_mul r

omit [MeasurableSpace α] hξ in
theorem exists_abs_skVectorCavityKernel_le (N : ℕ) (β : ℝ) (q : D → D → ℝ) :
    ∃ B, ∀ x y : Fin (N + 1) → α, |skVectorCavityKernel ξ N β q x y| ≤ B := by
  obtain ⟨B, hB⟩ : ∃ B, ∀ p : (Fin (N + 1) → α) × (Fin (N + 1) → α),
      |skVectorCavityKernel ξ N β q p.1 p.2| ≤ B :=
    exists_abs_le_mul ⟨_, fun _ ↦ le_rfl⟩ (exists_abs_le_sum _ fun u _ =>
      exists_abs_le_sum _ fun v _ => exists_abs_le_mul
        ⟨r, fun p => abs_spin_mul_le ξ hbound _ _ u v⟩
        (exists_abs_le_sub ⟨r, fun p => abs_skVectorCavityOverlap_le hbound N p.1 p.2 u v⟩
          ⟨_, fun _ ↦ le_rfl⟩))
  exact ⟨B, fun x y => hB (x, y)⟩

omit [MeasurableSpace α] hξ in
theorem exists_abs_skVectorCavityCompensation_le (N : ℕ) (β : ℝ) (ρ q : D → D → ℝ) :
    ∃ B, ∀ a, |skVectorCavityCompensation ξ N β ρ q a| ≤ B :=
  exists_abs_le_mul ⟨_, fun _ ↦ le_rfl⟩ (exists_abs_le_sum _ fun u _ =>
    exists_abs_le_sum _ fun v _ => exists_abs_le_mul
      ⟨r, fun _ => abs_spin_mul_le ξ hbound _ _ u v⟩ ⟨_, fun _ ↦ le_rfl⟩)

end Features

/-- The cavity energy is jointly measurable in the Gaussian environment and the configuration. -/
theorem measurable_skVectorCavityEnergy_joint {Ω : Type*} [MeasurableSpace Ω]
    (ξ : α → D → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u)) (N : ℕ) (β : ℝ) (ρ q : D → D → ℝ)
    {g : FinPairs N → Ω → ℝ} {g' : Fin N → Ω → ℝ} {Y : D → Ω → ℝ}
    (hgm : ∀ p, Measurable (g p)) (hg'm : ∀ i, Measurable (g' i)) (hYm : ∀ u, Measurable (Y u))
    (t : ℝ) :
    Measurable fun x : Ω × (Fin (N + 1) → α) =>
      skVectorCavityEnergy ξ N β ρ q (fun p => g p x.1) (fun i => g' i x.1)
        (fun u => Y u x.1) t x.2 := by
  have hZm : ∀ k, Measurable fun ω => Sum.elim (Sum.elim (fun p => g p ω) fun i => g' i ω)
      (fun u => Y u ω) k := by
    rintro ((p | i) | u)
    · exact hgm p
    · exact hg'm i
    · exact hYm u
  simp_rw [skVectorCavityEnergy_eq_features]
  refine (Finset.measurable_sum _ fun k _ => ?_).add
    (measurable_const.mul ((measurable_skVectorCavityCompensation hξ N β ρ q).comp
      measurable_snd))
  exact (measurable_const.mul ((hZm k).comp measurable_fst)).mul
    ((measurable_skVectorCavityFeature hξ N β k).comp measurable_snd)

/-- The Gibbs measure of the cavity Hamiltonian is a probability measure for every value of the
Gaussian environment. -/
theorem isProbabilityMeasure_tilted_skVectorCavityEnergy (μ : Measure α) [IsProbabilityMeasure μ]
    (ξ : α → D → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u)) {r : ℝ}
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ r) (N : ℕ) (β : ℝ) (ρ q : D → D → ℝ)
    (g : FinPairs N → ℝ) (g' : Fin N → ℝ) (Y : D → ℝ) (t : ℝ) :
    IsProbabilityMeasure ((Measure.pi fun _ : Fin (N + 1) => μ).tilted
      (skVectorCavityEnergy ξ N β ρ q g g' Y t)) := by
  have he := skVectorCavityEnergy_eq_features ξ N β ρ q g g' Y t
  obtain ⟨B, hB⟩ : ∃ B, ∀ a, |skVectorCavityEnergy ξ N β ρ q g g' Y t a| ≤ B := by
    simp only [he]
    exact exists_abs_le_add (exists_abs_le_sum _ fun k _ => exists_abs_le_mul
      ⟨_, fun _ ↦ le_rfl⟩ (exists_abs_skVectorCavityFeature_le hbound N β k))
      (exists_abs_le_mul ⟨_, fun _ ↦ le_rfl⟩
        (exists_abs_skVectorCavityCompensation_le hbound N β ρ q))
  refine isProbabilityMeasure_tilted_of_ae_le ?_ (ae_of_all _ fun a => (le_abs_self _).trans (hB a))
  rw [funext he]
  exact ((Finset.measurable_sum _ fun k _ => measurable_const.mul
    (measurable_skVectorCavityFeature hξ N β k)).add
      (measurable_const.mul (measurable_skVectorCavityCompensation hξ N β ρ q))).aemeasurable

/-- A bounded measurable function of the replicas has an integrable Gibbs average in the random
environment of the cavity path. -/
theorem integrable_integral_skVectorCavityAverage {Ω R : Type*} [MeasurableSpace Ω] [Fintype R]
    (μ : Measure α) [IsProbabilityMeasure μ] (ξ : α → D → ℝ)
    (hξ : ∀ u, Measurable (fun a => ξ a u)) (N : ℕ) (β : ℝ) (ρ q : D → D → ℝ)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : FinPairs N → Ω → ℝ} {g' : Fin N → Ω → ℝ} {Y : D → Ω → ℝ}
    (hgm : ∀ p, Measurable (g p)) (hg'm : ∀ i, Measurable (g' i)) (hYm : ∀ u, Measurable (Y u))
    (t : ℝ) (G : (Option (Option R) → Fin (N + 1) → α) → ℝ) (hG : Measurable G)
    (hGb : ∃ B, ∀ σ, |G σ| ≤ B) :
    Integrable (fun ω => ∫ σ, G σ ∂(Measure.pi fun _ : Option (Option R) =>
      (Measure.pi fun _ : Fin (N + 1) => μ).tilted (skVectorCavityEnergy ξ N β ρ q
        (fun p => g p ω) (fun i => g' i ω) (fun u => Y u ω) t))) P := by
  obtain ⟨B, hB⟩ := hGb
  exact integrable_integral_pi_tilted (μ := Measure.pi fun _ : Fin (N + 1) => μ)
    (measurable_skVectorCavityEnergy_joint ξ hξ N β ρ q hgm hg'm hYm t)
    (hG.comp measurable_snd) (fun _ => hB)

/-- The expectations of Eq. (1.376), summed over the component indices, are the expectation of `f`
times the pair kernel. -/
theorem skVectorCavityAverage_mul_kernel_eq {Ω R : Type*} [MeasurableSpace Ω] [Fintype R]
    (μ : Measure α) [IsProbabilityMeasure μ] (ξ : α → D → ℝ)
    (hξ : ∀ u, Measurable (fun a => ξ a u)) {r : ℝ} (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ r) (N : ℕ)
    (β : ℝ) (ρ q : D → D → ℝ) (F : (R → Fin (N + 1) → α) → ℝ) (hF : Measurable F) {M : ℝ}
    (hFb : ∀ σ, |F σ| ≤ M) {P : Measure Ω} [IsProbabilityMeasure P]
    {g : FinPairs N → Ω → ℝ} {g' : Fin N → Ω → ℝ} {Y : D → Ω → ℝ}
    (hgm : ∀ p, Measurable (g p)) (hg'm : ∀ i, Measurable (g' i)) (hYm : ∀ u, Measurable (Y u))
    (t : ℝ) (x y : Option (Option R)) (Q : D → D → ℝ) :
    skVectorCavityAverage μ ξ N β ρ q P g g' Y t (fun σ =>
        F (fun c => σ (some (some c))) * skVectorCavityKernel ξ N β Q (σ x) (σ y)) =
      β ^ 2 / 2 * ∑ u, ∑ v, skVectorCavityAverage μ ξ N β ρ q P g g' Y t (fun σ =>
        F (fun c => σ (some (some c))) * ξ (σ x (Fin.last N)) u * ξ (σ y (Fin.last N)) v *
          (skVectorCavityOverlap ξ N (σ x) (σ y) u v - Q u v)) := by
  have hR (u v : D) : Measurable fun σ : Option (Option R) → Fin (N + 1) → α =>
      skVectorCavityOverlap ξ N (σ x) (σ y) u v :=
    (measurable_skVectorCavityOverlap hξ N u v).comp
      (f := fun σ : Option (Option R) → Fin (N + 1) → α => (σ x, σ y))
      ((measurable_pi_apply x).prodMk (measurable_pi_apply y))
  have hprob := fun ω => isProbabilityMeasure_tilted_skVectorCavityEnergy μ ξ hξ hbound N β ρ q
    (fun p => g p ω) (fun i => g' i ω) (fun u => Y u ω) t
  have hm (u v : D) : Measurable fun σ : Option (Option R) → Fin (N + 1) → α =>
      F (fun c => σ (some (some c))) * ξ (σ x (Fin.last N)) u * ξ (σ y (Fin.last N)) v *
        (skVectorCavityOverlap ξ N (σ x) (σ y) u v - Q u v) :=
    (((hF.comp (by fun_prop)).mul ((hξ u).comp (by fun_prop))).mul ((hξ v).comp (by fun_prop))).mul
      ((hR u v).sub_const (Q u v))
  have hb (u v : D) : ∃ B, ∀ σ : Option (Option R) → Fin (N + 1) → α,
      |F (fun c => σ (some (some c))) * ξ (σ x (Fin.last N)) u * ξ (σ y (Fin.last N)) v *
        (skVectorCavityOverlap ξ N (σ x) (σ y) u v - Q u v)| ≤ B :=
    exists_abs_le_mul (exists_abs_le_mul (exists_abs_le_mul ⟨M, fun σ => hFb _⟩
      ⟨_, fun σ => abs_spin_le ξ hbound _ u⟩) ⟨_, fun σ => abs_spin_le ξ hbound _ v⟩)
      (exists_abs_le_sub ⟨r, fun σ => abs_skVectorCavityOverlap_le hbound N _ _ u v⟩
        ⟨_, fun _ ↦ le_rfl⟩)
  simp only [skVectorCavityAverage_def]
  rw [← integral_integral_sum_sum_of_bound P _ _ hm hb fun u v =>
    integrable_integral_skVectorCavityAverage μ ξ hξ N β ρ q hgm hg'm hYm t _ (hm u v) (hb u v),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [skVectorCavityKernel_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

/-- **Proposition 1.12.4 in terms of the pair kernel.** The derivative of the cavity path is
`2 𝔼 replicaPairAverage F K + 𝔼 replicaDiff F K₁`, where `K` is the pair kernel for the matrix `q`
and `K₁(x)` is the pair kernel for the matrix `ρ` at `(x, x)`. -/
theorem hasDerivAt_skVectorCavityAverage_kernel {Ω R : Type*} [MeasurableSpace Ω] [Fintype R]
    [LinearOrder R]
    (μ : Measure α) [IsProbabilityMeasure μ] (ξ : α → D → ℝ)
    (hξ : ∀ u, Measurable (fun a => ξ a u)) {r : ℝ}
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ r) (N : ℕ) (β : ℝ) (ρ q : D → D → ℝ)
    (hq : ∀ u v, q u v = q v u)
    (F : (R → Fin (N + 1) → α) → ℝ) (hF : Measurable F) {M : ℝ}
    (hFb : ∀ σ, |F σ| ≤ M)
    {P : Measure Ω}
    {g : FinPairs N → Ω → ℝ} {g' : Fin N → Ω → ℝ} {Y : D → Ω → ℝ}
    (hn : SKVectorCavityGaussianData P N β q g g' Y)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun s => ∫ ω, ∫ σ : R → Fin (N + 1) → α, F σ ∂(Measure.pi fun _ : R =>
        (Measure.pi fun _ : Fin (N + 1) => μ).tilted (skVectorCavityEnergy ξ N β ρ q
          (fun p => g p ω) (fun i => g' i ω) (fun u => Y u ω) s)) ∂P)
      (2 * ∫ ω, replicaPairAverage ((Measure.pi fun _ : Fin (N + 1) => μ).tilted
          (skVectorCavityEnergy ξ N β ρ q (fun p => g p ω) (fun i => g' i ω) (fun u => Y u ω) t))
          F (skVectorCavityKernel ξ N β q) ∂P +
        ∫ ω, replicaDiff ((Measure.pi fun _ : Fin (N + 1) => μ).tilted
          (skVectorCavityEnergy ξ N β ρ q (fun p => g p ω) (fun i => g' i ω) (fun u => Y u ω) t))
          F (fun x => skVectorCavityKernel ξ N β ρ x x) ∂P) t := by
  refine hasDerivAt_integral_gibbs_replica_kernel_path (μ := Measure.pi fun _ : Fin (N + 1) => μ)
    (X := skVectorCavityFeature ξ N β) (Xs := fun _ : Unit => skVectorCavityCompensation ξ N β ρ q)
    (measurable_skVectorCavityFeature hξ N β)
    (fun _ => measurable_skVectorCavityCompensation hξ N β ρ q)
    (exists_abs_skVectorCavityFeature_le hbound N β)
    (fun _ => exists_abs_skVectorCavityCompensation_le hbound N β ρ q) hF hFb hn.hasGaussianLaw
    (Sum.rec (Sum.rec hn.measurable_old_coupling hn.measurable_new_coupling) hn.measurable_field)
    (Sum.rec (Sum.rec hn.integral_old_coupling hn.integral_new_coupling) hn.integral_field)
    (s := Sum.elim (Sum.elim (fun _ _ => 1) fun _ r => √r) fun _ r => √(1 - r))
    (s' := Sum.elim (Sum.elim (fun _ _ => 0) fun _ r => 1 / (2 * √r))
      fun _ r => -(1 / (2 * √(1 - r))))
    (c := fun _ r => 1 - r) (c' := fun _ _ => -1) ?_ ?_
    (fun _ => Filter.Eventually.of_forall fun r => (hasDerivAt_id r).const_sub 1)
    (fun _ => continuousAt_const) (fun r ω a => ?_) (fun x y => ?_)
    (skVectorCavityKernel_comm ξ N β q hq) fun x => ?_
  · rintro ((p | i) | u)
    exacts [.of_forall fun r => hasDerivAt_const r 1,
      (Real.hasDerivAt_sqrt_and_sqrt_one_sub ht0 ht1).1.1,
      (Real.hasDerivAt_sqrt_and_sqrt_one_sub ht0 ht1).2.1]
  · rintro ((p | i) | u)
    exacts [continuousAt_const, (Real.hasDerivAt_sqrt_and_sqrt_one_sub ht0 ht1).1.2,
      (Real.hasDerivAt_sqrt_and_sqrt_one_sub ht0 ht1).2.2]
  · rw [skVectorCavityEnergy_eq_features]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton]
  · rw [← hn.sum_covariance_mul_feature_mul_feature ξ ht0 ht1 x y]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
      rcases k with (_ | _) | _ <;> rcases l with (_ | _) | _ <;> rfl
  · rw [skVectorCavityKernel_def ξ N β ρ, ← skVectorCavityKernel_diag_sub ξ N β ρ q]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    ring

/-- **Proposition 1.12.4** (the derivative of the cavity path, Eq. (1.376)).  `F` is a bounded
measurable function of `n = |R|` configurations; the replicas `n+1` and `n+2` of the book are
`some none` and `none`.  The Gaussian couplings `g`, `g'` and the field `Y` are jointly Gaussian
with `E g g' = δ`, `E Y Y = β² q` and `Y` independent of the couplings; no boundedness of the
Gaussian parameters is assumed. -/
theorem hasDerivAt_skVectorCavityAverage {Ω R : Type*} [MeasurableSpace Ω] [Fintype R]
    [DecidableEq R]
    (μ : Measure α) [IsProbabilityMeasure μ] (ξ : α → D → ℝ)
    (hξ : ∀ u, Measurable (fun a => ξ a u)) {r : ℝ}
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ r) (N : ℕ) (β : ℝ) (ρ q : D → D → ℝ)
    (hq : ∀ u v, q u v = q v u)
    (F : (R → Fin (N + 1) → α) → ℝ) (hF : Measurable F) {M : ℝ}
    (hFb : ∀ σ, |F σ| ≤ M)
    {P : Measure Ω}
    {g : FinPairs N → Ω → ℝ} {g' : Fin N → Ω → ℝ} {Y : D → Ω → ℝ}
    (hn : SKVectorCavityGaussianData P N β q g g' Y)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun s => ∫ ω, ∫ σ : R → Fin (N + 1) → α, F σ ∂(Measure.pi fun _ : R =>
        (Measure.pi fun _ : Fin (N + 1) => μ).tilted (skVectorCavityEnergy ξ N β ρ q
          (fun p => g p ω) (fun i => g' i ω) (fun u => Y u ω) s)) ∂P)
      (β ^ 2 / 2 * ∑ a : R, ∑ b : R, ∑ u, ∑ v,
          skVectorCavityAverage μ ξ N β ρ q P g g' Y t (fun σ =>
            F (fun c => σ (some (some c))) * ξ (σ (some (some a)) (Fin.last N)) u *
              ξ (σ (some (some b)) (Fin.last N)) v *
              (skVectorCavityOverlap ξ N (σ (some (some a))) (σ (some (some b))) u v -
                if a = b then ρ u v else q u v)) -
        Fintype.card R * β ^ 2 * ∑ a : R, ∑ u, ∑ v,
          skVectorCavityAverage μ ξ N β ρ q P g g' Y t (fun σ =>
            F (fun c => σ (some (some c))) * ξ (σ (some (some a)) (Fin.last N)) u *
              ξ (σ (some none) (Fin.last N)) v *
              (skVectorCavityOverlap ξ N (σ (some (some a))) (σ (some none)) u v - q u v)) -
        Fintype.card R * (β ^ 2 / 2) * ∑ u, ∑ v,
          skVectorCavityAverage μ ξ N β ρ q P g g' Y t (fun σ =>
            F (fun c => σ (some (some c))) * ξ (σ (some none) (Fin.last N)) u *
              ξ (σ (some none) (Fin.last N)) v *
              (skVectorCavityOverlap ξ N (σ (some none)) (σ (some none)) u v - ρ u v)) +
        Fintype.card R * (Fintype.card R + 1) / 2 * β ^ 2 * ∑ u, ∑ v,
          skVectorCavityAverage μ ξ N β ρ q P g g' Y t (fun σ =>
            F (fun c => σ (some (some c))) * ξ (σ (some none) (Fin.last N)) u *
              ξ (σ none (Fin.last N)) v *
              (skVectorCavityOverlap ξ N (σ (some none)) (σ none) u v - q u v))) t := by
  have := hn.hasGaussianLaw.isProbabilityMeasure
  obtain ⟨_⟩ : Nonempty (LinearOrder R) :=
    ⟨LinearOrder.lift' (Fintype.equivFin R) (Fintype.equivFin R).injective⟩
  have hK := measurable_skVectorCavityKernel hξ N β
  obtain ⟨A, hA⟩ := exists_abs_skVectorCavityKernel_le hbound N β q
  obtain ⟨A₁, hA₁⟩ := exists_abs_skVectorCavityKernel_le hbound N β ρ
  have key := skVectorCavityAverage_mul_kernel_eq (P := P) μ ξ hξ hbound N β ρ q F hF hFb
    hn.measurable_old_coupling hn.measurable_new_coupling hn.measurable_field t
  refine (hasDerivAt_skVectorCavityAverage_kernel μ ξ hξ hbound N β ρ q hq F hF hFb hn ht0
    ht1).congr_deriv ?_
  refine (two_mul_integral_replicaPairAverage_add_eq_sum (E := fun ω => skVectorCavityEnergy ξ N β ρ
      q (fun p => g p ω) (fun i => g' i ω) (fun u => Y u ω) t)
    (measurable_skVectorCavityEnergy_joint ξ hξ N β ρ q hn.measurable_old_coupling
      hn.measurable_new_coupling hn.measurable_field t)
    (fun ω => isProbabilityMeasure_tilted_skVectorCavityEnergy μ ξ hξ hbound N β ρ q _ _ _ t)
    hF hFb (hK q) hA (skVectorCavityKernel_comm ξ N β q hq)
    (H₁ := fun x => skVectorCavityKernel ξ N β ρ x x)
    ((hK ρ).comp (f := fun x => (x, x)) (by fun_prop)) (fun x => hA₁ x x)
    (T := fun x y => skVectorCavityAverage μ ξ N β ρ q P g g' Y t fun σ =>
      F (fun c => σ (some (some c))) * skVectorCavityKernel ξ N β q (σ x) (σ y))
    (T₁ := fun x => skVectorCavityAverage μ ξ N β ρ q P g g' Y t fun σ =>
      F (fun c => σ (some (some c))) * skVectorCavityKernel ξ N β ρ (σ x) (σ x))
    (fun _ _ => rfl) fun _ => rfl).trans ?_
  refine congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ ?_) ?_) ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : a = b
    · subst h; simp only [ite_true, key]
    · simp only [h, ite_false, key]
  all_goals simp only [key, ← Finset.mul_sum]; ring

end SpinGlasses

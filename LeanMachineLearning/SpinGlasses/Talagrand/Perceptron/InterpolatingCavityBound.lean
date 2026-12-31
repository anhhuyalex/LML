/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.OverlapConcentration
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ConstraintCavityCovariance
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathCavityBound
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.CavityRotation
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.TiltedSteinRatio
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ConstraintCavityComparison

/-!
# Cavity-in-`M` bound for the `s`-interpolating constraint field (Talagrand Section 2.4)

Generalizes Proposition 2.3.5 (Eq. (2.62), used in both Eq. (2.80) and Lemma 2.4.3, Eq. (2.86))
from `s = 1` (`ConstraintCavityComparison.lean`) to the `s`-interpolating constraint field
`S_{M, t, s} = √s * S_{M, t} + √(1 - s) * (√q * z_M + √(1 - q) * ξ_M)` for arbitrary
`s, t, q ∈ [0, 1]` and an arbitrary old-state base measure `(Ω₀, P₀, μ_base, E₀)`.

The field has the variance one, and the covariance of two replicas differs from `q` by
`s * (q - R^t)` (`interp_cavity_field_dotProducts`), which is at most `|R - q| + 1 / (N + 1)` in
absolute value, since `0 ≤ s ≤ 1`. Both results are the general form of Proposition 2.3.5
(`exists_abs_integral_deriv_mul_deriv_sub_rhat_mul_le` and its version `…_holder`) for this field.

## Main declarations

* `SpinGlasses.interp_cavity_field_dotProducts`: the unit variance of the `s`-interpolating field
  and the difference `s * (q - cavityCoef N t σ ⬝ᵥ cavityCoef N t τ)` of its covariance from `q`.
* `SpinGlasses.abs_integral_interp_deriv_mul_sub_rhat_le_first_moment`: `(1, ∞)` endpoint of
  Proposition 2.3.5 for an arbitrary old-state base system with an `s`-interpolating new constraint.
* `SpinGlasses.abs_integral_interp_deriv_mul_sub_rhat_le_holder`: general interior Hölder
  conjugate-exponent (`p₁.HolderConjugate p₂`) case of Proposition 2.3.5 for an arbitrary
  old-state base system with an `s`-interpolating new constraint (used in Theorems 2.5.1 and 2.5.2).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology

namespace SpinGlasses

universe uR uΩ uα

/-- The coefficients of the Gaussian vector shared by the replicas in the `s`-interpolating
constraint field, for the spin configuration `σ`. -/
local notation "Xₛ[" N ", " s ", " t ", " q "]" => fun σ : PerceptronSpin N =>
  Sum.elim (Real.sqrt s • cavityCoef N t σ) (fun _ : Unit => Real.sqrt (1 - s) * Real.sqrt q)

/-- The coefficients of the Gaussian vector of one replica in the `s`-interpolating constraint
field. -/
local notation "bₛ[" N ", " s ", " t ", " q "]" =>
  ![Real.sqrt s * Real.sqrt ((1 - t) / (N + 1)), Real.sqrt (1 - s) * Real.sqrt (1 - q)]

/-- The standard Gaussian law on `K → ℝ`. -/
local notation "γ[" K "]" => Measure.pi fun _ : K => gaussianReal 0 1

namespace InterpolatingNotation

/-- The `s`-interpolating constraint field, for the shared Gaussian vector `w`, the spins `σ` and
the Gaussian vector `ξ` of the replica. -/
scoped notation "Sₛ[" N ", " s ", " t ", " q "](" w ", " σ ", " ξ ")" =>
  Sum.elim (Real.sqrt s • cavityCoef N t σ) (fun _ : Unit => Real.sqrt (1 - s) * Real.sqrt q) ⬝ᵥ w +
    ![Real.sqrt s * Real.sqrt ((1 - t) / (N + 1)), Real.sqrt (1 - s) * Real.sqrt (1 - q)] ⬝ᵥ ξ

/-- The Gibbs measure after the new constraint with the potential `u` is added to the old Gibbs
measure `μ`. The map `π` gives the spins of an old state. -/
scoped notation "νₛ[" N ", " s ", " t ", " q ", " u ", " μ ", " π "](" w ")" =>
  Measure.tilted (Measure.prod μ (Measure.pi fun _ : Fin 2 => gaussianReal 0 1))
    fun y => u Sₛ[N, s, t, q](w, π (Prod.fst y), Prod.snd y)

end InterpolatingNotation

open scoped InterpolatingNotation

/-- **Covariances of the `s`-interpolating constraint field (`s, t, q ∈ [0, 1]`).** The field has
the variance one, and the covariance `√s √s R^t + (1 - s) q` of two replicas differs from `q` by
`s (q - R^t)`. -/
theorem interp_cavity_field_dotProducts {N : ℕ} {s t q : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) :
    (∀ σ, Xₛ[N, s, t, q] σ ⬝ᵥ Xₛ[N, s, t, q] σ + bₛ[N, s, t, q] ⬝ᵥ bₛ[N, s, t, q] = 1) ∧
      ∀ σ τ, q - Xₛ[N, s, t, q] σ ⬝ᵥ Xₛ[N, s, t, q] τ =
        s * (q - cavityCoef N t σ ⬝ᵥ cavityCoef N t τ) := by
  have hs1 : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.1
  have hs2 : Real.sqrt (1 - s) * Real.sqrt (1 - s) = 1 - s := Real.mul_self_sqrt (sub_nonneg.2 hs.2)
  have hq1 : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq.1
  have hq2 : Real.sqrt (1 - q) * Real.sqrt (1 - q) = 1 - q := Real.mul_self_sqrt (sub_nonneg.2 hq.2)
  have hX (σ τ : PerceptronSpin N) : Xₛ[N, s, t, q] σ ⬝ᵥ Xₛ[N, s, t, q] τ =
      s * (cavityCoef N t σ ⬝ᵥ cavityCoef N t τ) + (1 - s) * q := by
    simp only [sumElim_dotProduct_sumElim, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton]
    linear_combination (∑ i, cavityCoef N t σ i * cavityCoef N t τ i) * hs1 + q * hs2 +
      Real.sqrt (1 - s) ^ 2 * hq1
  refine ⟨fun σ => ?_, fun σ τ => by rw [hX]; ring⟩
  have hunit := cavityCoef_dotProduct_self_add ht σ
  rw [hX]
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hunit ⊢
  linear_combination s * hunit + Real.sqrt ((1 - t) / (N + 1)) ^ 2 * hs1 + (1 - q) * hs2 +
    Real.sqrt (1 - s) ^ 2 * hq2

private theorem measurable_comp_interp_field {N : ℕ} {α : Type*} [MeasurableSpace α]
    {π : α → PerceptronSpin N} (hπ : Measurable π) {u : ℝ → ℝ} (hu : Measurable u) (s t q : ℝ) :
    Measurable fun p : ((Fin N ⊕ Unit) ⊕ Unit → ℝ) × (α × (Fin 2 → ℝ)) =>
      u (Xₛ[N, s, t, q] (π p.2.1) ⬝ᵥ p.1 + bₛ[N, s, t, q] ⬝ᵥ p.2.2) :=
  hu.comp (measurable_dotProduct_label_add_dotProduct_label hπ Xₛ[N, s, t, q]
    fun _ => bₛ[N, s, t, q])

private theorem measurable_overlap_sub_comp {N : ℕ} {α : Type*} [MeasurableSpace α]
    {π : α → PerceptronSpin N} (hπ : Measurable π) (q : ℝ) :
    Measurable fun p : α × α => |R₁₂[N](π p.1, π p.2) - q| := by
  have h := (measurable_of_finite fun p : PerceptronSpin N × PerceptronSpin N =>
    |R₁₂[N](p.1, p.2) - q|).comp
    (by fun_prop : Measurable fun p : α × α => (π p.1, π p.2))
  exact h

private theorem abs_sub_interp_dotProduct_le {N : ℕ} {s t q : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (σ τ : PerceptronSpin N) : |q - Xₛ[N, s, t, q] σ ⬝ᵥ Xₛ[N, s, t, q] τ| ≤
      |R₁₂[N](σ, τ) - q| + 1 / (N + 1) := by
  rw [(interp_cavity_field_dotProducts hs ht hq).2, abs_mul, abs_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans
    (abs_sub_cavityCoef_dotProduct_le ht q σ τ)

/-- **Proposition 2.3.5 for the `s`-interpolating constraint field, `(1, ∞)` endpoint.** -/
theorem abs_integral_interp_deriv_mul_sub_rhat_le_first_moment
    (R : Type uR) [Fintype R] (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (N : ℕ) {Ω₀ : Type uΩ} {α : Type uα}
        [MeasurableSpace Ω₀] [MeasurableSpace α]
        (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
        (μ_base : Measure α) [IsFiniteMeasure μ_base] [NeZero μ_base]
        {E₀ : Ω₀ → α → ℝ}, (Measurable fun p : Ω₀ × α => E₀ p.1 p.2) →
        (∀ ω, Integrable (fun a => Real.exp (E₀ ω a)) μ_base) →
        ∀ (π : α → PerceptronSpin N), Measurable π →
        ∀ {r₁ r₂ : R}, r₁ ≠ r₂ →
        ∀ {s t q : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → q ∈ Icc (0 : ℝ) 1 →
        ∀ {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        ∀ {f : Ω₀ → (R → α) → ℝ}, (Measurable fun p : Ω₀ × (R → α) => f p.1 p.2) →
        ∀ {M_f : ℝ}, (∀ ω a, |f ω a| ≤ M_f) →
        |(∫ p, ∫ a : R → α × (Fin 2 → ℝ), f p.1 (fun r => (a r).1) *
              (deriv u Sₛ[N, s, t, q](p.2, π (a r₁).1, (a r₁).2) *
                deriv u Sₛ[N, s, t, q](p.2, π (a r₂).1, (a r₂).2))
              ∂(Measure.pi fun _ : R => νₛ[N, s, t, q, u, μ_base.tilted (E₀ p.1), π](p.2))
              ∂(P₀.prod γ[(Fin N ⊕ Unit) ⊕ Unit])) -
            perceptronRhat u q * ∫ p, ∫ a : R → α × (Fin 2 → ℝ), f p.1 (fun r => (a r).1)
              ∂(Measure.pi fun _ : R => νₛ[N, s, t, q, u, μ_base.tilted (E₀ p.1), π](p.2))
              ∂(P₀.prod γ[(Fin N ⊕ Unit) ⊕ Unit])| ≤
          K * ((2 + 1 / (N + 1)) * ∫ p, ∫ a : R → α × (Fin 2 → ℝ), |f p.1 (fun r => (a r).1)|
              ∂(Measure.pi fun _ : R => νₛ[N, s, t, q, u, μ_base.tilted (E₀ p.1), π](p.2))
              ∂(P₀.prod γ[(Fin N ⊕ Unit) ⊕ Unit])) := by
  obtain ⟨C, hC, key⟩ := exists_abs_integral_deriv_mul_deriv_sub_rhat_mul_le R D
  refine ⟨C, hC, ?_⟩
  intro N Ω₀ α _ _ P₀ _ μ_base _ _ E₀ hE₀ hE₀i π hπ r₁ r₂ hr s t q hs ht hq u hd hb f hf M_f hfb
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  obtain ⟨hfi, hfi₁⟩ := integrable_pi_tilted_and_integrable_integral_abs_of_ae_abs_le (P := P₀)
    (μ := μ_base) hE₀ hf (ae_of_all _ fun ω => ae_of_all _ (hfb ω))
  refine (key P₀ μ_base hE₀ hE₀i hπ Xₛ[N, s, t, q] bₛ[N, s, t, q] hq
    (interp_cavity_field_dotProducts hs ht hq).1 hd hb hf hfi hfi₁ (m := _ * 2)
    (d := fun σ τ => |R₁₂[N](σ, τ) - q|)
    (fun _ _ => abs_nonneg _) (abs_sub_interp_dotProduct_le hs ht hq) hr fun i j hij =>
      integral_integral_pi_tilted_prod_abs_mul_le_first_moment P₀ γ[(Fin N ⊕ Unit) ⊕ Unit]
        μ_base γ[Fin 2] (E := E₀) hE₀ hE₀i hf hfi hfi₁
        ((Option.some_injective _).comp (Option.some_injective _)) hij
        (V := fun w x => u (Xₛ[N, s, t, q] (π x.1) ⬝ᵥ w + bₛ[N, s, t, q] ⬝ᵥ x.2))
        (measurable_comp_interp_field hπ hu.measurable s t q) (fun _ _ => hu.abs_le _)
        (d := fun a b => |R₁₂[N](π a, π b) - q|)
        (measurable_overlap_sub_comp hπ q) (fun _ _ => abs_nonneg _)
        fun _ _ => abs_perceptron_overlap_sub_le_two hq _ _).trans_eq ?_
  rw [add_mul, mul_comm 2]

/-- **Proposition 2.3.5 (Eq. (2.62)) for the `s`-interpolating constraint field, general interior
Hölder exponents (`p₁.HolderConjugate p₂`).**
The constant `K` depends only on `|R|` and `D` (chosen before `N, P₀, μ_base, E₀, π, s, t, q, u,
f, p₁, p₂`). -/
theorem abs_integral_interp_deriv_mul_sub_rhat_le_holder
    (R : Type uR) [Fintype R] (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (N : ℕ) {Ω₀ : Type uΩ} {α : Type uα}
        [MeasurableSpace Ω₀] [MeasurableSpace α]
        (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
        (μ_base : Measure α) [IsFiniteMeasure μ_base] [NeZero μ_base]
        {E₀ : Ω₀ → α → ℝ}, (Measurable fun p : Ω₀ × α => E₀ p.1 p.2) →
        (∀ ω, Integrable (fun a => Real.exp (E₀ ω a)) μ_base) →
        ∀ (π : α → PerceptronSpin N), Measurable π →
        ∀ {r₁ r₂ : R}, r₁ ≠ r₂ →
        ∀ {s t q : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → q ∈ Icc (0 : ℝ) 1 →
        ∀ {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        ∀ {f : Ω₀ → (R → α) → ℝ}, (Measurable fun p : Ω₀ × (R → α) => f p.1 p.2) →
        ∀ {M_f : ℝ}, (∀ ω a, |f ω a| ≤ M_f) →
        ∀ {p₁ p₂ : ℝ}, p₁.HolderConjugate p₂ →
        |(∫ p, ∫ a : R → α × (Fin 2 → ℝ), f p.1 (fun r => (a r).1) *
              (deriv u Sₛ[N, s, t, q](p.2, π (a r₁).1, (a r₁).2) *
                deriv u Sₛ[N, s, t, q](p.2, π (a r₂).1, (a r₂).2))
              ∂(Measure.pi fun _ : R => νₛ[N, s, t, q, u, μ_base.tilted (E₀ p.1), π](p.2))
              ∂(P₀.prod γ[(Fin N ⊕ Unit) ⊕ Unit])) -
            perceptronRhat u q * ∫ p, ∫ a : R → α × (Fin 2 → ℝ), f p.1 (fun r => (a r).1)
              ∂(Measure.pi fun _ : R => νₛ[N, s, t, q, u, μ_base.tilted (E₀ p.1), π](p.2))
              ∂(P₀.prod γ[(Fin N ⊕ Unit) ⊕ Unit])| ≤
          K * ((∫ p, ∫ a : R → α × (Fin 2 → ℝ), |f p.1 (fun r => (a r).1)| ^ p₁
                ∂(Measure.pi fun _ : R => νₛ[N, s, t, q, u, μ_base.tilted (E₀ p.1), π](p.2))
                ∂(P₀.prod γ[(Fin N ⊕ Unit) ⊕ Unit])) ^ (1 / p₁) *
              (∫ p, ∫ a : Fin 2 → α × (Fin 2 → ℝ),
                |R₁₂[N](π (a 0).1, π (a 1).1) - q| ^ p₂
                ∂(Measure.pi fun _ : Fin 2 => νₛ[N, s, t, q, u, μ_base.tilted (E₀ p.1), π](p.2))
                ∂(P₀.prod γ[(Fin N ⊕ Unit) ⊕ Unit])) ^ (1 / p₂) +
            1 / (N + 1) * ∫ p, ∫ a : R → α × (Fin 2 → ℝ), |f p.1 (fun r => (a r).1)|
                ∂(Measure.pi fun _ : R => νₛ[N, s, t, q, u, μ_base.tilted (E₀ p.1), π](p.2))
                ∂(P₀.prod γ[(Fin N ⊕ Unit) ⊕ Unit])) := by
  obtain ⟨C, hC, key⟩ := exists_abs_integral_deriv_mul_deriv_sub_rhat_mul_le_holder R D
  refine ⟨C, hC, ?_⟩
  intro N Ω₀ α _ _ P₀ _ μ_base _ _ E₀ hE₀ hE₀i π hπ r₁ r₂ hr s t q hs ht hq u hd hb f hf M_f hfb
    p₁ p₂ hp
  exact key P₀ μ_base hE₀ hE₀i hπ Xₛ[N, s, t, q] bₛ[N, s, t, q] hq
    (interp_cavity_field_dotProducts hs ht hq).1 hd hb hf hfb
    (d := fun σ τ => |R₁₂[N](σ, τ) - q|)
    (fun _ _ => abs_nonneg _) (abs_sub_interp_dotProduct_le hs ht hq) hr hp

end SpinGlasses

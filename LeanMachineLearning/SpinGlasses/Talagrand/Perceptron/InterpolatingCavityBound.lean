/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.OverlapConcentration

/-!
# Cavity-in-`M` bound for the `s`-interpolating constraint field (Talagrand Section 2.4)

Generalizes Proposition 2.3.5 (Eq. (2.62), used in both Eq. (2.80) and Lemma 2.4.3, Eq. (2.86))
from `s = 1` (`ConstraintCavityComparison.lean`) to the `s`-interpolating constraint field
`S_{M, t, s} = √s * S_{M, t} + √(1 - s) * (√q * z_M + √(1 - q) * ξ_M)` for arbitrary
`s, t, q ∈ [0, 1]` and an arbitrary old-state base measure `(Ω₀, P₀, μ_base, E₀)`.

The field has the variance one, and the covariance of two replicas differs from `q` by
`s * (q - R^t)` (`interp_cavity_field_dotProducts`), which is at most `|R - q| + 1 / (N + 1)` in
absolute value, since `0 ≤ s ≤ 1`. Both results are the general form of Proposition 2.3.5
(`exists_abs_integral_deriv_mul_deriv_sub_rhat_mul_le`) for this field.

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
    rw [sumElim_dotProduct_sumElim, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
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
    Measurable fun p : α × α => |((∑ i, (((π p.1).1 i : ℤ) : ℝ) * (((π p.2).1 i : ℤ) : ℝ)) +
      (((π p.1).2 : ℤ) : ℝ) * (((π p.2).2 : ℤ) : ℝ)) / (N + 1) - q| := by
  have h := (measurable_of_finite fun p : PerceptronSpin N × PerceptronSpin N =>
    |((∑ i, ((p.1.1 i : ℤ) : ℝ) * ((p.2.1 i : ℤ) : ℝ)) +
      ((p.1.2 : ℤ) : ℝ) * ((p.2.2 : ℤ) : ℝ)) / (N + 1) - q|).comp
    (by fun_prop : Measurable fun p : α × α => (π p.1, π p.2))
  exact h

private theorem abs_sub_interp_dotProduct_le {N : ℕ} {s t q : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (σ τ : PerceptronSpin N) : |q - Xₛ[N, s, t, q] σ ⬝ᵥ Xₛ[N, s, t, q] τ| ≤
      |((∑ i, ((σ.1 i : ℤ) : ℝ) * ((τ.1 i : ℤ) : ℝ)) +
        ((σ.2 : ℤ) : ℝ) * ((τ.2 : ℤ) : ℝ)) / (N + 1) - q| + 1 / (N + 1) := by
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
        let γ₁ := Measure.pi fun _ : ((Fin N ⊕ Unit) ⊕ Unit) => gaussianReal 0 1
        let γ₂ := Measure.pi fun _ : Fin 2 => gaussianReal 0 1
        let μ₀ (ω : Ω₀) := μ_base.tilted (E₀ ω)
        let X_fn (w₁ : ((Fin N ⊕ Unit) ⊕ Unit) → ℝ) (x : α × (Fin 2 → ℝ)) : ℝ :=
          Sum.elim (Real.sqrt s • cavityCoef N t (π x.1))
            (fun _ => Real.sqrt (1 - s) * Real.sqrt q) ⬝ᵥ w₁ +
          ![Real.sqrt s * Real.sqrt ((1 - t) / (N + 1)),
            Real.sqrt (1 - s) * Real.sqrt (1 - q)] ⬝ᵥ x.2
        let ν_new (p : Ω₀ × (((Fin N ⊕ Unit) ⊕ Unit) → ℝ)) :=
          ((μ₀ p.1).prod γ₂).tilted fun x => u (X_fn p.2 x)
        let average (g : Ω₀ × (((Fin N ⊕ Unit) ⊕ Unit) → ℝ) → (R → α × (Fin 2 → ℝ)) → ℝ) :=
          ∫ p, ∫ a, g p a ∂(Measure.pi fun _ : R => ν_new p) ∂(P₀.prod γ₁)
        let oldObservable (p : Ω₀ × (((Fin N ⊕ Unit) ⊕ Unit) → ℝ)) (a : R → α × (Fin 2 → ℝ)) :=
          f p.1 (fun r => (a r).1)
        let weighted := average fun p a =>
          oldObservable p a * (deriv u (X_fn p.2 (a r₁)) * deriv u (X_fn p.2 (a r₂)))
        let unweighted := average oldObservable
        let firstMoment := average fun p a => |oldObservable p a|
        |weighted - perceptronRhat u q * unweighted| ≤ K * ((2 + 1 / (N + 1)) * firstMoment) := by
  obtain ⟨C, hC, key⟩ := exists_abs_integral_deriv_mul_deriv_sub_rhat_mul_le R D
  refine ⟨C, hC, ?_⟩
  intro N Ω₀ α _ _ P₀ _ μ_base _ _ E₀ hE₀ hE₀i π hπ r₁ r₂ hr s t q hs ht hq u hd hb f hf M_f hfb
    γ₁ γ₂ μ₀ X_fn ν_new average oldObservable weighted unweighted I₁
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  obtain ⟨hfi, hfi₁⟩ := integrable_pi_tilted_and_integrable_integral_abs_of_ae_abs_le (P := P₀)
    (μ := μ_base) hE₀ hf (ae_of_all _ fun ω => ae_of_all _ (hfb ω))
  refine (key P₀ μ_base hE₀ hE₀i hπ Xₛ[N, s, t, q] bₛ[N, s, t, q] hq
    (interp_cavity_field_dotProducts hs ht hq).1 hd hb hf hfi hfi₁ (m := I₁ * 2)
    (d := fun σ τ => |((∑ i, ((σ.1 i : ℤ) : ℝ) * ((τ.1 i : ℤ) : ℝ)) +
      ((σ.2 : ℤ) : ℝ) * ((τ.2 : ℤ) : ℝ)) / (N + 1) - q|)
    (fun _ _ => abs_nonneg _) (abs_sub_interp_dotProduct_le hs ht hq) hr fun i j hij =>
      integral_integral_pi_tilted_prod_abs_mul_le_first_moment P₀ γ₁ μ_base γ₂ (E := E₀) hE₀
        hE₀i hf hfi hfi₁ ((Option.some_injective _).comp (Option.some_injective _)) hij
        (V := fun w x => u (Xₛ[N, s, t, q] (π x.1) ⬝ᵥ w + bₛ[N, s, t, q] ⬝ᵥ x.2))
        (measurable_comp_interp_field hπ hu.measurable s t q) (fun _ _ => hu.abs_le _)
        (d := fun a b => |((∑ i, (((π a).1 i : ℤ) : ℝ) * (((π b).1 i : ℤ) : ℝ)) +
          (((π a).2 : ℤ) : ℝ) * (((π b).2 : ℤ) : ℝ)) / (N + 1) - q|)
        (measurable_overlap_sub_comp hπ q) (fun _ _ => abs_nonneg _)
        fun _ _ => abs_perceptron_overlap_sub_le_two hq _ _).trans_eq ?_
  change C * (I₁ * 2 + 1 / (N + 1) * I₁) = C * ((2 + 1 / (N + 1)) * I₁)
  ring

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
        let γ₁ := Measure.pi fun _ : ((Fin N ⊕ Unit) ⊕ Unit) => gaussianReal 0 1
        let γ₂ := Measure.pi fun _ : Fin 2 => gaussianReal 0 1
        let μ₀ (ω : Ω₀) := μ_base.tilted (E₀ ω)
        let X_fn (w₁ : ((Fin N ⊕ Unit) ⊕ Unit) → ℝ) (x : α × (Fin 2 → ℝ)) : ℝ :=
          Sum.elim (Real.sqrt s • cavityCoef N t (π x.1))
            (fun _ => Real.sqrt (1 - s) * Real.sqrt q) ⬝ᵥ w₁ +
          ![Real.sqrt s * Real.sqrt ((1 - t) / (N + 1)),
            Real.sqrt (1 - s) * Real.sqrt (1 - q)] ⬝ᵥ x.2
        let ν_new (p : Ω₀ × (((Fin N ⊕ Unit) ⊕ Unit) → ℝ)) :=
          ((μ₀ p.1).prod γ₂).tilted fun x => u (X_fn p.2 x)
        let d_spin (σ τ : PerceptronSpin N) : ℝ :=
          |((∑ i, ((σ.1 i : ℤ) : ℝ) * ((τ.1 i : ℤ) : ℝ)) +
            ((σ.2 : ℤ) : ℝ) * ((τ.2 : ℤ) : ℝ)) / (N + 1) - q|
        let average (g : Ω₀ × (((Fin N ⊕ Unit) ⊕ Unit) → ℝ) → (R → α × (Fin 2 → ℝ)) → ℝ) :=
          ∫ p, ∫ a, g p a ∂(Measure.pi fun _ : R => ν_new p) ∂(P₀.prod γ₁)
        let oldObservable (p : Ω₀ × (((Fin N ⊕ Unit) ⊕ Unit) → ℝ)) (a : R → α × (Fin 2 → ℝ)) :=
          f p.1 (fun r => (a r).1)
        let weighted := average fun p a =>
          oldObservable p a * (deriv u (X_fn p.2 (a r₁)) * deriv u (X_fn p.2 (a r₂)))
        let unweighted := average oldObservable
        let firstMoment := average fun p a => |oldObservable p a|
        let observableMoment := average fun p a => |oldObservable p a| ^ p₁
        let overlapMoment : ℝ :=
          ∫ p, ∫ a : Fin 2 → α × (Fin 2 → ℝ),
            d_spin (π (a 0).1) (π (a 1).1) ^ p₂
            ∂(Measure.pi fun _ : Fin 2 => ν_new p) ∂(P₀.prod γ₁)
        |weighted - perceptronRhat u q * unweighted| ≤
          K * (observableMoment ^ (1 / p₁) * overlapMoment ^ (1 / p₂) +
            1 / (N + 1) * firstMoment) := by
  obtain ⟨C, hC, key⟩ := exists_abs_integral_deriv_mul_deriv_sub_rhat_mul_le R D
  refine ⟨C, hC, ?_⟩
  intro N Ω₀ α _ _ P₀ _ μ_base _ _ E₀ hE₀ hE₀i π hπ r₁ r₂ hr s t q hs ht hq u hd hb f hf M_f hfb
    p₁ p₂ hp γ₁ γ₂ μ₀ X_fn ν_new d_spin average oldObservable weighted unweighted I₁ A₀ B₀
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  obtain ⟨hfi, hfi₁⟩ := integrable_pi_tilted_and_integrable_integral_abs_of_ae_abs_le (P := P₀)
    (μ := μ_base) hE₀ hf (ae_of_all _ fun ω => ae_of_all _ (hfb ω))
  have habs (x : ℝ) : |(|x| ^ p₁)| = |x| ^ p₁ := abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)
  obtain ⟨hfp, hfp₁⟩ := integrable_pi_tilted_and_integrable_integral_abs_of_ae_abs_le (P := P₀)
    (μ := μ_base) (G := fun ω a => |f ω a| ^ p₁) (M := M_f ^ p₁) hE₀ (hf.norm.pow_const p₁)
    (ae_of_all _ fun ω => ae_of_all _ fun a => (habs _).trans_le
      (Real.rpow_le_rpow (abs_nonneg _) (hfb ω a) hp.pos.le))
  simp only [habs] at hfp₁
  exact key P₀ μ_base hE₀ hE₀i hπ Xₛ[N, s, t, q] bₛ[N, s, t, q] hq
    (interp_cavity_field_dotProducts hs ht hq).1 hd hb hf hfi hfi₁
    (d := fun σ τ => |((∑ i, ((σ.1 i : ℤ) : ℝ) * ((τ.1 i : ℤ) : ℝ)) +
      ((σ.2 : ℤ) : ℝ) * ((τ.2 : ℤ) : ℝ)) / (N + 1) - q|)
    (fun _ _ => abs_nonneg _) (abs_sub_interp_dotProduct_le hs ht hq) hr fun i j hij =>
      integral_integral_pi_tilted_prod_abs_mul_le_holder P₀ γ₁ μ_base γ₂ (E := E₀) hE₀ hE₀i hf
        ((Option.some_injective _).comp (Option.some_injective _)) hij
        (V := fun w x => u (Xₛ[N, s, t, q] (π x.1) ⬝ᵥ w + bₛ[N, s, t, q] ⬝ᵥ x.2))
        (measurable_comp_interp_field hπ hu.measurable s t q) (fun _ _ => hu.abs_le _)
        (d := fun a b => |((∑ i, (((π a).1 i : ℤ) : ℝ) * (((π b).1 i : ℤ) : ℝ)) +
          (((π a).2 : ℤ) : ℝ) * (((π b).2 : ℤ) : ℝ)) / (N + 1) - q|)
        (measurable_overlap_sub_comp hπ q) (fun _ _ => abs_nonneg _)
        (fun _ _ => abs_perceptron_overlap_sub_le_two hq _ _) hp hfp hfp₁

end SpinGlasses

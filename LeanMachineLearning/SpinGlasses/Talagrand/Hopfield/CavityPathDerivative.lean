/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CavityInterpolation

/-!
# The derivative of the cavity path, averaged over the disorder

Talagrand, *Spin Glasses*, Section 4.6, (4.180)–(4.187), continued from `CavityInterpolation.lean`.
The derivative of the path is a sum of brackets, one for each direction `u_k` and one for the
direction `1`. This file integrates all of them by parts and averages the path over the Gaussian.

* `abs_integral_pi_hopfieldCavity_directions_sub_le`, `sum_hopfieldCavityMainTerm_sub_eq`: the
  integration by parts of all directions and the sum of the main terms.
* `continuousOn_integral_gaussianReal_integral_pi_hopfieldCavityPath`,
  `hasDerivAt_integral_gaussianReal_integral_pi_hopfieldCavityPath`: the path averaged over `z` is
  continuous on `[0, 1]` and differentiable on `(0, 1)`;
  `exists_abs_integral_pi_hopfieldCavityPath_sub_le` is the resulting mean-value form.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

variable {α κ : Type*} [MeasurableSpace α] [Finite α] [MeasurableSingletonClass α] [Nonempty α]

/-- **Approximate integration by parts in `η_k` under the uniform law of all signs.** For
`e ∈ {±1}^κ` uniform and `η = e`, `|E_e e_k E_z T(u_k) - √t E_e E_z M(u_k)| ≤ E_e E_z C / 3`: the
other signs are frozen while `e_k` is integrated out (`norm_integral_pi_sub_le_of_update`). -/
theorem abs_integral_pi_units_hopfieldCavityBracket_sub_le [Fintype κ] [DecidableEq κ]
    {R : Type*} [Fintype R] [LinearOrder R] (A : α → ℝ) (u : κ → α → ℝ) (w : α → ℝ)
    {s : Finset κ} (β h μ a t : ℝ) {k : κ} (hk : k ∈ s) (Φ Θ : (R → α × ℤˣ) → ℝ) (j : R)
    (C : (κ → ℤˣ) → ℝ → ℝ) (hCi : ∀ e, Integrable (C e) (gaussianReal 0 1))
    (hC : ∀ e z, ∀ x ∈ Set.Icc (-1 : ℝ) 1, hopfieldCavitySignError A u w s β h μ a t
      (fun k' => ((e k' : ℤ) : ℝ)) z Φ Θ j k x ≤ C e z)
    {P : (κ → ℤˣ) → ℝ → Measure (α × ℤˣ)} (hP : P = fun e z =>
        hopfieldCavityPath A u w s β h μ a t (fun k' => ((e k' : ℤ) : ℝ)) z)
    {Ψ : (κ → ℤˣ) → ℝ → (R → α × ℤˣ) → ℝ} (hΨ : Ψ = fun e z y => Φ y + Θ y *
        (√t * ∑ k' ∈ s, ((e k' : ℤ) : ℝ) * u k' (y j).1 + √(1 - t) * a * z))
    {L : Measure (κ → ℤˣ)} (hL : L = Measure.pi fun _ => uniformOn (Set.univ : Set ℤˣ)) :
    |∫ e, ((e k : ℤ) : ℝ) * ∫ z, hopfieldCavityBracket (P e z) β (Ψ e z) Θ j (u k)
          ∂(gaussianReal 0 1) ∂L -
      √t * ∫ e, ∫ z, hopfieldCavityMainTerm (P e z) β (Ψ e z) Θ j (u k) ∂(gaussianReal 0 1) ∂L| ≤
      (∫ e, ∫ z, C e z ∂(gaussianReal 0 1) ∂L) / 3 := by
  subst hL hΨ hP
  set P : (κ → ℤˣ) → ℝ → Measure (α × ℤˣ) := fun e z =>
    hopfieldCavityPath A u w s β h μ a t (fun k' => ((e k' : ℤ) : ℝ)) z
  set Ψ : (κ → ℤˣ) → ℝ → (R → α × ℤˣ) → ℝ := fun e z y => Φ y + Θ y *
    (√t * ∑ k' ∈ s, ((e k' : ℤ) : ℝ) * u k' (y j).1 + √(1 - t) * a * z)
  rw [← integral_const_mul, ← integral_div]
  refine norm_integral_pi_sub_le_of_update (E := ℝ) (fun _ : κ => uniformOn (Set.univ : Set ℤˣ)) k
    Integrable.of_finite Integrable.of_finite Integrable.of_finite fun e => ?_
  have key := abs_integral_units_mul_integral_hopfieldCavityBracket_sub_le A u w β h μ a t
    (fun k' => ((e k' : ℤ) : ℝ)) hk Φ Θ j (C e) (hCi e) (hC e) rfl rfl
  have hη : ∀ (x : ℤˣ) k', ((Function.update e k x k' : ℤ) : ℝ) =
      Function.update (fun k' => ((e k' : ℤ) : ℝ)) k ((x : ℤ) : ℝ) k' := fun x k' => by
    by_cases hk' : k' = k
    · subst hk'; simp
    · simp [Function.update_of_ne hk']
  simp only [P, Ψ, hη, Function.update_self, integral_const_mul]
  exact key

/-- **The averaged cavity derivative after integration by parts** (Talagrand (4.199)–(4.203)).
For `t ∈ (0, 1)`, uniform signs `e` and a standard Gaussian `z`, the direction part of the
derivative (`hopfieldCavityPath_deriv_eq_sum_directions`),
`E[∑_{k ∈ s} e_k / (2√t) T(u_k) - a z / (2√(1-t)) T(1)]`, equals
`E[∑_{k ∈ s} M(u_k) / 2 - a² / 2 M(1)]` up to `∑_{k ∈ s} E C_k / (6√t)`: exactly in `z` (Stein) and
up to the third-derivative error in each `e_k`. -/
theorem abs_integral_pi_hopfieldCavity_directions_sub_le [Fintype κ] [DecidableEq κ]
    {R : Type*} [Fintype R] [LinearOrder R] (A : α → ℝ) (u : κ → α → ℝ) (w : α → ℝ)
    (s : Finset κ) (β h μ a : ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (Φ Θ : (R → α × ℤˣ) → ℝ) (j : R) (C : κ → (κ → ℤˣ) → ℝ → ℝ)
    (hCi : ∀ k ∈ s, ∀ e, Integrable (C k e) (gaussianReal 0 1))
    (hC : ∀ k ∈ s, ∀ e z, ∀ x ∈ Set.Icc (-1 : ℝ) 1, hopfieldCavitySignError A u w s β h μ a t
      (fun k' => ((e k' : ℤ) : ℝ)) z Φ Θ j k x ≤ C k e z)
    {P : (κ → ℤˣ) → ℝ → Measure (α × ℤˣ)} (hP : P = fun e z =>
        hopfieldCavityPath A u w s β h μ a t (fun k' => ((e k' : ℤ) : ℝ)) z)
    {Ψ : (κ → ℤˣ) → ℝ → (R → α × ℤˣ) → ℝ} (hΨ : Ψ = fun e z y => Φ y + Θ y *
        (√t * ∑ k' ∈ s, ((e k' : ℤ) : ℝ) * u k' (y j).1 + √(1 - t) * a * z))
    {L : Measure (κ → ℤˣ)} (hL : L = Measure.pi fun _ => uniformOn (Set.univ : Set ℤˣ)) :
    |∫ e, ∫ z, ∑ k ∈ s, ((e k : ℤ) : ℝ) / (2 * √t) *
            hopfieldCavityBracket (P e z) β (Ψ e z) Θ j (u k) -
          a * z / (2 * √(1 - t)) * hopfieldCavityBracket (P e z) β (Ψ e z) Θ j (fun _ => 1)
          ∂(gaussianReal 0 1) ∂L -
      ∫ e, ∫ z, ∑ k ∈ s, hopfieldCavityMainTerm (P e z) β (Ψ e z) Θ j (u k) / 2 -
          a ^ 2 / 2 * hopfieldCavityMainTerm (P e z) β (Ψ e z) Θ j (fun _ => 1)
          ∂(gaussianReal 0 1) ∂L| ≤
      ∑ k ∈ s, (∫ e, ∫ z, C k e z ∂(gaussianReal 0 1) ∂L) / (6 * √t) := by
  subst hL hΨ hP
  set P : (κ → ℤˣ) → ℝ → Measure (α × ℤˣ) := fun e z =>
    hopfieldCavityPath A u w s β h μ a t (fun k' => ((e k' : ℤ) : ℝ)) z
  set Ψ : (κ → ℤˣ) → ℝ → (R → α × ℤˣ) → ℝ := fun e z y => Φ y + Θ y *
    (√t * ∑ k' ∈ s, ((e k' : ℤ) : ℝ) * u k' (y j).1 + √(1 - t) * a * z)
  set L : Measure (κ → ℤˣ) := Measure.pi fun _ => uniformOn (Set.univ : Set ℤˣ)
  have hT : ∀ (v : α → ℝ) e, Integrable
      (fun z => hopfieldCavityBracket (P e z) β (Ψ e z) Θ j v) (gaussianReal 0 1) := fun v e =>
    (integrable_hopfieldCavityBracket A u w s β h μ a t (fun k' => ((e k' : ℤ) : ℝ)) Φ Θ j v rfl
        rfl).1
  have hT0 : ∀ e, Integrable
      (fun z => z * hopfieldCavityBracket (P e z) β (Ψ e z) Θ j (fun _ => 1))
      (gaussianReal 0 1) := fun e =>
    (integrable_hopfieldCavityBracket A u w s β h μ a t (fun k' => ((e k' : ℤ) : ℝ)) Φ Θ j
      (fun _ => 1) rfl rfl).2
  have hM : ∀ (v : α → ℝ) e, Integrable
      (fun z => hopfieldCavityMainTerm (P e z) β (Ψ e z) Θ j v) (gaussianReal 0 1) := fun v e =>
    integrable_hopfieldCavityMainTerm A u w s β h μ a t (fun k' => ((e k' : ℤ) : ℝ)) Φ Θ j v rfl rfl
  have h1 : ∀ e, ∫ z, ∑ k ∈ s, ((e k : ℤ) : ℝ) / (2 * √t) *
        hopfieldCavityBracket (P e z) β (Ψ e z) Θ j (u k) -
      a * z / (2 * √(1 - t)) * hopfieldCavityBracket (P e z) β (Ψ e z) Θ j (fun _ => 1)
        ∂(gaussianReal 0 1) =
      ∑ k ∈ s, 1 / (2 * √t) * (((e k : ℤ) : ℝ) *
        ∫ z, hopfieldCavityBracket (P e z) β (Ψ e z) Θ j (u k) ∂(gaussianReal 0 1)) -
      a / (2 * √(1 - t)) * (√(1 - t) * a *
        ∫ z, hopfieldCavityMainTerm (P e z) β (Ψ e z) Θ j (fun _ => 1) ∂(gaussianReal 0 1)) := by
    intro e
    rw [← integral_gaussianReal_mul_hopfieldCavityBracket_one A u w s β h μ a t
      (fun k' => ((e k' : ℤ) : ℝ)) Φ Θ j rfl rfl]
    rw [← integral_const_mul (a / (2 * √(1 - t)))]
    simp only [← integral_const_mul (((_ : ℤˣ) : ℤ) : ℝ), ← integral_const_mul (1 / (2 * √t))]
    rw [← integral_finsetSum _ fun k _ => ((hT (u k) e).const_mul _).const_mul _,
      ← integral_sub (integrable_finsetSum _ fun k _ => ((hT (u k) e).const_mul _).const_mul _)
        ((hT0 e).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    beta_reduce
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · ring
  have h2 : ∀ e, ∫ z, ∑ k ∈ s, hopfieldCavityMainTerm (P e z) β (Ψ e z) Θ j (u k) / 2 -
      a ^ 2 / 2 * hopfieldCavityMainTerm (P e z) β (Ψ e z) Θ j (fun _ => 1) ∂(gaussianReal 0 1) =
      ∑ k ∈ s, 1 / 2 * ∫ z, hopfieldCavityMainTerm (P e z) β (Ψ e z) Θ j (u k)
        ∂(gaussianReal 0 1) -
      a ^ 2 / 2 * ∫ z, hopfieldCavityMainTerm (P e z) β (Ψ e z) Θ j (fun _ => 1)
        ∂(gaussianReal 0 1) := by
    intro e
    simp only [← integral_const_mul (1 / 2 : ℝ), ← integral_const_mul (a ^ 2 / 2)]
    rw [← integral_finsetSum _ fun k _ => (hM (u k) e).const_mul _,
      ← integral_sub (integrable_finsetSum _ fun k _ => (hM (u k) e).const_mul _)
        ((hM _ e).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    beta_reduce
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [integral_congr_ae (ae_of_all _ h1), integral_congr_ae (ae_of_all _ h2),
    integral_sub Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,
    integral_finsetSum _ fun _ _ => Integrable.of_finite,
    integral_finsetSum _ fun _ _ => Integrable.of_finite]
  simp only [integral_const_mul]
  have hc : ∀ J : ℝ, a / (2 * √(1 - t)) * (√(1 - t) * a * J) = a ^ 2 / 2 * J := fun J => by
    field_simp
  rw [hc, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hb := abs_integral_pi_units_hopfieldCavityBracket_sub_le A u w β h μ a t hk Φ Θ j (C k)
    (hCi k hk) (hC k hk) rfl rfl rfl
  have he : 1 / (2 * √t) * (∫ e, ((e k : ℤ) : ℝ) * ∫ z,
        hopfieldCavityBracket (P e z) β (Ψ e z) Θ j (u k) ∂(gaussianReal 0 1) ∂L) -
      1 / 2 * ∫ e, ∫ z, hopfieldCavityMainTerm (P e z) β (Ψ e z) Θ j (u k)
        ∂(gaussianReal 0 1) ∂L =
      1 / (2 * √t) * ((∫ e, ((e k : ℤ) : ℝ) * ∫ z,
        hopfieldCavityBracket (P e z) β (Ψ e z) Θ j (u k) ∂(gaussianReal 0 1) ∂L) -
      √t * ∫ e, ∫ z, hopfieldCavityMainTerm (P e z) β (Ψ e z) Θ j (u k)
        ∂(gaussianReal 0 1) ∂L) := by
    field_simp
  rw [he, abs_mul, abs_of_pos (by positivity)]
  calc 1 / (2 * √t) * |_| ≤ 1 / (2 * √t) * ((∫ e, ∫ z, C k e z ∂(gaussianReal 0 1) ∂L) / 3) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by field_simp; ring


omit [Nonempty α] in
/-- **Summing the main terms over the directions** (Talagrand (4.199)–(4.201)). With
`S(x, y) = ∑_{k ∈ s} u_k(x) u_k(y)` and constants `q₀, ρ₀` (later `q₀ = a² = r`, `ρ₀ = ρ`),
`∑_{k ∈ s} M(u_k) - q₀ M(1)` is `β (β (2 ⟨Ψ; ε ⊗ ε (S - q₀)⟩_pair + D[Ψ; S_diag - ρ₀]) + 2 ⟨Θ G⟩)`
plus `2 β (ρ₀ - q₀) ⟨Θ ε_j⟩`, where `G = ∑_r ε_r (S(ρ^j, ρ^r) - c_r) - |R| ε_* (S(ρ^j, ρ^*) - q₀)`
with `c_j = ρ₀` and `c_r = q₀` for `r ≠ j`. Every term except the last carries a factor
`S - q₀` off the diagonal or `S - ρ₀` on it, which the book bounds by IV; the last term is the
`b² = ρ - r` remainder that cancels the explicit `β (1 - t) b²` terms. -/
theorem sum_hopfieldCavityMainTerm_sub_eq {R : Type*} [Fintype R] [LinearOrder R]
    (P : Measure (α × ℤˣ)) [IsProbabilityMeasure P] (β : ℝ) (Ψ Θ : (R → α × ℤˣ) → ℝ) (j : R)
    (s : Finset κ) (u : κ → α → ℝ) (q₀ ρ₀ : ℝ)
    {S : α × ℤˣ → α × ℤˣ → ℝ} (hS : S = fun x y => ∑ k ∈ s, u k x.1 * u k y.1) :
    ∑ k ∈ s, hopfieldCavityMainTerm P β Ψ Θ j (u k) -
        q₀ * hopfieldCavityMainTerm P β Ψ Θ j (fun _ => 1) =
      β * (β * (2 * replicaPairAverage P Ψ (fun x y => ((x.2 : ℤ) : ℝ) * ((y.2 : ℤ) : ℝ) *
            (S x y - q₀)) + replicaDiff P Ψ (fun x => S x x - ρ₀)) +
        2 * ∫ τ : Option R → α × ℤˣ, Θ (fun r => τ (some r)) *
          (∑ r, (((τ (some r)).2 : ℤ) : ℝ) *
              (S (τ (some j)) (τ (some r)) - if r = j then ρ₀ else q₀) -
            Fintype.card R * ((((τ none).2 : ℤ) : ℝ) * (S (τ (some j)) (τ none) - q₀)))
          ∂(Measure.pi fun _ => P)) +
      2 * β * (ρ₀ - q₀) * ∫ y, Θ y * (((y j).2 : ℤ) : ℝ) ∂(Measure.pi fun _ : R => P) := by
  subst hS
  set S : α × ℤˣ → α × ℤˣ → ℝ := fun x y => ∑ k ∈ s, u k x.1 * u k y.1
  have hsq : ∀ (e : ℤˣ) (c : ℝ), ((e : ℤ) : ℝ) * c * (((e : ℤ) : ℝ) * c) = c * c := fun e c => by
    rw [mul_mul_mul_comm, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      Int.cast_one, one_mul]
  have hD : ∀ (F : (R → α × ℤˣ) → ℝ) (f : α × ℤˣ → ℝ), replicaDiff P F f =
      ∫ τ : Option R → α × ℤˣ, F (fun r => τ (some r)) *
        (∑ i, f (τ (some i)) - Fintype.card R * f (τ none)) ∂(Measure.pi fun _ => P) :=
    fun F f => replicaDiff_eq_integral_of_integrable P F f fun _ => Integrable.of_finite
  have hP : ∑ k ∈ s, replicaPairAverage P Ψ (fun x y => ((x.2 : ℤ) : ℝ) * u k x.1 *
        (((y.2 : ℤ) : ℝ) * u k y.1)) -
      q₀ * replicaPairAverage P Ψ (fun x y => ((x.2 : ℤ) : ℝ) * 1 * (((y.2 : ℤ) : ℝ) * 1)) =
      replicaPairAverage P Ψ (fun x y => ((x.2 : ℤ) : ℝ) * ((y.2 : ℤ) : ℝ) * (S x y - q₀)) := by
    simp only [replicaPairAverage_eq]
    rw [← integral_finsetSum _ fun _ _ => Integrable.of_finite, ← integral_const_mul,
      ← integral_sub Integrable.of_finite Integrable.of_finite]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    have hK : (fun x y : α × ℤˣ => ((x.2 : ℤ) : ℝ) * ((y.2 : ℤ) : ℝ) * (S x y - q₀)) =
        fun x y => ∑ k ∈ s, ((x.2 : ℤ) : ℝ) * u k x.1 * (((y.2 : ℤ) : ℝ) * u k y.1) +
          (-q₀) * (((x.2 : ℤ) : ℝ) * 1 * (((y.2 : ℤ) : ℝ) * 1)) := by
      funext x y
      have : ∑ k ∈ s, ((x.2 : ℤ) : ℝ) * u k x.1 * (((y.2 : ℤ) : ℝ) * u k y.1) =
          ((x.2 : ℤ) : ℝ) * ((y.2 : ℤ) : ℝ) * S x y := by
        simp only [S, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this]
      ring
    beta_reduce
    rw [hK, replicaPairCombination_add, replicaPairCombination_finset_sum,
      replicaPairCombination_const_mul, mul_add, Finset.mul_sum]
    ring
  have hDg : ∑ k ∈ s, replicaDiff P Ψ (fun x => ((x.2 : ℤ) : ℝ) * u k x.1 *
        (((x.2 : ℤ) : ℝ) * u k x.1)) -
      q₀ * replicaDiff P Ψ (fun x => ((x.2 : ℤ) : ℝ) * 1 * (((x.2 : ℤ) : ℝ) * 1)) =
      replicaDiff P Ψ (fun x => S x x - ρ₀) := by
    simp only [hD]
    rw [← integral_finsetSum _ fun _ _ => Integrable.of_finite, ← integral_const_mul,
      ← integral_sub Integrable.of_finite Integrable.of_finite]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    simp only [hsq, S, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_sub]
    rw [Finset.sum_comm (s := s)]
    ring
  have hG : ∑ k ∈ s, replicaDiff P (fun y => Θ y * u k (y j).1)
        (fun x => ((x.2 : ℤ) : ℝ) * u k x.1) -
      q₀ * replicaDiff P (fun y => Θ y * 1) (fun x => ((x.2 : ℤ) : ℝ) * 1) =
      (∫ τ : Option R → α × ℤˣ, Θ (fun r => τ (some r)) *
          (∑ r, (((τ (some r)).2 : ℤ) : ℝ) *
              (S (τ (some j)) (τ (some r)) - if r = j then ρ₀ else q₀) -
            Fintype.card R * ((((τ none).2 : ℤ) : ℝ) * (S (τ (some j)) (τ none) - q₀)))
          ∂(Measure.pi fun _ => P)) +
        (ρ₀ - q₀) * ∫ y, Θ y * (((y j).2 : ℤ) : ℝ) ∂(Measure.pi fun _ : R => P) := by
    rw [← integral_pi_comp_injective P (Option.some_injective R)
      (fun y => Θ y * (((y j).2 : ℤ) : ℝ)) Integrable.of_finite.aestronglyMeasurable]
    simp only [hD]
    rw [← integral_finsetSum _ fun _ _ => Integrable.of_finite, ← integral_const_mul q₀,
      ← integral_sub Integrable.of_finite Integrable.of_finite, ← integral_const_mul (ρ₀ - q₀),
      ← integral_add Integrable.of_finite Integrable.of_finite]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    have hite : ∑ r, (((τ (some r)).2 : ℤ) : ℝ) *
        (S (τ (some j)) (τ (some r)) - if r = j then ρ₀ else q₀) =
        ∑ r, (((τ (some r)).2 : ℤ) : ℝ) * (S (τ (some j)) (τ (some r)) - q₀) -
          (((τ (some j)).2 : ℤ) : ℝ) * (ρ₀ - q₀) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        Finset.sum_congr rfl (g := fun r => (((τ (some r)).2 : ℤ) : ℝ) *
          (S (τ (some j)) (τ (some r)) - q₀)) fun r hr => by
          simp only [Finset.ne_of_mem_erase hr, ↓reduceIte]]
      simp only [↓reduceIte]
      ring
    beta_reduce
    rw [hite]
    simp only [S, Finset.mul_sum, Finset.sum_sub_distrib, mul_sub, mul_one]
    rw [Finset.sum_comm (s := s)]
    have e1 : ∀ y, ∑ x ∈ s, Θ (fun r => τ (some r)) * u x (τ (some j)).1 *
        ((((τ (some y)).2 : ℤ) : ℝ) * u x (τ (some y)).1) =
        ∑ i ∈ s, Θ (fun r => τ (some r)) * ((((τ (some y)).2 : ℤ) : ℝ) *
          (u i (τ (some j)).1 * u i (τ (some y)).1)) := fun y =>
      Finset.sum_congr rfl fun _ _ => by ring
    have e2 : ∑ x ∈ s, Θ (fun r => τ (some r)) * u x (τ (some j)).1 *
        (Fintype.card R * ((((τ none).2 : ℤ) : ℝ) * u x (τ none).1)) =
        ∑ i ∈ s, Θ (fun r => τ (some r)) * (Fintype.card R * ((((τ none).2 : ℤ) : ℝ) *
          (u i (τ (some j)).1 * u i (τ none).1))) :=
      Finset.sum_congr rfl fun _ _ => by ring
    have e3 : ∑ i, q₀ * (Θ (fun r => τ (some r)) * (((τ (some i)).2 : ℤ) : ℝ)) =
        ∑ i, Θ (fun r => τ (some r)) * ((((τ (some i)).2 : ℤ) : ℝ) * q₀) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [Finset.sum_congr rfl fun y _ => e1 y, e2, e3]
    ring
  have hG' := eq_sub_of_add_eq hG.symm
  simp only [hopfieldCavityMainTerm_def]
  rw [← hP, ← hDg, hG']
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

omit [Nonempty α] in
/-- **Joint continuity of the cavity average** in `(t, z)`: the energy and the observable are
continuous in `(t, z)` (`√` is continuous on `ℝ`). -/
theorem continuous_integral_pi_hopfieldCavityPath {R : Type*} [Fintype R] (A : α → ℝ)
    (u : κ → α → ℝ) (w : α → ℝ) (s : Finset κ) (β h μ a : ℝ) (η : κ → ℝ)
    (Φ Θ : (R → α × ℤˣ) → ℝ) (j : R) :
    Continuous fun p : ℝ × ℝ => ∫ y, Φ y + Θ y * (√p.1 * ∑ k ∈ s, η k * u k (y j).1 +
      √(1 - p.1) * a * p.2)
        ∂(Measure.pi fun _ : R => hopfieldCavityPath A u w s β h μ a p.1 η p.2) := by
  simp only [hopfieldCavityPath_def]
  exact continuous_integral_pi_count_tilted (fun x => by fun_prop) (fun y => by fun_prop)

/-- **Continuity of the averaged cavity path on `[0, 1]`.** At fixed signs `η`,
`t ↦ E_z ⟨Φ + Θ ĝ_t(σ^j)⟩_t` is continuous on `[0, 1]`, by dominated convergence with the envelope
`C_Φ + C_Θ (B + |a| |z|)`. -/
theorem continuousOn_integral_gaussianReal_integral_pi_hopfieldCavityPath {R : Type*}
    [Fintype R] (A : α → ℝ) (u : κ → α → ℝ) (w : α → ℝ) (s : Finset κ) (β h μ a : ℝ)
    (η : κ → ℝ) (Φ Θ : (R → α × ℤˣ) → ℝ) (j : R) :
    ContinuousOn (fun t => ∫ z, ∫ y, Φ y + Θ y * (√t * ∑ k ∈ s, η k * u k (y j).1 +
      √(1 - t) * a * z) ∂(Measure.pi fun _ : R => hopfieldCavityPath A u w s β h μ a t η z)
        ∂(gaussianReal 0 1)) (Set.Icc 0 1) := by
  have hc := continuous_integral_pi_hopfieldCavityPath A u w s β h μ a η Φ Θ j
  obtain ⟨CΦ, hΦ⟩ := exists_abs_le_of_finite Φ
  obtain ⟨CΘ, hΘ⟩ := exists_abs_le_of_finite Θ
  obtain ⟨B, hB⟩ := exists_abs_le_of_finite fun x : α => ∑ k ∈ s, η k * u k x
  refine continuousOn_of_dominated (bound := fun z => CΦ + CΘ * (B + |a| * |z|))
    (fun t _ => (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun t ht => ae_of_all _ fun z => ?_)
    ((integrable_const _).add (((integrable_const _).add
      (integrable_abs_id_gaussianReal.const_mul _)).const_mul _))
    (ae_of_all _ fun z => (hc.comp (continuous_id.prodMk continuous_const)).continuousOn)
  rw [Real.norm_eq_abs]
  exact abs_integral_le_of_forall_abs_le _ fun y =>
    abs_add_mul_sqrt_add_sqrt_le ht (hΦ y) (hΘ y) (hB (y j).1)

/-- **Differentiation of the averaged cavity path** (Talagrand, Lemma 4.6.4, with `ξ` integrated
out, averaged over `z`). At fixed signs `η` and `t ∈ (0, 1)`, `t ↦ E_z ⟨Ψ_t⟩_t` with
`Ψ_t = Φ + Θ ĝ_t(σ^j)` has derivative
`E_z [∑_{k ∈ s} η_k / (2√t) T(u_k) - a z / (2√(1-t)) T(1) + β D[Ψ_t; ε (w - μ)]]`
(`hopfieldCavityPath_deriv_eq_sum_directions`). The derivative at fixed `z` is dominated by
`C (1 + |z|)²` for `t` in a compact subinterval of `(0, 1)`. -/
theorem hasDerivAt_integral_gaussianReal_integral_pi_hopfieldCavityPath {R : Type*} [Fintype R]
    (A : α → ℝ) (u : κ → α → ℝ) (w : α → ℝ) (s : Finset κ) (β h μ a : ℝ) (η : κ → ℝ)
    (Φ Θ : (R → α × ℤˣ) → ℝ) (j : R) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {P : ℝ → ℝ → Measure (α × ℤˣ)} (hP : P = fun t z => hopfieldCavityPath A u w s β h μ a t η z)
    {Ψ : ℝ → ℝ → (R → α × ℤˣ) → ℝ} (hΨ : Ψ = fun t z y =>
        Φ y + Θ y * (√t * ∑ k ∈ s, η k * u k (y j).1 + √(1 - t) * a * z)) :
    HasDerivAt (fun t => ∫ z, ∫ y, Ψ t z y ∂(Measure.pi fun _ => P t z) ∂(gaussianReal 0 1))
      (∫ z, ∑ k ∈ s, η k / (2 * √t) * hopfieldCavityBracket (P t z) β (Ψ t z) Θ j (u k) -
          a * z / (2 * √(1 - t)) * hopfieldCavityBracket (P t z) β (Ψ t z) Θ j (fun _ => 1) +
        β * replicaDiff (P t z) (Ψ t z) (fun x => ((x.2 : ℤ) : ℝ) * (w x.1 - μ))
        ∂(gaussianReal 0 1)) t := by
  subst hΨ hP
  set P : ℝ → ℝ → Measure (α × ℤˣ) := fun t z => hopfieldCavityPath A u w s β h μ a t η z
  set Ψ : ℝ → ℝ → (R → α × ℤˣ) → ℝ := fun t z y =>
    Φ y + Θ y * (√t * ∑ k ∈ s, η k * u k (y j).1 + √(1 - t) * a * z)
  let g' : ℝ → ℝ → α × ℤˣ → ℝ := fun t z x =>
    (∑ k ∈ s, η k * u k x.1) / (2 * √t) - a * z / (2 * √(1 - t))
  let E' : ℝ → ℝ → α × ℤˣ → ℝ := fun t z x => ((x.2 : ℤ) : ℝ) * (β * (g' t z x + w x.1 - μ))
  let D : ℝ → ℝ → ℝ := fun t z =>
    (∫ y, Ψ t z y * (∑ r, E' t z (y r) - Fintype.card R * ∫ x, E' t z x ∂(P t z))
      ∂(Measure.pi fun _ => P t z)) + ∫ y, Θ y * g' t z (y j) ∂(Measure.pi fun _ => P t z)
  have hc := continuous_integral_pi_hopfieldCavityPath A u w s β h μ a η Φ Θ j
  have hdiff : ∀ z, ∀ t' ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt
      (fun t => ∫ y, Ψ t z y ∂(Measure.pi fun _ => P t z)) (D t' z) t' := fun z t' ht' =>
    hasDerivAt_integral_pi_hopfieldCavityPath A u w s β h μ a η z Φ Θ j ht'.1 ht'.2 rfl rfl rfl
  obtain ⟨CΦ, hΦ⟩ := exists_abs_le_of_finite Φ
  obtain ⟨CΘ, hΘ⟩ := exists_abs_le_of_finite Θ
  obtain ⟨B, hB⟩ := exists_abs_le_of_finite fun x : α => ∑ k ∈ s, η k * u k x
  obtain ⟨Cw, hw⟩ := exists_abs_le_of_finite w
  have hΘ0 : 0 ≤ CΘ := (abs_nonneg _).trans (hΘ fun _ => Classical.arbitrary _)
  set δ : ℝ := min (t / 2) ((1 - t) / 2) with hδ_def
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  set c : ℝ := 1 / (2 * √δ) with hc_def
  let I : Set ℝ := Set.Ioo (t / 2) ((1 + t) / 2)
  have hI : I ∈ nhds t := Ioo_mem_nhds (by linarith) (by linarith)
  have hIs : ∀ t' ∈ I, t' ∈ Set.Ioo (0 : ℝ) 1 ∧ δ ≤ t' ∧ δ ≤ 1 - t' := fun t' ht' =>
    ⟨⟨by linarith [ht'.1], by linarith [ht'.2]⟩, (min_le_left _ _).trans (by linarith [ht'.1]),
      (min_le_right _ _).trans (by linarith [ht'.2])⟩
  let X : ℝ → ℝ := fun z => CΦ + CΘ * (B + |a| * |z|)
  let H : ℝ → ℝ := fun z => |β| * (c * (B + |a| * |z|) + Cw + |μ|)
  have hbound : ∀ z, ∀ t' ∈ I, ‖D t' z‖ ≤
      X z * (Fintype.card R * H z + Fintype.card R * H z) + CΘ * (c * (B + |a| * |z|)) := by
    intro z t' ht'
    obtain ⟨⟨h0, h1⟩, hδt, hδt'⟩ := hIs t' ht'
    have hg' : ∀ x, |g' t' z x| ≤ c * (B + |a| * |z|) := fun x =>
      abs_div_two_sqrt_sub_div_two_sqrt_le hδ hδt hδt' (hB x.1)
    rw [Real.norm_eq_abs]
    simp only [D]
    rw [← replicaDiff_eq_integral_sub_card_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine abs_replicaDiff_le (P t' z) (Ψ t' z) (measurable_of_finite _)
        (fun y => abs_add_mul_sqrt_add_sqrt_le ⟨h0.le, h1.le⟩ (hΦ y) (hΘ y) (hB (y j).1))
        (E' t' z) (measurable_of_finite _) fun x => ?_
      simp only [E']
      rw [abs_mul, abs_unit_intCast, one_mul, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (hg' x) (hw x.1))) le_rfl)
    · refine abs_integral_le_of_forall_abs_le _ fun y => ?_
      exact abs_mul_le_mul_of_abs_le (hΘ y) (hg' (y j))
  have hint : Integrable (fun z => X z * (Fintype.card R * H z + Fintype.card R * H z) +
      CΘ * (c * (B + |a| * |z|))) (gaussianReal 0 1) := by
    have e : (fun z => X z * (Fintype.card R * H z + Fintype.card R * H z) +
        CΘ * (c * (B + |a| * |z|))) = fun z =>
          ((CΦ + CΘ * B) * (2 * Fintype.card R * (|β| * (c * B + Cw + |μ|))) + CΘ * c * B) +
          ((CΦ + CΘ * B) * (2 * Fintype.card R * (|β| * c * |a|)) +
            CΘ * |a| * (2 * Fintype.card R * (|β| * (c * B + Cw + |μ|))) + CΘ * c * |a|) * |z| +
          CΘ * |a| * (2 * Fintype.card R * (|β| * c * |a|)) * z ^ 2 := by
      funext z
      simp only [X, H]
      rw [← sq_abs z]
      ring
    rw [e]
    exact ((integrable_const _).add (integrable_abs_id_gaussianReal.const_mul _)).add
      ((TauCeti.integrable_pow_gaussianReal 0 1 2).const_mul _)
  have hmeas : ∀ t', AEStronglyMeasurable (fun z => ∫ y, Ψ t' z y ∂(Measure.pi fun _ => P t' z))
      (gaussianReal 0 1) := fun t' =>
    (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hF0 : Integrable (fun z => ∫ y, Ψ t z y ∂(Measure.pi fun _ => P t z))
      (gaussianReal 0 1) := by
    let E : ℝ → α × ℤˣ → ℝ := fun z x => A x.1 + ((x.2 : ℤ) : ℝ) *
      (β * (√t * ∑ k ∈ s, η k * u k x.1 + √(1 - t) * a * z + t * w x.1 + (1 - t) * μ) + h)
    have hE : ∀ y x, E y x = E 0 x + y * (E 1 x - E 0 x) := fun y x => by simp only [E]; ring
    have hΨ : ∀ y σ, Ψ t y σ = Ψ t 0 σ + y * (Ψ t 1 σ - Ψ t 0 σ) := fun y σ => by
      simp only [Ψ]; ring
    exact integrable_integral_pi_count_tilted_of_affine E (Ψ t) hE hΨ
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le hI
    (Filter.Eventually.of_forall hmeas) hF0
    (aestronglyMeasurable_of_hasDerivAt_param
      (G := fun z t' => ∫ y, Ψ t' z y ∂(Measure.pi fun _ => P t' z))
      (ae_of_all _ fun z => hdiff z t ⟨ht0, ht1⟩) hmeas)
    (ae_of_all _ hbound) hint (ae_of_all _ fun z t' ht' => hdiff z t' (hIs t' ht').1)
  refine key.2.congr_deriv (integral_congr_ae (ae_of_all _ fun z => ?_))
  exact hopfieldCavityPath_deriv_eq_sum_directions A u w s β h μ a t η z Φ Θ j rfl rfl rfl rfl rfl

/-- **The cavity interpolation in mean-value form** (Talagrand, Lemma 4.6.4 combined with the
integration by parts (4.199)–(4.203)). For uniform signs `e`, a standard Gaussian `z`,
`F(t) = E_{e,z} ⟨Φ + Θ ĝ_t(σ^j)⟩_t` and `0 ≤ t₀ < t₁ ≤ 1`, there is `t ∈ (t₀, t₁)` with
`|F(t₁) - F(t₀) - (t₁ - t₀) (E[∑_{k ∈ s} M(u_k) / 2 - a² / 2 M(1)] + E[β D[Ψ_t; ε (w - μ)]])|`
at most `(t₁ - t₀) ∑_{k ∈ s} E C_k(t) / (6√t)`, where `C_k(t)` bounds the sign error integrand of
`η_k` at time `t`. This is the mean value theorem applied to the function `F`, continuous on
`[0, 1]` and differentiable on `(0, 1)`
(`hasDerivAt_integral_gaussianReal_integral_pi_hopfieldCavityPath`), with the derivative
integrated by parts (`abs_integral_pi_hopfieldCavity_directions_sub_le`).
The book uses `[t₀, t₁] = [0, 1]`; subintervals are needed to compare the remainder at the
intermediate time with its value at `t = 0`. -/
theorem exists_abs_integral_pi_hopfieldCavityPath_sub_le [Fintype κ] [DecidableEq κ]
    {R : Type*} [Fintype R] [LinearOrder R] (A : α → ℝ) (u : κ → α → ℝ) (w : α → ℝ)
    (s : Finset κ) (β h μ a : ℝ) (Φ Θ : (R → α × ℤˣ) → ℝ) (j : R) {t₀ t₁ : ℝ}
    (h₀ : 0 ≤ t₀) (h₀₁ : t₀ < t₁) (h₁ : t₁ ≤ 1) (C : ℝ → κ → (κ → ℤˣ) → ℝ → ℝ)
    (hCi : ∀ t ∈ Set.Ioo t₀ t₁, ∀ k ∈ s, ∀ e, Integrable (C t k e) (gaussianReal 0 1))
    (hC : ∀ t ∈ Set.Ioo t₀ t₁, ∀ k ∈ s, ∀ e z, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      hopfieldCavitySignError A u w s β h μ a t (fun k' => ((e k' : ℤ) : ℝ)) z Φ Θ j k x ≤
        C t k e z)
    {P : ℝ → (κ → ℤˣ) → ℝ → Measure (α × ℤˣ)} (hP : P = fun t e z =>
        hopfieldCavityPath A u w s β h μ a t (fun k' => ((e k' : ℤ) : ℝ)) z)
    {Ψ : ℝ → (κ → ℤˣ) → ℝ → (R → α × ℤˣ) → ℝ} (hΨ : Ψ = fun t e z y => Φ y + Θ y *
        (√t * ∑ k' ∈ s, ((e k' : ℤ) : ℝ) * u k' (y j).1 + √(1 - t) * a * z))
    {L : Measure (κ → ℤˣ)} (hL : L = Measure.pi fun _ => uniformOn (Set.univ : Set ℤˣ))
    {F : ℝ → ℝ} (hF : F = fun t =>
        ∫ e, ∫ z, ∫ y, Ψ t e z y ∂(Measure.pi fun _ => P t e z) ∂(gaussianReal 0 1) ∂L) :
    ∃ t ∈ Set.Ioo t₀ t₁, |F t₁ - F t₀ - (t₁ - t₀) *
        ((∫ e, ∫ z, ∑ k ∈ s, hopfieldCavityMainTerm (P t e z) β (Ψ t e z) Θ j (u k) / 2 -
          a ^ 2 / 2 * hopfieldCavityMainTerm (P t e z) β (Ψ t e z) Θ j (fun _ => 1)
          ∂(gaussianReal 0 1) ∂L) +
        ∫ e, ∫ z, β * replicaDiff (P t e z) (Ψ t e z) (fun x => ((x.2 : ℤ) : ℝ) * (w x.1 - μ))
          ∂(gaussianReal 0 1) ∂L)| ≤
      (t₁ - t₀) * ∑ k ∈ s, (∫ e, ∫ z, C t k e z ∂(gaussianReal 0 1) ∂L) / (6 * √t) := by
  subst hF hL hΨ hP
  set P : ℝ → (κ → ℤˣ) → ℝ → Measure (α × ℤˣ) := fun t e z =>
    hopfieldCavityPath A u w s β h μ a t (fun k' => ((e k' : ℤ) : ℝ)) z
  set Ψ : ℝ → (κ → ℤˣ) → ℝ → (R → α × ℤˣ) → ℝ := fun t e z y => Φ y + Θ y *
    (√t * ∑ k' ∈ s, ((e k' : ℤ) : ℝ) * u k' (y j).1 + √(1 - t) * a * z)
  set L : Measure (κ → ℤˣ) := Measure.pi fun _ => uniformOn (Set.univ : Set ℤˣ)
  set F : ℝ → ℝ := fun t =>
    ∫ e, ∫ z, ∫ y, Ψ t e z y ∂(Measure.pi fun _ => P t e z) ∂(gaussianReal 0 1) ∂L
  let Dir : ℝ → (κ → ℤˣ) → ℝ → ℝ := fun t e z =>
    ∑ k ∈ s, ((e k : ℤ) : ℝ) / (2 * √t) * hopfieldCavityBracket (P t e z) β (Ψ t e z) Θ j (u k) -
      a * z / (2 * √(1 - t)) * hopfieldCavityBracket (P t e z) β (Ψ t e z) Θ j (fun _ => 1)
  let D₃ : ℝ → (κ → ℤˣ) → ℝ → ℝ := fun t e z =>
    β * replicaDiff (P t e z) (Ψ t e z) (fun x => ((x.2 : ℤ) : ℝ) * (w x.1 - μ))
  let F' : ℝ → ℝ := fun t => ∫ e, ∫ z, Dir t e z + D₃ t e z ∂(gaussianReal 0 1) ∂L
  have hfin : ∀ f : (κ → ℤˣ) → ℝ, ∫ e, f e ∂L = ∑ e, L.real {e} • f e := fun f =>
    integral_fintype Integrable.of_finite
  have hFc : ContinuousOn F (Set.Icc 0 1) := by
    simp only [F, hfin, smul_eq_mul]
    exact continuousOn_finsetSum _ fun e _ => continuousOn_const.mul
      (continuousOn_integral_gaussianReal_integral_pi_hopfieldCavityPath A u w s β h μ a
        (fun k' => ((e k' : ℤ) : ℝ)) Φ Θ j)
  have hFd : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt F (F' t) t := fun t ht => by
    simp only [F, F', hfin, smul_eq_mul]
    exact HasDerivAt.fun_sum fun e _ =>
      (hasDerivAt_integral_gaussianReal_integral_pi_hopfieldCavityPath A u w s β h μ a
        (fun k' => ((e k' : ℤ) : ℝ)) Φ Θ j (h₀.trans_lt ht.1) (ht.2.trans_le h₁) rfl rfl).const_mul
            _
  obtain ⟨t, ht, hF'⟩ := exists_hasDerivAt_eq_slope F F' h₀₁
    (hFc.mono (Set.Icc_subset_Icc h₀ h₁)) hFd
  have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨h₀.trans_lt ht.1, ht.2.trans_le h₁⟩
  refine ⟨t, ht, ?_⟩
  have hd : 0 < t₁ - t₀ := sub_pos.2 h₀₁
  rw [eq_div_iff hd.ne'] at hF'
  have hDir : ∀ e, Integrable (Dir t e) (gaussianReal 0 1) := fun e => by
    refine Integrable.sub (integrable_finsetSum _ fun k _ => ?_) ?_
    · exact (integrable_hopfieldCavityBracket A u w s β h μ a t (fun k' => ((e k' : ℤ) : ℝ))
        Φ Θ j (u k) rfl rfl).1.const_mul _
    · refine ((integrable_hopfieldCavityBracket A u w s β h μ a t
        (fun k' => ((e k' : ℤ) : ℝ)) Φ Θ j (fun _ => 1) rfl rfl).2.const_mul
        (a / (2 * √(1 - t)))).congr (ae_of_all _ fun z => ?_)
      beta_reduce
      ring
  have hD₃ : ∀ e, Integrable (D₃ t e) (gaussianReal 0 1) := fun e =>
    (integrable_replicaDiff_hopfieldCavityPath A u w s β h μ a t (fun k' => ((e k' : ℤ) : ℝ))
      (Ψ t e) (fun y σ => by simp only [Ψ]; ring) _).const_mul β
  have hsplit : F' t = (∫ e, ∫ z, Dir t e z ∂(gaussianReal 0 1) ∂L) +
      ∫ e, ∫ z, D₃ t e z ∂(gaussianReal 0 1) ∂L := by
    simp only [F']
    rw [← integral_add Integrable.of_finite Integrable.of_finite]
    exact integral_congr_ae (ae_of_all _ fun e => integral_add (hDir e) (hD₃ e))
  rw [← hF', mul_comm _ (t₁ - t₀), ← mul_sub, abs_mul, abs_of_pos hd]
  refine mul_le_mul_of_nonneg_left ?_ hd.le
  rw [hsplit]
  have hb := abs_integral_pi_hopfieldCavity_directions_sub_le A u w s β h μ a ht'.1 ht'.2 Φ Θ j
    (C t) (hCi t ht) (hC t ht) rfl rfl rfl
  have e : ∀ x y z : ℝ, x + y - (z + y) = x - z := fun _ _ _ => by ring
  rw [e]
  exact hb

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PatternEntryIntegrationByParts

/-!
# The mean square magnetization along one pattern of the Hopfield model

Let `m_k` be the magnetization along a pattern `k` whose entries are independent uniform signs, let
`σ_{i₀}` be the spin at a site `i₀`, and let `N` be the number of sites. Integration by parts in the
entry `η_{i₀,k}` gives two relations between the averages of `m_k`, up to errors of the order of
`𝔼 ⟨n_k⁴⟩ + 𝔼 ⟨n_k²⟩ / N`, where `n_k = m_k - η_{i₀,k} σ_{i₀} / N`.

## Main results

* `SpinGlasses.abs_integral_entry_mul_spin_mul_magnetization_sub_le`: the relation for
  `𝔼 η_{i₀,k} ⟨σ_{i₀} m_k⟩`.
* `SpinGlasses.abs_integral_entry_mul_spin_mul_integral_magnetization_sub_le`: the relation for
  `𝔼 η_{i₀,k} ⟨σ_{i₀}⟩ ⟨m_k⟩`.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume I, Section 4.6, and Volume II,
  Section 10.7.
-/

public section

open MeasureTheory ProbabilityTheory Function

namespace SpinGlasses

section Replicas

variable {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]

/-- The average of a product of functions of two replicas. -/
private theorem integral_pi_two_mul (f g : α → ℝ) :
    ∫ τ : Fin 2 → α, f (τ 0) * g (τ 1) ∂(Measure.pi fun _ => ν) = (∫ a, f a ∂ν) * ∫ a, g a ∂ν := by
  have h := integral_fintype_prod_eq_prod (μ := fun _ : Fin 2 => ν) (𝕜 := ℝ) ![f, g]
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h

/-- The average of a product of functions of three replicas. -/
private theorem integral_pi_three_mul (f g e : α → ℝ) :
    ∫ τ : Fin 3 → α, f (τ 0) * g (τ 1) * e (τ 2) ∂(Measure.pi fun _ => ν) =
      (∫ a, f a ∂ν) * (∫ a, g a ∂ν) * ∫ a, e a ∂ν := by
  have h := integral_fintype_prod_eq_prod (μ := fun _ : Fin 3 => ν) (𝕜 := ℝ) ![f, g, e]
  simpa only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val] using h

variable [MeasurableSingletonClass α] [Finite α]

/-- The covariance of `f g` with `β f g` for one replica, when `f² = 1`. -/
private theorem integral_pi_one_mul_centred_sum_eq {f : α → ℝ} (hf : ∀ a, f a ^ 2 = 1) (g : α → ℝ)
    (β : ℝ) :
    ∫ τ : Unit → α, f (τ ()) * g (τ ()) * (∑ r, β * f (τ r) * g (τ r) - Fintype.card Unit *
        ∫ a, β * f a * g a ∂ν) ∂(Measure.pi fun _ => ν) =
      β * (∫ a, g a ^ 2 ∂ν - (∫ a, f a * g a ∂ν) ^ 2) := by
  rw [integral_pi_eval ν () (fun a => f a * g a * (∑ _r : Unit, β * f a * g a -
    Fintype.card Unit * ∫ a, β * f a * g a ∂ν)) (measurable_of_finite _).aestronglyMeasurable]
  simp only [Fintype.sum_unique, Fintype.card_unit, Nat.cast_one, one_mul, mul_assoc β,
    integral_const_mul]
  calc _ = ∫ a, β * g a ^ 2 - β * (∫ a, f a * g a ∂ν) * (f a * g a) ∂ν :=
        integral_congr_ae (.of_forall fun a => by
          linear_combination β * g a ^ 2 * hf a)
    _ = _ := by
        rw [integral_sub .of_finite .of_finite, integral_const_mul, integral_const_mul]
        ring

/-- The covariance of `f(σ¹) g(σ²)` with the sum of `β f g` over two replicas, when `f² = 1`. -/
private theorem integral_pi_two_mul_centred_sum_eq {f : α → ℝ} (hf : ∀ a, f a ^ 2 = 1) (g : α → ℝ)
    (β : ℝ) :
    ∫ τ : Fin 2 → α, f (τ 0) * g (τ 1) * (∑ r, β * f (τ r) * g (τ r) - Fintype.card (Fin 2) *
        ∫ a, β * f a * g a ∂ν) ∂(Measure.pi fun _ => ν) =
      β * ((∫ a, g a ∂ν) ^ 2 + (∫ a, f a ∂ν) * ∫ a, f a * g a ^ 2 ∂ν -
        2 * (∫ a, f a ∂ν) * (∫ a, g a ∂ν) * ∫ a, f a * g a ∂ν) := by
  simp only [Fin.sum_univ_two, Fintype.card_fin, Nat.cast_ofNat, mul_assoc β, integral_const_mul]
  calc _ = ∫ τ : Fin 2 → α, β * (g (τ 0) * g (τ 1)) + β * (f (τ 0) * (f (τ 1) * g (τ 1) ^ 2)) -
          2 * β * (∫ a, f a * g a ∂ν) * (f (τ 0) * g (τ 1)) ∂(Measure.pi fun _ => ν) :=
        integral_congr_ae (.of_forall fun τ => by
          linear_combination β * g (τ 0) * g (τ 1) * hf (τ 0))
    _ = _ := by
        rw [integral_sub .of_finite .of_finite, integral_add .of_finite .of_finite,
          integral_const_mul, integral_const_mul, integral_const_mul, integral_pi_two_mul,
          integral_pi_two_mul ν f (fun a => f a * g a ^ 2), integral_pi_two_mul]
        ring

end Replicas

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The magnetization `n_k(σ)` along the pattern `k` without the site `i₀`. -/
local notation "cavityMag[" a ", " i₀ ", " k "; " σ "]" =>
  hopfieldMagnetization (fun i j => a (i, j)) σ k -
    ((a (i₀, k) : ℤ) : ℝ) * ((σ i₀ : ℤ) : ℝ) / Fintype.card ι

omit [Fintype κ] in
/-- Averages of the magnetization without one site, in terms of the magnetization. -/
private theorem integral_magnetization_sub_entry_eq (ν : Measure (ι → ℤˣ)) [IsProbabilityMeasure ν]
    (a : ι × κ → ℤˣ) (i₀ : ι) (k : κ) :
    ∫ σ, ((σ i₀ : ℤ) : ℝ) * cavityMag[a, i₀, k; σ] ∂ν =
        ∫ σ, ((σ i₀ : ℤ) : ℝ) * hopfieldMagnetization (fun i j => a (i, j)) σ k ∂ν -
          ((a (i₀, k) : ℤ) : ℝ) / Fintype.card ι ∧
      ∫ σ, cavityMag[a, i₀, k; σ] ∂ν = ∫ σ, hopfieldMagnetization (fun i j => a (i, j)) σ k ∂ν -
          ((a (i₀, k) : ℤ) : ℝ) / Fintype.card ι * ∫ σ, ((σ i₀ : ℤ) : ℝ) ∂ν ∧
      ∫ σ, cavityMag[a, i₀, k; σ] ^ 2 ∂ν =
        ∫ σ, hopfieldMagnetization (fun i j => a (i, j)) σ k ^ 2 ∂ν -
          2 * ((a (i₀, k) : ℤ) : ℝ) / Fintype.card ι *
            ∫ σ, ((σ i₀ : ℤ) : ℝ) * hopfieldMagnetization (fun i j => a (i, j)) σ k ∂ν +
          (Fintype.card ι : ℝ)⁻¹ ^ 2 ∧
      ∫ σ, ((σ i₀ : ℤ) : ℝ) * cavityMag[a, i₀, k; σ] ^ 2 ∂ν =
        ∫ σ, ((σ i₀ : ℤ) : ℝ) * hopfieldMagnetization (fun i j => a (i, j)) σ k ^ 2 ∂ν -
          2 * ((a (i₀, k) : ℤ) : ℝ) / Fintype.card ι *
            ∫ σ, hopfieldMagnetization (fun i j => a (i, j)) σ k ∂ν +
          (Fintype.card ι : ℝ)⁻¹ ^ 2 * ∫ σ, ((σ i₀ : ℤ) : ℝ) ∂ν := by
  have hσ : ∀ σ : ι → ℤˣ, ((σ i₀ : ℤ) : ℝ) ^ 2 = 1 := fun σ => Int.units_cast_sq _
  have ha := Int.units_cast_sq (R := ℝ) (a (i₀, k))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← one_smul ℝ (((a (i₀, k) : ℤ) : ℝ) / Fintype.card ι), ← probReal_univ (μ := ν),
      ← integral_const, ← integral_sub .of_finite .of_finite]
    exact integral_congr_ae (.of_forall fun σ => by
      linear_combination -(((a (i₀, k) : ℤ) : ℝ) / Fintype.card ι) * hσ σ)
  · rw [← integral_const_mul, ← integral_sub .of_finite .of_finite]
    exact integral_congr_ae (.of_forall fun σ => by ring)
  · rw [← one_smul ℝ ((Fintype.card ι : ℝ)⁻¹ ^ 2), ← probReal_univ (μ := ν), ← integral_const,
      ← integral_const_mul, ← integral_sub .of_finite .of_finite,
      ← integral_add .of_finite .of_finite]
    exact integral_congr_ae (.of_forall fun σ => by
      linear_combination (Fintype.card ι : ℝ)⁻¹ ^ 2 * (((σ i₀ : ℤ) : ℝ) ^ 2 * ha + hσ σ))
  · rw [← integral_const_mul, ← integral_const_mul, ← integral_sub .of_finite .of_finite,
      ← integral_add .of_finite .of_finite]
    exact integral_congr_ae (.of_forall fun σ => by
      linear_combination ((Fintype.card ι : ℝ)⁻¹ ^ 2 * ((σ i₀ : ℤ) : ℝ) ^ 3) * ha +
        ((Fintype.card ι : ℝ)⁻¹ ^ 2 * ((σ i₀ : ℤ) : ℝ) -
          2 * ((a (i₀, k) : ℤ) : ℝ) * (Fintype.card ι : ℝ)⁻¹ *
            hopfieldMagnetization (fun i j => a (i, j)) σ k) * hσ σ)

variable [DecidableEq ι] [DecidableEq κ] {Q : Measure (ι × κ → ℤˣ)} [IsProbabilityMeasure Q]

/-- **Integration by parts for `𝔼 η_{i₀,k} ⟨σ_{i₀} m_k⟩`.** If the law `Q` of the pattern matrix is
invariant under resampling the entry `(i₀, k)` as a uniform sign, then
`𝔼 η_{i₀,k} ⟨σ_{i₀} m_k⟩ = 1 / N + β 𝔼 (⟨m_k²⟩ - ⟨σ_{i₀} m_k⟩²)` up to a constant times
`𝔼 ⟨n_k⁴⟩`. -/
theorem abs_integral_entry_mul_spin_mul_magnetization_sub_le (i₀ : ι) (k : κ)
    (hQ : ∀ G : (ι × κ → ℤˣ) → ℝ,
      ∫ a, ∫ u, G (update a (i₀, k) u) ∂uniformOn (Set.univ : Set ℤˣ) ∂Q = ∫ a, G a ∂Q)
    (β : ℝ) (h : ι → ℝ) :
    |∫ a, ((a (i₀, k) : ℤ) : ℝ) * ∫ σ, ((σ i₀ : ℤ) : ℝ) *
            hopfieldMagnetization (fun i j => a (i, j)) σ k
          ∂hopfieldGibbs[β, h, fun i j => a (i, j)] ∂Q - (Fintype.card ι : ℝ)⁻¹ -
        β * ∫ a, (∫ σ, hopfieldMagnetization (fun i j => a (i, j)) σ k ^ 2
            ∂hopfieldGibbs[β, h, fun i j => a (i, j)] -
          (∫ σ, ((σ i₀ : ℤ) : ℝ) * hopfieldMagnetization (fun i j => a (i, j)) σ k
            ∂hopfieldGibbs[β, h, fun i j => a (i, j)]) ^ 2) ∂Q| ≤
      7 * 2 ^ 7 * |β| ^ 3 * Real.exp (4 * |β|) *
        ∫ a, ∫ σ, cavityMag[a, i₀, k; σ] ^ 4 ∂hopfieldGibbs[β, h, fun i j => a (i, j)] ∂Q := by
  have hσ : ∀ σ : ι → ℤˣ, ((σ i₀ : ℤ) : ℝ) ^ 2 = 1 := fun σ => Int.units_cast_sq _
  have hprob : ∀ a : ι × κ → ℤˣ,
      IsProbabilityMeasure hopfieldGibbs[β, h, fun i j => a (i, j)] := fun a =>
    isProbabilityMeasure_tilted .of_finite
  have H := abs_integral_entry_mul_integral_hopfieldGibbs_sub_le (R := Unit) i₀ k hQ β h
    (Ψ := fun a τ => ((τ () i₀ : ℤ) : ℝ) * cavityMag[a, i₀, k; τ ()])
    (fun a u τ => by rw [hopfieldMagnetization_sub_entry_update]) (fun a τ => by
      rw [abs_mul, abs_unit_intCast, one_mul, Fintype.sum_unique])
  refine le_trans (le_of_eq ?_) (H.trans_eq (by norm_num))
  congr 2
  · rw [← one_smul ℝ (Fintype.card ι : ℝ)⁻¹, ← probReal_univ (μ := Q), ← integral_const,
      ← integral_sub .of_finite .of_finite]
    refine integral_congr_ae (.of_forall fun a => ?_)
    beta_reduce
    rw [integral_pi_eval _ () (fun σ => ((σ i₀ : ℤ) : ℝ) * cavityMag[a, i₀, k; σ])
      (measurable_of_finite _).aestronglyMeasurable, (integral_magnetization_sub_entry_eq _ _ _
          _).1]
    linear_combination (Fintype.card ι : ℝ)⁻¹ * Int.units_cast_sq (R := ℝ) (a (i₀, k))
  · rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun a => ?_)
    refine .trans ?_ (integral_pi_one_mul_centred_sum_eq _ hσ
      (fun σ => cavityMag[a, i₀, k; σ]) β).symm
    obtain ⟨e1, -, e2, -⟩ := integral_magnetization_sub_entry_eq
      hopfieldGibbs[β, h, fun i j => a (i, j)] a i₀ k
    rw [e1, e2]
    linear_combination (β * (Fintype.card ι : ℝ)⁻¹ ^ 2) * Int.units_cast_sq (R := ℝ) (a (i₀, k))

/-- **A crude bound.** For a function `Ψ` as in the integration by parts,
`|𝔼 η_{i₀,k} ⟨Ψ⟩|` is at most a constant times `𝔼 ⟨n_k²⟩`. -/
private theorem abs_integral_entry_mul_integral_hopfieldGibbs_le {R : Type*} [Fintype R] (i₀ : ι)
    (k : κ) (hQ : ∀ G : (ι × κ → ℤˣ) → ℝ,
      ∫ a, ∫ u, G (update a (i₀, k) u) ∂uniformOn (Set.univ : Set ℤˣ) ∂Q = ∫ a, G a ∂Q)
    (β : ℝ) (h : ι → ℝ) {Ψ : (ι × κ → ℤˣ) → (R → ι → ℤˣ) → ℝ}
    (hΨu : ∀ a u τ, Ψ (update a (i₀, k) u) τ = Ψ a τ)
    (hΨ : ∀ a τ, |Ψ a τ| ≤ ∑ r, |cavityMag[a, i₀, k; τ r]|) :
    |∫ a, ((a (i₀, k) : ℤ) : ℝ) *
        ∫ τ, Ψ a τ ∂(Measure.pi fun _ : R => hopfieldGibbs[β, h, fun i j => a (i, j)]) ∂Q| ≤
      (7 * (Fintype.card R + 1) ^ 7 * |β| ^ 3 * Real.exp (4 * |β|) + 2 * Fintype.card R ^ 2 * |β|) *
        ∫ a, ∫ σ, cavityMag[a, i₀, k; σ] ^ 2 ∂hopfieldGibbs[β, h, fun i j => a (i, j)] ∂Q := by
  have hprob : ∀ a : ι × κ → ℤˣ,
      IsProbabilityMeasure hopfieldGibbs[β, h, fun i j => a (i, j)] := fun a =>
    isProbabilityMeasure_tilted .of_finite
  have H := abs_integral_entry_mul_integral_hopfieldGibbs_sub_le i₀ k hQ β h hΨu hΨ
  have h4 : ∫ a, ∫ σ, cavityMag[a, i₀, k; σ] ^ 4 ∂hopfieldGibbs[β, h, fun i j => a (i, j)] ∂Q ≤
      ∫ a, ∫ σ, cavityMag[a, i₀, k; σ] ^ 2 ∂hopfieldGibbs[β, h, fun i j => a (i, j)] ∂Q :=
    integral_mono .of_finite .of_finite fun a => integral_mono .of_finite .of_finite fun σ => by
      have h1 := abs_hopfieldMagnetization_sub_entry_le_one a i₀ k σ
      have h2 := (sq_le_one_iff_abs_le_one _).2 h1
      nlinarith only [h2, sq_nonneg (cavityMag[a, i₀, k; σ])]
  have h5 := norm_integral_le_of_norm_le (μ := Q) (f := fun a => ∫ τ, Ψ a τ *
      (∑ r, β * ((τ r i₀ : ℤ) : ℝ) * cavityMag[a, i₀, k; τ r] -
        Fintype.card R * ∫ σ, β * ((σ i₀ : ℤ) : ℝ) * cavityMag[a, i₀, k; σ]
          ∂hopfieldGibbs[β, h, fun i j => a (i, j)])
      ∂(Measure.pi fun _ : R => hopfieldGibbs[β, h, fun i j => a (i, j)])) .of_finite
    (.of_forall fun a => abs_integral_pi_mul_sum_sub_le hopfieldGibbs[β, h, fun i j => a (i, j)]
      (U := fun σ => β * ((σ i₀ : ℤ) : ℝ) * cavityMag[a, i₀, k; σ])
      (g := fun σ => |cavityMag[a, i₀, k; σ]|) (abs_nonneg β)
      (fun σ => by rw [abs_mul, abs_mul, abs_unit_intCast, mul_one]) (hΨ a))
  simp only [sq_abs, integral_const_mul, Real.norm_eq_abs] at h5
  have h6 := mul_le_mul_of_nonneg_left h4 (by positivity :
    0 ≤ 7 * ((Fintype.card R : ℝ) + 1) ^ 7 * |β| ^ 3 * Real.exp (4 * |β|))
  have h7 := abs_sub_abs_le_abs_sub _ _ |>.trans H
  rw [add_mul]
  linarith only [h5, h6, h7]

omit [DecidableEq ι] [DecidableEq κ] in
/-- The entry `(i₀, k)` taken out of the magnetization in `𝔼 η ⟨σ⟩ ⟨m_k⟩`. -/
private theorem integral_entry_mul_spin_mul_magnetization_eq
    (i₀ : ι) (k : κ) (β : ℝ) (h : ι → ℝ) {s b : (ι × κ → ℤˣ) → ℝ}
    (hs : ∀ a, s a = ∫ σ, ((σ i₀ : ℤ) : ℝ) ∂hopfieldGibbs[β, h, fun i j => a (i, j)])
    (hb : ∀ a, b a = ∫ σ, cavityMag[a, i₀, k; σ] ∂hopfieldGibbs[β, h, fun i j => a (i, j)]) :
    ∫ a, ((a (i₀, k) : ℤ) : ℝ) * (s a *
        ∫ σ, hopfieldMagnetization (fun i j => a (i, j)) σ k
          ∂hopfieldGibbs[β, h, fun i j => a (i, j)]) ∂Q =
      ∫ a, ((a (i₀, k) : ℤ) : ℝ) * (s a * b a) ∂Q + (Fintype.card ι : ℝ)⁻¹ * ∫ a, s a ^ 2 ∂Q := by
  have hprob : ∀ a : ι × κ → ℤˣ,
      IsProbabilityMeasure hopfieldGibbs[β, h, fun i j => a (i, j)] := fun a =>
    isProbabilityMeasure_tilted .of_finite
  rw [← integral_const_mul, ← integral_add .of_finite .of_finite]
  refine integral_congr_ae (.of_forall fun a => ?_)
  have h1 := (integral_magnetization_sub_entry_eq hopfieldGibbs[β, h, fun i j => a (i, j)]
    a i₀ k).2.1
  beta_reduce
  rw [← hs, ← hb] at h1
  linear_combination (-((a (i₀, k) : ℤ) : ℝ) * s a) * h1 +
    (Fintype.card ι : ℝ)⁻¹ * s a ^ 2 * Int.units_cast_sq (R := ℝ) (a (i₀, k))

omit [DecidableEq ι] [DecidableEq κ] in
/-- The entry `(i₀, k)` taken out of the magnetizations in the main terms. -/
private theorem integral_cavity_terms_eq
    (i₀ : ι) (k : κ) (β : ℝ) (h : ι → ℝ) {s b A : (ι × κ → ℤˣ) → ℝ}
    (hs : ∀ a, s a = ∫ σ, ((σ i₀ : ℤ) : ℝ) ∂hopfieldGibbs[β, h, fun i j => a (i, j)])
    (hb : ∀ a, b a = ∫ σ, cavityMag[a, i₀, k; σ] ∂hopfieldGibbs[β, h, fun i j => a (i, j)])
    (hA : ∀ a, A a = ∫ σ, ((σ i₀ : ℤ) : ℝ) * cavityMag[a, i₀, k; σ]
      ∂hopfieldGibbs[β, h, fun i j => a (i, j)]) :
    β * ∫ a, ((∫ σ, hopfieldMagnetization (fun i j => a (i, j)) σ k
              ∂hopfieldGibbs[β, h, fun i j => a (i, j)]) ^ 2 +
            s a * ∫ σ, ((σ i₀ : ℤ) : ℝ) * hopfieldMagnetization (fun i j => a (i, j)) σ k ^ 2
                ∂hopfieldGibbs[β, h, fun i j => a (i, j)] -
            2 * s a * (∫ σ, hopfieldMagnetization (fun i j => a (i, j)) σ k
                ∂hopfieldGibbs[β, h, fun i j => a (i, j)]) *
              ∫ σ, ((σ i₀ : ℤ) : ℝ) * hopfieldMagnetization (fun i j => a (i, j)) σ k
                ∂hopfieldGibbs[β, h, fun i j => a (i, j)]) ∂Q =
      ∫ a, β * (b a ^ 2 + s a * ∫ σ, ((σ i₀ : ℤ) : ℝ) * cavityMag[a, i₀, k; σ] ^ 2
          ∂hopfieldGibbs[β, h, fun i j => a (i, j)] - 2 * s a * b a * A a) ∂Q +
        2 * β * (Fintype.card ι : ℝ)⁻¹ * (∫ a, ((a (i₀, k) : ℤ) : ℝ) * (s a * b a) ∂Q -
          ∫ a, ((a (i₀, k) : ℤ) : ℝ) * (s a * s a * A a) ∂Q) := by
  have hprob : ∀ a : ι × κ → ℤˣ,
      IsProbabilityMeasure hopfieldGibbs[β, h, fun i j => a (i, j)] := fun a =>
    isProbabilityMeasure_tilted .of_finite
  rw [← integral_sub .of_finite .of_finite, ← integral_const_mul, ← integral_const_mul,
    ← integral_add .of_finite .of_finite]
  refine integral_congr_ae (.of_forall fun a => ?_)
  obtain ⟨h1, h2, -, h4⟩ := integral_magnetization_sub_entry_eq
    hopfieldGibbs[β, h, fun i j => a (i, j)] a i₀ k
  simp only [hb, hA, h1, h2, h4, ← hs]
  linear_combination β * s a ^ 2 * (Fintype.card ι : ℝ)⁻¹ ^ 2 *
    Int.units_cast_sq (R := ℝ) (a (i₀, k))

omit [DecidableEq ι] in
/-- The comparison of constants in the error of the integration by parts for two replicas. -/
private theorem abs_two_mul_inv_card_mul_sub_le (β : ℝ) {Y D S : ℝ}
    (hY : |Y| ≤ (7 * (2 + 1) ^ 7 * |β| ^ 3 * Real.exp (4 * |β|) + 2 * 2 ^ 2 * |β|) * S)
    (hD : |D| ≤ (7 * (3 + 1) ^ 7 * |β| ^ 3 * Real.exp (4 * |β|) + 2 * 3 ^ 2 * |β|) * S) :
    |2 * β * (Fintype.card ι : ℝ)⁻¹ * (Y - D)| ≤ 2 * |β| * (7 * (3 ^ 7 + 4 ^ 7) * |β| ^ 3 *
      Real.exp (4 * |β|) + 26 * |β|) * (Fintype.card ι : ℝ)⁻¹ * S := by
  rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg (by positivity :
    (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹)]
  calc _ ≤ 2 * |β| * (Fintype.card ι : ℝ)⁻¹ * (|Y| + |D|) := by
        gcongr
        exact abs_sub _ _
    _ ≤ 2 * |β| * (Fintype.card ι : ℝ)⁻¹ *
        ((7 * (2 + 1) ^ 7 * |β| ^ 3 * Real.exp (4 * |β|) + 2 * 2 ^ 2 * |β|) * S +
          (7 * (3 + 1) ^ 7 * |β| ^ 3 * Real.exp (4 * |β|) + 2 * 3 ^ 2 * |β|) * S) := by gcongr
    _ = _ := by ring

/-- **Integration by parts for `𝔼 η_{i₀,k} ⟨σ_{i₀}⟩ ⟨m_k⟩`.** If the law `Q` of the pattern matrix
is invariant under resampling the entry `(i₀, k)` as a uniform sign, then
`𝔼 η_{i₀,k} ⟨σ_{i₀}⟩ ⟨m_k⟩` is equal to `𝔼 ⟨σ_{i₀}⟩² / N` plus `β 𝔼 (⟨m_k⟩² + ⟨σ_{i₀}⟩ ⟨σ_{i₀} m_k²⟩
- 2 ⟨σ_{i₀}⟩ ⟨m_k⟩ ⟨σ_{i₀} m_k⟩)`, up to a constant times `𝔼 ⟨n_k⁴⟩ + 𝔼 ⟨n_k²⟩ / N`. -/
theorem abs_integral_entry_mul_spin_mul_integral_magnetization_sub_le (i₀ : ι) (k : κ)
    (hQ : ∀ G : (ι × κ → ℤˣ) → ℝ,
      ∫ a, ∫ u, G (update a (i₀, k) u) ∂uniformOn (Set.univ : Set ℤˣ) ∂Q = ∫ a, G a ∂Q)
    (β : ℝ) (h : ι → ℝ) :
    |∫ a, ((a (i₀, k) : ℤ) : ℝ) *
            ((∫ σ, ((σ i₀ : ℤ) : ℝ) ∂hopfieldGibbs[β, h, fun i j => a (i, j)]) *
              ∫ σ, hopfieldMagnetization (fun i j => a (i, j)) σ k
                ∂hopfieldGibbs[β, h, fun i j => a (i, j)]) ∂Q -
          (Fintype.card ι : ℝ)⁻¹ *
            ∫ a, (∫ σ, ((σ i₀ : ℤ) : ℝ) ∂hopfieldGibbs[β, h, fun i j => a (i, j)]) ^ 2 ∂Q -
        β * ∫ a, ((∫ σ, hopfieldMagnetization (fun i j => a (i, j)) σ k
              ∂hopfieldGibbs[β, h, fun i j => a (i, j)]) ^ 2 +
            (∫ σ, ((σ i₀ : ℤ) : ℝ) ∂hopfieldGibbs[β, h, fun i j => a (i, j)]) *
              ∫ σ, ((σ i₀ : ℤ) : ℝ) * hopfieldMagnetization (fun i j => a (i, j)) σ k ^ 2
                ∂hopfieldGibbs[β, h, fun i j => a (i, j)] -
            2 * (∫ σ, ((σ i₀ : ℤ) : ℝ) ∂hopfieldGibbs[β, h, fun i j => a (i, j)]) *
              (∫ σ, hopfieldMagnetization (fun i j => a (i, j)) σ k
                ∂hopfieldGibbs[β, h, fun i j => a (i, j)]) *
              ∫ σ, ((σ i₀ : ℤ) : ℝ) * hopfieldMagnetization (fun i j => a (i, j)) σ k
                ∂hopfieldGibbs[β, h, fun i j => a (i, j)]) ∂Q| ≤
      7 * 3 ^ 7 * |β| ^ 3 * Real.exp (4 * |β|) *
          ∫ a, ∫ σ, cavityMag[a, i₀, k; σ] ^ 4 ∂hopfieldGibbs[β, h, fun i j => a (i, j)] ∂Q +
        2 * |β| * (7 * (3 ^ 7 + 4 ^ 7) * |β| ^ 3 * Real.exp (4 * |β|) + 26 * |β|) *
          (Fintype.card ι : ℝ)⁻¹ *
          ∫ a, ∫ σ, cavityMag[a, i₀, k; σ] ^ 2 ∂hopfieldGibbs[β, h, fun i j => a (i, j)] ∂Q := by
  have hσ : ∀ σ : ι → ℤˣ, ((σ i₀ : ℤ) : ℝ) ^ 2 = 1 := fun σ => Int.units_cast_sq _
  have hprob : ∀ a : ι × κ → ℤˣ,
      IsProbabilityMeasure hopfieldGibbs[β, h, fun i j => a (i, j)] := fun a =>
    isProbabilityMeasure_tilted .of_finite
  set s : (ι × κ → ℤˣ) → ℝ := fun a => ∫ σ, ((σ i₀ : ℤ) : ℝ) ∂hopfieldGibbs[β, h, fun i j =>
    a (i, j)]
  set b : (ι × κ → ℤˣ) → ℝ := fun a => ∫ σ, cavityMag[a, i₀, k; σ]
    ∂hopfieldGibbs[β, h, fun i j => a (i, j)]
  set A : (ι × κ → ℤˣ) → ℝ := fun a => ∫ σ, ((σ i₀ : ℤ) : ℝ) * cavityMag[a, i₀, k; σ]
    ∂hopfieldGibbs[β, h, fun i j => a (i, j)]
  have hu2 : ∀ (a : ι × κ → ℤˣ) (u : ℤˣ) (τ : Fin 2 → ι → ℤˣ),
      ((τ 0 i₀ : ℤ) : ℝ) * cavityMag[update a (i₀, k) u, i₀, k; τ 1] =
        ((τ 0 i₀ : ℤ) : ℝ) * cavityMag[a, i₀, k; τ 1] := fun a u τ => by
    rw [hopfieldMagnetization_sub_entry_update]
  have hb2 : ∀ (a : ι × κ → ℤˣ) (τ : Fin 2 → ι → ℤˣ),
      |((τ 0 i₀ : ℤ) : ℝ) * cavityMag[a, i₀, k; τ 1]| ≤ ∑ r, |cavityMag[a, i₀, k; τ r]| :=
    fun a τ => by
      rw [abs_mul, abs_unit_intCast, one_mul]
      exact Finset.single_le_sum (f := fun r => |cavityMag[a, i₀, k; τ r]|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ 1)
  have H := abs_integral_entry_mul_integral_hopfieldGibbs_sub_le (R := Fin 2) i₀ k hQ β h
    (Ψ := fun a τ => ((τ 0 i₀ : ℤ) : ℝ) * cavityMag[a, i₀, k; τ 1]) hu2 hb2
  have H2 := abs_integral_entry_mul_integral_hopfieldGibbs_le (R := Fin 2) i₀ k hQ β h
    (Ψ := fun a τ => ((τ 0 i₀ : ℤ) : ℝ) * cavityMag[a, i₀, k; τ 1]) hu2 hb2
  have H3 := abs_integral_entry_mul_integral_hopfieldGibbs_le (R := Fin 3) i₀ k hQ β h
    (Ψ := fun a τ => ((τ 0 i₀ : ℤ) : ℝ) * ((τ 1 i₀ : ℤ) : ℝ) *
      (((τ 2 i₀ : ℤ) : ℝ) * cavityMag[a, i₀, k; τ 2]))
    (fun a u τ => by rw [hopfieldMagnetization_sub_entry_update]) (fun a τ => by
      rw [abs_mul, abs_mul, abs_mul, abs_unit_intCast, abs_unit_intCast, abs_unit_intCast, one_mul,
        one_mul, one_mul]
      exact Finset.single_le_sum (f := fun r => |cavityMag[a, i₀, k; τ r]|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ 2))
  have e2 : ∀ a : ι × κ → ℤˣ, ∫ τ : Fin 2 → ι → ℤˣ, ((τ 0 i₀ : ℤ) : ℝ) * cavityMag[a, i₀, k; τ 1]
      ∂(Measure.pi fun _ => hopfieldGibbs[β, h, fun i j => a (i, j)]) = s a * b a := fun a =>
    integral_pi_two_mul _ (fun σ : ι → ℤˣ => ((σ i₀ : ℤ) : ℝ)) fun σ => cavityMag[a, i₀, k; σ]
  have e3 : ∀ a : ι × κ → ℤˣ, ∫ τ : Fin 3 → ι → ℤˣ, ((τ 0 i₀ : ℤ) : ℝ) * ((τ 1 i₀ : ℤ) : ℝ) *
      (((τ 2 i₀ : ℤ) : ℝ) * cavityMag[a, i₀, k; τ 2])
      ∂(Measure.pi fun _ => hopfieldGibbs[β, h, fun i j => a (i, j)]) = s a * s a * A a := fun a =>
    integral_pi_three_mul _ (fun σ : ι → ℤˣ => ((σ i₀ : ℤ) : ℝ)) (fun σ => ((σ i₀ : ℤ) : ℝ))
      fun σ => ((σ i₀ : ℤ) : ℝ) * cavityMag[a, i₀, k; σ]
  have e4 := fun a : ι × κ → ℤˣ => integral_pi_two_mul_centred_sum_eq
    hopfieldGibbs[β, h, fun i j => a (i, j)] hσ (fun σ => cavityMag[a, i₀, k; σ]) β
  simp only [e2, Fintype.card_fin, Nat.cast_ofNat] at H H2
  simp only [e3, Fintype.card_fin, Nat.cast_ofNat] at H3
  rw [integral_entry_mul_spin_mul_magnetization_eq i₀ k β h (fun _ => rfl) fun _ => rfl,
    integral_cavity_terms_eq i₀ k β h (s := s) (b := b) (A := A) (fun _ => rfl) (fun _ => rfl)
      fun _ => rfl, add_sub_cancel_right, ← integral_congr_ae (.of_forall e4)]
  rw [← sub_sub]
  exact (abs_sub _ _).trans (add_le_add (H.trans_eq (by norm_num))
    (abs_two_mul_inv_card_mul_sub_le β H2 H3))

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.GriffithsInequalities
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# A two-point comparison from a symmetry and the Griffiths inequalities

A ferromagnetic Ising model on any finite set of bonds, invariant (bonds taken without
orientation) under a relabelling `σ` of the
sites which fixes `a`: the square of the correlation of `a` and `x` is controlled by the correlation
of two sites `N` and `S` joined to `x` and to `σ x`. On the dual cylinder of the planar model, with
`N` and `S` the two poles, this compares a correlation in the bulk with the one which the duality of
Kramers and Wannier turns into a seam. Spins are elements of `ZMod 2`, as in `KramersWannier.lean`.
The argument uses no source: it is the second Griffiths inequality and the symmetry.
-/

public section

open Finset Real MeasureTheory

namespace Ising

variable {W E : Type*} [Fintype W] [Fintype E] [DecidableEq W]

/-- The sign `(-1) ^ b` of `b : ZMod 2`. -/
local notation "sgn" => AddChar.zmodChar 2 (neg_one_sq (R := ℝ))

/-- The correlation of the spins at `u` and `v` for the bonds `d` with couplings `K`. -/
local notation "⟪" d ", " K "; " u ", " v "⟫" =>
  (∑ w : W → ZMod 2,
      sgn (w u + w v) * exp (∑ e, K e * sgn (w (Prod.fst (d e)) + w (Prod.snd (d e))))) /
    ∑ w : W → ZMod 2, exp (∑ e, K e * sgn (w (Prod.fst (d e)) + w (Prod.snd (d e))))

/-- A symmetry of the bonds and their couplings preserves correlations. -/
theorem correlation_comp_equiv (d : E → W × W) (K : E → ℝ) (σ : W ≃ W) (τ : E ≃ E)
   
    (hd : ∀ e, s((d (τ e)).1, (d (τ e)).2) = s(σ (d e).1, σ (d e).2)) (hK : ∀ e, K (τ e) = K e)
    (u v : W) :
    ⟪d, K; σ u, σ v⟫ = ⟪d, K; u, v⟫ := by
  have henergy (w : W → ZMod 2) :
      ∑ e, K e * sgn (w (σ (d e).1) + w (σ (d e).2)) =
        ∑ e, K e * sgn (w (d e).1 + w (d e).2) := by
    conv_rhs => rw [← τ.sum_comp]
    refine sum_congr rfl fun e _ ↦ ?_
    obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := Sym2.eq_iff.1 (hd e)
    · rw [hK, h₁, h₂]
    · rw [hK, h₁, h₂, add_comm (w (σ (d e).2))]
  have hsum (F : (W → ZMod 2) → ℝ) : ∑ w : W → ZMod 2, F (w ∘ σ) = ∑ w, F w :=
    (Equiv.arrowCongr σ.symm (Equiv.refl (ZMod 2))).sum_comp F
  congr 1
  conv_rhs => rw [← hsum]
  exact sum_congr rfl fun w _ ↦ by simp only [Function.comp_apply, henergy]

/-- The character of the pair `u, v`, with values in `ℤˣ`. -/
local notation "ψ⟦" u ", " v "⟧" =>
  AddChar.toMonoidHom (AddChar.compAddMonoidHom (AddChar.zmodChar 2 (neg_one_sq (R := ℤˣ)))
    (Pi.evalAddMonoidHom (fun _ ↦ ZMod 2) u + Pi.evalAddMonoidHom (fun _ ↦ ZMod 2) v))

omit [Fintype W] [DecidableEq W] in
private lemma cast_pairChar (u v : W) (w : Multiplicative (W → ZMod 2)) :
    ((ψ⟦u, v⟧ w : ℤ) : ℝ) = sgn (w.toAdd u + w.toAdd v) := by
  change ((((-1 : ℤˣ) ^ (w.toAdd u + w.toAdd v).val : ℤˣ) : ℤ) : ℝ) =
    (-1 : ℝ) ^ (w.toAdd u + w.toAdd v).val
  push_cast
  rfl

/-- The correlation is the mean of the pair character in the Gibbs measure. -/
private lemma correlation_eq_integral [MeasurableSpace (Multiplicative (W → ZMod 2))]
    [MeasurableSingletonClass (Multiplicative (W → ZMod 2))] (d : E → W × W) (K : E → ℝ) (u v : W) :
    ⟪d, K; u, v⟫ = ∫ w, ((ψ⟦u, v⟧ w : ℤ) : ℝ) ∂Measure.count.tilted
      (fun w ↦ ∑ e, K e * ((ψ⟦(d e).1, (d e).2⟧ w : ℤ) : ℝ)) := by
  simp only [cast_pairChar]
  rw [integral_tilted, integral_count, sum_div]
  simp only [integral_count, smul_eq_mul, div_mul_eq_mul_div]
  rw [← Multiplicative.ofAdd.sum_comp]
  simp only [toAdd_ofAdd, mul_comm (exp _), ← Multiplicative.ofAdd.sum_comp
    (fun w : Multiplicative (W → ZMod 2) ↦
      exp (∑ e, K e * sgn (w.toAdd (d e).1 + w.toAdd (d e).2)))]

/-- With nonnegative couplings, correlations are nonnegative (the first Griffiths inequality). -/
theorem correlation_nonneg (d : E → W × W) {K : E → ℝ} (hK0 : ∀ e, 0 ≤ K e) (u v : W) :
    0 ≤ ⟪d, K; u, v⟫ := by
  let _ : MeasurableSpace (Multiplicative (W → ZMod 2)) := ⊤
  rw [correlation_eq_integral, integral_tilted_character]
  exact div_nonneg (integral_character_mul_exp_nonneg (ψ := ψ⟦u, v⟧)
      (χ := fun e ↦ ψ⟦(d e).1, (d e).2⟧) .of_discrete (fun _ ↦ .of_discrete) hK0)
    (integral_nonneg fun _ ↦ (exp_pos _).le)

/-- The two ends of a bond are at least as correlated as if the bond were alone. -/
theorem tanh_le_correlation (d : E → W × W) {K : E → ℝ} (hK0 : ∀ e, 0 ≤ K e) {e : E} {u v : W}
    (he : d e = (u, v)) (huv : u ≠ v) : tanh (K e) ≤ ⟪d, K; u, v⟫ := by
  let _ : MeasurableSpace (Multiplicative (W → ZMod 2)) := ⊤
  have h1 : ψ⟦(d e).1, (d e).2⟧ ≠ 1 := fun h ↦ by
    have h2 := congrArg (fun z : ℤˣ ↦ ((z : ℤ) : ℝ))
      (DFunLike.congr_fun h (.ofAdd (Pi.single u 1)))
    rw [cast_pairChar] at h2
    norm_num [he, huv.symm, AddChar.zmodChar_apply, ZMod.val_one] at h2
  have h := tanh_le_integral_tilted_character (μ := Measure.count)
    (χ := fun e ↦ ψ⟦(d e).1, (d e).2⟧) (fun _ ↦ .of_discrete) hK0 h1
  rw [correlation_eq_integral]
  simpa only [he] using h

/-- The product of the correlations along a path `N, x, a, y, S` is at most the correlation of its
ends. -/
private lemma prod_correlation_path_le (d : E → W × W) {K : E → ℝ} (hK0 : ∀ e, 0 ≤ K e)
    (N x a y S : W) :
    ⟪d, K; N, x⟫ * ⟪d, K; x, a⟫ * ⟪d, K; a, y⟫ * ⟪d, K; y, S⟫ ≤ ⟪d, K; N, S⟫ := by
  let _ : MeasurableSpace (Multiplicative (W → ZMod 2)) := ⊤
  have hprod : ∏ i, ![ψ⟦N, x⟧, ψ⟦x, a⟧, ψ⟦a, y⟧, ψ⟦y, S⟧] i = ψ⟦N, S⟧ := by
    refine MonoidHom.ext fun w ↦ ?_
    have htel (p q r s t : ZMod 2) :
        (p + q) + (q + r) + (r + s) + (s + t) = p + t := by revert p q r s t; decide
    simp only [Fin.prod_univ_four, Matrix.cons_val, mul_apply, AddChar.toMonoidHom_apply,
      AddChar.compAddMonoidHom_apply, add_apply, Pi.evalAddMonoidHom_apply,
      ← AddChar.map_add_eq_mul]
    rw [← htel (w.toAdd N) (w.toAdd x) (w.toAdd a) (w.toAdd y) (w.toAdd S)]
  have h := prod_integral_tilted_character_le (μ := Measure.count)
    (χ := fun e ↦ ψ⟦(d e).1, (d e).2⟧) (K := K) (ψ := ![ψ⟦N, x⟧, ψ⟦x, a⟧, ψ⟦a, y⟧, ψ⟦y, S⟧])
    univ (fun _ ↦ .of_discrete) (fun _ ↦ .of_discrete) hK0
  rw [hprod, Fin.prod_univ_four] at h
  simpa only [Matrix.cons_val, ← correlation_eq_integral] using h

/-- **The reflection comparison**: if `σ` is a symmetry fixing `a`, the bond `e₁` joins `N` to `x`
and the bond `e₂` joins `σ x` to `S`, then
`tanh (K e₁) * tanh (K e₂) * ⟨σ_a σ_x⟩² ≤ ⟨σ_N σ_S⟩`. -/
theorem tanh_mul_tanh_mul_sq_correlation_le (d : E → W × W) {K : E → ℝ} (hK0 : ∀ e, 0 ≤ K e)
    (σ : W ≃ W) (τ : E ≃ E) (hd : ∀ e, s((d (τ e)).1, (d (τ e)).2) = s(σ (d e).1, σ (d e).2))
    (hK : ∀ e, K (τ e) = K e) {a x N S : W} (ha : σ a = a) {e₁ e₂ : E} (h₁ : d e₁ = (N, x))
    (h₂ : d e₂ = (σ x, S)) (hN : N ≠ x) (hS : σ x ≠ S) :
    tanh (K e₁) * tanh (K e₂) * ⟪d, K; a, x⟫ ^ 2 ≤ ⟪d, K; N, S⟫ := by
  have hax : ⟪d, K; a, σ x⟫ = ⟪d, K; a, x⟫ := by
    have h := correlation_comp_equiv d K σ τ hd hK a x
    rwa [ha] at h
  have hsymm : ⟪d, K; x, a⟫ = ⟪d, K; a, x⟫ := by simp only [add_comm]
  have hpath := prod_correlation_path_le d hK0 N x a (σ x) S
  rw [hsymm, hax] at hpath
  have h0 := correlation_nonneg d hK0 a x
  have ht (e : E) : 0 ≤ tanh (K e) := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_nonneg (sinh_nonneg_iff.2 (hK0 e)) (cosh_pos _).le
  have h1 := tanh_le_correlation d hK0 h₁ hN
  have h2 := tanh_le_correlation d hK0 h₂ hS
  refine le_trans ?_ hpath
  calc tanh (K e₁) * tanh (K e₂) * ⟪d, K; a, x⟫ ^ 2
      = tanh (K e₁) * ⟪d, K; a, x⟫ * ⟪d, K; a, x⟫ * tanh (K e₂) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 h0) h0) h2 (ht e₂)
      (mul_nonneg (mul_nonneg ((ht e₁).trans h1) h0) h0)

end Ising

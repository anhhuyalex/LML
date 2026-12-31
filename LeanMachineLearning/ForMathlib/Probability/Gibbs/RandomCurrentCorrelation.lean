/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.GriffithsInequalities
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IBPLinear
public import Mathlib.Analysis.Calculus.Deriv.Prod
import LeanMachineLearning.ForMathlib.Probability.Gibbs.RandomCurrent
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Pi.Interval
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Correlations as ratios of sums over random currents

A correlation of a character is the ratio `Z ψ / Z 1` of two sums over currents. With nonnegative
couplings, Griffiths' inequality then says that leaving out edges decreases this ratio. Combined
with the factorization of double currents, this gives the two claims in Duminil-Copin and Tassion's
proof of their differential inequality, for arbitrary characters.

## Main results

* `MeasureTheory.integral_tilted_count_pin`: an invariant model is the model with one spin pinned.
* `MeasureTheory.Current.integral_tilted_count_character`: a correlation as a ratio of sums over
  currents.
* `MeasureTheory.Current.hasDerivAt_integral_tilted_character`: the derivative of a correlation
  along a line of couplings.
* `MeasureTheory.Current.tsum_current_subset_mul_le`: leaving out edges decreases a correlation.
* `MeasureTheory.Current.tsum_pair_mul_tsum_le`: removing a source on one side of a factorized
  double current.
* `MeasureTheory.Current.tsum_pair_mul_tsum_eq`: replacing a source on one side by the correlation
  on that side.
* `MeasureTheory.Current.integral_tilted_count_character_le_sum_boundary`: the Simon–Lieb
  inequality.

## References

* H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
  percolation and the Ising model*, Comm. Math. Phys. 343 (2016), 725–745, proof of Lemma 2.6,
  Claims 1 and 2.
-/

public section

open Finset Real
open scoped Nat

namespace MeasureTheory.Current

variable {X E : Type*} [Group X] [Finite X] [DecidableEq (X →* ℤˣ)] [Fintype E]
  (χ : E → X →* ℤˣ) (J : E → ℝ)

/-- The source of a current. -/
local notation "∂ " n:max => ∏ e, χ e ^ (n : E → ℕ) e

/-- The weight of a current. -/
local notation "w " n:max => ∏ e, J e ^ (n : E → ℕ) e / ((n : E → ℕ) e)!

/-- The sum of the weights of the currents with source `ψ`. -/
local notation "Z " ψ:max => ∑' n : E → ℕ, ite (Eq (∂ n) ψ) (w n) 0

omit [Finite X] in
/-- The sum over the configurations of a character against the Boltzmann factor. -/
private lemma sum_character_mul_exp [Fintype X] (ψ : X →* ℤˣ) :
    ∑ x, ((ψ x : ℤ) : ℝ) * exp (∑ e, J e * ((χ e x : ℤ) : ℝ)) = Fintype.card X * Z ψ := by
  rw [← (hasSum_current χ J ψ).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  split_ifs <;> simp

/-- The sum over the currents without sources is positive. -/
theorem tsum_current_one_pos : 0 < Z 1 := by
  have := Fintype.ofFinite X
  have h := sum_character_mul_exp χ J 1
  simp only [one_apply, Units.val_one, Int.cast_one, one_mul] at h
  have h0 : 0 < ∑ x : X, exp (∑ e, J e * ((χ e x : ℤ) : ℝ)) :=
    sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty
  rw [h] at h0
  exact pos_of_mul_pos_right h0 (Nat.cast_nonneg _)

/-- **A correlation as a ratio of sums over currents.** -/
theorem integral_tilted_count_character [MeasurableSpace X] [MeasurableSingletonClass X]
    (ψ : X →* ℤˣ) :
    ∫ x, ((ψ x : ℤ) : ℝ) ∂Measure.count.tilted (fun x ↦ ∑ e, J e * ((χ e x : ℤ) : ℝ)) =
      (Z ψ) / Z 1 := by
  have := Fintype.ofFinite X
  have h1 := sum_character_mul_exp χ J 1
  simp only [one_apply, Units.val_one, Int.cast_one, one_mul] at h1
  have hc : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [integral_tilted, integral_count, smul_eq_mul]
  rw [h1, ← mul_div_mul_left (Z ψ) (Z 1) hc, ← sum_character_mul_exp χ J ψ, sum_div]
  exact sum_congr rfl fun x _ ↦ by ring

omit [DecidableEq (X →* ℤˣ)] in
/-- **The derivative of a correlation along the couplings** `J + t J'` is the sum of the truncated
correlations with the characters `χ e`, weighted by `J'`. -/
theorem hasDerivAt_integral_tilted_character [MeasurableSpace X] [MeasurableSingletonClass X]
    (J' : E → ℝ) (ψ : X →* ℤˣ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∫ x, ((ψ x : ℤ) : ℝ)
        ∂Measure.count.tilted (fun x ↦ ∑ e, (J e + s * J' e) * ((χ e x : ℤ) : ℝ)))
      (∑ e, J' e *
        (∫ x, (((χ e * ψ) x : ℤ) : ℝ)
            ∂Measure.count.tilted (fun x ↦ ∑ e, (J e + t * J' e) * ((χ e x : ℤ) : ℝ)) -
          (∫ x, ((ψ x : ℤ) : ℝ)
              ∂Measure.count.tilted (fun x ↦ ∑ e, (J e + t * J' e) * ((χ e x : ℤ) : ℝ))) *
            ∫ x, ((χ e x : ℤ) : ℝ)
              ∂Measure.count.tilted (fun x ↦ ∑ e, (J e + t * J' e) * ((χ e x : ℤ) : ℝ)))) t := by
  have := Fintype.ofFinite X
  have hz : HasDerivAt (fun s : ℝ ↦ fun e ↦ J e + s * J' e) J' t := hasDerivAt_pi.2 fun e ↦ by
    simpa using ((hasDerivAt_id t).mul_const (J' e)).const_add (J e)
  have h := MeasureTheory.hasDerivAt_integral_tilted_linear_path (μ := Measure.count)
    (D := fun _ : X ↦ 0) (Y := fun x ↦ ((ψ x : ℤ) : ℝ))
    (X := fun (e : E) x ↦ ((χ e x : ℤ) : ℝ)) (Eb := 0) (B := 1) (M := 1) measurable_const
    (fun _ ↦ measurable_of_finite _) (measurable_of_finite _) (by simp)
    (fun e x ↦ by rcases Int.units_eq_one_or (χ e x) with h | h <;> simp [h])
    (fun x ↦ by rcases Int.units_eq_one_or (ψ x) with h | h <;> simp [h]) hz
  have hmul (e : E) (x : X) : ((ψ x : ℤ) : ℝ) * ((χ e x : ℤ) : ℝ) =
      (((χ e * ψ) x : ℤˣ) : ℤ) := by
    rw [mul_apply, Units.val_mul, Int.cast_mul, mul_comm]
  simpa only [zero_add, hmul] using h

/-- **Leaving out edges decreases a correlation**, if the couplings are nonnegative (Griffiths). -/
theorem tsum_current_subset_mul_le (hJ : ∀ e, 0 ≤ J e) (A : Finset E) (ψ : X →* ℤˣ) :
    (∑' m : A → ℕ, if ∏ a : A, χ a ^ m a = ψ then ∏ a : A, J a ^ m a / (m a)! else 0) * (Z 1) ≤
      (Z ψ) *
        ∑' m : A → ℕ, if ∏ a : A, χ a ^ m a = 1 then ∏ a : A, J a ^ m a / (m a)! else 0 := by
  classical
  let _ : MeasurableSpace X := ⊤
  have hfun : (fun x ↦ ∑ a : A, J a * ((χ a x : ℤ) : ℝ)) =
      fun x ↦ ∑ e, (if e ∈ A then J e else 0) * ((χ e x : ℤ) : ℝ) := funext fun x ↦ by
    simp only [ite_mul, zero_mul, sum_ite_mem, univ_inter]
    exact sum_coe_sort A fun e ↦ J e * ((χ e x : ℤ) : ℝ)
  have h := (le_abs_self _).trans <| abs_integral_tilted_character_le (μ := Measure.count)
    (χ := χ) (K := J) (K' := fun e ↦ if e ∈ A then J e else 0) (ψ := ψ)
    (measurable_of_finite _) (fun _ ↦ measurable_of_finite _) fun e ↦ by
      split_ifs
      · exact (abs_of_nonneg (hJ e)).le
      · simpa using hJ e
  rw [← hfun, integral_tilted_count_character (fun a : A ↦ χ a) (fun a : A ↦ J a),
    integral_tilted_count_character χ J,
    div_le_div_iff₀ (tsum_current_one_pos _ _) (tsum_current_one_pos χ J)] at h
  exact h

section TwoSides

variable [DecidableEq E] {A B : Finset E} (hAB : Disjoint A B) {H K : Subgroup (X →* ℤˣ)}
  (hH : ∀ a ∈ A, χ a ∈ H) (hK : ∀ b ∈ B, χ b ∈ K) (hHK : Disjoint H K) {α β : X →* ℤˣ}
  (hα : α ∈ H) (hβ : β ∈ K) {F : (E → ℕ) → ℝ} {C : ℝ} (hF : ∀ n, |F n| ≤ C)
  (hsupp : ∀ n, F n ≠ 0 → ∀ e ∉ A ∪ B, n e = 0)
  (hdep : ∀ n n', (∀ e ∉ A, n e = n' e) → F n = F n')

/-- The double current with sources `ψ₁`, `ψ₂` weighted by `F`. -/
local notation "T " ψ₁:max ψ₂:max => ∑' p : (E → ℕ) × (E → ℕ),
  ite (And (Eq (∂ (Prod.fst p)) ψ₁) (Eq (∂ (Prod.snd p)) ψ₂))
    ((w (Prod.fst p)) * (w (Prod.snd p)) * F (HAdd.hAdd (Prod.fst p) (Prod.snd p))) 0

include hAB hH hK hHK hα hβ hF hsupp hdep

omit [Finite X] in
/-- **Replacing a source by a correlation** (Claim 2): a source `α` on the side which `F` does not
see contributes the factor `Z_A α / Z_A 1`. -/
theorem tsum_pair_mul_tsum_eq :
    (T (α * β) 1) *
        (∑' m : A → ℕ, if ∏ a : A, χ a ^ m a = 1 then ∏ a : A, J a ^ m a / (m a)! else 0) =
      (T β 1) *
        ∑' m : A → ℕ, if ∏ a : A, χ a ^ m a = α then ∏ a : A, J a ^ m a / (m a)! else 0 := by
  have h1 := tsum_pair_eq_mul_of_disjoint χ J hAB hH hK hHK hα (one_mem H) hβ (one_mem K) hF
    hsupp hdep
  have h2 := tsum_pair_eq_mul_of_disjoint χ J hAB hH hK hHK (one_mem H) (one_mem H) hβ
    (one_mem K) hF hsupp hdep
  simp only [one_mul] at h1 h2
  rw [h1, h2]
  ring

/-- **Removing a source** (Claim 1): with nonnegative couplings, the source `α` of the second
current costs at most the correlation of `α`. -/
theorem tsum_pair_mul_tsum_le (hJ : ∀ e, 0 ≤ J e) (hF0 : ∀ n, 0 ≤ F n) :
    (T (α * β) α) * (Z 1) ≤ (T (α * β) 1) * Z α := by
  have h1 := tsum_pair_eq_mul_of_disjoint χ J hAB hH hK hHK hα hα hβ (one_mem K) hF hsupp hdep
  have h2 := tsum_pair_eq_mul_of_disjoint χ J hAB hH hK hHK hα (one_mem H) hβ (one_mem K) hF
    hsupp hdep
  simp only [mul_one] at h1 h2
  have hmono := tsum_current_subset_mul_le χ J hJ A α
  have hZA := tsum_current_one_pos (fun a : A ↦ χ a) (fun a : A ↦ J a)
  have hT : 0 ≤ T (α * β) 1 := tsum_current_pair_nonneg J hJ _ hF0
  have hex : (T (α * β) α) *
        (∑' m : A → ℕ, if ∏ a : A, χ a ^ m a = 1 then ∏ a : A, J a ^ m a / (m a)! else 0) =
      (T (α * β) 1) *
        ∑' m : A → ℕ, if ∏ a : A, χ a ^ m a = α then ∏ a : A, J a ^ m a / (m a)! else 0 := by
    rw [h1, h2]
    ring
  refine le_of_mul_le_mul_right ?_ hZA
  calc (T (α * β) α) * (Z 1) *
        (∑' m : A → ℕ, if ∏ a : A, χ a ^ m a = 1 then ∏ a : A, J a ^ m a / (m a)! else 0)
      = (T (α * β) 1) * ((∑' m : A → ℕ,
          if ∏ a : A, χ a ^ m a = α then ∏ a : A, J a ^ m a / (m a)! else 0) * Z 1) := by
        rw [mul_right_comm, hex, mul_assoc]
    _ ≤ _ := by
      rw [mul_assoc (T (α * β) 1)]
      exact mul_le_mul_of_nonneg_left hmono hT

end TwoSides

omit [Finite X] [DecidableEq (X →* ℤˣ)] in
/-- Switching off the couplings outside `A` keeps the currents on `A`. -/
private lemma weight_restrict [DecidableEq E] (A : Finset E) (n : E → ℕ) :
    ∏ e, (if e ∈ A then J e else 0) ^ n e / (n e)! = if ∀ e ∉ A, n e = 0 then w n else 0 := by
  split_ifs with h
  · refine prod_congr rfl fun e _ ↦ ?_
    by_cases he : e ∈ A
    · rw [ite_eq_left he]
    · rw [h e he, pow_zero, pow_zero]
  · push Not at h
    obtain ⟨e, he, hn⟩ := h
    refine prod_eq_zero (mem_univ e) ?_
    rw [ite_eq_right he, zero_pow hn, zero_div]

omit [DecidableEq (X →* ℤˣ)] in
/-- **The Simon–Lieb inequality** for `±1` characters. Let `A` be a set of edges and `e i`, `i ∈ B`,
edges outside `A`. Suppose that for every current `n` with source `ψ`, the current `n` uses one of
the edges `e i` such that `n` has a sub-current on `A` with source `τ i`. Then the mean of `ψ` is
at most `∑_{i ∈ B} J (e i) ⟨τ i⟩_A ⟨ψ χ (e i) τ i⟩`, where `⟨·⟩_A` keeps the couplings of `A`. -/
theorem integral_tilted_count_character_le_sum_boundary [MeasurableSpace X]
    [MeasurableSingletonClass X] [DecidableEq E] (hJ : ∀ e, 0 ≤ J e) {ι : Type*} {A : Finset E}
    {B : Finset ι} {e : ι → E} (hB : ∀ i ∈ B, e i ∉ A) (ψ : X →* ℤˣ) (τ : ι → X →* ℤˣ)
    (h : ∀ n : E → ℕ, (∂ n) = ψ → ∃ i ∈ B, n (e i) ≠ 0 ∧
      ∃ k ∈ Iic fun e' ↦ if e' ∈ A then n e' else 0, (∂ k) = τ i) :
    ∫ x, ((ψ x : ℤ) : ℝ) ∂Measure.count.tilted (fun x ↦ ∑ e, J e * ((χ e x : ℤ) : ℝ)) ≤
      ∑ i ∈ B, J (e i) *
        (∫ x, ((τ i x : ℤ) : ℝ) ∂Measure.count.tilted
          (fun x ↦ ∑ e, (if e ∈ A then J e else 0) * ((χ e x : ℤ) : ℝ))) *
        ∫ x, (((ψ * χ (e i) * τ i) x : ℤ) : ℝ)
          ∂Measure.count.tilted (fun x ↦ ∑ e, J e * ((χ e x : ℤ) : ℝ)) := by
  classical
  have hZA (ρ : X →* ℤˣ) :
      (∑' n : E → ℕ, if (∂ n) = ρ then ∏ e, (if e ∈ A then J e else 0) ^ n e / (n e)! else 0) =
        ∑' n : E → ℕ, if (∂ n) = ρ ∧ ∀ e ∉ A, n e = 0 then w n else 0 :=
    tsum_congr fun n ↦ by rw [weight_restrict, ite_and]
  have key := tsum_current_mul_le_sum_boundary χ J hJ hB ψ τ fun n m hn _ _ ↦ by
    obtain ⟨i, hi, hne, k, hk, hk'⟩ := h n hn
    refine ⟨i, hi, hne, k, mem_Iic.2 ((mem_Iic.1 hk).trans fun e' ↦ ?_), hk'⟩
    by_cases he : e' ∈ A <;> simp [he]
  have hZ := tsum_current_one_pos χ J
  have hZ' := tsum_current_one_pos χ fun e ↦ if e ∈ A then J e else 0
  simp only [← hZA] at key
  rw [← le_div_iff₀ hZ', sum_div] at key
  simp only [integral_tilted_count_character]
  rw [div_le_iff₀ hZ, sum_mul]
  refine key.trans_eq (sum_congr rfl fun i _ ↦ ?_)
  field_simp

end MeasureTheory.Current

namespace MeasureTheory

/-- **Pinning one site.** For spins in a finite group `M` and functions `f` and `H` that are
invariant under multiplying every spin by the same element, the Gibbs average of `f` is that of
the model in which the spin at `w` equals `1`. -/
theorem integral_tilted_count_pin {V M : Type*} [Finite V] [DecidableEq V] [Group M] [Finite M]
    [MeasurableSpace M] [MeasurableSingletonClass M] (w : V) (f H : (V → M) → ℝ)
    (hf : ∀ x s, f (fun a ↦ x a * s) = f x) (hH : ∀ x s, H (fun a ↦ x a * s) = H x) :
    ∫ x, f x ∂Measure.count.tilted H =
      ∫ y : {a // a ≠ w} → M, f (fun a ↦ if h : a = w then 1 else y ⟨a, h⟩)
        ∂Measure.count.tilted (fun y ↦ H fun a ↦ if h : a = w then 1 else y ⟨a, h⟩) := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite M
  set ext : ({a // a ≠ w} → M) → V → M := fun y a ↦ if h : a = w then 1 else y ⟨a, h⟩ with hext
  set e : M × ({a // a ≠ w} → M) ≃ (V → M) :=
    { toFun := fun p a ↦ ext p.2 a * p.1
      invFun := fun x ↦ (x w, fun a ↦ x a * (x w)⁻¹)
      left_inv := fun p ↦ Prod.ext (by simp [hext]) <| funext fun a ↦ by simp [hext, a.property]
      right_inv := fun x ↦ funext fun a ↦ by
        by_cases h : a = w
        · simp [hext, h]
        · simp [hext, h] } with he
  have key (g : (V → M) → ℝ) (hg : ∀ x s, g (fun a ↦ x a * s) = g x) :
      ∑ x, g x = Fintype.card M * ∑ y, g (ext y) := by
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp [he, hg]
  have hc : (Fintype.card M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hZ : ∑ x, exp (H x) = Fintype.card M * ∑ y, exp (H (ext y)) :=
    key (fun x ↦ exp (H x)) fun x s ↦ by rw [hH]
  have hN : ∑ x, exp (H x) * f x = Fintype.card M * ∑ y, exp (H (ext y)) * f (ext y) :=
    key (fun x ↦ exp (H x) * f x) fun x s ↦ by rw [hH, hf]
  simp only [integral_tilted, integral_count, smul_eq_mul, div_mul_eq_mul_div, ← sum_div]
  rw [hN, hZ, mul_div_mul_left _ _ hc]

end MeasureTheory

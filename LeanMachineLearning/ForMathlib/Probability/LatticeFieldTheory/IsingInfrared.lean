/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.InfraredBound
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units

/-!
# The infrared bound for the Ising model

On a Cayley graph of a finite abelian group `G` with enough reflections, the infrared bound
controls every Fourier component of the Ising spins except the constant one. By Fourier analysis
this bounds the second moment of the magnetization of any set of sites `A` by the second moment of
the total magnetization, scaled by `(|A| / |G|)²`, plus a sum of `|∑_{a ∈ A} χ a|² / λ(χ)` over
the nontrivial characters.

## Main results

* `AddChar.sum_sum_sub_eq_sum_norm_sq_mul`: a translation-invariant kernel summed over a set, in
  Fourier variables.
* `TauCeti.integral_sq_sum_spin_le_of_bondReflection`: the bound for the magnetization of `A`.

## References

* J. Fröhlich, B. Simon, T. Spencer, *Infrared bounds, phase transitions and continuous symmetry
  breaking*, Comm. Math. Phys. 50 (1976), 79-95.
* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press, 2017, Chapter 10.
-/

public section

open MeasureTheory Real Finset SimpleGraph
open scoped InnerProductSpace ComplexConjugate

namespace AddChar

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **The quadratic form of a translation-invariant kernel** on a finite abelian group, in
Fourier variables. -/
theorem sum_sum_sub_eq_sum_norm_sq_mul (C w : G → ℂ) (A : Finset G) :
    ∑ x ∈ A, ∑ y ∈ A, w x * conj (w y) * C (x - y) =
      (∑ χ : AddChar G ℂ, (‖∑ a ∈ A, conj (w a) * χ a‖ ^ 2 : ℂ) *
        ∑ x, ∑ y, χ x * χ (-y) * C (x - y)) / (Fintype.card G : ℂ) ^ 2 := by
  classical
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hsq (χ : AddChar G ℂ) :
      (‖∑ a ∈ A, conj (w a) * χ a‖ ^ 2 : ℂ) =
        ∑ a ∈ A, ∑ b ∈ A, conj (w a) * w b * (χ a * χ (-b)) := by
    rw [← Complex.mul_conj', map_sum, sum_mul_sum]
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
      ← AddChar.map_neg_eq_conj]
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring
  have horth (a b : G) : ∑ χ : AddChar G ℂ, χ a * χ (-b) *
      ∑ x, ∑ y, χ x * χ (-y) * C (x - y) =
        (Fintype.card G : ℂ) ^ 2 * C (b - a) := by
    have h1 (χ : AddChar G ℂ) : χ a * χ (-b) * ∑ x, ∑ y, χ x * χ (-y) * C (x - y) =
        ∑ x, ∑ y, χ (a - b + x - y) * C (x - y) := by
      simp only [mul_sum, ← mul_assoc, ← AddChar.map_add_eq_mul]
      refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
      congr 2
      abel
    simp only [h1]
    rw [sum_comm]
    have h2 (x : G) : ∑ χ : AddChar G ℂ, ∑ y, χ (a - b + x - y) * C (x - y) =
        (Fintype.card G : ℂ) * C (b - a) := by
      rw [sum_comm]
      simp only [← sum_mul, AddChar.sum_apply_eq_ite, ite_mul, zero_mul]
      have h3 (y : G) : a - b + x - y = 0 ↔ a - b + x = y := sub_eq_zero
      simp only [h3, sum_ite_eq, mem_univ, ite_true]
      congr 2
      abel
    simp only [h2, sum_const, card_univ, nsmul_eq_mul]
    ring
  rw [eq_div_iff (pow_ne_zero 2 hcard)]
  simp only [hsq, sum_mul, mul_assoc (_ * _ : ℂ) (_ * _)]
  symm
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← mul_sum, horth]
  ring

end AddChar

namespace TauCeti

variable {G ι : Type*} [AddCommGroup G] [Fintype G] [Fintype ι] (s : ι → G) (β : ℝ)

/-- The spin at `x`. -/
local notation "σ[" x ", " v "]" => (((x v : ℤˣ) : ℤ) : ℝ)

/-- The Ising measure on the Cayley graph of `G` with the steps `s`. -/
local notation "μ[" s ", " β "]" =>
  (Measure.tilted (Measure.count : Measure (G → ℤˣ)) fun x ↦
    β * ∑ k : G × ι, σ[x, Prod.fst k] * σ[x, Prod.fst k + s (Prod.snd k)])

/-- The Ising measure is invariant under translations. -/
private lemma integral_comp_add (t : G) (f : (G → ℤˣ) → ℝ) :
    ∫ x, f (fun v ↦ x (v + t)) ∂μ[s, β] = ∫ x, f x ∂μ[s, β] := by
  classical
  set e : (G → ℤˣ) ≃ (G → ℤˣ) := Equiv.arrowCongr (Equiv.addRight t).symm (Equiv.refl _)
  have he (x : G → ℤˣ) : e x = fun v ↦ x (v + t) := rfl
  have hH (x : G → ℤˣ) : ∑ k : G × ι, σ[e x, k.1] * σ[e x, k.1 + s k.2] =
      ∑ k : G × ι, σ[x, k.1] * σ[x, k.1 + s k.2] := by
    refine Fintype.sum_equiv ((Equiv.addRight t).prodCongr (Equiv.refl ι)) _ _ fun k ↦ ?_
    simp only [he, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.coe_addRight,
      Equiv.refl_apply, add_right_comm _ (s k.2) t]
  simp only [integral_tilted, integral_count, smul_eq_mul, ← he]
  refine Fintype.sum_equiv e _ _ fun x ↦ ?_
  simp only [hH]

/-- The two-point function depends on the difference of the sites only. -/
private lemma integral_spin_mul_spin_eq_sub (x y : G) :
    ∫ z, σ[z, x] * σ[z, y] ∂μ[s, β] = ∫ z, σ[z, x - y] * σ[z, 0] ∂μ[s, β] := by
  rw [← integral_comp_add s β y fun z ↦ σ[z, x - y] * σ[z, 0]]
  simp only [sub_add_cancel, zero_add]

/-- The second moment of a weighted sum of spins is a double sum of two-point functions. -/
private lemma integral_sq_sum_mul_spin (w : G → ℝ) (A : Finset G) :
    ∫ z, (∑ x ∈ A, w x * σ[z, x]) ^ 2 ∂μ[s, β] =
      ∑ x ∈ A, ∑ y ∈ A, w x * w y * ∫ z, σ[z, x - y] * σ[z, 0] ∂μ[s, β] := by
  have hint (f : (G → ℤˣ) → ℝ) : Integrable f μ[s, β] := .of_finite
  simp only [sq, sum_mul_sum]
  rw [integral_finsetSum _ fun _ _ ↦ hint _]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [integral_finsetSum _ fun _ _ ↦ hint _]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [← integral_spin_mul_spin_eq_sub, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun z ↦ by ring)

/-- The Ising measure is the spin measure with the Gaussian weight of the bonds. -/
private lemma tilted_gaussian_eq (hβ : 0 ≤ β) :
    (Measure.pi fun _ : G ↦ (Measure.count : Measure ℤˣ)).tilted (fun x ↦
      -(∑ k : G × ι, ‖√β * σ[x, k.1] - √β * σ[x, k.1 + s k.2]‖ ^ 2) / 2) = μ[s, β] := by
  have hpi : (Measure.pi fun _ : G ↦ (Measure.count : Measure ℤˣ)) = Measure.count := by
    refine Measure.ext_of_singleton fun x ↦ ?_
    rw [Measure.pi_singleton, Measure.count_singleton]
    simp
  have h1 (u : ℤˣ) : (((u : ℤˣ) : ℤ) : ℝ) ^ 2 = 1 := by
    obtain rfl | rfl := Int.units_eq_one_or u <;> simp
  have hH : (fun x : G → ℤˣ ↦
      -(∑ k : G × ι, ‖√β * σ[x, k.1] - √β * σ[x, k.1 + s k.2]‖ ^ 2) / 2) =
      fun x ↦ β * (∑ k : G × ι, σ[x, k.1] * σ[x, k.1 + s k.2]) +
        -(β * Fintype.card (G × ι)) := by
    funext x
    have h2 (k : G × ι) : ‖√β * σ[x, k.1] - √β * σ[x, k.1 + s k.2]‖ ^ 2 =
        2 * β - 2 * β * (σ[x, k.1] * σ[x, k.1 + s k.2]) := by
      rw [Real.norm_eq_abs, sq_abs, ← mul_sub, mul_pow, sq_sqrt hβ, sub_sq, h1, h1]
      ring
    simp only [h2, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    ring
  rw [hpi, hH]
  change Measure.count.tilted ((fun x : G → ℤˣ ↦
    β * ∑ k : G × ι, σ[x, k.1] * σ[x, k.1 + s k.2]) + fun _ ↦ -(β * Fintype.card (G × ι))) = _
  rw [← tilted_tilted .of_finite]
  have : IsProbabilityMeasure μ[s, β] := isProbabilityMeasure_tilted .of_finite
  exact tilted_const _ _

/-- **The infrared bound for Ising spins**: `E |σ̂(χ)|² ≤ |G| / (β λ(χ))`. -/
private lemma integral_sq_add_sq_spin_le (hβ : 0 < β) {J : Type*}
    (r : J → BondReflection fun k : G × ι ↦ (k.1, k.1 + s k.2))
    (hcut : ∀ k, ∃ j n, (r j).bond k = .inr n) (χ : AddChar G ℂ)
    (hχ : 0 < ∑ i, (2 - 2 * (χ (s i)).re)) :
    (∫ z, (∑ x, (χ x).re * σ[z, x]) ^ 2 ∂μ[s, β]) +
        ∫ z, (∑ x, (χ x).im * σ[z, x]) ^ 2 ∂μ[s, β] ≤
      Fintype.card G / (β * ∑ i, (2 - 2 * (χ (s i)).re)) := by
  have : NeZero (Measure.count : Measure ℤˣ) :=
    ⟨fun h ↦ by simpa using congr($h {1})⟩
  have h := SimpleGraph.integral_sq_add_sq_le_of_addChar (Measure.count : Measure ℤˣ)
    (φ := fun u : ℤˣ ↦ √β * (((u : ℤˣ) : ℤ) : ℝ)) (measurable_of_finite _) r hcut χ hχ (1 : ℝ)
  dsimp only at h
  rw [tilted_gaussian_eq s β hβ.le] at h
  have h2 (w : G → ℝ) (z : G → ℤˣ) :
      (∑ x, w x * ⟪√β * σ[z, x], (1 : ℝ)⟫_ℝ) ^ 2 = β * (∑ x, w x * σ[z, x]) ^ 2 := by
    simp only [RCLike.inner_apply, conj_trivial, one_mul]
    have : ∑ x, w x * (√β * σ[z, x]) = √β * ∑ x, w x * σ[z, x] := by
      rw [mul_sum]
      exact sum_congr rfl fun x _ ↦ by ring
    rw [this, mul_pow, sq_sqrt hβ.le]
  simp only [h2, integral_const_mul, norm_one, one_pow, mul_one, ← mul_add] at h
  rw [div_mul_eq_div_div_swap, le_div_iff₀' hβ]
  exact h

/-- **The magnetization of a set of sites** (Fröhlich–Simon–Spencer): on a Cayley graph with
enough reflections on which every nontrivial character has `λ(χ) > 0`, the second moment of
`∑_{a ∈ A} σ a` is at most `(|A| / |G|)²` times that of the total magnetization, plus
`∑_{χ ≠ 0} |∑_{a ∈ A} χ a|² / (|G| β λ(χ))`. -/
theorem integral_sq_sum_spin_le_of_bondReflection [DecidableEq (AddChar G ℂ)] (hβ : 0 < β)
    {J : Type*} (r : J → BondReflection fun k : G × ι ↦ (k.1, k.1 + s k.2))
    (hcut : ∀ k, ∃ j n, (r j).bond k = .inr n)
    (hgen : ∀ χ : AddChar G ℂ, χ ≠ 0 → 0 < ∑ i, (2 - 2 * (χ (s i)).re)) (A : Finset G) :
    ∫ z, (∑ x ∈ A, σ[z, x]) ^ 2 ∂μ[s, β] ≤
      (#A / Fintype.card G) ^ 2 * ∫ z, (∑ x, σ[z, x]) ^ 2 ∂μ[s, β] +
        ∑ χ ∈ univ.erase (0 : AddChar G ℂ), ‖∑ a ∈ A, χ a‖ ^ 2 /
          (Fintype.card G * (β * ∑ i, (2 - 2 * (χ (s i)).re))) := by
  set C : G → ℝ := fun v ↦ ∫ z, σ[z, v] * σ[z, 0] ∂μ[s, β] with hC
  set F : AddChar G ℂ → ℝ := fun χ ↦ (∫ z, (∑ x, (χ x).re * σ[z, x]) ^ 2 ∂μ[s, β]) +
    ∫ z, (∑ x, (χ x).im * σ[z, x]) ^ 2 ∂μ[s, β] with hF
  have hN : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hF' (χ : AddChar G ℂ) : ∑ x, ∑ y, χ x * χ (-y) * (C (x - y) : ℂ) = (F χ : ℂ) := by
    refine Complex.ext ?_ ?_
    · simp only [Complex.re_sum, Complex.ofReal_re, hF,
        integral_sq_sum_mul_spin, AddChar.map_neg_eq_conj, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_im, mul_zero, sub_zero, ← sum_add_distrib]
      exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by ring
    · simp only [Complex.im_sum, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add,
        AddChar.map_neg_eq_conj, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      have hsym (x y : G) : C (x - y) = C (y - x) := by
        simp only [hC, ← integral_spin_mul_spin_eq_sub]
        exact integral_congr_ae (.of_forall fun z ↦ mul_comm _ _)
      have hanti : ∑ x, ∑ y, ((χ x).re * -(χ y).im + (χ x).im * (χ y).re) * C (x - y) =
          -∑ x, ∑ y, ((χ x).re * -(χ y).im + (χ x).im * (χ y).re) * C (x - y) := by
        conv_lhs => rw [sum_comm]
        simp only [← sum_neg_distrib]
        exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by rw [hsym]; ring
      linarith
  have hsum : ∫ z, (∑ x ∈ A, σ[z, x]) ^ 2 ∂μ[s, β] =
      (∑ χ : AddChar G ℂ, ‖∑ a ∈ A, χ a‖ ^ 2 * F χ) / (Fintype.card G : ℝ) ^ 2 := by
    have h1 : ∫ z, (∑ x ∈ A, σ[z, x]) ^ 2 ∂μ[s, β] = ∑ x ∈ A, ∑ y ∈ A, C (x - y) := by
      simpa only [one_mul] using integral_sq_sum_mul_spin s β (fun _ ↦ 1) A
    have h2 := AddChar.sum_sum_sub_eq_sum_norm_sq_mul (fun v ↦ (C v : ℂ)) (fun _ ↦ 1) A
    simp only [hF', map_one, one_mul] at h2
    rw [h1]
    exact_mod_cast h2
  have h0 : F 0 = ∫ z, (∑ x, σ[z, x]) ^ 2 ∂μ[s, β] := by
    simp [hF]
  rw [hsum, ← add_sum_erase univ _ (mem_univ (0 : AddChar G ℂ)), add_div, h0]
  refine add_le_add (le_of_eq ?_) ?_
  · simp only [AddChar.zero_apply, sum_const, nsmul_eq_mul, mul_one, Complex.norm_natCast]
    ring
  rw [sum_div]
  refine sum_le_sum fun χ hχ ↦ ?_
  have hlam := hgen χ (mem_erase.1 hχ).1
  have h := integral_sq_add_sq_spin_le s β hβ r hcut χ hlam
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (sq_nonneg _))
    (sq_nonneg _)).trans_eq ?_
  field_simp

end TauCeti

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.NormalFormGenerator
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.EigenvaluePerturbation
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingResonantDegree

/-!
# The first resonance of the eigenvalue of the Ising transfer matrix

Take the resonant normal form of the transfer matrix for the charge `hammingNorm s` modulo `m + 1`.
The vacuum `s = 0` is coupled only to the configurations whose number of flipped spins is a multiple
of `m + 1`, and the degree bound makes all but those with exactly `m + 1` flipped spins negligible.
Hence an eigenvalue `lam ≡ 1` satisfies, modulo the degree `2 * m + 1`,
`(1 - p ^ (m + 1)) * lam = (1 - p ^ (m + 1)) * N 0 0 + ∑ N 0 s * N s 0`, the sum over the `s` with
`m + 1` flipped spins. The left side has no denominator which vanishes at a root of unity of order
`m + 1`, so this computes the residue of `lam` there.

## Main results

* `Matrix.mul_eigenvalue_sub_sum_hammingNorm_mem_pow`

## References

* Zhiyuan Li, Peijun Li, Kuo Qi, Wenli Sun, *Geometry and formal convergence of the
  three-dimensional Ising free-energy*, arXiv:2612.02396, Lemma A.5.
-/

public section

open Finset Matrix MvPolynomial IsNilpotent

namespace Matrix

local notation "𝕄[" δ ", " w "]" =>
  Matrix.of fun s s' ↦ ∑ b : Finset _ with ∑ e ∈ b, δ e = s' - s, ∏ e ∈ b, w e

variable {R A B V E : Type*} [CommRing R] [Algebra ℚ R] [CommRing A] [Algebra ℚ A] [CommRing B]
  [Fintype V] [DecidableEq V] [Fintype E]

omit [Algebra ℚ R] in
/-- The normal form is the diagonal of weights modulo the ideal of the variables. -/
private lemma sub_diagonal_apply_mem {N : ℕ}
    (π : MvPolynomial E R →+* A)
    (hker : RingHom.ker π = idealOfVars E R ^ (N + 1)) (a b : E → V) {p : Rˣ}
    {S T : Matrix (V → ZMod 2) (V → ZMod 2) A}
    (hT : T = exp S * (diagonal (fun s ↦ π (C ((p ^ hammingNorm s : Rˣ) : R))) *
      𝕄[fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2), fun e ↦ π (X e)]) * exp (-S))
    (hS : ∀ s s', S s s' ∈ (idealOfVars E R).map π)
    (s t : V → ZMod 2) :
    (T - diagonal fun s : V → ZMod 2 ↦ π (C ((p ^ hammingNorm s : Rˣ) : R)) :
      Matrix (V → ZMod 2) (V → ZMod 2) A) s t ∈
      (idealOfVars E R).map π := by
  set J := (idealOfVars E R).map π with hJ
  set d : (V → ZMod 2) → Aˣ := fun s ↦ Units.map (π.comp C).toMonoidHom (p ^ hammingNorm s)
    with hd
  have hI : J ^ (N + 1) = ⊥ := by
    rw [hJ, ← Ideal.map_pow, ← hker]
    exact (Ideal.map_eq_bot_iff_le_ker π).2 le_rfl
  have h := diagonal_inv_mul_exp_conj_sub_one_mem (d := d) hI
    (convolution_sub_one_mem (fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2))
      (fun e ↦ π (X e)) fun e ↦ Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨e, rfl⟩)) hS
  change (T - diagonal fun s ↦ (d s : A)) s t ∈ J
  have hD : T - diagonal (fun s ↦ (d s : A)) = diagonal (fun s ↦ (d s : A)) *
      (diagonal (fun s ↦ (((d s)⁻¹ : Aˣ) : A)) * T - 1) := by
    rw [mul_sub, mul_one, ← Matrix.mul_assoc, diagonal_mul_diagonal]
    simp
  rw [hD, diagonal_mul]
  exact Ideal.mul_mem_left _ _ (hT ▸ h s t)

/-- The couplings of the vacuum to a configuration with at least `k (m + 1)` flipped spins, if it
is resonant, have degree at least `m k`. -/
private lemma apply_zero_mem_pow {N m : ℕ}
    (π : MvPolynomial E R →+* A) (hπ : Function.Surjective π)
    (hker : RingHom.ker π = idealOfVars E R ^ (N + 1)) (a b : E → V) {p : Rˣ}
    (hp₁ : ∀ k : ℤ, ¬((m + 1 : ℕ) : ℤ) ∣ k → IsUnit (((p ^ k : Rˣ) : R) - 1))
    {S T : Matrix (V → ZMod 2) (V → ZMod 2) A}
    (hT : T = exp S * (diagonal (fun s ↦ π (C ((p ^ hammingNorm s : Rˣ) : R))) *
      𝕄[fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2), fun e ↦ π (X e)]) * exp (-S))
    (hS : ∀ s s', S s s' ∈ (idealOfVars E R).map π)
    (h0 : ∀ s s', (hammingNorm s : ZMod (m + 1)) = hammingNorm s' → S s s' = 0)
    (hC : ∀ s s', (hammingNorm s : ZMod (m + 1)) ≠ hammingNorm s' → T s s' = 0)
    (s : V → ZMod 2) (k : ℕ)
    (hk : (hammingNorm s : ZMod (m + 1)) = 0 → k * (m + 1) ≤ hammingNorm s) :
    T s 0 ∈ (idealOfVars E R).map π ^ (m * k) ∧ T 0 s ∈ (idealOfVars E R).map π ^ (m * k) := by
  by_cases hres : (hammingNorm s : ZMod (m + 1)) = 0
  · have hle : m * k ≤ m * (hammingNorm s / (m + 1)) :=
      Nat.mul_le_mul_left m ((Nat.le_div_iff_mul_le m.succ_pos).2 (hk hres))
    have hres0 : (hammingNorm s : ZMod (m + 1)) = hammingNorm (0 : V → ZMod 2) := by
      simpa using hres
    subst hT
    have h₁ := conj_apply_mem_pow_of_resonant π hπ hker a b hp₁ hS h0 hC hres0
    have h₂ := conj_apply_mem_pow_of_resonant π hπ hker a b hp₁ hS h0 hC hres0.symm
    simp only [hammingNorm_zero, Nat.cast_zero, zero_sub, sub_zero, Int.natAbs_neg,
      Int.natAbs_natCast] at h₁ h₂
    exact ⟨Ideal.pow_le_pow_right hle h₁, Ideal.pow_le_pow_right hle h₂⟩
  · rw [hC s 0 (by simpa using hres), hC 0 s (by simpa using Ne.symm hres)]
    exact ⟨zero_mem _, zero_mem _⟩

/-- **The residue identity at the first resonance** (Li, Li, Qi and Sun, Lemma A.5), for the
normal form of the transfer matrix of any bond set, over any ring in which the eigenvector
exists. -/
theorem mul_eigenvalue_sub_sum_hammingNorm_mem_pow {N m : ℕ} (hm : 1 ≤ m)
    (π : MvPolynomial E R →+* A) (hπ : Function.Surjective π)
    (hker : RingHom.ker π = idealOfVars E R ^ (N + 1)) (a b : E → V) {p : Rˣ}
    (hp₁ : ∀ k : ℤ, ¬((m + 1 : ℕ) : ℤ) ∣ k → IsUnit (((p ^ k : Rˣ) : R) - 1))
    {S T : Matrix (V → ZMod 2) (V → ZMod 2) A}
    (hT : T = exp S * (diagonal (fun s ↦ π (C ((p ^ hammingNorm s : Rˣ) : R))) *
      𝕄[fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2), fun e ↦ π (X e)]) * exp (-S))
    (hS : ∀ s s', S s s' ∈ (idealOfVars E R).map π)
    (h0 : ∀ s s', (hammingNorm s : ZMod (m + 1)) = hammingNorm s' → S s s' = 0)
    (hC : ∀ s s', (hammingNorm s : ZMod (m + 1)) ≠ hammingNorm s' → T s s' = 0)
    (φ : A →+* B)
    (hu : ∀ s : V → ZMod 2, s ≠ 0 → IsUnit (1 - φ (π (C ((p ^ hammingNorm s : Rˣ) : R)))))
    {v : (V → ZMod 2) → B} {lam : B} (hv : (T.map φ).mulVec v = lam • v) (hv0 : v 0 = 1)
    (hlam : lam - 1 ∈ ((idealOfVars E R).map π).map φ) :
    (1 - φ (π (C ((p ^ (m + 1) : Rˣ) : R)))) * lam -
        ((1 - φ (π (C ((p ^ (m + 1) : Rˣ) : R)))) * φ (T 0 0) +
          ∑ s : V → ZMod 2 with hammingNorm s = m + 1, φ (T 0 s * T s 0)) ∈
      ((idealOfVars E R).map π).map φ ^ (2 * m + 1) := by
  set J := (idealOfVars E R).map π with hJ
  have hmap {x : A} {k : ℕ} (hx : x ∈ J ^ k) : φ x ∈ J.map φ ^ k :=
    Ideal.map_pow φ J k ▸ Ideal.mem_map_of_mem φ hx
  have hcouple := apply_zero_mem_pow π hπ hker a b hp₁ hT hS h0 hC
  have hone (s : V → ZMod 2) (hs : s ≠ 0) : T s 0 ∈ J ^ m ∧ T 0 s ∈ J ^ m := by
    have h := hcouple s 1 fun hres ↦ by
      rw [one_mul]
      exact Nat.le_of_dvd (hammingNorm_pos_iff.2 hs) ((ZMod.natCast_eq_zero_iff _ _).1 hres)
    rwa [mul_one] at h
  set d : (V → ZMod 2) → A := fun s ↦ π (C ((p ^ hammingNorm s : Rˣ) : R)) with hd
  have hgap (s : V → ZMod 2) : φ (d 0) - φ (d s) =
      1 - φ (π (C ((p ^ hammingNorm s : Rˣ) : R))) := by
    simp [hd]
  have hd0 : φ (d 0) = 1 := by simp [hd]
  have key := mul_eigenvalue_sub_mem_pow (I := J.map φ) (N := T.map φ) (d := fun s ↦ φ (d s))
    (i := 0) (m := m) (F := univ.filter fun s ↦ hammingNorm s = m + 1)
    (δ := 1 - φ (π (C ((p ^ (m + 1) : Rˣ) : R))))
    (fun s t ↦ by
      have h := Ideal.mem_map_of_mem φ (sub_diagonal_apply_mem π hker a b hT hS s t)
      rwa [Matrix.sub_apply, map_sub, diagonal_apply, apply_ite φ, map_zero] at h)
    (by rwa [hd0]) (fun s hs ↦ hgap s ▸ hu s hs) hv hv0 (fun s hs ↦ hmap (hone s hs).1)
    (fun s hs ↦ hmap (hone s hs).2) (by simp [eq_comm])
    (fun s hs ↦ by rw [hgap, (mem_filter.1 hs).2])
    (fun s hs hsF ↦ by
      have h := hcouple s 2 fun hres ↦ by
        obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hres
        have hpos := hammingNorm_pos_iff.2 hs
        have hc0 : c ≠ 0 := by rintro rfl; omega
        have hc1 : c ≠ 1 := by rintro rfl; exact hsF (by simpa using hc)
        rw [hc, Nat.mul_comm (m + 1)]
        exact Nat.mul_le_mul_right _ (by omega)
      rw [Matrix.map_apply, Matrix.map_apply, ← map_mul]
      refine hmap (Ideal.pow_le_pow_right (show 2 * m + 1 ≤ m * 2 + m * 2 by omega) ?_)
      rw [pow_add]
      exact Ideal.mul_mem_mul h.2 h.1)
  simpa only [Matrix.map_apply, ← map_mul] using key

end Matrix

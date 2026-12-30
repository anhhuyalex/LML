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
* `Matrix.exists_eigenvalue_first_residue`: the residue of the eigenvalue, when the weight
  variable lives in a ring mapping to a field and to the residue field.

## References

* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, Lemma A.5.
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

/-- A change of coefficients preserves the powers of the ideal of the variables. -/
theorem _root_.MvPolynomial.idealOfVars_pow_le_comap_map {R K σ : Type*} [CommRing R] [CommRing K]
    (f : R →+* K) (n : ℕ) :
    idealOfVars σ R ^ n ≤ (idealOfVars σ K ^ n).comap (MvPolynomial.map f) := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  refine Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 ?_)) n
  rintro _ ⟨x, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, map_X]
  exact Ideal.subset_span ⟨x, rfl⟩

/-- The map of truncated polynomials induced by a change of coefficients sends the ideal of the
variables onto the ideal of the variables. -/
theorem _root_.MvPolynomial.map_quotientMap_idealOfVars {R K σ : Type*} [CommRing R] [CommRing K]
    (f : R →+* K) (n : ℕ) :
    ((idealOfVars σ R).map (Ideal.Quotient.mk (idealOfVars σ R ^ n))).map
        (Ideal.quotientMap _ (MvPolynomial.map f)
          (MvPolynomial.idealOfVars_pow_le_comap_map f n)) =
      (idealOfVars σ K).map (Ideal.Quotient.mk (idealOfVars σ K ^ n)) := by
  rw [Ideal.map_map, Ideal.quotientMap_comp_mk, ← Ideal.map_map]
  refine congrArg _ ?_
  rw [idealOfVars, idealOfVars, Ideal.map_span, ← Set.range_comp]
  exact congrArg _ (congrArg _ (funext fun e ↦ map_X f e))

/-- A change of coefficients commutes with conjugation by the exponential. -/
private lemma map_exp_conj {A B ι : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    [Fintype ι] [DecidableEq ι] {S M : Matrix ι ι A} (hn : IsNilpotent S) (φ : A →+* B) :
    (exp S * M * exp (-S)).map φ = exp (S.map φ) * M.map φ * exp (-S.map φ) := by
  change φ.mapMatrix _ = _
  rw [map_mul, map_mul, IsNilpotent.map_exp hn, IsNilpotent.map_exp hn.neg, map_neg]
  rfl

local notation "Tr[" E ", " R ", " m "]" => MvPolynomial E R ⧸ idealOfVars E R ^ (2 * m + 1)

/-- The resonant normal form of the transfer matrix over truncated polynomials. -/
private lemma exists_truncated_normalForm {m : ℕ} (a b : E → V) {p : Rˣ}
    (hp₁ : ∀ n : ℤ, ¬((m + 1 : ℕ) : ℤ) ∣ n → IsUnit (((p ^ n : Rˣ) : R) - 1)) :
    ∃ S : Matrix (V → ZMod 2) (V → ZMod 2) Tr[E, R, m],
      (∀ s s', S s s' ∈ (idealOfVars E R).map (Ideal.Quotient.mk _)) ∧
      (∀ s s', (hammingNorm s : ZMod (m + 1)) = hammingNorm s' → S s s' = 0) ∧
      ∀ s s', (hammingNorm s : ZMod (m + 1)) ≠ hammingNorm s' →
        (exp S * (diagonal (fun s ↦ Ideal.Quotient.mk _ (C ((p ^ hammingNorm s : Rˣ) : R))) *
          𝕄[fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2),
            fun e ↦ (Ideal.Quotient.mk _ (X e) : Tr[E, R, m])]) * exp (-S) :
          Matrix (V → ZMod 2) (V → ZMod 2) Tr[E, R, m]) s s' = 0 := by
  set πR := Ideal.Quotient.mk (idealOfVars E R ^ (2 * m + 1)) with hπR
  have hnilR : (idealOfVars E R).map πR ^ (2 * m + 1) = ⊥ := by
    rw [← Ideal.map_pow]
    exact Ideal.map_quotient_self _
  obtain ⟨S, hS, -⟩ := existsUnique_exp_conj_charge hnilR
    (fun s : V → ZMod 2 ↦ (hammingNorm s : ZMod (m + 1)))
    (fun s ↦ Units.map (πR.comp C).toMonoidHom (p ^ hammingNorm s)) (fun s s' hss ↦ by
      have h := (hp₁ ((hammingNorm s' : ℤ) - hammingNorm s) fun hd ↦ hss
        (by exact_mod_cast (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 hd)).mul
        (p ^ hammingNorm s).isUnit
      rw [sub_mul, one_mul, ← Units.val_mul, ← zpow_natCast p (hammingNorm s), ← zpow_add,
        sub_add_cancel, zpow_natCast, zpow_natCast] at h
      simpa using h.map (πR.comp C))
    (convolution_sub_one_mem _ _ fun e ↦
      Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨e, rfl⟩))
  exact ⟨S, hS⟩

omit [Algebra ℚ R] in
/-- The vacuum eigenpair of the transfer matrix over truncated polynomials with coefficients in a
field where no power of the weight is one. -/
private lemma exists_vacuum_eigenpair {K : Type*} [Field K] [Algebra ℚ K] {m : ℕ} (a b : E → V)
    {p : Rˣ} (f : R →+* K) (hf : ∀ n ≠ 0, f p ^ n ≠ 1) :
    ∃ (lam : Tr[E, K, m]) (w : (V → ZMod 2) → Tr[E, K, m]), w 0 = 1 ∧
      lam - 1 ∈ (idealOfVars E K).map (Ideal.Quotient.mk _) ∧
      (diagonal (fun s ↦ Ideal.Quotient.mk _ (C (f p ^ hammingNorm s))) *
        𝕄[fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2),
          fun e ↦ (Ideal.Quotient.mk _ (X e) : Tr[E, K, m])]).mulVec w = lam • w := by
  set πK := Ideal.Quotient.mk (idealOfVars E K ^ (2 * m + 1)) with hπK
  have hnil : (idealOfVars E K).map πK ^ (2 * m + 1) = ⊥ := by
    rw [← Ideal.map_pow]
    exact Ideal.map_quotient_self _
  obtain ⟨lam, w, hw0, hlam, hw⟩ := exists_mulVec_eq_smul_of_isUnit_sub hnil
    (d := fun s : V → ZMod 2 ↦ Units.map ((πK.comp C).comp f).toMonoidHom (p ^ hammingNorm s))
    (i := 0) (fun s hs ↦ by
      have h := (sub_ne_zero.2 (hf _ (hammingNorm_pos_iff.2 hs).ne')).isUnit.map (πK.comp C)
      simpa using h)
    (convolution_sub_one_mem _ _ fun e ↦
      Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨e, rfl⟩))
  exact ⟨lam, w, hw0, by simpa using hlam, by simpa using hw⟩

/-- **The first residue of the vacuum eigenvalue** (Li, Li, Qi and Sun, Lemma A.5). Let the weight
`p` live in a ring `R`, with `f` into a field where no power of `p` is one, and `g` onto a residue
ring where `p ^ (m + 1) = 1`. Then, truncating after degree `2 * m`, the vacuum eigenvalue `lam`
over the field is such that `(1 - p ^ (m + 1)) * lam` is defined over `R`, and its value under `g`
is the sum of the products of the couplings of the vacuum with the configurations of `m + 1`
flipped spins. -/
theorem exists_eigenvalue_first_residue {K k : Type*} [Field K] [Algebra ℚ K] [CommRing k]
    {m : ℕ} (hm : 1 ≤ m) (a b : E → V) {p : Rˣ}
    (hp₁ : ∀ n : ℤ, ¬((m + 1 : ℕ) : ℤ) ∣ n → IsUnit (((p ^ n : Rˣ) : R) - 1))
    (f : R →+* K) (hf : ∀ n ≠ 0, f p ^ n ≠ 1) (g : R →+* k) (hg : g p ^ (m + 1) = 1) :
    ∃ (lam : Tr[E, K, m]) (v : (V → ZMod 2) → Tr[E, K, m]) (x : Tr[E, R, m])
      (S T : Matrix (V → ZMod 2) (V → ZMod 2) Tr[E, R, m]),
      v 0 = 1 ∧ lam - 1 ∈ (idealOfVars E K).map (Ideal.Quotient.mk _) ∧
      (diagonal (fun s ↦ Ideal.Quotient.mk _ (C (f p ^ hammingNorm s))) *
        𝕄[fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2),
          fun e ↦ (Ideal.Quotient.mk _ (X e) : Tr[E, K, m])]).mulVec v = lam • v ∧
      T = exp S * (diagonal (fun s ↦ Ideal.Quotient.mk _ (C ((p ^ hammingNorm s : Rˣ) : R))) *
        𝕄[fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2),
          fun e ↦ (Ideal.Quotient.mk _ (X e) : Tr[E, R, m])]) * exp (-S) ∧
      (∀ s s', (hammingNorm s : ZMod (m + 1)) ≠ hammingNorm s' → T s s' = 0) ∧
      Ideal.quotientMap _ (MvPolynomial.map f) (MvPolynomial.idealOfVars_pow_le_comap_map f _) x =
        Ideal.Quotient.mk _ (C (1 - f p ^ (m + 1))) * lam ∧
      Ideal.quotientMap _ (MvPolynomial.map g) (MvPolynomial.idealOfVars_pow_le_comap_map g _) x =
        ∑ s : V → ZMod 2 with hammingNorm s = m + 1,
          Ideal.quotientMap _ (MvPolynomial.map g) (MvPolynomial.idealOfVars_pow_le_comap_map g _)
            (T 0 s * T s 0) := by
  set πR := Ideal.Quotient.mk (idealOfVars E R ^ (2 * m + 1)) with hπR
  set πK := Ideal.Quotient.mk (idealOfVars E K ^ (2 * m + 1)) with hπK
  set Φ := Ideal.quotientMap _ (MvPolynomial.map f)
    (MvPolynomial.idealOfVars_pow_le_comap_map (σ := E) f (2 * m + 1)) with hΦ
  set δ := fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2) with hδ
  have hΦC (r : R) : Φ (πR (C r)) = πK (C (f r)) := by simp [hΦ, hπR, hπK, Ideal.quotientMap_mk]
  have hΦX (e : E) : Φ (πR (X e)) = πK (X e) := by simp [hΦ, hπR, hπK, Ideal.quotientMap_mk]
  have hnil : (idealOfVars E K).map πK ^ (2 * m + 1) = ⊥ :=
    (Ideal.map_pow _ _ _).symm.trans (Ideal.map_quotient_self _)
  have hnilR : (idealOfVars E R).map πR ^ (2 * m + 1) = ⊥ :=
    (Ideal.map_pow _ _ _).symm.trans (Ideal.map_quotient_self _)
  -- the normal form over `R`
  obtain ⟨S, hS, h0, hC⟩ := exists_truncated_normalForm (m := m) a b hp₁
  set T := exp S * (diagonal (fun s ↦ πR (C ((p ^ hammingNorm s : Rˣ) : R))) *
    𝕄[δ, fun e ↦ πR (X e)]) * exp (-S) with hT
  obtain ⟨lam, w, hw0, hlam, hw⟩ := exists_vacuum_eigenpair (m := m) a b f hf
  set D := diagonal (fun s : V → ZMod 2 ↦ πK (C (f p ^ hammingNorm s))) with hD
  set MK := 𝕄[δ, fun e ↦ πK (X e)] with hMK
  -- transported to the normal form
  have hTΦ : T.map Φ = exp (S.map Φ) * (D * MK) * exp (-S.map Φ) := by
    have hDΦ : (diagonal fun s : V → ZMod 2 ↦ πR (C ((p ^ hammingNorm s : Rˣ) : R))).map Φ = D := by
      rw [diagonal_map (map_zero Φ)]
      simp [hD, hΦC]
    have hMΦ : (𝕄[δ, fun e ↦ πR (X e)]).map Φ = MK := by
      ext1 s s'
      simp [hMK, map_sum, map_prod, hΦX]
    rw [hT, map_exp_conj (isNilpotent_of_forall_mem hnilR hS), Matrix.map_mul, hDΦ, hMΦ]
  have hJ : ((idealOfVars E R).map πR).map Φ = (idealOfVars E K).map πK :=
    MvPolynomial.map_quotientMap_idealOfVars f _
  obtain ⟨v, hv0, hv⟩ := exists_normalized_mulVec_exp_conj hnil (S := S.map Φ)
    (fun s s' ↦ hJ ▸ Ideal.mem_map_of_mem Φ (hS s s')) hw0 hw hTΦ
  have key := mul_eigenvalue_sub_sum_hammingNorm_mem_pow (N := 2 * m) hm πR
    Ideal.Quotient.mk_surjective Ideal.mk_ker a b hp₁ hT hS h0 hC Φ (fun s hs ↦ by
      rw [hΦC, ← map_one πK, ← map_one C, ← map_sub, ← map_sub, Units.val_pow_eq_pow_val,
        map_pow]
      exact (sub_ne_zero.2 (hf _ (hammingNorm_pos_iff.2 hs).ne').symm).isUnit.map (πK.comp C))
    hv hv0 (hJ.symm ▸ hlam)
  rw [hJ, hnil, Ideal.mem_bot, sub_eq_zero, hΦC, Units.val_pow_eq_pow_val, map_pow] at key
  set x := (1 - πR (C ((p ^ (m + 1) : Rˣ) : R))) * T 0 0 +
    ∑ s : V → ZMod 2 with hammingNorm s = m + 1, T 0 s * T s 0 with hx
  refine ⟨lam, w, x, S, T, hw0, hlam, ?_, hT, hC, ?_, ?_⟩
  · exact hw
  · rw [hx, map_add, map_mul, map_sub, map_one, hΦC, Units.val_pow_eq_pow_val, map_pow, map_sum,
      map_sub, map_one, map_sub, map_one, ← key]
  · have h0' : Ideal.quotientMap _ (MvPolynomial.map g)
        (MvPolynomial.idealOfVars_pow_le_comap_map (σ := E) g (2 * m + 1))
        (1 - πR (C ((p ^ (m + 1) : Rˣ) : R))) = 0 := by
      rw [map_sub, map_one, hπR, Ideal.quotientMap_mk, map_C, Units.val_pow_eq_pow_val, map_pow,
        hg, map_one, map_one, sub_self]
    rw [hx, map_add, map_mul, h0', zero_mul, zero_add, map_sum]

end Matrix

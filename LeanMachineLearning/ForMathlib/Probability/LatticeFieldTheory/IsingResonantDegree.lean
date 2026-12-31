/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.ConvolutionConnectedSupport
public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.ConnectedDegree
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.SubmoduleFamily

/-!
# The degree bound for the resonant normal form of the Ising transfer matrix

The states are the spin configurations `V → ZMod 2` on a finite set of sites and each bond flips the
spins at its two ends. The weight of a state is `p ^ hammingNorm s` and its charge is the number of
flipped spins modulo `m`. A monomial of the entry `(s, s')` of the generator of the resonant normal
form changes the number of flipped spins by at most its degree plus one, so a change of this number
which keeps the charge, hence is a nonzero multiple of `m`, costs degree at least `m - 1`.

## Main results

* `Matrix.weight_eq_and_unsplittable_of_coeff_generator_ne_zero`: the monomials of the generator
  are connected.
* `Matrix.hammingNorm_sub_le_degree_add_one_of_coeff_generator_ne_zero`
* `Matrix.natAbs_hammingNorm_sub_le_degree_add_one_of_coeff_generator_ne_zero`
* `Matrix.le_degree_add_one_of_coeff_generator_ne_zero_of_resonant`
* `Matrix.generator_apply_mem_pow_of_resonant`, `Matrix.conj_apply_mem_pow_of_resonant`

## References

* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, Lemma A.3 (the degree bound).
-/

public section

open Finset Matrix MvPolynomial IsNilpotent

/-- The Hamming norm is additive over the splitting of the indices by a predicate. -/
private lemma hammingNorm_subtype_add_subtype {V M : Type*} [Fintype V] [Zero M] [DecidableEq M]
    (q : V → Prop) [Fintype {v // q v}]
    [Fintype {v // ¬q v}] (s : V → M) :
    hammingNorm (fun v : {v // q v} ↦ s v) + hammingNorm (fun v : {v // ¬q v} ↦ s v) =
      hammingNorm s := by
  classical
  simp only [hammingNorm, card_filter]
  convert Fintype.sum_subtype_add_sum_subtype q fun v ↦ if s v ≠ 0 then 1 else 0

namespace Matrix

local notation "𝕄[" δ ", " w "]" =>
  Matrix.of fun s s' ↦ ∑ b : Finset _ with ∑ e ∈ b, δ e = s' - s, ∏ e ∈ b, w e

variable {R A V E : Type*} [CommRing R] [Algebra ℚ R] [CommRing A] [Algebra ℚ A] [Fintype V]
  [DecidableEq V] [Fintype E]

omit [Fintype E] [DecidableEq V] [Algebra ℚ R] in
/-- The weights of two states of different charge differ by a unit. -/
private lemma isUnit_weight_sub {m : ℕ} {p : Rˣ}
    (hp₁ : ∀ k : ℤ, ¬(m : ℤ) ∣ k → IsUnit (((p ^ k : Rˣ) : R) - 1)) (s s' : V → ZMod 2)
    (h : (hammingNorm s : ZMod m) ≠ hammingNorm s') :
    IsUnit (((p ^ hammingNorm s' : Rˣ) : R) - (p ^ hammingNorm s : Rˣ)) := by
  have hk : ¬(m : ℤ) ∣ (hammingNorm s' : ℤ) - hammingNorm s := fun hk ↦ h <| by
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub (hammingNorm s) (hammingNorm s') m).2 hk
    exact_mod_cast this
  have hsplit : (p ^ hammingNorm s' : Rˣ) =
      p ^ hammingNorm s * p ^ ((hammingNorm s' : ℤ) - hammingNorm s) := by
    rw [← zpow_natCast p (hammingNorm s), ← zpow_add, add_sub_cancel, zpow_natCast]
  rw [hsplit, Units.val_mul, ← mul_sub_one]
  exact (Units.isUnit _).mul (hp₁ _ hk)

/-- **The monomials of the generator are connected** (Li, Li, Qi and Sun, Lemma A.3): the bonds of
a monomial cannot be split into two parts with no common site, and the states which it joins differ
at its sites of odd degree. -/
theorem weight_eq_and_unsplittable_of_coeff_generator_ne_zero {N m : ℕ}
    (π : MvPolynomial E R →+* A) (hπ : Function.Surjective π)
    (hker : RingHom.ker π = idealOfVars E R ^ (N + 1)) (a b : E → V) {p : Rˣ}
    (hp₁ : ∀ k : ℤ, ¬(m : ℤ) ∣ k → IsUnit (((p ^ k : Rˣ) : R) - 1))
    {S : Matrix (V → ZMod 2) (V → ZMod 2) A}
    (hS : ∀ s s', S s s' ∈ (idealOfVars E R).map π)
    (h0 : ∀ s s', (hammingNorm s : ZMod m) = hammingNorm s' → S s s' = 0)
    (hC : ∀ s s', (hammingNorm s : ZMod m) ≠ hammingNorm s' →
      (exp S * (diagonal (fun s ↦ π (C ((p ^ hammingNorm s : Rˣ) : R))) *
        𝕄[fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2), fun e ↦ π (X e)]) *
        exp (-S) : Matrix (V → ZMod 2) (V → ZMod 2) A) s s' = 0)
    {s s' : V → ZMod 2} {f : MvPolynomial E R}
    (hf : π f = (log (diagonal (fun s ↦ π (C (((p ^ hammingNorm s)⁻¹ : Rˣ) : R))) *
      (exp S * (diagonal (fun s ↦ π (C ((p ^ hammingNorm s : Rˣ) : R))) *
        𝕄[fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2), fun e ↦ π (X e)]) *
        exp (-S))) : Matrix (V → ZMod 2) (V → ZMod 2) A) s s')
    {ν : E →₀ ℕ} (hν : ν.degree ≤ N) (hcoeff : f.coeff ν ≠ 0) :
    Finsupp.weight (fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2)) ν = s' - s ∧
      ∀ W : Finset V, (∀ e ∈ ν.support, a e ∈ W ↔ b e ∈ W) →
        (∀ e ∈ ν.support, a e ∈ W) ∨ ∀ e ∈ ν.support, a e ∉ W := by
  classical
  have hd := isUnit_weight_sub (V := V) hp₁
  refine ⟨weight_eq_of_coeff_generator_convolution_ne_zero _ π hπ hker hd hS h0 hC hf hν hcoeff,
    fun W hW ↦ ?_⟩
  -- split the states and bonds along `W`
  set eH : (V → ZMod 2) ≃+ (({v // v ∈ W} → ZMod 2) × ({v // v ∉ W} → ZMod 2)) :=
    { Equiv.piEquivPiSubtypeProd (· ∈ W) fun _ ↦ ZMod 2 with map_add' := fun _ _ ↦ rfl }
  have hnorm (q) : hammingNorm (eH.symm q) = hammingNorm q.1 + hammingNorm q.2 := by
    conv_rhs => rw [← eH.apply_symm_apply q]
    exact (hammingNorm_subtype_add_subtype (· ∈ W) (eH.symm q)).symm
  set g : {e // a e ∈ W ∧ b e ∈ W} ⊕ {e // a e ∉ W ∧ b e ∉ W} → E :=
    Sum.elim Subtype.val Subtype.val with hg
  have hginj : Function.Injective g :=
    Subtype.val_injective.sumElim Subtype.val_injective fun x y h ↦ y.property.1 (h ▸ x.property.1)
  have hsupp : ↑ν.support ⊆ Set.range g := fun e he ↦ by
    by_cases h : a e ∈ W
    · exact ⟨.inl ⟨e, h, (hW e he).1 h⟩, rfl⟩
    · exact ⟨.inr ⟨e, h, fun h' ↦ h ((hW e he).2 h')⟩, rfl⟩
  have := forall_eq_zero_of_coeff_generator_of_splitting π hπ hker (c := fun s ↦ _) hd hS h0 hC
    eH hginj (δ₁ := fun e ↦ Pi.single ⟨a e, e.property.1⟩ 1 + Pi.single ⟨b e, e.property.2⟩ 1)
    (δ₂ := fun e ↦ Pi.single ⟨a e, e.property.1⟩ 1 + Pi.single ⟨b e, e.property.2⟩ 1)
    (fun x ↦ by
      obtain e | e := x <;> refine Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ?_) <;>
        change (Pi.single (a (g _)) 1 + Pi.single (b (g _)) 1 : V → ZMod 2) v.val = _ <;>
        simp only [hg, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.single_apply, Pi.zero_apply,
          Subtype.ext_iff] <;>
        first
        | rw [ite_eq_right (ne_of_mem_of_not_mem e.property.1 v.property).symm,
            ite_eq_right (ne_of_mem_of_not_mem e.property.2 v.property).symm, add_zero]
        | rw [ite_eq_right (ne_of_mem_of_not_mem v.property e.property.1),
            ite_eq_right (ne_of_mem_of_not_mem v.property e.property.2), add_zero])
    (c₁ := fun s ↦ (hammingNorm s : ZMod m)) (c₂ := fun s ↦ (hammingNorm s : ZMod m))
    (fun q ↦ by rw [hnorm, Nat.cast_add])
    (d₁ := fun s ↦ p ^ hammingNorm s) (d₂ := fun s ↦ p ^ hammingNorm s)
    (fun q ↦ by rw [hnorm, pow_add]) hf hν hcoeff hsupp
  refine this.imp (fun h e he ↦ by_contra fun ha ↦ ?_) fun h e he ha ↦ ?_
  · exact Finsupp.mem_support_iff.1 he (h ⟨e, ha, fun h' ↦ ha ((hW e he).2 h')⟩)
  · exact Finsupp.mem_support_iff.1 he (h ⟨e, ha, (hW e he).1 ha⟩)

/-- **The boundary of a monomial of the generator** (Li, Li, Qi and Sun, Lemma A.3): the states
joined by a monomial differ at no more than its degree plus one sites. -/
theorem hammingNorm_sub_le_degree_add_one_of_coeff_generator_ne_zero {N m : ℕ}
    (π : MvPolynomial E R →+* A) (hπ : Function.Surjective π)
    (hker : RingHom.ker π = idealOfVars E R ^ (N + 1)) (a b : E → V) {p : Rˣ}
    (hp₁ : ∀ k : ℤ, ¬(m : ℤ) ∣ k → IsUnit (((p ^ k : Rˣ) : R) - 1))
    {S : Matrix (V → ZMod 2) (V → ZMod 2) A}
    (hS : ∀ s s', S s s' ∈ (idealOfVars E R).map π)
    (h0 : ∀ s s', (hammingNorm s : ZMod m) = hammingNorm s' → S s s' = 0)
    (hC : ∀ s s', (hammingNorm s : ZMod m) ≠ hammingNorm s' →
      (exp S * (diagonal (fun s ↦ π (C ((p ^ hammingNorm s : Rˣ) : R))) *
        𝕄[fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2), fun e ↦ π (X e)]) *
        exp (-S) : Matrix (V → ZMod 2) (V → ZMod 2) A) s s' = 0)
    {s s' : V → ZMod 2} {f : MvPolynomial E R}
    (hf : π f = (log (diagonal (fun s ↦ π (C (((p ^ hammingNorm s)⁻¹ : Rˣ) : R))) *
      (exp S * (diagonal (fun s ↦ π (C ((p ^ hammingNorm s : Rˣ) : R))) *
        𝕄[fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2), fun e ↦ π (X e)]) *
        exp (-S))) : Matrix (V → ZMod 2) (V → ZMod 2) A) s s')
    {ν : E →₀ ℕ} (hν : ν.degree ≤ N) (hcoeff : f.coeff ν ≠ 0) :
    hammingNorm (s' - s) ≤ ν.degree + 1 := by
  have h := weight_eq_and_unsplittable_of_coeff_generator_ne_zero π hπ hker a b hp₁ hS h0 hC
    hf hν hcoeff
  exact h.1 ▸ Finsupp.hammingNorm_weight_boundary_le_degree_add_one a b ν h.2

/-- A monomial of the generator changes the number of flipped spins by at most its degree plus
one. -/
theorem natAbs_hammingNorm_sub_le_degree_add_one_of_coeff_generator_ne_zero {N m : ℕ}
    (π : MvPolynomial E R →+* A) (hπ : Function.Surjective π)
    (hker : RingHom.ker π = idealOfVars E R ^ (N + 1)) (a b : E → V) {p : Rˣ}
    (hp₁ : ∀ k : ℤ, ¬(m : ℤ) ∣ k → IsUnit (((p ^ k : Rˣ) : R) - 1))
    {S : Matrix (V → ZMod 2) (V → ZMod 2) A}
    (hS : ∀ s s', S s s' ∈ (idealOfVars E R).map π)
    (h0 : ∀ s s', (hammingNorm s : ZMod m) = hammingNorm s' → S s s' = 0)
    (hC : ∀ s s', (hammingNorm s : ZMod m) ≠ hammingNorm s' →
      (exp S * (diagonal (fun s ↦ π (C ((p ^ hammingNorm s : Rˣ) : R))) *
        𝕄[fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2), fun e ↦ π (X e)]) *
        exp (-S) : Matrix (V → ZMod 2) (V → ZMod 2) A) s s' = 0)
    {s s' : V → ZMod 2} {f : MvPolynomial E R}
    (hf : π f = (log (diagonal (fun s ↦ π (C (((p ^ hammingNorm s)⁻¹ : Rˣ) : R))) *
      (exp S * (diagonal (fun s ↦ π (C ((p ^ hammingNorm s : Rˣ) : R))) *
        𝕄[fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2), fun e ↦ π (X e)]) *
        exp (-S))) : Matrix (V → ZMod 2) (V → ZMod 2) A) s s')
    {ν : E →₀ ℕ} (hν : ν.degree ≤ N) (hcoeff : f.coeff ν ≠ 0) :
    ((hammingNorm s' : ℤ) - hammingNorm s).natAbs ≤ ν.degree + 1 := by
  refine le_trans ?_ (hammingNorm_sub_le_degree_add_one_of_coeff_generator_ne_zero π hπ hker a
      b hp₁ hS h0 hC hf hν hcoeff)
  have h₁ := hammingDist_triangle s' s 0
  have h₂ := hammingDist_triangle s s' 0
  simp only [hammingDist_zero_right] at h₁ h₂
  rw [hammingDist_comm s' s] at h₁
  rw [hammingDist_eq_hammingNorm, neg_add_eq_sub] at h₁ h₂
  omega

/-- **The degree bound for a resonant transition** (Li, Li, Qi and Sun, Lemma A.3): a monomial of
the generator which changes the number of flipped spins has degree at least `m - 1`, when the two
numbers agree modulo `m`. -/
theorem le_degree_add_one_of_coeff_generator_ne_zero_of_resonant {N m : ℕ}
    (π : MvPolynomial E R →+* A) (hπ : Function.Surjective π)
    (hker : RingHom.ker π = idealOfVars E R ^ (N + 1)) (a b : E → V) {p : Rˣ}
    (hp₁ : ∀ k : ℤ, ¬(m : ℤ) ∣ k → IsUnit (((p ^ k : Rˣ) : R) - 1))
    {S : Matrix (V → ZMod 2) (V → ZMod 2) A}
    (hS : ∀ s s', S s s' ∈ (idealOfVars E R).map π)
    (h0 : ∀ s s', (hammingNorm s : ZMod m) = hammingNorm s' → S s s' = 0)
    (hC : ∀ s s', (hammingNorm s : ZMod m) ≠ hammingNorm s' →
      (exp S * (diagonal (fun s ↦ π (C ((p ^ hammingNorm s : Rˣ) : R))) *
        𝕄[fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2), fun e ↦ π (X e)]) *
        exp (-S) : Matrix (V → ZMod 2) (V → ZMod 2) A) s s' = 0)
    {s s' : V → ZMod 2} {f : MvPolynomial E R}
    (hf : π f = (log (diagonal (fun s ↦ π (C (((p ^ hammingNorm s)⁻¹ : Rˣ) : R))) *
      (exp S * (diagonal (fun s ↦ π (C ((p ^ hammingNorm s : Rˣ) : R))) *
        𝕄[fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2), fun e ↦ π (X e)]) *
        exp (-S))) : Matrix (V → ZMod 2) (V → ZMod 2) A) s s')
    {ν : E →₀ ℕ} (hν : ν.degree ≤ N) (hcoeff : f.coeff ν ≠ 0)
    (hres : (hammingNorm s : ZMod m) = hammingNorm s') (hne : hammingNorm s ≠ hammingNorm s') :
    m ≤ ν.degree + 1 := by
  have h := natAbs_hammingNorm_sub_le_degree_add_one_of_coeff_generator_ne_zero π hπ hker a b
      hp₁ hS h0 hC hf hν hcoeff
  have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub (hammingNorm s) (hammingNorm s') m).1
    (by exact_mod_cast hres)
  exact (Nat.le_of_dvd (by omega) (Int.natCast_dvd.1 hdvd)).trans h

omit [Algebra ℚ R] [Algebra ℚ A] [Fintype E] in
/-- A class in the truncated polynomials lies in the `k`th power of the ideal of the variables if
all its monomials up to the truncation have degree at least `k`. -/
private lemma map_mem_map_idealOfVars_pow {N k : ℕ} (π : MvPolynomial E R →+* A)
    (hker : RingHom.ker π = idealOfVars E R ^ (N + 1)) (f : MvPolynomial E R)
    (hf : ∀ ν : E →₀ ℕ, ν.degree ≤ N → f.coeff ν ≠ 0 → k ≤ ν.degree) :
    π f ∈ (idealOfVars E R).map π ^ k := by
  rw [← Ideal.map_pow, as_sum f, map_sum]
  refine sum_mem fun ν hν ↦ ?_
  by_cases h : ν.degree ≤ N
  · refine Ideal.mem_map_of_mem _ ((mem_pow_idealOfVars_iff _ _).2 fun μ hμ ↦ ?_)
    rw [mem_singleton.1 (support_monomial_subset hμ)]
    exact hf ν h (mem_support_iff.1 hν)
  · have h0 : π (monomial ν (f.coeff ν)) = 0 := by
      rw [← RingHom.mem_ker, hker]
      refine (mem_pow_idealOfVars_iff _ _).2 fun μ hμ ↦ ?_
      rw [mem_singleton.1 (support_monomial_subset hμ)]
      omega
    rw [h0]
    exact zero_mem _

/-- The number of blocks of length `M` between two numbers which agree modulo `M` is
subadditive. -/
private lemma natAbs_div_le_add {M x y z : ℕ} (h : (x : ZMod M) = y) :
    ((z : ℤ) - x).natAbs / M ≤ ((y : ℤ) - x).natAbs / M + ((z : ℤ) - y).natAbs / M := by
  have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y M).1 (by exact_mod_cast h)
  rw [← Nat.add_div_of_dvd_right (Int.natCast_dvd.1 hdvd)]
  exact Nat.div_le_div_right (by omega)

/-- A resonant entry of the generator which changes the number of flipped spins by
`h * (m + 1)` has degree at least `m * h`. -/
theorem generator_apply_mem_pow_of_resonant {N m : ℕ} (π : MvPolynomial E R →+* A)
    (hπ : Function.Surjective π) (hker : RingHom.ker π = idealOfVars E R ^ (N + 1))
    (a b : E → V) {p : Rˣ}
    (hp₁ : ∀ k : ℤ, ¬((m + 1 : ℕ) : ℤ) ∣ k → IsUnit (((p ^ k : Rˣ) : R) - 1))
    {S : Matrix (V → ZMod 2) (V → ZMod 2) A}
    (hS : ∀ s s', S s s' ∈ (idealOfVars E R).map π)
    (h0 : ∀ s s', (hammingNorm s : ZMod (m + 1)) = hammingNorm s' → S s s' = 0)
    (hC : ∀ s s', (hammingNorm s : ZMod (m + 1)) ≠ hammingNorm s' →
      (exp S * (diagonal (fun s ↦ π (C ((p ^ hammingNorm s : Rˣ) : R))) *
        𝕄[fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2), fun e ↦ π (X e)]) *
        exp (-S) : Matrix (V → ZMod 2) (V → ZMod 2) A) s s' = 0)
    {s s' : V → ZMod 2} (hres : (hammingNorm s : ZMod (m + 1)) = hammingNorm s') :
    (log (diagonal (fun s ↦ π (C (((p ^ hammingNorm s)⁻¹ : Rˣ) : R))) *
      (exp S * (diagonal (fun s ↦ π (C ((p ^ hammingNorm s : Rˣ) : R))) *
        𝕄[fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2), fun e ↦ π (X e)]) *
        exp (-S))) : Matrix (V → ZMod 2) (V → ZMod 2) A) s s' ∈
      (idealOfVars E R).map π ^
        (m * (((hammingNorm s' : ℤ) - hammingNorm s).natAbs / (m + 1))) := by
  obtain ⟨f, hf⟩ := hπ ((log (diagonal (fun s ↦ π (C (((p ^ hammingNorm s)⁻¹ : Rˣ) : R))) *
    (exp S * (diagonal (fun s ↦ π (C ((p ^ hammingNorm s : Rˣ) : R))) *
      𝕄[fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2), fun e ↦ π (X e)]) *
      exp (-S))) : Matrix (V → ZMod 2) (V → ZMod 2) A) s s')
  rw [← hf]
  refine map_mem_map_idealOfVars_pow π hker f fun ν hν hcoeff ↦ ?_
  have hbound := natAbs_hammingNorm_sub_le_degree_add_one_of_coeff_generator_ne_zero π hπ hker
    a b hp₁ hS h0 hC hf hν hcoeff
  have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub (hammingNorm s) (hammingNorm s') (m + 1)).1
    (by exact_mod_cast hres)
  obtain ⟨q, hq⟩ := Int.natCast_dvd.1 hdvd
  rw [hq, Nat.mul_div_cancel_left _ m.succ_pos]
  rw [hq, add_mul, one_mul] at hbound
  obtain rfl | hq0 := q.eq_zero_or_pos
  · simp
  · omega

/-- **The degree bound for the normal form** (Li, Li, Qi and Sun, proof of Lemma A.3): a resonant
entry which changes the number of flipped spins by `h * (m + 1)` has degree at least `m * h`. -/
theorem conj_apply_mem_pow_of_resonant {N m : ℕ} (π : MvPolynomial E R →+* A)
    (hπ : Function.Surjective π) (hker : RingHom.ker π = idealOfVars E R ^ (N + 1))
    (a b : E → V) {p : Rˣ}
    (hp₁ : ∀ k : ℤ, ¬((m + 1 : ℕ) : ℤ) ∣ k → IsUnit (((p ^ k : Rˣ) : R) - 1))
    {S : Matrix (V → ZMod 2) (V → ZMod 2) A}
    (hS : ∀ s s', S s s' ∈ (idealOfVars E R).map π)
    (h0 : ∀ s s', (hammingNorm s : ZMod (m + 1)) = hammingNorm s' → S s s' = 0)
    (hC : ∀ s s', (hammingNorm s : ZMod (m + 1)) ≠ hammingNorm s' →
      (exp S * (diagonal (fun s ↦ π (C ((p ^ hammingNorm s : Rˣ) : R))) *
        𝕄[fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2), fun e ↦ π (X e)]) *
        exp (-S) : Matrix (V → ZMod 2) (V → ZMod 2) A) s s' = 0)
    {s s' : V → ZMod 2} (hres : (hammingNorm s : ZMod (m + 1)) = hammingNorm s') :
    (exp S * (diagonal (fun s ↦ π (C ((p ^ hammingNorm s : Rˣ) : R))) *
        𝕄[fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2), fun e ↦ π (X e)]) *
        exp (-S) : Matrix (V → ZMod 2) (V → ZMod 2) A) s s' ∈
      (idealOfVars E R).map π ^
        (m * (((hammingNorm s' : ℤ) - hammingNorm s).natAbs / (m + 1))) := by
  classical
  set I := (idealOfVars E R).map π with hI
  set c : (V → ZMod 2) → ZMod (m + 1) := fun s ↦ (hammingNorm s : ZMod (m + 1)) with hc
  set ρ : (V → ZMod 2) → (V → ZMod 2) → ℕ :=
    fun s t ↦ m * (((hammingNorm t : ℤ) - hammingNorm s).natAbs / (m + 1)) with hρ
  set D := diagonal (fun s : V → ZMod 2 ↦ π (C ((p ^ hammingNorm s : Rˣ) : R))) with hD
  set D' := diagonal (fun s : V → ZMod 2 ↦ π (C (((p ^ hammingNorm s)⁻¹ : Rˣ) : R))) with hD'
  set M := 𝕄[fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2), fun e ↦ π (X e)]
    with hM
  set T := exp S * (D * M) * exp (-S) with hT
  have hDD : D * D' = 1 := by
    rw [hD, hD', diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg diagonal (funext fun s ↦ ?_)
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  have hU : IsNilpotent (D' * T - 1) := by
    have hIN := Ideal.map_pow_eq_bot_of_le_ker π hker.ge
    refine isNilpotent_diagonal_inv_mul_exp_conj_sub_one hIN (M := M) (S := S)
      (d := fun s ↦ Units.map (π.comp C).toMonoidHom (p ^ hammingNorm s))
      (convolution_sub_one_mem _ _ fun e ↦
        Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨e, rfl⟩)) hS
  -- the matrices with the filtration of the resonant blocks
  set J : (V → ZMod 2) → (V → ZMod 2) → Ideal A :=
    fun s t ↦ if c s = c t then I ^ ρ s t else ⊥ with hJ
  have hone (s) : (1 : A) ∈ J s s := by simp [hJ, hρ]
  have hmul (s t u) : J s t * J t u ≤ J s u := by
    by_cases h₁ : c s = c t
    swap
    · simp [hJ, h₁]
    by_cases h₂ : c t = c u
    swap
    · simp [hJ, h₂]
    simp only [hJ, h₁, h₂, ite_true, ← pow_add]
    refine Ideal.pow_le_pow_right ?_
    simp only [hρ, ← mul_add]
    exact Nat.mul_le_mul_left _ (natAbs_div_le_add h₁)
  have hW : log (D' * T) ∈ subalgebraOfSubmodules J hone hmul := fun s t ↦ by
    by_cases h : c s = c t
    · rw [show J s t = I ^ ρ s t from ite_eq_left h]
      exact generator_apply_mem_pow_of_resonant π hπ hker a b hp₁ hS h0 hC h
    · rw [show J s t = ⊥ from ite_eq_right h, Ideal.mem_bot]
      refine log_apply_eq_zero_of_block c (fun s t hst ↦ ?_) h
      rw [hD', diagonal_mul, hC s t hst, mul_zero]
  have hexp := exp_mem_subalgebraOfSubmodules hW
  rw [IsNilpotent.exp_log hU] at hexp
  have h : (D' * T) s s' ∈ I ^ ρ s s' := by
    simpa only [show J s s' = I ^ ρ s s' from ite_eq_left hres] using hexp s s'
  rw [show T s s' = π (C ((p ^ hammingNorm s : Rˣ) : R)) * (D' * T) s s' by
    rw [← diagonal_mul (fun s : V → ZMod 2 ↦ π (C ((p ^ hammingNorm s : Rˣ) : R))),
      ← Matrix.mul_assoc, ← hD, hDD, Matrix.one_mul]]
  exact Ideal.mul_mem_left _ _ h

end Matrix

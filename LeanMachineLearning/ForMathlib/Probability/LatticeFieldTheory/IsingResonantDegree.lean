/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.ConvolutionConnectedSupport
public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.ConnectedDegree

/-!
# The degree bound for the resonant normal form of the Ising transfer matrix

The states are the spin configurations `V → ZMod 2` on a finite set of sites and each bond flips the
spins at its two ends. The weight of a state is `p ^ hammingNorm s` and its charge is the number of
flipped spins modulo `m`. A monomial of the entry `(s, s')` of the generator of the resonant normal
form changes the number of flipped spins by at most its degree plus one, so a change of this number
which keeps the charge, hence is a nonzero multiple of `m`, costs degree at least `m - 1`.

## Main results

* `Matrix.hammingNorm_sub_le_degree_add_one_of_coeff_generator_ne_zero`
* `Matrix.natAbs_hammingNorm_sub_le_degree_add_one_of_coeff_generator_ne_zero`
* `Matrix.le_degree_add_one_of_coeff_generator_ne_zero_of_resonant`

## References

* Zhiyuan Li, Peijun Li, Kuo Qi, Wenli Sun, *Geometry and formal convergence of the
  three-dimensional Ising free-energy*, arXiv:2612.02396, Lemma A.3 (the degree bound).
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
  classical
  have hd (s s' : V → ZMod 2) (h : (hammingNorm s : ZMod m) ≠ hammingNorm s') :
      IsUnit (((p ^ hammingNorm s' : Rˣ) : R) - (p ^ hammingNorm s : Rˣ)) := by
    have hk : ¬(m : ℤ) ∣ (hammingNorm s' : ℤ) - hammingNorm s := fun hk ↦ h <| by
      have := (ZMod.intCast_eq_intCast_iff_dvd_sub (hammingNorm s) (hammingNorm s') m).2 hk
      exact_mod_cast this
    have hsplit : (p ^ hammingNorm s' : Rˣ) =
        p ^ hammingNorm s * p ^ ((hammingNorm s' : ℤ) - hammingNorm s) := by
      rw [← zpow_natCast p (hammingNorm s), ← zpow_add, add_sub_cancel, zpow_natCast]
    rw [hsplit, Units.val_mul, ← mul_sub_one]
    exact (Units.isUnit _).mul (hp₁ _ hk)
  rw [← weight_eq_of_coeff_generator_convolution_ne_zero _ π hπ hker hd hS h0 hC hf hν hcoeff]
  refine Finsupp.hammingNorm_weight_boundary_le_degree_add_one a b ν fun W hW ↦ ?_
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

end Matrix

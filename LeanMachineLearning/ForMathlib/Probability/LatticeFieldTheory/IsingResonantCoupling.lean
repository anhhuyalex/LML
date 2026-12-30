/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingResonantDegree

/-!
# The couplings of the vacuum at the first resonance are spanning trees

In the resonant normal form for the charge `hammingNorm s` modulo `m + 1`, take a configuration `t`
with `m + 1` flipped spins. Its couplings with the empty configuration start in degree `m`, and a
monomial of degree at most `m` in them is squarefree, its bonds touch exactly the sites of `t`, each
with odd degree, and they form one bond less than sites: a spanning tree of `t` with all degrees
odd.

## Main results

* `Matrix.tree_of_coeff_coupling_ne_zero`

## References

* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, Lemmas A.4 and A.5. The argument through the
  generator, which agrees with the normal form in this degree, is from no source.
-/

public section

open Finset Matrix MvPolynomial IsNilpotent

namespace Matrix

local notation "𝕄[" δ ", " w "]" =>
  Matrix.of fun s s' ↦ ∑ b : Finset _ with ∑ e ∈ b, δ e = s' - s, ∏ e ∈ b, w e

variable {R A V E : Type*} [CommRing R] [Algebra ℚ R] [CommRing A] [Algebra ℚ A] [Fintype V]
  [DecidableEq V] [Fintype E]

/-- A coupling of the vacuum with a configuration of `m + 1` flipped spins agrees with the
generator, up to the weight of the row, modulo degree `m + 1`. -/
private lemma coupling_sub_generator_mem {N m : ℕ} (π : MvPolynomial E R →+* A)
    (hπ : Function.Surjective π) (hker : RingHom.ker π = idealOfVars E R ^ (N + 1))
    (a b : E → V) {p : Rˣ}
    (hp₁ : ∀ k : ℤ, ¬((m + 1 : ℕ) : ℤ) ∣ k → IsUnit (((p ^ k : Rˣ) : R) - 1))
    {S T : Matrix (V → ZMod 2) (V → ZMod 2) A}
    (hT : T = exp S * (diagonal (fun s ↦ π (C ((p ^ hammingNorm s : Rˣ) : R))) *
      𝕄[fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2), fun e ↦ π (X e)]) * exp (-S))
    (hS : ∀ s s', S s s' ∈ (idealOfVars E R).map π)
    (h0 : ∀ s s', (hammingNorm s : ZMod (m + 1)) = hammingNorm s' → S s s' = 0)
    (hC : ∀ s s', (hammingNorm s : ZMod (m + 1)) ≠ hammingNorm s' → T s s' = 0)
    {t : V → ZMod 2} (ht : hammingNorm t = m + 1) {s s' : V → ZMod 2}
    (hss : s = 0 ∧ s' = t ∨ s = t ∧ s' = 0) :
    T s s' - π (C ((p ^ hammingNorm s : Rˣ) : R)) *
        (log (diagonal (fun s ↦ π (C (((p ^ hammingNorm s)⁻¹ : Rˣ) : R))) * T) :
          Matrix (V → ZMod 2) (V → ZMod 2) A) s s' ∈
      (idealOfVars E R).map π ^ (m + 1) := by
  set J := (idealOfVars E R).map π with hJ
  set d : (V → ZMod 2) → Aˣ := fun s ↦ Units.map (π.comp C).toMonoidHom (p ^ hammingNorm s)
    with hd
  change T s s' - (d s : A) * log (diagonal (fun s ↦ (((d s)⁻¹ : Aˣ) : A)) * T) s s' ∈ J ^ (m + 1)
  set U := diagonal (fun s ↦ (((d s)⁻¹ : Aˣ) : A)) * T with hU
  have hI : J ^ (N + 1) = ⊥ := by
    rw [hJ, ← Ideal.map_pow, ← hker]
    exact (Ideal.map_eq_bot_iff_le_ker π).2 le_rfl
  have hU1 (x y) : (U - 1) x y ∈ J := by
    rw [hU, hT]
    exact diagonal_inv_mul_exp_conj_sub_one_mem (d := d) hI
      (convolution_sub_one_mem _ _ fun e ↦ Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨e, rfl⟩)) hS
      x y
  have hUn : IsNilpotent (U - 1) := isNilpotent_of_forall_mem hI hU1
  set W := log U with hW
  have hWmem (x y) : W x y ∈ J := log_apply_mem hUn hU1 x y
  have hWblock (x y : V → ZMod 2) (h : (hammingNorm x : ZMod (m + 1)) ≠ hammingNorm y) :
      W x y = 0 := by
    refine log_apply_eq_zero_of_block (fun s ↦ (hammingNorm s : ZMod (m + 1))) (fun x y h ↦ ?_) h
    have hxy : x ≠ y := by rintro rfl; exact h rfl
    rw [hU, diagonal_mul, hC x y h, mul_zero]
  have hTW : T = diagonal (fun s ↦ (d s : A)) * exp W := by
    rw [hW, exp_log hUn, hU, ← Matrix.mul_assoc, diagonal_mul_diagonal]
    simp
  have hsmall (u : V → ZMod 2) (hu : u ≠ 0) : W 0 u ∈ J ^ m ∧ W u 0 ∈ J ^ m := by
    by_cases hres : (hammingNorm u : ZMod (m + 1)) = 0
    · have hle : m ≤ m * (hammingNorm u / (m + 1)) :=
        Nat.le_mul_of_pos_right m (Nat.div_pos (Nat.le_of_dvd (hammingNorm_pos_iff.2 hu)
          ((ZMod.natCast_eq_zero_iff _ _).1 hres)) m.succ_pos)
      have hres0 : (hammingNorm u : ZMod (m + 1)) = hammingNorm (0 : V → ZMod 2) := by
        simpa using hres
      subst hT
      have h₁ := generator_apply_mem_pow_of_resonant π hπ hker a b hp₁ hS h0 hC hres0
      have h₂ := generator_apply_mem_pow_of_resonant π hπ hker a b hp₁ hS h0 hC hres0.symm
      simp only [hammingNorm_zero, Nat.cast_zero, zero_sub, sub_zero, Int.natAbs_neg,
        Int.natAbs_natCast] at h₁ h₂
      exact ⟨Ideal.pow_le_pow_right hle h₂, Ideal.pow_le_pow_right hle h₁⟩
    · rw [hWblock 0 u (by simpa using Ne.symm hres), hWblock u 0 (by simpa using hres)]
      exact ⟨zero_mem _, zero_mem _⟩
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  have key := exp_apply_sub_apply_mem_pow (J := J) (m := m) (W := W)
    (isNilpotent_of_forall_mem hI hWmem) hWmem (fun u hu ↦ (hsmall u hu).1)
    (fun u hu ↦ (hsmall u hu).2) ht0
  have h : T s s' - (d s : A) * W s s' = d s * (exp W s s' - W s s') := by
    rw [hTW, diagonal_mul, mul_sub]
  rw [h]
  refine Ideal.mul_mem_left _ _ ?_
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hss
  exacts [key.1, key.2]

/-- **The couplings at the first resonance are all odd spanning trees** (Li, Li, Qi and Sun, used in
Lemma A.5): a monomial of degree at most `m` of a coupling of the vacuum with a configuration `t` of
`m + 1` flipped spins is squarefree, has degree `m`, its bonds form a connected set, they touch
exactly the sites where their number is odd, which are those of `t`, and there is one site more than
there are bonds. -/
theorem tree_of_coeff_coupling_ne_zero {N m : ℕ} (hmN : m ≤ N) (π : MvPolynomial E R →+* A)
    (hπ : Function.Surjective π) (hker : RingHom.ker π = idealOfVars E R ^ (N + 1))
    (a b : E → V) {p : Rˣ}
    (hp₁ : ∀ k : ℤ, ¬((m + 1 : ℕ) : ℤ) ∣ k → IsUnit (((p ^ k : Rˣ) : R) - 1))
    {S T : Matrix (V → ZMod 2) (V → ZMod 2) A}
    (hT : T = exp S * (diagonal (fun s ↦ π (C ((p ^ hammingNorm s : Rˣ) : R))) *
      𝕄[fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2), fun e ↦ π (X e)]) * exp (-S))
    (hS : ∀ s s', S s s' ∈ (idealOfVars E R).map π)
    (h0 : ∀ s s', (hammingNorm s : ZMod (m + 1)) = hammingNorm s' → S s s' = 0)
    (hC : ∀ s s', (hammingNorm s : ZMod (m + 1)) ≠ hammingNorm s' → T s s' = 0)
    {t : V → ZMod 2} (ht : hammingNorm t = m + 1) {s s' : V → ZMod 2}
    (hss : s = 0 ∧ s' = t ∨ s = t ∧ s' = 0) {f : MvPolynomial E R} (hf : π f = T s s')
    {ν : E →₀ ℕ} (hν : ν.degree ≤ m) (hcoeff : f.coeff ν ≠ 0) :
    ν.degree = m ∧ (∀ e ∈ ν.support, ν e = 1) ∧
      (∀ W : Finset V, (∀ e ∈ ν.support, a e ∈ W ↔ b e ∈ W) →
        (∀ e ∈ ν.support, a e ∈ W) ∨ ∀ e ∈ ν.support, a e ∉ W) ∧
      Finsupp.weight (fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2)) ν = t ∧
      (univ.filter fun v ↦ t v ≠ 0) = ν.support.image a ∪ ν.support.image b ∧
      #(ν.support.image a ∪ ν.support.image b) = #ν.support + 1 := by
  have hdiff := coupling_sub_generator_mem π hπ hker a b hp₁ hT hS h0 hC ht hss
  set W : Matrix (V → ZMod 2) (V → ZMod 2) A :=
    log (diagonal (fun s ↦ π (C (((p ^ hammingNorm s)⁻¹ : Rˣ) : R))) * T) with hW
  obtain ⟨g, hg⟩ := hπ (W s s')
  set c : R := ((p ^ hammingNorm s : Rˣ) : R) with hc
  -- the two lifts agree through degree `m`
  have hsub : f - C c * g ∈ idealOfVars E R ^ (m + 1) := by
    have h : π (f - C c * g) ∈ (idealOfVars E R ^ (m + 1)).map π := by
      rwa [map_sub, map_mul, hf, hg, Ideal.map_pow]
    have h' := Ideal.mem_comap.2 h
    rw [Ideal.comap_map_of_surjective π hπ, ← RingHom.ker_eq_comap_bot, hker,
      sup_eq_left.2 (Ideal.pow_le_pow_right (by omega))] at h'
    exact h'
  have hcg : g.coeff ν ≠ 0 := fun h ↦ by
    refine hcoeff ?_
    have h' : (f - C c * g).coeff ν = 0 := by
      by_contra hne
      have := (mem_pow_idealOfVars_iff _ _).1 hsub ν (mem_support_iff.2 hne)
      omega
    simpa [coeff_C_mul, h] using h'
  rw [hW, hT] at hg
  have hgen := weight_eq_and_unsplittable_of_coeff_generator_ne_zero π hπ hker a b hp₁ hS h0
    (fun x y h ↦ hT ▸ hC x y h) hg
    (hν.trans hmN) hcg
  have hw : Finsupp.weight
      (fun e ↦ (Pi.single (a e) 1 + Pi.single (b e) 1 : V → ZMod 2)) ν = t := by
    rw [hgen.1]
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hss
    · rw [sub_zero]
    · rw [zero_sub]
      exact funext fun v ↦ ZMod.neg_eq_self_mod_two _
  have hle := Finsupp.hammingNorm_weight_boundary_le_degree_add_one a b ν hgen.2
  rw [hw, ht] at hle
  have htree := Finsupp.eq_one_of_hammingNorm_weight_boundary_eq a b ν hgen.2
    (by rw [hw, ht]; omega)
  rw [hw] at htree
  exact ⟨by omega, htree.1, hgen.2, hw, htree.2⟩

end Matrix

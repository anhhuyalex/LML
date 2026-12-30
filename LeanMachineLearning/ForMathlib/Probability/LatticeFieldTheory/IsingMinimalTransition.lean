/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.ConvolutionTreeNormalForm
public import LeanMachineLearning.ForMathlib.Combinatorics.OddTreeAmplitude
public import Mathlib.InformationTheory.Hamming

/-!
# The minimal transition of the Ising transfer matrix on a tree with odd degrees

The states are the spin configurations on the vertices of a tree with `2 r` vertices, all of odd
degree, each edge flips the spins at its two ends, and a state with `n` flipped spins has weight
`ζ ^ (n / 2)` for a primitive `r`th root of unity `ζ`. Over one variable for each edge with square
zero, the resonant normal form exists and its transition from the empty state to the state with all
spins flipped is the tree amplitude.

## Main results

* `SimpleGraph.IsTree.exists_exp_conj_apply_eq_treeAmplitude`

## References

* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, Lemma A.4.
-/

public section

open Finset Matrix MvPolynomial IsNilpotent

namespace SimpleGraph.IsTree

variable {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
/-- The spins flipped by a set of edges are those at the vertices where it has odd degree. -/
private lemma sum_incidence_eq (D : Finset G.edgeSet) :
    (∑ e ∈ D, fun x : W ↦ if x ∈ e.val then (1 : ZMod 2) else 0) =
      fun x ↦ if x ∈ G.oddVertices D then 1 else 0 := by
  funext x
  rw [Finset.sum_apply, sum_boole]
  split_ifs with h
  · exact ZMod.natCast_eq_one_iff_odd.2 ((G.mem_oddVertices _ _).1 h)
  · exact ZMod.natCast_eq_zero_iff_even.2
      (Nat.not_odd_iff_even.1 (mt (G.mem_oddVertices _ _).2 h))

omit [DecidableRel G.Adj] in
private lemma hammingNorm_sum_incidence (D : Finset G.edgeSet) :
    hammingNorm (∑ e ∈ D, fun x : W ↦ if x ∈ e.val then (1 : ZMod 2) else 0) =
      #(G.oddVertices D) := by
  rw [sum_incidence_eq, hammingNorm]
  exact congrArg card (by ext x; simp)

omit [DecidableRel G.Adj] [Fintype W] in
private lemma injective_sum_incidence [Finite W] (hG : G.IsTree) :
    Function.Injective fun D : Finset G.edgeSet ↦
      ∑ e ∈ D, fun x : W ↦ if x ∈ e.val then (1 : ZMod 2) else 0 := by
  cases nonempty_fintype W
  intro B C h
  set δ : G.edgeSet → W → ZMod 2 := fun e x ↦ if x ∈ e.val then 1 else 0 with hδ
  have h2 (e) : δ e + δ e = 0 := funext fun x ↦ CharTwo.add_self_eq_zero _
  have h0 : ∑ e ∈ symmDiff B C, δ e = 0 := by
    rw [sum_symmDiff_of_add_self δ h2, show ∑ e ∈ B, δ e = ∑ e ∈ C, δ e from h]
    exact funext fun x ↦ CharTwo.add_self_eq_zero _
  by_contra hne
  have hD : (symmDiff B C).Nonempty := ne_empty_iff_nonempty.1 (mt symmDiff_eq_bot.1 hne)
  have := (hG.oddVertices_nonempty hD).card_pos
  rw [← hammingNorm_sum_incidence, h0, hammingNorm_zero] at this
  exact lt_irrefl 0 this

/-- **The minimal transition amplitude** (Li, Li, Qi and Sun, Lemma A.4): on a tree with `2 r`
vertices of odd degree, at a primitive `r`th root of unity. -/
theorem exists_exp_conj_apply_eq_treeAmplitude (hG : G.IsTree) (hodd : ∀ x, Odd (G.degree x))
    {r : ℕ} (hr : 2 ≤ r) (hcard : Fintype.card W = 2 * r) {K : Type*} [Field K] [CharZero K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ r) :
    letI δ : G.edgeSet → W → ZMod 2 := fun e x ↦ if x ∈ e.val then 1 else 0
    letI x : G.edgeSet → MvPolynomial G.edgeSet K ⧸
        Ideal.span (Set.range fun e : G.edgeSet ↦ (X e : MvPolynomial G.edgeSet K) ^ 2) :=
      fun e ↦ Ideal.Quotient.mk _ (X e)
    letI T := diagonal (fun s : W → ZMod 2 ↦ algebraMap K _ (ζ ^ (hammingNorm s / 2))) *
      of fun s s' ↦ ∑ b : Finset G.edgeSet with ∑ e ∈ b, δ e = s' - s, ∏ e ∈ b, x e
    letI A := MvPolynomial G.edgeSet K ⧸
      Ideal.span (Set.range fun e : G.edgeSet ↦ (X e : MvPolynomial G.edgeSet K) ^ 2)
    ∃ S : Matrix (W → ZMod 2) (W → ZMod 2) A, IsNilpotent S ∧
      (∀ s s' : W → ZMod 2, ((hammingNorm s / 2 : ℕ) : ZMod r) = (hammingNorm s' / 2 : ℕ) →
        S s s' = 0) ∧
      (∀ s s' : W → ZMod 2, ((hammingNorm s / 2 : ℕ) : ZMod r) ≠ (hammingNorm s' / 2 : ℕ) →
        (exp S * T * exp (-S) : Matrix (W → ZMod 2) (W → ZMod 2) A) s s' = 0) ∧
      (exp S * T * exp (-S) : Matrix (W → ZMod 2) (W → ZMod 2) A) (fun _ ↦ 1) 0 =
        algebraMap K _ (G.treeAmplitude ζ) * ∏ e, x e := by
  classical
  set δ : G.edgeSet → W → ZMod 2 := fun e x ↦ if x ∈ e.val then 1 else 0 with hδ
  have huniv : ∑ e, δ e = fun _ ↦ 1 := by
    rw [hδ, sum_incidence_eq]
    refine funext fun x ↦ ite_eq_left ((G.mem_oddVertices _ _).2 ?_)
    rw [show #{e : G.edgeSet | x ∈ e.val} = G.degree x from card_incident x]
    exact hodd x
  have hne : Nonempty G.edgeSet := by
    have := hG.card_edgeFinset
    rw [edgeFinset_card] at this
    exact Fintype.card_pos_iff.1 (by omega)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  set d : (W → ZMod 2) → Kˣ := fun s ↦ Units.mk0 ζ hζ0 ^ (hammingNorm s / 2) with hd
  have hdval (s) : (d s : K) = ζ ^ (hammingNorm s / 2) := by rw [hd]; simp
  have hdiff (s s' : W → ZMod 2)
      (h : ((hammingNorm s / 2 : ℕ) : ZMod r) ≠ (hammingNorm s' / 2 : ℕ)) :
      IsUnit ((d s' : K) - d s) := by
    refine isUnit_iff_ne_zero.2 (sub_ne_zero.2 fun hpow ↦ h ?_)
    rw [hdval, hdval] at hpow
    rw [ZMod.natCast_eq_natCast_iff, hζ.eq_orderOf, ← Units.val_mk0 hζ0, orderOf_units]
    refine (pow_eq_pow_iff_modEq.1 (Units.ext ?_)).symm
    simpa using hpow
  have hproper (B : Finset G.edgeSet) (hB : B.Nonempty) (hB' : B ≠ univ) :
      ((hammingNorm (∑ e ∈ B, δ e) / 2 : ℕ) : ZMod r) ≠
        (hammingNorm (0 : W → ZMod 2) / 2 : ℕ) := by
    rw [hammingNorm_zero, Nat.zero_div, Nat.cast_zero, hδ, hammingNorm_sum_incidence, Ne,
      ZMod.natCast_eq_zero_iff]
    have heven := even_card_oddVertices (G := G) B
    have hpos := (hG.oddVertices_nonempty hB).card_pos
    have hlt := (card_lt_iff_ne_univ _).2 (hG.oddVertices_ne_univ hodd hB')
    rw [Nat.even_iff] at heven
    exact fun h ↦ by
      have := Nat.le_of_dvd (by omega) h
      omega
  have hd1 : d (∑ e, δ e) = 1 := by
    have : hammingNorm (fun _ : W ↦ (1 : ZMod 2)) = 2 * r := by
      simp [hammingNorm, hcard]
    refine Units.ext ?_
    rw [hdval, huniv, this, Nat.mul_div_cancel_left r two_pos, hζ.pow_eq_one, Units.val_one]
  obtain ⟨S, hS, h0, hC, hX⟩ := Matrix.exists_exp_conj_apply_eq_weakOrderSum δ
    (fun e ↦ funext fun x ↦ CharTwo.add_self_eq_zero _) hG.injective_sum_incidence
    (fun s ↦ ((hammingNorm s / 2 : ℕ) : ZMod r)) d hdiff (by simp [hd]) hd1 hproper
  simp only [hdval] at hC hX
  refine ⟨S, hS, h0, hC, ?_⟩
  rw [← huniv, hX, treeAmplitude_eq_weakOrderSum]
  congr 3
  funext B
  rw [hδ, hammingNorm_sum_incidence, Ring.inverse_eq_inv']

end SimpleGraph.IsTree

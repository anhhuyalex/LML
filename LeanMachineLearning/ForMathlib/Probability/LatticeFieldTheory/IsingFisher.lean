/-
Copyright (c) 2027 Alex Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingEnergy
public import Mathlib.Combinatorics.SimpleGraph.Metric
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingGauge
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Fisher's non-backtracking bound for the correlations of a ferromagnet

In a ferromagnetic Ising model without field, a walk which carries the correlation `⟨σ_a σ_z⟩` does
not have to return along the bond it just used. Removing the bonds at `a` one at a time gives
`⟨σ_a σ_z⟩ ≤ ∑_b tanh J_ab ⟨σ_b σ_z⟩'`, where `⟨·⟩'` is a model in which the bond `ab` has been
removed. On a graph of degree at most `k + 1` the correlations therefore decay exponentially as
soon as `k tanh J < 1`.

## Main results

* `SimpleGraph.integral_spin_mul_spin_le_sum_tanh_isingEnergy`: the one step bound.
* `SimpleGraph.integral_spin_mul_spin_le_pow_of_degree_le`: exponential decay.

## References

* M. E. Fisher, *Critical temperatures of anisotropic Ising lattices. II. General upper bounds*,
  Phys. Rev. 162 (1967), 480-485.
-/

public section

open MeasureTheory Real Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]

/-- The correlation of the spins at `a` and `b`, without field. -/
local notation "⟪" a ", " b "⟫[" J "]" =>
  ∫ x : V → ℤˣ, (((x a : ℤˣ) : ℤ) : ℝ) * (((x b : ℤˣ) : ℤ) : ℝ)
    ∂Measure.count.tilted (SimpleGraph.isingEnergy G 0 J)

/-- In a ferromagnet without field every pair correlation is nonnegative. -/
private lemma corr_nonneg {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e) (a b : V) :
    0 ≤ ⟪a, b⟫[J] := by
  refine (abs_nonneg _).trans ((abs_integral_tilted_isingEnergy_le (G := G) (G' := G) le_rfl
    (h := 0) (h' := 0) (J := J) (J' := J) (fun _ ↦ by simp) hJ
    (fun e he ↦ (abs_of_nonneg (hJ e he)).le)
    (Pi.evalMonoidHom (fun _ ↦ ℤˣ) a * Pi.evalMonoidHom (fun _ ↦ ℤˣ) b)).trans_eq
    (integral_congr_ae (.of_forall fun x ↦ by simp)))

/-- A spin all of whose bonds vanish is not correlated with any other spin. -/
private lemma corr_eq_zero {J : Sym2 V → ℝ} {a z : V} (haz : a ≠ z)
    (ha : ∀ y, G.Adj a y → J s(a, y) = 0) : ⟪a, z⟫[J] = 0 := by
  classical
  set ε : V → ℤˣ := Function.update 1 a (-1) with hε
  have hE : (G.isingEnergy (fun v ↦ (0 : V → ℝ) v * ((ε v : ℤ) : ℝ))
      fun e ↦ J e * (e.map fun v ↦ ((ε v : ℤ) : ℝ)).mul) = G.isingEnergy 0 J := by
    funext x
    simp only [isingEnergy_apply, Pi.zero_apply, zero_mul]
    refine congrArg _ (sum_congr rfl fun e he ↦ congrArg (· * _) ?_)
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := by simpa using he
      rcases eq_or_ne u a with rfl | hu
      · rw [ha v huv, zero_mul]
      rcases eq_or_ne v a with rfl | hv
      · rw [Sym2.eq_swap, ha u huv.symm, zero_mul]
      simp [hε, hu, hv]
  have h := G.integral_tilted_isingEnergy_gauge ε 0 J fun x : V → ℤˣ ↦
    (((x a : ℤˣ) : ℤ) : ℝ) * (((x z : ℤˣ) : ℤ) : ℝ)
  rw [hE] at h
  have hneg (x : V → ℤˣ) : ((((ε * x) a : ℤˣ) : ℤ) : ℝ) * ((((ε * x) z : ℤˣ) : ℤ) : ℝ) =
      -((((x a : ℤˣ) : ℤ) : ℝ) * (((x z : ℤˣ) : ℤ) : ℝ)) := by
    simp [hε, haz.symm]
  simp only [hneg, integral_neg] at h
  linarith

/-- **Removing one bond.** `⟨σ_a σ_z⟩` is at most the correlation without the bond `ab`, plus
`tanh J_ab` times the correlation of `b` and `z` without it. -/
private lemma corr_le_add [DecidableEq V] {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e)
    {a b : V} (hab : G.Adj a b) (z : V) :
    ⟪a, z⟫[J] ≤ ⟪a, z⟫[Function.update J s(a, b) 0] +
      tanh (J s(a, b)) * ⟪b, z⟫[Function.update J s(a, b) 0] := by
  classical
  set J₀ := Function.update J s(a, b) 0 with hJ₀
  have hJ₀0 : ∀ e ∈ G.edgeSet, 0 ≤ J₀ e := fun e he ↦ by
    rw [hJ₀, Function.update_apply]
    split_ifs
    exacts [le_rfl, hJ e he]
  set σ : V → (V → ℤˣ) → ℝ := fun v x ↦ (((x v : ℤˣ) : ℤ) : ℝ) with hσ
  have hsq (v : V) (x : V → ℤˣ) : σ v x = 1 ∨ σ v x = -1 := by
    rcases Int.units_eq_one_or (x v) with h | h <;> simp [hσ, h]
  have hsplit : G.isingEnergy 0 J =
      fun x ↦ G.isingEnergy 0 J₀ x + J s(a, b) * (σ a x * σ b x) := by
    funext x
    have he : s(a, b) ∈ G.edgeFinset := by simpa using hab
    simp only [isingEnergy_apply, Pi.zero_apply, zero_mul, sum_const_zero, zero_add]
    rw [← add_sum_erase _ _ he, ← add_sum_erase _ _ he, hJ₀, Function.update_self, zero_mul,
      zero_add, add_comm]
    refine congrArg₂ _ (sum_congr rfl fun e h ↦ ?_) (by simp [hσ])
    rw [Function.update_of_ne (ne_of_mem_erase h)]
  have hprod (x : V → ℤˣ) : σ a x * σ z x * (σ a x * σ b x) = σ b x * σ z x := by
    rcases hsq a x with h | h <;> rw [h] <;> ring
  have key := integral_count_tilted_add_mul_sign_mul (G.isingEnergy 0 J₀)
    (fun x ↦ σ a x * σ z x) (fun x ↦ σ a x * σ b x) (fun x ↦ by
      rcases hsq a x with h | h <;> rcases hsq b x with h' | h' <;> rw [h, h'] <;> norm_num)
    (J s(a, b))
  rw [← hsplit] at key
  simp only [hprod] at key
  have ht : 0 ≤ tanh (J s(a, b)) := Real.tanh_nonneg_iff.2 (hJ _ hab)
  refine key.trans_le (div_le_self (add_nonneg (corr_nonneg G hJ₀0 a z)
    (mul_nonneg ht (corr_nonneg G hJ₀0 b z))) ?_)
  exact le_add_of_nonneg_right (mul_nonneg ht (corr_nonneg G hJ₀0 a b))

/-- **Fisher's one step bound.** Let the bonds at `a` vanish outside `a`–`s`, and let `c` bound
`⟨σ_b σ_z⟩` for `b ∈ s` in every model obtained by removing bonds, among them `ab`. Then
`⟨σ_a σ_z⟩ ≤ ∑_{b ∈ s} tanh J_ab c`. -/
theorem integral_spin_mul_spin_le_sum_tanh_isingEnergy {a z : V} (haz : a ≠ z) {c : ℝ}
    (s : Finset V) (hs : ∀ b ∈ s, G.Adj a b) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e)
    (h0 : ∀ y, G.Adj a y → y ∉ s → J s(a, y) = 0)
    (hc : ∀ b ∈ s, ∀ J' : Sym2 V → ℝ, (∀ e, J' e = J e ∨ J' e = 0) → J' s(a, b) = 0 →
      ⟪b, z⟫[J'] ≤ c) :
    ⟪a, z⟫[J] ≤ ∑ b ∈ s, tanh (J s(a, b)) * c := by
  classical
  induction s using Finset.induction_on generalizing J with
  | empty => exact (corr_eq_zero G haz fun y hy ↦ h0 y hy (notMem_empty _)).le.trans (by simp)
  | @insert b s hb ih =>
    have hab : G.Adj a b := hs b (mem_insert_self _ _)
    set J₀ := Function.update J s(a, b) 0 with hJ₀
    have hsub (e : Sym2 V) : J₀ e = J e ∨ J₀ e = 0 := by
      rw [hJ₀, Function.update_apply]
      split_ifs
      exacts [.inr rfl, .inl rfl]
    have hne (y : V) (hy : y ≠ b) : J₀ s(a, y) = J s(a, y) :=
      Function.update_of_ne (fun h ↦ hy (Sym2.congr_right.1 h)) _ _
    have h1 : ⟪a, z⟫[J₀] ≤ ∑ y ∈ s, tanh (J₀ s(a, y)) * c := by
      refine ih (fun y hy ↦ hs y (mem_insert_of_mem hy)) J₀ (fun e he ↦ ?_) (fun y hy hys ↦ ?_)
        fun y hy J' hJ' hJ'0 ↦ hc y (mem_insert_of_mem hy) J' (fun e ↦ ?_) hJ'0
      · rcases hsub e with h | h <;> rw [h]
        exact hJ e he
      · rcases eq_or_ne y b with rfl | hyb
        · exact Function.update_self ..
        rw [hne y hyb]
        exact h0 y hy (by simp [hyb, hys])
      · rcases hJ' e with h | h
        · rw [h]
          exact hsub e
        · exact .inr h
    have h2 : ⟪b, z⟫[J₀] ≤ c := hc b (mem_insert_self _ _) J₀ hsub (Function.update_self ..)
    have h3 : ∑ y ∈ s, tanh (J₀ s(a, y)) * c = ∑ y ∈ s, tanh (J s(a, y)) * c :=
      sum_congr rfl fun y hy ↦ by rw [hne y (ne_of_mem_of_not_mem hy hb)]
    rw [sum_insert hb, add_comm]
    exact (corr_le_add G hJ hab z).trans (add_le_add (h1.trans_eq h3)
      (mul_le_mul_of_nonneg_left h2 (Real.tanh_nonneg_iff.2 (hJ _ hab))))

variable [DecidableRel G.Adj]

/-- The decay from a site at which at most `k` bonds are present. -/
private lemma corr_le_pow {k : ℕ} (hdeg : ∀ v, G.degree v ≤ k + 1) {t : ℝ} (ht : 0 ≤ t) (z : V)
    (n : ℕ) (a : V) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e)
    (hJt : ∀ e ∈ G.edgeSet, tanh (J e) ≤ t) (hk : #{y ∈ G.neighborFinset a | J s(a, y) ≠ 0} ≤ k)
    (hn : (n : ℕ∞) ≤ G.edist a z) : ⟪a, z⟫[J] ≤ (k * t) ^ n := by
  classical
  induction n generalizing a J with
  | zero =>
    have : IsProbabilityMeasure (Measure.count.tilted (G.isingEnergy 0 J)) :=
      isProbabilityMeasure_tilted .of_finite
    rw [pow_zero]
    refine (integral_mono .of_finite (integrable_const 1) fun x ↦ ?_).trans_eq (by simp)
    rcases Int.units_eq_one_or (x a) with h1 | h1 <;>
      rcases Int.units_eq_one_or (x z) with h2 | h2 <;> simp [h1, h2]
  | succ n ih =>
    have haz : a ≠ z := by
      rintro rfl
      simp at hn
    set s := {y ∈ G.neighborFinset a | J s(a, y) ≠ 0} with hs
    have hadj : ∀ b ∈ s, G.Adj a b := fun b hb ↦
      (G.mem_neighborFinset _ _).1 (mem_filter.1 hb).1
    refine (G.integral_spin_mul_spin_le_sum_tanh_isingEnergy haz (c := (k * t) ^ n) s hadj J hJ
      (fun y hy hys ↦ not_ne_iff.1 fun h ↦ hys (mem_filter.2
        ⟨(G.mem_neighborFinset _ _).2 hy, h⟩)) fun b hb J' hJ' hJ'0 ↦ ?_).trans ?_
    · have hab := hadj b hb
      have hJ'0' : ∀ e ∈ G.edgeSet, 0 ≤ J' e := fun e he ↦ by
        rcases hJ' e with h | h <;> rw [h]
        exact hJ e he
      refine ih b J' hJ'0' (fun e he ↦ ?_) ?_ ?_
      · rcases hJ' e with h | h <;> rw [h]
        exacts [hJt e he, tanh_zero.trans_le ht]
      · have hsub : {y ∈ G.neighborFinset b | J' s(b, y) ≠ 0} ⊆ (G.neighborFinset b).erase a :=
          fun y hy ↦ by
            obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
            refine mem_erase.2 ⟨fun h ↦ hy2 ?_, hy1⟩
            rw [h, Sym2.eq_swap, hJ'0]
        refine (card_le_card hsub).trans ?_
        rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 hab.symm),
          card_neighborFinset_eq_degree]
        have := hdeg b
        omega
      · have h1 : G.edist a z ≤ 1 + G.edist b z := (G.edist_triangle (v := b)).trans_eq
          (by rw [edist_eq_one_iff_adj.2 hab])
        have h2 := hn.trans h1
        rw [Nat.cast_add_one, add_comm] at h2
        exact (ENat.add_le_add_iff_left ENat.one_ne_top).1 h2
    · refine (sum_le_card_nsmul s _ (t * (k * t) ^ n) fun b hb ↦
        mul_le_mul_of_nonneg_right (hJt _ (hadj b hb)) (by positivity)).trans ?_
      rw [nsmul_eq_mul, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) (by positivity)

/-- **Exponential decay on a graph of bounded degree** (Fisher). If all degrees are at most `k + 1`
and `tanh J_e ≤ t` on every bond, then sites at distance more than `n` have a correlation at most
`(k + 1) t (k t) ^ n`. -/
theorem integral_spin_mul_spin_le_pow_of_degree_le {k : ℕ} (hdeg : ∀ v, G.degree v ≤ k + 1)
    {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e) {t : ℝ} (ht : 0 ≤ t)
    (hJt : ∀ e ∈ G.edgeSet, tanh (J e) ≤ t) {a z : V} {n : ℕ} (hn : (n : ℕ∞) < G.edist a z) :
    ⟪a, z⟫[J] ≤ (k + 1) * t * (k * t) ^ n := by
  classical
  have haz : a ≠ z := by
    rintro rfl
    simp at hn
  have hadj : ∀ b ∈ G.neighborFinset a, G.Adj a b := fun b hb ↦ (G.mem_neighborFinset _ _).1 hb
  refine (G.integral_spin_mul_spin_le_sum_tanh_isingEnergy haz (c := (k * t) ^ n)
    (G.neighborFinset a) hadj J hJ (fun y hy h ↦ absurd ((G.mem_neighborFinset _ _).2 hy) h)
    fun b hb J' hJ' hJ'0 ↦ ?_).trans ?_
  · have hab := hadj b hb
    refine corr_le_pow G hdeg ht z n b J' (fun e he ↦ ?_) (fun e he ↦ ?_) ?_ ?_
    · rcases hJ' e with h | h <;> rw [h]
      exact hJ e he
    · rcases hJ' e with h | h <;> rw [h]
      exacts [hJt e he, tanh_zero.trans_le ht]
    · have hsub : {y ∈ G.neighborFinset b | J' s(b, y) ≠ 0} ⊆ (G.neighborFinset b).erase a :=
        fun y hy ↦ by
          obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
          refine mem_erase.2 ⟨fun h ↦ hy2 ?_, hy1⟩
          rw [h, Sym2.eq_swap, hJ'0]
      refine (card_le_card hsub).trans ?_
      rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 hab.symm), card_neighborFinset_eq_degree]
      have := hdeg b
      omega
    · have h1 : G.edist a z ≤ 1 + G.edist b z := (G.edist_triangle (v := b)).trans_eq
        (by rw [edist_eq_one_iff_adj.2 hab])
      have h2 := (Order.add_one_le_of_lt hn).trans h1
      rw [add_comm] at h2
      exact (ENat.add_le_add_iff_left ENat.one_ne_top).1 h2
  · refine (sum_le_card_nsmul _ _ (t * (k * t) ^ n) fun b hb ↦
      mul_le_mul_of_nonneg_right (hJt _ (hadj b hb)) (by positivity)).trans ?_
    rw [nsmul_eq_mul, card_neighborFinset_eq_degree, mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast hdeg a

end SimpleGraph

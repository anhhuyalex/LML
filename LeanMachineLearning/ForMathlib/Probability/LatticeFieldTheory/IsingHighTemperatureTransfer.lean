/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.ConvolutionBlockDiagonalization
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.ConvolutionPow
public import LeanMachineLearning.ForMathlib.RingTheory.MvPowerSeries.LogPowApply

/-!
# The high-temperature transfer matrix

Take bonds `e` of a layer, each with a weight `w e` and a flip `δ e` of the state of the layer, and
a
weight `D s` for carrying the state `s` to the next layer. The transfer matrix is
`T s s' = D s * ∑ A, ∏ e ∈ A, w e` over the sets of bonds `A` which flip `s` to `s'`. In the Ising
model the state is the set of bonds crossing to the next layer, as an element of `V → ZMod 2`, the
flip of a bond is the indicator of its two ends, and `D s = x ^ hammingNorm s`.

## Main results

* `Ising.pow_highTemperature_apply`: `(T ^ N) 0 0` is the sum over the sets of bonds of the `N`
  layers whose flips add up to zero.
* `Ising.highTemperature_map_eq_single`: modulo an ideal containing the weights, `T` is the
  projector on the zero state.
* `Ising.sum_longitudinal_eq_sum_cylinder`: the longitudinal bonds are determined by the flips, so
  the layer sum is the even subgraph sum of the cylinder.
* `Ising.exists_coeff_logOf_cylinder`: the coefficients of the logarithm of the sum over `N` layers
  are affine in `N`.

## References

* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, equation (A.2) and Lemma A.2.
-/

public section

open Finset

namespace Ising

variable {E H R : Type*} [Fintype E] [Fintype H] [DecidableEq H] [AddCommGroup H]
  [CommRing R] (δ : E → H) (w : E → R) (D : H → R)

/-- **The transfer matrix identity**, equation (A.2) of Li, Li, Qi and Sun: the zero entry of the
`N`-th power is the sum over the sets of bonds `A t` of the layers whose flips add up to zero, the
`t`-th layer being left in the state given by the flips so far. -/
theorem pow_highTemperature_apply (N : ℕ) :
    (Matrix.of (fun s s' ↦ D s * ∑ A with ∑ e ∈ A, δ e = s' - s, ∏ e ∈ A, w e) ^ N) 0 0 =
      ∑ A : Fin N → Finset E with ∑ t, ∑ e ∈ A t, δ e = 0,
        ∏ t, D (∑ u with u < t, ∑ e ∈ A u, δ e) * ∏ e ∈ A t, w e := by
  classical
  rw [Matrix.pow_convolution_fiber_apply D (fun A ↦ ∑ e ∈ A, δ e) fun A ↦ ∏ e ∈ A, w e]
  simp only [zero_add]

omit [Fintype H] in
/-- Modulo an ideal containing the bond weights and the weights of the nonzero states, the transfer
matrix is the projector on the zero state. -/
theorem highTemperature_map_eq_single {I : Ideal R} (hw : ∀ e, w e ∈ I) (hD0 : D 0 = 1)
    (hD : ∀ s ≠ 0, D s ∈ I) :
    (Matrix.of fun s s' ↦ D s * ∑ A with ∑ e ∈ A, δ e = s' - s, ∏ e ∈ A, w e).map
      (Ideal.Quotient.mk I) = Matrix.single 0 0 1 := by
  classical
  have hw' (e : E) : Ideal.Quotient.mk I (w e) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (hw e)
  have hκ := Finset.map_sum_filter_prod_eq_ite δ w (Ideal.Quotient.mk I) hw'
  refine Matrix.map_convolution_eq_single (D := D)
    (κ := fun t ↦ ∑ A with ∑ e ∈ A, δ e = t, ∏ e ∈ A, w e) _ (fun s ↦ ?_) hκ
  rcases eq_or_ne s 0 with rfl | hs
  · simp [hD0]
  · rw [ite_eq_right hs, Ideal.Quotient.eq_zero_iff_mem.2 (hD s hs)]

/-- **The logarithm of the sum over `N` layers is affine in `N`** in each degree less than `N`, for
power series weights without constant term (Li, Li, Qi and Sun, Lemma A.2). -/
theorem exists_coeff_logOf_cylinder {σ K : Type*} [Finite σ] [CommRing K] [Algebra ℚ K]
    {w : E → MvPowerSeries σ K} {D : H → MvPowerSeries σ K}
    (hw : ∀ e, w e ∈ Ideal.span (Set.range MvPowerSeries.X)) (hD0 : D 0 = 1)
    (hD : ∀ s ≠ 0, D s ∈ Ideal.span (Set.range MvPowerSeries.X)) :
    ∃ μ a : MvPowerSeries σ K, MvPowerSeries.constantCoeff μ = 1 ∧
      MvPowerSeries.constantCoeff a = 1 ∧
      (∃ v : H → MvPowerSeries σ K, v 0 = 1 ∧ (Matrix.of fun s s' ↦
        D s * ∑ A with ∑ e ∈ A, δ e = s' - s, ∏ e ∈ A, w e).mulVec v = μ • v) ∧
      ∀ (N : ℕ) (d : σ →₀ ℕ), d.degree < N →
        MvPowerSeries.coeff d (MvPowerSeries.logOf (∑ A : Fin N → Finset E with
          ∑ t, ∑ e ∈ A t, δ e = 0, ∏ t, D (∑ u with u < t, ∑ e ∈ A u, δ e) * ∏ e ∈ A t, w e)) =
          MvPowerSeries.coeff d (MvPowerSeries.logOf a) +
            N • MvPowerSeries.coeff d (MvPowerSeries.logOf μ) := by
  obtain ⟨μ, a, hμ, ha, heig, h⟩ := MvPowerSeries.exists_coeff_logOf_pow_apply
    (highTemperature_map_eq_single δ w D hw hD0 hD)
  refine ⟨μ, a, hμ, ha, heig, fun N d hd ↦ ?_⟩
  rw [← pow_highTemperature_apply]
  exact h N d hd

omit [Fintype E] [Fintype H] [DecidableEq H] in
/-- The states of the longitudinal bonds satisfy the conservation law at every layer exactly when
they are the partial sums of the flips and the flips add up to zero. -/
private lemma cons_snoc_eq_partialSum_iff {n : ℕ} (b : Fin n → H) (h : Fin (n + 1) → H) :
    (∀ t, (Fin.cons 0 (Fin.snoc b 0) : Fin (n + 2) → H) t.succ =
        (Fin.cons 0 (Fin.snoc b 0) : Fin (n + 2) → H) t.castSucc + h t) ↔
      ∑ t, h t = 0 ∧ b = fun t ↦ Fin.partialSum h t.castSucc.succ := by
  set p : Fin (n + 2) → H := Fin.cons 0 (Fin.snoc b 0) with hp
  have hlast : Fin.partialSum h (Fin.last (n + 1)) = ∑ t, h t := by
    rw [Fin.partialSum, List.take_of_length_le (by simp), List.sum_ofFn]
  have hb (t : Fin n) : p t.castSucc.succ = b t := by simp [hp]
  have hend : p (Fin.last (n + 1)) = 0 := by simp [hp, ← Fin.succ_last]
  have hiff : (∀ t, p t.succ = p t.castSucc + h t) ↔ p = Fin.partialSum h := by
    refine ⟨fun hc ↦ funext fun i ↦ ?_, fun hc t ↦ by rw [hc, Fin.partialSum_succ]⟩
    induction i using Fin.induction with
    | zero => simp [hp]
    | succ i ih => rw [hc, ih, Fin.partialSum_succ]
  rw [hiff]
  refine ⟨fun hc ↦ ⟨by rw [← hlast, ← hc, hend], funext fun t ↦ by rw [← hb, hc]⟩,
    fun ⟨h0, hbe⟩ ↦ funext fun i ↦ ?_⟩
  cases i using Fin.cases with
  | zero => simp [hp]
  | succ i =>
    cases i using Fin.lastCases with
    | last => rw [Fin.succ_last, hend, hlast, h0]
    | cast t => rw [hb, hbe]

omit [Fintype E] in
/-- **The layer sum is the even subgraph sum of the cylinder.** Take `n + 1` layers, the states
`b t` of the longitudinal bonds between consecutive layers, none beyond the two ends, and ask that
at every layer the state changes by the flip of its bonds. Then `b` is determined by the bonds of
the layers, whose flips add up to zero. Over `V → ZMod 2` the condition says that every site has
even degree. -/
theorem sum_longitudinal_eq_sum_cylinder {α : Type*} [Fintype α] (δ : α → H) (ω : α → R)
    (hD0 : D 0 = 1) (n : ℕ) :
    ∑ p : (Fin (n + 1) → α) × (Fin n → H) with
        ∀ t, (Fin.cons 0 (Fin.snoc p.2 0) : Fin (n + 2) → H) t.succ =
          (Fin.cons 0 (Fin.snoc p.2 0) : Fin (n + 2) → H) t.castSucc + δ (p.1 t),
        (∏ t, ω (p.1 t)) * ∏ t, D (p.2 t) =
      ∑ A : Fin (n + 1) → α with ∑ t, δ (A t) = 0,
        ∏ t, D (∑ u with u < t, δ (A u)) * ω (A t) := by
  have hsum (h : Fin (n + 1) → H) (t : Fin (n + 1)) :
      ∑ u with u < t, h u = Fin.partialSum h t.castSucc :=
    (List.sum_take_ofFn h t).symm
  rw [sum_filter, Fintype.sum_prod_type, sum_filter]
  refine sum_congr rfl fun A _ ↦ ?_
  simp only [cons_snoc_eq_partialSum_iff _ fun t ↦ δ (A t), ite_and]
  split_ifs with h0
  · rw [sum_ite_eq' univ, ite_eq_left (mem_univ _), prod_mul_distrib, mul_comm]
    congr 1
    rw [Fin.prod_univ_succ (fun t ↦ D (∑ u with u < t, δ (A u)))]
    simp only [hsum, Fin.castSucc_zero, Fin.partialSum_zero, hD0, one_mul, Fin.succ_castSucc]
  · exact sum_const_zero

end Ising

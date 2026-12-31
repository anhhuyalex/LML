/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingClusterSeries
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingDropletDegree
public import LeanMachineLearning.ForMathlib.RingTheory.PowerSeries.InversionTranscendence
public import TauCeti.Algebra.Polynomial.Reverse

/-!
# The virial series of the Ising lattice gas is differentially transcendental

Reversed spins on `ℤ ^ d` form a lattice gas with pair weight `-1` on equal points, `q - 1` on
neighbours and `0` otherwise. Its virial series, the generating function `Φ` of the cluster sums of
the two-connected graphs, is differentially transcendental for `d ≥ 2` and transcendental `q`.

## Main results

* `Ising.algebraicIndependent_iterate_derivative_virialSeries`: the statement above.

## References

* J. Li, Y. Li, Y. Qi, H.-Y. Sun, arXiv:2612.31314 (2026), Theorem 6.6 and equations
  (6.21)–(6.23), for the density.
* K. Husimi, J. Chem. Phys. 18 (1950), 682–684.
-/

public section

open Finset PowerSeries TauCeti SimpleGraph Polynomial
open scoped Polynomial

namespace Ising

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The pair weight of the isotropic lattice gas with bond parameter `q`, on `ℤ ^ ι` written
multiplicatively. -/
local notation "ψ[" q "]" => fun e : Sym2 (Multiplicative (ι → ℤ)) ↦
  ite (Sym2.IsDiag (Sym2.map Multiplicative.toAdd e)) (-1)
    (@ite _ (∃ (i : ι) (x : ι → ℤ), Sym2.map Multiplicative.toAdd e = s(x, x + Pi.single i 1))
      (Classical.propDecidable _) (q - 1) 0)

/-- The sum of the cluster sums of the connected graphs on `n` vertices. -/
local notation "Cl[" q ", " n "]" =>
  ∑ G ∈ @Finset.filter _ (fun G : SimpleGraph (Fin n) ↦ G.Connected) (Classical.decPred _)
    Finset.univ, clusterWeight (Γ := Multiplicative (ι → ℤ)) ψ[q] (Fin n) G

variable {S T : Type*} [CommRing S] [CommRing T]

private lemma weight_mul (q : S) (g : Multiplicative (ι → ℤ)) (e) :
    ψ[q] (e.map (g * ·)) = ψ[q] e := by
  classical
  have hm : (e.map (g * ·)).map Multiplicative.toAdd =
      (e.map Multiplicative.toAdd).map (g.toAdd + ·) := by
    rw [Sym2.map_map, Sym2.map_map]
    rfl
  set v := g.toAdd
  set d := e.map Multiplicative.toAdd
  have h (i : ι) := exists_eq_bond_map_add_iff v (Pi.single i 1 : ι → ℤ) d
  simp only [hm, Sym2.isDiag_map (add_right_injective v)]
  refine if_congr Iff.rfl rfl ?_
  by_cases hb : ∃ (i : ι) (x : ι → ℤ), d = s(x, x + Pi.single i 1)
  · rw [ite_eq_left hb, ite_eq_left ((exists_congr h).2 hb)]
  · rw [ite_eq_right hb, ite_eq_right (mt (exists_congr h).1 hb)]

private lemma weight_finite (q : S) :
    {h : Multiplicative (ι → ℤ) | ψ[q] s(1, h) ≠ 0}.Finite := by
  classical
  refine (((Set.finite_range fun i : ι ↦ Pi.single (M := fun _ ↦ ℤ) i 1).union
    (Set.finite_range fun i : ι ↦ -Pi.single (M := fun _ ↦ ℤ) i 1)).insert 0).preimage
    (f := Multiplicative.toAdd) Multiplicative.toAdd.injective.injOn |>.subset fun h hh ↦ ?_
  change h.toAdd = 0 ∨ h.toAdd ∈ Set.range _ ∪ Set.range _
  by_cases h0 : h.toAdd = 0
  · exact .inl h0
  refine .inr ?_
  have hm : s((1 : Multiplicative (ι → ℤ)), h).map Multiplicative.toAdd = s(0, h.toAdd) := rfl
  have hd : ¬Sym2.IsDiag s(0, h.toAdd) := fun hd ↦ h0 (Sym2.mk_isDiag_iff.1 hd).symm
  change ψ[q] s(1, h) ≠ 0 at hh
  simp only [hm, hd, ite_false, ne_eq, ite_eq_right_iff, Classical.not_imp] at hh
  obtain ⟨⟨i, x, hx⟩, -⟩ := hh
  rcases Sym2.eq_iff.1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨i, by rw [h2, ← h1, zero_add]⟩
  · refine .inr ⟨i, ?_⟩
    rw [h2]
    exact neg_eq_of_add_eq_zero_left h1.symm

private lemma cluster_map (φ : S →+* T) (q : S) (n : ℕ) :
    Cl[φ q, n] = φ Cl[q, n] := by
  have h : (fun e ↦ ψ[φ q] e) = φ ∘ fun e ↦ ψ[q] e := by
    classical
    funext e
    simp only [Function.comp_apply]
    split_ifs <;> simp
  rw [map_sum]
  refine sum_congr rfl fun G _ ↦ ?_
  rw [h]
  exact clusterWeight_map φ (weight_mul q) (weight_finite q)

/-- On a pair that is a bond in at most one direction, the product over the directions is a single
case distinction. -/
private lemma weight_eq_prod {a : ι → ℝ} {t : ℝ} (ha : ∀ i, a i ^ 2 = t)
    (e : Sym2 (Multiplicative (ι → ℤ))) :
    ψ[t⁻¹] e = ite (Sym2.IsDiag (e.map Multiplicative.toAdd))
      (-1 : ℝ) ((∏ i, @ite ℝ (∃ x : ι → ℤ, e.map Multiplicative.toAdd = s(x, x + Pi.single i 1))
        (Classical.propDecidable _) ((a i ^ 2)⁻¹) 1) - 1) := by
  classical
  set d := e.map Multiplicative.toAdd
  refine ite_congr rfl (fun _ ↦ rfl) fun _ ↦ ?_
  have huniq (i j : ι) (hi : ∃ x, d = s(x, x + Pi.single i 1))
      (hj : ∃ x, d = s(x, x + Pi.single j 1)) : i = j := by
    obtain ⟨x, hx⟩ := hi
    obtain ⟨y, hy⟩ := hj
    by_contra hij
    have h := Sym2.eq_iff.1 (hx.symm.trans hy)
    have hsum (z : ι → ℤ) (k : ι) : ∑ l, (z + Pi.single k 1 : ι → ℤ) l = ∑ l, z l + 1 := by
      simp [sum_add_distrib]
    rcases h with ⟨rfl, h2⟩ | ⟨h1, h2⟩
    · have := congrFun (add_left_cancel h2) i
      simp [hij] at this
    · have h3 := congrArg (fun z : ι → ℤ ↦ ∑ l, z l) h1
      have h4 := congrArg (fun z : ι → ℤ ↦ ∑ l, z l) h2
      simp only [hsum] at h3 h4
      omega
  simp only [ha]
  by_cases h : ∃ (i : ι) (x : ι → ℤ), d = s(x, x + Pi.single i 1)
  · obtain ⟨i, hi⟩ := h
    rw [ite_eq_left ⟨i, hi⟩, prod_eq_single i (fun j _ hj ↦ ite_eq_right fun h ↦ hj (huniq j i h
      hi))
      (by simp), ite_eq_left hi]
  · rw [ite_eq_right h, prod_eq_one fun i _ ↦ ite_eq_right fun hi ↦ h ⟨i, hi⟩, sub_self]

private lemma eval_reverse_eq {K : Type*} [Field K] [CharZero K] (P : ℚ[X]) {t : K} (ht : t ≠ 0) :
    P.reverse.eval₂ (algebraMap ℚ K) t = t ^ P.natDegree * P.eval₂ (algebraMap ℚ K) t⁻¹ := by
  have h := Polynomial.eval₂_inv_reverse_mul_pow P (algebraMap ℚ K) (inv_ne_zero ht)
  rw [inv_inv] at h
  rw [← h, mul_left_comm, ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one]

private lemma eval_int_eq {K : Type*} [Field K] [CharZero K] (c : ℤ[X]) (t : K) :
    c.eval₂ (Int.castRingHom K) t = (c.map (Int.castRingHom ℚ)).eval₂ (algebraMap ℚ K) t := by
  rw [Polynomial.eval₂_map]
  exact congrArg (fun f ↦ c.eval₂ f t) (RingHom.ext_int _ _)

private lemma cluster_eq_eval {K : Type*} [Field K] [CharZero K] (t : K) (m : ℕ) :
    Cl[t, m] = (Cl[(Polynomial.X : ℚ[X]), m]).eval₂ (algebraMap ℚ K) t := by
  have h := cluster_map (ι := ι) (Polynomial.eval₂RingHom (algebraMap ℚ K) t) Polynomial.X m
  rwa [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] at h

/-- The fugacity coefficients as cluster sums, over any field of characteristic zero. -/
private lemma fugacity_coeff_eq {L : Type*} [Field L] [CharZero L] {y : L} (hy : y ≠ 0)
    {c : ℤ[X]} {m : ℕ}
    (hc : ∀ t : ℝ, 0 < t → c.eval₂ (Int.castRingHom ℝ) t =
      (t ^ Fintype.card ι) ^ m * ((m.factorial : ℝ)⁻¹ * (m * Cl[t⁻¹, m]))) :
    c.eval₂ (Int.castRingHom L) y =
      (y ^ Fintype.card ι) ^ m * ((m.factorial : L)⁻¹ * (m * Cl[y⁻¹, m])) := by
  set d := Fintype.card ι with hd
  set P : ℚ[X] := Cl[(Polynomial.X : ℚ[X]), m] with hP
  have hpoly : c.map (Int.castRingHom ℚ) * Polynomial.X ^ P.natDegree =
      Polynomial.C ((m.factorial : ℚ)⁻¹ * m) * Polynomial.X ^ (d * m) * P.reverse := by
    refine Polynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
      (Polynomial.eq_of_infinite_eval_eq _ _ ?_)
    refine Set.Infinite.mono (s := Set.Ioi (0 : ℝ)) (fun t ht ↦ ?_) (Set.Ioi_infinite 0)
    replace ht : 0 < t := Set.mem_Ioi.1 ht
    simp only [Set.mem_ofPred_eq, Polynomial.eval_map, Polynomial.eval₂_mul,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    rw [← eval_int_eq, hc t ht, eval_reverse_eq P ht.ne', cluster_eq_eval, ← hP, map_mul,
      map_inv₀, map_natCast, map_natCast, pow_mul]
    ring
  have h := congrArg (Polynomial.eval₂ (algebraMap ℚ L) y) hpoly
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
    eval_reverse_eq P hy] at h
  rw [← eval_int_eq] at h
  refine mul_right_cancel₀ (pow_ne_zero P.natDegree hy) (h.trans ?_)
  rw [cluster_eq_eval, ← hP, map_mul, map_inv₀, map_natCast, map_natCast, pow_mul]
  ring

/-- **The virial series is differentially transcendental.** For `d ≥ 2` and `q` transcendental,
the generating function of the cluster sums of the two-connected graphs of the lattice gas of
reversed spins satisfies no algebraic differential equation. -/
theorem algebraicIndependent_iterate_derivative_virialSeries (hd : 2 ≤ Fintype.card ι)
    {L : Type*} [Field L] [CharZero L] {q : L} (hq : Transcendental ℚ q) (r : ℕ) :
    AlgebraicIndependent L[X] fun j : Fin r ↦ (⇑(PowerSeries.derivative (R := L)))^[j]
      (egf fun k ↦ if k = 0 then 0 else
        ∑ H ∈ @Finset.filter _
          (fun H : SimpleGraph (Fin (k + 1)) ↦ H.Connected ∧ ¬∃ v, H.IsCutVertex v)
          (Classical.decPred _) Finset.univ,
          clusterWeight (Γ := Multiplicative (ι → ℤ)) ψ[q] (Fin (k + 1)) H) := by
  classical
  have hq0 : q ≠ 0 := fun h ↦ hq (h ▸ isAlgebraic_zero)
  set y := q⁻¹ with hy
  have hy0 : y ≠ 0 := inv_ne_zero hq0
  have hyq : y⁻¹ = q := inv_inv q
  have hytr : Transcendental ℚ y := fun h ↦ hq (hyq ▸ h.inv)
  obtain ⟨c, hc, hDT⟩ := exists_algebraicIndependent_iterate_derivative_density (ι := ι) hd
  set R : L⟦X⟧ := egf fun n ↦ (n : L) * Cl[q, n] with hR
  have hcoeff (m : ℕ) : coeff m R = (m.factorial : L)⁻¹ * (m * Cl[q, m]) := by
    rw [hR, coeff_egf, one_div, map_inv₀, map_natCast]
  have hident (m : ℕ) (hm : 1 ≤ m) : (c m).eval₂ (Int.castRingHom L) y =
      (y ^ Fintype.card ι) ^ m * coeff m R := by
    rw [hcoeff, ← hyq]
    refine fugacity_coeff_eq hy0 fun t ht ↦ ?_
    have hK : Real.exp (-4 * (-Real.log t / 4)) = t := by
      rw [show -4 * (-Real.log t / 4) = Real.log t by ring, Real.exp_log ht]
    set a : ι → ℝ := fun _ ↦ Real.exp (-2 * (-Real.log t / 4)) with ha
    have ha2 (i : ι) : a i ^ 2 = t := by
      rw [ha, sq, ← Real.exp_add, ← add_mul, show (-2 : ℝ) + -2 = -4 by norm_num, hK]
    have h1 := hc m hm (-Real.log t / 4)
    rw [hK, clusterCoefficient_eq_coeff_clusterWeight a (fun _ ↦ (Real.exp_pos _).ne') hm] at h1
    rw [← h1, prod_congr rfl fun i _ ↦ ha2 i, prod_const, card_univ, coeff_egf, one_div,
      map_inv₀, map_natCast]
    congr 3
    refine sum_congr rfl fun G _ ↦ ?_
    exact congrArg (fun f ↦ clusterWeight f (Fin m) G)
      (funext fun e ↦ (weight_eq_prod ha2 e).symm)
  have hyd : y ^ Fintype.card ι ≠ 0 := pow_ne_zero _ hy0
  have hG : PowerSeries.X * d⁄dX (PowerSeries.mk fun m ↦ (c m).eval₂ (Int.castRingHom L) y / m) =
      rescale (y ^ Fintype.card ι) R := by
    ext m
    cases m with
    | zero => simp [hcoeff]
    | succ m =>
      rw [coeff_succ_X_mul, PowerSeries.coeff_derivative, coeff_mk, coeff_rescale,
        ← hident _ m.succ_pos, Nat.cast_succ, div_mul_cancel₀ _ (Nat.cast_add_one_ne_zero m)]
  have hRDT (n : ℕ) : AlgebraicIndependent L[X] fun j : Fin n ↦
      (⇑(PowerSeries.derivative (R := L)))^[j] R := by
    have h := hDT L y hytr n
    rw [hG] at h
    have h' := algebraicIndependent_iterate_derivative_rescale (inv_ne_zero hyd) h
    rwa [rescale_rescale, mul_inv_cancel₀ hyd, rescale_one] at h'
  refine algebraicIndependent_iterate_derivative_of_eq_X_mul_exp (F := R) ?_ ?_ hRDT r
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_egf, ite_eq_left rfl, mul_zero]
  · convert egf_connected_sum_eq_X_mul_exp
      (isBlockMultiplicative_clusterWeight (f := ψ[q]) (weight_mul q) (weight_finite q))

end Ising

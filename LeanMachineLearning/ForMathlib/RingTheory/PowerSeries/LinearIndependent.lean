/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.Valuation.ValuationRing

/-!
# Linear independence of formal power series over polynomials

Independence over `R[X]` of series with coefficients in `R`

* is preserved by every extension `S` of `R` which is free as an `R`-module
  (`PowerSeries.linearIndependent_map_of_free`);
* follows, over a valuation ring, from independence of the reductions over the residue field
  (`PowerSeries.linearIndependent_of_linearIndependent_residue`).

## References

* Li, Li, Qi and Sun, *Differential transcendence and non-holonomicity of the three-dimensional
  Ising model*, arXiv:2612.02396, Lemma 4.3, for `ℚ ⊆ ℂ` and `ℤ_(2) → 𝔽₂`.
-/

public section

open Polynomial Finset
open scoped PowerSeries

variable {R S ι : Type*} [CommRing R]

/-- A polynomial acts on a series by multiplication. -/
lemma PowerSeries.polynomial_smul_eq_coe_mul {T : Type*} [CommRing T] (p : T[X]) (t : T⟦X⟧) :
    p • t = (p : T⟦X⟧) * t := by
  rw [Algebra.smul_def, PowerSeries.algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id]
  rfl

/-- **Descent of linear dependence.** Series over `R` which are linearly independent over `R[X]`
remain so over `S[X]` for a free extension `S` of `R`. -/
theorem PowerSeries.linearIndependent_map_of_free [CommRing S] [Algebra R S] [Module.Free R S]
    {f : ι → R⟦X⟧} (hf : LinearIndependent R[X] f) :
    LinearIndependent S[X] fun i ↦ (f i).map (algebraMap R S) := by
  classical
  refine linearIndependent_iff'.2 fun s g hg i hi ↦ ?_
  set b := Module.Free.chooseBasis R S
  -- apply a coordinate of the basis to the coefficients
  have hπ (j) (p : S[X]) : ∃ q : R[X], ∀ n, q.coeff n = b.coord j (p.coeff n) := by
    refine ⟨∑ n ∈ range (p.natDegree + 1), Polynomial.monomial n (b.coord j (p.coeff n)),
      fun n ↦ ?_⟩
    rw [finsetSum_coeff]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply, sum_ite_eq, mem_range]
    split_ifs with hn
    · rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  choose π hπ using hπ
  have hrel (j) : ∑ i ∈ s, π j (g i) • f i = 0 := by
    ext n
    have h := congrArg (fun t ↦ b.coord j (PowerSeries.coeff n t)) hg
    simp only [polynomial_smul_eq_coe_mul, map_sum, map_zero, PowerSeries.coeff_mul,
      Polynomial.coeff_coe,
      PowerSeries.coeff_map] at h ⊢
    rw [← h]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun x _ ↦ ?_
    rw [hπ, mul_comm ((g i).coeff x.1), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  ext n
  refine b.ext_elem fun j ↦ ?_
  have h := congrArg (fun p : R[X] ↦ p.coeff n) (linearIndependent_iff'.1 hf s _ (hrel j) i hi)
  simp only [hπ, b.coord_apply, AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply] at h ⊢
  rw [h, map_zero, zero_apply]

/-- In a valuation ring one element of a nonempty finite set divides all the others. -/
private lemma exists_forall_dvd [IsDomain R] [ValuationRing R] {t : Finset R} (ht : t.Nonempty) :
    ∃ c ∈ t, ∀ d ∈ t, c ∣ d := by
  induction ht using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t ha _ ih =>
    obtain ⟨c, hc, hcd⟩ := ih
    rcases ValuationRing.dvd_total a c with h | h
    · refine ⟨a, mem_cons_self _ _, fun d hd ↦ ?_⟩
      rcases mem_cons.1 hd with rfl | hd
      exacts [dvd_rfl, h.trans (hcd d hd)]
    · refine ⟨c, mem_cons.2 (Or.inr hc), fun d hd ↦ ?_⟩
      rcases mem_cons.1 hd with rfl | hd
      exacts [h, hcd d hd]

/-- **Independence from the reduction.** Over a valuation ring, series whose reductions are
linearly independent over the residue field are linearly independent over the polynomials. -/
theorem PowerSeries.linearIndependent_of_linearIndependent_residue [IsDomain R] [ValuationRing R]
    {f : ι → R⟦X⟧}
    (hf : LinearIndependent (IsLocalRing.ResidueField R)[X]
      fun i ↦ (f i).map (IsLocalRing.residue R)) : LinearIndependent R[X] f := by
  classical
  refine linearIndependent_iff'.2 fun s g hg i hi ↦ by_contra fun hgi ↦ ?_
  set t := s.biUnion fun i ↦ (g i).support.image (g i).coeff with ht
  have hmem {j n} (hj : j ∈ s) (hn : (g j).coeff n ≠ 0) : (g j).coeff n ∈ t :=
    mem_biUnion.2 ⟨j, hj, mem_image_of_mem _ (mem_support_iff.2 hn)⟩
  have htne : t.Nonempty := by
    obtain ⟨n, hn⟩ := support_nonempty.2 hgi
    exact ⟨_, hmem hi (mem_support_iff.1 hn)⟩
  obtain ⟨c, hc, hdvd⟩ := exists_forall_dvd htne
  obtain ⟨j₀, hj₀, hc'⟩ := mem_biUnion.1 hc
  obtain ⟨n₀, hn₀, rfl⟩ := mem_image.1 hc'
  have hc0 := mem_support_iff.1 hn₀
  have hdiv (j) (hj : j ∈ s) : Polynomial.C ((g j₀).coeff n₀) ∣ g j := by
    refine Polynomial.C_dvd_iff_dvd_coeff _ _ |>.2 fun n ↦ ?_
    rcases eq_or_ne ((g j).coeff n) 0 with h | h
    exacts [h ▸ dvd_zero _, hdvd _ (hmem hj h)]
  choose! g' hg' using hdiv
  have hrel : ∑ j ∈ s, g' j • f j = 0 := by
    have h : Polynomial.C ((g j₀).coeff n₀) • ∑ j ∈ s, g' j • f j = 0 := by
      rw [smul_sum, ← hg]
      exact sum_congr rfl fun j hj ↦ by rw [smul_smul, ← hg' j hj]
    rw [polynomial_smul_eq_coe_mul] at h
    refine (mul_eq_zero.1 h).resolve_left fun h0 ↦ hc0 ?_
    rwa [Polynomial.coe_eq_zero_iff, Polynomial.C_eq_zero] at h0
  have hred : ∑ j ∈ s, (g' j).map (IsLocalRing.residue R) •
      (f j).map (IsLocalRing.residue R) = 0 := by
    have h := congrArg (PowerSeries.map (IsLocalRing.residue R)) hrel
    simpa only [map_sum, map_zero, map_mul, PowerSeries.polynomial_smul_eq_coe_mul,
      Polynomial.polynomial_map_coe] using h
  have h := congrArg (fun p : (IsLocalRing.ResidueField R)[X] ↦ p.coeff n₀)
    (linearIndependent_iff'.1 hf s _ hred j₀ hj₀)
  have h1 : (g' j₀).coeff n₀ = 1 := by
    refine mul_left_cancel₀ hc0 ?_
    rw [← Polynomial.coeff_C_mul, ← hg' j₀ hj₀, mul_one]
  simp [h1] at h

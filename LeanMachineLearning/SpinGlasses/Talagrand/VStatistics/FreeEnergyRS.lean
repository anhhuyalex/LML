/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.TripleSum
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingPressureContinuity
import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingPressureOfField
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityModel
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointContinuity
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyBase
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyFormulaW
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyPressure
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpDerivativeAverage
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceBase
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.SmartPathDerivative
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointDerivative
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.TanhSqSqrt
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaFirstMoment
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingPressureZero
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyDensity

/-!
# Theorem 5.5.8: the free energy and the replica symmetric formula

Talagrand, *Spin Glasses* Vol. I, Section 5.5, proof of Theorem 5.5.8.  The repository's `N + 1` is
the book's `N`.  Writing `p_{N,M} = p_{N,M,1} = p_{N,M,0} + ∫_0^1 ∂_s p_{N,M,s} ds`, the book
reduces (5.104) to (5.105), `|∂_s p_{N,M,s} + (r/2)(1 - q)| ≤ K/√N`, which follows from the
derivative formula
`∂_s p_{N,M,s} = I + II = -(r/2)(1 - q) - (1/2) ν_s((R₁₂ - q)(T - r))` for `0 < s < 1` and the
Cauchy-Schwarz inequality once `ν_s((R₁₂ - q)²) ≤ K/N` is known for the interpolating system.  The
last bound ("one then extends (5.83) to the interpolating system") is
`exists_integral_interpAvg_overlap_sq_le`.

In the derivative formula `T` is the two-replica product `interpPairProduct`,
`I = -(1/2) ν_s((R₁₂ - q) T)` comes from Gaussian integration by parts in the field
(`FieldInterpolation/InterpolatingFieldStein.lean`), and `II = -(r/2)(1 - ν_s(R₁₂))` from Gaussian
integration by parts in the external field
(`FieldInterpolation/InterpolatingExternalFieldStein.lean`). The formula itself is
`hasDerivAt_interpPressure_eq` (`FieldInterpolation/InterpolatingPressureDerivative.lean`); its form
for a general field energy, `hasDerivAt_interpPressure_of_field`, is in
`FieldInterpolation/InterpolatingPressureOfField.lean`.

## Main declarations

* `SpinGlasses.interpPairProduct_eq`: for `V = pairFieldEnergy ((N+1)⁻¹) u` the sum
  `(N+1)⁻¹ ∑_k ∂_kV ∂_kV` of two replicas is `interpPairProduct`;
* `SpinGlasses.hasDerivAt_interpPressure`: **the derivative of `s ↦ p_{N,M,s}`** for the
  two-body energy of (5.11), the regrouped form used in (5.105);
* `SpinGlasses.abs_interpPairProduct_le`: `|T| ≤ α³ D²`;
* `SpinGlasses.abs_integral_interp_overlap_mul_le`: the Cauchy-Schwarz step of (5.105);
* `SpinGlasses.abs_pFree_sub_interpPressure_zero_add_le_of_abs_le`: the mean value step from a
  bound `B` on `ν_s((R₁₂ - q)(T - r))`, `|p_{N,M} - p_{N,M,0} + (r/2)(1 - q)| ≤ B/2`;
* `SpinGlasses.abs_pFree_sub_interpPressure_zero_add_le`: its case `B = C √m` (Cauchy-Schwarz);
* `SpinGlasses.exists_abs_pFree_sub_rs_le_of_overlap`: (5.104), with `RS(α)` as in the book
  (with `√r` in the spin term, as (5.88) gives), unconditional.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset Set
open scoped NNReal SpinGlasses.FreeEnergyNotation SpinGlasses.FieldEnergyNotation

namespace SpinGlasses

/-! ### The derivative of the interpolating pressure -/

section InterpolatingPressure

variable {N M : ℕ}

/-- For the two-body energy `pairFieldEnergy ((N+1)⁻¹) u`, the sum
`(N+1)⁻¹ ∑_k ∂_kV(S¹) ∂_kV(S²)` of the products of partial derivatives of the two replicas is the
three-index sum `interpPairProduct` of (5.105). -/
theorem interpPairProduct_eq (w : ℝ → ℝ → ℝ) (q s : ℝ) (ω : InterpDisorder N M)
    (τ : Fin 2 → InterpState N M) :
    interpPairProduct N M w q s ω τ = 1 / ((N : ℝ) + 1) * ∑ k : Fin M,
      pairFieldPartial (1 / ((N : ℝ) + 1)) w k (interpField N M q s ω (τ 0)) *
        pairFieldPartial (1 / ((N : ℝ) + 1)) w k (interpField N M q s ω (τ 1)) := by
  simp only [interpPairProduct, pairFieldPartial_def]
  rw [show (1 / ((N : ℝ) + 1)) ^ 3 = (1 / ((N : ℝ) + 1)) * (1 / ((N : ℝ) + 1)) ^ 2 by ring,
    mul_assoc]
  refine congrArg _ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_mul_mul_comm, Finset.sum_mul_sum]
  ring

/-- **The derivative of the interpolating pressure** (Theorem 5.5.8, end of the first paragraph of
the proof). For the two-body energy `pairFieldEnergy ((N+1)⁻¹) u` of (5.11), `0 < s < 1`,
`q ∈ [0, 1]` and `r ≥ 0`,
`∂p_{N,M,s}/∂s = -(r/2)(1 - q) - (1/2) ν_s((R₁₂ - q)(T - r))`, where `ν_s` is the average
`𝔼ᵢ⟨·⟩` of two replicas and `T = interpPairProduct` is the three-index sum of (5.105). Here
`-(1/2) ν_s((R₁₂ - q) T)` comes from Gaussian integration by parts in the field and
`-(r/2)(1 - ν_s(R₁₂))` from that in the external field. No symmetry of `u` is needed: the
second partial of `u` is `w(y, x)` by `PairPotential.hasFDerivAt`. -/
theorem hasDerivAt_interpPressure {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D) (N M : ℕ) {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 ≤ r) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s' : ℝ => interpPressure N M (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) q r s')
      (-(r / 2) * (1 - q) - 1 / 2 *
        𝔼ᵢ⟨((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) *
            (interpPairProduct N M w q s ω τ - r)⟩[N, M, ω, τ;
          pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, r, s]) s := by
  have h := hasDerivAt_interpPressure_of_field (N := N)
    (hu.toPairPotential.toField (M := M) (1 / ((N : ℝ) + 1))) hq hr hs
  simp_rw [← interpPairProduct_eq] at h
  exact h

end InterpolatingPressure

/-! ### The proof of Theorem 5.5.8 -/

/-- The three-index sum `T` of (5.105) is at most `(M / (N + 1))³ D²` in absolute value when
`|w| ≤ D`: there are at most `M³` terms, each bounded by `D²`, times `(N + 1)⁻³`. -/
theorem abs_interpPairProduct_le {w : ℝ → ℝ → ℝ} {D : ℝ} (hw : ∀ x y, |w x y| ≤ D) (N M : ℕ)
    (q s : ℝ) (ω : InterpDisorder N M) (τ : Fin 2 → InterpState N M) :
    |interpPairProduct N M w q s ω τ| ≤ ((M : ℝ) / ((N : ℝ) + 1)) ^ 3 * D ^ 2 := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hw 0 0)
  have hsum := Finset.abs_sum_sum_erase_sum_erase_le (univ : Finset (Fin M))
    (fun k₁ k₂ k₃ =>
      w (interpField N M q s ω (τ 0) k₁) (interpField N M q s ω (τ 0) k₂) *
      w (interpField N M q s ω (τ 1) k₁) (interpField N M q s ω (τ 1) k₃))
    (C := D ^ 2) fun k₁ k₂ k₃ => by
      rw [abs_mul, sq]
      exact mul_le_mul (hw _ _) (hw _ _) (abs_nonneg _) hD
  simp only [card_univ, Fintype.card_fin] at hsum
  have hcard : M * (M - 1) * (M - 1) ≤ M * M * M :=
    Nat.mul_le_mul (Nat.mul_le_mul_left M (Nat.sub_le M 1)) (Nat.sub_le M 1)
  simp only [interpPairProduct]
  have hc : 0 ≤ (1 / ((N : ℝ) + 1)) ^ 3 := by positivity
  rw [abs_mul, abs_of_nonneg hc]
  calc
    _ ≤ (1 / ((N : ℝ) + 1)) ^ 3 * ((M * M * M : ℕ) : ℝ) * D ^ 2 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hsum.trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (sq_nonneg D))) hc
    _ = _ := by push_cast; ring

/-- The overlap `R₁₂ - q` of two replicas is jointly measurable in the disorder and the replicas. -/
theorem measurable_interp_overlap_sub (N M : ℕ) (q : ℝ) :
    Measurable fun p : InterpDisorder N M × (Fin 2 → InterpState N M) =>
      (∑ i, (((p.2 0).1 i : ℤ) : ℝ) * (((p.2 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q := by
  fun_prop

/-- The overlap `R₁₂` of two replicas of `N + 1` spins satisfies `|R₁₂ - q| ≤ 1 + |q|`. -/
theorem abs_interp_overlap_sub_le {N M : ℕ} (q : ℝ) (τ : Fin 2 → InterpState N M) :
    |(∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q| ≤ 1 + |q| :=
  (abs_sub _ _).trans (add_le_add
    (by simpa [dotProduct, div_eq_inv_mul] using
      abs_inv_mul_units_dotProduct_le_one (by simp) (τ 0).1 (τ 1).1) le_rfl)

/-- **Cauchy-Schwarz step of (5.105).**  If `|f| ≤ C` and the overlap variance satisfies
`ν_s((R₁₂ - q)²) ≤ m`, then `|ν_s((R₁₂ - q) f)| ≤ C √m`.  This is the book's "Cauchy-Schwarz": the
second factor is only bounded, so only the second moment of `R₁₂ - q` enters, and the error has
the square-root rate. -/
theorem abs_integral_interp_overlap_mul_le {N M : ℕ} {V : (Fin M → ℝ) → ℝ}
    (hV : Measurable V) (q r s : ℝ)
    {f : InterpDisorder N M → (Fin 2 → InterpState N M) → ℝ} {C m : ℝ} (hC : 0 ≤ C)
    (hf : ∀ ω τ, |f ω τ| ≤ C)
    (hm : 𝔼ᵢ⟨((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) ^ 2⟩[N, M,
      ω, τ; V, q, r, s] ≤ m) :
    |𝔼ᵢ⟨((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) * f ω τ⟩[N, M,
      ω, τ; V, q, r, s]| ≤ C * √m := by
  have h := abs_integral_integral_pi_tilted_le_mul_sqrt (μ := interpBase N M) (ι := Fin 2)
    (E := fun ω x => interpEnergy N M V q r s ω x) (measurable_interpEnergy_uncurry N M hV q r s)
    (P := interpDisorderLaw N M)
    (G := fun ω τ => ((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) *
      f ω τ)
    (Φ := fun ω τ => (∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q)
    (measurable_interp_overlap_sub N M q) (fun _ τ => abs_interp_overlap_sub_le q τ) hC
    fun ω τ => by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hf ω τ) (abs_nonneg _)
  exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) hC)

/-- **The mean value step of Theorem 5.5.8, from a bound on the derivative.**  Let `r ≥ 0` and
`q ∈ [0, 1]`.  If `|ν_s((R₁₂ - q)(T - r))| ≤ B` for all `s ∈ (0, 1)`, then
`|p_{N,M} - p_{N,M,0} + (r/2)(1 - q)| ≤ B/2`.  Indeed `s ↦ p_{N,M,s} + s (r/2)(1 - q)` is
continuous on `[0, 1]` (`continuousOn_interpPressure`), has derivative
`-(1/2) ν_s((R₁₂ - q)(T - r))` on `(0, 1)` (`hasDerivAt_interpPressure`), and
`p_{N,M,1} = p_{N,M}` (`interpPressure_one`).  The book's `K/√N` bound (5.105) and the `K/N` bound
of Exercise 5.5.9 are two values of `B`. -/
theorem abs_pFree_sub_interpPressure_zero_add_le_of_abs_le
    {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D) (hsymm : ∀ x y, u x y = u y x) (N M : ℕ)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 ≤ r) {B : ℝ}
    (hB : ∀ s ∈ Ioo (0 : ℝ) 1,
      |𝔼ᵢ⟨((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) *
        (interpPairProduct N M w q s ω τ - r)⟩[N, M, ω, τ;
          pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, r, s]| ≤ B) :
    |pFree[N, M, u] - interpPressure N M (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) q r 0 +
      r / 2 * (1 - q)| ≤ B / 2 := by
  have hV := hu.toPairPotential.toField (M := M) (1 / ((N : ℝ) + 1))
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun s => interpPressure N M
      (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) q r s + s * (r / 2 * (1 - q)) := ⟨_, rfl⟩
  have hgc : ContinuousOn g (Icc 0 1) := by
    rw [hg]
    exact (continuousOn_interpPressure N M hV.continuous hV.abs_le q r).add
      (continuous_id.mul continuous_const).continuousOn
  have hgd : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ d, HasDerivAt g d s ∧ |d| ≤ B / 2 := by
    intro s hs
    obtain ⟨ν, hdν, hνb⟩ : ∃ ν : ℝ, HasDerivAt (fun s' : ℝ => interpPressure N M
        (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) q r s') (-(r / 2) * (1 - q) - 1 / 2 * ν) s ∧
        |ν| ≤ B := ⟨_, hasDerivAt_interpPressure hu N M hq hr hs, hB s hs⟩
    refine ⟨-(r / 2) * (1 - q) - 1 / 2 * ν + 1 * (r / 2 * (1 - q)), ?_, ?_⟩
    · rw [hg]
      exact hdν.add ((hasDerivAt_id s).mul_const _)
    · have e : -(r / 2) * (1 - q) - 1 / 2 * ν + 1 * (r / 2 * (1 - q)) = -(1 / 2 * ν) := by ring
      rw [e, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
  have hmv := norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo hgc hgd
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  rw [hg] at hmv
  simp only [one_mul, zero_mul, add_zero, sub_zero, abs_one, mul_one,
    interpPressure_one hsymm N M q r] at hmv
  rw [show pFree[N, M, u] - interpPressure N M (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) q r 0 +
      r / 2 * (1 - q) = (pFree[N, M, u] + r / 2 * (1 - q)) -
      interpPressure N M (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) q r 0 by ring]
  exact hmv

/-- **The mean value step of Theorem 5.5.8 as in the book.**  Let `r ≥ 0`, `q ∈ [0, 1]`.  If the
factor `T - r` of (5.105) is bounded by `C` and `ν_s((R₁₂ - q)²) ≤ m` for all `s ∈ (0, 1)`, then
`|p_{N,M} - p_{N,M,0} + (r/2)(1 - q)| ≤ (C/2) √m`: the Cauchy-Schwarz step
`abs_integral_interp_overlap_mul_le` bounds the derivative by `C √m`, and
`abs_pFree_sub_interpPressure_zero_add_le_of_abs_le` concludes. -/
theorem abs_pFree_sub_interpPressure_zero_add_le
    {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D) (hsymm : ∀ x y, u x y = u y x) (N M : ℕ)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 ≤ r) {C m : ℝ} (hC : 0 ≤ C)
    (hT : ∀ (s : ℝ) (ω : InterpDisorder N M) (τ : Fin 2 → InterpState N M),
      |interpPairProduct N M w q s ω τ - r| ≤ C)
    (hm : ∀ s ∈ Ioo (0 : ℝ) 1,
      𝔼ᵢ⟨((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) ^ 2⟩[N, M,
        ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, r, s] ≤ m) :
    |pFree[N, M, u] - interpPressure N M (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) q r 0 +
      r / 2 * (1 - q)| ≤ C / 2 * √m := by
  have hV := hu.toPairPotential.toField (M := M) (1 / ((N : ℝ) + 1))
  refine (abs_pFree_sub_interpPressure_zero_add_le_of_abs_le hu hsymm N M hq hr (B := C * √m)
    fun s hs => abs_integral_interp_overlap_mul_le (N := N) (M := M) hV.measurable q r s
      (f := fun ω τ => interpPairProduct N M w q s ω τ - r) hC (hT s) (hm s hs)).trans_eq ?_
  ring

/-- **Theorem 5.5.8 (5.104).**
There is a universal `c₀ ≥ 2` such that for every symmetric `PairPotentialTwo` with `D ≥ 1`
there is `Kc ≥ 0` with
`|p_{N,M} - RS(α)| ≤ Kc/√(N+1)`, `RS(α) = W(α, q) - (r/2)(1 - q) + E log ch(z √r) + log 2`,
for every solution `(q, r, γ)` of (5.46), (5.81), (5.82) at `α = M/(N+1)` with `c₀ α D ≤ 1`.
(The book prints `ch(z √q)`; `√r` is what (5.88) gives.)  The proof is the mean value inequality
of `abs_pFree_sub_interpPressure_zero_add_le` together with `p_{N,M,0}` from
`interpPressure_zero`, (5.91) (`exists_abs_pStar_sub_Wfun_le`) to replace `p*_{N,M}` by
`W(α, q)`, and the extension of (5.83) to the interpolating system
(`exists_integral_interpAvg_overlap_sq_le`, ultimately Corollary 5.5.3 for the interpolating
system, `exists_abs_deriv_interpAvg_le`).  Here `|T - r| ≤ 2 α³ D² ≤ 16 D²` since
`|T| ≤ α³ D²` (`abs_interpPairProduct_le`) and `0 ≤ r ≤ α³ D²` (`rStar_le`).  Of the book's
hypotheses, `r ≥ 0` and `q ∈ [0, 1]` are derived from (5.81), (5.82); `D ≥ 1` bounds `α` through
`le_two_of_mul_mul_le_one`. There is no restriction on `M`, as in the book: the extension of (5.83)
`exists_integral_interpAvg_overlap_sq_le` covers `M ≤ 2` by the crude derivative bound. -/
theorem exists_abs_pFree_sub_rs_le_of_overlap :
    ∃ c₀ : ℝ, 2 ≤ c₀ ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) → 1 ≤ D →
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {N M : ℕ} {α q r : ℝ}, α = M / ((N : ℝ) + 1) →
      c₀ * (α * D) ≤ 1 → ∀ {fp : ℝ → ℝ},
      (∀ y, fp y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u fp y) →
      r = α * rStar[q, fp] → q = (∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) →
      |pFree[N, M, u] - (Wfun[u, α, q] - r / 2 * (1 - q) +
        ∫ z : ℝ, Real.log (Real.cosh (z * √r)) ∂gaussianReal 0 1 + Real.log 2)| ≤
        Kc / √((N : ℝ) + 1) := by
  obtain ⟨c₁, -, hB'⟩ := exists_integral_interpAvg_overlap_sq_le
  obtain ⟨c₉, -, H1⟩ := exists_abs_pStar_sub_Wfun_le
  refine ⟨max (max c₉ c₁) 2, le_max_right _ _, ?_⟩
  intro u w w₁ w₂ w₁₁ w₁₂ w₂₂ D hu hsymm hD1
  obtain ⟨Kb, -, hBu⟩ := hB' hu hsymm
  have hP := hu.toPairPotential
  have hD : 0 ≤ D := hP.D_nonneg
  obtain ⟨K1, hK1, H1'⟩ := H1 hP.measurable_uncurry hP.abs_le hP.continuous_snd hsymm hD1
  refine ⟨K1 + 8 * D ^ 2 * √Kb, by positivity, ?_⟩
  intro N M α q r hα hc fp hγ hr hq
  have hℓ : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hαM : 0 ≤ α := by rw [hα]; positivity
  have hαD0 : 0 ≤ α * D := mul_nonneg hαM hD
  have hr0 : 0 ≤ r := by rw [hr]; exact mul_nonneg hαM (rStar_nonneg q fp)
  have hrle : r ≤ α ^ 3 * D ^ 2 := hr ▸ mul_rStar_le hP hαM hγ
  have hq01 : q ∈ Icc (0 : ℝ) 1 := by
    have := integral_tanh_sq_sqrt_mem_Icc_of_isProbabilityMeasure (gaussianReal 0 1) r
    rwa [← hq] at this
  have hc9 : c₉ * (α * D) ≤ 1 :=
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hαD0).trans hc
  have hc1 : c₁ * (α * D) ≤ 1 :=
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hαD0).trans hc
  have hα2 : α ≤ 2 :=
    le_two_of_mul_mul_le_one (le_max_right _ _) hαM hD1 hc
  have h91 := H1' (N := N) (M := M) (by rw [← hα]; exact hc9) q
  rw [← hα] at h91
  have hV := hP.toField (M := M) (1 / ((N : ℝ) + 1))
  have h8 : α ^ 3 ≤ 8 := (pow_le_pow_left₀ hαM hα2 3).trans_eq (by norm_num)
  have hC0 : 0 ≤ 2 * (α ^ 3 * D ^ 2) := by positivity
  have hT (s : ℝ) (ω : InterpDisorder N M) (τ : Fin 2 → InterpState N M) :
      |interpPairProduct N M w q s ω τ - r| ≤ 2 * (α ^ 3 * D ^ 2) := by
    rw [two_mul, hα]
    exact (abs_sub _ _).trans (add_le_add (abs_interpPairProduct_le hP.abs_partial_le N M q s ω τ)
      ((abs_of_nonneg hr0).trans_le (hα ▸ hrle)))
  have hsq : 0 < √((N : ℝ) + 1) := Real.sqrt_pos.2 hℓ
  have hmain :
      |pFree[N, M, u] - interpPressure N M (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) q r 0 +
        r / 2 * (1 - q)| ≤ 8 * D ^ 2 * √Kb / √((N : ℝ) + 1) := by
    refine (abs_pFree_sub_interpPressure_zero_add_le hu hsymm N M hq01 hr0 hC0 hT
      (m := Kb / ((N : ℝ) + 1)) (fun s hs =>
        hBu hα hc1 hD1 hγ hr hq ⟨hs.1.le, hs.2.le⟩)).trans ?_
    rw [Real.sqrt_div' Kb hℓ.le, show 2 * (α ^ 3 * D ^ 2) / 2 = α ^ 3 * D ^ 2 by ring,
      ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hsq.le
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h8 (sq_nonneg D)) (Real.sqrt_nonneg _)
  rw [interpPressure_zero hV.measurable hV.abs_le q r] at hmain
  rw [add_div]
  rw [abs_le] at h91 hmain ⊢
  constructor <;> linarith [h91.1, h91.2, hmain.1, hmain.2]

end SpinGlasses

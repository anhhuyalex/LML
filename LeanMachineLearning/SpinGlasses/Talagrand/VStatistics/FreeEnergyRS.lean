/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.TripleSum
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.CauchySchwarz
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointContinuity
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyEndpoints
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyFormulaW
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyPressure
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpDerivativeAverage
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpPressureAssembly
public import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingPressureContinuity
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceBase

/-!
# Theorem 5.5.8: the free energy and the replica symmetric formula

Talagrand, *Spin Glasses* Vol. I, Section 5.5, proof of Theorem 5.5.8.  The repository's `N + 1` is
the book's `N`.  Writing `p_{N,M} = p_{N,M,1} = p_{N,M,0} + ∫_0^1 ∂_s p_{N,M,s} ds`, the book
reduces (5.104) to (5.105), `|∂_s p_{N,M,s} + (r/2)(1 - q)| ≤ K/√N`, which follows from the
derivative formula
`∂_s p_{N,M,s} = -(r/2)(1 - q) - (1/2) ν_s((R₁₂ - q)(T - r))` and the Cauchy-Schwarz inequality once
`ν_s((R₁₂ - q)²) ≤ K/N` is known for the interpolating system.  The last bound ("one then extends
(5.83) to the interpolating system") is `exists_integral_interpAvg_overlap_sq_le`.

## Main declarations

* `SpinGlasses.abs_interpPairProduct_le`: `|T| ≤ α³ D²`;
* `SpinGlasses.abs_integral_interp_overlap_mul_le`: the Cauchy-Schwarz step of (5.105);
* `SpinGlasses.abs_pFree_sub_interpPressure_zero_add_le`: the mean value step,
  `|p_{N,M} - p_{N,M,0} + (r/2)(1 - q)| ≤ (C/2) √m`;
* `SpinGlasses.exists_abs_pFree_sub_rs_le_of_overlap`: (5.104), with `RS(α)` as in the book
  (with `√r` in the spin term, as (5.88) gives), unconditional.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function Finset
open scoped SpinGlasses.FreeEnergyNotation SpinGlasses.FieldEnergyNotation

namespace SpinGlasses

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

/-- **Cauchy-Schwarz step of (5.105).**  If `|f| ≤ C` and the overlap variance satisfies
`ν_s((R₁₂ - q)²) ≤ m`, then `|ν_s((R₁₂ - q) f)| ≤ C √m`.  This is the book's "Cauchy-Schwarz": the
second factor is only bounded, so only the second moment of `R₁₂ - q` enters, and the error has
the square-root rate. -/
theorem abs_integral_interp_overlap_mul_le {N M : ℕ} {V : (Fin M → ℝ) → ℝ} (hV : Measurable V)
    {B : ℝ} (hB : ∀ S, |V S| ≤ B) (q r s : ℝ)
    {f : InterpDisorder N M → (Fin 2 → InterpState N M) → ℝ} {C m : ℝ} (hC : 0 ≤ C)
    (hf : ∀ ω τ, |f ω τ| ≤ C)
    (hm : 𝔼ᵢ⟨((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) ^ 2⟩[N, M,
      ω, τ; V, q, r, s] ≤ m) :
    |𝔼ᵢ⟨((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) * f ω τ⟩[N, M,
      ω, τ; V, q, r, s]| ≤ C * √m := by
  have hprob : ∀ ω : InterpDisorder N M,
      IsProbabilityMeasure ((interpBase N M).tilted (interpEnergy N M V q r s ω)) := fun ω =>
    isProbabilityMeasure_tilted_interpEnergy_of_le N M hV (fun S => le_of_abs_le (hB S)) q r s ω
  have hprob2 : ∀ ω : InterpDisorder N M, IsProbabilityMeasure
      (Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω)) :=
    fun ω => by have := hprob ω; infer_instance
  have hRb (τ : Fin 2 → InterpState N M) :
      |(∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1)| ≤ 1 := by
    simpa [dotProduct, div_eq_inv_mul] using abs_card_inv_mul_dotProduct_le_one
      (fun i => (((τ 0).1 i : ℤ) : ℝ)) (fun i => (((τ 1).1 i : ℤ) : ℝ))
      (fun i => abs_units_cast_le_one _) (fun i => abs_units_cast_le_one _)
  have hUm : Measurable fun p : InterpDisorder N M × (Fin 2 → InterpState N M) =>
      |(∑ i, (((p.2 0).1 i : ℤ) : ℝ) * (((p.2 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q| := by
    fun_prop
  have hUb : ∀ (ω : InterpDisorder N M) (τ : Fin 2 → InterpState N M),
      |(|(∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q|)| ≤
        1 + |q| := fun ω τ => by
    rw [abs_abs]
    exact (abs_sub _ _).trans (add_le_add (hRb _) le_rfl)
  refine abs_integral_integral_le_mul_sqrt_of_abs_le
    (μ := fun ω => Measure.pi fun _ : Fin 2 => (interpBase N M).tilted
      (interpEnergy N M V q r s ω))
    (P := interpDisorderLaw N M)
    (F := fun ω τ => ((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) *
      f ω τ)
    (U := fun ω τ => |(∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q|)
    (fun ω => MemLp.of_bound (Measurable.of_uncurry_left (x := ω) (f := fun (ω : InterpDisorder N M)
        (τ : Fin 2 → InterpState N M) =>
      |(∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q|) hUm
      ).aestronglyMeasurable (1 + |q|) (ae_of_all _ fun τ => by
        rw [Real.norm_eq_abs]; exact hUb ω τ))
    (measurable_integral_pi_tilted (μ := interpBase N M)
      (E := fun ω x => interpEnergy N M V q r s ω x)
      (measurable_interpEnergy_uncurry N M hV q r s) hUm).aestronglyMeasurable
    ?_ hC (by simpa only [sq_abs] using hm) fun ω τ => ?_
  · simp_rw [sq_abs]
    refine integrable_integral_interp_pair_of_bound hV hB q r s
      (f := fun _ τ => ((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) -
        q) ^ 2) (by fun_prop) (C := (1 + |q|) ^ 2) fun ω τ => ?_
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans (add_le_add (hRb _) le_rfl)) 2
  · rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hf ω τ) (abs_nonneg _)

/-- **The mean value step of Theorem 5.5.8.**  Let `r ≥ 0`, `q ∈ [0, 1]`.  If the factor `T - r` of
(5.105) is bounded by `C` and `ν_s((R₁₂ - q)²) ≤ m` for all `s ∈ (0, 1)`, then
`|p_{N,M} - p_{N,M,0} + (r/2)(1 - q)| ≤ (C/2) √m`.  Indeed `s ↦ p_{N,M,s} + s (r/2)(1 - q)` is
continuous on `[0, 1]` (`continuousOn_interpPressure`), has derivative
`-(1/2) ν_s((R₁₂ - q)(T - r))`
on `(0, 1)` (`hasDerivAt_interpPressure`), of modulus at most `(C/2) √m`
(`abs_integral_interp_overlap_mul_le`), and `p_{N,M,1} = p_{N,M}` (`interpPressure_one`). -/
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
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun s => interpPressure N M
      (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) q r s + s * (r / 2 * (1 - q)) := ⟨_, rfl⟩
  have hgc : ContinuousOn g (Icc 0 1) := by
    rw [hg]
    exact (continuousOn_interpPressure N M hV.continuous hV.abs_le q r).add
      (continuous_id.mul continuous_const).continuousOn
  have hgd : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ d, HasDerivAt g d s ∧ |d| ≤ C / 2 * √m := by
    intro s hs
    have hd := hasDerivAt_interpPressure hu N M hq hr hs
    have hb := abs_integral_interp_overlap_mul_le (N := N) (M := M) hV.measurable hV.abs_le q r s
      (f := fun ω τ => interpPairProduct N M w q s ω τ - r) hC (hT s) (hm s hs)
    obtain ⟨ν, hdν, hνb⟩ : ∃ ν : ℝ, HasDerivAt (fun s' : ℝ => interpPressure N M
        (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) q r s') (-(r / 2) * (1 - q) - 1 / 2 * ν) s ∧
        |ν| ≤ C * √m := ⟨_, hd, hb⟩
    refine ⟨-(r / 2) * (1 - q) - 1 / 2 * ν + 1 * (r / 2 * (1 - q)), ?_, ?_⟩
    · rw [hg]
      exact hdν.add ((hasDerivAt_id s).mul_const _)
    · have e : -(r / 2) * (1 - q) - 1 / 2 * ν + 1 * (r / 2 * (1 - q)) = -(1 / 2 * ν) := by ring
      rw [e, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
  have hmv := abs_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo hgc hgd
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  rw [hg] at hmv
  simp only [one_mul, zero_mul, add_zero, sub_zero, abs_one, mul_one,
    interpPressure_one hsymm N M q r] at hmv
  rw [show pFree[N, M, u] - interpPressure N M (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) q r 0 +
      r / 2 * (1 - q) = (pFree[N, M, u] + r / 2 * (1 - q)) -
      interpPressure N M (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) q r 0 by ring]
  exact hmv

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
`le_two_of_mul_mul_le_one`. For `M < 3` the pointwise overlap bound `|R₁₂ - q| ≤ 2` suffices
because `|T - r| ≤ 2 α³ D²` and `α ≤ 2/(N+1)`. -/
theorem exists_abs_pFree_sub_rs_le_of_overlap :
    ∃ c₀ : ℝ, 2 ≤ c₀ ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) → 1 ≤ D →
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {N M : ℕ} {α q r : ℝ}, α = M / ((N : ℝ) + 1) →
      c₀ * (α * D) ≤ 1 → ∀ {fp : ℝ → ℝ}, Measurable fp →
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
  refine ⟨K1 + (8 * D ^ 2 * √Kb + 16 * D ^ 2), by positivity, ?_⟩
  intro N M α q r hα hc fp hγm hγ hr hq
  have hℓ : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hαM : 0 ≤ α := by rw [hα]; positivity
  have hαD0 : 0 ≤ α * D := mul_nonneg hαM hD
  have hr0 : 0 ≤ r := by rw [hr]; exact mul_nonneg hαM (rStar_nonneg q fp)
  have hrle : r ≤ α ^ 3 * D ^ 2 := by
    rw [hr]
    calc α * rStar[q, fp] ≤ α * (α * D) ^ 2 :=
          mul_le_mul_of_nonneg_left (rStar_le hP hαM hγm hγ) hαM
      _ = α ^ 3 * D ^ 2 := by ring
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
  have h8 : α ^ 3 ≤ 8 := by
    have := pow_le_pow_left₀ hαM hα2 3
    norm_num at this
    exact this
  have hC0 : 0 ≤ 2 * (α ^ 3 * D ^ 2) := by positivity
  have hT : ∀ (s : ℝ) (ω : InterpDisorder N M) (τ : Fin 2 → InterpState N M),
      |interpPairProduct N M w q s ω τ - r| ≤ 2 * (α ^ 3 * D ^ 2) := fun s ω τ => by
    have h1 := abs_interpPairProduct_le hP.abs_partial_le N M q s ω τ
    rw [← hα] at h1
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hr0]
    linarith
  have hsq : 0 < √((N : ℝ) + 1) := Real.sqrt_pos.2 hℓ
  have hmain :
      |pFree[N, M, u] - interpPressure N M (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) q r 0 +
        r / 2 * (1 - q)| ≤ (8 * D ^ 2 * √Kb + 16 * D ^ 2) / √((N : ℝ) + 1) := by
    by_cases hM : 3 ≤ M
    · refine (abs_pFree_sub_interpPressure_zero_add_le hu hsymm N M hq01 hr0 hC0 hT
        (m := Kb / ((N : ℝ) + 1)) (fun s hs =>
          hBu hM hα hc1 hD1 hγm hγ hr hq ⟨hs.1.le, hs.2.le⟩)).trans ?_
      rw [Real.sqrt_div' Kb hℓ.le, show 2 * (α ^ 3 * D ^ 2) / 2 = α ^ 3 * D ^ 2 by ring,
        ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hsq.le
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h8 (sq_nonneg D)) (Real.sqrt_nonneg _)).trans
        (le_add_of_nonneg_right (by positivity))
    · have hM2 : (M : ℝ) ≤ 2 := by exact_mod_cast (show M ≤ 2 by omega)
      have hαn : α ≤ 2 / ((N : ℝ) + 1) := by
        rw [hα]
        exact div_le_div_of_nonneg_right hM2 hℓ.le
      have hα3 : α ^ 3 ≤ 8 / ((N : ℝ) + 1) := by
        calc
          α ^ 3 = α ^ 2 * α := by ring
          _ ≤ 2 ^ 2 * (2 / ((N : ℝ) + 1)) :=
            mul_le_mul (pow_le_pow_left₀ hαM hα2 2) hαn hαM (by positivity)
          _ = _ := by ring
      have hvar (s : ℝ) :
          𝔼ᵢ⟨((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) ^ 2⟩[N, M,
            ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, r, s] ≤ 4 := by
        let ν (ω : InterpDisorder N M) :=
          Measure.pi fun _ : Fin 2 => (interpBase N M).tilted
            (interpEnergy N M (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) q r s ω)
        have (ω : InterpDisorder N M) : IsZeroOrProbabilityMeasure (ν ω) := by
          have := isProbabilityMeasure_tilted_interpEnergy_of_le N M hV.measurable
            hV.le q r s ω
          have : IsProbabilityMeasure (ν ω) := by dsimp only [ν]; infer_instance
          infer_instance
        have hbound (_ : InterpDisorder N M) (τ : Fin 2 → InterpState N M) :
            |(∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q| ≤ 2 := by
          simpa [div_eq_inv_mul, mul_comm] using abs_spin_overlap_sub_le_two hq01 (τ 0).1 (τ 1).1
        simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using
          (integral_integral_sq_le_of_abs_le (ν := ν) (P := interpDisorderLaw N M) hbound).2
      refine (abs_pFree_sub_interpPressure_zero_add_le hu hsymm N M hq01 hr0 hC0 hT
        (m := 4) (fun s _ => hvar s)).trans ?_
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
        div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      have hsize : (1 : ℝ) ≤ (N : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg N)
      calc
        2 * (α ^ 3 * D ^ 2) ≤ 16 * D ^ 2 / ((N : ℝ) + 1) := by
          convert mul_le_mul_of_nonneg_right hα3 (show 0 ≤ 2 * D ^ 2 by positivity) using 1 <;>
            ring
        _ ≤ 16 * D ^ 2 / √((N : ℝ) + 1) :=
          div_le_div_of_nonneg_left (by positivity) hsq (Real.sqrt_le_self_iff.mpr (Or.inr hsize))
        _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hsq.le
  rw [interpPressure_zero hV.measurable hV.abs_le q r] at hmain
  have e : pFree[N, M, u] - (Wfun[u, α, q] - r / 2 * (1 - q) +
      ∫ z : ℝ, Real.log (Real.cosh (z * √r)) ∂gaussianReal 0 1 + Real.log 2) =
      (pFree[N, M, u] - (Real.log 2 + (∫ z, Real.log (Real.cosh (z * √r)) ∂gaussianReal 0 1) +
        pStar[N, M, u, q]) + r / 2 * (1 - q)) + (pStar[N, M, u, q] - Wfun[u, α, q]) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [add_div]
  exact (add_le_add hmain h91).trans_eq (add_comm _ _)



end SpinGlasses

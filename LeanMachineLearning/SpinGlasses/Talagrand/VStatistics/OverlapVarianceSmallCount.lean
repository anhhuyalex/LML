/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpBridgeCrudeDerivative
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpBridgeInputs
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceBase
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceEndpoints
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceSymmetry

/-!
# The overlap variance (5.83) for at most two constraints

Talagrand, *Mean Field Models for Spin Glasses*, Section 5.5, (5.83) and its extension to the
interpolating system in the proof of Theorem 5.5.8. The book states these bounds without a minimum
number of constraints. The cavity proof removes three distinct constraints and so needs `M ≥ 3`;
for `M ≤ 2` the energy is a sum over at most one pair of constraints and the crude derivative bound
along the smart path is already of order `1/(N+1)`:

`ν((R₁₂ - q)²) ≤ 2/(N+1) + ν₁(g)`, `ν₀(g) = 0`, `|ν₁(g) - ν₀(g)| ≤ 512 D²/(N+1)`

for `g = (ε₁ε₂ - q)(R⁻₁₂ - q)` of (5.84), `|g| ≤ 4`, and `r ≤ α³ D² ≤ 8 D²/(N+1)`.

## Main declarations

* `SpinGlasses.abs_gObs_le`: `|g| ≤ 4` for `|q| ≤ 1`;
* `SpinGlasses.crude_endpoint_bound_le`: the crude derivative bound is at most `512 D²/m`;
* `SpinGlasses.exists_overlap_variance_le_smartPath_of_le_two`: **(5.83)** for the smart path and
  `M ≤ 2`;
* `SpinGlasses.exists_integral_interpAvg_overlap_sq_le_of_le_two`: **(5.83)** for the interpolating
  system and `M ≤ 2`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal SpinGlasses.FieldEnergyNotation SpinGlasses.FreeEnergyNotation
  SpinGlasses.InterpBridgeNotation SpinGlasses.InterpTimeNotation

namespace SpinGlasses

/-- **The crude endpoint bound is of order `1/m`.** For `M ≤ 2` constraints, the crude derivative
bound `2 · 2² · (M D'²/m + v) · 4` of the two-replica observable `g` of (5.84), with
`D' = |1/m| M D` the bound of the partials of the field energy `(1/m) ∑_{k₁<k₂} u`, is at most
`512 D²/m` when the variance `v` of the last field is at most `8 D²/m`. -/
theorem crude_endpoint_bound_le {M m D v : ℝ} (hM0 : 0 ≤ M) (hM : M ≤ 2) (hm : 1 ≤ m)
    (hv : v ≤ 8 * D ^ 2 / m) :
    2 * (2 : ℝ) ^ 2 * (M * (|1 / m| * M * D) ^ 2 / m + v) * 4 ≤ 512 * D ^ 2 / m := by
  have hm0 : 0 < m := by linarith
  rw [abs_of_pos (by positivity)]
  have h1 : M * (1 / m * M * D) ^ 2 / m = M ^ 3 * D ^ 2 / m ^ 3 := by
    field_simp
  have h2 : M ^ 3 ≤ 8 := by
    calc M ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ hM0 hM 3
      _ = 8 := by norm_num
  have h3 : M ^ 3 * D ^ 2 / m ^ 3 ≤ 8 * D ^ 2 / m := by
    have hm3 : m ≤ m ^ 3 := by nlinarith [sq_nonneg (m - 1), mul_pos hm0 hm0]
    calc M ^ 3 * D ^ 2 / m ^ 3 ≤ 8 * D ^ 2 / m ^ 3 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (sq_nonneg D)) (by positivity)
      _ ≤ 8 * D ^ 2 / m := div_le_div_of_nonneg_left (by positivity) hm0 hm3
  rw [h1]
  have : 2 * (2 : ℝ) ^ 2 * (M ^ 3 * D ^ 2 / m ^ 3 + v) * 4 ≤
      2 * (2 : ℝ) ^ 2 * (8 * D ^ 2 / m + 8 * D ^ 2 / m) * 4 := by gcongr
  refine this.trans_eq ?_
  ring

/-- **The observable `g = (ε₁ε₂ - q)(R⁻₁₂ - q)` of (5.84) is bounded by `4`** when `|q| ≤ 1`: the
factor `ε₁ε₂ - q` is at most `2` and `R⁻₁₂ - q` is at most `1 + |q|`. -/
theorem abs_gObs_le {N : ℕ} {q : ℝ} (hq : |q| ≤ 1) (t : Fin 2 → PerceptronSpin N) :
    |gObs[N, t, q]| ≤ 4 := by
  have h1 : |(((t 0).2 : ℤ) : ℝ) * (((t 1).2 : ℤ) : ℝ) - q| ≤ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_units_cast_eq_one, abs_units_cast_eq_one]
    linarith
  have h2 : |(∑ i : Fin N, (((t 0).1 i : ℤ) : ℝ) * (((t 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q| ≤
      2 := by
    refine (abs_sub _ _).trans ?_
    have := abs_inv_mul_dotProduct_le_one (c := (N : ℝ) + 1) (ι := Fin N) (by simp)
      (fun i => (((t 0).1 i : ℤ) : ℝ)) (fun i => (((t 1).1 i : ℤ) : ℝ))
      (fun i => abs_units_cast_le_one _) (fun i => abs_units_cast_le_one _)
    simp only [dotProduct, ← div_eq_inv_mul] at this
    linarith
  rw [abs_mul]
  nlinarith [abs_nonneg ((((t 0).2 : ℤ) : ℝ) * (((t 1).2 : ℤ) : ℝ) - q),
    abs_nonneg ((∑ i : Fin N, (((t 0).1 i : ℤ) : ℝ) * (((t 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q)]

/-- **(5.83) for the smart path when there are at most two constraints.** For a symmetric
`PairPotential`, every solution `(q, r, γ)` of (5.46), (5.81), (5.82) at a density `α ≤ M/(N+1)`
with `M ≤ 2` has `ν((R₁₂ - q)²) ≤ Kc/(N+1)` at the end of the smart path. The constant depends only
on `D`: no condition `c₀ α D ≤ 1` is needed, since `r ≤ α³ D² ≤ 8 D²/(N+1)`. Proof: (5.84)
(`overlap_sq_le_two_div_add`) gives `ν((R₁₂ - q)²) ≤ 2/(N+1) + ν₁(g)`; `ν₀(g) = 0` by
`integral_gObs_zero_eq_zero`; the crude derivative bound
(`abs_deriv_integral_integral_pi_smartPathFieldEnergy_le`) with `|g| ≤ 4` bounds
`|ν₁(g) - ν₀(g)|` by `512 D²/(N+1)` through `abs_sub_endpoints_le`. -/
theorem exists_overlap_variance_le_smartPath_of_le_two
    {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ} (hu : PairPotential u w w₁ D) (hsymm : ∀ x y, u x y = u y x) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {N M : ℕ} {α q r : ℝ}, M ≤ 2 → 0 ≤ α → α ≤ M / ((N : ℝ) + 1) →
      ∀ {γ : ℝ → ℝ}, Measurable γ →
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
      r = α * rStar[q, γ] → q = (∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) →
      𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, 1,
          smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
            gaussianReal 0 1) r.toNNReal] ≤ Kc / ((N : ℝ) + 1) := by
  have hD : 0 ≤ D := hu.D_nonneg
  refine ⟨2 + 512 * D ^ 2, by positivity, ?_⟩
  intro N M α q r hM hα0 hαM γ hγm hγ hr hq
  have hm : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hm0 : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  have hM2 : (M : ℝ) ≤ 2 := by exact_mod_cast hM
  have hr0 : 0 ≤ r := by rw [hr]; exact mul_nonneg hα0 (rStar_nonneg _ _)
  have hqI : q ∈ Set.Icc (0 : ℝ) 1 := by rw [hq]; exact integral_tanh_sq_sqrt_mem_Icc r
  have hv : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r hr0
  have hα2 : α ≤ 2 / ((N : ℝ) + 1) :=
    hαM.trans (div_le_div_of_nonneg_right hM2 hm0.le)
  have hrle : r ≤ 8 * D ^ 2 / ((N : ℝ) + 1) := by
    have h1 : r ≤ α ^ 3 * D ^ 2 := by
      rw [hr]
      calc α * rStar[q, γ] ≤ α * (α * D) ^ 2 :=
            mul_le_mul_of_nonneg_left (rStar_le hu hα0 hγm hγ) hα0
        _ = α ^ 3 * D ^ 2 := by ring
    have h2 : α ^ 3 ≤ 8 / ((N : ℝ) + 1) := by
      calc α ^ 3 ≤ (2 / ((N : ℝ) + 1)) ^ 3 := pow_le_pow_left₀ hα0 hα2 3
        _ = 8 / ((N : ℝ) + 1) ^ 3 := by field_simp; norm_num
        _ ≤ 8 / ((N : ℝ) + 1) :=
          div_le_div_of_nonneg_left (by norm_num) hm0
            (by nlinarith [sq_nonneg ((N : ℝ) + 1 - 1), mul_pos hm0 hm0])
    calc r ≤ α ^ 3 * D ^ 2 := h1
      _ ≤ 8 / ((N : ℝ) + 1) * D ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg D)
      _ = _ := by ring
  have hfield := hu.toField (M := M) (1 / ((N : ℝ) + 1))
  have hC : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      |deriv (fun s => 𝔼ᴿ⟨gObs[N, (fun r => (σ r).1), q]⟩[ω, σ; Fin 2,
          pairFieldEnergy (1 / ((N : ℝ) + 1)) u, s,
          smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
            gaussianReal 0 1) r.toNNReal]) t| ≤ 512 * D ^ 2 / ((N : ℝ) + 1) := fun t ht => by
    have hq1 : |q| ≤ 1 := abs_le.2 ⟨by linarith [hqI.1], hqI.2⟩
    have h := abs_deriv_integral_integral_pi_smartPathFieldEnergy_le
      (ρ := (Measure.count : Measure (PerceptronSpin N))) (R := Fin 2) hfield r.toNNReal
      (Pold := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1)
      (fun s => gObs[N, s, q]) (Cf := 4) (fun s => abs_gObs_le hq1 s) ht
    refine h.trans ?_
    rw [Fintype.card_fin, hv]
    exact crude_endpoint_bound_le (by positivity) hM2 hm hrle
  have hq1 : |q| ≤ 1 := abs_le.2 ⟨by linarith [hqI.1], hqI.2⟩
  have hend := abs_sub_endpoints_le hu N M r.toNNReal (fun s => gObs[N, s, q]) hC
  have hzero := integral_gObs_zero_eq_zero hu N M r.toNNReal q (by rw [hv]; exact hq)
  have hsite := overlap_sq_le_two_div_add hsymm hu.measurable_uncurry N M r.toNNReal q hq1
  rw [hzero, sub_zero] at hend
  have := (le_abs_self _).trans hend
  calc _ ≤ _ := hsite
    _ ≤ 2 / ((N : ℝ) + 1) + 512 * D ^ 2 / ((N : ℝ) + 1) := by linarith
    _ = _ := by ring

/-- **(5.83) for the interpolating system when there are at most two constraints.** The same
statement as `exists_overlap_variance_le_smartPath_of_le_two` for the Gibbs average `𝔼ᵢ` of the
interpolating Hamiltonian (5.87), uniformly in `s ∈ [0, 1]`, with `α = M/(N+1)`. Proof: the same
chain for the quenched average `𝔼ₑ`: `overlap_sq_le_two_div_add_extAvg` ((5.84) at `t = 1`),
`extAvg_zero_gObs_eq_zero` (`ν₀(g) = 0`), and `abs_extAvg_sub_le_of_abs_deriv_le` with the crude
derivative bound `abs_deriv_extAvg_le`; the variance of the last field is `s r ≤ r`. -/
theorem exists_integral_interpAvg_overlap_sq_le_of_le_two
    {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ} (hu : PairPotential u w w₁ D) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {N M : ℕ} {α q r : ℝ}, M ≤ 2 → α = M / ((N : ℝ) + 1) →
      ∀ {γ : ℝ → ℝ}, Measurable γ →
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
      r = α * rStar[q, γ] → q = (∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) →
      ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      𝔼ᵢ⟨((∑ i, ((((τ 0).1 i : ℤˣ) : ℤ) : ℝ) * ((((τ 1).1 i : ℤˣ) : ℤ) : ℝ)) / ((N : ℝ) + 1) -
          q) ^ 2⟩[N, M, ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, r, s] ≤
        Kc / ((N : ℝ) + 1) := by
  have hD : 0 ≤ D := hu.D_nonneg
  refine ⟨2 + 512 * D ^ 2, by positivity, ?_⟩
  intro N M α q r hM hαM γ hγm hγ hr hq s hs
  have hm : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hm0 : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  have hM2 : (M : ℝ) ≤ 2 := by exact_mod_cast hM
  have hα0 : 0 ≤ α := by rw [hαM]; positivity
  have hr0 : 0 ≤ r := by rw [hr]; exact mul_nonneg hα0 (rStar_nonneg _ _)
  have hqI : q ∈ Set.Icc (0 : ℝ) 1 := by rw [hq]; exact integral_tanh_sq_sqrt_mem_Icc r
  have hq1 : |q| ≤ 1 := abs_le.2 ⟨by linarith [hqI.1], hqI.2⟩
  have hsr0 : 0 ≤ s * r := mul_nonneg hs.1 hr0
  have hv : ((Real.toNNReal (s * r) : ℝ≥0) : ℝ) = s * r := Real.coe_toNNReal _ hsr0
  have hα2 : α ≤ 2 / ((N : ℝ) + 1) := by
    rw [hαM]; exact div_le_div_of_nonneg_right hM2 hm0.le
  have hrle : r ≤ 8 * D ^ 2 / ((N : ℝ) + 1) := by
    have h1 : r ≤ α ^ 3 * D ^ 2 := by
      rw [hr]
      calc α * rStar[q, γ] ≤ α * (α * D) ^ 2 :=
            mul_le_mul_of_nonneg_left (rStar_le hu hα0 hγm hγ) hα0
        _ = α ^ 3 * D ^ 2 := by ring
    have h2 : α ^ 3 ≤ 8 / ((N : ℝ) + 1) := by
      calc α ^ 3 ≤ (2 / ((N : ℝ) + 1)) ^ 3 := pow_le_pow_left₀ hα0 hα2 3
        _ = 8 / ((N : ℝ) + 1) ^ 3 := by field_simp; norm_num
        _ ≤ 8 / ((N : ℝ) + 1) :=
          div_le_div_of_nonneg_left (by norm_num) hm0
            (by nlinarith [sq_nonneg ((N : ℝ) + 1 - 1), mul_pos hm0 hm0])
    calc r ≤ α ^ 3 * D ^ 2 := h1
      _ ≤ 8 / ((N : ℝ) + 1) * D ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg D)
      _ = _ := by ring
  have hsrle : s * r ≤ 8 * D ^ 2 / ((N : ℝ) + 1) :=
    ((mul_le_of_le_one_left hr0 hs.2)).trans hrle
  have hV := hu.toField (M := M) (1 / ((N : ℝ) + 1))
  have hC : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      |deriv (fun t' => 𝔼ₑ⟨gObs[N, (fun l => (τ l).1), q]⟩[τ; N, M, Fin 2,
        pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, r, s, Real.toNNReal (s * r), t']) t| ≤
        512 * D ^ 2 / ((N : ℝ) + 1) := fun t ht => by
    have h := abs_deriv_extAvg_le hV hs.2 q r (Real.toNNReal (s * r))
      (fun σ => gObs[N, σ, q]) (Cf := 4) (fun σ => abs_gObs_le hq1 σ) ht
    refine h.trans ?_
    rw [Fintype.card_fin, hv]
    exact crude_endpoint_bound_le (by positivity) hM2 hm hsrle
  have hend : |𝔼ₑ⟨gObs[N, (fun l => (τ l).1), q]⟩[τ; N, M, Fin 2,
        pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, r, s, Real.toNNReal (s * r), 1] -
      𝔼ₑ⟨gObs[N, (fun l => (τ l).1), q]⟩[τ; N, M, Fin 2,
        pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, r, s, Real.toNNReal (s * r), 0]| ≤
      512 * D ^ 2 / ((N : ℝ) + 1) :=
    abs_extAvg_sub_le_of_abs_deriv_le hV hs.2 q r (Real.toNNReal (s * r))
      (fun σ => gObs[N, σ, q]) hC
  have hzero := extAvg_zero_gObs_eq_zero (N := N) hV.measurable hV.le hs.1 hs.2 hr0 hv q hq
  have hsite := overlap_sq_le_two_div_add_extAvg (N := N) hV.measurable hV.le q r s
    (Real.toNNReal (s * r)) hq1
  rw [← extAvg_overlap_sq_one_eq_interpAvg hV.measurable hV.le q r s (Real.toNNReal (s * r))]
  rw [hzero, sub_zero] at hend
  have := (le_abs_self _).trans hend
  calc _ ≤ _ := hsite
    _ ≤ 2 / ((N : ℝ) + 1) + 512 * D ^ 2 / ((N : ℝ) + 1) := by linarith
    _ = _ := by ring

end SpinGlasses

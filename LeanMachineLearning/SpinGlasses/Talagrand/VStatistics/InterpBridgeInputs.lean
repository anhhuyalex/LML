/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpBridge
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.DecoupledEndpoint
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpSiteSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiSnoc
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceBase
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpTimeDerivativeIntegrated
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpTimeEndpoint
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceEndpoints

/-!
# Bridge between the interpolating system and the smart-path overlap inequality: inputs

Talagrand, *Mean Field Models for Spin Glasses*, Section 5.5 (proof of Theorem 5.5.8). The
inputs `h_site`, `h_zero`, `h_sqrt` of `exists_overlap_inequality_of_inputs` and the Grönwall
comparison (Corollary 5.2.3), for the quenched interpolating average `𝔼ₑ`
(`SpinGlasses.InterpBridgeNotation`).

## Main declarations

* `SpinGlasses.extAvg_overlap_sq_one_eq_interpAvg`: at `t = 1`, `𝔼ₑ((R₁₂ - q)²)` is the average
  `ν_s((R₁₂ - q)²) = 𝔼ᵢ(…)` of the interpolating Hamiltonian (5.87);
* `SpinGlasses.overlap_sq_le_two_div_add_extAvg`: (5.84) at `t = 1`, `h_site`.
* `SpinGlasses.sqrt_extAvg_gObs_sq_le`: (5.85), `h_sqrt`.
* `SpinGlasses.extAvg_zero_gObs_eq_zero`: Lemma 5.2.1 at `t = 0`, `h_zero`.
* `SpinGlasses.extAvg_pairFieldEnergy_le_exp_sixteen_mul`,
  `SpinGlasses.sqrt_extAvg_pairFieldEnergy_le_exp_eight_mul`: Corollary 5.2.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped NNReal SpinGlasses.InterpTimeNotation SpinGlasses.FreeEnergyNotation
  SpinGlasses.FieldEnergyNotation SpinGlasses.InterpBridgeNotation

namespace SpinGlasses

/-- **`h_sqrt` for the interpolating system (5.85).** For every `t`,
`ν_{t,s}(g²)^{1/2} ≤ 2 (ν_{t,s}((R₁₂ - q)²)^{1/2} + 1/(N+1))` with `g = (ε₁ε₂ - q)(R⁻₁₂ - q)`,
for the quenched interpolating average `𝔼ₑ` (`sqrt_gObs_sq_le_of_forall_le_mul_add` with
`extAvg_le_of_le`). -/
theorem sqrt_extAvg_gObs_sq_le {N M : ℕ} {V : (Fin M → ℝ) → ℝ} (hV : Measurable V) {B : ℝ}
    (hB : ∀ S, V S ≤ B) (q r s : ℝ) (v : ℝ≥0) (t : ℝ) (hq : |q| ≤ 1) :
    √(𝔼ₑ⟨gObs[N, (fun l => (τ l).1), q] ^ 2⟩[τ; N, M, Fin 2, V, q, r, s, v, t]) ≤
      2 * (√(𝔼ₑ⟨R₁₂[N, τ, q] ^ 2⟩[τ; N, M, Fin 2, V, q, r, s, v, t]) +
        1 / ((N : ℝ) + 1)) :=
  sqrt_gObs_sq_le_of_forall_le_mul_add hq
    (E := fun F => 𝔼ₑ⟨F (fun l => (τ l).1)⟩[τ; N, M, Fin 2, V, q, r, s, v, t])
    (fun F G _ _ h => extAvg_le_of_le hV hB q r s v t F G h)
    (integral_nonneg fun _ => integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)

/-- **The spin-only average of `(R₁₂ - q)²` at `t = 1` is the average of the interpolating
Hamiltonian (5.87).**  `ν_{1,s}((R₁₂ - q)²)` for the quenched interpolating average `𝔼ₑ` equals the
two-replica average `𝔼ᵢ` of `interpEnergy` (the last spin sits at the index `Fin.last N`;
`integral_integral_integral_pi_interpEffective_one_eq`). -/
theorem extAvg_overlap_sq_one_eq_interpAvg {N M : ℕ} {V : (Fin M → ℝ) → ℝ} (hV : Measurable V)
    {B : ℝ} (hB : ∀ S, V S ≤ B) (q r s : ℝ) (v : ℝ≥0) :
    𝔼ₑ⟨R₁₂[N, τ, q] ^ 2⟩[τ; N, M, Fin 2, V, q, r, s, v, 1] =
      𝔼ᵢ⟨((∑ i, ((((τ 0).1 i : ℤˣ) : ℤ) : ℝ) * ((((τ 1).1 i : ℤˣ) : ℤ) : ℝ)) / ((N : ℝ) + 1) -
        q) ^ 2⟩[N, M, ω, τ; V, q, r, s] := by
  have k1 := integral_integral_integral_pi_interpEffective_one_eq (R := Fin 2) hV hB q r s v
    (fun σ : Fin 2 → Fin (N + 1) → ℤˣ =>
      ((∑ i, ((σ 0 i : ℤˣ) : ℝ) * ((σ 1 i : ℤˣ) : ℝ)) / ((N : ℝ) + 1) - q) ^ 2)
  rw [← k1]
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

/-- **`h_site` for the interpolating system: (5.84) at `t = 1`.** The input `h_site` of
`exists_overlap_inequality_of_inputs` for the quenched interpolating average `𝔼ₑ`:
`ν_{1,s}((R₁₂ - q)²) ≤ 2/(N+1) + ν_{1,s}((ε₁ε₂ - q)(R⁻₁₂ - q))`, for `V` measurable and bounded
above and `|q| ≤ 1`. It is `overlap_sq_le_two_div_add_interp` transported by the identification
`ν_{1,s} = ν_s` (`integral_integral_integral_pi_interpEffective_one_eq`) and the `Fin.snoc`
form of the sum over the `N + 1` sites. -/
theorem overlap_sq_le_two_div_add_extAvg {N M : ℕ} {V : (Fin M → ℝ) → ℝ} (hV : Measurable V)
    {B : ℝ} (hB : ∀ S, V S ≤ B) (q r s : ℝ) (v : ℝ≥0) (hq : |q| ≤ 1) :
    𝔼ₑ⟨R₁₂[N, τ, q] ^ 2⟩[τ; N, M, Fin 2, V, q, r, s, v, 1] ≤
      2 / ((N : ℝ) + 1) +
        𝔼ₑ⟨gObs[N, (fun l => (τ l).1), q]⟩[τ; N, M, Fin 2, V, q, r, s, v, 1] := by
  have h := overlap_sq_le_two_div_add_interp (N := N) hV hB q r s hq
  have k2 := integral_integral_integral_pi_interpEffective_one_eq (R := Fin 2) hV hB q r s v
    (fun σ : Fin 2 → Fin (N + 1) → ℤˣ =>
      (((σ 0 (Fin.last N) : ℤˣ) : ℝ) * ((σ 1 (Fin.last N) : ℤˣ) : ℝ) - q) *
      ((∑ i : Fin N, ((σ 0 i.castSucc : ℤˣ) : ℝ) * ((σ 1 i.castSucc : ℤˣ) : ℝ)) /
        ((N : ℝ) + 1) - q))
  have hA := extAvg_overlap_sq_one_eq_interpAvg (N := N) hV hB q r s v
  have hB' : 𝔼ₑ⟨gObs[N, (fun l => (τ l).1), q]⟩[τ; N, M, Fin 2, V, q, r, s, v, 1] =
      𝔼ᵢ⟨(((((τ 0).1 (Fin.last N) : ℤˣ) : ℤ) : ℝ) *
        ((((τ 1).1 (Fin.last N) : ℤˣ) : ℤ) : ℝ) - q) *
        ((∑ i : Fin N, ((((τ 0).1 i.castSucc : ℤˣ) : ℤ) : ℝ) *
          ((((τ 1).1 i.castSucc : ℤˣ) : ℤ) : ℝ)) / ((N : ℝ) + 1) - q)⟩[N, M, ω, τ;
        V, q, r, s] := by
    rw [← k2]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [hA, hB']
  exact h

/-- The external spin law of the interpolating system for `z' = (a', c)`, `b_i = √(1-s) z'_i √r`,
as a spin law with density `exp (h(σ⁻) + ε √(1-s) c √r)` (the form of
`integral_integral_pi_tilted_interpSpinLaw_endpoint_eq_zero`), with
`h σ⁻ = ∑_{i<N} σ_i √(1-s) a'_i √r`. -/
theorem extSpin_snoc_eq {N : ℕ} (s r : ℝ) (a' : Fin N → ℝ) (c : ℝ) :
    extSpin[N, fun i => Real.sqrt (1 - s) *
        (Fin.snoc (α := fun _ : Fin (N + 1) => ℝ) a' c : Fin (N + 1) → ℝ) i * Real.sqrt r] =
      (Measure.count : Measure (PerceptronSpin N)).withDensity fun σ => ENNReal.ofReal
        (Real.exp ((∑ i, ((σ.1 i : ℤˣ) : ℝ) * (Real.sqrt (1 - s) * a' i * Real.sqrt r)) +
          ((σ.2 : ℤˣ) : ℝ) * Real.sqrt (1 - s) * c * Real.sqrt r)) := by
  rw [extSpin_eq_withDensity]
  congr 1
  funext σ
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  congr 2
  ring

/-- **`h_zero` for the interpolating system (Lemma 5.2.1 at `t = 0`, extended to (5.84)).** If
`q = E tanh²(z √r)`, `s ∈ [0, 1]`, `r ≥ 0` and the last field has variance `v = s r`, then
`ν_{0,s}((ε₁ε₂ - q)(R⁻₁₂ - q)) = 0` for the quenched interpolating average `𝔼ₑ`, for every
measurable `V` bounded above. This is `integral_integral_pi_tilted_interpSpinLaw_endpoint_eq_zero`
(for fixed `z`, `g`, `a` and `z'_{<N}`, the integral over `(z'_N, y)` vanishes) and Fubini
(`integral_integral_prod_pi_eq_zero_of_snoc`). -/
theorem extAvg_zero_gObs_eq_zero {N M : ℕ} {V : (Fin M → ℝ) → ℝ} (hV : Measurable V) {B : ℝ}
    (hB : ∀ S, V S ≤ B) {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) {r : ℝ} (hr : 0 ≤ r) {v : ℝ≥0}
    (hv : (v : ℝ) = s * r) (q : ℝ) (hq : q = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) :
    𝔼ₑ⟨gObs[N, (fun l => (τ l).1), q]⟩[τ; N, M, Fin 2, V, q, r, s, v, 0] = 0 := by
  obtain rfl : v = (s * r).toNNReal :=
    NNReal.eq (by rw [hv, Real.coe_toNNReal _ (mul_nonneg hs₀ hr)])
  have hz : Measurable (Prod.fst : (Fin M → ℝ) × (Fin (N + 1) → ℝ) → Fin M → ℝ) := measurable_fst
  have hb : Measurable fun (p : (Fin M → ℝ) × (Fin (N + 1) → ℝ)) (i : Fin (N + 1)) =>
      Real.sqrt (1 - s) * p.2 i * Real.sqrt r :=
    measurable_pi_iff.2 fun i =>
      (((measurable_pi_apply i).comp measurable_snd).const_mul _).mul_const _
  obtain ⟨f, hf⟩ : ∃ f : (Fin 2 → PerceptronSpin N) → ℝ, ∀ σ, f σ = gObs[N, σ, q] :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨C, hC⟩ := Finite.exists_le fun x ↦ |f x|
  suffices h : 𝔼ₑ⟨f fun l => (τ l).1⟩[τ; N, M, Fin 2, V, q, r, s, (s * r).toNNReal, 0] = 0 by
    simpa only [hf] using h
  rw [smartPathDisorder_eq]
  refine integral_integral_prod_pi_eq_zero_of_snoc
    (measurable_integral_pi_extSpin hz hb hV s q 0 f) (C := C) (fun p ω => ?_) fun z a' ⟨g, a⟩ => ?_
  · have := isProbabilityMeasure_tilted_extSpin hV hB
      (fun i => Real.sqrt (1 - s) * p.2 i * Real.sqrt r) q s 0 p.1 ω
    exact abs_integral_le_of_forall_abs_le _ fun σ => hC _
  · refine Eq.trans ?_ (integral_integral_pi_tilted_interpSpinLaw_endpoint_eq_zero (N := N)
      (W := interpEff[M, V, q, s, z])
      ((measurable_interpEff hV q s).comp (measurable_const.prodMk measurable_id))
      (interpEff_le hV hB q s z)
      (fun τ => ∑ i, ((τ i : ℤˣ) : ℝ) * (Real.sqrt (1 - s) * a' i * Real.sqrt r))
      hs₀ hs₁ hr q hq g a
      (fun ρ => (∑ i, ((ρ 0 i : ℤˣ) : ℝ) * ((ρ 1 i : ℤˣ) : ℝ)) / ((N : ℝ) + 1) - q))
    simp only [hf, extSpin_snoc_eq]

/-- **Corollary 5.2.3 for the quenched interpolating average (two replicas).** For the
V-statistics energy with `c = 1/(N+1)`, `D² α³ ≤ 1` (`α = M/(N+1)`), `s ≤ 1` and `v ≤ 1`
(`v = s r` in the free-energy application), every nonnegative spin observable `f` of two replicas
satisfies `ν_{t,s}(f) ≤ e^{16} ν_{1,s}(f)` for `t ∈ [0, 1]`. This is the Grönwall bound
`integral_integral_integral_pi_interp_pairFieldEnergy_le_exp_mul` for `n = 2`
replicas and the Gaussian law of the parameters `(z, z')`. -/
theorem extAvg_pairFieldEnergy_le_exp_sixteen_mul {N M : ℕ} {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotential u w w₁ D) (hα : D ^ 2 * ((M : ℝ) / ((N : ℝ) + 1)) ^ 3 ≤ 1) {s : ℝ}
    (hs : s ≤ 1) (q r : ℝ) {v : ℝ≥0} (hv : (v : ℝ) ≤ 1) (f : (Fin 2 → PerceptronSpin N) → ℝ)
    (hf0 : ∀ σ, 0 ≤ f σ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    𝔼ₑ⟨f (fun i => (τ i).1)⟩[τ; N, M, Fin 2, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, r, s, v, t]
      ≤ Real.exp 16 *
        𝔼ₑ⟨f (fun i => (τ i).1)⟩[τ; N, M, Fin 2, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, r, s,
          v, 1] := by
  have h := integral_integral_integral_pi_interp_pairFieldEnergy_le_exp_mul (R := Fin 2)
    (P := (Measure.pi fun _ : Fin M => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)) measurable_fst
    (b := fun (p : (Fin M → ℝ) × (Fin (N + 1) → ℝ)) (i : Fin (N + 1)) =>
      Real.sqrt (1 - s) * p.2 i * Real.sqrt r)
    (measurable_pi_iff.2 fun i =>
      (((measurable_pi_apply i).comp measurable_snd).const_mul _).mul_const _)
    hu hα hs q hv
    (Pold := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1) f hf0 ht
  have e : 4 * (Fintype.card (Fin 2) : ℝ) ^ 2 = 16 := by norm_num [Fintype.card_fin]
  rw [e] at h
  exact h

/-- **Corollary 5.2.3 in square-root form.** `ν_{t,s}(f)^{1/2} ≤ e⁸ ν_{1,s}(f)^{1/2}` for the
nonnegative two-replica spin observable `f` and `t ∈ [0, 1]`, under the hypotheses of
`extAvg_pairFieldEnergy_le_exp_sixteen_mul`. -/
theorem sqrt_extAvg_pairFieldEnergy_le_exp_eight_mul {N M : ℕ} {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotential u w w₁ D) (hα : D ^ 2 * ((M : ℝ) / ((N : ℝ) + 1)) ^ 3 ≤ 1) {s : ℝ}
    (hs : s ≤ 1) (q r : ℝ) {v : ℝ≥0} (hv : (v : ℝ) ≤ 1) (f : (Fin 2 → PerceptronSpin N) → ℝ)
    (hf0 : ∀ σ, 0 ≤ f σ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    √(𝔼ₑ⟨f (fun i => (τ i).1)⟩[τ; N, M, Fin 2, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, r, s,
        v, t]) ≤
      Real.exp 8 * √(𝔼ₑ⟨f (fun i => (τ i).1)⟩[τ; N, M, Fin 2,
        pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, r, s, v, 1]) :=
  sqrt_le_exp_eight_mul (extAvg_pairFieldEnergy_le_exp_sixteen_mul hu hα hs q r hv f hf0 ht)

end SpinGlasses

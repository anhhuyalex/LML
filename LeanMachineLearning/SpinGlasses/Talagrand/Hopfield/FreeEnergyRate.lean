/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpDeriv
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhRootField
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteValued
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurieWeiss.PartitionBounds
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.ReplicaSymmetricConvergence
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.ReplicaSymmetricFreeEnergy
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PivotSignArray
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.RestrictedPartition
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhRootEstimates
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LoadCondition
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PatternConcentration
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.SpinOverlap

/-!
# The free energy of the Hopfield model with error `K / N`

For `β > 1`, `h > 0`, the positive root `m` of `m = tanh (β m + h)` and `M ≤ m⁴ N / (L β)`, the mean
free energy per site `N⁻¹ 𝔼 log Z` is within `K / N` of the value found by Amit, Gutfreund and
Sompolinsky. This is Theorem 10.8.1 of Talagrand's Volume II, in a smaller region of the
parameters.

All the patterns except the first one are multiplied by `s ∈ [0, 1]`. For `s = 0` the model is the
Curie--Weiss model, whose free energy is known up to `K / N`. The derivative in `s` of the free
energy is `β s` times the mean of `∑_{k ≠ k₀} m_k²`. The derivative of the replica-symmetric free
energy at the coupling `b = β s²` is `β s ρ(s)`, because this function is stationary at the solution
of the replica-symmetric equations. The two derivatives differ by at most `K / N`, uniformly in `s`,
by `exists_const_abs_scaled_overlap_sub_replicaSymmetric_le`. Talagrand adds the patterns one at a
time, with a coupling on the new pattern (Propositions 10.8.4, 10.8.5 and 10.8.7 of Volume II).

## Main results

* `SpinGlasses.hasDerivAt_scaledHopfield_freeEnergy`: the derivative of the free energy in `s`.
* `SpinGlasses.exists_const_abs_scaledHopfield_freeEnergy_sub_le`: the free energy up to `K / N`,
  uniformly in `s`.
* `SpinGlasses.exists_const_abs_hopfield_freeEnergy_sub_le`: the case `s = 1`, the Hopfield model.

## References

* D. J. Amit, H. Gutfreund and H. Sompolinsky, *Statistical mechanics of neural networks near
  saturation*, Annals of Physics 173 (1987).
* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Section 10.8.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open Submodule (orthogonalScaling)

namespace SpinGlasses

universe u v w

variable {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- If all the patterns except `k₀` are multiplied by `s`, the energy is a linear function of `s²`,
with the slope `(β N / 2) ∑_{k ≠ k₀} m_k²`. -/
theorem scaledHopfield_energy_eq (k₀ : κ) (η : ι → κ → ℤˣ) (β h s : ℝ) (σ : ι → ℤˣ) :
    β * Fintype.card ι / 2 * ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) •
        orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
            (WithLp.toLp 2 fun k => ((η i k : ℤ) : ℝ))‖ ^ 2 +
        ∑ i, h * ((σ i : ℤ) : ℝ) =
      β * Fintype.card ι / 2 * hopfieldMagnetization η σ k₀ ^ 2 + ∑ i, h * ((σ i : ℤ) : ℝ) +
        s ^ 2 * (β * Fintype.card ι / 2 * ∑ k ∈ Finset.univ.filter (· ≠ k₀),
          hopfieldMagnetization η σ k ^ 2) := by
  have h1 : ∑ k, hopfieldMagnetization η σ k ^ 2 = ∑ k ∈ Finset.univ.filter (· ≠ k₀),
      hopfieldMagnetization η σ k ^ 2 + hopfieldMagnetization η σ k₀ ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≠ k₀)]
    simp [Finset.filter_eq']
  rw [← map_hopfieldMagnetization, Submodule.norm_sq_orthogonalScaling_single,
    EuclideanSpace.real_norm_sq_eq, h1]
  ring

/-- For a fixed pattern matrix, the derivative in `s` of the free energy per site is `β s` times the
Gibbs average of `∑_{k ≠ k₀} m_k²`. -/
theorem hasDerivAt_log_sum_exp_scaledHopfield [DecidableEq ι] (k₀ : κ) (η : ι → κ → ℤˣ)
    (hN : 0 < Fintype.card ι) (β h s : ℝ) :
    HasDerivAt (fun s => (Fintype.card ι : ℝ)⁻¹ * Real.log (∑ σ : ι → ℤˣ, Real.exp
        (β * Fintype.card ι / 2 * ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) •
          orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
              (WithLp.toLp 2 fun k => ((η i k : ℤ) : ℝ))‖ ^ 2 +
          ∑ i, h * ((σ i : ℤ) : ℝ))))
      (β * s * ∫ σ, ∑ k ∈ Finset.univ.filter (· ≠ k₀), hopfieldMagnetization η σ k ^ 2
        ∂hopfieldRowGibbs[ι, β, fun _ : ι => h, fun i =>
          orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
              (WithLp.toLp 2 fun k => ((η i k : ℤ) : ℝ))]) s := by
  have hNr : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.2 hN).ne'
  simp only [scaledHopfield_energy_eq, integral_count_tilted_smul]
  refine (((hasDerivAt_log_sum_exp_add_mul (α := ι → ℤˣ) _ _ (s ^ 2)).comp s
    (hasDerivAt_pow 2 s)).const_mul _).congr_deriv ?_
  rw [Finset.sum_div, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_eq_mul]
  field_simp
  norm_num
  ring

/-- **The derivative of the free energy in the scale of the patterns.** If all the patterns except
`k₀` are multiplied by `s`, the derivative in `s` of the mean free energy per site is `β s` times
the mean of `∑_{k ≠ k₀} m_k²`. Only the measurability of the free entries is used. -/
theorem hasDerivAt_scaledHopfield_freeEnergy [DecidableEq ι] (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}
    (hpiv : ∀ i ω, ζ (i, k₀) ω = 1) (hm : ∀ q : {p : ι × κ // p.2 ≠ k₀}, AEMeasurable (ζ q.val) P)
    (hN : 0 < Fintype.card ι) (β h s : ℝ) :
    HasDerivAt (fun s => (Fintype.card ι : ℝ)⁻¹ * ∫ ω, Real.log (∑ σ : ι → ℤˣ, Real.exp
        (β * Fintype.card ι / 2 * ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) •
          mappedPatternRows[
              orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s; ζ, ω] i‖ ^ 2 +
            ∑ i, h * ((σ i : ℤ) : ℝ))) ∂P)
      (β * s * ∫ ω, ∫ σ, ∑ k ∈ Finset.univ.filter (· ≠ k₀),
          hopfieldMagnetization (fun i k => ζ (i, k) ω) σ k ^ 2
        ∂hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[
            orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s; ζ, ω]] ∂P) s := by
  simp only [← integral_const_mul (_ : ℝ) (fun ω : Ω => (_ : ℝ))]
  exact hasDerivAt_integral_comp_of_finite (aemeasurable_pivot_array k₀ hpiv hm)
    (F := fun s (a : ι × κ → ℤˣ) => (Fintype.card ι : ℝ)⁻¹ * Real.log (∑ σ : ι → ℤˣ, Real.exp
      (β * Fintype.card ι / 2 * ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) •
        orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
            (WithLp.toLp 2 fun k => ((a (i, k) : ℤ) : ℝ))‖ ^ 2 +
        ∑ i, h * ((σ i : ℤ) : ℝ))))
    (F' := fun a => β * s * ∫ σ, ∑ k ∈ Finset.univ.filter (· ≠ k₀),
        hopfieldMagnetization (fun i k => a (i, k)) σ k ^ 2
      ∂hopfieldRowGibbs[ι, β, fun _ : ι => h, fun i =>
        orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
            (WithLp.toLp 2 fun k => ((a (i, k) : ℤ) : ℝ))])
    (ae_of_all _ fun ω => hasDerivAt_log_sum_exp_scaledHopfield k₀ _ hN β h s)

/-- For `s = 0` only the pattern `k₀ = 1` remains, and the energy is the one of the Curie--Weiss
model. -/
theorem scaledHopfield_energy_zero_eq (k₀ : κ) (η : ι → κ → ℤˣ) (hη : ∀ i, η i k₀ = 1)
    (hN : 0 < Fintype.card ι) (β h : ℝ) (σ : ι → ℤˣ) :
    β * Fintype.card ι / 2 * ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) •
        orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) (0 : ℝ)
            (WithLp.toLp 2 fun k => ((η i k : ℤ) : ℝ))‖ ^ 2 +
        ∑ i, h * ((σ i : ℤ) : ℝ) =
      β / (2 * Fintype.card ι) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ) := by
  have hNr : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.2 hN).ne'
  have hmag : hopfieldMagnetization η σ k₀ = (Fintype.card ι : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ) := by
    simp [hopfieldMagnetization_def, hη]
  rw [scaledHopfield_energy_eq, hmag, ← Finset.mul_sum]
  field_simp
  ring

/-- **The replica-symmetric free energy without the other patterns.** For the coupling `b = 0` the
solution has `μ = m`, and the replica-symmetric free energy is the one of the Curie--Weiss model. -/
theorem IsHopfieldRSSolution.hopfieldRSFreeEnergy_zero {α β h m μ q r : ℝ}
    (hS : IsHopfieldRSSolution α β 0 h m μ q r) (hh : 0 ≤ h) (hm : 0 < m)
    (hroot : Real.tanh (β * m + h) = m) :
    hopfieldRSFreeEnergy α β 0 h μ q r =
      Real.log 2 + (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2) := by
  have h1 : Real.tanh (β * μ + h) = μ := by simpa using hS.magnetization_eq
  have h2 : 0 < μ := by linarith [(abs_le.1 hS.abs_magnetization_sub_le).1]
  have h3 : μ = m := le_antisymm (Real.le_of_tanh_root_of_le le_rfl hh le_rfl hm h1 hroot)
    (Real.le_of_tanh_root_of_le le_rfl hh le_rfl h2 hroot h1)
  rw [hopfieldRSFreeEnergy_def, h3]
  simp
  ring

/-- For `s = 0` the free energy per site is within `K₀ / N` of the Curie--Weiss value `f`. -/
private theorem abs_scaledHopfield_freeEnergy_zero_sub_le [DecidableEq ι] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1) (hN : 0 < Fintype.card ι)
    {β h K₀ f F : ℝ} (hK₀ : |Real.log (∑ σ : ι → ℤˣ, Real.exp (β / (2 * Fintype.card ι) *
      (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ))) - Fintype.card ι * F| ≤ K₀)
    (hf : f = F) :
    |(Fintype.card ι : ℝ)⁻¹ * ∫ ω, Real.log (∑ σ : ι → ℤˣ, Real.exp
      (β * Fintype.card ι / 2 * ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) •
        mappedPatternRows[
            orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) (0 : ℝ); ζ, ω] i‖ ^ 2 +
            ∑ i, h * ((σ i : ℤ) : ℝ))) ∂P - f| ≤
      |K₀| / Fintype.card ι := by
  have hNr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  have h1 (ω : Ω) (σ : ι → ℤˣ) := scaledHopfield_energy_zero_eq k₀ (fun i k => ζ (i, k) ω)
    (fun i => hpiv i ω) hN β h σ
  simp only [h1, integral_const, probReal_univ, one_smul]
  have e (x : ℝ) : (Fintype.card ι : ℝ)⁻¹ * x - f = (x - Fintype.card ι * F) / Fintype.card ι := by
    rw [hf]
    field_simp
  rw [e, abs_div, abs_of_pos hNr]
  exact div_le_div_of_nonneg_right (hK₀.trans (le_abs_self _)) hNr.le

/-- A bound at `s ≤ 1` from a bound at `0` and a bound `ε (s - 0)` of the increment. -/
private theorem abs_sub_le_add_of_abs_sub_sub_le {p f p₀ f₀ s ε δ : ℝ} (hε : 0 ≤ ε) (hs1 : s ≤ 1)
    (h : ‖p - f - (p₀ - f₀)‖ ≤ ε * (s - 0)) (h0 : |p₀ - f₀| ≤ δ) : |p - f| ≤ ε + δ := by
  rw [sub_zero] at h
  calc _ = |p - f - (p₀ - f₀) + (p₀ - f₀)| := by rw [sub_add_cancel]
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add (h.trans (mul_le_of_le_one_right hε hs1)) h0

/-- The derivatives in `s` of the free energy and of the replica-symmetric free energy are
`β s ρ'` and `β s ρ`. -/
private theorem norm_mul_sub_le_of_abs_sub_le {α β b μ q s ρ ε : ℝ} (hβ : 0 ≤ β) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (h : |ρ - α * (1 - b * (1 - q) ^ 2) / (1 - b * (1 - q)) ^ 2| ≤ ε) :
    ‖β * s * ρ - (μ * 0 + α * (1 - b * (1 - q) ^ 2) / (2 * (1 - b * (1 - q)) ^ 2) *
      (β * (((2 : ℕ) : ℝ) * s ^ (2 - 1))))‖ ≤ β * ε := by
  have e : β * s * ρ - (μ * 0 + α * (1 - b * (1 - q) ^ 2) / (2 * (1 - b * (1 - q)) ^ 2) *
      (β * (((2 : ℕ) : ℝ) * s ^ (2 - 1)))) =
      β * s * (ρ - α * (1 - b * (1 - q) ^ 2) / (1 - b * (1 - q)) ^ 2) := by
    rw [mul_comm (2 : ℝ) (_ ^ 2), ← div_div]
    norm_num
    ring
  rw [e, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul (mul_le_of_le_one_right hβ hs1) h (abs_nonneg _) hβ

/-- **The free energy up to `K / N`, uniformly in a scaling of the patterns.** There is a universal
`L ≥ 1` such that for `β > 1`, `h > 0` and the positive root `m = tanh (β m + h)` there is `K > 0`
with the following property. Let the pattern `k₀` be identically one and the other entries of the
`M` patterns independent uniform signs, let `N ≥ 1` be the number of sites and `M ≤ m⁴ N / (L β)`.
Multiply all the patterns except `k₀` by `s ∈ [0, 1]` and let `b = β s²`. Then the mean free energy
per site is within `K / N` of the replica-symmetric free energy at the solution `(μ, q, r)` of the
replica-symmetric equations with the load `α = M / N` and the coupling `b`. The constant `K` does
not depend on `s`. -/
theorem exists_const_abs_scaledHopfield_freeEnergy_sub_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, IsPivotSignArray k₀ ζ P →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → ∀ {b μ q r : ℝ}, b = β * s ^ 2 →
      IsHopfieldRSSolution (Fintype.card κ / Fintype.card ι) β b h m μ q r →
      |(Fintype.card ι : ℝ)⁻¹ * ∫ ω, Real.log (∑ σ : ι → ℤˣ, Real.exp
        (β * Fintype.card ι / 2 * ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) •
          mappedPatternRows[
              orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s; ζ, ω] i‖ ^ 2 +
            ∑ i, h * ((σ i : ℤ) : ℝ))) ∂P -
        hopfieldRSFreeEnergy (Fintype.card κ / Fintype.card ι) β b h μ q r| ≤
        K / Fintype.card ι := by
  obtain ⟨L, hL, H⟩ := exists_const_abs_scaled_overlap_sub_replicaSymmetric_le.{u, v, w}
  obtain ⟨Λ, hΛ, τ, -, H₃⟩ := exists_const_hopfieldRSMap_contraction
  refine ⟨L + Λ, by linarith, fun {β h m} hβ hh hm hroot => ?_⟩
  have hβ0 : 0 < β := by linarith
  have hm1 : m ≤ 1 := hroot ▸ (Real.tanh_lt_one _).le
  obtain ⟨hex, K, hK, H⟩ := H hβ hh hm hroot
  obtain ⟨-, -, hC⟩ := H₃ β h m hβ hh.le hm hroot
  obtain ⟨K₀, hK₀⟩ := abs_log_sum_exp_sq_add_sub_le.{u} hβ0 hh.le hm hroot
  refine ⟨β * K + |K₀|, by positivity, ?_⟩
  intro Ω ι κ _ P _ _ _ _ _ k₀ ζ hζ hN hload s hs0 hs1 b μ q r hb hS
  have hNr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  have hloadL := hopfield_load_mono (by linarith) (by linarith : L ≤ L + Λ) hβ0 hNr.le hload
  set α : ℝ := Fintype.card κ / Fintype.card ι with hαdef
  have hα : 0 ≤ α := by positivity
  have hreg := (hopfield_load_admissible_of_le_div hΛ (by linarith : Λ ≤ L + Λ) hβ hm hm1
    ((div_le_iff₀ hNr).2 hload)).2
  have hbmem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : β * t ^ 2 ∈ Icc 0 β :=
    ⟨by positivity, mul_le_of_le_one_right hβ0.le (pow_le_one₀ ht.1 ht.2)⟩
  -- the curve of solutions
  have hexx (t : ℝ) : ∃ x : ℝ × ℝ × ℝ, t ∈ Icc (0 : ℝ) 1 →
      IsHopfieldRSSolution α β (β * t ^ 2) h m x.1 x.2.1 x.2.2 := by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨x, hx, -⟩ := hex α hα ((div_le_iff₀ hNr).2 hloadL) _ (hbmem ht)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose x hx using hexx
  obtain ⟨rfl, rfl, rfl⟩ : μ = (x s).1 ∧ q = (x s).2.1 ∧ r = (x s).2.2 := by
    rw [(hex α hα ((div_le_iff₀ hNr).2 hloadL) _ (hbmem ⟨hs0, hs1⟩)).unique (hx s ⟨hs0, hs1⟩)
      (y₂ := (μ, q, r)) (hb ▸ hS)]
    exact ⟨rfl, rfl, rfl⟩
  subst hb
  have hf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := hasDerivWithinAt_hopfieldRSFreeEnergy
    (H := fun _ => h) (b := fun t => β * t ^ 2) (m := fun _ => m) (τ := fun _ => τ β m) hα hβ
    (fun _ _ => hm) (fun t ht => hC α hα hreg _ (hbmem ht)) hx ht continuousWithinAt_const
    continuousWithinAt_const (hasDerivWithinAt_const t _ h)
    ((hasDerivAt_pow 2 t).const_mul β).hasDerivWithinAt
  have hp (t : ℝ) := hasDerivAt_scaledHopfield_freeEnergy k₀ hζ.apply_pivot hζ.aemeasurable hN β h t
  have key := norm_image_sub_le_of_norm_deriv_le_segment' (C := β * (K / Fintype.card ι))
    (fun t ht => (hp t).hasDerivWithinAt.fun_sub (hf t ht)) (fun t ht => by
      obtain ⟨-, -, h1, -⟩ := H k₀ hζ hN hloadL ht.1 ht.2.le rfl rfl (hx t ⟨ht.1, ht.2.le⟩)
      exact norm_mul_sub_le_of_abs_sub_le hβ0.le ht.1 ht.2.le h1) s ⟨hs0, hs1⟩
  have h0 := abs_scaledHopfield_freeEnergy_zero_sub_le (P := P) k₀ hζ.apply_pivot hN
    (hK₀ ι hN) (f := hopfieldRSFreeEnergy α β (β * 0 ^ 2) h (x 0).1 (x 0).2.1 (x 0).2.2) (by
      have h1 := hx 0 ⟨le_rfl, zero_le_one⟩
      rw [show β * 0 ^ 2 = (0 : ℝ) by ring] at h1 ⊢
      exact h1.hopfieldRSFreeEnergy_zero hh.le hm hroot)
  exact (abs_sub_le_add_of_abs_sub_sub_le (by positivity) hs1 key h0).trans_eq (by ring)

/-- **The free energy of the Hopfield model with error `K / N`** (Theorem 10.8.1 of Talagrand's
Volume II, in a smaller region). There is a universal `L ≥ 1` such that for `β > 1`, `h > 0` and the
positive root `m = tanh (β m + h)` there is `K > 0` with the following property. Let the pattern
`k₀` be identically one and the other entries of the `M` patterns independent uniform signs, let
`N ≥ 1` be the number of sites and `M ≤ m⁴ N / (L β)`. Then the mean free energy per site
`N⁻¹ 𝔼 log Z` is within `K / N` of the replica-symmetric free energy (10.174) at the solution
`(μ, q, r)` of the replica-symmetric equations with the load `α = M / N`. -/
theorem exists_const_abs_hopfield_freeEnergy_sub_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, IsPivotSignArray k₀ ζ P →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ {μ q r : ℝ}, IsHopfieldRSSolution (Fintype.card κ / Fintype.card ι) β β h m μ q r →
      |(Fintype.card ι : ℝ)⁻¹ * ∫ ω, Real.log (∑ σ : ι → ℤˣ, Real.exp
        (-hopfieldHamiltonian β (fun _ => h) (fun i k => ζ (i, k) ω) σ)) ∂P -
        hopfieldRSFreeEnergy (Fintype.card κ / Fintype.card ι) β β h μ q r| ≤
        K / Fintype.card ι := by
  obtain ⟨L, hL, H⟩ := exists_const_abs_scaledHopfield_freeEnergy_sub_le.{u, v, w}
  refine ⟨L, hL, fun {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨K, hK, H⟩ := H hβ hh hm hroot
  refine ⟨K, hK, ?_⟩
  intro Ω ι κ _ P _ _ _ _ _ k₀ ζ hζ hN hload μ q r hS
  have h1 := H k₀ hζ hN hload zero_le_one le_rfl (b := β) (by ring) hS
  simp only [Submodule.orthogonalScaling_one, ContinuousLinearMap.id_apply] at h1
  simpa only [neg_hopfieldHamiltonian_eq_magnetization _ _ _ _ hN] using h1

end SpinGlasses

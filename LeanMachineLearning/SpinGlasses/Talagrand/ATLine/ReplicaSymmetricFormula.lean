/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.GronwallBackward
public import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.BoundaryApproximation
public import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.OverlapLocalization
public import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKFixedPointRS
public import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKFreeEnergyParameters
public import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKGuerraBound
public import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKSmartPathProfile

/-!
# The replica symmetric formula of the SK model up to the de Almeida–Thouless line

The replica symmetric value is an upper bound for the free energy at every temperature (Guerra).
This file proves that the bound is sharp in the limit when the de Almeida–Thouless condition
`β² 𝔼 (1 - tanh² (β √q Z + h))² ≤ 1` holds.

If the inequality is strict and `h > 0`, the proof compares the SK model with independent spins on
the smart path. It uses the two-replica bound at the parameter `1 / 2`, its coercivity, and
Grönwall's inequality. The other cases follow by approximation and by the symmetry `h ↦ -h`.

## Main declarations

* `SpinGlasses.exists_forall_smart_path_free_energy_gap_le_of_almeidaThouless_lt_one`: the error
  bound for a finite system on the whole smart path.
* `SpinGlasses.exists_pos_forall_smart_path_pair_free_energy_gap_le_of_almeidaThouless_lt_one`: the
  free energy of two replicas with a reward for the distance of the overlap to `q`.
* `SpinGlasses.exists_forall_smart_path_overlap_tail_le_of_almeidaThouless_lt_one`: the exponential
  concentration of the overlap, uniformly on the smart path.
* `SpinGlasses.exists_forall_rsFunctional_sub_le_of_almeidaThouless_lt_one`: the error bound for a
  finite system.
* `SpinGlasses.tendsto_sk_free_energy_of_almeidaThouless_lt_one`: the limit for `h > 0` and a strict
  inequality.
* `SpinGlasses.tendsto_sk_free_energy_of_almeidaThouless_le_one`: the limit in the closed region,
  for all `β` and `h`.
* `SpinGlasses.tendsto_sk_free_energy_zero_field_of_sq_le_one`: the case `h = 0`, `β² ≤ 1`.

## References

* P. Lopatto, arXiv:2604.11921.
* S. Kusuoka and S. Nakajima, arXiv:2608.23413.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix

namespace SpinGlasses

/-- **The energy on the smart path** between the SK model and independent spins, at the angle `t`.
It is a centered Gaussian field with the covariance
`β² q sin² t σ⬝τ + β² cos² t (σ⬝τ)² / (2 N) - β² cos² t / 2`. -/
theorem sk_smart_path_energy_covariance {N : ℕ} (hN : 0 < N) (β q : ℝ) (hq : 0 ≤ q) (t : ℝ)
    {P : Measure ((FinPairs N → ℝ) × (Fin N → ℝ))}
    (hP : P = (Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin N => gaussianReal 0 1)) :
    ∃ H : (Fin N → ℤˣ) → (FinPairs N → ℝ) × (Fin N → ℝ) → ℝ,
      (∀ σ ω, H σ ω = Real.cos t * ((√N)⁻¹ * β *
          ∑ p : FinPairs N, ω.1 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
        Real.sin t * (β * √q * ∑ i, ω.2 i * ((σ i : ℤ) : ℝ))) ∧
      HasGaussianLaw (fun ω σ => H σ ω) P ∧ (∀ σ, ∫ ω, H σ ω ∂P = 0) ∧
      ∀ σ τ, ∫ ω, H σ ω * H τ ω ∂P =
        β ^ 2 * q * Real.sin t ^ 2 * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)) +
          β ^ 2 * Real.cos t ^ 2 / (2 * N) *
            ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)) ^ 2 +
              -(β ^ 2 * Real.cos t ^ 2 / 2) := by
  obtain ⟨F, G, hF, hG, -, -, hFG, hF0, hG0, h0, -⟩ := exists_sk_smart_path_fields hN β q hq hP
  have hNR : (N : ℝ) ≠ 0 := by positivity
  let X : (Fin N → ℤˣ) → (FinPairs N → ℝ) × (Fin N → ℝ) → ℝ := fun σ ω => F ω.1 σ
  let Y : (Fin N → ℤˣ) → (FinPairs N → ℝ) × (Fin N → ℝ) → ℝ := fun σ ω => G ω.2 σ
  refine ⟨fun σ ω => Real.cos t * F ω.1 σ + Real.sin t * G ω.2 σ, fun σ ω => by simp only [hF, hG],
    HasGaussianLaw.cos_sin_combination (X := X) (Y := Y) hFG t,
    fun σ => ?_, fun σ τ => ?_⟩
  · have h := integral_add ((hFG.eval (.inl σ)).integrable.const_mul (Real.cos t))
      ((hFG.eval (.inr σ)).integrable.const_mul (Real.sin t))
    simp only [Sum.elim_inl, Sum.elim_inr, integral_const_mul, hF0, hG0, mul_zero, add_zero] at h
    exact h
  · have h := integral_lincomb_mul_lincomb (X := X) (Y := Y) (fun i => (hFG.eval i).memLp_two) h0
      (Real.cos t) (Real.sin t) (Real.cos t) (Real.sin t) σ τ
    have hFF : ∫ ω, F ω.1 σ * F ω.1 τ ∂P = N * β ^ 2 / 2 * (((N : ℝ)⁻¹ *
        ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ))) ^ 2 - (N : ℝ)⁻¹) := by
      rw [hP, integral_fun_fst (fun g => F g σ * F g τ), probReal_univ, one_smul]
      simp only [hF]
      exact integral_sk_pair_field_mul_eq_overlap hN β σ τ
    have hGG : ∫ ω, G ω.2 σ * G ω.2 τ ∂P =
        β ^ 2 * q * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)) := by
      rw [hP, integral_fun_snd (fun z => G z σ * G z τ), probReal_univ, one_smul]
      simp only [hG]
      exact integral_decoupled_gaussian_field_mul β q hq _ _
    simp only [X, Y, hFF, hGG] at h
    refine h.trans ?_
    field_simp
    ring

/-- The energy on the smart path satisfies the hypotheses of the localization of the overlap below
the de Almeida–Thouless line, with constants that do not depend on the size `N` or the angle `t`. -/
private theorem exists_forall_sk_smart_path_coercive {β h q : ℝ} (hh : 0 < h)
    (hfix : ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hAT : β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 < 1) :
    ∃ κ > 0, ∃ C ≥ 0, ∀ N : ℕ, 0 < N → ∀ t : ℝ,
      ∃ H : (Fin N → ℤˣ) → (FinPairs N → ℝ) × (Fin N → ℝ) → ℝ,
        (∀ σ ω, H σ ω = Real.cos t * ((√N)⁻¹ * β *
              ∑ p : FinPairs N, ω.1 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
            Real.sin t * (β * √q * ∑ i, ω.2 i * ((σ i : ℤ) : ℝ))) ∧
        HasGaussianLaw (fun ω σ => H σ ω) ((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1)) ∧
        (∀ σ, ∫ ω, H σ ω ∂((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1)) = 0) ∧
        (∀ σ τ, ∫ ω, H σ ω * H τ ω ∂((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1)) =
          β ^ 2 * q * Real.sin t ^ 2 * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)) +
            β ^ 2 * Real.cos t ^ 2 / (2 * N) *
              ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)) ^ 2 +
                -(β ^ 2 * Real.cos t ^ 2 / 2)) ∧
        (∀ σ, ∫ ω, H σ ω ^ 2 ∂((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1)) ≤ N * C) ∧
        ∀ v ∈ Set.Icc (-1 : ℝ) 1, ∃ u e d s₁ s₂ lam, 0 ≤ d ∧ e ^ 2 = 1 ∧ 0 ≤ q + e * u + d ∧
          s₁ ^ 2 + s₂ ^ 2 = β ^ 2 * q * Real.sin t ^ 2 + β ^ 2 * Real.cos t ^ 2 * q ∧
          s₁ ^ 2 - s₂ ^ 2 = β ^ 2 * q * Real.sin t ^ 2 + β ^ 2 * Real.cos t ^ 2 * u ∧
            pairGuerraBound (β ^ 2 * Real.cos t ^ 2) h q u e d s₁ s₂ lam (1 / 2) v ≤
              2 * (Real.log 2 + ∫ z, Real.log (Real.cosh (β * √q * z + h)) ∂gaussianReal 0 1 +
                β ^ 2 / 4 * (1 - q) ^ 2 * Real.cos t ^ 2) -
                κ * (v - q) ^ 2 := by
  have hq : 0 ≤ q := hfix ▸ integral_nonneg fun _ => sq_nonneg _
  have hw2 : (β * √q) ^ 2 = β ^ 2 * q := by rw [mul_pow, Real.sq_sqrt hq]
  simp only [add_comm _ h] at hfix hAT ⊢
  obtain ⟨κ, hκ, hcoer⟩ := exists_pos_forall_pairGuerraBound_le hh hw2 hfix hAT
  refine ⟨κ, hκ, β ^ 2 * (1 / 2 + q), by positivity, fun N hN t => ?_⟩
  have hNR : (0 : ℝ) < N := by positivity
  have hsc := Real.sin_sq_add_cos_sq t
  obtain ⟨H, hH, hHG, hH0, hHc⟩ := sk_smart_path_energy_covariance hN β q hq t rfl
  refine ⟨H, hH, hHG, hH0, hHc, fun σ => ?_, fun v hv => ?_⟩
  · simp only [sq (H σ _), hHc, dotProduct_units_cast_self, Fintype.card_fin]
    have e : β ^ 2 * q * Real.sin t ^ 2 * N + β ^ 2 * Real.cos t ^ 2 / (2 * N) * (N : ℝ) ^ 2 =
        N * (β ^ 2 * (Real.cos t ^ 2 / 2 + q * Real.sin t ^ 2)) := by field_simp; ring
    rw [e]
    have h2 : Real.cos t ^ 2 / 2 + q * Real.sin t ^ 2 ≤ 1 / 2 + q := by
      have := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one t) hq
      linarith [Real.cos_sq_le_one t]
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (sq_nonneg β)) hNR.le
    have h4 : 0 ≤ β ^ 2 * Real.cos t ^ 2 / 2 := by positivity
    linarith
  · obtain ⟨u, e, d, s₁, s₂, lam, h1, h2, h3, h4, h5, h6⟩ := hcoer (β ^ 2 * q * Real.sin t ^ 2)
      (β ^ 2 * Real.cos t ^ 2) (by positivity) (by positivity)
      (by rw [hw2]; linear_combination β ^ 2 * q * hsc) v hv
    exact ⟨u, e, d, s₁, s₂, lam, h1, h2, h3, h4, h5, h6.trans_eq (by ring)⟩

/-- **The replica symmetric formula on the smart path, with an error bound.** Let `h > 0`, let
`q = 𝔼 tanh² (β √q Z + h)`, and assume the strict de Almeida–Thouless condition
`β² 𝔼 (1 - tanh² (β √q Z + h))² < 1`. Then there is a constant `L` such that the mean free energy
`φ_N(t)` on the smart path satisfies
`log 2 + 𝔼 log cosh (β √q Z + h) + β² (1 - q)² cos² t / 4 - φ_N(t) ≤ L (log (N + 1) / (N θ) + θ)`
for all `N ≥ 1`, `0 ≤ t ≤ π / 2` and `0 < θ ≤ 1`.

The derivative of the distance `D` to the replica symmetric value is controlled by the mean square
of `R - q`. The localization of the overlap bounds that mean square by `D` itself, so Grönwall's
inequality applies. -/
theorem exists_forall_smart_path_free_energy_gap_le_of_almeidaThouless_lt_one {β h q : ℝ}
    (hh : 0 < h) (hfix : ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hAT : β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 < 1) :
    ∃ L ≥ 0, ∀ N : ℕ, 0 < N → ∀ t ∈ Set.Icc 0 (Real.pi / 2), ∀ θ, 0 < θ → θ ≤ 1 →
      Real.log 2 + ∫ z, Real.log (Real.cosh (β * √q * z + h)) ∂gaussianReal 0 1 +
          β ^ 2 / 4 * (1 - q) ^ 2 * Real.cos t ^ 2 -
        (N : ℝ)⁻¹ * ∫ ω : (FinPairs N → ℝ) × (Fin N → ℝ), Real.log (∑ σ : Fin N → ℤˣ,
          Real.exp (Real.cos t * ((√N)⁻¹ * β *
              ∑ p : FinPairs N, ω.1 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
            Real.sin t * (β * √q * ∑ i, ω.2 i * ((σ i : ℤ) : ℝ)) +
            h * ∑ i, ((σ i : ℤ) : ℝ))) ∂((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1)) ≤
        L * (Real.log (N + 1) / (N * θ) + θ) := by
  have hq : 0 ≤ q := hfix ▸ integral_nonneg fun _ => sq_nonneg _
  obtain ⟨κ, hκ, C, hC0, hcoer⟩ := exists_forall_sk_smart_path_coercive hh hfix hAT
  set M := β ^ 2 / κ with hM
  refine ⟨(1 + 4 * C) / 2 * Real.exp (M * (Real.pi / 2)), by positivity,
    fun N hN t₀ ht₀ θ hθ hθ1 => ?_⟩
  have hNR : (0 : ℝ) < N := by positivity
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨φ, A, h0, hpi, hd, hA0, hA, hφ⟩ := exists_sk_smart_path_profile hN β h q hq
  set R := Real.log 2 + ∫ z, Real.log (Real.cosh (β * √q * z + h)) ∂gaussianReal 0 1 with hR
  set ε := Real.log (N + 1) / (N * θ) + 4 * C * θ with hε
  have hlog : 0 ≤ Real.log ((N : ℝ) + 1) / (N * θ) :=
    div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  have hε0 : 0 ≤ ε := add_nonneg hlog (by positivity)
  let D : ℝ → ℝ := fun t => R + β ^ 2 / 4 * (1 - q) ^ 2 * Real.cos t ^ 2 - φ t
  -- the overlap is localized, up to the error of the free energy
  have hloc (t : ℝ) : κ * A t ≤ 2 * D t + ε := by
    obtain ⟨H, hH, hHG, hH0, hHc, hHC, hK⟩ := hcoer N hN t
    have h1 := mul_integral_overlap_sub_sq_le (by positivity) hHG hH0
      (by simpa only [Fintype.card_fin] using hHc) (by simpa only [Fintype.card_fin] using hHC) h
      hK hθ hθ1
    simp only [Fintype.card_fin, hH] at h1
    rw [← hA t, ← hφ t] at h1
    simp only [D, hR] at h1 ⊢
    linarith
  -- the Grönwall inequality
  have hD (t : ℝ) : HasDerivAt (fun t => D t + ε / 2)
      (-(β ^ 2 / 2 * (Real.sin t * Real.cos t) * A t)) t := by
    have h1 := ((((Real.hasDerivAt_cos t).pow 2).const_mul (β ^ 2 / 4 * (1 - q) ^ 2)).const_add
      R).sub (hd t)
    refine (h1.add_const (ε / 2)).congr_deriv ?_
    push_cast
    ring
  have hend := le_exp_mul_endpoint_of_neg_mul_le_deriv (K := M) (a := 0) (b := Real.pi / 2)
    (fun t _ => (hD t).continuousAt.continuousWithinAt) (fun t _ => hD t) (fun t _ => by
      have h1 := mul_le_mul_of_nonneg_left (hloc t) (by positivity : 0 ≤ M / 2)
      have h2 : M / 2 * (κ * A t) = β ^ 2 / 2 * A t := by rw [hM]; field_simp
      have h3 : Real.sin t * Real.cos t ≤ 1 := by
        nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t - Real.cos t)]
      have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (by positivity : 0 ≤ β ^ 2 / 2) (hA0 t))
      linarith) ht₀
  have hDpi : D (Real.pi / 2) = 0 := by simp only [D, hpi, Real.cos_pi_div_two, hR]; ring
  simp only [hDpi, zero_add] at hend
  rw [← hφ t₀]
  have h5 : ε ≤ (1 + 4 * C) * (Real.log (N + 1) / (N * θ) + θ) := by
    rw [hε]
    have := mul_nonneg (by positivity : 0 ≤ 4 * C) hlog
    linarith
  have h6 := mul_le_mul_of_nonneg_right h5 (Real.exp_pos (M * (Real.pi / 2))).le
  have h7 : Real.exp (M * (Real.pi / 2 - t₀)) ≤ Real.exp (M * (Real.pi / 2)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [ht₀.1]) (by positivity))
  have h8 := mul_le_mul_of_nonneg_right h7 (by positivity : 0 ≤ ε / 2)
  simp only [D] at hend
  linarith

/-- **The replica symmetric formula with an error bound.** Let `h > 0`, let
`q = 𝔼 tanh² (β √q Z + h)`, and assume the strict de Almeida–Thouless condition
`β² 𝔼 (1 - tanh² (β √q Z + h))² < 1`. Then there is a constant `L` such
that the mean free energy `F_N` of the SK model satisfies
`RS(β, h, q) - F_N ≤ L (log (N + 1) / (N θ) + θ)` for all `N ≥ 1` and `0 < θ ≤ 1`. This is the case
`t = 0` of the bound on the smart path. -/
theorem exists_forall_rsFunctional_sub_le_of_almeidaThouless_lt_one {β h q : ℝ} (hh : 0 < h)
    (hfix : ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hAT : β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 < 1) :
    ∃ L ≥ 0, ∀ N : ℕ, 0 < N → ∀ θ, 0 < θ → θ ≤ 1 →
      rsFunctional β h q - (N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ, Real.log (∑ σ : Fin N → ℤˣ,
          Real.exp ((√N)⁻¹ * β *
            (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
              h * ∑ i, ((σ i : ℤ) : ℝ))) ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤
        L * (Real.log (N + 1) / (N * θ) + θ) := by
  have hq : 0 ≤ q := hfix ▸ integral_nonneg fun _ => sq_nonneg _
  obtain ⟨L, hL, hgap⟩ :=
    exists_forall_smart_path_free_energy_gap_le_of_almeidaThouless_lt_one hh hfix hAT
  refine ⟨L, hL, fun N hN θ hθ hθ1 => ?_⟩
  obtain ⟨φ, -, h0, -, -, -, -, hφ⟩ := exists_sk_smart_path_profile hN β h q hq
  have h1 := hgap N hN 0 (Set.left_mem_Icc.2 (by positivity)) θ hθ hθ1
  rw [← hφ 0, h0] at h1
  rw [rsFunctional_def]
  simp only [Real.cos_zero] at h1
  linarith

/-- **Two replicas with a reward for the overlap do not gain free energy on the smart path.** Let
`h > 0`, let `q = 𝔼 tanh² (β √q Z + h)`, and assume the strict de Almeida–Thouless condition
`β² 𝔼 (1 - tanh² (β √q Z + h))² < 1`. There is `κ > 0` such that for every `D > 0` and all large
`N` the additional energy `N κ (R - q)²` increases the mean free energy of two replicas by at most
`N D`, at every angle `0 ≤ t ≤ π / 2` of the smart path. -/
theorem exists_pos_forall_smart_path_pair_free_energy_gap_le_of_almeidaThouless_lt_one
    {β h q : ℝ} (hh : 0 < h) (hfix : ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hAT : β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 < 1) :
    ∃ κ > 0, ∀ D > 0, ∀ᶠ N : ℕ in atTop, ∀ t ∈ Set.Icc 0 (Real.pi / 2),
      ∀ H : (Fin N → ℤˣ) → (FinPairs N → ℝ) × (Fin N → ℝ) → ℝ, (∀ σ ω, H σ ω =
        Real.cos t * ((√N)⁻¹ * β *
          ∑ p : FinPairs N, ω.1 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
        Real.sin t * (β * √q * ∑ i, ω.2 i * ((σ i : ℤ) : ℝ))) →
      ∫ ω, Real.log (∑ p : (Fin N → ℤˣ) × (Fin N → ℤˣ), Real.exp (H p.1 ω + H p.2 ω +
          (h * ∑ i, ((p.1 i : ℤ) : ℝ) + h * ∑ i, ((p.2 i : ℤ) : ℝ)) +
            N * (κ * ((N : ℝ)⁻¹ * ((fun i => ((p.1 i : ℤ) : ℝ)) ⬝ᵥ
              fun i => ((p.2 i : ℤ) : ℝ)) - q) ^ 2)))
          ∂((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin N => gaussianReal 0 1)) -
        2 * ∫ ω, Real.log (∑ σ : Fin N → ℤˣ, Real.exp (H σ ω + h * ∑ i, ((σ i : ℤ) : ℝ)))
          ∂((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin N => gaussianReal 0 1)) ≤ N * D := by
  obtain ⟨κ, hκ, C, hC0, hcoer⟩ := exists_forall_sk_smart_path_coercive hh hfix hAT
  obtain ⟨L, hL, hgap⟩ :=
    exists_forall_smart_path_free_energy_gap_le_of_almeidaThouless_lt_one hh hfix hAT
  refine ⟨κ, hκ, fun D hD => ?_⟩
  set M := 2 * L + 1 + 4 * C with hM
  have hM0 : 0 < M := by positivity
  -- the parameter of the localization, and the sizes for which its error is small
  obtain ⟨θ, hθ, hθ1, hθD⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ M * θ ≤ D / 2 :=
    ⟨min 1 (D / 2 / M), by positivity, min_le_left _ _, (le_div_iff₀' hM0).1 (min_le_right _ _)⟩
  have hlim : Tendsto (fun N : ℕ => M * (Real.log (N + 1) / (N * θ))) atTop (𝓝 0) := by
    have h1 := ((Real.tendsto_pow_log_div_mul_add_atTop θ (-θ) 1 hθ.ne').comp
      (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R := ℝ)))).const_mul M
    rw [mul_zero] at h1
    refine h1.congr fun N => ?_
    simp only [Function.comp_apply, pow_one]
    ring_nf
  filter_upwards [hlim.eventually_le_const (by positivity : 0 < D / 2), eventually_gt_atTop 0]
    with N hN₀ hN t ht H' hH'
  have hNR : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨H, hH, hHG, hH0, hHc, hHC, hK⟩ := hcoer N hN t
  obtain rfl : H' = H := by ext σ ω; rw [hH, hH']
  have h1 := hgap N hN t ht θ hθ hθ1
  simp only [← hH] at h1
  have h2 := integral_log_sum_exp_pair_add_overlap_sub_sq_le (by positivity) hHG hH0
    (by simpa only [Fintype.card_fin] using hHc) (by simpa only [Fintype.card_fin] using hHC) h
    hK hθ hθ1
  simp only [Fintype.card_fin] at h2
  have h3 : 0 ≤ Real.log ((N : ℝ) + 1) / (N * θ) :=
    div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  have h4 := mul_nonneg hC0 h3
  have h5 : Real.log ((N : ℝ) + 1) / θ = N * (Real.log (N + 1) / (N * θ)) := by field_simp
  rw [h5] at h2
  rw [hM] at hN₀ hθD
  refine (sub_le_sub_right h2 _).trans ?_
  generalize (∫ ω, Real.log (∑ σ : Fin N → ℤˣ, Real.exp (H' σ ω + h * ∑ i, ((σ i : ℤ) : ℝ)))
    ∂((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin N => gaussianReal 0 1))) = I at h1 ⊢
  have h6 := mul_le_mul_of_nonneg_left (c := D) (b := 2 * (Real.log 2 +
    ∫ z, Real.log (Real.cosh (β * √q * z + h)) ∂gaussianReal 0 1 +
      β ^ 2 / 4 * (1 - q) ^ 2 * Real.cos t ^ 2) - 2 * ((N : ℝ)⁻¹ * I) +
        Real.log (N + 1) / (N * θ) + 4 * C * θ) (by linarith) hNR.le
  refine le_of_eq_of_le ?_ h6
  field_simp
  ring

/-- **Exponential concentration of the overlap on the smart path** (Kusuoka–Nakajima, Corollary
3.3). Let `h > 0`, let `q = 𝔼 tanh² (β √q Z + h)`, and assume the strict de Almeida–Thouless
condition `β² 𝔼 (1 - tanh² (β √q Z + h))² < 1`. For every `ε > 0` there are constants `c > 0` and
`C` such that `𝔼 ⟨1{|R - q| ≥ ε}⟩_t ≤ C exp (- c N)` for all `N ≥ 1` and `0 ≤ t ≤ π / 2`. -/
theorem exists_forall_smart_path_overlap_tail_le_of_almeidaThouless_lt_one {β h q : ℝ} (hh : 0 < h)
    (hfix : ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hAT : β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∃ C ≥ 0, ∀ N : ℕ, 0 < N → ∀ t ∈ Set.Icc 0 (Real.pi / 2),
      ∫ ω : (FinPairs N → ℝ) × (Fin N → ℝ),
        (Measure.pi fun _ : Fin 2 => Measure.count.tilted fun σ : Fin N → ℤˣ =>
          Real.cos t * ((√N)⁻¹ * β *
            ∑ p : FinPairs N, ω.1 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
          Real.sin t * (β * √q * ∑ i, ω.2 i * ((σ i : ℤ) : ℝ)) +
            h * ∑ i, ((σ i : ℤ) : ℝ)).real {σ | ε ≤ |(N : ℝ)⁻¹ *
              ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ)) - q|}
        ∂((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1)) ≤
        C * Real.exp (-(c * N)) := by
  obtain ⟨_, -, C, -, hcoer⟩ := exists_forall_sk_smart_path_coercive hh hfix hAT
  obtain ⟨κ, hκ, hgap⟩ :=
    exists_pos_forall_smart_path_pair_free_energy_gap_le_of_almeidaThouless_lt_one hh hfix hAT
  obtain ⟨c, hc, htail⟩ := exists_pos_forall_integral_real_overlap_sub_abs_ge_le hκ hε C
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hgap (κ * ε ^ 2 / 2) (by positivity))
  refine ⟨c, hc, Real.exp (c * N₀), (Real.exp_pos _).le, fun N hN t ht => ?_⟩
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨H, hH, hHG, -, -, hHC, -⟩ := hcoer N hN t
  have hP := hHG.isProbabilityMeasure
  simp only [← hH]
  rw [← Real.exp_add]
  rcases le_total N₀ N with hNN | hNN
  · have h1 := htail hHG (by simpa only [Fintype.card_fin] using hHC) h q
      (by simpa only [Fintype.card_fin] using hN₀ N hNN t ht H hH)
    simp only [Fintype.card_fin] at h1
    refine h1.trans (Real.exp_le_exp.2 ?_)
    linarith [mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) N₀)]
  · have h1 : c * N ≤ c * N₀ := by gcongr
    refine le_trans ?_ (Real.one_le_exp (by linarith))
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg)
      (integrable_const (1 : ℝ)) (ae_of_all _ fun ω => ?_)).trans_eq (by simp)
    have (_ : Fin 2) := isProbabilityMeasure_tilted (μ := (Measure.count : Measure (Fin N → ℤˣ)))
      (f := fun σ => H σ ω + h * ∑ i, ((σ i : ℤ) : ℝ)) .of_finite
    exact measureReal_le_one

/-- **The replica symmetric formula below the de Almeida–Thouless line, for `h > 0`.** If
`q = 𝔼 tanh² (β √q Z + h)` and `β² 𝔼 (1 - tanh² (β √q Z + h))² < 1`, then the mean free energy of
the SK model converges to the replica symmetric value. -/
theorem tendsto_sk_free_energy_of_almeidaThouless_lt_one {β h q : ℝ} (hh : 0 < h)
    (hfix : ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hAT : β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 < 1) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ, Real.log (∑ σ : Fin N → ℤˣ,
        Real.exp ((√N)⁻¹ * β *
          (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
            h * ∑ i, ((σ i : ℤ) : ℝ))) ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))
      atTop (𝓝 (rsFunctional β h q)) := by
  obtain ⟨L, hL, hbound⟩ :=
    exists_forall_rsFunctional_sub_le_of_almeidaThouless_lt_one hh hfix hAT
  have h1 : Tendsto (fun N : ℕ => ((N : ℝ) + 1) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 1) / ((N : ℝ) + 1) ^ (1 / 2 : ℝ)) atTop
      (𝓝 0) := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hlow := (((h2.const_mul 2).add h1.inv_tendsto_atTop).const_mul L).const_sub
    (rsFunctional β h q)
  simp only [mul_zero, add_zero, sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    ((eventually_gt_atTop 0).mono fun N hN => ?_) ((eventually_gt_atTop 0).mono fun N hN => ?_)
  · have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
    set s := ((N : ℝ) + 1) ^ (1 / 2 : ℝ) with hs
    have hs1 : 1 ≤ s := Real.one_le_rpow (by linarith) (by norm_num)
    have hss : s * s = N + 1 := by
      rw [hs, ← Real.rpow_add (by linarith)]; norm_num
    have h3 := hbound N hN s⁻¹ (by positivity) (inv_le_one_of_one_le₀ hs1)
    have h4 : Real.log ((N : ℝ) + 1) / (N * s⁻¹) ≤ 2 * (Real.log ((N : ℝ) + 1) / s) := by
      have hl : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
      rw [div_le_iff₀ (by positivity)]
      have e : 2 * (Real.log ((N : ℝ) + 1) / s) * (N * s⁻¹) =
          Real.log ((N : ℝ) + 1) * (2 * N / (s * s)) := by field_simp
      rw [e, hss]
      exact le_mul_of_one_le_right hl (by rw [le_div_iff₀ (by linarith)]; linarith)
    have h5 := mul_le_mul_of_nonneg_left (add_le_add_left h4 s⁻¹) hL
    simp only [Pi.inv_apply]
    linarith
  · simpa only [rsFunctional_def] using sk_replica_symmetric_upper_bound hN β h q
      (hfix ▸ integral_nonneg fun _ => sq_nonneg _)

/-- **The replica symmetric formula of the SK model up to the de Almeida–Thouless line.** Let `β`
and `h` be real numbers, let `q` be a solution of `q = 𝔼 tanh² (β √q Z + h)`, and assume the
condition `β² 𝔼 (1 - tanh² (β √q Z + h))² ≤ 1`. Then the mean free energy of the SK model converges
to the replica symmetric value `log 2 + 𝔼 log cosh (β √q Z + h) + β² (1 - q)² / 4`.

The strict inequality with `h > 0` is proved first. The boundary, and the zero field with `β² ≤ 1`,
follow by approximation, since the free energy is Lipschitz in `β²` and `h` uniformly in the number
of spins. -/
theorem tendsto_sk_free_energy_of_almeidaThouless_le_one {β h q : ℝ}
    (hfix : ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hAT : β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 ≤ 1) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ, Real.log (∑ σ : Fin N → ℤˣ,
        Real.exp ((√N)⁻¹ * β *
          (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
            h * ∑ i, ((σ i : ℤ) : ℝ))) ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))
      atTop (𝓝 (rsFunctional β h q)) := by
  -- the free energy and the overlap are even in the field
  wlog hh : 0 ≤ h generalizing h
  · have key := this (h := -h)
      ((integral_comp_mul_add_neg_gaussianReal (f := fun x => Real.tanh x ^ 2) (fun x => by simp)
        1 _ _).trans hfix)
      (by rwa [integral_comp_mul_add_neg_gaussianReal (f := fun x => (1 - Real.tanh x ^ 2) ^ 2)
        fun x => by simp])
      (neg_nonneg.2 (not_le.1 hh).le)
    simpa only [integral_log_sk_partition_neg_field, rsFunctional_neg_field] using key
  obtain ⟨β', q', hβ', hq', hopen⟩ := exists_tendsto_almeidaThouless_lt_one hh hfix hAT
  have hh' : Tendsto (fun h' : ℝ => h') (𝓝[>] h) (𝓝 h) := nhdsWithin_le_nhds
  refine TendstoUniformlyOnFilter.tendsto_of_eventually_tendsto (p := 𝓝[>] h)
    (F := fun h' (N : ℕ) => (N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ, Real.log (∑ σ : Fin N → ℤˣ,
        Real.exp ((√N)⁻¹ * β' h' *
          (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
            h' * ∑ i, ((σ i : ℤ) : ℝ))) ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))
    (L := fun h' => rsFunctional (β' h') h' (q' h')) ?_ ?_ ?_
  · have he : Tendsto (fun h' => |β ^ 2 - β' h' ^ 2| / 2 + |h - h'|) (𝓝[>] h) (𝓝 0) := by
      have h1 := (((hβ'.pow 2).const_sub (β ^ 2)).abs.div_const 2).add (hh'.const_sub h).abs
      rwa [sub_self, sub_self, abs_zero, zero_div, add_zero] at h1
    refine Metric.tendstoUniformlyOnFilter_iff.2 fun ε hε => ?_
    filter_upwards [(he.eventually_lt_const hε).prod_mk (eventually_gt_atTop 0)]
    rintro ⟨h', N⟩ ⟨h1, hN⟩
    have h2 := (abs_sk_free_energy_sub_le hN β (β' h') h h').trans_lt h1
    rw [Real.dist_eq]
    exact h2
  · filter_upwards [self_mem_nhdsWithin] with h' h1
    exact tendsto_sk_free_energy_of_almeidaThouless_lt_one (hh.trans_lt h1)
      (hopen h' h1).1 (hopen h' h1).2
  · have hp : Tendsto (fun h' => (β' h', h', q' h')) (𝓝[>] h) (𝓝 (β, h, q)) :=
      hβ'.prodMk_nhds (hh'.prodMk_nhds hq')
    have hc := (continuous_rsFunctional.tendsto (β, h, q)).comp hp
    simpa only [Function.comp_def] using hc

/-- **The SK model without a field for `β² ≤ 1`:** the mean free energy converges to
`log 2 + β² / 4`, the exponential rate of the mean partition function. The critical inverse
temperature is included. -/
theorem tendsto_sk_free_energy_zero_field_of_sq_le_one {β : ℝ} (hβ : β ^ 2 ≤ 1) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ, Real.log (∑ σ : Fin N → ℤˣ,
        Real.exp ((√N)⁻¹ * β *
          ∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)))
            ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))
      atTop (𝓝 (Real.log 2 + β ^ 2 / 4)) := by
  have h := tendsto_sk_free_energy_of_almeidaThouless_le_one (β := β) (h := 0) (q := 0)
    (by simp) (by simpa using hβ)
  simpa [rsFunctional_def] using h

end SpinGlasses

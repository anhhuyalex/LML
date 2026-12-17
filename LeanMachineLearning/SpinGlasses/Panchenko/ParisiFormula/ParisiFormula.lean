/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Cesaro
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.PosSemidefPowerSeries
public import LeanMachineLearning.SpinGlasses.Panchenko.AizenmanSimsStarr.PerturbedIncrement
public import LeanMachineLearning.SpinGlasses.Panchenko.Foundations.MixedPSpin
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.GuerraBound
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.OverlapLawFunctional
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.PerturbedOverlapLaw
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The Parisi formula

Let `H N` be centered Gaussian Hamiltonians on `{-1, 1}^N` with the covariance `N ξ(R)`, where `R`
is the overlap and `ξ(x) = ∑ₚ a p x^p` with `a p ≥ 0`. Then `N⁻¹ 𝔼 log ∑_σ exp H_N(σ)` converges to
the infimum of the Parisi functional (Panchenko, Theorem 3.1). All `p ≥ 1` are allowed, odd and
even.

The upper bound is Guerra's bound. For the lower bound, the Hamiltonian is perturbed such that its
overlaps satisfy the Ghirlanda–Guerra identities in the limit. The increment of the perturbed free
energy is, up to `o(1)`, a continuous functional of the law of the overlap array
(Aizenman–Sims–Starr). This functional is at least the infimum of the Parisi functional on all laws
that satisfy the identities. So the increments are asymptotically at least the infimum, and their
averages are the free energies.

## Main declarations

* `SpinGlasses.eventually_parisiInfimum_sub_le_inv_mul_integral_log_sum_exp`: the lower bound.
* `SpinGlasses.tendsto_inv_mul_integral_log_sum_exp_parisiInfimum`: the Parisi formula for every `ξ`
  that is convex on `[0, 1]` and for which the matrices in the argument are positive semidefinite.
* `SpinGlasses.tendsto_inv_mul_integral_log_sum_exp_parisiInfimum_of_tsum`: the Parisi formula for
  `ξ(x) = ∑ₚ a p x^p`.
* `SpinGlasses.mixedPSpin_tendsto_parisiInfimum`: the Parisi formula for the mixed `p`-spin
  Hamiltonian.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Sections 3.1 and 3.6.
* [M. Talagrand, *The Parisi formula*, Ann. of Math. 163, 2006].
* [D. Panchenko, *The Parisi formula for mixed p-spin models*, Ann. Probab. 42, 2014].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

/-- **A weight for the perturbation** (Panchenko, Section 3.6). The sequence `s N = N^{1/3}` tends
to infinity faster than `N^{1/4}`, and the increments of its squares tend to `0`. The first property
gives the Ghirlanda–Guerra identities, and the second one makes the perturbation negligible in the
increments of the free energy. -/
theorem exists_tendsto_atTop_and_tendsto_sq_sub_sq :
    ∃ s : ℕ → ℝ, (∀ N, 0 ≤ s N) ∧ Tendsto s atTop atTop ∧
      Tendsto (fun N : ℕ => ((N : ℝ) + 1) / s N ^ 4) atTop (𝓝 0) ∧
      Tendsto (fun N => s (N + 1) ^ 2 - s N ^ 2) atTop (𝓝 0) := by
  have hc : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hp : ∀ N k : ℕ, ((N : ℝ) ^ (1 / 3 : ℝ)) ^ k = (N : ℝ) ^ ((k : ℝ) / 3) := fun N k => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul N.cast_nonneg]
    ring_nf
  refine ⟨fun N => (N : ℝ) ^ (1 / 3 : ℝ), fun N => by positivity,
    (tendsto_rpow_atTop (by norm_num)).comp hc, ?_, ?_⟩
  · have h := ((tendsto_rpow_neg_atTop (y := 1 / 3) (by norm_num)).comp hc).const_mul 2
    rw [mul_zero] at h
    refine squeeze_zero' (.of_forall fun N => by positivity) ?_ h
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
    have hN0 : (0 : ℝ) < N := by linarith
    rw [hp, div_le_iff₀ (by positivity), comp_apply, mul_assoc, ← Real.rpow_add hN0]
    norm_num
    linarith
  · have h := ((tendsto_rpow_neg_atTop (y := 1 / 3) (by norm_num)).comp hc)
    refine squeeze_zero' (.of_forall fun N => sub_nonneg.2 ?_) ?_ h
    · push_cast
      gcongr
      linarith
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have h1 := rpow_one_add_le_one_add_mul_self (s := (N : ℝ)⁻¹) (p := 2 / 3)
      (by linarith [inv_pos.2 hN0]) (by norm_num) (by norm_num)
    have h2 : ((N + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) =
        (N : ℝ) ^ (2 / 3 : ℝ) * (1 + (N : ℝ)⁻¹) ^ (2 / 3 : ℝ) := by
      rw [← Real.mul_rpow hN0.le (by positivity)]
      push_cast
      congr 1
      field_simp
    have h3 : (N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ)⁻¹ = (N : ℝ) ^ (-(1 / 3) : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hN0]
      norm_num
    simp only [hp, comp_apply]
    push_cast at h2 ⊢
    rw [h2]
    have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (N : ℝ) ^ (2 / 3 : ℝ) by positivity)
    have h5 : 0 ≤ (N : ℝ) ^ (-(1 / 3) : ℝ) := by positivity
    nlinarith

/-- **The lower bound in the Parisi formula** (Panchenko, Section 3.6). Let `ξ` be a function on
`[-1, 1]` with a continuous derivative `ξ'`, convex on `[0, 1]`, with `ξ(0) = 0` and `ξ'(0) ≥ 0`.
Suppose that for every `N` there are Gaussian fields on `{-1, 1}^N` with the covariances
`(N + 1) ξ(N R / (N + 1))`, `ξ'(R)` and `R ξ'(R) - ξ(R)`, that is, these matrices are positive
semidefinite. If `H N` are centered Gaussian Hamiltonians with the covariance `N ξ(R)`, then
eventually `N⁻¹ 𝔼 log ∑_σ exp H_N(σ)` is at least the infimum of the Parisi functional minus `ε`. -/
theorem eventually_parisiInfimum_sub_le_inv_mul_integral_log_sum_exp {ξ ξ' : ℝ → ℝ}
    (hξ : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt ξ (ξ' x) (Icc (-1) 1) x)
    (hξ' : ContinuousOn ξ' (Icc (-1) 1))
    (hconv : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ξ b + ξ' b * (a - b) ≤ ξ a)
    (h0 : ξ 0 = 0) (h0' : 0 ≤ ξ' 0)
    (hpsd : ∀ N : ℕ, (Matrix.of fun σ τ : Fin N → ℤˣ =>
      ((N : ℝ) + 1) * ξ (N * overlap[N, σ, τ] / (N + 1))).PosSemidef)
    (hpsd' : ∀ N : ℕ, (Matrix.of fun σ τ : Fin N → ℤˣ => ξ' overlap[N, σ, τ]).PosSemidef)
    (hpsdθ : ∀ N : ℕ, (Matrix.of fun σ τ : Fin N → ℤˣ =>
      overlap[N, σ, τ] * ξ' overlap[N, σ, τ] - ξ overlap[N, σ, τ]).PosSemidef)
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)}
    {H : ∀ N, Ω N → (Fin N → ℤˣ) → ℝ} (hH : ∀ N, 0 < N → HasGaussianLaw (fun ω σ => H N ω σ) (μ N))
    (hH0 : ∀ N, 0 < N → ∀ σ, ∫ ω, H N ω σ ∂μ N = 0)
    (hHc : ∀ N, 0 < N → ∀ σ τ, ∫ ω, H N ω σ * H N ω τ ∂μ N = N * ξ overlap[N, σ, τ])
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, parisiInfimum ξ' (fun x => x * ξ' x - ξ x) - ε ≤
      (N : ℝ)⁻¹ * ∫ ω, Real.log (∑ σ, Real.exp (H N ω σ)) ∂μ N := by
  obtain ⟨s, hs0, hst, hs4, hs2⟩ := exists_tendsto_atTop_and_tendsto_sq_sub_sq
  have hcont : ContinuousOn ξ (Icc (-1) 1) := fun x hx => (hξ x hx).continuousWithinAt
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_continuousMap_eq_parisiFunctional (Cz := ξ')
    (Cy := fun x => x * ξ' x - ξ x) hξ' ((continuousOn_id.mul hξ').sub hcont)
    (fun a ha b hb hab => (mul_sub_le_of_subgradient hconv ha hb hab).1)
    (fun a ha b hb hab => (mul_sub_le_of_subgradient hconv ha hb hab).2) h0' (by simp [h0])
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hR1 : ∀ {N : ℕ}, 0 < N → ∀ σ : Fin N → ℤˣ, overlap[N, σ, σ] = 1 := fun {N} hN σ => by
    have := Fin.pos_iff_nonempty.1 hN
    simpa using card_inv_mul_dotProduct_self_eq_one (fun i => ((σ i : ℤ) : ℝ)) fun i =>
      units_cast_sq (σ i)
  have hR : ∀ {N : ℕ} (σ τ : Fin N → ℤˣ), overlap[N, σ, τ] ∈ Icc (-1 : ℝ) 1 := fun σ τ =>
    abs_le.1 (abs_inv_mul_units_dotProduct_le_one (by simp) σ τ)
  -- the mean free energy of the perturbed system, as a function of the parameters
  let u : ℕ → (ℕ → ℝ) → ℝ := fun N y => ∫ ω, Real.log (∑ σ, Real.exp (H N ω.1 σ +
    perturbation[N, s N, y, σ, ω.2])) ∂((μ N).prod gaussianField[N])
  let F : ℕ → ℝ := fun N => ∫ ω, Real.log (∑ σ, Real.exp (H N ω σ)) ∂μ N
  have hu : ∀ {N : ℕ}, 0 < N → Integrable (u N) _ ∧ _ := fun {N} hN =>
    have := (hH N hN).isProbabilityMeasure
    integrable_and_integral_perturbed_free_energy_le hN (hs0 N) fun σ =>
      ((hH N hN).eval σ).integrable
  have key := eventually_le_integral_of_forall_isGhirlandaGuerraOverlapLaw (l := atTop)
    (P₀ := fun N : ℕ => multivariateGaussian 0 (Matrix.of fun σ τ : Fin N → ℤˣ =>
      ((N : ℝ) + 1) * ξ (N * overlap[N, σ, τ] / (N + 1))))
    (X := fun N ω σ => ω σ) (V := fun N : ℕ => ((N : ℝ) + 1) * L) (s := s)
    (c := fun N σ q => tensor[N, σ, q]) (K := fun N σ τ => overlap[N, σ, τ])
    (fun N => hasGaussianLaw_ofLp_multivariateGaussian _) (fun N σ => by fun_prop)
    (fun N σ => by
      simp only [sq]
      rw [integral_mul_eval_multivariateGaussian (hpsd N)]
      have hN : (0 : ℝ) < N + 1 := by positivity
      refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hL _ ?_)) hN.le
      have := hR σ σ
      exact ⟨(le_div_iff₀ hN).2 (by nlinarith [this.1]),
        (div_le_iff₀ hN).2 (by nlinarith [this.2])⟩)
    (fun _ _ => 0) hst (by simpa [mul_div_right_comm] using hs4.mul_const L)
    (fun N => tensor_dotProduct_tensor) ((eventually_gt_atTop 0).mono fun N hN => hR1 hN)
    (fun _ _ _ => rfl) rfl (Φ := Φ) (fun Γ hΓ => parisiInfimum_le hΦ' hΓ)
    (A := fun N y => u (N + 1) y - u N y) ((eventually_gt_atTop 0).mono fun N hN =>
      (hu N.succ_pos).1.sub (hu hN).1) (fun δ hδ => ?_) (half_pos (half_pos hε))
  · have h1 := Eventually.sub_le_inv_mul_of_le_sub
      (u := fun N => ∫ y, u N y ∂(Measure.infinitePi fun _ : ℕ => volume.restrict (Icc (1 : ℝ) 2)))
      ((key.and (eventually_gt_atTop 0)).mono fun N hN => hN.1.trans_eq
        (integral_sub (hu N.succ_pos).1 (hu hN.2).1)) (half_pos (half_pos hε))
    have h2 := (Tendsto.div_natCast_of_tendsto_sub (u := fun N => s N ^ 2)
      hs2).eventually_le_const (half_pos hε)
    filter_upwards [h1, h2, eventually_gt_atTop 0] with N hN1 hN2 hN
    have h3 := mul_le_mul_of_nonneg_left (hu hN).2 (show 0 ≤ (N : ℝ)⁻¹ by positivity)
    rw [mul_add, inv_mul_eq_div _ (s N ^ 2)] at h3
    linarith
  · filter_upwards [eventually_abs_integral_log_sum_exp_perturbed_increment_sub_le
      (H := fun N σ ω => H N ω σ) hξ hξ' hs0 hs2 hH
      (fun N => hasGaussianLaw_ofLp_multivariateGaussian (Matrix.of fun σ τ : Fin N → ℤˣ =>
        ((N : ℝ) + 1) * ξ (N * overlap[N, σ, τ] / (N + 1))))
      (fun N => hasGaussianLaw_ofLp_multivariateGaussian (Matrix.of fun σ τ : Fin N → ℤˣ =>
        ξ' overlap[N, σ, τ]))
      (fun N => hasGaussianLaw_ofLp_multivariateGaussian (Matrix.of fun σ τ : Fin N → ℤˣ =>
        overlap[N, σ, τ] * ξ' overlap[N, σ, τ] - ξ overlap[N, σ, τ])) hH0
      (fun N => integral_eval_multivariateGaussian _)
      (fun N => integral_eval_multivariateGaussian _)
      (fun N => integral_eval_multivariateGaussian _) hHc
      (fun N => integral_mul_eval_multivariateGaussian (hpsd N))
      (fun N => integral_mul_eval_multivariateGaussian (hpsd' N))
      (fun N => integral_mul_eval_multivariateGaussian (hpsdθ N)) hδ, eventually_gt_atTop 0]
      with N hN hN0 y hy Λ hΛ
    let G : (EuclideanSpace ℝ (Fin N → ℤˣ) × ∀ q : ℕ, (Fin (q + 1) → Fin N) → ℝ) →
        Measure (Fin N → ℤˣ) := fun ω =>
      Measure.count.tilted fun σ => ω.1 σ + perturbation[N, s N, y, σ, ω.2]
    have hGp : ∀ ω, IsProbabilityMeasure (G ω) := fun ω => isProbabilityMeasure_tilted .of_finite
    have hm : Measurable (uncurry fun (σ : Fin N → ℤˣ) (ω : EuclideanSpace ℝ (Fin N → ℤˣ)) =>
        ω σ) :=
      measurable_from_prod_countable_right fun σ => by simp only [uncurry]; fun_prop
    have h := hΦ (Fin N → ℤˣ) (fun σ τ => overlap[N, σ, τ]) (measurable_of_finite _) hR (hR1 hN0)
      _ _ G (measurable_count_tilted _ fun σ => Measurable.add (by fun_prop)
        ((measurable_tsum_dotProduct _).comp measurable_snd)) (EuclideanSpace ℝ (Fin N → ℤˣ)) _
      (fun σ ω => ω σ) (EuclideanSpace ℝ (Fin N → ℤˣ)) _
      (fun σ ω => ω σ) hm (hasGaussianLaw_ofLp_multivariateGaussian _).isGaussianProcess
      (integral_eval_multivariateGaussian _) (integral_mul_eval_multivariateGaussian (hpsd' N)) hm
      (hasGaussianLaw_ofLp_multivariateGaussian _).isGaussianProcess
      (integral_eval_multivariateGaussian _) (integral_mul_eval_multivariateGaussian (hpsdθ N)) Λ
      (hΛ.trans (by simp only [add_zero]; rfl))
    have h' : -δ ≤ u (N + 1) y - u N y - Φ Λ := by
      rw [h]
      exact (abs_le.1 (hN y hy)).1
    linarith

/-- There are parameters of the Parisi functional, for instance `ζ 0 = 1/2` and `q 0 = 0, q 1 = 1`.
-/
theorem nonempty_parisiFunctional (ξ' θ : ℝ → ℝ) : {x | ∃ (r : ℕ) (ζ q : ℕ → ℝ),
    (∀ p < r, 0 < ζ p) ∧ (∀ p < r, ζ p < 1) ∧ StrictMonoOn ζ (Iio r) ∧ StrictMonoOn q (Iic r) ∧
      q 0 = 0 ∧ q r = 1 ∧ x = parisiFunctional ξ' θ r ζ q}.Nonempty :=
  ⟨_, 1, fun _ => 1 / 2, fun n => n, fun _ _ => by norm_num, fun _ _ => by norm_num,
    fun a ha b hb hab => by simp only [mem_Iio] at ha hb; omega,
    Nat.strictMono_cast.strictMonoOn _, by simp, by simp, rfl⟩

/-- **The Parisi formula for a general covariance function** `ξ`. The hypotheses on `ξ` are those of
`eventually_parisiInfimum_sub_le_inv_mul_integral_log_sum_exp`. They hold for every power series
with nonnegative coefficients `a p` such that `a 0 = 0` and `∑ p a p < ∞`. -/
theorem tendsto_inv_mul_integral_log_sum_exp_parisiInfimum {ξ ξ' : ℝ → ℝ}
    (hξ : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt ξ (ξ' x) (Icc (-1) 1) x)
    (hξ' : ContinuousOn ξ' (Icc (-1) 1))
    (hconv : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ξ b + ξ' b * (a - b) ≤ ξ a)
    (h0 : ξ 0 = 0) (h0' : 0 ≤ ξ' 0)
    (hpsd : ∀ N : ℕ, (Matrix.of fun σ τ : Fin N → ℤˣ =>
      ((N : ℝ) + 1) * ξ (N * overlap[N, σ, τ] / (N + 1))).PosSemidef)
    (hpsd' : ∀ N : ℕ, (Matrix.of fun σ τ : Fin N → ℤˣ => ξ' overlap[N, σ, τ]).PosSemidef)
    (hpsdθ : ∀ N : ℕ, (Matrix.of fun σ τ : Fin N → ℤˣ =>
      overlap[N, σ, τ] * ξ' overlap[N, σ, τ] - ξ overlap[N, σ, τ]).PosSemidef)
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)}
    {H : ∀ N, Ω N → (Fin N → ℤˣ) → ℝ} (hH : ∀ N, 0 < N → HasGaussianLaw (fun ω σ => H N ω σ) (μ N))
    (hH0 : ∀ N, 0 < N → ∀ σ, ∫ ω, H N ω σ ∂μ N = 0)
    (hHc : ∀ N, 0 < N → ∀ σ τ, ∫ ω, H N ω σ * H N ω τ ∂μ N = N * ξ overlap[N, σ, τ]) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω, Real.log (∑ σ, Real.exp (H N ω σ)) ∂μ N) atTop
      (𝓝 (parisiInfimum ξ' fun x => x * ξ' x - ξ x)) := by
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hξ'
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 (by norm_num))
  have hξL : ∀ x ∈ Icc (-1 : ℝ) 0, -ξ x ≤ L * -x := fun x hx => by
    have h := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hξ hL
      (x := 0) (y := x) (by norm_num) ⟨hx.1, hx.2.trans zero_le_one⟩
    rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos hx.2] at h
    exact (neg_le_abs _).trans h
  refine tendsto_order.2 ⟨fun m hm => ?_, fun m hm => ?_⟩
  · have h := eventually_parisiInfimum_sub_le_inv_mul_integral_log_sum_exp hξ hξ' hconv h0 h0' hpsd
      hpsd' hpsdθ hH hH0 hHc (half_pos (sub_pos.2 hm))
    filter_upwards [h] with N hN
    linarith
  · obtain ⟨_, ⟨r, ζ, q, hζ0, hζ1, hmono, hq, hq0, hqr, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt (nonempty_parisiFunctional _ _) hm
    obtain ⟨N₀, hN₀⟩ := exists_forall_inv_card_mul_integral_log_sum_exp_le_parisiFunctional_add.{0}
      (half_pos (sub_pos.2 hlt)) hL0
    filter_upwards [eventually_ge_atTop N₀, eventually_gt_atTop 0] with N hN hN0
    have h := hN₀ hζ0 hζ1 hmono hq.monotoneOn hq0 hqr hconv h0 h0' hξL (ι := Fin N)
      (by simpa using hN)      (H := fun σ ω => H N ω σ) (hH N hN0) (hH0 N hN0)
    simp only [Fintype.card_fin] at h
    linarith [h (hHc N hN0)]

/-- **The Parisi formula** (Panchenko, Theorem 3.1).  Let `ξ(x) = ∑ₚ a p x^p` with `a p ≥ 0`,
`a 0 = 0` and `∑ₚ p a p < ∞`. For any centered Gaussian Hamiltonians `H N` on `{-1, 1}^N` with the
covariance `N ξ(R)`,

`lim N⁻¹ 𝔼 log ∑_σ exp H_N(σ) = inf 𝓟(ζ, q)`,

where the infimum is over all `r` and all parameters `0 < ζ 0 < … < ζ (r - 1) < 1` and
`0 = q 0 < … < q r = 1` of the Parisi functional `𝓟`. -/
theorem tendsto_inv_mul_integral_log_sum_exp_parisiInfimum_of_tsum {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha0 : a 0 = 0) (hs : Summable fun p : ℕ => p * a p) {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {H : ∀ N, Ω N → (Fin N → ℤˣ) → ℝ}
    (hH : ∀ N, 0 < N → HasGaussianLaw (fun ω σ => H N ω σ) (μ N))
    (hH0 : ∀ N, 0 < N → ∀ σ, ∫ ω, H N ω σ ∂μ N = 0)
    (hHc : ∀ N, 0 < N → ∀ σ τ, ∫ ω, H N ω σ * H N ω τ ∂μ N =
      N * ∑' p, a p * overlap[N, σ, τ] ^ p) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω, Real.log (∑ σ, Real.exp (H N ω σ)) ∂μ N) atTop
      (𝓝 (parisiInfimum (fun x => ∑' p : ℕ, p * a p * x ^ (p - 1))
        fun x => x * (∑' p : ℕ, p * a p * x ^ (p - 1)) - ∑' p, a p * x ^ p)) := by
  have hs' : Summable fun p : ℕ => (p : ℝ) * |a p| := by simpa only [abs_of_nonneg (ha _)] using hs
  have hsa := (summable_of_summable_natCast_mul_abs hs').abs
  have hR : ∀ {N : ℕ} (σ τ : Fin N → ℤˣ), overlap[N, σ, τ] ∈ Icc (-1 : ℝ) 1 := fun σ τ =>
    abs_le.1 (abs_inv_mul_units_dotProduct_le_one (by simp) σ τ)
  have hpsd := fun N : ℕ => Matrix.posSemidef_of_const_mul_dotProduct
    (fun (σ : Fin N → ℤˣ) i => ((σ i : ℤ) : ℝ)) (c := (N : ℝ)⁻¹) (by positivity)
  refine tendsto_inv_mul_integral_log_sum_exp_parisiInfimum (ξ := fun x => ∑' p, a p * x ^ p)
    (fun x hx => hasDerivWithinAt_tsum_mul_pow hs' hx) (continuousOn_tsum_mul_pow hs.abs _)
    (fun x hx y hy => tsum_mul_pow_add_mul_sub_le ha hs hx hy) ?_
    (tsum_nonneg fun p => mul_nonneg (mul_nonneg p.cast_nonneg (ha p)) (by positivity))
    (fun N => ?_) (fun N => ?_) (fun N => ?_) hH hH0 hHc
  · refine (tsum_congr fun p => ?_).trans tsum_zero
    rcases p with _ | p <;> simp [ha0]
  · have hN : (0 : ℝ) < N + 1 := by positivity
    have h1 : ∀ p, |((N : ℝ) + 1) * (N / (N + 1)) ^ p * a p| ≤ (N + 1) * |a p| := fun p => by
      rw [abs_mul, abs_mul, abs_of_pos hN, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hN.le (pow_le_one₀ (by positivity)
        ((div_le_one hN).2 (by linarith)))) (abs_nonneg _)
    convert (hpsd N).map_tsum_mul_pow (a := fun p => ((N : ℝ) + 1) * (N / (N + 1)) ^ p * a p)
      (fun p => mul_nonneg (by positivity) (ha p)) id (fun σ τ => summable_mul_pow_of_mem_Icc
        (.of_nonneg_of_le (fun _ => abs_nonneg _) h1 (hsa.mul_left _)) (hR σ τ) id) using 1
    ext σ τ
    simp only [Matrix.of_apply, Matrix.map_apply, id, ← tsum_mul_left]
    exact tsum_congr fun p => by rw [mul_div_right_comm, mul_pow]; ring
  · exact (hpsd N).map_tsum_mul_pow (fun p => mul_nonneg p.cast_nonneg (ha p)) (fun p => p - 1)
      fun σ τ => summable_mul_pow_of_mem_Icc hs.abs (hR σ τ) _
  · have h1 : Summable fun p : ℕ => p * a p - a p := hs.sub hsa.of_abs
    convert (hpsd N).map_tsum_mul_pow (a := fun p : ℕ => p * a p - a p) (fun p => ?_) id
      (fun σ τ => summable_mul_pow_of_mem_Icc h1.abs (hR σ τ) id) using 1
    · ext σ τ
      simp only [Matrix.of_apply, Matrix.map_apply, id, sub_mul]
      rw [← tsum_mul_left]
      refine (congrArg₂ _ (tsum_congr fun p => ?_) rfl).trans ((summable_mul_pow_of_mem_Icc hs.abs
        (hR σ τ) id).tsum_sub (summable_mul_pow_of_mem_Icc hsa (hR σ τ) id)).symm
      rcases p with _ | p
      · simp
      · simp only [Nat.add_sub_cancel, id, pow_succ]
        ring
    · rcases p with _ | p
      · simp [ha0]
      · push_cast
        nlinarith [ha (p + 1), mul_nonneg p.cast_nonneg (ha (p + 1))]

/-- **The Parisi formula for the mixed `p`-spin model** (Panchenko, Theorem 3.1). The Hamiltonian is
`H_N(σ) = ∑ₚ β_p N^{-(p - 1)/2} ∑ g_{i₁…i_p} σ_{i₁} ⋯ σ_{i_p}` with independent standard Gaussian
coefficients, and `ξ(x) = ∑ₚ β_p² x^p`. All `p ≥ 1` are allowed. The coefficients satisfy
`∑ |β_p| < ∞` and `∑ p β_p² < ∞`; the condition `∑ 2^p β_p² < ∞` of the book implies both. -/
theorem mixedPSpin_tendsto_parisiInfimum {β : ℕ → ℝ} (hβ0 : β 0 = 0)
    (hβ : Summable fun p => |β p|) (hβ2 : Summable fun p : ℕ => p * β p ^ 2)
    {H : ∀ N : ℕ, (∀ p : ℕ, (Fin p → Fin N) → ℝ) → (Fin N → ℤˣ) → ℝ}
    (hH : ∀ N g σ, H N g σ = ∑' p, β p * ((√N)⁻¹ ^ (p - 1) *
      ∑ idx, g p idx * ∏ k, ((σ (idx k) : ℤ) : ℝ))) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ g, Real.log (∑ σ, Real.exp (H N g σ))
        ∂(Measure.infinitePi fun p : ℕ => Measure.pi fun _ : Fin p → Fin N => gaussianReal 0 1))
      atTop (𝓝 (parisiInfimum (fun x => ∑' p : ℕ, p * β p ^ 2 * x ^ (p - 1))
        fun x => x * (∑' p : ℕ, p * β p ^ 2 * x ^ (p - 1)) - ∑' p, β p ^ 2 * x ^ p)) := by
  have h := fun (N : ℕ) (hN : 0 < N) =>
    mixedPSpin_hasGaussianLaw_and_covariance hN hβ0 hβ (hH N) rfl
  exact tendsto_inv_mul_integral_log_sum_exp_parisiInfimum_of_tsum (fun p => sq_nonneg (β p))
    (by simp [hβ0]) hβ2 (fun N hN => (h N hN).1) (fun N hN => (h N hN).2.1)
    fun N hN => (h N hN).2.2

end SpinGlasses

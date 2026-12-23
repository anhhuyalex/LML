/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExponentialRate
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.Probability.StdGaussianNormTail
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintUpperBound

public import LeanMachineLearning.SpinGlasses.Talagrand.Gardner.SphereFormula
public import LeanMachineLearning.SpinGlasses.Talagrand.Gardner.SphereVolume

/-!
# The upper bound of the Gardner formula on the sphere

Let `g 1, …, g M` be independent standard Gaussian vectors in `ℝ^N`, let `τ ≥ 0`, and let `V` be
the Gardner volume, the uniform measure of the unit vectors `u` with `⟪g k, u⟫ ≥ τ k` for all `k`,
where `τ k ≥ τ`. If `M / N` stays below the critical density, then
`V < exp (N (gardnerFormula (M / N) τ + ε))` outside an event of exponentially small probability.
If `M / N` is at least the critical density, then `V < exp (-a N)` for every `a`, again outside an
event of exponentially small probability.

The statements do not contain the logarithm of `V`, because `V` can be zero with positive
probability.

## Implementation notes

The passage from the Gaussian confinement to the sphere uses only that the direction of a standard
Gaussian vector is independent of its norm: for `τ ≥ 0` the constraints get easier when the radius
grows, and the confinement is chosen so that its critical squared radius is one.

## Main results

* `SpinGlasses.gardnerVolume_mul_exp_le_stdGaussian`: comparison with the Gaussian confinement.
* `SpinGlasses.exists_measureReal_exp_le_gardnerVolume_le`: below the critical density.
* `SpinGlasses.exists_measureReal_exp_neg_le_gardnerVolume_le`: from the critical density on.

## References

* M. Shcherbina, B. Tirozzi, *Rigorous solution of the Gardner problem*, Comm. Math. Phys. 234
  (2003), 383-422, Theorem 3.
* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Springer, 2011, Theorem 8.4.1,
  (8.76) and (8.78).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Real RealInnerProductSpace

namespace SpinGlasses

/-- Notation for Euclidean space. -/
local notation "ℝ^" n => EuclideanSpace ℝ (Fin n)

/-- **Comparison of the Gardner volume with the Gaussian confinement.** For thresholds
`τ k ≥ 0` and `2 κ ≥ 1`, the Gardner volume is at most the probability that a standard Gaussian
vector satisfies the constraints with thresholds `√(2 κ N) τ k`, up to the factor
`exp (N (κ - 1 / 2 - log (2 κ) / 2 + 3 κ η))`. -/
theorem gardnerVolume_mul_exp_le_stdGaussian {ι : Type*} [Countable ι] {N : ℕ} {κ η : ℝ}
    (hκ : 1 / 2 ≤ κ) (hη : 0 < η) (hη1 : η ≤ 1) (hN : 120 ≤ (η / (1 + η)) ^ 4 * (N : ℝ) ^ 2)
    {τ : ι → ℝ} (hτ : 0 ≤ τ) (g : ι → ℝ^N) :
    gardnerVolume τ g *
        (1 / 2 * Real.exp (-(N * (κ - 1 / 2 - Real.log (2 * κ) / 2 + 3 * κ * η)))) ≤
      (stdGaussian (ℝ^N)).real {x | ∀ k, Real.sqrt (2 * κ * N) * τ k ≤ ⟪g k, x⟫} := by
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · norm_num at hN
    · exact h
  have : Nonempty (Fin N) := ⟨⟨0, hN0⟩⟩
  have hN0' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have hr : 0 < Real.sqrt (2 * κ * N) := Real.sqrt_pos.2 (by positivity)
  have htail := half_mul_exp_neg_le_measureReal_norm_sq (E := ℝ^N) (s := 2 * κ)
    (by linarith only [hκ]) hη (by simpa using hN)
  rw [finrank_euclideanSpace_fin] at htail
  have hexp : -(N * (κ - 1 / 2 - Real.log (2 * κ) / 2 + 3 * κ * η)) ≤
      -(N * ((2 * κ * (1 + η) - 1) * (1 + η) - Real.log (2 * κ * (1 + η))) / 2) := by
    have h1 : 0 ≤ Real.log (1 + η) := Real.log_nonneg (by linarith only [hη])
    have h2 : κ * η * η ≤ κ * η * 1 := mul_le_mul_of_nonneg_left hη1 (by positivity)
    rw [Real.log_mul (x := 2 * κ) (by positivity) (by positivity), neg_le_neg_iff, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hN0'.le
    linarith only [h1, h2, hη]
  have hset : {x : ℝ^N | 2 * κ * N ≤ ‖x‖ ^ 2} = {x | ‖x‖ ∈ Ici (Real.sqrt (2 * κ * N))} := by
    ext x
    exact (Real.sqrt_le_left (norm_nonneg x)).symm
  have hshell := gardnerVolume_div_mul_le (τ := fun k => Real.sqrt (2 * κ * N) * τ k)
    (fun k => mul_nonneg hr.le (hτ k)) g hr measurableSet_Ici Subset.rfl
  simp only [mul_div_cancel_left₀ _ hr.ne'] at hshell
  rw [hset] at htail
  refine (mul_le_mul_of_nonneg_left (le_trans ?_ htail) (gardnerVolume_nonneg τ g)).trans
    (hshell.trans (measureReal_mono fun x hx => hx.1))
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) (by norm_num)

/-- The partition function of the hard constraints without external field is a Gaussian
probability. -/
theorem setIntegral_hardConstraint_eq_stdGaussian {N M : ℕ} (hN : 0 < N) {κ : ℝ} (hκ : 0 < κ)
    (τ : Fin M → ℝ) (d : (Fin M → Fin N → ℝ) × (Fin N → ℝ)) :
    ∫ σ in {σ : ℝ^N | ∀ k, τ k ≤ (Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ i},
        Real.exp (0 * ∑ i, d.2 i * σ i)
        ∂((stdGaussian (ℝ^N)).map fun x => (Real.sqrt (2 * κ))⁻¹ • x) =
      (stdGaussian (ℝ^N)).real
        {x | ∀ k, Real.sqrt (2 * κ * N) * τ k ≤ ⟪WithLp.toLp 2 (d.1 k), x⟫} := by
  have hm : MeasurableSet {σ : ℝ^N | ∀ k, τ k ≤ (Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ i} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_le measurable_const (by fun_prop)
  have h1 : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 hN)
  have h2 : 0 < Real.sqrt (2 * κ) := Real.sqrt_pos.2 (by positivity)
  simp only [zero_mul, Real.exp_zero, setIntegral_const, smul_eq_mul, mul_one]
  rw [map_measureReal_apply (by fun_prop) hm]
  congr 1
  ext x
  refine forall_congr' fun k => ?_
  have h3 : ∑ i, d.1 k i * ((Real.sqrt (2 * κ))⁻¹ • x) i =
      (Real.sqrt (2 * κ))⁻¹ * ⟪WithLp.toLp 2 (d.1 k), x⟫ := by
    simp only [PiLp.inner_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [h3, Real.sqrt_mul (x := 2 * κ) (by positivity), ← mul_assoc, ← mul_inv, ← div_eq_inv_mul,
    le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith only [h]

/-- Independent standard Gaussian vectors, as the image of the disorder of the
Shcherbina-Tirozzi model. -/
theorem measurePreserving_toLp_fst (N M : ℕ) :
    MeasurePreserving
      (fun (d : (Fin M → Fin N → ℝ) × (Fin N → ℝ)) (k : Fin M) => WithLp.toLp 2 (d.1 k))
      ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin N => gaussianReal 0 1))
      (Measure.pi fun _ : Fin M => stdGaussian (ℝ^N)) :=
  (measurePreserving_pi (fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1)
    (fun _ => stdGaussian (ℝ^N)) (f := fun _ => WithLp.toLp 2)
    fun _ => ⟨by fun_prop, map_pi_eq_stdGaussian⟩).comp measurePreserving_fst

/-- **The Gardner volume is large only if the partition function with Gaussian confinement is
large.** This is the comparison on the exponential scale, at one disorder. -/
private theorem exp_le_setIntegral_of_exp_le_gardnerVolume {N M : ℕ} (hN : 0 < N)
    {κ η ε F : ℝ} (hκ : 1 / 2 ≤ κ) (hη : 0 < η) (hη1 : η ≤ 1) (hκη : 12 * κ * η ≤ ε)
    (hN1 : 120 ≤ (η / (1 + η)) ^ 4 * (N : ℝ) ^ 2) (hN2 : 4 ≤ ε * N)
    {τ : Fin M → ℝ} (hτ : 0 ≤ τ) (d : (Fin M → Fin N → ℝ) × (Fin N → ℝ))
    (h : Real.exp (N * (F + κ + ε)) ≤ gardnerVolume τ fun k => WithLp.toLp 2 (d.1 k)) :
    Real.exp (N * (F + (1 + Real.log (2 * κ)) / 2 + ε / 2)) ≤
      ∫ σ in {σ : ℝ^N | ∀ k, τ k ≤ (Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ i},
        Real.exp (0 * ∑ i, d.2 i * σ i)
        ∂((stdGaussian (ℝ^N)).map fun x => (Real.sqrt (2 * κ))⁻¹ • x) := by
  rw [setIntegral_hardConstraint_eq_stdGaussian hN (by linarith only [hκ])]
  refine le_trans ?_ (gardnerVolume_mul_exp_le_stdGaussian hκ hη hη1 hN1 hτ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity))
  have h2 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos (by linarith only [Real.add_one_le_exp (1 : ℝ)])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2
    (Real.exp_pos _).le) (Real.exp_pos _).le)
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h3 : (N : ℝ) * (12 * κ * η) ≤ N * ε := mul_le_mul_of_nonneg_left hκη N.cast_nonneg
  linarith only [h3, hN2]

/-- **The upper bound of the Gardner formula on the sphere** (Shcherbina and Tirozzi, Theorem 3;
the upper half of Talagrand, (8.76)). Let `0 ≤ τ`, let `α₀` be less than the critical density, and
let `ε > 0`. If `M ≤ α₀ N` and all thresholds are at least `τ`, then the probability that the
Gardner volume of `M` independent standard Gaussian vectors in `ℝ^N` is at least
`exp (N (gardnerFormula (M / N) τ + ε))` is at most `K exp (-N / K)`, where `K` depends only on
`τ, α₀, ε`. -/
theorem exists_measureReal_exp_le_gardnerVolume_le {τ α₀ ε : ℝ} (hτ : 0 ≤ τ)
    (hα₀ : α₀ < gardnerCriticalDensity τ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ N M : ℕ, (M : ℝ) ≤ α₀ * N → ∀ τ' : Fin M → ℝ, (∀ k, τ ≤ τ' k) →
      (Measure.pi fun _ : Fin M => stdGaussian (ℝ^N)).real
          {g | Real.exp (N * (gardnerFormula (M / N) τ + ε)) ≤ gardnerVolume τ' g} ≤
        K * Real.exp (-N / K) := by
  obtain ⟨κ₁, hcrit⟩ := exists_confinement_critical_of_lt_gardnerCriticalDensity hτ one_pos
    (by simpa using hα₀)
  obtain ⟨K₂, hK₂, hG⟩ := exists_measureReal_exp_le_shcherbinaTirozzi_hardPartition_le
    (κ₀ := 1 / 2) (κ₁ := κ₁) (h₀ := 0) one_half_pos
    (hα₀.trans_le (gardnerCriticalDensity_le_two hτ)) hτ (half_pos hε)
  set η : ℝ := min 1 (ε / (12 * max κ₁ 1)) with hηdef
  have hm1 : (0 : ℝ) < max κ₁ 1 := lt_max_of_lt_right one_pos
  have hη : 0 < η := lt_min one_pos (by positivity)
  set b : ℝ := (η / (1 + η)) ^ 2 with hb
  have hb0 : 0 < b := by positivity
  refine ⟨max K₂ (max (Real.exp 1) (max (4 / ε) (11 / b))), by positivity,
    fun N M hM τ' hτ' => ?_⟩
  set K : ℝ := max K₂ (max (Real.exp 1) (max (4 / ε) (11 / b))) with hK
  rcases le_or_gt (N : ℝ) K with hNK | hNK
  · exact measureReal_le_one.trans (Real.one_le_mul_exp_neg_div
      ((le_max_left _ _).trans (le_max_right _ _)) hNK)
  have hN0' : (0 : ℝ) < N := (hK₂.trans_le (le_max_left _ _)).trans hNK
  have hN0 : 0 < N := Nat.cast_pos.1 hN0'
  have hN2 : 4 ≤ ε * N := by
    rw [← div_le_iff₀' hε]
    exact ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hNK.le
  have hN1 : 120 ≤ (η / (1 + η)) ^ 4 * (N : ℝ) ^ 2 := by
    have h1 : 11 ≤ b * N := by
      rw [← div_le_iff₀' hb0]
      exact ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hNK.le
    have h2 := pow_le_pow_left₀ (by norm_num) h1 2
    calc (120 : ℝ) ≤ 11 ^ 2 := by norm_num
      _ ≤ (b * N) ^ 2 := h2
      _ = _ := by rw [hb]; ring
  obtain ⟨κ, q, hκ, hκ', hq, hq1, hcq, hcρ⟩ := hcrit (M / N) (by positivity)
    ((div_le_iff₀ hN0').2 hM)
  rw [mul_one] at hκ
  have hκη : 12 * κ * η ≤ ε := by
    have h1 : η * (12 * max κ₁ 1) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left (hκ'.trans (le_max_left κ₁ 1)) hη.le
    linarith only [h1, h2]
  have hmain := hG N M κ 0 q 1 hκ hκ' (by simp) hM hq hq1 hcq hcρ τ' hτ' _ rfl
  rw [← (measurePreserving_toLp_fst N M).measureReal_preimage
    (measurableSet_le measurable_const (measurable_gardnerVolume τ')).nullMeasurableSet]
  refine ((measureReal_mono fun d hd => ?_).trans hmain).trans
    (Real.mul_exp_neg_div_le_mul_exp_neg_div hK₂ (le_max_left _ _) hN0'.le)
  refine exp_le_setIntegral_of_exp_le_gardnerVolume hN0 hκ hη (min_le_left _ _) hκη hN1 hN2
    (fun k => hτ.trans (hτ' k)) d ?_
  rw [← gardnerFormula_eq_of_critical (by positivity) hτ hq hq1 hcq]
  exact hd

/-- **From the critical density on, the Gardner volume is smaller than every exponential**
(Talagrand, (8.78)). Let `0 ≤ τ` and let `a` be a real number. If `M ≥ α(τ) N`, where `α(τ)` is the
critical density, and all thresholds are at least `τ`, then the probability that the Gardner volume
of `M` independent standard Gaussian vectors in `ℝ^N` is at least `exp (-a N)` is at most
`K exp (-N / K)`, where `K` depends only on `τ` and `a`. -/
theorem exists_measureReal_exp_neg_le_gardnerVolume_le {τ : ℝ} (hτ : 0 ≤ τ) (a : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ N M : ℕ, gardnerCriticalDensity τ * N ≤ M →
      ∀ τ' : Fin M → ℝ, (∀ k, τ ≤ τ' k) →
      (Measure.pi fun _ : Fin M => stdGaussian (ℝ^N)).real
          {g | Real.exp (-a * N) ≤ gardnerVolume τ' g} ≤
        K * Real.exp (-N / K) := by
  obtain ⟨α₁, ⟨hα₁, hα₁c⟩, hle⟩ := exists_gardnerFormula_le_neg hτ (a + 1)
  set c := gardnerCriticalDensity τ with hc
  obtain ⟨K₁, hK₁, hK⟩ := exists_measureReal_exp_le_gardnerVolume_le (α₀ := (α₁ + c) / 2) hτ
    (by linarith only [hα₁c]) one_pos
  have hgap : 0 < c - α₁ := sub_pos.2 hα₁c
  refine ⟨max K₁ (max (Real.exp 1) (2 / (c - α₁))), by positivity, fun N M hM τ' hτ' => ?_⟩
  rcases le_or_gt (N : ℝ) (max K₁ (max (Real.exp 1) (2 / (c - α₁)))) with hNK | hNK
  · exact measureReal_le_one.trans (Real.one_le_mul_exp_neg_div
      ((le_max_left _ _).trans (le_max_right _ _)) hNK)
  have hN0 : (0 : ℝ) < N := (hK₁.trans_le (le_max_left _ _)).trans hNK
  have hN : 2 ≤ (c - α₁) * N := (div_le_iff₀' hgap).1
    (((le_max_right _ _).trans (le_max_right _ _)).trans hNK.le)
  -- keep only the first `⌈α₁ N⌉` constraints
  set m : ℕ := ⌈α₁ * N⌉₊ with hm
  have hm1 : α₁ * N ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) < α₁ * N + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmM : m ≤ M := by exact_mod_cast (by linarith only [hm2, hN, hM] : (m : ℝ) ≤ M)
  have hmα : (m : ℝ) ≤ (α₁ + c) / 2 * N := by linarith only [hm2, hN]
  have hform : gardnerFormula (m / N) τ ≤ -(a + 1) := by
    have h1 : α₁ ≤ m / N := (le_div_iff₀ hN0).2 hm1
    have h2 : (m : ℝ) / N < c :=
      ((div_le_iff₀ hN0).2 hmα).trans_lt (by linarith only [hα₁c])
    exact (gardnerFormula_antitoneOn hτ ⟨hα₁, hα₁c⟩ ⟨hα₁.trans h1, h2⟩ h1).trans hle
  have hmain := hK N m hmα (τ' ∘ Fin.castLE hmM) fun k => hτ' _
  rw [← (measurePreserving_pi_comp_injective (stdGaussian (ℝ^N))
    (Fin.castLE_injective hmM)).measureReal_preimage
    (measurableSet_le measurable_const (measurable_gardnerVolume _)).nullMeasurableSet] at hmain
  refine ((measureReal_mono fun g hg => ?_).trans hmain).trans
    (Real.mul_exp_neg_div_le_mul_exp_neg_div hK₁ (le_max_left _ _) hN0.le)
  refine le_trans (Real.exp_le_exp.2 ?_) (le_trans hg (gardnerVolume_le_comp τ' g _))
  have h1 := mul_le_mul_of_nonneg_left hform hN0.le
  linarith only [h1]

end SpinGlasses

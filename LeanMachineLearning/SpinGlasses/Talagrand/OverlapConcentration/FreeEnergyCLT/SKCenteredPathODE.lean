/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapConcentration.FreeEnergyCLT.SKCenteredPathMoments
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapConcentration.SKPathOverlapMoments
import LeanMachineLearning.ForMathlib.Probability.Moments.SecondMoment
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqSub
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapConcentration.FreeEnergyCLT.SKFreeEnergyMoments
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.InterpolationReplica
import LeanMachineLearning.SpinGlasses.Basic

/-!
# The differential equation of the centered moments (Talagrand, Eq. (1.120))

Along the smart path put `V_s = A_s - SK(s)` and `ψ_m(s) = 𝔼 V_s^m`.  Combining the derivative
with a moving center (`SpinGlasses.exists_sk_smart_path_profile_centered`) with the a priori
moments of `V_s` (Lemma 1.4.12 with Theorem 1.4.10) and the fourth overlap moment (Eq. (1.103)),
the derivative splits as `ψ_m' = sin s cos s ((m (m - 1) / 2) N⁻¹ β² q² ψ_{m-2} + D_m)` with
`|D_m| ≤ K_m N^{-(m+1)/2}`, which is the claim `II = O(m + 1)` of the book.

## Main declarations

* `ProbabilityTheory.abs_integral_pow_mul_le`: Cauchy-Schwarz for `∫ V^p Q` from moment bounds.
* `SpinGlasses.exists_sk_centered_path_ode`: the differential equation with remainder.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, proof of Theorem 1.4.11.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- The squared overlap deviation `(R_{1,2} - q)²` of two replicas is at most `4`, so its mean
under any probability measure on pairs of configurations is at most `4` in modulus. -/
theorem abs_integral_overlap_sq_le_four {N : ℕ} (q : ℝ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (ν : Measure (Fin 2 → (Fin N → ℤˣ))) [IsProbabilityMeasure ν] :
    |∫ σ : Fin 2 → (Fin N → ℤˣ),
      (((N : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ 2
      ∂ν| ≤ 4 := by
  have hf0 : ∀ σ : Fin 2 → (Fin N → ℤˣ), |(((N : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ
      fun i => ((σ 1 i : ℤ) : ℝ))) - q)| ≤ 2 := fun σ =>
    abs_inv_mul_units_dotProduct_sub_le_two (by simp) (abs_le.2 ⟨by linarith [hq.1], hq.2⟩) _ _
  have key : ∀ R : (Fin 2 → (Fin N → ℤˣ)) → ℝ, (∀ σ, |R σ| ≤ 2) → |∫ σ, R σ ^ 2 ∂ν| ≤ 4 :=
    fun R hR => by
      simpa using norm_integral_le_of_ae_norm_le (μ := ν) (C := 4)
        (f := fun σ => R σ ^ 2) (ae_of_all _ fun σ => by
          rw [Real.norm_eq_abs, abs_pow]
          nlinarith [hR σ, abs_nonneg (R σ)])
  exact key _ hf0

/-- The Gibbs average `⟨(R_{1,2} - q)²⟩_s` along the smart path is a measurable function of the
disorder, for any family of energies `E a` that are measurable in the disorder. -/
theorem aemeasurable_gibbs_overlap_sq {N : ℕ} (q : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : (Fin N → ℤˣ) → Ω → ℝ} (hE : ∀ a, Measurable (E a)) :
    AEMeasurable (fun ω => ∫ σ : Fin 2 → (Fin N → ℤˣ),
      (((N : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ 2
      ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun b => E b ω)) P :=
  aemeasurable_integral_pi_count_tilted (R := Fin 2) (g := fun ω a => E a ω)
    (fun a => (hE a).aemeasurable) fun _ => aemeasurable_const

/-- Jensen for the squared overlap deviation, averaged over arbitrary finite disorder.
No system-size or fixed-point range assumption is needed for this finite-state inequality. -/
theorem integral_gibbs_overlap_sq_sq_le {N : ℕ} (q : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {E : (Fin N → ℤˣ) → Ω → ℝ}
    (hE : ∀ a, AEMeasurable (E a) P) :
    ∫ ω, (∫ σ : Fin 2 → (Fin N → ℤˣ),
      (((N : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ 2
      ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun b => E b ω)) ^ 2 ∂P ≤
    ∫ ω, ∫ σ : Fin 2 → (Fin N → ℤˣ),
      (((N : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ (2 * 2)
      ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun b => E b ω) ∂P := by
  convert integral_sq_integral_pi_count_tilted_le (R := Fin 2) hE
    (fun σ : Fin 2 → (Fin N → ℤˣ) =>
      (((N : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ 2) using 1
  congr 1
  funext ω
  congr 1
  funext σ
  ring

/-- **Bookkeeping of the three remainder terms** (Talagrand, `II = O(k + 1)`): with `0 < ε ≤ 1`,
`|T₁| ≤ c₁ ε^{m+1}` and, for `m ≥ 2`, `|T₂| ≤ c₂ ε^m` and `|T₃| ≤ c₃ ε^{m-2}`, the combination
`b (m T₁ - ε² m (m-1) T₂ + ε⁴ m (m-1) T₃)` has modulus at most
`|b| (m c₁ + m (m-1) c₂ + m (m-1) c₃) ε^{m+1}`. -/
theorem abs_remainder_combination_le {ε b T₁ T₂ T₃ c₁ c₂ c₃ : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (h₁ : |T₁| ≤ c₁ * ε ^ (m + 1)) (h₂ : 2 ≤ m → |T₂| ≤ c₂ * ε ^ m)
    (h₃ : 2 ≤ m → |T₃| ≤ c₃ * ε ^ (m - 2)) :
    |b * ((m : ℝ) * T₁ - ε ^ 2 * ((m : ℝ) * ((m : ℝ) - 1)) * T₂ +
        ε ^ 4 * ((m : ℝ) * ((m : ℝ) - 1)) * T₃)| ≤
      |b| * ((m : ℝ) * c₁ + (m : ℝ) * ((m : ℝ) - 1) * c₂ + (m : ℝ) * ((m : ℝ) - 1) * c₃) *
        ε ^ (m + 1) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rcases Nat.lt_or_ge m 2 with hlt | hge
  · obtain rfl : m = 1 := by omega
    simp only [Nat.cast_one, sub_self, mul_zero, zero_mul, sub_zero, add_zero, one_mul] at h₁ ⊢
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left h₁ (abs_nonneg b)
  · have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hge
      linarith
    have hP : ε ^ (m + 2) ≤ ε ^ (m + 1) := pow_le_pow_of_le_one hε.le hε1 (by omega)
    have e2 : ε ^ 2 * ε ^ m = ε ^ (m + 2) := by rw [← pow_add]; ring_nf
    have e4 : ε ^ 4 * ε ^ (m - 2) = ε ^ (m + 2) := by rw [← pow_add]; congr 1; omega
    have t2 : ε ^ 2 * ((m : ℝ) * ((m : ℝ) - 1)) * |T₂| ≤
        (m : ℝ) * ((m : ℝ) - 1) * c₂ * ε ^ (m + 1) := by
      calc _ ≤ ε ^ 2 * ((m : ℝ) * ((m : ℝ) - 1)) * (c₂ * ε ^ m) :=
            mul_le_mul_of_nonneg_left (h₂ hge) (by positivity)
        _ = (m : ℝ) * ((m : ℝ) - 1) * c₂ * ε ^ (m + 2) := by rw [← e2]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hP (by positivity)
    have t3 : ε ^ 4 * ((m : ℝ) * ((m : ℝ) - 1)) * |T₃| ≤
        (m : ℝ) * ((m : ℝ) - 1) * c₃ * ε ^ (m + 1) := by
      calc _ ≤ ε ^ 4 * ((m : ℝ) * ((m : ℝ) - 1)) * (c₃ * ε ^ (m - 2)) :=
            mul_le_mul_of_nonneg_left (h₃ hge) (by positivity)
        _ = (m : ℝ) * ((m : ℝ) - 1) * c₃ * ε ^ (m + 2) := by rw [← e4]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hP (by positivity)
    have t1 : (m : ℝ) * |T₁| ≤ (m : ℝ) * c₁ * ε ^ (m + 1) := by
      calc _ ≤ (m : ℝ) * (c₁ * ε ^ (m + 1)) := mul_le_mul_of_nonneg_left h₁ hm0.le
        _ = _ := by ring
    rw [abs_mul]
    have hsum : |(m : ℝ) * T₁ - ε ^ 2 * ((m : ℝ) * ((m : ℝ) - 1)) * T₂ +
        ε ^ 4 * ((m : ℝ) * ((m : ℝ) - 1)) * T₃| ≤ (m : ℝ) * c₁ * ε ^ (m + 1) +
        (m : ℝ) * ((m : ℝ) - 1) * c₂ * ε ^ (m + 1) +
        (m : ℝ) * ((m : ℝ) - 1) * c₃ * ε ^ (m + 1) := by
      refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
      · rwa [abs_mul, abs_of_pos hm0]
      · rwa [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ε ^ 2),
          abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) * ((m : ℝ) - 1))]
      · rwa [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ε ^ 4),
          abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) * ((m : ℝ) - 1))]
    calc |b| * _ ≤ |b| * ((m : ℝ) * c₁ * ε ^ (m + 1) +
        (m : ℝ) * ((m : ℝ) - 1) * c₂ * ε ^ (m + 1) + (m : ℝ) * ((m : ℝ) - 1) * c₃ * ε ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left hsum (abs_nonneg b)
      _ = _ := by ring

/-- **The derivative of a centered moment, sorted by the powers of `V`** (Talagrand, proof of
Eq. (1.120)).  The terms `(1 - q)² 𝔼 V^{m-1}` of the derivative with a moving center cancel, and
three integrals remain: `𝔼 V^{m-1} Q`, `𝔼 V^{m-2} Q` and `𝔼 V^{m-2}`. -/
theorem integral_centered_moment_derivative_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V Q : Ω → ℝ} (hV : ∀ j : ℕ, Integrable (fun ω => V ω ^ j) P)
    (hQV : ∀ j : ℕ, Integrable (fun ω => V ω ^ j * Q ω) P) (q n : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∫ ω, (((m : ℝ) * V ω ^ (m - 1)) * (Q ω - (1 - q) ^ 2) -
        n * ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * V ω ^ (m - 1 - 1)) * (Q ω - q ^ 2 - n)) ∂P +
      (m : ℝ) * (1 - q) ^ 2 * ∫ ω, V ω ^ (m - 1) ∂P =
    (m : ℝ) * ∫ ω, V ω ^ (m - 1) * Q ω ∂P -
      n * ((m : ℝ) * ((m : ℝ) - 1)) * ∫ ω, V ω ^ (m - 2) * Q ω ∂P +
      n * ((m : ℝ) * ((m : ℝ) - 1)) * (q ^ 2 + n) * ∫ ω, V ω ^ (m - 2) ∂P := by
  have i1 := (hQV (m - 1)).const_mul (m : ℝ)
  have i2 := (hV (m - 1)).const_mul ((m : ℝ) * (1 - q) ^ 2)
  have i3 := (hQV (m - 2)).const_mul (n * ((m : ℝ) * ((m : ℝ) - 1)))
  have i4 := (hV (m - 2)).const_mul (n * ((m : ℝ) * ((m : ℝ) - 1)) * (q ^ 2 + n))
  have e (ω : Ω) : ((m : ℝ) * V ω ^ (m - 1)) * (Q ω - (1 - q) ^ 2) -
      n * ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * V ω ^ (m - 1 - 1)) * (Q ω - q ^ 2 - n) =
      (m : ℝ) * (V ω ^ (m - 1) * Q ω) - (m : ℝ) * (1 - q) ^ 2 * V ω ^ (m - 1) -
        n * ((m : ℝ) * ((m : ℝ) - 1)) * (V ω ^ (m - 2) * Q ω) +
        n * ((m : ℝ) * ((m : ℝ) - 1)) * (q ^ 2 + n) * V ω ^ (m - 2) := by
    rw [Nat.cast_sub hm, Nat.cast_one, show m - 1 - 1 = m - 2 by omega]
    ring
  simp_rw [e]
  have i12 : Integrable (fun ω => (m : ℝ) * (V ω ^ (m - 1) * Q ω) -
      (m : ℝ) * (1 - q) ^ 2 * V ω ^ (m - 1)) P := i1.sub i2
  have i123 : Integrable (fun ω => (m : ℝ) * (V ω ^ (m - 1) * Q ω) -
      (m : ℝ) * (1 - q) ^ 2 * V ω ^ (m - 1) -
        n * ((m : ℝ) * ((m : ℝ) - 1)) * (V ω ^ (m - 2) * Q ω)) P := i12.sub i3
  rw [integral_add i123 i4, integral_sub i12 i3, integral_sub i1 i2]
  simp only [integral_const_mul]
  ring

/-- **The remainder of the differential equation is of order `m + 1`** (Talagrand,
`II = O(k + 1)`).  If `𝔼 |V|^j ≤ K_j ε^j` for all `j` and `𝔼 Q² ≤ C ε⁴`, then the remainder is
bounded by the Cauchy-Schwarz inequality and `abs_remainder_combination_le`. -/
theorem abs_centered_moment_remainder_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V Q : Ω → ℝ} (hVm : AEStronglyMeasurable V P) (hQ : MemLp Q 2 P)
    (hV : ∀ j : ℕ, Integrable (fun ω => V ω ^ j) P) {ε C : ℝ} {K : ℕ → ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hK : ∀ j, 0 ≤ K j) (hC : 0 ≤ C)
    (hVb : ∀ j, ∫ ω, |V ω| ^ j ∂P ≤ K j * ε ^ j) (hQ2 : ∫ ω, Q ω ^ 2 ∂P ≤ C * ε ^ 4) (b : ℝ)
    {m : ℕ} (hm : 1 ≤ m) :
    |b * ((m : ℝ) * ∫ ω, V ω ^ (m - 1) * Q ω ∂P -
        ε ^ 2 * ((m : ℝ) * ((m : ℝ) - 1)) * ∫ ω, V ω ^ (m - 2) * Q ω ∂P +
        ε ^ 4 * ((m : ℝ) * ((m : ℝ) - 1)) * ∫ ω, V ω ^ (m - 2) ∂P)| ≤
      |b| * ((m : ℝ) * √(K (2 * (m - 1)) * C) + (m : ℝ) * ((m : ℝ) - 1) *
        √(K (2 * (m - 2)) * C) + (m : ℝ) * ((m : ℝ) - 1) * K (m - 2)) * ε ^ (m + 1) := by
  have hT (p : ℕ) : |∫ ω, V ω ^ p * Q ω ∂P| ≤ √(K (2 * p) * C) * ε ^ (p + 2) :=
    abs_integral_pow_mul_le hVm hQ hε.le (hK _) hC (hV _)
      (by simpa only [(even_two_mul p).pow_abs] using hVb (2 * p)) hQ2
  refine abs_remainder_combination_le hm hε hε1 (Real.sqrt_nonneg _) (hK _) ?_ (fun hm2 => ?_)
    fun _ => ?_
  · simpa only [show m - 1 + 2 = m + 1 by omega] using hT (m - 1)
  · simpa only [show m - 2 + 2 = m by omega] using hT (m - 2)
  · exact abs_integral_le_integral_abs.trans (by simpa only [abs_pow] using hVb (m - 2))

/-- **A priori bounds along the smart path** (Talagrand, Lemma 1.4.12 with Theorem 1.4.10, and
Eq. (1.103)).  For `β² < 1/4` and the fixed point `q` there are constants `K_j` and `C`, depending
only on `β` and `μ`, such that for all `N > 0` and `s ∈ [0, π/2]` the free energy `A_s` and the
overlap average `Q_s = ⟨(R_{1,2} - q)²⟩_s` satisfy `𝔼 |A_s - SK(s)|^j ≤ K_j N^{-j/2}` and
`𝔼 Q_s² ≤ C N⁻²`. -/
theorem exists_smart_path_moment_bounds (β q : ℝ) (μ : Measure ℝ) [IsGaussian μ]
    (hfix : ∫ p : ℝ × ℝ, Real.tanh (β * √q * p.2 + p.1) ^ 2 ∂(μ.prod (gaussianReal 0 1)) = q)
    (hβ : β ^ 2 < 1 / 4) :
    ∃ (K : ℕ → ℝ) (C : ℝ), (∀ j, 0 ≤ K j) ∧ 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N →
      ∀ {F : (FinPairs N → ℝ) → (Fin N → ℤˣ) → ℝ} {G : (Fin N → ℝ) → (Fin N → ℤˣ) → ℝ}
        {A Q : ℝ → (Fin N → ℝ) × ((FinPairs N → ℝ) × (Fin N → ℝ)) → ℝ},
      (∀ g σ, F g σ = (√N)⁻¹ * β *
        ∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) →
      (∀ z σ, G z σ = β * √q * ∑ i, z i * ((σ i : ℤ) : ℝ)) →
      (∀ t ω, A t ω = (N : ℝ)⁻¹ * Real.log (∑ σ : Fin N → ℤˣ,
        Real.exp (Real.cos t * F ω.2.1 σ + Real.sin t * G ω.2.2 σ +
          ∑ i, ω.1 i * ((σ i : ℤ) : ℝ)))) →
      (∀ t ω, Q t ω = ∫ σ : Fin 2 → (Fin N → ℤˣ),
        (((N : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ 2
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun b =>
          Real.cos t * F ω.2.1 b + Real.sin t * G ω.2.2 b + ∑ i, ω.1 i * ((b i : ℤ) : ℝ))) →
      ∀ s ∈ Set.Icc 0 (Real.pi / 2),
        (∀ j : ℕ, ∫ ω, |A s ω - skPathRS β μ q s| ^ j ∂((Measure.pi fun _ : Fin N => μ).prod
          ((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin N => gaussianReal 0 1))) ≤ K j * ((√N)⁻¹) ^ j) ∧
        ∫ ω, Q s ω ^ 2 ∂((Measure.pi fun _ : Fin N => μ).prod
          ((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin N => gaussianReal 0 1))) ≤ C * ((√N)⁻¹) ^ 4 := by
  have h4 : 0 < 1 / 4 - β ^ 2 := by linarith
  refine ⟨fun j => 2 ^ (j - 1) * (2 * Nat.factorial j * Real.exp (3 / 2 * β ^ 2 + Var[id; μ]) +
      (β ^ 2 / 4 * ((√(1 / 2 - 2 * β ^ 2))⁻¹ / (1 / 4 - β ^ 2))) ^ j),
    (Nat.factorial 2 : ℝ) * (√(1 / 2 - 2 * β ^ 2))⁻¹ / (1 / 4 - β ^ 2) ^ 2,
    fun j => by positivity, by positivity, fun {N} hN {F G A Q} hF hG hA hQ s hs =>
      ⟨fun j => ?_, ?_⟩⟩
  · have h := (integral_pow_abs_smart_path_V_le hN β q μ hfix hβ hs j).2
    have hp : 0 < √N ^ j := pow_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 hN)) j
    simp only [hA, hF, hG]
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hp, mul_comm]
    exact h
  · simp only [hQ, hF, hG]
    refine (integral_gibbs_overlap_sq_sq_le q (E := fun b
      (ω : (Fin N → ℝ) × ((FinPairs N → ℝ) × (Fin N → ℝ))) => Real.cos s * ((√N)⁻¹ * β *
        ∑ p : FinPairs N, ω.2.1 p * ((b p.val.1 : ℤ) : ℝ) * ((b p.val.2 : ℤ) : ℝ)) +
          Real.sin s * (β * √q * ∑ i, ω.2.2 i * ((b i : ℤ) : ℝ)) + ∑ i, ω.1 i * ((b i : ℤ) : ℝ))
      fun a => by fun_prop).trans
      ((sk_path_expected_pow_overlap_le_random_field hN β q hfix hβ 2 hs).trans_eq ?_)
    rw [show ((√N)⁻¹) ^ 4 = ((N : ℝ) ^ 2)⁻¹ by
      rw [inv_pow, show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg N)]]
    field_simp

/-- **The differential equation of the centered moments along the smart path** (Talagrand,
Eq. (1.120)).  Let `β² < 1/4`, `q` a fixed point, `ψ_k(s) = 𝔼 (A_N(s) - SK(s))^k`.  There are
constants `K_m` depending only on `β` and `μ` such that for every `N > 0`: `ψ_0 = 1`; `ψ_k(0)` is
the `k`-th moment about the replica-symmetric value `skPathRS β μ q 0` of the SK free energy with
i.i.d. Gaussian fields `hᵢ ∼ μ`, and `ψ_k(π/2)` that of the average of the i.i.d. centered
variables `log cosh (β √q zᵢ + hᵢ) - 𝔼 log cosh (β √q z + h)`; and for every
`m ≥ 1` and `s`, `ψ_m'(s) = sin s cos s ((m (m-1) / 2) N⁻¹ β² q² ψ_{m-2}(s) + D)` with
`|D| ≤ K_m N^{-(m+1)/2}` for `s ∈ [0, π/2]`. -/
theorem exists_sk_centered_path_ode (β q : ℝ) (μ : Measure ℝ) [IsGaussian μ]
    (hfix : ∫ p : ℝ × ℝ, Real.tanh (β * √q * p.2 + p.1) ^ 2 ∂(μ.prod (gaussianReal 0 1)) = q)
    (hβ : β ^ 2 < 1 / 4) :
    ∃ K : ℕ → ℝ, ∀ {N : ℕ}, 0 < N → ∃ ψ : ℕ → ℝ → ℝ,
      (∀ s, ψ 0 s = 1) ∧
      (∀ k, ψ k 0 = ∫ ω : (Fin N → ℝ) × (FinPairs N → ℝ), ((N : ℝ)⁻¹ * Real.log
          (∑ σ : Fin N → ℤˣ, Real.exp ((√N)⁻¹ * β *
            ∑ p : FinPairs N, ω.2 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) +
              ∑ i, ω.1 i * ((σ i : ℤ) : ℝ))) - skPathRS β μ q 0) ^ k
          ∂((Measure.pi fun _ : Fin N => μ).prod
            (Measure.pi fun _ : FinPairs N => gaussianReal 0 1))) ∧
      (∀ k, ψ k (Real.pi / 2) = ∫ ω : (Fin N → ℝ) × (Fin N → ℝ), ((N : ℝ)⁻¹ * ∑ i,
          (Real.log (Real.cosh (β * √q * ω.2 i + ω.1 i)) -
            ∫ p : ℝ × ℝ, Real.log (Real.cosh (β * √q * p.2 + p.1))
              ∂(μ.prod (gaussianReal 0 1)))) ^ k
          ∂((Measure.pi fun _ : Fin N => μ).prod (Measure.pi fun _ : Fin N => gaussianReal 0 1))) ∧
      ∀ m, 1 ≤ m → ∀ s, ∃ D, HasDerivAt (ψ m) (Real.sin s * Real.cos s *
        ((m : ℝ) * (m - 1) / 2 * ((Real.sqrt N)⁻¹) ^ 2 * (β ^ 2 * q ^ 2) * ψ (m - 2) s + D)) s ∧
        (s ∈ Set.Icc 0 (Real.pi / 2) → |D| ≤ K m * ((Real.sqrt N)⁻¹) ^ (m + 1)) := by
  have hq1 : q ∈ Set.Icc (0 : ℝ) 1 := hfix ▸ integral_tanh_sq_mem_Icc _
  obtain ⟨Kv, C, hKv, hC, hbd⟩ := exists_smart_path_moment_bounds β q μ hfix hβ
  refine ⟨fun m => |β ^ 2 / 2| * ((m : ℝ) * √(Kv (2 * (m - 1)) * C) + (m : ℝ) * ((m : ℝ) - 1) *
    √(Kv (2 * (m - 2)) * C) + (m : ℝ) * ((m : ℝ) - 1) * Kv (m - 2)), fun {N} hN => ?_⟩
  have : Nonempty (Fin N → ℤˣ) := ⟨fun _ => 1⟩
  obtain ⟨F, G, A, Q, hF, hG, hA, hQ, hcen⟩ :=
    exists_sk_smart_path_profile_centered hN β q hq1.1 hq1.2 μ
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  refine ⟨fun m s => ∫ ω, (A s ω - skPathRS β μ q s) ^ m ∂((Measure.pi fun _ : Fin N => μ).prod
    ((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin N => gaussianReal 0 1))), fun s => ?_, fun k => ?_,
    fun k => ((hcen k).2.1).trans (integral_congr_ae (ae_of_all _ fun z => congrArg (· ^ k) ?_)),
    fun m hm s => ?_⟩
  · simp only [pow_zero, integral_const, probReal_univ, one_smul]
  · simpa only [hF] using (hcen k).1
  · rw [skPathRS_pi_div_two]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
  · have hVm := (measurable_smart_path_free_energy β q hF hG hA s).sub_const (skPathRS β μ q s)
    have hV := integrable_smart_path_free_energy_sub_pow hN β q hq1.1 hq1.2 μ hF hG hA s
      (skPathRS β μ q s)
    have hQb : ∀ᵐ ω ∂((Measure.pi fun _ : Fin N => μ).prod
        ((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1))), ‖Q s ω‖ ≤ 4 := ae_of_all _ fun ω => by
      rw [hQ, Real.norm_eq_abs]
      exact abs_integral_overlap_sq_le_four q hq1 _
    have hQm : AEStronglyMeasurable (Q s) ((Measure.pi fun _ : Fin N => μ).prod
        ((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1))) := by
      rw [show Q s = _ from funext (hQ s)]
      simp only [hF, hG]
      exact (aemeasurable_gibbs_overlap_sq q fun a => by fun_prop).aestronglyMeasurable
    have h2 : ((√N)⁻¹) ^ 2 = (N : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hNpos.le]
    refine ⟨_, ((hcen m).2.2 s).congr_deriv ?_, fun hs => abs_centered_moment_remainder_le
      hVm.aestronglyMeasurable (MemLp.of_bound hQm 4 hQb) hV (by positivity)
      (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (Nat.one_le_cast.2 hN))) hKv hC
      (hbd hN hF hG hA hQ s hs).1 (hbd hN hF hG hA hQ s hs).2 (β ^ 2 / 2) hm⟩
    rw [integral_centered_moment_derivative_eq hV (fun j => (hV j).mul_bdd (c := 4) hQm hQb) q _ hm,
      show ((√N)⁻¹) ^ 4 = (((√N)⁻¹) ^ 2) ^ 2 by rw [← pow_mul], h2]
    ring

end SpinGlasses

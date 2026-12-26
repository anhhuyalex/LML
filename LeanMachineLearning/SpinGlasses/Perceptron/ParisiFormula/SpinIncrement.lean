/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.TripleProduct
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.FreeEnergyParameterDerivative
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.CovarianceDependence
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingCavityIdentity
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingSpinRotation
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ProductLogPartition
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternArrayCompactness
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ArctanBounds
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.IntegrableFiniteFunctional
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqrtCauchySchwarz

/-!
# One more spin in the perturbed perceptron

The perceptron with `N + 1` spins, `M` patterns and a perturbation of strength `s'` is compared with
the perceptron with `N` spins, the same number of patterns and a perturbation of strength `s`.
The last spin `z` rotates every pattern field by the angle `arctan (1 / √N)`, in the direction of an
independent Gaussian variable `t a` (`patternField_snoc`). Up to an error that is uniform in the
sizes, the parameters of the perturbation and the constant `c`, the last spin then has the linear
energy `z N^{-1/2} ∑ a, f' (field a) t a + c / 2`. The error is governed by the mean square of
`N⁻¹ ∑ a, (f'' - x f') (field a) - c` for the Gibbs measure of the smaller system, and by the
difference `|s'² - s²| + s² / (N + 1)` between the covariances of the two perturbations.

## Main results

* `SpinGlasses.patternField_snoc`: the last spin rotates the pattern fields.
* `SpinGlasses.abs_integral_energy_snoc_sub_le`: transfer of a functional of the energies.
* `SpinGlasses.exists_forall_spin_rotation_sub_le`: the expansion for one value of the disorder.
* `SpinGlasses.exists_forall_integral_spin_rotation_sub_le`: the mean of the expansion over a
  disorder on any probability space.
* `SpinGlasses.exists_forall_spin_increment_le`: the expansion of the increment of the free energy
  and the comparison of the two-replica averages.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} {f : Θ → ℝ → ℝ}

local notation "energy[" N ", " f ", " τ ", " s ", " y ", " σ ", " z "]" =>
  ∑ a, f (τ a) patternField[N, σ, Prod.fst z a] + perturbation[N, s, y, σ, Prod.snd z]

/-- The configuration with the spins `σ` and one more spin `z` at the end. -/
local notation "snoc[" x "]" => Fin.snoc (α := fun _ => ℤˣ) (Prod.fst x) (Prod.snd x)

/-- **The field after one more spin** is a rotation of the field and of the new Gaussian entry of
the pattern by the angle `arctan (1 / √N)`. -/
theorem patternField_snoc {N : ℕ} (hN : N ≠ 0) (σ : Fin N → ℤˣ) (z : ℤˣ) (x : Fin (N + 1) → ℝ) :
    patternField[N + 1, Fin.snoc (α := fun _ => ℤˣ) σ z, x] =
      Real.cos (Real.arctan (√(N : ℝ))⁻¹) * patternField[N, σ, fun i => x i.castSucc] +
        Real.sin (Real.arctan (√(N : ℝ))⁻¹) * (((z : ℤ) : ℝ) * x (Fin.last N)) := by
  have hN0 : (0 : ℝ) < N := by positivity
  have h1 : √(1 + (√(N : ℝ))⁻¹ ^ 2) = √((N : ℝ) + 1) * (√(N : ℝ))⁻¹ := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), Real.sq_sqrt (by positivity)]
    congr 1; field_simp
  have h2 : √(N : ℝ) ≠ 0 := by positivity
  have h3 : √((N : ℝ) + 1) ≠ 0 := by positivity
  rw [Real.cos_arctan, Real.sin_arctan, h1, Nat.cast_add_one]
  simp only [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  · field_simp

/-- **The covariances of the perturbations of two consecutive systems are close.** -/
theorem exists_forall_abs_integral_perturbation_snoc_sub_le : ∃ L : ℝ, 0 ≤ L ∧
    ∀ (N : ℕ), N ≠ 0 → ∀ (s s' : ℝ), 0 ≤ s → 0 ≤ s' → ∀ y : ℕ → ℝ, (∀ q, |y q| ≤ 2) →
      ∀ a b : (Fin N → ℤˣ) × ℤˣ,
        |∫ ω, perturbation[N + 1, s', y, snoc[a], ω] * perturbation[N + 1, s', y, snoc[b], ω]
            ∂tensorField[N + 1] -
          ∫ ω, perturbation[N, s, y, a.1, ω] * perturbation[N, s, y, b.1, ω] ∂tensorField[N]| ≤
            L * (|s' ^ 2 - s ^ 2| + s ^ 2 / (N + 1)) := by
  obtain ⟨L, hL0, hL⟩ := exists_forall_abs_tsum_perturbation_le
  refine ⟨2 * L, by positivity, fun N hN s s' hs hs' y hy a b => ?_⟩
  rw [(hasGaussianLaw_perturbation N.succ_ne_zero hs' hy fun a : (Fin N → ℤˣ) × ℤˣ =>
      snoc[a]).2.2, (hasGaussianLaw_perturbation hN hs hy Prod.fst).2.2]
  have hx : overlap[N + 1, snoc[a], snoc[b]] ∈ Icc (-1 : ℝ) 1 := overlap_mem_Icc _ _
  have hx' : overlap[N, a.1, b.1] ∈ Icc (-1 : ℝ) 1 := overlap_mem_Icc _ _
  have h1 := (hL y hy).1 _ hx
  have h2 := ((hL y hy).2 _ hx _ hx').trans (mul_le_mul_of_nonneg_left
    (abs_overlap_snoc_sub_le a b) hL0)
  set g : ℝ → ℝ := fun x => ∑' q : ℕ, ((1 / 2) ^ (q + 1) * y q) ^ 2 * x ^ (q + 1)
  set u := overlap[N + 1, snoc[a], snoc[b]]
  set u' := overlap[N, a.1, b.1]
  calc |s' ^ 2 * g u - s ^ 2 * g u'| = |(s' ^ 2 - s ^ 2) * g u + s ^ 2 * (g u - g u')| := by
        congr 1; ring
    _ ≤ |s' ^ 2 - s ^ 2| * L + s ^ 2 * (L * (2 / (N + 1))) := (abs_add_le _ _).trans (by
        rw [abs_mul, abs_mul (s ^ 2), abs_of_nonneg (sq_nonneg s)]; gcongr)
    _ ≤ 2 * L * (|s' ^ 2 - s ^ 2| + s ^ 2 / (N + 1)) := by
        have : 0 ≤ L * |s' ^ 2 - s ^ 2| := by positivity
        linarith [show s ^ 2 * (L * (2 / ((N : ℝ) + 1))) = 2 * L * (s ^ 2 / (N + 1)) by ring]

/-- **A functional of the energies of the system with one more spin.** -/
theorem abs_integral_energy_snoc_sub_le {N M : ℕ} (hN : N ≠ 0)
    (hf : ∀ θ, Measurable (f θ)) (τ : Fin M → Θ) {B : ℝ} (hB : ∀ θ x, |f θ x| ≤ B) {s s' : ℝ}
      (hs : 0 ≤ s) (hs' : 0 ≤ s') {y : ℕ → ℝ}
    (hy : ∀ q, |y q| ≤ 2) {Ψ : ((Fin N → ℤˣ) × ℤˣ → ℝ) → ℝ} (hΨ : Measurable Ψ) {c η : ℝ}
    (hΨc : ∀ h, |Ψ h| ≤ c + ∑ a, |h a|)
    (hη : ∀ h : (Fin N → ℤˣ) × ℤˣ → ℝ,
      |∫ ω, Ψ (fun a => perturbation[N + 1, s', y, snoc[a], ω] + h a) ∂tensorField[N + 1] -
        ∫ ω, Ψ (fun a => perturbation[N, s, y, a.1, ω] + h a) ∂tensorField[N]| ≤ η) :
    |∫ z, Ψ (fun a => energy[N + 1, f, τ, s', y, snoc[a], z])
        ∂(patternLaw[M, N + 1].prod tensorField[N + 1]) -
      ∫ z, ∫ t, Ψ (fun a => energy[N, f, τ, s, y, a.1, z] +
        ∑ b, (f (τ b) (Real.cos (Real.arctan (√(N : ℝ))⁻¹) * patternField[N, a.1, z.1 b] +
          Real.sin (Real.arctan (√(N : ℝ))⁻¹) * (((a.2 : ℤ) : ℝ) * t b)) -
            f (τ b) patternField[N, a.1, z.1 b])) ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1)
        ∂(patternLaw[M, N].prod tensorField[N])| ≤ η := by
  -- the bias of the patterns
  let h : ((Fin M → Fin N → ℝ) × (Fin M → ℝ)) → (Fin N → ℤˣ) × ℤˣ → ℝ := fun p a =>
    ∑ b, f (τ b) (Real.cos (Real.arctan (√(N : ℝ))⁻¹) * patternField[N, a.1, p.1 b] +
      Real.sin (Real.arctan (√(N : ℝ))⁻¹) * (((a.2 : ℤ) : ℝ) * p.2 b))
  have hhm (a) : Measurable fun p => h p a :=
    Finset.measurable_fun_sum _ fun b _ => (hf (τ b)).comp (by fun_prop)
  have hhb (u : Fin M → ℝ) : |∑ b, f (τ b) (u b)| ≤ Fintype.card (Fin M) * B :=
    Finset.abs_sum_le_card_mul_of_abs_le _ fun b => hB _ _
  -- integrability, for any random field in place of the perturbation
  have hint {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] (P : Measure Ω)
      (Q : Measure Ξ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
      {X : (Fin N → ℤˣ) × ℤˣ → Ω → ℝ} (hX : ∀ a, Integrable (X a) P)
      {k : Ξ → (Fin N → ℤˣ) × ℤˣ → ℝ} (hk : ∀ a, Measurable fun p => k p a)
      (hkb : ∀ p a, |k p a| ≤ Fintype.card (Fin M) * B) :
      Integrable (fun p : Ξ × Ω => Ψ fun a => X a p.2 + k p.1 a) (Q.prod P) :=
    integrable_comp_of_norm_le_add_sum_norm hΨ.stronglyMeasurable hΨc fun a =>
      ((hX a).comp_snd Q).add (.of_bound ((hk a).comp measurable_fst).aestronglyMeasurable _
        (ae_of_all _ fun p => hkb p.1 a))
  set γ := Measure.pi fun _ : Fin M => gaussianReal 0 1
  have hI₁ := hint tensorField[N + 1] (patternLaw[M, N].prod γ)
    (fun a => integrable_perturbation N.succ_ne_zero hs' hy snoc[a]) hhm fun _ _ => hhb _
  have hI₀ := hint tensorField[N] (patternLaw[M, N].prod γ)
    (fun a => integrable_perturbation hN hs hy a.1) hhm fun _ _ => hhb _
  -- the system with one more spin
  have e₁ : ∫ z, Ψ (fun a => energy[N + 1, f, τ, s', y, snoc[a], z])
        ∂(patternLaw[M, N + 1].prod tensorField[N + 1]) =
      ∫ p, ∫ ω, Ψ (fun a => perturbation[N + 1, s', y, snoc[a], ω] + h p a) ∂tensorField[N + 1]
        ∂(patternLaw[M, N].prod γ) := by
    rw [← integral_pi_pi_finSuccProd (fun _ : Fin M => gaussianReal 0 1) N fun p =>
      ∫ ω, Ψ (fun a => perturbation[N + 1, s', y, snoc[a], ω] + h p a) ∂tensorField[N + 1]]
    have hI := hint tensorField[N + 1] patternLaw[M, N + 1]
      (fun a => integrable_perturbation N.succ_ne_zero hs' hy snoc[a])
      (k := fun x a => ∑ b, f (τ b) patternField[N + 1, snoc[a], x b])
      (fun a => Finset.measurable_fun_sum _ fun b _ => (hf (τ b)).comp (by fun_prop))
      fun _ _ => hhb _
    simp only [add_comm (∑ b, f (τ b) _)]
    rw [integral_prod _ hI]
    simp only [patternField_snoc hN, h]
  -- the system with `N` spins
  have hassoc (A S T : ℝ) : S + A + (T - S) = A + T := by ring
  have e₀ := hI₀.integral_prod_prod_right_comm.symm.trans (integral_prod _ hI₀)
  simp only [Finset.sum_sub_distrib, hassoc]
  rw [e₁]
  refine le_of_eq_of_le (congrArg (fun x => |_ - x|) e₀) ?_
  refine (norm_integral_sub_integral_le_of_norm_sub_le hI₁.integral_prod_left hI₀.integral_prod_left
    (integrable_const η) (ae_of_all _ fun p => hη (h p))).trans_eq (by simp)

/-- The error of the expansion of the system with one more spin, for `M ≤ r N` patterns. -/
theorem rotation_error_le {D r : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ θ x, |deriv (deriv (f θ)) x - x * deriv (f θ) x| ≤ D) {N M : ℕ} (hN : N ≠ 0)
    (hM : (M : ℝ) / N ≤ r) (τ : Fin M → Θ) (b : Fin M → ℝ) (c : ℝ) :
    (M : ℝ) * Real.arctan (√(N : ℝ))⁻¹ ^ 4 + M ^ 2 * Real.arctan (√(N : ℝ))⁻¹ ^ 6 +
        M * (Real.arctan (√(N : ℝ))⁻¹ - (√(N : ℝ))⁻¹) ^ 2 ≤ (2 * r + r ^ 2) / N ∧
      (Real.arctan (√(N : ℝ))⁻¹ ^ 2 * ∑ a, (deriv (deriv (f (τ a))) (b a) - b a * deriv (f (τ a))
        (b a)) - c) ^ 2 ≤
        2 * ((N : ℝ)⁻¹ * ∑ a, (deriv (deriv (f (τ a))) (b a) - b a * deriv (f (τ a)) (b a)) - c) ^ 2
          + 8 * (r * D) ^ 2 / N := by
  have hw2 : (√(N : ℝ))⁻¹ ^ 2 = (N : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  have hw1 : |(√(N : ℝ))⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀
      (Real.one_le_sqrt.2 (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hN)))
  have hMr : (M : ℝ) * (√(N : ℝ))⁻¹ ^ 2 ≤ r := by rwa [hw2, ← div_eq_mul_inv]
  have hS := Finset.abs_sum_le_card_mul_of_abs_le (fun a => deriv (deriv (f (τ a))) (b a) -
    b a * deriv (f (τ a)) (b a)) fun a => hD (τ a) (b a)
  rw [Fintype.card_fin] at hS
  simp only [div_eq_mul_inv, ← hw2]
  exact ⟨Real.mul_arctan_pow_add_le M.cast_nonneg hw1 hMr,
    Real.sq_arctan_sq_mul_sub_le hw1 hMr hD0 hS c⟩

/-- **The expansion of the system with one more spin for one value of the disorder.** The set `S` of
configurations, the energy `H` and the fields `b` are arbitrary, and there are `M ≤ r N` patterns.
The error is the root mean square of `N⁻¹ ∑ a, (f'' - x f') (b a) - c` for the Gibbs measure of `H`,
plus a term of the order `N^{-1/2}`. -/
theorem exists_forall_spin_rotation_sub_le {R D : ℝ} (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    {r : ℝ} (hr : 0 ≤ r) : ∃ C, 0 ≤ C ∧
      ∀ (N M : ℕ), N ≠ 0 → (M : ℝ) / N ≤ r → ∀ (S : Type*) [Fintype S] [Nonempty S]
        [MeasurableSpace S] [MeasurableSingletonClass S] (τ : Fin M → Θ) (H : S → ℝ)
          (b : S → Fin M → ℝ), ∀ c, |c| ≤ r → ∀ e, e = √(∫ σ,
            ((N : ℝ)⁻¹ * ∑ a, (deriv (deriv (f (τ a))) (b σ a) -
            b σ a * deriv (f (τ a)) (b σ a)) - c) ^ 2 ∂(Measure.count.tilted H) + (N : ℝ)⁻¹) →
      |c / 2 + ∫ t, Real.log (∫ σ, Real.cosh ((√(N : ℝ))⁻¹ * ((fun a => deriv (f (τ a)) (b σ a)) ⬝ᵥ
            t)) ∂(Measure.count.tilted H)) ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1) -
          ∫ t, Real.log (∫ x : S × ℤˣ, Real.exp (∑ a, (f (τ a)
            (Real.cos (Real.arctan (√(N : ℝ))⁻¹) *
            b x.1 a + Real.sin (Real.arctan (√(N : ℝ))⁻¹) * (((x.2 : ℤ) : ℝ) * t a)) -
              f (τ a) (b x.1 a))) ∂(Measure.count.tilted fun x : S × ℤˣ => H x.1))
              ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1)| ≤ C * e ∧
      ∀ (R : Type*) [Fintype R] (F : (R → S × ℤˣ) → ℝ) (A : ℝ), (∀ σ, |F σ| ≤ A) →
        |∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun x : S × ℤˣ => H x.1 +
            ∑ a, (f (τ a) (Real.cos (Real.arctan (√(N : ℝ))⁻¹) * b x.1 a +
              Real.sin (Real.arctan (√(N : ℝ))⁻¹) * (((x.2 : ℤ) : ℝ) * t a)) - f (τ a) (b x.1 a)))
              ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1) -
          ∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun x : S × ℤˣ => H x.1 +
            ((x.2 : ℤ) : ℝ) * ((√(N : ℝ))⁻¹ * ((fun a => deriv (f (τ a)) (b x.1 a)) ⬝ᵥ t)))
              ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1)| ≤
                A * (Fintype.card R * (4 * (C * e))) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_forall_ising_spin_rotation_le hf hR hD r
  obtain ⟨-, -, D, -, -, hD0, hD⟩ :=
    exists_forall_abs_le_of_norm_iteratedDeriv_le (by norm_num) hf hR hD
  set K := 2 + C₁ * (2 * r + r ^ 2) + 8 * (r * D) ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨C₁ * √K, by positivity, fun N M hN hMN S _ _ _ _ τ H b c hc e he => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hN)
  have hθ1 : Real.arctan (√(N : ℝ))⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨Real.arctan_nonneg.2 (by positivity),
    (Real.arctan_le_self (by positivity)).trans
      (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hN1))⟩
  have hMw : (Fintype.card (Fin M) : ℝ) * (√(N : ℝ))⁻¹ ^ 2 ≤ r := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg N), Fintype.card_fin, ← div_eq_mul_inv]
    exact hMN
  have hMθ : (Fintype.card (Fin M) : ℝ) * Real.arctan (√(N : ℝ))⁻¹ ^ 2 ≤ r := by
    refine le_trans ?_ hMw
    gcongr
    exact Real.arctan_le_self (by positivity)
  set κ := ∫ σ, ((N : ℝ)⁻¹ * ∑ a, (deriv (deriv (f (τ a))) (b σ a) - b σ a * deriv (f (τ a))
    (b σ a)) - c) ^ 2 ∂(Measure.count.tilted H) with hκ
  have hκ0 : 0 ≤ κ := integral_nonneg fun σ => sq_nonneg _
  have hG : IsProbabilityMeasure (Measure.count.tilted H) := isProbabilityMeasure_tilted .of_finite
  have he0 : 0 ≤ √K * e := mul_nonneg (Real.sqrt_nonneg _) (he ▸ Real.sqrt_nonneg _)
  simp only [mul_assoc C₁]
  refine h₁ S (Fin M) τ H b _ hθ1 _ c hMθ hMw hc _ he0 ?_
  have hq := fun σ : S => rotation_error_le hD0 hD hN hMN τ (b σ) c
  rw [mul_pow, Real.sq_sqrt hK0, he, Real.sq_sqrt (by positivity)]
  have h2 := integral_mono (μ := Measure.count.tilted H) .of_finite .of_finite fun σ => (hq σ).2
  rw [integral_add .of_finite .of_finite, integral_const_mul, ← hκ] at h2
  simp only [integral_const, probReal_univ, one_smul] at h2
  have h3 := mul_le_mul_of_nonneg_left (hq (Classical.arbitrary S)).1 hC₁
  rw [Fintype.card_fin]
  refine (add_le_add h3 h2).trans ?_
  have h5 : 0 ≤ C₁ * (2 * r + r ^ 2) := by positivity
  have h6 : 0 ≤ (r * D) ^ 2 := by positivity
  have h7 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  rw [div_eq_mul_inv, div_eq_mul_inv, hK]
  nlinarith [mul_nonneg h5 hκ0, mul_nonneg h6 hκ0, h7]

/-- A sum over the tuples of `n + 1` entries is a sum over the pairs of the first `n` entries and
the last one. -/
theorem sum_snoc {n : ℕ} {X V : Type*} [Fintype X] [AddCommMonoid V] (g : (Fin (n + 1) → X) → V) :
    ∑ σ, g σ = ∑ a : (Fin n → X) × X, g (Fin.snoc (α := fun _ => X) a.1 a.2) :=
  (((Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => X)).sum_comp g).symm

/-- The energy of a configuration in the perturbed perceptron with a bounded activation is
integrable. -/
theorem integrable_perturbedPerceptron_energy {N : ℕ} (hN : N ≠ 0) {M : ℕ}
    (hf : ∀ θ, Measurable (f θ)) (τ : Fin M → Θ) {B : ℝ} (hB : ∀ θ x, |f θ x| ≤ B) {s : ℝ}
      (hs : 0 ≤ s) {y : ℕ → ℝ}
    (hy : ∀ q, |y q| ≤ 2) (σ : Fin N → ℤˣ) :
    Integrable (fun z : (Fin M → Fin N → ℝ) × (∀ q : ℕ, (Fin (q + 1) → Fin N) → ℝ) =>
      energy[N, f, τ, s, y, σ, z]) (patternLaw[M, N].prod tensorField[N]) :=
  .add (integrable_finsetSum _ fun a _ => .of_bound ((hf (τ a)).comp
    (by fun_prop)).aestronglyMeasurable B
    (ae_of_all _ fun z => hB _ _)) ((integrable_perturbation hN hs hy σ).comp_snd _)

/-- The product of a bounded random vector and an independent standard Gaussian vector is
integrable. -/
theorem integrable_dotProduct_prod_pi_gaussianReal {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {v : Ω → ι → ℝ} (hv : Measurable v) {D : ℝ}
    (hD : ∀ z b, |v z b| ≤ D) :
    Integrable (fun p : Ω × (ι → ℝ) => v p.1 ⬝ᵥ p.2)
      (P.prod (Measure.pi fun _ : ι => gaussianReal 0 1)) :=
  integrable_finsetSum _ fun b _ => .bdd_mul (c := D)
    (Integrable.comp_snd (integrable_comp_eval (μ := fun _ : ι => gaussianReal 0 1)
      (i := b) (f := fun x : ℝ => x) IsGaussian.integrable_id) P)
    ((measurable_pi_iff.1 hv b).comp measurable_fst).aestronglyMeasurable
    (ae_of_all _ fun _ => hD _ _)

/-- **The mean over the disorder of the expansion of the system with one more spin.** The disorder
is a random variable on any probability space, the set `S` of configurations is finite, and the
energy `H` and the fields `b` are arbitrary random functions on `S`. The error is the root mean
square of `N⁻¹ ∑ a, (f'' - x f') (b a) - c` for the Gibbs measure of `H` and the disorder, plus a
term of the order `N^{-1/2}`. -/
theorem exists_forall_integral_spin_rotation_sub_le {R D : ℝ} (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    {r : ℝ} (hr : 0 ≤ r) : ∃ C, 0 ≤ C ∧
      ∀ (N M : ℕ), N ≠ 0 → (M : ℝ) / N ≤ r → ∀ (S : Type*) [Fintype S] [Nonempty S]
        [MeasurableSpace S] [MeasurableSingletonClass S] {Ω : Type*} [MeasurableSpace Ω]
          (P : Measure Ω) [IsProbabilityMeasure P] (τ : Fin M → Θ) (H : Ω → S → ℝ)
          (b : Ω → S → Fin M → ℝ), (∀ σ, Measurable fun z => H z σ) →
          (∀ σ, Integrable (fun z => H z σ) P) → (∀ σ, Measurable fun z => b z σ) →
          ∀ c, |c| ≤ r → ∀ e, e = √(∫ z, ∫ σ,
            ((N : ℝ)⁻¹ * ∑ a, (deriv (deriv (f (τ a))) (b z σ a) -
              b z σ a * deriv (f (τ a)) (b z σ a)) - c) ^ 2 ∂(Measure.count.tilted (H z)) ∂P +
                (N : ℝ)⁻¹) →
      |∫ z, ∫ t, Real.log (∑ x : S × ℤˣ, Real.exp (H z x.1 + ∑ a, (f (τ a)
              (Real.cos (Real.arctan (√(N : ℝ))⁻¹) * b z x.1 a +
                Real.sin (Real.arctan (√(N : ℝ))⁻¹) * (((x.2 : ℤ) : ℝ) * t a)) -
                  f (τ a) (b z x.1 a)))) ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1) ∂P -
          ∫ z, Real.log (∑ σ, Real.exp (H z σ)) ∂P -
        (Real.log 2 + c / 2 + ∫ z, ∫ t, Real.log (∫ σ, Real.cosh ((√(N : ℝ))⁻¹ *
          ((fun a => deriv (f (τ a)) (b z σ a)) ⬝ᵥ t)) ∂(Measure.count.tilted (H z)))
            ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1) ∂P)| ≤ C * e ∧
      ∀ (R : Type*) [Fintype R] (F : (R → S × ℤˣ) → ℝ) (A : ℝ), (∀ σ, |F σ| ≤ A) →
        |∫ z, ∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun x : S × ℤˣ =>
            H z x.1 + ∑ a, (f (τ a) (Real.cos (Real.arctan (√(N : ℝ))⁻¹) * b z x.1 a +
              Real.sin (Real.arctan (√(N : ℝ))⁻¹) * (((x.2 : ℤ) : ℝ) * t a)) - f (τ a) (b z x.1 a)))
                ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1) ∂P -
          ∫ z, ∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun x : S × ℤˣ =>
            H z x.1 + ((x.2 : ℤ) : ℝ) * ((√(N : ℝ))⁻¹ *
              ((fun a => deriv (f (τ a)) (b z x.1 a)) ⬝ᵥ t)))
                ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1) ∂P| ≤
                  A * (Fintype.card R * (4 * (C * e))) := by
  have hf1 (θ : Θ) : Continuous (deriv (f θ)) := (hf θ).continuous_deriv (by norm_num)
  have hf2 (θ : Θ) := (contDiff_succ_iff_deriv (n := 2).1 (hf θ)).2.2.continuous_deriv (by norm_num)
  obtain ⟨C, hC, h⟩ := exists_forall_spin_rotation_sub_le hf hR hD hr
  obtain ⟨B, D₁, D, hB, hD₁, hD0, hD⟩ :=
    exists_forall_abs_le_of_norm_iteratedDeriv_le (by norm_num) hf hR hD
  refine ⟨C, hC, fun N M hN hMN S _ _ _ _ Ω _ P _ τ H b hHm hHi hbm c hc _ he => ?_⟩
  -- the mean square of the correction
  have hκi : Integrable (fun z => ∫ σ, ((N : ℝ)⁻¹ * ∑ a, (deriv (deriv (f (τ a))) (b z σ a) -
      b z σ a * deriv (f (τ a)) (b z σ a)) - c) ^ 2 ∂(Measure.count.tilted (H z))) P :=
    integrable_integral_count_tilted_of_integrable (fun σ => (hHm σ).aemeasurable) fun σ =>
      .of_bound (by have := hbm σ; fun_prop) ((r * D + r) ^ 2) (ae_of_all _ fun z =>
        (norm_pow _ 2).trans_le <| pow_le_pow_left₀ (norm_nonneg _) ((abs_sub _ _).trans
          (add_le_add (Finset.abs_inv_mul_sum_le_of_div_le (Finset.card_fin M).le hMN hD0
            fun a _ => hD _ _) hc)) 2)
  obtain ⟨hei, hem⟩ := integrable_sqrt_add_const_and_integral_le hκi
    (ae_of_all _ fun z => integral_nonneg fun σ => sq_nonneg _)
    (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)
  replace hem := mul_le_mul_of_nonneg_left (hem.trans_eq he.symm) hC
  set γ := Measure.pi fun _ : Fin M => gaussianReal 0 1
  -- the two energies of the new spin are integrable
  have hfi (a : Fin M) {u : Ω × (Fin M → ℝ) → ℝ} (hu : Measurable u) :
      Integrable (fun p => f (τ a) (u p)) (P.prod γ) :=
    .of_bound ((hf _).continuous.measurable.comp hu).aestronglyMeasurable B
      (ae_of_all _ fun _ => hB _ _)
  have hEA (x : S × ℤˣ) : Integrable (fun p : Ω × (Fin M → ℝ) => H p.1 x.1 + ∑ a, (f (τ a)
      (Real.cos (Real.arctan (√(N : ℝ))⁻¹) * b p.1 x.1 a +
        Real.sin (Real.arctan (√(N : ℝ))⁻¹) * (((x.2 : ℤ) : ℝ) * p.2 a)) -
          f (τ a) (b p.1 x.1 a))) (P.prod γ) :=
    .add ((hHi x.1).comp_fst γ) (integrable_finsetSum _ fun a _ =>
      (hfi a (by have := hbm x.1; fun_prop)).sub (hfi a (by have := hbm x.1; fun_prop)))
  have hEB (x : S × ℤˣ) : Integrable (fun p : Ω × (Fin M → ℝ) => H p.1 x.1 + ((x.2 : ℤ) : ℝ) *
      ((√(N : ℝ))⁻¹ * ((fun a => deriv (f (τ a)) (b p.1 x.1 a)) ⬝ᵥ p.2))) (P.prod γ) :=
    .add ((hHi x.1).comp_fst γ) (((integrable_dotProduct_prod_pi_gaussianReal
      (v := fun z a => deriv (f (τ a)) (b z x.1 a)) (by have := hbm x.1; fun_prop)
        fun _ _ => hD₁ _ _).const_mul _).const_mul _)
  refine ⟨?_, fun R _ F A hF => ?_⟩
  · have hcosh (z : Ω) (t : Fin M → ℝ) := integral_exp_mul_count_tilted_prod_units (H z) fun σ =>
      (√(N : ℝ))⁻¹ * ((fun a => deriv (f (τ a)) (b z σ a)) ⬝ᵥ t)
    have h1 := abs_integral_log_sum_exp_prod_add_sub_le hHi hEA hEB (hei.const_mul C) (k := c / 2)
      fun z => by simp only [hcosh]; exact (h N M hN hMN S τ (H z) (b z) c hc _ rfl).1
    simp only [hcosh, integral_const_mul, Fintype.card_units_int, Nat.cast_ofNat] at h1
    exact h1.trans hem
  · have hA : 0 ≤ A := (abs_nonneg _).trans (hF fun _ => (Classical.arbitrary S, 1))
    have h1 := norm_integral_integral_sub_le_of_forall_norm_sub_le
      (integrable_integral_pi_count_tilted_det (R := R) (fun a => (hEA a).aemeasurable) F)
      (integrable_integral_pi_count_tilted_det (R := R) (fun a => (hEB a).aemeasurable) F)
      ((((hei.const_mul C).const_mul 4).const_mul (Fintype.card R : ℝ)).const_mul A)
      fun z => (h N M hN hMN S τ (H z) (b z) c hc _ rfl).2 R F A hF
    simp only [integral_const_mul] at h1
    exact h1.trans (by gcongr)

/-- **One more spin in the perturbed perceptron.** The constant is uniform in the types `τ` of the
patterns. The family `f` can be infinite, if its functions vanish outside a common ball and their
third derivatives have a common bound. -/
theorem exists_forall_spin_increment_le {R D : ℝ} (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    {r : ℝ} (hr : 0 ≤ r) : ∃ C, 0 ≤ C ∧
      ∀ (N M : ℕ), N ≠ 0 → (M : ℝ) / N ≤ r → ∀ (τ : Fin M → Θ) (s s' : ℝ), 0 ≤ s → 0 ≤ s' → ∀ y : ℕ
        → ℝ, (∀ q, |y q| ≤ 2) → ∀ c, |c| ≤ r → ∀ ε,
      √(∫ z, ∫ σ : Fin N → ℤˣ, ((N : ℝ)⁻¹ * ∑ a, (deriv (deriv (f (τ a))) patternField[N, σ, z.1 a]
          - patternField[N, σ, z.1 a] * deriv (f (τ a)) patternField[N, σ, z.1 a]) - c) ^ 2
            ∂(Measure.count.tilted fun σ : Fin N → ℤˣ => energy[N, f, τ, s, y, σ, z])
              ∂(patternLaw[M, N].prod tensorField[N]) + (N : ℝ)⁻¹) +
        (|s' ^ 2 - s ^ 2| + s ^ 2 / (N + 1)) ≤ ε →
      |∫ z, Real.log (∑ σ : Fin (N + 1) → ℤˣ, Real.exp energy[N + 1, f, τ, s', y, σ, z])
            ∂(patternLaw[M, N + 1].prod tensorField[N + 1]) -
          ∫ z, Real.log (∑ σ : Fin N → ℤˣ, Real.exp energy[N, f, τ, s, y, σ, z])
            ∂(patternLaw[M, N].prod tensorField[N]) -
        (Real.log 2 + c / 2 + ∫ z, ∫ t, Real.log (∫ σ : Fin N → ℤˣ, Real.cosh ((√(N : ℝ))⁻¹ *
          ((fun a => deriv (f (τ a)) patternField[N, σ, z.1 a]) ⬝ᵥ t))
            ∂(Measure.count.tilted fun σ : Fin N → ℤˣ => energy[N, f, τ, s, y, σ, z]))
              ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1)
                ∂(patternLaw[M, N].prod tensorField[N]))| ≤ C * ε ∧
      ∀ (F : (Fin 2 → (Fin N → ℤˣ) × ℤˣ) → ℝ) (A : ℝ), (∀ σ, |F σ| ≤ A) →
        |∫ z, ∫ σ, F σ ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted
            fun a : (Fin N → ℤˣ) × ℤˣ => energy[N + 1, f, τ, s', y, snoc[a], z])
              ∂(patternLaw[M, N + 1].prod tensorField[N + 1]) -
          ∫ z, ∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted
            fun a : (Fin N → ℤˣ) × ℤˣ => energy[N, f, τ, s, y, a.1, z] + ((a.2 : ℤ) : ℝ) *
              ((√(N : ℝ))⁻¹ * ((fun b => deriv (f (τ b)) patternField[N, a.1, z.1 b]) ⬝ᵥ t)))
                ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1)
                  ∂(patternLaw[M, N].prod tensorField[N])| ≤ A * (C * ε) := by
  have hfm (θ : Θ) := (hf θ).continuous.measurable
  obtain ⟨B, -, -, hB, -⟩ :=
    exists_forall_abs_le_of_norm_iteratedDeriv_le (by norm_num) hf hR hD
  obtain ⟨C₁, hC₁, h₁⟩ := exists_forall_integral_spin_rotation_sub_le hf hR hD hr
  obtain ⟨L, hL, hcov⟩ := exists_forall_abs_integral_perturbation_snoc_sub_le
  refine ⟨8 * C₁ + 10 * L, by positivity, fun N M hN hMN τ s s' hs hs' y hy c hc ε hε => ?_⟩
  obtain ⟨g₁, g₁0, -⟩ := hasGaussianLaw_perturbation N.succ_ne_zero hs' hy
    fun a : (Fin N → ℤˣ) × ℤˣ => snoc[a]
  obtain ⟨g₂, g₂0, -⟩ := hasGaussianLaw_perturbation hN hs hy (Prod.fst : (Fin N → ℤˣ) × ℤˣ → _)
  have hcov' := hcov N hN s s' hs hs' y hy
  obtain ⟨k₁, k₂⟩ := h₁ N M hN hMN (Fin N → ℤˣ) (patternLaw[M, N].prod tensorField[N]) τ
    (fun z σ => energy[N, f, τ, s, y, σ, z]) (fun z σ a => patternField[N, σ, z.1 a])
    (measurable_perturbedPerceptron_energy (fun a => hfm (τ a)) s y)
    (integrable_perturbedPerceptron_energy hN hfm τ hB hs hy) (fun σ => by fun_prop) c hc _ rfl
  -- the two parts of the error
  have hη0 : 0 ≤ |s' ^ 2 - s ^ 2| + s ^ 2 / ((N : ℝ) + 1) := by positivity
  have hε1 := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right hη0).trans hε) hC₁
  have hε2 := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hε) hL
  have hε0 : 0 ≤ ε := (add_nonneg (Real.sqrt_nonneg _) hη0).trans hε
  constructor
  · have h2 := abs_integral_energy_snoc_sub_le hN hfm τ hB hs hs' hy
      (Ψ := fun h => Real.log (∑ a, Real.exp (h a)))
      (Finset.measurable_fun_sum _ fun a _ => (measurable_pi_apply a).exp).log
      (fun h => abs_log_sum_exp_le_of_forall h fun a =>
        Finset.single_le_sum (f := fun a => |h a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a))
      (abs_integral_log_sum_exp_sub_le_of_covariance g₂ g₁ g₂0 g₁0 hcov')
    simp only [sum_snoc (X := ℤˣ)]
    have h3 := abs_add_le _ _ |>.trans (add_le_add h2 k₁)
    refine le_of_eq_of_le (congrArg _ ?_) (h3.trans ?_)
    · ring
    · linarith [mul_nonneg hC₁ hε0, mul_nonneg hL hε0]
  · intro F A hF
    have hA : 0 ≤ A := (abs_nonneg _).trans (hF fun _ => (1, 1))
    have h2 := abs_integral_energy_snoc_sub_le hN hfm τ hB hs hs' hy
      (Ψ := fun h => ∫ σ, F σ ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted h))
      (measurable_integral_pi_count_tilted (fun a => measurable_pi_apply a) fun _ =>
        measurable_const) (c := A)
      (fun h => (abs_integral_pi_count_tilted_le _ hF).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
      fun h => abs_integral_pi_count_tilted_sub_le_of_covariance g₂ g₁ g₂0 g₁0 hcov' h hF
    refine (abs_sub_le _ _ _).trans ((add_le_add h2 (k₂ (Fin 2) F A hF)).trans ?_)
    rw [Fintype.card_fin]
    push_cast
    linear_combination A * (10 * hε2 + 8 * hε1)

end SpinGlasses

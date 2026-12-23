/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.CovarianceDependence
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingSpinRotation
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ProductLogPartition
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternArrayCompactness
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.SqrtCauchySchwarz
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan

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
  rw [Real.cos_arctan, Real.sin_arctan, h1]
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
  have hhm : Measurable h := measurable_pi_iff.2 fun a =>
    Finset.measurable_fun_sum _ fun b _ => (hf (τ b)).comp (by fun_prop)
  have hhb (p a) : |h p a| ≤ M * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ B fun b _ => hB _ _).trans_eq (by simp))
  -- integrability, for any Gaussian field in place of the perturbation
  have hint {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] (P : Measure Ω)
      (Q : Measure Ξ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
      {X : (Fin N → ℤˣ) × ℤˣ → Ω → ℝ} (hX : ∀ a, Integrable (X a) P) (hXm : ∀ a, Measurable (X a))
      {k : Ξ → (Fin N → ℤˣ) × ℤˣ → ℝ} (hk : Measurable k) (hkb : ∀ p a, |k p a| ≤ M * B) :
      Integrable (fun p : Ξ × Ω => Ψ fun a => X a p.2 + k p.1 a) (Q.prod P) := by
    have hi : Integrable (fun p : Ξ × Ω => c + ∑ a, (|X a p.2| + M * B)) (Q.prod P) :=
      (integrable_const _).add (integrable_finsetSum _ fun a _ =>
        ((hX a).abs.comp_snd Q).add (integrable_const _))
    refine hi.mono' (hΨ.comp (measurable_pi_iff.2 fun a => ((hXm a).comp measurable_snd).add
      ((measurable_pi_iff.1 hk a).comp measurable_fst))).aestronglyMeasurable
        (ae_of_all _ fun p => ?_)
    refine (hΨc _).trans ?_
    gcongr with a
    exact (abs_add_le _ _).trans (by gcongr; exact hkb _ _)
  obtain ⟨g₁, -, -⟩ := hasGaussianLaw_perturbation N.succ_ne_zero hs' hy
    fun a : (Fin N → ℤˣ) × ℤˣ => snoc[a]
  obtain ⟨g₀, -, -⟩ := hasGaussianLaw_perturbation hN hs hy (Prod.fst : (Fin N → ℤˣ) × ℤˣ → _)
  have hm₁ (a : (Fin N → ℤˣ) × ℤˣ) := measurable_perturbation s' y snoc[a]
  have hm₀ (a : (Fin N → ℤˣ) × ℤˣ) := measurable_perturbation s y a.1
  have hi₁ (a : (Fin N → ℤˣ) × ℤˣ) := (g₁.eval a).integrable
  have hi₀ (a : (Fin N → ℤˣ) × ℤˣ) := (g₀.eval a).integrable
  set γ := Measure.pi fun _ : Fin M => gaussianReal 0 1 with hγ
  have hI₁ := hint tensorField[N + 1] (patternLaw[M, N].prod γ) hi₁ hm₁ hhm hhb
  have hI₀ := hint tensorField[N] (patternLaw[M, N].prod γ) hi₀ hm₀ hhm hhb
  -- the system with one more spin
  have e₁ : ∫ z, Ψ (fun a => energy[N + 1, f, τ, s', y, snoc[a], z])
        ∂(patternLaw[M, N + 1].prod tensorField[N + 1]) =
      ∫ p, ∫ ω, Ψ (fun a => perturbation[N + 1, s', y, snoc[a], ω] + h p a) ∂tensorField[N + 1]
        ∂(patternLaw[M, N].prod γ) := by
    rw [← integral_pi_pi_finSuccProd (fun _ : Fin M => gaussianReal 0 1) N fun p =>
      ∫ ω, Ψ (fun a => perturbation[N + 1, s', y, snoc[a], ω] + h p a) ∂tensorField[N + 1]]
    have hk : Measurable fun (x : Fin M → Fin (N + 1) → ℝ) (a : (Fin N → ℤˣ) × ℤˣ) =>
        ∑ b, f (τ b) patternField[N + 1, snoc[a], x b] := measurable_pi_iff.2 fun a =>
      Finset.measurable_fun_sum _ fun b _ => (hf (τ b)).comp (by fun_prop)
    have hI := hint tensorField[N + 1] patternLaw[M, N + 1] hi₁ hm₁ hk fun p a =>
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_card_nsmul _ _ B fun b _ => hB _ _).trans_eq (by simp))
    simp only [add_comm (∑ b, f (τ b) _)]
    rw [integral_prod _ hI]
    simp only [patternField_snoc hN, h]
  -- the system with `N` spins
  have e₀ : ∫ z, ∫ t, Ψ (fun a => energy[N, f, τ, s, y, a.1, z] +
        ∑ b, (f (τ b) (Real.cos (Real.arctan (√(N : ℝ))⁻¹) * patternField[N, a.1, z.1 b] +
          Real.sin (Real.arctan (√(N : ℝ))⁻¹) * (((a.2 : ℤ) : ℝ) * t b)) -
            f (τ b) patternField[N, a.1, z.1 b])) ∂γ ∂(patternLaw[M, N].prod tensorField[N]) =
      ∫ p, ∫ ω, Ψ (fun a => perturbation[N, s, y, a.1, ω] + h p a) ∂tensorField[N]
        ∂(patternLaw[M, N].prod γ) := by
    have e (z : (Fin M → Fin N → ℝ) × (∀ q : ℕ, (Fin (q + 1) → Fin N) → ℝ)) (t : Fin M → ℝ) :
        (fun a : (Fin N → ℤˣ) × ℤˣ => energy[N, f, τ, s, y, a.1, z] +
          ∑ b, (f (τ b) (Real.cos (Real.arctan (√(N : ℝ))⁻¹) * patternField[N, a.1, z.1 b] +
            Real.sin (Real.arctan (√(N : ℝ))⁻¹) * (((a.2 : ℤ) : ℝ) * t b)) -
              f (τ b) patternField[N, a.1, z.1 b])) =
          fun a => perturbation[N, s, y, a.1, z.2] + h (z.1, t) a := by
      funext a
      simp only [h, Finset.sum_sub_distrib]
      ring
    simp only [e]
    have hTp : IsProbabilityMeasure tensorField[N] := inferInstance
    have hTs : SFinite tensorField[N] := inferInstance
    have hT := measurePreserving_prod_right_comm patternLaw[M, N] tensorField[N] γ
    rw [← integral_prod _ hI₀, ← hT.map_eq, integral_map hT.measurable.aemeasurable
      (hT.map_eq ▸ hI₀.aestronglyMeasurable)]
    exact (integral_prod _ (hT.integrable_comp_of_integrable hI₀)).symm
  rw [e₁, e₀, ← integral_sub hI₁.integral_prod_left hI₀.integral_prod_left]
  exact abs_integral_le_integral_abs.trans ((integral_mono
    (hI₁.integral_prod_left.sub hI₀.integral_prod_left).abs (integrable_const η)
      fun p => hη (h p)).trans_eq (by simp))

/-- The error of the expansion of the system with one more spin, for `M ≤ r N` patterns. -/
theorem rotation_error_le {D r : ℝ} (hr : 0 ≤ r) (hD0 : 0 ≤ D)
    (hD : ∀ θ x, |deriv (deriv (f θ)) x - x * deriv (f θ) x| ≤ D) {N M : ℕ} (hN : N ≠ 0)
    (hM : (M : ℝ) / N ≤ r) (τ : Fin M → Θ) (b : Fin M → ℝ) (c : ℝ) :
    (M : ℝ) * Real.arctan (√(N : ℝ))⁻¹ ^ 4 + M ^ 2 * Real.arctan (√(N : ℝ))⁻¹ ^ 6 +
        M * (Real.arctan (√(N : ℝ))⁻¹ - (√(N : ℝ))⁻¹) ^ 2 ≤ (2 * r + r ^ 2) / N ∧
      (Real.arctan (√(N : ℝ))⁻¹ ^ 2 * ∑ a, (deriv (deriv (f (τ a))) (b a) - b a * deriv (f (τ a))
        (b a)) - c) ^ 2 ≤
        2 * ((N : ℝ)⁻¹ * ∑ a, (deriv (deriv (f (τ a))) (b a) - b a * deriv (f (τ a)) (b a)) - c) ^ 2
          + 8 * (r * D) ^ 2 / N := by
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hN)
  have hN0 : (0 : ℝ) < N := by linarith
  set w := (√(N : ℝ))⁻¹ with hw
  have hw0 : 0 ≤ w := by positivity
  have hw2 : w ^ 2 = (N : ℝ)⁻¹ := by rw [hw, inv_pow, Real.sq_sqrt hN0.le]
  have h0 := Real.arctan_nonneg.2 hw0
  have h1 := Real.arctan_le_self hw0
  have h2 : w - Real.arctan w ≤ w ^ 3 := by
    linarith [Real.self_sub_cube_div_three_le_arctan hw0, pow_nonneg hw0 3]
  set θ := Real.arctan w
  have hMr : M * w ^ 2 ≤ r := by rw [hw2, ← div_eq_mul_inv]; exact hM
  have hw1 : w ^ 2 ≤ 1 := by rw [hw2]; exact inv_le_one_of_one_le₀ hN1
  have hMn : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  constructor
  · have e1 : (M : ℝ) * θ ^ 4 ≤ r * w ^ 2 := by
      calc _ ≤ (M : ℝ) * w ^ 4 := by gcongr
        _ = (M * w ^ 2) * w ^ 2 := by ring
        _ ≤ _ := by gcongr
    have e2 : (M : ℝ) ^ 2 * θ ^ 6 ≤ r ^ 2 * w ^ 2 := by
      calc _ ≤ (M : ℝ) ^ 2 * w ^ 6 := by gcongr
        _ = (M * w ^ 2) ^ 2 * w ^ 2 := by ring
        _ ≤ _ := by gcongr
    have e3 : (M : ℝ) * (θ - w) ^ 2 ≤ r * w ^ 2 := by
      calc _ ≤ (M : ℝ) * (w ^ 3) ^ 2 := by
            gcongr M * ?_
            exact sq_le_sq' (by linarith) (by linarith [pow_nonneg hw0 3])
        _ = (M * w ^ 2) * w ^ 2 * w ^ 2 := by ring
        _ ≤ r * w ^ 2 * 1 := by gcongr
        _ = _ := mul_one _
    rw [div_eq_mul_inv, ← hw2]
    linarith
  · set S := ∑ a, (deriv (deriv (f (τ a))) (b a) - b a * deriv (f (τ a)) (b a))
    have hS : |S| ≤ M * D := (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ D fun a _ => hD _ _).trans_eq (by simp))
    have h3 : |(θ ^ 2 - w ^ 2) * S| ≤ 2 * (r * D) * w ^ 2 := by
      rw [abs_mul]
      have h4 : |θ ^ 2 - w ^ 2| ≤ 2 * w ^ 4 := by
        rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]
        nlinarith [pow_nonneg hw0 3, mul_le_mul_of_nonneg_left h2 hw0]
      calc _ ≤ 2 * w ^ 4 * (M * D) := by gcongr
        _ = 2 * (M * w ^ 2 * D) * w ^ 2 := by ring
        _ ≤ _ := by gcongr
    have h5 : ((θ ^ 2 - w ^ 2) * S) ^ 2 ≤ 4 * (r * D) ^ 2 / N := by
      rw [div_eq_mul_inv, ← hw2]
      calc _ ≤ (2 * (r * D) * w ^ 2) ^ 2 := sq_le_sq' (abs_le.1 h3).1 (abs_le.1 h3).2
        _ = 4 * (r * D) ^ 2 * w ^ 2 * w ^ 2 := by ring
        _ ≤ 4 * (r * D) ^ 2 * w ^ 2 * 1 := by gcongr
        _ = _ := mul_one _
    rw [← hw2, show θ ^ 2 * S - c = (w ^ 2 * S - c) + (θ ^ 2 - w ^ 2) * S by ring]
    have h6 : 8 * (r * D) ^ 2 / (N : ℝ) = 2 * (4 * (r * D) ^ 2 / N) := by ring
    rw [h6]
    nlinarith [sq_nonneg ((w ^ 2 * S - c) - (θ ^ 2 - w ^ 2) * S)]

/-- **The expansion of the system with one more spin for one value of the disorder.** The set `S` of
configurations, the energy `H` and the fields `b` are arbitrary, and there are `M ≤ r N` patterns.
The error is the root mean square of `N⁻¹ ∑ a, (f'' - x f') (b a) - c` for the Gibbs measure of `H`,
plus a term of the order `N^{-1/2}`. -/
theorem exists_forall_spin_rotation_sub_le [Finite Θ] (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hfc : ∀ θ, HasCompactSupport (f θ)) {r : ℝ} (hr : 0 ≤ r) : ∃ C, 0 ≤ C ∧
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
  obtain ⟨D, hD0, hD⟩ := Finite.exists_ge_forall_forall_le (c := (0 : ℝ))
    (g := fun θ x => |deriv (deriv (f θ)) x - x * deriv (f θ) x|) fun θ =>
      (hfc θ).exists_forall_abs_deriv_deriv_sub_mul_deriv_le ((hf θ).of_le (by norm_num))
  obtain ⟨C₁, hC₁, h₁⟩ := exists_forall_ising_spin_rotation_le hf hfc r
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
    (b σ a)) - c) ^ 2 ∂(Measure.count.tilted H)
  have hκ0 : 0 ≤ κ := integral_nonneg fun σ => sq_nonneg _
  have hG : IsProbabilityMeasure (Measure.count.tilted H) := isProbabilityMeasure_tilted .of_finite
  have he0 : 0 ≤ √K * e := mul_nonneg (Real.sqrt_nonneg _) (he ▸ Real.sqrt_nonneg _)
  simp only [mul_assoc C₁]
  refine h₁ S (Fin M) τ H b _ hθ1 _ c hMθ hMw hc _ he0 ?_
  have hq := fun σ : S => rotation_error_le hr hD0 hD hN hMN τ (b σ) c
  rw [mul_pow, Real.sq_sqrt hK0, he, Real.sq_sqrt (by positivity)]
  have h2 := integral_mono (μ := Measure.count.tilted H) .of_finite .of_finite fun σ => (hq σ).2
  rw [integral_add .of_finite .of_finite, integral_const_mul, integral_const, probReal_univ,
    one_smul] at h2
  have h3 := mul_le_mul_of_nonneg_left (hq (Classical.arbitrary S)).1 hC₁
  rw [Fintype.card_fin]
  refine (add_le_add h3 h2).trans ?_
  have h5 : 0 ≤ C₁ * (2 * r + r ^ 2) := by positivity
  have h6 : 0 ≤ (r * D) ^ 2 := by positivity
  have h7 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  change _ + (2 * κ + _) ≤ _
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

/-- **One more spin in the perturbed perceptron.** -/
theorem exists_forall_spin_increment_le [Finite Θ] (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hfc : ∀ θ, HasCompactSupport (f θ)) {r : ℝ} (hr : 0 ≤ r) : ∃ C, 0 ≤ C ∧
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
  have hf0 (θ : Θ) := (hf θ).continuous
  have hf1 (θ : Θ) := (contDiff_succ_iff_deriv (n := 2).1 (hf θ)).2.2
  have hf2 (θ : Θ) := (contDiff_succ_iff_deriv (n := 1).1 (hf1 θ)).2.2
  obtain ⟨B, hB⟩ := Finite.exists_forall_forall_le (g := fun θ x => |f θ x|) fun θ =>
    (hfc θ).exists_bound_of_continuous (hf0 θ)
  obtain ⟨D₁, hD₁⟩ := Finite.exists_forall_forall_le (g := fun θ x => |deriv (f θ) x|) fun θ =>
    (hfc θ).deriv.exists_bound_of_continuous (hf1 θ).continuous
  obtain ⟨D, hD0, hD⟩ := Finite.exists_ge_forall_forall_le (c := (0 : ℝ))
    (g := fun θ x => |deriv (deriv (f θ)) x - x * deriv (f θ) x|) fun θ =>
      (hfc θ).exists_forall_abs_deriv_deriv_sub_mul_deriv_le ((hf θ).of_le (by norm_num))
  obtain ⟨C₁, hC₁, h₁⟩ := exists_forall_spin_rotation_sub_le hf hfc hr
  obtain ⟨L, hL, hcov⟩ := exists_forall_abs_integral_perturbation_snoc_sub_le
  refine ⟨8 * C₁ + 10 * L, by positivity, fun N M hN hMN τ s s' hs hs' y hy c hc ε hε => ?_⟩
  set P := patternLaw[M, N].prod tensorField[N] with hP
  set γ := Measure.pi fun _ : Fin M => gaussianReal 0 1 with hγ
  set θ := Real.arctan (√(N : ℝ))⁻¹ with hθ
  set w := (√(N : ℝ))⁻¹ with hw
  set η := |s' ^ 2 - s ^ 2| + s ^ 2 / ((N : ℝ) + 1) with hη
  have hη0 : 0 ≤ η := by positivity
  let H : (Fin M → Fin N → ℝ) × (∀ q : ℕ, (Fin (q + 1) → Fin N) → ℝ) → (Fin N → ℤˣ) → ℝ :=
    fun z σ => energy[N, f, τ, s, y, σ, z]
  let g : (Fin M → Fin N → ℝ) × (∀ q : ℕ, (Fin (q + 1) → Fin N) → ℝ) → (Fin N → ℤˣ) → ℝ :=
    fun z σ =>
    ((N : ℝ)⁻¹ * ∑ a, (deriv (deriv (f (τ a))) patternField[N, σ, z.1 a] -
      patternField[N, σ, z.1 a] * deriv (f (τ a)) patternField[N, σ, z.1 a]) - c) ^ 2
  let κ : (Fin M → Fin N → ℝ) × (∀ q : ℕ, (Fin (q + 1) → Fin N) → ℝ) → ℝ := fun z =>
    ∫ σ, g z σ ∂(Measure.count.tilted (H z))
  have hHm (σ) : Measurable fun z => H z σ :=
    measurable_perturbedPerceptron_energy (fun a => (hf0 (τ a)).measurable) s y σ
  have hgm (σ) : Measurable fun z => g z σ := by
    have (a : Fin M) := (hf1 (τ a)).continuous
    have (a : Fin M) := (hf2 (τ a)).continuous
    fun_prop
  have hgb (z σ) : |g z σ| ≤ (r * D + r) ^ 2 := by
    have h1 := abs_inv_mul_sum_le_of_div_le hMN (g := fun a =>
      deriv (deriv (f (τ a))) patternField[N, σ, z.1 a] -
        patternField[N, σ, z.1 a] * deriv (f (τ a)) patternField[N, σ, z.1 a]) (fun a => hD _ _)
          hD0
    exact (abs_of_nonneg (sq_nonneg _)).trans_le ((sq_abs _).symm.trans_le
      (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add h1 hc)) 2))
  have hκi : Integrable κ P := .of_bound
    (measurable_integral_count_tilted_dep _ hHm _ hgm).aestronglyMeasurable ((r * D + r) ^ 2)
      (ae_of_all _ fun z => abs_integral_count_tilted_le_of_forall _ _ (hgb z))
  have hκ0 (z) : 0 ≤ κ z := integral_nonneg fun σ => sq_nonneg _
  -- the error for one value of the disorder
  let e : (Fin M → Fin N → ℝ) × (∀ q : ℕ, (Fin (q + 1) → Fin N) → ℝ) → ℝ := fun z =>
    √(κ z + (N : ℝ)⁻¹)
  have hκN : Integrable (fun z => κ z + (N : ℝ)⁻¹) P := hκi.add (integrable_const _)
  have hκN0 : 0 ≤ᵐ[P] fun z => κ z + (N : ℝ)⁻¹ :=
    ae_of_all _ fun z => add_nonneg (hκ0 z) (by positivity)
  have hei : Integrable e P := (memLp_two_sqrt_of_integrable hκN hκN0).integrable one_le_two
  have hem : ∫ z, e z ∂P ≤ √(∫ z, κ z ∂P + (N : ℝ)⁻¹) := by
    refine (integral_sqrt_le_sqrt_integral_of_integrable hκN hκN0).trans_eq ?_
    rw [integral_add hκi (integrable_const _), integral_const, probReal_univ, one_smul]
  have key (z) := h₁ N M hN hMN (Fin N → ℤˣ) τ (H z) (fun σ a => patternField[N, σ, z.1 a]) c hc
    (e z) rfl
  -- the energies of the system with one more spin, and their linear approximation
  have hfb (u : Fin M → ℝ) : |∑ a, f (τ a) (u a)| ≤ M * B :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ B fun b _ => hB _ _).trans_eq (by simp))
  have hHi (σ) : Integrable (fun z => H z σ) P :=
    integrable_perturbedPerceptron_energy hN (fun θ => (hf0 θ).measurable) τ hB hs hy σ
  let EA : ((Fin M → Fin N → ℝ) × (∀ q : ℕ, (Fin (q + 1) → Fin N) → ℝ)) × (Fin M → ℝ) →
      (Fin N → ℤˣ) × ℤˣ → ℝ := fun p a => H p.1 a.1 +
    ∑ b, (f (τ b) (Real.cos θ * patternField[N, a.1, p.1.1 b] + Real.sin θ *
      (((a.2 : ℤ) : ℝ) * p.2 b)) - f (τ b) patternField[N, a.1, p.1.1 b])
  let EB : ((Fin M → Fin N → ℝ) × (∀ q : ℕ, (Fin (q + 1) → Fin N) → ℝ)) × (Fin M → ℝ) →
      (Fin N → ℤˣ) × ℤˣ → ℝ := fun p a => H p.1 a.1 + ((a.2 : ℤ) : ℝ) *
    (w * ((fun b => deriv (f (τ b)) patternField[N, a.1, p.1.1 b]) ⬝ᵥ p.2))
  have hEAi (a) : Integrable (fun p => EA p a) (P.prod γ) := by
    refine ((hHi a.1).comp_fst γ).add (.of_bound (Finset.measurable_fun_sum _ fun b _ =>
      ((hf0 (τ b)).measurable.comp (by fun_prop)).sub ((hf0 (τ b)).measurable.comp (by fun_prop))
        ).aestronglyMeasurable (M * B + M * B) (ae_of_all _ fun p => ?_))
    rw [Finset.sum_sub_distrib]
    exact (abs_sub _ _).trans (add_le_add (hfb _) (hfb _))
  have hEBi (a) : Integrable (fun p => EB p a) (P.prod γ) := by
    have (b : Fin M) := (hf1 (τ b)).continuous
    exact ((hHi a.1).comp_fst γ).add (((integrable_dotProduct_prod_pi_gaussianReal
      (v := fun (z : (Fin M → Fin N → ℝ) × (∀ q : ℕ, (Fin (q + 1) → Fin N) → ℝ)) b =>
        deriv (f (τ b)) patternField[N, a.1, z.1 b]) (by fun_prop)
          fun _ _ => hD₁ _ _).const_mul w).const_mul _)
  obtain ⟨g₁, g₁0, -⟩ := hasGaussianLaw_perturbation N.succ_ne_zero hs' hy
    fun a : (Fin N → ℤˣ) × ℤˣ => snoc[a]
  obtain ⟨g₂, g₂0, -⟩ := hasGaussianLaw_perturbation hN hs hy (Prod.fst : (Fin N → ℤˣ) × ℤˣ → _)
  have hε1 : √(∫ z, κ z ∂P + (N : ℝ)⁻¹) + η ≤ ε := hε
  have hε2 : C₁ * ∫ z, e z ∂P ≤ C₁ * ε := by
    exact mul_le_mul_of_nonneg_left (by linarith) hC₁
  have hε3 : L * η ≤ L * ε := by
    have := Real.sqrt_nonneg (∫ z, κ z ∂P + (N : ℝ)⁻¹)
    exact mul_le_mul_of_nonneg_left (by linarith) hL
  constructor
  · have h2 := abs_integral_energy_snoc_sub_le hN (fun θ => (hf0 θ).measurable) τ hB hs hs' hy
      (Ψ := fun h => Real.log (∑ a, Real.exp (h a)))
      (Finset.measurable_fun_sum _ fun a _ => (measurable_pi_apply a).exp).log
      (fun h => abs_log_sum_exp_le_of_forall h fun a =>
        Finset.single_le_sum (f := fun a => |h a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a))
      (abs_integral_log_sum_exp_sub_le_of_covariance g₂ g₁ g₂0 g₁0 (hcov N hN s s' hs hs' y hy))
    have hcosh (p : ((Fin M → Fin N → ℝ) × (∀ q : ℕ, (Fin (q + 1) → Fin N) → ℝ)) ×
        (Fin M → ℝ)) : ∫ a, Real.exp (((a.2 : ℤ) : ℝ) *
          (w * ((fun b => deriv (f (τ b)) patternField[N, a.1, p.1.1 b]) ⬝ᵥ p.2)))
            ∂Measure.count.tilted (fun a : (Fin N → ℤˣ) × ℤˣ => H p.1 a.1) =
        ∫ σ : Fin N → ℤˣ, Real.cosh (w *
          ((fun b => deriv (f (τ b)) patternField[N, σ, p.1.1 b]) ⬝ᵥ p.2))
            ∂Measure.count.tilted (H p.1) := by
      rw [integral_count_tilted_prod_units (H p.1)]
      simp [Real.cosh_eq]
    let IA : (Fin M → Fin N → ℝ) × (∀ q : ℕ, (Fin (q + 1) → Fin N) → ℝ) → (Fin M → ℝ) → ℝ :=
      fun z t => Real.log (∫ a, Real.exp (∑ b, (f (τ b) (Real.cos θ * patternField[N, a.1, z.1 b] +
        Real.sin θ * (((a.2 : ℤ) : ℝ) * t b)) - f (τ b) patternField[N, a.1, z.1 b]))
          ∂Measure.count.tilted fun a : (Fin N → ℤˣ) × ℤˣ => H z a.1)
    let IB : (Fin M → Fin N → ℝ) × (∀ q : ℕ, (Fin (q + 1) → Fin N) → ℝ) → (Fin M → ℝ) → ℝ :=
      fun z t => Real.log (∫ σ : Fin N → ℤˣ, Real.cosh (w *
        ((fun b => deriv (f (τ b)) patternField[N, σ, z.1 b]) ⬝ᵥ t)) ∂Measure.count.tilted (H z))
    have hIA : Integrable (fun p => IA p.1 p.2) (P.prod γ) :=
      integrable_log_integral_exp_count_tilted_prod hHi hEAi
    have hIB : Integrable (fun p => IB p.1 p.2) (P.prod γ) :=
      (integrable_log_integral_exp_count_tilted_prod hHi hEBi).congr
        (ae_of_all _ fun p => congrArg Real.log (hcosh p))
    have h3 : ∫ z, ∫ t, Real.log (∑ a, Real.exp (EA (z, t) a)) ∂γ ∂P =
        Real.log 2 + ∫ z, Real.log (∑ σ, Real.exp (H z σ)) ∂P + ∫ z, ∫ t, IA z t ∂γ ∂P := by
      have := integral_log_sum_exp_prod_add hHi hEAi
      rwa [Fintype.card_units_int, Nat.cast_ofNat] at this
    have h4 : |c / 2 + ∫ z, ∫ t, IB z t ∂γ ∂P - ∫ z, ∫ t, IA z t ∂γ ∂P| ≤ C₁ * ∫ z, e z ∂P := by
      have h5 := abs_integral_le_integral_abs.trans (integral_mono (((integrable_const
        (c / 2)).add hIB.integral_prod_left).sub hIA.integral_prod_left).abs (hei.const_mul C₁)
          fun z => (key z).1)
      rw [integral_const_mul] at h5
      refine le_of_eq_of_le (congrArg _ ?_) h5
      rw [integral_sub' ((integrable_const _).add hIB.integral_prod_left) hIA.integral_prod_left,
        integral_add' (integrable_const _) hIB.integral_prod_left]
      simp
    have h5 := h2
    change |_ - ∫ z, ∫ t, Real.log (∑ a, Real.exp (EA (z, t) a)) ∂γ ∂P| ≤ _ at h5
    rw [h3] at h5
    replace h5 := abs_le.1 h5
    replace h4 := abs_le.1 h4
    have h8 : 0 ≤ C₁ * ∫ z, e z ∂P :=
      mul_nonneg hC₁ (integral_nonneg fun z => Real.sqrt_nonneg _)
    have h9 : 0 ≤ L * η := by positivity
    simp only [sum_snoc (X := ℤˣ)]
    change |_ - ∫ z, Real.log (∑ σ, Real.exp (H z σ)) ∂P -
      (Real.log 2 + c / 2 + ∫ z, ∫ t, IB z t ∂γ ∂P)| ≤ _
    exact abs_le.2 ⟨by linarith [h4.2, h5.1], by linarith [h4.1, h5.2]⟩
  · intro F A hF
    have hA : 0 ≤ A := (abs_nonneg _).trans (hF fun _ => (1, 1))
    have h2 := abs_integral_energy_snoc_sub_le hN (fun θ => (hf0 θ).measurable) τ hB hs hs' hy
      (Ψ := fun h => ∫ σ, F σ ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted h))
      (measurable_integral_pi_count_tilted (fun a => measurable_pi_apply a) fun _ =>
        measurable_const) (c := A)
      (fun h => (abs_integral_pi_count_tilted_le _ hF).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
      (fun h => abs_integral_pi_count_tilted_sub_le_of_covariance g₂ g₁ g₂0 g₁0
        (hcov N hN s s' hs hs' y hy) h hF)
    have hIA := integrable_integral_pi_count_tilted_det (R := Fin 2)
      (fun a => (hEAi a).aemeasurable) F
    have hIB := integrable_integral_pi_count_tilted_det (R := Fin 2)
      (fun a => (hEBi a).aemeasurable) F
    have h3 : |∫ z, (∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted
          fun a => EA (z, t) a) ∂γ) ∂P - ∫ z, (∫ t, ∫ σ, F σ ∂(Measure.pi fun _ : Fin 2 =>
            Measure.count.tilted fun a => EB (z, t) a) ∂γ) ∂P| ≤
        ∫ z, A * (2 * (4 * (C₁ * e z))) ∂P := by
      rw [← integral_sub hIA.integral_prod_left hIB.integral_prod_left]
      refine abs_integral_le_integral_abs.trans (integral_mono
        (hIA.integral_prod_left.sub hIB.integral_prod_left).abs
          (((((hei.const_mul _).const_mul _).const_mul _)).const_mul _) fun z => ?_)
      have h4 := (key z).2 (Fin 2) F A hF
      rw [Fintype.card_fin] at h4
      exact_mod_cast h4
    simp only [integral_const_mul] at h3
    refine (abs_sub_le _ _ _).trans ((add_le_add h2 h3).trans ?_)
    rw [Fintype.card_fin]
    push_cast
    calc _ = A * (10 * (L * η) + 8 * (C₁ * ∫ z, e z ∂P)) := by ring
      _ ≤ A * (10 * (L * ε) + 8 * (C₁ * ε)) := by gcongr
      _ = _ := by ring

end SpinGlasses

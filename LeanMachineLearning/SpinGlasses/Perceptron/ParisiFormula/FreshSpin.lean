/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedContinuousComp
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.CovarianceArrayLimit
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CascadeFieldOverlap
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropySemicontinuity
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreshPattern
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SquareIntegrableReweighting
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.ComonotonePair
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm

/-!
# The mean free energy of one fresh spin

Add one spin `z = ±1` to a perceptron with `N` spins. The new spin meets a Gaussian cavity field `g`
on the old configurations, and the free energy changes by `log ⟨cosh g⟩` and by terms which depend
only on the variance of the field. This file computes the limit of the mean of this number: it is
the Ising entropy of the overlap, up to the terms of the variance.

## Main results

* `SpinGlasses.exists_continuousMap_integral_log_integral_cosh`: `𝔼 log ⟨cosh g⟩` is a continuous
  function of the law of the arrays (overlap, covariance of `g`). Its value at a Ruelle cascade is
  the field functional of the covariance path.
* `SpinGlasses.exists_continuousMap_integral_cosh_tilt_pair`: the same for the average of
  `D(R₁₂) z₁ z₂`, where `z₁` and `z₂` are the new spins of two replicas. Its value at a cascade is
  the integral of `D` against the field overlap path.
* `SpinGlasses.exists_continuousMap_integral_cosh_tilt_overlap`: the same for the average of a
  function of the overlap. A fresh spin does not change its value at a cascade.
* `SpinGlasses.exists_tendsto_cascade_pair_overlapLaw`: Ruelle cascades approximate the law of the
  pair of an overlap `R` and a nondecreasing function `a(R)`.
* `SpinGlasses.exists_tendsto_isingEntropy_eq_of_fresh_spin`: if the covariance of `g` is in the
  limit a nondecreasing function `a` of the overlap `R`, and the new spin is in the limit
  exchangeable with the old ones, then `𝔼 log ⟨cosh g⟩` converges to a number `L` with
  `S(p) = L + (𝔼 R₁₂ a(R₁₂) - a(1)) / 2`, where `p` is the quantile path of `R₁₂`.
* `SpinGlasses.exists_tendsto_isingEntropy_eq_of_fresh_spin_dotProduct`: the same for the linear
  field `v z s ⬝ᵥ t` of a standard Gaussian vector `t`, for any disorder `z` and any random measure
  on the states `s`.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace SpinGlasses

/-- **The mean free energy of a fresh spin as a functional of the overlap arrays.** There is a
continuous function `Φ` on the laws of arrays of pairs with two properties.

* Let `G` be a random probability measure on a space `S`, and let `g` be a centered Gaussian process
  on `S`, independent of `G`, whose covariance is the second component of `q` and whose variance is
  at most `v`. Then `𝔼 log ∫ cosh(g s) dG(s)` is the value of `Φ` at the law of the array
  `q (σ l) (σ l')`, where `σ` is a sample from `G`.
* If the second component is the overlap `h` of a Ruelle cascade with the top value `h r`, then the
  value is the field functional of `h` plus `h r / 2`. -/
theorem exists_continuousMap_integral_log_integral_cosh (v : ℝ≥0) :
    ∃ Φ : C(ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ), ℝ),
      (∀ (S : Type) [MeasurableSpace S] (q : S → S → ℝ × ℝ), Measurable (uncurry q) →
        (∀ s, (q s s).2 ≤ v) →
        ∀ (A : Type) [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
          (G : A → Measure S) [∀ a, IsProbabilityMeasure (G a)], Measurable G →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (g : S → Ω → ℝ),
        Measurable (uncurry g) → IsGaussianProcess g P → (∀ s, ∫ ω, g s ω ∂P = 0) →
        (∀ s t, ∫ ω, g s ω * g t ω ∂P = (q s t).2) →
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ),
          (Λ : Measure (ℕ → ℕ → ℝ × ℝ)) = (μ.bind fun a => Measure.infinitePi fun _ : ℕ => G a).map
            (fun σ l l' => q (σ l) (σ l')) →
          Φ Λ = ∫ a, ∫ ω, Real.log (∫ s, Real.cosh (g s ω) ∂G a) ∂P ∂μ) ∧
      ∀ {r : ℕ} {ζ h q : ℕ → ℝ}, (∀ p < r, 0 < ζ p) → (∀ p < r, ζ p < 1) →
        StrictMonoOn ζ (Iio r) → MonotoneOn h (Iic r) → h 0 = 0 → h r ≤ v →
        ∀ {G : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) → Measure (Fin r → ℕ)}
          [∀ u, IsProbabilityMeasure (G u)], Measurable G →
        (∀ᵐ u ∂cascadeLaw(ζ), ∀ α, G u {α} = (∏ p, leafLabel u α p) /
          ∑' β : Fin r → ℕ, ∏ p, leafLabel u β p) →
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ), (Λ : Measure (ℕ → ℕ → ℝ × ℝ)) =
            ((cascadeLaw(ζ)).bind fun u => Measure.infinitePi fun _ : ℕ => G u).map
              (fun σ k k' => (q (Fin.prefixOverlap (σ k) (σ k')),
                h (Fin.prefixOverlap (σ k) (σ k')))) →
        Φ Λ = isingFieldFunctional (r + 1) cascadePartition[r, ζ] (fun i => h (i - 1)) +
          h r / 2 := by
  obtain ⟨Φ, hΦ⟩ := exists_continuousMap_integral_log_integral_comp.{0, 0, 0}
    (X := ℝ × ℝ) continuous_snd v (φ := Real.cosh) (K := 1) (K' := 1) Real.continuous_cosh
    Real.cosh_pos (fun x => by rw [one_mul]; exact Real.cosh_le_exp_abs x)
    fun x => by
      rw [one_mul]
      exact (inv_le_one_of_one_le₀ (Real.one_le_cosh x)).trans (Real.one_le_exp (abs_nonneg x))
  have hΦ' := fun (S : Type) [MeasurableSpace S] (q : S → S → ℝ × ℝ) (hqm : Measurable (uncurry q))
      (hq1 : ∀ s, (q s s).2 ≤ v) (A : Type) [MeasurableSpace A] (μ : Measure A)
      [IsProbabilityMeasure μ]
      (G : A → Measure S) [∀ a, IsProbabilityMeasure (G a)] (hG : Measurable G)
      (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (g : S → Ω → ℝ) (hgm : Measurable (uncurry g))
      (hg : IsGaussianProcess g P) (hg0 : ∀ s, ∫ ω, g s ω ∂P = 0)
      (hgq : ∀ s t, ∫ ω, g s ω * g t ω ∂P = (q s t).2) =>
    (hΦ S q hqm A μ G hG Ω P g hgm hg hg0 (fun s => by simpa [sq, hgq] using hq1 s) hgq).2
  refine ⟨Φ, hΦ', fun {r ζ h q} hζ0 hζ1 hmono hh hh0 hhv G _ hGm hG Λ hΛ => ?_⟩
  have hinc : ∀ p < r, h p ≤ h (p + 1) := fun p hp => hh hp.le hp p.le_succ
  rw [hΦ' _
    (fun α β : Fin r → ℕ => (q (Fin.prefixOverlap α β), h (Fin.prefixOverlap α β)))
    (measurable_of_countable _) (fun α => by
      simpa only [Fin.prefixOverlap_self, Fin.val_last] using hhv) _ cascadeLaw(ζ) G hGm _
    labelLaw(fun _ => gaussianReal 0 1) _ (measurable_from_prod_countable_right fun α => by
      simp only [leafLabel_def, uncurry]; fun_prop)
    (isGaussianProcess_leafField fun p => √(h (p + 1) - h p))
    (integral_leafField fun p => √(h (p + 1) - h p)) (fun α β => by
      simpa [hh0] using integral_sqrt_mul_leafField_mul (q := h) (ψ := id) zero_le_one hinc α β)
    Λ hΛ]
  have hL := Real.lipschitzWith_log_cosh
  have hc := lipschitzWith_log_cosh_sub_const (h r / 2)
  have h1 := integral_integral_log_integral_exp_cascade hζ0 hζ1 hmono hh hh0 hL hG
  simp only [Real.exp_log (Real.cosh_pos _)] at h1
  rw [h1, stepPathRecursion_cascade hL.continuous.measurable hL.isBigO_one_add_abs hζ0 hζ1 hmono hh
    hh0, isingFieldFunctional_def]
  simp only [Nat.add_sub_cancel]
  rw [stepPathRecursion_cascade hc.continuous.measurable hc.isBigO_one_add_abs hζ0 hζ1 hmono hh hh0]
  simp only [sub_eq_add_neg _ (h r / 2)]
  rw [parisiRecursion_add_const hL.continuous.measurable hL.isBigO_one_add_abs]
  ring

/-- **Two replicas with a fresh spin.** The average of a bounded continuous function `F` of the
first component of `q` and of the fields at two replicas, under the density `cosh g`, is a
continuous function of the law of the arrays. At a cascade, the field is a sum over the levels. -/
private theorem exists_continuousMap_integral_cosh_tilt (v : ℝ≥0) {F : ℝ × ℝ × ℝ → ℝ}
    (hF : Continuous F) {M : ℝ} (hM : ∀ x, |F x| ≤ M) :
    ∃ Ψ : C(ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ), ℝ),
      (∀ (S : Type) [MeasurableSpace S] (q : S → S → ℝ × ℝ), Measurable (uncurry q) →
        (∀ s, (q s s).2 ≤ v) →
        ∀ (A : Type) [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
          (G : A → Measure S) [∀ a, IsProbabilityMeasure (G a)], Measurable G →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (g : S → Ω → ℝ),
        Measurable (uncurry g) → IsGaussianProcess g P → (∀ s, ∫ ω, g s ω ∂P = 0) →
        (∀ s t, ∫ ω, g s ω * g t ω ∂P = (q s t).2) →
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ),
          (Λ : Measure (ℕ → ℕ → ℝ × ℝ)) = (μ.bind fun a => Measure.infinitePi fun _ : ℕ => G a).map
            (fun σ l l' => q (σ l) (σ l')) →
          Ψ Λ = ∫ a, ∫ ω, (∫ s, Real.cosh (g s ω) ∂G a)⁻¹ ^ 2 *
            ∫ σ : Fin 2 → S, F ((q (σ 0) (σ 1)).1, g (σ 0) ω, g (σ 1) ω) *
              ∏ k, Real.cosh (g (σ k) ω) ∂Measure.pi (fun _ => G a) ∂P ∂μ) ∧
      ∀ {r : ℕ} {ζ h q : ℕ → ℝ}, (∀ p < r, 0 < ζ p) → (∀ p < r, ζ p < 1) →
        StrictMonoOn ζ (Iio r) → MonotoneOn h (Iic r) → h 0 = 0 → h r ≤ v →
        ∀ {G : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) → Measure (Fin r → ℕ)}
          [∀ u, IsProbabilityMeasure (G u)], Measurable G →
        (∀ᵐ u ∂cascadeLaw(ζ), ∀ α, G u {α} = (∏ p, leafLabel u α p) /
          ∑' β : Fin r → ℕ, ∏ p, leafLabel u β p) →
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ), (Λ : Measure (ℕ → ℕ → ℝ × ℝ)) =
            ((cascadeLaw(ζ)).bind fun u => Measure.infinitePi fun _ : ℕ => G u).map
              (fun σ k k' => (q (Fin.prefixOverlap (σ k) (σ k')),
                h (Fin.prefixOverlap (σ k) (σ k')))) →
        Ψ Λ = ∫ u, ∫ ℓ, (∫ α, ∏ i : Unit, Real.cosh (∑ p : Fin r, √(h (p + 1) - h p) *
            leafLabel ℓ α p i) ∂G u)⁻¹ ^ Fintype.card (Fin 2) *
          ∫ σ : Fin 2 → Fin r → ℕ, F (q (Fin.prefixOverlap (σ 0) (σ 1)),
            ∑ p : Fin r, √(h (p + 1) - h p) * leafLabel ℓ (σ 0) p (),
            ∑ p : Fin r, √(h (p + 1) - h p) * leafLabel ℓ (σ 1) p ()) *
            ∏ k, ∏ i : Unit, Real.cosh (∑ p : Fin r, √(h (p + 1) - h p) * leafLabel ℓ (σ k) p i)
              ∂Measure.pi (fun _ => G u)
          ∂labelLaw(fun _ => Measure.pi fun _ : Unit => gaussianReal 0 1) ∂cascadeLaw(ζ) := by
  obtain ⟨Ψ, hΨ⟩ := exists_continuousMap_integral_tilted_pi_gaussian_of_integral_sq_le.{0, 0, 0}
    (X := ℝ × ℝ) (O := ℝ) (κ := Unit) (R := Fin 2) continuous_fst
    (covK := fun x _ _ => x.2) (by fun_prop) (A := fun y => Real.cosh (y ())) (by fun_prop) one_pos
    (fun y => Real.one_le_cosh _) (2 * Real.exp (v * 2 ^ 2 / 2))
    (F := fun p => F (p.1 0 1, p.2 0 (), p.2 1 ())) (by fun_prop)
    ((abs_nonneg _).trans (hM 0)) fun p => hM _
  have hsq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P)
      (h0 : ∫ ω, Z ω ∂P = 0) (hv : ∫ ω, Z ω ^ 2 ∂P ≤ v) :
      Integrable (fun ω => Real.cosh (Z ω) ^ 2) P ∧
        ∫ ω, Real.cosh (Z ω) ^ 2 ∂P ≤ 2 * Real.exp (v * 2 ^ 2 / 2) := by
    have := (hZ.hasSubgaussianMGF_of_integral_sq_le h0 hv).integrable_and_integral_abs_comp_pow_le
      Real.continuous_cosh.measurable zero_le_one (c := 1) (fun x => by
        rw [one_mul, one_mul, abs_of_pos (Real.cosh_pos x)]; exact Real.cosh_le_exp_abs x) 2
    simpa [abs_of_pos (Real.cosh_pos _)] using this
  have hΨ' := fun (S : Type) [MeasurableSpace S] (q : S → S → ℝ × ℝ) (hqm : Measurable (uncurry q))
      (hq1 : ∀ s, (q s s).2 ≤ v) (A : Type) [MeasurableSpace A] (μ : Measure A)
      [IsProbabilityMeasure μ]
      (G : A → Measure S) [∀ a, IsProbabilityMeasure (G a)] (hG : Measurable G)
      (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (g : S × Unit → Ω → ℝ)
      (hgm : Measurable (uncurry g))
      (hg : IsGaussianProcess g P) (hg0 : ∀ s, ∫ ω, g s ω ∂P = 0)
      (hgq : ∀ s t i j, ∫ ω, g (s, i) ω * g (t, j) ω ∂P = (q s t).2) =>
    have h2 (s : S) : ∫ ω, g (s, ()) ω ^ 2 ∂P ≤ v := by simpa [sq, hgq] using hq1 s
    hΨ S q hqm A μ G hG Ω P g hgm hg hg0 hgq
      (fun s => (hsq (hg.hasGaussianLaw_eval _) (hg0 _) (h2 s)).1)
      fun s => (hsq (hg.hasGaussianLaw_eval _) (hg0 _) (h2 s)).2
  refine ⟨Ψ, fun S _ q hqm hq1 A _ μ _ G _ hG Ω _ P g hgm hg hg0 hgq Λ hΛ => ?_,
    fun {r ζ h q} hζ0 hζ1 hmono hh hh0 hhv G _ hGm hG Λ hΛ => ?_⟩
  · simpa using hΨ' S q hqm hq1 A μ G hG Ω P (fun x => g x.1) (by
      exact hgm.comp (measurable_fst.fst.prodMk measurable_snd)) (hg.comp_right Prod.fst)
      (fun x => hg0 x.1) (fun s t _ _ => hgq s t) Λ hΛ
  · rw [hΨ' _
      (fun α β : Fin r → ℕ => (q (Fin.prefixOverlap α β), h (Fin.prefixOverlap α β)))
      (measurable_of_countable _) (fun α => by
        simpa only [Fin.prefixOverlap_self, Fin.val_last] using hhv) _ cascadeLaw(ζ) G hGm _
      labelLaw(fun _ => Measure.pi fun _ : Unit => gaussianReal 0 1)
      (fun x ℓ => ∑ p : Fin r, √(h (p + 1) - h p) * leafLabel ℓ x.1 p x.2)
      (measurable_from_prod_countable_right fun x => by
        simp only [leafLabel_def, uncurry]; fun_prop)
      (isGaussianProcess_leafField_pi fun p => √(h (p + 1) - h p))
      (integral_leafField_pi fun p => √(h (p + 1) - h p))
      (fun α β i j => by simpa using integral_sqrt_leafField_pi_mul hh hh0 α β i j) Λ hΛ]
    simp

/-- **The product of two fresh spins as a functional of the overlap arrays.** Let `D` be a bounded
continuous function. There is a continuous function `Ψ` on the laws of arrays of pairs with two
properties.

* For `G` and `g` as in `exists_continuousMap_integral_log_integral_cosh`, the value of `Ψ` at the
  law of the array `q (σ l) (σ l')` is the mean of `D(q₁₂) tanh(g σ₁) tanh(g σ₂)` under two replicas
  with the density proportional to `cosh g`. This is the mean of `D(q₁₂) z₁ z₂` for the spins `z₁`
  and `z₂` of the two replicas at the new coordinate.
* For a Ruelle cascade with the pair of overlaps `(q, h)`, the value is the integral of `D` of the
  path of `q` against the field overlap path of `h`. -/
theorem exists_continuousMap_integral_cosh_tilt_pair (v : ℝ≥0) (D : ℝ →ᵇ ℝ) :
    ∃ Ψ : C(ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ), ℝ),
      (∀ (S : Type) [MeasurableSpace S] (q : S → S → ℝ × ℝ), Measurable (uncurry q) →
        (∀ s, (q s s).2 ≤ v) →
        ∀ (A : Type) [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
          (G : A → Measure S) [∀ a, IsProbabilityMeasure (G a)], Measurable G →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (g : S → Ω → ℝ),
        Measurable (uncurry g) → IsGaussianProcess g P → (∀ s, ∫ ω, g s ω ∂P = 0) →
        (∀ s t, ∫ ω, g s ω * g t ω ∂P = (q s t).2) →
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ),
          (Λ : Measure (ℕ → ℕ → ℝ × ℝ)) = (μ.bind fun a => Measure.infinitePi fun _ : ℕ => G a).map
            (fun σ l l' => q (σ l) (σ l')) →
          Ψ Λ = ∫ a, ∫ ω, (∫ s, Real.cosh (g s ω) ∂G a)⁻¹ ^ 2 *
            ∫ σ : Fin 2 → S, D (q (σ 0) (σ 1)).1 *
              (Real.tanh (g (σ 0) ω) * Real.tanh (g (σ 1) ω)) *
                ∏ k, Real.cosh (g (σ k) ω) ∂Measure.pi (fun _ => G a) ∂P ∂μ) ∧
      ∀ {r : ℕ} {ζ h q : ℕ → ℝ}, (∀ p < r, 0 < ζ p) → (∀ p < r, ζ p < 1) →
        StrictMonoOn ζ (Iio r) → MonotoneOn h (Iic r) → h 0 = 0 → h r ≤ v →
        MonotoneOn q (Iic r) → q 0 = 0 →
        ∀ {G : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) → Measure (Fin r → ℕ)}
          [∀ u, IsProbabilityMeasure (G u)], Measurable G →
        (∀ᵐ u ∂cascadeLaw(ζ), ∀ α, G u {α} = (∏ p, leafLabel u α p) /
          ∑' β : Fin r → ℕ, ∏ p, leafLabel u β p) →
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ), (Λ : Measure (ℕ → ℕ → ℝ × ℝ)) =
            ((cascadeLaw(ζ)).bind fun u => Measure.infinitePi fun _ : ℕ => G u).map
              (fun σ k k' => (q (Fin.prefixOverlap (σ k) (σ k')),
                h (Fin.prefixOverlap (σ k) (σ k')))) →
        Ψ Λ = ∫ u in (0 : ℝ)..1,
          D (stepPath (r + 1) cascadePartition[r, ζ] (fun i => q (i - 1)) u) *
            fieldOverlapPath (r + 1) cascadePartition[r, ζ] (fun i => h (i - 1)) u := by
  have ht (x : ℝ) : |Real.tanh x| ≤ 1 := (Real.abs_tanh_lt_one x).le
  obtain ⟨Ψ, hΨ, hΨc⟩ := exists_continuousMap_integral_cosh_tilt v
    (F := fun x => D x.1 * (Real.tanh x.2.1 * Real.tanh x.2.2)) (M := ‖D‖)
    (by have := Real.continuous_tanh; fun_prop) fun x => by
      rw [abs_mul, abs_mul]
      exact (mul_le_mul (D.norm_coe_le_norm _) (mul_le_mul (ht _) (ht _) (abs_nonneg _) zero_le_one)
        (by positivity) (norm_nonneg D)).trans_eq (by ring)
  exact ⟨Ψ, hΨ, fun {r ζ h q} hζ0 hζ1 hmono hh hh0 hhv hq hq0 G _ hGm hG Λ hΛ =>
    (hΨc hζ0 hζ1 hmono hh hh0 hhv hGm hG Λ hΛ).trans
      (integral_cascade_tilt_cosh_pair_eq_integral_fieldOverlapPath hζ0 hζ1 hmono hh hh0 hq hq0 hGm
        hG (K := Fin 2) D (k := 0) (l := 1) (by simp) ())⟩

/-- **A fresh spin does not change the law of the overlap.** Let `D` be a bounded continuous
function. The average of `D` of the overlap of two replicas, under the density `cosh g` of a fresh
spin, is a continuous function of the law of the arrays. At a Ruelle cascade the value is the
average without the density, which is the integral of `D` of the overlap path. -/
theorem exists_continuousMap_integral_cosh_tilt_overlap (v : ℝ≥0) (D : ℝ →ᵇ ℝ) :
    ∃ Ψ : C(ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ), ℝ),
      (∀ (S : Type) [MeasurableSpace S] (q : S → S → ℝ × ℝ), Measurable (uncurry q) →
        (∀ s, (q s s).2 ≤ v) →
        ∀ (A : Type) [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
          (G : A → Measure S) [∀ a, IsProbabilityMeasure (G a)], Measurable G →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (g : S → Ω → ℝ),
        Measurable (uncurry g) → IsGaussianProcess g P → (∀ s, ∫ ω, g s ω ∂P = 0) →
        (∀ s t, ∫ ω, g s ω * g t ω ∂P = (q s t).2) →
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ),
          (Λ : Measure (ℕ → ℕ → ℝ × ℝ)) = (μ.bind fun a => Measure.infinitePi fun _ : ℕ => G a).map
            (fun σ l l' => q (σ l) (σ l')) →
          Ψ Λ = ∫ a, ∫ ω, (∫ s, Real.cosh (g s ω) ∂G a)⁻¹ ^ 2 *
            ∫ σ : Fin 2 → S, D (q (σ 0) (σ 1)).1 *
              ∏ k, Real.cosh (g (σ k) ω) ∂Measure.pi (fun _ => G a) ∂P ∂μ) ∧
      ∀ {r : ℕ} {ζ h q : ℕ → ℝ}, (∀ p < r, 0 < ζ p) → (∀ p < r, ζ p < 1) →
        StrictMonoOn ζ (Iio r) → MonotoneOn h (Iic r) → h 0 = 0 → h r ≤ v →
        MonotoneOn q (Iic r) → q 0 = 0 →
        ∀ {G : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) → Measure (Fin r → ℕ)}
          [∀ u, IsProbabilityMeasure (G u)], Measurable G →
        (∀ᵐ u ∂cascadeLaw(ζ), ∀ α, G u {α} = (∏ p, leafLabel u α p) /
          ∑' β : Fin r → ℕ, ∏ p, leafLabel u β p) →
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ), (Λ : Measure (ℕ → ℕ → ℝ × ℝ)) =
            ((cascadeLaw(ζ)).bind fun u => Measure.infinitePi fun _ : ℕ => G u).map
              (fun σ k k' => (q (Fin.prefixOverlap (σ k) (σ k')),
                h (Fin.prefixOverlap (σ k) (σ k')))) →
        Ψ Λ = ∫ u in (0 : ℝ)..1,
          D (stepPath (r + 1) cascadePartition[r, ζ] (fun i => q (i - 1)) u) := by
  obtain ⟨Ψ, hΨ, hΨc⟩ := exists_continuousMap_integral_cosh_tilt v (F := fun x => D x.1)
    (M := ‖D‖) (by fun_prop) fun x => D.norm_coe_le_norm _
  refine ⟨Ψ, hΨ, fun {r ζ h q} hζ0 hζ1 hmono hh hh0 hhv hq hq0 G _ hGm hG Λ hΛ =>
    (hΨc hζ0 hζ1 hmono hh hh0 hhv hGm hG Λ hΛ).trans ?_⟩
  have key := integral_cascade_tilt_gaussian_overlap_eq hζ0 hζ1 Real.lipschitzWith_log_cosh
    (fun p => √(h (p + 1) - h p)) (ι := Unit) hmono hG (K := Fin 2) (F := fun Q => D (q (Q 0 1)))
    (C := ‖D‖) fun Q => D.norm_coe_le_norm _
  simp only [Real.exp_sum, Real.exp_log (Real.cosh_pos _)] at key
  rw [Fintype.card_fin]
  exact key.trans (integral_cascade_overlap_eq_integral_stepPath hζ0 hζ1 hmono hq hq0 hGm hG
    (K := Fin 2) D (by simp))

/-- A function `D` in `ℝ →ᵇ ℝ` times the identity is on `[-1, 1]` equal to a function in
`ℝ →ᵇ ℝ`. -/
theorem exists_boundedContinuousFunction_eq_mul_self (D : ℝ →ᵇ ℝ) :
    ∃ E : ℝ →ᵇ ℝ, ∀ x ∈ Icc (-1 : ℝ) 1, E x = D x * x :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun x => D x * max (-1) (min 1 x))
    (by fun_prop) (‖D‖ * 1) fun x => by
      rw [norm_mul]
      exact mul_le_mul (D.norm_coe_le_norm x) (abs_le.2 ⟨le_max_left _ _,
        max_le (by norm_num) (min_le_left _ _)⟩) (norm_nonneg _) (norm_nonneg _), fun x hx => by
    simp [min_eq_right hx.2, max_eq_right hx.1]⟩

/-- **Ruelle cascades approximate a pair of synchronized overlaps.** Let `Λ'` be the law of an array
of pairs. Suppose that the first component `R` has a law `Γ` with the Ghirlanda–Guerra identities
and the diagonal `1`, and that the second component is positive semidefinite and equal to `a(R)` off
the diagonal and to `a 1` on it, where `a` is nondecreasing and `0 ≤ a 0`. Then `Λ'` is the limit of
the laws of the pairs `(q₁, q₂)` of overlaps in cascades. The step paths of `q₁` and `q₂` converge
almost everywhere to the quantile path `p` of `Γ` and to `a ∘ p`. The function `a` need not be
continuous. -/
theorem exists_tendsto_cascade_pair_overlapLaw {Λ' : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)}
    {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure _))
    (hΛΓ : (Λ' : Measure (ℕ → ℕ → ℝ × ℝ)).map (fun X k k' => (X k k').1) = Γ)
    {a : ℝ → ℝ} (ha : Monotone a) (ha0 : 0 ≤ a 0)
    (haΛ : ∀ᵐ X ∂(Λ' : Measure (ℕ → ℕ → ℝ × ℝ)), ∀ k,
      (∀ k', k ≠ k' → (X k k').2 = a (X k k').1) ∧ (X k k).2 = a 1)
    (hpsd2 : ∀ᵐ X ∂(Λ' : Measure (ℕ → ℕ → ℝ × ℝ)),
      (Matrix.of fun k k' => (X k k').2).PosSemidef)
    {p : ℝ → ℝ} (hp : IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p) :
    ∃ (r : ℕ → ℕ) (ζ q₁ q₂ : ℕ → ℕ → ℝ)
      (G : ∀ n, Kernel ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) (Fin (r n) → ℕ))
      (Λ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)),
      (∀ n, IsMarkovKernel (G n)) ∧ (∀ n, ∀ p < r n, 0 < ζ n p) ∧ (∀ n, ∀ p < r n, ζ n p < 1) ∧
      (∀ n, StrictMonoOn (ζ n) (Iio (r n))) ∧ (∀ n, MonotoneOn (q₁ n) (Iic (r n))) ∧
      (∀ n, q₁ n 0 = 0) ∧ (∀ n, MonotoneOn (q₂ n) (Iic (r n))) ∧ (∀ n, q₂ n 0 = 0) ∧
      (∀ n, q₂ n (r n) = a 1) ∧
      (∀ n, ∀ᵐ u ∂cascadeLaw(ζ n), ∀ α, G n u {α} = (∏ p, leafLabel u α p) /
        ∑' β : Fin (r n) → ℕ, ∏ p, leafLabel u β p) ∧
      (∀ n, (Λ n : Measure (ℕ → ℕ → ℝ × ℝ)) =
        ((cascadeLaw(ζ n)).bind fun u => Measure.infinitePi fun _ : ℕ => G n u).map
          (fun σ k k' => (q₁ n (Fin.prefixOverlap (σ k) (σ k')),
            q₂ n (Fin.prefixOverlap (σ k) (σ k'))))) ∧
      Tendsto Λ atTop (𝓝 Λ') ∧
      (∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun n => stepPath (r n + 1)
        cascadePartition[r n, ζ n] (fun i => q₁ n (i - 1)) u) atTop (𝓝 (p u))) ∧
      ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun n => stepPath (r n + 1)
        cascadePartition[r n, ζ n] (fun i => q₂ n (i - 1)) u) atTop (𝓝 (a (p u))) := by
  obtain ⟨ΓS, θ₁, θ₂, hGG, hθ₁c, hθ₂c, hθ₁m, hθ₂m, hθ₁0, hθ₂0, hθ₁1, hθ₂1, hΘΓ'⟩ :=
    exists_isGhirlandaGuerraOverlapLaw_map_prodMk_eq hΓ hΛΓ ha ha0 haΛ hpsd2
  let Θ : (ℕ → ℕ → ℝ) → ℕ → ℕ → ℝ × ℝ := fun R k k' => (θ₁ (R k k'), θ₂ (R k k'))
  have hΘ : Continuous Θ := by fun_prop
  have hΘΓ : ΓS.map Θ = Λ' := ProbabilityMeasure.toMeasure_injective hΘΓ'
  have h01 : Measurable fun R : ℕ → ℕ → ℝ => R 0 1 := by fun_prop
  -- the quantile paths of `S` and of `R = θ₁(S)`
  obtain ⟨P', hP'⟩ := exists_isQuantilePath hGG
  have hpP : p =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun u => θ₁ (P' u) := by
    refine hp.ae_eq (hP'.comp hθ₁m hθ₁0.ge hθ₁1.le ?_)
    rw [← hΛΓ, ← hΘΓ', Measure.map_map (by fun_prop) hΘ.measurable,
      Measure.map_map h01 (by fun_prop)]
    rfl
  have haP : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), θ₂ (P' u) = a (p u) := by
    have h1 : ∀ᵐ R ∂(ΓS : Measure (ℕ → ℕ → ℝ)), θ₂ (R 0 1) = a (θ₁ (R 0 1)) :=
      (ae_of_ae_map hΘ.measurable.aemeasurable (hΘΓ'.symm ▸ haΛ)).mono fun R hR =>
        (hR 0).1 1 zero_ne_one
    filter_upwards [hP'.ae_comp (measurableSet_eq_fun hθ₂c.measurable
      (ha.measurable.comp hθ₁c.measurable)) h1, hpP] with u hu hu'
    exact hu.trans (congrArg a hu'.symm)
  -- approximation by cascades
  obtain ⟨Γ', hΓ', h⟩ := exists_tendsto_cascade_overlapLaw hGG
  choose hΓg r ζ q' hζ0 hζ1 hmono hq hq0 hqr hq01 using h
  have hqm' := fun n => (hq n).monotoneOn
  have hstep := fun n => isStepPath_cascade (hζ0 n) (hζ1 n) (hmono n) (hqm' n) (hq0 n)
  have hquant := fun n => isQuantilePath_cascade (hζ0 n) (hζ1 n) (hmono n) (hqm' n) (hq0 n) (hqr n)
    (hq01 n)
  have hlimP := IsQuantilePath.ae_tendsto hΓ' hquant hP'
  have hΓΘ : Tendsto (fun n => (Γ' n).map Θ) atTop (𝓝 Λ') := by
    rw [← hΘΓ]
    exact ((ProbabilityMeasure.continuous_map hΘ).tendsto ΓS).comp hΓ'
  have hker (n : ℕ) := exists_kernel_cascade_of_map_apply_zero_one_eq (hζ0 n) (hζ1 n) (hmono n)
    (hqm' n) (hq0 n) (by simpa only [hqr n] using hΓg n) (hq01 n)
  choose G' hGp hG' hΓeq using hker
  have hlaw (n : ℕ) : ((Γ' n).map Θ : Measure (ℕ → ℕ → ℝ × ℝ)) =
      ((cascadeLaw(ζ n)).bind fun u => Measure.infinitePi fun _ : ℕ => G' n u).map
        (fun σ k k' => ((θ₁ ∘ q' n) (Fin.prefixOverlap (σ k) (σ k')),
          (θ₂ ∘ q' n) (Fin.prefixOverlap (σ k) (σ k')))) := by
    change (Γ' n : Measure (ℕ → ℕ → ℝ)).map Θ = _
    rw [hΓeq n, Measure.map_map hΘ.measurable (measurable_array_of_uncurry
      (K := fun α β : Fin (r n) → ℕ => q' n (Fin.prefixOverlap α β)) (measurable_of_countable _))]
    rfl
  have hq'P := ae_tendsto_stepPath_comp hstep hθ₁m hθ₁c hθ₁0 hlimP
  have ha_p := ae_tendsto_stepPath_comp hstep hθ₂m hθ₂c hθ₂0 hlimP
  exact ⟨r, ζ, fun n => θ₁ ∘ q' n, fun n => θ₂ ∘ q' n, G', fun n => (Γ' n).map Θ, hGp, hζ0, hζ1,
    hmono, fun n => hθ₁m.comp_monotoneOn (hqm' n), fun n => by simp only [comp_apply, hq0, hθ₁0],
    fun n => hθ₂m.comp_monotoneOn (hqm' n), fun n => by simp only [comp_apply, hq0, hθ₂0],
    fun n => by simp only [comp_apply, hqr, hθ₂1], hG', hlaw, hΓΘ,
    by filter_upwards [hq'P, hpP] with u h1 h2 using h2 ▸ h1,
    by filter_upwards [ha_p, haP] with u h1 h2 using h2 ▸ h1⟩

/-- **The increment of the free energy at a fresh spin is at least the entropy.** Let `G i` be
random probability measures, and let `g i` be centered Gaussian processes with bounded variances.
Let `Λ i` be the law of the array of the pairs (overlap, covariance of `g i`) of a sample from
`G i`. Assume:

* `Λ i` converges to `Λ'`, and the first component `R` of `Λ'` has a law `Γ` with the
  Ghirlanda–Guerra identities and the diagonal `1`;
* under `Λ'`, the second component is `a(R)` off the diagonal and `a 1` on it, where `a` is
  nondecreasing and `0 ≤ a 0`;
* under the law of two replicas with the density `cosh (g i)`, the difference of the means of
  `D(R₁₂) z₁ z₂`, for the new spins `z₁` and `z₂`, and of `E(R₁₂)` tends to `0`, for all bounded
  continuous `D` and `E` with `E x = x D x` on `[-1, 1]`. This is the exchangeability of the new
  spin with the old ones.

Then `𝔼 log ∫ cosh(g i s) dG i(s)` converges to a number `L`, and the Ising entropy of the quantile
path of the overlap is `L + (𝔼 R₁₂ a(R₁₂) - a 1) / 2`. -/
theorem exists_tendsto_isingEntropy_eq_of_fresh_spin {ι : Type*} {l : Filter ι} [l.NeBot]
    {S A Ω : ι → Type} [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSpace (Ω i)] {q : ∀ i, S i → S i → ℝ × ℝ}
    (hqm : ∀ i, Measurable (uncurry (q i))) {v : ℝ≥0} (hv : ∀ i s, (q i s s).2 ≤ v)
    {μ : ∀ i, Measure (A i)} [∀ i, IsProbabilityMeasure (μ i)] {G : ∀ i, A i → Measure (S i)}
    [∀ i a, IsProbabilityMeasure (G i a)] (hG : ∀ i, Measurable (G i)) {P : ∀ i, Measure (Ω i)}
    {g : ∀ i, S i → Ω i → ℝ} (hgm : ∀ i, Measurable (uncurry (g i)))
    (hg : ∀ i, IsGaussianProcess (g i) (P i)) (hg0 : ∀ i s, ∫ ω, g i s ω ∂P i = 0)
    (hgq : ∀ i s t, ∫ ω, g i s ω * g i t ω ∂P i = (q i s t).2)
    {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)}
    (hΛ : ∀ i, (Λ i : Measure (ℕ → ℕ → ℝ × ℝ)) =
      ((μ i).bind fun a => Measure.infinitePi fun _ : ℕ => G i a).map
        fun σ k k' => q i (σ k) (σ k'))
    {Λ' : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)} (hlim : Tendsto Λ l (𝓝 Λ'))
    {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure _))
    (hΛΓ : (Λ' : Measure (ℕ → ℕ → ℝ × ℝ)).map (fun X k k' => (X k k').1) = Γ)
    {a : ℝ → ℝ} (ha : Monotone a) (ha0 : 0 ≤ a 0)
    (haΛ : ∀ᵐ X ∂(Λ' : Measure (ℕ → ℕ → ℝ × ℝ)), ∀ k,
      (∀ k', k ≠ k' → (X k k').2 = a (X k k').1) ∧ (X k k).2 = a 1)
    (hexch : ∀ D E : ℝ →ᵇ ℝ, (∀ x ∈ Icc (-1 : ℝ) 1, E x = D x * x) →
      Tendsto (fun i => (∫ a, ∫ ω, (∫ s, Real.cosh (g i s ω) ∂G i a)⁻¹ ^ 2 *
        ∫ σ : Fin 2 → S i, D (q i (σ 0) (σ 1)).1 *
          (Real.tanh (g i (σ 0) ω) * Real.tanh (g i (σ 1) ω)) *
            ∏ k, Real.cosh (g i (σ k) ω) ∂Measure.pi (fun _ => G i a) ∂P i ∂μ i) -
        ∫ a, ∫ ω, (∫ s, Real.cosh (g i s ω) ∂G i a)⁻¹ ^ 2 *
          ∫ σ : Fin 2 → S i, E (q i (σ 0) (σ 1)).1 *
            ∏ k, Real.cosh (g i (σ k) ω) ∂Measure.pi (fun _ => G i a) ∂P i ∂μ i) l (𝓝 0))
    {p : ℝ → ℝ} (hp : IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p) :
    ∃ L : ℝ, Tendsto (fun i => ∫ a, ∫ ω, Real.log (∫ s, Real.cosh (g i s ω) ∂G i a) ∂P i ∂μ i) l
        (𝓝 L) ∧
      isingEntropy p = ((L + (∫ R, R 0 1 * a (R 0 1) ∂(Γ : Measure (ℕ → ℕ → ℝ)) - a 1) / 2 : ℝ) :
        EReal) := by
  have hpsd2 := ae_posSemidef_of_tendsto_gaussian_covariance_array continuous_snd hqm hg hgq hΛ hlim
  -- approximation by cascades
  obtain ⟨r, ζ, q₁, q₂, G', Λn, hGp, hζ0, hζ1, hmono, hm₁, hq₁0, hm₂, hq₂0, htop, hG', hlaw, hΛn,
    hq₁P, hq₂P⟩ := exists_tendsto_cascade_pair_overlapLaw hΓ hΛΓ ha ha0 haΛ hpsd2 hp
  -- the values of the two functionals
  set V : ℝ≥0 := max v (a 1).toNNReal
  obtain ⟨Φ, hΦ, hΦc⟩ := exists_continuousMap_integral_log_integral_cosh V
  choose Ψ hΨ hΨc using exists_continuousMap_integral_cosh_tilt_pair V
  choose Ψ' hΨ' hΨc' using exists_continuousMap_integral_cosh_tilt_overlap V
  have hvV (i : ι) (s) : (q i s s).2 ≤ V := (hv i s).trans (NNReal.coe_le_coe.2 (le_max_left _ _))
  have haV (n : ℕ) : q₂ n (r n) ≤ V := (htop n).trans_le
    ((Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 (le_max_right _ _)))
  have hΨΛ (D : ℝ →ᵇ ℝ) : Ψ D Λ' = ∫ u in (0 : ℝ)..1, D (p u) * p u := by
    obtain ⟨E, hE⟩ := exists_boundedContinuousFunction_eq_mul_self D
    have h1 : Ψ D Λ' = Ψ' E Λ' := by
      refine sub_eq_zero.1 (tendsto_nhds_unique ((((Ψ D).continuous.tendsto Λ').comp hlim).sub
        (((Ψ' E).continuous.tendsto Λ').comp hlim)) ((hexch D E hE).congr fun i => ?_))
      exact (congrArg₂ (· - ·)
        (hΨ D (S i) (q i) (hqm i) (hvV i) (A i) (μ i) (G i) (hG i) (Ω i) (P i) (g i) (hgm i)
          (hg i) (hg0 i) (hgq i) (Λ i) (hΛ i))
        (hΨ' E (S i) (q i) (hqm i) (hvV i) (A i) (μ i) (G i) (hG i) (Ω i) (P i) (g i) (hgm i)
          (hg i) (hg0 i) (hgq i) (Λ i) (hΛ i))).symm
    have h2 : Ψ' E Λ' = ∫ u in Ioo (0 : ℝ) 1, E (p u) := by
      refine tendsto_nhds_unique (((Ψ' E).continuous.tendsto Λ').comp hΛn) (Tendsto.congr
        (fun n => (hΨc' E (hζ0 n) (hζ1 n) (hmono n) (hm₂ n) (hq₂0 n) (haV n) (hm₁ n) (hq₁0 n)
          (G' n).measurable (hG' n) _ (hlaw n)).symm) ?_)
      simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      exact E.tendsto_integral_comp_of_ae_tendsto (.of_forall fun n =>
        (measurable_stepPath _ _ _).aestronglyMeasurable) hq₁P
    rw [h1, h2, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => hE _ ?_
    exact Icc_subset_Icc_left (by norm_num) (hp.isMonotonePath.mem_Icc u hu)
  refine ⟨Φ Λ', ((Φ.continuous.tendsto Λ').comp hlim).congr fun i =>
    hΦ (S i) (q i) (hqm i) (hvV i) (A i) (μ i) (G i) (hG i) (Ω i) (P i) (g i) (hgm i)
      (hg i) (hg0 i) (hgq i) (Λ i) (hΛ i), ?_⟩
  refine (isingEntropy_eq_of_tendsto_isingFieldFunctional (C := a 1) (L := Φ Λ' - a 1 / 2)
    (fun n => isStepPath_cascade (hζ0 n) (hζ1 n) (hmono n) (hm₂ n) (hq₂0 n))
    (fun n => (htop n).le) hp.isMonotonePath
    (p' := fun n => stepPath (r n + 1) cascadePartition[r n, ζ n] fun i => q₁ n (i - 1))
    (fun n => (measurable_stepPath _ _ _).aemeasurable) hq₁P (fun D => ?_) ha.measurable hq₂P
    ?_).trans ?_
  · exact hΨΛ D ▸ (((Ψ D).continuous.tendsto Λ').comp hΛn).congr fun n =>
      hΨc D (hζ0 n) (hζ1 n) (hmono n) (hm₂ n) (hq₂0 n) (haV n) (hm₁ n) (hq₁0 n) (G' n).measurable
        (hG' n) _ (hlaw n)
  · refine (((Φ.continuous.tendsto Λ').comp hΛn).sub_const (a 1 / 2)).congr fun n => ?_
    rw [comp_apply, hΦc (hζ0 n) (hζ1 n) (hmono n) (hm₂ n) (hq₂0 n) (haV n)
      (G' n).measurable (hG' n) _ (hlaw n), htop, add_sub_cancel_right]
  · rw [hp.integral_comp (φ := fun x => a x * x)
      (ha.measurable.mul measurable_id).stronglyMeasurable]
    exact congrArg _ (by simp only [mul_comm (a _)]; ring)

/-- **The fresh spin in a linear Gaussian field.** This is
`exists_tendsto_isingEntropy_eq_of_fresh_spin` for the field `v z s ⬝ᵥ t` of a state `s`, where the
disorder `z` has any law `μ i`, the state has any random law `G i z`, and `t` is a standard Gaussian
vector independent of `z` and `s`. The array
consists of the overlaps `R z s s'` and of the products `v z s ⬝ᵥ v z s'`, which are the covariances
of the field for the same disorder. -/
theorem exists_tendsto_isingEntropy_eq_of_fresh_spin_dotProduct {ι : Type*} {l : Filter ι}
    [l.NeBot] {S A K : ι → Type} [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, Fintype (K i)] {R : ∀ i, A i → S i → S i → ℝ}
    (hR : ∀ i, Measurable fun x : (A i × S i) × S i => R i x.1.1 x.1.2 x.2)
    {v : ∀ i, A i → S i → K i → ℝ} (hv : ∀ i, Measurable (uncurry (v i))) {V : ℝ≥0}
    (hV : ∀ i z s, v i z s ⬝ᵥ v i z s ≤ V) {μ : ∀ i, Measure (A i)}
    [∀ i, IsProbabilityMeasure (μ i)] {G : ∀ i, A i → Measure (S i)}
    [∀ i z, IsProbabilityMeasure (G i z)] (hG : ∀ i, Measurable (G i))
    {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)}
    (hΛ : ∀ i, (Λ i : Measure (ℕ → ℕ → ℝ × ℝ)) =
      (μ i).bind fun z => (Measure.infinitePi fun _ : ℕ => G i z).map
        fun σ k k' => (R i z (σ k) (σ k'), v i z (σ k) ⬝ᵥ v i z (σ k')))
    {Λ' : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)} (hlim : Tendsto Λ l (𝓝 Λ'))
    {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure _))
    (hΛΓ : (Λ' : Measure (ℕ → ℕ → ℝ × ℝ)).map (fun X k k' => (X k k').1) = Γ)
    {a : ℝ → ℝ} (ha : Monotone a) (ha0 : 0 ≤ a 0)
    (haΛ : ∀ᵐ X ∂(Λ' : Measure (ℕ → ℕ → ℝ × ℝ)), ∀ k,
      (∀ k', k ≠ k' → (X k k').2 = a (X k k').1) ∧ (X k k).2 = a 1)
    (hexch : ∀ D E : ℝ →ᵇ ℝ, (∀ x ∈ Icc (-1 : ℝ) 1, E x = D x * x) →
      Tendsto (fun i => (∫ z, ∫ t, (∫ s, Real.cosh (v i z s ⬝ᵥ t) ∂G i z)⁻¹ ^ 2 *
        ∫ σ : Fin 2 → S i, D (R i z (σ 0) (σ 1)) *
          (Real.tanh (v i z (σ 0) ⬝ᵥ t) * Real.tanh (v i z (σ 1) ⬝ᵥ t)) *
            ∏ k, Real.cosh (v i z (σ k) ⬝ᵥ t) ∂Measure.pi (fun _ => G i z)
              ∂(Measure.pi fun _ : K i => gaussianReal 0 1) ∂μ i) -
        ∫ z, ∫ t, (∫ s, Real.cosh (v i z s ⬝ᵥ t) ∂G i z)⁻¹ ^ 2 *
          ∫ σ : Fin 2 → S i, E (R i z (σ 0) (σ 1)) *
            ∏ k, Real.cosh (v i z (σ k) ⬝ᵥ t) ∂Measure.pi (fun _ => G i z)
              ∂(Measure.pi fun _ : K i => gaussianReal 0 1) ∂μ i) l (𝓝 0))
    {p : ℝ → ℝ} (hp : IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p) :
    ∃ L : ℝ, Tendsto (fun i => ∫ z, ∫ t, Real.log (∫ s, Real.cosh (v i z s ⬝ᵥ t) ∂G i z)
        ∂(Measure.pi fun _ : K i => gaussianReal 0 1) ∂μ i) l (𝓝 L) ∧
      isingEntropy p = ((L + (∫ R, R 0 1 * a (R 0 1) ∂(Γ : Measure (ℕ → ℕ → ℝ)) - a 1) / 2 : ℝ) :
        EReal) := by
  -- the state of the fresh spin is the pair of the disorder and of the state
  let q : ∀ i, A i × S i → A i × S i → ℝ × ℝ := fun i x x' =>
    (R i x.1 x.2 x'.2, v i x.1 x.2 ⬝ᵥ v i x'.1 x'.2)
  have hvs (i : ι) (z : A i) : Measurable (v i z) := (hv i).comp measurable_prodMk_left
  have hRs (i : ι) (z : A i) : Measurable (uncurry (R i z)) :=
    (hR i).comp (by fun_prop : Measurable fun x : S i × S i => ((z, x.1), x.2))
  have hvm (i : ι) : Measurable fun x : A i × S i => v i x.1 x.2 := hv i
  have hqm (i : ι) : Measurable (uncurry (q i)) := by
    have h1 : Measurable fun x : (A i × S i) × A i × S i => R i x.1.1 x.1.2 x.2.2 :=
      (hR i).comp (by fun_prop : Measurable fun x : (A i × S i) × A i × S i => (x.1, x.2.2))
    have h2 (k : K i) : Measurable fun x : A i × S i => v i x.1 x.2 k :=
      (measurable_pi_apply k).comp (hv i)
    exact h1.prodMk (Finset.measurable_fun_sum _ fun k _ =>
      ((h2 k).comp measurable_fst).mul ((h2 k).comp measurable_snd))
  have hGm (i : ι) := Measure.measurable_map_of_measurable_of_measurable_uncurry (hG i)
    (Φ := Prod.mk) measurable_id
  have hGp (i : ι) (z : A i) : IsProbabilityMeasure ((G i z).map (Prod.mk z)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_prodMk_left.aemeasurable).2 inferInstance
  -- averages for the law of the pair are averages for the law of the state
  have hcosh (i : ι) (z : A i) (t : K i → ℝ) :
      ∫ x, Real.cosh (v i x.1 x.2 ⬝ᵥ t) ∂(G i z).map (Prod.mk z) =
        ∫ s, Real.cosh (v i z s ⬝ᵥ t) ∂G i z :=
    integral_map measurable_prodMk_left.aemeasurable
      (Measurable.aestronglyMeasurable (by simp only [dotProduct]; fun_prop))
  have fresh := exists_tendsto_isingEntropy_eq_of_fresh_spin (l := l) hqm (v := V)
    (fun i x => hV i x.1 x.2) (μ := μ) hGm (g := fun i x t => v i x.1 x.2 ⬝ᵥ t)
    (P := fun i => Measure.pi fun _ : K i => gaussianReal 0 1)
    (fun i => by simp only [dotProduct]; fun_prop)
    (fun i => ⟨fun I => hasGaussianLaw_dotProduct_family fun x : I => v i x.val.1 x.val.2⟩)
    (fun i x => integral_dotProduct_pi_gaussianReal _)
    (fun i x x' => integral_dotProduct_mul_dotProduct_pi_gaussianReal _ _)
    (fun i => (hΛ i).trans (Measure.bind_map_array_infinitePi_prodMk (hGm i) (hqm i))) hlim hΓ hΛΓ
    ha ha0 haΛ (fun D E hE => (hexch D E hE).congr fun i => ?_) hp
  · simpa only [hcosh] using fresh
  · simp only [hcosh]
    congr! 7 with z t z t
    all_goals
      rw [integral_pi_map (fun _ => measurable_prodMk_left) (Measurable.aestronglyMeasurable ?_)]
      have h1 : Measurable fun σ : Fin 2 → A i × S i => (q i (σ 0) (σ 1)).1 :=
        ((hqm i).comp (by fun_prop : Measurable fun σ : Fin 2 → A i × S i => (σ 0, σ 1))).fst
      simp only [dotProduct]
      fun_prop

end SpinGlasses

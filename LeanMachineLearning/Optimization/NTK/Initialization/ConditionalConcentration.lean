/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.PowMemLp
import LeanMachineLearning.Optimization.NTK.Initialization.DeepRecursion
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.PiSumChebyshev
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.ConvergenceInMeasureCalculus
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.Optimization.NTK.Foundations.Concentration
import LeanMachineLearning.Optimization.NTK.Foundations.IIDAverage
import LeanMachineLearning.Optimization.NTK.Initialization.CovariancePropagation

/-!
# Conditional Chebyshev Concentration with a Random Conditioning Covariance

The successor step of the deep NNGP recursion conditions on the preceding layers: given them, the
next layer is i.i.d. `𝒩(0, K)` where the covariance `K` is itself random (the empirical covariance
of the previous layer). This file proves the architecture-free probabilistic step.

* `NTK.chebyshev_activationProduct_pi`: for a *fixed* covariance `K`, the empirical activated
  covariance entry of an i.i.d. `𝒩(0, K)` layer deviates from `∫ φ φ d𝒩(0, K)` by `≥ δ` with
  probability at most `M(K) / (n δ²)`, where `M(K)` is the single-neuron second moment.
* `NTK.chebyshev_centeredSquare_weighted`: Chebyshev for `n⁻¹ ∑ⱼ (aⱼ² − 1) yⱼ` with `a ~ 𝒩(0, Iₙ)`
  and fixed weights `y` (used for the readout layer, where `g_{d-1} = W_d ⊙ φ'(h_{d-1})`).
* `NTK.tendsto_of_lintegral_section_bound`: the Fubini/localization squeeze behind the
  conditional estimate below.
* `NTK.continuousOn_covarianceEntry`, `NTK.measurable_comp_of_continuousOn_psd`: the entry map is
  continuous on the positive-semidefinite cone, hence measurable along measurable PSD-valued maps.
* `NTK.tendsto_measure_conditional_activationProduct`: with `q = (a, b)` (fresh layer `a`, past
  `b`), a covariance `K n` that does not depend on `a` and converges in measure to a PSD limit, the
  deviation probability tends to `0`. The proof is Fubini over `a`, the fixed-`K` Chebyshev bound,
  and localization of `M(K n)` near `M(K∞)` by `continuousWithinAt_activationProductSq`.
-/

@[expose]
public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped Matrix ENNReal

namespace NTK

/-- **Section-bound squeeze.** Suppose `P n = ∫⁻ b, σ n b ∂μ₁` (a Fubini decomposition of a
probability
into conditional probabilities `σ n b` given the past `b`), and that for large `n` every conditional
probability is at most `1_{E n}(b) + c n`, where the exceptional set `E n` has probability at most
`u n → 0` and `c n → 0`. Then `P n → 0`. -/
theorem tendsto_of_lintegral_section_bound {Ω₁ : Type*} [MeasurableSpace Ω₁]
    (μ₁ : Measure Ω₁) [IsFiniteMeasure μ₁]
    (P : ℕ → ℝ≥0∞) (σ : ℕ → Ω₁ → ℝ≥0∞) (E : ℕ → Set Ω₁) (u c : ℕ → ℝ≥0∞)
    (hP : ∀ n, P n = ∫⁻ b, σ n b ∂μ₁)
    (hσ : ∀ᶠ n in atTop, ∀ b, σ n b ≤ (E n).indicator (1 : Ω₁ → ℝ≥0∞) b + c n)
    (hE : ∀ n, μ₁ (E n) ≤ u n)
    (hu : Tendsto u atTop (nhds 0)) (hc : Tendsto c atTop (nhds 0)) :
    Tendsto P atTop (nhds 0) := by
  have hc' : Tendsto (fun n => c n * μ₁ Set.univ) atTop (nhds 0) := by
    simpa using ENNReal.Tendsto.mul_const hc (Or.inr (measure_ne_top μ₁ Set.univ))
  have hsum : Tendsto (fun n => u n + c n * μ₁ Set.univ) atTop (nhds 0) := by
    simpa using hu.add hc'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [hσ] with n hn
  rw [hP n]
  calc ∫⁻ b, σ n b ∂μ₁
      ≤ ∫⁻ b, ((E n).indicator (1 : Ω₁ → ℝ≥0∞) b + c n) ∂μ₁ := lintegral_mono hn
    _ = ∫⁻ b, (E n).indicator (1 : Ω₁ → ℝ≥0∞) b ∂μ₁ + c n * μ₁ Set.univ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const]
    _ ≤ μ₁ (E n) + c n * μ₁ Set.univ := by gcongr; exact lintegral_indicator_one_le _
    _ ≤ u n + c n * μ₁ Set.univ := by gcongr; exact hE n

/-- **Chebyshev for one fixed Gaussian layer, bounded by the second moment.** -/
theorem chebyshev_activationProduct_pi
    (n m : ℕ) (hn : 0 < n) (K : Matrix (Fin m) (Fin m) ℝ)
    (φ : ℝ → ℝ) (hφ : Measurable φ)
    (C : ℝ) (hC : 0 ≤ C) (p : ℕ) (hp : 0 < p)
    (hφ_growth : ∀ x : ℝ, |φ x| ≤ C * (1 + |x| ^ p))
    (α β : Fin m) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n => multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) K)
      {Z | δ ≤ |(n : ℝ)⁻¹ * ∑ j : Fin n, φ ((Z j).ofLp α) * φ ((Z j).ofLp β) -
        ∫ z : EuclideanSpace ℝ (Fin m), φ (z.ofLp α) * φ (z.ofLp β) ∂multivariateGaussian 0 K|} ≤
      ENNReal.ofReal ((∫ z : EuclideanSpace ℝ (Fin m),
        (φ (z.ofLp α) * φ (z.ofLp β)) ^ 2 ∂multivariateGaussian 0 K) / ((n : ℝ) * δ ^ 2)) :=
  chebyshev_average_pi_le_second_moment (multivariateGaussian 0 K) hn
    (fun z : EuclideanSpace ℝ (Fin m) => φ (z.ofLp α) * φ (z.ofLp β))
    (memLp_activation_product_of_polynomial_growth m K φ hφ C hC p hp
      hφ_growth α β) hδ

/-- Entry of the Gaussian covariance-update map is continuous on the positive-semidefinite cone. -/
lemma continuousOn_covarianceEntry (φ : ℝ → ℝ) (hφ_cont : Continuous φ)
    (C : ℝ) (hC : 0 ≤ C) (p : ℕ)
    (hφ_growth : ∀ x : ℝ, |φ x| ≤ C * (1 + |x| ^ p)) (m : ℕ) (α β : Fin m) :
    ContinuousOn (fun K : Matrix (Fin m) (Fin m) ℝ =>
      ∫ z : EuclideanSpace ℝ (Fin m), φ (z.ofLp α) * φ (z.ofLp β) ∂multivariateGaussian 0 K)
      {K | K.PosSemidef} := fun K0 hK0 =>
  continuousWithinAt_pi.1
    (continuousWithinAt_pi.1
      (continuousWithinAt_covarianceMap φ hφ_cont C hC p hφ_growth m K0 hK0) α) β

/-- A function continuous on the PSD cone, composed with a measurable PSD-valued map, is
measurable. -/
lemma measurable_comp_of_continuousOn_psd {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Finite ι]
    (F : Matrix ι ι ℝ → ℝ) (hF : ContinuousOn F {K | K.PosSemidef})
    {S : Ω → Matrix ι ι ℝ} (hS : Measurable S) (hpsd : ∀ ω, (S ω).PosSemidef) :
    Measurable (fun ω => F (S ω)) := by
  cases nonempty_fintype ι
  have h : (fun ω => F (S ω)) =
      (Set.domRestrict {K : Matrix ι ι ℝ | K.PosSemidef} F) ∘
        (fun ω => (⟨S ω, hpsd ω⟩ : {K : Matrix ι ι ℝ | K.PosSemidef})) := rfl
  rw [h]
  exact hF.domRestrict.measurable.comp (hS.subtype_mk)

/-- Chebyshev for the empirical activated covariance entry of any random vector with i.i.d.
`𝒩(0, K0)` coordinates, with the second moment bounded by `t`. -/
private lemma measure_preimage_activationProduct_le {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) {n : ℕ} (hn : 0 < n) (m : ℕ) (φ : ℝ → ℝ) (hφ : Measurable φ)
    (C : ℝ) (hC : 0 ≤ C) (p : ℕ) (hp : 0 < p)
    (hφ_growth : ∀ x : ℝ, |φ x| ≤ C * (1 + |x| ^ p)) (α β : Fin m) {δ : ℝ} (hδ : 0 < δ)
    (K0 : Matrix (Fin m) (Fin m) ℝ) (Z : Ω → (Fin n → EuclideanSpace ℝ (Fin m)))
    (hZ : Measurable Z) (hlaw : ν.map Z = Measure.pi fun _ : Fin n => multivariateGaussian 0 K0)
    {t : ℝ} (ht : ∫ z : EuclideanSpace ℝ (Fin m),
      (φ (z.ofLp α) * φ (z.ofLp β)) ^ 2 ∂multivariateGaussian 0 K0 ≤ t) :
    ν (Z ⁻¹' {z | δ ≤ |(n : ℝ)⁻¹ * ∑ j : Fin n, φ ((z j).ofLp α) * φ ((z j).ofLp β) -
      ∫ w : EuclideanSpace ℝ (Fin m), φ (w.ofLp α) * φ (w.ofLp β) ∂multivariateGaussian 0 K0|}) ≤
      ENNReal.ofReal (t / ((n : ℝ) * δ ^ 2)) := by
  rw [← Measure.map_apply hZ (measurableSet_le measurable_const (by fun_prop)), hlaw]
  refine (chebyshev_activationProduct_pi n m hn K0 φ hφ C hC p hp hφ_growth α β hδ).trans ?_
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ht (by positivity))

/-- The conditional second moment at a covariance `K n` that converges in measure to `Klim` exceeds
its limit by more than `1` with probability tending to `0`. -/
private lemma tendsto_measure_activationProductSq_gt {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (μ₁ : Measure Ω₁) (ν : Measure Ω₂) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure ν] (m : ℕ) (φ : ℝ → ℝ) (hφ_cont : Continuous φ) (C : ℝ) (p : ℕ)
    (hφ_growth : ∀ x : ℝ, |φ x| ≤ C * (1 + |x| ^ p))
    (K : ℕ → Ω₂ × Ω₁ → Matrix (Fin m) (Fin m) ℝ) (Klim : Matrix (Fin m) (Fin m) ℝ)
    (hKlim : Klim.PosSemidef) (hK_psd : ∀ n q, (K n q).PosSemidef)
    (hK_const : ∀ n a a' b, K n (a, b) = K n (a', b))
    (hK_tendsto : TendstoInMeasure (ν.prod μ₁) K Filter.atTop (fun _ => Klim))
    (α β : Fin m) (a0 : Ω₂) :
    Filter.Tendsto (fun n => μ₁ {b |
      ∫ z : EuclideanSpace ℝ (Fin m),
          (φ (z.ofLp α) * φ (z.ofLp β)) ^ 2 ∂multivariateGaussian 0 Klim + 1 <
        ∫ z : EuclideanSpace ℝ (Fin m),
          (φ (z.ofLp α) * φ (z.ofLp β)) ^ 2 ∂multivariateGaussian 0 (K n (a0, b))})
      Filter.atTop (nhds 0) := by
  let Mmat : Matrix (Fin m) (Fin m) ℝ → Fin m → Fin m → ℝ := fun K' α' β' =>
    ∫ z : EuclideanSpace ℝ (Fin m),
      (φ (z.ofLp α') * φ (z.ofLp β')) ^ 2 ∂multivariateGaussian 0 K'
  have hMmat : TendstoInMeasure (ν.prod μ₁) (fun n q => Mmat (K n q)) Filter.atTop
      (fun _ => Mmat Klim) :=
    tendstoInMeasure_comp_of_continuousWithinAt hK_tendsto (fun n q => hK_psd n q)
      (continuousWithinAt_activationProductSq φ hφ_cont C p hφ_growth m Klim hKlim)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hMmat 1 one_pos)
    (fun _ => zero_le) fun n => ?_
  set E : Set Ω₁ := {b | Mmat Klim α β + 1 < Mmat (K n (a0, b)) α β} with hEdef
  have h1 : μ₁ E = (ν.prod μ₁) (Set.univ ×ˢ E) := by
    rw [Measure.prod_prod, measure_univ, one_mul]
  refine h1.trans_le (measure_mono ?_)
  rintro ⟨a, b⟩ ⟨-, hb⟩
  have hb' : Mmat Klim α β + 1 < Mmat (K n (a, b)) α β := by
    rw [hK_const n a a0 b]; exact hb
  have hcoord : edist (Mmat (K n (a, b)) α β) (Mmat Klim α β) ≤
      edist (Mmat (K n (a, b))) (Mmat Klim) :=
    (edist_le_pi_edist (Mmat (K n (a, b)) α) (Mmat Klim α) β).trans
      (edist_le_pi_edist (Mmat (K n (a, b))) (Mmat Klim) α)
  refine le_trans ?_ hcoord
  rw [edist_dist, Real.dist_eq]
  exact ENNReal.one_le_ofReal.2 (by rw [le_abs]; left; linarith)

/-- **Conditional Chebyshev concentration with a random conditioning covariance.**
Let `q = (a, b) ∈ Ω₂ × Ω₁` and let `Z n q` be an `n`-vector of `ℝ^m`-valued variables which, for
each fixed past `b`, is (in the fresh coordinate `a ~ ν`) i.i.d. `𝒩(0, K n (a, b))`, where the
random covariance `K n` does not depend on `a` and converges in measure to a deterministic PSD
`Klim`. Then the
empirical activated covariance entry concentrates around its conditional mean
`∫ φ φ d𝒩(0, K n q)`.

Proof: Fubini over `a`, Chebyshev (`chebyshev_activationProduct_pi`) for each fixed `b` with the
conditional second moment `M(K n q)`, and localization of `M(K n q)` near `M(Klim)` using
`continuousWithinAt_activationProductSq` together with the convergence in measure of `K n`. -/
theorem tendsto_measure_conditional_activationProduct
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (ν : Measure Ω₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν]
    (m : ℕ) (φ : ℝ → ℝ) (hφ_cont : Continuous φ)
    (C : ℝ) (hC : 0 ≤ C) (p : ℕ) (hp : 0 < p)
    (hφ_growth : ∀ x : ℝ, |φ x| ≤ C * (1 + |x| ^ p))
    (K : ℕ → Ω₂ × Ω₁ → Matrix (Fin m) (Fin m) ℝ) (Klim : Matrix (Fin m) (Fin m) ℝ)
    (hKlim : Klim.PosSemidef)
    (hK_meas : ∀ n, Measurable (K n)) (hK_psd : ∀ n q, (K n q).PosSemidef)
    (hK_const : ∀ n a a' b, K n (a, b) = K n (a', b))
    (hK_tendsto : TendstoInMeasure (ν.prod μ₁) K Filter.atTop (fun _ => Klim))
    (Z : ∀ n : ℕ, Ω₂ × Ω₁ → (Fin n → EuclideanSpace ℝ (Fin m)))
    (hZ_meas : ∀ n, Measurable (Z n))
    (hZ_law : ∀ n a b, Measure.map (fun a' => Z n (a', b)) ν =
      Measure.pi fun _ : Fin n => multivariateGaussian 0 (K n (a, b)))
    (α β : Fin m) {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun n : ℕ => (ν.prod μ₁)
      {q | δ ≤ |(n : ℝ)⁻¹ * ∑ j : Fin n, φ ((Z n q j).ofLp α) * φ ((Z n q j).ofLp β) -
        ∫ z : EuclideanSpace ℝ (Fin m), φ (z.ofLp α) * φ (z.ofLp β)
          ∂multivariateGaussian 0 (K n q)|})
      Filter.atTop (nhds 0) := by
  obtain ⟨a0⟩ := nonempty_of_isProbabilityMeasure ν
  let Gf : Matrix (Fin m) (Fin m) ℝ → ℝ := fun K' =>
    ∫ z : EuclideanSpace ℝ (Fin m), φ (z.ofLp α) * φ (z.ofLp β) ∂multivariateGaussian 0 K'
  let Mf : Matrix (Fin m) (Fin m) ℝ → ℝ := fun K' =>
    ∫ z : EuclideanSpace ℝ (Fin m), (φ (z.ofLp α) * φ (z.ofLp β)) ^ 2 ∂multivariateGaussian 0 K'
  let Y : ∀ n : ℕ, (Fin n → EuclideanSpace ℝ (Fin m)) → ℝ := fun n Z' =>
    (n : ℝ)⁻¹ * ∑ j : Fin n, φ ((Z' j).ofLp α) * φ ((Z' j).ofLp β)
  have hY_meas : ∀ n, Measurable (Y n) := fun n => by
    have := hφ_cont.measurable
    dsimp only [Y]
    fun_prop
  have hG_meas : ∀ n, Measurable (fun q => Gf (K n q)) := fun n =>
    measurable_comp_of_continuousOn_psd Gf
      (continuousOn_covarianceEntry φ hφ_cont C hC p hφ_growth m α β) (hK_meas n) (hK_psd n)
  let S : ℕ → Set (Ω₂ × Ω₁) := fun n => {q | δ ≤ |Y n (Z n q) - Gf (K n q)|}
  have hS_meas : ∀ n, MeasurableSet (S n) := fun n =>
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp (((hY_meas n).comp (hZ_meas n)).sub (hG_meas n)))
  -- the bad set where the conditional second moment is not localized
  let Esec : ℕ → Set Ω₁ := fun n => {b | Mf Klim + 1 < Mf (K n (a0, b))}
  -- pointwise bound on the conditional probability of a section
  have hsec : ∀ n, 0 < n → ∀ b : Ω₁,
      ν ((fun a => (a, b)) ⁻¹' S n) ≤
        (Esec n).indicator (1 : Ω₁ → ENNReal) b +
          ENNReal.ofReal ((Mf Klim + 1) / ((n : ℝ) * δ ^ 2)) := fun n hn b => by
    by_cases hb : b ∈ Esec n
    · simp only [Set.indicator_of_mem hb]
      exact (prob_le_one).trans le_self_add
    · simp only [Set.indicator_of_notMem hb, zero_add]
      have hsec_eq : (fun a => (a, b)) ⁻¹' S n =
          (fun a => Z n (a, b)) ⁻¹' {z | δ ≤ |Y n z - Gf (K n (a0, b))|} := by
        ext a
        simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, hK_const n a a0 b]
      rw [hsec_eq]
      exact measure_preimage_activationProduct_le ν hn m φ hφ_cont.measurable C hC p hp hφ_growth
        α β hδ _ (fun a => Z n (a, b)) ((hZ_meas n).comp measurable_prodMk_right)
        (hZ_law n a0 b) (not_lt.1 hb)
  -- the deterministic `O(1/n)` term
  let c : ℕ → ENNReal := fun n => ENNReal.ofReal ((Mf Klim + 1) / ((n : ℝ) * δ ^ 2))
  have hc : Filter.Tendsto c Filter.atTop (nhds 0) := by
    simpa using! ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := Mf Klim + 1)).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : (0 : ℝ) < δ ^ 2)))
  -- assemble
  exact tendsto_of_lintegral_section_bound μ₁ (fun n => (ν.prod μ₁) (S n))
    (fun n b => ν ((fun a => (a, b)) ⁻¹' S n)) Esec (fun n => μ₁ (Esec n)) c
    (fun n => Measure.prod_apply_symm (hS_meas n))
    (by filter_upwards [Filter.eventually_gt_atTop 0] with n hn b using hsec n hn b)
    (fun _ => le_rfl)
    (tendsto_measure_activationProductSq_gt μ₁ ν m φ hφ_cont C p hφ_growth K Klim hKlim hK_psd
      hK_const hK_tendsto α β a0) hc

/-- The variance of `x ↦ x² - 1` under the standard Gaussian is nonnegative. -/
lemma gaussianSqCenteredVariance_nonneg : 0 ≤ (ProbabilityTheory.variance (fun x : ℝ => x ^ 2 - 1)
    (gaussianReal 0 1)) :=
  variance_nonneg _ _

/-- For every real `y`, the function `x ↦ (x² - 1) * y` is in `L²` of the standard Gaussian. -/
lemma memLp_sq_sub_one_mul_gaussianReal (y : ℝ) :
    MemLp (fun x : ℝ => (x ^ 2 - 1) * y) 2 (gaussianReal 0 1) :=
  ((memLp_pow_gaussianReal 0 1 2 ENNReal.ofNat_ne_top).sub (memLp_const 1)).mul_const y

/-- **Chebyshev for a weighted centered-square sum.** For fixed weights `y` and `a ~ 𝒩(0, Iₙ)`,
`P(|n⁻¹ ∑ⱼ (aⱼ² - 1) yⱼ| ≥ ε) ≤ Var(a₁² - 1) · (∑ⱼ yⱼ²) / (n² ε²)`. -/
theorem chebyshev_centeredSquare_weighted (n : ℕ) (y : Fin n → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1)
      {a | ε ≤ |(n : ℝ)⁻¹ * ∑ j : Fin n, (a j ^ 2 - 1) * y j|} ≤
      ENNReal.ofReal ((ProbabilityTheory.variance (fun x : ℝ => x ^ 2 - 1) (gaussianReal 0 1)) * (∑
          j, y j ^ 2) / ((n : ℝ) ^ 2 * ε ^ 2)) := by
  have h := measure_pi_ge_abs_mul_sum_le (gaussianReal 0 1) (fun j x => (x ^ 2 - 1) * y j)
    (fun j => memLp_sq_sub_one_mul_gaussianReal (y j))
    (fun j => by
      rw [integral_mul_const, integral_sub
        ((memLp_pow_gaussianReal 0 1 2 ENNReal.one_ne_top).integrable le_rfl) (integrable_const _),
        integral_sq_gaussianReal_zero_one]
      simp) (n : ℝ)⁻¹ hε
  have hv : ∀ j, Var[fun x : ℝ => (x ^ 2 - 1) * y j; gaussianReal 0 1] =
      y j ^ 2 * ProbabilityTheory.variance (fun x : ℝ => x ^ 2 - 1) (gaussianReal 0 1) := by
    intro j
    have : (fun x : ℝ => (x ^ 2 - 1) * y j) = fun x => y j * (x ^ 2 - 1) := by
      funext x; simp [mul_comm]
    rw [this, variance_const_mul]
  simp_rw [hv, ← Finset.sum_mul] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  rcases eq_or_ne (n : ℝ) 0 with hn0 | hn0
  · simp [hn0]
  · field_simp

end NTK

end

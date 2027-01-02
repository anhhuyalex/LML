/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticPathValue
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Rademacher.Basic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpSlope
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.RelativeErrorLimit
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticFreeEnergyLimit
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticTruncation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.SubGaussianPatternLaw
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Sub-Gaussian patterns and activations of quadratic growth: the endpoint `v b = 1`

Let the entries of the patterns be independent with variance `1` and sub-Gaussian with the parameter
`v`, for example random signs with `v = 1`. For an activation `f y ≤ A + b y² / 2` with `v b < 1`
the free energy per spin has the same limit as for Gaussian patterns (`SubGaussianPatternLaw.lean`).
At `v b = 1` the exponential moments that this proof needs can be infinite. This file proves that
the limit exists for `v b ≤ 1` if `f` is bounded below, or `f θ ≥ -k θ` with an integrable `k` for
random activations. The limit does not depend on the law of the entries: it is the limit of the
variational values of `s f` as `s → 1` from below.

The proof compares the energies `U` and `s U`, for every sample of the patterns. If `U ≥ -k` and `0
< s ≤ 1`, the free energy satisfies `-(1 - s) ∑ a, k (x a) ≤ F(U) - F(s U) ≤ ((1 - s) / s) (N log 2
+ F(s U))`. This needs no upper bound for `U`. So the free energy per spin is continuous at `s = 1`
uniformly in `N`. This step holds for independent patterns of any kind.

For `f y = b y² / 2` this is the Hopfield model. Its limit for Gaussian patterns has a variational
formula for every `b ≥ 0` (`QuadraticFreeEnergyLimit.lean`), and the same formula follows for
sub-Gaussian patterns with `v b ≤ 1`. For random signs the bound `b ≤ 1` cannot be improved for
small loads: for every `b > 1` the limit is a different number if the load is small
(`HopfieldSignPatternGap.lean`).

## Main results

* `SpinGlasses.isingPatternFreeEnergy_sub_const_mul_mem_Icc`,
  `SpinGlasses.integral_abs_isingPatternFreeEnergy_sub_const_mul_le`: the comparison of `U` and
  `s U`, for a sample and in mean.
* `SpinGlasses.exists_tendsto_isingPatternFreeEnergy_of_const_mul`: if the free energy per spin
  converges for `s U` with `s < 1`, then it converges for `U`.
* `SpinGlasses.exists_tendsto_isingPatternFreeEnergy_of_mul_le_one`,
  `SpinGlasses.exists_tendsto_perceptronFreeEnergy_of_mul_le_one`: sub-Gaussian patterns with
  `v b ≤ 1`, for random activations and for one activation.
* `SpinGlasses.tendsto_integral_abs_perceptronFreeEnergy_half_mul_sq_of_hasSubgaussianMGF`,
  `SpinGlasses.tendsto_integral_perceptronFreeEnergy_half_mul_sq_of_hasSubgaussianMGF`: the Hopfield
  model for `v b ≤ 1`, in `L¹` and in mean.
* `SpinGlasses.tendsto_integral_perceptronFreeEnergy_half_mul_sq_rademacher`: random signs, `b ≤ 1`.

## References

* F. Camilli, P. Contucci, E. Mingione, *The solution of the Hopfield model with Gaussian patterns*,
  2026, arXiv:2610.32618, for the Hopfield model with Gaussian patterns.
* A. Ali, J. Boursier, H.-B. Chen, F.-H. Ho, V. Issa, J.-C. Mourrat, *Free energy of the Hopfield
  model*, 2026, arXiv:2611.03306, Corollary 1.5: for random signs and `0 < b ≤ 1` the
  limit is the one for Gaussian patterns. The proof there is different.

No source was found for other sub-Gaussian entries and other activations.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Function
open scoped NNReal

namespace SpinGlasses

open scoped IsingPerturbation

/-! ### Independent patterns of any kind -/

/-- **The energies `U` and `s U` for one sample of the patterns.** If `U σ (x a) ≥ -k (x a)` for all
patterns and configurations, and `0 < s ≤ 1`, then the free energy for `U` exceeds the one for `s U`
by at least `-(1 - s) ∑ a, k (x a)` and by at most `(1 - s) / s` times `N log 2` plus the free
energy for `s U`. -/
theorem isingPatternFreeEnergy_sub_const_mul_mem_Icc {𝒳 : Type*} {N M : ℕ}
    {U : (Fin N → ℤˣ) → 𝒳 → ℝ} {k : 𝒳 → ℝ} {x : Fin M → 𝒳} (hk : ∀ a σ, -k (x a) ≤ U σ (x a))
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    isingPatternFreeEnergy U x - isingPatternFreeEnergy (fun σ y => s * U σ y) x ∈
      Set.Icc (-((1 - s) * ∑ a, k (x a))) ((1 - s) / s *
        (N * Real.log 2 + isingPatternFreeEnergy (fun σ y => s * U σ y) x)) := by
  have h := Finset.log_sum_exp_mul_sub_mem_Icc (Finset.univ_nonempty (α := Fin N → ℤˣ))
    (H := fun σ => ∑ a, U σ (x a)) (R := ∑ a, k (x a)) (fun σ _ => by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun a _ => hk a σ) hs hs1
  have e (V : (Fin N → ℤˣ) → 𝒳 → ℝ) : isingPatternFreeEnergy V x =
      Real.log (∑ σ : Fin N → ℤˣ, Real.exp (∑ a, V σ (x a))) - N * Real.log 2 := by
    rw [isingPatternFreeEnergy_def, Real.log_mul (by positivity)
      (Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty).ne']
    simp only [Real.log_inv, Real.log_pow, neg_add_eq_sub]
  simp only [one_mul, Finset.mul_sum] at h
  rw [e, e, sub_sub_sub_cancel_right, add_sub_cancel]
  simpa only [Finset.mul_sum] using h

/-- **The energies `U` and `s U` in mean.** Let the patterns be independent, and let the energies be
integrable with `U σ ≥ -k` and `𝔼 |k| ≤ C` for every pattern. Then for `0 < s ≤ 1` the mean distance
of the free energies is at most `(1 - s) / s` times `N log 2 + 𝔼 |F(s U)| + M C`. -/
theorem integral_abs_isingPatternFreeEnergy_sub_const_mul_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    {N M : ℕ} {ρ : Fin M → Measure 𝒳} [∀ a, IsProbabilityMeasure (ρ a)]
    {U : (Fin N → ℤˣ) → 𝒳 → ℝ} {k : 𝒳 → ℝ} {C : ℝ} (hU : ∀ a σ, Integrable (U σ) (ρ a))
    (hk : ∀ a, Integrable k (ρ a)) (hkC : ∀ a, ∫ x, |k x| ∂ρ a ≤ C)
    (hkU : ∀ a, ∀ᵐ x ∂ρ a, ∀ σ, -k x ≤ U σ x) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ∫ x, |isingPatternFreeEnergy U x - isingPatternFreeEnergy (fun σ y => s * U σ y) x|
        ∂(Measure.pi ρ) ≤ (1 - s) / s * (N * Real.log 2 +
      ∫ x, |isingPatternFreeEnergy (fun σ y => s * U σ y) x| ∂(Measure.pi ρ) + M * C) := by
  have hF := integrable_isingPatternFreeEnergy hU
  have hFs := integrable_isingPatternFreeEnergy (U := fun σ y => s * U σ y)
    fun a σ => (hU a σ).const_mul s
  have hR (a : Fin M) : Integrable (fun x : Fin M → 𝒳 => |k (x a)|) (Measure.pi ρ) :=
    (measurePreserving_eval ρ a).integrable_comp_of_integrable (hk a).abs
  have hRi := integrable_finsetSum Finset.univ fun a _ => hR a
  have hRC : ∫ x, ∑ a, |k (x a)| ∂(Measure.pi ρ) ≤ M * C := by
    rw [integral_finsetSum _ fun a _ => hR a]
    refine (Finset.sum_le_card_nsmul _ _ C fun a _ => ?_).trans_eq (by simp)
    exact (integral_comp_eval (μ := ρ) (f := fun y => |k y|)
      (hk a).abs.aestronglyMeasurable).trans_le (hkC a)
  have hae : ∀ᵐ x ∂(Measure.pi ρ), ∀ a, ∀ σ, -k (x a) ≤ U σ (x a) :=
    Measure.ae_pi_of_ae (p := fun a y => ∀ σ, -k y ≤ U σ y) hkU
  have hδ : 1 - s ≤ (1 - s) / s := le_div_self (sub_nonneg.2 hs1) hs hs1
  have hc : Integrable (fun _ : Fin M → 𝒳 => (N : ℝ) * Real.log 2) (Measure.pi ρ) :=
    integrable_const _
  refine (integral_mono_ae (hF.sub hFs).abs (((hc.fun_add hFs.abs).fun_add hRi).const_mul
    ((1 - s) / s))
    (hae.mono fun x hx => ?_)).trans ?_
  · obtain ⟨h1, h2⟩ := isingPatternFreeEnergy_sub_const_mul_mem_Icc hx hs hs1
    have h0 : 0 ≤ ∑ a, |k (x a)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h3 : 0 ≤ (1 - s) / s := (sub_nonneg.2 hs1).trans hδ
    refine abs_le.2 ⟨le_trans (neg_le_neg ?_) h1, h2.trans (mul_le_mul_of_nonneg_left ?_ h3)⟩
    · refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => le_abs_self (k (x a)))
        (sub_nonneg.2 hs1)).trans (mul_le_mul hδ ?_ h0 h3)
      exact le_add_of_nonneg_left (by positivity)
    · rw [add_assoc]
      exact add_le_add_right (le_add_of_le_of_nonneg (le_abs_self _) h0) _
  · rw [integral_const_mul, integral_add (hc.fun_add hFs.abs) hRi, integral_add hc hFs.abs]
    simp only [integral_const, probReal_univ, one_smul]
    exact mul_le_mul_of_nonneg_left (add_le_add_right hRC _) ((sub_nonneg.2 hs1).trans hδ)

/-- **The limit at the endpoint from the limits inside.** For every `N` let `M N` patterns be
independent, with `M N / N → α`, and let their energies `U N` be integrable with `U N σ ≥ -k N` and
`𝔼 |k N| ≤ C`. Suppose that for `s < 1` close to `1` the free energy per spin for `s U N` converges
in `L¹` to a number `P s`. Then `P s` has a limit `q` as `s → 1`, and the free energy per spin for
`U N` converges in `L¹` to `q`. -/
theorem exists_tendsto_isingPatternFreeEnergy_of_const_mul {𝒳 : ℕ → Type*}
    [∀ N, MeasurableSpace (𝒳 N)] {M : ℕ → ℕ} {ρ : ∀ N, Fin (M N) → Measure (𝒳 N)}
    [∀ N a, IsProbabilityMeasure (ρ N a)] {U : ∀ N, (Fin N → ℤˣ) → 𝒳 N → ℝ}
    {k : ∀ N, 𝒳 N → ℝ} {α C : ℝ} {P : ℝ → ℝ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (hU : ∀ N a σ, Integrable (U N σ) (ρ N a)) (hk : ∀ N a, Integrable (k N) (ρ N a))
    (hkC : ∀ N a, ∫ x, |k N x| ∂ρ N a ≤ C) (hkU : ∀ N a, ∀ᵐ x ∂ρ N a, ∀ σ, -k N x ≤ U N σ x)
    (h : ∀ᶠ s in 𝓝[<] 1, Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ *
      isingPatternFreeEnergy (fun σ y => s * U N σ y) x - P s| ∂(Measure.pi (ρ N))) atTop (𝓝 0)) :
    ∃ q, Tendsto P (𝓝[<] 1) (𝓝 q) ∧ Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ *
      isingPatternFreeEnergy (U N) x - q| ∂(Measure.pi (ρ N))) atTop (𝓝 0) := by
  have hδ : Tendsto (fun s : ℝ => (1 - s) / s) (𝓝[<] 1) (𝓝 0) := by
    have h : ContinuousAt (fun s : ℝ => (1 - s) / s) 1 := by fun_prop (disch := norm_num)
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  refine exists_tendsto_integral_norm_sub_of_integral_norm_sub_le (E := ℝ)
    (P := fun N => Measure.pi (ρ N)) (K := Real.log 2 + (α + 1) * |C|) hδ h ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with s hs
  filter_upwards [hM.eventually_le_const (lt_add_one α), eventually_ne_atTop 0] with N hN hN0
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN0
  refine ⟨(integrable_isingPatternFreeEnergy fun a σ => (hU N a σ).const_mul s).const_mul _,
    (integrable_isingPatternFreeEnergy (hU N)).const_mul _, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (integral_abs_isingPatternFreeEnergy_sub_const_mul_le
    (hU N) (hk N) (fun a => (hkC N a).trans (le_abs_self C)) (hkU N) hs.1 hs.2.le)
    (inv_nonneg.2 (N.cast_nonneg (α := ℝ)))
  simp only [← mul_sub, norm_mul, Real.norm_of_nonneg (inv_nonneg.2 (N.cast_nonneg (α := ℝ))),
    integral_const_mul, Real.norm_eq_abs]
  refine h1.trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (sub_nonneg.2 hs.2.le) hs.1.le)
  have h2 := mul_le_mul_of_nonneg_right hN (abs_nonneg C)
  have h3 : (N : ℝ)⁻¹ * (M N * |C|) = M N / N * |C| := by ring
  rw [mul_add, mul_add, inv_mul_cancel_left₀ hN', h3]
  linarith

/-! ### Sub-Gaussian patterns -/

variable {M : ℕ → ℕ} {α b P : ℝ} {v : ℝ≥0} {μ : ∀ N : ℕ, ℕ → Fin N → Measure ℝ}
  [∀ N a i, IsProbabilityMeasure (μ N a i)]

/-- **Random activations and sub-Gaussian patterns with** `v b ≤ 1`. The entries of the patterns are
independent, and the entry `i` of the pattern `a` has the law `μ N a i` with variance `1`, which is
sub-Gaussian with the parameter `v`. Each pattern has an independent type `θ` with the law `ν` and
the activation `f θ`, which is continuous at almost every point for the Gaussian law and satisfies
`-k θ ≤ f θ y ≤ k θ + b y² / 2` with an integrable `k`. If `v b ≤ 1` and `M N / N → α`, then the
variational values for `s f` have a limit `q` as `s → 1` from below, and the free energy per spin
converges in `L¹` to `q`. In particular the limit is the same for all such laws `μ`. -/
theorem exists_tendsto_isingPatternFreeEnergy_of_mul_le_one {Θ : Type*} [MeasurableSpace Θ]
    {ν : Measure Θ} [IsProbabilityMeasure ν] {f : Θ → ℝ → ℝ} {k : Θ → ℝ}
    (hμ : ∀ N a i, HasSubgaussianMGF id v (μ N a i)) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hf : Measurable (uncurry f)) (hk : Integrable k ν)
    (hc : ∀ᵐ θ ∂ν, ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt (f θ) x) (hb : v * b ≤ 1)
    (hfb : ∀ᵐ θ ∂ν, ∀ y, f θ y ∈ Set.Icc (-k θ) (k θ + b / 2 * y ^ 2))
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    ∃ q, Tendsto (fun s => randomPerceptronParisiValue ν (fun θ y => s * f θ y) α) (𝓝[<] 1)
        (𝓝 q) ∧
      Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * isingPatternFreeEnergy typedEnergy[N, f] x - q|
        ∂(Measure.pi fun a : Fin (M N) => ν.prod (Measure.pi (μ N a)))) atTop (𝓝 0) := by
  have habs : ∀ᵐ θ ∂ν, ∀ y, |f θ y| ≤ |k θ| + |b| / 2 * y ^ 2 := hfb.mono fun θ h y => by
    have h1 := h y
    have h3 := mul_le_mul_of_nonneg_right (le_abs_self b) (by positivity : 0 ≤ y ^ 2 / 2)
    have h4 : 0 ≤ |b| / 2 * y ^ 2 := by positivity
    exact abs_le.2 ⟨by linarith [h1.1, le_abs_self (k θ)], by linarith [h1.2, le_abs_self (k θ)]⟩
  refine exists_tendsto_isingPatternFreeEnergy_of_const_mul
    (ρ := fun N (a : Fin (M N)) => ν.prod (Measure.pi (μ N a)))
    (U := fun N => typedEnergy[N, f]) (k := fun N x => k x.1) (C := ∫ θ, |k θ| ∂ν) hM
    (fun N a σ => ?_) (fun N a => hk.comp_fst _) (fun N a => ?_) (fun N a => ?_) ?_
  · have hy := ((hasSubgaussianMGF_patternField (hμ N a) σ).memLp 2).integrable_sq
    refine ((hk.abs.comp_fst (Measure.pi (μ N a))).add
      ((hy.const_mul (|b| / 2)).comp_snd ν)).mono'
      (hf.comp (by fun_prop : Measurable fun x : Θ × (Fin N → ℝ) =>
        (x.1, patternField[N, σ, x.2]))).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae habs] with x hx
    exact hx _
  · exact (integral_fun_fst (ν := Measure.pi (μ N a)) fun θ => |k θ|).trans_le (by simp)
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hfb] with x hx σ
    exact (hx _).1
  · filter_upwards [Ioo_mem_nhdsLT one_pos] with s hs
    have hs' : v * (s * b) < 1 := by
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left hb hs.1.le).trans_lt (by simpa using hs.2)
    refine (tendsto_isingPatternFreeEnergy_of_abs_le_sq (k := fun θ => |k θ|) hμ h2
      (f := fun θ y => s * f θ y) (by fun_prop) hk.abs
      (hc.mono fun θ h => h.mono fun y hy => hy.const_mul s) hs' (L := |b| / 2) ?_ ?_ hM).1
    · filter_upwards [hfb] with θ hθ y
      have h1 := mul_le_mul_of_nonneg_left (hθ y).2 hs.1.le
      have h3 := mul_le_mul_of_nonneg_left (le_abs_self (k θ)) hs.1.le
      have h4 := mul_le_of_le_one_left (abs_nonneg (k θ)) hs.2.le
      linarith
    · filter_upwards [habs] with θ hθ y
      rw [abs_mul, abs_of_pos hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs.2.le).trans (hθ y)

/-- **One activation and sub-Gaussian patterns with** `v b ≤ 1`. The patterns are as in
`exists_tendsto_isingPatternFreeEnergy_of_mul_le_one`. The function `f` is measurable, continuous at
almost every point for the Gaussian law, and `-A ≤ f y ≤ A + b y² / 2`. If `v b ≤ 1` and
`M N / N → α`, then the variational values for `s f` have a limit `q` as `s → 1` from below, and the
free energy per spin converges in `L¹` to `q`. -/
theorem exists_tendsto_perceptronFreeEnergy_of_mul_le_one {f : ℝ → ℝ} {A : ℝ}
    (hμ : ∀ N a i, HasSubgaussianMGF id v (μ N a i)) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hf : Measurable f) (hc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt f x) (hb : v * b ≤ 1)
    (hfb : ∀ y, f y ∈ Set.Icc (-A) (A + b / 2 * y ^ 2))
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    ∃ q, Tendsto (fun s => perceptronParisiValue (fun y => s * f y) α) (𝓝[<] 1) (𝓝 q) ∧
      Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * perceptronFreeEnergy f x - q|
        ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a))) atTop (𝓝 0) := by
  obtain ⟨q, h1, h3⟩ := exists_tendsto_isingPatternFreeEnergy_of_mul_le_one
    (ν := Measure.dirac ()) (f := fun _ => f) (k := fun _ => A) hμ h2 (hf.comp measurable_snd)
    (integrable_const _) (.of_forall fun _ => hc) hb (.of_forall fun _ => hfb) hM
  simp only [randomPerceptronParisiValue_const] at h1
  exact ⟨q, h1, h3.congr fun N => integral_comp_isingPatternFreeEnergy_const_eq hf _
    (F := fun t => |(N : ℝ)⁻¹ * t - q|) (by fun_prop)⟩

/-! ### The Hopfield model -/

variable {q : ℝ → ℝ}

/-- **The free energy of the Hopfield model with sub-Gaussian patterns for** `v b ≤ 1`. The entries
of the patterns are independent, and the entry `i` of the pattern `a` has the law `μ N a i` with
variance `1`, which is sub-Gaussian with the parameter `v`. Let `b ≥ 0`, `v b ≤ 1` and `M N / N → α`
with `α > 0`. Then the free energy per spin converges in `L¹` to the limit `P` for Gaussian
patterns: the minimum of `α quadraticPathValue b q` plus the Ising entropy over the monotone paths
`q` with `quadraticPathDenom b q 0 > 0`. -/
theorem tendsto_integral_abs_perceptronFreeEnergy_half_mul_sq_of_hasSubgaussianMGF
    (hμ : ∀ N a i, HasSubgaussianMGF id v (μ N a i)) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hb0 : 0 ≤ b) (hb : v * b ≤ 1)
    (hα : 0 < α) (hq : IsMonotonePath 1 q) (h0 : 0 < quadraticPathDenom b q 0)
    (hqP : ((α * quadraticPathValue b q : ℝ) : EReal) + isingEntropy q = P)
    (hP : ∀ p, IsMonotonePath 1 p → 0 < quadraticPathDenom b p 0 →
      (P : EReal) ≤ ((α * quadraticPathValue b p : ℝ) : EReal) + isingEntropy p)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x - P|
      ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a))) atTop (𝓝 0) := by
  have hv : 1 ≤ (v : ℝ) := h2 1 0 0 ▸ (hμ 1 0 0).integral_sq_le
  have hf (y : ℝ) : b / 2 * y ^ 2 ∈ Set.Icc (-0) (0 + b / 2 * y ^ 2) :=
    ⟨by rw [neg_zero]; positivity, (zero_add _).ge⟩
  obtain ⟨p, hp, h⟩ := exists_tendsto_perceptronFreeEnergy_of_mul_le_one hμ h2 (by fun_prop)
    (.of_forall fun y => by fun_prop) hb hf hM
  -- the same theorem for Gaussian patterns identifies the limit
  obtain ⟨p', hp', h'⟩ := exists_tendsto_perceptronFreeEnergy_of_mul_le_one (v := 1)
    (μ := fun _ _ _ => gaussianReal 0 1) (fun _ _ _ => hasSubgaussianMGF_id_gaussianReal 1)
    (fun _ _ _ => integral_sq_gaussianReal_zero_one) (by fun_prop)
    (.of_forall fun y => by fun_prop)
    (by simpa using (le_mul_of_one_le_left hb0 hv).trans hb) hf hM
  rw [tendsto_nhds_unique hp hp'] at h
  rwa [eq_of_tendsto_integral_norm_sub (E := ℝ)
    (.of_forall fun N => (integrable_perceptronFreeEnergy_half_mul_sq b).const_mul _) h'
    (tendsto_integral_abs_perceptronFreeEnergy_half_mul_sq_of_isMinimizer hb0 hα hq h0 hqP hP
      hM)] at h

/-- **The mean free energy per spin with sub-Gaussian patterns,** under the assumptions of
`tendsto_integral_abs_perceptronFreeEnergy_half_mul_sq_of_hasSubgaussianMGF`. -/
theorem tendsto_integral_perceptronFreeEnergy_half_mul_sq_of_hasSubgaussianMGF
    (hμ : ∀ N a i, HasSubgaussianMGF id v (μ N a i)) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hb0 : 0 ≤ b) (hb : v * b ≤ 1)
    (hα : 0 < α) (hq : IsMonotonePath 1 q) (h0 : 0 < quadraticPathDenom b q 0)
    (hqP : ((α * quadraticPathValue b q : ℝ) : EReal) + isingEntropy q = P)
    (hP : ∀ p, IsMonotonePath 1 p → 0 < quadraticPathDenom b p 0 →
      (P : EReal) ≤ ((α * quadraticPathValue b p : ℝ) : EReal) + isingEntropy p)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x
      ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a))) atTop (𝓝 P) := by
  simp only [← integral_const_mul]
  exact tendsto_integral_of_tendsto_integral_norm_sub
    (.of_forall fun N => (integrable_perceptronFreeEnergy_half_mul_sq_of_integrable_sq
      (fun a i => ((hμ N a i).memLp 2).integrable_sq) b).const_mul _)
    (tendsto_integral_abs_perceptronFreeEnergy_half_mul_sq_of_hasSubgaussianMGF hμ h2 hb0 hb hα hq
      h0 hqP hP hM)

/-- **The Hopfield model with random signs for** `b ≤ 1`: for patterns with independent uniform
signs and `M N / N → α` with `α > 0`, the mean free energy per spin converges to the limit `P` for
Gaussian patterns. This includes the endpoint `b = 1`. -/
theorem tendsto_integral_perceptronFreeEnergy_half_mul_sq_rademacher (hb0 : 0 ≤ b) (hb : b ≤ 1)
    (hα : 0 < α) (hq : IsMonotonePath 1 q) (h0 : 0 < quadraticPathDenom b q 0)
    (hqP : ((α * quadraticPathValue b q : ℝ) : EReal) + isingEntropy q = P)
    (hP : ∀ p, IsMonotonePath 1 p → 0 < quadraticPathDenom b p 0 →
      (P : EReal) ≤ ((α * quadraticPathValue b p : ℝ) : EReal) + isingEntropy p)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x
      ∂(Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N =>
        TauCeti.Probability.rademacherMeasure)) atTop (𝓝 P) :=
  tendsto_integral_perceptronFreeEnergy_half_mul_sq_of_hasSubgaussianMGF (v := 1)
    (μ := fun _ _ _ => TauCeti.Probability.rademacherMeasure)
    (fun _ _ _ => TauCeti.Probability.hasSubgaussianMGF_id_rademacherMeasure)
    (fun _ _ _ => by simp [TauCeti.Probability.integral_pow_rademacherMeasure]) hb0
    (by simpa using hb) hα hq h0 hqP hP hM

end SpinGlasses

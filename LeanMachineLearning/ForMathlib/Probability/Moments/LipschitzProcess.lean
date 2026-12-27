/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.ExpectedSup
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.EntropyNumbers
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Moments.SubGaussian.Maximum

/-!
# The expected supremum of an almost surely Lipschitz process

A real process `X` over a pseudometric space is almost surely Lipschitz if
`X t - X u ≤ C · dist t u` for a random constant `C`. The expected supremum of such a process over a
set `A` differs from the expected maximum over a net of `A` of radius `ε` by at most `ε 𝔼 C`. If the
process is sub-Gaussian, this gives bounds in which the covering numbers of `A` at small radii do
not enter.

The constant `C` takes values in `[0, ∞]`, and need not be measurable. The Lipschitz bound is
assumed almost surely for each pair of points, not simultaneously for all pairs.

## Main results

* `ProbabilityTheory.expectedSup_le_expectedSup_add_lintegral`: replacing an index set by a finite
  one which approximates it, with no distance on the indices.
* `ProbabilityTheory.expectedSup_le_sqrt_log_of_encard_le`: the maximal inequality for sub-Gaussian
  variables.
* `ProbabilityTheory.expectedSup_le_mul_lintegral_add_sqrt_log`: the Lipschitz maximal inequality,
  `𝔼 sup X ≤ ε 𝔼 C + √(2 σ² log N(ε))`.
* `ProbabilityTheory.expectedSup_le_mul_lintegral_add_lintegral_sqrt_log`: the improved chaining
  bound, `𝔼 sup X ≤ 2 δ 𝔼 C + 400 ∫_δ^∞ √(log N(ε)) dε`.

## References

* R. van Handel, *Probability in High Dimension*, lecture notes, Princeton University, 2016,
  Lemmas 5.1 and 5.7 and Theorem 5.31 (Problem 5.11).
-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal

public section

namespace ProbabilityTheory

variable {Ω T : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : T → Ω → ℝ}

/-- **Approximating the index set**: if each `X t` with `t ∈ A` exceeds some `X p` with `p` in the
finite set `P` by at most `D`, almost surely, then the expected supremum over `A` is at most the
one over `P` plus the integral of `D`. Only the increments of `X` need to be integrable, and `D`
need not be measurable. -/
theorem expectedSup_le_expectedSup_add_lintegral {A : Set T} {P : Finset T} {D : Ω → ℝ≥0∞}
    (hX : ∀ t u, Integrable (fun ω ↦ X t ω - X u ω) μ)
    (hD : ∀ t ∈ A, ∃ p ∈ P, ∀ᵐ ω ∂μ, ENNReal.ofReal (X t ω - X p ω) ≤ D ω) :
    expectedSup X μ A ≤ expectedSup X μ P + ∫⁻ ω, D ω ∂μ := by
  refine iSup₂_le fun F hF ↦ iSup_le fun hFA ↦ ?_
  have hP : P.Nonempty := by
    obtain ⟨t, ht⟩ := hF
    exact (hD t (hFA ht)).imp fun _ h ↦ h.1
  obtain ⟨p₀, -⟩ := id hP
  have hsub {G : Finset T} (hG : G.Nonempty) (ω : Ω) : G.sup' hG (fun t ↦ X t ω) =
      G.sup' hG (fun t ↦ X t ω - X p₀ ω) + X p₀ ω := by
    rw [Finset.sup'_add]
    simp
  have hdiff : Integrable (fun ω ↦ F.sup' hF (fun t ↦ X t ω) - P.sup' hP fun t ↦ X t ω) μ := by
    refine ((integrable_finset_sup' hF fun t _ ↦ hX t p₀).sub
      (integrable_finset_sup' hP fun t _ ↦ hX t p₀)).congr (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.sub_apply, hsub hF, hsub hP]
    ring
  have hle : ∀ᵐ ω ∂μ, ENNReal.ofReal
      (F.sup' hF (fun t ↦ X t ω) - P.sup' hP fun t ↦ X t ω) ≤ D ω := by
    choose! π hπP hπ using hD
    filter_upwards [(Finset.eventually_all F).2 fun t ht ↦ hπ t (hFA ht)] with ω hω
    obtain ⟨t, ht, htmax⟩ := F.exists_mem_eq_sup' hF fun t ↦ X t ω
    rw [htmax]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hω t ht)
    exact sub_le_sub_left (P.le_sup' (fun t ↦ X t ω) (hπP t (hFA ht))) _
  by_cases hi : Integrable (fun ω ↦ P.sup' hP fun t ↦ X t ω) μ
  · have heq : ∫ ω, F.sup' hF (fun t ↦ X t ω) ∂μ = ∫ ω, P.sup' hP (fun t ↦ X t ω) ∂μ +
        ∫ ω, (F.sup' hF (fun t ↦ X t ω) - P.sup' hP fun t ↦ X t ω) ∂μ := by
      rw [← integral_add hi hdiff]
      simp
    rw [heq]
    refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
    · exact le_iSup₂_of_le P hP (le_iSup_of_le subset_rfl le_rfl)
    · exact TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal.trans (lintegral_mono_ae hle)
  · have hundef : ¬ Integrable (fun ω ↦ F.sup' hF fun t ↦ X t ω) μ := fun h ↦
      hi ((h.sub hdiff).congr (ae_of_all _ fun ω ↦ by simp))
    rw [integral_undef hundef, ENNReal.ofReal_zero]
    exact zero_le

/-- **The maximal inequality for the expected supremum** (van Handel, Lemma 5.1, for sub-Gaussian
variables): if `X t` is sub-Gaussian with variance proxy `σ2` for `t ∈ A`, and `A` has at most `n`
elements, then `𝔼 sup_{t ∈ A} X t ≤ √(2 σ2 log n)`. No independence is assumed. Here `n` may be `∞`,
and then the bound is `0` if `σ2 = 0`. -/
theorem expectedSup_le_sqrt_log_of_encard_le [IsZeroOrProbabilityMeasure μ] {A : Set T}
    {σ2 : ℝ≥0} (h : ∀ t ∈ A, HasSubgaussianMGF (X t) σ2 μ) {n : ℕ∞} (hn : A.encard ≤ n) :
    expectedSup X μ A ≤ (2 * σ2 * (ENNReal.log (n : ℝ≥0∞)).toENNReal) ^ (2⁻¹ : ℝ) := by
  refine iSup₂_le fun F hF ↦ iSup_le fun hFA ↦ ?_
  have hF1 : (1 : ℝ) ≤ F.card := by exact_mod_cast hF.card_pos
  have hlog : ENNReal.ofReal (Real.log F.card) ≤ (ENNReal.log (n : ℝ≥0∞)).toENNReal := by
    have h1 : ENNReal.log (ENNReal.ofReal F.card) = (Real.log F.card : EReal) :=
      ENNReal.log_ofReal_of_pos (by linarith)
    rw [← EReal.real_coe_toENNReal, ← h1, ENNReal.ofReal_natCast]
    refine EReal.toENNReal_le_toENNReal (ENNReal.log_le_log ?_)
    have h2 : (F.card : ℕ∞) ≤ n :=
      (Set.encard_coe_eq_coe_finsetCard F).ge.trans ((encard_le_encard hFA).trans hn)
    exact_mod_cast ENat.toENNReal_mono h2
  calc ENNReal.ofReal (∫ ω, F.sup' hF (fun t ↦ X t ω) ∂μ)
      ≤ ENNReal.ofReal (√(2 * σ2 * Real.log F.card)) :=
        ENNReal.ofReal_le_ofReal
          (TauCeti.integral_sup'_le_of_hasSubgaussianMGF hF fun t ht ↦ h t (hFA ht))
    _ = (2 * σ2 * ENNReal.ofReal (Real.log F.card)) ^ (2⁻¹ : ℝ) := by
        rw [Real.sqrt_eq_rpow, one_div, ← ENNReal.ofReal_rpow_of_nonneg
          (mul_nonneg (by positivity) (Real.log_nonneg hF1)) (by norm_num)]
        congr 1
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two]
        simp
    _ ≤ _ := by gcongr

variable [PseudoMetricSpace T] {C : Ω → ℝ≥0∞}

/-- For a Lipschitz process, a finite net of radius `ε` changes the expected supremum by at most
`ε 𝔼 C`. -/
theorem expectedSup_le_expectedSup_add_mul_lintegral {A : Set T} {P : Finset T} {ε : ℝ≥0}
    (hX : ∀ t u, Integrable (fun ω ↦ X t ω - X u ω) μ)
    (hC : ∀ t u, ∀ᵐ ω ∂μ, ENNReal.ofReal (X t ω - X u ω) ≤ C ω * nnDist t u)
    (hP : ∀ t ∈ A, ∃ p ∈ P, nnDist t p ≤ ε) :
    expectedSup X μ A ≤ expectedSup X μ P + ε * ∫⁻ ω, C ω ∂μ := by
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine expectedSup_le_expectedSup_add_lintegral hX fun t ht ↦ ?_
  obtain ⟨p, hp, htp⟩ := hP t ht
  refine ⟨p, hp, (hC t p).mono fun ω hω ↦ hω.trans ?_⟩
  rw [mul_comm]
  gcongr

/-- **The Lipschitz maximal inequality** (van Handel, Lemma 5.7): if every `X t` is sub-Gaussian
with variance proxy `σ2` and `X t - X u ≤ C · dist t u` almost surely, then
`𝔼 sup_{t ∈ A} X t ≤ ε 𝔼 C + √(2 σ2 log N(ε))` for every radius `ε`, where `N(ε)` is the external
covering number of `A`. -/
theorem expectedSup_le_mul_lintegral_add_sqrt_log [IsZeroOrProbabilityMeasure μ] {σ2 : ℝ≥0}
    (h : ∀ t, HasSubgaussianMGF (X t) σ2 μ)
    (hC : ∀ t u, ∀ᵐ ω ∂μ, ENNReal.ofReal (X t ω - X u ω) ≤ C ω * nnDist t u)
    (A : Set T) (ε : ℝ≥0) :
    expectedSup X μ A ≤ ε * ∫⁻ ω, C ω ∂μ +
      (2 * σ2 * (ENNReal.log (externalCoveringNumber ε A : ℝ≥0∞)).toENNReal) ^ (2⁻¹ : ℝ) := by
  rcases eq_or_ne (externalCoveringNumber ε A) ⊤ with htop | htop
  · exact le_add_left (expectedSup_le_sqrt_log_of_encard_le (fun t _ ↦ h t) (htop ▸ le_top))
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 htop
  obtain ⟨P, hPm, hP⟩ := exists_finset_cover_of_externalCoveringNumber_le hm.ge
  rw [add_comm]
  refine (expectedSup_le_expectedSup_add_mul_lintegral
    (fun t u ↦ (h t).integrable.sub (h u).integrable) hC hP).trans (add_le_add_left ?_ _)
  refine expectedSup_le_sqrt_log_of_encard_le (fun t _ ↦ h t) (hm ▸ ?_)
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast hPm

/-- **The improved chaining bound** (van Handel, Theorem 5.31): if the process is centred, its
increments `X t - X u` are sub-Gaussian with variance proxy `dist t u ^ 2`, and
`X t - X u ≤ C · dist t u` almost surely, then
`𝔼 sup_{t ∈ A} X t ≤ 2 δ 𝔼 C + 400 ∫_δ^∞ √(log N(ε)) dε` for every `δ`. The entropy integral may
diverge at `0`. -/
theorem expectedSup_le_mul_lintegral_add_lintegral_sqrt_log
    (h : ∀ t u, HasSubgaussianMGF (fun ω ↦ X t ω - X u ω) (nnDist t u ^ 2) μ)
    (h0 : ∀ t, ∫ ω, X t ω ∂μ = 0)
    (hC : ∀ t u, ∀ᵐ ω ∂μ, ENNReal.ofReal (X t ω - X u ω) ≤ C ω * nnDist t u)
    (A : Set T) (δ : ℝ≥0) :
    expectedSup X μ A ≤ 2 * δ * ∫⁻ ω, C ω ∂μ + 400 * ∫⁻ ε in Ioi (δ : ℝ),
      (ENNReal.log (externalCoveringNumber ε.toNNReal A : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · refine le_trans (iSup₂_le fun F hF ↦ iSup_le fun hFA ↦ ?_) (zero_le)
    exact absurd (hFA hF.choose_spec) (notMem_empty _)
  rcases eq_or_ne (externalCoveringNumber (2 * δ) A) ⊤ with htop | htop
  · rcases eq_or_ne δ 0 with rfl | hδ
    · refine (expectedSup_le_lintegral_sqrt_log_externalCoveringNumber h h0 A).trans
        (le_add_left ?_)
      rw [NNReal.coe_zero]
      gcongr
      norm_num
    · have hint := mul_log_externalCoveringNumber_rpow_le_setLIntegral A δ
      have hlog : (ENNReal.log ((⊤ : ℕ∞) : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) = ⊤ := by simp
      rw [htop, hlog, ENNReal.mul_top (by simpa using hδ), top_le_iff] at hint
      simp [hint]
  obtain ⟨P, -, hP, hint⟩ := exists_finset_cover_lintegral_sqrt_log_le hA htop
  rw [add_comm]
  refine (expectedSup_le_expectedSup_add_mul_lintegral (fun t u ↦ (h t u).integrable) hC
    hP).trans (add_le_add ?_ (by push_cast; rfl))
  refine (expectedSup_le_lintegral_sqrt_log_externalCoveringNumber h h0 P).trans ?_
  calc _ ≤ 100 * (4 * ∫⁻ ε in Ioi (δ : ℝ), (ENNReal.log
        (externalCoveringNumber ε.toNNReal A : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ)) := by gcongr
    _ = _ := by rw [← mul_assoc]; norm_num

end ProbabilityTheory

end

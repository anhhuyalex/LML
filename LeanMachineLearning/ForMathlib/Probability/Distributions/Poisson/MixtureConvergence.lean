/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Monotone
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Bounded convergence for mixtures over a tight family of laws on `ℕ`

If uniformly bounded functions `h N` on `ℕ` tend to `0` pointwise and the laws `π N` on `ℕ` are
uniformly tight, then `∫ h N dπ N → 0` (`tendsto_integral_nat_of_tight`). The laws need not
converge. For Poisson laws whose means are bounded, tightness is
`exists_poissonMeasure_Ioi_le`, and with an inner integral against a fixed law the pointwise
hypothesis is the dominated convergence theorem
(`tendsto_integral_poissonMeasure_integral_of_tendsto`). This is the dominated convergence over
the Poisson number of cavity terms in Talagrand's proofs of Lemmas 6.7.11 and 6.7.12, where the
mean number of terms depends on the number of sites.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-- **Bounded convergence for a tight family of laws on `ℕ`.** If `|h N r| ≤ C`, `h N r → 0` for
every `r`, and the laws `π N` are uniformly tight (`π N {r > R} ≤ ε` for all `N`), then
`∫ h N dπ N → 0`. -/
theorem tendsto_integral_nat_of_tight {β : Type*} {l : Filter β} {π : β → Measure ℕ}
    [∀ N, IsProbabilityMeasure (π N)]
    (hπ : ∀ ε > 0, ∃ R : ℕ, ∀ N, (π N).real (Set.Ioi R) ≤ ε)
    {h : β → ℕ → ℝ} {C : ℝ} (hC : ∀ N r, |h N r| ≤ C)
    (hlim : ∀ r, Tendsto (fun N => h N r) l (𝓝 0)) :
    Tendsto (fun N => ∫ r, h N r ∂π N) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  obtain ⟨R, hR⟩ := hπ (ε / (2 * (C' + 1))) (by positivity)
  have hsum : Tendsto (fun N => ∑ r ∈ Finset.Iic R, |h N r|) l (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.Iic R) fun r _ => (hlim r).abs
  filter_upwards [hsum.eventually (gt_mem_nhds (half_pos hε))] with N hN
  rw [Real.dist_0_eq_abs]
  have hint : Integrable (h N) (π N) := Integrable.of_bound
    (measurable_of_countable _).aestronglyMeasurable C
    (ae_of_all _ fun r => (Real.norm_eq_abs _).le.trans (hC N r))
  rw [← integral_add_compl (s := Set.Iic R) measurableSet_Iic hint]
  have h1 : ‖∫ r in Set.Iic R, h N r ∂π N‖ ≤
      (∑ r ∈ Finset.Iic R, |h N r|) * (π N).real (Set.Iic R) :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun r hr => by
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun r => |h N r|) (fun _ _ => abs_nonneg _)
        (Finset.mem_Iic.2 hr)
  have h2 : ‖∫ r in (Set.Iic R)ᶜ, h N r ∂π N‖ ≤ C' * (π N).real (Set.Iic R)ᶜ :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun r _ => by
      rw [Real.norm_eq_abs]; exact (hC N r).trans (le_max_left _ _)
  rw [Set.compl_Iic] at h2
  have hle1 : (π N).real (Set.Iic R) ≤ 1 := measureReal_le_one
  have hs0 : 0 ≤ ∑ r ∈ Finset.Iic R, |h N r| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have e1 : C' * (π N).real (Set.Ioi R) ≤ ε / 2 := by
    calc C' * (π N).real (Set.Ioi R) ≤ C' * (ε / (2 * (C' + 1))) :=
          mul_le_mul_of_nonneg_left (hR N) hC'0
      _ ≤ ε / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
          nlinarith
  calc |(∫ r in Set.Iic R, h N r ∂π N) + ∫ r in (Set.Iic R)ᶜ, h N r ∂π N|
      ≤ ‖∫ r in Set.Iic R, h N r ∂π N‖ + ‖∫ r in (Set.Iic R)ᶜ, h N r ∂π N‖ := abs_add_le _ _
    _ ≤ (∑ r ∈ Finset.Iic R, |h N r|) * 1 + C' * (π N).real (Set.Ioi R) := by
        gcongr
        · exact h1.trans (mul_le_mul_of_nonneg_left hle1 hs0)
        · rw [Set.compl_Iic]; exact h2
    _ < ε := by linarith

/-- The means of a bounded function over a sequence of probability measures are integrable for every
finite measure on `ℕ`. -/
theorem integrable_integral_nat_of_abs_le {Ω : ℕ → Type*} [∀ r, MeasurableSpace (Ω r)]
    (π : Measure ℕ) [IsFiniteMeasure π] (ρ : ∀ r, Measure (Ω r)) [∀ r, IsProbabilityMeasure (ρ r)]
    {f : ∀ r, Ω r → ℝ} {C : ℝ} (hfC : ∀ r x, |f r x| ≤ C) :
    Integrable (fun r => ∫ x, f r x ∂ρ r) π :=
  Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable C (ae_of_all _ fun r => by
    simpa using norm_integral_le_of_norm_le_const (μ := ρ r) (ae_of_all _ fun x =>
      (Real.norm_eq_abs _).le.trans (hfC r x)))

/-- The difference of the means of two bounded functions over a mixture, indexed by `ℕ`, of
probability measures is the mean of the difference. -/
theorem integral_integral_sub_nat {Ω : ℕ → Type*} [∀ r, MeasurableSpace (Ω r)] (π : Measure ℕ)
    [IsFiniteMeasure π] (ρ : ∀ r, Measure (Ω r)) [∀ r, IsProbabilityMeasure (ρ r)]
    {f g : ∀ r, Ω r → ℝ} (hf : ∀ r, AEStronglyMeasurable (f r) (ρ r))
    (hg : ∀ r, AEStronglyMeasurable (g r) (ρ r)) {C : ℝ} (hfC : ∀ r x, |f r x| ≤ C)
    (hgC : ∀ r x, |g r x| ≤ C) :
    ∫ r, ∫ x, f r x ∂ρ r ∂π - ∫ r, ∫ x, g r x ∂ρ r ∂π = ∫ r, ∫ x, (f r x - g r x) ∂ρ r ∂π := by
  rw [← integral_sub (integrable_integral_nat_of_abs_le π ρ hfC)
    (integrable_integral_nat_of_abs_le π ρ hgC)]
  exact integral_congr_ae (ae_of_all _ fun r => (integral_sub
    (Integrable.of_bound (hf r) C (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hfC r x)))
    (Integrable.of_bound (hg r) C (ae_of_all _ fun x =>
      (Real.norm_eq_abs _).le.trans (hgC r x)))).symm)

/-- **Comparison of two means over a mixture indexed by `ℕ`.** If `|f - g| ≤ c h` for bounded
functions, then the means of `f` and `g` over the mixture differ by at most `c` times the mean of
`h`. -/
theorem abs_integral_integral_sub_nat_le {Ω : ℕ → Type*} [∀ r, MeasurableSpace (Ω r)]
    (π : Measure ℕ) [IsFiniteMeasure π] (ρ : ∀ r, Measure (Ω r)) [∀ r, IsProbabilityMeasure (ρ r)]
    {f g h : ∀ r, Ω r → ℝ} (hf : ∀ r, AEStronglyMeasurable (f r) (ρ r))
    (hg : ∀ r, AEStronglyMeasurable (g r) (ρ r)) (hh : ∀ r, AEStronglyMeasurable (h r) (ρ r))
    {C : ℝ} (hfC : ∀ r x, |f r x| ≤ C) (hgC : ∀ r x, |g r x| ≤ C) (hhC : ∀ r x, |h r x| ≤ C)
    {c : ℝ} (hfg : ∀ r x, |f r x - g r x| ≤ c * h r x) :
    |∫ r, ∫ x, f r x ∂ρ r ∂π - ∫ r, ∫ x, g r x ∂ρ r ∂π| ≤ c * ∫ r, ∫ x, h r x ∂ρ r ∂π := by
  rw [integral_integral_sub_nat π ρ hf hg hfC hgC, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrable_integral_nat_of_abs_le π ρ hhC).const_mul c)
    (ae_of_all _ fun r => ?_)
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le ((Integrable.of_bound (hh r) C (ae_of_all _ fun x =>
    (Real.norm_eq_abs _).le.trans (hhC r x))).const_mul c) (ae_of_all _ (hfg r))

/-- **Bounded convergence over a Poisson number of terms with bounded mean.** Let `ρ r` be
probability measures on spaces `Ω r`, `γ N ≤ γ₀`, and `g N r` uniformly bounded, a.e. strongly
measurable functions with `g N r x → 0` for every `r` and `x`. Then
`∫ ∫ g N r x dρ_r(x) dPo(γ N)(r) → 0`. -/
theorem tendsto_integral_poissonMeasure_integral_of_tendsto {β : Type*} {Ω : ℕ → Type*}
    {l : Filter β} [l.IsCountablyGenerated] [∀ r, MeasurableSpace (Ω r)] (ρ : ∀ r, Measure (Ω r))
    [∀ r, IsProbabilityMeasure (ρ r)] {γ : β → ℝ≥0} {γ₀ : ℝ≥0} (hγ : ∀ N, γ N ≤ γ₀)
    {g : β → ∀ r, Ω r → ℝ} (hgm : ∀ N r, AEStronglyMeasurable (g N r) (ρ r)) {C : ℝ}
    (hC : ∀ N r x, |g N r x| ≤ C) (hlim : ∀ r x, Tendsto (fun N => g N r x) l (𝓝 0)) :
    Tendsto (fun N => ∫ r, ∫ x, g N r x ∂ρ r ∂poissonMeasure (γ N)) l (𝓝 0) := by
  refine tendsto_integral_nat_of_tight (fun ε hε => ?_) (C := C) (fun N r => ?_) fun r => ?_
  · obtain ⟨R, hR⟩ := exists_poissonMeasure_Ioi_le γ₀ (ε := ENNReal.ofReal ε)
      (ENNReal.ofReal_pos.2 hε)
    exact ⟨R, fun N => ENNReal.toReal_le_of_le_ofReal hε.le (hR _ (hγ N))⟩
  · have := norm_integral_le_of_norm_le_const (μ := ρ r) (C := C)
      (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hC N r x))
    simpa [Real.norm_eq_abs] using this
  · simpa using tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall fun N => hgm N r)
      (Eventually.of_forall fun N => ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans
        (hC N r x)) (integrable_const C) (ae_of_all _ fun x => hlim r x)

end ProbabilityTheory

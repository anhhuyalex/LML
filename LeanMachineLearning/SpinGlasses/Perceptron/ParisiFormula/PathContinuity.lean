/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePath
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.VariationalFormula
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathConjugate

/-!
# Functionals of paths that are continuous along monotone paths

The first term of the variational functional of the Ising perceptron is a function `V` of monotone
paths `q : (0, 1) → [0, 1]` with `V (q n) → V p` whenever `q n → p` almost everywhere. The second
term is the conjugate `S` of a functional of step paths, which is nondecreasing in `q`. These two
properties are enough to compare the infima of `V(q) + S(q)` over three classes of paths: all
monotone paths, step paths, and step paths with values less than `1`. The infima are equal. The
argument approximates `q` from below by step paths and multiplies them by numbers `c < 1`.

## Main results

* `SpinGlasses.IsPathContinuous`: functionals that are continuous along monotone paths.
* `SpinGlasses.isPathContinuous_monotonePathRecursion`: the pattern recursion.
* `SpinGlasses.IsPathContinuous.exists_isStepPath_lt_one_add_lt`: a step path with values less than
  `1` whose value is almost as small as that of a given monotone path.
* `SpinGlasses.IsPathContinuous.iInf_isStepPath_lt_one_eq_iInf_isMonotonePath`,
  `SpinGlasses.IsPathContinuous.iInf_isStepPath_eq_iInf_isMonotonePath`: the three infima agree.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Theorem 2.3 and Corollary 3.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Asymptotics

namespace SpinGlasses

/-- A multiple `c q` of a step path with `0 ≤ c` is a step path. -/
theorem IsStepPath.const_mul {k : ℕ} {ζ q : ℕ → ℝ} (h : IsStepPath k ζ q) {c : ℝ} (hc : 0 ≤ c) :
    IsStepPath k ζ fun p => c * q p where
  weight_zero := h.weight_zero
  weight_last := h.weight_last
  strictMonoOn_weight := h.strictMonoOn_weight
  value_zero := by rw [h.value_zero, mul_zero]
  monotoneOn_value := fun _ ha _ hb hab =>
    mul_le_mul_of_nonneg_left (h.monotoneOn_value ha hb hab) hc

theorem stepPath_const_mul (k : ℕ) (ζ q : ℕ → ℝ) (c u : ℝ) :
    stepPath k ζ (fun p => c * q p) u = c * stepPath k ζ q u := by
  simp only [stepPath_def, Finset.mul_sum, mul_ite, mul_zero, mul_sub]

/-- Bounded monotone paths that converge almost everywhere converge in the mean. -/
theorem tendsto_integral_abs_sub_of_ae_tendsto {T : ℝ} {q : ℕ → ℝ → ℝ} {p : ℝ → ℝ}
    (hq : ∀ n, IsMonotonePath T (q n))
    (hp : IsMonotonePath T p)
    (hlim : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun n => q n u) atTop (𝓝 (p u))) :
    Tendsto (fun n => ∫ u in (0 : ℝ)..1, |q n u - p u|) atTop (𝓝 0) := by
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have h : Tendsto (fun n => ∫ u in Ioo (0 : ℝ) 1, |q n u - p u|) atTop
      (𝓝 (∫ _ in Ioo (0 : ℝ) 1, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => T) (fun n =>
      ((hq n).aemeasurable.sub hp.aemeasurable).aestronglyMeasurable.norm) (integrable_const _)
      (fun n => (ae_restrict_mem measurableSet_Ioo).mono fun u hu => ?_)
      (hlim.mono fun u hu => ?_)
    · have h1 := (hq n).mem_Icc u hu
      have h2 := hp.mem_Icc u hu
      rw [Real.norm_eq_abs, abs_abs]
      exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    · simpa using (hu.sub_const (p u)).abs
  rwa [integral_zero] at h

/-- Monotone paths that converge in `L¹(0, 1)` have a subsequence that converges almost
everywhere. -/
theorem exists_subseq_ae_tendsto_of_tendsto_integral_abs_sub {T : ℝ} {q : ℕ → ℝ → ℝ} {p : ℝ → ℝ}
    (hq : ∀ n, IsMonotonePath T (q n)) (hp : IsMonotonePath T p)
    (hlim : Tendsto (fun n => ∫ u in (0 : ℝ)..1, |q n u - p u|) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
      Tendsto (fun n => q (φ n) u) atTop (𝓝 (p u)) := by
  have hd (n : ℕ) : eLpNorm (q n - p) 1 (volume.restrict (Ioo 0 1)) =
      ENNReal.ofReal (∫ u in (0 : ℝ)..1, |q n u - p u|) := by
    have hi := (hq n).integrableOn_Ioo.sub hp.integrableOn_Ioo
    rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hi,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    rfl
  exact (tendstoInMeasure_of_tendsto_eLpNorm (g := p) (f := q) (μ := volume.restrict (Ioo 0 1))
    one_ne_zero (by
      simpa only [hd, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim)).exists_seq_tendsto_ae

/-- A functional `V` of paths `(0, 1) → [0, T]` is **continuous along monotone paths** if
`V (q n) → V p` whenever the monotone paths `q n` converge to the monotone path `p` almost
everywhere. -/
def IsPathContinuous (T : ℝ) (V : (ℝ → ℝ) → ℝ) : Prop :=
  ∀ ⦃q : ℕ → ℝ → ℝ⦄ ⦃p : ℝ → ℝ⦄, (∀ n, IsMonotonePath T (q n)) → IsMonotonePath T p →
    (∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun n => q n u) atTop (𝓝 (p u))) →
      Tendsto (fun n => V (q n)) atTop (𝓝 (V p))

theorem isPathContinuous_def (T : ℝ) (V : (ℝ → ℝ) → ℝ) : IsPathContinuous T V ↔
    ∀ ⦃q : ℕ → ℝ → ℝ⦄ ⦃p : ℝ → ℝ⦄, (∀ n, IsMonotonePath T (q n)) → IsMonotonePath T p →
      (∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun n => q n u) atTop (𝓝 (p u))) →
        Tendsto (fun n => V (q n)) atTop (𝓝 (V p)) := Iff.rfl

/-- **The value of the recursion is continuous** along monotone paths, if `f(√T G)` and
`exp f(√T G)` are integrable. -/
theorem isPathContinuous_monotonePathRecursion_of_integrable {f : ℝ → ℝ} {T : ℝ} (hf : Measurable f)
    (hfi : Integrable (fun y => f (√T * y)) (gaussianReal 0 1))
    (hfe : Integrable (fun y => Real.exp (f (√T * y))) (gaussianReal 0 1)) :
    IsPathContinuous T fun p => monotonePathRecursion f T p := by
  refine fun q p hq hp hlim => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ :=
    exists_pos_forall_abs_monotonePathRecursion_sub_lt_of_integrable hf hfi hfe hε
  filter_upwards [(tendsto_integral_abs_sub_of_ae_tendsto hq hp hlim).eventually_lt_const hδ]
    with n hn
  exact h hp (hq n) hn

/-- **The value of the recursion is continuous** along monotone paths, for every measurable function
of linear growth. -/
theorem isPathContinuous_monotonePathRecursion {f : ℝ → ℝ} (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) (T : ℝ) :
    IsPathContinuous T fun p => monotonePathRecursion f T p :=
  have hi := integrable_mul_and_integrable_exp_of_isBigO hf hO √T
  isPathContinuous_monotonePathRecursion_of_integrable hf hi.1 hi.2

namespace IsPathContinuous

variable {T : ℝ} {V : (ℝ → ℝ) → ℝ}

/-- A constant multiple of a functional that is continuous along monotone paths. -/
protected theorem const_mul (hV : IsPathContinuous T V) (a : ℝ) :
    IsPathContinuous T fun p => a * V p :=
  fun _ _ hq hp hlim => (hV hq hp hlim).const_mul a

/-- The functional has the same value at monotone paths that are equal almost everywhere. -/
theorem congr_ae (hV : IsPathContinuous T V) {p p' : ℝ → ℝ} (hp : IsMonotonePath T p)
    (hp' : IsMonotonePath T p') (h : p =ᵐ[volume.restrict (Ioo 0 1)] p') : V p = V p' :=
  tendsto_nhds_unique tendsto_const_nhds (hV (q := fun _ => p) (fun _ => hp) hp'
    (h.mono fun u hu => by rw [hu]; exact tendsto_const_nhds))

/-- **Step paths with values less than `1` are enough.** Let `V` be continuous along monotone paths,
and let `S` be the conjugate of any functional. If `V(q) + S(q) < x` for a monotone path `q` with
values in `[0, 1]`, then also `V(p) + S(p) < x` for a step path `p` with values less than `1`. -/
theorem exists_isStepPath_lt_one_add_lt (hV : IsPathContinuous 1 V)
    (L : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ) {q : ℝ → ℝ} (hq : IsMonotonePath 1 q) {x : ℝ}
    (h : (V q : EReal) + stepPathConjugate L q < x) :
    ∃ (k : ℕ) (ζ p : ℕ → ℝ), IsStepPath k ζ p ∧ p k < 1 ∧
      (V (stepPath k ζ p) : EReal) + stepPathConjugate L (stepPath k ζ p) < x := by
  have htop : stepPathConjugate L q ≠ ⊤ := fun ht => by
    rw [ht, EReal.coe_add_top] at h
    exact not_top_lt h
  lift stepPathConjugate L q to ℝ using ⟨htop, stepPathConjugate_ne_bot L q⟩ with s hs
  obtain ⟨ξ, r, -, hr, -, hlr, -⟩ := hq.exists_seq_isStepPath
  obtain ⟨φ, hφ, hlim⟩ := exists_subseq_ae_tendsto_of_tendsto_integral_abs_sub
    (fun n => (hr n).1.isMonotonePath (hr n).2.1) hq hlr
  have hc (n : ℕ) : 1 - 1 / ((n : ℝ) + 2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.2 ((div_lt_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])),
      sub_lt_self 1 (by positivity)⟩
  have hclim : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
    simpa using ((tendsto_atTop_add_const_right _ 2
      tendsto_natCast_atTop_atTop).const_div_atTop (1 : ℝ)).const_sub 1
  have hp (n : ℕ) := (hr (φ n)).1.const_mul (hc n).1.le
  have hp1 (n : ℕ) := (mul_le_of_le_one_right (hc n).1.le (hr (φ n)).2.1).trans_lt (hc n).2
  have hVlim := hV (fun n => (hp n).isMonotonePath (hp1 n).le) hq (hlim.mono fun u hu => by
    simpa only [stepPath_const_mul, one_mul] using hclim.mul hu)
  have h' : V q + s < x := EReal.coe_lt_coe_iff.1 (by rwa [EReal.coe_add])
  obtain ⟨n, hn⟩ := ((hVlim.add_const s).eventually (gt_mem_nhds h')).exists
  refine ⟨_, _, _, hp n, hp1 n, lt_of_le_of_lt ?_ (EReal.coe_lt_coe_iff.2 hn)⟩
  rw [EReal.coe_add, hs]
  refine add_le_add_right (stepPathConjugate_mono L (hp n).monotone_stepPath.intervalIntegrable
    hq.intervalIntegrable fun u hu => ?_) _
  rw [stepPath_const_mul]
  exact (mul_le_of_le_one_left ((hr (φ n)).1.stepPath_nonneg u) (hc n).2.le).trans
    ((hr (φ n)).2.2 u hu)

/-- **The infimum over step paths with values less than `1` is the infimum over monotone paths.**
Let `W` be continuous along monotone paths, and let `V k ζ p` be its value at the step path with
these parameters. The second term is the conjugate of any functional `L`. -/
theorem iInf_isStepPath_lt_one_eq_iInf_isMonotonePath {W : (ℝ → ℝ) → ℝ} (hW : IsPathContinuous 1 W)
    (L : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ) {V : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ}
    (hVW : ∀ k ζ p, IsStepPath k ζ p → p k ≤ 1 → W (stepPath k ζ p) = V k ζ p) :
    (⨅ (k : ℕ) (ζ : ℕ → ℝ) (p : ℕ → ℝ) (_ : IsStepPath k ζ p) (_ : p k < 1),
      (V k ζ p : EReal) + stepPathConjugate L (stepPath k ζ p)) =
    ⨅ (q : ℝ → ℝ) (_ : IsMonotonePath 1 q), (W q : EReal) + stepPathConjugate L q := by
  refine le_antisymm (le_iInf₂ fun q hq => EReal.le_of_forall_lt_iff_le.1 fun x hx => ?_)
    (le_iInf₂ fun k ζ => le_iInf₂ fun p hp => le_iInf fun hp1 => ?_)
  · obtain ⟨k, ζ, p, hp, hp1, h⟩ := hW.exists_isStepPath_lt_one_add_lt L hq hx
    rw [hVW k ζ p hp hp1.le] at h
    exact (iInf₂_le_of_le k ζ (iInf₂_le_of_le p hp (iInf_le _ hp1))).trans h.le
  · rw [← hVW k ζ p hp hp1.le]
    exact iInf₂_le _ (hp.isMonotonePath hp1.le)

/-- **The infimum over step paths with values at most `1` is the infimum over monotone paths,** for
the functionals of `iInf_isStepPath_lt_one_eq_iInf_isMonotonePath`. -/
theorem iInf_isStepPath_eq_iInf_isMonotonePath {W : (ℝ → ℝ) → ℝ} (hW : IsPathContinuous 1 W)
    (L : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ) {V : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ}
    (hVW : ∀ k ζ p, IsStepPath k ζ p → p k ≤ 1 → W (stepPath k ζ p) = V k ζ p) :
    (⨅ (k : ℕ) (ζ : ℕ → ℝ) (p : ℕ → ℝ) (_ : IsStepPath k ζ p) (_ : p k ≤ 1),
      (V k ζ p : EReal) + stepPathConjugate L (stepPath k ζ p)) =
    ⨅ (q : ℝ → ℝ) (_ : IsMonotonePath 1 q), (W q : EReal) + stepPathConjugate L q := by
  refine le_antisymm ?_ (le_iInf₂ fun k ζ => le_iInf₂ fun p hp => le_iInf fun hp1 => ?_)
  · rw [← hW.iInf_isStepPath_lt_one_eq_iInf_isMonotonePath L hVW]
    exact iInf₂_mono fun k ζ => iInf₂_mono fun p hp => iInf_mono' fun hp1 => ⟨hp1.le, le_rfl⟩
  · rw [← hVW k ζ p hp hp1]
    exact iInf₂_le _ (hp.isMonotonePath hp1)

end IsPathContinuous

end SpinGlasses

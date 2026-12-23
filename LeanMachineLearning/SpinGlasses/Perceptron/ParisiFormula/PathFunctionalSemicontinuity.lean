/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropySemicontinuity
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreshPattern

/-!
# Lower semicontinuity of the perceptron functional and existence of a minimizer

The variational value of the Ising perceptron is the infimum of `α V(p) + S(p)` over the monotone
paths `p : (0, 1) → [0, 1]`, where `V` is the pattern recursion and `S` the Ising entropy. Under
convergence almost everywhere, `V` is continuous and `S`, as a supremum of continuous functions, is
lower semicontinuous. The monotone paths are compact, so the infimum is attained.

The overlap laws with the Ghirlanda–Guerra identities form a compact set, and their quantile paths
depend continuously on the law. So the laws whose quantile path is a minimizer form a compact set.

## Main results

* `SpinGlasses.isingEntropy_le_of_ae_tendsto`: the entropy is lower semicontinuous.
* `SpinGlasses.add_isingEntropy_le_of_ae_tendsto`: the functional is lower semicontinuous.
* `SpinGlasses.exists_isMonotonePath_eq_perceptronParisiValue`: a minimizer exists.
* `SpinGlasses.add_isingEntropy_le_of_tendsto_overlapLaw`: lower semicontinuity in the overlap law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Asymptotics

namespace SpinGlasses

variable {f : ℝ → ℝ} {T : ℝ} {q : ℕ → ℝ → ℝ} {p : ℝ → ℝ}

/-- **The entropy is lower semicontinuous** on bounded monotone paths, for the convergence almost
everywhere on `(0, 1)`. -/
theorem isingEntropy_le_of_ae_tendsto (hq : ∀ n, IsMonotonePath T (q n))
    (hlim : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun n => q n u) atTop (𝓝 (p u)))
    {L : ℕ → EReal} {L' : EReal} (hL : Tendsto L atTop (𝓝 L'))
    (h : ∀ᶠ n in atTop, isingEntropy (q n) ≤ L n) : isingEntropy p ≤ L' := by
  refine iSup₂_le fun k ζ => iSup₂_le fun g hg => ?_
  have h1 := tendsto_integral_mul_of_isMonotonePath (T := 1) (ρ := fun _ _ => 1) (ρ' := fun _ => 1)
    (fun _ => ⟨monotoneOn_const, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩)
    (fun _ _ => tendsto_const_nhds) (F := fun n u => stepPath k ζ g u * q n u)
    (G := fun u => stepPath k ζ g u * p u) (C := g k * T)
    (fun n => (measurable_stepPath k ζ g).aestronglyMeasurable.mul
      (hq n).aemeasurable.aestronglyMeasurable)
    (fun n u hu => by
      have h2 := (hq n).mem_Icc u hu
      rw [abs_of_nonneg (mul_nonneg (hg.stepPath_nonneg u) h2.1)]
      exact mul_le_mul (hg.stepPath_le u) h2.2 h2.1
        ((hg.stepPath_nonneg u).trans (hg.stepPath_le u)))
    (hlim.mono fun u hu => hu.const_mul _)
  simp only [mul_one] at h1
  exact le_of_tendsto_of_tendsto ((continuous_coe_real_ereal.tendsto _).comp
    ((h1.div_const 2).const_add _)) hL (h.mono fun n hn => (le_isingEntropy _ hg).trans hn)

/-- Bounded monotone paths that converge almost everywhere converge in the mean. -/
theorem tendsto_integral_abs_sub_of_ae_tendsto (hq : ∀ n, IsMonotonePath T (q n))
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

/-- **The value of the recursion is continuous** for the convergence almost everywhere of monotone
paths, for every measurable function of linear growth. -/
theorem tendsto_monotonePathRecursion_of_ae_tendsto (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) (hq : ∀ n, IsMonotonePath T (q n)) (hp : IsMonotonePath T p)
    (hlim : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun n => q n u) atTop (𝓝 (p u))) :
    Tendsto (fun n => monotonePathRecursion f T (q n)) atTop (𝓝 (monotonePathRecursion f T p)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_abs_monotonePathRecursion_sub_lt hf hO T hε
  filter_upwards [(tendsto_integral_abs_sub_of_ae_tendsto hq hp hlim).eventually_lt_const hδ]
    with n hn
  exact h hp (hq n) hn

/-- **The functional `α V(p) + S(p)` is lower semicontinuous** for the convergence almost everywhere
of monotone paths. -/
theorem add_isingEntropy_le_of_ae_tendsto (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    {α : ℝ} (hq : ∀ n, IsMonotonePath T (q n)) (hp : IsMonotonePath T p)
    (hlim : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun n => q n u) atTop (𝓝 (p u)))
    {c : ℕ → ℝ} {c' : ℝ} (hc : Tendsto c atTop (𝓝 c'))
    (h : ∀ᶠ n in atTop, ((α * monotonePathRecursion f T (q n) : ℝ) : EReal) +
      isingEntropy (q n) ≤ c n) :
    ((α * monotonePathRecursion f T p : ℝ) : EReal) + isingEntropy p ≤ c' := by
  have h1 := isingEntropy_le_of_ae_tendsto hq hlim
    (L := fun n => ((c n - α * monotonePathRecursion f T (q n) : ℝ) : EReal))
    ((continuous_coe_real_ereal.tendsto _).comp (hc.sub
      ((tendsto_monotonePathRecursion_of_ae_tendsto hf hO hq hp hlim).const_mul α)))
    (h.mono fun n hn => by
      rw [EReal.coe_sub]
      exact EReal.le_sub_iff_add_le (by simp) (by simp) |>.2 (by rwa [add_comm]))
  refine (add_le_add_right h1 _).trans_eq ?_
  rw [← EReal.coe_add, add_sub_cancel]

/-- **The variational problem of the Ising perceptron has a minimizer:** for every measurable
function of linear growth and every `α ≥ 0` there is a monotone path `p : (0, 1) → [0, 1]` with
`α V(p) + S(p) = 𝒫(α)`. -/
theorem exists_isMonotonePath_eq_perceptronParisiValue (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) {α : ℝ} (hα : 0 ≤ α) : ∃ p, IsMonotonePath 1 p ∧
      ((α * monotonePathRecursion f 1 p : ℝ) : EReal) + isingEntropy p =
        perceptronParisiValue f α := by
  have hlt (n : ℕ) : ∃ q, IsMonotonePath 1 q ∧
      ((α * monotonePathRecursion f 1 q : ℝ) : EReal) + isingEntropy q <
        ((perceptronParisiValue f α + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
    have h : (⨅ (q : ℝ → ℝ) (_ : IsMonotonePath 1 q),
        ((α * monotonePathRecursion f 1 q : ℝ) : EReal) + isingEntropy q) <
          ((perceptronParisiValue f α + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
      rw [iInf_isMonotonePath_eq hf hO α, ← coe_perceptronParisiValue hf hO hα,
        EReal.coe_lt_coe_iff]
      exact lt_add_of_pos_right _ Nat.one_div_pos_of_nat
    obtain ⟨q, h⟩ := iInf_lt_iff.1 h
    obtain ⟨hq, h⟩ := iInf_lt_iff.1 h
    exact ⟨q, hq, h⟩
  choose q hq hqn using hlt
  obtain ⟨φ, p, hφ, hp, hlim⟩ := exists_subseq_isMonotonePath_tendsto hq
  refine ⟨p, hp, le_antisymm ?_ (perceptronParisiValue_le_add_isingEntropy hf hO hα hp)⟩
  refine add_isingEntropy_le_of_ae_tendsto hf hO (fun n => hq (φ n)) hp
    ((ae_restrict_mem measurableSet_Ioo).mono hlim) (c := fun n => _) ?_
    (.of_forall fun n => (hqn (φ n)).le)
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop |>.const_add
    (perceptronParisiValue f α)

/-- **Lower semicontinuity in the overlap law.** Let the Ghirlanda–Guerra overlap laws `Γ n`
converge to `Γ'`, and let the functional at the quantile path of `Γ n` be at most `c n`, with
`c n → c'`. Then the functional at the quantile path of `Γ'` is at most `c'`. -/
theorem add_isingEntropy_le_of_tendsto_overlapLaw (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) {α : ℝ} {Γ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    {Γ' : ProbabilityMeasure (ℕ → ℕ → ℝ)} (hlim : Tendsto Γ atTop (𝓝 Γ'))
    (hq : ∀ n, IsQuantilePath (Γ n : Measure (ℕ → ℕ → ℝ)) (q n))
    (hp : IsQuantilePath (Γ' : Measure (ℕ → ℕ → ℝ)) p) {c : ℕ → ℝ} {c' : ℝ}
    (hc : Tendsto c atTop (𝓝 c'))
    (h : ∀ᶠ n in atTop, ((α * monotonePathRecursion f 1 (q n) : ℝ) : EReal) +
      isingEntropy (q n) ≤ c n) :
    ((α * monotonePathRecursion f 1 p : ℝ) : EReal) + isingEntropy p ≤ c' :=
  add_isingEntropy_le_of_ae_tendsto hf hO (fun n => (hq n).isMonotonePath) hp.isMonotonePath
    (IsQuantilePath.ae_tendsto hlim hq hp) hc h

end SpinGlasses

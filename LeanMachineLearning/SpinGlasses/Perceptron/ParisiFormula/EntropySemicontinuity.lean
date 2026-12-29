/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathFormula
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldOverlapPath
import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ConditionalMeanTail
import LeanMachineLearning.ForMathlib.Probability.ConditionalMeanIdentification
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePath
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PartitionInvariantVariation

/-!
# Semicontinuity of the conjugate of a functional of step paths

The Ising entropy is the conjugate `S q = sup_h (L h + ½ ∫₀¹ h q)` of the field functional `L`. The
lower bound for the free energy evaluates it along approximating paths `q n`, for which a maximizing
field is known. The limit of the paths `q n` is not known, but it has a known
conditional mean `p`: the integrals of `D(p n) q n` converge to `∫ D(p) p` for every bounded
continuous `D`. This is enough, because the conjugate is nondecreasing in the order of the
tail integrals, and the tails of a monotone path are at least those of its conditional mean. The
results hold for any functional `L`, which may also be a limit of functionals `Ln n`.

* `SpinGlasses.stepPathConjugate_le_of_ae_tendsto`: the conjugate is lower semicontinuous.
* `SpinGlasses.exists_subseq_tendsto_conditionalMean`: a limit point of the paths `q n` with the
  conditional mean `p`.
* `SpinGlasses.tendsto_integral_mul_of_conditionalMean`: limits of `∫ H n q n` if `H n → a(p)`.
* `SpinGlasses.stepPathConjugate_le_of_tendsto_comp`: `S p ≤ lim S (q n)`.
* `SpinGlasses.stepPathConjugate_eq_of_tendsto`: `S p = lim L (h n) + ½ ∫ a(p) p` if the `q n` are
  the paths of the first variation at step paths `h n → a(p)`. The inequality `≥` holds because
  `S p` is a supremum over step paths, and the `h n` are step paths.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Proposition 7.2. The paper writes
  the limit as the value of the continuous extension of the field functional at `a(p)`. The proof
  here does not use this extension.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction

namespace SpinGlasses

variable {T : ℝ}

/-- Integrals of products with converging monotone paths converge, if the other factors are bounded
and converge almost everywhere. -/
theorem tendsto_integral_mul_of_isMonotonePath {ρ : ℕ → ℝ → ℝ} {ρ' : ℝ → ℝ}
    (hρ : ∀ n, IsMonotonePath T (ρ n))
    (hlim : ∀ u ∈ Ioo (0 : ℝ) 1, Tendsto (fun n => ρ n u) atTop (𝓝 (ρ' u)))
    {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {C : ℝ}
    (hF : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Ioo 0 1)))
    (hC : ∀ n, ∀ u ∈ Ioo (0 : ℝ) 1, |F n u| ≤ C)
    (hG : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun n => F n u) atTop (𝓝 (G u))) :
    Tendsto (fun n => ∫ u in (0 : ℝ)..1, F n u * ρ n u) atTop
      (𝓝 (∫ u in (0 : ℝ)..1, G u * ρ' u)) := by
  have hae := ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine tendsto_integral_of_dominated_convergence (fun _ => C * T) (fun n => (hF n).mul
    (hρ n).aemeasurable.aestronglyMeasurable)
      (integrable_const _) (fun n => hae.mono fun u hu => ?_) ?_
  · have h1 := (hρ n).mem_Icc u hu
    rw [norm_mul, Real.norm_of_nonneg h1.1]
    exact mul_le_mul (hC n u hu) h1.2 h1.1 ((abs_nonneg _).trans (hC n u hu))
  · filter_upwards [hae, hG] with u hu hu'
    exact hu'.mul (hlim u hu)

/-- **The conjugate is lower semicontinuous** on bounded monotone paths, for the convergence almost
everywhere on `(0, 1)`. The functional may depend on `n`, if it converges at every step path. -/
theorem stepPathConjugate_le_of_ae_tendsto {L : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ}
    {Ln : ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ}
    (hLn : ∀ {k ζ g}, IsStepPath k ζ g → Tendsto (fun n => Ln n k ζ g) atTop (𝓝 (L k ζ g)))
    {q : ℕ → ℝ → ℝ} {p : ℝ → ℝ} (hq : ∀ n, IsMonotonePath T (q n))
    (hlim : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun n => q n u) atTop (𝓝 (p u)))
    {c : ℕ → EReal} {c' : EReal} (hc : Tendsto c atTop (𝓝 c'))
    (h : ∀ᶠ n in atTop, stepPathConjugate (Ln n) (q n) ≤ c n) : stepPathConjugate L p ≤ c' := by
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
    ((hLn hg).add (h1.div_const 2))) hc (h.mono fun n hn => (le_stepPathConjugate _ _ hg).trans hn)

/-- **A limit point of the paths has the given conditional mean.** Let `q n` be monotone paths, let
`p' n → p` almost everywhere on `(0, 1)`, and let `∫ D(p' n) q n → ∫ D(p) p` for every bounded
continuous function `D`. A subsequence of `q n` converges to a monotone path `ρ` with
`∫ D(p) ρ = ∫ D(p) p` for all these `D`: the path `p` is the conditional mean of `ρ` given `p`. -/
theorem exists_subseq_tendsto_conditionalMean {q p' : ℕ → ℝ → ℝ} {p : ℝ → ℝ}
    (hq : ∀ n, IsMonotonePath T (q n))
    (hpm : ∀ n, AEMeasurable (p' n) (volume.restrict (Ioo 0 1)))
    (hlim : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun n => p' n u) atTop (𝓝 (p u)))
    (h : ∀ D : ℝ →ᵇ ℝ, Tendsto (fun n => ∫ u in (0 : ℝ)..1, D (p' n u) * q n u) atTop
      (𝓝 (∫ u in (0 : ℝ)..1, D (p u) * p u))) :
    ∃ (φ : ℕ → ℕ) (ρ : ℝ → ℝ), StrictMono φ ∧ IsMonotonePath T ρ ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, Tendsto (fun n => q (φ n) u) atTop (𝓝 (ρ u))) ∧
      ∀ D : ℝ →ᵇ ℝ, ∫ u in (0 : ℝ)..1, D (p u) * ρ u = ∫ u in (0 : ℝ)..1, D (p u) * p u := by
  obtain ⟨φ, ρ, hφ, hρ, hφlim⟩ := exists_subseq_isMonotonePath_tendsto hq
  refine ⟨φ, ρ, hφ, hρ, hφlim, fun D => tendsto_nhds_unique
    (tendsto_integral_mul_of_isMonotonePath (fun n => hq (φ n)) hφlim (C := ‖D‖)
      (fun n => (D.continuous.measurable.comp_aemeasurable (hpm (φ n))).aestronglyMeasurable)
      (fun n u _ => D.norm_coe_le_norm _) (hlim.mono fun u hu =>
        (D.continuous.tendsto _).comp (hu.comp hφ.tendsto_atTop))) ((h D).comp hφ.tendsto_atTop)⟩

/-- **Products of the paths with functions of their conditional mean.** In the situation of
`exists_subseq_tendsto_conditionalMean` let `H n` be uniformly bounded with `H n → a(p)` almost
everywhere, for a measurable function `a`. Then `∫ H n q n → ∫ a(p) p`. The function `a` need not
be continuous. -/
theorem tendsto_integral_mul_of_conditionalMean {T' : ℝ} {q p' : ℕ → ℝ → ℝ} {p : ℝ → ℝ}
    (hq : ∀ n, IsMonotonePath T (q n)) (hp : IsMonotonePath T' p)
    (hpm : ∀ n, AEMeasurable (p' n) (volume.restrict (Ioo 0 1)))
    (hlim : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun n => p' n u) atTop (𝓝 (p u)))
    (h : ∀ D : ℝ →ᵇ ℝ, Tendsto (fun n => ∫ u in (0 : ℝ)..1, D (p' n u) * q n u) atTop
      (𝓝 (∫ u in (0 : ℝ)..1, D (p u) * p u)))
    {H : ℕ → ℝ → ℝ} {a : ℝ → ℝ} {C : ℝ} (ha : Measurable a)
    (hHm : ∀ n, AEStronglyMeasurable (H n) (volume.restrict (Ioo 0 1)))
    (hC : ∀ n, ∀ u ∈ Ioo (0 : ℝ) 1, |H n u| ≤ C)
    (hH : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun n => H n u) atTop (𝓝 (a (p u)))) :
    Tendsto (fun n => ∫ u in (0 : ℝ)..1, H n u * q n u) atTop
      (𝓝 (∫ u in (0 : ℝ)..1, a (p u) * p u)) := by
  have hae := ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 (1 / 2) (by norm_num))
  -- the function `a`, cut at the levels `-C` and `C`
  let b : ℝ → ℝ := fun x => max (-C) (min C (a x))
  have hb : Measurable b := by fun_prop
  have hbC (x) : |b x| ≤ C := abs_max_neg_min_left_le hC0 (a x)
  have hab : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), a (p u) = b (p u) := by
    filter_upwards [hae, hH] with u hu hu'
    exact (TauCeti.max_neg_min_eq_self_of_abs_le (le_of_tendsto' hu'.abs fun n => hC n u hu)).symm
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, ρ, hφ, hρ, hφlim, hid⟩ := exists_subseq_tendsto_conditionalMean
    (fun n => hq (ns n)) (fun n => hpm (ns n)) (hlim.mono fun u hu => hu.comp hns)
    fun D => (h D).comp hns
  refine ⟨φ, ?_⟩
  have h1 := tendsto_integral_mul_of_isMonotonePath (fun n => hq (ns (φ n))) hφlim
    (fun n => hHm (ns (φ n))) (fun n => hC (ns (φ n)))
    (hH.mono fun u hu => hu.comp (hns.comp hφ.tendsto_atTop))
  convert h1 using 2
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hid ⊢
  have e (r : ℝ → ℝ) : ∫ u in Ioo (0 : ℝ) 1, a (p u) * r u = ∫ u in Ioo (0 : ℝ) 1, b (p u) * r u :=
    integral_congr_ae (hab.mono fun u hu => by simp only [hu])
  rw [e, e]
  exact (ProbabilityTheory.integral_comp_mul_eq_of_forall_boundedContinuousFunction
    hp.aemeasurable hρ.integrableOn_Ioo hp.integrableOn_Ioo
    hid hb hbC).symm

/-- **The conjugate at a conditional mean is at most the limit of the conjugates.** Let `S` be
the conjugate of `L`, and `S n` the conjugate of `Ln n`, where `Ln n → L` at every step path. Let
`q n` be monotone paths, let `p' n` converge to a monotone path `p` almost everywhere on `(0, 1)`,
and let `∫ D(p' n) q n → ∫ D(p) p` for every bounded continuous function `D`. If `S n (q n)`
converges to `c`, then `S p ≤ c`.

A subsequence of `q n` converges to a monotone path `ρ`. The hypothesis says that `p` is the
conditional mean of `ρ` given `p`. So the tail integrals of `p` are at most those of `ρ`, and
`S p ≤ S ρ`. The inequality `S ρ ≤ c` is the lower semicontinuity of a supremum. -/
theorem stepPathConjugate_le_of_tendsto_comp {L : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ}
    {Ln : ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ}
    (hLn : ∀ {k ζ g}, IsStepPath k ζ g → Tendsto (fun n => Ln n k ζ g) atTop (𝓝 (L k ζ g)))
    {T' : ℝ} {q p' : ℕ → ℝ → ℝ} {p : ℝ → ℝ}
    (hq : ∀ n, IsMonotonePath T (q n)) (hp : IsMonotonePath T' p)
    (hpm : ∀ n, AEMeasurable (p' n) (volume.restrict (Ioo 0 1)))
    (hlim : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun n => p' n u) atTop (𝓝 (p u)))
    (h : ∀ D : ℝ →ᵇ ℝ, Tendsto (fun n => ∫ u in (0 : ℝ)..1, D (p' n u) * q n u) atTop
      (𝓝 (∫ u in (0 : ℝ)..1, D (p u) * p u)))
    {c : EReal} (hc : Tendsto (fun n => stepPathConjugate (Ln n) (q n)) atTop (𝓝 c)) :
    stepPathConjugate L p ≤ c := by
  obtain ⟨φ, ρ, hφ, hρ, hφlim, hid⟩ := exists_subseq_tendsto_conditionalMean hq hpm hlim h
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hid
  have htail : stepPathConjugate L p ≤ stepPathConjugate L ρ := by
    refine stepPathConjugate_le_of_forall_integral_le L hp.intervalIntegrable
      hρ.intervalIntegrable fun s hs => ?_
    simp only [intervalIntegral.integral_of_le hs.2, integral_Ioc_eq_integral_Ioo]
    rcases hs.1.eq_or_lt with rfl | hs0
    · have h1 := hid 1
      simp only [FunLike.coe_one, Pi.one_apply, one_mul] at h1
      exact h1.ge
    rcases hs.2.eq_or_lt with rfl | hs1
    · simp
    have := setIntegral_inter_Ioi_le_of_forall_integral_comp_mul_eq (μ := volume) measurableSet_Ioo
      (fun _ => measurableSet_Ioi) hp.monotoneOn hρ.monotoneOn hp.integrableOn_Ioo
      hρ.integrableOn_Ioo hid (s := s) ⟨hs0, hs1⟩
    rwa [Ioo_inter_Ioi, max_eq_right hs0.le] at this
  exact htail.trans (stepPathConjugate_le_of_ae_tendsto
    (fun hg => (hLn hg).comp hφ.tendsto_atTop) (fun n => hq (φ n))
    ((ae_restrict_mem measurableSet_Ioo).mono hφlim) (hc.comp hφ.tendsto_atTop)
    (.of_forall fun _ => le_rfl))

/-- **The conjugate at a limiting spin overlap** (OpenAI, Proposition 7.2, for the field
functional). Let `Ln n` be functionals of step paths with ordered first variations `ρ n`, and let
`Ln n → L` at every step path. Let `h n` be step paths with the variation paths `q n`, and let
`p' n → p` almost everywhere with `∫ D(p' n) q n → ∫ D(p) p` for every bounded continuous `D`. If
`h n → a(p)` almost everywhere, boundedly, for a measurable function `a`, and if both `Ln n (h n)`
and `L (h n)` converge to `c`, then the conjugate of `L` at `p` is `c + ½ ∫ a(p) p`. In particular
it is finite. -/
theorem stepPathConjugate_eq_of_tendsto {L : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ}
    {Ln : ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ} {ρ : ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ}
    (H : ∀ n, IsStepPathVariation (Ln n) (ρ n))
    (hLn : ∀ {k ζ g}, IsStepPath k ζ g → Tendsto (fun n => Ln n k ζ g) atTop (𝓝 (L k ζ g)))
    {T' C c : ℝ} {k : ℕ → ℕ} {ζ h : ℕ → ℕ → ℝ} {p' : ℕ → ℝ → ℝ} {p a : ℝ → ℝ}
    (hh : ∀ n, IsStepPath (k n) (ζ n) (h n)) (hC : ∀ n, h n (k n) ≤ C)
    (hT : ∀ n i, ρ n (k n) (ζ n) (h n) i ≤ T) (hp : IsMonotonePath T' p)
    (hpm : ∀ n, AEMeasurable (p' n) (volume.restrict (Ioo 0 1)))
    (hlim : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun n => p' n u) atTop (𝓝 (p u)))
    (hD : ∀ D : ℝ →ᵇ ℝ, Tendsto (fun n => ∫ u in (0 : ℝ)..1,
      D (p' n u) * stepPathVariation (ρ n) (k n) (ζ n) (h n) u) atTop
        (𝓝 (∫ u in (0 : ℝ)..1, D (p u) * p u))) (ha : Measurable a)
    (hH : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
      Tendsto (fun n => stepPath (k n) (ζ n) (h n) u) atTop (𝓝 (a (p u))))
    (hc : Tendsto (fun n => Ln n (k n) (ζ n) (h n)) atTop (𝓝 c))
    (hc' : Tendsto (fun n => L (k n) (ζ n) (h n)) atTop (𝓝 c)) :
    stepPathConjugate L p = ((c + (∫ u in (0 : ℝ)..1, a (p u) * p u) / 2 : ℝ) : EReal) := by
  have hq (n : ℕ) : IsMonotonePath T (stepPathVariation (ρ n) (k n) (ζ n) (h n)) := by
    have hs := (H n).isStepPath (hh n)
    refine ⟨hs.monotone_stepPath.monotoneOn _, fun u _ => ⟨hs.stepPath_nonneg u,
      (hs.stepPath_le u).trans ?_⟩⟩
    split_ifs
    exacts [((H n).coeff_nonneg (hh n) 0).trans (hT n 0), hT n _]
  have hm (n : ℕ) : AEStronglyMeasurable (stepPath (k n) (ζ n) (h n)) (volume.restrict (Ioo 0 1)) :=
    (measurable_stepPath _ _ _).aestronglyMeasurable
  have hb (n : ℕ) (u : ℝ) (_ : u ∈ Ioo (0 : ℝ) 1) : |stepPath (k n) (ζ n) (h n) u| ≤ C := by
    rw [abs_of_nonneg ((hh n).stepPath_nonneg u)]
    exact ((hh n).stepPath_le u).trans (hC n)
  refine le_antisymm (stepPathConjugate_le_of_tendsto_comp hLn hq hp hpm hlim hD ?_) ?_
  · simp only [(H _).stepPathConjugate_eq (hh _)]
    exact (continuous_coe_real_ereal.tendsto _).comp (hc.add
      ((tendsto_integral_mul_of_conditionalMean hq hp hpm hlim hD ha hm hb hH).div_const 2))
  · -- the paths `h n` are allowed in the supremum
    exact le_of_tendsto' ((continuous_coe_real_ereal.tendsto _).comp (hc'.add
      ((tendsto_integral_mul_of_isMonotonePath (fun _ => hp) (fun _ _ => tendsto_const_nhds) hm hb
        hH).div_const 2))) fun n => le_stepPathConjugate L p (hh n)

end SpinGlasses

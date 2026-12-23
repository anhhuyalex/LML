/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathFormula
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldOverlapPath
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ConditionalMeanTail
import LeanMachineLearning.ForMathlib.Probability.ConditionalMeanIdentification

/-!
# Semicontinuity of the Ising entropy

The lower bound for the free energy evaluates the entropy along approximating paths `q n`, for which
a maximizing field is known. The limit of the paths `q n` is not known, but it has a known
conditional mean `p`: the integrals of `D(p n) q n` converge to `∫ D(p) p` for every bounded
continuous `D`. This is enough, because the entropy is nondecreasing in the order of the tail
integrals, and the tails of a monotone path are at least those of its conditional mean.

* `SpinGlasses.isingEntropy_le_of_ae_tendsto`: the entropy is lower semicontinuous.
* `SpinGlasses.exists_subseq_tendsto_conditionalMean`: a limit point of the paths `q n` with the
  conditional mean `p`.
* `SpinGlasses.tendsto_integral_mul_of_conditionalMean`: limits of `∫ H n q n` if `H n → a(p)`.
* `SpinGlasses.isingEntropy_le_of_tendsto_comp`: `S(p) ≤ lim S(q n)`.
* `SpinGlasses.isingEntropy_eq_of_tendsto_isingFieldFunctional`: `S(p) = lim ℓ(h n) + ½ ∫ a(p) p` if
  the `q n` are the overlap paths of fields `h n → a(p)`. The inequality `≥` holds because `S(p)` is
  a supremum over step fields, and the `h n` are step fields.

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

/-- **The entropy is lower semicontinuous** on bounded monotone paths, for the convergence almost
everywhere on `(0, 1)`. -/
theorem isingEntropy_le_of_ae_tendsto {q : ℕ → ℝ → ℝ} {p : ℝ → ℝ}
    (hq : ∀ n, IsMonotonePath T (q n))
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
  have hbC (x) : |b x| ≤ C := abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hab : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), a (p u) = b (p u) := by
    filter_upwards [hae, hH] with u hu hu'
    have := abs_le.1 (le_of_tendsto' hu'.abs fun n => hC n u hu)
    simp only [b]
    rw [min_eq_right this.2, max_eq_right this.1]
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

/-- **The entropy of a conditional mean is at most the limit of the entropies.** Let `q n` be
monotone paths, let `p' n` converge to a monotone path `p` almost everywhere on `(0, 1)`, and let
`∫ D(p' n) q n → ∫ D(p) p` for every bounded continuous function `D`. If `S(q n)` converges to `L`,
then `S(p) ≤ L`.

A subsequence of `q n` converges to a monotone path `ρ`. The hypothesis says that `p` is the
conditional mean of `ρ` given `p`. So the tail integrals of `p` are at most those of `ρ`, and
`S(p) ≤ S(ρ)`. The inequality `S(ρ) ≤ L` is the lower semicontinuity of a supremum. -/
theorem isingEntropy_le_of_tendsto_comp {T' : ℝ} {q p' : ℕ → ℝ → ℝ} {p : ℝ → ℝ}
    (hq : ∀ n, IsMonotonePath T (q n)) (hp : IsMonotonePath T' p)
    (hpm : ∀ n, AEMeasurable (p' n) (volume.restrict (Ioo 0 1)))
    (hlim : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun n => p' n u) atTop (𝓝 (p u)))
    (h : ∀ D : ℝ →ᵇ ℝ, Tendsto (fun n => ∫ u in (0 : ℝ)..1, D (p' n u) * q n u) atTop
      (𝓝 (∫ u in (0 : ℝ)..1, D (p u) * p u)))
    {L : EReal} (hL : Tendsto (fun n => isingEntropy (q n)) atTop (𝓝 L)) :
    isingEntropy p ≤ L := by
  obtain ⟨φ, ρ, hφ, hρ, hφlim, hid⟩ := exists_subseq_tendsto_conditionalMean hq hpm hlim h
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hid
  have htail : isingEntropy p ≤ isingEntropy ρ := by
    refine isingEntropy_le_of_forall_integral_le hp.intervalIntegrable hρ.intervalIntegrable
      fun s hs => ?_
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
  exact htail.trans (isingEntropy_le_of_ae_tendsto (fun n => hq (φ n))
    ((ae_restrict_mem measurableSet_Ioo).mono hφlim) (hL.comp hφ.tendsto_atTop)
    (.of_forall fun _ => le_rfl))

/-- **The entropy of a limiting spin overlap** (OpenAI, Proposition 7.2). Let
`h n` be step paths, the fields, with the overlap paths `ρ n`, and let `p' n → p` almost everywhere
with `∫ D(p' n) ρ n → ∫ D(p) p` for every bounded continuous `D`. If `h n → a(p)` almost everywhere,
boundedly, for a measurable function `a`, and if the values `ℓ(h n)` of the field functional
converge to `L`, then `S(p) = L + ½ ∫ a(p) p`. In particular the entropy is finite. -/
theorem isingEntropy_eq_of_tendsto_isingFieldFunctional {T' C L : ℝ} {k : ℕ → ℕ} {ζ h : ℕ → ℕ → ℝ}
    {p' : ℕ → ℝ → ℝ} {p a : ℝ → ℝ} (hh : ∀ n, IsStepPath (k n) (ζ n) (h n))
    (hC : ∀ n, h n (k n) ≤ C) (hp : IsMonotonePath T' p)
    (hpm : ∀ n, AEMeasurable (p' n) (volume.restrict (Ioo 0 1)))
    (hlim : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun n => p' n u) atTop (𝓝 (p u)))
    (hD : ∀ D : ℝ →ᵇ ℝ, Tendsto (fun n => ∫ u in (0 : ℝ)..1,
      D (p' n u) * fieldOverlapPath (k n) (ζ n) (h n) u) atTop
        (𝓝 (∫ u in (0 : ℝ)..1, D (p u) * p u))) (ha : Measurable a)
    (hH : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
      Tendsto (fun n => stepPath (k n) (ζ n) (h n) u) atTop (𝓝 (a (p u))))
    (hL : Tendsto (fun n => isingFieldFunctional (k n) (ζ n) (h n)) atTop (𝓝 L)) :
    isingEntropy p = ((L + (∫ u in (0 : ℝ)..1, a (p u) * p u) / 2 : ℝ) : EReal) := by
  have hq (n : ℕ) : IsMonotonePath 1 (fieldOverlapPath (k n) (ζ n) (h n)) :=
    ⟨(isStepPath_fieldOverlapPath (hh n)).monotone_stepPath.monotoneOn _, fun u _ =>
      ⟨(isStepPath_fieldOverlapPath (hh n)).stepPath_nonneg u, fieldOverlapPath_le_one (hh n) u⟩⟩
  have hm (n : ℕ) : AEStronglyMeasurable (stepPath (k n) (ζ n) (h n)) (volume.restrict (Ioo 0 1)) :=
    (measurable_stepPath _ _ _).aestronglyMeasurable
  have hb (n : ℕ) (u : ℝ) (_ : u ∈ Ioo (0 : ℝ) 1) : |stepPath (k n) (ζ n) (h n) u| ≤ C := by
    rw [abs_of_nonneg ((hh n).stepPath_nonneg u)]
    exact ((hh n).stepPath_le u).trans (hC n)
  refine le_antisymm (isingEntropy_le_of_tendsto_comp hq hp hpm hlim hD ?_) ?_
  · simp only [isingEntropy_fieldOverlapPath (hh _)]
    exact (continuous_coe_real_ereal.tendsto _).comp (hL.add
      ((tendsto_integral_mul_of_conditionalMean hq hp hpm hlim hD ha hm hb hH).div_const 2))
  · -- the fields `h n` are allowed in the supremum
    exact le_of_tendsto' ((continuous_coe_real_ereal.tendsto _).comp (hL.add
      ((tendsto_integral_mul_of_isMonotonePath (fun _ => hp) (fun _ _ => tendsto_const_nhds) hm hb
        hH).div_const 2))) fun n => le_isingEntropy p (hh n)

end SpinGlasses

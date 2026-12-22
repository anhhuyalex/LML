/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathFormula
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ConditionalMeanTail

/-!
# Semicontinuity of the Ising entropy

The lower bound for the free energy evaluates the entropy along approximating paths `q n`, for which
a maximizing field is known. The limit of the paths `q n` is not known, but it has a known
conditional mean `p`: the integrals of `D(p n) q n` converge to `∫ D(p) p` for every bounded
continuous `D`. This is enough, because the entropy is nondecreasing in the order of the tail
integrals, and the tails of a monotone path are at least those of its conditional mean.

* `SpinGlasses.isingEntropy_le_of_tendsto_comp`: `S(p) ≤ lim S(q n)`.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Proposition 7.2. The paper proves
  the equality of `S(p)` and the limit. The lower bound of the free energy only needs `S(p) ≤ lim`,
  and the proof here avoids the continuous extension of the field functional.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction

namespace SpinGlasses

variable {T : ℝ}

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
  obtain ⟨φ, ρ, hφ, hρ, hφlim⟩ := exists_subseq_isMonotonePath_tendsto hq
  have hm (n : ℕ) : AEStronglyMeasurable (q n) (volume.restrict (Ioo 0 1)) :=
    (aemeasurable_restrict_of_monotoneOn measurableSet_Ioo (hq n).monotoneOn).aestronglyMeasurable
  have hae := ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h
  have hD (F : ℕ → ℝ → ℝ) (G : ℝ → ℝ) (C : ℝ)
      (hF : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Ioo 0 1))) (hC : ∀ n u, |F n u| ≤ C)
      (hG : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun n => F n u) atTop (𝓝 (G u))) :
      Tendsto (fun n => ∫ u in Ioo (0 : ℝ) 1, F n u * q (φ n) u) atTop
        (𝓝 (∫ u in Ioo (0 : ℝ) 1, G u * ρ u)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C * T) (fun n => (hF n).mul (hm _))
      (integrable_const _) (fun n => hae.mono fun u hu => ?_) ?_
    · have h1 := (hq (φ n)).mem_Icc u hu
      rw [norm_mul, Real.norm_of_nonneg h1.1]
      exact mul_le_mul (hC n u) h1.2 h1.1 ((abs_nonneg _).trans (hC n u))
    · filter_upwards [hae, hG] with u hu hu'
      exact hu'.mul (hφlim u hu)
  -- the limit `ρ` has the conditional mean `p`, so its tails are at least those of `p`
  have hid (D : ℝ →ᵇ ℝ) : ∫ u in Ioo (0 : ℝ) 1, D (p u) * ρ u =
      ∫ u in Ioo (0 : ℝ) 1, D (p u) * p u :=
    tendsto_nhds_unique (hD (fun n u => D (p' (φ n) u)) (fun u => D (p u)) ‖D‖
      (fun n => (D.continuous.measurable.comp_aemeasurable (hpm _)).aestronglyMeasurable)
      (fun n u => D.norm_coe_le_norm _) (hlim.mono fun u hu =>
        (D.continuous.tendsto _).comp (hu.comp hφ.tendsto_atTop))) ((h D).comp hφ.tendsto_atTop)
  have hint {T : ℝ} {q : ℝ → ℝ} (hq : IsMonotonePath T q) : IntegrableOn q (Ioo 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hq.intervalIntegrable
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
      (fun _ => measurableSet_Ioi) hp.monotoneOn hρ.monotoneOn (hint hp) (hint hρ) hid
      (s := s) ⟨hs0, hs1⟩
    rwa [Ioo_inter_Ioi, max_eq_right hs0.le] at this
  refine htail.trans (iSup₂_le fun k ζ => iSup₂_le fun g hg => ?_)
  have h1 := hD (fun _ => stepPath k ζ g) (stepPath k ζ g) (g k)
    (fun _ => (measurable_stepPath k ζ g).aestronglyMeasurable)
    (fun _ u => by rw [abs_of_nonneg (hg.stepPath_nonneg u)]; exact hg.stepPath_le u)
    (ae_of_all _ fun _ => tendsto_const_nhds)
  simp only [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (zero_le_one (α := ℝ))] at h1
  exact le_of_tendsto_of_tendsto' ((continuous_coe_real_ereal.tendsto _).comp
    ((h1.div_const 2).const_add _)) (hL.comp hφ.tendsto_atTop) fun n => le_isingEntropy _ hg

end SpinGlasses

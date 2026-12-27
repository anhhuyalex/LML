/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.LogLikelihoodRatio
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi

/-!
# The Gibbs variational principle

Let `μ` be a σ-finite reference measure and `f` an energy (for a Hamiltonian `H` at inverse
temperature `β`, `f = -β H`) with `∫ exp f dμ` finite. For a probability measure `Q ≪ μ` the
*Gibbs functional* is `∫ f dQ - ∫ llr Q μ dQ`, the mean energy term plus the entropy of `Q`
relative to `μ`.

* `InformationTheory.log_integral_exp_eq_integral_sub_integral_llr_add_klDiv`: the log partition
  function is the Gibbs functional plus `klDiv Q (μ.tilted f)`;
* `InformationTheory.integral_sub_integral_llr_le_log_integral_exp`: hence the functional is at
  most `log ∫ exp f dμ`, with equality iff `Q = μ.tilted f`
  (`InformationTheory.integral_sub_integral_llr_eq_log_integral_exp_iff`);
* `InformationTheory.isLUB_integral_sub_integral_llr`: the log partition function is the supremum
  of the functional, also when the Gibbs measure itself has infinite mean energy;
  `InformationTheory.isGreatest_integral_sub_integral_llr` says when it is attained;
* `InformationTheory.integral_sub_sum_integral_llr_le_log_integral_exp`: the *mean field* bound,
  for product references and product trial laws;
* `InformationTheory.integral_add_sum_negMulLog_le_log_sum_exp` and
  `InformationTheory.integral_add_sum_sum_negMulLog_le_log_sum_exp`: the finite forms, with no
  integrability hypotheses;
* `InformationTheory.eq_tilted_of_forall_meanField_update_le`: the *mean field equations*: a law
  which maximizes the mean field functional in one coordinate has there the Gibbs marginal of the
  conditional mean energy.

Gibbs' inequality itself (`0 ≤ klDiv`, with equality iff the measures agree) is
`InformationTheory.klDiv_eq_zero_iff` in Mathlib.
-/

@[expose] public section

open MeasureTheory Real Set Filter
open scoped ENNReal Topology

namespace InformationTheory

section General

variable {α : Type*} [MeasurableSpace α] {μ Q : Measure α} [SigmaFinite μ] {f : α → ℝ}

/-- **The log partition function splits into the Gibbs functional and a divergence.** For a
probability measure `Q ≪ μ`,
`log ∫ exp f dμ = (∫ f dQ - ∫ llr Q μ dQ) + klDiv Q (μ.tilted f)`. -/
theorem log_integral_exp_eq_integral_sub_integral_llr_add_klDiv [IsProbabilityMeasure Q]
    (hQμ : Q ≪ μ) (hfQ : Integrable f Q) (h_int : Integrable (llr Q μ) Q)
    (hfμ : Integrable (fun x => exp (f x)) μ) :
    log (∫ x, exp (f x) ∂μ) =
      ∫ x, f x ∂Q - ∫ x, llr Q μ x ∂Q + (klDiv Q (μ.tilted f)).toReal := by
  have : NeZero μ := ⟨fun h => IsProbabilityMeasure.ne_zero Q
    (Measure.absolutelyContinuous_zero_iff.1 (h ▸ hQμ))⟩
  have := isProbabilityMeasure_tilted hfμ
  rw [toReal_klDiv_of_measure_eq (hQμ.trans (absolutelyContinuous_tilted hfμ)) (by simp),
    integral_llr_tilted_right hQμ hfQ hfμ h_int]
  ring

/-- **Gibbs variational inequality**: the Gibbs functional of any probability measure `Q ≪ μ` is
at most the log partition function. This is the reference form; the case `Q = μ` is Jensen's
`MeasureTheory.integral_le_log_integral_exp`, and the case `Q = μ.tilted e`, `f = e + a` is
`MeasureTheory.integral_tilted_le_log_integral_exp_add_sub_log_integral_exp` (both proved
directly from Jensen, under fewer hypotheses). -/
theorem integral_sub_integral_llr_le_log_integral_exp [IsProbabilityMeasure Q] (hQμ : Q ≪ μ)
    (hfQ : Integrable f Q) (h_int : Integrable (llr Q μ) Q)
    (hfμ : Integrable (fun x => exp (f x)) μ) :
    ∫ x, f x ∂Q - ∫ x, llr Q μ x ∂Q ≤ log (∫ x, exp (f x) ∂μ) := by
  rw [log_integral_exp_eq_integral_sub_integral_llr_add_klDiv hQμ hfQ h_int hfμ]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

/-- The Gibbs measure `μ.tilted f` is the only probability measure whose Gibbs functional equals
the log partition function. -/
theorem integral_sub_integral_llr_eq_log_integral_exp_iff [IsProbabilityMeasure Q] (hQμ : Q ≪ μ)
    (hfQ : Integrable f Q) (h_int : Integrable (llr Q μ) Q)
    (hfμ : Integrable (fun x => exp (f x)) μ) :
    ∫ x, f x ∂Q - ∫ x, llr Q μ x ∂Q = log (∫ x, exp (f x) ∂μ) ↔ Q = μ.tilted f := by
  have htop : klDiv Q (μ.tilted f) ≠ ∞ :=
    klDiv_ne_top (hQμ.trans (absolutelyContinuous_tilted hfμ))
      (integrable_llr_tilted_right hQμ hfQ h_int hfμ)
  rw [log_integral_exp_eq_integral_sub_integral_llr_add_klDiv hQμ hfQ h_int hfμ, left_eq_add,
    ENNReal.toReal_eq_zero_iff, or_iff_left htop, klDiv_eq_zero_iff]

/-- The log-likelihood ratio of the Gibbs measure is the energy minus the log partition
function. -/
theorem llr_tilted_self (hfμ : Integrable (fun x => exp (f x)) μ) :
    llr (μ.tilted f) μ =ᵐ[μ.tilted f] fun x => f x - log (∫ y, exp (f y) ∂μ) :=
  (tilted_absolutelyContinuous μ f).ae_le (log_rnDeriv_tilted_left_self hfμ)

/-- The Gibbs measure has an integrable log-likelihood ratio as soon as its mean energy is
finite. -/
theorem integrable_llr_tilted_self (hfμ : Integrable (fun x => exp (f x)) μ)
    (hf : Integrable f (μ.tilted f)) : Integrable (llr (μ.tilted f) μ) (μ.tilted f) :=
  (hf.sub (integrable_const _)).congr (llr_tilted_self hfμ).symm

/-- **The Gibbs measure attains the log partition function**, provided its mean energy is
finite. -/
theorem integral_tilted_sub_integral_llr_tilted [NeZero μ]
    (hfμ : Integrable (fun x => exp (f x)) μ) (hf : Integrable f (μ.tilted f)) :
    ∫ x, f x ∂(μ.tilted f) - ∫ x, llr (μ.tilted f) μ x ∂(μ.tilted f) =
      log (∫ x, exp (f x) ∂μ) := by
  have := isProbabilityMeasure_tilted hfμ
  rw [integral_congr_ae (llr_tilted_self hfμ), integral_sub hf (integrable_const _)]
  simp

/-- **The variational formula**: the log partition function is the supremum of the Gibbs
functional over all probability measures `Q ≪ μ` for which it is defined. No integrability of
`f` under the Gibbs measure is needed: the supremum is approached along the Gibbs measures of
the sets `{|f| ≤ n}`. -/
theorem isLUB_integral_sub_integral_llr [NeZero μ] (hfμ : Integrable (fun x => exp (f x)) μ) :
    IsLUB {v | ∃ Q : Measure α, IsProbabilityMeasure Q ∧ Q ≪ μ ∧ Integrable f Q ∧
        Integrable (llr Q μ) Q ∧ ∫ x, f x ∂Q - ∫ x, llr Q μ x ∂Q = v}
      (log (∫ x, exp (f x) ∂μ)) := by
  refine ⟨?_, fun u hu => ?_⟩
  · rintro v ⟨Q, hQ, hQμ, hfQ, h_int, rfl⟩
    exact integral_sub_integral_llr_le_log_integral_exp hQμ hfQ h_int hfμ
  have hf : AEMeasurable f μ := aemeasurable_of_aemeasurable_exp hfμ.aemeasurable
  set s : ℕ → Set α := fun n => {x | |hf.mk f x| ≤ n}
  have hs (n) : MeasurableSet (s n) :=
    measurableSet_le hf.measurable_mk.norm measurable_const
  have hmono : Monotone s := fun m n hmn x (hx : |hf.mk f x| ≤ m) =>
    show |hf.mk f x| ≤ n from hx.trans (Nat.cast_le.2 hmn)
  have hunion : ⋃ n, s n = univ := iUnion_eq_univ_iff.2 fun x => exists_nat_ge |hf.mk f x|
  have hlim : Tendsto (fun n => ∫ x in s n, exp (f x) ∂μ) atTop (𝓝 (∫ x, exp (f x) ∂μ)) := by
    have := tendsto_setIntegral_of_monotone hs hmono (f := fun x => exp (f x)) (μ := μ)
      hfμ.integrableOn
    rwa [hunion, setIntegral_univ] at this
  have hZ : 0 < ∫ x, exp (f x) ∂μ := integral_exp_pos hfμ
  refine le_of_tendsto (hlim.log hZ.ne') ?_
  filter_upwards [hlim.eventually_const_lt hZ] with n hn
  have : NeZero (μ.restrict (s n)) := ⟨fun h => by simp [h] at hn⟩
  have hfn : Integrable (fun x => exp (f x)) (μ.restrict (s n)) := hfμ.restrict
  set Q := (μ.restrict (s n)).tilted f
  have hQ : IsProbabilityMeasure Q := isProbabilityMeasure_tilted hfn
  have hQn : Q ≪ μ.restrict (s n) := tilted_absolutelyContinuous _ _
  have hQμ : Q ≪ μ := hQn.trans Measure.absolutelyContinuous_restrict
  have hfQ : Integrable f Q := by
    refine Integrable.of_bound (hf.mono_ac hQμ).aestronglyMeasurable n (hQn.ae_le ?_)
    filter_upwards [ae_restrict_mem (hs n), ae_restrict_of_ae hf.ae_eq_mk] with x hx hx'
    rwa [norm_eq_abs, hx']
  have hllr : llr Q (μ.restrict (s n)) =ᵐ[Q] llr Q μ := llr_restrict_right (hs n) hQn
  refine hu ⟨Q, hQ, hQμ, hfQ, (integrable_llr_tilted_self hfn hfQ).congr hllr, ?_⟩
  rw [← integral_congr_ae hllr]
  exact integral_tilted_sub_integral_llr_tilted hfn hfQ

/-- The supremum in the variational formula is attained, at the Gibbs measure, when the mean
energy of the Gibbs measure is finite. -/
theorem isGreatest_integral_sub_integral_llr [NeZero μ]
    (hfμ : Integrable (fun x => exp (f x)) μ) (hf : Integrable f (μ.tilted f)) :
    IsGreatest {v | ∃ Q : Measure α, IsProbabilityMeasure Q ∧ Q ≪ μ ∧ Integrable f Q ∧
        Integrable (llr Q μ) Q ∧ ∫ x, f x ∂Q - ∫ x, llr Q μ x ∂Q = v}
      (log (∫ x, exp (f x) ∂μ)) :=
  ⟨⟨μ.tilted f, isProbabilityMeasure_tilted hfμ, tilted_absolutelyContinuous _ _, hf,
    integrable_llr_tilted_self hfμ hf, integral_tilted_sub_integral_llr_tilted hfμ hf⟩,
    (isLUB_integral_sub_integral_llr hfμ).1⟩

end General

section MeanField

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

/-- **The mean field bound**: for a product reference measure and a product trial law, the Gibbs
functional has entropy term `∑ i, ∫ llr (Q i) (μ i) dQ i`. The energy `f` is arbitrary. -/
theorem integral_sub_sum_integral_llr_le_log_integral_exp {μ Q : ∀ i, Measure (α i)}
    [∀ i, SigmaFinite (μ i)] [∀ i, IsProbabilityMeasure (Q i)] (hQμ : ∀ i, Q i ≪ μ i)
    (h_int : ∀ i, Integrable (llr (Q i) (μ i)) (Q i)) {f : (∀ i, α i) → ℝ}
    (hfQ : Integrable f (Measure.pi Q))
    (hfμ : Integrable (fun x => exp (f x)) (Measure.pi μ)) :
    ∫ x, f x ∂Measure.pi Q - ∑ i, ∫ y, llr (Q i) (μ i) y ∂Q i ≤
      log (∫ x, exp (f x) ∂Measure.pi μ) := by
  rw [← integral_llr_pi hQμ h_int]
  exact integral_sub_integral_llr_le_log_integral_exp (Measure.AbsolutelyContinuous.pi' hQμ) hfQ
    (integrable_llr_pi hQμ h_int) hfμ

end MeanField

section Finite

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **Gibbs variational inequality on a finite space**: mean energy plus Shannon entropy is at
most `log ∑ exp f`. -/
theorem integral_add_sum_negMulLog_le_log_sum_exp (Q : Measure α) [IsProbabilityMeasure Q]
    (f : α → ℝ) : ∫ a, f a ∂Q + ∑ a, negMulLog (Q.real {a}) ≤ log (∑ a, exp (f a)) := by
  have h := integral_sub_integral_llr_le_log_integral_exp (μ := Measure.count) (f := f)
    (absolutelyContinuous_count Q) .of_finite .of_finite .of_finite
  rwa [integral_llr_count, sub_neg_eq_add, integral_count] at h

/-- **Dual representation of the Shannon entropy** on a finite space: it is the infimum over
energies `y` of `∫ y dQ + log ∑ₐ exp (-y a)`. The infimum is attained at `y = -log Q{·}` when `Q`
charges every point, and only approached on the boundary of the simplex otherwise. -/
theorem sum_negMulLog_real_singleton_eq_iInf (Q : Measure α) [IsProbabilityMeasure Q] :
    ∑ a, negMulLog (Q.real {a}) = ⨅ y : α → ℝ, (∫ a, y a ∂Q + log (∑ a, exp (-y a))) := by
  classical
  have hle : ∀ y : α → ℝ,
      ∑ a, negMulLog (Q.real {a}) ≤ ∫ a, y a ∂Q + log (∑ a, exp (-y a)) := fun y => by
    have := integral_add_sum_negMulLog_le_log_sum_exp Q fun a => -y a
    rw [integral_neg] at this
    linarith
  refine le_antisymm (le_ciInf hle) (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, Fintype.card α * exp (-M) ≤ ε := by
    have h := tendsto_exp_neg_atTop_nhds_zero.const_mul (Fintype.card α : ℝ)
    rw [mul_zero] at h
    exact (h.eventually (ge_mem_nhds hε)).exists
  -- the energy `-log Q{a}`, with a large value `M` off the support
  set y : α → ℝ := fun a => if Q.real {a} = 0 then M else -log (Q.real {a}) with hy
  refine (ciInf_le ⟨_, forall_mem_range.2 hle⟩ y).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun a _ => ?_
    rcases eq_or_ne (Q.real {a}) 0 with h | h
    · simp [h]
    · simp [hy, h, negMulLog]
  have : Nonempty α := nonempty_of_isProbabilityMeasure Q
  have hZ : ∑ a, exp (-y a) ≤ 1 + Fintype.card α * exp (-M) := by
    have h1 : ∑ a, Q.real {a} = 1 := by
      rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
    rw [← h1, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rcases eq_or_ne (Q.real {a}) 0 with h | h
    · simp [hy, h]
    · have hpos : 0 < Q.real {a} := measureReal_nonneg.lt_of_ne' h
      simp only [hy, ite_eq_right h, neg_neg, exp_log hpos]
      exact le_add_of_nonneg_right (exp_pos _).le
  exact (log_le_sub_one_of_pos (Finset.sum_pos (fun _ _ => exp_pos _)
    Finset.univ_nonempty)).trans (by linarith)

/-- Equality in the finite Gibbs inequality holds exactly for the Gibbs measure. -/
theorem integral_add_sum_negMulLog_eq_log_sum_exp_iff (Q : Measure α) [IsProbabilityMeasure Q]
    (f : α → ℝ) : ∫ a, f a ∂Q + ∑ a, negMulLog (Q.real {a}) = log (∑ a, exp (f a)) ↔
      Q = Measure.count.tilted f := by
  have h := integral_sub_integral_llr_eq_log_integral_exp_iff (μ := Measure.count) (f := f)
    (absolutelyContinuous_count Q) .of_finite .of_finite .of_finite
  rwa [integral_llr_count, sub_neg_eq_add, integral_count] at h

/-- **The mean field bound on a finite product**: for independent coordinates with laws `Q i`,
mean energy plus the sum of the entropies is at most `log ∑ exp f`. -/
theorem integral_add_sum_sum_negMulLog_le_log_sum_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (Q : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (Q i)] (f : (∀ i, α i) → ℝ) :
    ∫ x, f x ∂Measure.pi Q + ∑ i, ∑ a, negMulLog ((Q i).real {a}) ≤ log (∑ x, exp (f x)) := by
  have h := integral_sub_sum_integral_llr_le_log_integral_exp (μ := fun _ => Measure.count)
    (Q := Q) (f := f) (fun i => absolutelyContinuous_count _) (fun _ => .of_finite) .of_finite
    (by rw [Measure.pi_count]; exact .of_finite)
  simpa only [integral_llr_count, Finset.sum_neg_distrib, sub_neg_eq_add, Measure.pi_count,
    integral_count] using h

/-- **The mean field equations.** Suppose that replacing the law of the coordinate `j` alone never
increases the mean field functional `∫ f d(⊗ Q) + ∑ i, H (Q i)`. Then `Q j` is the Gibbs measure
of the mean energy conditional on the value of the `j`-th coordinate. -/
theorem eq_tilted_of_forall_meanField_update_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (Q : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (Q i)] (f : (∀ i, α i) → ℝ) (j : ι)
    (hmax : ∀ ν : Measure (α j), IsProbabilityMeasure ν →
      ∫ x, f x ∂Measure.pi (Function.update Q j ν) +
          ∑ i, ∑ a, negMulLog ((Function.update Q j ν i).real {a}) ≤
        ∫ x, f x ∂Measure.pi Q + ∑ i, ∑ a, negMulLog ((Q i).real {a})) :
    Q j = Measure.count.tilted fun t => ∫ x, f (Function.update x j t) ∂Measure.pi Q := by
  set g : α j → ℝ := fun t => ∫ x, f (Function.update x j t) ∂Measure.pi Q with hg
  set E : ℝ := ∑ i ∈ Finset.univ.erase j, ∑ a, negMulLog ((Q i).real {a}) with hE
  -- the functional in the single coordinate `j` is the Gibbs functional of `g`
  have hval (ν : Measure (α j)) [IsProbabilityMeasure ν] :
      ∫ x, f x ∂Measure.pi (Function.update Q j ν) +
          ∑ i, ∑ a, negMulLog ((Function.update Q j ν i).real {a}) =
        ∫ t, g t ∂ν + ∑ a, negMulLog (ν.real {a}) + E := by
    have (i : ι) : IsProbabilityMeasure (Function.update Q j ν i) := by
      rcases eq_or_ne i j with rfl | h
      · rwa [Function.update_self]
      · rw [Function.update_of_ne h]
        infer_instance
    have h1 : ∫ x, f x ∂Measure.pi (Function.update Q j ν) = ∫ t, g t ∂ν := by
      rw [integral_pi_update_eq_integral_update Q j ν .of_finite,
        integral_integral_swap .of_finite]
    have h2 : ∑ i, ∑ a, negMulLog ((Function.update Q j ν i).real {a}) =
        ∑ a, negMulLog (ν.real {a}) + E := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
      refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [h1, h2, add_assoc]
  have : Nonempty (α j) := nonempty_of_isProbabilityMeasure (Q j)
  have : IsProbabilityMeasure (Measure.count.tilted g) := isProbabilityMeasure_tilted .of_finite
  refine (integral_add_sum_negMulLog_eq_log_sum_exp_iff (Q j) g).1
    (le_antisymm (integral_add_sum_negMulLog_le_log_sum_exp (Q j) g) ?_)
  have h := hmax _ this
  have h0 := hval (Q j)
  simp only [Function.update_eq_self] at h0
  rw [hval, h0, (integral_add_sum_negMulLog_eq_log_sum_exp_iff _ g).2 rfl] at h
  linarith

end Finite

end InformationTheory

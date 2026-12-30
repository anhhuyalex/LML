/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.ConditionalExpectation.Monotone
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ConvexCombination
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathFormula
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathWeights
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.Order.MonotoneExtension
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionWeightConvexity
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# The perceptron functional is convex in the law of the path

Let `f` be a convex Lipschitz function and let `α ≥ 0`. The functional `α V(q) + S(q)` under the
infimum of the variational formula of the Ising perceptron is a convex function of the law of the
path `q`: if the law of `q` is a convex combination of the laws of the paths `Q i`, then the value
at `q` is at most the same convex combination of the values at the paths `Q i`. The functional is
not convex in the path itself.

The proof for `V` uses that the weights of the recursion are the values of the distribution
function, and that the recursion is convex in the weights. For the entropy `S` a field path `h` is
replaced by its conditional expectation given `q`, which is a function `H ∘ q` with a nondecreasing
`H`. For a fixed function `H` the value `ℓ(H ∘ q) + ½ ∫ H(q) q` is convex in the law of `q`, and `S`
is the supremum of these values.

The entropy may be infinite. So its convexity is stated for real upper bounds.

## Main results

* `SpinGlasses.monotonePathRecursion_le_sum_of_map_eq`: the convexity of `V`.
* `SpinGlasses.monotoneFieldFunctional_le_sum_of_map_eq`: the convexity of the field functional `ℓ`.
* `SpinGlasses.IsMonotonePath.exists_monotone_comp_field`: a field path can be replaced by a
  nondecreasing function of the path `q`.
* `SpinGlasses.integral_comp_eq_sum_of_map_eq`: the integral of a function of the path is linear in
  the law.
* `SpinGlasses.isingEntropy_le_sum_of_map_eq`: the convexity of the entropy.
* `SpinGlasses.monotonePathRecursion_add_isingEntropy_le_sum_of_map_eq`: the convexity of the
  functional of the perceptron.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set
open scoped NNReal

namespace SpinGlasses

open scoped PathLaw

variable {ι : Type*} {s : Finset ι} {c : ι → ℝ} {Q : ι → ℝ → ℝ} {f q h : ℝ → ℝ} {K : ℝ≥0}
  {T T' α : ℝ}

/-- The coefficients of a convex combination of laws have the sum `1`. -/
private theorem sum_eq_one_of_map_eq (hq : IsMonotonePath T q) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hQ : ∀ i ∈ s, IsMonotonePath T (Q i))
    (hlaw : 𝓛[q] = ∑ i ∈ s, ENNReal.ofReal (c i) • 𝓛[Q i]) : ∑ i ∈ s, c i = 1 := by
  have := hq.isProbabilityMeasure_map
  exact sum_eq_one_of_eq_sum_smul (fun i hi => (hQ i hi).isProbabilityMeasure_map) hc hlaw

/-- **The value of the recursion is convex in the law of the path,** for a convex Lipschitz
function: if the law of `q` is the convex combination of the laws of the paths `Q i` with the
coefficients `c i`, then `V(q) ≤ ∑ i, c i * V(Q i)`. -/
theorem monotonePathRecursion_le_sum_of_map_eq (hf : LipschitzWith K f) (hconv : ConvexOn ℝ univ f)
    (hq : IsMonotonePath T q) (hc : ∀ i ∈ s, 0 ≤ c i) (hQ : ∀ i ∈ s, IsMonotonePath T (Q i))
    (hlaw : 𝓛[q] = ∑ i ∈ s, ENNReal.ofReal (c i) • 𝓛[Q i]) :
    monotonePathRecursion f T q ≤ ∑ i ∈ s, c i * monotonePathRecursion f T (Q i) := by
  refine le_of_tendsto_of_tendsto' (hq.tendsto_parisiRecursion_measureReal_Iic hf)
    (tendsto_finsetSum s fun i hi =>
      ((hQ i hi).tendsto_parisiRecursion_measureReal_Iic hf).const_mul (c i)) fun N => ?_
  have hmem (i : ι) (hi : i ∈ s) (p : ℕ) (_ : p < N) : 0 ≤ 𝓛[Q i].real (Iic (p * (T / N))) :=
    measureReal_nonneg
  have h := (convexOn_parisiRecursion_weight hf hconv N fun _ => √(T / N)).map_sum_le hc
    (sum_eq_one_of_map_eq hq hc hQ hlaw)
    (p := fun i => (fun p : ℕ => 𝓛[Q i].real (Iic (p * (T / N))), (0 : ℝ))) hmem
  simp only [smul_eq_mul, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, mul_zero,
    Finset.sum_const_zero] at h
  refine (le_of_eq ?_).trans h
  refine congrArg (parisiRecursion f N · _ 0) (funext fun p => ?_)
  rw [measureReal_eq_sum_of_eq_sum_smul hc hlaw, Finset.sum_apply]
  rfl

/-- **The field functional `ℓ` is convex in the law of the field path.** -/
theorem monotoneFieldFunctional_le_sum_of_map_eq (hq : IsMonotonePath T q)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hQ : ∀ i ∈ s, IsMonotonePath T (Q i))
    (hlaw : 𝓛[q] = ∑ i ∈ s, ENNReal.ofReal (c i) • 𝓛[Q i]) :
    monotoneFieldFunctional q ≤ ∑ i ∈ s, c i * monotoneFieldFunctional (Q i) := by
  rw [monotoneFieldFunctional_eq_monotonePathRecursion fun u hu => (hq.mem_Icc u hu).2]
  refine (monotonePathRecursion_le_sum_of_map_eq (lipschitzWith_log_cosh_sub_const (T / 2))
    ((Real.convexOn_log_cosh.add_const (-(T / 2))).congr fun x _ => (sub_eq_add_neg _ _).symm)
    hq hc hQ hlaw).trans_eq (Finset.sum_congr rfl fun i hi => ?_)
  rw [monotoneFieldFunctional_eq_monotonePathRecursion fun u hu => ((hQ i hi).mem_Icc u hu).2]

/-- The field functional is convex in the law of the field path, for two paths. -/
theorem monotoneFieldFunctional_le_add_of_map_eq_add {p p' : ℝ → ℝ} {a b : ℝ}
    (hq : IsMonotonePath T q) (hp : IsMonotonePath T p) (hp' : IsMonotonePath T p') (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hlaw : 𝓛[q] = ENNReal.ofReal a • 𝓛[p] + ENNReal.ofReal b • 𝓛[p']) :
    monotoneFieldFunctional q ≤ a * monotoneFieldFunctional p + b * monotoneFieldFunctional p' := by
  simpa using monotoneFieldFunctional_le_sum_of_map_eq (s := Finset.univ) (c := ![a, b])
    (Q := ![p, p']) hq (by simp [ha, hb]) (by simp [hp, hp']) (by simpa using hlaw)

/-- **Only fields that are functions of the path matter.** Let `q` and `h` be two bounded monotone
paths. The conditional expectation of `h` given `q` is `H ∘ q` with a nondecreasing function `H`. It
has the same integral against `q`, and the field functional does not decrease. -/
theorem IsMonotonePath.exists_monotone_comp_field (hq : IsMonotonePath T q)
    (hh : IsMonotonePath T' h) : ∃ H : ℝ → ℝ, Monotone H ∧ (∀ v, H v ∈ Icc 0 T') ∧
      ∫ u in (0 : ℝ)..1, H (q u) * q u = ∫ u in (0 : ℝ)..1, h u * q u ∧
        monotoneFieldFunctional h ≤ monotoneFieldFunctional fun u => H (q u) := by
  obtain ⟨q', hq', hqT, hqq⟩ :=
    hq.monotoneOn.exists_monotone_extension_mem_Icc hq.nonneg_total hq.mem_Icc
  obtain ⟨h', hh', hhT, hhh⟩ :=
    hh.monotoneOn.exists_monotone_extension_mem_Icc hh.nonneg_total hh.mem_Icc
  set μ := volume.restrict (Ioo (0 : ℝ) 1)
  have hi : Integrable h' μ := .of_mem_Icc 0 T' hh'.measurable.aemeasurable (ae_of_all _ hhT)
  obtain ⟨H, hH, hHT, hHe⟩ := exists_monotone_comp_ae_eq_condExp (μ := μ) hq' hq'.measurable hh'
    hh'.measurable.aestronglyMeasurable hh.nonneg_total hhT
  have hHq : IsMonotonePath T' fun u => H (q u) :=
    ⟨hH.comp_monotoneOn hq.monotoneOn, fun u _ => hHT _⟩
  have hint (g : ℝ → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      ∫ u in t..1, g u = ∫ u in Ioi t, g u ∂μ := by
    rw [intervalIntegral.integral_of_le ht.2, Measure.restrict_restrict measurableSet_Ioi,
      integral_Ioc_eq_integral_Ioo]
    exact congrArg (fun S => ∫ u in S, g u) (Set.ext fun u => ⟨fun hu =>
      ⟨hu.1, ht.1.trans_lt hu.1, hu.2⟩, fun hu => ⟨hu.1, hu.2.2⟩⟩)
  have hcongr {g g' : ℝ → ℝ} (hg : EqOn g g' (Ioo 0 1)) (S : Set ℝ) (hS : MeasurableSet S) :
      ∫ u in S, g u ∂μ = ∫ u in S, g' u ∂μ := by
    rw [Measure.restrict_restrict hS]
    exact setIntegral_congr_fun (hS.inter measurableSet_Ioo) fun u hu => hg hu.2
  refine ⟨H, hH, hHT, ?_, monotoneFieldFunctional_le_of_forall_integral_le hHq hh fun t ht => ?_⟩
  · have h01 (g : ℝ → ℝ) : ∫ u in (0 : ℝ)..1, g u = ∫ u in Ioo (0 : ℝ) 1, g u := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    rw [h01, h01, setIntegral_congr_fun (g := fun u => H (q' u) * q' u) measurableSet_Ioo
        (fun u hu => by simp only [hqq hu]),
      setIntegral_congr_fun (f := fun u => h u * q u) (g := h' * q') measurableSet_Ioo
        (fun u hu => by simp only [Pi.mul_apply, hqq hu, hhh hu])]
    have hq'm : StronglyMeasurable[MeasurableSpace.comap q' inferInstance] q' :=
      (comap_measurable q').stronglyMeasurable
    have hp : Integrable (h' * q') μ := hi.mul_bdd (c := T)
      hq'.measurable.aestronglyMeasurable (ae_of_all _ fun u => by
        rw [Real.norm_of_nonneg (hqT u).1]
        exact (hqT u).2)
    exact (integral_congr_ae ((condExp_mul_of_stronglyMeasurable_right hq'm hp hi).trans
      (hHe.mul (ae_eq_refl q')))).symm.trans (integral_condExp hq'.measurable.comap_le)
  · rw [hint _ ht, hint _ ht, hcongr (fun u hu => congrArg H (hqq hu)) _ measurableSet_Ioi,
      hcongr hhh _ measurableSet_Ioi]
    exact setIntegral_Ioi_le_of_ae_eq_condExp hq' hq'.measurable hh' hi hHe measurableSet_Ioi

/-- **The integral of a function of the path is linear in the law of the path,** for every function
`g` that is integrable for the laws of the paths `Q i`. -/
theorem integral_comp_eq_sum_of_map_eq (hq : IsMonotonePath T q) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hQ : ∀ i ∈ s, IsMonotonePath T (Q i))
    (hlaw : 𝓛[q] = ∑ i ∈ s, ENNReal.ofReal (c i) • 𝓛[Q i]) {g : ℝ → ℝ}
    (hg : ∀ i ∈ s, Integrable g 𝓛[Q i]) :
    ∫ u in (0 : ℝ)..1, g (q u) = ∑ i ∈ s, c i * ∫ u in (0 : ℝ)..1, g (Q i u) := by
  have h1 {p : ℝ → ℝ} (hp : IsMonotonePath T p) (hgp : AEStronglyMeasurable g 𝓛[p]) :
      ∫ u in (0 : ℝ)..1, g (p u) = ∫ v, g v ∂𝓛[p] := by
    rw [integral_map hp.aemeasurable hgp, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
  have h2 (i : ι) (hi : i ∈ s) := (hg i hi).smul_measure (c := ENNReal.ofReal (c i))
    ENNReal.ofReal_ne_top
  rw [h1 hq (hlaw ▸ (integrable_finsetSum_measure.2 h2).aestronglyMeasurable), hlaw,
    integral_sum_ofReal_smul_measure hc hg]
  exact Finset.sum_congr rfl fun i hi => by
    rw [h1 (hQ i hi) (hg i hi).aestronglyMeasurable, smul_eq_mul]

/-- The integral of a function of the path is linear in the law of the path, for two paths. -/
theorem integral_comp_eq_add_of_map_eq_add {p p' g : ℝ → ℝ} {a b : ℝ}
    (hq : IsMonotonePath T q) (hp : IsMonotonePath T p) (hp' : IsMonotonePath T p') (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hlaw : 𝓛[q] = ENNReal.ofReal a • 𝓛[p] + ENNReal.ofReal b • 𝓛[p'])
    (hg : Integrable g 𝓛[p]) (hg' : Integrable g 𝓛[p']) : ∫ u in (0 : ℝ)..1, g (q u) =
      a * (∫ u in (0 : ℝ)..1, g (p u)) + b * ∫ u in (0 : ℝ)..1, g (p' u) := by
  simpa using integral_comp_eq_sum_of_map_eq (s := Finset.univ) (c := ![a, b])
    (Q := ![p, p']) hq (by simp [ha, hb]) (by simp [hp, hp']) (by simpa using hlaw)
    (by simp [hg, hg'])

/-- For a fixed function `H` the integral of `H(q) q` is linear in the law of `q`. -/
theorem integral_comp_mul_eq_sum_of_map_eq (hq : IsMonotonePath T q)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hQ : ∀ i ∈ s, IsMonotonePath T (Q i))
    (hlaw : 𝓛[q] = ∑ i ∈ s, ENNReal.ofReal (c i) • 𝓛[Q i]) {H : ℝ → ℝ} (hH : Monotone H)
    (hHT : ∀ v, H v ∈ Icc 0 T') : ∫ u in (0 : ℝ)..1, H (q u) * q u =
      ∑ i ∈ s, c i * ∫ u in (0 : ℝ)..1, H (Q i u) * Q i u := by
  refine integral_comp_eq_sum_of_map_eq hq hc hQ hlaw (g := fun v => H v * v) fun i hi => ?_
  have := (hQ i hi).isProbabilityMeasure_map
  refine .of_bound (hH.measurable.mul measurable_id).aestronglyMeasurable (T' * T)
    ((hQ i hi).ae_map_mem_Icc.mono fun v hv => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hHT _).1 hv.1)]
  exact mul_le_mul (hHT _).2 hv.2 hv.1 ((hHT 0).1.trans (hHT 0).2)

/-- For a fixed function `H` the integral of `H(q) q` is linear in the law of `q`, for two paths. -/
theorem integral_comp_mul_eq_add_of_map_eq_add {p p' H : ℝ → ℝ} {a b : ℝ}
    (hq : IsMonotonePath T q) (hp : IsMonotonePath T p) (hp' : IsMonotonePath T p') (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hlaw : 𝓛[q] = ENNReal.ofReal a • 𝓛[p] + ENNReal.ofReal b • 𝓛[p'])
    (hH : Monotone H) (hHT : ∀ v, H v ∈ Icc 0 T') : ∫ u in (0 : ℝ)..1, H (q u) * q u =
      a * (∫ u in (0 : ℝ)..1, H (p u) * p u) + b * ∫ u in (0 : ℝ)..1, H (p' u) * p' u := by
  simpa using integral_comp_mul_eq_sum_of_map_eq (s := Finset.univ) (c := ![a, b])
    (Q := ![p, p']) hq (by simp [ha, hb]) (by simp [hp, hp']) (by simpa using hlaw) hH hHT

/-- **The entropy is convex in the law of the path.** The entropy can be infinite, so the statement
is about real upper bounds `b i` of the entropies of the paths `Q i`. -/
theorem isingEntropy_le_sum_of_map_eq (hq : IsMonotonePath T q) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hQ : ∀ i ∈ s, IsMonotonePath T (Q i))
    (hlaw : 𝓛[q] = ∑ i ∈ s, ENNReal.ofReal (c i) • 𝓛[Q i]) {b : ι → ℝ}
    (hb : ∀ i ∈ s, isingEntropy (Q i) ≤ b i) : isingEntropy q ≤ (∑ i ∈ s, c i * b i : ℝ) := by
  have hbd {p : ℝ → ℝ} (hp : IsMonotonePath T p) : ∀ u ∈ Ioo (0 : ℝ) 1, |p u| ≤ T := fun u hu =>
    (abs_of_nonneg (hp.mem_Icc u hu).1).trans_le (hp.mem_Icc u hu).2
  rw [isingEntropy_eq_iSup_isMonotonePath hq.intervalIntegrable (hbd hq)]
  refine iSup₂_le fun T' h => iSup_le fun hh => EReal.coe_le_coe_iff.2 ?_
  obtain ⟨H, hH, hHT, he, hle⟩ := hq.exists_monotone_comp_field hh
  have hcomp {p : ℝ → ℝ} (hp : IsMonotonePath T p) : IsMonotonePath T' fun u => H (p u) :=
    ⟨hH.comp_monotoneOn hp.monotoneOn, fun u _ => hHT _⟩
  have hmap {p : ℝ → ℝ} (hp : IsMonotonePath T p) : 𝓛[fun u => H (p u)] = 𝓛[p].map H :=
    (AEMeasurable.map_map_of_aemeasurable hH.measurable.aemeasurable hp.aemeasurable).symm
  have h1 := monotoneFieldFunctional_le_sum_of_map_eq (hcomp hq) hc
    (fun i hi => hcomp (hQ i hi)) (by
    rw [hmap hq, hlaw, Measure.map_finset_sum hH.measurable.aemeasurable]
    exact Finset.sum_congr rfl fun i hi => by
      rw [Measure.map_smul _ hH.measurable.aemeasurable, hmap (hQ i hi)])
  have h2 := integral_comp_mul_eq_sum_of_map_eq hq hc hQ hlaw hH hHT
  have h3 (i : ι) (hi : i ∈ s) : monotoneFieldFunctional (fun u => H (Q i u)) +
      (∫ u in (0 : ℝ)..1, H (Q i u) * Q i u) / 2 ≤ b i := by
    have h4 := hb i hi
    rw [isingEntropy_eq_iSup_isMonotonePath (hQ i hi).intervalIntegrable (hbd (hQ i hi))] at h4
    exact EReal.coe_le_coe_iff.1 ((iSup_le_iff.1 (iSup₂_le_iff.1 h4 T' fun u => H (Q i u)))
      (hcomp (hQ i hi)))
  calc _ ≤ ∑ i ∈ s, c i * monotoneFieldFunctional (fun u => H (Q i u)) +
          (∑ i ∈ s, c i * ∫ u in (0 : ℝ)..1, H (Q i u) * Q i u) / 2 := by
        rw [← he, h2]
        exact add_le_add (hle.trans h1) le_rfl
    _ = ∑ i ∈ s, c i * (monotoneFieldFunctional (fun u => H (Q i u)) +
          (∫ u in (0 : ℝ)..1, H (Q i u) * Q i u) / 2) := by
        rw [Finset.sum_div, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h3 i hi) (hc i hi)

/-- **The functional of the perceptron is convex in the law of the path.** Let `f` be convex and
Lipschitz and let `α ≥ 0`. If the law of `q` is the convex combination of the laws of the paths
`Q i` with the coefficients `c i`, and if `α V(Q i) + S(Q i) ≤ b i` for all `i`, then
`α V(q) + S(q) ≤ ∑ i, c i * b i`. -/
theorem monotonePathRecursion_add_isingEntropy_le_sum_of_map_eq (hf : LipschitzWith K f)
    (hconv : ConvexOn ℝ univ f) (hα : 0 ≤ α) (hq : IsMonotonePath T q) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hQ : ∀ i ∈ s, IsMonotonePath T (Q i))
    (hlaw : 𝓛[q] = ∑ i ∈ s, ENNReal.ofReal (c i) • 𝓛[Q i]) {b : ι → ℝ}
    (hb : ∀ i ∈ s, ((α * monotonePathRecursion f T (Q i) : ℝ) : EReal) + isingEntropy (Q i) ≤ b i) :
    ((α * monotonePathRecursion f T q : ℝ) : EReal) + isingEntropy q ≤
      (∑ i ∈ s, c i * b i : ℝ) := by
  have h1 := mul_le_mul_of_nonneg_left
    (monotonePathRecursion_le_sum_of_map_eq hf hconv hq hc hQ hlaw) hα
  have h2 := isingEntropy_le_sum_of_map_eq hq hc hQ hlaw
    (b := fun i => b i - α * monotonePathRecursion f T (Q i)) fun i hi => by
      rw [EReal.coe_sub]
      exact EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)) |>.2
        (by rw [add_comm]; exact hb i hi)
  refine (add_le_add (EReal.coe_le_coe_iff.2 h1) h2).trans_eq ?_
  rw [← EReal.coe_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)

end SpinGlasses

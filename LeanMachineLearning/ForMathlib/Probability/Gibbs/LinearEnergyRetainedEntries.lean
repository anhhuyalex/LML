/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Moments.SubGamma
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LinearEnergyUniversality
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionIntegrable
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionUpperTail
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.LogSumExp
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Linear energies with retained and replaced entries

The energy of a configuration `a` is `w a + ∑ k, x k * φ k a` with independent entries `x k`. The
universality of the free energy needs small coefficients `φ k a`. This file treats energies for
which the coefficients are small only outside a set `A` of entries. The entries in `A` are retained,
and the entries outside `A` are replaced by entries with another law and the same first two moments.

The main theorem is for a finite family of such energies, where the retained set `A j` depends on
the member `j` of the family. It bounds the mean of the logarithm of the sum of all partition
functions by the largest mean free energy after the replacement. The cost is the error of the
replacement, and a term for the number of members. The second term needs only the upper tail of each
free energy, which does not depend on the size of the coefficients: for entries in `[-R, R]` and
`∑ k, φ k a ^ 2 ≤ s`, the free energy is sub-Gaussian above its mean with variance proxy
`(2 R) ^ 2 s`.

## Main results

* `ProbabilityTheory.hasSubgammaMGF_log_integral_exp_add_sum_mul_sub_integral`: the upper tail of
  the free energy for bounded entries.
* `ProbabilityTheory.hasSubgammaMGF_log_sum_integral_exp_add_sum_mul_sub_integral`: the same for a
  finite family of energies.
* `ProbabilityTheory.abs_integral_log_integral_exp_add_sum_mul_sub_integral_piecewise_le`: the
  replacement of the entries outside a set.
* `ProbabilityTheory.integral_log_sum_integral_exp_add_sum_mul_le_of_piecewise`: the bound for a
  finite family with different retained sets.

## References

* [S. Boucheron, G. Lugosi, P. Massart, *Concentration Inequalities*, 2013], Theorem 8.6, for the
  upper tail.
* [S. Chatterjee, *A generalization of the Lindeberg principle*, Ann. Probab. 34, 2006], for the
  replacement of the entries.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace ProbabilityTheory

variable {α : Type*} [MeasurableSpace α] {η : Measure α} [IsFiniteMeasure η] [NeZero η]
  {K : Type*} [Fintype K] {w : α → ℝ} {φ : K → α → ℝ} {W c s : ℝ}

/-- **The upper tail of the free energy for a linear energy with bounded entries.** Let the entries
`x k` be independent with `|x k| ≤ R` almost surely, let `|w a| ≤ W`, and let
`∑ k, φ k a ^ 2 ≤ s` for every configuration `a`. If `(2 R) ^ 2 s ≤ v`, then the free energy
`log ∫ exp (w a + ∑ k, x k * φ k a) dη(a)` minus its mean has the upper tail of a Gaussian variable
with variance `v`. -/
theorem hasSubgammaMGF_log_integral_exp_add_sum_mul_sub_integral {μ : K → Measure ℝ}
    [∀ k, IsProbabilityMeasure (μ k)] {R : ℝ} (hR : ∀ k, ∀ᵐ y ∂μ k, |y| ≤ R)
    (hw : Measurable w) (hW : ∀ a, |w a| ≤ W)
    (hφ : ∀ k, Measurable (φ k)) (hs : ∀ a, ∑ k, φ k a ^ 2 ≤ s) {v : ℝ≥0}
    (hv : (2 * R) ^ 2 * s ≤ v) :
    TauCeti.HasSubgammaMGF (fun x => Real.log (∫ a, Real.exp (w a + ∑ k, x k * φ k a) ∂η) -
      ∫ y, Real.log (∫ a, Real.exp (w a + ∑ k, y k * φ k a) ∂η) ∂Measure.pi μ) v 0
      (Measure.pi μ) := by
  -- all entries are replaced by their projections to `[-R, R]`
  let q (y : ℝ) : ℝ := max (-R) (min y R)
  have hae : (fun x : K → ℝ => Real.log (∫ a, Real.exp (w a + ∑ k, q (x k) * φ k a) ∂η))
      =ᵐ[Measure.pi μ] fun x => Real.log (∫ a, Real.exp (w a + ∑ k, x k * φ k a) ∂η) := by
    filter_upwards [Measure.ae_pi_of_ae hR] with x hx
    have hq (k : K) : q (x k) = x k := by
      simp only [q, min_eq_left (abs_le.1 (hx k)).2, max_eq_right (abs_le.1 (hx k)).1]
    simp only [hq]
  rcases isEmpty_or_nonempty K with hK | ⟨⟨k₀⟩⟩
  · simp
  obtain ⟨y₀, hy₀⟩ := (hR k₀).exists
  have hR0 : 0 ≤ R := (abs_nonneg _).trans hy₀
  have hqm (y : ℝ) : q y ∈ Icc (-R) R :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hφs (k : K) (a : α) : |φ k a| ≤ √s := Real.abs_le_sqrt
    ((Finset.single_le_sum (fun j _ => sq_nonneg (φ j a)) (Finset.mem_univ k)).trans (hs a))
  have h := hasSubgammaMGF_log_integral_exp_sub_integral (P := μ) (η := η) (v := v)
    (E := fun (x : K → ℝ) a => w a + ∑ k, q (x k) * φ k a)
    (c := fun (k : K) a => 2 * R * |φ k a|)
    (by
      suffices Measurable fun z : (K → ℝ) × α => w z.2 + ∑ k, q (z.1 k) * φ k z.2 from this
      fun_prop) (fun x => ?_) (fun k => by fun_prop)
    (fun x y a => ?_) fun a => ?_
  · rw [integral_congr_ae hae] at h
    exact h.congr (hae.sub (.refl _ _))
  · refine integrable_exp_of_ae_le (C := W + ∑ _k : K, R * √s) (by fun_prop)
      (ae_of_all _ fun a => add_le_add ((le_abs_self _).trans (hW a))
        (Finset.sum_le_sum fun k _ => (le_abs_self _).trans ?_))
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 (hqm _)) (hφs k a) (abs_nonneg _) hR0
  · rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rcases eq_or_ne (x k) (y k) with hk | hk
    · simp [hk]
    · rw [indicator_of_mem (by exact hk), ← sub_mul]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact abs_le.2 ⟨by linarith [(hqm (x k)).1, (hqm (y k)).2],
        by linarith [(hqm (x k)).2, (hqm (y k)).1]⟩
  · simp only [mul_pow _ |_|, sq_abs, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hs a) (sq_nonneg _)).trans hv

/-- **The upper tail of the free energy of a finite family of linear energies.** Let `x k`, `R`, `W`
and `s` be as in `hasSubgammaMGF_log_integral_exp_add_sum_mul_sub_integral`, with the same bounds
for all members `j` of a finite family of energies `w j a + ∑ k, x k * φ j k a`. Then the logarithm
of the sum over `j` of the partition functions has the same upper tail. The number of members of the
family does not enter. -/
theorem hasSubgammaMGF_log_sum_integral_exp_add_sum_mul_sub_integral {J : Type*} [Fintype J]
    [Nonempty J] {w : J → α → ℝ} {φ : J → K → α → ℝ} {μ : K → Measure ℝ}
    [∀ k, IsProbabilityMeasure (μ k)] {R : ℝ} (hR : ∀ k, ∀ᵐ y ∂μ k, |y| ≤ R)
    (hw : ∀ j, Measurable (w j)) (hW : ∀ j a, |w j a| ≤ W) (hφ : ∀ j k, Measurable (φ j k))
    (hs : ∀ j a, ∑ k, φ j k a ^ 2 ≤ s) {v : ℝ≥0} (hv : (2 * R) ^ 2 * s ≤ v) :
    TauCeti.HasSubgammaMGF (fun x => Real.log (∑ j, ∫ a, Real.exp (w j a + ∑ k, x k * φ j k a) ∂η) -
      ∫ y, Real.log (∑ j, ∫ a, Real.exp (w j a + ∑ k, y k * φ j k a) ∂η) ∂Measure.pi μ) v 0
      (Measure.pi μ) := by
  let _ : MeasurableSpace J := ⊤
  have hwm : Measurable fun q : J × α => w q.1 q.2 := measurable_from_prod_countable_right hw
  have hφm (k : K) : Measurable fun q : J × α => φ q.1 k q.2 :=
    measurable_from_prod_countable_right fun j => hφ j k
  have e (x : K → ℝ) : ∑ j, ∫ a, Real.exp (w j a + ∑ k, x k * φ j k a) ∂η =
      ∫ q : J × α, Real.exp (w q.1 q.2 + ∑ k, x k * φ q.1 k q.2) ∂(Measure.count.prod η) := by
    rw [integral_prod]
    · simp [integral_fintype]
    · refine integrable_exp_of_ae_le (C := W + ∑ k, |x k| * √s) (by fun_prop)
        (ae_of_all _ fun q => add_le_add ((le_abs_self _).trans (hW q.1 q.2))
          (Finset.sum_le_sum fun k _ => (le_abs_self _).trans ?_))
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (Real.abs_le_sqrt ((Finset.single_le_sum
        (f := fun k => φ q.1 k q.2 ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans
          (hs q.1 q.2))) (abs_nonneg _)
  have : NeZero ((Measure.count : Measure J).prod η) := ⟨by
    rw [← Measure.measure_univ_ne_zero, ← univ_prod_univ, Measure.prod_prod]
    exact mul_ne_zero (by simp) (NeZero.ne _)⟩
  simp only [e]
  exact hasSubgammaMGF_log_integral_exp_add_sum_mul_sub_integral hR hwm (fun q => hW q.1 q.2) hφm
    (fun q => hs q.1 q.2) hv

omit [NeZero η] in
/-- The free energy with the entries `x k` for `k ∈ A` and `y k` for `k ∉ A` is integrable for
independent `x` and `y` with finite first absolute moments. -/
theorem integrable_log_integral_exp_add_sum_piecewise_mul {μ ν : K → Measure ℝ}
    [∀ k, IsProbabilityMeasure (μ k)] [∀ k, IsProbabilityMeasure (ν k)]
    (A : Set K) [DecidablePred (· ∈ A)] {C : ℝ}
    (hμ : ∀ k, Integrable (fun y => |y|) (μ k)) (hν : ∀ k, Integrable (fun y => |y|) (ν k))
    (hw : Measurable w) (hW : ∀ a, |w a| ≤ W)
    (hφ : ∀ k, Measurable (φ k)) (hC : ∀ k a, |φ k a| ≤ C) :
    Integrable (fun z : (K → ℝ) × (K → ℝ) => Real.log (∫ a, Real.exp (w a +
      ∑ k, A.piecewise z.1 z.2 k * φ k a) ∂η)) ((Measure.pi μ).prod (Measure.pi ν)) := by
  have hpm : Measurable fun z : (K → ℝ) × (K → ℝ) => A.piecewise z.1 z.2 :=
    Measurable.of_eval fun k => by
      by_cases hk : k ∈ A <;> simp only [Set.piecewise, hk, ite_true, ite_false] <;> fun_prop
  refine integrable_log_integral_exp_of_ae_abs_le (by fun_prop)
    (B := fun z => W + ∑ k, (|z.1 k| * C + |z.2 k| * C)) ((integrable_const _).add
      (integrable_finsetSum _ fun k _ => ?_)) (ae_of_all _ fun z => ae_of_all _ fun a => ?_)
  · have i1 : Integrable (fun x : K → ℝ => |x k| * C) (Measure.pi μ) :=
      (integrable_comp_eval (E := ℝ) (μ := μ) (f := fun y : ℝ => |y|) (hμ k)).mul_const C
    have i2 : Integrable (fun x : K → ℝ => |x k| * C) (Measure.pi ν) :=
      (integrable_comp_eval (E := ℝ) (μ := ν) (f := fun y : ℝ => |y|) (hν k)).mul_const C
    exact (i1.comp_fst _).add (i2.comp_snd _)
  · refine (abs_add_sum_mul_le (w a) _ (φ · a) (hW a) (hC · a)).trans
      (add_le_add_right (Finset.sum_le_sum fun k _ => ?_) _)
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC k a)
    have h1 := mul_nonneg (abs_nonneg (z.1 k)) hC0
    have h2 := mul_nonneg (abs_nonneg (z.2 k)) hC0
    by_cases hk : k ∈ A <;> simp only [Set.piecewise, hk, ite_true, ite_false] <;> linarith

variable (η) in
/-- **Replacement of the entries outside a set.** Let `x k` be independent entries with the laws
`μ k`, and let `y k` be independent entries with the laws `ν k`, which have the same first two
moments, first absolute moments at most `m`, and
`𝔼 |x k| ^ 3 exp (2 c |x k|) + 𝔼 |y k| ^ 3 exp (2 c |y k|) ≤ B`. Let `w` and the coefficients `φ k`
be bounded, and let `|φ k a| ≤ c` for the entries `k` outside a set `A`. If
`∑ k ∉ A, |φ k a| ^ 3 ≤ T` for every configuration `a`, then the replacement of `x k` by `y k` for
all `k ∉ A` changes the mean free energy by at most `exp (2 c m) B T`. -/
theorem abs_integral_log_integral_exp_add_sum_mul_sub_integral_piecewise_le [Nonempty K]
    {μ ν : K → Measure ℝ} [∀ k, IsProbabilityMeasure (μ k)] [∀ k, IsProbabilityMeasure (ν k)]
    (A : Set K) [DecidablePred (· ∈ A)] {C T m B : ℝ}
    (h1 : ∀ k, ∫ y, y ∂μ k = ∫ y, y ∂ν k) (h2 : ∀ k, ∫ y, y ^ 2 ∂μ k = ∫ y, y ^ 2 ∂ν k)
    (hμ : ∀ k, Integrable (fun y => |y| ^ 3 * Real.exp (2 * c * |y|)) (μ k))
    (hν : ∀ k, Integrable (fun y => |y| ^ 3 * Real.exp (2 * c * |y|)) (ν k))
    (hB : ∀ k, (∫ y, |y| ^ 3 * Real.exp (2 * c * |y|) ∂μ k) +
      ∫ y, |y| ^ 3 * Real.exp (2 * c * |y|) ∂ν k ≤ B)
    (hμ1 : ∀ k, Integrable (fun y => |y|) (μ k)) (hν1 : ∀ k, Integrable (fun y => |y|) (ν k))
    (hmμ : ∀ k, ∫ y, |y| ∂μ k ≤ m) (hmν : ∀ k, ∫ y, |y| ∂ν k ≤ m)
    (hw : Measurable w) (hW : ∀ a, |w a| ≤ W)
    (hφ : ∀ k, Measurable (φ k)) (hC : ∀ k a, |φ k a| ≤ C)
    (hc0 : 0 ≤ c) (hc : ∀ k ∉ A, ∀ a, |φ k a| ≤ c)
    (hT : ∀ a, ∑ k with k ∉ A, |φ k a| ^ 3 ≤ T) :
    |(∫ x, ∫ y, Real.log (∫ a, Real.exp (w a + ∑ k, A.piecewise x y k * φ k a) ∂η) ∂Measure.pi ν
        ∂Measure.pi μ) -
      ∫ x, Real.log (∫ a, Real.exp (w a + ∑ k, x k * φ k a) ∂η) ∂Measure.pi μ| ≤
      Real.exp (2 * c * m) * B * T := by
  have iμ := integrable_log_integral_exp_add_sum_piecewise_mul (η := η) A hμ1 hμ1 hw hW hφ hC
  have iν := integrable_log_integral_exp_add_sum_piecewise_mul (η := η) A hμ1 hν1 hw hW hφ hC
  -- the mean for the laws `μ` as an iterated integral
  rw [← (TauCeti.measurePreserving_piecewise μ Aᶜ).integral_comp_of_aestronglyMeasurable
    (measurable_log_integral_exp_add_sum_mul hw hφ).aestronglyMeasurable]
  simp only [Set.piecewise_compl]
  rw [integral_prod _ iμ, ← integral_sub iν.integral_prod_left iμ.integral_prod_left]
  refine abs_integral_le_of_forall_abs_le _ fun x => ?_
  have he (y : K → ℝ) (a : α) : w a + ∑ k, A.piecewise x y k * φ k a =
      (w a + ∑ k, A.indicator x k * φ k a) + ∑ k, y k * (if k ∈ A then 0 else φ k a) := by
    rw [add_assoc, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    by_cases hk : k ∈ A <;> simp [hk]
  simp only [he]
  refine abs_integral_log_integral_exp_add_sum_mul_sub_le (A := W + ∑ k, |x k| * C) h1 h2 hμ hν hB
    hmμ hmν (by fun_prop) (fun a => ?_) (fun k => ?_) (fun k a => ?_) fun a => ?_
  · refine (abs_add_le _ _).trans (add_le_add (hW a)
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)))
    rw [abs_mul]
    exact mul_le_mul (norm_indicator_le_norm_self x k) (hC k a) (abs_nonneg _) (abs_nonneg _)
  · by_cases hk : k ∈ A <;> simp [hk, hφ k]
  · by_cases hk : k ∈ A <;> simp [hk, hc0, hc k]
  · refine le_of_eq_of_le ?_ (hT a)
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ A <;> simp [hk]

/-- If `|φ k| ≤ c` for `k ∉ A` and `∑ k, φ k ^ 2 ≤ s`, then `∑ k ∉ A, |φ k| ^ 3 ≤ c s`. -/
private theorem sum_notMem_abs_pow_three_le (A : Set K) [DecidablePred (· ∈ A)] {u : K → ℝ}
    (hc0 : 0 ≤ c) (hc : ∀ k ∉ A, |u k| ≤ c) (hs : ∑ k, u k ^ 2 ≤ s) :
    ∑ k with k ∉ A, |u k| ^ 3 ≤ c * s := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hc0)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun k hk => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) fun k _ _ => mul_nonneg hc0 (sq_nonneg _))
  rw [pow_succ', sq_abs]
  exact mul_le_mul_of_nonneg_right (hc k (Finset.mem_filter.1 hk).2) (sq_nonneg _)

/-- For a law on `[-R, R]`, the first absolute moment and `𝔼 |y| ^ 3 exp (2 c |y|)` are finite. -/
private theorem integrable_abs_and_pow_three_mul_exp {κ : Measure ℝ} [IsProbabilityMeasure κ]
    {R : ℝ} (hc0 : 0 ≤ c) (hR : ∀ᵐ y ∂κ, |y| ≤ R) :
    Integrable (fun y => |y|) κ ∧ Integrable (fun y => |y| ^ 3 * Real.exp (2 * c * |y|)) κ := by
  refine ⟨.of_bound (by fun_prop) R (hR.mono fun y hy => by simpa using hy), .of_bound
    (Measurable.aestronglyMeasurable (by fun_prop)) (R ^ 3 * Real.exp (2 * c * R))
    (hR.mono fun y hy => ?_)⟩
  have hR0 := (abs_nonneg y).trans hy
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr

/-- **A finite family of linear energies with different retained entries.** For each member `j` of
a finite family let `w j a + ∑ k, x k * φ j k a` be an energy with bounded `w j`, with
`∑ k, φ j k a ^ 2 ≤ s`, and with `|φ j k a| ≤ c` for all entries `k` outside a set `A j`. The
entries `x k` are independent with `|x k| ≤ R` and with the laws `μ k`. The laws `ν k` have the
same first two moments. Both have first absolute moments at most `m` and
`𝔼 |x k| ^ 3 exp (2 c |x k|) + 𝔼 |y k| ^ 3 exp (2 c |y k|) ≤ B`. If every member has a mean free
energy of at most `D` after the replacement of the entries outside `A j` by independent entries
with the laws `ν k`, then for every `t ∈ (0, 1]` the mean of
`log ∑ j, ∫ exp (w j + ∑ k, x k * φ j k) dη` is at most
`D + exp (2 c m) B c s + log |J| / t + 2 R ^ 2 s t`. -/
theorem integral_log_sum_integral_exp_add_sum_mul_le_of_piecewise [Nonempty K] {J : Type*}
    [Fintype J] [Nonempty J] {w : J → α → ℝ} {φ : J → K → α → ℝ} (A : J → Set K)
    [∀ j, DecidablePred (· ∈ A j)]
    {μ ν : K → Measure ℝ} [∀ k, IsProbabilityMeasure (μ k)] [∀ k, IsProbabilityMeasure (ν k)]
    {R m B D : ℝ} (hR : ∀ k, ∀ᵐ y ∂μ k, |y| ≤ R)
    (h1 : ∀ k, ∫ y, y ∂μ k = ∫ y, y ∂ν k) (h2 : ∀ k, ∫ y, y ^ 2 ∂μ k = ∫ y, y ^ 2 ∂ν k)
    (hν1 : ∀ k, Integrable (fun y => |y|) (ν k))
    (hν : ∀ k, Integrable (fun y => |y| ^ 3 * Real.exp (2 * c * |y|)) (ν k))
    (hB : ∀ k, (∫ y, |y| ^ 3 * Real.exp (2 * c * |y|) ∂μ k) +
      ∫ y, |y| ^ 3 * Real.exp (2 * c * |y|) ∂ν k ≤ B)
    (hmμ : ∀ k, ∫ y, |y| ∂μ k ≤ m) (hmν : ∀ k, ∫ y, |y| ∂ν k ≤ m)
    (hw : ∀ j, Measurable (w j)) (hW : ∀ j a, |w j a| ≤ W)
    (hφ : ∀ j k, Measurable (φ j k)) (hs : ∀ j a, ∑ k, φ j k a ^ 2 ≤ s)
    (hc0 : 0 ≤ c) (hc : ∀ j, ∀ k ∉ A j, ∀ a, |φ j k a| ≤ c)
    (hD : ∀ j, ∫ x, ∫ y, Real.log (∫ a, Real.exp (w j a +
      ∑ k, (A j).piecewise x y k * φ j k a) ∂η) ∂Measure.pi ν ∂Measure.pi μ ≤ D)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∫ x, Real.log (∑ j, ∫ a, Real.exp (w j a + ∑ k, x k * φ j k a) ∂η) ∂Measure.pi μ ≤
      D + Real.exp (2 * c * m) * B * (c * s) +
        (Real.log (Fintype.card J) / t + 2 * R ^ 2 * s * t) := by
  obtain ⟨a₀⟩ : Nonempty α := η.nonempty_of_neZero
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hs0 : 0 ≤ s := (Finset.sum_nonneg fun k _ => sq_nonneg _).trans (hs j₀ a₀)
  have hφs (j : J) (k : K) (a : α) : |φ j k a| ≤ √s := Real.abs_le_sqrt
    ((Finset.single_le_sum (fun i _ => sq_nonneg (φ j i a)) (Finset.mem_univ k)).trans (hs j a))
  have hμ (k : K) := integrable_abs_and_pow_three_mul_exp hc0 (hR k)
  have hrep (j : J) := abs_integral_log_integral_exp_add_sum_mul_sub_integral_piecewise_le η (A j)
    h1 h2 (fun k => (hμ k).2) hν hB (fun k => (hμ k).1) hν1 hmμ hmν (hw j) (hW j) (hφ j) (hφs j)
    hc0 (hc j) fun a => sum_notMem_abs_pow_three_le (A j) hc0 (fun k hk => hc j k hk a) (hs j a)
  have hpos (j : J) (x : K → ℝ) : 0 < ∫ a, Real.exp (w j a + ∑ k, x k * φ j k a) ∂η :=
    integral_exp_pos (integrable_exp_of_ae_le (C := W + ∑ k, |x k| * √s) (by fun_prop)
      (ae_of_all _ fun a => add_le_add ((le_abs_self _).trans (hW j a))
        (Finset.sum_le_sum fun k _ => (le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hφs j k a) (abs_nonneg _)))))
  have h := integral_log_sum_exp_le_of_hasSubgammaMGF_sub_integral (P := Measure.pi μ) (c := 0)
    (Y := fun j x => Real.log (∫ a, Real.exp (w j a + ∑ k, x k * φ j k a) ∂η))
    (v := ((2 * R) ^ 2 * s).toNNReal) (B := D + Real.exp (2 * c * m) * B * (c * s))
    (fun j => integrable_log_integral_exp_add_sum_mul (fun k => (hμ k).1) (hw j) (hW j) (hφ j)
      (hφs j))
    (fun j => hasSubgammaMGF_log_integral_exp_add_sum_mul_sub_integral hR (hw j) (hW j) (hφ j)
      (hs j) (Real.le_coe_toNNReal _))
    (fun j => by linarith [(abs_le.1 (hrep j)).1, hD j]) ht0 ht1 (by simp)
  simp only [Real.exp_log (hpos _ _)] at h
  refine h.trans_eq ?_
  rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_zero]
  ring

end ProbabilityTheory

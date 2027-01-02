/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.TerminalSecondMomentBound
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropySemicontinuity
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MagnetizationFieldFunctional
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldFunctionalVariation
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePath
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PartitionInvariantVariation
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldOverlapPath
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionTiltedMean
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathOrder

/-!
# The field functional at a fixed magnetization, for all partitions

The field functional `G m` at the magnetization `m ∈ (-1, 1)` and the second moments of its first
variation depend only on the path as a function, and not on the partition. So the general results
for functionals of step paths apply: the supporting inequality and concavity hold for any two step
paths, and the conjugate `S m q = sup_h (G m h + ½ ∫₀¹ h q)` is attained at `h` if `q` is the path
of the second moments of `h`. For `m = 0` the conjugate is the Ising entropy.

## Main declarations

* `SpinGlasses.magnetizationField_eq_of_ae_eq`: the field with a given magnetization does not depend
  on the partition.
* `SpinGlasses.isStepPathVariation_magnetizationFieldFunctional`: the assumptions of the general
  results.
* `SpinGlasses.stepPathConjugate_magnetizationFieldFunctional_zero`: the case `m = 0`.
* `SpinGlasses.tendsto_magnetizationFieldFunctional_sub`: continuity in the magnetization, uniformly
  for bounded paths.
* `SpinGlasses.stepPathConjugate_magnetizationFieldFunctional_eq_of_tendsto`: the conjugate at a
  limit of paths, for a fixed external field.
* `SpinGlasses.stepPathConjugate_magnetizationFieldFunctional_le_of_tendsto`: lower semicontinuity
  in the magnetization and the path.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Lemma 3.1 and Theorem 3.5 (the
  case without magnetization).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BoundedContinuousFunction

namespace SpinGlasses

variable {k k' : ℕ} {ζ ζ' h h' : ℕ → ℝ} {e m : ℝ}

/-- The recursion of `log cosh` along the path `h`, as a function of the starting point. -/
local notation "U[" k ", " ζ ", " h "]" =>
  parisiRecursion (fun x : ℝ => Real.log (Real.cosh x)) k ζ (fun p : ℕ => √(h (p + 1) - h p))

/-- The second moment at the level `p` for the recursion of `log cosh` started at `e`. -/
local notation "ρ[" k ", " ζ ", " h ", " p ", " e "]" =>
  parisiDerivSecondMoment (fun x : ℝ => Real.log (Real.cosh x)) k ζ
    (fun q : ℕ => √(h (q + 1) - h q)) p e

/-- **The field functional with a field does not depend on the partition.** -/
theorem isingFieldFunctionalWithField_eq_of_ae_eq (hh : IsStepPath k ζ h)
    (hh' : IsStepPath k' ζ' h')
    (hae : stepPath k ζ h =ᵐ[volume.restrict (Ioo 0 1)] stepPath k' ζ' h') (e : ℝ) :
    isingFieldFunctionalWithField k ζ h e = isingFieldFunctionalWithField k' ζ' h' e := by
  have hL : LipschitzWith 1 fun x => Real.log (Real.cosh (x + e)) - max (h k) (h' k') / 2 :=
    .of_dist_le_mul fun x y => by
      simpa using Real.lipschitzWith_log_cosh.dist_le_mul (x + e) (y + e)
  rw [isingFieldFunctionalWithField_eq_stepPathRecursion hh (le_max_left _ (h' k')),
    isingFieldFunctionalWithField_eq_stepPathRecursion hh' (le_max_right (h k) _)]
  exact stepPathRecursion_eq_of_ae_eq hL.continuous.measurable hL.isBigO_one_add_abs hh hh'
    (le_max_left _ _) (le_max_right _ _) hae

/-- **The field with a given magnetization does not depend on the partition.** -/
theorem magnetizationField_eq_of_ae_eq (hh : IsStepPath k ζ h) (hh' : IsStepPath k' ζ' h')
    (hae : stepPath k ζ h =ᵐ[volume.restrict (Ioo 0 1)] stepPath k' ζ' h') (m : ℝ) :
    magnetizationField k ζ h m = magnetizationField k' ζ' h' m := by
  have h1 : U[k, ζ, h] = fun e => U[k', ζ', h'] e + (h k / 2 - h' k' / 2) := funext fun e => by
    have := isingFieldFunctionalWithField_eq_of_ae_eq hh hh' hae e
    simp only [isingFieldFunctionalWithField_def] at this
    linarith
  have h2 : deriv U[k, ζ, h] = deriv U[k', ζ', h'] := by
    rw [h1]
    exact funext fun e => deriv_add_const _
  rw [magnetizationField_def, magnetizationField_def, h2]

/-- **The field functional at a given magnetization does not depend on the partition.** -/
theorem magnetizationFieldFunctional_eq_of_ae_eq (hh : IsStepPath k ζ h)
    (hh' : IsStepPath k' ζ' h')
    (hae : stepPath k ζ h =ᵐ[volume.restrict (Ioo 0 1)] stepPath k' ζ' h') (m : ℝ) :
    magnetizationFieldFunctional k ζ h m = magnetizationFieldFunctional k' ζ' h' m := by
  simp only [magnetizationFieldFunctional_def,
    isingFieldFunctionalWithField_eq_of_ae_eq hh hh' hae]

private theorem log_cosh_add_sub_differentiable (e c : ℝ) :
    Differentiable ℝ (fun x => Real.log (Real.cosh (x + e)) - c) ∧
      ∀ x, |deriv (fun x => Real.log (Real.cosh (x + e)) - c) x| ≤ 1 := by
  obtain ⟨g1, g2, -⟩ := log_cosh_sub_const_derivative_bounds c
  refine ⟨g1.comp (differentiable_id.add_const e), fun x => ?_⟩
  rw [deriv_comp_add_const (fun x => Real.log (Real.cosh x) - c) e x]
  exact g2 (x + e)

/-- **The field functional at a given magnetization** satisfies the assumptions of the general
results for functionals of step paths with any partitions. -/
theorem isStepPathVariation_magnetizationFieldFunctional (hm : m ∈ Ioo (-1) 1) :
    IsStepPathVariation (fun k ζ h => magnetizationFieldFunctional k ζ h m)
      fun k ζ h => fieldDerivSecondMomentWithField (magnetizationField k ζ h m) k ζ h where
  isOrdered k ζ K := isOrderedStepPathVariation_magnetizationFieldFunctional k ζ K hm
  eq_of_ae_eq hh hh' hae := magnetizationFieldFunctional_eq_of_ae_eq hh hh' hae m
  coeff_eq_of_ae_eq {k k' ζ ζ' h h'} hh hh' hae i j u hi hj hu hu' := by
    have he := magnetizationField_eq_of_ae_eq hh hh' hae m
    set e := magnetizationField k ζ h m
    obtain ⟨h1, h2⟩ := log_cosh_add_sub_differentiable e (max (h k) (h' k') / 2)
    simp only [fieldDerivSecondMomentWithField_def]
    rw [← he, ← stepPathDerivSecondMoment_log_cosh_add_sub hh hi (max (h k) (h' k')) e,
      ← stepPathDerivSecondMoment_log_cosh_add_sub hh' hj (max (h k) (h' k')) e]
    exact stepPathDerivSecondMoment_eq_of_ae_eq h1 h2 hh hh' (le_max_left _ _) (le_max_right _ _)
      hae hi hj hu hu'
  coeff_nonneg _ p := parisiDerivSecondMoment_nonneg _ _ _ _ _ _
  coeff_le_succ {k ζ h} _ p hp := by
    obtain ⟨h1, h2, -⟩ := log_cosh_sub_const_derivative_bounds 0
    simp only [sub_zero] at h1 h2
    exact parisiDerivSecondMoment_le_succ h1 h2 hp _ _ _

/-- Without magnetization the conjugate is the Ising entropy. -/
theorem stepPathConjugate_magnetizationFieldFunctional_zero (q : ℝ → ℝ) :
    stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h 0) q = isingEntropy q := by
  refine iSup_congr fun k => iSup_congr fun ζ => iSup_congr fun h => iSup_congr fun hh => ?_
  simp only [magnetizationFieldFunctional_zero hh]

/-! ### Continuity in the magnetization -/

/-- The infimum over the fields gives a Lipschitz bound in the magnetization. -/
theorem magnetizationFieldFunctional_sub_le (k : ℕ) (ζ h : ℕ → ℝ) {m' : ℝ} (hm : m ∈ Ioo (-1) 1)
    (hm' : m' ∈ Ioo (-1) 1) :
    magnetizationFieldFunctional k ζ h m - magnetizationFieldFunctional k ζ h m' ≤
      |magnetizationField k ζ h m'| * |m' - m| := by
  have h1 := magnetizationFieldFunctional_le k ζ h hm (magnetizationField k ζ h m')
  rw [magnetizationFieldFunctional_eq k ζ h hm', ← abs_mul]
  refine le_trans ?_ (le_abs_self _)
  linarith

/-- **Continuity in the magnetization, uniformly for bounded paths.** If `m n → m` in `(-1, 1)`,
then the difference of the field functionals at `m n` and at `m` converges to `0` along any sequence
of step paths with bounded values. -/
theorem tendsto_magnetizationFieldFunctional_sub {C : ℝ} {k : ℕ → ℕ} {ζ h : ℕ → ℕ → ℝ} {mn : ℕ → ℝ}
    (hh : ∀ n, IsStepPath (k n) (ζ n) (h n)) (hC : ∀ n, h n (k n) ≤ C) (hm : m ∈ Ioo (-1) 1)
    (hmn : ∀ n, mn n ∈ Ioo (-1) 1) (hlim : Tendsto mn atTop (𝓝 m)) :
    Tendsto (fun n => magnetizationFieldFunctional (k n) (ζ n) (h n) (mn n) -
      magnetizationFieldFunctional (k n) (ζ n) (h n) m) atTop (𝓝 0) := by
  have hpos {x : ℝ} (hx : x ∈ Ioo (-1) 1) : 0 < 1 - |x| := sub_pos.2 (abs_lt.2 hx)
  have hb {x : ℝ} (hx : x ∈ Ioo (-1) 1) (n : ℕ) :
      |magnetizationField (k n) (ζ n) (h n) x| ≤ (Real.log 2 + C / 2) / (1 - |x|) :=
    (abs_magnetizationField_le (hh n) hx).trans (div_le_div_of_nonneg_right
      (by linarith [hC n]) (hpos hx).le)
  have h0 : Tendsto (fun n => |mn n - m|) atTop (𝓝 0) := by
    simpa using (hlim.sub_const m).abs
  have hup : Tendsto (fun n => (Real.log 2 + C / 2) / (1 - |m|) * |mn n - m|) atTop (𝓝 0) := by
    simpa using h0.const_mul ((Real.log 2 + C / 2) / (1 - |m|))
  have hlo : Tendsto (fun n => -((Real.log 2 + C / 2) / (1 - |mn n|) * |mn n - m|)) atTop
      (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := Real.log 2 + C / 2)).div
      (hlim.abs.const_sub 1) (hpos hm).ne').mul h0).neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hup (fun n => ?_) fun n => ?_
  · have h1 := magnetizationFieldFunctional_sub_le (k n) (ζ n) (h n) hm (hmn n)
    have h2 := mul_le_mul_of_nonneg_right (hb (hmn n) n) (abs_nonneg (mn n - m))
    linarith
  · have h1 := magnetizationFieldFunctional_sub_le (k n) (ζ n) (h n) (hmn n) hm
    have h2 := mul_le_mul_of_nonneg_right (hb hm n) (abs_nonneg (mn n - m))
    rw [abs_sub_comm m] at h1
    linarith

/-! ### The conjugate at a limit of paths with a fixed external field -/

/-- **The magnetization at a field is bounded away from** `±1`, uniformly for bounded paths. -/
theorem sq_deriv_parisiRecursion_log_cosh_le {C : ℝ} (hh : IsStepPath k ζ h) (hC : h k ≤ C)
    (e : ℝ) : deriv U[k, ζ, h] e ^ 2 ≤ 1 - Real.exp (-C) * (1 - Real.tanh e ^ 2) := by
  obtain ⟨h1, h2, -⟩ := log_cosh_sub_const_derivative_bounds 0
  simp only [sub_zero] at h1 h2
  have hmean := (deriv_parisiRecursion h1 h2 k ζ fun p => √(h (p + 1) - h p)).2.2
  have h3 := sq_parisiRecursionMean_le h1.continuous.measurable
    (h1.lipschitzWith_of_abs_deriv_le h2).isBigO_one_add_abs (measurable_deriv _) h2 k ζ
    (fun p => √(h (p + 1) - h p)) e
  have h4 := parisiDerivSecondMoment_log_cosh_le 0 (r := k) (ζ := ζ) (fun p => √(h (p + 1) - h p))
    (fun p hp => ⟨hh.weight_nonneg hp.le, hh.weight_le_one hp.le⟩) e
  have h5 : ∑ p ∈ Finset.range k, √(h (p + 1) - h p) ^ 2 = h k := by
    rw [Finset.sum_congr rfl fun p hp => Real.sq_sqrt
      (sub_nonneg.2 (hh.value_le_succ (Finset.mem_range.1 hp))), Finset.sum_range_sub,
      hh.value_zero, sub_zero]
  have h6 : (fun x => Real.log (2 * Real.cosh (x + 0))) = fun x =>
      Real.log (Real.cosh x) + Real.log 2 := by
    funext x
    rw [Real.log_mul two_ne_zero (Real.cosh_pos _).ne', add_zero, add_comm]
  rw [hmean]
  refine h3.trans ?_
  rw [h6, parisiDerivSecondMoment_add_const h1.continuous.measurable
    (h1.lipschitzWith_of_abs_deriv_le h2).isBigO_one_add_abs] at h4
  simp only [h5, add_zero, parisiDerivSecondMoment_def, Nat.sub_self, parisiRecursion_zero] at h4
  refine h4.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hC))
    (sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2 (Real.abs_tanh_lt_one e).le))) 1)

/-- **The conjugate at a limiting spin overlap, with an external field.** Let `h n` be step paths,
let `e n → e'` be fields, and let `q n` be the paths of the second moments of `h n` with the field
`e n`. Let `p' n → p` almost everywhere with `∫ D(p' n) q n → ∫ D(p) p` for every bounded
continuous `D`, and let `h n → a(p)` almost everywhere, boundedly. If the magnetizations of `h n`
with the field `e n` converge to `m`, and the values of the field functional with the field `e n`
converge to `c`, then the conjugate at the magnetization `m` is `c - e' m + ½ ∫ a(p) p` at `p`. -/
theorem stepPathConjugate_magnetizationFieldFunctional_eq_of_tendsto {T' C c e' : ℝ} {k : ℕ → ℕ}
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 e')) {ζ h : ℕ → ℕ → ℝ} {p' : ℕ → ℝ → ℝ} {p a : ℝ → ℝ}
    (hh : ∀ n, IsStepPath (k n) (ζ n) (h n)) (hC : ∀ n, h n (k n) ≤ C) (hp : IsMonotonePath T' p)
    (hpm : ∀ n, AEMeasurable (p' n) (volume.restrict (Ioo 0 1)))
    (hlim : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun n => p' n u) atTop (𝓝 (p u)))
    (hD : ∀ D : ℝ →ᵇ ℝ, Tendsto (fun n => ∫ u in (0 : ℝ)..1, D (p' n u) *
      stepPathVariation (fieldDerivSecondMomentWithField (e n)) (k n) (ζ n) (h n) u) atTop
        (𝓝 (∫ u in (0 : ℝ)..1, D (p u) * p u))) (ha : Measurable a)
    (hH : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
      Tendsto (fun n => stepPath (k n) (ζ n) (h n) u) atTop (𝓝 (a (p u))))
    (hslope : Tendsto (fun n => deriv U[k n, ζ n, h n] (e n)) atTop (𝓝 m))
    (hc : Tendsto (fun n => isingFieldFunctionalWithField (k n) (ζ n) (h n) (e n)) atTop (𝓝 c)) :
    stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h m) p =
      ((c - e' * m + (∫ u in (0 : ℝ)..1, a (p u) * p u) / 2 : ℝ) : EReal) := by
  set mn : ℕ → ℝ := fun n => deriv U[k n, ζ n, h n] (e n) with hmn_def
  have hmn (n : ℕ) : mn n ∈ Ioo (-1) 1 := by
    rw [← range_deriv_parisiRecursion_log_cosh (k n) (ζ n) fun p => √(h n (p + 1) - h n p)]
    exact mem_range_self (e n)
  have hm : m ∈ Ioo (-1) 1 := by
    have h1 := ((((Real.continuous_tanh.tendsto e').comp he).pow 2).const_sub 1).const_mul
      (Real.exp (-C)) |>.const_sub 1
    refine abs_lt.1 ((sq_lt_one_iff_abs_lt_one m).1 ((le_of_tendsto_of_tendsto' (hslope.pow 2) h1
      fun n => sq_deriv_parisiRecursion_log_cosh_le (hh n) (hC n) (e n)).trans_lt
        (sub_lt_self 1 ?_)))
    exact mul_pos (Real.exp_pos _)
      (sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 (Real.abs_tanh_lt_one e')))
  have he' (n : ℕ) : magnetizationField (k n) (ζ n) (h n) (mn n) = e n :=
    magnetizationField_deriv _ _ _ (e n)
  have hc1 : Tendsto (fun n => magnetizationFieldFunctional (k n) (ζ n) (h n) (mn n)) atTop
      (𝓝 (c - e' * m)) := by
    simp only [magnetizationFieldFunctional_eq _ _ _ (hmn _), he']
    exact hc.sub (he.mul hslope)
  obtain ⟨h1, h2, -⟩ := log_cosh_sub_const_derivative_bounds 0
  simp only [sub_zero] at h1 h2
  refine stepPathConjugate_eq_of_tendsto (T := 1 ^ 2)
    (fun n => isStepPathVariation_magnetizationFieldFunctional (hmn n))
    (fun {k ζ g} _ => ((continuousOn_magnetizationFieldFunctional k ζ g).continuousAt
      (isOpen_Ioo.mem_nhds hm)).tendsto.comp hslope)
    hh hC (fun n i => parisiDerivSecondMoment_le h1 h2 _ _ _ _ _) hp hpm hlim
    (fun D => (hD D).congr fun n => ?_) ha hH hc1 ?_
  · simp only [stepPathVariation_def, he']
  · simpa using hc1.sub (tendsto_magnetizationFieldFunctional_sub hh hC hm hmn hslope)

/-- **The conjugate is lower semicontinuous in the magnetization and the path together.** Let the
magnetizations `m n` converge to `m' ∈ (-1, 1)`, and let the bounded monotone paths `q n` converge
to `p` almost everywhere on `(0, 1)`. If the conjugate at `m n` and `q n` is at most `c n`, and
`c n → c'`, then the conjugate at `m'` and `p` is at most `c'`. -/
theorem stepPathConjugate_magnetizationFieldFunctional_le_of_tendsto {T m' : ℝ} {m : ℕ → ℝ}
    (hm' : m' ∈ Ioo (-1) 1) (hm : Tendsto m atTop (𝓝 m')) {q : ℕ → ℝ → ℝ} {p : ℝ → ℝ}
    (hq : ∀ n, IsMonotonePath T (q n))
    (hlim : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun n => q n u) atTop (𝓝 (p u)))
    {c : ℕ → EReal} {c' : EReal} (hc : Tendsto c atTop (𝓝 c')) (h : ∀ᶠ n in atTop,
      stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h (m n)) (q n) ≤ c n) :
    stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h m') p ≤ c' :=
  stepPathConjugate_le_of_ae_tendsto (Ln := fun n k ζ h => magnetizationFieldFunctional k ζ h (m n))
    (fun {k ζ g} _ => ((continuousOn_magnetizationFieldFunctional k ζ g).continuousAt
      (isOpen_Ioo.mem_nhds hm')).tendsto.comp hm) hq hlim hc h

/-! ### The conjugate at a constant path -/

/-- The constant field path `c`. -/
local macro "κ[" c:term "]" : term => `(fun p : ℕ => if p = 0 then (0 : ℝ) else $c)

/-- The recursion of `log cosh` along the constant field path `r`, and its slope. -/
private theorem parisiRecursion_log_cosh_const (r e : ℝ) :
    parisiRecursion (fun x => Real.log (Real.cosh x)) 1 (fun p => p)
        (fun p => √(κ[r] (p + 1) - κ[r] p)) e =
      ∫ z, Real.log (Real.cosh (e + √r * z)) ∂gaussianReal 0 1 ∧
    deriv (parisiRecursion (fun x => Real.log (Real.cosh x)) 1 (fun p => p)
        (fun p => √(κ[r] (p + 1) - κ[r] p))) e =
      ∫ z, Real.tanh (e + √r * z) ∂gaussianReal 0 1 := by
  obtain ⟨h1, h2, -⟩ := log_cosh_sub_const_derivative_bounds 0
  simp only [sub_zero] at h1 h2
  constructor
  · simp [parisiRecursion_succ, parisiRecursion_zero]
  · rw [(deriv_parisiRecursion h1 h2 1 _ _).2.2, parisiRecursionMean_succ]
    simp [parisiRecursionMean_zero, parisiRecursion_zero, Real.deriv_log_cosh]

/-- **The conjugate of the field functional at a constant path.** Let `m` and `s` be the means of
`tanh (e + √r Z)` and of its square, for a standard Gaussian variable `Z`. Then the constant field
path `r` with the external field `e` is optimal for the magnetization `m` and the constant path
`s`. -/
theorem stepPathConjugate_magnetizationFieldFunctional_const {r e m s : ℝ} (hr : 0 ≤ r)
    (hm : ∫ z, Real.tanh (e + √r * z) ∂gaussianReal 0 1 = m)
    (hs : ∫ z, Real.tanh (e + √r * z) ^ 2 ∂gaussianReal 0 1 = s) :
    stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h m) (fun _ => s) =
      ((∫ z, Real.log (Real.cosh (e + √r * z)) ∂gaussianReal 0 1 - e * m - r * (1 - s) / 2 : ℝ) :
        EReal) := by
  obtain ⟨h1, h2⟩ := parisiRecursion_log_cosh_const r e
  have he : magnetizationField 1 (fun p => p) κ[r] m = e := by
    rw [← hm, ← h2]
    exact magnetizationField_deriv _ _ _ _
  have hm1 : m ∈ Ioo (-1) 1 := by
    rw [← hm, ← h2, ← range_deriv_parisiRecursion_log_cosh 1 (fun p => p)
      (fun p => √(κ[r] (p + 1) - κ[r] p))]
    exact mem_range_self e
  have H := isStepPathVariation_magnetizationFieldFunctional hm1
  have hh := isStepPath_const hr
  have hρ {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) : stepPathVariation (fun k ζ h =>
      fieldDerivSecondMomentWithField (magnetizationField k ζ h m) k ζ h) 1 (fun p => p) κ[r] u
        = s := by
    rw [H.stepPathVariation_of_mem_Ico hh zero_lt_one (by simpa using hu), he, ← hs]
    simp [fieldDerivSecondMomentWithField_def, parisiDerivSecondMoment_def,
      parisiRecursionMean_succ, parisiRecursionMean_zero, parisiRecursion_zero,
      Real.deriv_log_cosh]
  have h := H.stepPathConjugate_eq hh
  rw [integral_congr_of_eqOn_Ico (g' := fun _ => r * s) (fun u hu => by
    rw [stepPath_const r hu.1, hρ hu]) (left_mem_Icc.2 zero_le_one)] at h
  rw [magnetizationFieldFunctional_eq _ _ _ hm1, he, isingFieldFunctionalWithField_def, h1] at h
  rw [stepPathConjugate_congr_ae _ ((ae_restrict_mem measurableSet_Ioo).mono fun u hu =>
    (hρ ⟨hu.1.le, hu.2⟩).symm), h]
  congr 1
  simp only [one_ne_zero, ite_false, intervalIntegral.integral_const, sub_zero, one_smul]
  ring

end SpinGlasses

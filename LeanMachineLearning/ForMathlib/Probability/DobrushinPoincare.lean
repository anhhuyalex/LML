/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.DoublingSequence
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TotalVariationOscillation
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.PiCoordinatewiseLipschitz
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.NeumannSeries
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative
import TauCeti.Probability.Moments.Variance

/-!
# The Poincaré inequality for weakly dependent random variables

Let `μ` be a probability measure on a finite product `∏ i, S i` of measurable spaces and let `κ i x`
be the conditional law of the coordinate `i` given the other coordinates of `x`. If a change of the
coordinate `j` of `x` moves `κ i x` by at most `C i j` in total variation (Dobrushin's influence
coefficients), then
`(1 - ρ(C)) Var f ≤ ∑ i, 𝔼 Var (f | all coordinates but i)`,
where `ρ(C)` is the spectral radius. For independent coordinates `C = 0`, and this is the
Efron–Stein inequality.

Let `T f = ∑ i, 𝔼 (f | all coordinates but i)`. The operator `T` is symmetric in `L²(μ)`, and it
acts on the vector of the oscillations of `f` in the coordinates by the matrix `(n - 1) + C`. So
`∫ f T ^ m f` is at most `K r ^ m` if `f` is bounded with mean zero and `r > n - 1 + ρ(C)`. The
constant `K` disappears for `m = 1`, because `T` is symmetric. No semigroup is needed.

The spaces `S i` are arbitrary. The total variation distance of Tau Ceti is `2 sup |μ A - ν A|`,
which explains the factor two in the hypothesis.

## Main results

* `ProbabilityTheory.one_sub_mul_variance_le_sum_integral_variance`: the inequality for a weighted
  bound `∑ i, v i * C i j ≤ r * v j` on the influences.
* `ProbabilityTheory.one_sub_spectralRadius_mul_variance_le_sum_integral_variance`: the inequality
  with the spectral radius.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 2.10.
-/

public section

open MeasureTheory Function Filter Finset
open scoped Matrix Topology

namespace ProbabilityTheory

variable {ι : Type*} [DecidableEq ι] {S : ι → Type*} [∀ i, MeasurableSpace (S i)]
  {κ : ∀ i, Kernel (∀ j, S j) (S i)}

private lemma abs_integral_le_of_abs_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {h : α → ℝ} {c : ℝ} (hc : ∀ x, |h x| ≤ c) : |∫ x, h x ∂ν| ≤ c := by
  simpa using norm_integral_le_of_norm_le_const (μ := ν) (f := h) (.of_forall hc)

/-- The mean of `f` after the coordinate `i` has been drawn again from `κ i`. -/
private noncomputable def resample (κ : ∀ i, Kernel (∀ j, S j) (S i)) (i : ι)
    (f : (∀ j, S j) → ℝ) (x : ∀ j, S j) : ℝ :=
  ∫ s, f (update x i s) ∂κ i x

/-- The sum over the coordinates of the means after one coordinate has been drawn again. -/
private noncomputable def resampleSum [Fintype ι] (κ : ∀ i, Kernel (∀ j, S j) (S i))
    (f : (∀ j, S j) → ℝ) (x : ∀ j, S j) : ℝ :=
  ∑ i, resample κ i f x

private lemma measurable_update_prod (i : ι) :
    Measurable fun p : (∀ j, S j) × S i => update p.1 i p.2 :=
  measurable_update'

section Resample

variable [∀ i, IsMarkovKernel (κ i)] {f g : (∀ j, S j) → ℝ} {B : ℝ}

private lemma measurable_resample (hf : Measurable f) (i : ι) : Measurable (resample κ i f) :=
  ((hf.comp (measurable_update_prod i)).stronglyMeasurable.integral_kernel_prod_right'
    (κ := κ i)).measurable

private lemma abs_resample_le (hB : ∀ x, |f x| ≤ B) (i : ι) (x : ∀ j, S j) :
    |resample κ i f x| ≤ B :=
  abs_integral_le_of_abs_le fun _ => hB _

private lemma measurable_resampleSum [Fintype ι] (hf : Measurable f) :
    Measurable (resampleSum κ f) :=
  Finset.measurable_fun_sum _ fun i _ => measurable_resample hf i

private lemma abs_resampleSum_le [Fintype ι] (hB : ∀ x, |f x| ≤ B) (x : ∀ j, S j) :
    |resampleSum κ f x| ≤ Fintype.card ι * B := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => abs_resample_le hB i x).trans_eq ?_)
  simp

omit [∀ i, IsMarkovKernel (κ i)] in
private lemma resample_update (hκ : ∀ i x s, κ i (update x i s) = κ i x) (i : ι) (x : ∀ j, S j)
    (s : S i) : resample κ i f (update x i s) = resample κ i f x := by
  simp [resample, hκ]

end Resample

section Stationary

variable [∀ i, IsMarkovKernel (κ i)] {μ : Measure (∀ j, S j)} [IsProbabilityMeasure μ]
  {f g : (∀ j, S j) → ℝ} {A B : ℝ}

private lemma integral_resample (hμ : ∀ i, (μ ⊗ₘ κ i).map (fun p => update p.1 i p.2) = μ)
    (hf : Integrable f μ) (i : ι) : ∫ x, resample κ i f x ∂μ = ∫ x, f x ∂μ := by
  have hm := measurable_update_prod (S := S) i
  have hf' : Integrable (fun p => f (update p.1 i p.2)) (μ ⊗ₘ κ i) :=
    Integrable.comp_measurable (g := f) (by rwa [hμ i]) hm
  refine (Measure.integral_compProd hf').symm.trans ?_
  rw [← integral_map (f := f) hm.aemeasurable (by rw [hμ i]; exact hf.aestronglyMeasurable), hμ i]

omit [DecidableEq ι] in
private lemma integrable_of_abs_le (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) : Integrable f μ :=
  .of_bound hf.aestronglyMeasurable B (.of_forall hB)

omit [DecidableEq ι] [∀ i, MeasurableSpace (S i)] in
private lemma abs_mul_le (hA : ∀ x, |f x| ≤ A) (hB : ∀ x, |g x| ≤ B) (x : ∀ j, S j) :
    |f x * g x| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul (hA x) (hB x) (abs_nonneg _) ((abs_nonneg _).trans (hA x))

private lemma integral_mul_resample (hκ : ∀ i x s, κ i (update x i s) = κ i x)
    (hμ : ∀ i, (μ ⊗ₘ κ i).map (fun p => update p.1 i p.2) = μ)
    (hf : Measurable f) (hA : ∀ x, |f x| ≤ A) (hg : Measurable g) (hB : ∀ x, |g x| ≤ B) (i : ι) :
    ∫ x, f x * resample κ i g x ∂μ = ∫ x, resample κ i f x * resample κ i g x ∂μ := by
  have hint : Integrable (fun x => f x * resample κ i g x) μ :=
    integrable_of_abs_le (hf.mul (measurable_resample hg i)) (abs_mul_le hA (abs_resample_le hB i))
  rw [← integral_resample hμ hint i]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [resample, update_idem, hκ]
  exact integral_mul_const _ _

private lemma integral_mul_resampleSum_comm [Fintype ι] (hκ : ∀ i x s, κ i (update x i s) = κ i x)
    (hμ : ∀ i, (μ ⊗ₘ κ i).map (fun p => update p.1 i p.2) = μ)
    (hf : Measurable f) (hA : ∀ x, |f x| ≤ A) (hg : Measurable g) (hB : ∀ x, |g x| ≤ B) :
    ∫ x, f x * resampleSum κ g x ∂μ = ∫ x, resampleSum κ f x * g x ∂μ := by
  simp only [resampleSum, mul_sum, sum_mul]
  have h1 (i : ι) : Integrable (fun x => f x * resample κ i g x) μ :=
    integrable_of_abs_le (hf.mul (measurable_resample hg i)) (abs_mul_le hA (abs_resample_le hB i))
  have h2 (i : ι) : Integrable (fun x => resample κ i f x * g x) μ :=
    integrable_of_abs_le ((measurable_resample hf i).mul hg) (abs_mul_le (abs_resample_le hA i) hB)
  rw [integral_finsetSum _ fun i _ => h1 i, integral_finsetSum _ fun i _ => h2 i]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_mul_resample hκ hμ hf hA hg hB]
  simp_rw [mul_comm (resample κ i f _)]
  exact (integral_mul_resample hκ hμ hg hB hf hA i).symm

/-- The average variance in the coordinate `i` is the difference of two second moments. -/
private lemma integral_variance_update (hκ : ∀ i x s, κ i (update x i s) = κ i x)
    (hμ : ∀ i, (μ ⊗ₘ κ i).map (fun p => update p.1 i p.2) = μ)
    (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (i : ι) :
    ∫ x, Var[fun s => f (update x i s); κ i x] ∂μ =
      ∫ x, f x ^ 2 ∂μ - ∫ x, f x * resample κ i f x ∂μ := by
  have hf2 : Measurable fun x => f x ^ 2 := hf.pow_const 2
  have hB2 (x : ∀ j, S j) : |f x ^ 2| ≤ B * B := by
    simpa [sq] using abs_mul_le hB hB x
  have hvar (x : ∀ j, S j) : Var[fun s => f (update x i s); κ i x] =
      resample κ i (fun y => f y ^ 2) x - resample κ i f x * resample κ i f x := by
    have hL : MemLp (fun s => f (update x i s)) 2 (κ i x) :=
      .of_bound (hf.comp (measurable_update x)).aestronglyMeasurable B (.of_forall fun s => hB _)
    rw [variance_eq_sub hL, sq (∫ s, f (update x i s) ∂κ i x)]
    rfl
  have h1 : Integrable (resample κ i fun y => f y ^ 2) μ :=
    integrable_of_abs_le (measurable_resample hf2 i) (abs_resample_le hB2 i)
  have h2 : Integrable (fun x => resample κ i f x * resample κ i f x) μ :=
    integrable_of_abs_le ((measurable_resample hf i).mul (measurable_resample hf i))
      (abs_mul_le (abs_resample_le hB i) (abs_resample_le hB i))
  simp_rw [hvar]
  rw [integral_sub h1 h2, integral_resample hμ (integrable_of_abs_le hf2 hB2),
    ← integral_mul_resample hκ hμ hf hB hf hB]

end Stationary

section Oscillation

variable [∀ i, IsMarkovKernel (κ i)] {f : (∀ j, S j) → ℝ} {B : ℝ} {C : Matrix ι ι ℝ} {d : ι → ℝ}

/-- The oscillation of a resampled mean in the coordinate `j`. -/
private lemma abs_resample_update_sub_le
    (hC : ∀ i j x s, tvDist (κ i (update x j s)) (κ i x) ≤ 2 * C i j)
    (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hd : ∀ j x s, |f (update x j s) - f x| ≤ d j)
    {i j : ι} (hij : i ≠ j) (x : ∀ j, S j) (s : S j) :
    |resample κ i f (update x j s) - resample κ i f x| ≤ d j + d i * C i j := by
  have hmeas (y : ∀ j, S j) (ν : Measure (S i)) :
      AEStronglyMeasurable (fun t => f (update y i t)) ν :=
    (hf.comp (measurable_update y)).aestronglyMeasurable
  have hint (y : ∀ j, S j) (ν : Measure (S i)) [IsFiniteMeasure ν] :
      Integrable (fun t => f (update y i t)) ν := .of_bound (hmeas y ν) B (.of_forall fun t => hB _)
  have h1 : |∫ t, f (update (update x j s) i t) ∂κ i (update x j s) -
      ∫ t, f (update x i t) ∂κ i (update x j s)| ≤ d j := by
    rw [← integral_sub (hint _ _) (hint _ _)]
    refine abs_integral_le_of_abs_le fun t => ?_
    rw [update_comm hij.symm]
    exact hd j _ s
  have hosc (t t' : S i) : |f (update x i t) - f (update x i t')| ≤ d i := by
    simpa using hd i (update x i t') t
  have h2 := abs_integral_sub_integral_le_mul_tvDist_of_abs_sub_le (μ := κ i (update x j s))
    (ν := κ i x) (by simp) (hmeas x _) (hmeas x _) hosc
  have h3 : d i * (tvDist (κ i (update x j s)) (κ i x) / 2) ≤ d i * C i j := by
    refine mul_le_mul_of_nonneg_left (by linarith [hC i j x s]) ?_
    exact (abs_nonneg _).trans (hd i x (x i))
  exact (abs_sub_le _ _ _).trans (add_le_add h1 (h2.trans h3))

/-- The oscillations of `resampleSum κ f` if those of `f` are at most `D * v`. -/
private lemma abs_resampleSum_update_sub_le [Fintype ι] (hκ : ∀ i x s, κ i (update x i s) = κ i x)
    (hC : ∀ i j x s, tvDist (κ i (update x j s)) (κ i x) ≤ 2 * C i j)
    {v : ι → ℝ} {r D : ℝ} (hv : ∀ j, 0 < v j) (hr : ∀ j, ∑ i, v i * C i j ≤ r * v j) (hD : 0 ≤ D)
    (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hd : ∀ j x s, |f (update x j s) - f x| ≤ D * v j) (j : ι) (x : ∀ j, S j) (s : S j) :
    |resampleSum κ f (update x j s) - resampleSum κ f x| ≤
      D * (Fintype.card ι - 1 + r) * v j := by
  have hC0 (i : ι) : 0 ≤ C i j := by linarith [tvDist_nonneg.trans (hC i j x s)]
  have hterm (i : ι) : |resample κ i f (update x j s) - resample κ i f x| ≤
      (if i = j then 0 else D * v j) + D * v i * C i j := by
    split_ifs with hij
    · subst hij
      rw [resample_update hκ, sub_self, abs_zero, zero_add]
      exact mul_nonneg (mul_nonneg hD (hv i).le) (hC0 i)
    · exact abs_resample_update_sub_le hC hf hB hd hij x s
  rw [resampleSum, resampleSum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hterm i).trans ?_)
  have hcard : ∑ i, (if i = j then 0 else D * v j) = (Fintype.card ι - 1) * (D * v j) := by
    have h (i : ι) : (if i = j then 0 else D * v j) = D * v j - if i = j then D * v j else 0 := by
      split_ifs <;> simp
    simp [h, sub_mul]
  have hsum : ∑ i, D * v i * C i j = D * ∑ i, v i * C i j := by simp [mul_sum, mul_assoc]
  rw [sum_add_distrib, hcard, hsum]
  nlinarith [mul_le_mul_of_nonneg_left (hr j) hD]

end Oscillation

section Iterate

variable [Fintype ι] [∀ i, IsMarkovKernel (κ i)] {μ : Measure (∀ j, S j)} [IsProbabilityMeasure μ]
  {C : Matrix ι ι ℝ} {v : ι → ℝ} {r A D : ℝ} {g : (∀ j, S j) → ℝ}

private lemma measurable_iterate_resampleSum (hg : Measurable g) (m : ℕ) :
    Measurable ((resampleSum κ)^[m] g) := by
  induction m with
  | zero => exact hg
  | succ m ih => simpa only [iterate_succ_apply'] using measurable_resampleSum ih

private lemma exists_abs_iterate_resampleSum_le (hA : ∀ x, |g x| ≤ A) (m : ℕ) :
    ∃ A', ∀ x, |(resampleSum κ)^[m] g x| ≤ A' := by
  induction m with
  | zero => exact ⟨A, hA⟩
  | succ m ih =>
    obtain ⟨A', hA'⟩ := ih
    exact ⟨_, fun x => by simpa only [iterate_succ_apply'] using abs_resampleSum_le hA' x⟩

private lemma integral_iterate_resampleSum_eq_zero
    (hμ : ∀ i, (μ ⊗ₘ κ i).map (fun p => update p.1 i p.2) = μ)
    (hg : Measurable g) (hA : ∀ x, |g x| ≤ A) (h0 : ∫ x, g x ∂μ = 0) (m : ℕ) :
    ∫ x, (resampleSum κ)^[m] g x ∂μ = 0 := by
  induction m with
  | zero => exact h0
  | succ m ih =>
    obtain ⟨A', hA'⟩ := exists_abs_iterate_resampleSum_le (κ := κ) hA m
    have hm := measurable_iterate_resampleSum (κ := κ) hg m
    simp only [iterate_succ_apply', resampleSum]
    rw [integral_finsetSum _ fun i _ => integrable_of_abs_le (measurable_resample hm i)
      (abs_resample_le hA' i)]
    simp [integral_resample hμ (integrable_of_abs_le hm hA'), ih]

/-- Moments of the powers of the symmetric operator `resampleSum κ` depend on the total power. -/
private lemma integral_iterate_mul_iterate (hκ : ∀ i x s, κ i (update x i s) = κ i x)
    (hμ : ∀ i, (μ ⊗ₘ κ i).map (fun p => update p.1 i p.2) = μ)
    (hg : Measurable g) (hA : ∀ x, |g x| ≤ A) (k l : ℕ) :
    ∫ x, (resampleSum κ)^[k] g x * (resampleSum κ)^[l] g x ∂μ =
      ∫ x, g x * (resampleSum κ)^[k + l] g x ∂μ := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    obtain ⟨A₁, h₁⟩ := exists_abs_iterate_resampleSum_le (κ := κ) hA k
    obtain ⟨A₂, h₂⟩ := exists_abs_iterate_resampleSum_le (κ := κ) hA l
    have hkl : k + 1 + l = k + (l + 1) := by ring
    rw [hkl, ← ih, iterate_succ_apply', iterate_succ_apply']
    exact (integral_mul_resampleSum_comm hκ hμ (measurable_iterate_resampleSum hg k) h₁
      (measurable_iterate_resampleSum hg l) h₂).symm

private lemma abs_iterate_resampleSum_update_sub_le (hκ : ∀ i x s, κ i (update x i s) = κ i x)
    (hC : ∀ i j x s, tvDist (κ i (update x j s)) (κ i x) ≤ 2 * C i j)
    (hv : ∀ j, 0 < v j) (hr : ∀ j, ∑ i, v i * C i j ≤ r * v j) (hD : 0 ≤ D)
    (hq : 0 ≤ Fintype.card ι - 1 + r) (hg : Measurable g) (hA : ∀ x, |g x| ≤ A)
    (hd : ∀ j x s, |g (update x j s) - g x| ≤ D * v j) (m : ℕ) (j : ι) (x : ∀ j, S j) (s : S j) :
    |(resampleSum κ)^[m] g (update x j s) - (resampleSum κ)^[m] g x| ≤
      D * (Fintype.card ι - 1 + r) ^ m * v j := by
  induction m generalizing j x s with
  | zero => simpa using hd j x s
  | succ m ih =>
    obtain ⟨A', hA'⟩ := exists_abs_iterate_resampleSum_le (κ := κ) hA m
    rw [iterate_succ_apply', pow_succ, ← mul_assoc]
    exact abs_resampleSum_update_sub_le hκ hC hv hr (mul_nonneg hD (pow_nonneg hq m))
      (measurable_iterate_resampleSum hg m) hA' ih j x s

/-- The powers of `resampleSum κ` decay geometrically on bounded functions of mean zero. -/
private lemma abs_iterate_resampleSum_le (hκ : ∀ i x s, κ i (update x i s) = κ i x)
    (hμ : ∀ i, (μ ⊗ₘ κ i).map (fun p => update p.1 i p.2) = μ)
    (hC : ∀ i j x s, tvDist (κ i (update x j s)) (κ i x) ≤ 2 * C i j)
    (hv : ∀ j, 0 < v j) (hr : ∀ j, ∑ i, v i * C i j ≤ r * v j) (hD : 0 ≤ D)
    (hq : 0 ≤ Fintype.card ι - 1 + r) (hg : Measurable g) (hA : ∀ x, |g x| ≤ A)
    (hd : ∀ j x s, |g (update x j s) - g x| ≤ D * v j) (h0 : ∫ x, g x ∂μ = 0) (m : ℕ)
    (x : ∀ j, S j) :
    |(resampleSum κ)^[m] g x| ≤ D * (∑ j, v j) * (Fintype.card ι - 1 + r) ^ m := by
  set h := (resampleSum κ)^[m] g
  obtain ⟨A', hA'⟩ := exists_abs_iterate_resampleSum_le (κ := κ) hA m
  have hint : Integrable h μ := integrable_of_abs_le (measurable_iterate_resampleSum hg m) hA'
  have hosc (y : ∀ j, S j) : ‖h x - h y‖ ≤ D * (∑ j, v j) * (Fintype.card ι - 1 + r) ^ m := by
    refine (dist_le_sum_of_dist_update_le_cost (s := fun _ => Set.univ) (f := h)
      (c := fun j _ _ => D * (Fintype.card ι - 1 + r) ^ m * v j) (fun z _ j s _ => ?_)
      (fun _ => trivial) fun _ => trivial).trans_eq ?_
    · rw [dist_comm]
      exact abs_iterate_resampleSum_update_sub_le hκ hC hv hr hD hq hg hA hd m j z s
    · rw [← mul_sum]
      ring
  have hmean : h x = ∫ y, (h x - h y) ∂μ := by
    rw [integral_sub (integrable_const _) hint,
      integral_iterate_resampleSum_eq_zero hμ hg hA h0]
    simp
  rw [hmean]
  exact abs_integral_le_of_abs_le hosc

end Iterate

section Poincare

variable [Fintype ι] [∀ i, IsMarkovKernel (κ i)] {μ : Measure (∀ j, S j)} [IsProbabilityMeasure μ]
  {C : Matrix ι ι ℝ} {v : ι → ℝ} {r B : ℝ} {f : (∀ j, S j) → ℝ}

/-- The first moment of `resampleSum κ` on a bounded function of mean zero. -/
private lemma integral_mul_resampleSum_le [Nonempty ι]
    (hκ : ∀ i x s, κ i (update x i s) = κ i x)
    (hμ : ∀ i, (μ ⊗ₘ κ i).map (fun p => update p.1 i p.2) = μ)
    (hC : ∀ i j x s, tvDist (κ i (update x j s)) (κ i x) ≤ 2 * C i j)
    (hv : ∀ j, 0 < v j) (hr : ∀ j, ∑ i, v i * C i j ≤ r * v j)
    (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (h0 : ∫ x, f x ∂μ = 0) :
    ∫ x, f x * resampleSum κ f x ∂μ ≤ (Fintype.card ι - 1 + r) * ∫ x, f x ^ 2 ∂μ := by
  obtain ⟨x₀⟩ := μ.nonempty_of_neZero
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x₀)
  have hC0 (i j : ι) : 0 ≤ C i j := by linarith [tvDist_nonneg.trans (hC i j x₀ (x₀ j))]
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hr0 : 0 ≤ r := nonneg_of_mul_nonneg_left
    ((sum_nonneg fun i _ => mul_nonneg (hv i).le (hC0 i j₀)).trans (hr j₀)) (hv j₀)
  have hq : (0 : ℝ) ≤ Fintype.card ι - 1 + r := by
    have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
    linarith
  set D := ∑ j, 2 * B / v j
  have hD0 (j : ι) : 0 ≤ 2 * B / v j := div_nonneg (by linarith) (hv j).le
  have hd (j : ι) (x : ∀ j, S j) (s : S j) : |f (update x j s) - f x| ≤ D * v j := by
    refine ((abs_sub _ _).trans (add_le_add (hB _) (hB x))).trans ?_
    rw [← two_mul, ← div_le_iff₀ (hv j)]
    exact single_le_sum (fun j _ => hD0 j) (mem_univ j)
  have hdecay := abs_iterate_resampleSum_le hκ hμ hC hv hr (sum_nonneg fun j _ => hD0 j) hq hf hB
    hd h0
  have hL {g : (∀ j, S j) → ℝ} {A : ℝ} (hg : Measurable g) (hA : ∀ x, |g x| ≤ A) : MemLp g 2 μ :=
    .of_bound hg.aestronglyMeasurable A (.of_forall hA)
  refine Real.le_mul_of_sq_le_mul_two_mul (a := fun m => ∫ x, f x * (resampleSum κ)^[m] f x ∂μ)
    (K := B * (D * ∑ j, v j)) (integral_nonneg fun x => sq_nonneg _) hq (fun m => ?_) fun m => ?_
  · obtain ⟨A, hA⟩ := exists_abs_iterate_resampleSum_le (κ := κ) hB m
    have h := sq_integral_inner_le_integral_norm_sq_mul_integral_norm_sq
      (hL (measurable_iterate_resampleSum hf m) hA) (hL hf hB)
    have h2 := integral_iterate_mul_iterate hκ hμ hf hB m m
    simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial] at h
    simp only [← sq] at h2
    rwa [h2, ← two_mul, mul_comm] at h
  · refine (le_abs_self _).trans ?_
    rw [mul_assoc]
    exact abs_integral_le_of_abs_le (abs_mul_le hB (hdecay m))

/-- The inequality for bounded functions. -/
private lemma one_sub_mul_variance_le_of_abs_le (hκ : ∀ i x s, κ i (update x i s) = κ i x)
    (hμ : ∀ i, (μ ⊗ₘ κ i).map (fun p => update p.1 i p.2) = μ)
    (hC : ∀ i j x s, tvDist (κ i (update x j s)) (κ i x) ≤ 2 * C i j)
    (hv : ∀ j, 0 < v j) (hr : ∀ j, ∑ i, v i * C i j ≤ r * v j)
    (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) :
    (1 - r) * Var[f; μ] ≤ ∑ i, ∫ x, Var[fun s => f (update x i s); κ i x] ∂μ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hconst : f = fun _ => f default := funext fun x => congrArg f (Subsingleton.elim _ _)
    rw [hconst, variance_eq_integral aemeasurable_const]
    simp
  set g : (∀ j, S j) → ℝ := fun x => f x - ∫ y, f y ∂μ
  have hg : Measurable g := hf.sub_const _
  have hgB (x : ∀ j, S j) : |g x| ≤ B + |∫ y, f y ∂μ| :=
    (abs_sub _ _).trans (add_le_add (hB x) le_rfl)
  have hg0 : ∫ x, g x ∂μ = 0 := by
    rw [integral_sub (integrable_of_abs_le hf hB) (integrable_const _)]
    simp
  have hvarg : Var[f; μ] = ∫ x, g x ^ 2 ∂μ := variance_eq_integral hf.aemeasurable
  have hvar (i : ι) : ∫ x, Var[fun s => f (update x i s); κ i x] ∂μ =
      ∫ x, g x ^ 2 ∂μ - ∫ x, g x * resample κ i g x ∂μ := by
    rw [← integral_variance_update hκ hμ hg hgB i]
    refine integral_congr_ae (.of_forall fun x => ?_)
    exact (variance_sub_const (hf.comp (measurable_update x)).aestronglyMeasurable _).symm
  have hsum : ∫ x, g x * resampleSum κ g x ∂μ = ∑ i, ∫ x, g x * resample κ i g x ∂μ := by
    simp only [resampleSum, mul_sum]
    exact integral_finsetSum _ fun i _ => integrable_of_abs_le (hg.mul (measurable_resample hg i))
      (abs_mul_le hgB (abs_resample_le hgB i))
  have h := integral_mul_resampleSum_le hκ hμ hC hv hr hg hgB hg0
  simp only [hvar, sum_sub_distrib, ← hsum, hvarg, sum_const, card_univ, nsmul_eq_mul]
  linarith

/-- Cutting off a square-integrable function at height `n` does not change its variance in the
limit. -/
private lemma tendsto_variance_clamp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) :
    Tendsto (fun n : ℕ => Var[fun ω => max (-(n : ℝ)) (min n (X ω)); P]) atTop (𝓝 Var[X; P]) := by
  have hm (n : ℕ) : AEStronglyMeasurable (fun ω => max (-(n : ℝ)) (min n (X ω))) P :=
    (continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable
      hX.aestronglyMeasurable
  have hle (n : ℕ) (ω : Ω) : |max (-(n : ℝ)) (min n (X ω))| ≤ |X ω| := by
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    rcases abs_cases (X ω) with h | h <;> rw [abs_le] <;> constructor <;>
      simp only [le_max_iff, max_le_iff, le_min_iff, min_le_iff] <;> grind
  have hlim (ω : Ω) : Tendsto (fun n : ℕ => max (-(n : ℝ)) (min n (X ω))) atTop (𝓝 (X ω)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈|X ω|⌉₊] with n hn
    have h := abs_le.1 ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))
    rw [min_eq_right h.2, max_eq_right h.1]
  have hL (n : ℕ) : MemLp (fun ω => max (-(n : ℝ)) (min n (X ω))) 2 P :=
    hX.mono (hm n) (.of_forall (hle n))
  rw [variance_eq_sub hX]
  simp_rw [fun n => variance_eq_sub (hL n)]
  refine (tendsto_integral_of_dominated_convergence _ (fun n => (hm n).pow 2) hX.integrable_sq
    (fun n => .of_forall fun ω => ?_) (.of_forall fun ω => (hlim ω).pow 2)).sub
    ((tendsto_integral_of_dominated_convergence _ hm (hX.integrable one_le_two).abs
      (fun n => .of_forall (hle n)) (.of_forall hlim)).pow 2)
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hle n ω) 2

/-- **The Poincaré inequality for weakly dependent random variables**, with weights. Let `κ i x` be
the conditional law of the coordinate `i` given the other coordinates of `x`, for the probability
measure `μ` on a finite product. If a change of the coordinate `j` changes `κ i` by at most `C i j`
in total variation, and `∑ i, v i * C i j ≤ r * v j` for positive weights `v`, then `(1 - r) Var f`
is at most the sum of the average conditional variances of `f` in one coordinate. -/
theorem one_sub_mul_variance_le_sum_integral_variance
    (hκ : ∀ i x s, κ i (update x i s) = κ i x)
    (hμ : ∀ i, (μ ⊗ₘ κ i).map (fun p => update p.1 i p.2) = μ)
    (hC : ∀ i j x s, tvDist (κ i (update x j s)) (κ i x) ≤ 2 * C i j)
    (hv : ∀ j, 0 < v j) (hr : ∀ j, ∑ i, v i * C i j ≤ r * v j)
    (hf : Measurable f) (hL : MemLp f 2 μ) :
    (1 - r) * Var[f; μ] ≤ ∑ i, ∫ x, Var[fun s => f (update x i s); κ i x] ∂μ := by
  have hφ (n : ℕ) : LipschitzWith 1 fun t : ℝ => max (-(n : ℝ)) (min n t) :=
    (LipschitzWith.id.const_min _).const_max _
  refine le_of_tendsto ((tendsto_variance_clamp hL).const_mul (1 - r)) (.of_forall fun n => ?_)
  have hbound (x : ∀ j, S j) : |max (-(n : ℝ)) (min n (f x))| ≤ n :=
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith [n.cast_nonneg (α := ℝ)]) (min_le_left _ _)⟩
  refine (one_sub_mul_variance_le_of_abs_le hκ hμ hC hv hr
    ((hφ n).continuous.measurable.comp hf) hbound).trans (sum_le_sum fun i _ => ?_)
  have hm := measurable_update_prod (S := S) i
  have hL2 : MemLp (fun p => f (update p.1 i p.2)) 2 (μ ⊗ₘ κ i) :=
    MemLp.comp_measurePreserving (g := f) hL ⟨hm, hμ i⟩
  have hsec := (Measure.integrable_compProd_iff hL2.integrable_sq.aestronglyMeasurable).1
    hL2.integrable_sq
  have hsecL : ∀ᵐ x ∂μ, MemLp (fun s => f (update x i s)) 2 (κ i x) := by
    filter_upwards [hsec.1] with x hx
    exact (memLp_two_iff_integrable_sq (hf.comp (measurable_update x)).aestronglyMeasurable).2 hx
  have hsm : StronglyMeasurable fun x => ∫ s, f (update x i s) ∂κ i x :=
    (hf.comp hm).stronglyMeasurable.integral_kernel_prod_right'
  have hvar : ∀ᵐ x ∂μ, Var[fun s => f (update x i s); κ i x] =
      ∫ s, f (update x i s) ^ 2 ∂κ i x - (∫ s, f (update x i s) ∂κ i x) ^ 2 := by
    filter_upwards [hsecL] with x hx using variance_eq_sub hx
  have hint : Integrable (fun x => Var[fun s => f (update x i s); κ i x]) μ := by
    have h2 : Integrable (fun x => ∫ s, f (update x i s) ^ 2 ∂κ i x) μ := by simpa using hsec.2
    refine h2.mono' ((h2.aestronglyMeasurable.sub (hsm.pow 2).aestronglyMeasurable).congr
      (hvar.mono fun x hx => hx.symm)) ?_
    filter_upwards [hvar] with x hx
    rw [Real.norm_of_nonneg (variance_nonneg _ _), hx]
    exact sub_le_self _ (sq_nonneg _)
  refine integral_mono_of_nonneg (.of_forall fun x => variance_nonneg _ _) hint ?_
  filter_upwards [hsecL] with x hx
  simpa using (hφ n).variance_comp_le hx

/-- **The Poincaré inequality for weakly dependent random variables.** Let `κ i x` be the
conditional law of the coordinate `i` given the other coordinates of `x`, for the probability
measure `μ` on a finite product of measurable spaces. If a change of the coordinate `j` changes
`κ i` by at most `C i j` in total variation, then `(1 - ρ(C)) Var f` is at most the sum of the
average conditional variances of `f` in one coordinate, where `ρ(C)` is the spectral radius. -/
theorem one_sub_spectralRadius_mul_variance_le_sum_integral_variance
    (hκ : ∀ i x s, κ i (update x i s) = κ i x)
    (hμ : ∀ i, (μ ⊗ₘ κ i).map (fun p => update p.1 i p.2) = μ)
    (hC : ∀ i j x s, tvDist (κ i (update x j s)) (κ i x) ≤ 2 * C i j)
    (hf : Measurable f) (hL : MemLp f 2 μ) :
    (1 - (spectralRadius ℝ C).toReal) * Var[f; μ] ≤
      ∑ i, ∫ x, Var[fun s => f (update x i s); κ i x] ∂μ := by
  obtain ⟨x₀⟩ := μ.nonempty_of_neZero
  have hC0 (i j : ι) : 0 ≤ C i j := by linarith [tvDist_nonneg.trans (hC i j x₀ (x₀ j))]
  have hρ : spectralRadius ℝ C = spectralRadius ℂ (Cᵀ.map ((↑) : ℝ → ℂ)) := by
    rw [← Matrix.spectralRadius_real_eq_of_nonneg (A := Cᵀ) fun i j => hC0 j i,
      Matrix.spectralRadius_transpose]
  have htop : spectralRadius ℝ C ≠ ⊤ := by
    rw [hρ]
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp [spectralRadius]
    · obtain ⟨r, -, hr, -⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg (A := Cᵀ) fun i j => hC0 j i
      exact hr ▸ ENNReal.ofReal_ne_top
  set ρ := (spectralRadius ℝ C).toReal
  have key (ε : ℝ) (hε : 0 < ε) : (1 - (ρ + ε)) * Var[f; μ] ≤
      ∑ i, ∫ x, Var[fun s => f (update x i s); κ i x] ∂μ := by
    obtain ⟨v, hv, hr⟩ := Matrix.exists_pos_mulVec_lt_of_spectralRadius_lt (P := Cᵀ)
      (c := ρ + ε) (fun i j => hC0 j i) (by
        rw [← hρ, ENNReal.lt_ofReal_iff_toReal_lt htop]
        exact lt_add_of_pos_right _ hε)
    refine one_sub_mul_variance_le_sum_integral_variance hκ hμ hC hv (fun j => ?_) hf hL
    simpa [Matrix.mulVec, dotProduct, mul_comm] using (hr j).le
  have hlim : Tendsto (fun ε : ℝ => (1 - (ρ + ε)) * Var[f; μ]) (𝓝[>] 0)
      (𝓝 ((1 - (ρ + 0)) * Var[f; μ])) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  simpa using le_of_tendsto hlim (eventually_mem_nhdsWithin.mono key)

end Poincare

end ProbabilityTheory

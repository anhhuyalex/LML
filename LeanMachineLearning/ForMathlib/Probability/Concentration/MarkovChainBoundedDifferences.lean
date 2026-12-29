/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.Mixture
public import LeanMachineLearning.ForMathlib.Probability.Concentration.BoundedDifferencesTransport
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
public import TauCeti.Probability.MarkovChain.ChainPath
import LeanMachineLearning.ForMathlib.Probability.Kernel.IonescuTulcea.PartialTrajStep
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral
public import Mathlib.Probability.Moments.SubGaussian

/-!
# The bounded differences inequality for Markov chains

McDiarmid's inequality bounds the fluctuations of a function of independent variables that changes
by at most `c i` when the variable `i` changes. This file proves it for dependent variables, by the
martingale method. For a function `F` of the trajectory `X 0, …, X T`, let `d n` bound the change of
`E[F | X 0, …, X n]` when `X n` changes. Then `F` is sub-Gaussian about its mean, with the variance
proxy `∑ n ≤ T, (d n / 2) ^ 2`.

For a Markov chain, a change of `X n` acts on `F` directly, and through the law of `X (n + 1)`. If
the transition probabilities from two states have at most the total variation distance `r n`, then
`d n = c n + r n * d (n + 1)` is a bound. Under the Doeblin condition `r n = 1 - α`, and for equal
weights `c`, this gives `d n = c / α`.

## Main results

* `ProbabilityTheory.hasSubgaussianMGF_partialTraj`: Azuma's inequality along a trajectory.
* `ProbabilityTheory.hasSubgaussianMGF_sub_integral_partialTraj`: the martingale method, for
  transition probabilities that depend on the whole past.
* `ProbabilityTheory.hasSubgaussianMGF_sub_integral_chainPath`: the bounded differences inequality
  for Markov chains.
* `ProbabilityTheory.hasSubgaussianMGF_sub_integral_chainPath_of_doeblin`: the same under the
  Doeblin condition.
* `ProbabilityTheory.transportCost_chainPath_le` and
  `ProbabilityTheory.iInf_sum_measure_ne_chainPath_le_of_doeblin`: the equivalent transportation
  inequalities, for standard Borel state spaces.

## Implementation notes

The source proves the transportation inequality with a coupling of the chains, and deduces the
bounded differences inequality from it. Here the order is reversed. The martingale method needs no
coupling, and holds for weights and contraction rates that depend on the time, on every measurable
state space. The transportation inequality follows by duality.

## References

* R. van Handel, *Probability in High Dimension*, Theorem 3.11 and Problem 4.5.
-/

public section

open Finset InformationTheory MeasureTheory Preorder ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

section Trajectory

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
  {κ : (n : ℕ) → Kernel ((i : Iic n) → X i) (X (n + 1))}

/-- **Azuma's inequality along a trajectory.** Let `g n` be functions of the first coordinates, up
to the time `n`. If the increment `g (n + 1) - g n` is sub-Gaussian under the law of the next
coordinate, with the variance proxy `c (n + 1)`, for every past, then `g T - g a` is sub-Gaussian
with the sum of the variance proxies. -/
theorem hasSubgaussianMGF_partialTraj [∀ n, IsMarkovKernel (κ n)]
    {g : (n : ℕ) → ((i : Iic n) → X i) → ℝ} (hg : ∀ n, Measurable (g n)) {c : ℕ → ℝ≥0} {a T : ℕ}
    (haT : a ≤ T)
    (h : ∀ n, a ≤ n → n < T → ∀ x, HasSubgaussianMGF
      (fun y ↦ g (n + 1) (MeasurableEquiv.IicProdSucc (X := X) n (x, y)) - g n x) (c (n + 1))
      (κ n x)) (x : (i : Iic a) → X i) :
    HasSubgaussianMGF (fun z ↦ g T z - g a x) (∑ n ∈ Ioc a T, c n)
      (Kernel.partialTraj κ a T x) := by
  induction T, haT using Nat.le_induction with
  | base =>
    have : Measurable fun z ↦ g a z - g a x := (hg a).sub_const _
    simp only [Kernel.partialTraj_self, Kernel.id_apply, Ioc_self, sum_empty]
    refine ⟨fun t ↦ (integrable_dirac' (by fun_prop) (by simp)), fun t ↦ ?_⟩
    rw [mgf, integral_dirac' _ _ (by fun_prop)]
    simp
  | succ T haT ih =>
    rw [Kernel.partialTraj_succ_eq_comp haT, Kernel.comp_apply, sum_Ioc_succ_top haT]
    refine (ih fun n han hn ↦ h n han (hn.trans T.lt_succ_self)).comp_of_ae
      ((hg _).sub_const _).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Kernel.partialTraj_succ_self_apply]
    have he : Measurable fun y ↦ MeasurableEquiv.IicProdSucc (X := X) T (z, y) := by fun_prop
    have hF : Measurable fun w ↦ g (T + 1) w - g a x - (g T z - g a x) := by fun_prop
    rw [← HasSubgaussianMGF.id_map_iff hF.aemeasurable, Measure.map_map hF he,
      HasSubgaussianMGF.id_map_iff (hF.comp he).aemeasurable]
    simpa only [Function.comp_def, sub_sub_sub_cancel_right] using h T haT T.lt_succ_self z

/-- **The martingale method for bounded differences.** Let `F` be a function of the trajectory up
to the time `T`, and let the conditional expectation of `F` given the first coordinates, up to the
time `n`, change by at most `d n` when the last of these coordinates changes. Then `F` is
sub-Gaussian about its mean, with the variance proxy `∑ n ≤ T, (d n / 2) ^ 2`. The transition
kernels may depend on the whole past. -/
theorem hasSubgaussianMGF_sub_integral_partialTraj [∀ n, IsMarkovKernel (κ n)]
    (μ : Measure ((i : Iic 0) → X i)) [IsProbabilityMeasure μ] {T : ℕ}
    {F : ((i : Iic T) → X i) → ℝ} (hF : Measurable F)
    (hFi : ∀ n ≤ T, ∀ x, Integrable F (Kernel.partialTraj κ n T x)) {d : ℕ → ℝ≥0}
    (h : ∀ n ≤ T, ∀ x x' : (i : Iic n) → X i, (∀ i : Iic n, (i : ℕ) ≠ n → x i = x' i) →
      |∫ z, F z ∂Kernel.partialTraj κ n T x - ∫ z, F z ∂Kernel.partialTraj κ n T x'| ≤ d n) :
    HasSubgaussianMGF
      (fun z ↦ F z - ∫ y, ∫ z', F z' ∂Kernel.partialTraj κ 0 T y ∂μ)
      (∑ n ∈ range (T + 1), (d n / 2) ^ 2) (Kernel.partialTraj κ 0 T ∘ₘ μ) := by
  set g : (n : ℕ) → ((i : Iic n) → X i) → ℝ :=
    fun n x ↦ ∫ z, F z ∂Kernel.partialTraj κ n T x with hg
  have hgm (n : ℕ) : Measurable (g n) := hF.stronglyMeasurable.integral_kernel.measurable
  have hgT : g T = F := by
    ext x
    simp only [hg, Kernel.partialTraj_self, Kernel.id_apply]
    exact integral_dirac' _ _ hF.stronglyMeasurable
  have h0 := hasSubgaussianMGF_sub_integral_of_abs_sub_le (μ := μ) (hgm 0).aemeasurable
    fun x x' ↦ h 0 T.zero_le x x' fun i hi ↦ absurd (Nat.le_zero.1 (mem_Iic.1 i.property)) hi
  have hs : ∑ n ∈ range (T + 1), (d n / 2) ^ 2 = (d 0 / 2) ^ 2 + ∑ n ∈ Ioc 0 T, (d n / 2) ^ 2 := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot T.succ_pos]
    exact congrArg _ (sum_congr (by ext; simp; omega) fun _ _ ↦ rfl)
  rw [hs]
  refine h0.comp_of_ae (hF.sub_const _).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  change HasSubgaussianMGF
    (fun z ↦ F z - ∫ y, g 0 y ∂μ - (g 0 x - ∫ y, g 0 y ∂μ)) _ (Kernel.partialTraj κ 0 T x)
  simp only [sub_sub_sub_cancel_right]
  rw [← hgT]
  refine hasSubgaussianMGF_partialTraj hgm T.zero_le (fun n _ hn z ↦ ?_) x
  have hz := Kernel.integral_partialTraj_eq_integral_succ hn (hFi n hn.le z)
  simp only [hg, hz]
  refine hasSubgaussianMGF_sub_integral_of_abs_sub_le
    ((hgm (n + 1)).comp (by fun_prop)).aemeasurable fun y y' ↦ h (n + 1) hn _ _ fun i hi ↦ ?_
  simp only [MeasurableEquiv.IicProdSucc_apply_of_ne _ _ hi]

end Trajectory

section MarkovChain

variable {E : Type*} [MeasurableSpace E] {P : ℕ → Kernel E E} [∀ n, IsMarkovKernel (P n)] {T : ℕ}
  {F : (Iic T → E) → ℝ}

/-- **The total variation distance controls differences of integrals.** If the function `g` has the
oscillation `C`, then its integrals under two measures of the same finite mass differ by at most
`C` times half of their total variation distance. -/
theorem abs_integral_sub_integral_le_mul_tvDist_div_two_of_forall_abs_sub_le {α : Type*}
    [MeasurableSpace α] {μ ν : Measure α} [IsFiniteMeasure μ] (h : μ Set.univ = ν Set.univ)
    {g : α → ℝ} (hgμ : AEStronglyMeasurable g μ) (hgν : AEStronglyMeasurable g ν) {C : ℝ}
    (hg : ∀ x y, |g x - g y| ≤ C) :
    |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ C * (tvDist μ ν / 2) := by
  rcases isEmpty_or_nonempty α with hα | ⟨⟨x₀⟩⟩
  · simp [Subsingleton.elim μ 0, Subsingleton.elim ν 0]
  have hbdd : BddBelow (Set.range g) :=
    ⟨g x₀ - C, Set.forall_mem_range.2 fun x ↦ by linarith [(abs_le.1 (hg x₀ x)).2]⟩
  have hmem (x : α) : g x ∈ Set.Icc (⨅ y, g y) ((⨅ y, g y) + C) := by
    refine ⟨ciInf_le hbdd x, ?_⟩
    have : Nonempty α := ⟨x₀⟩
    have : g x - C ≤ ⨅ y, g y := le_ciInf fun y ↦ by linarith [(abs_le.1 (hg x y)).2]
    linarith
  simpa only [add_sub_cancel_left] using
    abs_integral_sub_integral_le_mul_tvDist_div_two h hgμ hgν (ae_of_all _ hmem) (ae_of_all _ hmem)

/-- For a Markov chain, the conditional expectation of `F` given the states up to the time `n`
changes by at most `c` when a state before the time `n` changes, if `F` does. -/
theorem abs_integral_partialTraj_chainStep_sub_le_of_lt
    (hFi : ∀ n ≤ T, ∀ x, Integrable F (Kernel.partialTraj (X := fun _ ↦ E) (chainStep P) n T x))
    {c : ℝ} {i : ℕ}
    (hc : ∀ x x' : Iic T → E, (∀ j : Iic T, (j : ℕ) ≠ i → x j = x' j) → |F x - F x'| ≤ c)
    (hF : StronglyMeasurable F) {n : ℕ} (hn : n ≤ T) (hi : i < n) {x x' : Iic n → E}
    (hx : ∀ j : Iic n, (j : ℕ) ≠ i → x j = x' j) :
    |∫ z, F z ∂Kernel.partialTraj (X := fun _ ↦ E) (chainStep P) n T x -
      ∫ z, F z ∂Kernel.partialTraj (X := fun _ ↦ E) (chainStep P) n T x'| ≤ c := by
  induction hn using Nat.decreasingInduction with
  | self =>
    simp only [Kernel.partialTraj_self, Kernel.id_apply]
    rw [integral_dirac' _ _ hF, integral_dirac' _ _ hF]
    exact hc x x' hx
  | of_succ k hk ih =>
    have hlast : pathEval k le_rfl x = pathEval k le_rfl x' := by
      simpa only [pathEval_apply] using hx ⟨k, mem_Iic.2 le_rfl⟩ hi.ne'
    rw [Kernel.integral_partialTraj_eq_integral_succ hk (hFi k hk.le x),
      Kernel.integral_partialTraj_eq_integral_succ hk (hFi k hk.le x')]
    simp only [chainStep_apply, hlast]
    rw [← integral_sub]
    · rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_ae_norm_le (C := c) (ae_of_all _ fun y ↦ ?_))
      exact ih (hi.trans k.lt_succ_self)
        (MeasurableEquiv.IicProdSucc_apply_congr (X := fun _ ↦ E) hx y)
    · have h := Kernel.integrable_integral_partialTraj_succ (X := fun _ ↦ E) hk (hFi k hk.le x)
      rwa [chainStep_apply, hlast] at h
    · have h := Kernel.integrable_integral_partialTraj_succ (X := fun _ ↦ E) hk (hFi k hk.le x')
      rwa [chainStep_apply] at h

/-- For a Markov chain, the conditional expectation of `F` given the states up to the time `n`
changes by at most `d n` when the last of these states changes. The numbers `d n` solve the
recursion `c n + r n * d (n + 1) ≤ d n` backwards in time, where `c n` is the change of `F` in the
state at the time `n`, and `r n` bounds the total variation distance (between `0` and `1`) of the
transition probabilities from two states. -/
theorem abs_integral_partialTraj_chainStep_sub_le (hF : StronglyMeasurable F)
    (hFi : ∀ n ≤ T, ∀ x, Integrable F (Kernel.partialTraj (X := fun _ ↦ E) (chainStep P) n T x))
    {c d r : ℕ → ℝ} (hd : ∀ n, 0 ≤ d n)
    (hc : ∀ i ≤ T, ∀ x x' : Iic T → E, (∀ j : Iic T, (j : ℕ) ≠ i → x j = x' j) →
      |F x - F x'| ≤ c i)
    (hr : ∀ n < T, ∀ x x', tvDist (P n x) (P n x') / 2 ≤ r n) (hT : c T ≤ d T)
    (hrec : ∀ n < T, c n + r n * d (n + 1) ≤ d n) {n : ℕ} (hn : n ≤ T) {x x' : Iic n → E}
    (hx : ∀ j : Iic n, (j : ℕ) ≠ n → x j = x' j) :
    |∫ z, F z ∂Kernel.partialTraj (X := fun _ ↦ E) (chainStep P) n T x -
      ∫ z, F z ∂Kernel.partialTraj (X := fun _ ↦ E) (chainStep P) n T x'| ≤ d n := by
  induction hn using Nat.decreasingInduction with
  | self =>
    simp only [Kernel.partialTraj_self, Kernel.id_apply]
    rw [integral_dirac' _ _ hF, integral_dirac' _ _ hF]
    exact (hc T le_rfl x x' hx).trans hT
  | of_succ k hk ih =>
    set G : (Iic k → E) → E → ℝ := fun u y ↦ ∫ z, F z ∂Kernel.partialTraj (X := fun _ ↦ E)
      (chainStep P) (k + 1) T (MeasurableEquiv.IicProdSucc (X := fun _ ↦ E) k (u, y)) with hG
    have hGm (u : Iic k → E) : StronglyMeasurable (G u) :=
      (hF.integral_kernel (κ := Kernel.partialTraj (X := fun _ ↦ E) (chainStep P) (k + 1) T)
        ).comp_measurable (by fun_prop)
    have hosc (u : Iic k → E) (y y' : E) : |G u y - G u y'| ≤ d (k + 1) := ih fun j hj ↦ by
      simp only [MeasurableEquiv.IicProdSucc_apply_of_ne _ _ hj]
    have hGc (y : E) : |G x y - G x' y| ≤ c k :=
      abs_integral_partialTraj_chainStep_sub_le_of_lt hFi (hc k hk.le) hF hk k.lt_succ_self
        (MeasurableEquiv.IicProdSucc_apply_congr (X := fun _ ↦ E) hx y)
    rw [Kernel.integral_partialTraj_eq_integral_succ hk (hFi k hk.le x),
      Kernel.integral_partialTraj_eq_integral_succ hk (hFi k hk.le x'), chainStep_apply,
      chainStep_apply]
    set p := P k (pathEval k le_rfl x)
    set q := P k (pathEval k le_rfl x')
    have hi (u : Iic k → E) (ρ : Measure E) [IsProbabilityMeasure ρ] : Integrable (G u) ρ := by
      obtain ⟨y₀⟩ := nonempty_of_isProbabilityMeasure ρ
      refine .of_bound (hGm u).aestronglyMeasurable (|G u y₀| + d (k + 1)) (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs]
      linarith [abs_sub_abs_le_abs_sub (G u y) (G u y₀), hosc u y y₀]
    have h1 : |∫ y, G x y ∂p - ∫ y, G x' y ∂p| ≤ c k := by
      rw [← integral_sub (hi x p) (hi x' p)]
      simpa using norm_integral_le_of_norm_le_const (μ := p) (f := fun y ↦ G x y - G x' y)
        (ae_of_all _ hGc)
    have h2 : |∫ y, G x' y ∂p - ∫ y, G x' y ∂q| ≤ d (k + 1) * (tvDist p q / 2) :=
      abs_integral_sub_integral_le_mul_tvDist_div_two_of_forall_abs_sub_le (by simp)
        (hGm x').aestronglyMeasurable (hGm x').aestronglyMeasurable (hosc x')
    have h3 := mul_le_mul_of_nonneg_left (hr k hk (pathEval k le_rfl x) (pathEval k le_rfl x'))
      (hd (k + 1))
    linarith [abs_sub_le (∫ y, G x y ∂p) (∫ y, G x' y ∂p) (∫ y, G x' y ∂q), hrec k hk]

/-- **The bounded differences inequality for Markov chains.** Let `F` change by at most `c i` when
the state at the time `i` changes, and let `r n` bound the total variation distance (between `0`
and `1`) of the transition probabilities from two states at the time `n`. If `c T ≤ d T` and
`c n + r n * d (n + 1) ≤ d n` for `n < T`, then `F` is sub-Gaussian about its mean under the law of
the chain, with the variance proxy `∑ n ≤ T, (d n / 2) ^ 2`. For `r = 0` this is McDiarmid's
inequality for independent variables. -/
theorem hasSubgaussianMGF_sub_integral_chainPath (μ : Measure E) [IsProbabilityMeasure μ]
    (hF : Measurable F) {c d r : ℕ → ℝ≥0}
    (hc : ∀ i ≤ T, ∀ x x' : Iic T → E, (∀ j : Iic T, (j : ℕ) ≠ i → x j = x' j) →
      |F x - F x'| ≤ c i)
    (hr : ∀ n < T, ∀ x x', tvDist (P n x) (P n x') / 2 ≤ r n) (hT : c T ≤ d T)
    (hrec : ∀ n < T, c n + r n * d (n + 1) ≤ d n) :
    HasSubgaussianMGF (fun z ↦ F z - ∫ z', F z' ∂chainPath μ P T)
      (∑ n ∈ range (T + 1), (d n / 2) ^ 2) (chainPath μ P T) := by
  have hint (ρ : Measure (Iic T → E)) [IsProbabilityMeasure ρ] : Integrable F ρ :=
    hF.integrable_of_bounded_differences (w := fun i : Iic T ↦ (c i : ℝ)) (fun i y y' h ↦
      hc i (mem_Iic.1 i.property) y y' fun j hj ↦ h j fun hji ↦ hj (congrArg _ hji)) ρ
  have h := hasSubgaussianMGF_sub_integral_partialTraj (X := fun _ ↦ E) (κ := chainStep P)
    (μ.map fun x (_ : Iic 0) ↦ x) hF (fun n _ x ↦ hint _) (d := d) fun n hn x x' hx ↦
      abs_integral_partialTraj_chainStep_sub_le hF.stronglyMeasurable (fun n _ x ↦ hint _)
        (c := fun i ↦ c i) (d := fun i ↦ d i) (r := fun i ↦ r i) (fun i ↦ (d i).coe_nonneg) hc hr
        (mod_cast hT) (fun n hn ↦ mod_cast hrec n hn) hn hx
  rw [← Measure.integral_bind (Kernel.aemeasurable _) (hint _)] at h
  rwa [chainPath_def]

/-- **The bounded differences inequality under the Doeblin condition.** If two transition
probabilities have at most the total variation distance `1 - α` (between `0` and `1`), and `F`
changes by at most `c` when one state changes, then `F` is sub-Gaussian about its mean. For the
`T + 1` states of the path, the variance proxy is `(T + 1) * (c / (2 * α)) ^ 2`. -/
theorem hasSubgaussianMGF_sub_integral_chainPath_of_doeblin (μ : Measure E) [IsProbabilityMeasure μ]
    (hF : Measurable F) {c α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    (hc : ∀ (i : Iic T) (x x' : Iic T → E), (∀ j, j ≠ i → x j = x' j) → |F x - F x'| ≤ c)
    (hP : ∀ n < T, ∀ x x', tvDist (P n x) (P n x') / 2 ≤ 1 - α) :
    HasSubgaussianMGF (fun z ↦ F z - ∫ z', F z' ∂chainPath μ P T)
      ((T + 1) * (c / (2 * α)) ^ 2) (chainPath μ P T) := by
  have hα' : ((1 - α : ℝ≥0) : ℝ) = 1 - α := by rw [NNReal.coe_sub hα1, NNReal.coe_one]
  have h := hasSubgaussianMGF_sub_integral_chainPath μ hF (P := P) (T := T) (c := fun _ ↦ c)
    (d := fun _ ↦ c / α) (r := fun _ ↦ 1 - α)
    (fun i hi x x' h ↦ hc ⟨i, mem_Iic.2 hi⟩ x x' fun j hj ↦ h j fun hji ↦ hj (Subtype.ext hji))
    (fun n hn x x' ↦ (hP n hn x x').trans_eq hα'.symm) (le_div_self zero_le hα hα1)
    fun n _ ↦ by
      rw [← NNReal.coe_le_coe]
      push_cast [hα']
      have : (α : ℝ) ≠ 0 := by positivity
      exact (by field_simp; ring : (c + (1 - α) * (c / α) : ℝ) = c / α).le
  convert h using 1
  simp only [sum_const, card_range, nsmul_eq_mul, div_div, mul_comm α 2, Nat.cast_add, Nat.cast_one]

/-- **A transportation inequality for Markov chains.** Under the assumptions of
`hasSubgaussianMGF_sub_integral_chainPath`, for states in a standard Borel space, every law `ν` of a
path satisfies `inf ∑ i, c i * P(Y i ≠ X i) ≤ √(2 v D(ν ‖ μ))`, where `μ` is the law of the chain,
`v = ∑ n ≤ T, (d n / 2) ^ 2`, and the infimum is over the couplings of `Y ~ ν` and `X ~ μ`. -/
theorem transportCost_chainPath_le [StandardBorelSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    {c d r : ℕ → ℝ≥0} (hr : ∀ n < T, ∀ x x', tvDist (P n x) (P n x') / 2 ≤ r n) (hT : c T ≤ d T)
    (hrec : ∀ n < T, c n + r n * d (n + 1) ≤ d n) (ν : Measure (Iic T → E))
    [IsProbabilityMeasure ν] (hν : klDiv ν (chainPath μ P T) ≠ ∞) :
    transportCost (fun z ↦ ∑ i : Iic T, {z : (Iic T → E) × (Iic T → E) | z.1 i ≠ z.2 i}.indicator
        (fun _ ↦ (c i : ℝ≥0∞)) z) ν (chainPath μ P T) ≤
      ENNReal.ofReal √(2 * (∑ n ∈ range (T + 1), (d n / 2) ^ 2 : ℝ≥0) *
        (klDiv ν (chainPath μ P T)).toReal) :=
  (forall_hasSubgaussianMGF_iff_forall_transportCost_le (X := fun _ ↦ E) (fun i : Iic T ↦ c i) _).1
    (fun _ hf hfc ↦ hasSubgaussianMGF_sub_integral_chainPath μ hf (fun i hi x x' h ↦
      hfc ⟨i, mem_Iic.2 hi⟩ x x' fun j hj ↦ h j fun hji ↦ hj (Subtype.ext hji)) hr hT hrec)
    ν inferInstance hν

/-- **The transportation inequality under the Doeblin condition.** If two transition probabilities
have at most the total variation distance `1 - α` (between `0` and `1`), then every law `ν` of a
path with `T + 1` states has a coupling with the law `μ` of the chain for which the expected number
of different states is at most `√((T + 1) D(ν ‖ μ) / 2) / α`, up to an arbitrarily small error. -/
theorem iInf_sum_measure_ne_chainPath_le_of_doeblin [StandardBorelSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    (hP : ∀ n < T, ∀ x x', tvDist (P n x) (P n x') / 2 ≤ 1 - α) (ν : Measure (Iic T → E))
    [IsProbabilityMeasure ν] (hν : klDiv ν (chainPath μ P T) ≠ ∞) :
    ⨅ (π : Measure ((Iic T → E) × (Iic T → E))) (_ : IsCoupling π ν (chainPath μ P T)),
        ∑ i, π {z | z.1 i ≠ z.2 i} ≤
      ENNReal.ofReal (√((T + 1) / 2 * (klDiv ν (chainPath μ P T)).toReal) / α) := by
  have h := (forall_hasSubgaussianMGF_iff_forall_transportCost_le (X := fun _ ↦ E)
    (fun _ : Iic T ↦ 1) _).1 (fun _ hf hfc ↦
      hasSubgaussianMGF_sub_integral_chainPath_of_doeblin μ hf hα hα1 hfc hP) ν inferInstance hν
  have hm (i : Iic T) : MeasurableSet {z : (Iic T → E) × (Iic T → E) | z.1 i ≠ z.2 i} :=
    (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
  rw [transportCost_def] at h
  simp_rw [lintegral_finsetSum _ fun i _ ↦ measurable_const.indicator (hm i),
    lintegral_indicator_const (hm _), ENNReal.coe_one, one_mul] at h
  refine h.trans_eq (congrArg _ ?_)
  have hα' : (0 : ℝ) < α := hα
  rw [eq_div_iff hα'.ne', ← Real.sqrt_sq hα'.le, ← Real.sqrt_mul (by positivity)]
  congr 1
  push_cast
  field_simp

end MarkovChain

end ProbabilityTheory

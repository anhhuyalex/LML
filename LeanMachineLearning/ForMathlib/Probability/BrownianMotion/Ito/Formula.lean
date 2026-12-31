/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.StochasticExponential
import TauCeti.Analysis.Calculus.Taylor.Parameter
import TauCeti.Analysis.Calculus.Taylor.Partitions
import TauCeti.Analysis.Normed.Group.UniformContinuity
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.BrownianMotion.Integral.Continuous
import TauCeti.Probability.BrownianMotion.Integral.Ito.Local
import TauCeti.Probability.BrownianMotion.Integral.Ito.QuadraticVariation
import TauCeti.Probability.BrownianMotion.Integral.Ito.RiemannSum
import TauCeti.Probability.Process.Indistinguishable
import TauCeti.Probability.Process.ContinuousAE
import TauCeti.Topology.Instances.NNReal.UniformGrid

/-!
# Itô's formula for a function of an Itô integral

Let `J = ∫ H dW` be an Itô integral against Brownian motion, and let `f` be twice continuously
differentiable on an open interval which contains all the values of `x₀ + J`. Then
`f (x₀ + J t) = f x₀ + ∫₀ᵗ f' (x₀ + J) H dW + 1 / 2 ∫₀ᵗ f'' (x₀ + J) H² ds` for all `t`, almost
surely. Tau Ceti proves the case `J = W`. The proof adds up Taylor expansions over a grid: the first
order terms converge to the stochastic integral, and the second order terms to the time integral,
because `J² - ∫ H² ds` is the Itô integral of `2 J H`.

For the logarithm this shows that a positive Itô integral is a stochastic exponential.

## Main results

* `TauCeti.Probability.IsItoIntegral.tendstoInMeasure_sum_mul_sub_sq_of_isStronglyPredictable`: the
  weighted sums `∑ K (t j) (J (t (j + 1)) - J (t j))²` converge in probability to `∫ K H² ds`.
* `TauCeti.Probability.IsItoIntegral.ito_formula_comp`: Itô's formula.
* `TauCeti.Probability.IsItoIntegral.exists_eq_mul_stochasticExponential`: a positive process
  `x₀ + ∫ H dW` is `x₀` times the stochastic exponential of `H / (x₀ + ∫ H dW)`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 4.11.
-/

public section

open MeasureTheory Filter Set ProbabilityTheory
open Finset hiding Iic mem_Iic Icc mem_Icc Ioc mem_Ioc
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

/-- For `a ≤ b ≤ t`, the difference of the integrals over `(0, b]` and `(0, a]` is the integral over
`(a, b]`. -/
theorem integral_timeMeasure_sub_eq_setIntegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ≥0 → F} {a b t : ℝ≥0} (hab : a ≤ b) (hbt : b ≤ t) (hf : Integrable f (timeMeasure t)) :
    (∫ s, f s ∂timeMeasure b) - ∫ s, f s ∂timeMeasure a = ∫ s in Ioc a b, f s ∂timeMeasure t := by
  rw [← integral_indicator measurableSet_Ioc, integral_indicator_Ioc_timeMeasure hab
    (by simpa only [min_eq_left hbt] using hf.mono_measure (timeMeasure_mono hbt)),
    min_eq_left hbt, min_eq_left (hab.trans hbt)]

/-- The integrals over the cells of a grid of `[0, t]` add up to the integral over `(0, t]`. -/
theorem sum_setIntegral_Ioc_timeMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ≥0 → F} {t : ℝ≥0} (hf : Integrable f (timeMeasure t)) {n : ℕ} {grid : ℕ → ℝ≥0}
    (hgrid : MonotoneOn grid (Iic n)) (hzero : grid 0 = 0) (hlast : grid n = t) :
    ∑ j ∈ range n, ∫ s in Ioc (grid j) (grid (j + 1)), f s ∂timeMeasure t =
      ∫ s, f s ∂timeMeasure t := by
  have h (j : ℕ) (hj : j ∈ range n) : ∫ s in Ioc (grid j) (grid (j + 1)), f s ∂timeMeasure t =
      (∫ s, f s ∂timeMeasure (grid (j + 1))) - ∫ s, f s ∂timeMeasure (grid j) := by
    have hj := mem_range.1 hj
    refine (integral_timeMeasure_sub_eq_setIntegral
      (hgrid hj.le (Nat.succ_le_of_lt hj) j.le_succ) ?_ hf).symm
    simpa only [hlast] using hgrid (Nat.succ_le_of_lt hj) self_mem_Iic (Nat.succ_le_of_lt hj)
  rw [sum_congr rfl h, sum_range_sub fun j ↦ ∫ s, f s ∂timeMeasure (grid j)]
  simp [hzero, hlast]

/-- **Riemann-Stieltjes sums** of a continuous function `K` against the time integral of an
integrable function `h`: along grids of `[0, t]` whose mesh tends to zero they converge to
`∫ K h`. -/
theorem tendsto_sum_smul_integral_timeMeasure_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : ℝ≥0 → ℝ} {h : ℝ≥0 → E} {t : ℝ≥0}
    (hh : Integrable h (timeMeasure t)) (hK : ContinuousOn K (Icc 0 t)) {ι : Type*} {l : Filter ι}
    {N : ι → ℕ} {grid : ι → ℕ → ℝ≥0} (hgrid : ∀ k, MonotoneOn (grid k) (Iic (N k)))
    (hzero : ∀ k, grid k 0 = 0) (hlast : ∀ k, grid k (N k) = t)
    {δ : ι → ℝ} (hmesh : ∀ k j, j < N k → (grid k (j + 1) : ℝ) - grid k j ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ j ∈ range (N k), K (grid k j) •
      ((∫ s, h s ∂timeMeasure (grid k (j + 1))) - ∫ s, h s ∂timeMeasure (grid k j))) l
      (𝓝 (∫ s, K s • h s ∂timeMeasure t)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hK
  have hKh : Integrable (fun s ↦ K s • h s) (timeMeasure t) := by
    refine hh.bdd_smul (C := C) ?_ ((ae_mem_Ioc_timeMeasure t).mono fun s hs ↦ hC s ⟨hs.1.le, hs.2⟩)
    rw [timeMeasure_eq_nnvolume_restrict]
    exact (hK.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hle (k : ι) {j : ℕ} (hj : j ≤ N k) : grid k j ≤ t := by
    simpa only [hlast k] using hgrid k hj self_mem_Iic hj
  have hsucc (k : ι) {j : ℕ} (hj : j < N k) : grid k j ≤ grid k (j + 1) :=
    hgrid k hj.le (Nat.succ_le_of_lt hj) j.le_succ
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  set c := ∫ s, ‖h s‖ ∂timeMeasure t
  have hc : 0 ≤ c := integral_nonneg fun _ ↦ norm_nonneg _
  obtain ⟨η, hη, hosc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hK) (ε / (c + 1)) (by positivity)
  filter_upwards [(tendsto_order.1 hδ).2 η hη] with k hk
  rw [dist_eq_norm, ← sum_setIntegral_Ioc_timeMeasure hKh (hgrid k) (hzero k) (hlast k),
    ← sum_sub_distrib]
  calc _ ≤ ∑ j ∈ range (N k), ε / (c + 1) *
        ∫ s in Ioc (grid k j) (grid k (j + 1)), ‖h s‖ ∂timeMeasure t := by
        refine norm_sum_le_of_le _ fun j hj ↦ ?_
        have hj := mem_range.1 hj
        have hint : IntegrableOn (fun s ↦ K (grid k j) • h s) (Ioc (grid k j) (grid k (j + 1)))
          (timeMeasure t) := (hh.smul (K (grid k j))).integrableOn
        rw [integral_timeMeasure_sub_eq_setIntegral (hsucc k hj) (hle k hj) hh,
          ← integral_smul, ← integral_sub hint hKh.integrableOn, ← integral_const_mul]
        refine norm_integral_le_of_norm_le (hh.norm.const_mul _).integrableOn
          ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun s hs ↦ ?_))
        rw [← sub_smul, norm_smul]
        gcongr
        refine (hosc _ ⟨zero_le, hle k hj.le⟩ _ ⟨zero_le, hs.2.trans (hle k hj)⟩ ?_).le
        rw [dist_comm, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hs.1.le))]
        exact ((sub_le_sub_right (NNReal.coe_le_coe.2 hs.2) _).trans (hmesh k j hj)).trans_lt hk
    _ = ε / (c + 1) * c := by
      rw [← mul_sum, sum_setIntegral_Ioc_timeMeasure hh.norm (hgrid k) (hzero k) (hlast k)]
    _ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W H I J K : ℝ≥0 → Ω → ℝ}

namespace IsItoIntegral

/-- **Weighted quadratic variation.** Let `I = ∫ H dW`, and let `K` be predictable with continuous
paths. Along grids of `[0, t]` whose mesh tends to zero the sums
`∑ K (t j) (I (t (j + 1)) - I (t j))²` converge in probability to `∫ K H² ds`. -/
theorem tendstoInMeasure_sum_mul_sub_sq_of_isStronglyPredictable
    (hW : IsFilteredPreBrownianReal ℱ W P) (hI : IsItoIntegral ℱ P W H I)
    (hIp : IsStronglyPredictable ℱ I)
    (hK : IsStronglyPredictable ℱ K) (hKc : ∀ᵐ ω ∂P, Continuous (K · ω)) {t : ℝ≥0} {ι : Type*}
    {l : Filter ι} {N : ι → ℕ} {grid : ι → ℕ → ℝ≥0}
    (hgrid : ∀ k, MonotoneOn (grid k) (Iic (N k)))
    (hzero : ∀ k, grid k 0 = 0) (hlast : ∀ k, grid k (N k) = t)
    {δ : ι → ℝ} (hmesh : ∀ k j, j < N k → (grid k (j + 1) : ℝ) - grid k j ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) [l.IsCountablyGenerated] :
    TendstoInMeasure P (fun k ω ↦ ∑ j ∈ range (N k),
      K (grid k j) ω * (I (grid k (j + 1)) ω - I (grid k j) ω) ^ 2) l
      fun ω ↦ ∫ s, K s ω * H s ω ^ 2 ∂timeMeasure t := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hIH := hI.locallyBrownianIntegrable.mul_of_ae_continuous hIp hI.ae_continuous
  simp only [mul_comm (H _ _)] at hIH
  obtain ⟨J, hJ, -⟩ := hIH.exists_isItoIntegral hW
  have hKIH := hIH.mul_of_ae_continuous hK hKc
  obtain ⟨L, hL, -⟩ := hKIH.exists_isItoIntegral hW
  have hcb {X : ℝ≥0 → Ω → ℝ} (hX : ∀ᵐ ω ∂P, Continuous (X · ω)) :
      (∀ᵐ ω ∂P, ∀ s ∈ Ioc 0 t, ContinuousWithinAt (X · ω) (Iic s) s) ∧
      ∀ᵐ ω ∂P, BddAbove ((fun s ↦ ‖X s ω‖) '' Icc 0 t) :=
    ⟨hX.mono fun ω hω s _ ↦ hω.continuousWithinAt,
      hX.mono fun ω hω ↦ isCompact_Icc.bddAbove_image hω.norm.continuousOn⟩
  have h1 := hJ.tendstoInMeasure_sum_mul_sub_of_mul hW hK
    (J := L) (by simpa only [mul_comm, mul_left_comm] using hL)
    hgrid hzero hlast hmesh hδ (hcb hKc).1 (hcb hKc).2
  have hKI : ∀ᵐ ω ∂P, Continuous fun s ↦ K s ω * I s ω := by
    filter_upwards [hKc, hI.ae_continuous] with ω h h' using h.mul h'
  have h2 := hI.tendstoInMeasure_sum_mul_sub_of_mul hW (hK.mul hIp)
    (J := L) (by simpa only [mul_comm, mul_left_comm, mul_assoc] using hL)
    hgrid hzero hlast hmesh hδ (hcb hKI).1 (hcb hKI).2
  have h3 : TendstoInMeasure P (fun k ω ↦ ∑ j ∈ range (N k), K (grid k j) ω *
      ((∫ s, H s ω ^ 2 ∂timeMeasure (grid k (j + 1))) - ∫ s, H s ω ^ 2 ∂timeMeasure (grid k j))) l
      fun ω ↦ ∫ s, K s ω * H s ω ^ 2 ∂timeMeasure t := by
    have hm (s : ℝ≥0) : AEStronglyMeasurable (fun ω ↦ ∫ r, H r ω ^ 2 ∂timeMeasure s) P :=
      ((hI.isStronglyPredictable.isStronglyPredictable_integral_sq_timeMeasure.stronglyAdapted
        s).mono (ℱ.le s)).aestronglyMeasurable
    refine fun ε hε ↦ tendsto_of_seq_tendsto fun u hu ↦ ?_
    refine tendstoInMeasure_of_tendsto_ae (fun k ↦ ?_) ?_ ε hε
    · exact aestronglyMeasurable_fun_sum _ fun j _ ↦
        ((hK.stronglyAdapted _).mono (ℱ.le _)).aestronglyMeasurable.mul ((hm _).sub (hm _))
    · filter_upwards [hKc, hI.locallyBrownianIntegrable.ae_memLp_timeMeasure] with ω h h'
      exact (tendsto_sum_smul_integral_timeMeasure_sub (h' t).integrable_sq h.continuousOn hgrid
        hzero hlast hmesh hδ).comp hu
  refine (((TendstoInMeasure.sub h1 h2).const_smul (2 : ℝ)).add h3).congr'
    (.of_forall fun k ↦ ?_) (.of_forall ?_)
  · filter_upwards [hI.ae_sq_eq hW hJ] with ω h
    simp only [smul_eq_mul, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    linear_combination (-K (grid k j) ω) * (h (grid k (j + 1)) - h (grid k j))
  · intro ω
    simp

/-- **Taylor expansion along a grid.** Let `x` be a continuous path with values in the interval `s`
on which `f` is twice continuously differentiable. If along uniform grids of `[0, t]` the first
order sums `∑ f' (x) Δx` tend to `L`, the second order sums `∑ f'' (x) (Δx)²` tend to `Q`, and the
sums `∑ (Δx)²` converge, then `f (x t) = f (x 0) + L + Q / 2`. -/
private theorem eq_add_of_tendsto_sum_uniformGrid {s : Set ℝ} (hs : IsOpen s)
    (hso : s.OrdConnected) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f s) {x : ℝ≥0 → ℝ} (hc : Continuous x)
    (hx : ∀ r, x r ∈ s) {t : ℝ≥0} {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {L Q V : ℝ}
    (hL : Tendsto (fun i ↦ ∑ j ∈ range (k i + 1), deriv f (x (NNReal.uniformGrid 0 t (k i + 1) j)) *
      (x (NNReal.uniformGrid 0 t (k i + 1) (j + 1)) - x (NNReal.uniformGrid 0 t (k i + 1) j)))
      atTop (𝓝 L))
    (hQ : Tendsto (fun i ↦ ∑ j ∈ range (k i + 1),
      iteratedDeriv 2 f (x (NNReal.uniformGrid 0 t (k i + 1) j)) *
      (x (NNReal.uniformGrid 0 t (k i + 1) (j + 1)) - x (NNReal.uniformGrid 0 t (k i + 1) j)) ^ 2)
      atTop (𝓝 Q))
    (hV : Tendsto (fun i ↦ ∑ j ∈ range (k i + 1),
      (x (NNReal.uniformGrid 0 t (k i + 1) (j + 1)) - x (NNReal.uniformGrid 0 t (k i + 1) j)) ^ 2)
      atTop (𝓝 V)) :
    f (x t) = f (x 0) + L + 1 / 2 * Q := by
  have h2 : iteratedDeriv 2 f = deriv (deriv f) := by rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hf2 : ContinuousOn (iteratedDeriv 2 f) s := by
    rw [h2]
    exact (hf.deriv_of_isOpen (m := 1) hs (by norm_num)).continuousOn_deriv_of_isOpen hs le_rfl
  let grid (k : ℕ) : ℕ → ℝ≥0 := NNReal.uniformGrid 0 t (k + 1)
  have hzero (k : ℕ) : grid k 0 = 0 := NNReal.uniformGrid_zero 0 t (k + 1)
  have hlast (k : ℕ) : grid k (k + 1) = t := NNReal.uniformGrid_self zero_le k.succ_ne_zero
  obtain ⟨p, hp, hpm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le (a := t)))
    hc.continuousOn
  obtain ⟨q, hq, hqm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le (a := t)))
    hc.continuousOn
  have hsub : Icc (x p) (x q) ⊆ s := hso.out (hx p) (hx q)
  have hmem (k j : ℕ) (hj : j ≤ k + 1) : grid k j ∈ Icc 0 t :=
    ⟨zero_le, (NNReal.monotone_uniformGrid 0 t (k + 1) hj).trans_eq (hlast k)⟩
  have hstate (k j : ℕ) (hj : j ≤ k + 1) : x (grid k j) ∈ Icc (x p) (x q) :=
    ⟨hpm (hmem k j hj), hqm (hmem k j hj)⟩
  have hd := (isCompact_Icc.uniformContinuousOn_of_continuous
    hc.continuousOn).tendsto_norm_sub_of_dist_le (n := fun i ↦ k i + 1)
    (.of_forall fun i (j : Fin (k i + 1)) ↦ hmem (k i) j j.isLt.le)
    (.of_forall fun i (j : Fin (k i + 1)) ↦ hmem (k i) (j + 1) j.isLt)
    (δ := fun i ↦ t / ((k i + 1 : ℕ) : ℝ)) (.of_forall fun i j ↦ by
      simpa only [tsub_zero] using (NNReal.dist_uniformGrid_succ 0 t (k i + 1) j).le)
    (((tendsto_const_div_atTop_nhds_zero_nat (t : ℝ)).comp (tendsto_add_atTop_nat 1)).comp hk)
  have hR := tendsto_sum_sub_taylorWithinEval_two_param (isCompact_singleton (x := (0 : ℝ)))
    (f := fun _ ↦ f) (fun _ _ z hz ↦ hf.contDiffAt (hs.mem_nhds (hsub hz)))
    ((hf2.mono hsub).comp continuousOn_snd fun z hz ↦ hz.2)
    (u := fun _ _ ↦ 0) (.of_forall fun _ _ ↦ mem_singleton 0)
    (.of_forall fun i (j : Fin (k i + 1)) ↦ hstate (k i) j j.isLt.le)
    (.of_forall fun i (j : Fin (k i + 1)) ↦ hstate (k i) (j + 1) j.isLt)
    (.of_forall fun i j ↦ by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (fun j : Fin (k i + 1) ↦
        x (grid (k i) (j + 1)) - x (grid (k i) j)) j) hd
    (K := V + 1) (by
      filter_upwards [(tendsto_order.1 hV).2 _ (lt_add_one _)] with i hi
      rw [Fin.sum_univ_eq_sum_range fun j ↦ (x (grid (k i) (j + 1)) - x (grid (k i) j)) ^ 2]
      exact hi.le)
  have hsum := (hR.add hL).add (hQ.const_mul (1 / 2))
  have heq := tendsto_nhds_unique (f := fun _ ↦ f (x t) - f (x 0)) tendsto_const_nhds
    (hsum.congr fun i ↦ by
      have h := sub_sum_taylor_two_eq_sum_sub_taylorWithinEval f (fun j ↦ x (grid (k i) j))
        (k i + 1)
      rw [Fin.sum_univ_eq_sum_range fun j ↦ f (x (grid (k i) (j + 1))) -
        taylorWithinEval f 2 univ (x (grid (k i) j)) (x (grid (k i) (j + 1))), ← h]
      simp only [hzero, hlast, h2, grid]
      ring)
  linarith only [heq]

/-- Itô's formula at a fixed time for a predictable Itô integral. -/
private theorem ito_formula_comp_ae_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hJ : IsItoIntegral ℱ P W H J) (hJp : IsStronglyPredictable ℱ J) {s : Set ℝ} (hs : IsOpen s)
    (hso : s.OrdConnected) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f s) {x₀ : ℝ}
    (hJs : ∀ᵐ ω ∂P, ∀ t, x₀ + J t ω ∈ s)
    (hI : IsItoIntegral ℱ P W (fun t ω ↦ deriv f (x₀ + J t ω) * H t ω) I) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, f (x₀ + J t ω) = f x₀ + I t ω +
      1 / 2 * ∫ r, iteratedDeriv 2 f (x₀ + J r ω) * H r ω ^ 2 ∂timeMeasure t := by
  have h2 : iteratedDeriv 2 f = deriv (deriv f) := by rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hf1 : ContinuousOn (deriv f) s := hf.continuousOn_deriv_of_isOpen hs one_le_two
  have hf2 : ContinuousOn (iteratedDeriv 2 f) s := by
    rw [h2]
    exact (hf.deriv_of_isOpen (m := 1) hs (by norm_num)).continuousOn_deriv_of_isOpen hs le_rfl
  let X (r : ℝ≥0) (ω : Ω) : ℝ := x₀ + J r ω
  have hXc : ∀ᵐ ω ∂P, Continuous (X · ω) := hJ.ae_continuous.mono fun ω hω ↦ hω.const_add x₀
  have hcomp {g : ℝ → ℝ} (hg : ContinuousOn g s) : ∀ᵐ ω ∂P, Continuous fun r ↦ g (X r ω) := by
    filter_upwards [hXc, hJs] with ω h h' using hg.comp_continuous h h'
  have hpred {g : ℝ → ℝ} (hg : Measurable g) : IsStronglyPredictable ℱ fun r ω ↦ g (X r ω) :=
    ((hg.comp (measurable_const_add x₀)).comp hJp.measurable).stronglyMeasurable
  -- uniform grids of `[0, t]`
  let grid (k : ℕ) : ℕ → ℝ≥0 := NNReal.uniformGrid 0 t (k + 1)
  have hgrid (k : ℕ) : Monotone (grid k) := NNReal.monotone_uniformGrid 0 t (k + 1)
  have hzero (k : ℕ) : grid k 0 = 0 := NNReal.uniformGrid_zero 0 t (k + 1)
  have hlast (k : ℕ) : grid k (k + 1) = t := NNReal.uniformGrid_self zero_le k.succ_ne_zero
  let δ (k : ℕ) : ℝ := t / ((k + 1 : ℕ) : ℝ)
  have hdist (k j : ℕ) : dist (grid k (j + 1)) (grid k j) ≤ δ k := by
    simpa only [tsub_zero] using (NNReal.dist_uniformGrid_succ 0 t (k + 1) j).le
  have hmesh (k j : ℕ) (_ : j < k + 1) : (grid k (j + 1) : ℝ) - grid k j ≤ δ k :=
    (le_abs_self _).trans ((NNReal.dist_eq _ _).symm.trans_le (hdist k j))
  have hδ : Tendsto δ atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (t : ℝ)).comp (tendsto_add_atTop_nat 1)
  have hm (k : ℕ) : MonotoneOn (grid k) (Iic (k + 1)) := (hgrid k).monotoneOn _
  -- along a subsequence the first and second order sums converge almost surely
  have hL := hJ.tendstoInMeasure_sum_mul_sub_of_mul hW (hpred (measurable_deriv f)) hI
    (N := fun k ↦ k + 1) hm hzero hlast hmesh hδ
    ((hcomp hf1).mono fun ω hω r _ ↦ hω.continuousWithinAt)
    ((hcomp hf1).mono fun ω hω ↦ isCompact_Icc.bddAbove_image hω.norm.continuousOn)
  have hQ := hJ.tendstoInMeasure_sum_mul_sub_sq_of_isStronglyPredictable hW hJp
    (hpred (h2 ▸ measurable_deriv (deriv f) : Measurable (iteratedDeriv 2 f))) (hcomp hf2)
    (N := fun k ↦ k + 1) hm hzero hlast hmesh hδ
  have hV := hJ.tendstoInMeasure_sum_range_sub_sq hW (N := fun k ↦ k + 1) hm hzero hlast hmesh hδ
  obtain ⟨φ, hφ, hL⟩ := hL.exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hQ⟩ := (hQ.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨χ, hχ, hV⟩ :=
    ((hV.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop).exists_seq_tendsto_ae
  let k (i : ℕ) : ℕ := φ (ψ (χ i))
  have hk : Tendsto k atTop atTop :=
    hφ.tendsto_atTop.comp (hψ.tendsto_atTop.comp hχ.tendsto_atTop)
  filter_upwards [hXc, hJs, hL, hQ, hV, hJ.eval_zero_ae_eq_zero] with ω hc hω hLω hQω hVω h0
  have hLω' := hLω.comp (hψ.tendsto_atTop.comp hχ.tendsto_atTop)
  have hQω' := hQω.comp hχ.tendsto_atTop
  simp only [Function.comp_def] at hLω' hQω' hVω
  have h := eq_add_of_tendsto_sum_uniformGrid (x := fun r ↦ x₀ + J r ω) hs hso hf hc hω hk
    (by simpa only [add_sub_add_left_eq_sub] using hLω')
    (by simpa only [add_sub_add_left_eq_sub] using hQω')
    (by simpa only [add_sub_add_left_eq_sub] using hVω)
  simpa only [h0, Pi.zero_apply, add_zero] using h

/-- **Itô's formula for a function of an Itô integral.** Let `J = ∫ H dW`, let all the values of
`x₀ + J` lie in an open interval `s`, and let `f` be twice continuously differentiable on `s`. If
`I = ∫ f' (x₀ + J) H dW`, then almost surely, for all `t`,
`f (x₀ + J t) = f x₀ + I t + 1 / 2 ∫₀ᵗ f'' (x₀ + J) H² ds`. -/
theorem ito_formula_comp (hW : IsFilteredPreBrownianReal ℱ W P)
    (hJ : IsItoIntegral ℱ P W H J) {s : Set ℝ} (hs : IsOpen s) (hso : s.OrdConnected)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f s) {x₀ : ℝ} (hJs : ∀ᵐ ω ∂P, ∀ t, x₀ + J t ω ∈ s)
    (hI : IsItoIntegral ℱ P W (fun t ω ↦ deriv f (x₀ + J t ω) * H t ω) I) :
    ∀ᵐ ω ∂P, ∀ t, f (x₀ + J t ω) = f x₀ + I t ω +
      1 / 2 * ∫ r, iteratedDeriv 2 f (x₀ + J r ω) * H r ω ^ 2 ∂timeMeasure t := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨V, hVp, hV, hVJ⟩ := hJ.exists_isStronglyPredictable_indist hW.adapted
  have hVs : ∀ᵐ ω ∂P, ∀ t, x₀ + V t ω ∈ s := by
    filter_upwards [hJs, hVJ] with ω h h' t
    rw [h' t]
    exact h t
  have hI' : IsItoIntegral ℱ P W (fun t ω ↦ deriv f (x₀ + V t ω) * H t ω) I :=
    hI.congr_integrand ((((measurable_deriv f).comp (measurable_const_add x₀)).comp
      hVp.measurable).stronglyMeasurable.mul hJ.isStronglyPredictable) fun t ↦ by
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae hVJ] with p hp
        simp only [Function.uncurry, hp p.1]
  have h2 : iteratedDeriv 2 f = deriv (deriv f) := by rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hf2 : ContinuousOn (iteratedDeriv 2 f) s := by
    rw [h2]
    exact (hf.deriv_of_isOpen (m := 1) hs (by norm_num)).continuousOn_deriv_of_isOpen hs le_rfl
  have hc : ∀ᵐ ω ∂P, Continuous fun t ↦ x₀ + V t ω :=
    hV.ae_continuous.mono fun ω hω ↦ hω.const_add x₀
  have hind := indist_of_forall_ae_eq (X := fun t ω ↦ f (x₀ + V t ω))
    (X' := fun t ω ↦ f x₀ + I t ω +
      1 / 2 * ∫ r, iteratedDeriv 2 f (x₀ + V r ω) * H r ω ^ 2 ∂timeMeasure t)
    (by filter_upwards [hc, hVs] with ω h h' using hf.continuousOn.comp_continuous h h') ?_
    (hV.ito_formula_comp_ae_eq hW hVp hs hso hf hVs hI')
  · filter_upwards [hind, hVJ] with ω h h' t
    simpa only [h'] using h t
  · filter_upwards [hc, hVs, hI.ae_continuous,
      hJ.locallyBrownianIntegrable.ae_memLp_timeMeasure] with ω h h' hIω hH
    refine (hIω.const_add _).add (.const_mul (continuous_integral_timeMeasure fun T ↦ ?_) _)
    have hg := hf2.comp_continuous h h'
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Icc 0 T))
    exact (hH T).integrable_sq.bdd_mul hg.aestronglyMeasurable
      ((ae_mem_Ioc_timeMeasure T).mono fun r hr ↦ hC r ⟨hr.1.le, hr.2⟩)

/-- **A positive Itô integral is a stochastic exponential.** If `x₀ + ∫ H dW > 0` at all times, then
`x₀ + ∫ H dW = x₀ exp (∫ B dW - 1 / 2 ∫ B² ds)` with `B = H / (x₀ + ∫ H dW)`. -/
theorem exists_eq_mul_stochasticExponential (hW : IsFilteredPreBrownianReal ℱ W P)
    (hJ : IsItoIntegral ℱ P W H J) {x₀ : ℝ} (hpos : ∀ᵐ ω ∂P, ∀ t, 0 < x₀ + J t ω) :
    ∃ B I : ℝ≥0 → Ω → ℝ, IsItoIntegral ℱ P W B I ∧ (∀ᵐ ω ∂P, ∀ t, B t ω = H t ω / (x₀ + J t ω)) ∧
      ∀ᵐ ω ∂P, ∀ t, x₀ + J t ω = x₀ * stochasticExponential I B t ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨V, hVp, hV, hVJ⟩ := hJ.exists_isStronglyPredictable_indist hW.adapted
  have hVpos : ∀ᵐ ω ∂P, ∀ t, 0 < x₀ + V t ω := by
    filter_upwards [hpos, hVJ] with ω h h' t
    rw [h' t]
    exact h t
  have hloc := hJ.locallyBrownianIntegrable.mul_of_ae_continuous
    (X := fun t ω ↦ (x₀ + V t ω)⁻¹)
    (((measurable_const_add x₀).inv).comp hVp.measurable).stronglyMeasurable (by
      filter_upwards [hV.ae_continuous, hVpos] with ω h h'
      exact (h.const_add x₀).inv₀ fun t ↦ (h' t).ne')
  obtain ⟨I, hI, -⟩ := hloc.exists_isItoIntegral hW
  refine ⟨_, I, hI, hVJ.mono fun ω h t ↦ by rw [h t, div_eq_mul_inv], ?_⟩
  have hIto := hV.ito_formula_comp hW isOpen_Ioi ordConnected_Ioi (f := Real.log)
    (fun x hx ↦ (Real.contDiffAt_log.2 (ne_of_gt hx)).contDiffWithinAt) hVpos (I := I)
    (by simpa only [Real.deriv_log, mul_comm] using hI)
  have h2 : iteratedDeriv 2 Real.log = fun x ↦ -(x ^ 2)⁻¹ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_log', deriv_inv']
  filter_upwards [hIto, hVpos, hVJ, hV.eval_zero_ae_eq_zero] with ω h hp hVJ h0 t
  have hx₀ : 0 < x₀ := by simpa [h0] using hp 0
  have hE : ∫ r, iteratedDeriv 2 Real.log (x₀ + V r ω) * H r ω ^ 2 ∂timeMeasure t =
      -∫ r, (H r ω * (x₀ + V r ω)⁻¹) ^ 2 ∂timeMeasure t := by
    rw [← integral_neg]
    congr 1 with r
    rw [h2, mul_pow, inv_pow]
    ring
  rw [← hVJ t, stochasticExponential_def]
  calc x₀ + V t ω = Real.exp (Real.log (x₀ + V t ω)) := (Real.exp_log (hp t)).symm
    _ = Real.exp (Real.log x₀ + (I t ω -
          (∫ r, (H r ω * (x₀ + V r ω)⁻¹) ^ 2 ∂timeMeasure t) / 2)) := by
        rw [h t, hE]
        ring_nf
    _ = _ := by rw [Real.exp_add, Real.exp_log hx₀]

end IsItoIntegral

end TauCeti.Probability

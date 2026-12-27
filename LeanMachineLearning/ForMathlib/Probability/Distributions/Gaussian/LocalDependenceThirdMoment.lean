/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Stein.DependencyGraph
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.SymmetricNeighbourhoods
import LeanMachineLearning.ForMathlib.Probability.Moments.ThirdMoment
import TauCeti.Probability.Independence.Integration

/-!
# Normal approximation under local dependence with third moments

Let `S = ∑ i, X i` be a sum of centred random variables such that each `X i` depends only on a few
of the others. Stein's method then bounds the Wasserstein distance from the standardized law of `S`
to the Gaussian law. Tau Ceti's theorem for dependency graphs,
`TauCeti.Probability.wassersteinEDist_le_of_isDependencyGraph`, does so with fourth moments. The
bounds of this file need third moments only, as in the Berry–Esseen theorem.

The gain comes from a second use of the independence. In `E X i f(S)`, for `f` in the Stein class,
Taylor's formula produces the term `E X i D i f'(S)`, where `D i` is the part of the sum on which
`X i` depends. Since `f'` is Lipschitz, this term can be decoupled into `E (X i D i) E f'(S)`. The
error involves the part `T i` of the sum on which `X i D i` depends, and it has order three in the
variables.

## Main results

* `ProbabilityTheory.IndepFun.abs_integral_mul_comp_sub_le`: if `y` is independent of `s - t`, then
  `y` and `g(s)` are almost uncorrelated for bounded Lipschitz `g` and small `t`.
* `ProbabilityTheory.IndepFun.abs_integral_mul_comp_sub_integral_mul_deriv_le`: Taylor's formula
  in Stein's method.
* `ProbabilityTheory.wassersteinEDist_map_sum_le_of_indepFun_sub`: the normal approximation for
  general local dependence, given by the variables `D i` and `T i`.
* `ProbabilityTheory.wassersteinEDist_map_sum_le_of_isDependencyGraph`: the bound
  `5 D³ ∑ E |X i|³ / σ³` for a dependency graph with neighbourhoods of at most `D` elements.

## References

* L. H. Y. Chen, Q.-M. Shao, *Normal approximation under local dependence*, Annals of Probability 32
  (2004), 1985–2028.
* R. van Handel, *Probability in High Dimension*, Problem 9.11.
-/

open MeasureTheory ProbabilityTheory Real TauCeti TauCeti.Probability
open scoped ENNReal NNReal

public section

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Decoupling a Lipschitz function.** If `y` is independent of `s - t`, then `y` and `g(s)` are
almost uncorrelated when `t` is small, for every bounded Lipschitz function `g`. -/
theorem IndepFun.abs_integral_mul_comp_sub_le {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure P] {g : E → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) {C : ℝ} (hC : ∀ u, |g u| ≤ C) {y : Ω → ℝ} {s t : Ω → E}
    (h : IndepFun y (s - t) P) (hy : Integrable y P) (hs : AEMeasurable s P) (ht : Integrable t P)
    (hyt : Integrable (fun ω ↦ |y ω| * ‖t ω‖) P) :
    |∫ ω, y ω * g (s ω) ∂P - (∫ ω, y ω ∂P) * ∫ ω, g (s ω) ∂P| ≤
      K * (∫ ω, |y ω| * ‖t ω‖ ∂P + (∫ ω, |y ω| ∂P) * ∫ ω, ‖t ω‖ ∂P) := by
  have hst : AEMeasurable (fun ω ↦ s ω - t ω) P := hs.sub ht.aestronglyMeasurable.aemeasurable
  have hgm := hg.continuous.measurable
  have hb {u : Ω → E} (hu : AEMeasurable u P) : Integrable (fun ω ↦ g (u ω)) P :=
    .of_bound (hgm.comp_aemeasurable hu).aestronglyMeasurable C (ae_of_all _ fun ω ↦ hC _)
  have hyb {u : Ω → E} (hu : AEMeasurable u P) : Integrable (fun ω ↦ y ω * g (u ω)) P :=
    hy.mul_bdd (hgm.comp_aemeasurable hu).aestronglyMeasurable (ae_of_all _ fun ω ↦ hC _)
  have hlip (ω : Ω) : |g (s ω) - g (s ω - t ω)| ≤ K * ‖t ω‖ := by
    simpa [dist_eq_norm] using hg.dist_le_mul (s ω) (s ω - t ω)
  have h1 : ∫ ω, y ω * g (s ω - t ω) ∂P = (∫ ω, y ω ∂P) * ∫ ω, g (s ω - t ω) ∂P :=
    h.integral_fun_comp_mul_comp (f := id) hy.aestronglyMeasurable.aemeasurable hst
      aestronglyMeasurable_id hgm.aestronglyMeasurable
  have hA : |∫ ω, (y ω * g (s ω) - y ω * g (s ω - t ω)) ∂P| ≤ K * ∫ ω, |y ω| * ‖t ω‖ ∂P := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hyt.const_mul _) (ae_of_all _ fun ω ↦ ?_)
    rw [← mul_sub, norm_mul, Real.norm_eq_abs]
    rw [Real.norm_eq_abs, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hlip ω) (abs_nonneg _)
  have hB : |∫ ω, (g (s ω) - g (s ω - t ω)) ∂P| ≤ K * ∫ ω, ‖t ω‖ ∂P := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (ht.norm.const_mul _) (ae_of_all _ hlip)
  rw [integral_sub (hyb hs) (hyb hst), h1] at hA
  rw [integral_sub (hb hs) (hb hst)] at hB
  calc _ = |(∫ ω, y ω * g (s ω) ∂P - (∫ ω, y ω ∂P) * ∫ ω, g (s ω - t ω) ∂P) -
        (∫ ω, y ω ∂P) * (∫ ω, g (s ω) ∂P - ∫ ω, g (s ω - t ω) ∂P)| := by congr 1; ring
    _ ≤ K * ∫ ω, |y ω| * ‖t ω‖ ∂P + (∫ ω, |y ω| ∂P) * (K * ∫ ω, ‖t ω‖ ∂P) := by
      refine (abs_sub _ _).trans (add_le_add hA ?_)
      rw [abs_mul]
      exact mul_le_mul abs_integral_le_integral_abs hB (abs_nonneg _)
        (integral_nonneg fun ω ↦ abs_nonneg _)
    _ = _ := by ring

/-- **Taylor's formula in Stein's method.** If the centred variable `x` is independent of `s - d`,
then `E x f(s)` is close to `E x d f'(s)` for `f` in the Stein class. -/
theorem IndepFun.abs_integral_mul_comp_sub_integral_mul_deriv_le
    {f : ℝ → ℝ} (hf : f ∈ steinClass) {x d s : Ω → ℝ} (h : IndepFun x (s - d) P)
    (hx : Integrable x P) (hx0 : ∫ ω, x ω ∂P = 0) (hs : AEMeasurable s P) (hd : AEMeasurable d P)
    (hxd : Integrable (fun ω ↦ x ω * d ω) P) (hxdd : Integrable (fun ω ↦ |x ω| * d ω ^ 2) P) :
    |∫ ω, x ω * f (s ω) ∂P - ∫ ω, x ω * d ω * deriv f (s ω) ∂P| ≤ ∫ ω, |x ω| * d ω ^ 2 ∂P := by
  obtain ⟨hfd, -, hf'1, hL⟩ := mem_steinClass.1 hf
  have hfc : Continuous f := hfd.continuous
  have h0 : ∫ ω, x ω * f (s ω - d ω) ∂P = 0 :=
    h.integral_mul_comp_eq_zero hx.aestronglyMeasurable.aemeasurable (hs.sub hd) hx0 (by fun_prop)
  have hfs := integrable_mul_comp_of_mem_steinClass hf hx hs
  have hfsd : Integrable (fun ω ↦ x ω * f (s ω - d ω)) P :=
    integrable_mul_comp_of_mem_steinClass hf hx (hs.sub hd)
  have hfss : Integrable (fun ω ↦ x ω * f (s ω) - x ω * f (s ω - d ω)) P := hfs.sub hfsd
  have hB : Integrable (fun ω ↦ x ω * d ω * deriv f (s ω)) P :=
    hxd.mul_bdd (hL.continuous.measurable.comp_aemeasurable hs).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ hf'1 _)
  have hA : |∫ ω, (x ω * f (s ω) - x ω * f (s ω - d ω) - x ω * d ω * deriv f (s ω)) ∂P| ≤
      ∫ ω, |x ω| * d ω ^ 2 ∂P := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hxdd (ae_of_all _ fun ω ↦ ?_)
    have h := abs_sub_sub_mul_deriv_le_of_mem_steinClass hf (s ω) (s ω - d ω)
    have e : x ω * f (s ω) - x ω * f (s ω - d ω) - x ω * d ω * deriv f (s ω) =
        -(x ω * (f (s ω - d ω) - f (s ω) - (s ω - d ω - s ω) * deriv f (s ω))) := by ring
    rw [e, norm_neg, norm_mul]
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)
  rwa [integral_sub hfss hB, integral_sub hfs hfsd, h0, sub_zero] at hA

/-- **One summand in Stein's method under local dependence.** Let `x` be a centred summand of `s`.
Suppose that `x` is independent of `s - d`, and that `x d` is independent of `s - t`. For `f` in the
Stein class, `E x f(s)` is then `E (x d) E f'(s)` up to third moments. -/
theorem abs_integral_mul_comp_sub_le_of_indepFun [IsProbabilityMeasure P] {f : ℝ → ℝ}
    (hf : f ∈ steinClass) {x d t s : Ω → ℝ} (hx : MemLp x 3 P) (hd : MemLp d 3 P)
    (ht : MemLp t 3 P) (hs : AEMeasurable s P) (hx0 : ∫ ω, x ω ∂P = 0)
    (hxd : IndepFun x (s - d) P) (hxdt : IndepFun (x * d) (s - t) P) :
    |∫ ω, x ω * f (s ω) ∂P - (∫ ω, x ω * d ω ∂P) * ∫ ω, deriv f (s ω) ∂P| ≤
      ∫ ω, |x ω| * d ω ^ 2 ∂P + 2 * ∫ ω, |x ω * d ω * t ω| ∂P +
        2 * ((∫ ω, |x ω * d ω| ∂P) * ∫ ω, |t ω| ∂P) := by
  obtain ⟨-, -, hf'1, hL⟩ := mem_steinClass.1 hf
  have h13 : (1 : ℝ≥0∞) ≤ 3 := by norm_num
  have hxdi : Integrable (fun ω ↦ x ω * d ω) P := by
    simpa using hx.integrable_mul_mul hd (memLp_const (1 : ℝ))
  have hdd : Integrable (fun ω ↦ |x ω| * d ω ^ 2) P := by
    simpa only [Real.norm_eq_abs, sq, mul_assoc] using hx.norm.integrable_mul_mul hd hd
  have hA := hxd.abs_integral_mul_comp_sub_integral_mul_deriv_le hf (hx.integrable h13) hx0 hs
    hd.aestronglyMeasurable.aemeasurable hxdi hdd
  have hB := hxdt.abs_integral_mul_comp_sub_le hL hf'1 hxdi hs (ht.integrable h13)
    (by simpa only [Pi.mul_apply, abs_mul, Real.norm_eq_abs] using
      (hx.integrable_mul_mul hd ht).abs)
  simp only [Pi.mul_apply, Real.norm_eq_abs, ← abs_mul] at hB
  refine (abs_sub_le _ (∫ ω, x ω * d ω * deriv f (s ω) ∂P) _).trans ((add_le_add hA hB).trans_eq ?_)
  push_cast
  ring

/-- If `X i` is centred and independent of `S - D i`, where `S` is the sum of the `X i`, then the
variance of `S` is the sum of the means of `X i D i`. -/
theorem sum_integral_mul_eq_variance [IsProbabilityMeasure P] [Fintype ι] {X D : ι → Ω → ℝ}
    (h2 : ∀ i, MemLp (X i) 2 P) (hD2 : ∀ i, MemLp (D i) 2 P) (hX0 : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hXD : ∀ i, IndepFun (X i) ((fun ω ↦ ∑ j, X j ω) - D i) P) :
    ∑ i, ∫ ω, X i ω * D i ω ∂P = variance (fun ω ↦ ∑ j, X j ω) P := by
  have hS2 : MemLp (fun ω ↦ ∑ j, X j ω) 2 P := memLp_finsetSum _ fun j _ ↦ h2 j
  have hS0 : ∫ ω, ∑ j, X j ω ∂P = 0 := by
    rw [integral_finsetSum _ fun j _ ↦ (h2 j).integrable one_le_two]
    simp [hX0]
  -- the variance is the sum of the means of `X i * D i`
  have hcov (i : ι) : ∫ ω, X i ω * ∑ j, X j ω ∂P = ∫ ω, X i ω * D i ω ∂P := by
    have h := (hXD i).integral_mul_comp_eq_zero (g := id) (h2 i).aestronglyMeasurable.aemeasurable
      (hS2.sub (hD2 i)).aestronglyMeasurable.aemeasurable (hX0 i) (by fun_prop)
    have hi : Integrable (fun ω ↦ X i ω * ∑ j, X j ω) P :=
      (h2 i).integrable_mul hS2
    have hi' : Integrable (fun ω ↦ X i ω * D i ω) P :=
      (h2 i).integrable_mul (hD2 i)
    simp only [id_eq, Pi.sub_apply, mul_sub] at h
    rwa [integral_sub hi hi', sub_eq_zero] at h
  rw [variance_of_integral_eq_zero hS2.aestronglyMeasurable.aemeasurable hS0]
  simp only [← hcov, sq, Finset.sum_mul]
  exact (integral_finsetSum _ fun i _ ↦ (h2 i).integrable_mul hS2).symm

/-- The case of variance `1` of `wassersteinEDist_map_sum_le_of_indepFun_sub`. -/
private theorem wassersteinEDist_map_sum_le_of_variance_eq_one [IsProbabilityMeasure P] [Fintype ι]
    {X D T : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 3 P) (hD : ∀ i, MemLp (D i) 3 P)
    (hT : ∀ i, MemLp (T i) 3 P) (hX0 : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hXD : ∀ i, IndepFun (X i) ((fun ω ↦ ∑ j, X j ω) - D i) P)
    (hXDT : ∀ i, IndepFun (X i * D i) ((fun ω ↦ ∑ j, X j ω) - T i) P)
    (hvar : variance (fun ω ↦ ∑ j, X j ω) P = 1) :
    wassersteinEDist 1 (P.map fun ω ↦ ∑ i, X i ω) (gaussianReal 0 1) ≤
      ENNReal.ofReal (∑ i, (∫ ω, |X i ω| * D i ω ^ 2 ∂P + 2 * ∫ ω, |X i ω * D i ω * T i ω| ∂P +
        2 * ((∫ ω, |X i ω * D i ω| ∂P) * ∫ ω, |T i ω| ∂P))) := by
  have hS : AEMeasurable (fun ω ↦ ∑ j, X j ω) P :=
    Finset.aemeasurable_fun_sum _ fun j _ ↦ (hX j).aestronglyMeasurable.aemeasurable
  have hsq := (sum_integral_mul_eq_variance (fun i ↦ (hX i).mono_exponent (by norm_num))
    (fun i ↦ (hD i).mono_exponent (by norm_num)) hX0 hXD).trans hvar
  refine (wassersteinEDist_le_iSup_steinClass _).trans (iSup₂_le fun f hf ↦ ?_)
  obtain ⟨hfd, -, -, hL⟩ := mem_steinClass.1 hf
  have hcont : Continuous fun x ↦ deriv f x - x * f x :=
    hL.continuous.sub (continuous_id.mul hfd.continuous)
  rw [integral_map hS hcont.aestronglyMeasurable, Real.eNorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  have hXf (i : ι) : Integrable (fun ω ↦ X i ω * f (∑ j, X j ω)) P :=
    integrable_mul_comp_of_mem_steinClass hf ((hX i).integrable (by norm_num)) hS
  have e : ∫ ω, (deriv f (∑ i, X i ω) - (∑ i, X i ω) * f (∑ i, X i ω)) ∂P =
      -∑ i, (∫ ω, X i ω * f (∑ j, X j ω) ∂P -
        (∫ ω, X i ω * D i ω ∂P) * ∫ ω, deriv f (∑ j, X j ω) ∂P) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsq]
    rw [one_mul, neg_sub, ← integral_finsetSum _ fun i _ ↦ hXf i]
    simp only [Finset.sum_mul]
    exact integral_sub (integrable_deriv_comp_of_mem_steinClass hf hS)
      (integrable_finsetSum _ fun i _ ↦ hXf i)
  rw [e, abs_neg]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
    abs_integral_mul_comp_sub_le_of_indepFun hf (hX i) (hD i) (hT i) hS (hX0 i) (hXD i) (hXDT i))

/-- **Normal approximation under local dependence.** Let `X i` be finitely many centred variables
with sum `S` of variance `σ²`. Suppose that for each `i` there are variables `D i` and `T i` such
that `X i` is independent of `S - D i`, and `X i D i` is independent of `S - T i`. Then the law of
`S / σ` is close to `N(0, 1)` in the Wasserstein distance if the mixed third moments of `X i`, `D i`
and `T i` are small. -/
theorem wassersteinEDist_map_sum_le_of_indepFun_sub [IsProbabilityMeasure P] [Fintype ι]
    {X D T : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 3 P) (hD : ∀ i, MemLp (D i) 3 P)
    (hT : ∀ i, MemLp (T i) 3 P) (hX0 : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hXD : ∀ i, IndepFun (X i) ((fun ω ↦ ∑ j, X j ω) - D i) P)
    (hXDT : ∀ i, IndepFun (X i * D i) ((fun ω ↦ ∑ j, X j ω) - T i) P) {σ : ℝ} (hσ : 0 < σ)
    (hvar : variance (fun ω ↦ ∑ j, X j ω) P = σ ^ 2) :
    wassersteinEDist 1 (P.map fun ω ↦ (∑ i, X i ω) / σ) (gaussianReal 0 1) ≤
      ENNReal.ofReal ((∑ i, (∫ ω, |X i ω| * D i ω ^ 2 ∂P + 2 * ∫ ω, |X i ω * D i ω * T i ω| ∂P +
        2 * ((∫ ω, |X i ω * D i ω| ∂P) * ∫ ω, |T i ω| ∂P))) / σ ^ 3) := by
  have hdiv {y : Ω → ℝ} (hy : MemLp y 3 P) : MemLp (fun ω ↦ y ω / σ) 3 P := by
    simpa only [div_eq_mul_inv] using hy.mul_const σ⁻¹
  have hsub (y : Ω → ℝ) : (fun ω ↦ ∑ j, X j ω / σ) - (fun ω ↦ y ω / σ) =
      (fun u : ℝ ↦ u / σ) ∘ ((fun ω ↦ ∑ j, X j ω) - y) := by
    ext ω
    simp [Finset.sum_div, sub_div]
  have h := wassersteinEDist_map_sum_le_of_variance_eq_one (X := fun i ω ↦ X i ω / σ)
    (D := fun i ω ↦ D i ω / σ) (T := fun i ω ↦ T i ω / σ) (fun i ↦ hdiv (hX i))
    (fun i ↦ hdiv (hD i)) (fun i ↦ hdiv (hT i)) (fun i ↦ by rw [integral_div, hX0, zero_div])
    (fun i ↦ by
      rw [hsub]
      exact (hXD i).comp (φ := fun u ↦ u / σ) (by fun_prop) (by fun_prop))
    (fun i ↦ by
      rw [hsub]
      refine ((hXDT i).comp (φ := fun u ↦ u / σ ^ 2) (by fun_prop) (by fun_prop)).congr
        (ae_of_all _ fun ω ↦ ?_) .rfl
      simp only [Function.comp_apply, Pi.mul_apply]
      ring)
    (by simp only [div_eq_inv_mul, ← Finset.mul_sum, variance_const_mul, hvar, inv_pow,
          inv_mul_cancel₀ (pow_pos hσ 2).ne'])
  simp only [← Finset.sum_div] at h
  refine h.trans_eq (congrArg _ ?_)
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have e1 (ω : Ω) : |X i ω / σ| * (D i ω / σ) ^ 2 = |X i ω| * D i ω ^ 2 / σ ^ 3 := by
    rw [abs_div, abs_of_pos hσ]
    ring
  have e2 (ω : Ω) : |X i ω / σ * (D i ω / σ) * (T i ω / σ)| = |X i ω * D i ω * T i ω| / σ ^ 3 := by
    rw [← abs_of_pos (pow_pos hσ 3), ← abs_div]
    congr 1
    ring
  have e3 (ω : Ω) : |X i ω / σ * (D i ω / σ)| = |X i ω * D i ω| / σ ^ 2 := by
    rw [div_mul_div_comm, abs_div, ← sq, abs_of_pos (pow_pos hσ 2)]
  have e4 (ω : Ω) : |T i ω / σ| = |T i ω| / σ := by rw [abs_div, abs_of_pos hσ]
  simp only [e1, e2, e3, e4, integral_div]
  ring

/-- The mean of `|x (∑ y j) (∑ z l)|` in terms of third absolute moments. -/
private theorem integral_abs_mul_sum_mul_sum_le {X : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 3 P)
    (i : ι) (A B : Finset ι) : ∫ ω, |X i ω * (∑ j ∈ A, X j ω) * ∑ l ∈ B, X l ω| ∂P ≤
      ∑ j ∈ A, ∑ l ∈ B,
        (∫ ω, |X i ω| ^ 3 ∂P + ∫ ω, |X j ω| ^ 3 ∂P + ∫ ω, |X l ω| ^ 3 ∂P) / 3 := by
  have hi (j l : ι) : Integrable (fun ω ↦ |X i ω * X j ω * X l ω|) P :=
    ((hX i).integrable_mul_mul (hX j) (hX l)).abs
  calc _ ≤ ∫ ω, ∑ j ∈ A, ∑ l ∈ B, |X i ω * X j ω * X l ω| ∂P := by
        refine integral_mono ((hX i).integrable_mul_mul (memLp_finsetSum _ fun j _ ↦ hX j)
          (memLp_finsetSum _ fun l _ ↦ hX l)).abs (integrable_finsetSum _ fun j _ ↦
            integrable_finsetSum _ fun l _ ↦ hi j l) fun ω ↦ ?_
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ _ := by
        rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun l _ ↦ hi j l]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [integral_finsetSum _ fun l _ ↦ hi j l]
        exact Finset.sum_le_sum fun l _ ↦ integral_abs_mul_mul_le (hX i) (hX j) (hX l)

/-- The product of the means of `|x ∑ y j|` and `|∑ z l|` in terms of third absolute moments. -/
private theorem integral_abs_mul_sum_mul_integral_abs_sum_le [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 3 P) (i : ι) (A B : Finset ι) :
    (∫ ω, |X i ω * ∑ j ∈ A, X j ω| ∂P) * ∫ ω, |∑ l ∈ B, X l ω| ∂P ≤
      ∑ j ∈ A, ∑ l ∈ B,
        (∫ ω, |X i ω| ^ 3 ∂P + ∫ ω, |X j ω| ^ 3 ∂P + ∫ ω, |X l ω| ^ 3 ∂P) / 3 := by
  have h1 (l : ι) : Integrable (X l) P := (hX l).integrable (by norm_num)
  have h2 {y : Ω → ℝ} (hy : MemLp y 3 P) : Integrable (fun ω ↦ |X i ω * y ω|) P := by
    simpa using ((hX i).integrable_mul_mul hy (memLp_const (1 : ℝ))).abs
  have hA : ∫ ω, |X i ω * ∑ j ∈ A, X j ω| ∂P ≤ ∑ j ∈ A, ∫ ω, |X i ω * X j ω| ∂P := by
    rw [← integral_finsetSum _ fun j _ ↦ h2 (hX j)]
    refine integral_mono (h2 (memLp_finsetSum _ fun j _ ↦ hX j))
      (integrable_finsetSum _ fun j _ ↦ h2 (hX j)) fun ω ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.abs_sum_le_sum_abs _ _
  have hB : ∫ ω, |∑ l ∈ B, X l ω| ∂P ≤ ∑ l ∈ B, ∫ ω, |X l ω| ∂P := by
    rw [← integral_finsetSum _ fun l _ ↦ (h1 l).abs]
    exact integral_mono (integrable_finsetSum _ fun l _ ↦ h1 l).abs
      (integrable_finsetSum _ fun l _ ↦ (h1 l).abs) fun ω ↦ Finset.abs_sum_le_sum_abs _ _
  refine (mul_le_mul hA hB (integral_nonneg fun ω ↦ abs_nonneg _)
    (Finset.sum_nonneg fun j _ ↦ integral_nonneg fun ω ↦ abs_nonneg _)).trans ?_
  rw [Finset.sum_mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦
    integral_abs_mul_mul_integral_abs_le (hX i) (hX j) (hX l)

/-- The error terms of `wassersteinEDist_map_sum_le_of_indepFun_sub` for symmetric neighbourhoods
`N` and `M` with at most `D` and `D ^ 2` elements. -/
private theorem sum_error_le_of_symm [IsProbabilityMeasure P] [Fintype ι] {X : ι → Ω → ℝ}
    (hX : ∀ i, MemLp (X i) 3 P) {N M : ι → Finset ι} (hN0 : ∀ i, i ∈ N i)
    (hN : ∀ i j, j ∈ N i ↔ i ∈ N j) (hM : ∀ i j, j ∈ M i ↔ i ∈ M j) {D : ℕ}
    (hD : ∀ i, (N i).card ≤ D) (hMD : ∀ i, (M i).card ≤ D * D) :
    ∑ i, (∫ ω, |X i ω| * (∑ j ∈ N i, X j ω) ^ 2 ∂P +
        2 * ∫ ω, |X i ω * (∑ j ∈ N i, X j ω) * ∑ l ∈ M i, X l ω| ∂P +
        2 * ((∫ ω, |X i ω * ∑ j ∈ N i, X j ω| ∂P) * ∫ ω, |∑ l ∈ M i, X l ω| ∂P)) ≤
      5 * D ^ 3 * ∑ i, ∫ ω, |X i ω| ^ 3 ∂P := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simp
  have hD1 : (1 : ℝ) ≤ D := by
    exact_mod_cast (Finset.card_pos.2 ⟨i₀, hN0 i₀⟩).trans_le (hD i₀)
  have hb (i : ι) : 0 ≤ ∫ ω, |X i ω| ^ 3 ∂P := integral_nonneg fun ω ↦ by positivity
  have h1 := sum_integral_abs_mul_sum_sq_le hX hN hD
  have h2 := Finset.sum_sum_sum_add_add_le_of_symm hN hM hD hMD hb
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    integral_abs_mul_sum_mul_sum_le hX i (N i) (M i)
  have h4 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    integral_abs_mul_sum_mul_integral_abs_sum_le hX i (N i) (M i)
  have h5 : (D : ℝ) ^ 2 * ∑ i, ∫ ω, |X i ω| ^ 3 ∂P ≤ D ^ 3 * ∑ i, ∫ ω, |X i ω| ^ 3 ∂P :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD1 (by norm_num))
      (Finset.sum_nonneg fun i _ ↦ hb i)
  simp only [← Finset.sum_div] at h3 h4
  push_cast at h2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-- **Normal approximation for dependency graphs with third moments.** Let `X i` be finitely many
centred random variables with a dependency graph whose neighbourhoods have at most `D` elements,
and let `σ²` be the variance of the sum. Then the law of `(∑ X i) / σ` has distance at most
`5 D³ ∑ E |X i|³ / σ³` from `N(0, 1)`. -/
theorem wassersteinEDist_map_sum_le_of_isDependencyGraph [IsProbabilityMeasure P] [Fintype ι]
    {X : ι → Ω → ℝ} {N : ι → Finset ι} (hN : IsDependencyGraph P X N) (hX : ∀ i, MemLp (X i) 3 P)
    (hX0 : ∀ i, ∫ ω, X i ω ∂P = 0) {σ : ℝ} (hσ : 0 < σ)
    (hvar : variance (fun ω ↦ ∑ j, X j ω) P = σ ^ 2) {D : ℕ} (hD : ∀ i, (N i).card ≤ D) :
    wassersteinEDist 1 (P.map fun ω ↦ (∑ i, X i ω) / σ) (gaussianReal 0 1) ≤
      ENNReal.ofReal (5 * D ^ 3 * (∑ i, ∫ ω, |X i ω| ^ 3 ∂P) / σ ^ 3) := by
  classical
  set M : ι → Finset ι := fun i ↦ (N i).biUnion N with hMdef
  have hM (i j : ι) : j ∈ M i ↔ i ∈ M j := by
    simp only [hMdef, Finset.mem_biUnion]
    exact exists_congr fun k ↦ by rw [and_comm, hN.mem_comm k j, hN.mem_comm i k]
  have hMK (i : ι) : (M i).card ≤ D * D :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ D fun j _ ↦ hD j).trans
      (Nat.mul_le_mul_right D (hD i)))
  have hL (A : Finset ι) : MemLp (fun ω ↦ ∑ j ∈ A, X j ω) 3 P := memLp_finsetSum _ fun j _ ↦ hX j
  have hsub (A : Finset ι) : (fun ω ↦ ∑ j, X j ω) - (fun ω ↦ ∑ j ∈ A, X j ω) =
      fun ω ↦ ∑ j : ↥(Finset.univ \ A), X j ω := by
    ext ω
    rw [Pi.sub_apply, Finset.sum_coe_sort (Finset.univ \ A) fun j ↦ X j ω, sub_eq_iff_eq_add,
      Finset.sum_sdiff (Finset.subset_univ A)]
  have hXD (i : ι) : IndepFun (X i) ((fun ω ↦ ∑ j, X j ω) - fun ω ↦ ∑ j ∈ N i, X j ω) P := by
    rw [hsub]
    have hφ : Measurable fun u : ({i} : Finset ι) → ℝ ↦ u ⟨i, Finset.mem_singleton_self i⟩ := by
      fun_prop
    exact (hN.indepFun {i} (Finset.univ \ N i) (by simp)).comp hφ (ψ := fun u ↦ ∑ j, u j)
      (by fun_prop)
  have hXDT (i : ι) : IndepFun (X i * fun ω ↦ ∑ j ∈ N i, X j ω)
      ((fun ω ↦ ∑ j, X j ω) - fun ω ↦ ∑ j ∈ M i, X j ω) P := by
    have e : (X i * fun ω ↦ ∑ j ∈ N i, X j ω) =
        fun ω ↦ X i ω * ∑ j : ↥(N i), X j ω := by
      ext ω
      rw [Pi.mul_apply, Finset.sum_coe_sort (N i) fun j ↦ X j ω]
    rw [hsub, e]
    refine (hN.indepFun (N i) (Finset.univ \ M i) fun a ha b hb hab ↦ ?_).comp
      (φ := fun u ↦ u ⟨i, hN.mem_self i⟩ * ∑ j, u j) (ψ := fun u ↦ ∑ j, u j)
      (by fun_prop) (by fun_prop)
    exact (Finset.mem_sdiff.1 hb).2 (Finset.mem_biUnion.2 ⟨a, ha, hab⟩)
  refine (wassersteinEDist_map_sum_le_of_indepFun_sub hX (fun i ↦ hL (N i)) (fun i ↦ hL (M i)) hX0
    hXD hXDT hσ hvar).trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr
  exact sum_error_le_of_symm hX hN.mem_self hN.mem_comm hM hD hMK

end ProbabilityTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.JointlyConvexBregman
public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AddConst
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Convex.Integral
import TauCeti.MeasureTheory.Function.StronglyMeasurable.ContinuousOn

/-!
# The entropy of a function with respect to a convex function

For a convex function `Φ` on a normed space and a probability measure `μ`, the `Φ`-entropy of `f` is
the gap in Jensen's inequality,

`phiEntropy Φ μ f = ∫ Φ (f x) ∂μ - Φ (∫ f x ∂μ)`.

It is the entropy for `Φ x = x * log x` and the variance for `Φ x = ‖x‖ ^ 2`. The function may take
its values in any Banach space.

## Main results

* `MeasureTheory.integral_bregmanDiv`: the mean of the Bregman divergence from `f` to a point `y`
  is `∫ Φ (f x) ∂μ - Φ y - Φ'(y) (∫ f ∂μ - y)`.
* `MeasureTheory.integral_bregmanDiv_eq_phiEntropy_add`: it is the `Φ`-entropy plus the divergence
  from the mean to `y`. Hence **the mean minimizes the expected Bregman divergence**
  (`MeasureTheory.phiEntropy_le_integral_bregmanDiv`).
* `HasJointlyConvexBregman.bregmanDiv_integral_le`: **duality**. If `Φ` has a jointly convex Bregman
  divergence, then the divergence between the means of two functions is at most the mean of the
  divergence between the functions.
* `HasJointlyConvexBregman.integral_fderiv_sub_add_phiEntropy_le`: the same inequality as a lower
  bound of the `Φ`-entropy by affine functions of `f`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 4.16 and Section 14.1.
-/

public section

open Set Filter Topology TauCeti

namespace MeasureTheory

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {Φ : E → ℝ} {f g : Ω → E}

/-- The **`Φ`-entropy** of `f`: the gap `∫ Φ (f x) ∂μ - Φ (∫ f x ∂μ)` in Jensen's inequality. -/
noncomputable def phiEntropy (Φ : E → ℝ) (μ : Measure Ω) (f : Ω → E) : ℝ :=
  ∫ x, Φ (f x) ∂μ - Φ (∫ x, f x ∂μ)

theorem phiEntropy_def (Φ : E → ℝ) (μ : Measure Ω) (f : Ω → E) :
    phiEntropy Φ μ f = ∫ x, Φ (f x) ∂μ - Φ (∫ x, f x ∂μ) := by rfl

/-- The `Φ`-entropy for `Φ x = x * log x` is the entropy. -/
theorem phiEntropy_mul_log (μ : Measure Ω) (f : Ω → ℝ) :
    phiEntropy (fun x => x * Real.log x) μ f = μ.entropy f := by
  rw [phiEntropy_def, Measure.entropy_def]

/-- The `Φ`-entropy for `Φ x = x ^ 2` is the variance. -/
theorem phiEntropy_sq [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    phiEntropy (fun x : ℝ => x ^ 2) μ f = ProbabilityTheory.variance f μ := by
  rw [phiEntropy_def, ProbabilityTheory.variance_eq_sub hf]
  rfl

theorem phiEntropy_congr_ae (Φ : E → ℝ) (h : f =ᵐ[μ] g) : phiEntropy Φ μ f = phiEntropy Φ μ g := by
  rw [phiEntropy_def, phiEntropy_def, integral_congr_ae h,
    integral_congr_ae (h.mono fun x hx => congrArg Φ hx)]

/-- A constant has `Φ`-entropy zero. -/
@[simp]
theorem phiEntropy_const [CompleteSpace E] [IsProbabilityMeasure μ] (Φ : E → ℝ) (c : E) :
    phiEntropy Φ μ (fun _ => c) = 0 := by
  simp [phiEntropy_def]

/-- The `Φ`-entropy does not change under a measure-preserving equivalence. -/
theorem MeasurePreserving.phiEntropy_comp {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    {e : Ω ≃ᵐ Ω'} (h : MeasurePreserving e μ ν) (Φ : E → ℝ) (f : Ω' → E) :
    phiEntropy Φ μ (fun x => f (e x)) = phiEntropy Φ ν f := by
  rw [phiEntropy_def, phiEntropy_def, h.integral_comp' f, h.integral_comp' fun x => Φ (f x)]

variable [CompleteSpace E] [IsProbabilityMeasure μ]

/-- **Jensen's inequality**: the `Φ`-entropy is nonnegative. -/
theorem phiEntropy_nonneg {s : Set E} (hΦ : ConvexOn ℝ s Φ) (hc : ContinuousOn Φ s)
    (hs : IsClosed s) (hfs : ∀ᵐ x ∂μ, f x ∈ s) (hf : Integrable f μ)
    (hΦf : Integrable (fun x => Φ (f x)) μ) : 0 ≤ phiEntropy Φ μ f :=
  sub_nonneg.2 (hΦ.map_integral_le hc hs hfs hf hΦf)

/-- The mean of the difference between `Φ` and an affine function that agrees with it at `u`. -/
theorem integral_sub_sub_apply_sub {u : E} (hf : Integrable f μ)
    (hΦf : Integrable (fun x => Φ (f x)) μ) (J : E →L[ℝ] ℝ) :
    ∫ x, (Φ (f x) - Φ u - J (f x - u)) ∂μ = ∫ x, Φ (f x) ∂μ - Φ u - J (∫ x, f x ∂μ - u) := by
  have hfu : Integrable (fun x => f x - u) μ := hf.sub (integrable_const u)
  rw [integral_sub (f := fun x => Φ (f x) - Φ u) (hΦf.sub (integrable_const _))
    (J.integrable_comp hfu), J.integral_comp_comm hfu,
    integral_sub_const_of_isProbabilityMeasure μ f u hf,
    integral_sub_const_of_isProbabilityMeasure μ (fun x => Φ (f x)) _ hΦf]

omit [IsProbabilityMeasure μ] [CompleteSpace E] in
theorem integrable_bregmanDiv [IsFiniteMeasure μ] (hf : Integrable f μ)
    (hΦf : Integrable (fun x => Φ (f x)) μ) (y : E) :
    Integrable (fun x => bregmanDiv Φ (f x) y) μ := by
  simp only [bregmanDiv_def]
  exact (hΦf.sub (integrable_const _)).sub
    ((fderiv ℝ Φ y).integrable_comp (hf.sub (integrable_const y)))

/-- The mean of the Bregman divergence from `f` to a point `y`. -/
theorem integral_bregmanDiv (hf : Integrable f μ) (hΦf : Integrable (fun x => Φ (f x)) μ)
    (y : E) :
    ∫ x, bregmanDiv Φ (f x) y ∂μ =
      ∫ x, Φ (f x) ∂μ - Φ y - fderiv ℝ Φ y (∫ x, f x ∂μ - y) := by
  simp only [bregmanDiv_def]
  exact integral_sub_sub_apply_sub hf hΦf _

/-- The mean of the Bregman divergence from `f` to `y` is the `Φ`-entropy plus the divergence from
the mean of `f` to `y`. -/
theorem integral_bregmanDiv_eq_phiEntropy_add (hf : Integrable f μ)
    (hΦf : Integrable (fun x => Φ (f x)) μ) (y : E) :
    ∫ x, bregmanDiv Φ (f x) y ∂μ = phiEntropy Φ μ f + bregmanDiv Φ (∫ x, f x ∂μ) y := by
  rw [integral_bregmanDiv hf hΦf, phiEntropy_def, bregmanDiv_def]
  ring

/-- The `Φ`-entropy is the mean of the Bregman divergence from `f` to its mean. -/
theorem integral_bregmanDiv_integral (hf : Integrable f μ)
    (hΦf : Integrable (fun x => Φ (f x)) μ) :
    ∫ x, bregmanDiv Φ (f x) (∫ x, f x ∂μ) ∂μ = phiEntropy Φ μ f := by
  rw [integral_bregmanDiv_eq_phiEntropy_add hf hΦf, bregmanDiv_self, add_zero]

/-- **The mean minimizes the expected Bregman divergence** (Boucheron, Lugosi and Massart,
Theorem 4.16): for a convex function `Φ` and a point `y` where `Φ` is differentiable, the
`Φ`-entropy of `f` is at most the mean of the divergence from `f` to `y`. By
`integral_bregmanDiv_integral` there is equality if `y` is the mean of `f`. -/
theorem phiEntropy_le_integral_bregmanDiv {s : Set E} (hΦ : ConvexOn ℝ s Φ)
    (hf : Integrable f μ) (hΦf : Integrable (fun x => Φ (f x)) μ) (hm : ∫ x, f x ∂μ ∈ s)
    {y : E} (hy : y ∈ s) (hd : DifferentiableAt ℝ Φ y) :
    phiEntropy Φ μ f ≤ ∫ x, bregmanDiv Φ (f x) y ∂μ := by
  rw [integral_bregmanDiv_eq_phiEntropy_add hf hΦf]
  exact le_add_of_nonneg_right (hΦ.bregmanDiv_nonneg hm hy hd)

end MeasureTheory

open MeasureTheory

namespace HasJointlyConvexBregman

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {Φ : E → ℝ} {s : Set E} {f g : Ω → E}

/-- A point of `s` moved towards an interior point is in the interior. -/
theorem combo_mem_interior (h : HasJointlyConvexBregman Φ s) {x c : E} (hx : x ∈ s)
    (hc : c ∈ interior s) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (1 - t) • x + t • c ∈ interior s :=
  h.convexOn.1.combo_self_interior_mem_interior hx hc (sub_nonneg.2 ht.2) ht.1 (by ring)

/-- Moving the values of `f` towards an interior point changes `Φ ∘ f` by a bounded amount. -/
theorem abs_comp_combo_le (h : HasJointlyConvexBregman Φ s) {x c : E} (hx : x ∈ s)
    (hc : c ∈ interior s) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    |Φ ((1 - t) • x + t • c)| ≤ |Φ x| + |Φ c| + ‖fderiv ℝ Φ c‖ * ‖x - c‖ := by
  have ht' : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have h1 := h.convexOn.2 hx (interior_subset hc) ht' ht.1.le (by ring)
  have h2 := h.bregmanDiv_nonneg (interior_subset (h.combo_mem_interior hx hc ht)) hc
  have h3 : (1 - t) • x + t • c - c = (1 - t) • (x - c) := by module
  rw [bregmanDiv_def, h3, map_smul, smul_eq_mul] at h2
  have h4 := (fderiv ℝ Φ c).le_opNorm (x - c)
  rw [Real.norm_eq_abs] at h4
  have h5 : |(1 - t) * fderiv ℝ Φ c (x - c)| ≤ ‖fderiv ℝ Φ c‖ * ‖x - c‖ := by
    rw [abs_mul, abs_of_nonneg ht']
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [ht.1])).trans h4
  have h6 : 0 ≤ ‖fderiv ℝ Φ c‖ * ‖x - c‖ := by positivity
  simp only [smul_eq_mul] at h1
  have h7 : (1 - t) * Φ x ≤ |Φ x| := (mul_le_mul_of_nonneg_left (le_abs_self _) ht').trans
    (mul_le_of_le_one_left (abs_nonneg _) (by linarith [ht.1]))
  have h8 : t * Φ c ≤ |Φ c| := (mul_le_mul_of_nonneg_left (le_abs_self _) ht.1.le).trans
    (mul_le_of_le_one_left (abs_nonneg _) ht.2)
  exact abs_le.2 ⟨by linarith [neg_abs_le (Φ c), (abs_le.1 h5).1, abs_nonneg (Φ x)], by linarith⟩

theorem tendsto_comp_combo (h : HasJointlyConvexBregman Φ s) {x c : E} (hx : x ∈ s)
    (hc : c ∈ interior s) :
    Tendsto (fun t : ℝ => Φ ((1 - t) • x + t • c)) (𝓝[>] 0) (𝓝 (Φ x)) := by
  have h1 : Tendsto (fun t : ℝ => (1 - t) • x + t • c) (𝓝[>] 0) (𝓝 x) :=
    (Continuous.tendsto' (by fun_prop) 0 x (by simp)).mono_left nhdsWithin_le_nhds
  refine (h.continuousOn x hx).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩)
  filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
  exact interior_subset (h.combo_mem_interior hx hc ht)

variable [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem aestronglyMeasurable_comp_combo (h : HasJointlyConvexBregman Φ s)
    (hf : AEStronglyMeasurable f μ) (hfs : ∀ᵐ x ∂μ, f x ∈ s) {c : E} (hc : c ∈ interior s) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) :
    AEStronglyMeasurable (fun x => Φ ((1 - t) • f x + t • c)) μ :=
  h.continuousOn.comp_aestronglyMeasurable
    ((hf.const_smul _).add aestronglyMeasurable_const)
    (hfs.mono fun _ hx => interior_subset (h.combo_mem_interior hx hc ht))

theorem integrable_comp_combo (h : HasJointlyConvexBregman Φ s) (hf : Integrable f μ)
    (hfs : ∀ᵐ x ∂μ, f x ∈ s) (hΦf : Integrable (fun x => Φ (f x)) μ) {c : E}
    (hc : c ∈ interior s) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    Integrable (fun x => Φ ((1 - t) • f x + t • c)) μ :=
  ((hΦf.abs.add (integrable_const |Φ c|)).add
    ((hf.sub (integrable_const c)).norm.const_mul ‖fderiv ℝ Φ c‖)).mono'
    (h.aestronglyMeasurable_comp_combo hf.1 hfs hc ht)
    (hfs.mono fun _ hx => h.abs_comp_combo_le hx hc ht)

/-- The mean of `Φ ∘ f` is the limit when the values of `f` are moved towards an interior point. -/
theorem tendsto_integral_comp_combo (h : HasJointlyConvexBregman Φ s) (hf : Integrable f μ)
    (hfs : ∀ᵐ x ∂μ, f x ∈ s) (hΦf : Integrable (fun x => Φ (f x)) μ) {c : E}
    (hc : c ∈ interior s) :
    Tendsto (fun t : ℝ => ∫ x, Φ ((1 - t) • f x + t • c) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, Φ (f x) ∂μ)) := by
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => |Φ (f x)| + |Φ c| + ‖fderiv ℝ Φ c‖ * ‖f x - c‖)
    (hev.mono fun t ht => h.aestronglyMeasurable_comp_combo hf.1 hfs hc ht)
    (hev.mono fun t ht => hfs.mono fun _ hx => h.abs_comp_combo_le hx hc ht)
    ((hΦf.abs.add (integrable_const |Φ c|)).add
      ((hf.sub (integrable_const c)).norm.const_mul ‖fderiv ℝ Φ c‖))
    (hfs.mono fun _ hx => h.tendsto_comp_combo hx hc)

/-- **Duality** (Boucheron, Lugosi and Massart, Lemma 14.2 and (14.3)): the Bregman divergence
between the means of `f` and `g` is at most the mean of the divergence between `f` and `g`. It is
Jensen's inequality for the divergence as a convex function of two variables. -/
theorem bregmanDiv_integral_le [CompleteSpace E] (h : HasJointlyConvexBregman Φ s)
    (hf : Integrable f μ) (hfs : ∀ᵐ x ∂μ, f x ∈ s) (hg : Integrable g μ)
    (hgs : ∀ᵐ x ∂μ, g x ∈ interior s) (hi : Integrable (fun x => bregmanDiv Φ (f x) (g x)) μ) :
    bregmanDiv Φ (∫ x, f x ∂μ) (∫ x, g x ∂μ) ≤ ∫ x, bregmanDiv Φ (f x) (g x) ∂μ := by
  have hint := h.convexOn.1.interior
  have hfm : ∫ x, f x ∂μ ∈ s := h.convexOn.1.integral_mem h.isClosed hfs hf
  have hgm : ∫ x, g x ∂μ ∈ interior s := hint.integral_mem_of_isOpen isOpen_interior hgs hg
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  -- Move the values of `f` towards those of `g`, where the divergence is convex.
  refine le_of_tendsto (f := fun t : ℝ => bregmanDiv Φ ((1 - t) • ∫ x, f x ∂μ + t • ∫ x, g x ∂μ)
    (∫ x, g x ∂μ)) (x := 𝓝[>] 0) ?_ (hev.mono fun t ht => ?_)
  · have h1 : Tendsto (fun t : ℝ => (1 - t) • ∫ x, f x ∂μ + t • ∫ x, g x ∂μ) (𝓝[>] 0)
        (𝓝 (∫ x, f x ∂μ)) :=
      (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    simp only [bregmanDiv_def]
    exact ((h.tendsto_comp_combo hfm hgm).sub_const _).sub
      (((fderiv ℝ Φ _).continuous.tendsto _).comp (h1.sub_const _))
  have ht' : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hle : ∀ᵐ x ∂μ, bregmanDiv Φ ((1 - t) • f x + t • g x) (g x) ≤ bregmanDiv Φ (f x) (g x) := by
    filter_upwards [hfs, hgs] with x hx hy
    have h1 := h.convexOn.2 hx (interior_subset hy) ht' ht.1.le (by ring)
    have h2 := h.bregmanDiv_nonneg hx hy
    have h3 : (1 - t) • f x + t • g x - g x = (1 - t) • (f x - g x) := by module
    have h4 := mul_nonneg ht.1.le h2
    simp only [smul_eq_mul] at h1
    rw [bregmanDiv_def] at h4 ⊢
    rw [h3, map_smul, smul_eq_mul, bregmanDiv_def]
    linarith
  have hmem : ∀ᵐ x ∂μ, ((1 - t) • f x + t • g x, g x) ∈ interior s ×ˢ interior s := by
    filter_upwards [hfs, hgs] with x hx hy using ⟨h.combo_mem_interior hx hy ht, hy⟩
  have hft : Integrable (fun x => (1 - t) • f x + t • g x) μ := (hf.smul _).add (hg.smul _)
  have hDc := h.continuousOn_bregmanDiv.mono (prod_mono_left interior_subset)
  have hDi : Integrable (fun x => bregmanDiv Φ ((1 - t) • f x + t • g x) (g x)) μ := by
    refine hi.mono' (hDc.comp_aestronglyMeasurable (hft.prodMk hg).1 hmem) ?_
    filter_upwards [hle, hmem] with x hx hy
    rwa [Real.norm_of_nonneg (h.bregmanDiv_nonneg (interior_subset hy.1) hy.2)]
  have hJ := h.convexOn_bregmanDiv.map_integral_le_of_isOpen hDc
    (isOpen_interior.prod isOpen_interior) hmem (hft.prodMk hg) hDi
  have hm : ∫ x, ((1 - t) • f x + t • g x) ∂μ = (1 - t) • ∫ x, f x ∂μ + t • ∫ x, g x ∂μ :=
    (integral_add (hf.smul _) (hg.smul _)).trans (by simp only [Pi.smul_apply, integral_smul])
  rw [integral_pair hft hg, hm] at hJ
  exact hJ.trans (integral_mono_ae hDi hi hle)

/-- **The duality formula** (Boucheron, Lugosi and Massart, Lemma 14.2 and Remark 14.4): the
`Φ`-entropy of `f` is at least `∫ (Φ'(g) - Φ'(∫ g)) (f - g) + H_Φ(g)`, with equality for `g = f`. So
it is a supremum of affine functions of `f`. -/
theorem integral_fderiv_sub_add_phiEntropy_le [CompleteSpace E] (h : HasJointlyConvexBregman Φ s)
    (hf : Integrable f μ) (hfs : ∀ᵐ x ∂μ, f x ∈ s) (hΦf : Integrable (fun x => Φ (f x)) μ)
    (hg : Integrable g μ) (hgs : ∀ᵐ x ∂μ, g x ∈ interior s)
    (hΦg : Integrable (fun x => Φ (g x)) μ)
    (hi : Integrable (fun x => fderiv ℝ Φ (g x) (f x - g x)) μ) :
    ∫ x, (fderiv ℝ Φ (g x) - fderiv ℝ Φ (∫ y, g y ∂μ)) (f x - g x) ∂μ + phiEntropy Φ μ g ≤
      phiEntropy Φ μ f := by
  have hfg : Integrable (fun x => f x - g x) μ := hf.sub hg
  have hsub : Integrable (fun x => Φ (f x) - Φ (g x)) μ := hΦf.sub hΦg
  have hD : Integrable (fun x => bregmanDiv Φ (f x) (g x)) μ := by
    simp only [bregmanDiv_def]
    exact hsub.sub hi
  have key := h.bregmanDiv_integral_le hf hfs hg hgs hD
  simp only [bregmanDiv_def] at key
  rw [integral_sub hsub hi, integral_sub hΦf hΦg] at key
  simp only [sub_apply]
  rw [integral_sub hi ((fderiv ℝ Φ _).integrable_comp hfg),
    (fderiv ℝ Φ _).integral_comp_comm hfg, integral_sub hf hg, phiEntropy_def, phiEntropy_def]
  linarith

end HasJointlyConvexBregman

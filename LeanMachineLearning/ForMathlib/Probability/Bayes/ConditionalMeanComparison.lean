/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.ParallelComp
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.ProductKernel

/-!
# Conditional means under a loss of information

Let `P` be the joint law of data `d` and a parameter `x`, and let `z` be a random function of `d`
with the law `κ d`. So `z` contains no more information on `x` than `d`. Let `m d` and `m' z` be the
conditional means of a bounded function `k x` given `d` and given `z`. Then `E φ(m') ≤ E φ(m)` if
`φ` has a supporting line at every point.

Conditional means enter only through the identity `E [k f(d)] = E [m(d) f(d)]` for all bounded
functions `f`. So no regular conditional laws and no standard Borel spaces are necessary. If the
joint law has a density, then the identity holds for the quotient of two integrals of the density.

`ProbabilityTheory.integral_convex_posteriorMean_comp_le` is the version for the posterior laws of
Mathlib, with values in a Banach space, for standard Borel spaces.

## Main results

* `ProbabilityTheory.integral_comp_conditionalMean_le`: the inequality.
* `ProbabilityTheory.integral_mul_withDensity_eq_integral_div_mul`: the quotient of two integrals of
  the density is a conditional mean.
* `ProbabilityTheory.integral_mul_comp_posteriorMean_le`: the inequality for laws with densities.
* `ProbabilityTheory.integral_mul_comp_posteriorMean_pi_le`: the inequality for independent
  observations, each with its own loss of information.

## References

* D. Blackwell, *Equivalent comparisons of experiments*, Ann. Math. Statist. 24 (1953), 265--272,
  for the comparison of experiments by convex functions of the posterior law.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {X D Z : Type*} [MeasurableSpace X] [MeasurableSpace D] [MeasurableSpace Z]
  {P : Measure (D × X)} {Q : Measure (Z × X)} {κ : Kernel D Z} {k : X → ℝ} {m : D → ℝ} {m' : Z → ℝ}
  {K C B : ℝ}

/-- The mean of a function of the parameter and the new data. -/
theorem integral_eq_of_parallelComp_comp_eq [IsMarkovKernel κ]
    (hQ : (κ ∥ₖ Kernel.id (α := X)) ∘ₘ P = Q) {F : Z × X → ℝ} (hF : Measurable F)
    (hi : Integrable F Q) : ∫ q, F q ∂Q = ∫ p, ∫ z, F (z, p.2) ∂κ p.1 ∂P := by
  subst hQ
  rw [Measure.integral_bind (Kernel.aemeasurable _) hi]
  refine integral_congr_ae (.of_forall fun p => ?_)
  beta_reduce
  rw [Kernel.parallelComp_apply, Kernel.id_apply, Measure.prod_dirac,
    integral_map measurable_prodMk_right.aemeasurable hF.aestronglyMeasurable]

/-- A bounded measurable function is integrable for a finite measure. -/
private theorem integrable_of_norm_le {Ω : Type*} [MeasurableSpace Ω] {u : Ω → ℝ} {A : ℝ}
    (hu : Measurable u) (h : ∀ x, ‖u x‖ ≤ A) (ν : Measure Ω) [IsFiniteMeasure ν] :
    Integrable u ν :=
  .of_bound hu.aestronglyMeasurable A (.of_forall h)

/-- The product of a bounded function of the first variable and a bounded function. -/
private theorem integrable_fst_mul {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {u : Ω' → ℝ} {v : Ω' × Ω → ℝ} {A A' : ℝ} (hu : Measurable u) (hv : Measurable v)
    (huA : ∀ x, ‖u x‖ ≤ A) (hvA : ∀ p, ‖v p‖ ≤ A') (ν : Measure (Ω' × Ω)) [IsFiniteMeasure ν] :
    Integrable (fun p => u p.1 * v p) ν :=
  integrable_of_norm_le ((hu.comp measurable_fst).mul hv) (fun p => (norm_mul_le _ _).trans
    (mul_le_mul (huA p.1) (hvA p) (norm_nonneg _) ((norm_nonneg _).trans (huA p.1)))) ν

/-- The mean of `u + v * t` for bounded functions `u` and `v` and a constant `t`. -/
private theorem integrable_and_integral_add_mul_const {Ω : Type*} [MeasurableSpace Ω]
    {u v : Ω → ℝ} {A A' : ℝ} (hu : Measurable u) (hv : Measurable v) (huA : ∀ x, ‖u x‖ ≤ A)
    (hvA : ∀ x, ‖v x‖ ≤ A') (ν : Measure Ω) [IsFiniteMeasure ν] (t : ℝ) :
    Integrable (fun x => u x + v x * t) ν ∧
      ∫ x, (u x + v x * t) ∂ν = ∫ x, u x ∂ν + (∫ x, v x ∂ν) * t := by
  have i1 := integrable_of_norm_le hu huA ν
  have i2 := (integrable_of_norm_le hv hvA ν).mul_const t
  exact ⟨i1.add i2, (integral_add i1 i2).trans (by rw [integral_mul_const])⟩

/-- **A loss of information does not increase the mean of a convex function of the conditional
mean.** The law of the parameter and the data is `P`. The data are replaced by a random function of
the data with the Markov kernel `κ`, and `Q` is the law of the parameter and the new data. The
functions `m` and `m'` are the conditional means of `k` given the data and given the new data. The
function `φ` has a supporting line with the slope `c s` at every point `s` of `[-K, K]`. -/
theorem integral_comp_conditionalMean_le [IsFiniteMeasure P] [IsMarkovKernel κ]
    (hQ : (κ ∥ₖ Kernel.id (α := X)) ∘ₘ P = Q)
    (hk : Measurable k) (hkK : ∀ x, |k x| ≤ K) (hm : Measurable m) (hmK : ∀ d, |m d| ≤ K)
    (hm' : Measurable m') (hmK' : ∀ z, |m' z| ≤ K)
    (h : ∀ f : D → ℝ, Measurable f → (∃ A, ∀ d, |f d| ≤ A) →
      ∫ p, k p.2 * f p.1 ∂P = ∫ p, m p.1 * f p.1 ∂P)
    (h' : ∀ f : Z → ℝ, Measurable f → (∃ A, ∀ z, |f z| ≤ A) →
      ∫ q, k q.2 * f q.1 ∂Q = ∫ q, m' q.1 * f q.1 ∂Q)
    {φ c : ℝ → ℝ} (hφ : Measurable φ) (hφB : ∀ t, |t| ≤ K → |φ t| ≤ B) (hc : Measurable c)
    (hcC : ∀ t, |t| ≤ K → |c t| ≤ C)
    (hφc : ∀ s t, |s| ≤ K → |t| ≤ K → φ s + c s * (t - s) ≤ φ t) :
    ∫ q, φ (m' q.1) ∂Q ≤ ∫ p, φ (m p.1) ∂P := by
  have hQf : IsFiniteMeasure Q := hQ ▸ inferInstance
  have hc1 (z : Z) : |c (m' z)| ≤ C := hcC _ (hmK' z)
  -- the two functions of the old data: the integrand is `a z + k x * c (m' z)`
  set a : Z → ℝ := fun z => φ (m' z) - c (m' z) * m' z with ha
  have ham : Measurable a := (hφ.comp hm').sub ((hc.comp hm').mul hm')
  have haB (z : Z) : ‖a z‖ ≤ B + C * K :=
    (norm_sub_le _ _).trans (add_le_add (hφB _ (hmK' z)) ((norm_mul_le _ _).trans
      (mul_le_mul (hc1 z) (hmK' z) (norm_nonneg _) ((abs_nonneg _).trans (hc1 z)))))
  have hcm : Measurable fun z => c (m' z) := hc.comp hm'
  set f : D → ℝ := fun d => ∫ z, c (m' z) ∂κ d with hf
  set A : D → ℝ := fun d => ∫ z, a z ∂κ d with hA
  have hfm : Measurable f := (hcm.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hAm : Measurable A := (ham.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hfC (d : D) : ‖f d‖ ≤ C := norm_integral_le_of_ae_norm_le (.of_forall hc1)
  have hAB (d : D) : ‖A d‖ ≤ B + C * K := norm_integral_le_of_ae_norm_le (.of_forall haB)
  have hAi : Integrable (fun p : D × X => A p.1) P :=
    integrable_of_norm_le (hAm.comp measurable_fst) (fun p => hAB p.1) P
  have hkf : Integrable (fun p : D × X => f p.1 * k p.2) P :=
    integrable_fst_mul hfm (hk.comp measurable_snd) hfC (fun p => hkK p.2) P
  have hmf : Integrable (fun p : D × X => f p.1 * m p.1) P :=
    integrable_fst_mul hfm (hm.comp measurable_fst) hfC (fun p => hmK p.1) P
  have hkc : Integrable (fun q : Z × X => c (m' q.1) * k q.2) Q :=
    integrable_fst_mul hcm (hk.comp measurable_snd) hc1 (fun p => hkK p.2) Q
  have hmc : Integrable (fun q : Z × X => c (m' q.1) * m' q.1) Q :=
    integrable_fst_mul hcm (hm'.comp measurable_fst) hc1 (fun p => hmK' p.1) Q
  have haQ : Integrable (fun q : Z × X => a q.1) Q :=
    integrable_of_norm_le (ham.comp measurable_fst) (fun q => haB q.1) Q
  have hac (d : D) (t : ℝ) := integrable_and_integral_add_mul_const ham hcm haB hc1 (κ d) t
  have h1 := h f hfm ⟨C, hfC⟩
  have h2 := h' _ hcm ⟨C, hc1⟩
  simp only [mul_comm (k _), mul_comm (m _), mul_comm (m' _)] at h1 h2
  calc ∫ q, φ (m' q.1) ∂Q = ∫ q, (a q.1 + c (m' q.1) * m' q.1) ∂Q := by
        simp only [ha, sub_add_cancel]
    _ = ∫ q, (a q.1 + c (m' q.1) * k q.2) ∂Q := by
        rw [integral_add haQ hmc, integral_add haQ hkc, h2]
    _ = ∫ p, (A p.1 + f p.1 * k p.2) ∂P := by
        have hF : Measurable fun q : Z × X => a q.1 + c (m' q.1) * k q.2 :=
          (ham.comp measurable_fst).add ((hcm.comp measurable_fst).mul (hk.comp measurable_snd))
        rw [integral_eq_of_parallelComp_comp_eq hQ hF (haQ.add hkc)]
        exact integral_congr_ae (.of_forall fun p => (hac p.1 (k p.2)).2)
    _ = ∫ p, (A p.1 + f p.1 * m p.1) ∂P := by
        rw [integral_add hAi hkf, integral_add hAi hmf, h1]
    _ ≤ ∫ p, φ (m p.1) ∂P := by
        refine integral_mono (hAi.add hmf) (integrable_of_norm_le
          (hφ.comp (hm.comp measurable_fst)) (fun p => hφB _ (hmK p.1)) P) fun p => ?_
        refine (hac p.1 (m p.1)).2.symm.trans_le ((integral_mono (hac p.1 (m p.1)).1
          (integrable_const (φ (m p.1))) fun z => ?_).trans_eq (by simp))
        have h3 := hφc _ _ (hmK' z) (hmK p.1)
        simp only [ha]
        linarith

/-! ### Joint laws with a density -/

variable {μ : Measure X} {ν : Measure D} {ρ : Measure Z} {L : D → X → ℝ} {L' : Z → X → ℝ}

/-- The mean of a bounded function for a weight is at most the bound. -/
theorem abs_integral_mul_div_integral_le (hkK : ∀ x, |k x| ≤ K) (hK : 0 ≤ K) {w : X → ℝ}
    (hw : ∀ x, 0 ≤ w x) : |(∫ x, k x * w x ∂μ) / ∫ x, w x ∂μ| ≤ K := by
  by_cases hi : Integrable w μ
  · have h0 : 0 ≤ ∫ x, w x ∂μ := integral_nonneg hw
    rw [abs_div, abs_of_nonneg h0]
    refine div_le_of_le_mul₀ h0 hK ?_
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (hi.const_mul K) (.of_forall fun x =>
      (norm_mul_le _ _).trans
        (mul_le_mul (hkK x) (Real.norm_of_nonneg (hw x)).le (norm_nonneg _) hK))
  · simpa [integral_undef hi] using hK

/-- The quotient of two integrals of the density is a measurable function of the data. -/
theorem measurable_integral_mul_div_integral [SFinite μ] (hL : Measurable (Function.uncurry L))
    (hk : Measurable k) : Measurable fun d => (∫ x, k x * L d x ∂μ) / ∫ x, L d x ∂μ :=
  (((hk.comp measurable_snd).mul hL).stronglyMeasurable.integral_prod_right').measurable.div
    hL.stronglyMeasurable.integral_prod_right'.measurable

/-- **The quotient of two integrals of the density is a conditional mean.** The data and the
parameter have the joint density `L d x` with respect to `ν.prod μ`. -/
theorem integral_mul_withDensity_eq_integral_div_mul [SFinite μ] [SFinite ν]
    (hL : Measurable (Function.uncurry L)) (hL0 : ∀ d x, 0 ≤ L d x)
    (hLi : Integrable (fun p : D × X => L p.1 p.2) (ν.prod μ)) (hk : Measurable k)
    (hkK : ∀ x, |k x| ≤ K) (hK : 0 ≤ K) {f : D → ℝ} (hf : Measurable f)
    (hfC : ∃ A, ∀ d, |f d| ≤ A) :
    ∫ p, k p.2 * f p.1 ∂(ν.prod μ).withDensity (fun p => ENNReal.ofReal (L p.1 p.2)) =
      ∫ p, (∫ x, k x * L p.1 x ∂μ) / (∫ x, L p.1 x ∂μ) * f p.1
        ∂(ν.prod μ).withDensity fun p => ENNReal.ofReal (L p.1 p.2) := by
  obtain ⟨A, hA⟩ := hfC
  have hLm : Measurable fun p : D × X => L p.1 p.2 := hL
  have hm := measurable_integral_mul_div_integral (μ := μ) hL hk
  have hb {u : D × X → ℝ} (hu : Measurable u) (huK : ∀ p, ‖u p‖ ≤ K * A) :
      Integrable (fun p : D × X => L p.1 p.2 * u p) (ν.prod μ) :=
    hLi.mul_bdd hu.aestronglyMeasurable (.of_forall huK)
  have hbd {a b : ℝ} (ha : |a| ≤ K) (hb : |b| ≤ A) : ‖a * b‖ ≤ K * A :=
    (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) hK)
  rw [TauCeti.MeasureTheory.integral_withDensity_ofReal hLm.aemeasurable
      (.of_forall fun p => hL0 _ _),
    TauCeti.MeasureTheory.integral_withDensity_ofReal hLm.aemeasurable
      (.of_forall fun p => hL0 _ _)]
  simp only [smul_eq_mul]
  rw [integral_prod _ (hb (u := fun p => k p.2 * f p.1)
      ((hk.comp measurable_snd).mul (hf.comp measurable_fst))
      fun p => hbd (hkK p.2) (hA p.1)),
    integral_prod _ (hb (u := fun p => (∫ x, k x * L p.1 x ∂μ) / (∫ x, L p.1 x ∂μ) * f p.1)
      ((hm.comp measurable_fst).mul (hf.comp measurable_fst))
      fun p => hbd (abs_integral_mul_div_integral_le hkK hK (hL0 p.1)) (hA p.1))]
  refine integral_congr_ae (hLi.prod_right_ae.mono fun d hd => ?_)
  dsimp only at hd ⊢
  have h1 : ∫ x, L d x * (k x * f d) ∂μ = (∫ x, k x * L d x ∂μ) * f d := by
    rw [← integral_mul_const]
    exact integral_congr_ae (.of_forall fun x => by ring)
  rw [h1, integral_mul_const]
  rcases eq_or_ne (∫ x, L d x ∂μ) 0 with h0 | h0
  · have h2 := (integral_eq_zero_iff_of_nonneg (hL0 d) hd).1 h0
    rw [h0, integral_eq_zero_of_ae (h2.mono fun x hx => by simp [hx]), zero_mul, zero_mul]
  · field_simp

/-- If the law of the new data given the parameter `x` has the density `L' · x`, then the joint law
of the new data and the parameter has the density `L'`. -/
theorem parallelComp_id_comp_withDensity [SFinite μ] [SFinite ν] [SFinite ρ] [IsSFiniteKernel κ]
    (hL : Measurable (Function.uncurry L)) (hL' : Measurable (Function.uncurry L'))
    (h : ∀ᵐ x ∂μ, κ ∘ₘ ν.withDensity (fun d => ENNReal.ofReal (L d x)) =
      ρ.withDensity fun z => ENNReal.ofReal (L' z x)) :
    (κ ∥ₖ Kernel.id (α := X)) ∘ₘ (ν.prod μ).withDensity (fun p => ENNReal.ofReal (L p.1 p.2)) =
      (ρ.prod μ).withDensity fun q => ENNReal.ofReal (L' q.1 q.2) := by
  have hLm : Measurable fun p : D × X => ENNReal.ofReal (L p.1 p.2) := hL.ennreal_ofReal
  have hLm' : Measurable fun p : Z × X => ENNReal.ofReal (L' p.1 p.2) := hL'.ennreal_ofReal
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hκ : Measurable fun p : D × X => ∫⁻ z, F (z, p.2) ∂κ p.1 := by
    have h1 : Measurable fun r : (D × X) × Z => F (r.2, r.1.2) :=
      hF.comp (measurable_snd.prodMk measurable_fst.snd)
    exact h1.lintegral_kernel_prod_right' (κ := κ.comap Prod.fst measurable_fst)
  calc _ = ∫⁻ p, ∫⁻ z, F (z, p.2) ∂κ p.1
          ∂(ν.prod μ).withDensity (fun p => ENNReal.ofReal (L p.1 p.2)) := by
        rw [Measure.lintegral_bind (Kernel.aemeasurable _) hF.aemeasurable]
        refine lintegral_congr fun p => ?_
        rw [Kernel.parallelComp_apply, Kernel.id_apply, Measure.prod_dirac,
          lintegral_map hF measurable_prodMk_right]
    _ = ∫⁻ x, ∫⁻ d, ENNReal.ofReal (L d x) * ∫⁻ z, F (z, x) ∂κ d ∂ν ∂μ := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hLm hκ,
          lintegral_prod_symm _ (hLm.mul hκ).aemeasurable]
        rfl
    _ = ∫⁻ x, ∫⁻ z, ENNReal.ofReal (L' z x) * F (z, x) ∂ρ ∂μ := by
        refine lintegral_congr_ae (h.mono fun x hx => ?_)
        have hFx : Measurable fun z => F (z, x) := hF.comp measurable_prodMk_right
        have h1 := lintegral_withDensity_eq_lintegral_mul ν
          (hLm.comp (measurable_prodMk_right (y := x))) (hFx.lintegral_kernel (κ := κ))
        have h2 := lintegral_withDensity_eq_lintegral_mul ρ
          (hLm'.comp (measurable_prodMk_right (y := x))) hFx
        refine h1.symm.trans (Eq.trans ?_ h2)
        rw [← Measure.lintegral_bind κ.aemeasurable hFx.aemeasurable]
        exact congrArg (fun m : Measure Z => ∫⁻ z, F (z, x) ∂m) hx
    _ = _ := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hLm' hF,
          lintegral_prod_symm _ (hLm'.mul hF).aemeasurable]
        rfl

/-- If a Markov kernel maps the laws with the densities `L · x` to the laws with the densities
`L' · x`, and the joint density `L` is integrable, then `L'` is integrable. -/
theorem integrable_of_comp_withDensity_eq [SFinite μ] [SFinite ν] [SFinite ρ] [IsMarkovKernel κ]
    (hL : Measurable (Function.uncurry L))
    (hLi : Integrable (fun p : D × X => L p.1 p.2) (ν.prod μ))
    (hL' : Measurable (Function.uncurry L')) (hL0' : ∀ z x, 0 ≤ L' z x)
    (hκ : ∀ᵐ x ∂μ, κ ∘ₘ ν.withDensity (fun d => ENNReal.ofReal (L d x)) =
      ρ.withDensity fun z => ENNReal.ofReal (L' z x)) :
    Integrable (fun p : Z × X => L' p.1 p.2) (ρ.prod μ) := by
  have hQ := parallelComp_id_comp_withDensity hL hL' hκ
  have hP : IsFiniteMeasure ((ν.prod μ).withDensity fun p => ENNReal.ofReal (L p.1 p.2)) :=
    isFiniteMeasure_withDensity_ofReal hLi.2
  have hQf : IsFiniteMeasure ((ρ.prod μ).withDensity fun q => ENNReal.ofReal (L' q.1 q.2)) :=
    hQ ▸ inferInstance
  exact TauCeti.MeasureTheory.integrable_of_eq_withDensity rfl hL'.aemeasurable
    (.of_forall fun q => hL0' _ _)

/-- The mean of a bounded function of the data for a joint law with a density. -/
private theorem integral_fst_withDensity [SFinite μ] [SFinite ν]
    (hL : Measurable (Function.uncurry L)) (hL0 : ∀ d x, 0 ≤ L d x)
    (hLi : Integrable (fun p : D × X => L p.1 p.2) (ν.prod μ)) {u : D → ℝ} (hu : Measurable u)
    (huB : ∀ d, |u d| ≤ B) :
    ∫ p, u p.1 ∂(ν.prod μ).withDensity (fun p => ENNReal.ofReal (L p.1 p.2)) =
      ∫ d, (∫ x, L d x ∂μ) * u d ∂ν := by
  have hLm : Measurable fun p : D × X => L p.1 p.2 := hL
  rw [TauCeti.MeasureTheory.integral_withDensity_ofReal hLm.aemeasurable
    (.of_forall fun p => hL0 _ _)]
  simp only [smul_eq_mul]
  rw [integral_prod (fun p : D × X => L p.1 p.2 * u p.1) (hLi.mul_bdd
    (hu.comp measurable_fst).aestronglyMeasurable (.of_forall fun p => huB p.1))]
  simp only [integral_mul_const]

/-- **A loss of information does not increase the mean of a convex function of the posterior mean,
for laws with densities.** The data `d` have the density `L d x` with respect to `ν` given the
parameter `x`, which has the law `μ`. The data `z` are obtained from `d` by the Markov kernel `κ`,
and they have the density `L' z x` with respect to `ρ`. The function `φ` has a supporting line with
the slope `c s` at every point `s` of `[-K, K]`, and `|k| ≤ K`. -/
theorem integral_mul_comp_posteriorMean_le [SFinite μ] [SFinite ν] [SFinite ρ]
    [IsMarkovKernel κ] (hL : Measurable (Function.uncurry L)) (hL0 : ∀ d x, 0 ≤ L d x)
    (hLi : Integrable (fun p : D × X => L p.1 p.2) (ν.prod μ))
    (hL' : Measurable (Function.uncurry L')) (hL0' : ∀ z x, 0 ≤ L' z x)
    (hκ : ∀ᵐ x ∂μ, κ ∘ₘ ν.withDensity (fun d => ENNReal.ofReal (L d x)) =
      ρ.withDensity fun z => ENNReal.ofReal (L' z x))
    (hk : Measurable k) (hkK : ∀ x, |k x| ≤ K) (hK : 0 ≤ K)
    {φ c : ℝ → ℝ} (hφ : Measurable φ) (hφB : ∀ t, |t| ≤ K → |φ t| ≤ B) (hc : Measurable c)
    (hcC : ∀ t, |t| ≤ K → |c t| ≤ C)
    (hφc : ∀ s t, |s| ≤ K → |t| ≤ K → φ s + c s * (t - s) ≤ φ t) :
    ∫ z, (∫ x, L' z x ∂μ) * φ ((∫ x, k x * L' z x ∂μ) / ∫ x, L' z x ∂μ) ∂ρ ≤
      ∫ d, (∫ x, L d x ∂μ) * φ ((∫ x, k x * L d x ∂μ) / ∫ x, L d x ∂μ) ∂ν := by
  have hQ := parallelComp_id_comp_withDensity hL hL' hκ
  have hP : IsFiniteMeasure ((ν.prod μ).withDensity fun p => ENNReal.ofReal (L p.1 p.2)) :=
    isFiniteMeasure_withDensity_ofReal hLi.2
  have hQf : IsFiniteMeasure ((ρ.prod μ).withDensity fun q => ENNReal.ofReal (L' q.1 q.2)) :=
    hQ ▸ inferInstance
  have hLi' := integrable_of_comp_withDensity_eq hL hLi hL' hL0' hκ
  have hm := measurable_integral_mul_div_integral (μ := μ) hL hk
  have hm' := measurable_integral_mul_div_integral (μ := μ) hL' hk
  have hmK (d : D) := abs_integral_mul_div_integral_le (μ := μ) hkK hK (hL0 d)
  have hmK' (z : Z) := abs_integral_mul_div_integral_le (μ := μ) hkK hK (hL0' z)
  have h1 := integral_fst_withDensity hL hL0 hLi (hφ.comp hm) fun d => hφB _ (hmK d)
  have h2 := integral_fst_withDensity hL' hL0' hLi' (hφ.comp hm') fun z => hφB _ (hmK' z)
  refine h2.symm.trans_le (le_of_le_of_eq ?_ h1)
  exact integral_comp_conditionalMean_le hQ hk hkK hm hmK hm' hmK'
    (fun f hf hfC => integral_mul_withDensity_eq_integral_div_mul hL hL0 hLi hk hkK hK hf hfC)
    (fun f hf hfC => integral_mul_withDensity_eq_integral_div_mul hL' hL0' hLi' hk hkK hK hf hfC)
    hφ hφB hc hcC hφc

/-! ### Independent observations -/

section Independent

variable {J : Type*} [Fintype J] {D Z : J → Type*} [∀ j, MeasurableSpace (D j)]
  [∀ j, MeasurableSpace (Z j)] {ν : ∀ j, Measure (D j)} [∀ j, SigmaFinite (ν j)]
  {ρ : ∀ j, Measure (Z j)} [∀ j, SigmaFinite (ρ j)] {κ : ∀ j, Kernel (D j) (Z j)}
  [∀ j, IsMarkovKernel (κ j)] {L : ∀ j, D j → X → ℝ} {L' : ∀ j, Z j → X → ℝ}

omit [MeasurableSpace X] in
/-- The law with the density `∏ j, L j (d j) x` is the product of the laws with the densities
`L j · x`. -/
private theorem pi_withDensity_ofReal {x : X} (hL : ∀ j, Measurable fun d => L j d x)
    (hL0 : ∀ j d, 0 ≤ L j d x) :
    (Measure.pi ν).withDensity (fun d => ENNReal.ofReal (∏ j, L j (d j) x)) =
      Measure.pi fun j => (ν j).withDensity fun d => ENNReal.ofReal (L j d x) := by
  rw [TauCeti.pi_withDensity ν fun j => (hL j).ennreal_ofReal]
  simp only [ENNReal.ofReal_prod_of_nonneg fun j _ => hL0 j _]

/-- The product of the likelihoods of finitely many observations is measurable. -/
theorem measurable_prod_likelihood {D : J → Type*} [∀ j, MeasurableSpace (D j)]
    {L : ∀ j, D j → X → ℝ} (hL : ∀ j, Measurable (Function.uncurry (L j))) :
    Measurable (Function.uncurry fun (d : ∀ j, D j) x => ∏ j, L j (d j) x) :=
  Finset.measurable_fun_prod _ fun j _ => (hL j).comp
    (((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd)

/-- The joint density of independent observations and the parameter is integrable. -/
theorem integrable_prod_likelihood [IsFiniteMeasure μ]
    (hL : ∀ j, Measurable (Function.uncurry (L j))) (hL0 : ∀ j d x, 0 ≤ L j d x)
    (hL1 : ∀ j x, ∫ d, L j d x ∂ν j = 1) :
    Integrable (fun p : (∀ j, D j) × X => ∏ j, L j (p.1 j) p.2) ((Measure.pi ν).prod μ) := by
  refine (integrable_prod_iff' (measurable_prod_likelihood hL).aestronglyMeasurable).2
    ⟨.of_forall fun x => .fintype_prod_dep fun j => .of_integral_ne_zero
      ((hL1 j x).trans_ne one_ne_zero), (integrable_const (1 : ℝ)).congr (.of_forall fun x => ?_)⟩
  simp only [Function.uncurry_apply_pair,
    Real.norm_of_nonneg (Finset.prod_nonneg fun j _ => hL0 j _ x)]
  rw [integral_fintype_prod_eq_prod (fun j d => L j d x)]
  simp [hL1]

/-- **Independent losses of information.** The Markov kernels `κ j` act on independent observations.
If `κ j` maps the law with the density `L j · x` to the law with the density `L' j · x`, for all
`j` and `x`, then one Markov kernel, which does not depend on `x`, maps the law with the density
`∏ j, L j (d j) x` to the law with the density `∏ j, L' j (z j) x`. -/
theorem exists_kernel_pi_comp_withDensity_eq (hL : ∀ j, Measurable (Function.uncurry (L j)))
    (hL0 : ∀ j d x, 0 ≤ L j d x) (hL1 : ∀ j x, ∫ d, L j d x ∂ν j = 1)
    (hL' : ∀ j, Measurable (Function.uncurry (L' j))) (hL0' : ∀ j z x, 0 ≤ L' j z x)
    (hκ : ∀ j x, κ j ∘ₘ (ν j).withDensity (fun d => ENNReal.ofReal (L j d x)) =
      (ρ j).withDensity fun z => ENNReal.ofReal (L' j z x)) :
    ∃ κJ : Kernel (∀ j, D j) (∀ j, Z j), IsMarkovKernel κJ ∧ ∀ x,
      κJ ∘ₘ (Measure.pi ν).withDensity (fun d => ENNReal.ofReal (∏ j, L j (d j) x)) =
        (Measure.pi ρ).withDensity fun z => ENNReal.ofReal (∏ j, L' j (z j) x) := by
  have hP (j : J) (x : X) :
      IsProbabilityMeasure ((ν j).withDensity fun d => ENNReal.ofReal (L j d x)) :=
    TauCeti.MeasureTheory.isProbabilityMeasure_withDensity_ofReal (.of_forall fun d => hL0 j d x)
      (hL1 j x)
  refine ⟨⟨fun d => Measure.infinitePi fun j => κ j (d j),
    Measure.measurable_infinitePi_kernel_apply κ⟩, ⟨fun d => inferInstanceAs
      (IsProbabilityMeasure (Measure.infinitePi fun j => κ j (d j)))⟩, fun x => ?_⟩
  rw [pi_withDensity_ofReal (fun j => (hL j).comp measurable_prodMk_right) fun j d => hL0 j d x,
    pi_withDensity_ofReal (fun j => (hL' j).comp measurable_prodMk_right) fun j d => hL0' j d x,
    ← Measure.infinitePi_eq_pi]
  refine (Measure.infinitePi_bind_infinitePi _ κ).trans ?_
  have hP' (j : J) :
      IsProbabilityMeasure ((ρ j).withDensity fun z => ENNReal.ofReal (L' j z x)) := by
    rw [← hκ j x]
    infer_instance
  rw [← Measure.infinitePi_eq_pi]
  exact congrArg Measure.infinitePi (funext fun j => hκ j x)

/-- **A loss of information in every observation does not increase the mean of a convex function of
the posterior mean.** Given the parameter `x`, the observations `d j` are independent with the
densities `L j · x`. Every `d j` is replaced by a random function `z j` of `d j`, with the Markov
kernel `κ j`, and `z j` has the density `L' j · x` given `x`. -/
theorem integral_mul_comp_posteriorMean_pi_le [IsFiniteMeasure μ]
    (hL : ∀ j, Measurable (Function.uncurry (L j))) (hL0 : ∀ j d x, 0 ≤ L j d x)
    (hL1 : ∀ j x, ∫ d, L j d x ∂ν j = 1)
    (hL' : ∀ j, Measurable (Function.uncurry (L' j))) (hL0' : ∀ j z x, 0 ≤ L' j z x)
    (hκ : ∀ j x, κ j ∘ₘ (ν j).withDensity (fun d => ENNReal.ofReal (L j d x)) =
      (ρ j).withDensity fun z => ENNReal.ofReal (L' j z x))
    (hk : Measurable k) (hkK : ∀ x, |k x| ≤ K) (hK : 0 ≤ K)
    {φ c : ℝ → ℝ} (hφ : Measurable φ) (hφB : ∀ t, |t| ≤ K → |φ t| ≤ B) (hc : Measurable c)
    (hcC : ∀ t, |t| ≤ K → |c t| ≤ C)
    (hφc : ∀ s t, |s| ≤ K → |t| ≤ K → φ s + c s * (t - s) ≤ φ t) :
    ∫ z, (∫ x, ∏ j, L' j (z j) x ∂μ) *
        φ ((∫ x, k x * ∏ j, L' j (z j) x ∂μ) / ∫ x, ∏ j, L' j (z j) x ∂μ) ∂Measure.pi ρ ≤
      ∫ d, (∫ x, ∏ j, L j (d j) x ∂μ) *
        φ ((∫ x, k x * ∏ j, L j (d j) x ∂μ) / ∫ x, ∏ j, L j (d j) x ∂μ) ∂Measure.pi ν := by
  obtain ⟨κJ, hκJ, h⟩ := exists_kernel_pi_comp_withDensity_eq hL hL0 hL1 hL' hL0' hκ
  exact integral_mul_comp_posteriorMean_le (measurable_prod_likelihood hL)
    (fun d x => Finset.prod_nonneg fun j _ => hL0 j _ _) (integrable_prod_likelihood hL hL0 hL1)
    (measurable_prod_likelihood hL') (fun z x => Finset.prod_nonneg fun j _ => hL0' j _ _)
    (.of_forall h) hk hkK hK hφ hφB hc hcC hφc

end Independent

end ProbabilityTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TrigSquareParam
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.FiniteMeasureExpContinuity
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.TanhSqSqrt
import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKFixedPointRS
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ConstraintCavityEndpoint
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.CavityFieldInterpolation
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaTransport
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import Statlib.ForMathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPointResidual

/-!
# Fixed-point analysis of the replica-symmetric system (Talagrand Section 2.4, Theorem 2.4.1)

Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Section 2.4, Eq. (2.68) and the
existence/uniqueness half of Theorem 2.4.1.

For a potential `u : ℝ → ℝ` satisfying (2.7) (`∀ j < 3, Differentiable ℝ (iteratedDeriv j u)` and
`∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D`), the replica-symmetric fixed-point system in unknowns
`(q, r)` is
$$q = \mathbb{E}\tanh^2(z\sqrt{r}), \qquad
  r = \alpha \widehat{r}(q) = \alpha \mathbb{E}\left(
    \frac{\mathbb{E}_\xi u'(\theta) e^{u(\theta)}}{\mathbb{E}_\xi e^{u(\theta)}}\right)^2,$$
where $\theta = \sqrt{q}\,z + \sqrt{1 - q}\,\xi$ with $z, \xi \sim \mathcal{N}(0, 1)$ independent.
When $\alpha \ge 0$, every solution $(q, r)$ of (2.68) automatically satisfies $q \in [0, 1]$ and
$r \ge 0$.

## Main declarations

* `hasDerivAt_integral_tanh_sq_sqrt_and_abs_le`: on `(0, ∞)`, `r ↦ 𝔼 tanh²(z √r)` has derivative
  `𝔼[(1 - tanh²)(1 - 3 tanh²)]` bounded in absolute value by `1`.
* `lipschitzWith_one_integral_tanh_sq_sqrt`: `r ↦ 𝔼 tanh²(z √r)` is `1`-Lipschitz on `ℝ`.
* `SpinGlasses.continuous_rhat`: `q ↦ r̂(q)` is continuous.
* `SpinGlasses.exists_hasDerivAt_rhat_abs_le`: under (2.7), `r̂` is differentiable on `(0, 1)` with
  `|r̂'(q)| ≤ K(D)` uniformly in `q ∈ (0, 1)`. This is
  `exists_hasDerivAt_integral_prod_comp_cavity_field_abs_le` for two replicas of an old system with
  one state.
* `SpinGlasses.exists_lipschitzOnWith_rhat`: `q ↦ r̂(q)` is `K(D)`-Lipschitz on `[0, 1]`.
* `SpinGlasses.exists_unique_rs_fixed_point`: Theorem 2.4.1 (fixed-point part), existence and
  uniqueness of `(q, r) ∈ ℝ × ℝ` solving (2.68) (with `q ∈ [0, 1]` and `r ≥ 0` derived, not
  restricted) when `α ≥ 0` and `α * K(D) ≤ 1`, via Banach's contraction mapping theorem
  (`ContractingWith.exists_fixedPoint'`) on `[0, 1]`.
* `integral_tanh_sq_sqrt_mem_Ioo`: for `r > 0`, `𝔼 tanh²(z √r) ∈ (0, 1)`.
* `SpinGlasses.exists_abs_rs_fixed_point_sub_le`: comparing two solutions of (2.68) at small loads
  `a, b` gives `|qa - qb| ≤ 2 * D ^ 2 * |a - b|`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology

/-! ### Regularity of `r ↦ 𝔼 tanh²(z √r)` -/

/-- **Uniform derivative bound on `(0, ∞)` for `r ↦ 𝔼 tanh²(z √r)`:** at `r > 0`, the derivative
equals `𝔼[(1 - tanh²(z √r))(1 - 3 tanh²(z √r))]`, whose absolute value is at most `1`. -/
theorem hasDerivAt_integral_tanh_sq_sqrt_and_abs_le {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => ∫ z : ℝ, Real.tanh (z * Real.sqrt x) ^ 2 ∂gaussianReal 0 1)
      (∫ z : ℝ, (1 - Real.tanh (z * Real.sqrt r) ^ 2) *
        (1 - 3 * Real.tanh (z * Real.sqrt r) ^ 2) ∂gaussianReal 0 1) r ∧
      |∫ z : ℝ, (1 - Real.tanh (z * Real.sqrt r) ^ 2) *
        (1 - 3 * Real.tanh (z * Real.sqrt r) ^ 2) ∂gaussianReal 0 1| ≤ 1 := by
  set d := ∫ z : ℝ, (1 - Real.tanh (z * Real.sqrt r) ^ 2) *
      (1 - 3 * Real.tanh (z * Real.sqrt r) ^ 2) ∂gaussianReal 0 1 with hd
  have hfun : (fun x : ℝ => ∫ z : ℝ, Real.tanh (z * Real.sqrt x) ^ 2 ∂gaussianReal 0 1) =
      fun x : ℝ => ∫ z : ℝ, Real.tanh (1 * Real.sqrt x * z + 0) ^ 2 ∂gaussianReal 0 1 := by
    funext x; congr 1; ext z; ring_nf
  have hd0 := SpinGlasses.hasDerivAt_fixedPointMap_sqrt 1 0 hr
  have hd_eq : (1 : ℝ) ^ 2 * ∫ z : ℝ, (1 - Real.tanh (1 * Real.sqrt r * z + 0) ^ 2) *
      (1 - 3 * Real.tanh (1 * Real.sqrt r * z + 0) ^ 2) ∂gaussianReal 0 1 = d := by
    rw [one_pow, one_mul]
    exact integral_congr_ae (ae_of_all _ fun z => by ring_nf)
  rw [hd_eq, ← hfun] at hd0
  refine ⟨hd0, ?_⟩
  have hb := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1) (C := 2)
    (f := fun z : ℝ => 2 * (1 - Real.tanh (z * Real.sqrt r) ^ 2) *
      (1 - 3 * Real.tanh (z * Real.sqrt r) ^ 2))
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      exact Real.abs_tanh_sq_second_deriv_le _)
  have h2d : ∫ z : ℝ, 2 * (1 - Real.tanh (z * Real.sqrt r) ^ 2) *
      (1 - 3 * Real.tanh (z * Real.sqrt r) ^ 2) ∂gaussianReal 0 1 = 2 * d := by
    rw [hd, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  have hnorm : ‖2 * d‖ = 2 * |d| := by rw [Real.norm_eq_abs, abs_mul, abs_two]
  rw [h2d, probReal_univ, mul_one, hnorm] at hb
  linarith

/-- **`r ↦ 𝔼 tanh²(z √r)` is `1`-Lipschitz on `ℝ`** (for `r ≤ 0`, `√r = 0` makes it `0`, and on
`[0, ∞)` its interior derivative is bounded in absolute value by `1`). -/
theorem lipschitzWith_one_integral_tanh_sq_sqrt :
    LipschitzWith 1 (fun x : ℝ => ∫ z : ℝ, Real.tanh (z * Real.sqrt x) ^ 2 ∂gaussianReal 0 1) := by
  let g : ℝ → ℝ := fun x => ∫ z : ℝ, Real.tanh (z * Real.sqrt x) ^ 2 ∂gaussianReal 0 1
  have hg_eq : g =
      fun x : ℝ => ∫ z : ℝ, Real.tanh (1 * Real.sqrt x * z + 0) ^ 2 ∂gaussianReal 0 1 := by
    funext x; dsimp only [g]; congr 1; ext z; ring_nf
  have hgc : Continuous g := hg_eq ▸ SpinGlasses.continuous_fixedPointMap 1 0
  have hg_nonpos {x : ℝ} (hx : x ≤ 0) : g x = 0 := by
    dsimp only [g]
    simp [Real.sqrt_eq_zero_of_nonpos hx]
  have hIci {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : |g x - g y| ≤ |x - y| := by
    let R : ℝ := max x y + 1
    have hxR : x ∈ Icc 0 R := ⟨hx, by linarith [le_max_left x y]⟩
    have hyR : y ∈ Icc 0 R := ⟨hy, by linarith [le_max_right x y]⟩
    have h := norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo hgc.continuousOn
      (fun t ht => ⟨_, hasDerivAt_integral_tanh_sq_sqrt_and_abs_le ht.1⟩) hyR hxR
    simpa only [one_mul, Real.norm_eq_abs] using h
  suffices h : ∀ x y, |g x - g y| ≤ |x - y| from LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using h x y
  intro x y
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · exact hIci hx hy
  · rw [hg_nonpos hy, ← hg_nonpos (le_refl 0)]
    refine (hIci hx le_rfl).trans ?_
    rw [sub_zero, abs_of_nonneg hx, abs_of_nonneg (by linarith)]
    linarith
  · rw [hg_nonpos hx, ← hg_nonpos (le_refl 0), abs_sub_comm]
    refine (hIci hy le_rfl).trans ?_
    rw [sub_zero, abs_of_nonneg hy, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · rw [hg_nonpos hx, hg_nonpos hy, sub_self, abs_zero]
    exact abs_nonneg _

/-- **Strict interiority of `r ↦ 𝔼 tanh²(z √r)` for `r > 0`:** when `r > 0`, both `tanh²(z √r)`
and `1 - tanh²(z √r)` are continuous, nonnegative, and nonzero against `𝒩(0, 1)`, so
`𝔼 tanh²(z √r) ∈ (0, 1)`. -/
theorem integral_tanh_sq_sqrt_mem_Ioo {r : ℝ} (hr : 0 < r) :
    (∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1) ∈ Ioo (0 : ℝ) 1 := by
  have hcont_t : Continuous fun z : ℝ => Real.tanh (z * Real.sqrt r) ^ 2 :=
    (Real.continuous_tanh.comp (continuous_id.mul continuous_const)).pow 2
  have hint_t : Integrable (fun z : ℝ => Real.tanh (z * Real.sqrt r) ^ 2) (gaussianReal 0 1) := by
    have heq : (fun z : ℝ => Real.tanh (z * Real.sqrt r) ^ 2) =
        fun z : ℝ => Real.tanh (Real.sqrt r * z + 0) ^ 2 := by funext z; ring_nf
    rw [heq]; exact SpinGlasses.integrable_tanh_sq_affine (Real.sqrt r) 0
  have hpos : 0 < ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1 := by
    refine integral_pos_of_integrable_nonneg_ne_zero (x := 1) hcont_t hint_t
      (fun z => sq_nonneg _) ?_
    have hs : Real.sqrt r ≠ 0 := (Real.sqrt_pos.2 hr).ne'
    have ht1 : Real.tanh (1 * Real.sqrt r) ≠ 0 := by
      rw [one_mul, Real.tanh_eq_sinh_div_cosh]
      exact div_ne_zero (Real.sinh_ne_zero.2 hs) (Real.cosh_pos _).ne'
    exact pow_ne_zero 2 ht1
  have hlt1 : (∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1) < 1 := by
    have hgap_pos : 0 < ∫ z : ℝ, (1 - Real.tanh (z * Real.sqrt r) ^ 2) ∂gaussianReal 0 1 := by
      refine integral_pos_of_integrable_nonneg_ne_zero (x := 0)
        (continuous_const.sub hcont_t) ((integrable_const 1).sub hint_t)
        (fun z => sub_nonneg.2 (Real.tanh_sq_lt_one _).le) ?_
      simp
    rw [integral_sub (integrable_const 1) hint_t, integral_const, probReal_univ, one_smul]
      at hgap_pos
    linarith
  exact ⟨hpos, hlt1⟩

/-- `𝔼 tanh²(z √r) ∈ [0, 1]` for every `r`: the case `P = 𝒩(0, 1)` of
`MeasureTheory.integral_tanh_sq_sqrt_mem_Icc_of_isProbabilityMeasure`. -/
theorem integral_tanh_sq_sqrt_mem_Icc (r : ℝ) :
    (∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1) ∈ Icc (0 : ℝ) 1 :=
  integral_tanh_sq_sqrt_mem_Icc_of_isProbabilityMeasure (gaussianReal 0 1) r

/-- `𝔼 tanh²(z √r) ≤ r` for `r ≥ 0`: the map `r ↦ 𝔼 tanh²(z √r)` is `1`-Lipschitz and vanishes at
`0`. -/
theorem integral_tanh_sq_sqrt_le {r : ℝ} (hr : 0 ≤ r) :
    (∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1) ≤ r := by
  have hlip := lipschitzWith_one_integral_tanh_sq_sqrt.dist_le_mul r 0
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, Real.sqrt_zero, mul_zero, Real.tanh_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero, sub_zero] at hlip
  rw [abs_of_nonneg (integral_tanh_sq_sqrt_mem_Icc r).1, abs_of_nonneg hr] at hlip
  exact hlip

namespace SpinGlasses

/-- **Continuity of `q ↦ r̂(q)`** on all of `ℝ` (only `q ∈ [0, 1]` is used later) when `u` and
`u'` are continuous, `u` is bounded above and `u'` is bounded.  No differentiability of `u'` and no
lower bound on `u` is needed. -/
theorem continuous_rhat {u : ℝ → ℝ} (hu : Continuous u) (hdu : Continuous (deriv u))
    {B D₁ : ℝ} (hB_le : ∀ x, u x ≤ B) (hD₁ : ∀ x, |deriv u x| ≤ D₁) :
    Continuous (perceptronRhat u) := by
  rw [funext (perceptronRhat_eq_integral_sq_integral_tilted u)]
  exact continuous_integral_comp_integral_tilted_of_isFiniteMeasure
    (arg := fun q z ξ => Real.sqrt q * z + Real.sqrt (1 - q) * ξ) (φ := fun t => t ^ 2)
    (fun _ _ => by fun_prop) (fun _ => by fun_prop) hdu hu (by fun_prop) hD₁ hB_le
    (Bφ := D₁ ^ 2) fun t ht => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg t) ht 2

/-- **`r̂` as an average of the cavity system without old spins.** Let the old system have one state
and no disorder, and let the new field be `θ = √q w + √(1 - q) ξ`. For two replicas the average of
`u'(θ¹) u'(θ²)` is `r̂(q)`. -/
private lemma integral_prod_deriv_new_field_eq_rhat {u : ℝ → ℝ} (hu : Measurable u) (q : ℝ) :
    ∫ p : Unit × (Unit → ℝ), ∫ a : Fin 2 → Unit × (Unit → ℝ),
      1 * ∏ r, deriv u (√q * ((fun _ : Unit => (1 : ℝ)) ⬝ᵥ p.2 + (0 : Unit → ℝ) ⬝ᵥ (a r).2) +
        √(1 - q) * ((0 : Unit → ℝ) ⬝ᵥ p.2 + (fun _ : Unit => (1 : ℝ)) ⬝ᵥ (a r).2))
      ∂(Measure.pi fun _ : Fin 2 => (((Measure.dirac ()).tilted fun _ => (0 : ℝ)).prod
        (Measure.pi fun _ : Unit => gaussianReal 0 1)).tilted fun x : Unit × (Unit → ℝ) =>
          u (√q * ((fun _ : Unit => (1 : ℝ)) ⬝ᵥ p.2 + (0 : Unit → ℝ) ⬝ᵥ x.2) +
            √(1 - q) * ((0 : Unit → ℝ) ⬝ᵥ p.2 + (fun _ : Unit => (1 : ℝ)) ⬝ᵥ x.2)))
      ∂((Measure.dirac ()).prod (Measure.pi fun _ : Unit => gaussianReal 0 1)) =
      perceptronRhat u q := by
  have hmap : ((Measure.dirac ()).prod (Measure.pi fun _ : Unit => gaussianReal 0 1)).map
      (fun x : Unit × (Unit → ℝ) => x.2 ()) = gaussianReal 0 1 :=
    ((measurePreserving_eval (fun _ : Unit => gaussianReal 0 1) ()).comp
      measurePreserving_snd).map_eq
  have h := integral_integral_pi_tilted_comp_of_map_eq (R := Fin 2)
    (Tz := fun p : Unit × (Unit → ℝ) => p.2 ()) (Tξ := fun x : Unit × (Unit → ℝ) => x.2 ())
    (by fun_prop) (by fun_prop) hmap hmap
    (h := fun z τ => ∏ r, deriv u (√q * z + √(1 - q) * τ r))
    (γ := fun z ξ => u (√q * z + √(1 - q) * ξ))
    (Finset.measurable_prod _ fun r _ => (measurable_deriv u).comp (by fun_prop))
    (hu.comp (by fun_prop))
  rw [perceptronRhat_eq_integral_sq_integral_tilted]
  refine Eq.trans ?_ (h.trans (integral_congr_ae (ae_of_all _ fun z => ?_)))
  · simp only [tilted_const, dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.zero_apply,
      zero_mul, one_mul, add_zero, zero_add, PUnit.default_eq_unit]
  · exact (integral_fintype_prod_eq_pow (ι := Fin 2) fun ξ => deriv u (√q * z + √(1 - q) * ξ))

/-- **Uniform interior derivative bound on `q ↦ r̂(q)` under (2.7).**
There exists a constant `K(D) ≥ 0` depending only on `D` such that for any `u` satisfying (2.7) and
every `q ∈ (0, 1)`, `r̂` is differentiable at `q` with `|r̂'(q)| ≤ K`. This is the interpolation
between two new fields for an old system with one state. -/
theorem exists_hasDerivAt_rhat_abs_le (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {u : ℝ → ℝ}, (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        ∀ {q : ℝ}, q ∈ Ioo (0 : ℝ) 1 →
        ∃ d,
          HasDerivAt
            (fun q' => perceptronRhat u q')
            d q ∧
          |d| ≤ K := by
  refine ⟨3 * (1 + |D|) ^ 2 * (|D| + (|D| + |D| * |D|)) ^ 2, by positivity, ?_⟩
  intro u hd hb q hq
  obtain ⟨hu, hu2, hb3⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hprob (p : Unit × (Unit → ℝ)) : IsProbabilityMeasure (((Measure.dirac ()).prod
      (Measure.pi fun _ : Unit => gaussianReal 0 1)).tilted fun x : Unit × (Unit → ℝ) =>
        u (√q * p.2 () + √(1 - q) * x.2 ())) :=
    isProbabilityMeasure_tilted_of_ae_le (hu.measurable.comp (by fun_prop)).aemeasurable
      (ae_of_all _ fun _ => hu.le _)
  obtain ⟨y, hy, hyb⟩ := exists_hasDerivAt_integral_prod_comp_cavity_field_abs_le (R := Fin 2)
    (Measure.dirac ()) (Measure.dirac ()) (E := fun _ _ => 0) (π := id) (fun _ (_ : Unit) => 1)
    (fun _ _ => 0) (fun _ (_ : Unit) => 0) (fun _ _ => 1) (f := fun _ _ => 1)
    (ψ := fun _ => deriv u) (d := fun _ _ => 1) (ε := 0) (m := 1) (by fun_prop)
    (fun _ => by simp) measurable_id (fun _ _ => by simp [dotProduct])
    (fun _ _ => by simp [dotProduct])
    (fun _ => by simp [dotProduct]) hu.differentiable hu.differentiable_deriv
    (fun x => (hu.abs_le x).trans (le_abs_self D)) hu.abs_deriv_le_abs
    (fun x => (hu.abs_deriv₂_le x).trans (le_abs_self D)) (fun _ => hu.differentiable_deriv)
    (fun _ => hu2) (fun _ => hu.abs_deriv_le_abs)
    (fun _ x => (hu.abs_deriv₂_le x).trans (le_abs_self D))
    (fun _ x => (hb3 x).trans (le_abs_self D)) (by fun_prop) (ae_of_all _ fun _ => by simp)
    (by simp) hq (fun _ _ => zero_le_one) (fun _ _ => by simp [dotProduct]) fun _ _ _ => by
      simp only [tilted_const, dotProduct, Finset.univ_unique, Finset.sum_singleton, zero_mul,
        one_mul, add_zero, zero_add, PUnit.default_eq_unit, abs_one]
      simp
  refine ⟨y, hy.congr_of_eventuallyEq (Eventually.of_forall fun q' =>
    (integral_prod_deriv_new_field_eq_rhat hu.measurable q').symm), hyb.trans_eq ?_⟩
  simp only [Fintype.card_fin, Fin.prod_univ_two, zero_mul, add_zero]
  ring

/-- **`q ↦ r̂(q)` is `K(D)`-Lipschitz on `[0, 1]` under (2.7).** -/
theorem exists_lipschitzOnWith_rhat (D : ℝ) :
    ∃ K : ℝ≥0,
      ∀ {u : ℝ → ℝ}, (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        LipschitzOnWith K (perceptronRhat u) (Icc 0 1) := by
  obtain ⟨K, hK0, hK⟩ := exists_hasDerivAt_rhat_abs_le D
  refine ⟨K.toNNReal, ?_⟩
  intro u hd hb
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hc : ContinuousOn (perceptronRhat u) (Icc 0 1) :=
    (continuous_rhat hu.continuous hu.differentiable_deriv.continuous hu.le
      hu.abs_deriv_le).continuousOn
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.coe_toNNReal K hK0, Real.dist_eq, Real.dist_eq]
  exact norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo hc
    (fun q hq => hK hd hb hq) hy hx

/-- **Theorem 2.4.1 (fixed-point part): existence and uniqueness of the replica-symmetric solution
of (2.68).**
Given `D ∈ ℝ`, there exists `K(D) ≥ 0` (chosen before `u` and `α`) such that whenever `u` satisfies
(2.7) and `0 ≤ α` with `α * K(D) ≤ 1`, the system (2.68)
`q = 𝔼 tanh²(z √r)`, `r = α * r̂(q)` has a unique solution `(q, r) ∈ ℝ × ℝ` (with no domain
restriction needed in uniqueness, because `q ∈ [0, 1]` and `r ≥ 0` follow automatically from (2.68)
when `α ≥ 0`). -/
theorem exists_unique_rs_fixed_point (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {u : ℝ → ℝ}, (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        ∀ {α : ℝ}, 0 ≤ α → α * K ≤ 1 →
        ∃! p : ℝ × ℝ,
          p.1 = (∫ z : ℝ, Real.tanh (z * Real.sqrt p.2) ^ 2 ∂gaussianReal 0 1) ∧
          p.2 = α * perceptronRhat u p.1 := by
  obtain ⟨K_lip, hlip_rhat⟩ := exists_lipschitzOnWith_rhat D
  let K : ℝ := 2 * (K_lip : ℝ)
  refine ⟨K, by positivity, ?_⟩
  intro u hd hb α hα0 hα
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  let rhat := perceptronRhat u
  let g_tanh (r : ℝ) : ℝ := ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1
  let ψ (q : ℝ) : ℝ := g_tanh (α * rhat q)
  have hg_mem (r : ℝ) : g_tanh r ∈ Icc (0 : ℝ) 1 := integral_tanh_sq_sqrt_mem_Icc r
  have hmaps : MapsTo ψ (Icc 0 1) (Icc 0 1) := fun q _ => hg_mem (α * rhat q)
  have hlip_ψ : LipschitzOnWith (1 / 2 : ℝ≥0) ψ (Icc 0 1) := by
    have hlip_g := lipschitzWith_one_integral_tanh_sq_sqrt
    have hlip_r := hlip_rhat hd hb
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have h1 : dist (ψ x) (ψ y) ≤ (1 : ℝ≥0) * dist (α * rhat x) (α * rhat y) :=
      hlip_g.dist_le_mul _ _
    have h2 : dist (α * rhat x) (α * rhat y) = |α| * dist (rhat x) (rhat y) := by
      simp only [Real.dist_eq, ← mul_sub, abs_mul]
    have h3 : dist (rhat x) (rhat y) ≤ (K_lip : ℝ) * dist x y :=
      hlip_r.dist_le_mul x hx y hy
    have hαK : α * (K_lip : ℝ) ≤ 1 / 2 := by
      dsimp only [K] at hα; linarith
    rw [NNReal.coe_one, one_mul, h2, abs_of_nonneg hα0] at h1
    calc dist (ψ x) (ψ y) ≤ α * ((K_lip : ℝ) * dist x y) :=
          h1.trans (mul_le_mul_of_nonneg_left h3 hα0)
      _ = (α * (K_lip : ℝ)) * dist x y := by ring
      _ ≤ (1 / 2 : ℝ) * dist x y :=
          mul_le_mul_of_nonneg_right hαK dist_nonneg
      _ = ((1 / 2 : ℝ≥0) : ℝ) * dist x y := by norm_num
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict ψ (Icc 0 1) (Icc 0 1)) :=
    ⟨by norm_num,
      LipschitzWith.of_dist_le_mul fun x y => hlip_ψ.dist_le_mul x x.property y y.property⟩
  have hcomp_Icc : IsComplete (Icc (0 : ℝ) 1) := isClosed_Icc.isComplete
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨q₀, hq₀_mem, hq₀_fix, -, -⟩ :=
    hcontr.exists_fixedPoint' hcomp_Icc hmaps h0_mem (edist_ne_top 0 (ψ 0))
  refine ⟨(q₀, α * rhat q₀), ⟨hq₀_fix.symm, rfl⟩, ?_⟩
  rintro ⟨q₁, r₁⟩ ⟨hq₁_eq, hr₁_eq⟩
  dsimp only at hq₁_eq hr₁_eq
  have hq₁_mem : q₁ ∈ Icc (0 : ℝ) 1 := by rw [hq₁_eq]; exact hg_mem r₁
  have hq₁_fix : ψ q₁ = q₁ := by
    dsimp only [ψ, g_tanh]
    rw [← hr₁_eq, ← hq₁_eq]
  have hq_subtype : (⟨q₁, hq₁_mem⟩ : Icc (0 : ℝ) 1) = ⟨q₀, hq₀_mem⟩ :=
    hcontr.fixedPoint_unique' (Subtype.ext hq₁_fix) (Subtype.ext hq₀_fix)
  have hq_eq : q₁ = q₀ := congrArg Subtype.val hq_subtype
  subst hq_eq
  exact Prod.ext rfl hr₁_eq

/-- **Lipschitz comparison of two solutions of the replica-symmetric system (2.68) at small
loads:** under (2.7), when `0 ≤ a` and `a * K(D) ≤ 1` (with `K(D)` chosen before `u, a, b`), any
solution `(qa, ra)` at load `a` and any solution `(qb, rb)` at load `b` satisfy
`|qa - qb| ≤ 2 * D ^ 2 * |a - b|`. -/
theorem exists_abs_rs_fixed_point_sub_le (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {u : ℝ → ℝ}, (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        ∀ {a b : ℝ}, 0 ≤ a → a * K ≤ 1 →
        ∀ {qa ra qb rb : ℝ},
        qa = ∫ z : ℝ, Real.tanh (z * Real.sqrt ra) ^ 2 ∂gaussianReal 0 1 →
        ra = a * perceptronRhat u qa →
        qb = ∫ z : ℝ, Real.tanh (z * Real.sqrt rb) ^ 2 ∂gaussianReal 0 1 →
        rb = b * perceptronRhat u qb →
        |qa - qb| ≤ 2 * D ^ 2 * |a - b| := by
  obtain ⟨K_lip, hlip_rhat⟩ := exists_lipschitzOnWith_rhat D
  let K : ℝ := 2 * (K_lip : ℝ)
  refine ⟨K, by positivity, ?_⟩
  intro u hd hb a b ha0 ha qa ra qb rb hqa hra hqb hrb
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hD_le : ∀ x, u x ≤ |D| := hu.le_abs
  have hD₁ : ∀ x, |deriv u x| ≤ |D| := hu.abs_deriv_le_abs
  have hg_mem := integral_tanh_sq_sqrt_mem_Icc
  have hqa_mem : qa ∈ Icc (0 : ℝ) 1 := hqa ▸ hg_mem ra
  have hqb_mem : qb ∈ Icc (0 : ℝ) 1 := hqb ▸ hg_mem rb
  have h1 : |qa - qb| ≤ |ra - rb| := by
    rw [hqa, hqb, ← Real.dist_eq, ← Real.dist_eq]
    simpa only [NNReal.coe_one, one_mul] using
      lipschitzWith_one_integral_tanh_sq_sqrt.dist_le_mul ra rb
  have h2 : |ra - rb| ≤
      a * |perceptronRhat u qa - perceptronRhat u qb| + |a - b| * perceptronRhat u qb := by
    have heq : ra - rb =
        a * (perceptronRhat u qa - perceptronRhat u qb) + (a - b) * perceptronRhat u qb := by
      rw [hra, hrb]; ring
    rw [heq]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg ha0]
    · rw [abs_mul, abs_of_nonneg (perceptronRhat_nonneg u qb)]
  have h3 : |perceptronRhat u qa - perceptronRhat u qb| ≤ (K_lip : ℝ) * |qa - qb| := by
    rw [← Real.dist_eq, ← Real.dist_eq]
    exact (hlip_rhat hd hb).dist_le_mul qa hqa_mem qb hqb_mem
  have haK_half : a * (K_lip : ℝ) ≤ 1 / 2 := by dsimp only [K] at ha; linarith
  have h4 : a * |perceptronRhat u qa - perceptronRhat u qb| ≤ (1 / 2) * |qa - qb| := by
    calc a * _ ≤ a * ((K_lip : ℝ) * |qa - qb|) := mul_le_mul_of_nonneg_left h3 ha0
      _ = (a * (K_lip : ℝ)) * |qa - qb| := by ring
      _ ≤ (1 / 2) * |qa - qb| := mul_le_mul_of_nonneg_right haK_half (abs_nonneg _)
  have hR_le : perceptronRhat u qb ≤ D ^ 2 := by
    have hm := rhat_mem_Icc hD₁ qb
      (fun z => integrable_exp_comp_sqrt_mul_add_sqrt_one_sub_mul hu.measurable hD_le qb z)
    simpa only [sq_abs] using hm.2
  have h5 : |a - b| * perceptronRhat u qb ≤ D ^ 2 * |a - b| := by
    calc |a - b| * _ ≤ |a - b| * D ^ 2 := mul_le_mul_of_nonneg_left hR_le (abs_nonneg _)
      _ = D ^ 2 * |a - b| := mul_comm _ _
  linarith

end SpinGlasses

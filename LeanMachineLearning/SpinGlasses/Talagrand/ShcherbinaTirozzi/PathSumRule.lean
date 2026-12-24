/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.PathConfinement

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.ProductTiltedMarginal
import LeanMachineLearning.ForMathlib.Probability.Gibbs.QuenchedSumRule
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.PathFreeEnergyDerivative
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.PathOverlapConcentration

/-!
# The sum rule on the interpolation path of the Shcherbina–Tirozzi model

Let `φ θ` be the minimum over the confinement of the mean free energy plus `κ ρ` at the point
`θ = (t, Q, r)` of the path. The path connects the model, at `θ = 0`, with independent spins and
independent constraints, at `θ = (1, q, r)`. For loads less than two this file proves that for every
`q ∈ [0, ρ]` there is an `r ∈ [0, r₁]` with

`φ (1, q, r) - φ 0 = r (ρ - q) / 2 + O(N^{-1/2})`,

and for every `r ∈ [0, r₁]` there is a `q ∈ [0, ρ]` with the same property. The constant does not
depend on `N`, on the potentials, or on `ρ` in a compact subset of `(0, ∞)`.

The path is the adaptive one: at every point the slope of `Q` or the slope of `r` is the mean of the
corresponding overlap, so that the product error of the sum rule vanishes. The other errors are
small because the overlaps `R₁₁` and `R₁₂` concentrate, and the mean of `R₁₁` is `ρ` on the whole
path.

## Main results

* `SpinGlasses.exists_integral_averaged_path_overlaps_sub_sq_le`: the concentration of the overlaps
  for the Gibbs measure on the spins alone.
* `SpinGlasses.exists_path_sum_rule`: the sum rules.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function
open scoped RealInnerProductSpace SpinGlasses.ConstraintOverlaps

namespace SpinGlasses

variable {N M : ℕ}

/-- The law of the disorder `(g, v, g₀)`, with independent standard Gaussian entries. -/
local notation "pathLaw[" N ", " M "]" => Measure.prod
  (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1)
  (Measure.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    (Measure.pi fun _ : Fin N => gaussianReal 0 1))

/-- The disorder `(g, v, g₀)` of the path. -/
local notation "PathDis[" N ", " M "]" => ((Fin M → Fin N → ℝ) × (Fin M → ℝ) × (Fin N → ℝ))

/-- The Gibbs measure on the spins is the first marginal of the Gibbs measure on the spins and the
auxiliary variables `ξ k`. -/
private theorem map_fst_path_gibbs {κ h c w b : ℝ} (hκ : 0 < κ) {u : Fin M → ℝ → ℝ}
    (hu : ∀ k, Measurable (u k)) (hu0 : ∀ k y, u k y ≤ 0) (d : PathDis[N, M]) :
    (((volume : Measure (ℝ^N)).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted fun x =>
        (∑ k, u k (c * ∑ i, d.1 k i * x.1 i + w * x.2 k + b * d.2.1 k)) +
          h * ∑ i, d.2.2 i * x.1 i - κ * ‖x.1‖ ^ 2).map Prod.fst =
      volume.tilted fun σ => (∑ k, Real.log (∫ ξ, Real.exp (u k (c * ∑ i, d.1 k i * σ i +
        b * d.2.1 k + w * ξ)) ∂gaussianReal 0 1)) + h * ∑ i, d.2.2 i * σ i - κ * ‖σ‖ ^ 2 := by
  have h1 : Integrable (fun σ : ℝ^N => Real.exp (h * ∑ i, d.2.2 i * σ i - κ * ‖σ‖ ^ 2)) := by
    refine integrable_exp_of_confining hκ (by fun_prop) (A := 0) (B := |h| * ∑ i, |d.2.2 i|)
      fun σ => ?_
    have h2 : h * ∑ i, d.2.2 i * σ i ≤ |h| * ∑ i, |d.2.2 i| * ‖σ‖ := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => ?_)) (abs_nonneg h)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le σ i) (abs_nonneg _)
    rw [← Finset.sum_mul, ← mul_assoc] at h2
    linarith only [h2]
  have h3 := map_fst_tilted_prod_pi (volume : Measure (ℝ^N)) (fun _ : Fin M => gaussianReal 0 1)
    (D := fun σ => h * ∑ i, d.2.2 i * σ i - κ * ‖σ‖ ^ 2)
    (V := fun σ k ξ => u k (c * ∑ i, d.1 k i * σ i + b * d.2.1 k + w * ξ)) (by
      refine (h1.comp_fst _).mono' ?_ (ae_of_all _ fun x => ?_)
      · have (k : Fin M) : Measurable fun x : (ℝ^N) × (Fin M → ℝ) =>
            u k (c * ∑ i, d.1 k i * x.1 i + b * d.2.1 k + w * x.2 k) := (hu k).comp (by fun_prop)
        fun_prop
      · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.2 (add_le_of_nonpos_right (Finset.sum_nonpos fun k _ => hu0 k _)))
  refine (congrArg (Measure.map Prod.fst) (congrArg _ (funext fun x => ?_))).trans
    (h3.trans (congrArg _ (funext fun σ => ?_)))
  · simp only [add_right_comm _ (w * _)]
    ring
  · ring

/-- **Concentration of the overlaps on the path**, for the Gibbs measure on the spins. This is
`exists_integral_path_overlaps_sub_sq_le_of_time`, after the integration of the auxiliary variables:
`G ω` has the energy whose potentials are averaged over `ξ`. The bounds are uniform on the path. -/
theorem exists_integral_averaged_path_overlaps_sub_sq_le (κ₀ κ₁ h₀ D ρ₁ : ℝ) {r₁ : ℝ}
    (hκ₀ : 0 < κ₀) (hr₁ : 0 ≤ r₁) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) (κ h ρ : ℝ) (θ : ℝ × ℝ × ℝ) (u : Fin M → ℝ → ℝ)
      (G : PathDis[N, M] → Measure (ℝ^N)) (R q : ℝ),
      κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ → 0 ≤ ρ → ρ ≤ ρ₁ → θ ∈ adaptivePathRegion ρ r₁ →
      M ≤ 10 * N → 0 < N →
      (∀ k, ConcaveOn ℝ Set.univ (u k)) → (∀ k x, u k x ≤ 0) →
      (∀ k x, -D * (1 + |x|) ≤ u k x) → (∀ k, Differentiable ℝ (u k)) →
      (∀ k x, |deriv (u k) x| ≤ D) → (∀ k x y, |deriv (u k) x - deriv (u k) y| ≤ D * |x - y|) →
      (∀ ω, G ω = volume.tilted fun σ => (∑ k, Real.log (∫ ξ, Real.exp (u k ((√N)⁻¹ *
        √(1 - θ.1) * ∑ i, ω.1 k i * σ i + √θ.2.1 * ω.2.1 k + √(θ.1 * ρ - θ.2.1) * ξ))
          ∂gaussianReal 0 1)) + √(h ^ 2 + θ.2.2) * ∑ i, ω.2.2 i * σ i - κ * ‖σ‖ ^ 2) →
      R = ∫ ω, ∫ σ, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂G ω ∂pathLaw[N, M] →
      q = ∫ ω, ∫ z, (N : ℝ)⁻¹ * ⟪z.1, z.2⟫ ∂(G ω).prod (G ω) ∂pathLaw[N, M] →
      (Integrable (fun ω => ∫ σ, ((N : ℝ)⁻¹ * ‖σ‖ ^ 2 - R) ^ 2 ∂G ω) pathLaw[N, M] ∧
        ∫ ω, ∫ σ, ((N : ℝ)⁻¹ * ‖σ‖ ^ 2 - R) ^ 2 ∂G ω ∂pathLaw[N, M] ≤ K / N) ∧
      (Integrable (fun ω => ∫ z, ((N : ℝ)⁻¹ * ⟪z.1, z.2⟫ - q) ^ 2 ∂(G ω).prod (G ω))
          pathLaw[N, M] ∧
        ∫ ω, ∫ z, ((N : ℝ)⁻¹ * ⟪z.1, z.2⟫ - q) ^ 2 ∂(G ω).prod (G ω) ∂pathLaw[N, M] ≤
          K / N) := by
  obtain ⟨K, hK, H⟩ := exists_integral_path_overlaps_sub_sq_le_of_time κ₀ κ₁ h₀ D ρ₁ r₁ hκ₀
  refine ⟨K, hK, ?_⟩
  intro N M κ h ρ θ u G R q hκ hκ1 hh hρ0 hρ hθ hM hN huc hu0 huD hu hD hD₂ hG hR hq
  obtain ⟨h1, h2, h3⟩ := hθ
  have key := H N M κ h θ.1 ρ θ.2.1 θ.2.2 u _ R q hκ hκ1 hh h1.1 h1.2 h2.1 h2.2 hρ0 hρ
    (h3.2.trans (mul_le_of_le_one_left hr₁ h1.2)) hM hN huc hu0 huD hu hD hD₂ fun _ => rfl
  have hm (ω) : MeasurePreserving Prod.fst _ (G ω) := ⟨measurable_fst, (map_fst_path_gibbs
    (hκ₀.trans_le hκ) (fun k => (hu k).continuous.measurable) hu0 ω).trans (hG ω).symm⟩
  have i1 (ω) {f : ℝ^N → ℝ} (hf : Measurable f) :=
    (hm ω).integral_comp_of_aestronglyMeasurable hf.aestronglyMeasurable
  have i2 (ω) {f : (ℝ^N) × (ℝ^N) → ℝ} (hf : Measurable f) :=
    ((hm ω).prod (hm ω)).integral_comp_of_aestronglyMeasurable hf.aestronglyMeasurable
  have j1 (ω) (c : ℝ) := i1 ω (f := fun σ => ((N : ℝ)⁻¹ * ‖σ‖ ^ 2 - c) ^ 2) (by fun_prop)
  have j2 (ω) (c : ℝ) := i2 ω (f := fun z => ((N : ℝ)⁻¹ * ⟪z.1, z.2⟫ - c) ^ 2) (by fun_prop)
  have j3 (ω) := i1 ω (f := fun σ => (N : ℝ)⁻¹ * ‖σ‖ ^ 2) (by fun_prop)
  have j4 (ω) := i2 ω (f := fun z => (N : ℝ)⁻¹ * ⟪z.1, z.2⟫) (by fun_prop)
  simp only [Prod.map_fst, Prod.map_snd] at j2 j4
  simp only [j1, j2, j3, j4] at key
  exact key hR hq

/-- The means of `u'` and of `u'' + u' ^ 2` over the auxiliary variable are bounded, and jointly
continuous in the argument and in the standard deviation. -/
private theorem smoothed_derivative_bounds {D : ℝ} {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (hu' : Differentiable ℝ (deriv u)) (hu'' : Continuous (deriv (deriv u))) (hu0 : ∀ y, u y ≤ 0)
    (huD : ∀ y, -D * (1 + |y|) ≤ u y) (hD : ∀ y, |deriv u y| ≤ D)
    (hD₂ : ∀ y, |deriv (deriv u) y| ≤ D) {A T : ℝ × ℝ → ℝ}
    (hA : ∀ y, A y = ∫ ξ, deriv u (y.1 + y.2 * ξ)
      ∂(gaussianReal 0 1).tilted fun ξ => u (y.1 + y.2 * ξ))
    (hT : ∀ y, T y = ∫ ξ, (deriv (deriv u) (y.1 + y.2 * ξ) + deriv u (y.1 + y.2 * ξ) ^ 2)
      ∂(gaussianReal 0 1).tilted fun ξ => u (y.1 + y.2 * ξ)) :
    (Continuous A ∧ ∀ y, |A y| ≤ D) ∧ Continuous T ∧ ∀ y, |T y| ≤ D + D ^ 2 := by
  have h (y : ℝ × ℝ) := smoothedPotential_bounds hu hu' hu0 huD hD hD₂ (le_refl |y.2|)
    (A := fun x => A (x, y.2)) (T := fun x => T (x, y.2)) (fun x => hA _) (fun x => hT _) y.1
  have hL := hu.lipschitzWith_of_abs_deriv_le hD
  refine ⟨⟨?_, fun y => (h y).2.2.1⟩, ?_, fun y => (h y).2.2.2.1⟩
  · rw [funext hA]
    exact (continuous_smoothedPotential hL).2 hu'.continuous hD
  · rw [funext hT]
    exact (continuous_smoothedPotential hL).2 (f := fun x => deriv (deriv u) x + deriv u x ^ 2)
      (hu''.add (hu'.continuous.pow 2)) fun x => abs_deriv_deriv_add_sq_deriv_le hD hD₂ x

/-- A number which increases linearly from a nonnegative value is positive or vanishes. -/
private theorem pos_or_eventually_eq_zero {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < s)
    {f : ℝ → ℝ} {t c : ℝ} (hf : ∀ x, f x = a + (x - c) * b) (ht : t = c + s) :
    0 < f t ∨ ∀ᶠ x in nhds t, f x = 0 := by
  rcases ha.eq_or_lt with rfl | ha
  · rcases hb.eq_or_lt with rfl | hb
    · exact .inr (.of_forall fun x => by rw [hf]; ring)
    · exact .inl (by rw [hf, ht]; ring_nf; positivity)
  · exact .inl (by rw [hf, ht, add_sub_cancel_left]; positivity)

/-- A mean of at most `2 N` numbers bounded by `B`, normalized by `N`, is at most `2 B`. -/
private theorem abs_inv_mul_sum_le {B c : ℝ} (hN : 0 < N) (hM : (M : ℝ) ≤ c * N) (hB : 0 ≤ B)
    {f : Fin M → ℝ} (hf : ∀ k, |f k| ≤ B) : |(N : ℝ)⁻¹ * ∑ k, f k| ≤ c * B := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [abs_mul, abs_of_pos (inv_pos.2 hN0), inv_mul_le_iff₀ hN0]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ B fun k _ => hf k).trans ?_)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right hM hB]

/-- The overlaps grow at most quadratically. -/
private theorem overlap_growth (hN : 0 < N) :
    (∀ z : (ℝ^N) × (ℝ^N), |(N : ℝ)⁻¹ * ⟪z.1, z.2⟫| ≤ (1 + ‖z‖) ^ 2) ∧
      ∀ σ : ℝ^N, |(N : ℝ)⁻¹ * ‖σ‖ ^ 2| ≤ (1 + ‖σ‖) ^ 2 := by
  have h1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN)
  have h0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  have h2 (x a : ℝ) (ha : 0 ≤ a) (hx : |x| ≤ a ^ 2) : |(N : ℝ)⁻¹ * x| ≤ (1 + a) ^ 2 := by
    rw [abs_mul, abs_of_nonneg h0]
    refine ((mul_le_of_le_one_left (abs_nonneg x) h1).trans hx).trans ?_
    exact pow_le_pow_left₀ ha (by linarith only) 2
  refine ⟨fun z => h2 _ _ (norm_nonneg z) ((abs_real_inner_le_norm _ _).trans ?_),
    fun σ => h2 _ _ (norm_nonneg σ) (abs_of_nonneg (sq_nonneg _)).le⟩
  rw [sq]
  exact mul_le_mul (norm_fst_le z) (norm_snd_le z) (norm_nonneg _) (norm_nonneg _)

section FixedSize

variable {κ h ρ r₁ D : ℝ} {u : Fin M → ℝ → ℝ} {Y : ℝ × ℝ × ℝ → PathDis[N, M] → ℝ^N → Fin M → ℝ}
  {e : ℝ × ℝ × ℝ → ℝ → PathDis[N, M] → ℝ^N → ℝ} {A T : Fin M → ℝ × ℝ → ℝ}

/-- **The directional derivative of the free energy** inside a segment of the region of the path. -/
private theorem hasDerivAt_path_direction (hN : 0 < N) (hκ : 0 < κ)
    (hu : ∀ k, Differentiable ℝ (u k)) (hu' : ∀ k, Differentiable ℝ (deriv (u k)))
    (hu0 : ∀ k y, u k y ≤ 0) (huD : ∀ k y, -D * (1 + |y|) ≤ u k y)
    (hD : ∀ k y, |deriv (u k) y| ≤ D) (hD₂ : ∀ k y, |deriv (deriv (u k)) y| ≤ D)
    (hY : ∀ θ ω σ k, Y θ ω σ k = (√N)⁻¹ * √(1 - θ.1) * ∑ i, ω.1 k i * σ i + √θ.2.1 * ω.2.1 k)
    (he : ∀ θ κ ω σ, e θ κ ω σ = (∑ k, Real.log (∫ ξ, Real.exp (u k (Y θ ω σ k +
      √(θ.1 * ρ - θ.2.1) * ξ)) ∂gaussianReal 0 1)) + √(h ^ 2 + θ.2.2) * ∑ i, ω.2.2 i * σ i -
        κ * ‖σ‖ ^ 2)
    (hA : ∀ k y, A k y = ∫ ξ, deriv (u k) (y.1 + y.2 * ξ)
      ∂(gaussianReal 0 1).tilted fun ξ => u k (y.1 + y.2 * ξ))
    (hT : ∀ k y, T k y =
      ∫ ξ, (deriv (deriv (u k)) (y.1 + y.2 * ξ) + deriv (u k) (y.1 + y.2 * ξ) ^ 2)
        ∂(gaussianReal 0 1).tilted fun ξ => u k (y.1 + y.2 * ξ))
    {θ : ℝ × ℝ × ℝ} (hθ : θ ∈ adaptivePathRegion ρ r₁) {q r : ℝ} (hq : q ∈ Icc 0 ρ) (hr : 0 ≤ r)
    {l s : ℝ} (hl : θ + l • ((1, q, r) : ℝ × ℝ × ℝ) ∈ adaptivePathRegion ρ r₁) (hs : s ∈ Ioo 0 l)
    {θ' : ℝ × ℝ × ℝ} (hθ' : θ' = θ + s • ((1, q, r) : ℝ × ℝ × ℝ)) :
    HasDerivAt (fun x : ℝ => (N : ℝ)⁻¹ * ∫ ω, Real.log (∫ σ, Real.exp
        (e (θ + x • ((1, q, r) : ℝ × ℝ × ℝ)) κ ω σ)) ∂pathLaw[N, M])
      (∫ ω, (r * (ρ - q) / 2 +
        (1 / 2 * (∫ z, ((N : ℝ)⁻¹ * (∑ k, A k (Y θ' ω z.1 k, √(θ'.1 * ρ - θ'.2.1)) *
            A k (Y θ' ω z.2 k, √(θ'.1 * ρ - θ'.2.1))) - r) * ((N : ℝ)⁻¹ * ⟪z.1, z.2⟫ - q)
              ∂(volume.tilted (e θ' κ ω)).prod (volume.tilted (e θ' κ ω))) -
          1 / 2 * (∫ σ, (N : ℝ)⁻¹ * (∑ k, T k (Y θ' ω σ k, √(θ'.1 * ρ - θ'.2.1))) *
            ((N : ℝ)⁻¹ * ‖σ‖ ^ 2 - ρ) ∂volume.tilted (e θ' κ ω)) +
          r / 2 * ((∫ σ, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂volume.tilted (e θ' κ ω)) - ρ)))
        ∂pathLaw[N, M]) s := by
  have hγ (x : ℝ) : θ + x • ((1, q, r) : ℝ × ℝ × ℝ) =
      (θ.1 + x, θ.2.1 + (θ.1 + x - θ.1) * q, θ.2.2 + (θ.1 + x - θ.1) * r) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  have h1 : θ.1 + l ≤ 1 := by simpa using hl.1.2
  have hlin (a b x : ℝ) : HasDerivAt (fun x => a + (x - θ.1) * b) b x := by
    simpa using (((hasDerivAt_id x).sub_const θ.1).mul_const b).const_add a
  have key := hasDerivAt_path_freeEnergy (h := h) (ρ := ρ) (t := θ.1 + s) hN hκ
    (by linarith only [h1, hs.2]) hu hu' hu0 huD hD hD₂ (Q := fun x => θ.2.1 + (x - θ.1) * q)
    (Q' := fun _ => q) (R := fun x => θ.2.2 + (x - θ.1) * r) (R' := fun _ => r)
    (.of_forall fun x => ⟨hlin _ _ x, continuousAt_const⟩)
    (.of_forall fun x => ⟨hlin _ _ x, continuousAt_const⟩)
    (pos_or_eventually_eq_zero hθ.2.1.1 hq.1 hs.1 (fun _ => rfl) rfl)
    (pos_or_eventually_eq_zero (a := θ.1 * ρ - θ.2.1) (b := ρ - q) (c := θ.1)
      (f := fun x => x * ρ - (θ.2.1 + (x - θ.1) * q)) (sub_nonneg.2 hθ.2.1.2) (sub_nonneg.2 hq.2)
      hs.1 (fun x => by ring) rfl)
    (pos_or_eventually_eq_zero (a := h ^ 2 + θ.2.2) (b := r) (c := θ.1)
      (f := fun x => h ^ 2 + (θ.2.2 + (x - θ.1) * r)) (add_nonneg (sq_nonneg h) hθ.2.2.1) hr
      hs.1 (fun x => by ring) rfl)
    (A := fun k y => A k (y, √((θ.1 + s) * ρ - (θ.2.1 + (θ.1 + s - θ.1) * q))))
    (T := fun k y => T k (y, √((θ.1 + s) * ρ - (θ.2.1 + (θ.1 + s - θ.1) * q))))
    (fun k y => hA k _) (fun k y => hT k _)
    (Y := fun x => Y (x, θ.2.1 + (x - θ.1) * q, θ.2.2 + (x - θ.1) * r)) (fun x ω σ k => hY _ ω σ k)
    (e := fun x => e (x, θ.2.1 + (x - θ.1) * q, θ.2.2 + (x - θ.1) * r) κ)
    (fun x ω σ => he _ κ ω σ) fun ω => rfl
  have h2 := key.comp_const_add θ.1 s
  rw [hθ', hγ s]
  simp only [hγ]
  exact h2

/-- The observables of the sum rule are measurable, bounded, and continuous on the path. -/
private theorem path_observables {B c : ℝ} (hN : 0 < N) (hM : (M : ℝ) ≤ c * N) (hB : 0 ≤ B)
    (hY : ∀ θ ω σ k, Y θ ω σ k = (√N)⁻¹ * √(1 - θ.1) * ∑ i, ω.1 k i * σ i + √θ.2.1 * ω.2.1 k)
    (hA : ∀ k, Continuous (A k) ∧ ∀ y, |A k y| ≤ B) :
    (∀ θ : ℝ × ℝ × ℝ, Measurable fun p : PathDis[N, M] × ℝ^N =>
      (N : ℝ)⁻¹ * ∑ k, A k (Y θ p.1 p.2 k, √(θ.1 * ρ - θ.2.1))) ∧
    (∀ θ : ℝ × ℝ × ℝ, Measurable fun p : PathDis[N, M] × (ℝ^N) × (ℝ^N) =>
      (N : ℝ)⁻¹ * ∑ k, A k (Y θ p.1 p.2.1 k, √(θ.1 * ρ - θ.2.1)) *
        A k (Y θ p.1 p.2.2 k, √(θ.1 * ρ - θ.2.1))) ∧
    (∀ θ ω σ, |(N : ℝ)⁻¹ * ∑ k, A k (Y θ ω σ k, √(θ.1 * ρ - θ.2.1))| ≤ c * B) ∧
    (∀ θ ω σ τ, |(N : ℝ)⁻¹ * ∑ k, A k (Y θ ω σ k, √(θ.1 * ρ - θ.2.1)) *
      A k (Y θ ω τ k, √(θ.1 * ρ - θ.2.1))| ≤ c * B ^ 2) ∧
    ∀ ω σ k, Continuous fun θ : ℝ × ℝ × ℝ => A k (Y θ ω σ k, √(θ.1 * ρ - θ.2.1)) := by
  have hm (θ : ℝ × ℝ × ℝ) (k : Fin M) : Measurable fun p : PathDis[N, M] × ℝ^N =>
      A k (Y θ p.1 p.2 k, √(θ.1 * ρ - θ.2.1)) := by
    simp only [hY]
    exact (hA k).1.measurable.comp (by fun_prop)
  refine ⟨fun θ => (Finset.measurable_fun_sum _ fun k _ => hm θ k).const_mul _, fun θ =>
    (Finset.measurable_fun_sum _ fun k _ => ((hm θ k).comp (measurable_fst.prodMk
      (measurable_fst.comp measurable_snd))).mul ((hm θ k).comp (measurable_fst.prodMk
        (measurable_snd.comp measurable_snd)))).const_mul _,
    fun θ ω σ => abs_inv_mul_sum_le hN hM hB fun k => (hA k).2 _,
    fun θ ω σ τ => abs_inv_mul_sum_le hN hM (sq_nonneg B) fun k => ?_, fun ω σ k => ?_⟩
  · rw [abs_mul, sq]
    exact mul_le_mul ((hA k).2 _) ((hA k).2 _) (abs_nonneg _) hB
  · simp only [hY]
    exact (hA k).1.comp (by fun_prop)

/-- The mean overlap of two replicas is nonnegative and at most the mean self-overlap. -/
private theorem integral_overlap_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → Measure (ℝ^N)} [∀ ω, IsProbabilityMeasure (G ω)]
    (hG : ∀ ω, MemLp (fun σ : ℝ^N => σ) 2 (G ω))
    (h₁ : Integrable (fun ω => ∫ σ, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂G ω) P)
    (h₂ : Integrable (fun ω => ∫ z, (N : ℝ)⁻¹ * ⟪z.1, z.2⟫ ∂(G ω).prod (G ω)) P) :
    ∫ ω, ∫ z, (N : ℝ)⁻¹ * ⟪z.1, z.2⟫ ∂(G ω).prod (G ω) ∂P ∈
      Icc 0 (∫ ω, ∫ σ, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂G ω ∂P) := by
  have h (ω) := integral_prod_sum_mul_nonneg_and_le_of_memLp (G ω) Finset.univ
    (fun (i : Fin N) (σ : ℝ^N) => σ i) fun i _ => (hG ω).eval_piLp i
  have h0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  have e (z : (ℝ^N) × (ℝ^N)) : ⟪z.1, z.2⟫ = ∑ i, z.1 i * z.2 i := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  have k (ω) : 0 ≤ ∫ z, (N : ℝ)⁻¹ * ⟪z.1, z.2⟫ ∂(G ω).prod (G ω) ∧
      ∫ z, (N : ℝ)⁻¹ * ⟪z.1, z.2⟫ ∂(G ω).prod (G ω) ≤ ∫ σ, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂G ω := by
    simp only [integral_const_mul, e, EuclideanSpace.real_norm_sq_eq]
    exact ⟨mul_nonneg h0 (h ω).1, mul_le_mul_of_nonneg_left (h ω).2 h0⟩
  exact ⟨integral_nonneg fun ω => (k ω).1, integral_mono h₂ h₁ fun ω => (k ω).2⟩

/-- **The derivative on the path**: it is continuous in the point, in the confinement and in the
slopes, and it is the product form up to a small error if the overlaps concentrate. The functions
`A k` and `T k` are any bounded continuous functions. -/
private theorem path_derivative_facts {κ₀ κ₁ C B D' : ℝ} {S : PathDis[N, M] → ℝ} (hN : 0 < N)
    (hM : (M : ℝ) ≤ 2 * N) (hκ₀ : 0 < κ₀) (hC : 0 ≤ C) (hS1 : ∀ ω, 1 ≤ S ω)
    (hSm : Integrable (fun ω => S ω ^ 2) pathLaw[N, M])
    (hem : ∀ θ κ, Measurable (uncurry (e θ κ)))
    (hc : ∀ p ∈ adaptivePathRegion ρ r₁ ×ˢ Icc κ₀ κ₁, ∀ ω σ,
      e p.1 p.2 ω σ ≤ C * S ω * ‖σ‖ - κ₀ * ‖σ‖ ^ 2)
    (hl : ∀ p ∈ adaptivePathRegion ρ r₁ ×ˢ Icc κ₀ κ₁, ∀ ω σ, ‖σ‖ ≤ 1 → -(C * S ω) ≤ e p.1 p.2 ω σ)
    (hcont : ∀ ω σ, ContinuousOn (fun p : (ℝ × ℝ × ℝ) × ℝ => e p.1 p.2 ω σ)
      (adaptivePathRegion ρ r₁ ×ˢ Icc κ₀ κ₁))
    (hY : ∀ θ ω σ k, Y θ ω σ k = (√N)⁻¹ * √(1 - θ.1) * ∑ i, ω.1 k i * σ i + √θ.2.1 * ω.2.1 k)
    (hD : 0 ≤ D) (hD' : 0 ≤ D') (hB : B = 2 * (D ^ 2 + D'))
    (hA : ∀ k, Continuous (A k) ∧ ∀ y, |A k y| ≤ D)
    (hT : ∀ k, Continuous (T k) ∧ ∀ y, |T k y| ≤ D') :
    ∃ g : ℝ × ℝ × ℝ → ℝ → ℝ → ℝ → ℝ, (∀ θ κ q r, g θ κ q r = ∫ ω, (r * (ρ - q) / 2 +
      (1 / 2 * (∫ z, ((N : ℝ)⁻¹ * (∑ k, A k (Y θ ω z.1 k, √(θ.1 * ρ - θ.2.1)) *
          A k (Y θ ω z.2 k, √(θ.1 * ρ - θ.2.1))) - r) * ((N : ℝ)⁻¹ * ⟪z.1, z.2⟫ - q)
            ∂(volume.tilted (e θ κ ω)).prod (volume.tilted (e θ κ ω))) -
        1 / 2 * (∫ σ, (N : ℝ)⁻¹ * (∑ k, T k (Y θ ω σ k, √(θ.1 * ρ - θ.2.1))) *
          ((N : ℝ)⁻¹ * ‖σ‖ ^ 2 - ρ) ∂volume.tilted (e θ κ ω)) +
        r / 2 * ((∫ σ, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂volume.tilted (e θ κ ω)) - ρ))) ∂pathLaw[N, M]) ∧
      ContinuousOn (fun p : ((ℝ × ℝ × ℝ) × ℝ) × ℝ × ℝ => g p.1.1 p.1.2 p.2.1 p.2.2)
        ((adaptivePathRegion ρ r₁ ×ˢ Icc κ₀ κ₁) ×ˢ univ) ∧
      ∀ p ∈ adaptivePathRegion ρ r₁ ×ˢ Icc κ₀ κ₁, ∀ (G : PathDis[N, M] → Measure (ℝ^N)) (δ R : ℝ),
        (∀ ω, G ω = volume.tilted (e p.1 p.2 ω)) →
        ∫ ω, ∫ σ, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂G ω ∂pathLaw[N, M] = ρ →
        ∫ ω, ∫ z, (N : ℝ)⁻¹ * ⟪z.1, z.2⟫ ∂(G ω).prod (G ω) ∂pathLaw[N, M] = R →
        (Integrable (fun ω => ∫ σ, ((N : ℝ)⁻¹ * ‖σ‖ ^ 2 - ρ) ^ 2 ∂G ω) pathLaw[N, M] ∧
          ∫ ω, ∫ σ, ((N : ℝ)⁻¹ * ‖σ‖ ^ 2 - ρ) ^ 2 ∂G ω ∂pathLaw[N, M] ≤ δ) ∧
        (Integrable (fun ω => ∫ z, ((N : ℝ)⁻¹ * ⟪z.1, z.2⟫ - R) ^ 2 ∂(G ω).prod (G ω))
            pathLaw[N, M] ∧
          ∫ ω, ∫ z, ((N : ℝ)⁻¹ * ⟪z.1, z.2⟫ - R) ^ 2 ∂(G ω).prod (G ω) ∂pathLaw[N, M] ≤ δ) →
        ∀ q r, |g p.1 p.2 q r - (1 / 2 * r * (ρ - q) + 1 / 2 * ((∫ ω, ∫ z, (N : ℝ)⁻¹ *
          (∑ k, A k (Y p.1 ω z.1 k, √(p.1.1 * ρ - p.1.2.1)) *
            A k (Y p.1 ω z.2 k, √(p.1.1 * ρ - p.1.2.1))) ∂(G ω).prod (G ω) ∂pathLaw[N, M]) - r) *
              (R - q))| ≤ B * √δ := by
  obtain ⟨-, a2, -, a4, a5⟩ := path_observables (ρ := ρ) hN hM hD hY hA
  obtain ⟨t1, -, t3, -, t5⟩ := path_observables (ρ := ρ) hN hM hD' hY hT
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have b1 (θ ω) (z : (ℝ^N) × (ℝ^N)) := (a4 θ ω z.1 z.2).trans
    (by rw [hB]; linarith only [hD'] : 2 * D ^ 2 ≤ B)
  have b2 (θ ω σ) := (t3 θ ω σ).trans (by rw [hB]; linarith only [sq_nonneg D] : 2 * D' ≤ B)
  obtain ⟨g1, g2⟩ := overlap_growth hN
  refine ⟨_, fun _ _ _ _ => rfl, ?_, fun p hp G δ R hG hρ hR h q r => ?_⟩
  · exact continuousOn_integral_sum_rule (e := fun p : (ℝ × ℝ × ℝ) × ℝ => e p.1 p.2)
      (S₁₂ := fun p ω z => (N : ℝ)⁻¹ * (∑ k, A k (Y p.1 ω z.1 k, √(p.1.1 * ρ - p.1.2.1)) *
        A k (Y p.1 ω z.2 k, √(p.1.1 * ρ - p.1.2.1))))
      (S₁₁ := fun p ω σ => (N : ℝ)⁻¹ * ∑ k, T k (Y p.1 ω σ k, √(p.1.1 * ρ - p.1.2.1)))
      (R₁₂ := fun z : (ℝ^N) × (ℝ^N) => (N : ℝ)⁻¹ * ⟪z.1, z.2⟫)
      (R₁₁ := fun σ : ℝ^N => (N : ℝ)⁻¹ * ‖σ‖ ^ 2) hκ₀ hC hS1 hSm (fun p _ => hem p.1 p.2) hc hl
      hcont hB0 (fun p _ => a2 p.1) (fun p => b1 p.1) (fun ω z => (continuous_const.mul
        (continuous_finsetSum _ fun k _ => ((a5 ω z.1 k).mul (a5 ω z.2 k)).comp
          continuous_fst)).continuousOn) (fun p _ => t1 p.1) (fun p => b2 p.1)
      (fun ω σ => (continuous_const.mul (continuous_finsetSum _ fun k _ =>
        (t5 ω σ k).comp continuous_fst)).continuousOn) (by fun_prop) g1 (by fun_prop) g2
      (fun _ _ => rfl) ρ
  · simp only [← hG]
    exact abs_integral_sum_rule_sub_product_le_of_confining
      (e := fun p : (ℝ × ℝ × ℝ) × ℝ => e p.1 p.2)
      (S₁₂ := fun p ω z => (N : ℝ)⁻¹ * (∑ k, A k (Y p.1 ω z.1 k, √(p.1.1 * ρ - p.1.2.1)) *
        A k (Y p.1 ω z.2 k, √(p.1.1 * ρ - p.1.2.1))))
      (S₁₁ := fun p ω σ => (N : ℝ)⁻¹ * ∑ k, T k (Y p.1 ω σ k, √(p.1.1 * ρ - p.1.2.1)))
      (R₁₂ := fun z : (ℝ^N) × (ℝ^N) => (N : ℝ)⁻¹ * ⟪z.1, z.2⟫)
      (R₁₁ := fun σ : ℝ^N => (N : ℝ)⁻¹ * ‖σ‖ ^ 2) hκ₀ hC hS1 hSm (fun p _ => hem p.1 p.2) hc hl hB0
      (fun p _ => a2 p.1) (fun p => b1 p.1) (fun p _ => t1 p.1) (fun p => b2 p.1) (by fun_prop) g1
      (by fun_prop) g2 hp hG hρ hR h.1.1 h.1.2 h.2.1 h.2.2 q r

/-- The mean of the overlap of the constraints is in `[0, c D²]` for loads at most `c`. -/
private theorem integral_constraint_overlap_mem_Icc {c : ℝ} (hN : 0 < N) (hM : (M : ℝ) ≤ c * N)
    (hD : 0 ≤ D)
    (hY : ∀ θ ω σ k, Y θ ω σ k = (√N)⁻¹ * √(1 - θ.1) * ∑ i, ω.1 k i * σ i + √θ.2.1 * ω.2.1 k)
    (hA : ∀ k, Continuous (A k) ∧ ∀ y, |A k y| ≤ D) (θ : ℝ × ℝ × ℝ)
    {G : PathDis[N, M] → Measure (ℝ^N)} [∀ ω, IsProbabilityMeasure (G ω)] :
    ∫ ω, ∫ z, (N : ℝ)⁻¹ * (∑ k, A k (Y θ ω z.1 k, √(θ.1 * ρ - θ.2.1)) *
      A k (Y θ ω z.2 k, √(θ.1 * ρ - θ.2.1))) ∂(G ω).prod (G ω) ∂pathLaw[N, M] ∈
        Icc 0 (c * D ^ 2) := by
  have h (ω) := integral_prod_sum_mul_nonneg_and_le_of_memLp (G ω) Finset.univ
    (fun k σ => A k (Y θ ω σ k, √(θ.1 * ρ - θ.2.1))) fun k _ => .of_bound (by
      simp only [hY]
      exact ((hA k).1.measurable.comp (by fun_prop)).aestronglyMeasurable) D
        (ae_of_all _ fun σ => (hA k).2 _)
  have hb := (path_observables (ρ := ρ) hN hM hD hY hA).2.2.2.1
  refine ⟨integral_nonneg fun ω => ?_, (le_abs_self _).trans ?_⟩
  · dsimp only
    rw [integral_const_mul]
    exact mul_nonneg (by positivity) (h ω).1
  · exact abs_integral_integral_le_of_forall_abs_le _ _ _ fun ω z => hb θ ω z.1 z.2

/-- `integral_overlap_mem_Icc` for the Gibbs measures of confined energies. -/
private theorem integral_confined_overlap_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {κ₀ C : ℝ} {S : Ω → ℝ} {E : Ω → ℝ^N → ℝ} (hN : 0 < N) (hκ₀ : 0 < κ₀) (hC : 0 ≤ C)
    (hS1 : ∀ ω, 1 ≤ S ω) (hSm : Integrable (fun ω => S ω ^ 2) P) (hE : Measurable (uncurry E))
    (hc : ∀ ω σ, E ω σ ≤ C * S ω * ‖σ‖ - κ₀ * ‖σ‖ ^ 2)
    (hl : ∀ ω σ, ‖σ‖ ≤ 1 → -(C * S ω) ≤ E ω σ) [∀ ω, IsProbabilityMeasure (volume.tilted (E ω))] :
    ∫ ω, ∫ z, (N : ℝ)⁻¹ * ⟪z.1, z.2⟫ ∂(volume.tilted (E ω)).prod (volume.tilted (E ω)) ∂P ∈
      Icc 0 (∫ ω, ∫ σ, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂volume.tilted (E ω) ∂P) := by
  obtain ⟨g1, g2⟩ := overlap_growth hN
  exact integral_overlap_mem_Icc (fun ω => memLp_of_poly_bound_of_confining hκ₀
      hE.of_uncurry_left.aestronglyMeasurable (A := 0)
      (fun σ => (hc ω σ).trans_eq (by rw [zero_add])) (by fun_prop) (C := 1) (m := 1)
      (fun σ => by rw [pow_one, one_mul]; exact le_add_of_nonneg_left zero_le_one) 2)
    (integrable_integral_tilted_of_confining (L := 1) (m := 2) hκ₀ hC hS1 hSm hE hc hl
      (Y := fun _ σ => (N : ℝ)⁻¹ * ‖σ‖ ^ 2)
      ((measurable_snd.norm.pow_const 2).const_mul _).stronglyMeasurable
      fun ω σ => (g2 σ).trans_eq (one_mul _).symm)
    (integrable_integral_prod_tilted_of_confining (L := 1) (m := 2) hκ₀ hC hS1 hSm hE hc hl
      (Y := fun _ z => (N : ℝ)⁻¹ * ⟪z.1, z.2⟫)
      (measurable_snd.fst.inner measurable_snd.snd |>.const_mul _).stronglyMeasurable
      fun ω z => (g1 z).trans_eq (one_mul _).symm).2

/-- **The sum rules for a fixed size.** The function `κ` is a continuous choice of the confinement
where the mean self-overlap is `ρ`, and the overlaps concentrate at all points `(θ, κ θ)`. -/
private theorem path_sum_rule_of_confinement {κ₀ κ₁ c δ ε : ℝ} {κ : ℝ × ℝ × ℝ → ℝ} (hN : 0 < N)
    (hc : c ≤ 2) (hM : (M : ℝ) ≤ c * N) (hκ₀ : 0 < κ₀) (hρ : 0 ≤ ρ) (hr₁ : 0 ≤ r₁)
    (hcr : c * D ^ 2 ≤ r₁) (hD0 : 0 ≤ D) (hu : ∀ k, Differentiable ℝ (u k))
    (hu' : ∀ k, Differentiable ℝ (deriv (u k))) (hu'' : ∀ k, Continuous (deriv (deriv (u k))))
    (hu0 : ∀ k y, u k y ≤ 0) (huD : ∀ k y, -D * (1 + |y|) ≤ u k y)
    (hD : ∀ k y, |deriv (u k) y| ≤ D) (hD₂ : ∀ k y, |deriv (deriv (u k)) y| ≤ D)
    (hY : ∀ θ ω σ k, Y θ ω σ k = (√N)⁻¹ * √(1 - θ.1) * ∑ i, ω.1 k i * σ i + √θ.2.1 * ω.2.1 k)
    (he : ∀ θ κ ω σ, e θ κ ω σ = (∑ k, Real.log (∫ ξ, Real.exp (u k (Y θ ω σ k +
      √(θ.1 * ρ - θ.2.1) * ξ)) ∂gaussianReal 0 1)) + √(h ^ 2 + θ.2.2) * ∑ i, ω.2.2 i * σ i -
        κ * ‖σ‖ ^ 2) {F : ℝ × ℝ × ℝ → ℝ → ℝ}
    (hF : ∀ θ κ, F θ κ =
      (N : ℝ)⁻¹ * (∫ ω, Real.log (∫ σ, Real.exp (e θ κ ω σ)) ∂pathLaw[N, M]) + κ * ρ)
    (hκc : ContinuousOn κ (adaptivePathRegion ρ r₁))
    (hκ : ∀ θ ∈ adaptivePathRegion ρ r₁, κ θ ∈ Icc κ₀ κ₁ ∧
      ∫ ω, ∫ σ, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂volume.tilted (e θ (κ θ) ω) ∂pathLaw[N, M] = ρ ∧
      ∀ κ' ∈ Icc κ₀ κ₁, F θ (κ θ) ≤ F θ κ')
    (hδ : ∀ θ ∈ adaptivePathRegion ρ r₁, ∀ (G : PathDis[N, M] → Measure (ℝ^N)) (R q : ℝ),
      (∀ ω, G ω = volume.tilted (e θ (κ θ) ω)) →
      R = ∫ ω, ∫ σ, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂G ω ∂pathLaw[N, M] →
      q = ∫ ω, ∫ z, (N : ℝ)⁻¹ * ⟪z.1, z.2⟫ ∂(G ω).prod (G ω) ∂pathLaw[N, M] →
      (Integrable (fun ω => ∫ σ, ((N : ℝ)⁻¹ * ‖σ‖ ^ 2 - R) ^ 2 ∂G ω) pathLaw[N, M] ∧
        ∫ ω, ∫ σ, ((N : ℝ)⁻¹ * ‖σ‖ ^ 2 - R) ^ 2 ∂G ω ∂pathLaw[N, M] ≤ δ) ∧
      (Integrable (fun ω => ∫ z, ((N : ℝ)⁻¹ * ⟪z.1, z.2⟫ - q) ^ 2 ∂(G ω).prod (G ω))
          pathLaw[N, M] ∧
        ∫ ω, ∫ z, ((N : ℝ)⁻¹ * ⟪z.1, z.2⟫ - q) ^ 2 ∂(G ω).prod (G ω) ∂pathLaw[N, M] ≤ δ))
    (hε : 0 < ε) :
    (∀ ψ : ℝ → ℝ, (∀ r ∈ Icc 0 r₁, ψ r ∈ Icc 0 ρ) → ∃ n : ℕ, 0 < n ∧ ∃ r : ℕ → ℝ,
        (∀ i < n, r i ∈ Icc 0 r₁) ∧ ∀ θ : ℝ × ℝ × ℝ,
        θ = (1, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ψ (r i),
          (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, r i) →
        |F θ (κ θ) - F 0 (κ 0) - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, 1 / 2 * r i * (ρ - ψ (r i))| ≤
          2 * (D ^ 2 + (D + D ^ 2)) * √δ + ε) ∧
      ∀ r ∈ Icc 0 r₁, ∃ q ∈ Icc 0 ρ, |F (1, q, r) (κ (1, q, r)) - F 0 (κ 0) -
        1 / 2 * r * (ρ - q)| ≤ 2 * (D ^ 2 + (D + D ^ 2)) * √δ + ε := by
  obtain ⟨C, S, hC, hS1, hSm, hem, hco, hl, hcont⟩ := exists_confining_path (κ₁ := κ₁) hN hκ₀ hρ hr₁
    hD0 (fun k => (hu k).lipschitzWith_of_abs_deriv_le (hD k)) hu0 huD hY he
  obtain ⟨A, hA⟩ : ∃ A : Fin M → ℝ × ℝ → ℝ, ∀ k y, A k y = ∫ ξ, deriv (u k) (y.1 + y.2 * ξ)
    ∂(gaussianReal 0 1).tilted fun ξ => u k (y.1 + y.2 * ξ) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Fin M → ℝ × ℝ → ℝ, ∀ k y, T k y =
      ∫ ξ, (deriv (deriv (u k)) (y.1 + y.2 * ξ) + deriv (u k) (y.1 + y.2 * ξ) ^ 2)
        ∂(gaussianReal 0 1).tilted fun ξ => u k (y.1 + y.2 * ξ) := ⟨_, fun _ _ => rfl⟩
  have hAT (k) := smoothed_derivative_bounds (hu k) (hu' k) (hu'' k) (hu0 k) (huD k) (hD k) (hD₂ k)
    (hA k) (hT k)
  have hν (θ) (hθ : θ ∈ adaptivePathRegion ρ r₁) (ω) :
      IsProbabilityMeasure (volume.tilted (e θ (κ θ) ω)) := by
    refine isProbabilityMeasure_tilted (integrable_exp_of_confining hκ₀
      (hem θ (κ θ)).of_uncurry_left.aestronglyMeasurable (A := 0) (B := C * S ω) fun σ => ?_)
    rw [zero_add]
    exact hco (θ, κ θ) ⟨hθ, (hκ θ hθ).1⟩ ω σ
  have hM2 : (M : ℝ) ≤ 2 * N := hM.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg N))
  obtain ⟨g, hgd, hg, herr⟩ := path_derivative_facts (κ₁ := κ₁) hN hM2 hκ₀ hC hS1 (hSm 2) hem hco hl
    hcont hY hD0 (by positivity : 0 ≤ D + D ^ 2) rfl (fun k => (hAT k).1) fun k => (hAT k).2
  refine exists_abs_min_sub_le_of_product_error (c := 1 / 2) (m := κ) hρ hr₁ hκc
    (fun θ hθ => (hκ θ hθ).1) (fun θ hθ => (hκ θ hθ).2.2) (fun x hx => ?_) hg
    (fun θ hθ x hx q hq r hr l hl s hs => ?_) (fun θ hθ q _ r _ => ?_)
    (S := fun θ => ∫ ω, ∫ z, (N : ℝ)⁻¹ * (∑ k, A k (Y θ ω z.1 k, √(θ.1 * ρ - θ.2.1)) *
      A k (Y θ ω z.2 k, √(θ.1 * ρ - θ.2.1)))
        ∂(volume.tilted (e θ (κ θ) ω)).prod (volume.tilted (e θ (κ θ) ω)) ∂pathLaw[N, M])
    (R := fun θ => ∫ ω, ∫ z, (N : ℝ)⁻¹ * ⟪z.1, z.2⟫
      ∂(volume.tilted (e θ (κ θ) ω)).prod (volume.tilted (e θ (κ θ) ω)) ∂pathLaw[N, M])
    (fun θ hθ => ?_) (fun θ hθ => ?_) hε
  · simp only [hF]
    refine (continuousOn_const.mul (continuousOn_integral_log_integral_exp_of_confining hκ₀ hC hS1
      ((memLp_two_iff_integrable_sq ?_).2 (hSm 2)) (fun θ _ => hem θ x)
      (fun θ hθ => hco (θ, x) ⟨hθ, hx⟩) (fun θ hθ => hl (θ, x) ⟨hθ, hx⟩) fun ω σ =>
        (hcont ω σ).comp (f := fun θ => (θ, x)) (by fun_prop) fun θ hθ => ⟨hθ, hx⟩)).add
      continuousOn_const
    simpa only [pow_one] using (hSm 1).aestronglyMeasurable
  · simp only [hF, hgd]
    exact (hasDerivAt_path_direction hN (hκ₀.trans_le hx.1) hu hu' hu0 huD hD hD₂ hY he hA hT hθ hq
      hr.1 hl hs rfl).add_const _
  · exact herr (θ, κ θ) ⟨hθ, (hκ θ hθ).1⟩ _ δ _ (fun _ => rfl) (hκ θ hθ).2.1 rfl
      (hδ θ hθ _ ρ _ (fun _ => rfl) (hκ θ hθ).2.1.symm rfl) q r
  · have := hν θ hθ
    exact Icc_subset_Icc le_rfl hcr
      (integral_constraint_overlap_mem_Icc hN hM hD0 hY (fun k => (hAT k).1) θ)
  · have := hν θ hθ
    have h1 := integral_confined_overlap_mem_Icc hN hκ₀ hC hS1 (hSm 2) (hem θ (κ θ))
      (hco (θ, κ θ) ⟨hθ, (hκ θ hθ).1⟩) (hl (θ, κ θ) ⟨hθ, (hκ θ hθ).1⟩)
    rwa [(hκ θ hθ).2.1] at h1

end FixedSize

/-- **The sum rules on the interpolation path, for loads less than two.** The potentials are concave
and nonpositive, with `-D (1 + |y|) ≤ u k y`, and they have two continuous derivatives bounded by
`D`. The load is at most `a < 2`, and `a D² ≤ r₁`. If `a` is not less than one, the potentials are
at least `-D` on a half-line.
Let `F θ κ` be the mean free energy at the point `θ = (t, Q, r)` of the path with the confinement
`κ`, plus `κ ρ`. There are `0 < κ₀ ≤ κ₁` and `K` that depend only on `a`, `D`, `h₀`, `r₁`, `ρ₀` and
`ρ₁`, and a continuous function `κ` on the path with values in `[κ₀, κ₁]`, such that for `N ≥ N₀`

* the mean self-overlap at `(θ, κ θ)` is `ρ`, and `κ θ` minimizes `F θ` over all `κ > 0`;
* for every function `ψ` from `[0, r₁]` to `[0, ρ]` there are `r i ∈ [0, r₁]`, `i < n`, such that at
  `θ = (1, mean of ψ (r i), mean of r i)` the difference `F θ (κ θ) - F 0 (κ 0)` is the mean of
  `r i (ρ - ψ (r i)) / 2`, up to `K / √N`; for a constant `ψ = q` this is `r (ρ - q) / 2`;
* for every `r ∈ [0, r₁]` there is a `q ∈ [0, ρ]` with
  `|F (1, q, r) (κ (1, q, r)) - F 0 (κ 0) - r (ρ - q) / 2| ≤ K / √N`.

At `θ = 0` the energy is the one of the model, and at `θ = (1, q, r)` the spins and the constraints
are independent. The constants do not depend on the modulus of continuity of `u''`. -/
theorem exists_path_sum_rule {a : ℝ} (ha : a < 2) {D : ℝ} (hD0 : 0 ≤ D) (h₀ ρ₁ : ℝ) {r₁ ρ₀ : ℝ}
    (hr₁ : 0 ≤ r₁) (har : a * D ^ 2 ≤ r₁) (hρ₀ : 0 < ρ₀) :
    ∃ κ₀ κ₁ K : ℝ, 0 < κ₀ ∧ κ₀ ≤ κ₁ ∧ 0 ≤ K ∧ ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ (N M : ℕ) (h ρ : ℝ)
      (u : Fin M → ℝ → ℝ) (Y : ℝ × ℝ × ℝ → PathDis[N, M] → ℝ^N → Fin M → ℝ)
      (e : ℝ × ℝ × ℝ → ℝ → PathDis[N, M] → ℝ^N → ℝ) (F : ℝ × ℝ × ℝ → ℝ → ℝ),
      N₀ ≤ N → (M : ℝ) ≤ a * N → |h| ≤ h₀ → ρ ∈ Icc ρ₀ ρ₁ →
      (∀ k, ConcaveOn ℝ Set.univ (u k)) → (∀ k y, u k y ≤ 0) →
      (∀ k y, -D * (1 + |y|) ≤ u k y) →
      (a < 1 ∨ ∀ k, (∀ y, 0 ≤ y → -D ≤ u k y) ∨ ∀ y, y ≤ 0 → -D ≤ u k y) →
      (∀ k, Differentiable ℝ (u k)) → (∀ k, Differentiable ℝ (deriv (u k))) →
      (∀ k, Continuous (deriv (deriv (u k)))) → (∀ k y, |deriv (u k) y| ≤ D) →
      (∀ k y, |deriv (deriv (u k)) y| ≤ D) →
      (∀ θ ω σ k, Y θ ω σ k = (√N)⁻¹ * √(1 - θ.1) * ∑ i, ω.1 k i * σ i + √θ.2.1 * ω.2.1 k) →
      (∀ θ κ ω σ, e θ κ ω σ = (∑ k, Real.log (∫ ξ, Real.exp (u k (Y θ ω σ k +
        √(θ.1 * ρ - θ.2.1) * ξ)) ∂gaussianReal 0 1)) + √(h ^ 2 + θ.2.2) * ∑ i, ω.2.2 i * σ i -
          κ * ‖σ‖ ^ 2) →
      (∀ θ κ, F θ κ =
        (N : ℝ)⁻¹ * (∫ ω, Real.log (∫ σ, Real.exp (e θ κ ω σ)) ∂pathLaw[N, M]) + κ * ρ) →
      ∃ κ : ℝ × ℝ × ℝ → ℝ, ContinuousOn κ (adaptivePathRegion ρ r₁) ∧
        (∀ θ ∈ adaptivePathRegion ρ r₁, κ θ ∈ Icc κ₀ κ₁ ∧
          ∫ ω, ∫ σ, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂volume.tilted (e θ (κ θ) ω) ∂pathLaw[N, M] = ρ ∧
          ∀ κ', 0 < κ' → F θ (κ θ) ≤ F θ κ') ∧
        (∀ ψ : ℝ → ℝ, (∀ r ∈ Icc 0 r₁, ψ r ∈ Icc 0 ρ) → ∃ n : ℕ, 0 < n ∧ ∃ r : ℕ → ℝ,
          (∀ i < n, r i ∈ Icc 0 r₁) ∧ ∀ θ : ℝ × ℝ × ℝ,
          θ = (1, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ψ (r i),
            (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, r i) →
          |F θ (κ θ) - F 0 (κ 0) -
            (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, 1 / 2 * r i * (ρ - ψ (r i))| ≤ K / √N) ∧
        ∀ r ∈ Icc 0 r₁, ∃ q ∈ Icc 0 ρ, |F (1, q, r) (κ (1, q, r)) - F 0 (κ 0) -
          1 / 2 * r * (ρ - q)| ≤ K / √N := by
  obtain ⟨κ₀, κ₁, hκ₀, hκ, N₀, hN₀, H⟩ := exists_path_confinement ha hD0 h₀ ρ₁ hr₁ hρ₀
  obtain ⟨K, hK, L⟩ := exists_integral_averaged_path_overlaps_sub_sq_le κ₀ κ₁ h₀ D ρ₁ hκ₀ hr₁
  refine ⟨κ₀, κ₁, 2 * (D ^ 2 + (D + D ^ 2)) * √K + 1, hκ₀, hκ, by positivity, N₀, hN₀, ?_⟩
  intro N M h ρ u Y e F hN hM hh hρ huc hu0 huD hu1 hu hu' hu'' hD hD₂ hY he hF
  have hN1 : 0 < N := hN₀.trans_le hN
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN1
  obtain ⟨κ, hκc, hκm⟩ := H N M h ρ _ u Y e hN hM hh hρ
    (fun k => (hu k).lipschitzWith_of_abs_deriv_le (hD k)) hu0 huD hu1 hY he
  simp only [← hF] at hκm
  have hM10 : M ≤ 10 * N := by
    have h1 : (M : ℝ) ≤ 10 * N := hM.trans
      (mul_le_mul_of_nonneg_right (by linarith only [ha]) hN0.le)
    exact_mod_cast h1
  have e1 : 2 * (D ^ 2 + (D + D ^ 2)) * √(K / N) + 1 / √N =
      (2 * (D ^ 2 + (D + D ^ 2)) * √K + 1) / √N := by
    rw [Real.sqrt_div hK]
    ring
  rw [← e1]
  exact ⟨κ, hκc, hκm, path_sum_rule_of_confinement hN1 ha.le hM hκ₀ (hρ₀.le.trans hρ.1) hr₁ har hD0
    hu hu' hu'' hu0 huD hD hD₂ hY he hF hκc (fun θ hθ => ⟨(hκm θ hθ).1, (hκm θ hθ).2.1,
      fun κ' hκ' => (hκm θ hθ).2.2 κ' (hκ₀.trans_le hκ'.1)⟩)
    (fun θ hθ G R q hG hR hq => L N M (κ θ) h ρ θ u G R q
      (hκm θ hθ).1.1 (hκm θ hθ).1.2 hh (hρ₀.le.trans hρ.1) hρ.2 hθ hM10 hN1 huc hu0 huD hu hD
      (fun k x y => by
        simpa only [Real.dist_eq, Real.coe_toNNReal _ hD0] using
          ((hu' k).lipschitzWith_of_abs_deriv_le (hD₂ k)).dist_le_mul x y)
      (fun ω => (hG ω).trans (congrArg _ (funext fun σ => by rw [he]; simp only [hY]))) hR hq)
    (by positivity)⟩

end SpinGlasses

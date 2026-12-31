/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Prod
import LeanMachineLearning.ForMathlib.Analysis.Calculus.StationaryEnvelope
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.AffineAverageFDeriv
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.GaussianHyperbolicRatio
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.GaussianTanhLargeMean
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.ReplicaSymmetricSolution
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.GaussianTanhAverage
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The replica-symmetric free energy of the Hopfield model as a function of its parameters

The replica-symmetric free energy of the Hopfield model, found by Amit, Gutfreund and Sompolinsky,
is the function `F(α, β, h, r, μ, q)` of (10.174) in Talagrand's Volume II. Here the patterns other
than the first one have a coupling `b` of their own; the book has `b = β`. The replica-symmetric
equations say that `F` is stationary in `(μ, q, r)` (Lemma 10.8.3). So the derivative of its value
along a curve of solutions comes only from the field `h` and the coupling `b`, by the envelope
theorem: it is `μ dh + (ρ / 2) db` with `ρ = α (1 - b (1 - q)²) / (1 - b (1 - q))²`. The envelope
theorem needs only that the solution is Lipschitz in the parameter at the point, which follows from
the contraction.

## Main results

* `SpinGlasses.hopfieldRSFreeEnergy`: the function (10.174).
* `SpinGlasses.isBigO_solution_sub`: the solution is Lipschitz in the parameter at each point.
* `SpinGlasses.hasDerivWithinAt_hopfieldRSFreeEnergy`: the derivative along a curve of solutions.
* `SpinGlasses.tendsto_hopfieldRSFreeEnergy_sub_atTop`: the behaviour at large fields.

## References

* D. J. Amit, H. Gutfreund and H. Sompolinsky, *Statistical mechanics of neural networks near
  saturation*, Annals of Physics 173 (1987).
* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Section 10.8.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Function Asymptotics
open scoped Topology

namespace SpinGlasses

/-- **The replica-symmetric free energy of the Hopfield model** as a function of the load `α`, the
inverse temperature `β`, the coupling `b` of the patterns other than the first one, the field `h`
and the order parameters `μ`, `q`, `r`. For `b = β` it is (10.174) of Talagrand's Volume II. -/
noncomputable def hopfieldRSFreeEnergy (α β b h μ q r : ℝ) : ℝ :=
  Real.log 2 - β * μ ^ 2 / 2 +
    α / 2 * (b * q / (1 - b * (1 - q)) - Real.log (1 - b * (1 - q))) -
    b ^ 2 * r / 2 * (1 - q) +
    ∫ z, Real.log (Real.cosh (b * √r * z + (β * μ + h))) ∂gaussianReal 0 1

/-- The defining formula of `hopfieldRSFreeEnergy`. -/
theorem hopfieldRSFreeEnergy_def (α β b h μ q r : ℝ) :
    hopfieldRSFreeEnergy α β b h μ q r =
      Real.log 2 - β * μ ^ 2 / 2 +
        α / 2 * (b * q / (1 - b * (1 - q)) - Real.log (1 - b * (1 - q))) -
        b ^ 2 * r / 2 * (1 - q) +
        ∫ z, Real.log (Real.cosh (b * √r * z + (β * μ + h))) ∂gaussianReal 0 1 := (rfl)

/-- The derivative in `(b, q)` of the entropic term of the free energy. -/
private theorem hasFDerivAt_entropic_term {α b q : ℝ} (hD : 0 < 1 - b * (1 - q)) :
    HasFDerivAt (fun p : ℝ × ℝ =>
        α / 2 * (p.1 * p.2 / (1 - p.1 * (1 - p.2)) - Real.log (1 - p.1 * (1 - p.2))))
      ((α * (1 - b * (1 - q) ^ 2) / (2 * (1 - b * (1 - q)) ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (α * b ^ 2 * q / (2 * (1 - b * (1 - q)) ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (b, q) := by
  have e₁ : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (b, q) :=
    hasFDerivAt_fst
  have e₂ : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (b, q) :=
    hasFDerivAt_snd
  have h1 := (e₁.mul (e₂.const_sub 1)).const_sub 1
  have h2 := (((e₁.mul e₂).mul ((hasDerivAt_inv hD.ne').comp_hasFDerivAt (b, q) h1)).sub
    (h1.log hD.ne')).const_mul (α / 2)
  refine (h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)).congr_of_eventuallyEq
    (Eventually.of_forall fun p => by simp [div_eq_mul_inv])
  simp
  field_simp
  ring

/-- **The free energy is stationary at a solution** (Lemma 10.8.3 of Volume II), in the coordinates
`(μ, t, q)` with `t = b √r`: its Fréchet derivative at `((h, b), (μ, t, q))` is `μ dh + (ρ / 2) db`
with `ρ = α (1 - b (1 - q)²) / (1 - b (1 - q))²`. In particular it vanishes in the directions of the
order parameters. -/
theorem hasFDerivAt_hopfieldRSFreeEnergy {α β b h μ t q : ℝ} (hD : 0 < 1 - b * (1 - q))
    (hμ : ∫ z, Real.tanh (t * z + (β * μ + h)) ∂gaussianReal 0 1 = μ)
    (hq : ∫ z, Real.tanh (t * z + (β * μ + h)) ^ 2 ∂gaussianReal 0 1 = q)
    (ht : t ^ 2 = α * b ^ 2 * q / (1 - b * (1 - q)) ^ 2) :
    HasFDerivAt (fun x : (ℝ × ℝ) × ℝ × ℝ × ℝ =>
        Real.log 2 - β * x.2.1 ^ 2 / 2 +
          α / 2 * (x.1.2 * x.2.2.2 / (1 - x.1.2 * (1 - x.2.2.2)) -
            Real.log (1 - x.1.2 * (1 - x.2.2.2))) -
          x.2.2.1 ^ 2 / 2 * (1 - x.2.2.2) +
          ∫ z, Real.log (Real.cosh (x.2.2.1 * z + (β * x.2.1 + x.1.1))) ∂gaussianReal 0 1)
        ((μ • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (α * (1 - b * (1 - q) ^ 2) / (2 * (1 - b * (1 - q)) ^ 2)) •
            ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ × ℝ)))
        ((h, b), μ, t, q) := by
  have e : HasFDerivAt (fun x : (ℝ × ℝ) × ℝ × ℝ × ℝ => x.1)
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ × ℝ)) ((h, b), μ, t, q) := hasFDerivAt_fst
  have e' : HasFDerivAt (fun x : (ℝ × ℝ) × ℝ × ℝ × ℝ => x.2)
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ × ℝ)) ((h, b), μ, t, q) := hasFDerivAt_snd
  have e₁ := e'.fst
  have e₂ := e'.snd.fst
  have e₃ := e'.snd.snd
  have hA := hasFDerivAt_integral_comp_mul_add_gaussianReal (f' := Real.tanh) (C := 1)
    Real.hasDerivAt_log_cosh Real.continuous_tanh (fun x => (Real.abs_tanh_lt_one x).le)
    (β * μ + h, t)
  have hstein : ∫ z, z * Real.tanh (t * z + (β * μ + h)) ∂gaussianReal 0 1 = t * (1 - q) := by
    rw [integral_id_mul_tanh_affine_gaussianReal, integral_one_sub_tanh_sq_mul_add_gaussianReal, hq]
  simp only [hμ, hstein] at hA
  have hA' := hA.comp ((h, b), μ, t, q) (((e₁.const_mul β).add e.fst).prodMk e₂)
  have hk := (hasFDerivAt_entropic_term (α := α) hD).comp ((h, b), μ, t, q) (e.snd.prodMk e₃)
  have h3 : α * b ^ 2 * q / (2 * (1 - b * (1 - q)) ^ 2) = t ^ 2 / 2 := by
    rw [ht]
    field_simp
  rw [h3] at hk
  have h1 := ((((e₁.pow 2).const_mul β).mul_const 2⁻¹).const_sub (Real.log 2)).add hk
  have h2 := (h1.sub (((e₂.pow 2).mul_const 2⁻¹).mul (e₃.const_sub 1))).add hA'
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp
  ring

variable {α β : ℝ} {H b m τ : ℝ → ℝ} {T : Set ℝ} {x : ℝ → ℝ × ℝ × ℝ} {u₀ : ℝ}

/-- Let the field `H u` and the coupling `b u` depend on a parameter `u`. At a fixed point `p₀` of
the map at the parameter `u₀`, the maps at the parameters `u` differ by `O(u - u₀)`. -/
private theorem isBigO_hopfieldRSMap_sub {l : Filter ℝ} (hl : l ≤ 𝓝 u₀) {p₀ : ℝ × ℝ}
    (hH : (fun u => H u - H u₀) =O[l] fun u => u - u₀)
    (hb : (fun u => b u - b u₀) =O[l] fun u => u - u₀)
    (ht : 0 ≤ p₀.2) (hfix : IsFixedPt (hopfieldRSMap α β (b u₀) (H u₀)) p₀) (hα : 0 ≤ α)
    (hQ : 0 < ∫ z, Real.tanh (p₀.2 * z + (β * p₀.1 + H u₀)) ^ 2 ∂gaussianReal 0 1)
    (hD : 0 < 1 - b u₀ *
      (1 - ∫ z, Real.tanh (p₀.2 * z + (β * p₀.1 + H u₀)) ^ 2 ∂gaussianReal 0 1)) :
    (fun u => hopfieldRSMap α β (b u) (H u) p₀ - p₀) =O[l] fun u => u - u₀ := by
  have hlip (u : ℝ) := abs_integral_tanh_pow_mul_add_gaussianReal_sub_le (a := β * p₀.1 + H u₀)
    (a' := β * p₀.1 + H u) (t := p₀.2) (t' := p₀.2) (τ := p₀.2) ⟨ht, le_rfl⟩ ⟨ht, le_rfl⟩
  simp only [sub_self, abs_zero, mul_zero, add_zero, add_sub_add_left_eq_sub] at hlip
  have hcongr : (fun u => hopfieldRSMap α β (b u) (H u) p₀ - p₀) = fun u =>
      hopfieldRSMap α β (b u) (H u) p₀ - hopfieldRSMap α β (b u₀) (H u₀) p₀ := by rw [hfix.eq]
  rw [hcongr]
  simp only [hopfieldRSMap_def, Prod.mk_sub_mk]
  set Q := fun u => ∫ z, Real.tanh (p₀.2 * z + (β * p₀.1 + H u)) ^ 2 ∂gaussianReal 0 1 with hQdef
  have hQO : (fun u => Q u - Q u₀) =O[l] fun u => u - u₀ :=
    (IsBigO.of_bound 2 (Eventually.of_forall fun u => (hlip u).2)).trans hH
  have hpair : (fun u => (b u, Q u) - (b u₀, Q u₀)) =O[l] fun u => u - u₀ := hb.prod_left hQO
  have h1 : Tendsto (fun u => u - u₀) l (𝓝 0) := tendsto_sub_nhds_zero_iff.2 (tendsto_id'.2 hl)
  have hg : DifferentiableAt ℝ (fun p : ℝ × ℝ => p.1 * √(α * p.2) / (1 - p.1 * (1 - p.2)))
      (b u₀, Q u₀) := by
    simp only [Real.sqrt_mul hα]
    have hs : DifferentiableAt ℝ (fun p : ℝ × ℝ => √p.2) (b u₀, Q u₀) :=
      differentiableAt_snd.sqrt (f := fun p : ℝ × ℝ => p.2) hQ.ne'
    have h2 : DifferentiableAt ℝ (fun p : ℝ × ℝ => p.1 * (√α * √p.2)) (b u₀, Q u₀) :=
      differentiableAt_fst.fun_mul (hs.const_mul _)
    have h3 : DifferentiableAt ℝ (fun p : ℝ × ℝ => 1 - p.1 * (1 - p.2)) (b u₀, Q u₀) := by fun_prop
    simp only [div_eq_mul_inv]
    exact h2.fun_mul (h3.fun_inv hD.ne')
  refine IsBigO.prod_left
    ((IsBigO.of_bound 1 (Eventually.of_forall fun u => ?_)).trans hH)
    ((hg.isBigO_sub.comp_tendsto (tendsto_sub_nhds_zero_iff.1 (hpair.trans_tendsto h1))).trans
      hpair)
  rw [one_mul]
  exact (hlip u).1

/-- **The solution of the replica-symmetric equations is Lipschitz in a parameter at each point.**
Let the field `H u` and the coupling `b u` depend on a parameter `u ∈ T`, and suppose that for each
`u ∈ T` the map contracts on the rectangle at the root `m u` with the height `τ u`. If `m` and `τ`
are continuous at `u₀` within `T` and `H` and `b` vary by `O(u - u₀)`, then the solution
`(μ, b √r)` at the parameter `u` differs from the solution at `u₀` by `O(u - u₀)`. -/
theorem isBigO_solution_sub (hα : 0 ≤ α) (hβ : 1 < β) (hm : ∀ u ∈ T, 0 < m u)
    (hC : ∀ u ∈ T, IsHopfieldRSContraction α β (b u) (H u) (m u) (τ u))
    (hx : ∀ u ∈ T, IsHopfieldRSSolution α β (b u) (H u) (m u) (x u).1 (x u).2.1 (x u).2.2)
    (hu₀ : u₀ ∈ T) (hmt : ContinuousWithinAt m T u₀) (hτ : ContinuousWithinAt τ T u₀)
    (hH : (fun u => H u - H u₀) =O[𝓝[T] u₀] fun u => u - u₀)
    (hb : (fun u => b u - b u₀) =O[𝓝[T] u₀] fun u => u - u₀) :
    (fun u => ((x u).1, b u * √(x u).2.2) - ((x u₀).1, b u₀ * √(x u₀).2.2)) =O[𝓝[T] u₀]
      fun u => u - u₀ := by
  obtain ⟨hmem, hfix⟩ := (hC u₀ hu₀).isFixedPt_of_isHopfieldRSSolution (hx u₀ hu₀)
  set p₀ : ℝ × ℝ := ((x u₀).1, b u₀ * √(x u₀).2.2) with hp₀
  obtain ⟨i1, i2, i3⟩ := (hC u₀ hu₀).image_lt p₀ hmem
  rw [hfix.eq] at i1 i2 i3
  -- the solution at `u₀` lies in the rectangles of the nearby parameters
  have hmem' : ∀ᶠ u in 𝓝[T] u₀, p₀ ∈ Icc (m u - m u / 40, 0) (m u + m u / 40, τ u) := by
    have e1 : Tendsto (fun u => |p₀.1 - m u| - m u / 40) (𝓝[T] u₀)
        (𝓝 (|p₀.1 - m u₀| - m u₀ / 40)) :=
      (tendsto_const_nhds.sub hmt.tendsto).abs.sub (hmt.tendsto.div_const 40)
    filter_upwards [e1.eventually (gt_mem_nhds (sub_neg.2 i1)),
      hτ.tendsto.eventually (lt_mem_nhds i3)] with u h1 h2
    have h3 := abs_lt.1 (sub_neg.1 h1)
    exact ⟨⟨by linarith, i2⟩, by linarith, h2.le⟩
  have hmhalf : ∀ᶠ u in 𝓝[T] u₀, m u₀ / 2 < m u :=
    hmt.tendsto.eventually (lt_mem_nhds (half_lt_self (hm u₀ hu₀)))
  -- the maps at `u` and `u₀` differ by `O(u - u₀)` at the solution
  have hmap : (fun u => hopfieldRSMap α β (b u) (H u) p₀ - p₀) =O[𝓝[T] u₀] fun u => u - u₀ := by
    have hQ := (hC u₀ hu₀).abs_overlap_sub_le p₀ hmem
    refine isBigO_hopfieldRSMap_sub nhdsWithin_le_nhds hH hb hmem.1.2 hfix hα ?_
      ((hC u₀ hu₀).one_sub_mul_pos hQ)
    have h1 := hm u₀ hu₀
    have h2 : m u₀ ^ 2 / (2 * β ^ 2) < m u₀ ^ 2 := by
      refine div_lt_self (by positivity) ?_
      linarith [one_lt_pow₀ hβ two_ne_zero]
    linarith [(abs_le.1 hQ).1]
  refine IsBigO.trans (IsBigO.of_bound (16 / m u₀ ^ 2) ?_) hmap
  filter_upwards [hmem', hmhalf, self_mem_nhdsWithin] with u h1 h2 h3
  obtain ⟨j1, j2⟩ := (hC u h3).isFixedPt_of_isHopfieldRSSolution (hx u h3)
  have h4 := (hC u h3).dist_le_of_isFixedPt (hm u h3) h1 j1 j2
  rw [← dist_eq_norm, ← dist_eq_norm, dist_comm, dist_comm _ p₀]
  refine h4.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  have h5 := hm u₀ hu₀
  calc 4 / m u ^ 2 ≤ 4 / (m u₀ / 2) ^ 2 := by gcongr
    _ = 16 / m u₀ ^ 2 := by
        field_simp
        norm_num

/-- If the solution `(μ, b √r)` is Lipschitz in the parameter at `u₀`, so is the overlap `q`. -/
private theorem isBigO_solution_overlap_sub
    (hx : ∀ u ∈ T, IsHopfieldRSSolution α β (b u) (H u) (m u) (x u).1 (x u).2.1 (x u).2.2)
    (hb0 : ∀ u ∈ T, 0 ≤ b u) (hu₀ : u₀ ∈ T)
    (hH : (fun u => H u - H u₀) =O[𝓝[T] u₀] fun u => u - u₀)
    (hμ : (fun u => (x u).1 - (x u₀).1) =O[𝓝[T] u₀] fun u => u - u₀)
    (ht : (fun u => b u * √(x u).2.2 - b u₀ * √(x u₀).2.2) =O[𝓝[T] u₀] fun u => u - u₀) :
    (fun u => (x u).2.1 - (x u₀).2.1) =O[𝓝[T] u₀] fun u => u - u₀ := by
  have h0 : Tendsto (fun u => u - u₀) (𝓝[T] u₀) (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.2 (tendsto_id'.2 nhdsWithin_le_nhds)
  have hbd : ∀ᶠ u in 𝓝[T] u₀, b u * √(x u).2.2 < b u₀ * √(x u₀).2.2 + 1 :=
    (tendsto_sub_nhds_zero_iff.1 (ht.trans_tendsto h0)).eventually (gt_mem_nhds (lt_add_one _))
  have hsum := ((hμ.const_mul_left β).add hH).norm_left.const_mul_left 2 |>.add
    (ht.norm_left.const_mul_left (2 * (b u₀ * √(x u₀).2.2 + 1)))
  refine IsBigO.trans (IsBigO.of_bound 1 ?_) hsum
  filter_upwards [hbd, self_mem_nhdsWithin] with u h2 h3
  have h4 := (abs_integral_tanh_pow_mul_add_gaussianReal_sub_le (a := β * (x u₀).1 + H u₀)
    (a' := β * (x u).1 + H u) (t := b u₀ * √(x u₀).2.2) (t' := b u * √(x u).2.2)
    (τ := b u₀ * √(x u₀).2.2 + 1) ⟨mul_nonneg (hb0 u₀ hu₀) (Real.sqrt_nonneg _), by linarith⟩
    ⟨mul_nonneg (hb0 u h3) (Real.sqrt_nonneg _), h2.le⟩).2
  rw [(hx u h3).overlap_eq, (hx u₀ hu₀).overlap_eq, show β * (x u).1 + H u - (β * (x u₀).1 + H u₀) =
    β * ((x u).1 - (x u₀).1) + (H u - H u₀) by ring] at h4
  rw [one_mul, Real.norm_eq_abs]
  exact h4.trans (le_abs_self _)

/-- **The derivative of the replica-symmetric free energy along a curve of solutions.** Let the
field `H u` and the coupling `b u` depend on a parameter `u ∈ T` as in `isBigO_solution_sub`, and
let `H` and `b` have derivatives `H'` and `b'` at `u₀` within `T`. Along the solution `(μ, q, r)`,
the replica-symmetric free energy has the derivative `μ H' + (ρ / 2) b'` at `u₀` within `T`, where
`ρ = α (1 - b (1 - q)²) / (1 - b (1 - q))²`. In particular the derivative in the field is `μ`. -/
theorem hasDerivWithinAt_hopfieldRSFreeEnergy (hα : 0 ≤ α) (hβ : 1 < β) (hm : ∀ u ∈ T, 0 < m u)
    (hC : ∀ u ∈ T, IsHopfieldRSContraction α β (b u) (H u) (m u) (τ u))
    (hx : ∀ u ∈ T, IsHopfieldRSSolution α β (b u) (H u) (m u) (x u).1 (x u).2.1 (x u).2.2)
    (hu₀ : u₀ ∈ T) (hmt : ContinuousWithinAt m T u₀) (hτ : ContinuousWithinAt τ T u₀) {H' b' : ℝ}
    (hH : HasDerivWithinAt H H' T u₀) (hb : HasDerivWithinAt b b' T u₀) :
    HasDerivWithinAt
      (fun u => hopfieldRSFreeEnergy α β (b u) (H u) (x u).1 (x u).2.1 (x u).2.2)
      ((x u₀).1 * H' + α * (1 - b u₀ * (1 - (x u₀).2.1) ^ 2) /
        (2 * (1 - b u₀ * (1 - (x u₀).2.1)) ^ 2) * b') T u₀ := by
  have hH' := hH.hasFDerivWithinAt.isBigO_sub
  have hb' := hb.hasFDerivWithinAt.isBigO_sub
  have hO := isBigO_solution_sub hα hβ hm hC hx hu₀ hmt hτ hH' hb'
  have hμ : (fun u => (x u).1 - (x u₀).1) =O[𝓝[T] u₀] fun u => u - u₀ :=
    (isBigO_fst_prod' (f' := fun u =>
      ((x u).1, b u * √(x u).2.2) - ((x u₀).1, b u₀ * √(x u₀).2.2))).trans hO
  have ht : (fun u => b u * √(x u).2.2 - b u₀ * √(x u₀).2.2) =O[𝓝[T] u₀] fun u => u - u₀ :=
    (isBigO_snd_prod' (f' := fun u =>
      ((x u).1, b u * √(x u).2.2) - ((x u₀).1, b u₀ * √(x u₀).2.2))).trans hO
  have hq := isBigO_solution_overlap_sub hx (fun u hu => (hC u hu).coupling_mem.1) hu₀
    hH' hμ ht
  have hx₀ := hx u₀ hu₀
  have hF := hasFDerivAt_hopfieldRSFreeEnergy (α := α) (t := b u₀ * √(x u₀).2.2)
    ((hC u₀ hu₀).one_sub_mul_pos hx₀.abs_overlap_sub_le)
    hx₀.magnetization_eq hx₀.overlap_eq (by
      rw [mul_pow, Real.sq_sqrt (hx₀.variance_nonneg hα)]
      conv_lhs => rw [hx₀.variance_eq]
      ring)
  have hval : ∀ u ∈ T, hopfieldRSFreeEnergy α β (b u) (H u) (x u).1 (x u).2.1 (x u).2.2 =
      (fun x : (ℝ × ℝ) × ℝ × ℝ × ℝ => Real.log 2 - β * x.2.1 ^ 2 / 2 +
        α / 2 * (x.1.2 * x.2.2.2 / (1 - x.1.2 * (1 - x.2.2.2)) -
          Real.log (1 - x.1.2 * (1 - x.2.2.2))) -
        x.2.2.1 ^ 2 / 2 * (1 - x.2.2.2) +
        ∫ z, Real.log (Real.cosh (x.2.2.1 * z + (β * x.2.1 + x.1.1))) ∂gaussianReal 0 1)
        ((H u, b u), (x u).1, b u * √(x u).2.2, (x u).2.1) := fun u hu => by
    simp only [hopfieldRSFreeEnergy_def, mul_pow, Real.sq_sqrt ((hx u hu).variance_nonneg hα)]
  have key := (hH.prodMk hb).comp_prodMk_of_stationary
    (y := fun u => ((x u).1, b u * √(x u).2.2, (x u).2.1)) hF (fun v => by simp)
    (hμ.prod_left (ht.prod_left hq))
  exact (key.congr_deriv (by simp)).congr hval (hval u₀ hu₀)

/-- A solution with `β √r ≤ β` at a large field: `μ` and `q` are close to `1` and
`𝔼 log cosh Y` is close to `β μ + h - log 2`, with explicit errors. -/
private theorem large_field_bounds {α β h m μ q r : ℝ} (hβ : 0 ≤ β)
    (hS : IsHopfieldRSSolution α β β h m μ q r) (hr : β * √r ≤ β) :
    1 - 2 * Real.exp (2 * β ^ 2 + 2 * β - 2 * h) ≤ μ ∧ μ ≤ 1 ∧
      1 - 4 * Real.exp (2 * β ^ 2 + 2 * β - 2 * h) ≤ q ∧ q ≤ 1 ∧
      |∫ z, Real.log (Real.cosh (β * √r * z + (β * μ + h))) ∂gaussianReal 0 1 -
        (β * μ + h - Real.log 2)| ≤ Real.exp (2 * β ^ 2 + 2 * β - 2 * h) := by
  obtain ⟨h1, h2, h3⟩ := integral_tanh_logCosh_large_mean (β * √r) (β * μ + h)
  rw [hS.magnetization_eq] at h1
  rw [hS.overlap_eq] at h2
  have hμ : |μ| ≤ 1 := by
    rw [← hS.magnetization_eq]
    have := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1) (C := 1)
      (f := fun z => Real.tanh (β * √r * z + (β * μ + h)))
      (ae_of_all _ fun z => (Real.abs_tanh_lt_one _).le)
    simpa using this
  have hexp : Real.exp (2 * (β * √r) ^ 2 - 2 * (β * μ + h)) ≤
      Real.exp (2 * β ^ 2 + 2 * β - 2 * h) := by
    refine Real.exp_le_exp.2 ?_
    have h4 : (β * √r) ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ (by positivity) hr 2
    linarith [mul_le_mul_of_nonneg_left (abs_le.1 hμ).1 hβ]
  exact ⟨by linarith, (abs_le.1 hμ).2, by linarith, hS.overlap_mem_Icc.2,
    abs_le.2 ⟨by linarith [h3.1, Real.exp_pos (2 * β ^ 2 + 2 * β - 2 * h)], by linarith [h3.2]⟩⟩

/-- **The replica-symmetric free energy at a large field**: along any family of solutions with
`β √r ≤ β`, `F(α, β, h, r, μ, q) - h → β (1 + α) / 2` as `h → ∞`. -/
theorem tendsto_hopfieldRSFreeEnergy_sub_atTop (hβ : 0 ≤ β) {c : ℝ}
    (hx : ∀ h, c ≤ h → IsHopfieldRSSolution α β β h (m h) (x h).1 (x h).2.1 (x h).2.2)
    (hr : ∀ h, c ≤ h → 0 ≤ (x h).2.2 ∧ β * √(x h).2.2 ≤ β) :
    Tendsto (fun h => hopfieldRSFreeEnergy α β β h (x h).1 (x h).2.1 (x h).2.2 - h) atTop
      (𝓝 (β * (1 + α) / 2)) := by
  -- the error of the Gaussian averages tends to zero
  have hδ : Tendsto (fun h : ℝ => Real.exp (2 * β ^ 2 + 2 * β - 2 * h)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ _
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop two_pos)))
  have hbounds (h : ℝ) (hh : c ≤ h) := large_field_bounds hβ (hx h hh) (hr h hh).2
  have hev := eventually_ge_atTop c
  have hμ : Tendsto (fun h => (x h).1) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using (hδ.const_mul 2).const_sub 1)
      tendsto_const_nhds (hev.mono fun h hh => (hbounds h hh).1)
      (hev.mono fun h hh => (hbounds h hh).2.1)
  have hq : Tendsto (fun h => (x h).2.1) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using (hδ.const_mul 4).const_sub 1)
      tendsto_const_nhds (hev.mono fun h hh => (hbounds h hh).2.2.1)
      (hev.mono fun h hh => (hbounds h hh).2.2.2.1)
  have hlog := squeeze_zero_norm' (hev.mono fun h hh =>
    (Real.norm_eq_abs _).trans_le (hbounds h hh).2.2.2.2) hδ
  have hrterm : Tendsto (fun h => β ^ 2 * (x h).2.2 / 2 * (1 - (x h).2.1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun h => β ^ 2 / 2 * (1 - (x h).2.1)) atTop (𝓝 0) := by
      simpa using (hq.const_sub 1).const_mul (β ^ 2 / 2)
    refine squeeze_zero' (hev.mono fun h hh => ?_) (hev.mono fun h hh => ?_) h1
    · have := (hr h hh).1
      have := (hbounds h hh).2.2.2.1
      exact mul_nonneg (by positivity) (by linarith)
    · have h2 : β ^ 2 * (x h).2.2 ≤ β ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) (hr h hh).2 2
        rwa [mul_pow, Real.sq_sqrt (hr h hh).1] at this
      have := (hbounds h hh).2.2.2.1
      gcongr
  have hD : Tendsto (fun h => 1 - β * (1 - (x h).2.1)) atTop (𝓝 1) := by
    simpa using ((hq.const_sub 1).const_mul β).const_sub 1
  have hent : Tendsto (fun h => α / 2 * (β * (x h).2.1 / (1 - β * (1 - (x h).2.1)) -
      Real.log (1 - β * (1 - (x h).2.1)))) atTop (𝓝 (α / 2 * β)) := by
    simpa using (((hq.const_mul β).div hD one_ne_zero).sub (hD.log one_ne_zero)).const_mul (α / 2)
  have hall := ((((hμ.const_mul β).sub (((hμ.pow 2).const_mul β).div_const 2)).add hent).sub
    hrterm).add hlog
  refine (hall.congr fun h => ?_).trans (le_of_eq (congrArg 𝓝 (by ring)))
  rw [hopfieldRSFreeEnergy_def]
  ring

end SpinGlasses

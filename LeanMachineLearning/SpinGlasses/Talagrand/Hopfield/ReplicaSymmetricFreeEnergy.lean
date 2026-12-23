/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.StationaryEnvelope
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhRootField
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AffineAverageFDeriv
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianHyperbolicRatio
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianTanhLargeMean
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.ReplicaSymmetricSolution

/-!
# The replica-symmetric free energy of the Hopfield model as a function of the field

The replica-symmetric free energy of the Hopfield model, found by Amit, Gutfreund and Sompolinsky,
is the function `F(α, β, h, r, μ, q)` of (10.174) in Talagrand's Volume II. The replica-symmetric
equations say that `F` is stationary in `(μ, q, r)` (Lemma 10.8.3). So the derivative in `h` of its
value along the solution is `𝔼 tanh Y = μ`, by the envelope theorem. The envelope theorem needs only
that the solution is Lipschitz in `h` at the point, which follows from the contraction.

## Main results

* `SpinGlasses.hopfieldRSFreeEnergy`: the function (10.174).
* `SpinGlasses.isBigO_solution_sub_of_field`: the solution is Lipschitz in the field at each point.
* `SpinGlasses.hasDerivAt_hopfieldRSFreeEnergy`: the derivative in the field is `μ`.

## References

* D. J. Amit, H. Gutfreund and H. Sompolinsky, *Statistical mechanics of neural networks near
  saturation*, Annals of Physics 173 (1987).
* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Section 10.8.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Function Asymptotics
open scoped Topology

namespace SpinGlasses

/-- **The replica-symmetric free energy of the Hopfield model**, (10.174) of Talagrand's Volume II,
as a function of the load `α`, the inverse temperature `β`, the field `h` and the order parameters
`μ`, `q`, `r`. -/
noncomputable def hopfieldRSFreeEnergy (α β h μ q r : ℝ) : ℝ :=
  Real.log 2 - β * μ ^ 2 / 2 +
    α / 2 * (β * q / (1 - β * (1 - q)) - Real.log (1 - β * (1 - q))) -
    β ^ 2 * r / 2 * (1 - q) +
    ∫ z, Real.log (Real.cosh (β * √r * z + (β * μ + h))) ∂gaussianReal 0 1

/-- The defining formula of `hopfieldRSFreeEnergy`. -/
theorem hopfieldRSFreeEnergy_def (α β h μ q r : ℝ) :
    hopfieldRSFreeEnergy α β h μ q r =
      Real.log 2 - β * μ ^ 2 / 2 +
        α / 2 * (β * q / (1 - β * (1 - q)) - Real.log (1 - β * (1 - q))) -
        β ^ 2 * r / 2 * (1 - q) +
        ∫ z, Real.log (Real.cosh (β * √r * z + (β * μ + h))) ∂gaussianReal 0 1 := (rfl)

/-- The derivative in `q` of the entropic term of the free energy. -/
private theorem hasDerivAt_entropic_term {α β q : ℝ} (hD : 0 < 1 - β * (1 - q)) :
    HasDerivAt (fun q => α / 2 * (β * q / (1 - β * (1 - q)) - Real.log (1 - β * (1 - q))))
      (-(α * β ^ 2 * q / (2 * (1 - β * (1 - q)) ^ 2))) q := by
  have h1 : HasDerivAt (fun q => 1 - β * (1 - q)) β q := by
    simpa using (((hasDerivAt_id q).const_sub 1).const_mul β).const_sub 1
  have h2 : HasDerivAt (fun q => β * q) β q := by simpa using (hasDerivAt_id q).const_mul β
  refine (((h2.div h1 hD.ne').sub (h1.log hD.ne')).const_mul (α / 2)).congr_deriv ?_
  field_simp
  ring

/-- **The free energy is stationary at a solution** (Lemma 10.8.3 of Volume II), in the coordinates
`(μ, t, q)` with `t = β √r`: its Fréchet derivative at `(h, μ, t, q)` is `μ dh`. In particular it
vanishes in the directions of the order parameters. -/
theorem hasFDerivAt_hopfieldRSFreeEnergy {α β h μ t q : ℝ} (hD : 0 < 1 - β * (1 - q))
    (hμ : ∫ z, Real.tanh (t * z + (β * μ + h)) ∂gaussianReal 0 1 = μ)
    (hq : ∫ z, Real.tanh (t * z + (β * μ + h)) ^ 2 ∂gaussianReal 0 1 = q)
    (ht : t ^ 2 = α * β ^ 2 * q / (1 - β * (1 - q)) ^ 2) :
    HasFDerivAt (fun x : ℝ × ℝ × ℝ × ℝ =>
        Real.log 2 - β * x.2.1 ^ 2 / 2 +
          α / 2 * (β * x.2.2.2 / (1 - β * (1 - x.2.2.2)) - Real.log (1 - β * (1 - x.2.2.2))) -
          x.2.2.1 ^ 2 / 2 * (1 - x.2.2.2) +
          ∫ z, Real.log (Real.cosh (x.2.2.1 * z + (β * x.2.1 + x.1))) ∂gaussianReal 0 1)
        (μ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)) (h, μ, t, q) := by
  have e₀ : HasFDerivAt (fun x : ℝ × ℝ × ℝ × ℝ => x.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ))
      (h, μ, t, q) := hasFDerivAt_fst
  have e' : HasFDerivAt (fun x : ℝ × ℝ × ℝ × ℝ => x.2) (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))
      (h, μ, t, q) := hasFDerivAt_snd
  have e₁ := e'.fst
  have e₂ := e'.snd.fst
  have e₃ := e'.snd.snd
  have hA := hasFDerivAt_integral_comp_mul_add_gaussianReal (f' := Real.tanh) (C := 1)
    Real.hasDerivAt_log_cosh Real.continuous_tanh (fun x => (Real.abs_tanh_lt_one x).le)
    (β * μ + h, t)
  have hstein : ∫ z, z * Real.tanh (t * z + (β * μ + h)) ∂gaussianReal 0 1 = t * (1 - q) := by
    rw [integral_id_mul_tanh_affine_gaussianReal, integral_one_sub_tanh_sq_mul_add_gaussianReal, hq]
  simp only [hμ, hstein] at hA
  have hA' := hA.comp (h, μ, t, q) (((e₁.const_mul β).add e₀).prodMk e₂)
  have hk := (hasDerivAt_entropic_term (α := α) hD).comp_hasFDerivAt (h, μ, t, q) e₃
  have h3 : α * β ^ 2 * q / (2 * (1 - β * (1 - q)) ^ 2) = t ^ 2 / 2 := by
    rw [ht]
    field_simp
  rw [h3] at hk
  have h1 := ((((e₁.pow 2).const_mul β).mul_const 2⁻¹).const_sub (Real.log 2)).add hk
  have h2 := (h1.sub (((e₂.pow 2).mul_const 2⁻¹).mul (e₃.const_sub 1))).add hA'
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp
  ring

/-- At a fixed point `p₀` of the map at the field `h₀`, the maps at the fields `h` differ by
`O(h - h₀)`. -/
private theorem isBigO_hopfieldRSMap_sub {α β h₀ : ℝ} {l : Filter ℝ} (hl : l ≤ 𝓝 h₀) {p₀ : ℝ × ℝ}
    (ht : 0 ≤ p₀.2) (hfix : IsFixedPt (hopfieldRSMap α β h₀) p₀) (hα : 0 ≤ α)
    (hQ : 0 < ∫ z, Real.tanh (p₀.2 * z + (β * p₀.1 + h₀)) ^ 2 ∂gaussianReal 0 1)
    (hD : 0 < 1 - β * (1 - ∫ z, Real.tanh (p₀.2 * z + (β * p₀.1 + h₀)) ^ 2 ∂gaussianReal 0 1)) :
    (fun h => hopfieldRSMap α β h p₀ - p₀) =O[l] fun h => h - h₀ := by
  have hlip (h : ℝ) := abs_integral_tanh_pow_mul_add_gaussianReal_sub_le (a := β * p₀.1 + h₀)
    (a' := β * p₀.1 + h) (t := p₀.2) (t' := p₀.2) (τ := p₀.2) ⟨ht, le_rfl⟩ ⟨ht, le_rfl⟩
  simp only [sub_self, abs_zero, mul_zero, add_zero, add_sub_add_left_eq_sub] at hlip
  have hcongr : (fun h => hopfieldRSMap α β h p₀ - p₀) =
      fun h => hopfieldRSMap α β h p₀ - hopfieldRSMap α β h₀ p₀ := by rw [hfix.eq]
  rw [hcongr]
  simp only [hopfieldRSMap_def, Prod.mk_sub_mk]
  set Q := fun h => ∫ z, Real.tanh (p₀.2 * z + (β * p₀.1 + h)) ^ 2 ∂gaussianReal 0 1 with hQdef
  have hQO : (fun h => Q h - Q h₀) =O[l] fun h => h - h₀ :=
    IsBigO.of_bound 2 (Eventually.of_forall fun h => (hlip h).2)
  have hQt : Tendsto Q l (𝓝 (Q h₀)) := by
    have h1 : Tendsto (fun h => h - h₀) l (𝓝 0) :=
      tendsto_sub_nhds_zero_iff.2 (tendsto_id'.2 hl)
    exact tendsto_sub_nhds_zero_iff.1 (hQO.trans_tendsto h1)
  have hg : DifferentiableAt ℝ (fun Q => β * √(α * Q) / (1 - β * (1 - Q))) (Q h₀) := by
    simp only [Real.sqrt_mul hα]
    have h1 := (Real.hasDerivAt_sqrt hQ.ne').differentiableAt
    refine DifferentiableAt.div ((h1.const_mul _).const_mul _) (by fun_prop) hD.ne'
  refine IsBigO.prod_left (IsBigO.of_bound 1 (Eventually.of_forall fun h => ?_))
    ((hg.isBigO_sub.comp_tendsto hQt).trans hQO)
  rw [one_mul]
  exact (hlip h).1

variable {α β : ℝ} {τ m : ℝ → ℝ} {S : Set ℝ} {x : ℝ → ℝ × ℝ × ℝ} {h₀ : ℝ}

/-- **The solution of the replica-symmetric equations is Lipschitz in the field at each point.** Let
`S` be a set of fields `h ≥ 0` for which the map contracts on the rectangle at the root `m h`, with
a height which is a continuous function of the root. Then the solution `(μ, β √r, q)` at the field
`h` differs from the solution at `h₀ ∈ S` by `O(h - h₀)` when `h → h₀` in `S`. -/
theorem isBigO_solution_sub_of_field (hα : 0 ≤ α) (hβ : 1 < β) (hτ : Continuous τ)
    (hS : S ⊆ Ici 0) (hm : ∀ h ∈ S, 0 < m h) (hroot : ∀ h ∈ S, Real.tanh (β * m h + h) = m h)
    (hC : ∀ h ∈ S, IsHopfieldRSContraction α β h (m h) (τ (m h)))
    (hx : ∀ h ∈ S, IsHopfieldRSSolution α β h (m h) (x h).1 (x h).2.1 (x h).2.2) (hh₀ : h₀ ∈ S) :
    (fun h => ((x h).1, β * √(x h).2.2) - ((x h₀).1, β * √(x h₀).2.2)) =O[𝓝[S] h₀]
      fun h => h - h₀ := by
  have hβ0 : 0 < β := by linarith
  obtain ⟨hmem, hfix⟩ := (hC h₀ hh₀).isFixedPt_of_isHopfieldRSSolution hβ0.le (hx h₀ hh₀)
  set p₀ : ℝ × ℝ := ((x h₀).1, β * √(x h₀).2.2) with hp₀
  obtain ⟨i1, i2, i3⟩ := (hC h₀ hh₀).image_lt p₀ hmem
  rw [hfix.eq] at i1 i2 i3
  have hmt := Real.tendsto_root_field hS hh₀ hm hroot
  -- the solution at `h₀` lies in the rectangles of the nearby fields
  have hmem' : ∀ᶠ h in 𝓝[S] h₀, p₀ ∈ Icc (m h - m h / 40, 0) (m h + m h / 40, τ (m h)) := by
    have e1 : Tendsto (fun h => |p₀.1 - m h| - m h / 40) (𝓝[S] h₀)
        (𝓝 (|p₀.1 - m h₀| - m h₀ / 40)) :=
      (tendsto_const_nhds.sub hmt).abs.sub (hmt.div_const 40)
    have e2 := (hτ.tendsto (m h₀)).comp hmt
    filter_upwards [e1.eventually (gt_mem_nhds (sub_neg.2 i1)), e2.eventually (lt_mem_nhds i3)]
      with h h1 h2
    have h3 := abs_lt.1 (sub_neg.1 h1)
    exact ⟨⟨by linarith, i2⟩, by linarith, h2.le⟩
  have hmhalf : ∀ᶠ h in 𝓝[S] h₀, m h₀ / 2 < m h :=
    hmt.eventually (lt_mem_nhds (half_lt_self (hm h₀ hh₀)))
  -- the maps at `h` and `h₀` differ by `O(h - h₀)` at the solution
  have hmap : (fun h => hopfieldRSMap α β h p₀ - p₀) =O[𝓝[S] h₀] fun h => h - h₀ := by
    have hQ := (hC h₀ hh₀).abs_overlap_sub_le p₀ hmem
    refine isBigO_hopfieldRSMap_sub nhdsWithin_le_nhds hmem.1.2 hfix hα ?_
      ((hC h₀ hh₀).sqrt_div_lt _ hQ).1
    have h1 := hm h₀ hh₀
    have h2 : m h₀ ^ 2 / (2 * β ^ 2) < m h₀ ^ 2 := by
      refine div_lt_self (by positivity) ?_
      linarith [one_lt_pow₀ hβ two_ne_zero]
    linarith [(abs_le.1 hQ).1]
  refine IsBigO.trans (IsBigO.of_bound (16 / m h₀ ^ 2) ?_) hmap
  filter_upwards [hmem', hmhalf, self_mem_nhdsWithin] with h h1 h2 h3
  obtain ⟨j1, j2⟩ := (hC h h3).isFixedPt_of_isHopfieldRSSolution hβ0.le (hx h h3)
  have h4 := (hC h h3).dist_le_of_isFixedPt (hm h h3) h1 j1 j2
  rw [← dist_eq_norm, ← dist_eq_norm, dist_comm, dist_comm _ p₀]
  refine h4.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  have h5 := hm h₀ hh₀
  calc 4 / m h ^ 2 ≤ 4 / (m h₀ / 2) ^ 2 := by gcongr
    _ = 16 / m h₀ ^ 2 := by
        field_simp
        norm_num

/-- The solution is Lipschitz in the field at each point, with the overlap `q` included. -/
private theorem isBigO_solution_triple_sub_of_field (hα : 0 ≤ α) (hβ : 1 < β) (hτ : Continuous τ)
    (hS : S ⊆ Ici 0) (hm : ∀ h ∈ S, 0 < m h) (hroot : ∀ h ∈ S, Real.tanh (β * m h + h) = m h)
    (hC : ∀ h ∈ S, IsHopfieldRSContraction α β h (m h) (τ (m h)))
    (hx : ∀ h ∈ S, IsHopfieldRSSolution α β h (m h) (x h).1 (x h).2.1 (x h).2.2) (hh₀ : h₀ ∈ S) :
    (fun h => ((x h).1, β * √(x h).2.2, (x h).2.1) -
      ((x h₀).1, β * √(x h₀).2.2, (x h₀).2.1)) =O[𝓝[S] h₀] fun h => h - h₀ := by
  have hβ0 : 0 < β := by linarith
  have h1 := isBigO_solution_sub_of_field hα hβ hτ hS hm hroot hC hx hh₀
  have hμ : (fun h => (x h).1 - (x h₀).1) =O[𝓝[S] h₀] fun h => h - h₀ :=
    (isBigO_fst_prod'
      (f' := fun h => ((x h).1, β * √(x h).2.2) - ((x h₀).1, β * √(x h₀).2.2))).trans
      h1
  have ht : (fun h => β * √(x h).2.2 - β * √(x h₀).2.2) =O[𝓝[S] h₀] fun h => h - h₀ :=
    (isBigO_snd_prod'
      (f' := fun h => ((x h).1, β * √(x h).2.2) - ((x h₀).1, β * √(x h₀).2.2))).trans
      h1
  refine hμ.prod_left (ht.prod_left ?_)
  have h0 : Tendsto (fun h => h - h₀) (𝓝[S] h₀) (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.2 (tendsto_id'.2 nhdsWithin_le_nhds)
  have hbd : ∀ᶠ h in 𝓝[S] h₀, β * √(x h).2.2 < β * √(x h₀).2.2 + 1 :=
    (tendsto_sub_nhds_zero_iff.1 (ht.trans_tendsto h0)).eventually (gt_mem_nhds (lt_add_one _))
  have hsum := ((hμ.const_mul_left β).add (isBigO_refl _ _)).norm_left.const_mul_left 2 |>.add
    (ht.norm_left.const_mul_left (2 * (β * √(x h₀).2.2 + 1)))
  refine IsBigO.trans (IsBigO.of_bound 1 ?_) hsum
  filter_upwards [hbd, self_mem_nhdsWithin] with h h2 h3
  have h4 := (abs_integral_tanh_pow_mul_add_gaussianReal_sub_le (a := β * (x h₀).1 + h₀)
    (a' := β * (x h).1 + h) (t := β * √(x h₀).2.2) (t' := β * √(x h).2.2)
    (τ := β * √(x h₀).2.2 + 1) ⟨by positivity, by linarith⟩ ⟨by positivity, h2.le⟩).2
  rw [(hx h h3).overlap_eq, (hx h₀ hh₀).overlap_eq,
    show β * (x h).1 + h - (β * (x h₀).1 + h₀) = β * ((x h).1 - (x h₀).1) + (h - h₀) by ring] at h4
  rw [one_mul, Real.norm_eq_abs]
  exact h4.trans (le_abs_self _)

/-- **The derivative of the replica-symmetric free energy in the field is the magnetization.** Let
`S` be a set of fields `h ≥ 0` as in `isBigO_solution_sub_of_field`. Along the solution
`(μ, q, r)`, the replica-symmetric free energy is continuous on `S` and has the derivative `μ` at
each interior point. -/
theorem hasDerivAt_hopfieldRSFreeEnergy (hα : 0 ≤ α) (hβ : 1 < β) (hτ : Continuous τ)
    (hS : S ⊆ Ici 0) (hm : ∀ h ∈ S, 0 < m h) (hroot : ∀ h ∈ S, Real.tanh (β * m h + h) = m h)
    (hC : ∀ h ∈ S, IsHopfieldRSContraction α β h (m h) (τ (m h)))
    (hx : ∀ h ∈ S, IsHopfieldRSSolution α β h (m h) (x h).1 (x h).2.1 (x h).2.2) (hh₀ : h₀ ∈ S) :
    ContinuousWithinAt (fun h => hopfieldRSFreeEnergy α β h (x h).1 (x h).2.1 (x h).2.2) S h₀ ∧
      (S ∈ 𝓝 h₀ → HasDerivAt
        (fun h => hopfieldRSFreeEnergy α β h (x h).1 (x h).2.1 (x h).2.2) (x h₀).1 h₀) := by
  have hO := isBigO_solution_triple_sub_of_field hα hβ hτ hS hm hroot hC hx hh₀
  have hx₀ := hx h₀ hh₀
  have hD := ((hC h₀ hh₀).sqrt_div_lt _ hx₀.abs_overlap_sub_le).1
  have hF := hasFDerivAt_hopfieldRSFreeEnergy (α := α) (t := β * √(x h₀).2.2) hD
    hx₀.magnetization_eq hx₀.overlap_eq (by
      rw [mul_pow, Real.sq_sqrt (hx₀.variance_nonneg hα)]
      conv_lhs => rw [hx₀.variance_eq]
      ring)
  have hval : ∀ h ∈ S, hopfieldRSFreeEnergy α β h (x h).1 (x h).2.1 (x h).2.2 =
      (fun x : ℝ × ℝ × ℝ × ℝ => Real.log 2 - β * x.2.1 ^ 2 / 2 +
        α / 2 * (β * x.2.2.2 / (1 - β * (1 - x.2.2.2)) - Real.log (1 - β * (1 - x.2.2.2))) -
        x.2.2.1 ^ 2 / 2 * (1 - x.2.2.2) +
        ∫ z, Real.log (Real.cosh (x.2.2.1 * z + (β * x.2.1 + x.1))) ∂gaussianReal 0 1)
        (h, (x h).1, β * √(x h).2.2, (x h).2.1) := fun h hh => by
    simp only [hopfieldRSFreeEnergy_def, mul_pow, Real.sq_sqrt ((hx h hh).variance_nonneg hα)]
  refine ⟨?_, fun hnhds => ?_⟩
  · have h0 : Tendsto (fun h => h - h₀) (𝓝[S] h₀) (𝓝 0) :=
      tendsto_sub_nhds_zero_iff.2 (tendsto_id'.2 nhdsWithin_le_nhds)
    have h1 := tendsto_sub_nhds_zero_iff.1 (hO.trans_tendsto h0)
    have h2 := hF.continuousAt.tendsto.comp
      ((tendsto_id'.2 nhdsWithin_le_nhds : Tendsto id (𝓝[S] h₀) (𝓝 h₀)).prodMk_nhds h1)
    rw [ContinuousWithinAt, hval h₀ hh₀]
    exact h2.congr' (by filter_upwards [self_mem_nhdsWithin] with h hh using (hval h hh).symm)
  · rw [nhdsWithin_eq_nhds.2 hnhds] at hO
    have h1 := hasDerivAt_comp_prodMk_of_stationary hF (fun v => by simp) hO
    refine (h1.congr_deriv (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with h hh using hval h hh

/-- A solution with `β √r ≤ β` at a large field: `μ` and `q` are close to `1` and
`𝔼 log cosh Y` is close to `β μ + h - log 2`, with explicit errors. -/
private theorem large_field_bounds {α β h m μ q r : ℝ} (hβ : 0 ≤ β)
    (hS : IsHopfieldRSSolution α β h m μ q r) (hr : β * √r ≤ β) :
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
    (hx : ∀ h, c ≤ h → IsHopfieldRSSolution α β h (m h) (x h).1 (x h).2.1 (x h).2.2)
    (hr : ∀ h, c ≤ h → 0 ≤ (x h).2.2 ∧ β * √(x h).2.2 ≤ β) :
    Tendsto (fun h => hopfieldRSFreeEnergy α β h (x h).1 (x h).2.1 (x h).2.2 - h) atTop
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

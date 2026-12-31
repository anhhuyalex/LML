/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.ContDiffAtDeriv
import LeanMachineLearning.ForMathlib.Topology.UniformBoundOnCompact
import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.BoundaryApproximation
import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.OverlapSecondMomentBound
import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.UniformReplicaSymmetry
public import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKFixedPointRS
import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKFreeEnergyCurve
import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKFreeEnergyParameters
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapConcentration.SKAizenmanLebowitzRuelle
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiNeg
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FinPairs
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKGuerraBound
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPointResidual
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The replica symmetric formula with the error `O(1 / N)`

Let `F_N(β, h)` be the free energy per spin of the SK model, let `h ≠ 0`, and let
`q = 𝔼 tanh² (β √q Z + h)`. If the strict de Almeida–Thouless condition holds, then
`0 ≤ RS(β, h, q) - F_N(β, h) ≤ C / N`, with one constant on every compact set of such `(β, h, q)`.

The proof uses the coordinates `(w, h)` with `w = β √q`. For `h ≠ 0` every point `(w, h)` belongs to
exactly one solution of the fixed point equation, `q = 𝔼 tanh² (w Z + h)` and `β = w / √q`. The
derivative of `RS - F_N` along a curve of solutions is a combination of the errors of two means, of
`R₁₂²` and of one spin. They are of the order `1 / N`. So the error of the formula changes by
`O(1 / N)` along a curve in the region. Every point of the region is connected to a point with
`w = 0` by two segments: `h` increases, and then `w` decreases to `0`. At `w = 0` the spins are
independent and the formula is exact. The sign of `RS - F_N` is Guerra's bound.

## Main results

* `SpinGlasses.exists_eventually_rsFunctional_sub_sk_free_energy_mem_Icc_of_almeidaThouless_lt_one`:
  the bound near a point.
* `SpinGlasses.exists_forall_mem_rsFunctional_sub_sk_free_energy_mem_Icc_of_isCompact`: the bound on
  a compact set.

## References

* S. Kusuoka and S. Nakajima, arXiv:2608.23413, Theorem 1.1, Eq. (1.11). They prove the estimate on
  the whole interpolation path between the SK model and independent spins, for `h > 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **The error of the replica symmetric formula along a curve: the derivative.** Let `β`, `h` and
`q` be `C¹` at `r`, and let `q r > 0` solve the fixed point equation. If the mean of `R₁₂²` and the
mean of a spin differ by at most `c` from their replica symmetric values `q²` and
`𝔼 tanh (β √q Z + h)`, then the derivative at `r` of the difference `RS - F_{N+1}` is at most
`(|β' β / 2| + |h'|) c`. -/
theorem abs_deriv_rsFunctional_sub_sk_free_energy_le (N : ℕ) {β h q : ℝ → ℝ} {r c : ℝ}
    (hβ : ContDiffAt ℝ 1 β r) (hh : ContDiffAt ℝ 1 h r) (hq : ContDiffAt ℝ 1 q r) (hpos : 0 < q r)
    (hfix : ∫ z, Real.tanh (β r * √(q r) * z + h r) ^ 2 ∂gaussianReal 0 1 = q r)
    {ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ} (hν₂ : skReplicaAverage% N (β r) (h r) ν₂ 2)
    {ν₁ : ((Fin 1 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ} (hν₁ : skReplicaAverage% N (β r) (h r) ν₁ 1)
    (h2 : |ν₂ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
      fun i : Fin (N + 1) => (σ 1 i : ℝ))) ^ 2) - q r ^ 2| ≤ c)
    (h1 : |ν₁ (fun σ => ((σ 0 (Fin.last N) : ℤˣ) : ℝ)) -
      ∫ z, Real.tanh (β r * √(q r) * z + h r) ∂gaussianReal 0 1| ≤ c)
    {Δ : ℝ → ℝ} (hΔ : ∀ s, Δ s = rsFunctional (β s) (h s) (q s) -
      ((N + 1 : ℕ) : ℝ)⁻¹ * ∫ g : FinPairs (N + 1) → ℝ,
        Real.log (∑ σ : Fin (N + 1) → ℤˣ, Real.exp ((√((N + 1 : ℕ) : ℝ))⁻¹ * β s *
          (∑ p : FinPairs (N + 1), g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
            h s * ∑ i, ((σ i : ℤ) : ℝ)))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) :
    DifferentiableAt ℝ Δ r ∧ |deriv Δ r| ≤ (|deriv β r * (β r / 2)| + |deriv h r|) * c := by
  obtain ⟨dβ, dβ'⟩ := hβ.eventually_hasDerivAt_and_continuousAt_deriv
  obtain ⟨dh, dh'⟩ := hh.eventually_hasDerivAt_and_continuousAt_deriv
  obtain ⟨dq, dq'⟩ := hq.eventually_hasDerivAt_and_continuousAt_deriv
  have key := (hasDerivAt_rsFunctional_curve_of_fixedPoint dβ dβ' dh dh' dq dq' hpos hfix).sub
    (hasDerivAt_sk_free_energy_path_replica_avg N dβ dβ' dh dh' ν₂ hν₂ ν₁ hν₁)
  replace key := key.congr_of_eventuallyEq (f₁ := Δ) (.of_forall hΔ)
  refine ⟨key.differentiableAt, ?_⟩
  rw [key.deriv]
  set R := ν₂ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
    fun i : Fin (N + 1) => (σ 1 i : ℝ))) ^ 2)
  set m := ν₁ (fun σ => ((σ 0 (Fin.last N) : ℤˣ) : ℝ))
  set t := ∫ z, Real.tanh (β r * √(q r) * z + h r) ∂gaussianReal 0 1
  rw [abs_sub_comm] at h1
  have h7 : deriv β r * (β r / 2 * (1 - q r ^ 2)) + deriv h r * t -
      (deriv β r * (β r / 2 * (1 - R)) + deriv h r * m) =
      deriv β r * (β r / 2) * (R - q r ^ 2) + deriv h r * (t - m) := by ring
  rw [h7, add_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul _ (R - _), abs_mul _ (t - m)]
  gcongr

/-- The derivative along a line is at most the norm of the derivative times the norm of the
direction. -/
private theorem abs_deriv_comp_line_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x v : E} {r M ε : ℝ} (hf : DifferentiableAt ℝ f (x + r • v))
    (hM : ‖fderiv ℝ f (x + r • v)‖ ≤ M) (hv : ‖v‖ ≤ ε) :
    |deriv (fun r : ℝ => f (x + r • v)) r| ≤ M * ε := by
  have h1 : HasDerivAt (fun r : ℝ => x + r • v) v r := by
    simpa using ((hasDerivAt_id r).smul_const v).const_add x
  have h2 := (hf.hasFDerivAt.comp_hasDerivAt r h1).deriv
  rw [Function.comp_def] at h2
  rw [h2]
  exact ((fderiv ℝ f (x + r • v)).le_opNorm _).trans
    (mul_le_mul hM hv (norm_nonneg _) ((norm_nonneg _).trans hM))

/-- **The error of the replica symmetric formula is locally Lipschitz with a constant of the order
`1 / N`.** Use the coordinates `(w, h)` with `w = β √q`: at every point with `h ≠ 0` the numbers
`q = 𝔼 tanh² (w Z + h)` and `β = w / √q` solve the fixed point equation, and the strict de
Almeida–Thouless condition is `w² 𝔼 (1 - tanh² (w Z + h))² < q`. If it holds at `(w₀, h₀)`, then
there is a constant `C` such that, for all points near `(w₀, h₀)` and for every `N`, the errors
`RS - F_{N+1}` at the point and at `(w₀, h₀)` differ by at most `C / (N + 1)`. -/
theorem exists_eventually_abs_rsFunctional_sub_sk_free_energy_sub_le {p₀ : ℝ × ℝ} (hh : p₀.2 ≠ 0)
    {Q : ℝ × ℝ → ℝ} (hQ : ∀ p, Q p = ∫ z, Real.tanh (p.1 * z + p.2) ^ 2 ∂gaussianReal 0 1)
    (hAT : p₀.1 ^ 2 * ∫ z, (1 - Real.tanh (p₀.1 * z + p₀.2) ^ 2) ^ 2 ∂gaussianReal 0 1 < Q p₀) :
    ∃ C ≥ 0, ∀ᶠ p in 𝓝 p₀, ∀ (N : ℕ) (Δ : ℝ × ℝ → ℝ),
        (∀ p, Δ p = rsFunctional (p.1 / √(Q p)) p.2 (Q p) -
          ((N + 1 : ℕ) : ℝ)⁻¹ * ∫ g : FinPairs (N + 1) → ℝ, Real.log (∑ σ : Fin (N + 1) → ℤˣ,
            Real.exp ((√((N + 1 : ℕ) : ℝ))⁻¹ * (p.1 / √(Q p)) *
              (∑ p : FinPairs (N + 1), g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
                p.2 * ∑ i, ((σ i : ℤ) : ℝ)))
            ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) →
      |Δ p - Δ p₀| ≤ C / (N + 1) := by
  have hQ1 : ContDiff ℝ 1 Q := funext hQ ▸ contDiff_one_integral_tanh_sq
  have hQ0 {p : ℝ × ℝ} (hp : p.2 ≠ 0) : 0 < Q p := hQ p ▸ fixedPointMap_pos hp _
  set B : ℝ × ℝ → ℝ := fun p => p.1 / √(Q p) with hB
  have hBQ {p : ℝ × ℝ} (hp : p.2 ≠ 0) : B p * √(Q p) = p.1 :=
    div_mul_cancel₀ _ (Real.sqrt_pos.2 (hQ0 hp)).ne'
  have hB1 {p : ℝ × ℝ} (hp : p.2 ≠ 0) : ContDiffAt ℝ 1 B p := contDiff_fst.contDiffAt.div
    (hQ1.contDiffAt.sqrt (hQ0 hp).ne') (Real.sqrt_pos.2 (hQ0 hp)).ne'
  obtain ⟨Θ, hΘ, hloc⟩ := exists_isUniformlyReplicaSymmetric_eventually_mem
    (β := B p₀) (q := Q p₀) hh (by
      have hB' : B p₀ ^ 2 = p₀.1 ^ 2 / Q p₀ := by rw [hB, div_pow, Real.sq_sqrt (hQ0 hh).le]
      rwa [hBQ hh, hB', div_mul_eq_mul_div, div_lt_one (hQ0 hh)])
  obtain ⟨C, hC, hmean⟩ := exists_forall_abs_sk_avg_overlap_sq_sub_le hΘ
  have hcurve : ContinuousAt (fun p => (B p, p.2, Q p)) p₀ :=
    (hB1 hh).continuousAt.prodMk (continuousAt_snd.prodMk hQ1.continuous.continuousAt)
  have hB2 : ContinuousAt (fun p => fderiv ℝ B p) p₀ :=
    ((hB1 hh).fderiv_right (m := 0) (by simp)).continuousAt
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hcurve.eventually hloc).and ((continuousAt_snd.eventually_ne hh).and
      ((hB2.norm.eventually_le_const (lt_add_one _)).and
        ((hB1 hh).continuousAt.abs.eventually_le_const (lt_add_one _)))))
  set M₁ := ‖fderiv ℝ B p₀‖ + 1
  set M₂ := |B p₀| + 1
  refine ⟨(M₁ * ε * (M₂ / 2) + ε) * C, by positivity, ?_⟩
  filter_upwards [Metric.ball_mem_nhds p₀ hε] with p hp N Δ hΔ
  let γ : ℝ → ℝ × ℝ := fun r => p₀ + r • (p - p₀)
  have hγ1 : ContDiff ℝ 1 γ := by fun_prop
  have hγb {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : γ r ∈ Metric.ball p₀ ε :=
    (convex_ball p₀ ε).add_smul_sub_mem (Metric.mem_ball_self hε) hp hr
  have hpn : ‖p - p₀‖ ≤ ε := (mem_ball_iff_norm.1 hp).le
  have key {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : DifferentiableAt ℝ (fun r => Δ (γ r)) r ∧
      ‖deriv (fun r => Δ (γ r)) r‖ ≤ (M₁ * ε * (M₂ / 2) + ε) * (C / (N + 1)) := by
    obtain ⟨h1, h2, h3, h4⟩ := hball _ (hγb hr)
    have hfix : ∫ z, Real.tanh (B (γ r) * √(Q (γ r)) * z + (γ r).2) ^ 2 ∂gaussianReal 0 1 =
      Q (γ r) := by rw [hBQ h2, ← hQ]
    obtain ⟨h5, h6⟩ := hmean (h1 hfix) N _ (fun _ => rfl) _ fun _ => rfl
    obtain ⟨h7, h8⟩ := abs_deriv_rsFunctional_sub_sk_free_energy_le N
      (β := fun r => B (γ r)) (h := fun r => (γ r).2) (q := fun r => Q (γ r))
      ((hB1 h2).comp r hγ1.contDiffAt) (contDiff_snd.comp hγ1).contDiffAt
      (hQ1.comp hγ1).contDiffAt (hQ0 h2) hfix (fun _ => rfl) (fun _ => rfl) h5 h6
      (fun s => hΔ (γ s))
    refine ⟨h7, h8.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
    have d1 := abs_deriv_comp_line_le ((hB1 h2).differentiableAt one_ne_zero) h3 hpn
    have d2 := abs_deriv_comp_line_le (f := Prod.snd) (x := p₀) (v := p - p₀) (r := r) (M := 1)
      differentiableAt_snd (by rw [fderiv_snd]; exact ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) hpn
    rw [abs_mul, abs_div, abs_two]
    exact add_le_add (mul_le_mul d1 (by gcongr) (by positivity) (by positivity)) (one_mul ε ▸ d2)
  have h1 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun r hr => (key hr).1) (fun r hr => (key hr).2) (Set.left_mem_Icc.2 zero_le_one)
    (Set.right_mem_Icc.2 zero_le_one)
  simpa [γ, mul_div_assoc] using h1

/-- **The region below the de Almeida–Thouless line is monotone in the field.** In the coordinates
`(w, h)`, `w = β √q`, the strict condition at `h > 0` implies the condition at every `h' ≥ h`. -/
theorem sq_mul_integral_one_sub_tanh_sq_sq_lt_of_le {w h h' : ℝ} (hh : 0 < h) (hh' : h ≤ h')
    (hAT : w ^ 2 * ∫ z, (1 - Real.tanh (w * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 <
      ∫ z, Real.tanh (w * z + h) ^ 2 ∂gaussianReal 0 1) :
    w ^ 2 * ∫ z, (1 - Real.tanh (w * z + h') ^ 2) ^ 2 ∂gaussianReal 0 1 <
      ∫ z, Real.tanh (w * z + h') ^ 2 ∂gaussianReal 0 1 := by
  rcases hh'.eq_or_lt with rfl | h1
  · exact hAT
  rcases eq_or_ne w 0 with rfl | h0
  · simpa using fixedPointMap_pos (hh.trans h1).ne' 0
  have h2 : |h| < |h'| := by rwa [abs_of_pos hh, abs_of_pos (hh.trans h1)]
  exact (mul_le_mul_of_nonneg_left (integral_one_sub_tanh_sq_sq_lt_of_abs_lt h0 h2).le
    (sq_nonneg w)).trans_lt (hAT.trans (integral_tanh_sq_lt_of_abs_lt h0 h2))

/-- At `β = 0` the replica symmetric formula is exact. -/
private theorem rsFunctional_zero_sub_sk_free_energy_eq_zero (N : ℕ) (h : ℝ) :
    rsFunctional 0 h (Real.tanh h ^ 2) - ((N + 1 : ℕ) : ℝ)⁻¹ * ∫ g : FinPairs (N + 1) → ℝ,
      Real.log (∑ σ : Fin (N + 1) → ℤˣ, Real.exp ((√((N + 1 : ℕ) : ℝ))⁻¹ * 0 *
        (∑ p : FinPairs (N + 1), g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
          h * ∑ i, ((σ i : ℤ) : ℝ))) ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) =
      0 := by
  have := (sk_free_energy_sub_rs_le N.succ_pos 0 h (Real.tanh h ^ 2) (by simp)
    (by norm_num)).trans_eq (by ring : _ = (0 : ℝ))
  rw [abs_nonpos_iff, sub_eq_zero] at this
  simp only [sub_eq_zero, rsFunctional_def]
  simpa using this.symm

/-- **The replica symmetric formula with the error `O(1 / N)` in the coordinates `(w, h)`,**
`w = β √q`, locally uniformly. The local statement
`exists_eventually_abs_rsFunctional_sub_sk_free_energy_sub_le` says that near every point of the
region the error changes by `O(1 / N)`. So the points at which the error is `O(1 / N)` can be moved
along segments: increase `h` at fixed `w`, and then decrease `w` to `0`, where `β = 0` and the
formula is exact. -/
theorem exists_eventually_abs_rsFunctional_sub_sk_free_energy_le {p₀ : ℝ × ℝ} (hh : 0 < p₀.2)
    {Q : ℝ × ℝ → ℝ} (hQ : ∀ p, Q p = ∫ z, Real.tanh (p.1 * z + p.2) ^ 2 ∂gaussianReal 0 1)
    (hAT : p₀.1 ^ 2 * ∫ z, (1 - Real.tanh (p₀.1 * z + p₀.2) ^ 2) ^ 2 ∂gaussianReal 0 1 < Q p₀) :
    ∃ C ≥ 0, ∀ᶠ p in 𝓝 p₀, ∀ (N : ℕ) (Δ : ℝ × ℝ → ℝ),
        (∀ p, Δ p = rsFunctional (p.1 / √(Q p)) p.2 (Q p) -
          ((N + 1 : ℕ) : ℝ)⁻¹ * ∫ g : FinPairs (N + 1) → ℝ, Real.log (∑ σ : Fin (N + 1) → ℤˣ,
            Real.exp ((√((N + 1 : ℕ) : ℝ))⁻¹ * (p.1 / √(Q p)) *
              (∑ p : FinPairs (N + 1), g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
                p.2 * ∑ i, ((σ i : ℤ) : ℝ)))
            ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) →
      |Δ p| ≤ C / (N + 1) := by
  let G : ℕ → ℝ × ℝ → ℝ := fun N p => rsFunctional (p.1 / √(Q p)) p.2 (Q p) -
    ((N + 1 : ℕ) : ℝ)⁻¹ * ∫ g : FinPairs (N + 1) → ℝ, Real.log (∑ σ : Fin (N + 1) → ℤˣ,
      Real.exp ((√((N + 1 : ℕ) : ℝ))⁻¹ * (p.1 / √(Q p)) *
        (∑ p : FinPairs (N + 1), g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
          p.2 * ∑ i, ((σ i : ℤ) : ℝ))) ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
  let P : ℝ × ℝ → ℝ × ℝ → Prop := fun x y => ∃ C : ℝ, ∀ N : ℕ, |G N y - G N x| ≤ C / (N + 1)
  -- the error changes by `O(1 / N)` on a segment inside the region
  have hseg (x y : ℝ × ℝ) (hxy : ∀ p ∈ segment ℝ x y, 0 < p.2 ∧
      p.1 ^ 2 * ∫ z, (1 - Real.tanh (p.1 * z + p.2) ^ 2) ^ 2 ∂gaussianReal 0 1 < Q p) : P x y := by
    refine (convex_segment x y).isPreconnected.induction₂ P (fun p hp => ?_)
      (fun x y z _ _ _ ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨C' + C, fun N => ?_⟩)
      (fun x y _ _ ⟨C, hC⟩ => ⟨C, fun N => abs_sub_comm (G N x) _ ▸ hC N⟩)
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
    · obtain ⟨C, -, hC⟩ := exists_eventually_abs_rsFunctional_sub_sk_free_energy_sub_le
        (hxy p hp).1.ne' hQ (hxy p hp).2
      exact (hC.filter_mono nhdsWithin_le_nhds).mono fun y hy => ⟨C, fun N => hy N _ fun _ => rfl⟩
    · rw [add_div]
      exact (abs_sub_le _ _ _).trans (add_le_add (hC' N) (hC N))
  obtain ⟨w, h⟩ := p₀
  dsimp only at hh hAT
  obtain ⟨H, hhH, hH⟩ := exists_forall_sq_mul_integral_one_sub_tanh_sq_sq_lt w h
  -- the first segment: the field increases from `h` to `H`
  obtain ⟨C₁, h1⟩ := hseg (w, h) (w, H) fun p hp => by
    rw [← Prod.image_mk_segment_right] at hp
    obtain ⟨h', hh', rfl⟩ := hp
    rw [segment_eq_Icc hhH] at hh'
    rw [hQ] at hAT ⊢
    exact ⟨hh.trans_le hh'.1, sq_mul_integral_one_sub_tanh_sq_sq_lt_of_le hh hh'.1 hAT⟩
  -- the second segment: `w` decreases to `0`
  obtain ⟨C₂, h2⟩ := hseg (w, H) (0, H) fun p hp => by
    rw [← Prod.image_mk_segment_left] at hp
    obtain ⟨w', hw', rfl⟩ := hp
    refine ⟨hh.trans_le hhH, ?_⟩
    rw [hQ]
    have := Set.abs_sub_right_of_mem_uIcc (segment_eq_uIcc w 0 ▸ hw')
    exact hH w' (by rwa [zero_sub, zero_sub, abs_neg, abs_neg] at this)
  -- the formula is exact at `β = 0`
  have h3 (N : ℕ) : G N (0, H) = 0 := by
    have hQ0 : Q (0, H) = Real.tanh H ^ 2 := by simp [hQ]
    simpa only [G, hQ0, zero_div] using rsFunctional_zero_sub_sk_free_energy_eq_zero N H
  obtain ⟨C, hC, hloc⟩ := exists_eventually_abs_rsFunctional_sub_sk_free_energy_sub_le
    (p₀ := (w, h)) hh.ne' hQ hAT
  refine ⟨C + (|C₂| + |C₁|), by positivity, hloc.mono fun p hp N Δ hΔ => ?_⟩
  obtain rfl : Δ = G N := funext hΔ
  have h4 := abs_le.1 (hp N _ fun _ => rfl)
  have h5 := abs_le.1 (h1 N)
  have h6 := abs_le.1 (h3 N ▸ h2 N)
  have h7 (C : ℝ) : C / ((N : ℝ) + 1) ≤ |C| / (N + 1) := by gcongr; exact le_abs_self _
  rw [add_div, add_div, abs_le]
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2, h6.1, h6.2, h7 C₁, h7 C₂]

/-- **The replica symmetric formula with the error `O(1 / N)`, locally uniformly.** Let `h ≠ 0`, let
`q = 𝔼 tanh² (β √q Z + h)`, and assume the strict de Almeida–Thouless condition
`β² 𝔼 (1 - tanh² (β √q Z + h))² < 1`. Then there is a constant `C` such that the mean free energy
`F_N` of the SK model satisfies `0 ≤ RS(β', h', q') - F_N(β', h') ≤ C / N` for all `N ≥ 1` and for
all solutions `(β', h', q')` of the fixed point equation in a neighbourhood of `(β, h, q)`. The
lower bound is `SpinGlasses.sk_replica_symmetric_upper_bound`. -/
theorem exists_eventually_rsFunctional_sub_sk_free_energy_mem_Icc_of_almeidaThouless_lt_one
    {β h q : ℝ} (hh : h ≠ 0) (hfix : ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hAT : β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 < 1) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (β, h, q),
      ∫ z, Real.tanh (x.1 * √x.2.2 * z + x.2.1) ^ 2 ∂gaussianReal 0 1 = x.2.2 →
      ∀ N : ℕ, 0 < N →
        rsFunctional x.1 x.2.1 x.2.2 - (N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ,
          Real.log (∑ σ : Fin N → ℤˣ, Real.exp ((√N)⁻¹ * x.1 *
            (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
              x.2.1 * ∑ i, ((σ i : ℤ) : ℝ))) ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ∈
          Set.Icc 0 (C / N) := by
  -- the free energy and the overlap are even in the field
  have hneg (w h : ℝ) := integral_comp_mul_add_neg_gaussianReal (f := fun x => Real.tanh x ^ 2)
    (fun x => by simp) 1 w h
  wlog hpos : 0 < h generalizing h
  · obtain ⟨C, hC, hb⟩ := this (neg_ne_zero.2 hh) ((hneg _ _).trans hfix)
      (by rwa [integral_comp_mul_add_neg_gaussianReal (f := fun x => (1 - Real.tanh x ^ 2) ^ 2)
        fun x => by simp])
      (neg_pos.2 (lt_of_le_of_ne (not_lt.1 hpos) hh))
    have hc : Tendsto (fun x : ℝ × ℝ × ℝ => (x.1, -x.2.1, x.2.2)) (𝓝 (β, h, q))
      (𝓝 (β, -h, q)) := (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ =>
        (x.1, -x.2.1, x.2.2)).tendsto _
    refine ⟨C, hC, (hc.eventually hb).mono fun x hx h1 N hN => ?_⟩
    have := hx ((hneg _ _).trans h1) N hN
    rwa [integral_log_sk_partition_neg_field, rsFunctional_neg_field] at this
  have hq : 0 < q := hfix ▸ fixedPointMap_pos hh _
  obtain ⟨C, hC, hb⟩ := exists_eventually_abs_rsFunctional_sub_sk_free_energy_le
    (p₀ := (β * √q, h)) hpos (fun _ => rfl) (by
      dsimp only
      rw [hfix, mul_pow, Real.sq_sqrt hq.le, mul_right_comm]
      exact mul_lt_of_lt_one_left hq hAT)
  have hc : Tendsto (fun x : ℝ × ℝ × ℝ => (x.1 * √x.2.2, x.2.1)) (𝓝 (β, h, q))
    (𝓝 (β * √q, h)) := (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ =>
      (x.1 * √x.2.2, x.2.1)).tendsto _
  have hqx : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (β, h, q), 0 < x.2.2 :=
    continuousAt_snd.snd.eventually_const_lt hq
  refine ⟨C, hC, ((hc.eventually hb).and hqx).mono fun x ⟨hx, hx0⟩ h1 N hN => ?_⟩
  refine ⟨sub_nonneg.2 (sk_replica_symmetric_upper_bound hN _ _ _ hx0.le),
    (le_abs_self _).trans ?_⟩
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have h2 := hx N _ fun _ => rfl
  dsimp only at h2
  rw [h1, mul_div_cancel_right₀ _ (Real.sqrt_pos.2 hx0).ne'] at h2
  rw [Nat.succ_eq_add_one, Nat.cast_add_one N (R := ℝ)]
  exact_mod_cast h2

/-- **The replica symmetric formula with the error `O(1 / N)`, uniformly on compact sets**
(Kusuoka–Nakajima, the estimate (1.11), for both signs of the field). Let `K` be a compact set of
solutions `(β, h, q)` of the fixed point equation `q = 𝔼 tanh² (β √q Z + h)` with `h ≠ 0` and with
the strict de Almeida–Thouless condition. Then there is a constant `C` such that the mean free
energy `F_N` of the SK model satisfies `0 ≤ RS(β, h, q) - F_N(β, h) ≤ C / N` for all `N ≥ 1` and
all `(β, h, q) ∈ K`. -/
theorem exists_forall_mem_rsFunctional_sub_sk_free_energy_mem_Icc_of_isCompact
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (hh : ∀ x ∈ K, x.2.1 ≠ 0)
    (hfix : ∀ x ∈ K, ∫ z, Real.tanh (x.1 * √x.2.2 * z + x.2.1) ^ 2 ∂gaussianReal 0 1 = x.2.2)
    (hAT : ∀ x ∈ K,
      x.1 ^ 2 * ∫ z, (1 - Real.tanh (x.1 * √x.2.2 * z + x.2.1) ^ 2) ^ 2 ∂gaussianReal 0 1 < 1) :
    ∃ C ≥ (0 : ℝ), ∀ x ∈ K, ∀ N : ℕ, 0 < N →
      rsFunctional x.1 x.2.1 x.2.2 - (N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ,
        Real.log (∑ σ : Fin N → ℤˣ, Real.exp ((√N)⁻¹ * x.1 *
          (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
            x.2.1 * ∑ i, ((σ i : ℤ) : ℝ))) ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ∈
        Set.Icc 0 (C / N) := by
  obtain ⟨C, hC⟩ := hK.exists_forall_mem_of_eventually_of_monotone (α := ℝ)
    (p := fun C x => ∀ N : ℕ, 0 < N →
      rsFunctional x.1 x.2.1 x.2.2 - (N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ,
        Real.log (∑ σ : Fin N → ℤˣ, Real.exp ((√N)⁻¹ * x.1 *
          (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
          x.2.1 * ∑ i, ((σ i : ℤ) : ℝ))) ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ∈
        Set.Icc 0 (C / N))
    (fun x _ C C' hCC' h N hN => Set.Icc_subset_Icc_right (by gcongr) (h N hN)) fun x hx => by
      obtain ⟨C, -, hC⟩ :=
        exists_eventually_rsFunctional_sub_sk_free_energy_mem_Icc_of_almeidaThouless_lt_one
          (hh x hx) (hfix x hx) (hAT x hx)
      refine ⟨C, ?_⟩
      filter_upwards [hC.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hyK
        using hy (hfix y hyK)
  exact ⟨max C 0, le_max_right _ _, fun x hx N hN =>
    Set.Icc_subset_Icc_right (by gcongr; exact le_max_left _ _) (hC x hx N hN)⟩

end SpinGlasses

/-
Copyright (c) 2025 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.Optimization.NTK.Shallow.TransportNetwork
import LeanMachineLearning.Optimization.NTK.ReLU.ClosedForm
import LeanMachineLearning.ForMathlib.Analysis.PositiveDefinite.DotProductKernel
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ArcsinIteratedDeriv
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ArcsinSeries
import LeanMachineLearning.ForMathlib.Topology.Algebra.InfiniteSum.Option
public import LeanMachineLearning.Optimization.NTK.Basic
public import LeanMachineLearning.Optimization.NTK.Shallow.Kernel
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.PositiveDefinite.Kernel.Universal
import LeanMachineLearning.Optimization.NTK.ReLU.ChoSaul
import LeanMachineLearning.Optimization.NTK.Shallow.SignConcentration
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Universal approximation via the NTK RKHS

This file proves that the RKHS of the ReLU neural tangent kernel is a universal
approximator over the NTK domain, corresponding to Section 4.3 and Theorem 4.1 of
the deep learning theory notes (Telgarsky 2021).

## Overview

The argument proceeds in three steps:

1. **NTK domain** `𝒳 ⊆ ℝᵈ` (Definition 4.7): the set of unit vectors with a fixed
   bias coordinate `xᵈ = 1/√2`. Fixing this coordinate embeds the approximation
   problem on a compact domain into the kernel setting.

2. **RKHS predictor class** `ℋ` (Definition 4.8): finite linear combinations
   `h(x) = ∑ⱼ αⱼ k(x, xⱼ)` of kernel evaluations at points `xⱼ ∈ 𝒳`.

3. **Universality** (Theorem 4.1): `ℋ` is dense in `C(𝒳, ℝ)` in the sup-norm. The kernel is the
   series `t / 4 + (2π)⁻¹ ∑ₖ cₖ t ^ (2k + 2)` in `t = xᵀx'`, where the `cₖ > 0` are the coefficients
   of the arcsine. Since the last coordinate is constant on `𝒳`, a general criterion for
   dot-product kernels applies
   (`TauCeti.isUniversalKernel_of_hasSum_mul_inner_pow_of_inner_eq_one`).

Without a constant coordinate the statement is false: the kernel is not universal on the whole
sphere in dimension at least two, in contrast to Remark 4.15 of the notes.

Functions in `ℋ` are in turn approximated by finite-width networks near the random initialization
(the discussion after Theorem 4.1).

## Main definitions

* `NTK.RKHSClass` : `ℋ` — the NTK RKHS predictor class.
* `NTK.isUniversalKernel_reluNTK` : the ReLU NTK is universal on a compact set of unit vectors on
  which some linear function is constant.
* `NTK.isUniversal` : Theorem 4.1 — `ℋ` is a universal approximator over `𝒳`.
* `NTK.not_isUniversalKernel_reluNTK_sphere` : the ReLU NTK is not universal on the sphere.
* `NTK.rkhs_approx_by_network` : networks of large width within a fixed distance of the
  initialization approximate a function of `ℋ`, with high probability.

## References

* Telgarsky 2021, Section 4.3 and Theorem 4.1.
* Steinwart and Christmann 2008, Corollary 4.57.
* Ji, Telgarsky, and Xian 2020 (a direct approach via Barron's theorem).

-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Set
open scoped Matrix RealInnerProductSpace

namespace NTK

open NeuralNetwork (relu threshold)

variable {d : ℕ}

/-- The NTK sphere slice is a subset of the Euclidean unit sphere. -/
lemma ntkDomain_subset_sphere (d : ℕ) :
    {x : Fin d → ℝ | x ⬝ᵥ x = 1 ∧
      (∃ hd : 0 < d, x ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ = 1 / Real.sqrt 2)} ⊆
      {x | x ⬝ᵥ x = 1} :=
  fun _ hx => hx.1

/-- The NTK domain is compact (closed subset of the unit sphere in ℝᵈ). -/
lemma isCompact_ntkDomain (d : ℕ) (hd : 0 < d) :
    IsCompact {x : Fin d → ℝ | x ⬝ᵥ x = 1 ∧
      (∃ hd : 0 < d, x ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ = 1 / Real.sqrt 2)} := by
  have hset : {x : Fin d → ℝ | x ⬝ᵥ x = 1 ∧
      (∃ hd : 0 < d, x ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ = 1 / Real.sqrt 2)} =
      {x | x ⬝ᵥ x = 1} ∩ {x | x ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ = 1 / Real.sqrt 2} := by
    ext x
    simp [hd]
  rw [hset]
  refine (isCompact_closedBall (0 : Fin d → ℝ) 1).of_isClosed_subset ?_ fun x hx => ?_
  · exact (isClosed_eq (by simp only [dotProduct]; fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one, sq]
    exact (Finset.single_le_sum (f := fun i => x i * x i) (fun i _ => mul_self_nonneg _)
      (Finset.mem_univ i)).trans_eq hx.1

/-! ### The (d-1)-dimensional ball that is isomorphic to the NTK domain -/

/-- The ReLU NTK in coordinates on the reduced domain `U`. For `x, x'` in the NTK domain, let
`z = u ⬝ᵥ u'` where `u, u'` are `x, x'` with the last coordinate dropped. Then
`f_tilde(z) = (z + 1/2)/2 − (z + 1/2)·arccos(z + 1/2)/(2π)` equals
`shallowLimitingNTK threshold x x'`. -/
lemma reducedReluFormula_eq_shallowLimitingNTK
    (d : ℕ) (x x' : Fin (d + 1) → ℝ)
    (hx : x ∈ {x | x ⬝ᵥ x = 1 ∧
      (∃ hd : 0 < d + 1,
        x ⟨d + 1 - 1, Nat.sub_lt hd Nat.one_pos⟩ = 1 / Real.sqrt 2)})
    (hx' : x' ∈ {x | x ⬝ᵥ x = 1 ∧
      (∃ hd : 0 < d + 1,
        x ⟨d + 1 - 1, Nat.sub_lt hd Nat.one_pos⟩ = 1 / Real.sqrt 2)}) :
    ((fun k : Fin d => x k.castSucc) ⬝ᵥ (fun k : Fin d => x' k.castSucc) + 1 / 2) / 2 -
      ((fun k : Fin d => x k.castSucc) ⬝ᵥ (fun k : Fin d => x' k.castSucc) + 1 / 2) *
        Real.arccos
          ((fun k : Fin d => x k.castSucc) ⬝ᵥ (fun k : Fin d => x' k.castSucc) + 1 / 2) /
          (2 * Real.pi) =
    shallowLimitingNTK threshold x x' := by
  have hlast (y : Fin (d + 1) → ℝ) (hy : ∃ hd : 0 < d + 1,
      y ⟨d + 1 - 1, Nat.sub_lt hd Nat.one_pos⟩ = 1 / Real.sqrt 2) :
      y (Fin.last d) = 1 / Real.sqrt 2 := hy.2
  have hdot : x ⬝ᵥ x' =
      (fun k : Fin d => x k.castSucc) ⬝ᵥ (fun k : Fin d => x' k.castSucc) + 1 / 2 := by
    rw [dotProduct, Fin.sum_univ_castSucc, hlast x hx.2, hlast x' hx'.2, div_mul_div_comm,
      Real.mul_self_sqrt zero_le_two, one_mul]
    rfl
  rw [reluNTK_closedForm x x' hx.1 hx'.1, hdot]
  field_simp

/-! ### NTK RKHS predictor class (Definition 4.8) -/

/-- **Definition 4.8** (NTK RKHS predictor class).
  `ℋ = { x ↦ ∑ⱼ αⱼ k(x, xⱼ) | n ≥ 0, αⱼ ∈ ℝ, xⱼ ∈ 𝒳 }`
where `k` is the ReLU limiting NTK. -/
def RKHSClass (d : ℕ) : Set ((Fin d → ℝ) → ℝ) :=
  { h | ∃ (n : ℕ) (α : Fin n → ℝ) (pts : Fin n → Fin d → ℝ),
          (∀ j, pts j ∈ {x | x ⬝ᵥ x = 1 ∧
            (∃ hd : 0 < d, x ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ = 1 / Real.sqrt 2)}) ∧
          h = fun x => ∑ j : Fin n, α j * shallowLimitingNTK threshold x (pts j) }

/-- The zero function belongs to `ℋ` (via the empty sum). -/
lemma zero_mem_RKHSClass (d : ℕ) : (fun _ => (0 : ℝ)) ∈ RKHSClass d := by
  exact ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, rfl⟩

/-- `ℋ` is closed under scalar multiplication. -/
lemma RKHSClass_smul (d : ℕ) (c : ℝ) {h : (Fin d → ℝ) → ℝ} (hh : h ∈ RKHSClass d) :
    (fun x => c * h x) ∈ RKHSClass d := by
  obtain ⟨n, α, pts, hmem, rfl⟩ := hh
  exact ⟨n, fun j => c * α j, pts, hmem, by ext x; simp [Finset.mul_sum, mul_assoc]⟩

/-- `ℋ` is closed under addition. -/
lemma RKHSClass_add (d : ℕ) {h₁ h₂ : (Fin d → ℝ) → ℝ}
    (hh₁ : h₁ ∈ RKHSClass d) (hh₂ : h₂ ∈ RKHSClass d) :
    (fun x => h₁ x + h₂ x) ∈ RKHSClass d := by
  obtain ⟨n₁, α₁, pts₁, hmem₁, rfl⟩ := hh₁
  obtain ⟨n₂, α₂, pts₂, hmem₂, rfl⟩ := hh₂
  refine ⟨n₁ + n₂, Fin.append α₁ α₂, Fin.append pts₁ pts₂, ?_, ?_⟩
  · intro j
    induction j using Fin.addCases with
    | left i => simpa using hmem₁ i
    | right i => simpa using hmem₂ i
  · ext x
    simp [Fin.sum_univ_add, Fin.append]

/-! ### The Maclaurin coefficients of the reduced kernel -/

/-- All Maclaurin coefficients of `f_tilde(z) = (z + 1/2)/2 − (z + 1/2)·arccos(z + 1/2)/(2π)` are
positive (Telgarsky 2021, proof of Theorem 4.1). The notes deduce from this that the reduced kernel
`k_tilde(u, u') = f_tilde(u·u')` is universal; the proof of `isUniversal` below does not use it. -/
lemma reducedKernelCoeff_pos (n : ℕ) : 0 < iteratedDeriv n (fun z : ℝ =>
    (z + 1 / 2) / 2 - (z + 1 / 2) * Real.arccos (z + 1 / 2) / (2 * π)) 0 / n.factorial := by
  refine div_pos ?_ (Nat.cast_pos.2 n.factorial_pos)
  have heq : (fun z : ℝ => (z + 1 / 2) / 2 - (z + 1 / 2) * Real.arccos (z + 1 / 2) / (2 * π)) =
      fun z => (fun t : ℝ => 1 / 4 * t + (2 * π)⁻¹ * (t * Real.arcsin t)) (z + 1 / 2) := by
    ext z
    simp only [Real.arccos]
    field_simp
    ring
  have hx : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h1 : ContDiffAt ℝ n (fun t : ℝ => 1 / 4 * t) (1 / 2) := by fun_prop
  have h2 : ContDiffAt ℝ n (fun t : ℝ => t * Real.arcsin t) (1 / 2) :=
    contDiffAt_id.mul (Real.contDiffAt_arcsin (by norm_num) (by norm_num))
  rw [heq, iteratedDeriv_comp_add_const n
    (fun t : ℝ => 1 / 4 * t + (2 * π)⁻¹ * (t * Real.arcsin t)) (1 / 2)]
  beta_reduce
  rw [zero_add, iteratedDeriv_fun_add h1
    (contDiffAt_const.mul h2), iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
  refine add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) ?_)
    (mul_pos (by positivity) (Real.iteratedDeriv_mul_arcsin_pos n hx))
  rw [iteratedDeriv_fun_id]
  split_ifs <;> norm_num

/-! ### Universal approximation theorem (Theorem 4.1) -/

/-- **The series of the ReLU NTK.** For unit vectors `x` and `y` with `t = x ⬝ᵥ y`, the limiting
ReLU NTK is `t / 4 + (2π)⁻¹ ∑ₖ cₖ t ^ (2k + 2)`, where `cₖ = C(2k, k) / (4ᵏ (2k + 1)) > 0` are the
Maclaurin coefficients of the arcsine. The index `none` stands for the linear term. -/
theorem hasSum_reluNTK {x y : Fin d → ℝ} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    HasSum (fun i : Option ℕ => (i.elim (1 / 4) fun k =>
        (2 * π)⁻¹ * ((k.centralBinom : ℝ) / (4 ^ k * (2 * k + 1)))) *
      (x ⬝ᵥ y) ^ (i.elim 1 fun k => 2 * k + 2)) (shallowLimitingNTK threshold x y) := by
  have habs : |x ⬝ᵥ y| ≤ 1 := by
    rw [dotProduct_eq_inner_toLp]
    refine (abs_real_inner_le_norm _ _).trans_eq ?_
    have h (z : Fin d → ℝ) (hz : z ⬝ᵥ z = 1) : ‖WithLp.toLp 2 z‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq_dotProduct, one_pow]
      exact hz
    rw [h x hx, h y hy, one_mul]
  have h := (Real.hasSum_arcsin habs).mul_left ((2 * π)⁻¹ * (x ⬝ᵥ y))
  have hval : shallowLimitingNTK threshold x y =
      1 / 4 * (x ⬝ᵥ y) ^ 1 + (2 * π)⁻¹ * (x ⬝ᵥ y) * Real.arcsin (x ⬝ᵥ y) := by
    rw [reluNTK_closedForm x y hx hy, Real.arccos]
    field_simp
    ring
  rw [hval]
  refine HasSum.option (h.congr_fun fun k => ?_)
  rw [Option.elim_some, Option.elim_some]
  ring

/-- **The ReLU NTK with a bias is universal.** On a compact set `S` of unit vectors on which some
linear function is constantly `1`, the finite combinations of the functions `k(p, ·)` with `p ∈ S`
are uniformly dense in the continuous functions, for the limiting ReLU NTK `k`. -/
theorem isUniversalKernel_reluNTK {S : Set (Fin d → ℝ)} (hS : IsCompact S)
    (hunit : ∀ x ∈ S, x ⬝ᵥ x = 1) {u : Fin d → ℝ} (hu : ∀ x ∈ S, u ⬝ᵥ x = 1) :
    TauCeti.IsUniversalKernel fun x y : S => shallowLimitingNTK threshold (x : Fin d → ℝ) y := by
  have := isCompact_iff_compactSpace.1 hS
  refine TauCeti.isUniversalKernel_of_hasSum_mul_inner_pow_of_inner_eq_one
    (φ := fun x : S => WithLp.toLp 2 (x : Fin d → ℝ)) (u := WithLp.toLp 2 u)
    (a := fun i : Option ℕ => i.elim (1 / 4) fun k =>
      (2 * π)⁻¹ * ((k.centralBinom : ℝ) / (4 ^ k * (2 * k + 1))))
    (e := fun i => i.elim 1 fun k => 2 * k + 2) (by fun_prop)
    ((WithLp.toLp_injective 2).comp Subtype.val_injective) ?_ ?_ ?_ fun n => ⟨some n, ?_, ?_⟩
  · rintro (_ | k)
    · norm_num
    · simp only [Option.elim_some]
      positivity
  · intro x y
    simpa only [← dotProduct_eq_inner_toLp, dotProduct_comm] using
      hasSum_reluNTK (hunit x x.property) (hunit y y.property)
  · intro x
    rw [← dotProduct_eq_inner_toLp, dotProduct_comm]
    exact hu x x.property
  · have := n.centralBinom_pos
    simp only [Option.elim_some]
    positivity
  · simp only [Option.elim_some]
    omega

/-- **Theorem 4.1** (Telgarsky 2021, universal approximation via the NTK RKHS).
For `σ = σ_ReLU`, the class `ℋ` is a *universal approximator* over the NTK domain `𝒳`:
for every continuous `g : 𝒳 → ℝ` and `ε > 0`, there exists `h ∈ ℋ` with
`|g(x) − h(x)| ≤ ε` for every `x ∈ 𝒳`. The last coordinate of the points of `𝒳` is constant, so this
is a case of `isUniversalKernel_reluNTK`. -/
theorem isUniversal (d : ℕ) (hd : 0 < d) :
    ∀ g : (Fin d → ℝ) → ℝ,
      ContinuousOn g {x | x ⬝ᵥ x = 1 ∧
        (∃ hd : 0 < d, x ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ = 1 / Real.sqrt 2)} →
      ∀ ε > 0,
        ∃ h ∈ RKHSClass d,
          ∀ x ∈ {x | x ⬝ᵥ x = 1 ∧
            (∃ hd : 0 < d, x ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ = 1 / Real.sqrt 2)},
            |g x - h x| ≤ ε := by
  intro g hg ε hε
  have hcomp := isCompact_ntkDomain d hd
  have := isCompact_iff_compactSpace.1 hcomp
  have huniv := isUniversalKernel_reluNTK hcomp (fun x hx => hx.1)
    (u := Pi.single ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ (Real.sqrt 2)) fun x hx => by
      rw [single_dotProduct, hx.2.choose_spec, mul_one_div, div_self (by positivity)]
  obtain ⟨f, hgf, hf⟩ := Metric.dense_iff.1 ((TauCeti.isUniversalKernel_def _).1 huniv)
    ⟨_, hg.domRestrict⟩ ε hε
  obtain ⟨h, hh, hfh⟩ : ∃ h ∈ RKHSClass d, ∀ x, f x = h (x : Fin d → ℝ) := by
    clear hgf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨p, hp⟩ := hf
      refine ⟨_, ⟨1, fun _ => 1, fun _ => p, fun _ => p.property, rfl⟩, fun x => ?_⟩
      rw [hp]
      simp [shallowLimitingNTK_symm threshold (p : Fin d → ℝ)]
    | zero => exact ⟨_, zero_mem_RKHSClass d, fun x => rfl⟩
    | add f₁ f₂ _ _ h₁ h₂ =>
      obtain ⟨h₁, hm₁, he₁⟩ := h₁
      obtain ⟨h₂, hm₂, he₂⟩ := h₂
      exact ⟨_, RKHSClass_add d hm₁ hm₂, fun x => by rw [add_apply, he₁, he₂]⟩
    | smul c f _ h =>
      obtain ⟨h, hm, he⟩ := h
      exact ⟨_, RKHSClass_smul d c hm, fun x => by
        rw [smul_apply, he, smul_eq_mul]⟩
  refine ⟨h, hh, fun x hx => ?_⟩
  rw [← hfh ⟨x, hx⟩, abs_sub_comm]
  exact (ContinuousMap.dist_apply_le_dist (f := f) (g := ⟨_, hg.domRestrict⟩) ⟨x, hx⟩).trans
    (Metric.mem_ball.1 hgf).le

/-- The odd part of a section of the ReLU NTK is linear: `k(p, x) - k(p, -x) = (p ⬝ᵥ x) / 2` for
unit vectors `p` and `x`. -/
lemma reluNTK_sub_reluNTK_neg {p x : Fin d → ℝ} (hp : p ⬝ᵥ p = 1) (hx : x ⬝ᵥ x = 1) :
    shallowLimitingNTK threshold p x - shallowLimitingNTK threshold p (-x) = p ⬝ᵥ x / 2 := by
  rw [reluNTK_closedForm p x hp hx, reluNTK_closedForm p (-x) hp (by simpa using hx),
    dotProduct_neg, Real.arccos_neg]
  field_simp
  ring

/-- **Without a bias the ReLU NTK is not universal on the sphere** of `ℝᵈ` for `d ≥ 2`. Every
combination `f` of sections has a linear odd part. So it satisfies the relation
`o(v) + o(v') = o(v + v')` for `o(x) = f(x) - f(-x)` and unit vectors `v`, `v'` at the angle
`2π/3`, and this relation fails for the cube of a coordinate. -/
theorem not_isUniversalKernel_reluNTK_sphere (hd : 2 ≤ d) :
    ¬ TauCeti.IsUniversalKernel fun x y : {x : Fin d → ℝ | x ⬝ᵥ x = 1} =>
      shallowLimitingNTK threshold (x : Fin d → ℝ) y := by
  intro huniv
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  let w (s t : ℝ) : Fin d → ℝ := s • Pi.single i 1 + t • Pi.single j 1
  have hmem {s t : ℝ} (h : s ^ 2 + t ^ 2 = 1) : w s t ∈ {x : Fin d → ℝ | x ⬝ᵥ x = 1} := by
    have hw : w s t ⬝ᵥ w s t = s ^ 2 + t ^ 2 := by
      simp [w, hij, hij.symm]
      ring
    exact hw.trans h
  let S := {x : Fin d → ℝ | x ⬝ᵥ x = 1}
  let neg (x : S) : S := ⟨-(x : Fin d → ℝ), (neg_dotProduct_neg _ _).trans x.property⟩
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let v : S := ⟨w (1 / 2) (√3 / 2), hmem (by linear_combination h3 / 4)⟩
  let v' : S := ⟨w (1 / 2) (-(√3 / 2)), hmem (by linear_combination h3 / 4)⟩
  let z : S := ⟨w 1 0, hmem (by norm_num)⟩
  have hz (p : Fin d → ℝ) : p ⬝ᵥ (v : Fin d → ℝ) + p ⬝ᵥ (v' : Fin d → ℝ) =
      p ⬝ᵥ (z : Fin d → ℝ) := by
    simp only [v, v', z, w, ← dotProduct_add]
    congr 1
    module
  -- The relation holds for all sections, hence for all continuous functions.
  have hrel (f : C(S, ℝ)) : f v - f (neg v) + (f v' - f (neg v')) = f z - f (neg z) := by
    have hclosed : IsClosed {f : C(S, ℝ) |
        f v - f (neg v) + (f v' - f (neg v')) = f z - f (neg z)} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    refine closure_minimal (fun f hf => ?_) hclosed ((TauCeti.isUniversalKernel_def _).1 huniv f)
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨p, hp⟩ := hf
      simp only [mem_ofPred_eq, hp]
      have h (x : S) := reluNTK_sub_reluNTK_neg p.property x.property
      have := hz p
      rw [h v, h v', h z]
      linarith
    | zero => simp
    | add f₁ f₂ _ _ h₁ h₂ =>
      simp only [mem_ofPred_eq, add_apply] at h₁ h₂ ⊢
      linear_combination h₁ + h₂
    | smul c f _ h =>
      simp only [mem_ofPred_eq, smul_apply, smul_eq_mul] at h ⊢
      linear_combination c * h
  have h := hrel ⟨fun x => (x : Fin d → ℝ) i ^ 3,
    ((continuous_apply i).comp continuous_subtypeVal).pow 3⟩
  norm_num [v, v', z, neg, w, hij, hij.symm] at h

/-! ### Connection to overparameterized networks -/

/-- The transport map of the kernel combination `∑ₖ αₖ k(·, pₖ)`: the map
`w ↦ ∑ₖ αₖ 1(wᵀpₖ ≥ 0) pₖ`, whose random feature function is this combination. -/
lemma integral_threshold_mul_inner_sum_eq {n : ℕ} (α : Fin n → ℝ) (pts : Fin n → Fin d → ℝ)
    (x : Fin d → ℝ) :
    ∫ w : EuclideanSpace ℝ (Fin d), threshold ⟪w, WithLp.toLp 2 x⟫ *
        ⟪∑ k, (α k * threshold ⟪w, WithLp.toLp 2 (pts k)⟫) • WithLp.toLp 2 (pts k),
          WithLp.toLp 2 x⟫ ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∑ k, α k * shallowLimitingNTK threshold x (pts k) := by
  have hin (w : EuclideanSpace ℝ (Fin d)) (y : Fin d → ℝ) :
      ⟪w, WithLp.toLp 2 y⟫ = w.ofLp ⬝ᵥ y := by
    rw [dotProduct_comm, dotProduct_eq_inner_toLp]
  have hint (k) : Integrable (fun w : EuclideanSpace ℝ (Fin d) =>
      threshold (w.ofLp ⬝ᵥ x) * threshold (w.ofLp ⬝ᵥ pts k))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    simp only [← hin]
    refine .of_bound (Measurable.aestronglyMeasurable ?_) 1 (.of_forall fun w => ?_)
    · exact (NeuralNetwork.measurable_threshold.comp (by fun_prop)).mul
        (NeuralNetwork.measurable_threshold.comp (by fun_prop))
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (abs_reluIndicator_le _)).trans
        (abs_reluIndicator_le _)
  simp only [sum_inner, real_inner_smul_left]
  simp only [hin, Finset.mul_sum]
  calc _ = ∫ w : EuclideanSpace ℝ (Fin d), ∑ k, (α k * (x ⬝ᵥ pts k)) *
          (threshold (w.ofLp ⬝ᵥ x) * threshold (w.ofLp ⬝ᵥ pts k))
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
        refine integral_congr_ae (.of_forall fun w => Finset.sum_congr rfl fun k _ => ?_)
        simp only [dotProduct_comm (pts k) x]
        ring
    _ = _ := by
        rw [integral_finsetSum _ fun k _ => (hint k).const_mul _]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_const_mul, shallowLimitingNTK_def,
          integral_gaussianRowMeasure_eq_integral_stdGaussian
            (f := fun w => threshold (w ⬝ᵥ x) * threshold (w ⬝ᵥ pts k)), mul_assoc]

/-- The standard Gaussian law has the small-ball property that
`eventually_exists_network_near_init` needs on the unit sphere. -/
lemma exists_pos_stdGaussian_abs_inner_le {p : ℝ} (hp : 0 < p) :
    ∃ η > 0, ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real {w | |⟪w, y⟫| ≤ η * (1 + ‖w‖)} ≤ p := by
  refine exists_pos_forall_measureReal_abs_le_mul_le _ ?_ zero_le_one (fun y hy τ hτ => ?_) hp
  · exact IsGaussian.memLp_two_id.integrable_norm_pow two_ne_zero
  · have hy1 : y.ofLp ⬝ᵥ y.ofLp = 1 := by
      rw [← norm_sq_eq_dotProduct, mem_sphere_zero_iff_norm.1 hy, one_pow]
    have h := prob_signAmbiguous_le_tau y.ofLp (by rw [hy1]; exact one_pos) τ hτ
    rw [hy1, Real.sqrt_one, mul_one] at h
    rw [one_mul, ← map_pi_eq_stdGaussian, map_measureReal_apply (by fun_prop) (by measurability)]
    refine (le_of_eq ?_).trans h
    congr 1
    ext w
    simp [PiLp.inner_apply, mul_comm]

/-- **Combinations of the ReLU NTK are approximated by networks near initialization**, uniformly on
the unit sphere. For `h = ∑ₖ αₖ k(·, pₖ)`, accuracy `ε > 0` and failure probability `δ > 0` there is
a radius `B` such that for all large widths `m` there are outer weights `|aⱼ| ≤ 1` with the
following property. With probability at least `1 - δ` over the Gaussian initial weights `W₀`,
some `W` with `‖W - W₀‖_F ≤ B` satisfies `|f(x; W) - h x| ≤ ε` for every unit vector `x`. -/
theorem eventually_exists_network_near_init_sum_ntk {n : ℕ} (α : Fin n → ℝ)
    (pts : Fin n → Fin d → ℝ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ m : ℕ in Filter.atTop, ∃ a : Fin m → ℝ, (∀ j, |a j| ≤ 1) ∧
      1 - δ ≤ (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin d => gaussianReal 0 1).real
        {W₀ | ∃ W : Fin m → Fin d → ℝ, √(∑ i, ∑ k, (W i k - W₀ i k) ^ 2) ≤ B ∧
          ∀ x, x ⬝ᵥ x = 1 →
            |evalSingle relu W a x - ∑ k, α k * shallowLimitingNTK threshold x (pts k)| ≤ ε} := by
  let v (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
    ∑ k, (α k * threshold ⟪w, WithLp.toLp 2 (pts k)⟫) • WithLp.toLp 2 (pts k)
  have hvm : Measurable v := Finset.measurable_fun_sum _ fun k _ =>
    ((NeuralNetwork.measurable_threshold.comp (by fun_prop)).const_mul _).smul_const _
  have hv (w) : ‖v w‖ ≤ ∑ k, |α k| * ‖WithLp.toLp 2 (pts k)‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_smul, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (abs_nonneg _) (abs_reluIndicator_le _)) (norm_nonneg _)
  obtain ⟨B, hB, hev⟩ := eventually_exists_network_near_init
    (stdGaussian (EuclideanSpace ℝ (Fin d)))
    ((IsGaussian.memLp_two_id).integrable_norm_pow two_ne_zero) hvm hv
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).totallyBounded
    (fun x hx => (mem_sphere_zero_iff_norm.1 hx).le)
    (fun p hp => exists_pos_stdGaussian_abs_inner_le hp) hε hδ
  refine ⟨B, hB, hev.mono fun m ⟨a, ha, hP⟩ => ⟨a, ha, hP.trans ?_⟩⟩
  let e : (Fin m → Fin d → ℝ) ≃ᵐ (Fin m → EuclideanSpace ℝ (Fin d)) :=
    MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have he : MeasurePreserving e
      (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin d => gaussianReal 0 1)
      (Measure.pi fun _ : Fin m => stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    measurePreserving_pi _ _ fun _ => TauCeti.Probability.measurePreserving_toLp_pi_gaussianReal
  rw [measureReal_def, ← he.measure_preimage_equiv, ← measureReal_def]
  refine measureReal_mono fun W₀ ⟨W, hW, hWx⟩ => ⟨fun i => (W i).ofLp, ?_, fun x hx => ?_⟩
  · refine (le_of_eq ?_).trans hW
    simp only [EuclideanSpace.real_norm_sq_eq]
    rfl
  · have hx' : WithLp.toLp 2 x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq_dotProduct,
        one_pow]
      exact hx
    have h := hWx _ hx'
    rw [integral_threshold_mul_inner_sum_eq] at h
    refine (le_of_eq ?_).trans h
    rw [evalSingle_eq_normalized_sum, Real.sqrt_inv]
    congr! 6 with i
    rw [dotProduct_comm, dotProduct_eq_inner_toLp]

/-- **Functions of the NTK RKHS class are approximated by networks near initialization**
(Telgarsky 2021, Section 4.3, the discussion after Theorem 4.1). For `h ∈ ℋ`, accuracy `ε > 0` and
failure probability `δ > 0` there is a radius `B` such that for all large widths `m` there are outer
weights `|aⱼ| ≤ 1` with the following property. With probability at least `1 - δ` over the Gaussian
initial weights `W₀`, some `W` with `‖W - W₀‖_F ≤ B` satisfies `|f(x; W) - h x| ≤ ε` on the NTK
domain. The radius does not depend on the width. The statement does not hold for almost every
`W₀`: a set of initial weights of positive probability is far from every good `W`. -/
theorem rkhs_approx_by_network (d : ℕ) (h : (Fin d → ℝ) → ℝ) (hh : h ∈ RKHSClass d)
    (ε : ℝ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ m : ℕ in Filter.atTop, ∃ a : Fin m → ℝ, (∀ j, |a j| ≤ 1) ∧
      1 - δ ≤ (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin d => gaussianReal 0 1).real
        {W₀ | ∃ W : Fin m → Fin d → ℝ, √(∑ i, ∑ k, (W i k - W₀ i k) ^ 2) ≤ B ∧
          ∀ x ∈ {x | x ⬝ᵥ x = 1 ∧
            (∃ hd : 0 < d, x ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ = 1 / Real.sqrt 2)},
            |evalSingle relu W a x - h x| ≤ ε} := by
  obtain ⟨n, α, pts, -, rfl⟩ := hh
  obtain ⟨B, hB, hev⟩ := eventually_exists_network_near_init_sum_ntk α pts hε hδ
  exact ⟨B, hB, hev.mono fun m ⟨a, ha, hP⟩ => ⟨a, ha, hP.trans (measureReal_mono
    fun W₀ ⟨W, hW, hWx⟩ => ⟨W, hW, fun x hx => hWx x hx.1⟩)⟩⟩

end NTK

end

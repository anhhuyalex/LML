/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import TauCeti.Analysis.PositiveDefinite.Kernel.Universal
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Universality of dot-product kernels

A dot-product kernel is a series `K(x, y) = ∑ᵢ aᵢ ⟪φ x, φ y⟫ ^ eᵢ` with coefficients `aᵢ ≥ 0`, for
a map `φ` into a real inner product space. This file gives two criteria for such a kernel on a
compact space to be universal, which means that the finite combinations of its sections are
uniformly dense in the continuous functions. Every power may occur with a positive coefficient, or
`φ` has a constant coordinate (a *bias*) and arbitrarily large powers occur.

The proof does not use coordinates or tensor powers. A product `f` of `n` linear functions of `φ x`
satisfies `c f(x) f(y) ≤ ⟪φ x, φ y⟫ ^ n` in the order of positive semidefinite kernels, by the Schur
product theorem. A function `f` such that `K - f ⊗ f` is positive semidefinite belongs to the
function space of `K`. The Stone–Weierstrass theorem finishes the proof.

## Main results

* `Matrix.PosSemidef.exists_inner_kolmogorovFeature_eq`: if `K(a, b) = conj (g a) * g b + R(a, b)`
  with `R` positive semidefinite, then `g` is a function of the Hilbert space of `K`.
* `TauCeti.isUniversalKernel_of_hasSum_mul_inner_pow`: a dot-product kernel in which every power has
  a positive coefficient is universal (Steinwart and Christmann, Corollary 4.57).
* `TauCeti.isUniversalKernel_of_hasSum_mul_inner_pow_of_inner_eq_one`: if `φ` has a constant
  coordinate, it suffices that arbitrarily large powers have a positive coefficient.

## References

* I. Steinwart and A. Christmann, *Support Vector Machines*, Springer (2008), Section 4.6.
-/

public section

open scoped InnerProductSpace ComplexConjugate ComplexOrder Matrix
open Set

/-- **Functions dominated by a kernel belong to its Hilbert space.** If a positive semidefinite
kernel `K` is the sum of the rank-one kernel `conj (g a) * g b` and a positive semidefinite kernel
`R`, then `g` is the function `a ↦ ⟪Φ a, u⟫` of a vector `u`, up to conjugation, where `Φ` is the
canonical feature map of `K`. -/
theorem Matrix.PosSemidef.exists_inner_kolmogorovFeature_eq {𝕜 α : Type*} [RCLike 𝕜]
    {K R : α → α → 𝕜} (hK : Matrix.PosSemidef K) (hR : Matrix.PosSemidef R) {g : α → 𝕜}
    (h : ∀ a b, K a b = conj (g a) * g b + R a b) :
    ∃ u : hK.KolmogorovSpace, ∀ a, ⟪u, hK.kolmogorovFeature a⟫_𝕜 = g a := by
  -- `K` is realized by `a ↦ (g a, Φ_R a)`; the vector `u` is the pullback of `(1, 0)`.
  let T := hK.kolmogorovIsometry (fun a ↦ WithLp.toLp 2 (g a, hR.kolmogorovFeature a))
    fun a b ↦ by simp [WithLp.prod_inner_apply, hR.inner_kolmogorovFeature, h, mul_comm]
  refine ⟨T.toContinuousLinearMap.adjoint (WithLp.toLp 2 (1, 0)), fun a ↦ ?_⟩
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp [T, WithLp.prod_inner_apply]

namespace TauCeti

section Products

variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- A kernel with the same values as a positive semidefinite matrix is positive semidefinite. -/
private theorem posSemidef_of_forall_eq {A : Matrix X X ℝ} (hA : A.PosSemidef) {B : X → X → ℝ}
    (h : ∀ x y, B x y = A x y) : Matrix.PosSemidef B := by
  rwa [show B = A from funext₂ h]

/-- The powers of a Gram kernel are positive semidefinite. -/
private theorem posSemidef_inner_pow (φ : X → E) (n : ℕ) :
    Matrix.PosSemidef fun x y ↦ ⟪φ x, φ y⟫_ℝ ^ n :=
  (Matrix.posSemidef_gram ℝ φ).hadamard_pow n

/-- A linear function of `φ x` is dominated by the Gram kernel of `φ`. -/
private theorem posSemidef_inner_sub_mul (φ : X → E) (u : E) :
    ∃ c > 0, Matrix.PosSemidef fun x y ↦ ⟪φ x, φ y⟫_ℝ - c * (⟪u, φ x⟫_ℝ * ⟪u, φ y⟫_ℝ) := by
  refine ⟨(1 + ‖u‖ ^ 2)⁻¹, by positivity, ?_⟩
  have h : 1 + ‖u‖ ^ 2 ≠ 0 := by positivity
  -- The difference is the Gram kernel of `φ x - c ⟪u, φ x⟫ u` plus a multiple of a square.
  have h₁ := Matrix.posSemidef_gram ℝ fun x ↦ φ x - ((1 + ‖u‖ ^ 2)⁻¹ * ⟪u, φ x⟫_ℝ) • u
  have h₂ := (Matrix.posSemidef_vecMulVec_self fun x ↦ ⟪u, φ x⟫_ℝ).smul
    (show 0 ≤ ((1 + ‖u‖ ^ 2)⁻¹) ^ 2 by positivity)
  refine posSemidef_of_forall_eq (h₁.add h₂) fun x y ↦ ?_
  simp only [Matrix.add_apply, Matrix.gram_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, smul_eq_mul,
    real_inner_self_eq_norm_sq, real_inner_comm u]
  field_simp
  ring

/-- If `G - c f ⊗ f` and `H - d g ⊗ g` are positive semidefinite, and `G` is, then so is
`G H - c d (f g) ⊗ (f g)`, by the Schur product theorem. -/
private theorem posSemidef_mul_sub_mul {G H : X → X → ℝ} {f g : X → ℝ} {c d : ℝ} (hd : 0 ≤ d)
    (hG : Matrix.PosSemidef G) (hf : Matrix.PosSemidef fun x y ↦ G x y - c * (f x * f y))
    (hg : Matrix.PosSemidef fun x y ↦ H x y - d * (g x * g y)) :
    Matrix.PosSemidef fun x y ↦ G x y * H x y - c * d * ((f * g) x * (f * g) y) := by
  have hG' : (Matrix.of G).PosSemidef := hG
  have hf' : (Matrix.of fun x y ↦ G x y - c * (f x * f y)).PosSemidef := hf
  have hg' : (Matrix.of fun x y ↦ H x y - d * (g x * g y)).PosSemidef := hg
  refine posSemidef_of_forall_eq ((hG'.hadamard hg').add
    (hf'.hadamard ((Matrix.posSemidef_vecMulVec_self g).smul hd))) fun x y ↦ ?_
  simp only [Matrix.add_apply, Matrix.hadamard_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Matrix.of_apply, Pi.mul_apply, smul_eq_mul]
  ring

/-- The constant function `1` is dominated by the kernel `1`, the power `0` of a Gram kernel. -/
private theorem posSemidef_inner_pow_zero_sub (φ : X → E) :
    Matrix.PosSemidef fun x y ↦
      ⟪φ x, φ y⟫_ℝ ^ 0 - 1 * ((1 : X → ℝ) x * (1 : X → ℝ) y) := by
  simpa using! (Matrix.PosSemidef.zero (R := ℝ) (n := X))

/-- **Products of linear functions are dominated by powers of the Gram kernel.** If `f` is a finite
product of functions `x ↦ ⟪u, φ x⟫`, then `⟪φ x, φ y⟫ ^ n - c f(x) f(y)` is a positive semidefinite
kernel for some degree `n` and some `c > 0`. -/
theorem exists_posSemidef_inner_pow_sub_mul_of_mem_closure (φ : X → E) {f : X → ℝ}
    (hf : f ∈ Submonoid.closure (range fun (u : E) (x : X) ↦ ⟪u, φ x⟫_ℝ)) :
    ∃ n : ℕ, ∃ c > 0, Matrix.PosSemidef fun x y ↦ ⟪φ x, φ y⟫_ℝ ^ n - c * (f x * f y) := by
  induction hf using Submonoid.closure_induction with
  | mem f hf =>
    obtain ⟨u, rfl⟩ := hf
    simpa using ⟨1, by simpa using posSemidef_inner_sub_mul φ u⟩
  | one => exact ⟨0, 1, one_pos, posSemidef_inner_pow_zero_sub φ⟩
  | mul f g _ _ hf hg =>
    obtain ⟨n, c, hc, hf⟩ := hf
    obtain ⟨m, d, hd, hg⟩ := hg
    refine ⟨n + m, c * d, mul_pos hc hd, ?_⟩
    simpa only [pow_add] using
      posSemidef_mul_sub_mul hd.le (posSemidef_inner_pow φ n) hf hg

end Products

section Universal

variable {X E ι : Type*} [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {φ : X → E} {a : ι → ℝ} {e : ι → ℕ} {K : X → X → ℝ}

/-- A dot-product kernel on a compact space is continuous. -/
theorem continuous_uncurry_of_hasSum_mul_inner_pow (hφ : Continuous φ) (ha : ∀ i, 0 ≤ a i)
    (hK : ∀ x y, HasSum (fun i ↦ a i * ⟪φ x, φ y⟫_ℝ ^ e i) (K x y)) :
    Continuous (Function.uncurry K) := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact continuous_of_const fun p ↦ isEmptyElim p.1
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hφ.norm.continuousOn
  have hsum : Function.uncurry K = fun p ↦ ∑' i, a i * ⟪φ p.1, φ p.2⟫_ℝ ^ e i :=
    funext fun p ↦ (hK p.1 p.2).tsum_eq.symm
  rw [hsum]
  refine continuous_tsum (fun i ↦ by fun_prop) (hK z z).summable fun i p ↦ ?_
  rw [norm_mul, norm_pow, Real.norm_of_nonneg (ha i), real_inner_self_eq_norm_mul_norm]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (ha i)
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul (hz (mem_univ p.1)) (hz (mem_univ p.2)) (norm_nonneg _) (norm_nonneg _))

omit [TopologicalSpace X] [CompactSpace X] in
/-- A dot-product kernel is positive semidefinite. -/
theorem posSemidef_of_hasSum_mul_inner_pow (ha : ∀ i, 0 ≤ a i)
    (hK : ∀ x y, HasSum (fun i ↦ a i * ⟪φ x, φ y⟫_ℝ ^ e i) (K x y)) : Matrix.PosSemidef K :=
  PosSemidef.of_hasSum (f := fun i ↦ a i • Matrix.of fun x y ↦ ⟪φ x, φ y⟫_ℝ ^ e i)
    (Matrix.hasSum_iff.2 hK) fun i ↦ (posSemidef_inner_pow φ (e i)).smul (ha i)

/-- The algebra generated by the linear functions of `φ x` is dense. -/
private theorem dense_adjoin_range_inner (hφ : Continuous φ) (hinj : Function.Injective φ) :
    Dense (Algebra.adjoin ℝ (range fun u : E ↦ (⟨fun x ↦ ⟪u, φ x⟫_ℝ, by fun_prop⟩ : C(X, ℝ))) :
      Set C(X, ℝ)) := by
  rw [Subalgebra.dense_iff_topologicalClosure_eq_top]
  refine ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ fun x y hxy ↦ ?_
  refine ⟨_, ⟨_, Algebra.subset_adjoin (mem_range_self (φ x - φ y)), rfl⟩, fun h ↦ hxy ?_⟩
  refine hinj (sub_eq_zero.1 ((inner_self_eq_zero (𝕜 := ℝ)).1 ?_))
  rw [inner_sub_right]
  exact sub_eq_zero.2 h

omit [TopologicalSpace X] [CompactSpace X] in
/-- If one term of a dot-product kernel dominates `f`, then `f` is a function of its Hilbert
space. -/
private theorem exists_inner_kolmogorovFeature_eq_of_term (ha : ∀ i, 0 ≤ a i)
    (hK : ∀ x y, HasSum (fun i ↦ a i * ⟪φ x, φ y⟫_ℝ ^ e i) (K x y)) (hKpsd : Matrix.PosSemidef K)
    {f : X → ℝ} {i : ι} (hi : 0 < a i) {c : ℝ} (hc : 0 < c)
    (hpos : Matrix.PosSemidef fun x y ↦ ⟪φ x, φ y⟫_ℝ ^ e i - c * (f x * f y)) :
    ∃ u : hKpsd.KolmogorovSpace, ∀ x, ⟪u, hKpsd.kolmogorovFeature x⟫_ℝ = f x := by
  classical
  have hrest : Matrix.PosSemidef fun x y ↦ K x y - a i * ⟪φ x, φ y⟫_ℝ ^ e i := by
    refine posSemidef_of_hasSum_mul_inner_pow (φ := φ) (a := Function.update a i 0) (e := e)
      (fun j ↦ ?_) fun x y ↦ ?_
    · rcases eq_or_ne j i with rfl | hj
      · simp
      · simpa [hj] using ha j
    · convert (hK x y).update i 0 using 1
      · ext j
        rcases eq_or_ne j i with rfl | hj <;> simp [*]
      · ring
  have hpos' : (Matrix.of fun x y ↦ ⟪φ x, φ y⟫_ℝ ^ e i - c * (f x * f y)).PosSemidef := hpos
  have hrest' : (Matrix.of fun x y ↦ K x y - a i * ⟪φ x, φ y⟫_ℝ ^ e i).PosSemidef := hrest
  have hR : Matrix.PosSemidef fun x y ↦ K x y - a i * c * (f x * f y) :=
    posSemidef_of_forall_eq ((hpos'.smul hi.le).add hrest') fun x y ↦ by
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      ring
  obtain ⟨u, hu⟩ := hKpsd.exists_inner_kolmogorovFeature_eq (g := fun x ↦ √(a i * c) * f x)
    hR fun x y ↦ by
      have hs := Real.mul_self_sqrt (mul_pos hi hc).le
      rw [conj_trivial]
      linear_combination (-(f x * f y)) * hs
  refine ⟨(√(a i * c))⁻¹ • u, fun x ↦ ?_⟩
  rw [real_inner_smul_left, hu, inv_mul_cancel_left₀ (Real.sqrt_pos.2 (mul_pos hi hc)).ne']

/-- The common step of the two criteria: a dot-product kernel is universal if every finite product
`f` of linear functions of `φ x` is dominated by one of its terms. -/
private theorem isUniversalKernel_of_forall_mem_closure (hφ : Continuous φ)
    (hinj : Function.Injective φ) (ha : ∀ i, 0 ≤ a i)
    (hK : ∀ x y, HasSum (fun i ↦ a i * ⟪φ x, φ y⟫_ℝ ^ e i) (K x y))
    (he : ∀ f ∈ Submonoid.closure (range fun (u : E) (x : X) ↦ ⟪u, φ x⟫_ℝ), ∃ i, 0 < a i ∧
      ∃ c > 0, Matrix.PosSemidef fun x y ↦ ⟪φ x, φ y⟫_ℝ ^ e i - c * (f x * f y)) :
    IsUniversalKernel K := by
  have hKpsd := posSemidef_of_hasSum_mul_inner_pow ha hK
  have hΦ := hKpsd.continuous_kolmogorovFeature
    (continuous_uncurry_of_hasSum_mul_inner_pow hφ ha hK)
  have huniv : IsUniversalKernel fun x y ↦
      ⟪hKpsd.kolmogorovFeature x, hKpsd.kolmogorovFeature y⟫_ℝ := by
    refine hΦ.isUniversalKernel_inner_of_dense ((dense_adjoin_range_inner hφ hinj).mono ?_)
    rw [← Subalgebra.coe_toSubmodule, Algebra.adjoin_eq_span]
    refine Submodule.span_mono fun f hf ↦ ?_
    have hf' : ⇑f ∈ Submonoid.closure (range fun (u : E) (x : X) ↦ ⟪u, φ x⟫_ℝ) := by
      have h := Submonoid.mem_map_of_mem (FunLike.coeMonoidHom C(X, ℝ)) hf
      rwa [MonoidHom.map_mclosure, ← range_comp] at h
    obtain ⟨i, hi, c, hc, hpos⟩ := he _ hf'
    obtain ⟨u, hu⟩ := exists_inner_kolmogorovFeature_eq_of_term ha hK hKpsd hi hc hpos
    exact ⟨u, funext fun x ↦ (hu x).symm⟩
  simpa only [hKpsd.inner_kolmogorovFeature] using huniv

/-- **Universality of dot-product kernels** (Steinwart and Christmann, Corollary 4.57). Let `φ` be a
continuous injective map from a compact space into a real inner product space, and let
`K(x, y) = ∑ᵢ aᵢ ⟪φ x, φ y⟫ ^ eᵢ` with `aᵢ ≥ 0`. If every power `n` occurs with a positive
coefficient, then the kernel `K` is universal. -/
theorem isUniversalKernel_of_hasSum_mul_inner_pow (hφ : Continuous φ)
    (hinj : Function.Injective φ) (ha : ∀ i, 0 ≤ a i)
    (hK : ∀ x y, HasSum (fun i ↦ a i * ⟪φ x, φ y⟫_ℝ ^ e i) (K x y))
    (he : ∀ n, ∃ i, 0 < a i ∧ e i = n) : IsUniversalKernel K :=
  isUniversalKernel_of_forall_mem_closure hφ hinj ha hK fun f hf ↦ by
    obtain ⟨n, hn⟩ := exists_posSemidef_inner_pow_sub_mul_of_mem_closure φ hf
    obtain ⟨i, hi, rfl⟩ := he n
    exact ⟨i, hi, hn⟩

/-- **Universality of dot-product kernels with a bias.** Let `φ` be a continuous injective map from
a compact space into a real inner product space with `⟪u, φ x⟫ = 1` for some vector `u` and all
`x`, and let `K(x, y) = ∑ᵢ aᵢ ⟪φ x, φ y⟫ ^ eᵢ` with `aᵢ ≥ 0`. If arbitrarily large powers occur
with a positive coefficient, then the kernel `K` is universal. -/
theorem isUniversalKernel_of_hasSum_mul_inner_pow_of_inner_eq_one (hφ : Continuous φ)
    (hinj : Function.Injective φ) (ha : ∀ i, 0 ≤ a i)
    (hK : ∀ x y, HasSum (fun i ↦ a i * ⟪φ x, φ y⟫_ℝ ^ e i) (K x y)) {u : E}
    (hu : ∀ x, ⟪u, φ x⟫_ℝ = 1) (he : ∀ n, ∃ i, 0 < a i ∧ n ≤ e i) : IsUniversalKernel K := by
  -- The constant function `1` is a product of `k` linear functions, for every `k`.
  have hone (k : ℕ) : ∃ c > 0, Matrix.PosSemidef fun x y ↦ ⟪φ x, φ y⟫_ℝ ^ k -
      c * ((1 : X → ℝ) x * (1 : X → ℝ) y) := by
    induction k with
    | zero => exact ⟨1, one_pos, posSemidef_inner_pow_zero_sub φ⟩
    | succ k ih =>
      obtain ⟨c, hc, h⟩ := ih
      obtain ⟨d, hd, h'⟩ := posSemidef_inner_sub_mul φ u
      refine ⟨c * d, mul_pos hc hd, ?_⟩
      simpa [pow_succ, hu] using
        posSemidef_mul_sub_mul hd.le (posSemidef_inner_pow φ k) h h'
  refine isUniversalKernel_of_forall_mem_closure hφ hinj ha hK fun f hf ↦ ?_
  obtain ⟨n, c, hc, hn⟩ := exists_posSemidef_inner_pow_sub_mul_of_mem_closure φ hf
  obtain ⟨i, hi, hni⟩ := he n
  obtain ⟨d, hd, hk⟩ := hone (e i - n)
  refine ⟨i, hi, c * d, mul_pos hc hd, ?_⟩
  simpa [← pow_add, Nat.add_sub_of_le hni] using
    posSemidef_mul_sub_mul hd.le (posSemidef_inner_pow φ n) hn hk

end Universal

end TauCeti

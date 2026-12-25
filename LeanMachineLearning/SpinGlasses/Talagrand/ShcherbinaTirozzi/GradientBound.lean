/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
public import LeanMachineLearning.ForMathlib.Analysis.Normed.PiLpLipschitz
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
public import LeanMachineLearning.ForMathlib.Probability.Moments.ReplicaInnerProduct
public import LeanMachineLearning.ForMathlib.Probability.Moments.RidgeCovarianceBound
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.OverlapConcentration

/-!
# The Shcherbina--Tirozzi model: the overlaps as functions of the disorder

The Gibbs averages `⟨R_{1,1}⟩` and `⟨R_{1,2}⟩` are Lipschitz functions of the disorder with
Lipschitz constant of order `1 / √N` on a large convex set (Talagrand, Section 3.1,
Lemmas 3.1.13--3.1.15 and Proposition 3.1.16). The gradient bound is stated for the derivative
along an arbitrary line `t ↦ (g + t Δ, g₀ + t Δ₀)` in the disorder space.

## Main declarations

* `SpinGlasses.norm_integral_smul_sub_mean_shcherbinaTirozziGibbs_le`: Lemma 3.1.13.
* `SpinGlasses.abs_sum_deriv_field_mul_sub_le`: Lemma 3.1.14.
* `SpinGlasses.norm_integral_smul_deriv_field_sub_mean_le`: Lemma 3.1.15.
* `SpinGlasses.hasDerivAt_integral_shcherbinaTirozziGibbs_line`: differentiation of a Gibbs
  average along a line of the disorder.
* `SpinGlasses.abs_integral_mul_disorderDerivative_le`: the covariance bound behind
  Proposition 3.1.16.
* `SpinGlasses.exists_hasDerivAt_integral_shcherbinaTirozzi_selfOverlap_line` and
  `SpinGlasses.exists_hasDerivAt_integral_shcherbinaTirozzi_overlap_line`: Proposition 3.1.16.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Module Matrix
open scoped RealInnerProductSpace Real Matrix.Norms.L2Operator Topology SpinGlasses.DisorderNotation

namespace SpinGlasses

variable {N M : ℕ}

/-- The covariance bound for a Lipschitz vector function of the configuration under the Gibbs
measure: `‖⟨f (F - ⟨F⟩)⟩‖ ≤ A √(32 ⟨f²⟩ / κ)`. -/
private theorem norm_integral_smul_sub_mean_le_of_lipschitz {κ h : ℝ} (hκ : 0 < κ)
    {u : Fin M → ℝ → ℝ}
    (hu : ∀ k, ConcaveOn ℝ Set.univ (u k)) (hu0 : ∀ k x, u k x ≤ 0) (g : Fin M → Fin N → ℝ)
    (g₀ : Fin N → ℝ) (G : Measure (ℝ^N))
    (hG : G = volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h u g g₀ σ)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : ℝ^N → V} {A : ℝ} (hA : 0 ≤ A)
    (hlip : ∀ σ τ, ‖F σ - F τ‖ ≤ A * ‖σ - τ‖) {f : ℝ^N → ℝ} (hf : MemLp f 2 G) :
    ‖∫ σ, f σ • (F σ - ∫ τ, F τ ∂G) ∂G‖ ≤ A * Real.sqrt (32 / κ * ∫ σ, f σ ^ 2 ∂G) := by
  have hum := fun k => (hu k).measurable_of_univ
  have key := norm_integral_smul_sub_integral_le_of_lipschitz (μ₀ := volume) (C := Set.univ)
    (H := shcherbinaTirozziHamiltonian κ h u g g₀) convex_univ (NeZero.ne _)
    (integrableOn_univ.2 (integrable_exp_neg_shcherbinaTirozziHamiltonian hκ hum hu0 g g₀))
    (fun x _ y _ => shcherbinaTirozziHamiltonian_midpoint_gap κ h hu g g₀ x y) hκ
    (F := F) (f := f) hA (fun x _ y _ => hlip x y)
  simp only [Measure.restrict_univ, ← hG] at key
  exact key hf

/-- **Lemma 3.1.13:** for `f ∈ L²(G)`, `‖⟨(σ - ⟨σ⟩) f⟩‖ ≤ √(32 ⟨f²⟩ / κ)`. -/
theorem norm_integral_smul_sub_mean_shcherbinaTirozziGibbs_le {κ h : ℝ} (hκ : 0 < κ)
    {u : Fin M → ℝ → ℝ} (hu : ∀ k, ConcaveOn ℝ Set.univ (u k)) (hu0 : ∀ k x, u k x ≤ 0)
    (g : Fin M → Fin N → ℝ)
    (g₀ : Fin N → ℝ) (G : Measure (ℝ^N))
    (hG : G = volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h u g g₀ σ)
    {f : ℝ^N → ℝ} (hf : MemLp f 2 G) :
    ‖∫ σ, f σ • (σ - ∫ τ, τ ∂G) ∂G‖ ≤ Real.sqrt (32 / κ * ∫ σ, f σ ^ 2 ∂G) := by
  have key := norm_integral_smul_sub_mean_le_of_lipschitz (h := h) hκ hu hu0 g g₀ G hG
    (F := fun σ : ℝ^N => σ) zero_le_one
    (fun σ τ => (one_mul _).ge) hf
  rwa [one_mul] at key

/-- The difference of the constraint fields of two configurations is the image of their
difference under the disorder matrix. -/
private theorem sum_sq_field_le (g : Fin M → Fin N → ℝ) (v : ℝ^N) :
    ∑ k, ((Real.sqrt N)⁻¹ * ∑ i, g k i * v i) ^ 2 ≤
      ((Real.sqrt N)⁻¹ * (‖Matrix.of g‖ * ‖v‖)) ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec (Matrix.of g) v
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [EuclideanSpace.real_norm_sq_eq] at h2
  rw [mul_pow]
  simp_rw [mul_pow]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun k _ => le_of_eq ?_).trans
    (h2.trans_eq (mul_pow _ _ _))) (sq_nonneg _)
  rfl

/-- With `U σ = (u' (S_k σ))_k` and `u'` `D`-Lipschitz, the map `U` is
`D ‖g‖ / √N`-Lipschitz. -/
private theorem norm_deriv_field_sub_le {u : Fin M → ℝ → ℝ} {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ k a b, |deriv (u k) a - deriv (u k) b| ≤ D * |a - b|) (g : Fin M → Fin N → ℝ)
    (σ τ : ℝ^N) :
    ‖(WithLp.toLp 2 fun k => deriv (u k) ((Real.sqrt N)⁻¹ * ∑ i, g k i * σ i) : ℝ^M) -
        WithLp.toLp 2 fun k => deriv (u k) ((Real.sqrt N)⁻¹ * ∑ i, g k i * τ i)‖ ≤
      D * ((Real.sqrt N)⁻¹ * ‖Matrix.of g‖) * ‖σ - τ‖ := by
  have hlip (k : Fin M) : LipschitzWith D.toNNReal (deriv (u k)) :=
      LipschitzWith.of_dist_le_mul fun a b => by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal D hD0]
    exact hD k a b
  have h := (PiLp.lipschitzWith_toLp_comp (p := 2) hlip).dist_le_mul
    (WithLp.toLp 2 fun k => (Real.sqrt N)⁻¹ * ∑ i, g k i * σ i)
    (WithLp.toLp 2 fun k => (Real.sqrt N)⁻¹ * ∑ i, g k i * τ i)
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal D hD0] at h
  have hfield : ‖(WithLp.toLp 2 fun k => (Real.sqrt N)⁻¹ * ∑ i, g k i * σ i : ℝ^M) -
      WithLp.toLp 2 fun k => (Real.sqrt N)⁻¹ * ∑ i, g k i * τ i‖ ≤
        (Real.sqrt N)⁻¹ * (‖Matrix.of g‖ * ‖σ - τ‖) := by
    rw [EuclideanSpace.norm_eq]
    refine (Real.sqrt_le_sqrt (le_of_eq_of_le (Finset.sum_congr rfl fun k _ => ?_)
      (sum_sq_field_le g (σ - τ)))).trans_eq (Real.sqrt_sq (by positivity))
    simp only [PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib, Real.norm_eq_abs, sq_abs]
  exact h.trans ((mul_le_mul_of_nonneg_left hfield hD0).trans_eq (by ring))

/-- **Lemma 3.1.14:** if `u'` is `D`-Lipschitz, then `σ ↦ ∑_k u'(S_k σ) y_k` is Lipschitz with
constant `D ‖g‖ ‖y‖ / √N`, where `‖g‖` is the operator norm of the disorder matrix. -/
theorem abs_sum_deriv_field_mul_sub_le {u : Fin M → ℝ → ℝ} {D : ℝ}
    (hD0 : 0 ≤ D) (hD : ∀ k a b, |deriv (u k) a - deriv (u k) b| ≤ D * |a - b|)
    (g : Fin M → Fin N → ℝ) (y : Fin M → ℝ)
    (σ τ : ℝ^N) :
    |(∑ k, deriv (u k) ((Real.sqrt N)⁻¹ * ∑ i, g k i * σ i) * y k) -
        ∑ k, deriv (u k) ((Real.sqrt N)⁻¹ * ∑ i, g k i * τ i) * y k| ≤
      D * ((Real.sqrt N)⁻¹ * ‖Matrix.of g‖) * Real.sqrt (∑ k, y k ^ 2) * ‖σ - τ‖ := by
  have hinner : ∀ σ : ℝ^N, ∑ k, deriv (u k) ((Real.sqrt N)⁻¹ * ∑ i, g k i * σ i) * y k =
      ⟪(WithLp.toLp 2 fun k => deriv (u k) ((Real.sqrt N)⁻¹ * ∑ i, g k i * σ i) : ℝ^M),
        WithLp.toLp 2 y⟫ := fun σ => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hy : ‖(WithLp.toLp 2 y : ℝ^M)‖ = Real.sqrt (∑ k, y k ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [hinner, hinner, ← inner_sub_left, ← hy]
  refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
    (norm_deriv_field_sub_le hD0 hD g σ τ) (norm_nonneg _)).trans_eq ?_)
  ring

/-- **Lemma 3.1.15:** with `U σ = (u'(S_k σ))_k` and `u'` `D`-Lipschitz, every `f ∈ L²(G)`
satisfies `‖⟨(U - ⟨U⟩) f⟩‖ ≤ (D ‖g‖ / √N) √(32 ⟨f²⟩ / κ)`. -/
theorem norm_integral_smul_deriv_field_sub_mean_le {κ h : ℝ} (hκ : 0 < κ) {u : Fin M → ℝ → ℝ}
    (hu : ∀ k, ConcaveOn ℝ Set.univ (u k)) (hu0 : ∀ k x, u k x ≤ 0)
    {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ k a b, |deriv (u k) a - deriv (u k) b| ≤ D * |a - b|)
    (g : Fin M → Fin N → ℝ)
    (g₀ : Fin N → ℝ) (G : Measure (ℝ^N))
    (hG : G = volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h u g g₀ σ)
    {f : ℝ^N → ℝ} (hf : MemLp f 2 G)
    (U : ℝ^N → ℝ^M)
    (hU : ∀ σ, U σ = WithLp.toLp 2 fun k => deriv (u k) ((Real.sqrt N)⁻¹ * ∑ i, g k i * σ i)) :
    ‖∫ σ, f σ • (U σ - ∫ τ, U τ ∂G) ∂G‖ ≤
      D * ((Real.sqrt N)⁻¹ * ‖Matrix.of g‖) * Real.sqrt (32 / κ * ∫ σ, f σ ^ 2 ∂G) := by
  set L : ℝ := D * ((Real.sqrt N)⁻¹ * ‖Matrix.of g‖) with hL
  have hL0 : 0 ≤ L := by positivity
  have hUnorm : ∀ σ τ, ‖U σ - U τ‖ ≤ L * ‖σ - τ‖ := fun σ τ => by
    rw [hU, hU]
    exact norm_deriv_field_sub_le hD0 hD g σ τ
  exact norm_integral_smul_sub_mean_le_of_lipschitz (h := h) hκ hu hu0 g g₀ G hG
    hL0 hUnorm hf

/-- **Differentiation along a line of the disorder.** For an observable of polynomial
growth, `t ↦ ⟨F⟩_{g + t Δ, g₀ + t Δ₀}` has derivative `⟨F X⟩ - ⟨F⟩ ⟨X⟩` at `t`, where
`X σ = ∑_k u'(S_k σ) S_k^Δ σ + h ∑_i Δ₀_i σ_i` is the derivative of `-H`. -/
theorem hasDerivAt_integral_shcherbinaTirozziGibbs_line {κ h : ℝ} (hκ : 0 < κ)
    {u : Fin M → ℝ → ℝ} (hu : ∀ k, Differentiable ℝ (u k)) (hu0 : ∀ k x, u k x ≤ 0) {D : ℝ}
    (hD : ∀ k x, |deriv (u k) x| ≤ D) (g Δ : Fin M → Fin N → ℝ) (g₀ Δ₀ : Fin N → ℝ)
    {F : ℝ^N → ℝ} (hF : Measurable F) {c : ℝ} {m : ℕ}
    (hFb : ∀ σ, |F σ| ≤ c * (1 + ‖σ‖) ^ m) (t : ℝ) :
    ∀ X : ℝ^N → ℝ,
      (∀ σ, X σ = (∑ k, deriv (u k) ((Real.sqrt N)⁻¹ * ∑ i, (g k i + t * Δ k i) * σ i) *
        ((Real.sqrt N)⁻¹ * ∑ i, Δ k i * σ i)) + h * ∑ i, Δ₀ i * σ i) →
      HasDerivAt (fun r => ∫ σ, F σ ∂(volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h u
          (fun k i => g k i + r * Δ k i) (fun i => g₀ i + r * Δ₀ i) σ))
        ((∫ σ, F σ * X σ ∂(volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h u
            (fun k i => g k i + t * Δ k i) (fun i => g₀ i + t * Δ₀ i) σ)) -
          (∫ σ, F σ ∂(volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h u
              (fun k i => g k i + t * Δ k i) (fun i => g₀ i + t * Δ₀ i) σ)) *
            ∫ σ, X σ ∂(volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h u
              (fun k i => g k i + t * Δ k i) (fun i => g₀ i + t * Δ₀ i) σ)) t := by
  intro X hX
  -- the model is the case `v k = g k / √N`, `a = h g₀` of the general ridge potential
  set v : Fin M → ℝ^N := fun k => WithLp.toLp 2 (fun i => (Real.sqrt N)⁻¹ * g k i) with hv
  set w : Fin M → ℝ^N := fun k => WithLp.toLp 2 (fun i => (Real.sqrt N)⁻¹ * Δ k i) with hw
  set a : ℝ^N := WithLp.toLp 2 (fun i => h * g₀ i) with ha
  set c' : ℝ^N := WithLp.toLp 2 (fun i => h * Δ₀ i) with hc'
  have hline : ∀ (r : ℝ) (k : Fin M) (σ : ℝ^N), ⟪v k + r • w k, σ⟫ =
      (Real.sqrt N)⁻¹ * ∑ i, (g k i + r * Δ k i) * σ i := fun r k σ => by
    rw [← EuclideanSpace.inner_toLp_const_mul_eq]
    congr 1
    ext i
    change (Real.sqrt N)⁻¹ * g k i + r * ((Real.sqrt N)⁻¹ * Δ k i) =
      (Real.sqrt N)⁻¹ * (g k i + r * Δ k i)
    ring
  have hH : ∀ r : ℝ, (fun σ : ℝ^N => -shcherbinaTirozziHamiltonian κ h u
        (fun k i => g k i + r * Δ k i) (fun i => g₀ i + r * Δ₀ i) σ) =
      fun σ => (∑ k, u k ⟪v k + r • w k, σ⟫) - κ * ‖σ‖ ^ 2 + ⟪a + r • c', σ⟫ := fun r => by
    funext σ
    have e : a + r • c' = WithLp.toLp 2 (fun i => h * (g₀ i + r * Δ₀ i)) := by
      ext i
      change h * g₀ i + r * (h * Δ₀ i) = h * (g₀ i + r * Δ₀ i)
      ring
    rw [neg_shcherbinaTirozziHamiltonian_eq, e]
    simp only [hline]
  have hXe : X = fun σ => (∑ k, deriv (u k) ⟪v k + t • w k, σ⟫ * ⟪w k, σ⟫) + ⟪c', σ⟫ := by
    funext σ
    have h1 : ∀ k, ⟪w k, σ⟫ = (Real.sqrt N)⁻¹ * ∑ i, Δ k i * σ i := fun k =>
      EuclideanSpace.inner_toLp_const_mul_eq _ _ _
    have h2 : ⟪c', σ⟫ = h * ∑ i, Δ₀ i * σ i := EuclideanSpace.inner_toLp_const_mul_eq _ _ _
    rw [hX]
    simp only [hline, h1, h2]
  simp only [hH]
  rw [hXe]
  simpa only [sub_zero] using hasDerivAt_integral_tilted_sum_comp_inner_line hκ hu hu0 hD
    (V := fun _ => 0) measurable_const (fun _ => le_rfl) v w a c' hF hFb t

/-- **The covariance bound behind Proposition 3.1.16.** For a centered `f ∈ L²(G)` and the
derivative `X` of `-H` in the disorder direction `(Δ, Δ₀)`,
`|⟨f X⟩| ≤ √(32 ⟨f²⟩ / κ) (D √(M / N) + |h| + D ‖g‖ ‖⟨σ⟩‖ / N) √(∑ Δ² + ∑ Δ₀²)`. -/
theorem abs_integral_mul_disorderDerivative_le {κ h : ℝ} (hκ : 0 < κ) {u : Fin M → ℝ → ℝ}
    (hu : ∀ k, ConcaveOn ℝ Set.univ (u k)) (hu0 : ∀ k x, u k x ≤ 0)
    {D : ℝ} (hD0 : 0 ≤ D) (hD1 : ∀ k x, |deriv (u k) x| ≤ D)
    (hD2 : ∀ k a b, |deriv (u k) a - deriv (u k) b| ≤ D * |a - b|)
    (hN : 1 ≤ N) (g Δ : Fin M → Fin N → ℝ) (g₀ Δ₀ : Fin N → ℝ)
    (G : Measure (ℝ^N))
    (hG : G = volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h u g g₀ σ)
    {f : ℝ^N → ℝ} (hf : MemLp f 2 G) (hf0 : ∫ σ, f σ ∂G = 0)
    (X : ℝ^N → ℝ)
    (hX : ∀ σ, X σ = (∑ k, deriv (u k) ((Real.sqrt N)⁻¹ * ∑ i, g k i * σ i) *
        ((Real.sqrt N)⁻¹ * ∑ i, Δ k i * σ i)) + h * ∑ i, Δ₀ i * σ i) :
    |∫ σ, f σ * X σ ∂G| ≤ Real.sqrt (32 / κ * ∫ σ, f σ ^ 2 ∂G) *
      (D * Real.sqrt (M / N) + |h| + D * ‖Matrix.of g‖ * ‖∫ σ, σ ∂G‖ / N) *
        Real.sqrt ((∑ k, ∑ i, Δ k i ^ 2) + ∑ i, Δ₀ i ^ 2) := by
  have hum := fun k => (hu k).measurable_of_univ
  have : IsProbabilityMeasure G := by
    rw [hG]; exact isProbabilityMeasure_shcherbinaTirozziGibbs hκ hum hu0 g g₀
  have hid : MemLp (fun σ : ℝ^N => σ) 2 G := by
    rw [hG]; exact memLp_id_shcherbinaTirozziGibbs hκ hum hu0 g g₀
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have key := abs_integral_mul_ridge_derivative_le (c := 32 / κ) (by positivity) hD0
    (ψ := fun k (σ : ℝ^N) => deriv (u k) ((√N)⁻¹ * ∑ i, g k i * σ i))
    (fun k => Measurable.aestronglyMeasurable (by fun_prop)) (fun k σ => hD1 k _)
    (fun k => WithLp.toLp 2 fun i => (√N)⁻¹ * Δ k i)
    (WithLp.toLp 2 fun i => h * Δ₀ i) hid
    (norm_integral_smul_sub_mean_shcherbinaTirozziGibbs_le hκ hu hu0 g g₀ G hG) hf hf0
    (norm_integral_smul_deriv_field_sub_mean_le hκ hu hu0 hD0 hD2 g g₀ G hG hf _ fun _ => rfl)
    (X := X) fun σ => by simp only [EuclideanSpace.inner_toLp_const_mul_eq, hX]
  refine key.trans ((mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)).trans_eq
    (mul_assoc _ _ _).symm)
  have hA : 0 ≤ ∑ k, ∑ i, Δ k i ^ 2 := by positivity
  have hA₀ : 0 ≤ ∑ i, Δ₀ i ^ 2 := by positivity
  have hv : √(∑ k, ‖(WithLp.toLp 2 fun i => (√N)⁻¹ * Δ k i : ℝ^N)‖ ^ 2) ≤
      (√N)⁻¹ * √((∑ k, ∑ i, Δ k i ^ 2) + ∑ i, Δ₀ i ^ 2) := by
    simp only [EuclideanSpace.real_norm_sq_eq, mul_pow, ← Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    gcongr
    exact le_add_of_nonneg_right hA₀
  have ha : ‖(WithLp.toLp 2 fun i => h * Δ₀ i : ℝ^N)‖ ≤
      |h| * √((∑ k, ∑ i, Δ k i ^ 2) + ∑ i, Δ₀ i ^ 2) := by
    simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    gcongr
    exact le_add_of_nonneg_left hA
  refine (add_le_add (mul_le_mul_of_nonneg_left hv (by positivity)) ha).trans_eq ?_
  rw [Fintype.card_fin, Real.sqrt_div M.cast_nonneg]
  simp only [div_eq_mul_inv, ← Real.inv_sqrt_mul_self hN0.le]
  ring

/-- The common computation behind the squares of the covariance bounds for the model and for its
cavity path: if `|I| ≤ √(32 F / κ) (a + D n β / ν) √δ` with `a ≤ a₀`, `F ≤ c B / ν²` and
`β² ≤ K B`, then `I² ≤ 64 c / κ₀ (a₀² + D² K) (B / ν² + B² n² / ν⁴) δ`. -/
theorem sq_le_of_abs_le_covariance_bound {I F δ a a₀ D n β K B c κ κ₀ ν : ℝ} (hκ₀ : 0 < κ₀)
    (hκ : κ₀ ≤ κ) (hF0 : 0 ≤ F) (hδ : 0 ≤ δ) (ha0 : 0 ≤ a) (ha : a ≤ a₀) (hc : 0 ≤ c)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hν : 0 < ν) (hF : F ≤ c * B / ν ^ 2) (hβ : β ^ 2 ≤ K * B)
    (hI : |I| ≤ √(32 / κ * F) * (a + D * n * β / ν) * √δ) :
    I ^ 2 ≤ 64 * c / κ₀ * (a₀ ^ 2 + D ^ 2 * K) * (B / ν ^ 2 + B ^ 2 * n ^ 2 / ν ^ 4) * δ := by
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  have h1 : I ^ 2 ≤ 32 / κ * F * (a + D * n * β / ν) ^ 2 * δ :=
    calc I ^ 2 = |I| ^ 2 := (sq_abs I).symm
      _ ≤ (√(32 / κ * F) * (a + D * n * β / ν) * √δ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hI 2
      _ = 32 / κ * F * (a + D * n * β / ν) ^ 2 * δ := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hδ]
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ hδ)
  have h2 : 32 / κ * F ≤ 32 / κ₀ * (c * B / ν ^ 2) :=
    mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hκ₀ hκ) hF hF0 (by positivity)
  have h3 : (a + D * n * β / ν) ^ 2 ≤ 2 * a₀ ^ 2 + 2 * (D ^ 2 * n ^ 2 * (K * B) / ν ^ 2) := by
    refine add_sq_le.trans ?_
    rw [mul_add, div_pow, mul_pow, mul_pow]
    gcongr
  refine (mul_le_mul h2 h3 (sq_nonneg _) (by positivity)).trans ?_
  have hexp : 32 / κ₀ * (c * B / ν ^ 2) * (2 * a₀ ^ 2 + 2 * (D ^ 2 * n ^ 2 * (K * B) / ν ^ 2)) =
      64 * c / κ₀ * (a₀ ^ 2 * (B / ν ^ 2) + D ^ 2 * K * (B ^ 2 * n ^ 2 / ν ^ 4)) := by ring
  rw [hexp, mul_assoc (64 * c / κ₀)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hP : 0 ≤ B / ν ^ 2 := by positivity
  have hQ : 0 ≤ B ^ 2 * n ^ 2 / ν ^ 4 := by positivity
  linarith [mul_nonneg (sq_nonneg a₀) hQ, mul_nonneg (mul_nonneg (sq_nonneg D) hK) hP]

/-- Quadratic growth of the self-overlap `n⁻¹ ‖σ‖²` for `n ≥ 1`. -/
theorem abs_inv_mul_norm_sq_le {E : Type*} [SeminormedAddCommGroup E] {n : ℝ} (hn : 1 ≤ n)
    (σ : E) : |n⁻¹ * ‖σ‖ ^ 2| ≤ 1 * (1 + ‖σ‖) ^ 2 := by
  have hn0 : 0 ≤ n⁻¹ := by positivity
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_mul (inv_le_one_of_one_le₀ hn) (pow_le_pow_left₀ (norm_nonneg _)
    (le_add_of_nonneg_left zero_le_one) 2) (sq_nonneg _) zero_le_one

/-- The second moment of `2 ν⁻¹ (⟪b, σ⟫ - ⟪b, b⟫)`, where `b` is the barycenter of `μ`, from
Maurey's inequality for the linear form `⟪b, ·⟫` and the bound `‖b‖² ≤ K B`. -/
theorem integral_sq_two_mul_inv_mul_inner_sub_self_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] {μ : Measure E}
    (hμ : Integrable (fun σ : E => σ) μ) {b : E} (hb : ∫ σ, σ ∂μ = b) {κ₀ κ K B ν : ℝ}
    (hκ₀ : 0 < κ₀) (hκ : κ₀ ≤ κ) (hν : 0 < ν) (hbB : ‖b‖ ^ 2 ≤ K * B)
    (h : ∫ σ, (⟪b, σ⟫ - ∫ τ, ⟪b, τ⟫ ∂μ) ^ (2 * 1) ∂μ ≤
      4 * (8 * (1 : ℕ) * ‖b‖ ^ 2 / κ) ^ 1) :
    ∫ σ, (2 * ν⁻¹ * (⟪b, σ⟫ - ⟪b, b⟫)) ^ 2 ∂μ ≤ 128 * K / κ₀ * B / ν ^ 2 := by
  rw [integral_inner hμ, hb] at h
  simp only [Nat.cast_one, mul_one, pow_one] at h
  simp only [mul_pow _ (⟪b, _⟫ - ⟪b, b⟫)]
  rw [integral_const_mul]
  have h2 : ‖b‖ ^ 2 / κ ≤ K * B / κ₀ :=
    div_le_div₀ ((sq_nonneg _).trans hbB) hbB hκ₀ hκ
  calc _ ≤ (2 * ν⁻¹) ^ 2 * (4 * (8 * ‖b‖ ^ 2 / κ)) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = 128 / ν ^ 2 * (‖b‖ ^ 2 / κ) := by field_simp; ring
    _ ≤ 128 / ν ^ 2 * (K * B / κ₀) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- For `M ≤ 10 ν`, the load factor in the covariance bounds is at most `4`. -/
theorem mul_sqrt_div_le_four_mul {D ν : ℝ} (hD : 0 ≤ D) (hν : 0 < ν) (hM : (M : ℝ) ≤ 10 * ν) :
    D * √(M / ν) ≤ 4 * D := by
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩) hD
  rw [div_le_iff₀ hν]
  linarith

/-- The square of the covariance bound for an observable whose centered version has second
moment of order `B / N²`. -/
private theorem sq_integral_mul_disorderDerivative_le {κ₀ κ h h₀ D c K₉ B : ℝ} (hκ₀ : 0 < κ₀)
    (hκ : κ₀ ≤ κ) (hh : |h| ≤ h₀) {u : Fin M → ℝ → ℝ} (hu : ∀ k, ConcaveOn ℝ Set.univ (u k))
    (hu0 : ∀ k x, u k x ≤ 0) (hD0 : 0 ≤ D) (hD1 : ∀ k x, |deriv (u k) x| ≤ D)
    (hD2 : ∀ k a b, |deriv (u k) a - deriv (u k) b| ≤ D * |a - b|) (hN : 1 ≤ N) (hM : M ≤ 10 * N)
    (g Δ : Fin M → Fin N → ℝ) (g₀ Δ₀ : Fin N → ℝ) (G : Measure (ℝ^N))
    (hG : G = volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h u g g₀ σ)
    {f : ℝ^N → ℝ} (hf : MemLp f 2 G) (hf0 : ∫ σ, f σ ∂G = 0)
    (hc : 0 ≤ c) (hK₉ : 0 ≤ K₉) (hB : 0 ≤ B) (hf2 : ∫ σ, f σ ^ 2 ∂G ≤ c * B / (N : ℝ) ^ 2)
    (hb : ‖∫ σ, σ ∂G‖ ^ 2 ≤ K₉ * B) (X : ℝ^N → ℝ)
    (hX : ∀ σ, X σ = (∑ k, deriv (u k) ((Real.sqrt N)⁻¹ * ∑ i, g k i * σ i) *
        ((Real.sqrt N)⁻¹ * ∑ i, Δ k i * σ i)) + h * ∑ i, Δ₀ i * σ i) :
    (∫ σ, f σ * X σ ∂G) ^ 2 ≤
      64 * c / κ₀ * ((4 * D + h₀) ^ 2 + D ^ 2 * K₉) *
        (B / (N : ℝ) ^ 2 + B ^ 2 * ‖Matrix.of g‖ ^ 2 / (N : ℝ) ^ 4) *
          ((∑ k, ∑ i, Δ k i ^ 2) + ∑ i, Δ₀ i ^ 2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h4 := mul_sqrt_div_le_four_mul hD0 hN0 (M := M) (by exact_mod_cast hM)
  exact sq_le_of_abs_le_covariance_bound hκ₀ hκ (integral_nonneg fun _ => sq_nonneg _)
    (by positivity) (by positivity) (by linarith) hc hK₉ hB hN0
    hf2 hb (abs_integral_mul_disorderDerivative_le (hκ₀.trans_le hκ) hu hu0 hD0 hD1 hD2 hN g
      Δ g₀ Δ₀ G hG hf hf0 X hX)

/-- The derivative of `-H` in a direction of the disorder is square integrable under any
probability measure with a square integrable configuration. -/
private theorem memLp_disorderDerivative {u : Fin M → ℝ → ℝ} {D : ℝ}
    (hD : ∀ k x, |deriv (u k) x| ≤ D) (g Δ : Fin M → Fin N → ℝ)
    (Δ₀ : Fin N → ℝ) (h : ℝ) (G : Measure (ℝ^N))
    (hid : MemLp (fun σ : ℝ^N => σ) 2 G)
    (X : ℝ^N → ℝ)
    (hX : ∀ σ, X σ = (∑ k, deriv (u k) ((Real.sqrt N)⁻¹ * ∑ i, g k i * σ i) *
        ((Real.sqrt N)⁻¹ * ∑ i, Δ k i * σ i)) + h * ∑ i, Δ₀ i * σ i) :
    MemLp X 2 G := by
  have hlin : ∀ a : Fin N → ℝ, ∀ c : ℝ,
      MemLp (fun σ : ℝ^N => c * ∑ i, a i * σ i) 2 G := fun a c => by
    have h1 := hid.const_inner (𝕜 := ℝ)
      (WithLp.toLp 2 (fun i => c * a i) : ℝ^N)
    simpa only [EuclideanSpace.inner_toLp_const_mul_eq] using h1
  have hfield : ∀ k : Fin M, Measurable fun σ : ℝ^N =>
      deriv (u k) ((Real.sqrt N)⁻¹ * ∑ i, g k i * σ i) := fun k =>
    (measurable_deriv (u k)).comp ((Finset.measurable_sum _ fun i _ =>
      ((PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) i).measurable).const_mul _).const_mul _)
  have hsum : MemLp (fun σ : ℝ^N =>
      ∑ k, deriv (u k) ((Real.sqrt N)⁻¹ * ∑ i, g k i * σ i) *
        ((Real.sqrt N)⁻¹ * ∑ i, Δ k i * σ i)) 2 G := by
    refine memLp_finsetSum _ fun k _ => (hlin (Δ k) (Real.sqrt N)⁻¹).of_le_mul (c := D)
      ((hfield k).aestronglyMeasurable.mul
        (hlin (Δ k) (Real.sqrt N)⁻¹).aestronglyMeasurable)
      (ae_of_all _ fun σ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hD k _) (norm_nonneg _)
  have e : X = fun σ => (∑ k, deriv (u k) ((Real.sqrt N)⁻¹ * ∑ i, g k i * σ i) *
      ((Real.sqrt N)⁻¹ * ∑ i, Δ k i * σ i)) + h * ∑ i, Δ₀ i * σ i := funext hX
  rw [e]
  exact hsum.add (hlin Δ₀ h)

/-- **Proposition 3.1.16 for `R_{1,1}`:** along every line of the disorder, the derivative `d` of
`⟨R_{1,1}⟩` satisfies `d² ≤ K (B^* / N² + B^{*2} ‖g‖² / N⁴) ‖(Δ, Δ₀)‖²`. -/
theorem exists_hasDerivAt_integral_shcherbinaTirozzi_selfOverlap_line (κ₀ h₀ D : ℝ)
    (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) (κ h : ℝ) (u : Fin M → ℝ → ℝ) (g Δ : Fin M → Fin N → ℝ)
      (g₀ Δ₀ : Fin N → ℝ), κ₀ ≤ κ → |h| ≤ h₀ → M ≤ 10 * N → 1 ≤ N →
      (∀ k, ConcaveOn ℝ Set.univ (u k)) → (∀ k x, u k x ≤ 0) → (∀ k x, -D * (1 + |x|) ≤ u k x) →
      (∀ k, Differentiable ℝ (u k)) → (∀ k x, |deriv (u k) x| ≤ D) →
      (∀ k a b, |deriv (u k) a - deriv (u k) b| ≤ D * |a - b|) →
      ∃ d : ℝ, HasDerivAt (fun t => ∫ σ, (N : ℝ)⁻¹ * ‖σ‖ ^ 2
            ∂(volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h u
              (fun k i => g k i + t * Δ k i) (fun i => g₀ i + t * Δ₀ i) σ)) d 0 ∧
        d ^ 2 ≤ K * ((N + Real.sqrt (∑ k, ∑ i, g k i ^ 2) + ∑ i, g₀ i ^ 2) / (N : ℝ) ^ 2 +
            (N + Real.sqrt (∑ k, ∑ i, g k i ^ 2) + ∑ i, g₀ i ^ 2) ^ 2 * ‖Matrix.of g‖ ^ 2 /
              (N : ℝ) ^ 4) * ((∑ k, ∑ i, Δ k i ^ 2) + ∑ i, Δ₀ i ^ 2) := by
  obtain ⟨K₁₁, hK₁₁, h335⟩ :=
    exists_integral_shcherbinaTirozzi_selfOverlap_sub_mean_pow_le κ₀ h₀ |D| hκ₀
  obtain ⟨K₉, hK₉, h319⟩ := exists_integral_sq_norm_pow_shcherbinaTirozziGibbs_le κ₀ h₀ |D| hκ₀
  refine ⟨64 * K₁₁ / κ₀ * ((4 * |D| + h₀) ^ 2 + |D| ^ 2 * K₉), by positivity,
    fun N M κ h u g Δ g₀ Δ₀ hκ hh hM hN hu hu0 hD hud hD1 hD2 => ?_⟩
  replace hD (k x) : -|D| * (1 + |x|) ≤ u k x := (mul_le_mul_of_nonneg_right
    (neg_le_neg (le_abs_self D)) (by positivity)).trans (hD k x)
  replace hD1 (k x) : |deriv (u k) x| ≤ |D| := (hD1 k x).trans (le_abs_self D)
  replace hD2 (k a b) : |deriv (u k) a - deriv (u k) b| ≤ |D| * |a - b| :=
    (hD2 k a b).trans (mul_le_mul_of_nonneg_right (le_abs_self D) (abs_nonneg _))
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  have hum := fun k => (hu k).measurable_of_univ
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set G := volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h u g g₀ σ with hG
  have : IsProbabilityMeasure G :=
    isProbabilityMeasure_shcherbinaTirozziGibbs hκ0 hum hu0 g g₀
  have hid : MemLp (fun σ : ℝ^N => σ) 2 G :=
    memLp_id_shcherbinaTirozziGibbs hκ0 hum hu0 g g₀
  set B : ℝ := N + Real.sqrt (∑ k, ∑ i, g k i ^ 2) + ∑ i, g₀ i ^ 2 with hB
  have hB0 : 0 ≤ B := add_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  set F : ℝ^N → ℝ := fun σ => (N : ℝ)⁻¹ * ‖σ‖ ^ 2 with hF
  have hFm : Measurable F := by fun_prop
  set X : ℝ^N → ℝ := fun σ =>
    (∑ k, deriv (u k) ((Real.sqrt N)⁻¹ * ∑ i, g k i * σ i) *
      ((Real.sqrt N)⁻¹ * ∑ i, Δ k i * σ i)) + h * ∑ i, Δ₀ i * σ i with hX
  have hder := hasDerivAt_integral_shcherbinaTirozziGibbs_line (h := h) hκ0 hud hu0 hD1 g Δ g₀ Δ₀
    hFm (abs_inv_mul_norm_sq_le hN1) 0 X fun σ => by simp [hX]
  simp only [zero_mul, add_zero, ← hG] at hder
  refine ⟨_, hder, ?_⟩
  have hFL : MemLp F 2 G := memLp_const_mul_norm_sq hid.aestronglyMeasurable
    (h319 N M 2 κ h u g g₀ hκ hh hM (by omega) hum hu0 hD).1 _
  have hXL := memLp_disorderDerivative hD1 g Δ Δ₀ h G hid X fun σ => rfl
  set f : ℝ^N → ℝ := fun σ => F σ - ∫ τ, F τ ∂G with hf
  have hfL : MemLp f 2 G := hFL.sub (memLp_const _)
  have hf0 : ∫ σ, f σ ∂G = 0 := by
    rw [hf, integral_sub_const_of_isProbabilityMeasure _ _ _ (hFL.integrable one_le_two), sub_self]
  have hf2 : ∫ σ, f σ ^ 2 ∂G ≤ K₁₁ * B / (N : ℝ) ^ 2 := by
    have h1 := (h335 N M 1 κ h u g g₀ hκ hh hM hN hu hu0 hD G hG).2
    simpa only [mul_one, pow_one, Nat.cast_one] using h1
  have hbary : ‖∫ σ, σ ∂G‖ ^ 2 ≤ K₉ * B := by
    refine (sq_norm_integral_le_integral_sq_norm hid).trans ?_
    have h1 := (h319 N M 1 κ h u g g₀ hκ hh hM (by omega) hum hu0 hD).2
    rw [← hG] at h1
    simpa only [mul_one, pow_one] using h1
  rw [integral_mul_sub_const_mul_integral (hFL.integrable_mul hXL) (hXL.integrable one_le_two)]
  exact sq_integral_mul_disorderDerivative_le hκ₀ hκ hh hu hu0
    (abs_nonneg D) hD1 hD2 hN hM g Δ g₀ Δ₀
    G hG hfL hf0 hK₁₁ hK₉ hB0 hf2 hbary X fun σ => rfl

/-- **Proposition 3.1.16 for `R_{1,2}`:** along every line of the disorder, the derivative `d` of
`⟨R_{1,2}⟩` satisfies `d² ≤ K (B^* / N² + B^{*2} ‖g‖² / N⁴) ‖(Δ, Δ₀)‖²`. -/
theorem exists_hasDerivAt_integral_shcherbinaTirozzi_overlap_line (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) (κ h : ℝ) (u : Fin M → ℝ → ℝ) (g Δ : Fin M → Fin N → ℝ)
      (g₀ Δ₀ : Fin N → ℝ), κ₀ ≤ κ → |h| ≤ h₀ → M ≤ 10 * N → 1 ≤ N →
      (∀ k, ConcaveOn ℝ Set.univ (u k)) → (∀ k x, u k x ≤ 0) → (∀ k x, -D * (1 + |x|) ≤ u k x) →
      (∀ k, Differentiable ℝ (u k)) → (∀ k x, |deriv (u k) x| ≤ D) →
      (∀ k a b, |deriv (u k) a - deriv (u k) b| ≤ D * |a - b|) →
      ∀ G : ℝ → Measure (ℝ^N),
      (∀ t, G t = volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h u
        (fun k i => g k i + t * Δ k i) (fun i => g₀ i + t * Δ₀ i) σ) →
      ∃ d : ℝ, HasDerivAt (fun t => ∫ p, (N : ℝ)⁻¹ * ⟪p.1, p.2⟫ ∂((G t).prod (G t))) d 0 ∧
        d ^ 2 ≤ K * ((N + Real.sqrt (∑ k, ∑ i, g k i ^ 2) + ∑ i, g₀ i ^ 2) / (N : ℝ) ^ 2 +
            (N + Real.sqrt (∑ k, ∑ i, g k i ^ 2) + ∑ i, g₀ i ^ 2) ^ 2 * ‖Matrix.of g‖ ^ 2 /
              (N : ℝ) ^ 4) * ((∑ k, ∑ i, Δ k i ^ 2) + ∑ i, Δ₀ i ^ 2) := by
  obtain ⟨K₉, hK₉, h319⟩ := exists_integral_sq_norm_pow_shcherbinaTirozziGibbs_le κ₀ h₀ |D| hκ₀
  refine ⟨64 * (128 * K₉ / κ₀) / κ₀ * ((4 * |D| + h₀) ^ 2 + |D| ^ 2 * K₉), by positivity,
    fun N M κ h u g Δ g₀ Δ₀ hκ hh hM hN hu hu0 hD hud hD1 hD2 G hGt => ?_⟩
  replace hD (k x) : -|D| * (1 + |x|) ≤ u k x := (mul_le_mul_of_nonneg_right
    (neg_le_neg (le_abs_self D)) (by positivity)).trans (hD k x)
  replace hD1 (k x) : |deriv (u k) x| ≤ |D| := (hD1 k x).trans (le_abs_self D)
  replace hD2 (k a b) : |deriv (u k) a - deriv (u k) b| ≤ |D| * |a - b| :=
    (hD2 k a b).trans (mul_le_mul_of_nonneg_right (le_abs_self D) (abs_nonneg _))
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  have hum := fun k => (hu k).measurable_of_univ
  have hG : G 0 = volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h u g g₀ σ := by
    rw [hGt 0]
    simp
  have hprob : ∀ t, IsProbabilityMeasure (G t) := fun t => by
    rw [hGt t]; exact isProbabilityMeasure_shcherbinaTirozziGibbs hκ0 hum hu0 _ _
  have hidt : ∀ t, MemLp (fun σ : ℝ^N => σ) 2 (G t) := fun t => by
    rw [hGt t]; exact memLp_id_shcherbinaTirozziGibbs hκ0 hum hu0 _ _
  have hid := hidt 0
  set B : ℝ := N + Real.sqrt (∑ k, ∑ i, g k i ^ 2) + ∑ i, g₀ i ^ 2 with hB
  have hB0 : 0 ≤ B := add_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  set b : ℝ^N := ∫ σ, σ ∂(G 0) with hb
  set X : ℝ^N → ℝ := fun σ =>
    (∑ k, deriv (u k) ((Real.sqrt N)⁻¹ * ∑ i, g k i * σ i) *
      ((Real.sqrt N)⁻¹ * ∑ i, Δ k i * σ i)) + h * ∑ i, Δ₀ i * σ i with hX
  have hXL := memLp_disorderDerivative hD1 g Δ Δ₀ h (G 0) hid X fun σ => rfl
  have hcoord (i : Fin N) : HasDerivAt (fun t => ∫ σ, σ i ∂(G t))
      ((∫ σ, σ i * X σ ∂(G 0)) - (∫ σ, σ i ∂(G 0)) * ∫ σ, X σ ∂(G 0)) 0 := by
    have hbound (σ : ℝ^N) : |σ i| ≤ 1 * (1 + ‖σ‖) ^ 1 := by
      rw [one_mul, pow_one]
      exact (PiLp.norm_apply_le σ i).trans (le_add_of_nonneg_left zero_le_one)
    have h := hasDerivAt_integral_shcherbinaTirozziGibbs_line (h := h) hκ0 hud hu0 hD1 g Δ g₀ Δ₀
      (F := fun σ => σ i) (by fun_prop) hbound 0 X fun σ => by simp [hX]
    simpa only [← hGt] using h
  refine ⟨_, hasDerivAt_integral_inner_prod_self_of_coord (fun t => (hidt t).integrable one_le_two)
    (hXL.integrable one_le_two) (memLp_one_iff_integrable.1 (hXL.smul hid)) hcoord _, ?_⟩
  have hbary : ‖b‖ ^ 2 ≤ K₉ * B := by
    refine (sq_norm_integral_le_integral_sq_norm hid).trans ?_
    have h1 := (h319 N M 1 κ h u g g₀ hκ hh hM (by omega) hum hu0 hD).2
    rw [← hG] at h1
    simpa only [mul_one, pow_one] using h1
  have hf2 := integral_sq_two_mul_inv_mul_inner_sub_self_le (hid.integrable one_le_two) hb.symm
    hκ₀ hκ (ν := N) (by exact_mod_cast hN) hbary (by
      rw [hG]
      exact (integral_sub_integral_pow_shcherbinaTirozziGibbs_le hκ0 hu hu0 g g₀ (norm_nonneg b)
        (fun x y => by rw [← inner_sub_right]; exact abs_real_inner_le_norm _ _) 1).2)
  exact sq_integral_mul_disorderDerivative_le hκ₀ hκ hh hu hu0 (abs_nonneg D) hD1 hD2 hN hM
    g Δ g₀ Δ₀ (G 0) hG (memLp_const_mul_inner_sub_self hid b _)
    (integral_const_mul_inner_sub_self (hid.integrable one_le_two) hb.symm _) (by positivity)
    hK₉ hB0 hf2 hbary X fun σ => rfl

end SpinGlasses

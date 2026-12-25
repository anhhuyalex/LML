/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Second-moment matrices and covariances of random vectors

For a random vector `x : Ω → p → ℝ` with square-integrable coordinates and second-moment matrix
`Γ j k = E[x_j x_k]`:

* `ProbabilityTheory.integral_inner_apply_self_eq_trace`: `E ⟪x, A x⟫ = Tr (A Γ)` in a
  finite-dimensional inner product space;
* `ProbabilityTheory.integral_dotProduct_mulVec_self`: `E[xᵀ S x] = Tr (S Γ)`;
* `ProbabilityTheory.integral_dotProduct_mul_dotProduct`: `E[(x ⬝ a)(x ⬝ b)] = a ⬝ Γ b`;
* `ProbabilityTheory.mulVec_eq_zero_iff_of_integral_mul`: `Γ v = 0` iff `x ⬝ v = 0` a.e.;
* `ProbabilityTheory.integral_smul_apply_eq_apply_integral_smul_sub_add`: centring a weighted
  integral of a linear image of a square-integrable vector;
* `ProbabilityTheory.norm_integral_smul_sub_le_of_integral_dual_sq_le`: if every continuous
  linear form `φ` of `F - m` has second moment at most `C ‖φ‖²`, then
  `‖∫ f • (F - m)‖ ≤ √(C ∫ f²)`.

They reduce every bilinear second-moment computation to the coordinate covariances (used for the
double-descent risk decompositions and for Gaussian matrix forms).
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory
open scoped Matrix

/-- **Quadratic forms of a square-integrable random vector integrate against its second-moment
operator,** coordinate free: if `E[⟪a, X⟫ ⟪b, X⟫] = ⟪a, Γ b⟫` then `E[⟪X, S X⟫] = tr (S Γ)`. -/
theorem integral_inner_apply_self_eq_trace {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Ω → E}
    (hX : MemLp X 2 μ) (Γ S : E →ₗ[ℝ] E)
    (hΓ : ∀ a b, ∫ ω, inner ℝ a (X ω) * inner ℝ b (X ω) ∂μ = inner ℝ a (Γ b)) :
    ∫ ω, inner ℝ (X ω) (S (X ω)) ∂μ = LinearMap.trace ℝ E (S ∘ₗ Γ) := by
  set e := stdOrthonormalBasis ℝ E
  have hexp : ∀ ω, inner ℝ (X ω) (S (X ω)) =
      ∑ i, inner ℝ (e i) (X ω) * inner ℝ (S (e i)) (X ω) := fun ω => by
    rw [← LinearMap.adjoint_inner_left, ← e.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.adjoint_inner_left, real_inner_comm (S (e i)), mul_comm]
  have hint : ∀ i, Integrable (fun ω => inner ℝ (e i) (X ω) * inner ℝ (S (e i)) (X ω)) μ :=
    fun i => (hX.const_inner (𝕜 := ℝ) (e i)).integrable_mul (hX.const_inner (𝕜 := ℝ) (S (e i)))
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ => hint i, LinearMap.trace_comp_comm',
    LinearMap.trace_eq_sum_inner _ e]
  exact Finset.sum_congr rfl fun i _ => by rw [hΓ]; rfl

variable {Ω p : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype p]

/-- Quadratic forms of a square-integrable random vector integrate against its second-moment
matrix. -/
theorem integral_dotProduct_mulVec_self (x : Ω → p → ℝ) (hx : ∀ j, MemLp (fun ω => x ω j) 2 μ)
    (Γ : Matrix p p ℝ) (hΓ : ∀ j k, ∫ ω, x ω j * x ω k ∂μ = Γ j k) (S : Matrix p p ℝ) :
    ∫ ω, x ω ⬝ᵥ (S *ᵥ x ω) ∂μ = Matrix.trace (S * Γ) := by
  classical
  set X : Ω → EuclideanSpace ℝ p := fun ω => WithLp.toLp 2 (x ω)
  have hX : MemLp X 2 μ := memLp_piLp_iff.2 hx
  have hinner : ∀ a b : p → ℝ,
      inner ℝ (WithLp.toLp 2 a) (WithLp.toLp 2 b) = ∑ j, a j * b j := fun a b => by
    simp [PiLp.inner_apply, mul_comm]
  have hquad : ∀ a b : EuclideanSpace ℝ p,
      ∫ ω, inner ℝ a (X ω) * inner ℝ b (X ω) ∂μ =
        inner ℝ a (Matrix.toEuclideanLin Γ b) := fun a b => by
    have hpt : ∀ ω, inner ℝ a (X ω) * inner ℝ b (X ω) =
        ∑ j, ∑ k, (a j * b k) * (x ω j * x ω k) := fun ω => by
      have h1 : inner ℝ a (X ω) = ∑ j, a j * x ω j := hinner a.ofLp (x ω)
      have h2 : inner ℝ b (X ω) = ∑ k, b k * x ω k := hinner b.ofLp (x ω)
      rw [h1, h2, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    have hint : ∀ j k, Integrable (fun ω => (a j * b k) * (x ω j * x ω k)) μ := fun j k =>
      ((hx j).integrable_mul (hx k)).const_mul _
    have h3 : inner ℝ a (Matrix.toEuclideanLin Γ b) = ∑ j, a j * ∑ k, Γ j k * b k :=
      hinner a.ofLp (Γ *ᵥ b.ofLp)
    simp_rw [hpt]
    rw [h3, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => hint j k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, hΓ]
    ring
  have h := integral_inner_apply_self_eq_trace hX (Matrix.toEuclideanLin Γ)
    (Matrix.toEuclideanLin S) hquad
  have hL : ∀ ω, inner ℝ (X ω) (Matrix.toEuclideanLin S (X ω)) = x ω ⬝ᵥ (S *ᵥ x ω) :=
    fun ω => hinner (x ω) (S *ᵥ x ω)
  simp_rw [hL] at h
  have hcomp : Matrix.toEuclideanLin S ∘ₗ Matrix.toEuclideanLin Γ =
      Matrix.toEuclideanLin (S * Γ) := by
    ext v : 1
    exact congrArg (WithLp.toLp 2) (Matrix.mulVec_mulVec v.ofLp S Γ)
  rw [h, hcomp, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun p ℝ).toBasis,
    LinearMap.toMatrix_toLin]

/-- Bilinear second-moment identity: `E[(x ⬝ a)(x ⬝ b)] = a ⬝ Γ b`. -/
theorem integral_dotProduct_mul_dotProduct (x : Ω → p → ℝ) (hx : ∀ j, MemLp (fun ω => x ω j) 2 μ)
    (Γ : Matrix p p ℝ) (hΓ : ∀ j k, ∫ ω, x ω j * x ω k ∂μ = Γ j k) (a b : p → ℝ) :
    ∫ ω, (x ω ⬝ᵥ a) * (x ω ⬝ᵥ b) ∂μ = a ⬝ᵥ (Γ *ᵥ b) := by
  have h := integral_dotProduct_mulVec_self x hx Γ hΓ (Matrix.vecMulVec b a)
  have hpt : ∀ ω, x ω ⬝ᵥ (Matrix.vecMulVec b a *ᵥ x ω) = (x ω ⬝ᵥ a) * (x ω ⬝ᵥ b) := fun ω => by
    rw [Matrix.vecMulVec_mulVec]
    simp [dotProduct_comm]
  simp_rw [hpt] at h
  rw [h, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, Matrix.dotProduct_mulVec, dotProduct_comm]

/-- **The kernel of a second-moment matrix** consists of the directions `v` with `x ⬝ v = 0`
almost everywhere. -/
theorem mulVec_eq_zero_iff_of_integral_mul (x : Ω → p → ℝ) (hx : ∀ j, MemLp (fun ω => x ω j) 2 μ)
    (Γ : Matrix p p ℝ) (hΓ : ∀ j k, ∫ ω, x ω j * x ω k ∂μ = Γ j k) (v : p → ℝ) :
    Γ *ᵥ v = 0 ↔ ∀ᵐ ω ∂μ, x ω ⬝ᵥ v = 0 := by
  have hsq (a : p → ℝ) : a ⬝ᵥ (Γ *ᵥ a) = ∫ ω, (x ω ⬝ᵥ a) ^ 2 ∂μ := by
    simp_rw [← integral_dotProduct_mul_dotProduct x hx Γ hΓ, ← sq]
  have hΓpsd : Γ.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun i j => ?_)
      fun a => ?_
    · rw [star_trivial, ← hΓ, ← hΓ]
      simp only [mul_comm]
    · rw [star_trivial, hsq]
      exact integral_nonneg fun ω => sq_nonneg _
  have hint : Integrable (fun ω => (x ω ⬝ᵥ v) ^ 2) μ :=
    (memLp_finsetSum _ fun j _ => (hx j).mul_const (v j)).integrable_sq
  rw [← hΓpsd.dotProduct_mulVec_zero_iff, star_trivial, hsq,
    integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hint]
  exact Filter.eventually_congr (ae_of_all _ fun ω => by simp)

/-- **Centring a weighted integral.** For `a, X ∈ L²`, a continuous linear map `ℓ` and any
vector `b`, `∫ a • ℓ X = ℓ (∫ a • (X - b)) + (∫ a) • ℓ b`, with integrability of the left-hand
side. -/
theorem integral_smul_apply_eq_apply_integral_smul_sub_add {Ω V W : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {a : Ω → ℝ}
    (ha : MemLp a 2 μ) {X : Ω → V} (hX : MemLp X 2 μ) (ℓ : V →L[ℝ] W) (b : V) :
    Integrable (fun ω => a ω • ℓ (X ω)) μ ∧
      ∫ ω, a ω • ℓ (X ω) ∂μ = ℓ (∫ ω, a ω • (X ω - b) ∂μ) + (∫ ω, a ω ∂μ) • ℓ b := by
  have haX : Integrable (fun ω => a ω • X ω) μ :=
    memLp_one_iff_integrable.1 (ha.smul hX (p := 2) (q := 2) (r := 1))
  have hab : Integrable (fun ω => a ω • b) μ := (ha.integrable one_le_two).smul_const b
  have e : (fun ω => a ω • ℓ (X ω)) = fun ω => ℓ (a ω • X ω) := by
    funext ω
    rw [map_smul]
  have e' : (fun ω => a ω • (X ω - b)) = fun ω => a ω • X ω - a ω • b := by
    funext ω
    exact smul_sub _ _ _
  refine ⟨e ▸ ℓ.integrable_comp haX, ?_⟩
  rw [e, ℓ.integral_comp_comm haX, e', integral_sub haX hab, integral_smul_const, map_sub,
    map_smul, sub_add_cancel]

/-- **Covariance control in norm.** Let `F` take values in a real Banach space and `m` be a
vector. If `∫ φ (F - m)² ≤ C ‖φ‖²` for every continuous linear form `φ`, then every `f ∈ L²`
satisfies `‖∫ f • (F - m)‖ ≤ √(C ∫ f²)`. No finiteness of the measure and no completeness of the
normed space is needed (the Bochner integral vanishes in an incomplete space). -/
theorem norm_integral_smul_sub_le_of_integral_dual_sq_le {Ω V : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Ω → V} {m : V} {f : Ω → ℝ} (hf : MemLp f 2 μ) (hF : MemLp (fun ω => F ω - m) 2 μ)
    {C : ℝ} (hC : ∀ φ : StrongDual ℝ V, ∫ ω, φ (F ω - m) ^ 2 ∂μ ≤ C * ‖φ‖ ^ 2) :
    ‖∫ ω, f ω • (F ω - m) ∂μ‖ ≤ Real.sqrt (C * ∫ ω, f ω ^ 2 ∂μ) := by
  by_cases hV : CompleteSpace V
  swap
  · simp only [integral_of_not_completeSpace hV, norm_zero]
    exact Real.sqrt_nonneg _
  have hint : Integrable (fun ω => f ω • (F ω - m)) μ :=
    memLp_one_iff_integrable.1 (hf.smul hF (p := 2) (q := 2) (r := 1))
  refine NormedSpace.norm_le_dual_bound ℝ _ (Real.sqrt_nonneg _) fun φ => ?_
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := f) (g := fun ω => φ (F ω - m))
    Real.HolderConjugate.two_two (by rwa [ENNReal.ofReal_ofNat])
    (by rw [ENNReal.ofReal_ofNat]; exact φ.comp_memLp' hF)
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← Real.sqrt_eq_rpow, ← abs_mul] at h
  have e : φ (∫ ω, f ω • (F ω - m) ∂μ) = ∫ ω, f ω * φ (F ω - m) ∂μ := by
    rw [← φ.integral_comp_comm hint]
    simp only [map_smul, smul_eq_mul]
  rw [e, Real.norm_eq_abs]
  refine (abs_integral_le_integral_abs.trans h).trans ?_
  have hf0 : 0 ≤ ∫ ω, f ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hC φ)) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul' C hf0]
  ring

end ProbabilityTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import TauCeti.Analysis.InnerProductSpace.SingularValues.Least
public import TauCeti.Analysis.Normed.Module.CoveringNumber
public import TauCeti.MeasureTheory.Function.L1Space.Integrable
public import TauCeti.Probability.Distributions.Chi.Gaussian
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Gordon
public import TauCeti.Probability.RandomMatrices.Ginibre.OperatorNorm

/-!
# The expected smallest singular value of a Gaussian matrix

For an `m × n` matrix `G` with independent standard Gaussian entries and `1 ≤ n ≤ m`,
`√m - √n ≤ 𝔼 σ_min(G)` (Davidson and Szarek).  This is the counterpart of
`TauCeti.Probability.integral_l2_opNorm_toMatrix_le`, `𝔼 ‖G‖ ≤ √m + √n`, and follows from Gordon's
inequality applied on finite nets of the two unit spheres: the process `⟪v, G u⟫ + γ` dominates
`⟪u, g⟫ + ⟪v, h⟫` in the sense of min-max.

## Main results

* `TauCeti.Probability.integral_norm_sub_integral_norm_le_integral_minimalStretch`:
  `𝔼 ‖h‖ - 𝔼 ‖g‖ ≤ 𝔼 σ_min(G)` for standard Gaussian vectors `h` of `ℝᵐ`, `g` of `ℝⁿ`.
* `TauCeti.Probability.sqrt_card_sub_sqrt_card_le_integral_minimalStretch`:
  `√m - √n ≤ 𝔼 σ_min(G)`.

## References

* K. R. Davidson and S. J. Szarek, *Local operator theory, random matrices and Banach spaces*,
  Handbook of the Geometry of Banach Spaces, vol. 1, 2001, Theorem II.13.
* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018, Exercise 7.3.4.
* S. Mei, *Mean field asymptotics in high-dimensional statistics*, STAT 260 lecture notes,
  UC Berkeley, 2021, Lecture 14.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Finset
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace NNReal

namespace TauCeti.Probability

open EuclideanSpace

variable {ι κ m n : Type*} [Fintype ι] [Fintype κ] [Fintype m] [Fintype n]

/-- Restricting a standard Gaussian vector to some of its coordinates gives a standard Gaussian
vector. -/
private theorem measurePreserving_restrict_stdGaussian {e : ι → κ} (he : Function.Injective e) :
    MeasurePreserving (fun z : EuclideanSpace ℝ κ => WithLp.toLp 2 fun i => z (e i))
      (stdGaussian (EuclideanSpace ℝ κ)) (stdGaussian (EuclideanSpace ℝ ι)) := by
  classical
  set Q : Matrix ι κ ℝ := Matrix.of fun i k => if e i = k then 1 else 0
  have hQ : Q * Q.transpose = 1 := by
    ext i j
    simp [Q, Matrix.mul_apply, Matrix.one_apply, he.eq_iff, eq_comm]
  have hQz (z : EuclideanSpace ℝ κ) : Q.toEuclideanLin z = WithLp.toLp 2 fun i => z (e i) := by
    ext i
    simp [Q, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hm : Measurable fun z : EuclideanSpace ℝ κ => WithLp.toLp 2 fun i => z (e i) := by
    fun_prop
  have : IsProbabilityMeasure ((stdGaussian (EuclideanSpace ℝ κ)).map
      fun z => WithLp.toLp 2 fun i => z (e i)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine ⟨hm, Measure.ext fun t ht => ?_⟩
  have h := Matrix.integral_comp_toEuclideanLin_stdGaussian Q (f := t.indicator fun _ => (1 : ℝ))
    (measurable_const.indicator ht).aestronglyMeasurable
  rw [hQ, multivariateGaussian_zero_one] at h
  simp only [hQz] at h
  rw [← integral_map hm.aemeasurable (measurable_const.indicator ht).aestronglyMeasurable,
    integral_indicator_const _ ht, integral_indicator_const _ ht] at h
  simp only [smul_eq_mul, mul_one] at h
  exact (measureReal_eq_measureReal_iff).1 h

/-- A vector of the unit ball net almost attains the norm of `h`. -/
private theorem exists_mem_cover_one_sub_mul_norm_le_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Finset E} {η : ℝ≥0}
    (hP : IsCover η (sphere (0 : E) 1) P) (hPne : P.Nonempty) (h : E) :
    ∃ v ∈ P, (1 - (η : ℝ)) * ‖h‖ ≤ ⟪v, h⟫ := by
  by_cases hh : h = 0
  · obtain ⟨v, hv⟩ := hPne
    exact ⟨v, hv, by simp [hh]⟩
  have hn : ‖h‖ ≠ 0 := norm_ne_zero_iff.2 hh
  have hmem : ‖h‖⁻¹ • h ∈ sphere (0 : E) 1 := by simp [norm_smul, hn]
  obtain ⟨v, hv, hd⟩ := hP.subset_iUnion_closedBall hmem |> Set.mem_iUnion₂.1
  refine ⟨v, hv, ?_⟩
  rw [mem_closedBall, dist_eq_norm] at hd
  have h1 : ⟪‖h‖⁻¹ • h, h⟫ = ‖h‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have h2 := (real_inner_le_norm (‖h‖⁻¹ • h - v) h).trans
    (mul_le_mul_of_nonneg_right hd (norm_nonneg h))
  rw [inner_sub_left, h1] at h2
  linarith

/-- **Gordon's comparison on nets.**  For finitely many unit vectors `u i ∈ ℝⁿ` (the rows of the
min-max) and `v j ∈ ℝᵐ`, the expected min-max of `⟪u i, g⟫ + ⟪v j, h⟫` is at most that of
`⟪v j, G u i⟫ + γ`. -/
private theorem integral_inf'_sup'_le [DecidableEq n] [Nonempty ι] [Nonempty κ]
    (u : ι → EuclideanSpace ℝ n) (v : κ → EuclideanSpace ℝ m)
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1) :
    ∫ z, univ.inf' univ_nonempty (fun i => univ.sup' univ_nonempty fun j =>
          ⟪u i, WithLp.toLp 2 fun a => z (.inl a)⟫ + ⟪v j, WithLp.toLp 2 fun b => z (.inr b)⟫)
        ∂stdGaussian (EuclideanSpace ℝ (n ⊕ m)) ≤
      ∫ z, univ.inf' univ_nonempty (fun i => univ.sup' univ_nonempty fun j =>
          ⟪v j, (toMatrix (WithLp.toLp 2 fun q => z (.inl q))).toEuclideanLin (u i)⟫ +
            z (Sum.inr ()))
        ∂stdGaussian (EuclideanSpace ℝ ((m × n) ⊕ Unit)) := by
  classical
  set A : Matrix (ι × κ) (n ⊕ m) ℝ := Matrix.of fun p => Sum.elim (u p.1) (v p.2) with hA
  set B : Matrix (ι × κ) ((m × n) ⊕ Unit) ℝ :=
    Matrix.of fun p => Sum.elim (fun q => v p.2 q.1 * u p.1 q.2) fun _ => 1 with hB
  have hAA (i j k l) : (A * A.transpose) (i, j) (k, l) = ⟪u i, u k⟫ + ⟪v j, v l⟫ := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hA, Matrix.of_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial]
    congr 1 <;> exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hBB (i j k l) : (B * B.transpose) (i, j) (k, l) = ⟪v j, v l⟫ * ⟪u i, u k⟫ + 1 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hB, Matrix.of_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Fintype.sum_prod_type, Finset.sum_mul_sum, mul_one, Finset.univ_unique,
      Finset.sum_singleton]
    congr 1
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hAz (z) (p : ι × κ) : A.toEuclideanLin z p =
      ⟪u p.1, WithLp.toLp 2 fun a => z (.inl a)⟫ +
        ⟪v p.2, WithLp.toLp 2 fun b => z (.inr b)⟫ := by
    simp [hA, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      PiLp.inner_apply, mul_comm]
  have hBz (z) (p : ι × κ) : B.toEuclideanLin z p =
      ⟪v p.2, (toMatrix (WithLp.toLp 2 fun q => z (.inl q))).toEuclideanLin (u p.1)⟫ +
        z (Sum.inr ()) := by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hB, Matrix.of_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Fintype.sum_prod_type, toMatrix_apply, Finset.sum_mul, one_mul,
      Finset.univ_unique, Finset.sum_singleton]
    congr 1
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hG := gordon_integral (S := A * A.transpose) (T := B * B.transpose)
    (by simpa using Matrix.posSemidef_self_mul_conjTranspose A)
    (by simpa using Matrix.posSemidef_self_mul_conjTranspose B)
    (fun ⟨i, j⟩ => by simp [hAA, hBB, hu, hv])
    (fun i j l => by
      simp only [hAA, hBB, real_inner_self_eq_norm_sq, hu, hv, one_pow]
      linarith)
    (fun i k _ j l => by
      simp only [hAA, hBB, real_inner_self_eq_norm_sq, hu, hv, one_pow]
      have h1 : ⟪u i, u k⟫ ≤ 1 := (real_inner_le_norm _ _).trans (by simp [hu])
      have h2 : ⟪v j, v l⟫ ≤ 1 := (real_inner_le_norm _ _).trans (by simp [hv])
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)])
  have hmeas (μ : Measure (EuclideanSpace ℝ (ι × κ))) : AEStronglyMeasurable
      (fun x => univ.inf' univ_nonempty fun i => univ.sup' univ_nonempty fun j => x (i, j)) μ :=
    (Continuous.finset_inf'_apply _ fun i _ =>
      Continuous.finset_sup'_apply _ fun j _ => by fun_prop).aestronglyMeasurable
  rw [← Matrix.integral_comp_toEuclideanLin_stdGaussian A (hmeas _),
    ← Matrix.integral_comp_toEuclideanLin_stdGaussian B (hmeas _)] at hG
  simpa only [hAz, hBz] using hG

/-- The operator norm of a Gaussian matrix is integrable. -/
private theorem integrable_l2_opNorm_toMatrix [DecidableEq n] :
    Integrable (fun x => ‖toMatrix x‖) (stdGaussian (EuclideanSpace ℝ (m × n))) := by
  let L : EuclideanSpace ℝ (m × n) →ₗ[ℝ] Matrix m n ℝ :=
    { toFun := toMatrix
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp }
  exact ((LinearMap.toContinuousLinearMap L).integrable_comp IsGaussian.integrable_id).norm

/-- The smallest singular value of a Gaussian matrix is integrable. -/
private theorem integrable_minimalStretch_toMatrix [DecidableEq n] :
    Integrable (fun x => (toMatrix x).toEuclideanLin.minimalStretch)
      (stdGaussian (EuclideanSpace ℝ (m × n))) := by
  let L : EuclideanSpace ℝ (m × n) →ₗ[ℝ] (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m) :=
    { toFun := fun x => LinearMap.toContinuousLinearMap (toMatrix x).toEuclideanLin
      map_add' := fun x y => by
        ext w i
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      map_smul' := fun c x => by
        ext w i
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] }
  have hcont : Continuous fun x : EuclideanSpace ℝ (m × n) =>
      (toMatrix x).toEuclideanLin.minimalStretch := by
    simpa [L, Function.comp_def] using
      LinearMap.continuous_minimalStretch.comp (LinearMap.toContinuousLinearMap L).continuous
  refine (integrable_l2_opNorm_toMatrix (m := m) (n := n)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (LinearMap.minimalStretch_nonneg _), Matrix.l2_opNorm_def]
  exact LinearMap.minimalStretch_le_norm _

/-- The min-max of `⟪u, g⟫ + ⟪v, h⟫` over unit vectors `u` and a net of vectors `v` is at least
`(1 - η) ‖h‖ - ‖g‖`. -/
private theorem one_sub_mul_norm_sub_le_inf'_sup' {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {N : Finset E}
    {P : Finset F} {η : ℝ≥0} (hNs : (N : Set E) ⊆ sphere 0 1)
    (hP : IsCover η (sphere (0 : F) 1) P) (hNne : N.Nonempty) (hPne : P.Nonempty) (g : E) (h : F) :
    (1 - (η : ℝ)) * ‖h‖ - ‖g‖ ≤
      N.inf' hNne fun u => P.sup' hPne fun v => ⟪u, g⟫ + ⟪v, h⟫ := by
  refine le_inf' _ _ fun u hu => ?_
  obtain ⟨v, hv, hvh⟩ := exists_mem_cover_one_sub_mul_norm_le_inner hP hPne h
  refine le_trans ?_ (le_sup' _ hv)
  have := (abs_le.1 (abs_real_inner_le_norm u g)).1
  rw [mem_sphere_zero_iff_norm.1 (hNs hu), one_mul] at this
  linarith

/-- The min-max of `⟪v, G u⟫ + γ` over a net of unit vectors `u` and unit vectors `v` is at most
`σ_min(G) + η ‖G‖ + γ`. -/
private theorem inf'_sup'_le_minimalStretch_add [DecidableEq n] [Nonempty n]
    {N : Finset (EuclideanSpace ℝ n)} {P : Finset (EuclideanSpace ℝ m)} {η : ℝ≥0}
    (hN : IsCover η (sphere (0 : EuclideanSpace ℝ n) 1) N)
    (hPs : (P : Set (EuclideanSpace ℝ m)) ⊆ sphere 0 1)
    (hNne : N.Nonempty) (hPne : P.Nonempty) (G : Matrix m n ℝ) (γ : ℝ) :
    (N.inf' hNne fun u => P.sup' hPne fun v => ⟪v, G.toEuclideanLin u⟫ + γ) ≤
      G.toEuclideanLin.minimalStretch + η * ‖G‖ + γ := by
  set T := G.toEuclideanLin with hT
  obtain ⟨u0, hu0, hmin⟩ := T.exists_mem_sphere_norm_apply_eq_minimalStretch
  obtain ⟨w, hw, hd⟩ := hN.subset_iUnion_closedBall hu0 |> Set.mem_iUnion₂.1
  rw [mem_closedBall, dist_comm, dist_eq_norm] at hd
  refine (inf'_le _ hw).trans (sup'_le _ _ fun v hv => ?_)
  have h1 : ⟪v, T w⟫ ≤ ‖T w‖ :=
    (real_inner_le_norm _ _).trans (by rw [mem_sphere_zero_iff_norm.1 (hPs hv), one_mul])
  have h2 : ‖T (w - u0)‖ ≤ ‖G‖ * η := by
    rw [Matrix.l2_opNorm_def]
    refine ((LinearMap.toContinuousLinearMap T).le_opNorm (w - u0)).trans ?_
    exact mul_le_mul_of_nonneg_left hd (norm_nonneg _)
  have h3 := norm_le_insert' (T w) (T u0)
  rw [← map_sub, hmin] at h3
  linarith

/-- A finite min-max of integrable functions is integrable. -/
private theorem integrable_inf'_sup' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Nonempty ι] [Nonempty κ] {f : ι → κ → Ω → ℝ} (hf : ∀ i j, Integrable (f i j) μ) :
    Integrable (fun ω => univ.inf' univ_nonempty fun i =>
      univ.sup' univ_nonempty fun j => f i j ω) μ := by
  have h : Integrable (univ.inf' univ_nonempty fun i => fun ω =>
      univ.sup' univ_nonempty fun j => f i j ω) μ :=
    inf'_induction (p := fun g => Integrable g μ) _ _ (fun _ h₁ _ h₂ => h₁.inf h₂) fun i _ =>
      integrable_finset_sup' univ_nonempty fun j _ => hf i j
  refine h.congr (ae_of_all _ fun ω => ?_)
  exact Finset.inf'_apply _ _ _

/-- Change of variables along a measure-preserving map which need not be an embedding. -/
private theorem integral_comp_of_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq] at hg ⊢
  exact (integral_map hf.aemeasurable hg).symm

/-- The expected min-max of `⟪u, g⟫ + ⟪v, h⟫` is at least `(1 - η) 𝔼 ‖h‖ - 𝔼 ‖g‖`. -/
private theorem one_sub_mul_integral_norm_sub_le_integral_inf'_sup'
    {N : Finset (EuclideanSpace ℝ n)} {P : Finset (EuclideanSpace ℝ m)} [Nonempty N] [Nonempty P]
    {η : ℝ≥0} (hNs : (N : Set (EuclideanSpace ℝ n)) ⊆ sphere 0 1)
    (hP : IsCover η (sphere (0 : EuclideanSpace ℝ m) 1) P)
    (hNne : N.Nonempty) (hPne : P.Nonempty) :
    (1 - (η : ℝ)) * (∫ h, ‖h‖ ∂stdGaussian (EuclideanSpace ℝ m)) -
        ∫ g, ‖g‖ ∂stdGaussian (EuclideanSpace ℝ n) ≤
      ∫ z, univ.inf' univ_nonempty (fun i : N => univ.sup' univ_nonempty fun j : P =>
          ⟪(i : EuclideanSpace ℝ n), WithLp.toLp 2 fun a => z (.inl a)⟫ +
            ⟪(j : EuclideanSpace ℝ m), WithLp.toLp 2 fun b => z (.inr b)⟫)
        ∂stdGaussian (EuclideanSpace ℝ (n ⊕ m)) := by
  have hg := measurePreserving_restrict_stdGaussian (κ := n ⊕ m) Sum.inl_injective
  have hh := measurePreserving_restrict_stdGaussian (κ := n ⊕ m) Sum.inr_injective
  have hIg := hg.integrable_comp_of_integrable
    (IsGaussian.integrable_id (μ := stdGaussian (EuclideanSpace ℝ n)))
  have hIh := hh.integrable_comp_of_integrable
    (IsGaussian.integrable_id (μ := stdGaussian (EuclideanSpace ℝ m)))
  have ea := integral_comp_of_measurePreserving hh (g := fun x => ‖x‖)
    continuous_norm.aestronglyMeasurable
  have eb := integral_comp_of_measurePreserving hg (g := fun x => ‖x‖)
    continuous_norm.aestronglyMeasurable
  rw [← ea, ← eb, ← integral_const_mul,
    ← integral_sub (by exact hIh.norm.const_mul _) (by exact hIg.norm)]
  refine integral_mono ((hIh.norm.const_mul _).sub hIg.norm) (integrable_inf'_sup' fun i j =>
    ((innerSL ℝ (i : EuclideanSpace ℝ n)).integrable_comp hIg).add
      ((innerSL ℝ (j : EuclideanSpace ℝ m)).integrable_comp hIh)) fun z => ?_
  refine (one_sub_mul_norm_sub_le_inf'_sup' hNs hP hNne hPne _ _).trans ?_
  exact le_inf' _ _ fun i _ => (inf'_le _ i.property).trans
    (sup'_le _ _ fun v hv => le_sup' (fun j : P =>
      ⟪(i : EuclideanSpace ℝ n), _⟫ + ⟪(j : EuclideanSpace ℝ m), _⟫) (mem_univ ⟨v, hv⟩))

/-- The process `⟪v, G u⟫ + γ` of a Gaussian matrix `G` over unit vectors is integrable. -/
private theorem integrable_inner_toEuclideanLin_add [DecidableEq n]
    (u : EuclideanSpace ℝ n) (v : EuclideanSpace ℝ m) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Integrable (fun z : EuclideanSpace ℝ ((m × n) ⊕ Unit) =>
      ⟪v, (toMatrix (WithLp.toLp 2 fun q => z (.inl q))).toEuclideanLin u⟫ + z (Sum.inr ()))
      (stdGaussian (EuclideanSpace ℝ ((m × n) ⊕ Unit))) := by
  have hX := measurePreserving_restrict_stdGaussian (κ := (m × n) ⊕ Unit) Sum.inl_injective
  have hIo := hX.integrable_comp_of_integrable (integrable_l2_opNorm_toMatrix (m := m) (n := n))
  refine Integrable.add ?_ ((EuclideanSpace.proj (𝕜 := ℝ) (ι := (m × n) ⊕ Unit)
    (Sum.inr ())).integrable_comp
      (IsGaussian.integrable_id (μ := stdGaussian (EuclideanSpace ℝ ((m × n) ⊕ Unit)))))
  have hm : Continuous fun z : EuclideanSpace ℝ ((m × n) ⊕ Unit) =>
      ⟪v, (toMatrix (WithLp.toLp 2 fun q => z (.inl q))).toEuclideanLin u⟫ := by
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, toMatrix_apply]
    fun_prop
  refine hIo.mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [hv, one_mul, Function.comp_apply, Matrix.l2_opNorm_def]
  refine ((LinearMap.toContinuousLinearMap _).le_opNorm u).trans ?_
  rw [hu, mul_one]
  rfl

/-- The expected min-max of `⟪v, G u⟫ + γ` is at most `𝔼 σ_min(G) + η 𝔼 ‖G‖`. -/
private theorem integral_inf'_sup'_le_integral_minimalStretch [DecidableEq n] [Nonempty n]
    {N : Finset (EuclideanSpace ℝ n)} {P : Finset (EuclideanSpace ℝ m)} [Nonempty N] [Nonempty P]
    {η : ℝ≥0} (hN : IsCover η (sphere (0 : EuclideanSpace ℝ n) 1) N)
    (hNs : (N : Set (EuclideanSpace ℝ n)) ⊆ sphere 0 1)
    (hPs : (P : Set (EuclideanSpace ℝ m)) ⊆ sphere 0 1)
    (hNne : N.Nonempty) (hPne : P.Nonempty) :
    ∫ z, univ.inf' univ_nonempty (fun i : N => univ.sup' univ_nonempty fun j : P =>
          ⟪(j : EuclideanSpace ℝ m), (toMatrix (WithLp.toLp 2 fun q => z (.inl q))).toEuclideanLin
            (i : EuclideanSpace ℝ n)⟫ + z (Sum.inr ()))
        ∂stdGaussian (EuclideanSpace ℝ ((m × n) ⊕ Unit)) ≤
      (∫ x, (toMatrix x).toEuclideanLin.minimalStretch
          ∂stdGaussian (EuclideanSpace ℝ (m × n))) +
        η * ∫ x, ‖toMatrix x‖ ∂stdGaussian (EuclideanSpace ℝ (m × n)) := by
  have hX := measurePreserving_restrict_stdGaussian (κ := (m × n) ⊕ Unit) Sum.inl_injective
  have hIs := hX.integrable_comp_of_integrable
    (integrable_minimalStretch_toMatrix (m := m) (n := n))
  have hIo := hX.integrable_comp_of_integrable (integrable_l2_opNorm_toMatrix (m := m) (n := n))
  have hIγ : Integrable (fun z : EuclideanSpace ℝ ((m × n) ⊕ Unit) => z (Sum.inr ()))
      (stdGaussian _) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := (m × n) ⊕ Unit) (Sum.inr ())).integrable_comp
      (IsGaussian.integrable_id (μ := stdGaussian (EuclideanSpace ℝ ((m × n) ⊕ Unit))))
  have hγ : ∫ z : EuclideanSpace ℝ ((m × n) ⊕ Unit), z (Sum.inr ()) ∂stdGaussian _ = 0 := by
    simpa using integral_strongDual_stdGaussian
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := (m × n) ⊕ Unit) (Sum.inr ()))
  have es := integral_comp_of_measurePreserving hX
    (integrable_minimalStretch_toMatrix (m := m) (n := n)).aestronglyMeasurable
  have eo := integral_comp_of_measurePreserving hX
    (integrable_l2_opNorm_toMatrix (m := m) (n := n)).aestronglyMeasurable
  rw [← es, ← eo, ← integral_const_mul,
    ← add_zero (_ + ∫ z : EuclideanSpace ℝ ((m × n) ⊕ Unit), _ ∂stdGaussian _), ← hγ,
    ← integral_add (by exact hIs) (by exact hIo.const_mul _),
    ← integral_add (by exact hIs.add (hIo.const_mul _)) hIγ]
  refine integral_mono (integrable_inf'_sup' fun i j => integrable_inner_toEuclideanLin_add _ _
    (mem_sphere_zero_iff_norm.1 (hNs i.property)) (mem_sphere_zero_iff_norm.1 (hPs j.property)))
    ((hIs.add (hIo.const_mul _)).add hIγ) fun z => ?_
  refine le_trans ?_ (inf'_sup'_le_minimalStretch_add hN hPs hNne hPne _ _)
  refine le_inf' _ _ fun u hu => (inf'_le _ (mem_univ (⟨u, hu⟩ : N))).trans ?_
  exact sup'_le _ _ fun j _ => le_sup' (fun v => ⟪v, _⟫ + z (Sum.inr ())) j.property

/-- The net bound integrated: `(1 - η) 𝔼 ‖h‖ - 𝔼 ‖g‖ ≤ 𝔼 σ_min(G) + η 𝔼 ‖G‖`. -/
private theorem one_sub_mul_integral_norm_sub_le [DecidableEq n] [Nonempty m]
    [Nonempty n] {η : ℝ≥0} (hη : 0 < η) :
    (1 - (η : ℝ)) * (∫ h, ‖h‖ ∂stdGaussian (EuclideanSpace ℝ m)) -
        ∫ g, ‖g‖ ∂stdGaussian (EuclideanSpace ℝ n) ≤
      (∫ x, (toMatrix x).toEuclideanLin.minimalStretch
          ∂stdGaussian (EuclideanSpace ℝ (m × n))) +
        η * ∫ x, ‖toMatrix x‖ ∂stdGaussian (EuclideanSpace ℝ (m × n)) := by
  classical
  obtain ⟨N, hNs, hN, -⟩ := TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ n) hη.ne'
  obtain ⟨P, hPs, hP, -⟩ := TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ m) hη.ne'
  have hNne : N.Nonempty := by
    exact_mod_cast hN.nonempty ⟨EuclideanSpace.single (Classical.arbitrary n) 1, by simp⟩
  have hPne : P.Nonempty := by
    exact_mod_cast hP.nonempty ⟨EuclideanSpace.single (Classical.arbitrary m) 1, by simp⟩
  have : Nonempty N := hNne.to_subtype
  have : Nonempty P := hPne.to_subtype
  refine (one_sub_mul_integral_norm_sub_le_integral_inf'_sup' hNs hP hNne hPne).trans
    ((integral_inf'_sup'_le (m := m) (n := n) (ι := N) (κ := P) (fun i => i.val)
      (fun j => j.val) (fun i => mem_sphere_zero_iff_norm.1 (hNs i.property))
      (fun j => mem_sphere_zero_iff_norm.1 (hPs j.property))).trans
      (integral_inf'_sup'_le_integral_minimalStretch hN hNs hPs hNne hPne))

/-- **The expected smallest singular value of a Gaussian matrix**, sharper form:
`𝔼 ‖h‖ - 𝔼 ‖g‖ ≤ 𝔼 σ_min(G)`, where `h` and `g` are standard Gaussian vectors of `ℝᵐ` and
`ℝⁿ`. -/
theorem integral_norm_sub_integral_norm_le_integral_minimalStretch [DecidableEq n]
    [Nonempty m] [Nonempty n] :
    (∫ h, ‖h‖ ∂stdGaussian (EuclideanSpace ℝ m)) -
        ∫ g, ‖g‖ ∂stdGaussian (EuclideanSpace ℝ n) ≤
      ∫ x, (toMatrix x).toEuclideanLin.minimalStretch
        ∂stdGaussian (EuclideanSpace ℝ (m × n)) := by
  set a := ∫ h, ‖h‖ ∂stdGaussian (EuclideanSpace ℝ m)
  set b := ∫ g, ‖g‖ ∂stdGaussian (EuclideanSpace ℝ n)
  set s := ∫ x, (toMatrix x).toEuclideanLin.minimalStretch
    ∂stdGaussian (EuclideanSpace ℝ (m × n))
  set o := ∫ x, ‖toMatrix x‖ ∂stdGaussian (EuclideanSpace ℝ (m × n))
  have ha : 0 ≤ a := integral_nonneg fun _ => norm_nonneg _
  have ho : 0 ≤ o := integral_nonneg fun _ => norm_nonneg _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hη : 0 < ε / (a + o + 1) := by positivity
  have h := one_sub_mul_integral_norm_sub_le (m := m) (n := n) (η := ⟨_, hη.le⟩) hη
  have hsmall : ε / (a + o + 1) * (a + o) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  change (1 - ε / (a + o + 1)) * a - b ≤ s + ε / (a + o + 1) * o at h
  linarith

/-- **The expected smallest singular value of a Gaussian matrix** (Davidson and Szarek): for an
`m × n` matrix `G` with independent standard Gaussian entries and `1 ≤ n ≤ m`,
`√m - √n ≤ 𝔼 σ_min(G)`. -/
theorem sqrt_card_sub_sqrt_card_le_integral_minimalStretch [DecidableEq n] [Nonempty n]
    (hnm : Fintype.card n ≤ Fintype.card m) :
    √(Fintype.card m : ℝ) - √(Fintype.card n : ℝ) ≤
      ∫ x, (toMatrix x).toEuclideanLin.minimalStretch
        ∂stdGaussian (EuclideanSpace ℝ (m × n)) := by
  classical
  have : Nonempty m := Fintype.card_pos_iff.1 (Fintype.card_pos.trans_le hnm)
  have h := sqrt_finrank_sub_sqrt_finrank_le_integral_norm_stdGaussian_sub
    (E := EuclideanSpace ℝ m) (F := EuclideanSpace ℝ n)
    (by rw [finrank_euclideanSpace]; exact Fintype.card_pos)
    (by rwa [finrank_euclideanSpace, finrank_euclideanSpace])
  rw [finrank_euclideanSpace, finrank_euclideanSpace] at h
  exact h.trans integral_norm_sub_integral_norm_le_integral_minimalStretch

end TauCeti.Probability

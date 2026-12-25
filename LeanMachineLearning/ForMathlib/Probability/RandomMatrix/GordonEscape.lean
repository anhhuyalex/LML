/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.Restrict
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import TauCeti.Analysis.InnerProductSpace.SingularValues.Least
public import TauCeti.Analysis.Normed.Module.CoveringNumber
public import TauCeti.MeasureTheory.Function.L1Space.Integrable
public import TauCeti.Probability.Distributions.Chi.Gaussian
public import TauCeti.Probability.Distributions.Gaussian.Gordon
public import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Width
public import TauCeti.Probability.RandomMatrices.Ginibre.OperatorNorm

/-!
# Gordon's escape through a mesh, and the smallest singular value

Let `G` be an `m × n` matrix with independent standard Gaussian entries and `K` a nonempty compact
set of unit vectors of `ℝⁿ`.  Gordon's theorem bounds the expected smallest stretch of `G` on `K`
from below by the expected norm of a Gaussian vector of `ℝᵐ` minus the Gaussian width of `K`.  It
follows from Gordon's inequality applied on finite nets of `K` and of the unit sphere of `ℝᵐ`: the
process `⟪v, G u⟫ + γ` dominates `⟪u, g⟫ + ⟪v, h⟫` in the sense of min-max.  When `K` is the whole
sphere this is the lower bound `√m - √n ≤ 𝔼 σ_min(G)` of Davidson and Szarek, the counterpart of
`TauCeti.Probability.integral_l2_opNorm_toMatrix_le`.

## Main results

* `TauCeti.Probability.integral_norm_sub_gaussianWidth_le_integral_iInf_norm`:
  `𝔼 ‖h‖ - w(K) ≤ 𝔼 min_{u ∈ K} ‖G u‖`.
* `TauCeti.Probability.integral_norm_sub_integral_norm_le_integral_minimalStretch`:
  `𝔼 ‖h‖ - 𝔼 ‖g‖ ≤ 𝔼 σ_min(G)`.
* `TauCeti.Probability.sqrt_card_sub_sqrt_card_le_integral_minimalStretch`:
  `√m - √n ≤ 𝔼 σ_min(G)` for `1 ≤ n ≤ m`.
* `TauCeti.Probability.measureReal_minimalStretch_le_half_sqrt_sub_le`: the lower tail
  `P(σ_min(G) ≤ (√m - √n) / 2) ≤ 2 exp (-(√m - √n)² / 8)`.

## References

* Y. Gordon, *On Milman's inequality and random subspaces which escape through a mesh in `ℝⁿ`*,
  Lecture Notes in Math. 1317, 1988.
* K. R. Davidson and S. J. Szarek, *Local operator theory, random matrices and Banach spaces*,
  Handbook of the Geometry of Banach Spaces, vol. 1, 2001, Theorem II.13.
* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018, Section 9.4.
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

/-- The process `⟪v, G u⟫ + γ` of a Gaussian matrix `G` over unit vectors is integrable. -/
private theorem integrable_inner_toEuclideanLin_add [DecidableEq n]
    (u : EuclideanSpace ℝ n) (v : EuclideanSpace ℝ m) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Integrable (fun z : EuclideanSpace ℝ ((m × n) ⊕ Unit) =>
      ⟪v, (toMatrix (WithLp.toLp 2 fun q => z (.inl q))).toEuclideanLin u⟫ + z (Sum.inr ()))
      (stdGaussian (EuclideanSpace ℝ ((m × n) ⊕ Unit))) := by
  have hX := measurePreserving_stdGaussian_comp_of_injective (κ := (m × n) ⊕ Unit) Sum.inl_injective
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

/-- The support function of a compact set of unit vectors, evaluated at a Gaussian vector, is
integrable. -/
private theorem integrable_iSup_inner {K : Set (EuclideanSpace ℝ n)} (hK : IsCompact K)
    (hKne : K.Nonempty) (hKs : K ⊆ sphere 0 1) :
    Integrable (fun g => ⨆ u : K, ⟪g, (u : EuclideanSpace ℝ n)⟫)
      (stdGaussian (EuclideanSpace ℝ n)) := by
  have : Nonempty K := hKne.to_subtype
  have hc : Continuous fun g : EuclideanSpace ℝ n => ⨆ u : K, ⟪g, (u : EuclideanSpace ℝ n)⟫ := by
    have h := hK.continuous_sSup (f := fun g u : EuclideanSpace ℝ n => ⟪g, u⟫) (by fun_prop)
    simpa only [sSup_image'] using h
  have hb (g : EuclideanSpace ℝ n) (u : K) : |⟪g, (u : EuclideanSpace ℝ n)⟫| ≤ ‖g‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [mem_sphere_zero_iff_norm.1 (hKs u.property), mul_one]
  refine (IsGaussian.integrable_id (μ := stdGaussian (EuclideanSpace ℝ n))).norm.mono'
    hc.aestronglyMeasurable (ae_of_all _ fun g => ?_)
  rw [Real.norm_eq_abs, abs_le]
  have hbdd : BddAbove (Set.range fun u : K => ⟪g, (u : EuclideanSpace ℝ n)⟫) :=
    ⟨‖g‖, Set.forall_mem_range.2 fun u => (abs_le.1 (hb g u)).2⟩
  obtain ⟨u⟩ := ‹Nonempty K›
  exact ⟨(abs_le.1 (hb g u)).1.trans (le_ciSup hbdd u), ciSup_le fun u => (abs_le.1 (hb g u)).2⟩

/-- The expected min-max of `⟪u, g⟫ + ⟪v, h⟫`, over a finite set of points `u` of `K`, is at least
`(1 - η) 𝔼 ‖h‖ - w(K)`. -/
private theorem one_sub_mul_integral_norm_sub_le_integral_inf'_sup'
    {K : Set (EuclideanSpace ℝ n)} (hK : IsCompact K) (hKne : K.Nonempty) (hKs : K ⊆ sphere 0 1)
    {N : Finset (EuclideanSpace ℝ n)} {P : Finset (EuclideanSpace ℝ m)} [Nonempty N] [Nonempty P]
    {η : ℝ≥0} (hNK : (N : Set (EuclideanSpace ℝ n)) ⊆ K)
    (hP : IsCover η (sphere (0 : EuclideanSpace ℝ m) 1) P) (hPne : P.Nonempty) :
    (1 - (η : ℝ)) * (∫ h, ‖h‖ ∂stdGaussian (EuclideanSpace ℝ m)) - K.gaussianWidth ≤
      ∫ z, univ.inf' univ_nonempty (fun i : N => univ.sup' univ_nonempty fun j : P =>
          ⟪(i : EuclideanSpace ℝ n), WithLp.toLp 2 fun a => z (.inl a)⟫ +
            ⟪(j : EuclideanSpace ℝ m), WithLp.toLp 2 fun b => z (.inr b)⟫)
        ∂stdGaussian (EuclideanSpace ℝ (n ⊕ m)) := by
  set W : EuclideanSpace ℝ n → ℝ := fun g => ⨆ u : K, ⟪g, (u : EuclideanSpace ℝ n)⟫ with hW
  have hg := measurePreserving_stdGaussian_comp_of_injective (κ := n ⊕ m) Sum.inl_injective
  have hh := measurePreserving_stdGaussian_comp_of_injective (κ := n ⊕ m) Sum.inr_injective
  have hneg : MeasurePreserving (fun g : EuclideanSpace ℝ n => -g)
      (stdGaussian (EuclideanSpace ℝ n)) (stdGaussian (EuclideanSpace ℝ n)) :=
    ⟨measurable_neg, stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
  have hIg := hg.integrable_comp_of_integrable
    (IsGaussian.integrable_id (μ := stdGaussian (EuclideanSpace ℝ n)))
  have hIh := hh.integrable_comp_of_integrable
    (IsGaussian.integrable_id (μ := stdGaussian (EuclideanSpace ℝ m)))
  have hWi : Integrable (fun g => W (-g)) (stdGaussian (EuclideanSpace ℝ n)) :=
    hneg.integrable_comp_of_integrable (integrable_iSup_inner hK hKne hKs)
  have hIW := hg.integrable_comp_of_integrable hWi
  have ea := integral_comp_of_measurePreserving hh (g := fun x => ‖x‖)
    continuous_norm.aestronglyMeasurable
  have ew : K.gaussianWidth = ∫ g, W (-g) ∂stdGaussian (EuclideanSpace ℝ n) := by
    rw [Set.gaussianWidth_def]
    exact (integral_comp_of_measurePreserving hneg
      (integrable_iSup_inner hK hKne hKs).aestronglyMeasurable).symm
  have eb := integral_comp_of_measurePreserving hg hWi.aestronglyMeasurable
  rw [← ea, ew, ← eb, ← integral_const_mul,
    ← integral_sub (by exact hIh.norm.const_mul _) (by exact hIW)]
  refine integral_mono ((hIh.norm.const_mul _).sub hIW) (integrable_inf'_sup' fun i j =>
    ((innerSL ℝ (i : EuclideanSpace ℝ n)).integrable_comp hIg).add
      ((innerSL ℝ (j : EuclideanSpace ℝ m)).integrable_comp hIh)) fun z => ?_
  refine le_inf' _ _ fun i _ => ?_
  obtain ⟨v, hv, hvh⟩ := exists_mem_cover_one_sub_mul_norm_le_inner hP hPne
    (WithLp.toLp 2 fun b => z (.inr b))
  refine le_trans ?_ (le_sup' _ (mem_univ (⟨v, hv⟩ : P)))
  have hbdd (g : EuclideanSpace ℝ n) :
      BddAbove (Set.range fun u : K => ⟪g, (u : EuclideanSpace ℝ n)⟫) :=
    ⟨‖g‖, Set.forall_mem_range.2 fun u => (real_inner_le_norm _ _).trans
      (by rw [mem_sphere_zero_iff_norm.1 (hKs u.property), mul_one])⟩
  have hu := le_ciSup (hbdd (-WithLp.toLp 2 fun a => z (.inl a))) ⟨_, hNK i.property⟩
  rw [inner_neg_left, real_inner_comm] at hu
  change (1 - (η : ℝ)) * ‖WithLp.toLp 2 fun b => z (.inr b)‖ -
    W (-WithLp.toLp 2 fun a => z (.inl a)) ≤ _
  linarith

/-- The smallest stretch of a Gaussian matrix on a compact set of unit vectors is integrable. -/
private theorem integrable_iInf_norm_toMatrix [DecidableEq n] {K : Set (EuclideanSpace ℝ n)}
    (hK : IsCompact K) (hKne : K.Nonempty) (hKs : K ⊆ sphere 0 1) :
    Integrable (fun x => ⨅ u : K, ‖(toMatrix x).toEuclideanLin (u : EuclideanSpace ℝ n)‖)
      (stdGaussian (EuclideanSpace ℝ (m × n))) := by
  have : Nonempty K := hKne.to_subtype
  have hc : Continuous fun x : EuclideanSpace ℝ (m × n) =>
      ⨅ u : K, ‖(toMatrix x).toEuclideanLin (u : EuclideanSpace ℝ n)‖ := by
    have h := hK.continuous_sInf (f := fun (x : EuclideanSpace ℝ (m × n))
      (u : EuclideanSpace ℝ n) => ‖(toMatrix x).toEuclideanLin u‖) (by
        simp only [Matrix.toLpLin_apply]
        fun_prop)
    simpa only [sInf_image'] using h
  have hbdd (x : EuclideanSpace ℝ (m × n)) : BddBelow (Set.range fun u : K =>
      ‖(toMatrix x).toEuclideanLin (u : EuclideanSpace ℝ n)‖) :=
    ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩
  refine (integrable_l2_opNorm_toMatrix (m := m) (n := n)).mono'
    hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  obtain ⟨u⟩ := ‹Nonempty K›
  rw [Real.norm_of_nonneg (le_ciInf fun _ => norm_nonneg _), Matrix.l2_opNorm_def]
  refine (ciInf_le (hbdd x) u).trans ?_
  refine ((LinearMap.toContinuousLinearMap _).le_opNorm (u : EuclideanSpace ℝ n)).trans ?_
  rw [mem_sphere_zero_iff_norm.1 (hKs u.property), mul_one]
  rfl

/-- The min-max of `⟪v, G u⟫ + γ` over a net `N` of `K` and unit vectors `v` is at most
`min_{u ∈ K} ‖G u‖ + η ‖G‖ + γ`. -/
private theorem inf'_sup'_le_iInf_norm_add [DecidableEq n] {K : Set (EuclideanSpace ℝ n)}
    (hKne : K.Nonempty) {N : Finset (EuclideanSpace ℝ n)} {P : Finset (EuclideanSpace ℝ m)}
    {η : ℝ≥0} (hN : IsCover η K N) (hPs : (P : Set (EuclideanSpace ℝ m)) ⊆ sphere 0 1)
    (hNne : N.Nonempty) (hPne : P.Nonempty) (G : Matrix m n ℝ) (γ : ℝ) :
    (N.inf' hNne fun u => P.sup' hPne fun v => ⟪v, G.toEuclideanLin u⟫ + γ) ≤
      (⨅ u : K, ‖G.toEuclideanLin (u : EuclideanSpace ℝ n)‖) + η * ‖G‖ + γ := by
  have : Nonempty K := hKne.to_subtype
  set T := G.toEuclideanLin with hT
  suffices h : (N.inf' hNne fun u => P.sup' hPne fun v => ⟪v, T u⟫ + γ) - η * ‖G‖ - γ ≤
      ⨅ u : K, ‖T (u : EuclideanSpace ℝ n)‖ by linarith
  refine le_ciInf fun u0 => ?_
  obtain ⟨w, hw, hd⟩ := hN.subset_iUnion_closedBall u0.property |> Set.mem_iUnion₂.1
  rw [mem_closedBall, dist_comm, dist_eq_norm] at hd
  have h0 : (N.inf' hNne fun u => P.sup' hPne fun v => ⟪v, T u⟫ + γ) ≤ ‖T w‖ + γ := by
    refine (inf'_le _ hw).trans (sup'_le _ _ fun v hv => ?_)
    have h1 : ⟪v, T w⟫ ≤ ‖T w‖ :=
      (real_inner_le_norm _ _).trans (by rw [mem_sphere_zero_iff_norm.1 (hPs hv), one_mul])
    linarith
  have h2 : ‖T (w - u0)‖ ≤ ‖G‖ * η := by
    rw [Matrix.l2_opNorm_def]
    refine ((LinearMap.toContinuousLinearMap T).le_opNorm (w - u0)).trans ?_
    exact mul_le_mul_of_nonneg_left hd (norm_nonneg _)
  have h3 := norm_le_insert' (T w) (T u0)
  rw [← map_sub] at h3
  linarith

/-- The expected min-max of `⟪v, G u⟫ + γ` is at most `𝔼 min_K ‖G u‖ + η 𝔼 ‖G‖`. -/
private theorem integral_inf'_sup'_le_integral_iInf_norm [DecidableEq n]
    {K : Set (EuclideanSpace ℝ n)} (hK : IsCompact K) (hKne : K.Nonempty) (hKs : K ⊆ sphere 0 1)
    {N : Finset (EuclideanSpace ℝ n)} {P : Finset (EuclideanSpace ℝ m)} [Nonempty N] [Nonempty P]
    {η : ℝ≥0} (hN : IsCover η K N) (hNK : (N : Set (EuclideanSpace ℝ n)) ⊆ K)
    (hPs : (P : Set (EuclideanSpace ℝ m)) ⊆ sphere 0 1)
    (hNne : N.Nonempty) (hPne : P.Nonempty) :
    ∫ z, univ.inf' univ_nonempty (fun i : N => univ.sup' univ_nonempty fun j : P =>
          ⟪(j : EuclideanSpace ℝ m), (toMatrix (WithLp.toLp 2 fun q => z (.inl q))).toEuclideanLin
            (i : EuclideanSpace ℝ n)⟫ + z (Sum.inr ()))
        ∂stdGaussian (EuclideanSpace ℝ ((m × n) ⊕ Unit)) ≤
      (∫ x, (⨅ u : K, ‖(toMatrix x).toEuclideanLin (u : EuclideanSpace ℝ n)‖)
          ∂stdGaussian (EuclideanSpace ℝ (m × n))) +
        η * ∫ x, ‖toMatrix x‖ ∂stdGaussian (EuclideanSpace ℝ (m × n)) := by
  have hX := measurePreserving_stdGaussian_comp_of_injective (κ := (m × n) ⊕ Unit)
    Sum.inl_injective
  have hI := integrable_iInf_norm_toMatrix (m := m) hK hKne hKs
  have hIs := hX.integrable_comp_of_integrable hI
  have hIo := hX.integrable_comp_of_integrable (integrable_l2_opNorm_toMatrix (m := m) (n := n))
  have hIγ : Integrable (fun z : EuclideanSpace ℝ ((m × n) ⊕ Unit) => z (Sum.inr ()))
      (stdGaussian _) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := (m × n) ⊕ Unit) (Sum.inr ())).integrable_comp
      (IsGaussian.integrable_id (μ := stdGaussian (EuclideanSpace ℝ ((m × n) ⊕ Unit))))
  have hγ : ∫ z : EuclideanSpace ℝ ((m × n) ⊕ Unit), z (Sum.inr ()) ∂stdGaussian _ = 0 := by
    simpa using integral_strongDual_stdGaussian
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := (m × n) ⊕ Unit) (Sum.inr ()))
  have es := integral_comp_of_measurePreserving hX hI.aestronglyMeasurable
  have eo := integral_comp_of_measurePreserving hX
    (integrable_l2_opNorm_toMatrix (m := m) (n := n)).aestronglyMeasurable
  rw [← es, ← eo, ← integral_const_mul,
    ← add_zero (_ + ∫ z : EuclideanSpace ℝ ((m × n) ⊕ Unit), _ ∂stdGaussian _), ← hγ,
    ← integral_add (by exact hIs) (by exact hIo.const_mul _),
    ← integral_add (by exact hIs.add (hIo.const_mul _)) hIγ]
  refine integral_mono (integrable_inf'_sup' fun i j => integrable_inner_toEuclideanLin_add _ _
    (mem_sphere_zero_iff_norm.1 (hKs (hNK i.property)))
    (mem_sphere_zero_iff_norm.1 (hPs j.property)))
    ((hIs.add (hIo.const_mul _)).add hIγ) fun z => ?_
  refine le_trans ?_ (inf'_sup'_le_iInf_norm_add hKne hN hPs hNne hPne _ _)
  refine le_inf' _ _ fun u hu => (inf'_le _ (mem_univ (⟨u, hu⟩ : N))).trans ?_
  exact sup'_le _ _ fun j _ => le_sup' (fun v => ⟪v, _⟫ + z (Sum.inr ())) j.property

/-- The net bound integrated: `(1 - η) 𝔼 ‖h‖ - w(K) ≤ 𝔼 min_K ‖G u‖ + η 𝔼 ‖G‖`. -/
private theorem one_sub_mul_integral_norm_sub_le [DecidableEq n] [Nonempty m]
    {K : Set (EuclideanSpace ℝ n)} (hK : IsCompact K) (hKne : K.Nonempty) (hKs : K ⊆ sphere 0 1)
    {η : ℝ≥0} (hη : 0 < η) :
    (1 - (η : ℝ)) * (∫ h, ‖h‖ ∂stdGaussian (EuclideanSpace ℝ m)) - K.gaussianWidth ≤
      (∫ x, (⨅ u : K, ‖(toMatrix x).toEuclideanLin (u : EuclideanSpace ℝ n)‖)
          ∂stdGaussian (EuclideanSpace ℝ (m × n))) +
        η * ∫ x, ‖toMatrix x‖ ∂stdGaussian (EuclideanSpace ℝ (m × n)) := by
  classical
  obtain ⟨N, hNK, hN, -⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall
    (A := K) (x := 0) (r := 1) hη.ne' (hKs.trans sphere_subset_closedBall)
  obtain ⟨P, hPs, hP, -⟩ := TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ m) hη.ne'
  have hNne : N.Nonempty := by exact_mod_cast hN.nonempty hKne
  have hPne : P.Nonempty := by
    exact_mod_cast hP.nonempty ⟨EuclideanSpace.single (Classical.arbitrary m) 1, by simp⟩
  have : Nonempty N := hNne.to_subtype
  have : Nonempty P := hPne.to_subtype
  have hNs (i : N) : ‖(i : EuclideanSpace ℝ n)‖ = 1 :=
    mem_sphere_zero_iff_norm.1 (hKs (hNK i.property))
  refine (one_sub_mul_integral_norm_sub_le_integral_inf'_sup' hK hKne hKs hNK hP hPne).trans
    ((integral_inf'_sup'_le (m := m) (n := n) (ι := N) (κ := P) (fun i => i.val)
      (fun j => j.val) hNs (fun j => mem_sphere_zero_iff_norm.1 (hPs j.property))).trans
      (integral_inf'_sup'_le_integral_iInf_norm hK hKne hKs hN hNK hPs hNne hPne))

/-- **Gordon's escape through a mesh.**  For an `m × n` matrix `G` with independent standard
Gaussian entries and a nonempty compact set `K` of unit vectors,
`𝔼 ‖h‖ - w(K) ≤ 𝔼 min_{u ∈ K} ‖G u‖`, where `h` is a standard Gaussian vector of `ℝᵐ` and `w(K)`
is the Gaussian width. -/
theorem integral_norm_sub_gaussianWidth_le_integral_iInf_norm [DecidableEq n] [Nonempty m]
    {K : Set (EuclideanSpace ℝ n)} (hK : IsCompact K) (hKne : K.Nonempty)
    (hKs : K ⊆ sphere 0 1) :
    (∫ h, ‖h‖ ∂stdGaussian (EuclideanSpace ℝ m)) - K.gaussianWidth ≤
      ∫ x, (⨅ u : K, ‖(toMatrix x).toEuclideanLin (u : EuclideanSpace ℝ n)‖)
        ∂stdGaussian (EuclideanSpace ℝ (m × n)) := by
  set a := ∫ h, ‖h‖ ∂stdGaussian (EuclideanSpace ℝ m)
  set s := ∫ x, (⨅ u : K, ‖(toMatrix x).toEuclideanLin (u : EuclideanSpace ℝ n)‖)
    ∂stdGaussian (EuclideanSpace ℝ (m × n))
  set o := ∫ x, ‖toMatrix x‖ ∂stdGaussian (EuclideanSpace ℝ (m × n))
  have ha : 0 ≤ a := integral_nonneg fun _ => norm_nonneg _
  have ho : 0 ≤ o := integral_nonneg fun _ => norm_nonneg _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hη : 0 < ε / (a + o + 1) := by positivity
  have h := one_sub_mul_integral_norm_sub_le (m := m) hK hKne hKs (η := ⟨_, hη.le⟩) hη
  have hsmall : ε / (a + o + 1) * (a + o) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  change (1 - ε / (a + o + 1)) * a - K.gaussianWidth ≤ s + ε / (a + o + 1) * o at h
  linarith

/-- **The expected smallest singular value of a Gaussian matrix**, sharper form:
`𝔼 ‖h‖ - 𝔼 ‖g‖ ≤ 𝔼 σ_min(G)`, where `h` and `g` are standard Gaussian vectors of `ℝᵐ` and
`ℝⁿ`.  This is Gordon's escape through a mesh with `K` the whole unit sphere. -/
theorem integral_norm_sub_integral_norm_le_integral_minimalStretch [DecidableEq n]
    [Nonempty m] [Nonempty n] :
    (∫ h, ‖h‖ ∂stdGaussian (EuclideanSpace ℝ m)) -
        ∫ g, ‖g‖ ∂stdGaussian (EuclideanSpace ℝ n) ≤
      ∫ x, (toMatrix x).toEuclideanLin.minimalStretch
        ∂stdGaussian (EuclideanSpace ℝ (m × n)) := by
  set S : Set (EuclideanSpace ℝ n) := sphere 0 1
  have hSne : S.Nonempty := ⟨EuclideanSpace.single (Classical.arbitrary n) 1, by simp [S]⟩
  have : Nonempty S := hSne.to_subtype
  have h := integral_norm_sub_gaussianWidth_le_integral_iInf_norm (m := m) (isCompact_sphere _ _)
    hSne le_rfl
  have hmin (x : EuclideanSpace ℝ (m × n)) :
      (⨅ u : S, ‖(toMatrix x).toEuclideanLin (u : EuclideanSpace ℝ n)‖) =
        (toMatrix x).toEuclideanLin.minimalStretch := by
    exact (sInf_image' (s := S) (f := fun u => ‖(toMatrix x).toEuclideanLin u‖)).symm.trans
      (toMatrix x).toEuclideanLin.isLeast_minimalStretch.csInf_eq
  have hw : S.gaussianWidth ≤ ∫ g, ‖g‖ ∂stdGaussian (EuclideanSpace ℝ n) := by
    rw [Set.gaussianWidth_def]
    refine integral_mono (integrable_iSup_inner (isCompact_sphere _ _) hSne le_rfl)
      (IsGaussian.integrable_id (μ := stdGaussian (EuclideanSpace ℝ n))).norm fun g => ?_
    refine ciSup_le fun u => (real_inner_le_norm _ _).trans ?_
    rw [mem_sphere_zero_iff_norm.1 u.property, mul_one]
  simp only [hmin] at h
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

/-- The matrix with entries `x (i, j)` moves a vector `u` by at most `‖x‖ ‖u‖`. -/
private theorem norm_toEuclideanLin_toMatrix_le [DecidableEq n] (x : EuclideanSpace ℝ (m × n))
    (u : EuclideanSpace ℝ n) : ‖(toMatrix x).toEuclideanLin u‖ ≤ ‖x‖ * ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, sum_mul]
  refine sum_le_sum fun i _ => ?_
  have e : (toMatrix x).toEuclideanLin u i = ∑ j, x (i, j) * u j := by
    simp [Matrix.mulVec, dotProduct]
  rw [e]
  exact sum_mul_sq_le_sq_mul_sq univ (fun j => x (i, j)) fun j => u j

/-- The smallest singular value of the matrix with entries `x (i, j)` is `1`-Lipschitz in `x`. -/
theorem lipschitzWith_minimalStretch_toMatrix [DecidableEq n] :
    LipschitzWith 1 fun x : EuclideanSpace ℝ (m × n) =>
      (toMatrix x).toEuclideanLin.minimalStretch := by
  let L : EuclideanSpace ℝ (m × n) →ₗ[ℝ] EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
    { toFun := fun x => LinearMap.toContinuousLinearMap (toMatrix x).toEuclideanLin
      map_add' := fun x y => by
        have e : toMatrix (x + y) = toMatrix x + toMatrix y := by ext; simp
        simp only [e, map_add]
      map_smul' := fun c x => by
        have e : toMatrix (c • x) = c • toMatrix x := by ext; simp
        simp only [e, map_smul, RingHom.id_apply] }
  have hL : LipschitzWith 1 L := AddMonoidHomClass.lipschitz_of_bound_nnNorm L 1 fun x => by
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      (norm_toEuclideanLin_toMatrix_le x)
  simpa only [mul_one, Function.comp_def, L, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.coe_toContinuousLinearMap] using
    (LinearMap.lipschitzWith_minimalStretch (𝕜 := ℝ) (E := EuclideanSpace ℝ n)
      (F := EuclideanSpace ℝ m)).comp hL

/-- **Lower tail of the smallest singular value of a Gaussian matrix.** For an `m × n` matrix `G`
with independent standard Gaussian entries and `1 ≤ n ≤ m`,
`P(σ_min(G) ≤ (√m - √n) / 2) ≤ 2 exp (-(√m - √n)² / 8)`: Gordon's bound on the mean and the
Gaussian concentration of Lipschitz functions. -/
theorem measureReal_minimalStretch_le_half_sqrt_sub_le [DecidableEq n] [Nonempty n]
    (hnm : Fintype.card n ≤ Fintype.card m) :
    (stdGaussian (EuclideanSpace ℝ (m × n))).real
        {x | (toMatrix x).toEuclideanLin.minimalStretch ≤
          (√(Fintype.card m : ℝ) - √(Fintype.card n : ℝ)) / 2} ≤
      2 * Real.exp (-(√(Fintype.card m : ℝ) - √(Fintype.card n : ℝ)) ^ 2 / 8) := by
  set D := √(Fintype.card m : ℝ) - √(Fintype.card n : ℝ) with hD
  have hD0 : 0 ≤ D := sub_nonneg.2 (Real.sqrt_le_sqrt (Nat.cast_le.2 hnm))
  have hmean := sqrt_card_sub_sqrt_card_le_integral_minimalStretch (m := m) (n := n) hnm
  have h := measureReal_abs_sub_integral_ge_le_of_lipschitzWith_stdGaussian _
    (lipschitzWith_minimalStretch_toMatrix (m := m) (n := n)) (t := D / 2) (by positivity)
  refine (measureReal_mono fun x hx => ?_).trans (h.trans_eq ?_)
  · have hx' : (toMatrix x).toEuclideanLin.minimalStretch ≤ D / 2 := hx
    change D / 2 ≤ |(toMatrix x).toEuclideanLin.minimalStretch -
      ∫ y, (toMatrix y).toEuclideanLin.minimalStretch ∂stdGaussian (EuclideanSpace ℝ (m × n))|
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  · rw [NNReal.coe_one]
    ring_nf

end TauCeti.Probability

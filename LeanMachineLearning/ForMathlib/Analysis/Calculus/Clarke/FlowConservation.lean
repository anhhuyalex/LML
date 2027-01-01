/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.Calculus.Clarke.Basic
import LeanMachineLearning.ForMathlib.Analysis.Calculus.Clarke.EulerIdentity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Conserved quantities of gradient flows of locally Lipschitz functions

Let a function `f` on a Hilbert space be invariant under maps `Ψ s` which move each point `y` with
velocity `A y` at `s = 0`, where `A` is a bounded symmetric operator. Then `⟪w, A w⟫` is constant
along every gradient flow `w` of `f`, because its derivative is `-2 ⟪∇f(w), A w⟫ = 0`. This is the
form of Noether's theorem for gradient flows.

The function `f` only has to be Lipschitz near the curve. The flow is then a solution of
`w'(t) ∈ -∂f(w(t))` for almost every `t`, with Clarke's generalized gradient `∂f`. No chain rule for
`f ∘ w` is needed, because every generalized gradient at `w` is orthogonal to `A w`.

* `AbsolutelyContinuousOnInterval.inner_apply_self_eq`: the quadratic form `⟪w, A w⟫` is constant if
  `w'` is orthogonal to `A w` almost everywhere.
* `TauCeti.norm_sq_sub_norm_sq_eq_of_clarke_flow`: the conserved quantity `‖P w‖² - ‖Q w‖²`.
* `TauCeti.norm_sq_sub_norm_sq_eq_of_layer_scaling`: if `f` does not change when the component `i`
  is multiplied by `c` and the component `j` by `c⁻¹`, then `‖w i‖² - ‖w j‖²` is conserved.

## References

* S. S. Du, W. Hu and J. D. Lee, *Algorithmic regularization in learning deep homogeneous
  models: layers are automatically balanced*, NeurIPS 2018.
* M. Telgarsky, *Deep learning theory lecture notes* (2021), Lemma 9.3.
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {w : ℝ → E} {a b : ℝ}

/-- The quadratic form of a bounded operator is absolutely continuous along an absolutely continuous
curve. -/
theorem AbsolutelyContinuousOnInterval.inner_apply_self (hw : AbsolutelyContinuousOnInterval w a b)
    (A : E →L[ℝ] E) : AbsolutelyContinuousOnInterval (fun t ↦ ⟪w t, A (w t)⟫) a b := by
  obtain ⟨C, hC⟩ := hw.exists_bound
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC a left_mem_uIcc)
  have hlip : LipschitzOnWith (2 * C * ‖A‖).toNNReal (fun x ↦ ⟪x, A x⟫)
      (Metric.closedBall (0 : E) C) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [mem_closedBall_zero_iff] at hx hy
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm]
    have h : ⟪x, A x⟫ - ⟪y, A y⟫ = ⟪x - y, A x⟫ + ⟪y, A (x - y)⟫ := by
      simp only [inner_sub_left, map_sub, inner_sub_right]
      ring
    have h₁ : |⟪x - y, A x⟫| ≤ ‖x - y‖ * (‖A‖ * C) := (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (A.le_opNorm_of_le hx) (norm_nonneg _))
    have h₂ : |⟪y, A (x - y)⟫| ≤ C * (‖A‖ * ‖x - y‖) := (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hy (A.le_opNorm _) (norm_nonneg _) hC0)
    rw [h]
    linarith [abs_add_le ⟪x - y, A x⟫ ⟪y, A (x - y)⟫]
  exact hlip.comp_absolutelyContinuousOnInterval (fun t ht ↦ mem_closedBall_zero_iff.2 (hC t ht)) hw

/-- **A conserved quadratic form.** Let `w` be an absolutely continuous curve and `A` a bounded
symmetric operator. If `w'(t)` is orthogonal to `A (w t)` for almost every `t`, then `⟪w, A w⟫` has
the same value at both ends. -/
theorem AbsolutelyContinuousOnInterval.inner_apply_self_eq
    (hw : AbsolutelyContinuousOnInterval w a b) {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric)
    (h : ∀ᵐ t, t ∈ uIcc a b → ∃ v, HasDerivAt w v t ∧ ⟪v, A (w t)⟫ = 0) :
    ⟪w b, A (w b)⟫ = ⟪w a, A (w a)⟫ := by
  obtain ⟨C, hC⟩ := (hw.inner_apply_self A).const_of_ae_hasDerivAt_zero (by
    filter_upwards [h] with t ht hmem
    obtain ⟨v, hv, hv0⟩ := ht hmem
    refine (hv.inner ℝ (A.hasFDerivAt.comp_hasDerivAt t hv)).congr_deriv ?_
    have hs : ⟪w t, A v⟫ = ⟪A (w t), v⟫ := (hA (w t) v).symm
    change ⟪w t, A v⟫ + ⟪v, A (w t)⟫ = 0
    rw [hs, real_inner_comm, hv0, add_zero])
  rw [hC b right_mem_uIcc, hC a left_mem_uIcc]

namespace TauCeti

variable [CompleteSpace E] {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] {f : E → ℝ}

/-- **Conservation law for gradient flows of locally Lipschitz functions.** Let `w` be absolutely
continuous with `w'(t) ∈ -∂f(w(t))` for almost every `t`, where `∂f` is Clarke's generalized
gradient. Let `f` be Lipschitz near each point `w t` and invariant there under maps `Ψ s` with
velocity `P† P y - Q† Q y` at `s = 0`. Then `‖P w‖² - ‖Q w‖²` has the same value at both ends. -/
theorem norm_sq_sub_norm_sq_eq_of_clarke_flow (hw : AbsolutelyContinuousOnInterval w a b)
    (hf : ∀ t ∈ uIcc a b, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 (w t), LipschitzOnWith K f U)
    (hflow : ∀ᵐ t, t ∈ uIcc a b →
      ∃ ζ ∈ clarkeSubdiff f (w t), HasDerivAt w (-(InnerProductSpace.toDual ℝ E).symm ζ) t)
    (P : E →L[ℝ] F) (Q : E →L[ℝ] G) {Ψ : ℝ → E → E}
    (hΨ : ∀ t ∈ uIcc a b, Tendsto (fun p : E × ℝ ↦ p.2⁻¹ • (Ψ p.2 p.1 - p.1))
      (𝓝 (w t) ×ˢ 𝓝[≠] 0) (𝓝 (P.adjoint (P (w t)) - Q.adjoint (Q (w t)))))
    (hinv : ∀ t ∈ uIcc a b, ∀ᶠ p : E × ℝ in 𝓝 (w t) ×ˢ 𝓝[≠] 0, f (Ψ p.2 p.1) = f p.1) :
    ‖P (w b)‖ ^ 2 - ‖Q (w b)‖ ^ 2 = ‖P (w a)‖ ^ 2 - ‖Q (w a)‖ ^ 2 := by
  have hquad (x : E) : ⟪x, (P.adjoint ∘L P - Q.adjoint ∘L Q) x⟫ = ‖P x‖ ^ 2 - ‖Q x‖ ^ 2 := by
    simp [inner_sub_right, ContinuousLinearMap.adjoint_inner_right]
  rw [← hquad, ← hquad]
  refine hw.inner_apply_self_eq (fun x y ↦ ?_) ?_
  · simp [inner_sub_right, inner_sub_left, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_left]
  · filter_upwards [hflow] with t ht hmem
    obtain ⟨ζ, hζ, hd⟩ := ht hmem
    obtain ⟨K, U, hU, hK⟩ := hf t hmem
    refine ⟨_, hd, ?_⟩
    have h := apply_eq_of_mem_clarkeSubdiff_of_map_eq_mul (φ := fun _ ↦ 1) hK hU (hΨ t hmem)
      (hasDerivAt_const _ _) rfl (by simpa using hinv t hmem) hζ
    rw [zero_mul] at h
    change ⟪-(InnerProductSpace.toDual ℝ E).symm ζ, P.adjoint (P (w t)) - Q.adjoint (Q (w t))⟫ = 0
    rw [inner_neg_left, InnerProductSpace.toDual_symm_apply, h, neg_zero]

section Layers

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] [∀ i, CompleteSpace (V i)] {f : PiLp 2 V → ℝ}
  {w : ℝ → PiLp 2 V}

/-- **Gradient flow keeps the differences of the squared norms of the layers.** Let `f` be a
function of finitely many layers `w i`, Lipschitz near each point of the curve `w`, whose value does
not change if the layer `i` is multiplied by `c > 0` and the layer `j ≠ i` by `c⁻¹`. If `w` is
absolutely continuous and `w'(t) ∈ -∂f(w(t))` for almost every `t`, then `‖w i‖² - ‖w j‖²` has the
same value at both ends. -/
theorem norm_sq_sub_norm_sq_eq_of_layer_scaling (hw : AbsolutelyContinuousOnInterval w a b)
    (hf : ∀ t ∈ uIcc a b, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 (w t), LipschitzOnWith K f U)
    (hflow : ∀ᵐ t, t ∈ uIcc a b → ∃ ζ ∈ clarkeSubdiff f (w t),
      HasDerivAt w (-(InnerProductSpace.toDual ℝ (PiLp 2 V)).symm ζ) t)
    {i j : ι} (hij : i ≠ j)
    (hinv : ∀ c : ℝ, 0 < c → ∀ y : PiLp 2 V,
      f (WithLp.toLp 2 (Function.update (Function.update y i (c • y i)) j (c⁻¹ • y j))) = f y) :
    ‖w b i‖ ^ 2 - ‖w b j‖ ^ 2 = ‖w a i‖ ^ 2 - ‖w a j‖ ^ 2 := by
  have hadj (k : ι) (x : V k) :
      (PiLp.proj 2 V k : PiLp 2 V →L[ℝ] V k).adjoint x = PiLp.single 2 k x := by
    refine ext_inner_right ℝ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, Finset.sum_eq_single k]
    · simp
    · intro l _ hl
      simp [hl]
    · simp
  refine norm_sq_sub_norm_sq_eq_of_clarke_flow hw hf hflow (PiLp.proj 2 V i) (PiLp.proj 2 V j)
    (Ψ := fun s y ↦ WithLp.toLp 2
      (Function.update (Function.update y i ((1 + s) • y i)) j ((1 + s)⁻¹ • y j)))
    (fun t _ ↦ ?_) fun t _ ↦ ?_
  · have hy : Tendsto (Prod.fst : PiLp 2 V × ℝ → PiLp 2 V) (𝓝 (w t) ×ˢ 𝓝[≠] 0) (𝓝 (w t)) :=
      tendsto_fst
    have hs : Tendsto (fun p : PiLp 2 V × ℝ ↦ (1 + p.2)⁻¹) (𝓝 (w t) ×ˢ 𝓝[≠] 0) (𝓝 1) := by
      have h0 : Tendsto (Prod.snd : PiLp 2 V × ℝ → ℝ) (𝓝 (w t) ×ˢ 𝓝[≠] 0) (𝓝 0) :=
        tendsto_snd.mono_right nhdsWithin_le_nhds
      simpa using (h0.const_add 1).inv₀ (by simp)
    have hcomp (k : ι) := (((PiLp.proj 2 V k : PiLp 2 V →L[ℝ] V k).continuous.tendsto _).comp hy)
    have hlim := (((PiLp.proj 2 V i : PiLp 2 V →L[ℝ] V i).adjoint.continuous.tendsto _).comp
      (hcomp i)).sub (((PiLp.proj 2 V j : PiLp 2 V →L[ℝ] V j).adjoint.continuous.tendsto _).comp
        (hs.smul (hcomp j)))
    rw [one_smul] at hlim
    refine hlim.congr' ?_
    filter_upwards [tendsto_snd.eventually self_mem_nhdsWithin, tendsto_snd.eventually
      (nhdsWithin_le_nhds (lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)))] with p hp hp1
    have hp0 : p.2 ≠ 0 := hp
    have hp2 : 1 + p.2 ≠ 0 := by linarith
    have hsub {k : ι} (c : ℝ) (x : V k) : c • x - x = (c - 1) • x := by rw [sub_smul, one_smul]
    simp only [Function.comp_apply, hadj]
    ext k
    rcases eq_or_ne k j with rfl | hkj
    · have hc : p.2⁻¹ * ((1 + p.2)⁻¹ - 1) = -(1 + p.2)⁻¹ := by
        field_simp
        ring
      simp [hij.symm, hsub, smul_smul, hc]
    · rcases eq_or_ne k i with rfl | hki
      · simp [hkj, hsub, smul_smul, hp0]
      · simp [hkj, hki]
  · have ht : Tendsto (Prod.snd : PiLp 2 V × ℝ → ℝ) (𝓝 (w t) ×ˢ 𝓝[≠] 0) (𝓝 0) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    filter_upwards [ht.eventually (lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num))] with p hp
    exact hinv _ (by linarith) _

end Layers

end TauCeti

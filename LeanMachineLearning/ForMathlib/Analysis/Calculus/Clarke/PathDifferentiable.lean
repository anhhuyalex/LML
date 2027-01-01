/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.Calculus.Clarke.Basic
import LeanMachineLearning.ForMathlib.Analysis.Calculus.Clarke.EulerIdentity
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AbsolutelyContinuousOnInterval
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.MeasureTheory.Function.Jacobian.NullImage

/-!
# Path differentiable maps: the chain rule for nonsmooth functions along curves

Let `f` be a locally Lipschitz function and `w` an absolutely continuous curve. In general the chain
rule `(f ∘ w)'(t) = ζ (w'(t))` with a generalized gradient `ζ` of `f` at `w t` fails. It holds for
the functions which occur in practice, such as the output of a ReLU network as a function of its
weights. This file gives a class of maps which contains them and is closed under composition.

A locally Lipschitz map `f` between normed spaces is *path differentiable* if, for every absolutely
continuous curve `w` and almost every `t`, the difference quotients `(f (y + s • v) - f y) / s` in
the direction `v = w'(t)` converge as `y → w t` and `s → 0`. The base point `y` is not fixed, so
this is strict differentiability in the direction of the curve. The definition makes sense for maps
with values in a normed space, and no generalized gradients of such maps are needed.

* `PathDifferentiable.ae_hasDerivAt_comp`: **the chain rule.** For almost every `t` at which `w` has
  a derivative `v`, the function `f ∘ w` has the derivative `ζ v` for *every* generalized gradient
  `ζ` of `f` at `w t`.
* `PathDifferentiable.comp`, `PathDifferentiable.prodMk`, `PathDifferentiable.pi`: closure under
  composition and under finite products.
* `ContDiff.pathDifferentiable`: `C¹` maps are path differentiable.
* `LocallyLipschitz.pathDifferentiable_of_ae`: a locally Lipschitz function on `ℝ` which is strictly
  differentiable at almost every point is path differentiable. This contains all piecewise `C¹`
  activation functions.

## References

* J. Bolte and E. Pauwels, *Conservative set valued fields, automatic differentiation, stochastic
  gradient methods and deep learning*, Math. Program. 188 (2021), where a function is called path
  differentiable if the chain rule holds.
* D. Davis, D. Drusvyatskiy, S. Kakade and J. D. Lee, *Stochastic subgradient method converges on
  tame functions*, Found. Comput. Math. 20 (2020).
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A locally Lipschitz map `f` is *path differentiable* if for every absolutely continuous curve
`w` and almost every `t`, the following holds. If `w` has the derivative `v` at `t`, then the
difference quotients `(f (y + s • v) - f y) / s` converge as `y → w t` and `s → 0`. -/
@[mk_iff]
structure PathDifferentiable (f : E → F) : Prop where
  /-- A path differentiable map is locally Lipschitz. -/
  locallyLipschitz : LocallyLipschitz f
  /-- The difference quotients in the direction of the curve converge, also if the base point
  moves. -/
  ae_exists_tendsto : ∀ ⦃w : ℝ → E⦄ ⦃a b : ℝ⦄, AbsolutelyContinuousOnInterval w a b →
    ∀ᵐ t, t ∈ uIcc a b → ∀ v, HasDerivAt w v t → ∃ d, Tendsto
      (fun p : E × ℝ ↦ p.2⁻¹ • (f (p.1 + p.2 • v) - f p.1)) (𝓝 (w t) ×ˢ 𝓝[≠] 0) (𝓝 d)

/-- **Difference quotients of a Lipschitz map along a perturbed direction.** Let `f` be Lipschitz
near `x`, and let the difference quotients of `f` in the direction `v` converge to `d` as the base
point tends to `x`. If `y i → x`, `s i → 0`, `s i ≠ 0` and `v i → v`, then the difference quotients
of `f` at `y i` in the direction `v i` also converge to `d`. -/
theorem LocallyLipschitz.tendsto_slope_of_tendsto {f : E → F} (hf : LocallyLipschitz f) {x v : E}
    {d : F} (h : Tendsto (fun p : E × ℝ ↦ p.2⁻¹ • (f (p.1 + p.2 • v) - f p.1))
      (𝓝 x ×ˢ 𝓝[≠] 0) (𝓝 d))
    {α : Type*} {l : Filter α} {y u : α → E} {s : α → ℝ} (hy : Tendsto y l (𝓝 x))
    (hs : Tendsto s l (𝓝[≠] 0)) (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun i ↦ (s i)⁻¹ • (f (y i + s i • u i) - f (y i))) l (𝓝 d) := by
  obtain ⟨K, U, hU, hK⟩ := hf x
  have hs0 : Tendsto s l (𝓝 0) := hs.mono_right nhdsWithin_le_nhds
  have hmem (z : α → E) {e : E} (hz : Tendsto z l (𝓝 e)) : ∀ᶠ i in l, y i + s i • z i ∈ U :=
    (hy.add (hs0.smul hz)).eventually_mem (by simpa using hU)
  have hrest : Tendsto (fun i ↦ K * ‖v - u i‖) l (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := v)).sub hu).norm.const_mul (K : ℝ)
  refine (h.comp (hy.prodMk hs)).congr_dist
    (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_ hrest)
  filter_upwards [hmem _ tendsto_const_nhds, hmem u hu, hs.eventually self_mem_nhdsWithin]
    with i hi₁ hi₂ hi0
  have hlip := hK.dist_le_mul _ hi₁ _ hi₂
  simp only [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul] at hlip
  simp only [Function.comp_apply, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
    norm_inv]
  rw [inv_mul_le_iff₀ (norm_pos_iff.2 hi0)]
  exact hlip.trans_eq (by ring)

namespace PathDifferentiable

variable {f : E → F} {g : F → G}

/-- The derivative of `f ∘ w` is the limit of the difference quotients of `f` along the curve. -/
private theorem hasDerivAt_comp_of_tendsto (hf : LocallyLipschitz f) {w : ℝ → E} {t : ℝ} {v : E}
    {d : F} (hw : HasDerivAt w v t) (h : Tendsto (fun p : E × ℝ ↦
      p.2⁻¹ • (f (p.1 + p.2 • v) - f p.1)) (𝓝 (w t) ×ˢ 𝓝[≠] 0) (𝓝 d)) :
    HasDerivAt (fun t ↦ f (w t)) d t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hw ⊢
  refine (hf.tendsto_slope_of_tendsto h (tendsto_const_nhds (x := w t)) tendsto_id hw).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [id_eq, smul_inv_smul₀ hs, add_sub_cancel]

/-- **The chain rule along curves.** Let `f` be path differentiable and `w` absolutely continuous.
For almost every `t`, if `w` has the derivative `v` at `t`, then `f ∘ w` has the derivative `ζ v`
for every generalized gradient `ζ` of `f` at `w t`. -/
theorem ae_hasDerivAt_comp {f : E → ℝ} (hf : PathDifferentiable f) {w : ℝ → E} {a b : ℝ}
    (hw : AbsolutelyContinuousOnInterval w a b) :
    ∀ᵐ t, t ∈ uIcc a b → ∀ v, HasDerivAt w v t → ∀ ζ ∈ TauCeti.clarkeSubdiff f (w t),
      HasDerivAt (fun t ↦ f (w t)) (ζ v) t := by
  filter_upwards [hf.ae_exists_tendsto hw] with t ht hmem v hv ζ hζ
  obtain ⟨d, hd⟩ := ht hmem v hv
  obtain ⟨K, U, hU, hK⟩ := hf.locallyLipschitz (w t)
  have h : ζ v = d := TauCeti.apply_eq_of_mem_clarkeSubdiff_of_tendsto_slope_comp
    (Ψ := fun s y ↦ y + s • v) hK hU ?_ (hd.congr fun p ↦ ?_) hζ
  · exact h ▸ hasDerivAt_comp_of_tendsto hf.locallyLipschitz hv hd
  · refine (tendsto_const_nhds (x := v)).congr' ?_
    filter_upwards [tendsto_snd.eventually self_mem_nhdsWithin] with p hp
    rw [add_sub_cancel_left, inv_smul_smul₀ hp]
  · rw [smul_eq_mul, inv_mul_eq_div]

/-- **Compositions of path differentiable maps are path differentiable.** -/
theorem comp (hg : PathDifferentiable g) (hf : PathDifferentiable f) :
    PathDifferentiable fun x ↦ g (f x) := by
  refine ⟨hg.locallyLipschitz.comp hf.locallyLipschitz, fun w a b hw ↦ ?_⟩
  filter_upwards [hf.ae_exists_tendsto hw, hg.ae_exists_tendsto
    (hf.locallyLipschitz.comp_absolutelyContinuousOnInterval hw)] with t hft hgt hmem v hv
  obtain ⟨d, hd⟩ := hft hmem v hv
  obtain ⟨e, he⟩ := hgt hmem d (hasDerivAt_comp_of_tendsto hf.locallyLipschitz hv hd)
  refine ⟨e, (hg.locallyLipschitz.tendsto_slope_of_tendsto he
    ((hf.locallyLipschitz.continuous.tendsto (w t)).comp tendsto_fst) tendsto_snd hd).congr' ?_⟩
  filter_upwards [tendsto_snd.eventually self_mem_nhdsWithin] with p hp
  simp only [Function.comp_apply, smul_inv_smul₀ hp, add_sub_cancel]

/-- A pair of path differentiable maps is path differentiable. -/
theorem prodMk {g : E → G} (hf : PathDifferentiable f) (hg : PathDifferentiable g) :
    PathDifferentiable fun x ↦ (f x, g x) := by
  refine ⟨hf.locallyLipschitz.prodMk hg.locallyLipschitz, fun w a b hw ↦ ?_⟩
  filter_upwards [hf.ae_exists_tendsto hw, hg.ae_exists_tendsto hw] with t hft hgt hmem v hv
  obtain ⟨d, hd⟩ := hft hmem v hv
  obtain ⟨e, he⟩ := hgt hmem v hv
  exact ⟨(d, e), hd.prodMk_nhds he⟩

/-- A finite family of path differentiable maps is path differentiable. -/
theorem pi {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
    [∀ i, NormedSpace ℝ (F i)] {f : ∀ i, E → F i} (hf : ∀ i, PathDifferentiable (f i)) :
    PathDifferentiable fun x i ↦ f i x := by
  refine ⟨fun x ↦ ?_, fun w a b hw ↦ ?_⟩
  · choose K U hU hK using fun i ↦ (hf i).locallyLipschitz x
    refine ⟨Finset.univ.sup K, ⋂ i, U i, iInter_mem.2 hU,
      LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
    refine (dist_pi_le_iff (by positivity)).2 fun i ↦ ?_
    refine ((hK i).dist_le_mul y (mem_iInter.1 hy i) z (mem_iInter.1 hz i)).trans ?_
    gcongr
    exact Finset.le_sup (Finset.mem_univ i)
  · filter_upwards [ae_all_iff.2 fun i ↦ (hf i).ae_exists_tendsto hw] with t ht hmem v hv
    choose d hd using fun i ↦ ht i hmem v hv
    exact ⟨d, tendsto_pi_nhds.2 hd⟩

end PathDifferentiable

/-- The difference quotients of a strictly differentiable map converge, also if the base point
moves. -/
theorem HasStrictFDerivAt.tendsto_slope {f : E → F} {f' : E →L[ℝ] F} {x : E}
    (hf : HasStrictFDerivAt f f' x) (v : E) :
    Tendsto (fun p : E × ℝ ↦ p.2⁻¹ • (f (p.1 + p.2 • v) - f p.1)) (𝓝 x ×ˢ 𝓝[≠] 0) (𝓝 (f' v)) := by
  have hψ : Tendsto (fun p : E × ℝ ↦ (p.1 + p.2 • v, p.1)) (𝓝 x ×ˢ 𝓝[≠] 0) (𝓝 (x, x)) := by
    refine Tendsto.mono_left ?_ (prod_mono le_rfl nhdsWithin_le_nhds)
    rw [← nhds_prod_eq]
    exact ((continuous_fst.add (continuous_snd.smul continuous_const)).prodMk
      continuous_fst).tendsto' _ _ (by simp)
  have ho : (fun p : E × ℝ ↦ f (p.1 + p.2 • v) - f p.1 - p.2 • f' v) =o[𝓝 x ×ˢ 𝓝[≠] 0]
      fun p ↦ p.2 := by
    refine ((hf.isLittleO.comp_tendsto hψ).congr_left fun p ↦ ?_).trans_isBigO
      (Asymptotics.isBigO_of_le' (c := ‖v‖) _ fun p ↦ ?_)
    · simp
    · simp [norm_smul, mul_comm]
  have h := ho.tendsto_inv_smul_nhds_zero.add_const (f' v)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [tendsto_snd.eventually self_mem_nhdsWithin] with p hp
  rw [smul_sub, inv_smul_smul₀ hp, sub_add_cancel]

/-- A `C¹` map is path differentiable. -/
theorem ContDiff.pathDifferentiable {f : E → F} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f)
    (hn : n ≠ 0) : PathDifferentiable f :=
  ⟨(hf.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)).locallyLipschitz,
    fun _ _ _ _ ↦ .of_forall fun _ _ v _ ↦
      ⟨_, (hf.contDiffAt.hasStrictFDerivAt (hf.differentiable hn _).hasFDerivAt hn).tendsto_slope
        v⟩⟩

/-- A `C¹` function of a path differentiable map is path differentiable. -/
theorem ContDiff.comp_pathDifferentiable {g : F → G} {f : E → F} {n : WithTop ℕ∞}
    (hg : ContDiff ℝ n g) (hn : n ≠ 0) (hf : PathDifferentiable f) :
    PathDifferentiable fun x ↦ g (f x) :=
  (hg.pathDifferentiable hn).comp hf

/-- **Locally Lipschitz functions of one variable which are strictly differentiable almost
everywhere are path differentiable.** If a curve spends a positive time in the exceptional null set,
its derivative vanishes at almost all these times. -/
theorem LocallyLipschitz.pathDifferentiable_of_ae {f : ℝ → F} (hf : LocallyLipschitz f)
    (h : ∀ᵐ x, ∃ f' : ℝ →L[ℝ] F, HasStrictFDerivAt f f' x) : PathDifferentiable f := by
  refine ⟨hf, fun w a b _ ↦ ?_⟩
  have h0 := TauCeti.ae_deriv_eq_zero_of_volume_image_eq_zero (f := w) (f' := deriv w)
    (A := {t | DifferentiableAt ℝ w t ∧ ¬∃ f' : ℝ →L[ℝ] F, HasStrictFDerivAt f f' (w t)})
    (fun t ht ↦ ht.1.hasDerivAt.hasDerivWithinAt)
    (measure_mono_null (by rintro _ ⟨t, ht, rfl⟩; exact ht.2) (ae_iff.1 h))
  filter_upwards [h0] with t ht _ v hv
  by_cases hf' : ∃ f' : ℝ →L[ℝ] F, HasStrictFDerivAt f f' (w t)
  · exact ⟨_, hf'.choose_spec.tendsto_slope v⟩
  · have hv0 : v = 0 := hv.deriv ▸ ht ⟨hv.differentiableAt, hf'⟩
    exact ⟨0, by simp [hv0]⟩

/-- **The positive part is path differentiable**, that is, the ReLU activation. -/
theorem pathDifferentiable_posPart : PathDifferentiable fun x : ℝ ↦ max x 0 := by
  refine (LipschitzWith.id.max_const 0).locallyLipschitz.pathDifferentiable_of_ae ?_
  filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with x hx
  rcases lt_or_gt_of_ne (show x ≠ 0 from hx) with hx | hx
  · refine ⟨0, (hasStrictFDerivAt_const 0 x).congr_of_eventuallyEq ?_⟩
    filter_upwards [gt_mem_nhds hx] with y hy using (max_eq_right hy.le).symm
  · refine ⟨.id ℝ ℝ, (hasStrictFDerivAt_id x).congr_of_eventuallyEq ?_⟩
    filter_upwards [lt_mem_nhds hx] with y hy using (max_eq_left hy.le).symm

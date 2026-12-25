/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Compactness of the densities with exponentially Lipschitz growth

For `B ≥ 0`, the nonnegative functions `f` on `ℝ` with `f y ≤ f x exp (B |y - x|)` form, once
`f 0` is confined to a compact interval of `(0, ∞)`, a compact subset of `C(ℝ, ℝ)` for the
compact-open topology (Arzelà-Ascoli: the functions are bounded by `b exp (B |x|)` and
equicontinuous on bounded sets). If `η` has all exponential moments `∫ exp (B |x|) dη < ∞`, the
classes in `L¹(η)` of the elements with `∫ f dη = 1` form a norm-compact set
(`isCompact_exp_lipschitz_densities`): Talagrand's Lemma 6.7.15 (Section 6.7).

## Main declarations

* `MeasureTheory.continuous_of_exp_lipschitz`.
* `MeasureTheory.isCompact_setOf_exp_lipschitz`.
* `MeasureTheory.isCompact_exp_lipschitz_densities`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MeasureTheory

/-- A function with `f y ≤ f x exp (B |y - x|)` for all `x, y` is continuous. -/
theorem continuous_of_exp_lipschitz {B : ℝ} {f : ℝ → ℝ}
    (h : ∀ x y, f y ≤ f x * Real.exp (B * |y - x|)) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hup : Tendsto (fun y => f x * Real.exp (B * |y - x|)) (𝓝 x) (𝓝 (f x)) := by
    have : Tendsto (fun y : ℝ => f x * Real.exp (B * |y - x|)) (𝓝 x)
        (𝓝 (f x * Real.exp (B * |x - x|))) :=
      (by fun_prop : Continuous fun y : ℝ => f x * Real.exp (B * |y - x|)).continuousAt.tendsto
    simpa using this
  have hlow : Tendsto (fun y => f x * Real.exp (-(B * |y - x|))) (𝓝 x) (𝓝 (f x)) := by
    have : Tendsto (fun y : ℝ => f x * Real.exp (-(B * |y - x|))) (𝓝 x)
        (𝓝 (f x * Real.exp (-(B * |x - x|)))) :=
      (by fun_prop : Continuous fun y : ℝ => f x * Real.exp (-(B * |y - x|))).continuousAt.tendsto
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun y => ?_) (fun y => h x y)
  have := h y x
  rw [abs_sub_comm] at this
  calc f x * Real.exp (-(B * |y - x|)) ≤ f y * Real.exp (B * |y - x|) * Real.exp (-(B * |y - x|)) :=
        mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
    _ = f y := by rw [mul_assoc, ← Real.exp_add]; simp

/-- The bound `f x ≤ b exp (B |x|)` for an exponentially Lipschitz `f` with `f 0 ≤ b`. -/
private theorem le_mul_exp_of_exp_lipschitz {B b : ℝ} {f : ℝ → ℝ}
    (h : ∀ x y, f y ≤ f x * Real.exp (B * |y - x|)) (hb : f 0 ≤ b) (x : ℝ) :
    f x ≤ b * Real.exp (B * |x|) := by
  have := h 0 x
  rw [sub_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le)

/-- The functions of `isCompact_setOf_exp_lipschitz` form a closed set for the pointwise
topology. -/
private theorem isClosed_setOf_exp_lipschitz (B a b : ℝ) :
    IsClosed {φ : ℝ → ℝ | (∀ x, 0 ≤ φ x) ∧ (∀ x y, φ y ≤ φ x * Real.exp (B * |y - x|)) ∧
      a ≤ φ 0 ∧ φ 0 ≤ b} := by
  simp only [ofPred_and, ofPred_forall]
  exact (isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)).inter
    ((isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le (continuous_apply y) ((continuous_apply x).mul continuous_const)).inter
    ((isClosed_le continuous_const (continuous_apply 0)).inter
      (isClosed_le (continuous_apply 0) continuous_const)))

/-- The functions of `isCompact_setOf_exp_lipschitz` are equicontinuous. -/
private theorem equicontinuous_setOf_exp_lipschitz {B : ℝ} (hB : 0 ≤ B) (a b : ℝ) :
    Equicontinuous fun (f : {f : C(ℝ, ℝ) | (∀ x, 0 ≤ f x) ∧
      (∀ x y, f y ≤ f x * Real.exp (B * |y - x|)) ∧ a ≤ f 0 ∧ f 0 ≤ b}) (x : ℝ) =>
        (f : C(ℝ, ℝ)) x := by
  intro x₀
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  set K : ℝ := |b| * Real.exp (B * (|x₀| + 1)) with hK
  have hg : Continuous fun y : ℝ => K * (Real.exp (B * |y - x₀|) - 1) := by fun_prop
  have hg0 : (fun y : ℝ => K * (Real.exp (B * |y - x₀|) - 1)) x₀ < ε := by simpa using hε
  filter_upwards [hg.continuousAt.eventually_lt continuousAt_const hg0,
    Metric.ball_mem_nhds x₀ one_pos] with y hy hy1 f
  obtain ⟨f, hf0, h, -, hb⟩ := f
  rw [Metric.mem_ball, Real.dist_eq] at hy1
  have hed : 0 ≤ Real.exp (B * |y - x₀|) - 1 :=
    sub_nonneg.2 (Real.one_le_exp (mul_nonneg hB (abs_nonneg _)))
  have hbd (z : ℝ) (hz : |z| ≤ |x₀| + 1) : f z ≤ K :=
    (le_mul_exp_of_exp_lipschitz h hb z).trans (by rw [hK]; gcongr; exact le_abs_self b)
  have hy2 : |y| ≤ |x₀| + 1 := by linarith [abs_sub_abs_le_abs_sub y x₀]
  have h1 := h x₀ y
  have h2 := h y x₀
  rw [abs_sub_comm] at h2
  have h3 := mul_le_mul_of_nonneg_right (hbd x₀ (by linarith)) hed
  have h4 := mul_le_mul_of_nonneg_right (hbd y hy2) hed
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Arzelà-Ascoli for exponentially Lipschitz functions.** For `B ≥ 0` and `0 ≤ b`, the
nonnegative functions with `f y ≤ f x exp (B |y - x|)` and `a ≤ f 0 ≤ b` form a compact subset of
`C(ℝ, ℝ)`. -/
theorem isCompact_setOf_exp_lipschitz {B : ℝ} (hB : 0 ≤ B) (a b : ℝ) :
    IsCompact {f : C(ℝ, ℝ) | (∀ x, 0 ≤ f x) ∧ (∀ x y, f y ≤ f x * Real.exp (B * |y - x|)) ∧
      a ≤ f 0 ∧ f 0 ≤ b} := by
  refine ArzelaAscoli.isCompact_of_equicontinuous _ ?_
    (equicontinuous_setOf_exp_lipschitz hB a b)
  have himg : ContinuousMap.toFun '' {f : C(ℝ, ℝ) | (∀ x, 0 ≤ f x) ∧
      (∀ x y, f y ≤ f x * Real.exp (B * |y - x|)) ∧ a ≤ f 0 ∧ f 0 ≤ b} =
      {φ : ℝ → ℝ | (∀ x, 0 ≤ φ x) ∧ (∀ x y, φ y ≤ φ x * Real.exp (B * |y - x|)) ∧
        a ≤ φ 0 ∧ φ 0 ≤ b} := by
    ext φ
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact hf
    · exact fun hφ => ⟨⟨φ, continuous_of_exp_lipschitz hφ.2.1⟩, hφ, rfl⟩
  rw [himg]
  exact (isCompact_univ_pi fun y : ℝ => (isCompact_Icc : IsCompact (Icc 0 (b *
    Real.exp (B * |y|))))).of_isClosed_subset (isClosed_setOf_exp_lipschitz B a b)
    fun φ hφ y _ => ⟨hφ.1 y, le_mul_exp_of_exp_lipschitz hφ.2.1 hφ.2.2.2 y⟩

section Lp

variable {B : ℝ} (η : Measure ℝ) [IsProbabilityMeasure η]
  (hη : ∀ c : ℝ, Integrable (fun x => Real.exp (c * |x|)) η)

omit [IsProbabilityMeasure η] in
/-- On a set of continuous functions with a common integrable bound, the map to `L¹` is continuous
for the topology of uniform convergence on compact sets. -/
private theorem continuous_toLp_of_forall_norm_le {S : Set C(ℝ, ℝ)} {g : ℝ → ℝ}
    (hg : Integrable g η) (hS : ∀ f : S, ∀ x, ‖(f : C(ℝ, ℝ)) x‖ ≤ g x)
    (hint : ∀ f : S, MemLp (fun x => (f : C(ℝ, ℝ)) x) 1 η) :
    Continuous fun f : S => (hint f).toLp _ := by
  have hnorm (a b : S) : ‖(hint a).toLp _ - (hint b).toLp _‖ =
      ∫ x, ‖(a : C(ℝ, ℝ)) x - (b : C(ℝ, ℝ)) x‖ ∂η := by
    rw [← MemLp.toLp_sub, L1.norm_eq_integral_norm]
    exact integral_congr_ae (by
      filter_upwards [((hint a).sub (hint b)).coeFn_toLp] with x hx
      rw [hx]; rfl)
  refine continuous_iff_seqContinuous.2 fun fk f hlim => ?_
  have hpt (x : ℝ) : Tendsto (fun k => (fk k : C(ℝ, ℝ)) x) atTop (𝓝 ((f : C(ℝ, ℝ)) x)) :=
    ((continuous_eval_const (F := C(ℝ, ℝ)) x).tendsto _).comp
      ((continuous_subtypeVal.tendsto f).comp hlim)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Function.comp_apply, hnorm]
  simpa using tendsto_integral_of_dominated_convergence (μ := η)
    (F := fun k x => ‖(fk k : C(ℝ, ℝ)) x - (f : C(ℝ, ℝ)) x‖) (f := fun _ => (0 : ℝ))
    (bound := fun x => g x + g x)
    (fun k => ((fk k : C(ℝ, ℝ)).continuous.sub
      (f : C(ℝ, ℝ)).continuous).norm.aestronglyMeasurable) (hg.add hg)
    (fun k => ae_of_all _ fun x => by
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add (hS (fk k) x) (hS f x)))
    (ae_of_all _ fun x => tendsto_iff_norm_sub_tendsto_zero.1 (hpt x))

include hη

/-- The value at `0` of an exponentially Lipschitz probability density lies between the inverses
of the exponential moments `∫ exp (B |x|) dη` and `∫ exp (-B |x|) dη`. -/
private theorem apply_zero_mem_Icc_of_exp_lipschitz {g : ℝ → ℝ} (hgint : Integrable g η)
    (hgI : ∫ x, g x ∂η = 1) (hg : ∀ x y, g y ≤ g x * Real.exp (B * |y - x|)) :
    g 0 ∈ Icc (∫ x, Real.exp (B * |x|) ∂η)⁻¹ (∫ x, Real.exp (-B * |x|) ∂η)⁻¹ := by
  constructor
  · rw [inv_eq_one_div, div_le_iff₀ (integral_exp_pos (hη B)), ← hgI, ← integral_const_mul]
    exact integral_mono hgint ((hη B).const_mul (g 0)) fun y => by simpa using hg 0 y
  · rw [inv_eq_one_div, le_div_iff₀ (integral_exp_pos (hη (-B))), ← hgI, ← integral_const_mul]
    refine integral_mono ((hη (-B)).const_mul (g 0)) hgint fun y => ?_
    calc g 0 * Real.exp (-B * |y|) ≤ g y * Real.exp (B * |0 - y|) * Real.exp (-B * |y|) :=
          mul_le_mul_of_nonneg_right (hg y 0) (Real.exp_pos _).le
      _ = g y := by rw [mul_assoc, ← Real.exp_add]; simp

/-- **Lemma 6.7.15.** If `η` has all exponential moments, the classes in `L¹(η)` of the
probability densities `f` with `f y ≤ f x exp (B |y - x|)` form a norm-compact set. -/
theorem isCompact_exp_lipschitz_densities (hB : 0 ≤ B) :
    IsCompact {X : Lp ℝ 1 η | 0 ≤ᵐ[η] X ∧ ∫ x, X x ∂η = 1 ∧
      ∃ f : ℝ → ℝ, f =ᵐ[η] X ∧ ∀ x y, f y ≤ f x * Real.exp (B * |y - x|)} := by
  set 𝓕 : Set C(ℝ, ℝ) := {f : C(ℝ, ℝ) | (∀ x, 0 ≤ f x) ∧
    (∀ x y, f y ≤ f x * Real.exp (B * |y - x|)) ∧ (∫ x, Real.exp (B * |x|) ∂η)⁻¹ ≤ f 0 ∧
      f 0 ≤ (∫ x, Real.exp (-B * |x|) ∂η)⁻¹} with h𝓕
  have hdom (f : 𝓕) (x : ℝ) : ‖(f : C(ℝ, ℝ)) x‖ ≤
      (∫ x, Real.exp (-B * |x|) ∂η)⁻¹ * Real.exp (B * |x|) := by
    rw [Real.norm_of_nonneg (f.property.1 x)]
    exact le_mul_exp_of_exp_lipschitz f.property.2.1 f.property.2.2.2 x
  have hbd := (hη B).const_mul (∫ x, Real.exp (-B * |x|) ∂η)⁻¹
  have hint (f : 𝓕) : MemLp (fun x => (f : C(ℝ, ℝ)) x) 1 η := memLp_one_iff_integrable.2 <|
    hbd.mono' (f : C(ℝ, ℝ)).continuous.aestronglyMeasurable (ae_of_all _ (hdom f))
  have : CompactSpace 𝓕 := isCompact_iff_compactSpace.1 (isCompact_setOf_exp_lipschitz hB _ _)
  have hΦc := continuous_toLp_of_forall_norm_le η hbd hdom hint
  have hG : Continuous fun f : 𝓕 => ∫ x, (f : C(ℝ, ℝ)) x ∂η :=
    (continuous_integral.comp hΦc).congr fun f => integral_congr_ae (hint f).coeFn_toLp
  convert (isClosed_eq hG (continuous_const (y := (1 : ℝ)))).isCompact.image hΦc using 1
  ext X
  constructor
  · rintro ⟨hX0, hX1, g, hgX, hg⟩
    have hg0 (x₀ : ℝ) : 0 ≤ g x₀ := by
      obtain ⟨y, hy, hy0⟩ := (hgX.and hX0).exists
      exact nonneg_of_mul_nonneg_left ((hy.symm ▸ hy0 : 0 ≤ g y).trans (hg x₀ y)) (Real.exp_pos _)
    have hgI : ∫ x, g x ∂η = 1 := (integral_congr_ae hgX).trans hX1
    exact ⟨⟨⟨g, continuous_of_exp_lipschitz hg⟩, hg0, hg, apply_zero_mem_Icc_of_exp_lipschitz η hη
      ((Lp.memLp X).integrable le_rfl |>.congr hgX.symm) hgI hg⟩, hgI,
      Lp.ext ((hint _).coeFn_toLp.trans hgX)⟩
  · rintro ⟨f, hf, rfl⟩
    refine ⟨?_, (integral_congr_ae (hint f).coeFn_toLp).trans hf, (f : C(ℝ, ℝ)),
      (hint f).coeFn_toLp.symm, f.property.2.1⟩
    filter_upwards [(hint f).coeFn_toLp] with x hx
    rw [hx]; exact f.property.1 x

end Lp

end MeasureTheory

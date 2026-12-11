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
  have hpos := Real.exp_pos (B * |y - x|)
  calc f x * Real.exp (-(B * |y - x|)) ≤ f y * Real.exp (B * |y - x|) * Real.exp (-(B * |y - x|)) :=
        mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
    _ = f y := by rw [mul_assoc, ← Real.exp_add]; simp

/-- **Arzelà-Ascoli for exponentially Lipschitz functions.** For `B ≥ 0` and `0 ≤ b`, the
nonnegative functions with `f y ≤ f x exp (B |y - x|)` and `a ≤ f 0 ≤ b` form a compact subset of
`C(ℝ, ℝ)`. -/
theorem isCompact_setOf_exp_lipschitz {B : ℝ} (hB : 0 ≤ B) (a b : ℝ) :
    IsCompact {f : C(ℝ, ℝ) | (∀ x, 0 ≤ f x) ∧ (∀ x y, f y ≤ f x * Real.exp (B * |y - x|)) ∧
      a ≤ f 0 ∧ f 0 ≤ b} := by
  set S : Set C(ℝ, ℝ) := {f : C(ℝ, ℝ) | (∀ x, 0 ≤ f x) ∧
    (∀ x y, f y ≤ f x * Real.exp (B * |y - x|)) ∧ a ≤ f 0 ∧ f 0 ≤ b} with hS
  have hbound : ∀ f ∈ S, ∀ x, f x ≤ b * Real.exp (B * |x|) := by
    rintro f ⟨-, h, -, hb⟩ x
    have := h 0 x
    simp only [sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le)
  refine ArzelaAscoli.isCompact_of_equicontinuous S ?_ ?_
  · set C0 : Set (ℝ → ℝ) := {φ | (∀ x, 0 ≤ φ x) ∧ (∀ x y, φ y ≤ φ x * Real.exp (B * |y - x|)) ∧
      a ≤ φ 0 ∧ φ 0 ≤ b} with hC0
    have himg : ContinuousMap.toFun '' S = C0 := by
      ext φ
      constructor
      · rintro ⟨f, hf, rfl⟩
        exact hf
      · intro hφ
        exact ⟨⟨φ, continuous_of_exp_lipschitz hφ.2.1⟩, hφ, rfl⟩
    have hclosed : IsClosed C0 := by
      have h1 : IsClosed {φ : ℝ → ℝ | ∀ x, 0 ≤ φ x} := by
        simp only [ofPred_forall]
        exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
      have h2 : IsClosed {φ : ℝ → ℝ | ∀ x y, φ y ≤ φ x * Real.exp (B * |y - x|)} := by
        simp only [ofPred_forall]
        exact isClosed_iInter fun x => isClosed_iInter fun y =>
          isClosed_le (continuous_apply y) ((continuous_apply x).mul continuous_const)
      have h3 : IsClosed {φ : ℝ → ℝ | a ≤ φ 0} := isClosed_le continuous_const (continuous_apply 0)
      have h4 : IsClosed {φ : ℝ → ℝ | φ 0 ≤ b} := isClosed_le (continuous_apply 0) continuous_const
      exact h1.inter (h2.inter (h3.inter h4))
    rw [himg]
    refine (isCompact_univ_pi fun y : ℝ => (isCompact_Icc : IsCompact (Icc 0 (b *
      Real.exp (B * |y|))))).of_isClosed_subset hclosed ?_
    intro φ hφ y _
    refine ⟨hφ.1 y, ?_⟩
    have := hφ.2.1 0 y
    simp only [sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right hφ.2.2.2 (Real.exp_pos _).le)
  · intro x₀
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    set K : ℝ := |b| * Real.exp (B * (|x₀| + 1)) with hK
    have hg : Continuous fun y : ℝ => K * (Real.exp (B * |y - x₀|) - 1) := by fun_prop
    have hg0 : (fun y : ℝ => K * (Real.exp (B * |y - x₀|) - 1)) x₀ < ε := by simpa using hε
    filter_upwards [hg.continuousAt.eventually_lt continuousAt_const hg0,
      Metric.ball_mem_nhds x₀ one_pos] with y hy hy1 f
    obtain ⟨f, hf⟩ := f
    set d : ℝ := |y - x₀| with hd
    have hd1 : d < 1 := by simpa [hd, Real.dist_eq] using hy1
    have hed : 1 ≤ Real.exp (B * d) := Real.one_le_exp (mul_nonneg hB (abs_nonneg _))
    have h1 := hf.2.1 x₀ y
    have h2 := hf.2.1 y x₀
    rw [abs_sub_comm] at h2
    have hfx : f x₀ ≤ |b| * Real.exp (B * (|x₀| + 1)) :=
      (hbound f hf x₀).trans (mul_le_mul (le_abs_self b) (Real.exp_le_exp.2 (by nlinarith [hB]))
        (Real.exp_pos _).le (abs_nonneg _))
    have hfy : f y ≤ |b| * Real.exp (B * (|x₀| + 1)) := by
      refine (hbound f hf y).trans (mul_le_mul (le_abs_self b) (Real.exp_le_exp.2 ?_)
        (Real.exp_pos _).le (abs_nonneg _))
      have : |y| ≤ |x₀| + 1 := by
        calc |y| = |x₀ + (y - x₀)| := by ring_nf
          _ ≤ |x₀| + |y - x₀| := abs_add_le _ _
          _ ≤ |x₀| + 1 := by linarith
      nlinarith [hB]
    have hf0 := hf.1 x₀
    have hfy0 := hf.1 y
    rw [Real.dist_eq, abs_lt]
    have hK0 : 0 ≤ K := by
      rw [hK]; positivity
    refine ⟨?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left (sub_nonneg.2 hed) hfy0,
        mul_nonneg hK0 (sub_nonneg.2 hed)]
    · nlinarith [mul_le_mul_of_nonneg_left (sub_nonneg.2 hed) hf0,
        mul_nonneg hK0 (sub_nonneg.2 hed)]

section Lp

variable {B : ℝ} (hB : 0 ≤ B) (η : Measure ℝ) [IsProbabilityMeasure η]
  (hη : ∀ c : ℝ, Integrable (fun x => Real.exp (c * |x|)) η)

include hη

/-- **Lemma 6.7.15.** If `η` has all exponential moments, the classes in `L¹(η)` of the
probability densities `f` with `f y ≤ f x exp (B |y - x|)` form a norm-compact set. -/
theorem isCompact_exp_lipschitz_densities (hB : 0 ≤ B) :
    IsCompact {X : Lp ℝ 1 η | 0 ≤ᵐ[η] X ∧ ∫ x, X x ∂η = 1 ∧
      ∃ f : ℝ → ℝ, f =ᵐ[η] X ∧ ∀ x y, f y ≤ f x * Real.exp (B * |y - x|)} := by
  set c₁ : ℝ := ∫ x, Real.exp (-B * |x|) ∂η with hc₁
  set c₂ : ℝ := ∫ x, Real.exp (B * |x|) ∂η with hc₂
  have hsupp : ∀ c : ℝ, 0 < η (Function.support fun x : ℝ => Real.exp (c * |x|)) := fun c => by
    have : (Function.support fun x : ℝ => Real.exp (c * |x|)) = univ :=
      eq_univ_of_forall fun x => (Real.exp_pos _).ne'
    rw [this, measure_univ]; exact one_pos
  have hc₁pos : 0 < c₁ :=
    (integral_pos_iff_support_of_nonneg (fun x => (Real.exp_pos _).le) (hη (-B))).2 (hsupp _)
  have hc₂pos : 0 < c₂ :=
    (integral_pos_iff_support_of_nonneg (fun x => (Real.exp_pos _).le) (hη B)).2 (hsupp _)
  set 𝓕 : Set C(ℝ, ℝ) := {f : C(ℝ, ℝ) | (∀ x, 0 ≤ f x) ∧
    (∀ x y, f y ≤ f x * Real.exp (B * |y - x|)) ∧ c₂⁻¹ ≤ f 0 ∧ f 0 ≤ c₁⁻¹} with h𝓕
  have h𝓕c : IsCompact 𝓕 := isCompact_setOf_exp_lipschitz hB _ _
  have hdom : ∀ f : 𝓕, ∀ x, ‖(f : C(ℝ, ℝ)) x‖ ≤ c₁⁻¹ * Real.exp (B * |x|) := fun f x => by
    obtain ⟨⟨hf0, h, -, hb⟩, -⟩ := (⟨f.2, trivial⟩ : (f : C(ℝ, ℝ)) ∈ 𝓕 ∧ True)
    rw [Real.norm_of_nonneg (hf0 x)]
    have := h 0 x
    simp only [sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le)
  have hint : ∀ f : 𝓕, Integrable (fun x => (f : C(ℝ, ℝ)) x) η := fun f =>
    Integrable.mono' ((hη B).const_mul c₁⁻¹) (f : C(ℝ, ℝ)).continuous.aestronglyMeasurable
      (Eventually.of_forall (hdom f))
  have : CompactSpace 𝓕 := isCompact_iff_compactSpace.1 h𝓕c
  set Φ : 𝓕 → Lp ℝ 1 η := fun f => (memLp_one_iff_integrable.2 (hint f)).toLp _ with hΦ
  have hΦc : Continuous Φ := by
    have hnorm : ∀ a b : 𝓕, ‖Φ a - Φ b‖ = ∫ x, ‖(a : C(ℝ, ℝ)) x - (b : C(ℝ, ℝ)) x‖ ∂η := by
      intro a b
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (Φ a) (Φ b), MemLp.coeFn_toLp (memLp_one_iff_integrable.2
        (hint a)), MemLp.coeFn_toLp (memLp_one_iff_integrable.2 (hint b))] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    refine continuous_iff_seqContinuous.2 fun fk f hlim => ?_
    have hpt : ∀ x, Tendsto (fun k => (fk k : C(ℝ, ℝ)) x) atTop (𝓝 ((f : C(ℝ, ℝ)) x)) :=
      fun x => ((continuous_eval_const (F := C(ℝ, ℝ)) x).tendsto _).comp
        ((continuous_subtype_val.tendsto f).comp hlim)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [Function.comp_apply, hnorm]
    have := tendsto_integral_of_dominated_convergence (μ := η)
      (F := fun k x => ‖(fk k : C(ℝ, ℝ)) x - (f : C(ℝ, ℝ)) x‖) (f := fun _ => (0 : ℝ))
      (bound := fun x => 2 * c₁⁻¹ * Real.exp (B * |x|))
      (fun k => ((fk k : C(ℝ, ℝ)).continuous.sub
        (f : C(ℝ, ℝ)).continuous).norm.aestronglyMeasurable)
      (by simpa [mul_assoc] using (hη B).const_mul (2 * c₁⁻¹))
      (fun k => Eventually.of_forall fun x => by
        simp only [norm_norm]
        calc ‖(fk k : C(ℝ, ℝ)) x - (f : C(ℝ, ℝ)) x‖ ≤ ‖(fk k : C(ℝ, ℝ)) x‖ + ‖(f : C(ℝ, ℝ)) x‖ :=
              norm_sub_le _ _
          _ ≤ _ := by linarith [hdom (fk k) x, hdom f x])
      (Eventually.of_forall fun x => tendsto_iff_norm_sub_tendsto_zero.1 (hpt x))
    simpa using this
  have hΦ0 : ∀ f : 𝓕, ∀ᵐ x ∂η, Φ f x = (f : C(ℝ, ℝ)) x := fun f =>
    MemLp.coeFn_toLp (memLp_one_iff_integrable.2 (hint f))
  have hG : Continuous fun f : 𝓕 => ∫ x, (f : C(ℝ, ℝ)) x ∂η := by
    have : (fun f : 𝓕 => ∫ x, (f : C(ℝ, ℝ)) x ∂η) = (fun X : Lp ℝ 1 η => ∫ x, X x ∂η) ∘ Φ :=
      funext fun f => (integral_congr_ae (hΦ0 f)).symm
    rw [this]
    exact continuous_integral.comp hΦc
  have hK : IsCompact {f : 𝓕 | ∫ x, (f : C(ℝ, ℝ)) x ∂η = 1} :=
    (isClosed_eq hG continuous_const).isCompact
  have himg : {X : Lp ℝ 1 η | 0 ≤ᵐ[η] X ∧ ∫ x, X x ∂η = 1 ∧
      ∃ f : ℝ → ℝ, f =ᵐ[η] X ∧ ∀ x y, f y ≤ f x * Real.exp (B * |y - x|)} =
      Φ '' {f : 𝓕 | ∫ x, (f : C(ℝ, ℝ)) x ∂η = 1} := by
    ext X
    constructor
    · rintro ⟨hX0, hX1, g, hgX, hg⟩
      have hg0 : ∀ x, 0 ≤ g x := fun x₀ => by
        by_contra hneg
        push Not at hneg
        have hall : ∀ y, g y < 0 := fun y =>
          (hg x₀ y).trans_lt (mul_neg_of_neg_of_pos hneg (Real.exp_pos _))
        obtain ⟨y, hy⟩ := (hgX.and hX0).exists
        have := hall y
        rw [hy.1] at this
        exact absurd hy.2 (not_le.2 this)
      set F : C(ℝ, ℝ) := ⟨g, continuous_of_exp_lipschitz hg⟩ with hF
      have hgint : Integrable g η := (Lp.memLp X).integrable le_rfl |>.congr hgX.symm
      have hgI : ∫ x, g x ∂η = 1 := (integral_congr_ae hgX).trans hX1
      have hup : 1 ≤ g 0 * c₂ := by
        rw [← hgI, hc₂, ← integral_const_mul]
        refine integral_mono hgint ((hη B).const_mul (g 0)) fun y => ?_
        have := hg 0 y
        simpa using this
      have hlow : g 0 * c₁ ≤ 1 := by
        rw [← hgI, hc₁, ← integral_const_mul]
        refine integral_mono ((hη (-B)).const_mul (g 0)) hgint fun y => ?_
        have h1 := hg y 0
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-B * |y|)).le
        have h3 : g 0 * Real.exp (-B * |y|) ≤ g y := by
          calc g 0 * Real.exp (-B * |y|) ≤ g y * Real.exp (B * |0 - y|) * Real.exp (-B * |y|) := h2
            _ = g y := by
              rw [mul_assoc, ← Real.exp_add]; simp
        exact h3
      have hFmem : F ∈ 𝓕 := ⟨hg0, hg, by
        change c₂⁻¹ ≤ g 0
        rw [inv_eq_one_div, div_le_iff₀ hc₂pos]; linarith, by
        change g 0 ≤ c₁⁻¹
        rw [inv_eq_one_div, le_div_iff₀ hc₁pos]; linarith⟩
      refine ⟨⟨F, hFmem⟩, ?_, ?_⟩
      · exact hgI
      · exact Lp.ext (EventuallyEq.trans (hΦ0 ⟨F, hFmem⟩) hgX)
    · rintro ⟨f, hf, rfl⟩
      obtain ⟨⟨hf0, h, -, -⟩, -⟩ := (⟨f.2, trivial⟩ : (f : C(ℝ, ℝ)) ∈ 𝓕 ∧ True)
      refine ⟨?_, ?_, (f : C(ℝ, ℝ)), EventuallyEq.symm (hΦ0 f), h⟩
      · filter_upwards [hΦ0 f] with x hx
        rw [hx]; exact hf0 x
      · rw [← hf]
        exact integral_congr_ae (hΦ0 f)
  rw [himg]
  exact hK.image hΦc

end Lp

end MeasureTheory

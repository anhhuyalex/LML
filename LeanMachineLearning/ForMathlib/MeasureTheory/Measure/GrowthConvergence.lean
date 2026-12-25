/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Convergence of measures against continuous functions with bounded growth

Let `w` be a nonnegative weight on a topological space. The measures `νs i` converge to `ν` with the
growth `w` if `∫ f dνs i → ∫ f dν` for every continuous real function `f` with `|f| ≤ C (1 + w)`.
For probability measures and `w x = ‖x‖ ^ 2` this is convergence in the Wasserstein distance of
order two. Here the masses can be different and can change with `i`, and `w` can be a one-sided
weight such as `(max x 0) ^ 2`.

## Main definitions

* `MeasureTheory.TendstoWithGrowth w νs l ν`: the convergence.

## Main results

* `MeasureTheory.TendstoWithGrowth.mono`: a smaller weight.
* `MeasureTheory.TendstoWithGrowth.map`: images under a continuous map.
* `MeasureTheory.tendstoWithGrowth_map`: images of one measure under a convergent family of maps.
* `MeasureTheory.tendstoWithGrowth_map_of_norm_le`: maps dominated by the identity.
-/

public section

open Filter Set
open scoped Topology

namespace MeasureTheory

variable {ι X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y]
  [MeasurableSpace Y] {l : Filter ι} {νs : ι → Measure X} {ν : Measure X} {w : X → ℝ} {w' : Y → ℝ}

/-- **Convergence of measures with the growth `w`**: the integrals of all continuous functions `f`
with `|f| ≤ C (1 + w)` converge. -/
def TendstoWithGrowth (w : X → ℝ) (νs : ι → Measure X) (l : Filter ι) (ν : Measure X) : Prop :=
  ∀ f : X → ℝ, Continuous f → (∃ C, ∀ x, |f x| ≤ C * (1 + w x)) →
    Tendsto (fun i => ∫ x, f x ∂νs i) l (𝓝 (∫ x, f x ∂ν))

/-- The definition of `TendstoWithGrowth`. -/
theorem tendstoWithGrowth_iff :
    TendstoWithGrowth w νs l ν ↔ ∀ f : X → ℝ, Continuous f →
      (∃ C, ∀ x, |f x| ≤ C * (1 + w x)) → Tendsto (fun i => ∫ x, f x ∂νs i) l (𝓝 (∫ x, f x ∂ν)) :=
  Iff.rfl

/-- The integrals of a continuous function with growth `w` converge. -/
theorem TendstoWithGrowth.tendsto_integral (h : TendstoWithGrowth w νs l ν) {f : X → ℝ}
    (hf : Continuous f) {C : ℝ} (hC : ∀ x, |f x| ≤ C * (1 + w x)) :
    Tendsto (fun i => ∫ x, f x ∂νs i) l (𝓝 (∫ x, f x ∂ν)) :=
  h f hf ⟨C, hC⟩

/-- A constant family converges. -/
theorem tendstoWithGrowth_const (w : X → ℝ) (l : Filter ι) (ν : Measure X) :
    TendstoWithGrowth w (fun _ => ν) l ν :=
  fun _ _ _ => tendsto_const_nhds

/-- The masses converge. -/
theorem TendstoWithGrowth.tendsto_measureReal_univ (h : TendstoWithGrowth w νs l ν)
    (hw : ∀ x, 0 ≤ w x) : Tendsto (fun i => (νs i).real univ) l (𝓝 (ν.real univ)) := by
  simpa using h.tendsto_integral (f := fun _ => 1) continuous_const (C := 1) fun x => by
    simpa using hw x

/-- Convergence along a filter gives convergence along every map into it. -/
theorem TendstoWithGrowth.comp {κ : Type*} {l' : Filter κ} (h : TendstoWithGrowth w νs l ν)
    {u : κ → ι} (hu : Tendsto u l' l) : TendstoWithGrowth w (fun k => νs (u k)) l' ν :=
  fun f hf hC => (h f hf hC).comp hu

/-- Convergence depends on the measures only. -/
theorem TendstoWithGrowth.congr (h : TendstoWithGrowth w νs l ν) {νs' : ι → Measure X}
    (e : ∀ i, νs i = νs' i) : TendstoWithGrowth w νs' l ν :=
  funext e ▸ h

omit [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] in
/-- Bounds for a composition with a map whose growth is controlled. -/
private theorem exists_abs_comp_le {φ : X → Y} {f : Y → ℝ} {K : ℝ} (hw' : ∀ y, 0 ≤ w' y)
    (hφ : ∀ x, 1 + w' (φ x) ≤ K * (1 + w x)) (hC : ∃ C, ∀ y, |f y| ≤ C * (1 + w' y)) :
    ∃ C, ∀ x, |f (φ x)| ≤ C * (1 + w x) := by
  obtain ⟨C, hC⟩ := hC
  refine ⟨|C| * K, fun x => (hC _).trans ?_⟩
  have h1 := hw' (φ x)
  calc C * (1 + w' (φ x)) ≤ |C| * (1 + w' (φ x)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith only [h1])
    _ ≤ |C| * (K * (1 + w x)) := mul_le_mul_of_nonneg_left (hφ x) (abs_nonneg C)
    _ = |C| * K * (1 + w x) := (mul_assoc _ _ _).symm

/-- Convergence with a growth implies convergence with every smaller growth. -/
theorem TendstoWithGrowth.mono (h : TendstoWithGrowth w νs l ν) {w₁ : X → ℝ}
    (hw₁ : ∀ x, 0 ≤ w₁ x) {K : ℝ} (hK : ∀ x, 1 + w₁ x ≤ K * (1 + w x)) :
    TendstoWithGrowth w₁ νs l ν :=
  fun f hf hC => h f hf (exists_abs_comp_le (φ := id) hw₁ hK hC)

variable [OpensMeasurableSpace X] [BorelSpace Y]

/-- **Images under a continuous map** whose growth is controlled. -/
theorem TendstoWithGrowth.map (h : TendstoWithGrowth w νs l ν) (hw' : ∀ y, 0 ≤ w' y) {φ : X → Y}
    (hφ : Continuous φ) {K : ℝ} (hK : ∀ x, 1 + w' (φ x) ≤ K * (1 + w x)) :
    TendstoWithGrowth w' (fun i => (νs i).map φ) l (ν.map φ) := by
  intro f hf hC
  have e (μ : Measure X) : ∫ y, f y ∂μ.map φ = ∫ x, f (φ x) ∂μ :=
    integral_map hφ.aemeasurable hf.stronglyMeasurable.aestronglyMeasurable
  simp only [e]
  exact h _ (hf.comp hφ) (exists_abs_comp_le hw' hK hC)

omit [TopologicalSpace X] [OpensMeasurableSpace X] in
/-- **Images of one measure under a convergent family of maps**, whose growth is controlled by one
integrable weight. The maps need only be a.e. measurable and converge a.e. -/
theorem tendstoWithGrowth_map [l.IsCountablyGenerated] [IsFiniteMeasure ν] (hw : Integrable w ν)
    (hw' : ∀ y, 0 ≤ w' y) {φs : ι → X → Y} {φ : X → Y} (hφs : ∀ i, AEMeasurable (φs i) ν)
    (hφ : AEMeasurable φ ν) {K : ℝ} (hK : ∀ᶠ i in l, ∀ᵐ x ∂ν, 1 + w' (φs i x) ≤ K * (1 + w x))
    (h : ∀ᵐ x ∂ν, Tendsto (fun i => φs i x) l (𝓝 (φ x))) :
    TendstoWithGrowth w' (fun i => ν.map (φs i)) l (ν.map φ) := by
  intro f hf ⟨C, hC⟩
  have e {ψ : X → Y} (hψ : AEMeasurable ψ ν) : ∫ y, f y ∂ν.map ψ = ∫ x, f (ψ x) ∂ν :=
    integral_map hψ hf.stronglyMeasurable.aestronglyMeasurable
  simp only [e hφ, fun i => e (hφs i)]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => |C| * (K * (1 + w x)))
    (Eventually.of_forall fun i => (hf.measurable.comp_aemeasurable (hφs i)).aestronglyMeasurable)
    ?_ (((integrable_const 1).add hw).const_mul K |>.const_mul |C|)
    (h.mono fun x hx => (hf.tendsto _).comp hx)
  filter_upwards [hK] with i hi
  filter_upwards [hi] with x hx
  have h1 := hw' (φs i x)
  exact (hC _).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith only [h1])).trans
    (mul_le_mul_of_nonneg_left hx (abs_nonneg C)))

/-- **Maps which do not increase the norm.** If they converge a.e. to the identity, the images of a
measure with a finite moment of order `p` converge with the growth `‖x‖ ^ p`. -/
theorem tendstoWithGrowth_map_of_norm_le {E : Type*} [SeminormedAddGroup E] [MeasurableSpace E]
    [BorelSpace E] [l.IsCountablyGenerated] {μ : Measure E} [IsFiniteMeasure μ] {p : ℕ}
    (hμ : Integrable (fun x => ‖x‖ ^ p) μ) {a : ι → E → E} (ha : ∀ i, AEMeasurable (a i) μ)
    (hle : ∀ i x, ‖a i x‖ ≤ ‖x‖) (h : ∀ᵐ x ∂μ, Tendsto (fun i => a i x) l (𝓝 x)) :
    TendstoWithGrowth (fun x => ‖x‖ ^ p) (fun i => μ.map (a i)) l μ := by
  have key := tendstoWithGrowth_map (l := l) (w' := fun x : E => ‖x‖ ^ p) (φ := id) (K := 1) hμ
    (fun _ => by positivity) ha aemeasurable_id (.of_forall fun i => .of_forall fun x => by
      rw [one_mul]
      exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (hle i x) p)) h
  rwa [Measure.map_id] at key

end MeasureTheory

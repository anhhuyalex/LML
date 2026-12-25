/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Calculus for convergence in measure

Closure properties of `TendstoInMeasure` along an arbitrary filter. Constant families are in
Tau Ceti (`tendstoInMeasure_const`).

* `tendstoInMeasure_add`, `tendstoInMeasure_sub`;
* `tendstoInMeasure_zero_of_abs_le`: domination by a sequence tending to `0` in measure;
* `tendstoInMeasure_congr_of_measure_ne_tendsto`: changing a sequence on events whose measure tends
  to `0` does not change the limit;
* `tendstoInMeasure_comp_of_continuousAt`, `tendstoInMeasure_comp_of_continuousWithinAt`,
  `tendstoInMeasure_comp_measurePreserving`: continuous mapping and transport along measure
  preserving maps;
* `tendstoInMeasure_trans`, `tendstoInMeasure_pi`, `tendstoInMeasure_sum_mul`,
  `tendstoInMeasure_mul`: two-stage approximation, finite families, sums of products;
* `tendstoInMeasure_inv_nat_mul`, `tendstoInMeasure_const_mul_inv_nat_mul`: a sequence converging in
  measure, divided by its index, tends to `0`;
* `tendsto_measure_le_edist_comp_of_continuousWithinAt`, `tendsto_measure_le_edist_prodMk`,
  `tendsto_measure_le_edist_const`, `forall_tendsto_measureReal_le_dist_iff`: continuous mapping,
  pairs and deterministic sequences for convergence to a
  constant when the space changes with the index;
* `tendstoInMeasure_matrix_inv`: inversion of convergent matrices over any finite index type;
* `TendstoInMeasure.exists_isCountablyGenerated`: convergence in measure along a filter holds along
  a coarser countably generated filter;
* `tendsto_integral_of_tendstoInMeasure_of_bounded`: bounded convergence for convergence in measure;
* `tendsto_lintegral_min_one_ofReal`, `tendsto_measure_of_le_lintegral_min_one`: if
  `P(Eₙ) ≤ ∫ min 1 (bₙ)` with `bₙ → 0` in measure, then `P(Eₙ) → 0` (the shape of the conditional
  Chebyshev bounds);
* `tendsto_measure_of_eventually_good_events`, `tendsto_measure_exists_gt_of_good_events`: bad sets
  that are excluded by good events of every confidence level have vanishing measure, on spaces that
  change with the index.
-/

@[expose]
public section

open MeasureTheory Filter
open scoped ENNReal

namespace MeasureTheory

section metric

variable {Ω ι E E₁ E₂ : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {l : Filter ι}
  [PseudoMetricSpace E] [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]

/-- Convergence in measure from a pointwise bound by a sum of two distances. -/
theorem tendstoInMeasure_of_dist_le_add {f : ι → Ω → E₁} {g : ι → Ω → E₂} {h : ι → Ω → E}
    {a : E₁} {b : E₂} {c : E}
    (hf : TendstoInMeasure μ f l (fun _ => a)) (hg : TendstoInMeasure μ g l (fun _ => b))
    (hle : ∀ n ω, dist (h n ω) c ≤ dist (f n ω) a + dist (g n ω) b) :
    TendstoInMeasure μ h l (fun _ => c) := by
  rw [tendstoInMeasure_iff_dist] at hf hg ⊢
  intro ε hε
  have h2 : 0 < ε / 2 := by linarith
  have hsum := (hf (ε / 2) h2).add (hg (ε / 2) h2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hsum)
    (fun _ => zero_le) fun n => ?_
  refine le_trans (measure_mono fun ω hω => ?_) (measure_union_le _ _)
  by_contra hne
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hne hω
  linarith [hle n ω, hne.1, hne.2]

/-- Sums of sequences converging in measure. -/
theorem tendstoInMeasure_add {F : Type*} [SeminormedAddCommGroup F] {f g : ι → Ω → F} {a b : F}
    (hf : TendstoInMeasure μ f l (fun _ => a)) (hg : TendstoInMeasure μ g l (fun _ => b)) :
    TendstoInMeasure μ (fun n ω => f n ω + g n ω) l (fun _ => a + b) :=
  tendstoInMeasure_of_dist_le_add hf hg fun _ _ => dist_add_add_le _ _ _ _

/-- Differences of sequences converging in measure. -/
theorem tendstoInMeasure_sub {F : Type*} [SeminormedAddCommGroup F] {f g : ι → Ω → F} {a b : F}
    (hf : TendstoInMeasure μ f l (fun _ => a)) (hg : TendstoInMeasure μ g l (fun _ => b)) :
    TendstoInMeasure μ (fun n ω => f n ω - g n ω) l (fun _ => a - b) :=
  tendstoInMeasure_of_dist_le_add hf hg fun _ _ => dist_sub_sub_le _ _ _ _

/-- **Domination.** If `|f n ω| ≤ g n ω` and `g n → 0` in measure then `f n → 0` in measure. -/
theorem tendstoInMeasure_zero_of_abs_le {f g : ι → Ω → ℝ}
    (hfg : ∀ n ω, |f n ω| ≤ g n ω) (hg : TendstoInMeasure μ g l (fun _ => 0)) :
    TendstoInMeasure μ f l (fun _ => 0) := by
  rw [tendstoInMeasure_iff_dist] at hg ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hg ε hε)
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω ⊢
  exact hω.trans ((hfg n ω).trans (le_abs_self _))

/-- **Domination of the square.** If `(f n ω)² ≤ g n ω` and `g n → 0` in measure then `f n → 0`
in measure. -/
theorem tendstoInMeasure_zero_of_sq_le {f g : ι → Ω → ℝ}
    (hfg : ∀ n ω, f n ω ^ 2 ≤ g n ω) (hg : TendstoInMeasure μ g l (fun _ => 0)) :
    TendstoInMeasure μ f l (fun _ => 0) := by
  rw [tendstoInMeasure_iff_dist] at hg ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hg (ε ^ 2) (by positivity))
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω ⊢
  have h1 : ε ^ 2 ≤ |f n ω| ^ 2 := pow_le_pow_left₀ hε.le hω 2
  rw [sq_abs] at h1
  exact h1.trans ((hfg n ω).trans (le_abs_self _))

/-- **Domination of the square on a good event.** If `(f n ω)² ≤ g n ω` whenever `ω ∈ good n`,
`g n → 0` in measure and `μ (good n)ᶜ → 0`, then `f n → 0` in measure. -/
theorem tendstoInMeasure_zero_of_sq_le_on_good {f g : ι → Ω → ℝ} {good : ι → Set Ω}
    (hfg : ∀ n ω, ω ∈ good n → f n ω ^ 2 ≤ g n ω)
    (hg : TendstoInMeasure μ g l (fun _ => 0))
    (hbad : Tendsto (fun n => μ (good n)ᶜ) l (nhds 0)) :
    TendstoInMeasure μ f l (fun _ => 0) := by
  rw [tendstoInMeasure_iff_dist] at hg ⊢
  intro ε hε
  have hsum := (hg (ε ^ 2) (by positivity)).add hbad
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hsum)
    (fun _ => zero_le) fun n => ?_
  refine le_trans (measure_mono fun ω hω => ?_) (measure_union_le _ _)
  by_cases h : ω ∈ good n
  · left
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω ⊢
    have h1 : ε ^ 2 ≤ |f n ω| ^ 2 := pow_le_pow_left₀ hε.le hω 2
    rw [sq_abs] at h1
    exact h1.trans ((hfg n ω h).trans (le_abs_self _))
  · exact Or.inr h

/-- **Changing a sequence on a vanishing event.** If `μ {f n ≠ g n} → 0` and `f n → c` in measure
then `g n → c` in measure. -/
theorem tendstoInMeasure_congr_of_measure_ne_tendsto {f g : ι → Ω → E} {c : E}
    (hne : Tendsto (fun n => μ {ω | f n ω ≠ g n ω}) l (nhds 0))
    (hf : TendstoInMeasure μ f l (fun _ => c)) :
    TendstoInMeasure μ g l (fun _ => c) := by
  rw [tendstoInMeasure_iff_dist] at hf ⊢
  intro ε hε
  have hsum := (hf ε hε).add hne
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hsum)
    (fun _ => zero_le) fun n => ?_
  refine le_trans (measure_mono fun ω hω => ?_) (measure_union_le _ _)
  by_cases h : f n ω = g n ω
  · exact Or.inl (by simpa [h] using hω)
  · exact Or.inr h

/-- **Changing a sequence on a vanishing event (set form).** If `f n = g n` on `good n`,
`μ (good n)ᶜ → 0` and `f n → c` in measure then `g n → c` in measure. -/
theorem tendstoInMeasure_congr_on_good {f g : ι → Ω → E} {c : E} {good : ι → Set Ω}
    (hfg : ∀ n ω, ω ∈ good n → f n ω = g n ω)
    (hbad : Tendsto (fun n => μ (good n)ᶜ) l (nhds 0))
    (hf : TendstoInMeasure μ f l (fun _ => c)) :
    TendstoInMeasure μ g l (fun _ => c) :=
  tendstoInMeasure_congr_of_measure_ne_tendsto
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbad (fun _ => zero_le)
      fun n => measure_mono fun ω hω => by
        by_contra h
        exact hω (hfg n ω (by simpa using h))) hf

/-- **Reverse transport along `fst`.** If `F n ∘ fst → c` in measure on a product with a probability
measure, then `F n → c` in measure on the first factor. No measurability of `F n` is needed
(`Measure.prod_prod` holds for arbitrary rectangles). -/
theorem tendstoInMeasure_of_comp_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure ν] {F : ι → α → E} {c : E}
    (h : TendstoInMeasure (μ.prod ν) (fun n (q : α × β) => F n q.1) l (fun _ => c)) :
    TendstoInMeasure μ F l (fun _ => c) := by
  rw [tendstoInMeasure_iff_dist] at h ⊢
  intro ε hε
  refine (h ε hε).congr fun n => ?_
  have : {q : α × β | ε ≤ dist (F n q.1) c} = {a : α | ε ≤ dist (F n a) c} ×ˢ Set.univ := by
    ext q; simp
  rw [this, Measure.prod_prod, measure_univ, mul_one]


end metric

section squeeze

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {l : Filter ι}

/-- If `b n → 0` in measure then `∫ min 1 (b n) → 0` (bounded convergence for the truncation). -/
theorem tendsto_lintegral_min_one_ofReal [IsFiniteMeasure μ] {b : ι → Ω → ℝ}
    (hb : TendstoInMeasure μ b l (fun _ => 0)) :
    Tendsto (fun n => ∫⁻ ω, min 1 (ENNReal.ofReal (b n ω)) ∂μ) l (nhds 0) := by
  rw [tendstoInMeasure_iff_dist] at hb
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧
      ENNReal.ofReal δ + ENNReal.ofReal δ * μ Set.univ ≤ ε := by
    by_cases htop : ε = ⊤
    · exact ⟨1, one_pos, by simp [htop]⟩
    · obtain ⟨M, hM, hμ⟩ : ∃ M : ℝ, 0 ≤ M ∧ μ Set.univ = ENNReal.ofReal M :=
        ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)).symm⟩
      have hε' : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
      refine ⟨ε.toReal / (2 * (M + 1)), by positivity, ?_⟩
      rw [hμ, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine (ENNReal.ofReal_le_ofReal ?_).trans (ENNReal.ofReal_toReal htop).le
      have : ε.toReal / (2 * (M + 1)) + ε.toReal / (2 * (M + 1)) * M = ε.toReal / 2 := by
        field_simp; ring
      linarith
  have hev : ∀ᶠ n in l, μ {ω | δ ≤ dist (b n ω) 0} ≤ ENNReal.ofReal δ := by
    have := (hb δ hδ0)
    exact (this.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hδ0)))
  filter_upwards [hev] with n hn
  calc ∫⁻ ω, min 1 (ENNReal.ofReal (b n ω)) ∂μ
      ≤ ∫⁻ ω, ({ω | δ ≤ dist (b n ω) 0}.indicator (1 : Ω → ℝ≥0∞) ω + ENNReal.ofReal δ) ∂μ := by
        refine lintegral_mono fun ω => ?_
        by_cases h : δ ≤ dist (b n ω) 0
        · simp only [Set.indicator_of_mem (show ω ∈ {ω | δ ≤ dist (b n ω) 0} from h),
            Pi.one_apply]
          exact (min_le_left _ _).trans le_self_add
        · have h' : b n ω ≤ δ := by
            simp only [Real.dist_eq, sub_zero, not_le] at h
            exact (le_abs_self _).trans h.le
          simp only [Set.indicator_of_notMem (show ω ∉ {ω | δ ≤ dist (b n ω) 0} from h),
            zero_add]
          exact (min_le_right _ _).trans (ENNReal.ofReal_le_ofReal h')
    _ = ∫⁻ ω, {ω | δ ≤ dist (b n ω) 0}.indicator (1 : Ω → ℝ≥0∞) ω ∂μ +
          ENNReal.ofReal δ * μ Set.univ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const]
    _ ≤ μ {ω | δ ≤ dist (b n ω) 0} + ENNReal.ofReal δ * μ Set.univ := by
        gcongr; exact lintegral_indicator_one_le _
    _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ * μ Set.univ := by gcongr
    _ ≤ ε := hδ

/-- **Chebyshev squeeze.** If `μ (E n) ≤ ∫ min 1 (b n)` and `b n → 0` in measure then
`μ (E n) → 0`. -/
theorem tendsto_measure_of_le_lintegral_min_one [IsFiniteMeasure μ] {E : ι → Set Ω}
    {b : ι → Ω → ℝ} (hE : ∀ᶠ n in l, μ (E n) ≤ ∫⁻ ω, min 1 (ENNReal.ofReal (b n ω)) ∂μ)
    (hb : TendstoInMeasure μ b l (fun _ => 0)) :
    Tendsto (fun n => μ (E n)) l (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_lintegral_min_one_ofReal hb) (Eventually.of_forall fun _ => zero_le) hE

end squeeze

section varying

/-! ### Convergence to a constant on varying spaces -/

variable {J E F : Type*} {l : Filter J} {α : J → Type*} {mα : ∀ j, MeasurableSpace (α j)}
  {μ : ∀ j, Measure (α j)}

/-- **Continuous mapping theorem on varying spaces.** If the probability that `X j` is `ε`-far from
the constant `y` under `μ j` tends to `0` for every `ε`, the same holds for `g ∘ X j` and `g y`,
when `g` is continuous at `y` within a set containing the values of the `X j`. -/
theorem tendsto_measure_le_edist_comp_of_continuousWithinAt [PseudoEMetricSpace E]
    [PseudoEMetricSpace F] {X : ∀ j, α j → E} {y : E} {g : E → F} {s : Set E}
    (hX : ∀ ε, 0 < ε → Tendsto (fun j => μ j {a | ε ≤ edist (X j a) y}) l (nhds 0))
    (hs : ∀ j a, X j a ∈ s) (hg : ContinuousWithinAt g s y) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun j => μ j {a | ε ≤ edist (g (X j a)) (g y)}) l (nhds 0) := by
  obtain ⟨δ, hδ, hδg⟩ := EMetric.continuousWithinAt_iff.mp hg ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hX δ hδ)
    (fun _ => zero_le) fun j => measure_mono fun a ha => ?_
  simp only [Set.mem_ofPred_eq] at ha ⊢
  by_contra hlt
  exact absurd (hδg (hs j a) (not_le.1 hlt)) (not_lt.mpr ha)

/-- A deterministic sequence converging to `y` converges to `y` on varying spaces. -/
theorem tendsto_measure_le_edist_const [PseudoEMetricSpace E] {c : J → E} {y : E}
    (h : Tendsto c l (nhds y)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun j => μ j {_a | ε ≤ edist (c j) y}) l (nhds 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(EMetric.tendsto_nhds.1 h) ε hε] with j hj
  simp [not_le.2 hj]

/-- Two convergences to constants on varying spaces give convergence of the pair. -/
theorem tendsto_measure_le_edist_prodMk [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    {X : ∀ j, α j → E} {Y : ∀ j, α j → F} {x : E} {y : F}
    (hX : ∀ ε, 0 < ε → Tendsto (fun j => μ j {a | ε ≤ edist (X j a) x}) l (nhds 0))
    (hY : ∀ ε, 0 < ε → Tendsto (fun j => μ j {a | ε ≤ edist (Y j a) y}) l (nhds 0))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun j => μ j {a | ε ≤ edist (X j a, Y j a) (x, y)}) l (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hX ε hε).add (hY ε hε)) (fun _ => zero_le) fun j => ?_
  refine (measure_mono fun a ha => ?_).trans (measure_union_le _ _)
  simpa [Prod.edist_eq] using ha

/-- For finite measures, convergence to a constant on varying spaces can be tested with the real
measure and the real distance. -/
theorem forall_tendsto_measureReal_le_dist_iff [PseudoMetricSpace E] [∀ j, IsFiniteMeasure (μ j)]
    {X : ∀ j, α j → E} {y : E} :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun j => (μ j).real {a | ε ≤ dist (X j a) y}) l (nhds 0)) ↔
      ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun j => μ j {a | ε ≤ edist (X j a) y}) l (nhds 0) := by
  have hset (j : J) {ε : ℝ} (hε : 0 < ε) :
      {a | ENNReal.ofReal ε ≤ edist (X j a) y} = {a | ε ≤ dist (X j a) y} := by
    ext a
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, edist_dist,
      ENNReal.ofReal_le_ofReal_iff dist_nonneg]
  have hreal (s : ∀ j, Set (α j)) : Tendsto (fun j => (μ j).real (s j)) l (nhds 0) ↔
      Tendsto (fun j => μ j (s j)) l (nhds 0) :=
    ENNReal.tendsto_toReal_zero_iff fun _ => measure_ne_top _ _
  refine ⟨fun h ε hε => ?_, fun h ε hε => ?_⟩
  · obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
      rcases eq_or_ne ε ⊤ with rfl | htop
      · exact ⟨1, one_pos, le_top⟩
      · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, ENNReal.ofReal_toReal_le⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((hreal _).1 (h δ hδ)) (fun _ => zero_le) fun j => measure_mono fun a ha => ?_
    rw [← hset j hδ]
    exact hδε.trans ha
  · simpa only [hreal, hset _ hε] using h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)

end varying

/-- A deterministic sequence converging to `a` converges in measure to `a`. -/
theorem tendstoInMeasure_of_tendsto {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {l : Filter ι} [PseudoEMetricSpace E] {c : ι → E} {a : E} (h : Tendsto c l (nhds a)) :
    TendstoInMeasure μ (fun i (_ : Ω) => c i) l (fun _ => a) :=
  fun _ hε => tendsto_measure_le_edist_const h hε

section general

/-- `Matrix` inherits its `PseudoEMetricSpace` structure from the underlying Pi type. Mathlib does
not register this instance directly for `Matrix` (to avoid a diamond with other norms such as the
operator or Frobenius norm — `Matrix` is a `def`, not `abbrev`, over `m → n → α`, so instance
search does not unfold it automatically), so it is registered here for all finite index types.
Needed so `tendstoInMeasure_comp_of_continuousAt` applies to `Matrix`-valued sequences. -/
instance instPseudoEMetricSpaceMatrix (ι κ R : Type*) [Fintype ι] [Fintype κ]
    [PseudoEMetricSpace R] : PseudoEMetricSpace (Matrix ι κ R) :=
  inferInstanceAs (PseudoEMetricSpace (ι → κ → R))

/-- The matching pseudo-metric instance is needed for the real-valued `dist` tail events used in
convergence-in-measure statements.  As above, it is inherited from the underlying finite Pi type. -/
instance instPseudoMetricSpaceMatrix (ι κ R : Type*) [Fintype ι] [Fintype κ]
    [PseudoMetricSpace R] : PseudoMetricSpace (Matrix ι κ R) :=
  inferInstanceAs (PseudoMetricSpace (ι → κ → R))

variable {J : Type*} {l : Filter J}

/-- **Continuous mapping on an invariant set.** If `f n → y` in probability, all values of `f`
lie in `s`, and `g` is continuous at `y` relative to `s`, then `g ∘ f n → g y` in probability.
This is the form needed for covariance matrices: `multivariateGaussian` is naturally continuous in
its covariance only on the positive-semidefinite cone. -/
theorem tendstoInMeasure_comp_of_continuousWithinAt
    {α E F : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    [PseudoEMetricSpace E] [PseudoEMetricSpace F] {f : J → α → E} {y : E} {g : E → F}
    {s : Set E} (hfg : TendstoInMeasure μ f l (fun _ => y))
    (hf : ∀ n a, f n a ∈ s) (hg : ContinuousWithinAt g s y) :
    TendstoInMeasure μ (fun n a => g (f n a)) l (fun _ => g y) := fun _ hε =>
  tendsto_measure_le_edist_comp_of_continuousWithinAt hfg hf hg hε

/-- **Continuous mapping theorem for convergence in probability to a constant.** If `f n → y` in
probability and `g` is continuous at `y`, then `g ∘ f n → g y` in probability. For example it turns
the inductive hypothesis `Φ_ℓ^{(n)} → Φ_ℓ` into `𝒞_φ(Φ_ℓ^{(n)}) → 𝒞_φ(Φ_ℓ)`. -/
theorem tendstoInMeasure_comp_of_continuousAt
    {α E F : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    [PseudoEMetricSpace E] [PseudoEMetricSpace F] {f : J → α → E} {y : E} {g : E → F}
    (hfg : TendstoInMeasure μ f l (fun _ => y)) (hg : ContinuousAt g y) :
    TendstoInMeasure μ (fun n a => g (f n a)) l (fun _ => g y) :=
  tendstoInMeasure_comp_of_continuousWithinAt (s := Set.univ) hfg (fun _ _ => Set.mem_univ _)
    hg.continuousWithinAt

/-- **Inverse of a convergent matrix sequence.** If `f n → M` in probability and `M` is invertible,
then `(f n)⁻¹ → M⁻¹` in probability: inversion is `det⁻¹ • adjugate`, continuous where `det ≠ 0`.
With positive-definite limits this yields
`‖Σ̂ₙ⁻¹‖ = O_ℙ(1)` for the empirical activation Gram. -/
theorem tendstoInMeasure_matrix_inv {α ι K : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    [NormedField K] [Fintype ι] [DecidableEq ι] {f : J → α → Matrix ι ι K} {M : Matrix ι ι K}
    (hf : TendstoInMeasure μ f l (fun _ => M)) (hM : IsUnit M.det) :
    TendstoInMeasure μ (fun n a => (f n a)⁻¹) l (fun _ => M⁻¹) := by
  refine tendstoInMeasure_comp_of_continuousAt
    (g := fun A : Matrix ι ι K => A⁻¹) hf ?_
  refine continuousAt_matrix_inv M ?_
  simp only [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ hM.ne_zero

/-- Positive-definite version of `tendstoInMeasure_matrix_inv`. -/
theorem tendstoInMeasure_matrix_inv_of_posDef {α ι : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} [Fintype ι] [DecidableEq ι] {f : J → α → Matrix ι ι ℝ} {M : Matrix ι ι ℝ}
    (hf : TendstoInMeasure μ f l (fun _ => M)) (hM : M.PosDef) :
    TendstoInMeasure μ (fun n a => (f n a)⁻¹) l (fun _ => M⁻¹) :=
  tendstoInMeasure_matrix_inv hf (isUnit_iff_ne_zero.mpr hM.det_pos.ne')

/-- A two-stage convergence-in-probability argument.  If `f n` is close in probability to a
possibly `n`-dependent intermediate approximation `g n`, and `g n` converges in probability to
`h`, then `f n` converges in probability to `h`.  The deep covariance induction uses this after
separating the fresh-layer empirical fluctuation from the deterministic covariance update. -/
theorem tendstoInMeasure_trans
    {α E : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    [PseudoMetricSpace E] {f g : J → α → E} {h : α → E}
    (hfg : ∀ ε : ℝ, 0 < ε →
      Filter.Tendsto (fun n => μ {a | ε ≤ dist (f n a) (g n a)}) l (nhds 0))
    (hgh : TendstoInMeasure μ g l h) :
    TendstoInMeasure μ f l h := by
  rw [tendstoInMeasure_iff_dist] at hgh ⊢
  intro ε hε
  have hhalf : 0 < ε / 2 := by linarith
  have hsum := (hfg (ε / 2) hhalf).add (hgh (ε / 2) hhalf)
  have hmono : ∀ n, μ {a | ε ≤ dist (f n a) (h a)} ≤
      μ {a | ε / 2 ≤ dist (f n a) (g n a)} +
        μ {a | ε / 2 ≤ dist (g n a) (h a)} := by
    intro n
    calc
      μ {a | ε ≤ dist (f n a) (h a)} ≤
          μ ({a | ε / 2 ≤ dist (f n a) (g n a)} ∪
            {a | ε / 2 ≤ dist (g n a) (h a)}) := by
        apply measure_mono
        intro a ha
        simp only [Set.mem_ofPred_eq] at ha ⊢
        by_cases hfg' : ε / 2 ≤ dist (f n a) (g n a)
        · exact Or.inl hfg'
        · right
          by_contra hgh'
          have hfg_lt : dist (f n a) (g n a) < ε / 2 := lt_of_not_ge hfg'
          have hgh_lt : dist (g n a) (h a) < ε / 2 := lt_of_not_ge hgh'
          have hlt : dist (f n a) (h a) < ε := by
            calc
              dist (f n a) (h a) ≤ dist (f n a) (g n a) + dist (g n a) (h a) :=
                dist_triangle _ _ _
              _ < ε / 2 + ε / 2 := add_lt_add hfg_lt hgh_lt
              _ = ε := by ring
          exact (not_lt_of_ge ha) hlt
      _ ≤ μ {a | ε / 2 ≤ dist (f n a) (g n a)} +
          μ {a | ε / 2 ≤ dist (g n a) (h a)} := measure_union_le _ _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hsum)
    (fun _ => zero_le) hmono

/-- **Coordinatewise convergence in measure implies joint convergence** for a finite family. -/
theorem tendstoInMeasure_pi {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {E : ι → Type*} [∀ i, PseudoMetricSpace (E i)] {f : J → Ω → ∀ i, E i} {c : ∀ i, E i}
    (h : ∀ i, TendstoInMeasure μ (fun n a => f n a i) l (fun _ => c i)) :
    TendstoInMeasure μ f l (fun _ => c) := by
  simp_rw [tendstoInMeasure_iff_dist] at h
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hsum : Filter.Tendsto (fun n => ∑ i, μ {a | ε ≤ dist (f n a i) (c i)}) l
      (nhds 0) := by
    simpa using tendsto_finsetSum (s := Finset.univ)
      (f := fun i n => μ {a | ε ≤ dist (f n a i) (c i)}) (a := fun _ => 0) fun i _ => h i ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) ?_
  intro n
  calc μ {a | ε ≤ dist (f n a) c}
      ≤ μ (⋃ i, {a | ε ≤ dist (f n a i) (c i)}) := by
        apply measure_mono
        intro a ha
        simp only [Set.mem_ofPred_eq] at ha
        by_contra hne
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hne
        push Not at hne
        exact (not_lt_of_ge ha) ((dist_pi_lt_iff hε).2 hne)
    _ ≤ ∑ i, μ {a | ε ≤ dist (f n a i) (c i)} := measure_iUnion_fintype_le _ _

/-- **Sums of products of convergent families.** If `a i n → a∞ i` and `b i n → b∞ i` in measure
for each index `i` of a finite set, then `∑ i, a i n * b i n → ∑ i, a∞ i * b∞ i` in measure. -/
theorem tendstoInMeasure_sum_mul {Ω ι R : Type*} [Fintype ι] [SeminormedRing R]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {a b : ι → J → Ω → R} {a' b' : ι → R}
    (ha : ∀ i, TendstoInMeasure μ (a i) l (fun _ => a' i))
    (hb : ∀ i, TendstoInMeasure μ (b i) l (fun _ => b' i)) :
    TendstoInMeasure μ (fun n ω => ∑ i, a i n ω * b i n ω) l
      (fun _ => ∑ i, a' i * b' i) := by
  have hpair : TendstoInMeasure μ (fun n ω => (Sum.elim (fun i => a i n ω) (fun i => b i n ω) :
      ι ⊕ ι → R)) l (fun _ => Sum.elim a' b') := by
    refine tendstoInMeasure_pi fun i => ?_
    cases i with
    | inl i => exact ha i
    | inr i => exact hb i
  have hcont : Continuous (fun v : ι ⊕ ι → R => ∑ i, v (Sum.inl i) * v (Sum.inr i)) := by
    fun_prop
  simpa using tendstoInMeasure_comp_of_continuousAt hpair hcont.continuousAt

/-- **Products of convergent sequences.** If `a n → a'` and `b n → b'` in measure then
`a n * b n → a' * b'` in measure (the one-term case of `tendstoInMeasure_sum_mul`). -/
theorem tendstoInMeasure_mul {Ω R : Type*} [SeminormedRing R] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {a b : J → Ω → R} {a' b' : R}
    (ha : TendstoInMeasure μ a l (fun _ => a'))
    (hb : TendstoInMeasure μ b l (fun _ => b')) :
    TendstoInMeasure μ (fun n ω => a n ω * b n ω) l (fun _ => a' * b') := by
  simpa using tendstoInMeasure_sum_mul (ι := Unit) (a := fun _ => a) (b := fun _ => b)
    (a' := fun _ => a') (b' := fun _ => b') (fun _ => ha) (fun _ => hb)

/-- Convergence in probability is preserved by precomposition with a measure-preserving map.
The explicit measurability hypotheses make the result applicable to the finite-dimensional
covariance maps used later without relying on an implicit completion of the source measure. -/
theorem tendstoInMeasure_comp_measurePreserving
    {α β E : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    {μ : Measure α} {ν : Measure β} [PseudoEMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {T : α → β} {f : J → β → E} {g : β → E}
    (hfg : TendstoInMeasure ν f l g) (hT : MeasurePreserving T μ ν)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g) :
    TendstoInMeasure μ (fun n a => f n (T a)) l (fun a => g (T a)) := by
  intro ε hε
  have hset : ∀ n, MeasurableSet {b | ε ≤ edist (f n b) (g b)} := fun n =>
    ((hf n).edist hg) measurableSet_Ici
  have heq : (fun n => μ {a | ε ≤ edist (f n (T a)) (g (T a))}) =
      fun n => ν {b | ε ≤ edist (f n b) (g b)} := by
    funext n
    change μ (T ⁻¹' {b | ε ≤ edist (f n b) (g b)}) = _
    rw [← hT.map_eq, Measure.map_apply hT.measurable (hset n)]
  rw [heq]
  exact hfg ε hε

/-- **Reduction to countably generated filters.** If `f n → g` in measure along `l`, then this also
holds along some countably generated filter `l' ≥ l`: the filter on which the measures of the sets
`{1 / (k + 1) ≤ edist (f n) g}` tend to `0` for every `k`. -/
theorem TendstoInMeasure.exists_isCountablyGenerated {α E : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} [EDist E] {f : J → α → E} {g : α → E} (hfg : TendstoInMeasure μ f l g) :
    ∃ l' : Filter J, l ≤ l' ∧ l'.IsCountablyGenerated ∧ TendstoInMeasure μ f l' g := by
  have h0 (k : ℕ) : (0 : ℝ≥0∞) < ((k : ℝ≥0∞) + 1)⁻¹ :=
    ENNReal.inv_pos.2 (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩)
  refine ⟨comap (fun n (k : ℕ) => μ {x | ((k : ℝ≥0∞) + 1)⁻¹ ≤ edist (f n x) (g x)}) (nhds 0),
    tendsto_iff_comap.1 (tendsto_pi_nhds.2 fun k => hfg _ (h0 k)), inferInstance, fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hε.ne'
  have hkε : ((k : ℝ≥0∞) + 1)⁻¹ ≤ ε := (ENNReal.inv_le_inv.2 le_self_add).trans hk.le
  have hlim := tendsto_pi_nhds.1 (tendsto_comap (x := nhds 0)
    (f := fun n (k : ℕ) => μ {x | ((k : ℝ≥0∞) + 1)⁻¹ ≤ edist (f n x) (g x)})) k
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun n => measure_mono fun x hx => hkε.trans hx

/-- **Bounded convergence for convergence in measure.** If `f n → g` in measure along any filter,
and the norms of the `f n` are bounded by one constant, then `∫ f n → ∫ g`. For a countably
generated filter this is dominated convergence along a subsequence that converges almost
everywhere, and `TendstoInMeasure.exists_isCountablyGenerated` reduces the general case to it. -/
theorem tendsto_integral_of_tendstoInMeasure_of_bounded
    {α E : Type*} {mα : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : J → α → E} {g : α → E}
    (hfg : TendstoInMeasure μ f l g)
    (hf_meas : ∀ n, AEStronglyMeasurable (f n) μ) (C : ℝ)
    (hf_bound : ∀ n, ∀ᵐ a ∂μ, ‖f n a‖ ≤ C) [IsFiniteMeasure μ] :
    Filter.Tendsto (fun n => ∫ a, f n a ∂μ) l (nhds (∫ a, g a ∂μ)) := by
  obtain ⟨l', hl, _, hfg⟩ := hfg.exists_isCountablyGenerated
  refine (Filter.tendsto_of_subseq_tendsto fun ns hns => ?_).mono_left hl
  obtain ⟨ms, -, hms_ae⟩ := (hfg.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  simpa using tendsto_integral_of_dominated_convergence (bound := fun _ => C)
    (fun k => hf_meas (ns (ms k))) (integrable_const C)
    (fun k => hf_bound (ns (ms k))) hms_ae

/-- If `f n → c` in measure then `n⁻¹ f n → 0` in measure. -/
theorem tendstoInMeasure_inv_nat_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {c : ℝ} (hf : TendstoInMeasure μ f atTop (fun _ => c)) :
    TendstoInMeasure μ (fun (n : ℕ) (ω : Ω) => (n : ℝ)⁻¹ * f n ω) atTop (fun _ => 0) := by
  simpa using tendstoInMeasure_mul (tendstoInMeasure_of_tendsto (μ := μ)
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)) hf

/-- If `f n → c` in measure then `a (n⁻¹ f n) → 0` in measure for every constant `a`. -/
theorem tendstoInMeasure_const_mul_inv_nat_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {f : ℕ → Ω → ℝ} {c : ℝ} (a : ℝ)
    (hf : TendstoInMeasure μ f atTop (fun _ => c)) :
    TendstoInMeasure μ (fun (n : ℕ) (ω : Ω) => a * ((n : ℝ)⁻¹ * f n ω)) atTop (fun _ => 0) := by
  simpa using tendstoInMeasure_mul (tendstoInMeasure_const (μ := μ) (l := atTop) fun _ => a)
    (tendstoInMeasure_inv_nat_mul hf)

end general

section GoodEvents

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsFiniteMeasure (μ i)] {Good : ∀ i, Ω i → Prop}

/-- **Bad sets excluded by good events of every confidence level have vanishing measure.** Let `μ i`
be finite measures and `Good i p` a property that holds almost surely (in applications, "the
trajectory with initial value `p` solves the differential equation"). Suppose that for every
confidence level `c > 0` and eventually in `i` there is an event `E` with `μ i Eᶜ ≤ c` such that no
`p ∈ E` with `Good i p` lies in `Bad i`. Then `μ i (Bad i)` tends to zero. No set need be
measurable, so `μ i` evaluates `Bad i` as an outer measure. -/
theorem tendsto_measure_of_eventually_good_events {Bad : ∀ i, Set (Ω i)}
    (hgood : ∀ i, ∀ᵐ p ∂(μ i), Good i p)
    (hev : ∀ c : ℝ, 0 < c → ∀ᶠ i in l, ∃ E : Set (Ω i), (μ i).real Eᶜ ≤ c ∧
      ∀ p ∈ E, Good i p → p ∉ Bad i) :
    Tendsto (fun i => μ i (Bad i)) l (nhds 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun κ hκ => ?_
  obtain ⟨c, -, hc, hcκ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hκ
  filter_upwards [hev c (ENNReal.ofReal_pos.1 hc)] with i ⟨E, hEc, hE⟩
  calc μ i (Bad i) ≤ μ i Eᶜ :=
        measure_mono_ae ((hgood i).mono fun p hg hp hpE => hE p hpE hg hp)
    _ = ENNReal.ofReal ((μ i).real Eᶜ) := (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ κ := (ENNReal.ofReal_le_ofReal hEc).trans hcκ.le

/-- **The supremum of a process tends to its bound in probability.** The special case of
`tendsto_measure_of_eventually_good_events` in which the bad set is "`D i p t` exceeds `b` at some
`t ∈ S`" and, for each confidence level `c`, the good event forces `D i p t ≤ ρ i` for a fixed
family `ρ` that tends to a limit `a < b`. -/
theorem tendsto_measure_exists_gt_of_good_events {T R : Type*} [LinearOrder R] [TopologicalSpace R]
    [OrderTopology R] {S : Set T} {D : ∀ i, Ω i → T → R} {a b : R}
    (hgood : ∀ i, ∀ᵐ p ∂(μ i), Good i p)
    (hev : ∀ c : ℝ, 0 < c → ∃ ρ : ι → R, Tendsto ρ l (nhds a) ∧
      ∀ᶠ i in l, ∃ E : Set (Ω i), (μ i).real Eᶜ ≤ c ∧
        ∀ p ∈ E, Good i p → ∀ t ∈ S, D i p t ≤ ρ i)
    (hab : a < b) :
    Tendsto (fun i => μ i {p | ∃ t ∈ S, b < D i p t}) l (nhds 0) :=
  tendsto_measure_of_eventually_good_events hgood fun c hc => by
    obtain ⟨ρ, hρ, hn⟩ := hev c hc
    filter_upwards [hn, hρ.eventually (gt_mem_nhds hab)] with i ⟨E, hEc, hE⟩ hlt
    exact ⟨E, hEc, fun p hp hg ⟨t, ht, hgt⟩ => hgt.not_ge ((hE p hp hg t ht).trans hlt.le)⟩

end GoodEvents

end MeasureTheory

end

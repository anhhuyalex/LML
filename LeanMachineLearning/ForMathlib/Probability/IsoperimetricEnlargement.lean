/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Probability.CDF
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# From the boundary measure of sets to the measure of their enlargements

Let `μ` be a probability measure on a metric space and let `F` be an increasing differentiable
function on the line. Assume that the measure of the enlargements of a closed set `B` with
`μ (B) = F (x)` grows at least at the rate `c F' (x)` at the radius `0`. Then `F (a) ≤ μ (A)`
implies `F (a + c t) ≤ μ (A_t)` for all `t ≥ 0`. So an isoperimetric inequality for the boundary
measure implies an inequality for enlargements of any size. The measure of `A_t` does not have to be
a continuous function of `t`.

It is necessary that `F'` is positive where `0 < F < 1`. This is not assumed in the exercise of
Boucheron, Lugosi and Massart. We give a counterexample without this assumption.

## Main results

* `ContinuousOn.le_of_monotoneOn_of_frequently_le`: a continuous function stays below an increasing
  function if it does not cross it from below to above at a point where they are equal.
* `ProbabilityTheory.le_measureReal_cthickening_of_frequently`: the theorem above.
* `ProbabilityTheory.le_measureReal_cthickening_of_le_liminf`: the version with the lower limit of
  `μ (B_r \ B) / r`.
* `ProbabilityTheory.exists_liminf_and_measureReal_cthickening_lt`: the counterexample.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 10.7.
-/

public section

open Filter MeasureTheory Metric Set TauCeti.Probability
open scoped Topology

/-- **A comparison principle for an increasing function.** Let `f` be continuous and `g` increasing
on `[a, b]`, with `f a ≤ g a`. If every point with `f x = g x` is a limit from the right of points
with `f y ≤ g y`, then `f b ≤ g b`. The function `g` can have jumps. -/
theorem ContinuousOn.le_of_monotoneOn_of_frequently_le {α β : Type*}
    [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α]
    [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β] {f g : α → β} {a b : α}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hg : MonotoneOn g (Icc a b)) (ha : f a ≤ g a)
    (h : ∀ x ∈ Ico a b, f x = g x → ∃ᶠ y in 𝓝[>] x, f y ≤ g y) : f b ≤ g b := by
  set s := {x ∈ Icc a b | f x ≤ g x}
  have has : a ∈ s := ⟨left_mem_Icc.2 hab, ha⟩
  have hs : BddAbove s := ⟨b, fun x hx ↦ hx.1.2⟩
  have hcI : sSup s ∈ Icc a b := ⟨le_csSup hs has, csSup_le ⟨a, has⟩ fun x hx ↦ hx.1.2⟩
  have hc : f (sSup s) ≤ g (sSup s) := by
    have : (𝓝[s] sSup s).NeBot := (isLUB_csSup ⟨a, has⟩ hs).nhdsWithin_neBot ⟨a, has⟩
    refine le_of_tendsto ((hf _ hcI).mono (sep_subset _ _ : s ⊆ Icc a b)) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hx.2.trans (hg hx.1 hcI (le_csSup hs hx))
  rcases hcI.2.eq_or_lt with hb | hb
  · rwa [hb] at hc
  have hr : ∃ᶠ y in 𝓝[>] sSup s, f y ≤ g y := by
    rcases hc.eq_or_lt with he | hlt
    · exact h _ ⟨hcI.1, hb⟩ he
    have : (𝓝[>] sSup s).NeBot := nhdsGT_neBot_of_exists_gt ⟨b, hb⟩
    have hsub : Ioc (sSup s) b ⊆ Icc a b := fun y hy ↦ ⟨hcI.1.trans hy.1.le, hy.2⟩
    have hft := ((hf _ hcI).mono hsub).tendsto
    rw [nhdsWithin_Ioc_eq_nhdsGT hb] at hft
    refine Eventually.frequently ?_
    filter_upwards [hft.eventually_lt_const hlt, Ioc_mem_nhdsGT hb] with y hy hyI
    exact hy.le.trans (hg hcI (hsub hyI) hyI.1.le)
  obtain ⟨y, hy, hyI⟩ := (hr.and_eventually (Ioc_mem_nhdsGT hb)).exists
  exact absurd (le_csSup hs ⟨⟨hcI.1.trans hyI.1.le, hyI.2⟩, hy⟩) hyI.1.not_ge

namespace ProbabilityTheory

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {F F' : ℝ → ℝ} {a c t : ℝ} {A : Set X}

/-- **From the boundary measure to enlargements** (compare Boucheron, Lugosi and Massart,
Exercise 10.7). Let `F` be increasing and differentiable, with a positive derivative where
`0 < F < 1`. Assume that for every closed set `B` with `μ (B) = F (x)` and every `r < c F' (x)`
there are arbitrarily small `d > 0` with `μ (B_d) - μ (B) > r d`. If `0 < F (a) ≤ μ (A)`, then
`F (a + c t) ≤ μ (A_t)` for all `t ≥ 0`. The set `A` does not need to be measurable. -/
theorem le_measureReal_cthickening_of_frequently (hF : Monotone F) (hF1 : ∀ x, F x ≤ 1)
    (hd : ∀ x, HasDerivAt F (F' x) x) (hpos : ∀ x, 0 < F x → F x < 1 → 0 < F' x) (hc : 0 ≤ c)
    (h : ∀ B : Set X, IsClosed B → ∀ x, μ.real B = F x → 0 < F x → F x < 1 → ∀ r < c * F' x,
      ∃ᶠ d in 𝓝[>] 0, r * d < μ.real (cthickening d B) - μ.real B)
    (ha0 : 0 < F a) (ha : F a ≤ μ.real A) (ht : 0 ≤ t) :
    F (a + c * t) ≤ μ.real (cthickening t A) := by
  have hG : Monotone fun s ↦ μ.real (cthickening s A) := fun s s' h ↦
    measureReal_mono (cthickening_mono h A)
  have hA (s : ℝ) : F a ≤ μ.real (cthickening s A) :=
    ha.trans (measureReal_mono (self_subset_cthickening A))
  rcases (measureReal_le_one (μ := μ) (s := cthickening t A)).eq_or_lt with h1 | h1
  · exact (hF1 _).trans_eq h1.symm
  rcases hc.eq_or_lt with rfl | hc
  · simpa using hA t
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x ↦ (hd x).continuousAt
  refine le_of_tendsto (x := 𝓝[<] c) (f := fun c' ↦ F (a + c' * t))
    ((hFc.comp (by fun_prop : Continuous fun c' ↦ a + c' * t)).tendsto c |>.mono_left
      nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsLT hc] with c' hc'
  refine ContinuousOn.le_of_monotoneOn_of_frequently_le (f := fun s ↦ F (a + c' * s)) ht
    (hFc.comp (by fun_prop)).continuousOn (hG.monotoneOn _) (by simpa using hA 0)
    fun s hs he ↦ ?_
  have hs1 : F (a + c' * s) < 1 := he.trans_lt ((hG hs.2.le).trans_lt h1)
  have hs0 : 0 < F (a + c' * s) :=
    ha0.trans_le (hF (le_add_of_nonneg_right (mul_nonneg hc'.1.le hs.1)))
  obtain ⟨r, hr, hr'⟩ := exists_between
    (mul_lt_mul_of_pos_right hc'.2 (hpos _ hs0 hs1))
  have hderiv : HasDerivAt (fun d ↦ F (a + c' * (s + d))) (c' * F' (a + c' * s)) 0 := by
    have hi : HasDerivAt (fun d ↦ a + c' * (s + d)) c' 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add s).const_mul c').const_add a
    have := HasDerivAt.comp (0 : ℝ) (h₂ := F) (h := fun d ↦ a + c' * (s + d))
      (by simpa using hd (a + c' * s)) hi
    simpa [mul_comm, Function.comp_def] using this
  have hslope := ((hasDerivAt_iff_tendsto_slope_zero.1 hderiv).eventually_lt_const hr).filter_mono
    (nhdsWithin_mono 0 fun d hd ↦ (mem_Ioi.1 hd).ne')
  have hfreq := (h _ isClosed_cthickening _ he.symm hs0 hs1 r hr').and_eventually
    (hslope.and self_mem_nhdsWithin)
  have hmap : Tendsto (fun d ↦ s + d) (𝓝[>] 0) (𝓝[>] s) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using ((continuous_const_add s).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with d hd using lt_add_of_pos_right s hd
  refine hmap.frequently (hfreq.mono fun d ⟨hd1, hd2, hd0⟩ ↦ ?_)
  have hd0' : 0 < d := hd0
  have hsub : μ.real (cthickening d (cthickening s A)) ≤ μ.real (cthickening (s + d) A) :=
    measureReal_mono (add_comm s d ▸ cthickening_cthickening_subset hd0'.le hs.1 A)
  rw [smul_eq_mul, inv_mul_lt_iff₀ hd0', add_zero, zero_add] at hd2
  linarith

/-- **From the boundary measure to enlargements**, with the lower limit of `μ (B_r \ B) / r`
(Boucheron, Lugosi and Massart, Exercise 10.7, with the additional assumption that the derivative
of `F` is positive where `0 < F < 1`). -/
theorem le_measureReal_cthickening_of_le_liminf [OpensMeasurableSpace X] (hF : Monotone F)
    (hF1 : ∀ x, F x ≤ 1) (hd : ∀ x, HasDerivAt F (F' x) x)
    (hpos : ∀ x, 0 < F x → F x < 1 → 0 < F' x) (hc : 0 ≤ c)
    (h : ∀ B : Set X, IsClosed B → ∀ x, μ.real B = F x → 0 < F x → F x < 1 →
      ENNReal.ofReal (c * F' x) ≤
        liminf (fun d ↦ μ (cthickening d B \ B) / ENNReal.ofReal d) (𝓝[>] 0))
    (ha0 : 0 < F a) (ha : F a ≤ μ.real A) (ht : 0 ≤ t) :
    F (a + c * t) ≤ μ.real (cthickening t A) := by
  refine le_measureReal_cthickening_of_frequently hF hF1 hd hpos hc
    (fun B hB x hx h0 h1 r hr ↦ ?_) ha0 ha ht
  refine Eventually.frequently ?_
  have hBd (d : ℝ) : μ.real (cthickening d B \ B) = μ.real (cthickening d B) - μ.real B :=
    measureReal_sdiff (self_subset_cthickening B) hB.measurableSet
  rcases lt_or_ge r 0 with hr0 | hr0
  · filter_upwards [self_mem_nhdsWithin] with d hd'
    rw [← hBd]
    exact (mul_neg_of_neg_of_pos hr0 hd').trans_le measureReal_nonneg
  have hlt := (ENNReal.ofReal_lt_ofReal_iff (hr0.trans_lt hr)).2 hr
  filter_upwards [eventually_lt_of_lt_liminf (hlt.trans_le (h B hB x hx h0 h1)),
    self_mem_nhdsWithin] with d hd1 hd0
  have hd0' : 0 < d := hd0
  rw [ENNReal.lt_div_iff_mul_lt (.inl (ENNReal.ofReal_pos.2 hd0').ne') (.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul hr0, ENNReal.ofReal_lt_iff_lt_toReal (mul_nonneg hr0 hd0'.le)
      (measure_ne_top _ _)] at hd1
  rw [← hBd]
  exact hd1

/-- The measure of a set for the uniform law on two points. -/
private theorem measureReal_dirac_zero_add_dirac_one {B : Set ℝ} (hB : MeasurableSet B) :
    ((2⁻¹ : ENNReal) • Measure.dirac (0 : ℝ) + (2⁻¹ : ENNReal) • Measure.dirac 1).real B =
      (B.indicator 1 0 + B.indicator 1 1) / 2 := by
  rw [measureReal_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ hB, Measure.dirac_apply' _ hB]
  by_cases h0 : (0 : ℝ) ∈ B <;> by_cases h1 : (1 : ℝ) ∈ B <;> simp [h0, h1]
  norm_num [ENNReal.inv_two_add_inv_two]

/-- **Counterexample to the exercise in the book.** Boucheron, Lugosi and Massart, Exercise 10.7, do
not assume that `F'` is positive. Let `P` give the mass `1 / 2` to the points `0` and `1`, and let
`F'` vanish where `F = 1 / 2`. Then the assumption on the boundary measure holds with `c = 1`,
because sets have the measure `0`, `1 / 2` or `1`. But the enlargements of `{0}` do not grow at
first. -/
theorem exists_liminf_and_measureReal_cthickening_lt :
    ∃ (P : Measure ℝ) (F F' : ℝ → ℝ), IsProbabilityMeasure P ∧ StrictMono F ∧
      Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 1) ∧ Continuous F' ∧
      (∀ x, HasDerivAt F (F' x) x) ∧
      (∀ B, MeasurableSet B → ∀ x, P.real B = F x → ENNReal.ofReal (F' x) ≤
        liminf (fun d ↦ P (thickening d B \ B) / ENNReal.ofReal d) (𝓝[>] 0)) ∧
      ∃ (A : Set ℝ) (a t : ℝ), MeasurableSet A ∧ 0 < t ∧ P.real A = F a ∧
        P.real (cthickening t A) < F (a + t) := by
  set Φ := cdf (gaussianReal 0 1)
  have hΦ : StrictMono Φ := strictMono_cdf_gaussianReal 0 one_ne_zero
  have hΦ0 : Φ 0 = 1 / 2 := by
    have h := TauCeti.Probability.cdf_gaussianReal_zero_one_neg 0
    rw [neg_zero] at h
    linarith
  have hF : StrictMono fun x ↦ 1 / 2 + 4 * (Φ x - 1 / 2) ^ 3 := fun x y hxy ↦ by
    have := (Odd.strictMono_pow (R := ℝ) (n := 3) (by decide)) (sub_lt_sub_right (hΦ hxy) (1 / 2))
    dsimp only at this ⊢
    linarith
  have hlim {l : Filter ℝ} {p : ℝ} (h : Tendsto Φ l (𝓝 p)) :
      Tendsto (fun x ↦ 1 / 2 + 4 * (Φ x - 1 / 2) ^ 3) l (𝓝 (1 / 2 + 4 * (p - 1 / 2) ^ 3)) :=
    (((h.sub_const _).pow 3).const_mul 4).const_add _
  refine ⟨(2⁻¹ : ENNReal) • Measure.dirac 0 + (2⁻¹ : ENNReal) • Measure.dirac 1, _,
    fun x ↦ 4 * (3 * (Φ x - 1 / 2) ^ 2 * gaussianPDFReal 0 1 x), ⟨?_⟩, hF, ?_, ?_, ?_, fun x ↦ ?_,
    fun B hB x hx ↦ ?_, {0}, 0, 1 / 2, measurableSet_singleton _, by norm_num, ?_, ?_⟩
  · simp [ENNReal.inv_two_add_inv_two]
  · have := hlim (tendsto_cdf_atBot (gaussianReal 0 1))
    norm_num at this
    exact this
  · have := hlim (tendsto_cdf_atTop (gaussianReal 0 1))
    norm_num at this
    exact this
  · have h1 : Continuous Φ := continuous_iff_continuousAt.2 fun x ↦
      (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
    have h2 : Continuous (gaussianPDFReal 0 1) := by
      rw [gaussianPDFReal_def]
      fun_prop
    fun_prop
  · have h := ((((hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).sub_const (1 / 2)).pow 3).const_mul
      4).const_add (1 / 2)
    simpa using h
  · have h0 : 0 < Φ x := cdf_gaussianReal_pos 0 one_ne_zero x
    have h1 : Φ x < 1 := (hΦ (lt_add_one x)).trans_le (cdf_le_one _ _)
    have hz : Φ x - 1 / 2 = 0 := by
      rw [measureReal_dirac_zero_add_dirac_one hB] at hx
      have hu : 1 / 2 + 4 * (Φ x - 1 / 2) ^ 3 < 1 := by nlinarith [sq_nonneg (Φ x - 1 / 2)]
      have hl : 0 < 1 / 2 + 4 * (Φ x - 1 / 2) ^ 3 := by nlinarith [sq_nonneg (Φ x - 1 / 2)]
      rw [← hx] at hu hl
      generalize Φ x - 1 / 2 = y at hx ⊢
      by_cases h0 : (0 : ℝ) ∈ B <;> by_cases h1 : (1 : ℝ) ∈ B <;> simp_all
    refine le_of_eq_of_le (ENNReal.ofReal_eq_zero.2 ?_) zero_le
    simp only [hz]
    norm_num
  · rw [measureReal_dirac_zero_add_dirac_one (measurableSet_singleton _), hΦ0]
    simp
  · rw [measureReal_dirac_zero_add_dirac_one isClosed_cthickening.measurableSet, zero_add,
      cthickening_singleton _ (by norm_num)]
    have := hΦ (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [hΦ0] at this
    have h3 : 0 < (Φ (1 / 2) - 1 / 2) ^ 3 := pow_pos (sub_pos.2 this) 3
    norm_num [indicator, Real.dist_eq]
    linarith

end ProbabilityTheory

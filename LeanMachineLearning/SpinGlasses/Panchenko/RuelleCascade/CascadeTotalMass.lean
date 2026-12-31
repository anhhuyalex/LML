/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.RankedPointsMarks
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.CascadeLaw
import LeanMachineLearning.ForMathlib.Probability.HasLaw

/-!
# The total mass of a Ruelle probability cascade

Let `w α = ∏ i, leafLabel u α i` be the weights of a Ruelle cascade of depth `r` with the parameters
`ζ 0 < ⋯ < ζ (r - 1)` in `(0, 1)`. The total mass `∑ α, w α` has the law of a constant times the
total mass of the points at the root. Its moments of order `a < ζ 0` are finite, so it is almost
surely finite, and its logarithm is square-integrable.

## Main results

* `SpinGlasses.identDistrib_tsum_cascade_succ`: the total mass in terms of the points at the root.
* `SpinGlasses.lintegral_tsum_cascade_rpow_lt_top`: the moments.
* `SpinGlasses.ae_cascade_pos_and_tsum_lt_top`: Lemma 2.4 of Panchenko's book.
* `SpinGlasses.memLp_two_log_tsum_cascade`, `SpinGlasses.integrable_log_tsum_cascade`: the
  logarithm.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 2.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SpinGlasses

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {r : ℕ} {ζ : ℕ → ℝ}
  {u : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}

/-- A cascade with labels in a space with one point. -/
theorem hasLaw_cascade_unit_labels (hu : HasLaw u cascadeLaw(ζ) P) :
    HasLaw (fun ω => (u ω, fun (_ : Σ p : ℕ, Fin p → ℕ) (_ : ℕ) => ()))
      (cascadeLaw(ζ).prod labelLaw(fun _ => Measure.dirac ())) P := by
  refine HasLaw.comp (Y := fun x => (x, fun (_ : Σ p : ℕ, Fin p → ℕ) (_ : ℕ) => ()))
    ⟨by fun_prop, ?_⟩ hu
  rw [← Measure.prod_dirac]
  congr 1
  refine Measure.ext fun s _ => ?_
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · simp [Subsingleton.eq_univ_of_nonempty hs]

/-- Almost surely the weights of all leaves of a Ruelle cascade are positive. -/
theorem ae_forall_prod_leafLabel_pos (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hu : HasLaw u cascadeLaw(ζ) P) :
    ∀ᵐ ω ∂P, ∀ α : Fin r → ℕ, ∏ i, leafLabel (u ω) α i ≠ 0 := by
  have h : ∀ᵐ ω ∂P, ∀ v : Σ p : ℕ, Fin p → ℕ, v.1 < r → ∀ n, 0 < u ω v n := by
    refine ae_all_iff.2 fun v => ae_all_iff.2 fun hv => ?_
    exact ((hasLaw_cascade_vertex hu v).ae_rankedZetaPoissonLaw (hζ0 _ hv) (hζ1 _ hv)).mono
      fun ω hω => hω.2.1
  exact h.mono fun ω hω α => Finset.prod_ne_zero_iff.2 fun i _ => (hω _ i.isLt _).ne'

/-- The total mass of a cascade of depth `r + 1` has the law of a constant times the total mass of
the points at the root. The constant is the norm in `L ^ ζ 0` of the total mass of the cascade of
depth `r` with the parameters `ζ 1, …, ζ r`. -/
theorem identDistrib_tsum_cascade_succ (hζ0 : 0 < ζ 0) (hζ1 : ζ 0 < 1)
    (hu : HasLaw u cascadeLaw(ζ) P) :
    IdentDistrib (fun ω => ∑' α : Fin (r + 1) → ℕ, ∏ i, leafLabel (u ω) α i)
      (fun ω => (∫⁻ s, (∑' β : Fin r → ℕ, ∏ i, leafLabel s β i) ^ ζ 0
        ∂cascadeLaw(fun p => ζ (p + 1))) ^ (ζ 0)⁻¹ * ∑' n, u ω ⟨0, Fin.elim0⟩ n) P P := by
  have h := identDistrib_tsum_ranked_mul_marks hζ0 hζ1
    (X := fun p : Unit × (((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → Unit)) =>
      ∑' β : Fin r → ℕ, ∏ i, leafLabel p.2.1 β i) (by fun_prop)
    (hasLaw_cascade_root_subtrees (τ := fun _ => Measure.dirac ()) (hasLaw_cascade_unit_labels hu))
  have h1 (ω : Ω) := tsum_prod_leafLabel_mul_cons (r := r) (u ω)
    (fun (_ : Σ p : ℕ, Fin p → ℕ) (_ : ℕ) => ()) fun _ => 1
  simp only [mul_one] at h1
  have hm : Measurable fun s : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞ =>
    (∑' β : Fin r → ℕ, ∏ i, leafLabel s β i) ^ ζ 0 := by fun_prop
  have hproj : HasLaw (fun p : Unit × (((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
      ((Σ p : ℕ, Fin p → ℕ) → ℕ → Unit)) => p.2.1) cascadeLaw(fun p => ζ (p + 1))
      ((Measure.dirac ()).prod (cascadeLaw(fun p => ζ (p + 1)).prod
        labelLaw(fun _ => Measure.dirac ()))) :=
    (hasLaw_fst_prod _ _).comp (hasLaw_snd_prod _ _)
  rw [← hproj.lintegral_comp (X := fun p : Unit × (((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
    ((Σ p : ℕ, Fin p → ℕ) → ℕ → Unit)) => p.2.1) hm.aemeasurable]
  simpa only [h1] using h

/-- **The moments of the total mass of a Ruelle cascade** of order `a < ζ 0` are finite (Panchenko,
proof of Lemma 2.4). -/
theorem lintegral_tsum_cascade_rpow_lt_top (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) (hu : HasLaw u cascadeLaw(ζ) P) {a : ℝ} (ha0 : 0 ≤ a)
    (ha : 0 < r → a < ζ 0) :
    ∫⁻ ω, (∑' α : Fin r → ℕ, ∏ i, leafLabel (u ω) α i) ^ a ∂P < ∞ := by
  have hm (r : ℕ) (a : ℝ) : Measurable fun s : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞ =>
    (∑' α : Fin r → ℕ, ∏ i, leafLabel s α i) ^ a := by fun_prop
  rw [hu.lintegral_comp (hm r a).aemeasurable]
  clear hu
  induction r generalizing ζ a with
  | zero => simp
  | succ r ih =>
    have h0 := hζ0 0 r.succ_pos
    have h1 := hζ1 0 r.succ_pos
    have hid := identDistrib_tsum_cascade_succ (r := r) h0 h1 (HasLaw.id (μ := cascadeLaw(ζ)))
    have hroot := (hasLaw_cascade_vertex (HasLaw.id (μ := cascadeLaw(ζ)))
      ⟨0, Fin.elim0⟩).lintegral_tsum_rpow_lt_top ha0 (ha r.succ_pos) h1
    refine ((hid.comp (u := fun x : ℝ≥0∞ => x ^ a) (by fun_prop)).lintegral_eq).trans_lt ?_
    simp only [Function.comp_def, ENNReal.mul_rpow_of_nonneg _ _ ha0]
    rw [lintegral_const_mul _ (by fun_prop)]
    refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ha0
      (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.2 h0.le) (ne_of_lt ?_)).ne) hroot
    exact ih (fun p hp => hζ0 _ (by omega)) (fun p hp => hζ1 _ (by omega))
      (fun p hp q hq hpq => hmono (by simpa using hp) (by simpa using hq) (by omega)) h0.le
      fun hr => hmono (by simp) (by simpa using hr) Nat.zero_lt_one

/-- **Lemma 2.4 (Panchenko).** Almost surely all the weights of a Ruelle cascade are positive, and
their sum is finite. -/
theorem ae_cascade_pos_and_tsum_lt_top (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) (hu : HasLaw u cascadeLaw(ζ) P) :
    ∀ᵐ ω ∂P, (∀ α : Fin r → ℕ, ∏ i, leafLabel (u ω) α i ≠ 0) ∧
      ∑' α : Fin r → ℕ, ∏ i, leafLabel (u ω) α i < ∞ := by
  refine (ae_forall_prod_leafLabel_pos hζ0 hζ1 hu).and ?_
  rcases r.eq_zero_or_pos with rfl | hr
  · exact .of_forall fun ω => by simp
  have h0 := hζ0 0 hr
  have hum := hu.aemeasurable
  have hm : AEMeasurable (fun ω => (∑' α : Fin r → ℕ, ∏ i, leafLabel (u ω) α i) ^ (ζ 0 / 2)) P :=
    (by fun_prop : Measurable fun s : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞ =>
      (∑' α : Fin r → ℕ, ∏ i, leafLabel s α i) ^ (ζ 0 / 2)).comp_aemeasurable hum
  refine (ae_lt_top' hm (lintegral_tsum_cascade_rpow_lt_top hζ0 hζ1 hmono hu (half_pos h0).le
    fun _ => half_lt_self h0).ne).mono fun ω hω => ?_
  exact (ENNReal.rpow_lt_top_iff_of_pos (half_pos h0)).1 hω

/-- The logarithm of the total mass of a Ruelle cascade is square-integrable. -/
theorem memLp_two_log_tsum_cascade (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) (hu : HasLaw u cascadeLaw(ζ) P) :
    MemLp (fun ω => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel (u ω) α i).toReal) 2 P := by
  have := hu.isProbabilityMeasure
  cases r with
  | zero => simp
  | succ r =>
    have h0 := hζ0 0 r.succ_pos
    have h1 := hζ1 0 r.succ_pos
    have hid := identDistrib_tsum_cascade_succ (r := r) h0 h1 hu
    have hroot := hasLaw_cascade_vertex hu ⟨0, Fin.elim0⟩
    set c := (∫⁻ s, (∑' β : Fin r → ℕ, ∏ i, leafLabel s β i) ^ ζ 0
      ∂cascadeLaw(fun p => ζ (p + 1))) ^ (ζ 0)⁻¹ with hc
    have hpos := hid.ae_snd (p := fun x => x ≠ 0 ∧ x < ∞)
      ((measurableSet_singleton 0).compl.inter measurableSet_Iio)
      ((ae_cascade_pos_and_tsum_lt_top hζ0 hζ1 hmono hu).mono fun ω hω =>
        ⟨fun h => hω.1 0 (tsum_eq_zero_iff.1 h 0), hω.2⟩)
    have hint := hroot.memLp_two_log_tsum h0 h1
    refine (hid.comp (u := fun x : ℝ≥0∞ => Real.log x.toReal) (by fun_prop)).memLp_iff.2
      (((memLp_const (Real.log c.toReal)).add hint).ae_eq ?_)
    filter_upwards [hpos, hroot.ae_tsum_pos_lt_top h0 h1] with ω h2 h3
    have hc0 : c.toReal ≠ 0 := ENNReal.toReal_ne_zero.2
      ⟨left_ne_zero_of_mul h2.1, fun h => h2.2.ne (by rw [h, ENNReal.top_mul h3.1.ne'])⟩
    simp only [Function.comp_apply, Pi.add_apply, ENNReal.toReal_mul]
    exact (Real.log_mul hc0 (ENNReal.toReal_ne_zero.2 ⟨h3.1.ne', h3.2.ne⟩)).symm

/-- The logarithm of the total mass of a Ruelle cascade is integrable. -/
theorem integrable_log_tsum_cascade (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) (hu : HasLaw u cascadeLaw(ζ) P) :
    Integrable (fun ω => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel (u ω) α i).toReal) P := by
  have := hu.isProbabilityMeasure
  exact (memLp_two_log_tsum_cascade hζ0 hζ1 hmono hu).integrable one_le_two

end SpinGlasses

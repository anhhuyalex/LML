/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiFinConsSnoc
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LintegralPowJensen
public import LeanMachineLearning.ForMathlib.Probability.Moments.CGFConvex
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.RankedPointsMarks
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.CascadeLaw

/-!
# The Parisi recursion for a Ruelle probability cascade

Let `w α = ∏ i, leafLabel u α i` be the weights of a Ruelle cascade of depth `r` with the parameters
`ζ 0, …, ζ (r - 1)`. Let the children of the vertices carry independent labels, with the law `τ p`
for a vertex of level `p`, and let `Y r` be a function of the `r` labels on the path to a leaf. The
recursion

`Y l θ = (∫ Y (l + 1) (θ, ξ) ^ ζ l dτ l(ξ)) ^ (1 / ζ l)`

gives a number `Y 0`. Theorem 2.9 of Panchenko's book is the identity
`E log ∑ α, v α Y r(labels of α) = log Y 0` for the normalized weights `v`, with `Y l = exp (X l)`.

It follows from a stronger statement: `∑ α, w α Y r(labels of α)` has the law of `Y 0 ∑ α, w α`.
This equality in law holds for every measurable function `Y r` with values in `[0, ∞]`, without any
assumption on moments or on the order of the parameters. The proof is a short induction on the
depth: the sum over the children of the root is a sum over the points of one Poisson process with
i.i.d. marks.

## Main results

* `SpinGlasses.identDistrib_tsum_cascade_mul`: the equality in law.
* `SpinGlasses.identDistrib_tsum_cascade_succ`, `SpinGlasses.lintegral_tsum_cascade_rpow_lt_top`,
  `SpinGlasses.ae_cascade_pos_and_tsum_lt_top`: the total mass of the weights is a constant times
  the total mass of the points at the root; its moments of order `a < ζ 0` are finite, so it is
  almost surely finite (Lemma 2.4).
* `SpinGlasses.integral_log_tsum_cascade_mul`, `SpinGlasses.integral_log_tsum_cascade_exp`:
  Theorem 2.9, for `Y l` and for `X l = log (Y l)`.
* `SpinGlasses.ae_integrable_exp_parisi_recursion`: the functions `X l` are well defined if
  `E exp (ζ (r - 1) X r) < ∞`.
* `SpinGlasses.ae_prod_parisi_recursion`, `SpinGlasses.integral_log_tsum_cascade_prod`,
  `SpinGlasses.integral_log_tsum_cascade_exp_sum`: the recursion and Theorem 2.9 for finitely many
  independent families of labels, (2.59) and (2.60).

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 2.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SpinGlasses

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T] {P : Measure Ω} {r : ℕ} {ζ : ℕ → ℝ}
  {τ : ℕ → Measure T} [∀ p, IsProbabilityMeasure (τ p)]
  {u : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞} {η : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → T}

/-- The functions defined by the Parisi recursion are almost everywhere measurable. -/
theorem aemeasurable_parisi_recursion {Y : (l : ℕ) → (Fin l → T) → ℝ≥0∞} (hYr : Measurable (Y r))
    (hY : ∀ l < r, ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i,
      Y l θ = (∫⁻ ξ, Y (l + 1) (Fin.snoc θ ξ) ^ ζ l ∂τ l) ^ (ζ l)⁻¹) {l : ℕ} (hl : l ≤ r) :
    AEMeasurable (Y l) (Measure.pi fun i : Fin l => τ i) := by
  induction hl using Nat.decreasingInduction with
  | self => exact hYr.aemeasurable
  | of_succ l hl ih =>
    have h := ih.comp_quasiMeasurePreserving
      (measurePreserving_finSnoc fun i : Fin (l + 1) => τ i).quasiMeasurePreserving
    exact ((h.pow_const (ζ l)).lintegral_prod_right'.pow_const _).congr
      ((hY l hl).mono fun _ h => h.symm)

/-- The equality in law on the product space. -/
private theorem identDistrib_tsum_cascade_mul_prod (r : ℕ) (ζ : ℕ → ℝ) (hζ0 : ∀ p < r, 0 < ζ p)
    (hζ1 : ∀ p < r, ζ p < 1) (τ : ℕ → Measure T) [∀ p, IsProbabilityMeasure (τ p)]
    (Y : (l : ℕ) → (Fin l → T) → ℝ≥0∞) (hYr : Measurable (Y r))
    (hY : ∀ l < r, ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i,
      Y l θ = (∫⁻ ξ, Y (l + 1) (Fin.snoc θ ξ) ^ ζ l ∂τ l) ^ (ζ l)⁻¹) :
    IdentDistrib (fun z : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → T) =>
        ∑' α : Fin r → ℕ, (∏ i, leafLabel z.1 α i) * Y r (leafLabel z.2 α))
      (fun z => Y 0 Fin.elim0 * ∑' α : Fin r → ℕ, ∏ i, leafLabel z.1 α i)
      (cascadeLaw(ζ).prod labelLaw(τ)) (cascadeLaw(ζ).prod labelLaw(τ)) := by
  induction r generalizing ζ τ Y with
  | zero =>
    refine .of_ae_eq (by fun_prop) (.of_forall fun z => ?_)
    simp [tsum_fintype, Subsingleton.elim (leafLabel z.2 _) (Fin.elim0 : Fin 0 → T)]
  | succ r ih =>
    let κ : Measure (((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → T)) :=
      cascadeLaw(fun p => ζ (p + 1)).prod labelLaw(fun p => τ (p + 1))
    have hroot := hasLaw_cascade_root_subtrees (ζ := ζ) (τ := τ) HasLaw.id
    -- the sum over the leaves below a child of the root, with and without the function `Y`
    let X : T × (((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → T)) → ℝ≥0∞ :=
      fun p => ∑' β : Fin r → ℕ, (∏ i, leafLabel p.2.1 β i) *
        Y (r + 1) (Fin.cons p.1 (leafLabel p.2.2 β))
    let V : T × (((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → T)) → ℝ≥0∞ :=
      fun p => ∑' β : Fin r → ℕ, ∏ i, leafLabel p.2.1 β i
    have hcons := measurePreserving_finCons fun i : Fin (r + 1) => τ i
    have hX : Measurable X := Measurable.tsum fun β => Measurable.mul (by fun_prop)
      (hYr.comp (hcons.measurable.comp (measurable_fst.prodMk (by fun_prop))))
    have hV : Measurable V := by fun_prop
    have h0 := hζ0 0 r.succ_pos
    have h1 := hζ1 0 r.succ_pos
    have hidX := identDistrib_tsum_ranked_mul_marks h0 h1 hX hroot
    have hidV := identDistrib_tsum_ranked_mul_marks h0 h1 hV hroot
    -- the recursion for the trees below the children of the root
    have hrec : ∀ᵐ ξ ∂τ 0, ∀ l < r, ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ (i + 1),
        Y (l + 1) (Fin.cons ξ θ) = (∫⁻ ξ', Y (l + 2) (Fin.cons ξ
          (Fin.snoc θ ξ' : Fin (l + 1) → T)) ^ ζ (l + 1) ∂τ (l + 1)) ^ (ζ (l + 1))⁻¹ := by
      refine ae_all_iff.2 fun l => ae_all_iff.2 fun hl => ?_
      have h := (measurePreserving_finCons fun i : Fin (l + 1) => τ i).quasiMeasurePreserving.ae
        (hY (l + 1) (by omega))
      exact (Measure.ae_ae_of_ae_prod h).mono fun ξ hξ => hξ.mono fun θ hθ => by
        simpa only [Fin.cons_snoc_eq_snoc_cons] using hθ
    have hint : ∫⁻ p, X p ^ ζ 0 ∂(τ 0).prod κ =
        (∫⁻ ξ, Y 1 (Fin.cons ξ Fin.elim0) ^ ζ 0 ∂τ 0) * ∫⁻ p, V p ^ ζ 0 ∂(τ 0).prod κ := by
      have hY1 : AEMeasurable (fun ξ => Y 1 (Fin.cons ξ Fin.elim0)) (τ 0) := by
        have h : AEMeasurable (Y 1) (Measure.pi fun i : Fin 1 => τ i) :=
          aemeasurable_parisi_recursion hYr hY (by omega)
        have h' := h.comp_quasiMeasurePreserving
          (measurePreserving_finCons fun i : Fin 1 => τ i).quasiMeasurePreserving
        rw [Measure.pi_of_empty _ Fin.elim0, Measure.prod_dirac] at h'
        exact h'.comp_measurable measurable_prodMk_right
      have hVint : ∫⁻ p, V p ^ ζ 0 ∂(τ 0).prod κ =
          ∫⁻ s, (∑' β : Fin r → ℕ, ∏ i, leafLabel s.1 β i) ^ ζ 0 ∂κ := by
        rw [lintegral_prod _ (hV.pow_const _).aemeasurable]
        simp only [V, lintegral_const, measure_univ, mul_one]
      rw [lintegral_prod _ (hX.pow_const _).aemeasurable, hVint,
        ← lintegral_mul_const'' _ (hY1.pow_const _)]
      refine lintegral_congr_ae (hrec.mono fun ξ hξ => ?_)
      have hs : Measurable fun θ : Fin r → T => Y (r + 1) (Fin.cons ξ θ) :=
        hYr.comp (hcons.measurable.comp measurable_prodMk_left)
      have h := ih (fun p => ζ (p + 1)) (fun p hp => hζ0 _ (by omega))
        (fun p hp => hζ1 _ (by omega)) (fun p => τ (p + 1))
        (fun l θ => Y (l + 1) (Fin.cons ξ θ)) hs hξ
      refine ((h.comp (u := fun x : ℝ≥0∞ => x ^ ζ 0) (by fun_prop)).lintegral_eq).trans ?_
      simp only [Function.comp_def, ENNReal.mul_rpow_of_nonneg _ _ h0.le]
      exact lintegral_const_mul _ (by fun_prop)
    have hY0 : Y 0 Fin.elim0 = (∫⁻ ξ, Y 1 (Fin.cons ξ Fin.elim0) ^ ζ 0 ∂τ 0) ^ (ζ 0)⁻¹ := by
      have h := hY 0 r.succ_pos
      rw [Measure.pi_of_empty _ Fin.elim0, ae_dirac_eq] at h
      refine (show Y 0 Fin.elim0 = _ from h).trans ?_
      congr! 4 with ξ
      exact congrArg _ (funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl)
    rw [hint, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 h0.le), ← hY0] at hidX
    have hsum (F : (Fin (r + 1) → T) → ℝ≥0∞)
        (z : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → T)) :=
      tsum_prod_leafLabel_mul_cons z.1 z.2 F
    have h1 (z : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → T)) :=
      hsum (fun _ => 1) z
    simp only [mul_one] at h1
    simp only [hsum, h1]
    refine hidX.trans ?_
    simp only [mul_assoc]
    exact (hidV.comp (u := fun x => Y 0 Fin.elim0 * x) (by fun_prop)).symm

/-- **The Parisi recursion for a Ruelle cascade, in law.** Let `w α` be the weights of the cascade
and let `Y r` be a measurable function, with values in `[0, ∞]`, of the labels on the path to a
leaf. If `Y l θ = (∫ Y (l + 1) (θ, ξ) ^ ζ l dτ l(ξ)) ^ (1 / ζ l)` for almost every `θ` and all `l <
r`, then `∑ α, w α Y r(labels of α)` has the law of `Y 0 ∑ α, w α`. -/
theorem identDistrib_tsum_cascade_mul (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    {Y : (l : ℕ) → (Fin l → T) → ℝ≥0∞} (hYr : Measurable (Y r))
    (hY : ∀ l < r, ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i,
      Y l θ = (∫⁻ ξ, Y (l + 1) (Fin.snoc θ ξ) ^ ζ l ∂τ l) ^ (ζ l)⁻¹)
    (h : HasLaw (fun ω => (u ω, η ω)) (cascadeLaw(ζ).prod labelLaw(τ)) P) :
    IdentDistrib (fun ω => ∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) * Y r (leafLabel (η ω) α))
      (fun ω => Y 0 Fin.elim0 * ∑' α : Fin r → ℕ, ∏ i, leafLabel (u ω) α i) P P := by
  have hid := h.identDistrib HasLaw.id
  have h1 : Measurable
      fun z : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → T) =>
        ∑' α : Fin r → ℕ, (∏ i, leafLabel z.1 α i) * Y r (leafLabel z.2 α) := by fun_prop
  have h2 : Measurable
      fun z : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → T) =>
        Y 0 Fin.elim0 * ∑' α : Fin r → ℕ, ∏ i, leafLabel z.1 α i := by fun_prop
  exact (hid.comp h1).trans ((identDistrib_tsum_cascade_mul_prod r ζ hζ0 hζ1 τ Y hYr hY).trans
    (hid.comp h2).symm)

/-! ### The total mass of the weights -/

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

/-! ### The logarithm of the weighted sum -/

/-- **Theorem 2.9 (Panchenko), in multiplicative form.** Let `v α` be the normalized weights of a
Ruelle cascade, and let the functions `Y l` satisfy the recursion
`Y l θ = (∫ Y (l + 1) (θ, ξ) ^ ζ l dτ l(ξ)) ^ (1 / ζ l)`, with `0 < Y 0 < ∞`. Then
`E log ∑ α, v α Y r(labels of α) = log Y 0`. -/
theorem integral_log_tsum_cascade_mul (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {Y : (l : ℕ) → (Fin l → T) → ℝ≥0∞}
    (hYr : Measurable (Y r)) (hY : ∀ l < r, ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i,
      Y l θ = (∫⁻ ξ, Y (l + 1) (Fin.snoc θ ξ) ^ ζ l ∂τ l) ^ (ζ l)⁻¹)
    (h0 : Y 0 Fin.elim0 ≠ 0) (htop : Y 0 Fin.elim0 ≠ ∞)
    (h : HasLaw (fun ω => (u ω, η ω)) (cascadeLaw(ζ).prod labelLaw(τ)) P) :
    Integrable (fun ω => Real.log (∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) /
      (∑' β : Fin r → ℕ, ∏ i, leafLabel (u ω) β i) * Y r (leafLabel (η ω) α)).toReal) P ∧
    ∫ ω, Real.log (∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) /
      (∑' β : Fin r → ℕ, ∏ i, leafLabel (u ω) β i) * Y r (leafLabel (η ω) α)).toReal ∂P =
        Real.log (Y 0 Fin.elim0).toReal := by
  have hu := h.fst_snd_indepFun_of_prod.1
  have := hu.isProbabilityMeasure
  have hid := identDistrib_tsum_cascade_mul hζ0 hζ1 hYr hY h
  have hlog := integrable_log_tsum_cascade hζ0 hζ1 hmono hu
  have hW : ∀ᵐ ω ∂P, ∑' α : Fin r → ℕ, ∏ i, leafLabel (u ω) α i ≠ 0 ∧
      ∑' α : Fin r → ℕ, ∏ i, leafLabel (u ω) α i ≠ ∞ :=
    (ae_cascade_pos_and_tsum_lt_top hζ0 hζ1 hmono hu).mono fun ω hω =>
      ⟨fun h => hω.1 0 (tsum_eq_zero_iff.1 h 0), hω.2.ne⟩
  -- the weighted sum is positive and finite, because it has the law of `Y 0 ∑ α, w α`
  have hS := hid.symm.ae_snd (p := fun x => x ≠ 0 ∧ x ≠ ∞)
    ((measurableSet_singleton 0).compl.inter (measurableSet_singleton ∞).compl)
    (hW.mono fun ω hω => ⟨mul_ne_zero h0 hω.1, ENNReal.mul_ne_top htop hω.2⟩)
  have hidlog := hid.comp (u := fun x : ℝ≥0∞ => Real.log x.toReal) (by fun_prop)
  have hadd : (fun ω => Real.log (Y 0 Fin.elim0 *
      ∑' α : Fin r → ℕ, ∏ i, leafLabel (u ω) α i).toReal) =ᵐ[P] fun ω =>
        Real.log (Y 0 Fin.elim0).toReal +
          Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel (u ω) α i).toReal :=
    hW.mono fun ω hω => by
      simp only [ENNReal.toReal_mul]
      exact Real.log_mul (ENNReal.toReal_ne_zero.2 ⟨h0, htop⟩) (ENNReal.toReal_ne_zero.2 hω)
  have hint := (integrable_const (Real.log (Y 0 Fin.elim0).toReal)).add hlog
  have hintS : Integrable (fun ω => Real.log (∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) *
      Y r (leafLabel (η ω) α)).toReal) P := hidlog.integrable_iff.2 (hint.congr hadd.symm)
  have hsub : (fun ω => Real.log (∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) /
      (∑' β : Fin r → ℕ, ∏ i, leafLabel (u ω) β i) * Y r (leafLabel (η ω) α)).toReal) =ᵐ[P]
      fun ω => Real.log (∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) *
        Y r (leafLabel (η ω) α)).toReal -
          Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel (u ω) α i).toReal := by
    filter_upwards [hW, hS] with ω h1 h2
    simp only [ENNReal.div_eq_inv_mul, mul_assoc]
    rw [ENNReal.tsum_mul_left, ← ENNReal.div_eq_inv_mul, ENNReal.toReal_div,
      Real.log_div (ENNReal.toReal_ne_zero.2 h2) (ENNReal.toReal_ne_zero.2 h1)]
  refine ⟨(hintS.sub hlog).congr hsub.symm, ?_⟩
  rw [integral_congr_ae hsub, integral_sub hintS hlog,
    show ∫ ω, Real.log (∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) *
      Y r (leafLabel (η ω) α)).toReal ∂P = _ from hidlog.integral_eq]
  refine (congrArg (· - _) (integral_congr_ae hadd)).trans ?_
  rw [integral_add (integrable_const _) hlog]
  simp

/-- **Variance of the log-weighted sum of a marked Ruelle cascade** (OpenAI, proof of Lemma 5.2):
under the hypotheses of `integral_log_tsum_cascade_mul`, the log-weighted sum is in `L²` and its
variance is at most `4 Var[log ∑ α, ∏ i, u_i(α)]`, a constant depending only on the cascade
parameters `ζ` and depth `r`, independent of the marks `Y`. -/
theorem memLp_two_and_variance_log_tsum_cascade_mul_le (hζ0 : ∀ p < r, 0 < ζ p)
    (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {Y : (l : ℕ) → (Fin l → T) → ℝ≥0∞} (hYr : Measurable (Y r))
    (hY : ∀ l < r, ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i,
      Y l θ = (∫⁻ ξ, Y (l + 1) (Fin.snoc θ ξ) ^ ζ l ∂τ l) ^ (ζ l)⁻¹)
    (h0 : Y 0 Fin.elim0 ≠ 0) (htop : Y 0 Fin.elim0 ≠ ∞)
    (h : HasLaw (fun ω => (u ω, η ω)) (cascadeLaw(ζ).prod labelLaw(τ)) P) :
    MemLp (fun ω => Real.log (∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) /
      (∑' β : Fin r → ℕ, ∏ i, leafLabel (u ω) β i) * Y r (leafLabel (η ω) α)).toReal) 2 P ∧
    Var[fun ω => Real.log (∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) /
      (∑' β : Fin r → ℕ, ∏ i, leafLabel (u ω) β i) * Y r (leafLabel (η ω) α)).toReal; P] ≤
        4 * Var[fun ω => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel (u ω) α i).toReal; P] := by
  have hu := h.fst_snd_indepFun_of_prod.1
  have := hu.isProbabilityMeasure
  have hid := identDistrib_tsum_cascade_mul hζ0 hζ1 hYr hY h
  have hlog2 := memLp_two_log_tsum_cascade hζ0 hζ1 hmono hu
  have hW : ∀ᵐ ω ∂P, ∑' α : Fin r → ℕ, ∏ i, leafLabel (u ω) α i ≠ 0 ∧
      ∑' α : Fin r → ℕ, ∏ i, leafLabel (u ω) α i ≠ ∞ :=
    (ae_cascade_pos_and_tsum_lt_top hζ0 hζ1 hmono hu).mono fun ω hω =>
      ⟨fun h => hω.1 0 (tsum_eq_zero_iff.1 h 0), hω.2.ne⟩
  have hS := hid.symm.ae_snd (p := fun x => x ≠ 0 ∧ x ≠ ∞)
    ((measurableSet_singleton 0).compl.inter (measurableSet_singleton ∞).compl)
    (hW.mono fun ω hω => ⟨mul_ne_zero h0 hω.1, ENNReal.mul_ne_top htop hω.2⟩)
  have hidlog := hid.comp (u := fun x : ℝ≥0∞ => Real.log x.toReal) (by fun_prop)
  set c := Real.log (Y 0 Fin.elim0).toReal
  set A : Ω → ℝ := fun ω => Real.log (∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) *
    Y r (leafLabel (η ω) α)).toReal - c
  set B : Ω → ℝ := fun ω => Real.log (∑' α : Fin r → ℕ, ∏ i, leafLabel (u ω) α i).toReal
  have hadd : (fun ω => Real.log (Y 0 Fin.elim0 *
      ∑' α : Fin r → ℕ, ∏ i, leafLabel (u ω) α i).toReal) =ᵐ[P] fun ω => c + B ω :=
    hW.mono fun ω hω => by
      simp only [ENNReal.toReal_mul, c, B]
      exact Real.log_mul (ENNReal.toReal_ne_zero.2 ⟨h0, htop⟩) (ENNReal.toReal_ne_zero.2 hω)
  have hAB : IdentDistrib A B P P := by
    have h1 : IdentDistrib (fun ω => Real.log (∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) *
        Y r (leafLabel (η ω) α)).toReal - c) (fun ω => (c + B ω) - c) P P :=
      (hidlog.trans (IdentDistrib.of_ae_eq hidlog.aemeasurable_snd
        hadd)).comp (u := fun x => x - c) (by fun_prop)
    simpa only [add_sub_cancel_left] using h1
  have hA2 : MemLp A 2 P := hAB.memLp_iff.2 hlog2
  have hsub : (fun ω => Real.log (∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) /
      (∑' β : Fin r → ℕ, ∏ i, leafLabel (u ω) β i) * Y r (leafLabel (η ω) α)).toReal) =ᵐ[P]
      fun ω => (A ω - B ω) + c := by
    filter_upwards [hW, hS] with ω h1 h2
    simp only [A, B, ENNReal.div_eq_inv_mul, mul_assoc]
    rw [ENNReal.tsum_mul_left, ← ENNReal.div_eq_inv_mul, ENNReal.toReal_div,
      Real.log_div (ENNReal.toReal_ne_zero.2 h2) (ENNReal.toReal_ne_zero.2 h1)]
    ring
  refine ⟨((hA2.sub hlog2).add (memLp_const c)).ae_eq hsub.symm, ?_⟩
  have hsub_asm : AEStronglyMeasurable (fun ω => A ω - B ω) P :=
    (hA2.sub hlog2).aestronglyMeasurable
  rw [variance_congr hsub, variance_add_const hsub_asm]
  have hmean : ∫ ω, A ω ∂P = ∫ ω, B ω ∂P := hAB.integral_eq
  have hsub_mean : ∫ ω, (A ω - B ω) ∂P = 0 := by
    rw [integral_sub (hA2.integrable one_le_two) (hlog2.integrable one_le_two), hmean, sub_self]
  set m := ∫ ω, B ω ∂P
  have hvarB : ∫ ω, (B ω - m) ^ 2 ∂P = Var[B; P] :=
    (variance_eq_integral hlog2.aestronglyMeasurable.aemeasurable).symm
  have hvarA : ∫ ω, (A ω - m) ^ 2 ∂P = Var[B; P] := by
    rw [← hmean, ← variance_eq_integral hA2.aestronglyMeasurable.aemeasurable, hAB.variance_eq]
  have hsub_m : AEMeasurable (fun ω => A ω - B ω) P :=
    (hA2.sub hlog2).aestronglyMeasurable.aemeasurable
  rw [variance_eq_integral hsub_m, hsub_mean]
  simp only [sub_zero]
  have h1 : Integrable (fun ω => (A ω - m) ^ 2) P := (hA2.sub (memLp_const m)).integrable_sq
  have h2 : Integrable (fun ω => (B ω - m) ^ 2) P := (hlog2.sub (memLp_const m)).integrable_sq
  calc ∫ ω, (A ω - B ω) ^ 2 ∂P
      ≤ ∫ ω, (2 * (A ω - m) ^ 2 + 2 * (B ω - m) ^ 2) ∂P :=
        integral_mono (hA2.sub hlog2).integrable_sq ((h1.const_mul 2).add (h2.const_mul 2))
          fun ω => by nlinarith [sq_nonneg ((A ω - m) + (B ω - m))]
    _ = 2 * ∫ ω, (A ω - m) ^ 2 ∂P + 2 * ∫ ω, (B ω - m) ^ 2 ∂P := by
        rw [integral_add (h1.const_mul 2) (h2.const_mul 2), integral_const_mul, integral_const_mul]
    _ = 4 * Var[B; P] := by rw [hvarA, hvarB]; ring

omit [MeasurableSpace T] in
/-- The sum of squared level-`k` block weights of a cascade splits over the children of the root
as `∑' n, u_0(n)^2 * (block sum in subtree n)` when `k ≥ 1`. -/
theorem tsum_cascade_block_sq_succ {r k : ℕ} (hk : k ≤ r)
    (u : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞)
    (η : (Σ p : ℕ, Fin p → ℕ) → ℕ → T)
    (F : (Fin (r + 1) → T) → ℝ≥0∞) :
    ∑' x : Fin (k + 1) → ℕ,
        (∑' α : Fin (r + 1) → ℕ, if Fin.take (k + 1) (Nat.succ_le_succ hk) α = x then
          (∏ i : Fin (r + 1), leafLabel u α i) * F (leafLabel η α) else 0) ^ 2 =
      ∑' n : ℕ, u ⟨0, Fin.elim0⟩ n ^ 2 *
        ∑' y : Fin k → ℕ,
          (∑' β : Fin r → ℕ, if Fin.take k hk β = y then
            (∏ i : Fin r, leafLabel (fun v => u ⟨v.1 + 1, Fin.cons n v.2⟩) β i) *
              F (Fin.cons (η ⟨0, Fin.elim0⟩ n)
                (leafLabel (fun v => η ⟨v.1 + 1, Fin.cons n v.2⟩) β)) else 0) ^ 2 := by
  rw [← (Fin.consEquiv fun _ : Fin (k + 1) => ℕ).tsum_eq, tsum_prod']
  refine tsum_congr fun n => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun y => ?_
  rw [← mul_pow]
  congr 1
  rw [← (Fin.consEquiv fun _ : Fin (r + 1) => ℕ).tsum_eq, tsum_prod', ← ENNReal.tsum_mul_left]
  have hcons_eq : ∀ (m : ℕ) (β : Fin r → ℕ),
      (Fin.take (k + 1) (Nat.succ_le_succ hk) (Fin.cons (α := fun _ => ℕ) m β) =
        Fin.cons (α := fun _ => ℕ) n y) ↔
        (m = n ∧ Fin.take k hk β = y) := fun m β => by
    constructor
    · intro h
      refine ⟨by simpa [Fin.take, Fin.castLE_zero] using congrFun h 0, ?_⟩
      funext i
      simpa [Fin.take, Fin.castLE_succ] using congrFun h i.succ
    · rintro ⟨rfl, rfl⟩
      funext i
      cases i using Fin.cases with
      | zero => simp [Fin.take, Fin.castLE_zero]
      | succ i => simp [Fin.take, Fin.castLE_succ]
  rw [tsum_eq_single n]
  · refine tsum_congr fun β => ?_
    simp only [Fin.consEquiv_apply, hcons_eq n β, true_and, mul_ite, mul_zero]
    by_cases hy : Fin.take k hk β = y
    · simp only [hy, ↓reduceIte, leafLabel_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
        mul_assoc]
    · simp [hy]
  · intro m hm
    refine tsum_eq_zero_iff.2 fun β => ?_
    simp only [Fin.consEquiv_apply, hcons_eq m β, hm, false_and, ↓reduceIte]

/-- **Joint equality in law of the total mass and the level-`k` overlap numerator of a tilted
Ruelle cascade** (OpenAI, Eq. (5.5)): for any measurable `Y r : (Fin r → T) → ℝ≥0∞` satisfying the
Parisi recursion `Y l θ = (∫⁻ ξ, Y (l + 1) (Fin.snoc θ ξ) ^ ζ l ∂τ l) ^ (ζ l)⁻¹`, the pair
`(∑' α, w α * Y r (η α), ∑' x : Fin k → ℕ, (∑'_{α|_k = x} w α * Y r (η α))²)` has the same law as
`(Y 0 * ∑' α, w α, (Y 0)² * ∑' x : Fin k → ℕ, (∑'_{α|_k = x} w α)²)`. -/
theorem identDistrib_tsum_cascade_mul_pair_prod (r : ℕ) (ζ : ℕ → ℝ)
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (τ : ℕ → Measure T) [∀ p, IsProbabilityMeasure (τ p)]
    (Y : (l : ℕ) → (Fin l → T) → ℝ≥0∞) (hYr : Measurable (Y r))
    (hY : ∀ l < r, ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i,
      Y l θ = (∫⁻ ξ, Y (l + 1) (Fin.snoc θ ξ) ^ ζ l ∂τ l) ^ (ζ l)⁻¹)
    (k : ℕ) (hk : k ≤ r) :
    IdentDistrib
      (fun z : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → T) =>
        (∑' α : Fin r → ℕ, (∏ i, leafLabel z.1 α i) * Y r (leafLabel z.2 α),
         ∑' x : Fin k → ℕ,
           (∑' α : Fin r → ℕ, if Fin.take k hk α = x then
             (∏ i, leafLabel z.1 α i) * Y r (leafLabel z.2 α) else 0) ^ 2))
      (fun z =>
        (Y 0 Fin.elim0 * ∑' α : Fin r → ℕ, ∏ i, leafLabel z.1 α i,
         Y 0 Fin.elim0 ^ 2 * ∑' x : Fin k → ℕ,
           (∑' α : Fin r → ℕ, if Fin.take k hk α = x then
             ∏ i, leafLabel z.1 α i else 0) ^ 2))
      (cascadeLaw(ζ).prod labelLaw(τ)) (cascadeLaw(ζ).prod labelLaw(τ)) := by
  induction r generalizing ζ τ Y k with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.1 hk
    refine .of_ae_eq (by fun_prop) (.of_forall fun z => ?_)
    have h0 : ∀ α : Fin 0 → ℕ, leafLabel z.2 α = Fin.elim0 := fun α => Subsingleton.elim _ _
    simp [tsum_fintype, h0]
  | succ r ih =>
    cases k with
    | zero =>
      have hid := identDistrib_tsum_cascade_mul hζ0 hζ1 hYr hY
        (HasLaw.id (μ := cascadeLaw(ζ).prod labelLaw(τ)))
      have hsq := hid.comp (u := fun x : ℝ≥0∞ => (x, x ^ 2)) (by fun_prop)
      have hL : (fun z : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → T) =>
          (∑' α : Fin (r + 1) → ℕ, (∏ i, leafLabel z.1 α i) * Y (r + 1) (leafLabel z.2 α),
           ∑' x : Fin 0 → ℕ,
             (∑' α : Fin (r + 1) → ℕ, if Fin.take 0 hk α = x then
               (∏ i, leafLabel z.1 α i) * Y (r + 1) (leafLabel z.2 α) else 0) ^ 2)) =
          (fun x : ℝ≥0∞ => (x, x ^ 2)) ∘
            (fun z => ∑' α : Fin (r + 1) → ℕ,
              (∏ i, leafLabel z.1 α i) * Y (r + 1) (leafLabel z.2 α)) := by
        funext z
        refine Prod.ext rfl ?_
        simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton, Function.comp_apply]
        congr 1
      have hR : (fun z : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → T) =>
          (Y 0 Fin.elim0 * ∑' α : Fin (r + 1) → ℕ, ∏ i, leafLabel z.1 α i,
           Y 0 Fin.elim0 ^ 2 * ∑' x : Fin 0 → ℕ,
             (∑' α : Fin (r + 1) → ℕ, if Fin.take 0 hk α = x then
               ∏ i, leafLabel z.1 α i else 0) ^ 2)) =
          (fun x : ℝ≥0∞ => (x, x ^ 2)) ∘
            (fun z => Y 0 Fin.elim0 * ∑' α : Fin (r + 1) → ℕ, ∏ i, leafLabel z.1 α i) := by
        funext z
        refine Prod.ext rfl ?_
        simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton, Function.comp_apply,
          mul_pow]
        congr 2
      rw [hL, hR]
      exact hsq
    | succ k =>
      have hk' : k ≤ r := Nat.le_of_succ_le_succ hk
      let κ : Measure (((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → T)) :=
        cascadeLaw(fun p => ζ (p + 1)).prod labelLaw(fun p => τ (p + 1))
      have hroot := hasLaw_cascade_root_subtrees (ζ := ζ) (τ := τ) HasLaw.id
      let X : T × (((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → T)) → ℝ≥0∞ :=
        fun p => ∑' β : Fin r → ℕ, (∏ i, leafLabel p.2.1 β i) *
          Y (r + 1) (Fin.cons p.1 (leafLabel p.2.2 β))
      let Z : T × (((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → T)) → ℝ≥0∞ :=
        fun p => ∑' y : Fin k → ℕ,
          (∑' β : Fin r → ℕ, if Fin.take k hk' β = y then
            (∏ i, leafLabel p.2.1 β i) *
              Y (r + 1) (Fin.cons p.1 (leafLabel p.2.2 β)) else 0) ^ 2
      let X' : T × (((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → T)) → ℝ≥0∞ :=
        fun p => Y 0 Fin.elim0 * ∑' β : Fin r → ℕ, ∏ i, leafLabel p.2.1 β i
      let Z' : T × (((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → T)) → ℝ≥0∞ :=
        fun p => Y 0 Fin.elim0 ^ 2 * ∑' y : Fin k → ℕ,
          (∑' β : Fin r → ℕ, if Fin.take k hk' β = y then
            ∏ i, leafLabel p.2.1 β i else 0) ^ 2
      have hcons := measurePreserving_finCons fun i : Fin (r + 1) => τ i
      have hX : Measurable X := Measurable.tsum fun β => Measurable.mul (by fun_prop)
        (hYr.comp (hcons.measurable.comp (measurable_fst.prodMk (by fun_prop))))
      have hZ : Measurable Z := Measurable.tsum fun y => (Measurable.tsum fun β => by
        by_cases hy : Fin.take k hk' β = y
        · simp only [hy, ↓reduceIte]
          exact Measurable.mul (by fun_prop)
            (hYr.comp (hcons.measurable.comp (measurable_fst.prodMk (by fun_prop))))
        · simp only [hy, ↓reduceIte]; exact measurable_const).pow_const 2
      have hX' : Measurable X' := by fun_prop
      have hZ' : Measurable Z' := Measurable.const_mul (Measurable.tsum fun y =>
        (Measurable.tsum fun β => by
          by_cases hy : Fin.take k hk' β = y
          · simp only [hy, ↓reduceIte]; fun_prop
          · simp only [hy, ↓reduceIte]; exact measurable_const).pow_const 2) _
      have h0 := hζ0 0 r.succ_pos
      have h1 := hζ1 0 r.succ_pos
      have hrec : ∀ᵐ ξ ∂τ 0, ∀ l < r, ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ (i + 1),
          Y (l + 1) (Fin.cons ξ θ) = (∫⁻ ξ', Y (l + 2) (Fin.cons ξ
            (Fin.snoc θ ξ' : Fin (l + 1) → T)) ^ ζ (l + 1) ∂τ (l + 1)) ^ (ζ (l + 1))⁻¹ := by
        refine ae_all_iff.2 fun l => ae_all_iff.2 fun hl => ?_
        have h := (measurePreserving_finCons fun i : Fin (l + 1) => τ i).quasiMeasurePreserving.ae
          (hY (l + 1) (by omega))
        exact (Measure.ae_ae_of_ae_prod h).mono fun ξ hξ => hξ.mono fun θ hθ => by
          simpa only [Fin.cons_snoc_eq_snoc_cons] using hθ
      have hY0 : Y 0 Fin.elim0 = (∫⁻ ξ, Y 1 (Fin.cons ξ Fin.elim0) ^ ζ 0 ∂τ 0) ^ (ζ 0)⁻¹ := by
        have h := hY 0 r.succ_pos
        rw [Measure.pi_of_empty _ Fin.elim0, ae_dirac_eq] at h
        refine (show Y 0 Fin.elim0 = _ from h).trans ?_
        congr! 4 with ξ
        exact congrArg _ (funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl)
      have hY0_pow : Y 0 Fin.elim0 ^ ζ 0 = ∫⁻ ξ, Y 1 (Fin.cons ξ Fin.elim0) ^ ζ 0 ∂τ 0 := by
        rw [hY0, ENNReal.rpow_inv_rpow h0.ne']
      have hY1 : AEMeasurable (fun ξ => Y 1 (Fin.cons ξ Fin.elim0)) (τ 0) := by
        have h : AEMeasurable (Y 1) (Measure.pi fun i : Fin 1 => τ i) :=
          aemeasurable_parisi_recursion hYr hY (by omega)
        have h' := h.comp_quasiMeasurePreserving
          (measurePreserving_finCons fun i : Fin 1 => τ i).quasiMeasurePreserving
        rw [Measure.pi_of_empty _ Fin.elim0, Measure.prod_dirac] at h'
        exact h'.comp_measurable measurable_prodMk_right
      have hpair := identDistrib_tsum_ranked_pair h0 h1 hroot hroot hX hZ hX' hZ' fun a b => ?_
      · have hL : (fun z : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → T) =>
            (∑' n, z.1 ⟨0, Fin.elim0⟩ n * X (z.2 ⟨0, Fin.elim0⟩ n,
              (fun v => z.1 ⟨v.1 + 1, Fin.cons n v.2⟩, fun v => z.2 ⟨v.1 + 1, Fin.cons n v.2⟩)),
             ∑' n, z.1 ⟨0, Fin.elim0⟩ n ^ 2 * Z (z.2 ⟨0, Fin.elim0⟩ n,
              (fun v => z.1 ⟨v.1 + 1, Fin.cons n v.2⟩, fun v => z.2 ⟨v.1 + 1, Fin.cons n v.2⟩)))) =
            (fun z =>
              (∑' α : Fin (r + 1) → ℕ, (∏ i, leafLabel z.1 α i) * Y (r + 1) (leafLabel z.2 α),
               ∑' x : Fin (k + 1) → ℕ,
                 (∑' α : Fin (r + 1) → ℕ, if Fin.take (k + 1) hk α = x then
                   (∏ i, leafLabel z.1 α i) * Y (r + 1) (leafLabel z.2 α) else 0) ^ 2)) := by
          funext z
          exact Prod.ext (tsum_prod_leafLabel_mul_cons z.1 z.2 (Y (r + 1))).symm
            (tsum_cascade_block_sq_succ hk' z.1 z.2 (Y (r + 1))).symm
        have hR : (fun z : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → T) =>
            (∑' n, z.1 ⟨0, Fin.elim0⟩ n * X' (z.2 ⟨0, Fin.elim0⟩ n,
              (fun v => z.1 ⟨v.1 + 1, Fin.cons n v.2⟩, fun v => z.2 ⟨v.1 + 1, Fin.cons n v.2⟩)),
             ∑' n, z.1 ⟨0, Fin.elim0⟩ n ^ 2 * Z' (z.2 ⟨0, Fin.elim0⟩ n,
              (fun v => z.1 ⟨v.1 + 1, Fin.cons n v.2⟩, fun v => z.2 ⟨v.1 + 1, Fin.cons n v.2⟩)))) =
            (fun z =>
              (Y 0 Fin.elim0 * ∑' α : Fin (r + 1) → ℕ, ∏ i, leafLabel z.1 α i,
               Y 0 Fin.elim0 ^ 2 * ∑' x : Fin (k + 1) → ℕ,
                 (∑' α : Fin (r + 1) → ℕ, if Fin.take (k + 1) hk α = x then
                   ∏ i, leafLabel z.1 α i else 0) ^ 2)) := by
          funext z
          refine Prod.ext ?_ ?_
          · have h1 := tsum_prod_leafLabel_mul_cons z.1 z.2 (fun _ : Fin (r + 1) → T => (1 : ℝ≥0∞))
            simp only [mul_one] at h1
            rw [h1, ← ENNReal.tsum_mul_left]
            refine tsum_congr fun n => ?_
            simp only [X']
            ring
          · have h2 := tsum_cascade_block_sq_succ hk' z.1 z.2
              (fun _ : Fin (r + 1) → T => (1 : ℝ≥0∞))
            simp only [mul_one] at h2
            dsimp only
            rw [h2, ← ENNReal.tsum_mul_left]
            refine tsum_congr fun n => ?_
            simp only [Z']
            ring
        rw [hL, hR] at hpair
        exact hpair
      · let ψ : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞ := fun p =>
          ∫⁻ x, (1 - EReal.exp (-((a * (x * p.1) + b * (x ^ 2 * p.2) : ℝ≥0∞) : EReal)))
            ∂(zetaPoissonMeasure (ζ 0)).map ENNReal.ofReal
        have hψ : Measurable ψ := by
          have : Measurable fun q : (ℝ≥0∞ × ℝ≥0∞) × ℝ≥0∞ =>
              1 - EReal.exp (-((a * (q.2 * q.1.1) + b * (q.2 ^ 2 * q.1.2) : ℝ≥0∞) : EReal)) :=
            measurable_const.sub (EReal.measurable_exp_neg_coe_comp (by fun_prop))
          exact this.lintegral_prod_right'
        have hψ_scale : ∀ c p₁ p₂, ψ (c * p₁, c ^ 2 * p₂) = c ^ ζ 0 * ψ (p₁, p₂) :=
          fun c p₁ p₂ => lintegral_one_sub_exp_neg_pair_mul_zetaPoissonMeasure h0 a b c p₁ p₂
        change ∫⁻ p, ψ (X p, Z p) ∂(τ 0).prod κ = ∫⁻ p, ψ (X' p, Z' p) ∂(τ 0).prod κ
        rw [lintegral_prod (fun p => ψ (X p, Z p)) (hψ.comp (hX.prodMk hZ)).aemeasurable,
          lintegral_prod (fun p => ψ (X' p, Z' p)) (hψ.comp (hX'.prodMk hZ')).aemeasurable]
        let V₁ : (((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → T)) → ℝ≥0∞ :=
          fun s => ∑' β : Fin r → ℕ, ∏ i, leafLabel s.1 β i
        let V₂ : (((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → T)) → ℝ≥0∞ :=
          fun s => ∑' y : Fin k → ℕ,
            (∑' β : Fin r → ℕ, if Fin.take k hk' β = y then ∏ i, leafLabel s.1 β i else 0) ^ 2
        have hV₁ : Measurable V₁ := by fun_prop
        have hV₂ : Measurable V₂ := Measurable.tsum fun y => (Measurable.tsum fun β => by
          by_cases hy : Fin.take k hk' β = y
          · simp only [hy, ↓reduceIte]; fun_prop
          · simp only [hy, ↓reduceIte]; exact measurable_const).pow_const 2
        have hψV : Measurable (fun s => ψ (V₁ s, V₂ s)) := hψ.comp (hV₁.prodMk hV₂)
        have hRHS : ∫⁻ ξ, ∫⁻ s, ψ (X' (ξ, s), Z' (ξ, s)) ∂κ ∂τ 0 =
            (∫⁻ ξ, Y 1 (Fin.cons ξ Fin.elim0) ^ ζ 0 ∂τ 0) * ∫⁻ s, ψ (V₁ s, V₂ s) ∂κ := by
          simp_rw [show ∀ ξ s, ψ (X' (ξ, s), Z' (ξ, s)) = Y 0 Fin.elim0 ^ ζ 0 * ψ (V₁ s, V₂ s)
            from fun ξ s => hψ_scale (Y 0 Fin.elim0) (V₁ s) (V₂ s)]
          rw [lintegral_const, measure_univ, mul_one, lintegral_const_mul _ hψV, hY0_pow]
        rw [hRHS, ← lintegral_mul_const'' _ (hY1.pow_const _)]
        refine lintegral_congr_ae (hrec.mono fun ξ hξ => ?_)
        have hs : Measurable fun θ : Fin r → T => Y (r + 1) (Fin.cons ξ θ) :=
          hYr.comp (hcons.measurable.comp measurable_prodMk_left)
        have hih := ih (fun p => ζ (p + 1)) (fun p hp => hζ0 _ (by omega))
          (fun p hp => hζ1 _ (by omega)) (fun p => τ (p + 1))
          (fun l θ => Y (l + 1) (Fin.cons ξ θ)) hs hξ k hk'
        refine ((hih.comp hψ).lintegral_eq).trans ?_
        simp only [Function.comp_def]
        simp_rw [hψ_scale (Y 1 (Fin.cons ξ Fin.elim0))]
        exact lintegral_const_mul _ hψV

/-- **Equality of the overlap tail probability under a tilted Ruelle cascade** (OpenAI, Eq. (5.5)):
under the hypotheses of `identDistrib_tsum_cascade_mul_pair_prod` with `0 < Y 0 Fin.elim0 < ∞`
and strictly increasing `0 < ζ 0 < … < ζ (r - 1) < 1`, the expected probability that two
independent leaves sampled from the tilted cascade weights `v α ∝ (∏ i, u_i(α)) * Y r (η α)`
agree on their first `k` coordinates equals the untitled cascade probability. -/
theorem integral_tilted_cascade_overlap_ge (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r))
    {Y : (l : ℕ) → (Fin l → T) → ℝ≥0∞} (hYr : Measurable (Y r))
    (hY : ∀ l < r, ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i,
      Y l θ = (∫⁻ ξ, Y (l + 1) (Fin.snoc θ ξ) ^ ζ l ∂τ l) ^ (ζ l)⁻¹)
    (h0 : Y 0 Fin.elim0 ≠ 0) (htop : Y 0 Fin.elim0 ≠ ∞)
    (h : HasLaw (fun ω => (u ω, η ω)) (cascadeLaw(ζ).prod labelLaw(τ)) P)
    (k : ℕ) (hk : k ≤ r) :
    ∫ ω,
        ((∑' x : Fin k → ℕ,
            (∑' α : Fin r → ℕ, if Fin.take k hk α = x then
              (∏ i, leafLabel (u ω) α i) * Y r (leafLabel (η ω) α) else 0) ^ 2) /
          (∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) * Y r (leafLabel (η ω) α)) ^ 2).toReal ∂P =
      ∫ ω,
        ((∑' x : Fin k → ℕ,
            (∑' α : Fin r → ℕ, if Fin.take k hk α = x then
              ∏ i, leafLabel (u ω) α i else 0) ^ 2) /
          (∑' α : Fin r → ℕ, ∏ i, leafLabel (u ω) α i) ^ 2).toReal ∂P := by
  have hlaw := h.identDistrib HasLaw.id
  have hprod := identDistrib_tsum_cascade_mul_pair_prod r ζ hζ0 hζ1 τ Y hYr hY k hk
  have hm1 : Measurable fun z : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
      ((Σ p : ℕ, Fin p → ℕ) → ℕ → T) =>
      (∑' α : Fin r → ℕ, (∏ i, leafLabel z.1 α i) * Y r (leafLabel z.2 α),
       ∑' x : Fin k → ℕ,
         (∑' α : Fin r → ℕ, if Fin.take k hk α = x then
           (∏ i, leafLabel z.1 α i) * Y r (leafLabel z.2 α) else 0) ^ 2) := by
    refine Measurable.prodMk (by fun_prop) (Measurable.tsum fun x =>
      (Measurable.tsum fun α => ?_).pow_const 2)
    by_cases hx : Fin.take k hk α = x
    · simp only [hx, ↓reduceIte]; fun_prop
    · simp only [hx, ↓reduceIte]; exact measurable_const
  have hm2 : Measurable fun z : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
      ((Σ p : ℕ, Fin p → ℕ) → ℕ → T) =>
      (Y 0 Fin.elim0 * ∑' α : Fin r → ℕ, ∏ i, leafLabel z.1 α i,
       Y 0 Fin.elim0 ^ 2 * ∑' x : Fin k → ℕ,
         (∑' α : Fin r → ℕ, if Fin.take k hk α = x then
           ∏ i, leafLabel z.1 α i else 0) ^ 2) := by
    refine Measurable.prodMk (by fun_prop) (Measurable.const_mul (Measurable.tsum fun x =>
      (Measurable.tsum fun α => ?_).pow_const 2) _)
    by_cases hx : Fin.take k hk α = x
    · simp only [hx, ↓reduceIte]; fun_prop
    · simp only [hx, ↓reduceIte]; exact measurable_const
  have hid : IdentDistrib
      (fun ω =>
        (∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) * Y r (leafLabel (η ω) α),
         ∑' x : Fin k → ℕ,
           (∑' α : Fin r → ℕ, if Fin.take k hk α = x then
             (∏ i, leafLabel (u ω) α i) * Y r (leafLabel (η ω) α) else 0) ^ 2))
      (fun ω =>
        (Y 0 Fin.elim0 * ∑' α : Fin r → ℕ, ∏ i, leafLabel (u ω) α i,
         Y 0 Fin.elim0 ^ 2 * ∑' x : Fin k → ℕ,
           (∑' α : Fin r → ℕ, if Fin.take k hk α = x then
             ∏ i, leafLabel (u ω) α i else 0) ^ 2)) P P :=
    (hlaw.comp hm1).trans (hprod.trans (hlaw.comp hm2).symm)
  have hrat := (hid.comp (u := fun p : ℝ≥0∞ × ℝ≥0∞ => (p.2 / p.1 ^ 2).toReal)
    (by fun_prop)).integral_eq
  refine hrat.trans (integral_congr_ae ?_)
  have hu := h.fst_snd_indepFun_of_prod.1
  filter_upwards [ae_cascade_pos_and_tsum_lt_top hζ0 hζ1 hmono hu] with ω hω
  simp only [Function.comp_apply, mul_pow]
  rw [ENNReal.mul_div_mul_left _ _ (pow_ne_zero 2 h0) (ENNReal.pow_ne_top htop)]

/-- Backward `ℝ≥0∞`-valued Parisi recursion `Y l θ = (∫⁻ ξ, Y (l + 1) (θ, ξ) ^ ζ l ∂τ l) ^ (ζ l)⁻¹`
starting from a terminal function `Y_r : (Fin r → T) → ℝ≥0∞`. -/
noncomputable def parisiRecursionENNReal (ζ : ℕ → ℝ) (τ : ℕ → Measure T)
    (Y_r : (Fin r → T) → ℝ≥0∞) : (l : ℕ) → (Fin l → T) → ℝ≥0∞
  | l, θ =>
    if l < r then
      (∫⁻ ξ, parisiRecursionENNReal ζ τ Y_r (l + 1) (Fin.snoc θ ξ) ^ ζ l ∂τ l) ^ (ζ l)⁻¹
    else if heq : l = r then
      Y_r (heq ▸ θ)
    else
      1
termination_by l => r - l

theorem parisiRecursionENNReal_self (ζ : ℕ → ℝ) (τ : ℕ → Measure T)
    (Y_r : (Fin r → T) → ℝ≥0∞) (θ : Fin r → T) :
    parisiRecursionENNReal ζ τ Y_r r θ = Y_r θ := by
  rw [parisiRecursionENNReal]; simp

theorem parisiRecursionENNReal_lt (ζ : ℕ → ℝ) (τ : ℕ → Measure T)
    (Y_r : (Fin r → T) → ℝ≥0∞) {l : ℕ} (hl : l < r) (θ : Fin l → T) :
    parisiRecursionENNReal ζ τ Y_r l θ =
      (∫⁻ ξ, parisiRecursionENNReal ζ τ Y_r (l + 1) (Fin.snoc θ ξ) ^ ζ l ∂τ l) ^ (ζ l)⁻¹ := by
  rw [parisiRecursionENNReal]; simp [hl]

theorem measurable_parisiRecursionENNReal (ζ : ℕ → ℝ) (τ : ℕ → Measure T) [∀ p, SFinite (τ p)]
    {Y_r : (Fin r → T) → ℝ≥0∞} (hYr : Measurable Y_r) :
    ∀ l ≤ r, Measurable (parisiRecursionENNReal ζ τ Y_r l) := by
  intro l hl
  induction hl using Nat.decreasingInduction with
  | self =>
    have heq : parisiRecursionENNReal ζ τ Y_r r = Y_r :=
      funext (parisiRecursionENNReal_self ζ τ Y_r)
    rwa [heq]
  | of_succ l hl ih =>
    have heq : parisiRecursionENNReal ζ τ Y_r l = fun θ =>
        (∫⁻ ξ, parisiRecursionENNReal ζ τ Y_r (l + 1) (Fin.snoc θ ξ) ^ ζ l ∂τ l) ^ (ζ l)⁻¹ :=
      funext (parisiRecursionENNReal_lt ζ τ Y_r hl)
    rw [heq]
    have hsnoc : Measurable (fun p : (Fin l → T) × T => Fin.snoc p.1 p.2 :
        (Fin l → T) × T → Fin (l + 1) → T) := by
      refine measurable_pi_iff.2 fun i => Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]; exact measurable_snd
      · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst
    exact ((ih.comp hsnoc).pow_const (ζ l)).lintegral_prod_right'.pow_const (ζ l)⁻¹

/-- If `Y_r` is measurable, strictly positive, and has finite `L¹`-integral under `Measure.pi τ`,
then for `0 < ζ p ≤ 1` the root value `parisiRecursionENNReal ζ τ Y_r 0 Fin.elim0` is strictly
positive and finite. -/
theorem parisiRecursionENNReal_pos_and_lt_top (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p ≤ 1)
    {Y_r : (Fin r → T) → ℝ≥0∞} (hYr : Measurable Y_r) (hpos : ∀ θ, 0 < Y_r θ)
    (hfin : ∫⁻ θ, Y_r θ ∂(Measure.pi fun i : Fin r => τ i) < ∞) :
    0 < parisiRecursionENNReal ζ τ Y_r 0 Fin.elim0 ∧
    parisiRecursionENNReal ζ τ Y_r 0 Fin.elim0 < ∞ := by
  let Y := parisiRecursionENNReal ζ τ Y_r
  have hYmeas : ∀ l ≤ r, Measurable (Y l) := measurable_parisiRecursionENNReal ζ τ hYr
  have hmain : ∀ l ≤ r, (∀ θ, 0 < Y l θ) ∧
      ∫⁻ θ, Y l θ ∂(Measure.pi fun i : Fin l => τ i) < ∞ := by
    intro l hl
    induction hl using Nat.decreasingInduction with
    | self =>
      refine ⟨fun θ => ?_, ?_⟩
      · simpa only [Y, parisiRecursionENNReal_self] using hpos θ
      · simpa only [Y, parisiRecursionENNReal_self] using hfin
    | of_succ l hl ih =>
      obtain ⟨ih_pos, ih_fin⟩ := ih
      have hζl0 : 0 < ζ l := hζ0 l hl
      have hζl1 : ζ l ≤ 1 := hζ1 l hl
      have hmp := measurePreserving_finSnoc (fun i : Fin (l + 1) => τ i)
      have hmeas_l1 : Measurable (Y (l + 1)) := hYmeas (l + 1) (by omega)
      have hmeas_prod : Measurable (fun p : (Fin l → T) × T => Y (l + 1) (Fin.snoc p.1 p.2)) :=
        hmeas_l1.comp hmp.measurable
      constructor
      · intro θ
        rw [show Y l θ = (∫⁻ ξ, Y (l + 1) (Fin.snoc θ ξ) ^ ζ l ∂τ l) ^ (ζ l)⁻¹ from
          parisiRecursionENNReal_lt ζ τ Y_r hl θ]
        refine ENNReal.rpow_pos_of_nonneg ?_ (inv_nonneg.2 hζl0.le)
        have hm_sec : Measurable fun ξ => Y (l + 1) (Fin.snoc θ ξ) ^ ζ l :=
          (hmeas_prod.comp measurable_prodMk_left).pow_const (ζ l)
        rw [pos_iff_ne_zero, ne_eq, lintegral_eq_zero_iff hm_sec]
        intro hzero
        have hne : ∀ᵐ ξ ∂τ l, Y (l + 1) (Fin.snoc θ ξ) ^ ζ l ≠ 0 := ae_of_all _ fun ξ =>
          (ENNReal.rpow_pos_of_nonneg (ih_pos _) hζl0.le).ne'
        have hfalse : ∀ᵐ _ξ ∂τ l, False := by
          filter_upwards [hzero, hne] with ξ h1 h2
          exact h2 h1
        exact absurd hfalse (by simp [NeZero.ne (τ l)])
      · have hle : ∀ θ, Y l θ ≤ ∫⁻ ξ, Y (l + 1) (Fin.snoc θ ξ) ∂τ l := fun θ => by
          rw [show Y l θ = (∫⁻ ξ, Y (l + 1) (Fin.snoc θ ξ) ^ ζ l ∂τ l) ^ (ζ l)⁻¹ from
            parisiRecursionENNReal_lt ζ τ Y_r hl θ]
          have hm_sec : AEMeasurable (fun ξ => Y (l + 1) (Fin.snoc θ ξ) ^ ζ l) (τ l) :=
            ((hmeas_prod.comp measurable_prodMk_left).pow_const (ζ l)).aemeasurable
          have hjen := rpow_lintegral_le_lintegral_rpow hm_sec (one_le_inv₀ hζl0 |>.2 hζl1)
          have hsimp : ∀ ξ, (Y (l + 1) (Fin.snoc θ ξ) ^ ζ l) ^ (ζ l)⁻¹ =
              Y (l + 1) (Fin.snoc θ ξ) := fun ξ => by
            rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hζl0.ne', ENNReal.rpow_one]
          simpa only [hsimp] using hjen
        calc ∫⁻ θ, Y l θ ∂(Measure.pi fun i : Fin l => τ i)
            ≤ ∫⁻ θ, ∫⁻ ξ, Y (l + 1) (Fin.snoc θ ξ) ∂τ l ∂(Measure.pi fun i : Fin l => τ i) :=
              lintegral_mono hle
          _ = ∫⁻ p, Y (l + 1) (Fin.snoc p.1 p.2) ∂((Measure.pi fun i : Fin l => τ i).prod (τ l)) :=
              (lintegral_prod _ hmeas_prod.aemeasurable).symm
          _ = ∫⁻ θ, Y (l + 1) θ ∂(Measure.pi fun i : Fin (l + 1) => τ i) := by
              rw [← hmp.map_eq, lintegral_map hmeas_l1 hmp.measurable]
              rfl
          _ < ∞ := ih_fin
  have h0 := hmain 0 (Nat.zero_le r)
  refine ⟨h0.1 Fin.elim0, ?_⟩
  have hdirac := h0.2
  rw [Measure.pi_of_empty _ Fin.elim0, lintegral_dirac] at hdirac
  exact hdirac

/-- The recursion `X = (1 / ζ) log ∫ exp (ζ f)`, written for `exp X` and `exp f`. -/
theorem ofReal_exp_eq_lintegral_rpow {μ : Measure T} [NeZero μ] {f : T → ℝ} {z x : ℝ}
    (hf : Integrable (fun ξ => Real.exp (z * f ξ)) μ)
    (hx : x = z⁻¹ * Real.log (∫ ξ, Real.exp (z * f ξ) ∂μ)) :
    ENNReal.ofReal (Real.exp x) = (∫⁻ ξ, ENNReal.ofReal (Real.exp (f ξ)) ^ z ∂μ) ^ z⁻¹ := by
  have hp := integral_exp_pos hf
  simp only [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm (f _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hf (.of_forall fun _ => (Real.exp_pos _).le),
    ENNReal.ofReal_rpow_of_pos hp, hx, Real.rpow_def_of_pos hp, mul_comm]

/-- **The Parisi recursion is well defined** (Panchenko, after Eq. (2.51)). Let the functions `X l`
satisfy the recursion `X l θ = (1 / ζ l) log ∫ exp (ζ l X (l + 1) (θ, ξ)) dτ l(ξ)`, and let `s` be
at least as large as all the parameters. If `exp (s X r)` is integrable, then all integrals in the
recursion are finite, for almost every `θ`, and `exp (s X l)` is integrable for every `l`. -/
theorem ae_integrable_exp_parisi_recursion (hζ0 : ∀ p < r, 0 < ζ p) {s : ℝ}
    (hs : ∀ p < r, ζ p ≤ s) {X : (l : ℕ) → (Fin l → T) → ℝ}
    (hXr : AEMeasurable (X r) (Measure.pi fun i : Fin r => τ i))
    (hXs : Integrable (fun θ => Real.exp (s * X r θ)) (Measure.pi fun i : Fin r => τ i))
    (hX : ∀ l < r, ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i,
      X l θ = (ζ l)⁻¹ * Real.log (∫ ξ, Real.exp (ζ l * X (l + 1) (Fin.snoc θ ξ)) ∂τ l)) :
    (∀ l < r, ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i,
      Integrable (fun ξ => Real.exp (ζ l * X (l + 1) (Fin.snoc θ ξ))) (τ l)) ∧
    ∀ l ≤ r, Integrable (fun θ => Real.exp (s * X l θ)) (Measure.pi fun i : Fin l => τ i) := by
  -- the inner integrals for one step of the recursion
  let μ (l : ℕ) : Measure (Fin l → T) := Measure.pi fun i : Fin l => τ i
  have hstep (l : ℕ) (hl : l < r)
      (h : Integrable (fun θ => Real.exp (s * X (l + 1) θ)) (μ (l + 1))) :
      Integrable (fun p : (Fin l → T) × T => Real.exp (s * X (l + 1) (Fin.snoc p.1 p.2)))
        ((Measure.pi fun i : Fin l => τ i).prod (τ l)) :=
    (measurePreserving_finSnoc fun i : Fin (l + 1) => τ i).integrable_comp_of_integrable h
  have hint (l : ℕ) (hl : l < r)
      (h : Integrable (fun θ => Real.exp (s * X (l + 1) θ)) (μ (l + 1))) :
      ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i,
        Integrable (fun ξ => Real.exp (ζ l * X (l + 1) (Fin.snoc θ ξ))) (τ l) :=
    (hstep l hl h).prod_right_ae.mono fun θ hθ =>
      integrable_exp_mul_of_nonneg_of_le hθ (hζ0 l hl).le (hs l hl)
  have hmain {l : ℕ} (hl : l ≤ r) : AEMeasurable (X l) (Measure.pi fun i : Fin l => τ i) ∧
      Integrable (fun θ => Real.exp (s * X l θ)) (Measure.pi fun i : Fin l => τ i) := by
    induction hl using Nat.decreasingInduction with
    | self => exact ⟨hXr, hXs⟩
    | of_succ l hl ih =>
      have hm : AEMeasurable (X l) (Measure.pi fun i : Fin l => τ i) := by
        have h := ih.1.comp_quasiMeasurePreserving
          (measurePreserving_finSnoc fun i : Fin (l + 1) => τ i).quasiMeasurePreserving
        have h' := (h.const_mul (ζ l)).exp.aestronglyMeasurable.integral_prod_right'
        exact ((Real.measurable_log.comp_aemeasurable h'.aemeasurable).const_mul _).congr
            ((hX l hl).mono fun _ h => h.symm)
      refine ⟨hm, (hstep l hl ih.2).integral_prod_left.mono'
        (hm.const_mul s).exp.aestronglyMeasurable ?_⟩
      filter_upwards [hX l hl, hint l hl ih.2, (hstep l hl ih.2).prod_right_ae] with θ h1 h2 h3
      have hs0 := (hζ0 l hl).trans_le (hs l hl)
      -- Lyapunov monotonicity of `t ↦ t⁻¹ log ∫ exp (t f)`
      have h4 := monotoneOn_inv_mul_cgf_sub_log_real (μ := τ l) (fun ξ => X (l + 1) (Fin.snoc θ ξ))
        ⟨h2, (hζ0 l hl).ne'⟩ ⟨h3, hs0.ne'⟩ (hs l hl)
      simp only [probReal_univ, Real.log_one, sub_zero] at h4
      have h5 : X l θ ≤ s⁻¹ * Real.log (∫ ξ, Real.exp (s * X (l + 1) (Fin.snoc θ ξ)) ∂τ l) :=
        h1.trans_le h4
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_log (integral_exp_pos h3)]
      exact Real.exp_le_exp.2 ((le_inv_mul_iff₀ hs0).1 h5)
  exact ⟨fun l hl => hint l hl (hmain hl).2, fun l hl => (hmain hl).2⟩

/-- **Theorem 2.9 (Panchenko).** Let `v α` be the normalized weights of a Ruelle cascade of depth
`r` whose vertices have children with independent labels, with the law `τ p` at level `p`. Let `X r`
be a measurable function of the labels on the path to a leaf with `E exp (ζ (r - 1) X r) < ∞`, and
let the functions `X l` satisfy the recursion
`X l θ = (1 / ζ l) log ∫ exp (ζ l X (l + 1) (θ, ξ)) dτ l(ξ)` for almost every `θ` and all `l < r`.
Then `E log ∑ α, v α exp X r(labels of α) = X 0`. The moment condition only ensures that the
integrals in the recursion are finite; `integral_log_tsum_cascade_mul` does not need it. -/
theorem integral_log_tsum_cascade_exp (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {X : (l : ℕ) → (Fin l → T) → ℝ} (hXr : Measurable (X r))
    (hXs : Integrable (fun θ => Real.exp (ζ (r - 1) * X r θ)) (Measure.pi fun i : Fin r => τ i))
    (hX : ∀ l < r, ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i,
      X l θ = (ζ l)⁻¹ * Real.log (∫ ξ, Real.exp (ζ l * X (l + 1) (Fin.snoc θ ξ)) ∂τ l))
    (h : HasLaw (fun ω => (u ω, η ω)) (cascadeLaw(ζ).prod labelLaw(τ)) P) :
    Integrable (fun ω => Real.log (∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) /
      (∑' β : Fin r → ℕ, ∏ i, leafLabel (u ω) β i) *
        ENNReal.ofReal (Real.exp (X r (leafLabel (η ω) α)))).toReal) P ∧
    ∫ ω, Real.log (∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) /
      (∑' β : Fin r → ℕ, ∏ i, leafLabel (u ω) β i) *
        ENNReal.ofReal (Real.exp (X r (leafLabel (η ω) α)))).toReal ∂P = X 0 Fin.elim0 := by
  have hY : ∀ l < r, ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i, ENNReal.ofReal (Real.exp (X l θ)) =
      (∫⁻ ξ, ENNReal.ofReal (Real.exp (X (l + 1) (Fin.snoc θ ξ))) ^ ζ l ∂τ l) ^ (ζ l)⁻¹ := by
    intro l hl
    filter_upwards [(ae_integrable_exp_parisi_recursion hζ0 (fun p hp => hmono.monotoneOn hp
      (Nat.sub_lt (by lia) one_pos : r - 1 < r) (by lia)) hXr.aemeasurable hXs hX).1 l hl,
      hX l hl] with θ h1 h2
    exact ofReal_exp_eq_lintegral_rpow h1 h2
  have hmain := integral_log_tsum_cascade_mul hζ0 hζ1 hmono
    (Y := fun l θ => ENNReal.ofReal (Real.exp (X l θ))) (by fun_prop) hY
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top h
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos (X 0 Fin.elim0)).le, Real.log_exp] using hmain

section Independent

/-! ### Several independent copies of the labels -/

variable {K : Type*} [Fintype K] {T : K → Type*} [∀ k, MeasurableSpace (T k)]
  {τ : ℕ → (k : K) → Measure (T k)} [∀ p k, IsProbabilityMeasure (τ p k)]
  {u : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞} {η : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → (k : K) → T k}

/-- **The Parisi recursion is multiplicative (Panchenko, Eq. (2.59)).** Let every label be a family
of independent labels, one for each `k` in a finite set. If the functions `Y k l` satisfy the
recursion for every `k`, then their products over `k` satisfy the recursion. -/
theorem ae_prod_parisi_recursion {Y : (k : K) → (l : ℕ) → (Fin l → T k) → ℝ≥0∞}
    (hYr : ∀ k, Measurable (Y k r)) (hζ : ∀ p < r, 0 ≤ ζ p)
    (hY : ∀ k, ∀ l < r, ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i k,
      Y k l θ = (∫⁻ ξ, Y k (l + 1) (Fin.snoc θ ξ) ^ ζ l ∂τ l k) ^ (ζ l)⁻¹) {l : ℕ} (hl : l < r) :
    ∀ᵐ θ ∂Measure.pi fun i : Fin l => Measure.pi (τ i),
      ∏ k, Y k l (fun i => θ i k) =
        (∫⁻ ξ, (∏ k, Y k (l + 1) fun i => (Fin.snoc θ ξ : Fin (l + 1) → (k : K) → T k) i k) ^ ζ l
          ∂Measure.pi (τ l)) ^ (ζ l)⁻¹ := by
  have hcoord (k : K) : MeasurePreserving (fun (θ : Fin l → (k : K) → T k) i => θ i k)
      (Measure.pi fun i : Fin l => Measure.pi (τ i)) (Measure.pi fun i : Fin l => τ i k) :=
    measurePreserving_pi _ _ fun i : Fin l => measurePreserving_eval (τ i) k
  have hsec (k : K) : ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i k,
      AEMeasurable (fun ξ => Y k (l + 1) (Fin.snoc θ ξ)) (τ l k) :=
    (((aemeasurable_parisi_recursion (hYr k) (hY k) hl).comp_quasiMeasurePreserving
      (measurePreserving_finSnoc fun i : Fin (l + 1) => τ i k).quasiMeasurePreserving
        ).aestronglyMeasurable.prodMk_left).mono fun _ h => h.aemeasurable
  filter_upwards [ae_all_iff.2 fun k => (hcoord k).quasiMeasurePreserving.ae (hY k l hl),
    ae_all_iff.2 fun k => (hcoord k).quasiMeasurePreserving.ae (hsec k)] with θ h1 h2
  have hsnoc (ξ : (k : K) → T k) (k : K) :
      (fun i => (Fin.snoc θ ξ : Fin (l + 1) → (k : K) → T k) i k) =
        Fin.snoc (fun i => θ i k) (ξ k) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  simp only [hsnoc, h1, ← ENNReal.prod_rpow_of_nonneg (hζ l hl)]
  rw [lintegral_fintype_prod_eq_prod_of_aemeasurable (τ l) fun k => (h2 k).pow_const (ζ l),
    ENNReal.prod_rpow_of_nonneg (inv_nonneg.2 (hζ l hl))]

/-- **Theorem 2.9 for independent copies, in multiplicative form (Panchenko, Eq. (2.60)).** Let
every label of the cascade be a family of independent labels, one for each `k` in a finite set, and
let the functions `Y k l` satisfy the recursion for every `k`. Then
`E log ∑ α, v α ∏ k, Y k r(labels `k` of α) = ∑ k, log Y k 0`. -/
theorem integral_log_tsum_cascade_prod (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {Y : (k : K) → (l : ℕ) → (Fin l → T k) → ℝ≥0∞}
    (hYr : ∀ k, Measurable (Y k r)) (hY : ∀ k, ∀ l < r, ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i k,
      Y k l θ = (∫⁻ ξ, Y k (l + 1) (Fin.snoc θ ξ) ^ ζ l ∂τ l k) ^ (ζ l)⁻¹)
    (h0 : ∀ k, Y k 0 Fin.elim0 ≠ 0) (htop : ∀ k, Y k 0 Fin.elim0 ≠ ∞)
    (h : HasLaw (fun ω => (u ω, η ω)) (cascadeLaw(ζ).prod labelLaw(fun p => Measure.pi (τ p))) P) :
    Integrable (fun ω => Real.log (∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) /
      (∑' β : Fin r → ℕ, ∏ i, leafLabel (u ω) β i) *
        ∏ k, Y k r fun i => leafLabel (η ω) α i k).toReal) P ∧
    ∫ ω, Real.log (∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) /
      (∑' β : Fin r → ℕ, ∏ i, leafLabel (u ω) β i) *
        ∏ k, Y k r fun i => leafLabel (η ω) α i k).toReal ∂P =
      ∑ k, Real.log (Y k 0 Fin.elim0).toReal := by
  have h00 (k : K) : (fun i : Fin 0 => (Fin.elim0 i : (k : K) → T k) k) = Fin.elim0 :=
    Subsingleton.elim _ _
  have hmain := integral_log_tsum_cascade_mul hζ0 hζ1 hmono
    (Y := fun l (θ : Fin l → (k : K) → T k) => ∏ k, Y k l fun i => θ i k) (by fun_prop)
    (fun l hl => ae_prod_parisi_recursion hYr (fun p hp => (hζ0 p hp).le) hY hl)
    (by simpa only [h00, Finset.prod_ne_zero_iff] using fun k _ => h0 k)
    (by simpa only [h00] using ENNReal.prod_ne_top fun k _ => htop k) h
  refine ⟨hmain.1, hmain.2.trans ?_⟩
  simp only [h00, ENNReal.toReal_prod]
  exact Real.log_prod fun k _ => ENNReal.toReal_ne_zero.2 ⟨h0 k, htop k⟩

/-- **Theorem 2.9 for independent copies (Panchenko, Eq. (2.60)).** Let every label of the cascade
be a family of independent labels, one for each `k` in a finite set, and let the functions `X k l`
satisfy the recursion of Theorem 2.9 for every `k`. Then
`E log ∑ α, v α exp (∑ k, X k r(labels `k` of α)) = ∑ k, X k 0`. For `N` copies of the same label
and the same function, the right side is `N X 0`. -/
theorem integral_log_tsum_cascade_exp_sum (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {X : (k : K) → (l : ℕ) → (Fin l → T k) → ℝ}
    (hXr : ∀ k, Measurable (X k r))
    (hXs : ∀ k, Integrable (fun θ => Real.exp (ζ (r - 1) * X k r θ))
      (Measure.pi fun i : Fin r => τ i k))
    (hX : ∀ k, ∀ l < r, ∀ᵐ θ ∂Measure.pi fun i : Fin l => τ i k,
      X k l θ = (ζ l)⁻¹ * Real.log (∫ ξ, Real.exp (ζ l * X k (l + 1) (Fin.snoc θ ξ)) ∂τ l k))
    (h : HasLaw (fun ω => (u ω, η ω)) (cascadeLaw(ζ).prod labelLaw(fun p => Measure.pi (τ p))) P) :
    Integrable (fun ω => Real.log (∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) /
      (∑' β : Fin r → ℕ, ∏ i, leafLabel (u ω) β i) *
        ENNReal.ofReal (Real.exp (∑ k, X k r fun i => leafLabel (η ω) α i k))).toReal) P ∧
    ∫ ω, Real.log (∑' α : Fin r → ℕ, (∏ i, leafLabel (u ω) α i) /
      (∑' β : Fin r → ℕ, ∏ i, leafLabel (u ω) β i) *
        ENNReal.ofReal (Real.exp (∑ k, X k r fun i => leafLabel (η ω) α i k))).toReal ∂P =
      ∑ k, X k 0 Fin.elim0 := by
  have hmain := integral_log_tsum_cascade_prod hζ0 hζ1 hmono
    (Y := fun k l θ => ENNReal.ofReal (Real.exp (X k l θ))) (fun k => by fun_prop)
    (fun k l hl => by
      filter_upwards [(ae_integrable_exp_parisi_recursion hζ0 (fun p hp => hmono.monotoneOn hp
        (Nat.sub_lt (by lia) one_pos : r - 1 < r) (by lia)) (hXr k).aemeasurable (hXs k) (hX k)).1
        l hl, hX k l hl] with θ h1 h2
      exact ofReal_exp_eq_lintegral_rpow h1 h2)
    (fun k => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne') (fun k => ENNReal.ofReal_ne_top) h
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le] using hmain

end Independent
end SpinGlasses

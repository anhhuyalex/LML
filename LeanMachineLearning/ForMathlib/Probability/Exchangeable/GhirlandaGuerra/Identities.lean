/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Ghirlanda–Guerra identities for the law of an array

Let `μ` be the law of a random array `R = (R l l')_{l, l' ∈ ℕ}` with entries in a measurable space
`E`.  In the theory of spin glasses `R l l'` is the overlap of the replicas `l` and `l'`.  The
Ghirlanda–Guerra identities say: given the entries `R l l'` with `l ≠ l' < n`, the entry `R j n` in
the new column `n` is, with probability `1 / n`, a new independent copy of `R 0 1`, and, with
probability `1 / n` each, equal to `R j l` for `l < n`, `l ≠ j`.

The definition `GhirlandaGuerra μ` states this as an equality of measures.  The diagonal entries
`R l l` are left out, as in the book: the identities are not assumed for functions of `R l l`.

## Main declarations

* `ProbabilityTheory.GhirlandaGuerra`: the identities for the law of an array.
* `ProbabilityTheory.GhirlandaGuerra.lintegral_eq`, `ProbabilityTheory.GhirlandaGuerra.integral_eq`:
  the identities for a function of the old entries and the new entry together.
* `ProbabilityTheory.ghirlandaGuerra_iff_integral_mul`: equivalence with Eq. (2.106) of the book,
  for products `f (R l l')_{l ≠ l'} * ψ (R j n)` of bounded measurable functions.
* `ProbabilityTheory.GhirlandaGuerra.map`: the identities pass to the array `(κ (R l l'))`.
* `ProbabilityTheory.ghirlandaGuerra_of_zero`: for an exchangeable array it suffices to assume the
  identities for `j = 0`.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 2.4.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace ProbabilityTheory

/-- The entries `R l l'`, `l ≠ l'`, `l, l' < n`, of an array `R`. -/
scoped notation "offDiag[" n ", " R "]" =>
  fun p : {p : Fin n × Fin n // p.1 ≠ p.2} => R (Fin.val (Prod.fst (Subtype.val p)))
    (Fin.val (Prod.snd (Subtype.val p)))

variable {E : Type*} [MeasurableSpace E] {μ : Measure (ℕ → ℕ → E)}

/-- **The Ghirlanda–Guerra identities** (Panchenko, Eq. (2.106)) for the law `μ` of an array `R`.
For every `n` and `j < n`, `n` times the joint law of `(R l l')_{l ≠ l' < n}` and the new entry
`R j n` is the sum of the product of the laws of `(R l l')_{l ≠ l' < n}` and `R 0 1`, and of the
joint laws of `(R l l')_{l ≠ l' < n}` and `R j l` for `l < n`, `l ≠ j`. -/
def GhirlandaGuerra (μ : Measure (ℕ → ℕ → E)) : Prop :=
  ∀ (n : ℕ) (j : Fin n), (n : ℝ≥0∞) • μ.map (fun R => (offDiag[n, R], R j n)) =
    (μ.map fun R => offDiag[n, R]).prod (μ.map fun R => R 0 1) +
      ∑ l ∈ univ.erase j, μ.map fun R => (offDiag[n, R], R j l)

/-- The identities for sets: the event that the old entries lie in `s` and the new one in `t`. -/
theorem GhirlandaGuerra.measure_eq [SFinite μ] (h : GhirlandaGuerra μ) {n : ℕ} (j : Fin n)
    {s : Set ({p : Fin n × Fin n // p.1 ≠ p.2} → E)} {t : Set E} (hs : MeasurableSet s)
    (ht : MeasurableSet t) :
    (n : ℝ≥0∞) * μ {R | offDiag[n, R] ∈ s ∧ R j n ∈ t} =
      μ {R | offDiag[n, R] ∈ s} * μ {R | R 0 1 ∈ t} +
        ∑ l ∈ univ.erase j, μ {R | offDiag[n, R] ∈ s ∧ R j l ∈ t} := by
  have h := congrArg (fun m => m (s ×ˢ t)) (h n j)
  simp only [smul_apply, add_apply, Measure.prod_prod, smul_eq_mul,
    sum_apply] at h
  rw [Measure.map_apply (by fun_prop) (hs.prod ht), Measure.map_apply (by fun_prop) hs,
    Measure.map_apply (by fun_prop) ht] at h
  refine h.trans (congrArg _ (sum_congr rfl fun l _ => ?_))
  rw [Measure.map_apply (by fun_prop) (hs.prod ht)]
  rfl

/-- The identities for a nonnegative function of the old entries and the new entry. -/
theorem GhirlandaGuerra.lintegral_eq [SFinite μ] (h : GhirlandaGuerra μ) {n : ℕ} (j : Fin n)
    {g : ({p : Fin n × Fin n // p.1 ≠ p.2} → E) × E → ℝ≥0∞} (hg : Measurable g) :
    (n : ℝ≥0∞) * ∫⁻ R, g (offDiag[n, R], R j n) ∂μ =
      (∫⁻ R, ∫⁻ S, g (offDiag[n, R], S 0 1) ∂μ ∂μ) +
        ∑ l ∈ univ.erase j, ∫⁻ R, g (offDiag[n, R], R j l) ∂μ := by
  have h := congrArg (fun m => ∫⁻ x, g x ∂m) (h n j)
  simp only [lintegral_smul_measure, smul_eq_mul, lintegral_add_measure,
    lintegral_finsetSum_measure] at h
  rw [lintegral_map hg (by fun_prop), lintegral_prod _ hg.aemeasurable,
    lintegral_map hg.lintegral_prod_right' (by fun_prop)] at h
  rw [h]
  congr 1
  · refine lintegral_congr fun R => ?_
    rw [lintegral_map (by fun_prop) (by fun_prop)]
  · exact sum_congr rfl fun l _ => lintegral_map hg (by fun_prop)

/-- The identities for a bounded function, with values in a normed space, of the old entries and the
new entry. -/
theorem GhirlandaGuerra.integral_eq [IsFiniteMeasure μ] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (h : GhirlandaGuerra μ) {n : ℕ} (j : Fin n)
    {g : ({p : Fin n × Fin n // p.1 ≠ p.2} → E) × E → F} (hg : StronglyMeasurable g) {C : ℝ}
    (hC : ∀ x, ‖g x‖ ≤ C) :
    (n : ℝ) • ∫ R, g (offDiag[n, R], R j n) ∂μ =
      (∫ R, ∫ S, g (offDiag[n, R], S 0 1) ∂μ ∂μ) +
        ∑ l ∈ univ.erase j, ∫ R, g (offDiag[n, R], R j l) ∂μ := by
  have hi : ∀ (m : Measure (({p : Fin n × Fin n // p.1 ≠ p.2} → E) × E)) [IsFiniteMeasure m],
      Integrable g m := fun m _ => .of_bound hg.aestronglyMeasurable C (ae_of_all _ hC)
  have h := congrArg (fun m => ∫ x, g x ∂m) (h n j)
  simp only [integral_smul_measure] at h
  rw [integral_add_measure (hi _) (integrable_finsetSum_measure.2 fun l _ => hi _),
    integral_finsetSum_measure fun l _ => hi _,
    integral_map (Measurable.aemeasurable (by fun_prop)) hg.aestronglyMeasurable] at h
  simp only [ENNReal.toReal_natCast] at h
  rw [h]
  congr 1
  · rw [integral_prod _ (hi _), integral_map (Measurable.aemeasurable (by fun_prop))
      hg.integral_prod_right'.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun R => ?_)
    exact integral_map (Measurable.aemeasurable (by fun_prop))
      (hg.comp_measurable measurable_prodMk_left).aestronglyMeasurable
  · exact sum_congr rfl fun l _ => integral_map (Measurable.aemeasurable (by fun_prop))
      hg.aestronglyMeasurable

/-- **Equivalence with the form in the book.**  The law of an array satisfies the Ghirlanda–Guerra
identities if and only if, for all `j < n` and all bounded measurable `f` and `ψ`,
`n E[f ψ(R j n)] = E[f] E[ψ(R 0 1)] + ∑_{l ≠ j} E[f ψ(R j l)]`, where `f` is a function of
`(R l l')_{l ≠ l' < n}` (Panchenko, Eq. (2.106)). -/
theorem ghirlandaGuerra_iff_integral_mul [IsFiniteMeasure μ] :
    GhirlandaGuerra μ ↔ ∀ (n : ℕ) (j : Fin n) (f : ({p : Fin n × Fin n // p.1 ≠ p.2} → E) → ℝ)
      (ψ : E → ℝ), Measurable f → Measurable ψ → (∃ C, ∀ x, |f x| ≤ C) → (∃ C, ∀ x, |ψ x| ≤ C) →
        (n : ℝ) * ∫ R, f offDiag[n, R] * ψ (R j n) ∂μ =
          (∫ R, f offDiag[n, R] ∂μ) * (∫ R, ψ (R 0 1) ∂μ) +
            ∑ l ∈ univ.erase j, ∫ R, f offDiag[n, R] * ψ (R j l) ∂μ := by
  refine ⟨fun h n j f ψ hf hψ ⟨C, hC⟩ ⟨D, hD⟩ => ?_, fun h n j => ?_⟩
  · have := h.integral_eq j (g := fun x => f x.1 * ψ x.2) (C := C * D)
      (by fun_prop) fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hC _) (hD _) (abs_nonneg _) ((abs_nonneg _).trans (hC x.1))
    simpa only [smul_eq_mul, integral_const_mul, integral_mul_const] using this
  · have : IsFiniteMeasure ((n : ℝ≥0∞) • μ.map fun R => (offDiag[n, R], R j n)) :=
      Measure.smul_finite _ (ENNReal.natCast_ne_top n)
    refine Measure.ext_prod fun {s t} hs ht => ?_
    have hb : ∀ {α : Type _} (u : Set α) (x : α), |u.indicator (fun _ => (1 : ℝ)) x| ≤ 1 :=
      fun u x => by by_cases hx : x ∈ u <;> simp [hx]
    have key := h n j (s.indicator fun _ => 1) (t.indicator fun _ => 1)
      (measurable_const.indicator hs) (measurable_const.indicator ht) ⟨1, hb s⟩ ⟨1, hb t⟩
    have hm : ∀ {Y : (ℕ → ℕ → E) → E}, Measurable Y →
        ∫ R, s.indicator (fun _ => (1 : ℝ)) offDiag[n, R] *
          t.indicator (fun _ => (1 : ℝ)) (Y R) ∂μ =
          (μ.map fun R => (offDiag[n, R], Y R)).real (s ×ˢ t) := fun {Y} hY => by
      rw [map_measureReal_apply (by fun_prop) (hs.prod ht), ← integral_indicator_one
        ((show Measurable fun R => (offDiag[n, R], Y R) by fun_prop) (hs.prod ht))]
      refine integral_congr_ae (ae_of_all _ fun R => ?_)
      by_cases h₁ : offDiag[n, R] ∈ s <;> by_cases h₂ : Y R ∈ t <;> simp [Set.indicator, h₁, h₂]
    have h1 : ∀ {β : Type _} [MeasurableSpace β] {Y : (ℕ → ℕ → E) → β} {u : Set β}, Measurable Y →
        MeasurableSet u → ∫ R, u.indicator (fun _ => (1 : ℝ)) (Y R) ∂μ = (μ.map Y).real u :=
      fun {β} _ {Y u} hY hu => by
        rw [map_measureReal_apply hY hu, ← integral_indicator_one (hY hu)]
        rfl
    rw [hm (Y := fun R => R j n) (by fun_prop), h1 (Y := fun R => offDiag[n, R]) (by fun_prop) hs,
      h1 (Y := fun R => R 0 1) (by fun_prop) ht,
      sum_congr rfl fun (l : Fin n) _ => hm (Y := fun R => R j l) (by fun_prop)] at key
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
    simp only [smul_apply, add_apply, Measure.prod_prod, smul_eq_mul,
      sum_apply]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (ENNReal.sum_ne_top.2 fun _ _ => measure_ne_top _ _),
      ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    exact key

/-- A decomposition of a joint law as in the Ghirlanda–Guerra identities is preserved by maps
applied to the two components. -/
private theorem smul_map_prodMk_comp {Ω ι A A' E' : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace A'] [MeasurableSpace E'] {μ : Measure Ω} [SFinite μ] {c : ℝ≥0∞} {s : Finset ι}
    {X : Ω → A} {Z Y₀ : Ω → E} {Y : ι → Ω → E} (hX : Measurable X) (hZ : Measurable Z)
    (hY₀ : Measurable Y₀) (hY : ∀ l, Measurable (Y l)) {T : A → A'} {κ : E → E'} (hT : Measurable T)
    (hκ : Measurable κ) (h : c • μ.map (fun ω => (X ω, Z ω)) = (μ.map X).prod (μ.map Y₀) +
      ∑ l ∈ s, μ.map fun ω => (X ω, Y l ω)) :
    c • μ.map (fun ω => (T (X ω), κ (Z ω))) =
      (μ.map fun ω => T (X ω)).prod (μ.map fun ω => κ (Y₀ ω)) +
        ∑ l ∈ s, μ.map fun ω => (T (X ω), κ (Y l ω)) := by
  have hTκ := hT.prodMap hκ
  have hp : ((μ.map X).prod (μ.map Y₀)).map (Prod.map T κ) =
      (μ.map (T ∘ X)).prod (μ.map (κ ∘ Y₀)) := by
    rw [← Measure.map_prod_map _ _ hT hκ, Measure.map_map hT hX, Measure.map_map hκ hY₀]
  have h := congrArg (Measure.map (Prod.map T κ)) h
  rw [Measure.map_add _ _ hTκ, Measure.map_smul _ hTκ.aemeasurable,
    Measure.map_map hTκ (hX.prodMk hZ), hp] at h
  refine h.trans (congrArg _ ((Measure.map_finset_sum hTκ.aemeasurable).trans
    (sum_congr rfl fun l _ => ?_)))
  rw [Measure.map_map hTκ (hX.prodMk (hY l))]
  rfl

/-- The identities pass from the array `(R l l')` to the array `(κ (R l l'))`. -/
theorem GhirlandaGuerra.map [SFinite μ] {E' : Type*} [MeasurableSpace E']
    (h : GhirlandaGuerra μ) {κ : E → E'} (hκ : Measurable κ) :
    GhirlandaGuerra (μ.map fun R l l' => κ (R l l')) := fun n j => by
  have hm : Measurable fun (R : ℕ → ℕ → E) l l' => κ (R l l') := by fun_prop
  rw [Measure.map_map (by fun_prop) hm, Measure.map_map (by fun_prop) hm,
    Measure.map_map (by fun_prop) hm, sum_congr rfl fun l _ => Measure.map_map (by fun_prop) hm]
  exact smul_map_prodMk_comp (by fun_prop) (by fun_prop) (by fun_prop) (fun l => by fun_prop)
    (T := fun x p => κ (x p)) (by fun_prop) hκ (h n j)

/-- **The first replica suffices.**  If the law of the array is invariant under the permutations of
finitely many indices and the identities hold for `j = 0`, then they hold for every `j`.  In the
book this is the remark after Eq. (2.106) that the replicas are interchangeable. -/
theorem ghirlandaGuerra_of_zero [SFinite μ]
    (hexch : ∀ e : Equiv.Perm ℕ, {l | e l ≠ l}.Finite → μ.map (fun R l l' => R (e l) (e l')) = μ)
    (h : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) • μ.map (fun R => (offDiag[n + 1, R], R 0 (n + 1))) =
      (μ.map fun R => offDiag[n + 1, R]).prod (μ.map fun R => R 0 1) +
        ∑ l ∈ univ.erase (0 : Fin (n + 1)), μ.map fun R => (offDiag[n + 1, R], R 0 l)) :
    GhirlandaGuerra μ := by
  rintro (_ | m) j
  · exact j.elim0
  have he : {l | Equiv.swap (j : ℕ) 0 l ≠ l}.Finite :=
    (Set.toFinite {(j : ℕ), 0}).subset fun l hl => by
      by_contra hl'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hl'
      exact hl (Equiv.swap_apply_of_ne_of_ne hl'.1 hl'.2)
  have hcoe : ∀ l : Fin (m + 1), Equiv.swap (j : ℕ) 0 l = (Equiv.swap j 0 l : Fin (m + 1)) :=
    fun l => by
      by_cases h₁ : l = j
      · simp [h₁]
      by_cases h₂ : l = 0
      · simp [h₂]
      rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂, Equiv.swap_apply_of_ne_of_ne]
      · exact fun h => h₁ (Fin.ext h)
      · exact fun h => h₂ (Fin.ext h)
  have hlast : Equiv.swap (j : ℕ) 0 (m + 1) = m + 1 :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  -- relabelling of the entries by the transposition of `j` and `0`
  have hT : Measurable fun x : ({p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2} → E) =>
      fun p : {p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2} =>
        x ⟨(Equiv.swap j 0 p.val.1, Equiv.swap j 0 p.val.2),
            (Equiv.swap j 0).injective.ne p.property⟩ := by
    fun_prop
  have hR : Measurable fun (R : ℕ → ℕ → E) l l' =>
      R (Equiv.swap (j : ℕ) 0 l) (Equiv.swap (j : ℕ) 0 l') := by fun_prop
  have hmap : ∀ {β : Type _} [MeasurableSpace β] {F : (ℕ → ℕ → E) → β}, Measurable F →
      μ.map F = μ.map fun R => F fun l l' =>
        R (Equiv.swap (j : ℕ) 0 l) (Equiv.swap (j : ℕ) 0 l') := fun {β} _ {F} hF => by
    conv_lhs => rw [← hexch _ he, Measure.map_map hF hR]
    rfl
  have h := smul_map_prodMk_comp (by fun_prop) (by fun_prop) (by fun_prop) (fun l => by fun_prop) hT
    (measurable_id (α := E)) (h m)
  rw [hmap (F := fun R => (offDiag[m + 1, R], R j (m + 1))) (by fun_prop),
    hmap (F := fun R => offDiag[m + 1, R]) (by fun_prop),
    sum_congr rfl fun (l : Fin (m + 1)) _ =>
      hmap (F := fun R => (offDiag[m + 1, R], R j l)) (by fun_prop)]
  simp only [hcoe, hlast, Equiv.swap_apply_left]
  refine h.trans (congrArg _ ?_)
  refine sum_nbij' (Equiv.swap j 0) (Equiv.swap j 0) ?_ ?_ ?_ ?_ ?_ <;>
    simp [Equiv.swap_apply_eq_iff]

end ProbabilityTheory

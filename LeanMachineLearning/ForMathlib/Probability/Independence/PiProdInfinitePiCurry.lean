/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two presentations of an i.i.d. family of (count, i.i.d. family) pairs

An i.i.d. family indexed by a finite set `I` of pairs `(n_i, y_i)`, with `n_i ~ μ` and `y_i` an
i.i.d. family of law `ν` indexed by an arbitrary type `K` (for the diluted model `K = ℕ`), can be
presented as an `I`-indexed product of the laws `μ ⊗ ν^{⊗K}`, or as the independent pair of the
count vector `(n_i)` and the i.i.d. array `(τ_{(i, j)})_{(i, j) ∈ I × K}`.
`map_pi_prod_infinitePi_curry_general` identifies the two, and `map_pi_prod_infinitePi_curry` is the
case `K = ℕ` of the diluted model (with `integral_integral_infinitePi_curry`).
`map_pi_prod_infinitePi_curry_of_injective` is the general form: the counts may have different laws,
and only the pairs at the places `e i` are kept, for an injective map `e`.

`map_pi_prod_infinitePi_prod_eq` is the form with one more independent variable, for a measurable
function of all the data. `pi_map_prod_eq_map_prod_pi` writes a product of images of product
measures as one image.

`map_prodMk_comp_injective_eq_pi` is the version for finitely many entries of two i.i.d. arrays,
read through injections and transformed by maps which do not change the laws.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory.Measure

variable {I K A T : Type*} [Fintype I] [MeasurableSpace A] [MeasurableSpace T]

/-- **Counts and marks of a subfamily.** Let the counts `(n_a)` be independent with the laws `μ a`,
and let the marks `(τ_{(a,j)})` be an independent i.i.d. array of law `ν`. For an injective map `e`,
the pairs `(n_{e i}, (τ_{(e i,j)})_j)` are independent with the laws `μ (e i) ⊗ ν^{⊗K}`. -/
theorem map_pi_prod_infinitePi_curry_of_injective {Λ : Type*} [Fintype Λ] (μ : Λ → Measure A)
    [∀ a, IsProbabilityMeasure (μ a)] (ν : Measure T) [IsProbabilityMeasure ν] {e : I → Λ}
    (he : Function.Injective e) :
    ((Measure.pi μ).prod (infinitePi fun _ : Λ × K => ν)).map
        (fun z (i : I) => (z.1 (e i), fun j : K => z.2 (e i, j))) =
      Measure.pi fun i : I => (μ (e i)).prod (infinitePi fun _ : K => ν) := by
  have hinj : Function.Injective (Prod.map e (id : K → K)) := he.prodMap Function.injective_id
  have hcur : (infinitePi fun _ : Λ × K => ν).map (fun τ (i : I) (j : K) => τ (e i, j)) =
      Measure.pi fun _ : I => infinitePi fun _ : K => ν := by
    have h := infinitePi_map_curry (X := T) (ι := I) (κ := K) (fun _ _ => ν)
    rw [← map_infinitePi_infinitePi_of_inj (P := fun _ => ν) hinj,
      Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop)] at h
    exact h.trans (infinitePi_eq_pi _)
  have h := (measurePreserving_arrowProdEquivProdArrow A (K → T) I (fun i => μ (e i))
    fun _ => infinitePi fun _ : K => ν).symm.map_eq
  rw [← pi_map_comp_of_injective μ he, ← hcur, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop)] at h
  exact h

/-- **Counts and marks.** The pair of the i.i.d. counts `(n_i)_{i ∈ I}` of law `μ` and the i.i.d.
array of marks `(τ_{(i,j)})` of law `ν`, regrouped as the family of pairs `(n_i, (τ_{(i,j)})_j)`,
has the law `⊗_i (μ ⊗ ν^{⊗K})`. -/
theorem map_pi_prod_infinitePi_curry_general (μ : Measure A) [IsProbabilityMeasure μ]
    (ν : Measure T) [IsProbabilityMeasure ν] :
    ((Measure.pi fun _ : I => μ).prod (infinitePi fun _ : I × K => ν)).map
        (fun z (i : I) => (z.1 i, fun j : K => z.2 (i, j))) =
      Measure.pi fun _ : I => μ.prod (infinitePi fun _ : K => ν) :=
  map_pi_prod_infinitePi_curry_of_injective (fun _ => μ) ν Function.injective_id

/-- **Counts and marks, as a measure preserving map.** This is
`map_pi_prod_infinitePi_curry_general` together with the measurability of the regrouping. -/
theorem measurePreserving_pi_prod_infinitePi_curry (μ : Measure A) [IsProbabilityMeasure μ]
    (ν : Measure T) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun (z : (I → A) × (I × K → T)) (i : I) => (z.1 i, fun j : K => z.2 (i, j)))
      ((Measure.pi fun _ : I => μ).prod (infinitePi fun _ : I × K => ν))
      (Measure.pi fun _ : I => μ.prod (infinitePi fun _ : K => ν)) :=
  ⟨by fun_prop, map_pi_prod_infinitePi_curry_general μ ν⟩

/-- **Finite prefixes.** The first `r` terms of an i.i.d. sequence and the first `r` rows and `q`
columns of an independent i.i.d. array have the finite product laws. -/
theorem measurePreserving_infinitePi_prod_infinitePi_prefix (μ : Measure A)
    [IsProbabilityMeasure μ] (ν : Measure T) [IsProbabilityMeasure ν] (r q : ℕ) :
    MeasurePreserving (fun p : (ℕ → A) × (ℕ × ℕ → T) =>
        (fun j : Fin r => p.1 j, fun i : Fin r × Fin q => p.2 (i.1, i.2)))
      ((infinitePi fun _ : ℕ => μ).prod (infinitePi fun _ : ℕ × ℕ => ν))
      ((Measure.pi fun _ : Fin r => μ).prod (Measure.pi fun _ : Fin r × Fin q => ν)) := by
  exact (measurePreserving_restrict_infinitePi μ Fin.val_injective).prod
    (measurePreserving_restrict_infinitePi ν (f := fun i : Fin r × Fin q => ((i.1 : ℕ), (i.2 : ℕ)))
      (Fin.val_injective.prodMap Fin.val_injective))

/-- **A law as a mixture over the counts.** Let `F` be a function of i.i.d. pairs `(n_i, y_i)`,
where `y_i` is an i.i.d. family indexed by `K`, and of an independent variable of law `ρ`. The law
of `F` is the law of the same function of the counts `n`, of one i.i.d. array indexed by `I × K`,
and of the variable of law `ρ`. The counts are the first coordinate, so one can condition on
them. -/
theorem map_pi_prod_infinitePi_prod_eq {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure T) [IsProbabilityMeasure ν]
    (ρ : Measure Y) [SFinite ρ] {F : (I → A × (K → T)) × Y → Z} (hF : Measurable F) :
    ((Measure.pi fun _ : I => μ.prod (infinitePi fun _ : K => ν)).prod ρ).map F =
      ((Measure.pi fun _ : I => μ).prod ((infinitePi fun _ : I × K => ν).prod ρ)).map
        fun p => F (fun i => (p.1 i, fun j => p.2.1 (i, j)), p.2.2) := by
  have h := ((measurePreserving_pi_prod_infinitePi_curry (I := I) (K := K) μ ν).prod
    (MeasurePreserving.id ρ)).comp (measurePreserving_prodAssoc _ _ ρ).symm
  rw [← h.map_eq, Measure.map_map hF h.measurable]
  rfl

/-- **A product of images of product measures is one image.** If `(x_ℓ, y_ℓ)` are independent pairs
of laws `μ_ℓ ⊗ Q_ℓ`, the variables `H_ℓ (x_ℓ, y_ℓ)` are independent. Their joint law is the image of
`(⊗ μ_ℓ) ⊗ (⊗ Q_ℓ)`. -/
theorem pi_map_prod_eq_map_prod_pi {B Z : Type*} [MeasurableSpace B] [MeasurableSpace Z]
    (μ : I → Measure A) [∀ i, IsProbabilityMeasure (μ i)] (Q : I → Measure B)
    [∀ i, IsProbabilityMeasure (Q i)] {H : I → A × B → Z} (hH : ∀ i, Measurable (H i)) :
    Measure.pi (fun i => ((μ i).prod (Q i)).map (H i)) =
      ((Measure.pi μ).prod (Measure.pi Q)).map fun z i => H i (z.1 i, z.2 i) := by
  have : ∀ i, IsProbabilityMeasure (((μ i).prod (Q i)).map (H i)) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hH i).aemeasurable).2 inferInstance
  have hHm : Measurable fun (x : I → A × B) i => H i (x i) := by fun_prop
  have h := (measurePreserving_arrowProdEquivProdArrow A B I μ Q).symm
  rw [← Measure.pi_map_pi fun i => (hH i).aemeasurable, ← h.map_eq,
    Measure.map_map hHm (MeasurableEquiv.measurable _)]
  rfl

/-- **Iterated integral over counts and marks.** An integral against the family of pairs
`(n_i, (τ_{(i,j)})_j)` of law `⊗_i (μ ⊗ ν^{⊗K})`, valued in any real normed space, is the iterated
integral over the independent count vector `n` and the i.i.d. array `τ`. -/
theorem integral_integral_infinitePi_curry_general {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure T)
    [IsProbabilityMeasure ν]
    (F : (I → A × (K → T)) → E)
    (hF : Integrable F (Measure.pi fun _ : I => μ.prod (infinitePi fun _ : K => ν))) :
    ∫ n, ∫ τ, F (fun i => (n i, fun j : K => τ (i, j))) ∂infinitePi (fun _ : I × K => ν)
        ∂Measure.pi (fun _ : I => μ) =
      ∫ ω, F ω ∂Measure.pi fun _ : I => μ.prod (infinitePi fun _ : K => ν) := by
  have hΨ : Measurable fun (z : (I → A) × (I × K → T)) (i : I) =>
      (z.1 i, fun j : K => z.2 (i, j)) := by fun_prop
  have hmap := map_pi_prod_infinitePi_curry_general (I := I) (K := K) μ ν
  have hint : Integrable
      (fun z : (I → A) × (I × K → T) => F fun i => (z.1 i, fun j : K => z.2 (i, j)))
      ((Measure.pi fun _ : I => μ).prod (infinitePi fun _ : I × K => ν)) := by
    rw [← hmap] at hF
    exact (integrable_map_measure hF.aestronglyMeasurable hΨ.aemeasurable).1 hF
  rw [← integral_prod _ hint, ← hmap]
  exact (integral_map hΨ.aemeasurable (hmap ▸ hF.aestronglyMeasurable)).symm

/-- **Counts and marks, for a sequence of marks.** The case `K = ℕ` of
`map_pi_prod_infinitePi_curry_general`. -/
theorem map_pi_prod_infinitePi_curry (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure T)
    [IsProbabilityMeasure ν] :
    ((Measure.pi fun _ : I => μ).prod (infinitePi fun _ : I × ℕ => ν)).map
        (fun z (i : I) => (z.1 i, fun j : ℕ => z.2 (i, j))) =
      Measure.pi fun _ : I => μ.prod (infinitePi fun _ : ℕ => ν) :=
  map_pi_prod_infinitePi_curry_general μ ν

/-- **Iterated integral over counts and marks, for a sequence of marks.** The case `K = ℕ` of
`integral_integral_infinitePi_curry_general`. -/
theorem integral_integral_infinitePi_curry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure T) [IsProbabilityMeasure ν]
    (F : (I → A × (ℕ → T)) → E)
    (hF : Integrable F (Measure.pi fun _ : I => μ.prod (infinitePi fun _ : ℕ => ν))) :
    ∫ n, ∫ τ, F (fun i => (n i, fun j : ℕ => τ (i, j))) ∂infinitePi (fun _ : I × ℕ => ν)
        ∂Measure.pi (fun _ : I => μ) =
      ∫ ω, F ω ∂Measure.pi fun _ : I => μ.prod (infinitePi fun _ : ℕ => ν) :=
  integral_integral_infinitePi_curry_general μ ν F hF

/-- **Finitely many entries of two independent i.i.d. arrays, regrouped.** Let `τ` be an i.i.d.
array with the law `ν` and `Y` one with the law `μ`. For injections `ϕ` and `β`, the pairs of
`e j (τ (ϕ j))` and `(c (Y (β (j, k))))ₖ`, for `j` in a finite set, are i.i.d. with the law
`ν' ⊗ μ^{⊗ Q}`, if every `e j` maps `ν` to `ν'` and `c` fixes `μ`-almost every point. -/
theorem map_prodMk_comp_injective_eq_pi {T' S M J κ Q : Type*} [MeasurableSpace T']
    [MeasurableSpace S] [Fintype J] [Fintype κ] [Fintype Q] {ν : Measure T} [IsProbabilityMeasure ν]
    {ν' : Measure T'} {μ : Measure S} [IsProbabilityMeasure μ]
    {e : J → T → T'} (he : ∀ j, Measurable (e j)) (hν : ∀ j, ν.map (e j) = ν') {c : S → S}
    (hc : Measurable c) (hcμ : ∀ᵐ x ∂μ, c x = x) {ϕ : J → M} (hϕ : Function.Injective ϕ)
    {β : J × Q → κ} (hβ : Function.Injective β) :
    ((infinitePi fun _ : M => ν).prod (Measure.pi fun _ : κ => μ)).map
        (fun p (j : J) => (e j (p.1 (ϕ j)), fun k => c (p.2 (β (j, k))))) =
      Measure.pi fun _ : J => ν'.prod (Measure.pi fun _ : Q => μ) := by
  have h2 := map_pi_prod_infinitePi_curry_general (I := J) (K := Q) ν μ
  simp only [infinitePi_eq_pi] at h2
  have hs₁ : Measurable fun (τ : M → T) (j : J) => τ (ϕ j) := by fun_prop
  have hs₂ : Measurable fun (Y : κ → S) (p : J × Q) => Y (β p) := by fun_prop
  have hcl : Measurable fun (ξ : Q → S) k => c (ξ k) := by fun_prop
  have hG : ∀ j, Measurable (Prod.map (e j) fun (ξ : Q → S) k => c (ξ k)) := fun j =>
    (he j).prodMap hcl
  have hGpi : Measurable fun (z : J → T × (Q → S)) j =>
      Prod.map (e j) (fun (ξ : Q → S) k => c (ξ k)) (z j) :=
    measurable_pi_iff.2 fun j => (hG j).comp (measurable_pi_apply j)
  have hzip : Measurable fun (z : (J → T) × (J × Q → S)) j => (z.1 j, fun k => z.2 (j, k)) := by
    fun_prop
  change Measure.map ((fun (z : J → T × (Q → S)) j =>
      Prod.map (e j) (fun (ξ : Q → S) k => c (ξ k)) (z j)) ∘
    (fun (z : (J → T) × (J × Q → S)) j => (z.1 j, fun k => z.2 (j, k))) ∘
      Prod.map (fun (τ : M → T) (j : J) => τ (ϕ j)) fun (Y : κ → S) (p : J × Q) => Y (β p)) _ = _
  rw [← Measure.map_map hGpi (hzip.comp (hs₁.prodMap hs₂)),
    ← Measure.map_map hzip (hs₁.prodMap hs₂), ← Measure.map_prod_map _ _ hs₁ hs₂,
    (measurePreserving_restrict_infinitePi ν hϕ).map_eq,
    pi_map_comp_of_injective (fun _ : κ => μ) hβ,
    h2, Measure.pi_map_pi fun j => (hG j).aemeasurable]
  refine congrArg Measure.pi (funext fun j => ?_)
  rw [← Measure.map_prod_map _ _ (he j) hcl, hν, map_pi_eq_self_of_ae_eq_self hc hcμ]

end MeasureTheory.Measure

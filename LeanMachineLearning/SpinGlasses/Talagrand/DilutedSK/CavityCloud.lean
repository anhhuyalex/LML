/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityRatioExchange
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSubtypeProd
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedMeasurable
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RareEventRemovedSites
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RareEvent

/-!
# The cloud of the cavity spin

Talagrand's proof of Lemmas 6.7.11 and 6.7.12 adds a spin `ε = σ_{N+1}` to a system of `N` sites
and writes the clauses through the new site as `r'` terms `θ_j(σ_{i(j,1)}, …, σ_{i(j,p-1)}, ε)`.
Here the system lives on a finite linearly ordered set `ι` whose largest site `a` is the new spin,
so that `a` is the last argument of every sorted clause through it
(`comp_orderEmbOfFin_eq_snoc_of_le`). In the per-clause model, when no clause through `a` carries
two terms, the energy of these clauses is the sum over the clauses carrying a term
(`dilutedEnergy_cloud_eq_sum_active`), listed by `Fintype.equivFin`.

Given these sites, the cavity average of an observable of `σ_b` and `ε` is the Gibbs average, in
the system of the other sites, of the cloud weight `U(y) = ∫ φ(y_b, ε) exp ∑_j θ_j(y_{j,·}, ε) dη`
(`integral_mul_exp_cavityLaw_eq_of_cloud`), which is bounded, measurable in the marks and continuous
in the spins. The rare event of (6.210)-(6.212) has probability `O(1/N)` (`measure_cloud_bad_le`).

## Main declarations

* `SpinGlasses.comp_orderEmbOfFin_eq_snoc_of_le`
* `SpinGlasses.dilutedEnergy_cloud_eq_sum_active`, `SpinGlasses.exists_cloud_sites`
* `SpinGlasses.integral_mul_exp_cavityLaw_eq_of_cloud`
* `SpinGlasses.abs_integral_mul_exp_cloud_le`, `SpinGlasses.measurable_integral_mul_exp_cloud`,
  `SpinGlasses.continuous_integral_mul_exp_cloud`
* `SpinGlasses.measurable_coupledAt_param`, `SpinGlasses.measurable_decoupledAt_param`,
  `SpinGlasses.measurable_integral_cavityLaw`
* `SpinGlasses.measure_cloud_bad_le`, `SpinGlasses.measureReal_cloud_bad_le`

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], (6.206)--(6.216).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Function
open scoped NNReal ENNReal

namespace SpinGlasses

variable {ι : Type*} [LinearOrder ι]

/-- **A sorted clause through the largest site ends with it.** If `a` is the largest site and
belongs to the clause `I` of `q + 1` sites, the configuration read on the sorted clause is the
configuration on the first `q` sites of the clause followed by the spin at `a`. -/
theorem comp_orderEmbOfFin_eq_snoc_of_le {X : Type*} {q : ℕ} {a : ι} (ha : ∀ j, j ≤ a)
    {I : Finset ι} (hI : I.card = q + 1) (haI : a ∈ I) (σ : ι → X) :
    σ ∘ I.orderEmbOfFin hI =
      Fin.snoc (α := fun _ => X) (fun l : Fin q => σ (I.orderEmbOfFin hI l.castSucc)) (σ a) := by
  have hlast : I.orderEmbOfFin hI (Fin.last q) = a := by
    have h := Finset.orderEmbOfFin_last hI (Nat.succ_pos q)
    simp only [Nat.add_sub_cancel] at h
    rw [show (Fin.last q) = ⟨q, Nat.lt_succ_self q⟩ from rfl, h]
    exact le_antisymm (ha _) (I.le_max' a haI)
  funext l
  refine Fin.lastCases ?_ (fun l => ?_) l
  · simp [hlast]
  · simp

/-- **The energy of the clauses through the largest site, off the double terms.** If no clause
through the largest site `a` carries two terms, the energy of the clauses through `a` is the sum,
over the clauses carrying a term (listed by `Fintype.equivFin`), of the first term evaluated at the
spins of the other `q` sites of the clause followed by the spin at `a`. -/
theorem dilutedEnergy_cloud_eq_sum_active [Fintype ι] {X T : Type*} {q : ℕ}
    (θ : T → (Fin (q + 1) → X) → ℝ) {a : ι} (ha : ∀ j, j ≤ a)
    (ω₀ : {J : Finset {j // j ∉ ({a} : Finset ι)} // J.card = q + 1} → ℕ × (ℕ → T))
    (ω₁ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val {a}} → ℕ × (ℕ → T))
    (h1 : ∀ I, (ω₁ I).1 ≤ 1) (σ : ι → X) :
    dilutedEnergy (q + 1) θ
        (fun I => if Disjoint I.val {a} then 0 else (glueDisorder (q + 1) {a} ω₀ ω₁ I).1)
        (fun I => (glueDisorder (q + 1) {a} ω₀ ω₁ I).2) σ =
      ∑ j : Fin (Fintype.card {I // (ω₁ I).1 ≠ 0}),
        θ ((ω₁ ((Fintype.equivFin {I // (ω₁ I).1 ≠ 0}).symm j).val).2 0)
          (Fin.snoc (α := fun _ => X) (fun l : Fin q => σ
            ((((Fintype.equivFin {I // (ω₁ I).1 ≠ 0}).symm j).val.val.val.orderEmbOfFin
              ((Fintype.equivFin {I // (ω₁ I).1 ≠ 0}).symm j).val.val.property l.castSucc)))
                  (σ a)) := by
  set g : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val {a}} → ℝ := fun I =>
    θ ((ω₁ I).2 0) (Fin.snoc (α := fun _ => X)
      (fun l : Fin q => σ (I.val.val.orderEmbOfFin I.val.property l.castSucc)) (σ a)) with hg
  rw [dilutedEnergy, ← Fintype.sum_subtype_add_sum_subtype
    (fun I : {I : Finset ι // I.card = q + 1} => ¬ Disjoint I.val {a})]
  have hzero : ∀ I : {I : {I : Finset ι // I.card = q + 1} // ¬ ¬ Disjoint I.val {a}},
      ∑ k ∈ range (if Disjoint I.val.val {a} then 0 else
        (glueDisorder (q + 1) {a} ω₀ ω₁ I.val).1),
        θ ((glueDisorder (q + 1) {a} ω₀ ω₁ I.val).2 k)
            (σ ∘ I.val.val.orderEmbOfFin I.val.property) = 0 :=
    fun I => by simp [not_not.1 I.property]
  rw [Fintype.sum_eq_zero _ hzero, add_zero]
  have hterm : ∀ I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val {a}},
      ∑ k ∈ range (if Disjoint I.val.val {a} then 0 else
        (glueDisorder (q + 1) {a} ω₀ ω₁ I.val).1),
        θ ((glueDisorder (q + 1) {a} ω₀ ω₁ I.val).2 k)
            (σ ∘ I.val.val.orderEmbOfFin I.val.property) =
      if (ω₁ I).1 ≠ 0 then g I else 0 := by
    intro I
    have hgl : glueDisorder (q + 1) {a} ω₀ ω₁ I.val = ω₁ I :=
      glueDisorder_of_not_disjoint (q + 1) {a} ω₀ ω₁ I.val I.property
    have haI : a ∈ I.val.val := by
      have := I.property
      rwa [Finset.disjoint_singleton_right, not_not] at this
    simp only [I.property, ↓reduceIte]
    rw [hgl, comp_orderEmbOfFin_eq_snoc_of_le ha I.val.property haI]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (h1 I) with h | h
    · simp [h]
    · simp [h, hg]
  rw [Fintype.sum_congr _ _ hterm, ← Fintype.sum_subtype_add_sum_subtype
    (fun I => (ω₁ I).1 ≠ 0)]
  have hz2 : ∀ I : {I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val {a}} //
      ¬ (ω₁ I).1 ≠ 0}, (if (ω₁ I.val).1 ≠ 0 then g I.val else 0) = 0 :=
    fun I => by simp only [I.property, ↓reduceIte]
  rw [Fintype.sum_eq_zero _ hz2, add_zero]
  simp only [ne_eq]
  rw [← (Fintype.equivFin {I // (ω₁ I).1 ≠ 0}).symm.sum_comp]
  refine Fintype.sum_congr _ _ fun j => ?_
  simp only [((Fintype.equivFin {I // (ω₁ I).1 ≠ 0}).symm j).property, not_false_eq_true,
    ↓reduceIte, hg]

/-- The `l`-th site of the `j`-th clause carrying a term, `l < q`, is not the largest site. -/
theorem orderEmbOfFin_castSucc_ne_of_le {q : ℕ} {a : ι} (ha : ∀ j, j ≤ a) {I : Finset ι}
    (hI : I.card = q + 1) (haI : a ∈ I) (l : Fin q) : I.orderEmbOfFin hI l.castSucc ≠ a := by
  intro h
  have hlast : I.orderEmbOfFin hI (Fin.last q) = a := by
    have h' := Finset.orderEmbOfFin_last hI (Nat.succ_pos q)
    simp only [Nat.add_sub_cancel] at h'
    rw [show (Fin.last q) = ⟨q, Nat.lt_succ_self q⟩ from rfl, h']
    exact le_antisymm (ha _) (I.le_max' a haI)
  exact (Fin.castSucc_lt_last l).ne ((I.orderEmbOfFin hI).injective (h.trans hlast.symm))

/-- **The sites of the clauses through the largest site.** If no clause through the largest site
`a` carries two terms, there are sites `β (j, l) ≠ a` (the `l`-th other site of the `j`-th clause
carrying a term) such that the energy of the clauses through `a` is
`∑_j θ_j(σ_{β(j,0)}, …, σ_{β(j,q-1)}, σ_a)` with `θ_j` the first term of the `j`-th clause. The
sites are distinct if the clauses carrying a term share no site other than `a`, and avoid a site
`b` that lies in none of them. The sites depend on the clauses through `a` only, not on the
disorder `ω₀` of the other clauses. -/
theorem exists_cloud_sites [Fintype ι] {X T : Type*} {q : ℕ} (θ : T → (Fin (q + 1) → X) → ℝ)
    {a : ι} (ha : ∀ j, j ≤ a)
    (ω₁ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val {a}} → ℕ × (ℕ → T))
    (h1 : ∀ I, (ω₁ I).1 ≤ 1) :
    ∃ β : Fin (Fintype.card {I // (ω₁ I).1 ≠ 0}) × Fin q → {j // j ∉ ({a} : Finset ι)},
      (∀ (ω₀ : {J : Finset {j // j ∉ ({a} : Finset ι)} // J.card = q + 1} → ℕ × (ℕ → T))
        (σ : ι → X), dilutedEnergy (q + 1) θ
        (fun I => if Disjoint I.val {a} then 0 else (glueDisorder (q + 1) {a} ω₀ ω₁ I).1)
        (fun I => (glueDisorder (q + 1) {a} ω₀ ω₁ I).2) σ =
        ∑ j, θ ((ω₁ ((Fintype.equivFin {I // (ω₁ I).1 ≠ 0}).symm j).val).2 0)
          (Fin.snoc (α := fun _ => X) (fun l => σ (β (j, l))) (σ a))) ∧
      ((∀ I I', I ≠ I' → (ω₁ I).1 ≠ 0 → (ω₁ I').1 ≠ 0 →
        Disjoint (I.val.val \ {a}) (I'.val.val \ {a})) → Injective β) ∧
      ∀ b, (∀ I, (ω₁ I).1 ≠ 0 → b ∉ I.val.val) → ∀ jl, (β jl).val ≠ b := by
  set e := (Fintype.equivFin {I // (ω₁ I).1 ≠ 0}).symm with he
  have haI : ∀ j, a ∈ (e j).val.val.val := fun j => by
    have := (e j).val.property
    rwa [Finset.disjoint_singleton_right, not_not] at this
  refine ⟨fun jl => ⟨(e jl.1).val.val.val.orderEmbOfFin (e jl.1).val.val.property jl.2.castSucc, by
    rw [Finset.mem_singleton]; exact orderEmbOfFin_castSucc_ne_of_le ha _ (haI jl.1) jl.2⟩,
    fun ω₀ σ => dilutedEnergy_cloud_eq_sum_active θ ha ω₀ ω₁ h1 σ, fun hdisj => ?_, ?_⟩
  · rintro ⟨j, l⟩ ⟨j', l'⟩ h
    have h' : (e j).val.val.val.orderEmbOfFin (e j).val.val.property l.castSucc =
        (e j').val.val.val.orderEmbOfFin (e j').val.val.property l'.castSucc :=
          congrArg Subtype.val h
    by_cases hjj : j = j'
    · subst hjj
      exact Prod.ext rfl (Fin.castSucc_injective q ((Finset.orderEmbOfFin _ _).injective h'))
    · exfalso
      have hne : (e j).val ≠ (e j').val := fun hc => hjj (e.injective (Subtype.ext hc))
      have hx : (e j).val.val.val.orderEmbOfFin (e j).val.val.property l.castSucc ∈
          (e j).val.val.val \ {a} :=
        Finset.mem_sdiff.2 ⟨Finset.orderEmbOfFin_mem _ _ _, by
          rw [Finset.mem_singleton]; exact orderEmbOfFin_castSucc_ne_of_le ha _ (haI j) l⟩
      have hx' : (e j).val.val.val.orderEmbOfFin (e j).val.val.property l.castSucc ∈
          (e j').val.val.val \ {a} := by
        rw [h']
        exact Finset.mem_sdiff.2 ⟨Finset.orderEmbOfFin_mem _ _ _, by
          rw [Finset.mem_singleton]; exact orderEmbOfFin_castSucc_ne_of_le ha _ (haI j') l'⟩
      exact Finset.disjoint_left.1 (hdisj _ _ hne (e j).property (e j').property) hx hx'
  · rintro b hb ⟨j, l⟩ h
    exact hb (e j).val (e j).property (h ▸ Finset.orderEmbOfFin_mem _ _ _)

/-- **The cavity integral of an observable of two spins.** Suppose the energy `E` of the clauses
through `a` is `∑_j θ_{u j}(σ_{β(j,0)}, …, σ_{β(j,q-1)}, σ_a)` (as given by `exists_cloud_sites`).
For a site `b ≠ a` and a bounded measurable `φ`, the cavity average `⟨Av φ(σ_b, ε) ℰ⟩`
(Talagrand's `⟨Av f ℰ⟩` with `ε = σ_a`) is the Gibbs average, in the system of the sites other than
`a`, of `∫ φ(σ_b, ε) exp ∑_j θ_{u j}(σ_{β(j,0)}, …, σ_{β(j,q-1)}, ε) dη(ε)`. -/
theorem integral_mul_exp_cavityLaw_eq_of_cloud [Fintype ι] {X T : Type*} [MeasurableSpace X]
    {q : ℕ} {θ : T → (Fin (q + 1) → X) → ℝ} (hθm : ∀ t, Measurable (θ t))
    (hθ0 : ∀ t x, θ t x ≤ 0) (η : Measure X) [IsProbabilityMeasure η] {a b : ι}
    (hb : b ∉ ({a} : Finset ι))
    (r₀ : {J : Finset {j // j ∉ ({a} : Finset ι)} // J.card = q + 1} → ℕ)
    (t₀ : {J : Finset {j // j ∉ ({a} : Finset ι)} // J.card = q + 1} → ℕ → T)
    {r : ℕ} (u : Fin r → T) (β : Fin r × Fin q → {j // j ∉ ({a} : Finset ι)})
    {E : (ι → X) → ℝ}
    (hE : ∀ σ, E σ = ∑ j, θ (u j) (Fin.snoc (α := fun _ => X) (fun l => σ (β (j, l))) (σ a)))
    {φ : X → X → ℝ} (hφ : Measurable (uncurry φ)) {C : ℝ} (hC : ∀ x y, |φ x y| ≤ C) :
    ∫ σ, φ (σ b) (σ a) * exp (E σ) ∂cavityLaw (q + 1) θ η {a} r₀ t₀ =
      ∫ ρ, ∫ ε, φ (ρ ⟨b, hb⟩) ε *
          exp (∑ j, θ (u j) (Fin.snoc (α := fun _ => X) (fun l => ρ (β (j, l))) ε)) ∂η
        ∂(Measure.pi fun _ : {j // j ∉ ({a} : Finset ι)} => η).tilted
          (dilutedEnergy (q + 1) θ r₀ t₀) := by
  have haA : a ∈ ({a} : Finset ι) := Finset.mem_singleton_self a
  have hsnoc : ∀ j : Fin r, Measurable fun σ : ι → X =>
      (Fin.snoc (α := fun _ => X) (fun l => σ (β (j, l))) (σ a) : Fin (q + 1) → X) :=
    fun j => by
      have h : Measurable fun σ : ι → X => ((fun l => σ (β (j, l)).val, σ a) : (Fin q → X) × X) :=
        (measurable_pi_iff.2 fun l => measurable_pi_apply (β (j, l)).val).prodMk
          (measurable_pi_apply a)
      exact (measurable_fin_snoc_pair (α := fun _ => _)).comp h
  have hEm : Measurable E := by
    rw [show E = fun σ => ∑ j, θ (u j) (Fin.snoc (α := fun _ => X)
      (fun l => σ (β (j, l))) (σ a)) from funext hE]
    exact Finset.measurable_sum _ fun j _ => (hθm _).comp (hsnoc j)
  have hF : Measurable fun σ : ι → X => φ (σ b) (σ a) * exp (E σ) :=
    (show Measurable fun σ : ι → X => φ (σ b) (σ a) from
      hφ.comp (f := fun σ : ι → X => (σ b, σ a))
        ((measurable_pi_apply b).prodMk (measurable_pi_apply a))).mul
      (show Measurable fun σ => exp (E σ) from measurable_exp.comp hEm)
  have := isProbabilityMeasure_cavityLaw hθm hθ0 η {a} r₀ t₀
  have hint : Integrable (fun σ : ι → X => φ (σ b) (σ a) * exp (E σ))
      (cavityLaw (q + 1) θ η {a} r₀ t₀) := by
    refine Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ fun σ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    have h0 : E σ ≤ 0 := by
      rw [hE]; exact Finset.sum_nonpos fun j _ => hθ0 _ _
    calc |φ (σ b) (σ a)| * exp (E σ) ≤ C * 1 :=
          mul_le_mul (hC _ _) (exp_le_one_iff.2 h0) (exp_pos _).le
            ((abs_nonneg _).trans (hC (σ b) (σ a)))
      _ = C := mul_one C
  rw [integral_cavityLaw η {a} _ _ hint]
  refine integral_congr_ae (ae_of_all _ fun ρ => ?_)
  have hgx : ∀ (τ : {j // ¬ j ∉ ({a} : Finset ι)} → X) (x : {j // j ∉ ({a} : Finset ι)}),
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ ({a} : Finset ι))).symm
        (ρ, τ) x.val = ρ x := fun τ x =>
    piEquivPiSubtypeProd_symm_comp_val (α := fun _ : ι => X) (· ∉ ({a} : Finset ι)) ρ τ x
  have hga : ∀ τ : {j // ¬ j ∉ ({a} : Finset ι)} → X,
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ ({a} : Finset ι))).symm
        (ρ, τ) a = τ ⟨a, not_not.2 haA⟩ := fun τ =>
    piEquivPiSubtypeProd_symm_apply_of_mem {a} ρ τ haA
  simp only [hE, hga, hgx]
  have hgb := fun τ => hgx τ ⟨b, hb⟩
  simp only at hgb
  simp only [hgb]
  refine integral_comp_eval (μ := fun _ : {j // ¬ j ∉ ({a} : Finset ι)} => η)
    (i := ⟨a, not_not.2 haA⟩) (f := fun ε => φ (ρ ⟨b, hb⟩) ε *
      exp (∑ j, θ (u j) (Fin.snoc (α := fun _ => X) (fun l => ρ (β (j, l))) ε))) ?_
  refine Measurable.aestronglyMeasurable ?_
  refine (show Measurable fun ε => φ (ρ ⟨b, hb⟩) ε from
    hφ.comp (f := fun ε : X => (ρ ⟨b, hb⟩, ε)) (measurable_const.prodMk measurable_id)).mul
      (measurable_exp.comp ?_)
  refine Finset.measurable_sum _ fun j _ => (hθm _).comp ?_
  have h : Measurable fun ε : X => ((fun l => ρ (β (j, l)), ε) : (Fin q → X) × X) :=
    measurable_const.prodMk measurable_id
  exact (measurable_fin_snoc_pair (α := fun _ => _)).comp h

section Weight

variable {X T : Type*} [MeasurableSpace X] [MeasurableSpace T] {q r : ℕ}
  {θ : T → (Fin (q + 1) → X) → ℝ} (η : Measure X)

omit [MeasurableSpace T] in
/-- **The cloud weight is bounded.** For non positive terms and `|φ| ≤ C`, the average
`U(y) = ∫ φ(y_∅, ε) exp ∑_j θ_{u j}(y_{(j, ·)}, ε) dη(ε)` is bounded by `C`. -/
theorem abs_integral_mul_exp_cloud_le [IsProbabilityMeasure η] (hθ0 : ∀ t x, θ t x ≤ 0)
    {φ : X → X → ℝ} {C : ℝ} (hC : ∀ x y, |φ x y| ≤ C) (u : Fin r → T)
    (y : Option (Fin r × Fin q) → X) :
    |∫ ε, φ (y none) ε * exp (∑ j, θ (u j)
      (Fin.snoc (α := fun _ => X) (fun l => y (some (j, l))) ε)) ∂η| ≤ C := by
  refine abs_integral_le_of_forall_abs_le η fun ε => ?_
  rw [abs_mul, abs_of_pos (exp_pos _)]
  exact (mul_le_mul (hC _ _) (exp_le_one_iff.2 (Finset.sum_nonpos fun j _ => hθ0 _ _))
    (exp_pos _).le ((abs_nonneg _).trans (hC (y none) ε))).trans_eq (mul_one C)

/-- **The cloud weight is jointly measurable** in the marks `u` and the spins `y`. -/
theorem measurable_integral_mul_exp_cloud [SFinite η] (hθm : Measurable (uncurry θ))
    {φ : X → X → ℝ} (hφ : Measurable (uncurry φ)) :
    Measurable fun p : (Fin r → T) × (Option (Fin r × Fin q) → X) =>
      ∫ ε, φ (p.2 none) ε * exp (∑ j, θ (p.1 j)
        (Fin.snoc (α := fun _ => X) (fun l => p.2 (some (j, l))) ε)) ∂η := by
  have hint : Measurable fun z : ((Fin r → T) × (Option (Fin r × Fin q) → X)) × X =>
      φ (z.1.2 none) z.2 * exp (∑ j, θ (z.1.1 j)
        (Fin.snoc (α := fun _ => X) (fun l => z.1.2 (some (j, l))) z.2)) := by
    refine (show Measurable fun z : ((Fin r → T) × (Option (Fin r × Fin q) → X)) × X =>
      φ (z.1.2 none) z.2 from hφ.comp (f := fun z : ((Fin r → T) ×
        (Option (Fin r × Fin q) → X)) × X => (z.1.2 none, z.2))
        (((measurable_pi_apply none).comp (measurable_snd.comp measurable_fst)).prodMk
          measurable_snd)).mul (measurable_exp.comp (Finset.measurable_sum _ fun j _ => ?_))
    have hs : Measurable fun z : ((Fin r → T) × (Option (Fin r × Fin q) → X)) × X =>
        ((fun l => z.1.2 (some (j, l)), z.2) : (Fin q → X) × X) :=
      (measurable_pi_iff.2 fun l => (measurable_pi_apply (some (j, l))).comp
        (measurable_snd.comp measurable_fst)).prodMk measurable_snd
    exact hθm.comp (f := fun z : ((Fin r → T) × (Option (Fin r × Fin q) → X)) × X =>
      (z.1.1 j, (Fin.snoc (α := fun _ => X) (fun l => z.1.2 (some (j, l))) z.2 :
        Fin (q + 1) → X))) (((measurable_pi_apply j).comp (measurable_fst.comp measurable_fst)
          ).prodMk ((measurable_fin_snoc_pair (α := fun _ => _)).comp hs))
  exact (hint.stronglyMeasurable.integral_prod_right' (ν := η)).measurable

omit [MeasurableSpace T] in
/-- **The cloud weight is continuous in the spins** when `φ` and the terms are continuous. -/
theorem continuous_integral_mul_exp_cloud [TopologicalSpace X] [OpensMeasurableSpace X]
    [IsProbabilityMeasure η] (hθc : ∀ t, Continuous (θ t)) (hθ0 : ∀ t x, θ t x ≤ 0)
    {φ : X → X → ℝ} (hφ : Continuous (uncurry φ)) {C : ℝ} (hC : ∀ x y, |φ x y| ≤ C)
    (u : Fin r → T) [SecondCountableTopology X] :
    Continuous fun y : Option (Fin r × Fin q) → X =>
      ∫ ε, φ (y none) ε * exp (∑ j, θ (u j)
        (Fin.snoc (α := fun _ => X) (fun l => y (some (j, l))) ε)) ∂η := by
  have hcont : ∀ ε : X, Continuous fun y : Option (Fin r × Fin q) → X =>
      φ (y none) ε * exp (∑ j, θ (u j)
        (Fin.snoc (α := fun _ => X) (fun l => y (some (j, l))) ε)) := fun ε => by
    refine (hφ.comp (f := fun y : Option (Fin r × Fin q) → X => (y none, ε))
      ((continuous_apply none).prodMk continuous_const)).mul
      (continuous_exp.comp (continuous_finsetSum _ fun j _ => (hθc _).comp ?_))
    refine continuous_pi fun k => Fin.lastCases ?_ (fun l => ?_) k
    · simp only [Fin.snoc_last]; exact continuous_const
    · simp only [Fin.snoc_castSucc]; exact continuous_apply _
  refine continuous_of_dominated (bound := fun _ => C) (fun y => ?_) (fun y => ae_of_all _
    fun ε => ?_) (integrable_const C) (ae_of_all _ hcont)
  · refine Measurable.aestronglyMeasurable ?_
    refine (hφ.measurable.comp (f := fun ε : X => (y none, ε))
      (measurable_const.prodMk measurable_id)).mul (measurable_exp.comp
        (Finset.measurable_sum _ fun j _ => (hθc _).measurable.comp ?_))
    exact (measurable_fin_snoc_pair (α := fun _ => _)).comp (f := fun ε : X =>
      ((fun l => y (some (j, l)), ε) : (Fin q → X) × X)) (measurable_const.prodMk measurable_id)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    calc |φ (y none) ε| * exp _ ≤ C * 1 :=
          mul_le_mul (hC _ _) (exp_le_one_iff.2 (Finset.sum_nonpos fun j _ => hθ0 _ _))
            (exp_pos _).le ((abs_nonneg _).trans (hC (y none) ε))
      _ = C := mul_one C

end Weight

section ParameterMeasurability

variable {ι T Λ J S : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace T] [MeasurableSpace Λ]
  {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ}

/-- **The quenched quantity of (6.193) is measurable in a parameter of the observables.** -/
theorem measurable_coupledAt_param (hθm : Measurable (uncurry θ)) (w : ℝ≥0)
    (P : Measure ({I : Finset ι // I.card = p} → ℕ × (ℕ → T))) [SFinite P]
    {U : Λ → J → (S → ℝ) → ℝ} (hU : ∀ j, Measurable fun z : Λ × (S → ℝ) => U z.1 j z.2)
    {V : (J → ℝ) → ℝ} (hV : Measurable V) (i : S → ι) :
    Measurable fun l => coupledAt p θ w P (U l) V i := by
  set Ω := {I : Finset ι // I.card = p} → ℕ × (ℕ → T)
  have hg : ∀ j, StronglyMeasurable fun z : Λ × Ω =>
      ∫ τ : ι → ℝ, U z.1 j (fun s => τ (i s)) ∂dilutedGibbs p θ w z.2 := fun j =>
    stronglyMeasurable_integral_tilted_dep (μ := Measure.pi fun _ : ι => gaussianReal 0 w)
      (e := fun z : Λ × Ω => dilutedEnergy p θ (fun I => (z.2 I).1) (fun I => (z.2 I).2))
      (Y := fun (z : Λ × Ω) (τ : ι → ℝ) => U z.1 j (fun s => τ (i s)))
      ((measurable_dilutedEnergy_prod_disorder hθm).comp
        (f := fun q : (Λ × Ω) × (ι → ℝ) => (q.1.2, q.2))
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      ((hU j).comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_pi_iff.2 fun s => (measurable_pi_apply (i s)).comp measurable_snd))
        ).stronglyMeasurable
  have hF : StronglyMeasurable fun z : Λ × Ω =>
      V (fun j => ∫ τ : ι → ℝ, U z.1 j (fun s => τ (i s)) ∂dilutedGibbs p θ w z.2) :=
    (hV.comp (measurable_pi_iff.2 fun j => (hg j).measurable)).stronglyMeasurable
  exact (hF.integral_prod_right' (ν := P)).measurable

/-- **The decoupled quantity of (6.193) is measurable in a parameter of the observables.** -/
theorem measurable_decoupledAt_param [Fintype S] (hθm : Measurable (uncurry θ))
    (hθ0 : ∀ t s, θ t s ≤ 0) (w : ℝ≥0)
    (P : Measure ({I : Finset ι // I.card = p} → ℕ × (ℕ → T))) [IsProbabilityMeasure P]
    {U : Λ → J → (S → ℝ) → ℝ} (hU : ∀ j, Measurable fun z : Λ × (S → ℝ) => U z.1 j z.2)
    {V : (J → ℝ) → ℝ} (hV : Measurable V) (i : S → ι) :
    Measurable fun l => decoupledAt p θ w P (U l) V i := by
  set Ω := {I : Finset ι // I.card = p} → ℕ × (ℕ → T)
  have : ∀ (s : S) (z : Λ × (S → Ω)), IsProbabilityMeasure (dilutedGibbs p θ w (z.2 s)) :=
    fun s z => isProbabilityMeasure_dilutedGibbs hθm hθ0 _
  have hGm : Measurable fun ω : Ω => dilutedGibbs p θ w ω :=
    Measure.measurable_tilted _ (measurable_dilutedEnergy_prod_disorder hθm)
  let κ : ProbabilityTheory.Kernel (Λ × (S → Ω)) (S → ι → ℝ) :=
    ⟨fun z => Measure.pi fun s => dilutedGibbs p θ w (z.2 s),
      Measure.measurable_pi_family (ν := fun (s : S) (z : Λ × (S → Ω)) =>
        dilutedGibbs p θ w (z.2 s)) fun s => hGm.comp ((measurable_pi_apply s).comp measurable_snd)⟩
  have : ProbabilityTheory.IsFiniteKernel κ :=
    ⟨1, ENNReal.one_lt_top, fun z => prob_le_one (μ := Measure.pi fun s =>
      dilutedGibbs p θ w (z.2 s))⟩
  have hg : ∀ j, StronglyMeasurable fun z : Λ × (S → Ω) =>
      ∫ τ : S → ι → ℝ, U z.1 j (fun s => τ s (i s)) ∂κ z := fun j => by
    have hm : Measurable fun x : (Λ × (S → Ω)) × (S → ι → ℝ) =>
        U x.1.1 j (fun s => x.2 s (i s)) :=
      (hU j).comp (f := fun x : (Λ × (S → Ω)) × (S → ι → ℝ) => (x.1.1, fun s => x.2 s (i s)))
        ((measurable_fst.comp measurable_fst).prodMk
          (measurable_pi_iff.2 fun s => (measurable_pi_apply (i s)).comp
            ((measurable_pi_apply s).comp measurable_snd)))
    exact hm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)
  have hF : StronglyMeasurable fun z : Λ × (S → Ω) =>
      V (fun j => ∫ τ : S → ι → ℝ, U z.1 j (fun s => τ s (i s)) ∂κ z) :=
    (hV.comp (measurable_pi_iff.2 fun j => (hg j).measurable)).stronglyMeasurable
  exact (hF.integral_prod_right' (ν := Measure.pi fun _ : S => P)).measurable

end ParameterMeasurability

section RareEvent

variable [Fintype ι] {T : Type*} [MeasurableSpace T]

/-- **The rare event of the one-site cavity, (6.210)-(6.212).** For the clauses through the new
site `a` with i.i.d. counts `Po(lam)`, the probability that some clause carries two terms, or two
clauses carrying terms share a site other than `a`, or the site `b ≠ a` lies in a clause carrying a
term (Talagrand's `Ω₁ ∪ Ω₂`), times `N - 1`, is at most `2 q γ + γ² + q² γ²`,
`γ = lam binom(N - 1, q)`, for `2 ≤ q + 1 < N`. -/
theorem measure_cloud_bad_le (ν : Measure T) [IsProbabilityMeasure ν] (q : ℕ) (lam : ℝ≥0)
    (a b : ι) (hab : b ≠ a) (hq : 1 ≤ q) (hqN : q + 1 < Fintype.card ι) :
    ((Fintype.card ι - 1 : ℕ) : ℝ≥0∞) *
      (Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val {a}} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))
        {ω₁ | ¬ ((∀ I, (ω₁ I).1 ≤ 1) ∧ (∀ I I', I ≠ I' → (ω₁ I).1 ≠ 0 → (ω₁ I').1 ≠ 0 →
          Disjoint (I.val.val \ {a}) (I'.val.val \ {a})) ∧ ∀ I, (ω₁ I).1 ≠ 0 → b ∉ I.val.val)} ≤
      (2 * q : ℕ) * (lam * (Fintype.card ι - 1).choose q) +
        (lam * (Fintype.card ι - 1).choose q) ^ 2 +
        (q ^ 2 : ℕ) * (lam * (Fintype.card ι - 1).choose q) ^ 2 := by
  set P₁ := Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val {a}} =>
    (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν) with hP₁
  obtain ⟨d⟩ : Nonempty (ℕ × (ℕ → T)) := by
    by_contra h
    have : IsEmpty (ℕ × (ℕ → T)) := not_nonempty_iff.1 h
    have h1 := measure_univ (μ := (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))
    simp [Set.univ_eq_empty_iff.2 this] at h1
  have hsub : {ω₁ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val {a}} →
      ℕ × (ℕ → T) | ¬ ((∀ I, (ω₁ I).1 ≤ 1) ∧ (∀ I I', I ≠ I' → (ω₁ I).1 ≠ 0 → (ω₁ I').1 ≠ 0 →
        Disjoint (I.val.val \ {a}) (I'.val.val \ {a})) ∧ ∀ I, (ω₁ I).1 ≠ 0 → b ∉ I.val.val)} ⊆
      (glueDisorder (q + 1) {a} (fun _ => d)) ⁻¹' removedSitesBad (q + 1) {a} ∪
        {ω | ∃ C, (ω C).1 ≠ 0 ∧ ¬ Disjoint (C.val.val.erase a) {b}} := by
    intro ω₁ hω
    simp only [Set.mem_ofPred_eq, not_and_or, not_forall, not_le] at hω
    rcases hω with ⟨I, hI⟩ | ⟨I, I', hII, h1, h2, h3⟩ | ⟨I, hI, hb⟩
    · refine Or.inl (Or.inr (Or.inl ⟨I.val, ?_, I.property⟩))
      rw [glueDisorder_of_not_disjoint (q + 1) {a} _ ω₁ I.val I.property]
      exact hI
    · refine Or.inl (Or.inr (Or.inr ⟨I.val, I'.val, fun h => hII (Subtype.ext h), ?_, ?_,
        I.property, I'.property,
        h3⟩))
      · rw [glueDisorder_of_not_disjoint (q + 1) {a} _ ω₁ I.val I.property]; exact h1
      · rw [glueDisorder_of_not_disjoint (q + 1) {a} _ ω₁ I'.val I'.property]; exact h2
    · refine Or.inr ⟨I, hI, ?_⟩
      rw [Finset.disjoint_singleton_right, not_not]
      exact Finset.mem_erase.2 ⟨hab, not_not.1 hb⟩
  have hbad := measure_removedSites_bad_le ν (q + 1) ({a} : Finset ι) lam (by omega) hqN
  rw [card_singleton] at hbad
  have hglue := measure_glueDisorder_const_mem_removedSitesBad (T := T) (q + 1) ({a} : Finset ι)
    ((poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) d
  have hΩ₁ := measure_exists_clause_ne_zero_not_disjoint_le (q + 1) ν lam a {b}
  have hcard : (({b} : Finset ι).erase a).card = 1 := by
    rw [Finset.erase_eq_of_notMem (by simpa using hab.symm), card_singleton]
  rw [hcard] at hΩ₁
  calc ((Fintype.card ι - 1 : ℕ) : ℝ≥0∞) * P₁ _
      ≤ ((Fintype.card ι - 1 : ℕ) : ℝ≥0∞) *
          (P₁ ((glueDisorder (q + 1) {a} (fun _ => d)) ⁻¹' removedSitesBad (q + 1) {a}) +
            P₁ {ω | ∃ C, (ω C).1 ≠ 0 ∧ ¬ Disjoint (C.val.val.erase a) {b}}) := by
        gcongr
        exact (measure_mono hsub).trans (measure_union_le _ _)
    _ = ((Fintype.card ι - 1 : ℕ) : ℝ≥0∞) *
          dilutedDisorder ι (q + 1) ν lam (removedSitesBad (q + 1) {a}) +
        ((Fintype.card ι - 1 : ℕ) : ℝ≥0∞) *
          P₁ {ω | ∃ C, (ω C).1 ≠ 0 ∧ ¬ Disjoint (C.val.val.erase a) {b}} := by
        rw [mul_add, hP₁, hglue, dilutedDisorder_def]
    _ ≤ ((1 ^ 2 * (q + 1 - 1) : ℕ) * (lam * (Fintype.card ι - 1).choose (q + 1 - 1)) +
          ((1 : ℕ) : ℝ≥0∞) * (lam * (Fintype.card ι - 1).choose (q + 1 - 1)) ^ 2 +
          (1 ^ 2 * (q + 1 - 1) ^ 2 : ℕ) * (lam * (Fintype.card ι - 1).choose (q + 1 - 1)) ^ 2) +
        lam * (1 * ((q + 1 - 1) * (Fintype.card ι - 1).choose (q + 1 - 1)) : ℕ) :=
        add_le_add hbad hΩ₁
    _ = _ := by
        simp only [Nat.add_sub_cancel, one_pow, one_mul]
        push_cast
        ring

/-- **The rare event of the cloud, in real numbers**: its probability is at most
`(2 q γ₀ + γ₀² + q² γ₀²) / (N - 1)` for any upper bound `γ₀` of the mean number of terms through
the site `a`. -/
theorem measureReal_cloud_bad_le (ν : Measure T) [IsProbabilityMeasure ν] (q : ℕ) (lam : ℝ≥0)
    (a b : ι) (hab : b ≠ a) (hq : 1 ≤ q) (hqN : q + 1 < Fintype.card ι) {γ₀ : ℝ≥0}
    (hγ : lam * ((Fintype.card ι - 1).choose q : ℝ≥0) ≤ γ₀) :
    (Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val {a}} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).real
        {ω₁ | ¬ ((∀ I, (ω₁ I).1 ≤ 1) ∧ (∀ I I', I ≠ I' → (ω₁ I).1 ≠ 0 → (ω₁ I').1 ≠ 0 →
          Disjoint (I.val.val \ {a}) (I'.val.val \ {a})) ∧ ∀ I, (ω₁ I).1 ≠ 0 → b ∉ I.val.val)} ≤
      ((2 * q : ℕ) * γ₀ + γ₀ ^ 2 + (q ^ 2 : ℕ) * γ₀ ^ 2 : ℝ≥0) / (Fintype.card ι - 1 : ℕ) := by
  have hγ' : (lam : ℝ≥0∞) * ((Fintype.card ι - 1).choose q : ℝ≥0∞) ≤ γ₀ := by exact_mod_cast hγ
  have h := (measure_cloud_bad_le ν q lam a b hab hq hqN).trans (show _ ≤
    (((2 * q : ℕ) * γ₀ + γ₀ ^ 2 + (q ^ 2 : ℕ) * γ₀ ^ 2 : ℝ≥0) : ℝ≥0∞) by push_cast; gcongr)
  have h' := ENNReal.toReal_mono ENNReal.coe_ne_top h
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal] at h'
  rwa [Measure.real, le_div_iff₀ (Nat.cast_pos.2 (by omega)), mul_comm]

end RareEvent

section CavityMeasurability

variable [Fintype ι] {X T Λ : Type*} [MeasurableSpace X] [MeasurableSpace T] [MeasurableSpace Λ]
  {p : ℕ} {θ : T → (Fin p → X) → ℝ}

/-- **Cavity integrals are measurable in a parameter.** If the disorder `ω z` of the smaller system
and a bounded observable `F z` depend measurably on `z`, so does `∫ F z dQ(ω z)` for the cavity
law `Q`. -/
theorem measurable_integral_cavityLaw (hθm : Measurable (uncurry θ)) (hθ0 : ∀ t x, θ t x ≤ 0)
    (η : Measure X) [IsProbabilityMeasure η] (A : Finset ι)
    {ω : Λ → {J : Finset {j // j ∉ A} // J.card = p} → ℕ × (ℕ → T)} (hω : Measurable ω)
    {F : Λ → (ι → X) → ℝ} (hF : Measurable (uncurry F)) {C : ℝ} (hC : ∀ z σ, |F z σ| ≤ C) :
    Measurable fun z =>
      ∫ σ, F z σ ∂cavityLaw p θ η A (fun J => (ω z J).1) (fun J => (ω z J).2) := by
  have hθmeas : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  set e := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) (· ∉ A)).symm with he
  have h : (fun z => ∫ σ, F z σ ∂cavityLaw p θ η A (fun J => (ω z J).1) (fun J => (ω z J).2)) =
      fun z => ∫ ρ, ∫ τ, F z (e (ρ, τ)) ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η)
        ∂(Measure.pi fun _ : {j // j ∉ A} => η).tilted
          (dilutedEnergy p θ (fun J => (ω z J).1) (fun J => (ω z J).2)) := funext fun z => by
    have := isProbabilityMeasure_cavityLaw hθmeas hθ0 η A (fun J => (ω z J).1)
      (fun J => (ω z J).2)
    exact integral_cavityLaw η A _ _ (Integrable.of_bound
      (show Measurable (F z) from hF.comp (f := fun σ => (z, σ))
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
      (ae_of_all _ fun σ => (Real.norm_eq_abs _).le.trans (hC z σ)))
  rw [h]
  have hm : Measurable fun y : (Λ × ({j // j ∉ A} → X)) × ({j // ¬ j ∉ A} → X) =>
      F y.1.1 (e (y.1.2, y.2)) :=
    hF.comp (f := fun y : (Λ × ({j // j ∉ A} → X)) × ({j // ¬ j ∉ A} → X) =>
      (y.1.1, e (y.1.2, y.2))) ((measurable_fst.comp measurable_fst).prodMk
        (e.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  exact (stronglyMeasurable_integral_tilted_dep (μ := Measure.pi fun _ : {j // j ∉ A} => η)
    (e := fun z ρ => dilutedEnergy p θ (fun J => (ω z J).1) (fun J => (ω z J).2) ρ)
    (Y := fun z ρ => ∫ τ, F z (e (ρ, τ)) ∂(Measure.pi fun _ : {j // ¬ j ∉ A} => η))
    (measurable_dilutedEnergy_comp p hθm (hω.comp measurable_fst) measurable_snd)
    (hm.stronglyMeasurable.integral_prod_right' (ν := Measure.pi fun _ => η))).measurable

end CavityMeasurability

end SpinGlasses

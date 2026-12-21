/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiAeMem
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesFieldLaw
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.FieldOperatorPrefixLaw
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostFibres
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.PartitionSums

/-!
# The magnetizations of the removed sites against the product of the operators

Proposition 6.4.6: the law of the magnetizations `w` of the removed sites, with independent means
`X_i ~ μ` of the other sites, is within `2 k P(Ω)` of `T_{γ'}μ ⊗ ⋯ ⊗ T_{γ'}μ`, `γ'` the rate
of the clauses meeting `A` in exactly one given site. Both are mixtures over the counts `n` of the
clauses meeting `A`: given `n` off `Ω` they coincide
(`map_removedSitesField_fibre_eq`) and the counts `(∑_{I ∩ A = {ℓ}} n_I)_ℓ` are independent
`Po(γ')`.
-/

@[expose] public section

open TauCeti

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

variable {ι T : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace T]

/-- `w` is a measurable function of the counts, the marks and the means. -/
theorem measurable_removedSitesField_counts (q : ℕ) {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) (A : Finset ι) (d : ℕ × (ℕ → T)) :
    Measurable fun p : ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} →
      ℕ) × (({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} × ℕ → T) ×
        ({j // j ∉ A} → ℝ)) => fun ℓ : {j // ¬ j ∉ A} => removedSitesField (q + 1) θ A d
          (fun I => (p.1 I, fun a => p.2.1 (I, a))) p.2.2 ℓ := by
  refine measurable_pi_iff.2 fun ℓ => ?_
  refine measurable_removedSitesField (q + 1) hθm A d
    (ω₁ := fun p : ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} → ℕ) ×
      (({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} × ℕ → T) ×
        ({j // j ∉ A} → ℝ)) => fun I => (p.1 I, fun a => p.2.1 (I, a)))
    (fun I => ((measurable_pi_apply I).comp measurable_fst).prodMk
      (measurable_pi_iff.2 fun a => (measurable_pi_apply (I, a)).comp
        (measurable_fst.comp measurable_snd)))
    (X := fun p => p.2.2) (fun i => (measurable_pi_apply i).comp
      (measurable_snd.comp measurable_snd)) ℓ

/-- **The law of `w` as a mixture over the counts.** With the clause data of the clauses meeting
`A` written as counts `n` and a mark array `τ` indexed by the clause and the term, the law of
`w(z, Y)` under `(⊗_I Po(lam) ⊗ ν^ℕ) ⊗ ρY` is the image of `Po(lam)^⊗ ⊗ (ν^{⊗} ⊗ ρY)`. -/
theorem map_pi_clauses_prod_eq_map_counts (q : ℕ) {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) (A : Finset ι) (d : ℕ × (ℕ → T)) (lam : ℝ≥0)
    (ν : Measure T) [IsProbabilityMeasure ν] (ρY : Measure ({j // j ∉ A} → ℝ))
    [IsProbabilityMeasure ρY] :
    (((Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod ρY).map
        fun z ℓ => removedSitesField (q + 1) θ A d z.1 z.2 ℓ) =
      ((Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} =>
        poissonMeasure lam).prod ((Measure.infinitePi fun _ :
          {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} × ℕ => ν).prod ρY)).map
        fun p (ℓ : {j // ¬ j ∉ A}) => removedSitesField (q + 1) θ A d
          (fun I => (p.1 I, fun a => p.2.1 (I, a))) p.2.2 ℓ :=
  Measure.map_pi_prod_infinitePi_prod_eq (poissonMeasure lam) ν ρY
    (measurable_pi_iff.2 fun ℓ => measurable_removedSitesField (q + 1) hθm A d
      (ω₁ := fun z : ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} → ℕ × (ℕ → T)) ×
        ({j // j ∉ A} → ℝ) => z.1)
      (fun I => (measurable_pi_apply I).comp measurable_fst)
      (X := fun z => z.2) (fun i => (measurable_pi_apply i).comp measurable_snd) ℓ)

/-- **The rare event `Ω` only depends on the counts.** Its probability under the i.i.d. clauses
is the `Po(lam)^⊗`-probability that the counts of the clauses meeting `A`, glued with the counts
`d.1` of the others, are in `Ω`. -/
theorem measure_removedSitesBad_eq_counts (q : ℕ) (A : Finset ι) (d : ℕ × (ℕ → T)) (lam : ℝ≥0)
    (ν : Measure T) [IsProbabilityMeasure ν] :
    (dilutedDisorder ι (q + 1) ν lam)
        (removedSitesBad (q + 1) A) =
      (Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} =>
        poissonMeasure lam) {n | glueDisorder (q + 1) A (fun _ => d) (fun I => (n I, d.2)) ∈
          removedSitesBad (q + 1) A} := by
  have hfst : MeasurePreserving (fun (ω : {I : {I : Finset ι // I.card = q + 1} //
      ¬ Disjoint I.val A} → ℕ × (ℕ → T)) I => (ω I).1)
      (Measure.pi fun _ => (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))
      (Measure.pi fun _ => poissonMeasure lam) :=
    measurePreserving_pi _ _ fun _ => measurePreserving_fst
  rw [dilutedDisorder_def, ← measure_glueDisorder_const_mem_removedSitesBad (q + 1) A _ d,
    ← hfst.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  exact mem_removedSitesBad_iff_of_fst_eq (q + 1) A
    (fst_glueDisorder_congr (q + 1) A d fun I => rfl)

/-- **The counts of the removed sites.** If every removed site `ℓ` is read by clauses of total rate
`∑_{I ∩ A = {ℓ}} lam = γ'`, independent variables `H (N_ℓ, y_ℓ)` with `N_ℓ ~ Po(γ')` are the
variables `H (∑_{I ∩ A = {ℓ}} n_I, y_ℓ)`, with independent counts `n_I ~ Po(lam)` of the clauses
meeting `A`. The groups `I ∩ A = {ℓ}` are disjoint. -/
theorem pi_map_poissonMeasure_prod_eq_map_removedSites {E Z : Type*} [MeasurableSpace E]
    [MeasurableSpace Z] (q : ℕ) (A : Finset ι) (lam γ' : ℝ≥0)
    (hγ' : ∀ ℓ : {j // ¬ j ∉ A}, ∑ _I ∈ univ.filter fun I : {I : {I : Finset ι //
      I.card = q + 1} // ¬ Disjoint I.val A} => I.val.val ∩ A = {ℓ.val}, lam = γ')
    (Q : Measure E) [IsProbabilityMeasure Q] {H : ℕ × E → Z} (hH : Measurable H) :
    Measure.pi (fun _ : {j // ¬ j ∉ A} => ((poissonMeasure γ').prod Q).map H) =
      ((Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} =>
        poissonMeasure lam).prod (Measure.pi fun _ : {j // ¬ j ∉ A} => Q)).map
        fun p ℓ => H (∑ I ∈ univ.filter fun I : {I : {I : Finset ι // I.card = q + 1} //
          ¬ Disjoint I.val A} => I.val.val ∩ A = {ℓ.val}, p.1 I, p.2 ℓ) := by
  have hGd : Pairwise (Function.onFun Disjoint fun ℓ : {j // ¬ j ∉ A} => univ.filter
      fun I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} =>
          I.val.val ∩ A = {ℓ.val}) :=
    fun ℓ ℓ' hne => Finset.disjoint_left.2 fun I hI hI' => hne (Subtype.ext
      (Finset.singleton_injective
        ((Finset.mem_filter.1 hI).2.symm.trans (Finset.mem_filter.1 hI').2)))
  have h := pi_map_poissonMeasure_prod_eq_map_sum_groups (fun _ => lam) _ hGd (fun _ => Q)
    (H := fun _ => H) fun _ => hH
  simpa only [hγ'] using h

/-- **The product of the operators as a mixture over the counts.** If every removed site `ℓ` is read
by clauses of total rate `∑_{I ∩ A = {ℓ}} lam = γ'`, the product `T_{γ'}μ ⊗ ⋯ ⊗ T_{γ'}μ` is the
image, under the independent counts `n_I ~ Po(lam)` of the clauses meeting `A`, of the fields with
`∑_{I ∩ A = {ℓ}} n_I` terms and independent arrays (the counts of the groups are independent and
Poisson, and the groups `I ∩ A = {ℓ}` are disjoint). -/
theorem pi_dilutedFieldOperator_eq_map_counts (q : ℕ) {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) (A : Finset ι) (lam γ' : ℝ≥0)
    (hγ' : ∀ ℓ : {j // ¬ j ∉ A}, ∑ _I ∈ univ.filter fun I : {I : {I : Finset ι //
      I.card = q + 1} // ¬ Disjoint I.val A} => I.val.val ∩ A = {ℓ.val}, lam = γ')
    (ν : Measure T) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measure.pi (fun _ : {j // ¬ j ∉ A} => dilutedFieldOperator θ ν γ' μ) =
      ((Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} =>
        poissonMeasure lam).prod (Measure.pi fun _ : {j // ¬ j ∉ A} =>
          (Measure.infinitePi fun _ : ℕ => ν).prod (Measure.infinitePi fun _ : ℕ × ℕ => μ))).map
        fun p (ℓ : {j // ¬ j ∉ A}) => dilutedCavityField θ
          (∑ I ∈ univ.filter fun I : {I : {I : Finset ι // I.card = q + 1} //
            ¬ Disjoint I.val A} => I.val.val ∩ A = {ℓ.val}, p.1 I) (p.2 ℓ).1 (p.2 ℓ).2 :=
  pi_map_poissonMeasure_prod_eq_map_removedSites q A lam γ' hγ' _
    (measurable_dilutedCavityField_comp hθm (g := id) measurable_id)

/-- **The fibre law of `w` given good counts is the fibre law of the product of the operators.**
For counts `n` with `glue n ∉ Ω`, the law of `w(n, τ, Y)` (marks `τ ~ ν^{⊗}`, means `Y ~ μ^{⊗}`) is
the law of the independent fields `dilutedCavityField θ r_ℓ t_ℓ X_ℓ`, `r_ℓ = ∑_{I ∩ A = {ℓ}} n_I`,
with independent arrays `(t_ℓ, X_ℓ) ~ ν^ℕ ⊗ μ^{ℕ × ℕ}`. -/
theorem map_removedSitesField_fibre_eq (q : ℕ) {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (ν : Measure T) [IsProbabilityMeasure ν]
    (hperm : ∀ ψ : Equiv.Perm (Fin (q + 1)), ν.map (fun t s => θ t (s ∘ ψ)) = ν.map θ)
    (A : Finset ι) (d : ℕ × (ℕ → T))
    (n : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} → ℕ)
    (hn : glueDisorder (q + 1) A (fun _ => d) (fun I => (n I, d.2)) ∉
      removedSitesBad (q + 1) A) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) :
    ((Measure.infinitePi fun _ : {I : {I : Finset ι // I.card = q + 1} //
          ¬ Disjoint I.val A} × ℕ => ν).prod (Measure.pi fun _ : {j // j ∉ A} => μ)).map
        (fun p (ℓ : {j // ¬ j ∉ A}) => removedSitesField (q + 1) θ A d
          (fun I => (n I, fun a => p.1 (I, a))) p.2 ℓ) =
      (Measure.pi fun _ : {j // ¬ j ∉ A} =>
        (Measure.infinitePi fun _ : ℕ => ν).prod (Measure.infinitePi fun _ : ℕ × ℕ => μ)).map
        fun rr (ℓ : {j // ¬ j ∉ A}) => dilutedCavityField θ
          (∑ I ∈ univ.filter fun I : {I : {I : Finset ι // I.card = q + 1} //
            ¬ Disjoint I.val A} => I.val.val ∩ A = {ℓ.val}, n I) (rr ℓ).1 (rr ℓ).2 := by
  have hθ' : ∀ x, Measurable fun t => θ t x := fun x => hθm.comp measurable_prodMk_right
  have hθf : Measurable θ := measurable_pi_iff.2 hθ'
  rw [map_removedSitesField_eq_pi_map_termsCavityField q hθf hθ ν hperm A d n hn μ hμ]
  have h := Measure.pi_map_pi (μ := fun _ : {j // ¬ j ∉ A} =>
    (Measure.infinitePi fun _ : ℕ => ν).prod (Measure.infinitePi fun _ : ℕ × ℕ => μ))
    (f := fun ℓ => fun rr : (ℕ → T) × (ℕ × ℕ → ℝ) => dilutedCavityField θ
      (∑ I ∈ univ.filter fun I : {I : {I : Finset ι // I.card = q + 1} //
        ¬ Disjoint I.val A} => I.val.val ∩ A = {ℓ.val}, n I) rr.1 rr.2)
    (fun ℓ => (measurable_dilutedCavityField_comp hθm (g := id) measurable_id |>.comp
      (measurable_const.prodMk measurable_id)).aemeasurable)
  refine Eq.trans ?_ h.symm
  exact congrArg Measure.pi (funext fun ℓ =>
    (map_dilutedCavityField_eq_map_pi_termsCavityField hθf ν μ _).symm)

/-- Almost surely every cavity mean of the arrays of the independent fields lies in `[-1, 1]`. -/
theorem ae_pi_prod_infinitePi_mem_Icc {L : Type*} [Fintype L] (ν : Measure T)
    [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) :
    ∀ᵐ rr ∂(Measure.pi fun _ : L => (Measure.infinitePi fun _ : ℕ => ν).prod
      (Measure.infinitePi fun _ : ℕ × ℕ => μ)), ∀ ℓ i, (rr ℓ).2 i ∈ Set.Icc (-1 : ℝ) 1 :=
  Measure.ae_forall_pi fun _ => Measure.quasiMeasurePreserving_snd.ae
    (Measure.ae_forall_infinitePi fun _ => (mem_ae_iff_prob_eq_one measurableSet_Icc).2 hμ)

/-- **Proposition 6.4.6, first estimate.** Let `w` be the magnetizations of the removed sites with
independent means `X_i ~ μ` (`μ` concentrated on `[-1, 1]`) for the sites outside `A`, and suppose
the clause parameters satisfy `ν.map θ = ν.map (θ ∘ ψ)` for every permutation `ψ` of the slots
(the only use of the symmetry of the clause parameters). If every removed site is read by clauses of
total rate `γ'` (the clauses meeting `A` in exactly that site), the `ℓ¹` transport cost between the
law of `w` and `T_{γ'}μ ⊗ ⋯ ⊗ T_{γ'}μ` is at most `2 k P(Ω)`. -/
theorem transportCost_removedSitesField_le_pi_operator (q : ℕ)
    {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ}
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν]
    (hperm : ∀ ψ : Equiv.Perm (Fin (q + 1)), ν.map (fun t s => θ t (s ∘ ψ)) = ν.map θ)
    (lam γ' : ℝ≥0) (A : Finset ι) (d : ℕ × (ℕ → T))
    (hγ' : ∀ ℓ : {j // ¬ j ∉ A}, ∑ _I ∈ univ.filter fun I : {I : {I : Finset ι //
      I.card = q + 1} // ¬ Disjoint I.val A} => I.val.val ∩ A = {ℓ.val}, lam = γ')
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) :
    transportCost
      (fun z : ({j // ¬ j ∉ A} → ℝ) × ({j // ¬ j ∉ A} → ℝ) => ∑ ℓ, edist (z.1 ℓ) (z.2 ℓ))
      (((Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
          (Measure.pi fun _ : {j // j ∉ A} => μ)).map
        fun z ℓ => removedSitesField (q + 1) θ A d z.1 z.2 ℓ)
      (Measure.pi fun _ : {j // ¬ j ∉ A} => dilutedFieldOperator θ ν γ' μ) ≤
      2 * Fintype.card {j // ¬ j ∉ A} * dilutedDisorder ι (q + 1) ν lam
          (removedSitesBad (q + 1) A) := by
  rw [map_pi_clauses_prod_eq_map_counts q hθm A d lam ν,
    pi_dilutedFieldOperator_eq_map_counts q hθm A lam γ' hγ' ν μ,
    measure_removedSitesBad_eq_counts q A d lam ν]
  set S : Set ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} → ℕ) :=
    {n | glueDisorder (q + 1) A (fun _ => d) (fun I => (n I, d.2)) ∈
      removedSitesBad (q + 1) A} with hS
  have hSm : MeasurableSet S := Set.Countable.measurableSet (Set.to_countable S)
  set cLL : ({j // ¬ j ∉ A} → ℝ) × ({j // ¬ j ∉ A} → ℝ) → ℝ≥0∞ :=
    fun z => ∑ ℓ, edist (z.1 ℓ) (z.2 ℓ) with hcLL
  have hG := measurable_removedSitesField_counts q hθm A d
  have hG' : Measurable fun p : (({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} →
      ℕ) × ({j // ¬ j ∉ A} → (ℕ → T) × (ℕ × ℕ → ℝ))) => fun ℓ : {j // ¬ j ∉ A} =>
        dilutedCavityField θ (∑ I ∈ univ.filter fun I : {I : {I : Finset ι // I.card = q + 1} //
          ¬ Disjoint I.val A} => I.val.val ∩ A = {ℓ.val}, p.1 I) (p.2 ℓ).1 (p.2 ℓ).2 :=
    measurable_pi_iff.2 fun ℓ => measurable_dilutedCavityField hθm
      (Finset.measurable_sum _ fun I _ => (measurable_pi_apply I).comp measurable_fst)
      (fun j => (measurable_pi_apply j).comp (measurable_fst.comp
        ((measurable_pi_apply ℓ).comp measurable_snd)))
      (fun i => (measurable_pi_apply i).comp (measurable_snd.comp
        ((measurable_pi_apply ℓ).comp measurable_snd)))
  set ρ : Measure (({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} × ℕ → T) ×
      ({j // j ∉ A} → ℝ)) := (Measure.infinitePi fun _ : {I : {I : Finset ι // I.card = q + 1} //
        ¬ Disjoint I.val A} × ℕ => ν).prod (Measure.pi fun _ : {j // j ∉ A} => μ) with hρ
  set ρ' : Measure ({j // ¬ j ∉ A} → (ℕ → T) × (ℕ × ℕ → ℝ)) :=
    Measure.pi fun _ : {j // ¬ j ∉ A} => (Measure.infinitePi fun _ : ℕ => ν).prod
      (Measure.infinitePi fun _ : ℕ × ℕ => μ) with hρ'
  refine (transportCost_map_prod_le_lintegral_of_fibres (c := cLL)
    (b := S.indicator fun _ => 2 * (Fintype.card {j // ¬ j ∉ A} : ℝ≥0∞))
    (Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} =>
      poissonMeasure lam) ρ ρ' hG hG' ?_).trans ?_
  · intro n
    have hGn : Measurable fun x => (fun p : ({I : {I : Finset ι // I.card = q + 1} //
        ¬ Disjoint I.val A} → ℕ) × (({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} ×
          ℕ → T) × ({j // j ∉ A} → ℝ)) => fun ℓ : {j // ¬ j ∉ A} => removedSitesField (q + 1) θ A
            d (fun I => (p.1 I, fun a => p.2.1 (I, a))) p.2.2 ℓ) (n, x) :=
      hG.comp measurable_prodMk_left
    have hG'n : Measurable fun x => (fun p : (({I : {I : Finset ι // I.card = q + 1} //
        ¬ Disjoint I.val A} → ℕ) × ({j // ¬ j ∉ A} → (ℕ → T) × (ℕ × ℕ → ℝ))) =>
          fun ℓ : {j // ¬ j ∉ A} => dilutedCavityField θ (∑ I ∈ univ.filter fun I :
            {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} => I.val.val ∩ A = {ℓ.val},
              p.1 I) (p.2 ℓ).1 (p.2 ℓ).2) (n, x) := hG'.comp measurable_prodMk_left
    have hboxm : MeasurableSet {x : {j // ¬ j ∉ A} → ℝ | ∀ ℓ, x ℓ ∈ Set.Icc (-1 : ℝ) 1} := by
      have := MeasurableSet.univ_pi (fun _ : {j // ¬ j ∉ A} =>
        (measurableSet_Icc : MeasurableSet (Set.Icc (-1 : ℝ) 1)))
      convert this using 1
      ext x
      simp only [Set.mem_univ_pi, Set.mem_ofPred_eq]
    by_cases hn : n ∈ S
    · have h1 : IsProbabilityMeasure (ρ.map fun x => (fun p : ({I : {I : Finset ι //
          I.card = q + 1} // ¬ Disjoint I.val A} → ℕ) × (({I : {I : Finset ι //
            I.card = q + 1} // ¬ Disjoint I.val A} × ℕ → T) × ({j // j ∉ A} → ℝ)) =>
              fun ℓ : {j // ¬ j ∉ A} => removedSitesField (q + 1) θ A d
                (fun I => (p.1 I, fun a => p.2.1 (I, a))) p.2.2 ℓ) (n, x)) :=
        (Measure.isProbabilityMeasure_map_iff hGn.aemeasurable).2 inferInstance
      have h2 : IsProbabilityMeasure (ρ'.map fun x => (fun p : (({I : {I : Finset ι //
          I.card = q + 1} // ¬ Disjoint I.val A} → ℕ) × ({j // ¬ j ∉ A} → (ℕ → T) ×
            (ℕ × ℕ → ℝ))) => fun ℓ : {j // ¬ j ∉ A} => dilutedCavityField θ
              (∑ I ∈ univ.filter fun I : {I : {I : Finset ι // I.card = q + 1} //
                ¬ Disjoint I.val A} => I.val.val ∩ A = {ℓ.val}, p.1 I) (p.2 ℓ).1 (p.2 ℓ).2)
                    (n, x)) :=
        (Measure.isProbabilityMeasure_map_iff hG'n.aemeasurable).2 inferInstance
      have hbox : ∀ᵐ x ∂(ρ.map fun x => (fun p : ({I : {I : Finset ι //
          I.card = q + 1} // ¬ Disjoint I.val A} → ℕ) × (({I : {I : Finset ι //
            I.card = q + 1} // ¬ Disjoint I.val A} × ℕ → T) × ({j // j ∉ A} → ℝ)) =>
              fun ℓ : {j // ¬ j ∉ A} => removedSitesField (q + 1) θ A d
                (fun I => (p.1 I, fun a => p.2.1 (I, a))) p.2.2 ℓ) (n, x)),
          ∀ ℓ, x ℓ ∈ Set.Icc (-1 : ℝ) 1 := by
        refine (ae_map_iff hGn.aemeasurable ?_).2 (Filter.Eventually.of_forall fun x ℓ => ?_)
        · exact hboxm
        · exact abs_le.1 (abs_removedSitesField_le_one (q + 1) θ A d _ _ ℓ)
      have hbox' : ∀ᵐ x ∂(ρ'.map fun x => (fun p : (({I : {I : Finset ι // I.card = q + 1} //
          ¬ Disjoint I.val A} → ℕ) × ({j // ¬ j ∉ A} → (ℕ → T) × (ℕ × ℕ → ℝ))) =>
            fun ℓ : {j // ¬ j ∉ A} => dilutedCavityField θ (∑ I ∈ univ.filter fun I :
              {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} =>
                  I.val.val ∩ A = {ℓ.val},
                p.1 I) (p.2 ℓ).1 (p.2 ℓ).2) (n, x)), ∀ ℓ, x ℓ ∈ Set.Icc (-1 : ℝ) 1 := by
        refine (ae_map_iff hG'n.aemeasurable ?_).2 ?_
        · exact hboxm
        · filter_upwards [ae_pi_prod_infinitePi_mem_Icc (L := {j // ¬ j ∉ A}) ν μ hμ] with rr hrr ℓ
          exact abs_le.1 (abs_dilutedCavityField_le_one _ _ fun i => abs_le.2 (hrr ℓ i))
      obtain ⟨Γ, hΓ₁, hΓ₂, hΓ₃⟩ := exists_coupling_sum_edist_le_two _ _ hbox hbox'
      exact ⟨Γ, hΓ₁, hΓ₂, hΓ₃.trans (by rw [Set.indicator_of_mem hn])⟩
    · have hgood : glueDisorder (q + 1) A (fun _ => d) (fun I => (n I, d.2)) ∉
          removedSitesBad (q + 1) A := hn
      have heq := map_removedSitesField_fibre_eq q hθm hθ ν hperm A d n hgood μ hμ
      have hΓ := Measure.isCoupling_diagonalCoupling
        (ρ.map fun x => (fun p : ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} →
          ℕ) × (({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val A} × ℕ → T) ×
            ({j // j ∉ A} → ℝ)) => fun ℓ : {j // ¬ j ∉ A} => removedSitesField (q + 1) θ A d
              (fun I => (p.1 I, fun a => p.2.1 (I, a))) p.2.2 ℓ) (n, x))
      exact ⟨_, hΓ.fst_eq, hΓ.snd_eq.trans heq,
        (lintegral_diagonalCoupling_eq_zero (fun x => by simp [hcLL]) _).trans_le zero_le⟩
  · rw [lintegral_indicator_const hSm]

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityObservable
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesField
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.TermsCavityAverage
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesFieldLaw
import LeanMachineLearning.ForMathlib.Data.Fin.SigmaValInjective
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiAeMem
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesMagnetization
import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.EnergyDecomposition

/-!
# The cavity observable of disjoint terms is the pressure term of (6.105)

For the removal of one site `a`, if the blocks `I ∖ {a}` of the terms of the clauses meeting `a`
are pairwise disjoint, the average of the cavity observable `F = Av_ε ℰ(·, ε)` under the product of
the spin laws with means `x` is `⟨Av ℰ⟩_X` of Talagrand's (6.105) for these terms:
`termsCavityAverage`, with the parameters read through the slot permutations that move `a` to the
last slot, and the means `x` read along the injection of the blocks.

For counts `n` of the clauses meeting the removed site `a` that avoid the rare event `Ω`, the
terms have pairwise disjoint blocks, and `E_{τ,Y} log ⟨Av ℰ⟩_Y`, with the marks `τ ~ ν^{⊗}` and the
cavity means `Y ~ μ^{⊗}`, is `E log ⟨Av ℰ_r⟩_X` of (6.105) for `r = ∑ n` terms, the terms having
i.i.d. parameters of law `ν.map θ` (the slot permutations are absorbed by `hperm`) and i.i.d.
cavity means of law `μ`.

## Main declarations

* `SpinGlasses.exists_sum_prod_mul_cavityObservable_eq_termsCavityAverage`: the identity for fixed
  parameters and means.
* `SpinGlasses.integral_integral_log_termsCavityAverage_marks_means`: the expected logarithm for
  terms that read their data along injections.
* `SpinGlasses.integral_integral_log_cavity_eq_integral_log_termsCavityAverage`: the cavity term for
  counts that avoid `Ω`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 6.4.9, (6.105),
  (6.114), (6.115).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real

namespace SpinGlasses

section FixedMeans

variable {ι T : Type*} [Fintype ι] [LinearOrder ι]

/-- **The cavity observable of disjoint terms is `⟨Av ℰ⟩_X`.** If the blocks `I ∖ {a}` of the
terms `(I, k)` of the clauses meeting `a` are pairwise disjoint, there are an injection `β` of the
blocks into the sites outside `a` and slot permutations `σ j` such that for all parameters `t` and
numbers `x`, the average of the cavity observable under the product of the spin laws with
means `x` is `termsCavityAverage` of the parameters `θ_{t_j} ∘ σ_j` and the means `x ∘ β`. -/
theorem exists_sum_prod_mul_cavityObservable_eq_termsCavityAverage (q : ℕ) (a : ι)
    (θ : T → (Fin (q + 1) → ℤˣ) → ℝ) (r : {I : Finset ι // I.card = q + 1} → ℕ)
    (hdisj : Pairwise (Function.onFun Disjoint fun j : (Σ I : {I : {I : Finset ι // I.card = q + 1}
      // ¬ Disjoint I.val ({a} : Finset ι)}, Fin (r I.val)) =>
        j.1.val.val.subtype (· ∉ ({a} : Finset ι)))) :
    ∃ (β : (Σ I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val ({a} : Finset ι)},
        Fin (r I.val)) × Fin q → {j // j ∉ ({a} : Finset ι)})
      (σ : (Σ I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val ({a} : Finset ι)},
        Fin (r I.val)) → Equiv.Perm (Fin (q + 1))), Function.Injective β ∧
      ∀ (t : {I : Finset ι // I.card = q + 1} → ℕ → T) (x : {j // j ∉ ({a} : Finset ι)} → ℝ),
        ∑ ρ : {j // j ∉ ({a} : Finset ι)} → ℤˣ, (∏ i, (1 + x i * ((ρ i : ℤ) : ℝ)) / 2) *
            cavityObservable (q + 1) θ a r t ρ =
          termsCavityAverage (F := Σ I : {I : {I : Finset ι // I.card = q + 1} //
            ¬ Disjoint I.val ({a} : Finset ι)}, Fin (r I.val))
            (fun j s => θ (t j.1.val j.2) (s ∘ σ j)) fun i => x (β i) := by
  set a₀ : {j // ¬ j ∉ ({a} : Finset ι)} := ⟨a, by simp⟩ with ha₀
  have hlab : ∀ (j : Σ I : {I : {I : Finset ι // I.card = q + 1} //
      ¬ Disjoint I.val ({a} : Finset ι)}, Fin (r I.val)) (u : Fin (q + 1)),
      j.1.val.val.orderEmbOfFin j.1.val.property u ∈ ({a} : Finset ι) →
        j.1.val.val.orderEmbOfFin j.1.val.property u = (fun _ => a₀) j := fun j u h =>
            Finset.mem_singleton.1 h
  obtain ⟨β, σ, hβ, hσ⟩ := exists_term_blocks q ({a} : Finset ι) r (fun _ => a₀) hlab hdisj
  refine ⟨β, σ, hβ, fun t x => ?_⟩
  have hterm : ∀ (ρ : {j // j ∉ ({a} : Finset ι)} → ℤˣ) (y : ℤˣ),
      dilutedEnergy (q + 1) θ (fun I => if Disjoint I.val {a} then 0 else r I) t
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ) (· ∉ ({a} : Finset ι))).symm
          (ρ, fun _ => y)) =
      ∑ j : (Σ I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val ({a} : Finset ι)},
        Fin (r I.val)), θ (t j.1.val j.2) (Fin.snoc (α := fun _ => ℤˣ)
          (fun k => ρ (β (j, k))) y ∘ σ j) := by
    intro ρ y
    rw [dilutedEnergy_cavity_eq_sum_terms]
    exact sum_congr rfl fun j _ => by rw [hσ j ρ y]
  have hobs : ∀ ρ : {j // j ∉ ({a} : Finset ι)} → ℤˣ, cavityObservable (q + 1) θ a r t ρ =
      (2 : ℝ)⁻¹ * ∑ y : ℤˣ, Real.exp (∑ j : (Σ I : {I : {I : Finset ι // I.card = q + 1} //
        ¬ Disjoint I.val ({a} : Finset ι)}, Fin (r I.val)), θ (t j.1.val j.2)
          (Fin.snoc (α := fun _ => ℤˣ) (fun k => ρ (β (j, k))) y ∘ σ j)) := by
    intro ρ
    rw [cavityObservable]
    congr 1
    have : Unique {j // ¬ j ∉ ({a} : Finset ι)} :=
      ⟨⟨a₀⟩, fun i => Subtype.ext (Finset.mem_singleton.1 (not_not.1 i.property) |>.trans rfl)⟩
    rw [← Fintype.sum_equiv (Equiv.funUnique {j // ¬ j ∉ ({a} : Finset ι)} ℤˣ).symm
      (fun y => Real.exp (∑ j, θ (t j.1.val j.2) (Fin.snoc (α := fun _ => ℤˣ)
        (fun k => ρ (β (j, k))) y ∘ σ j))) (fun ε => Real.exp (dilutedEnergy (q + 1) θ
          (fun I => if Disjoint I.val {a} then 0 else r I) t
            ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ)
              (· ∉ ({a} : Finset ι))).symm (ρ, ε)))) fun y => ?_]
    rw [← hterm]
    simp
  simp only [hobs]
  have h := sum_prod_mul_eq_termsCavityAverage (F := Σ I : {I : {I : Finset ι // I.card = q + 1} //
    ¬ Disjoint I.val ({a} : Finset ι)}, Fin (r I.val)) (ι' := {j // j ∉ ({a} : Finset ι)})
    (fun j s => θ (t j.1.val j.2) (s ∘ σ j)) x hβ
  exact h

end FixedMeans

section IndependentTerms

variable {ι T : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace T]

omit [MeasurableSpace T] in
/-- **The parameters stored with the counts do not matter for the counts of the terms.** The cavity
observable at `a` for the glued data with counts `n` depends on the counts of the clauses meeting
`a` only, so another choice `s'` of the parameters may be used for the counts. -/
theorem cavityObservable_glueDisorder_fst_congr (p : ℕ) (θ : T → (Fin p → ℤˣ) → ℝ) (a : ι)
    (d : ℕ × (ℕ → T)) (n : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val {a}} → ℕ)
    (s s' : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val {a}} → ℕ → T)
    (t : {I : Finset ι // I.card = p} → ℕ → T) :
    cavityObservable p θ a
        (fun I => (glueDisorder p {a} (fun _ => d) (fun I => (n I, s I)) I).1) t =
      cavityObservable p θ a
        (fun I => (glueDisorder p {a} (fun _ => d) (fun I => (n I, s' I)) I).1) t :=
  cavityObservable_congr_data p θ a (fun I hI => by
    rw [glueDisorder_of_not_disjoint _ _ _ _ I hI, glueDisorder_of_not_disjoint _ _ _ _ I hI])
    fun _ _ _ _ => rfl

/-- **The mean logarithm of the terms' cavity average, in terms of i.i.d. data.** The terms
`j : 𝒯` read their parameters from an i.i.d. array of marks along an injection `ϕ`, up to the slot
permutations `σ j`, and their cavity means from i.i.d. means along an injection `β`. The average
over the marks and the means is the average over i.i.d. data `(Θ_j, X_j) ~ (ν.map θ) ⊗ μ^{⊗ q}`. -/
theorem integral_integral_log_termsCavityAverage_marks_means {q : ℕ}
    {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} (hθf : Measurable θ) {Sθ : T → ℝ}
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν] (hSint : Integrable Sθ ν)
    (hperm : ∀ ψ : Equiv.Perm (Fin (q + 1)), ν.map (fun t s => θ t (s ∘ ψ)) = ν.map θ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1)
    {M' 𝒯 κ : Type*} [Fintype 𝒯] [DecidableEq 𝒯] [Fintype κ] {ϕ : 𝒯 → M'}
    (hϕ : Function.Injective ϕ) {β : 𝒯 × Fin q → κ} (hβ : Function.Injective β)
    (σ : 𝒯 → Equiv.Perm (Fin (q + 1))) :
    ∫ τ, ∫ y, log (termsCavityAverage (fun j s => θ (τ (ϕ j)) (s ∘ σ j))
        fun i => max (-1) (min 1 (y (β i)))) ∂Measure.pi (fun _ : κ => μ)
      ∂Measure.infinitePi (fun _ : M' => ν) =
    ∫ z, log (termsCavityAverage (fun j => (z j).1) fun i => (z i.1).2 i.2)
      ∂Measure.pi (fun _ : 𝒯 => (ν.map θ).prod (Measure.pi fun _ : Fin q => μ)) := by
  have hDm := measurable_marks_means hθf ϕ β σ
  set g : (𝒯 → ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ)) → ℝ := fun z =>
    log (termsCavityAverage (fun j => (z j).1) fun i => (z i.1).2 i.2) with hgdef
  have hg : Measurable g :=
    Real.measurable_log.comp (measurable_termsCavityAverage
      (fun j s => (measurable_pi_apply s).comp (measurable_fst.comp (measurable_pi_apply j)))
      fun i => (measurable_pi_apply i.2).comp (measurable_snd.comp (measurable_pi_apply i.1)))
  rw [← map_marks_means_eq_pi hθf ν hperm μ hμ hϕ hβ σ,
    integral_map hDm.aemeasurable hg.aestronglyMeasurable]
  refine (integral_prod _ (Integrable.mono' (g := fun p : (M' → T) × (κ → ℝ) =>
    ∑ j, Sθ (p.1 (ϕ j))) ?_ (hg.comp hDm).aestronglyMeasurable (ae_of_all _ fun p => ?_))).symm
  · exact integrable_finsetSum Finset.univ fun j _ =>
      ((measurePreserving_eval_infinitePi (fun _ : M' => ν)
        (ϕ j)).integrable_comp_of_integrable hSint).comp_fst _
  · have h := abs_log_termsCavityAverage_le (fun j s => θ (p.1 (ϕ j)) (s ∘ σ j))
      (fun j => Sθ (p.1 (ϕ j))) (fun j x => hθ _ _)
      (X := fun i => max (-1) (min 1 (p.2 (β (i.1, i.2)))))
      fun i => abs_max_neg_min_left_le zero_le_one _
    rw [Real.norm_eq_abs]
    exact h

/-- **The cavity term for fixed good counts is a pressure term.** For counts `n` of the clauses
meeting `a`, glued with the default `d` outside, with `glue n ∉ Ω`, the average over the marks `τ`
(i.i.d. `ν`) and the means `y` (i.i.d. `μ`, `μ` carried by `[-1, 1]`) of `log ⟨F⟩_y`, `F` the
cavity observable, is the average of `log ⟨Av ℰ⟩_X` over `∑ n` terms with i.i.d. data
`(Θ_j, X_j) ~ (ν.map θ) ⊗ μ^{⊗ q}`. -/
theorem integral_integral_log_cavity_eq_integral_log_termsCavityAverage (q : ℕ)
    {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} (hθf : Measurable θ) {Sθ : T → ℝ}
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν] (hSint : Integrable Sθ ν)
    (hperm : ∀ ψ : Equiv.Perm (Fin (q + 1)), ν.map (fun t s => θ t (s ∘ ψ)) = ν.map θ)
    (a : ι) (d : ℕ × (ℕ → T))
    (n : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val ({a} : Finset ι)} → ℕ)
    (hn : glueDisorder (q + 1) ({a} : Finset ι) (fun _ => d) (fun I => (n I, d.2)) ∉
      removedSitesBad (q + 1) ({a} : Finset ι))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) :
    ∫ τ, ∫ y, log (∑ ρ : {j // j ∉ ({a} : Finset ι)} → ℤˣ,
        (∏ i, (1 + y i * ((ρ i : ℤ) : ℝ)) / 2) * cavityObservable (q + 1) θ a
          (fun I => (glueDisorder (q + 1) ({a} : Finset ι) (fun _ => d)
            (fun I => (n I, fun k => τ (I, k))) I).1)
          (fun I => (glueDisorder (q + 1) ({a} : Finset ι) (fun _ => d)
            (fun I => (n I, fun k => τ (I, k))) I).2) ρ)
        ∂Measure.pi (fun _ : {j // j ∉ ({a} : Finset ι)} => μ)
      ∂Measure.infinitePi (fun _ : {I : {I : Finset ι // I.card = q + 1} //
        ¬ Disjoint I.val ({a} : Finset ι)} × ℕ => ν) =
    ∫ z, log (termsCavityAverage (F := Σ I : {I : {I : Finset ι // I.card = q + 1} //
        ¬ Disjoint I.val ({a} : Finset ι)}, Fin (glueDisorder (q + 1) ({a} : Finset ι)
          (fun _ => d) (fun I => (n I, d.2)) I.val).1) (fun j => (z j).1) fun i => (z i.1).2 i.2)
      ∂Measure.pi (fun _ : Σ I : {I : {I : Finset ι // I.card = q + 1} //
        ¬ Disjoint I.val ({a} : Finset ι)}, Fin (glueDisorder (q + 1) ({a} : Finset ι)
          (fun _ => d) (fun I => (n I, d.2)) I.val).1 =>
        (ν.map θ).prod (Measure.pi fun _ : Fin q => μ)) := by
  obtain ⟨hdisj, -⟩ := removedSitesBad_blocks (q + 1) ({a} : Finset ι) hn
  obtain ⟨β, σ, hβ, hform⟩ := exists_sum_prod_mul_cavityObservable_eq_termsCavityAverage q a θ
    (fun I => (glueDisorder (q + 1) {a} (fun _ => d) (fun I => (n I, d.2)) I).1) hdisj
  rw [← integral_integral_log_termsCavityAverage_marks_means hθf hθ ν hSint hperm μ hμ
    (sigma_fin_val_injective _) hβ σ]
  have hbox : ∀ᵐ y ∂(Measure.pi fun _ : {j // j ∉ ({a} : Finset ι)} => μ), ∀ i, |y i| ≤ 1 :=
    Measure.ae_forall_pi_of_ae (P := fun x : ℝ => |x| ≤ 1) μ
      (Filter.mem_of_superset ((mem_ae_iff_prob_eq_one measurableSet_Icc).2 hμ) fun _ => abs_le.2)
  refine integral_congr_ae (ae_of_all _ fun τ => integral_congr_ae (hbox.mono fun y hy => ?_))
  have hcl (i) : max (-1) (min 1 (y i)) = y i := TauCeti.max_neg_min_eq_self_of_abs_le (hy i)
  have ht (j : Σ I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val ({a} : Finset ι)},
      Fin (glueDisorder (q + 1) {a} (fun _ => d) (fun I => (n I, d.2)) I.val).1) :
      (glueDisorder (q + 1) ({a} : Finset ι) (fun _ => d)
        (fun I => (n I, fun k => τ (I, k))) j.1.val).2 (j.2 : ℕ) = τ (j.1, (j.2 : ℕ)) := by
    rw [glueDisorder_of_not_disjoint _ _ _ _ j.1.val j.1.property]
  simp only [cavityObservable_glueDisorder_fst_congr (q + 1) θ a d n (fun I k => τ (I, k))
    (fun _ => d.2), hform, hcl, ht]

end IndependentTerms

end SpinGlasses

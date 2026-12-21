/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityObservableTerms
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesFieldLaw
public import LeanMachineLearning.ForMathlib.Data.Fin.SigmaValInjective
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiAeMem

/-!
# The cavity term given good clause counts is the pressure term of (6.105)

For counts `n` of the clauses meeting the removed site `a` that avoid the rare event `Ω`, the
terms have pairwise disjoint blocks, and `E_{τ,Y} log ⟨Av ℰ⟩_Y`, with the marks `τ ~ ν^{⊗}` and the
cavity means `Y ~ μ^{⊗}`, is `E log ⟨Av ℰ_r⟩_X` of (6.105) for `r = ∑ n` terms, the terms having
i.i.d. parameters of law `ν.map θ` (the slot permutations are absorbed by `hperm`) and i.i.d.
cavity means of law `μ`.

## Main declarations

* `SpinGlasses.integral_integral_log_cavity_eq_integral_log_termsCavityAverage`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 6.4.9, (6.105),
  (6.115).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real

namespace SpinGlasses

variable {ι T : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace T]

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
  set ωn := glueDisorder (q + 1) ({a} : Finset ι) (fun _ => d) (fun I => (n I, d.2)) with hωn
  obtain ⟨hdisj, -⟩ := removedSitesBad_blocks (q + 1) ({a} : Finset ι) hn
  obtain ⟨β, σ, hβ, hform⟩ := exists_sum_prod_mul_cavityObservable_eq_termsCavityAverage q a θ
    (fun I => (ωn I).1) hdisj
  have key := map_marks_means_eq_pi hθf ν hperm μ hμ
    (ϕ := fun j : (Σ I : {I : {I : Finset ι // I.card = q + 1} //
      ¬ Disjoint I.val ({a} : Finset ι)}, Fin (ωn I.val).1) => (j.1, (j.2 : ℕ)))
    (sigma_fin_val_injective _) hβ σ
  set Dm := fun (p : ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val ({a} : Finset ι)} ×
      ℕ → T) × ({j // j ∉ ({a} : Finset ι)} → ℝ)) (j : Σ I : {I : {I : Finset ι //
        I.card = q + 1} // ¬ Disjoint I.val ({a} : Finset ι)}, Fin (ωn I.val).1) =>
      ((fun s => θ (p.1 (j.1, (j.2 : ℕ))) (s ∘ σ j),
        fun k => max (-1) (min 1 (p.2 (β (j, k))))) :
          ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ)) with hDm
  set g : ((Σ I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val ({a} : Finset ι)},
      Fin (ωn I.val).1) → ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ)) → ℝ := fun z =>
    log (termsCavityAverage (fun j => (z j).1) fun i => (z i.1).2 i.2) with hg
  have hDmm : Measurable Dm := measurable_marks_means hθf _ β σ
  have hgm : Measurable g := by
    refine Real.measurable_log.comp (measurable_termsCavityAverage (fun j s => ?_) fun i => ?_)
    · exact (measurable_pi_apply s).comp ((measurable_fst).comp (measurable_pi_apply j))
    · exact (measurable_pi_apply i.2).comp ((measurable_snd).comp (measurable_pi_apply i.1))
  have hbox : ∀ᵐ y ∂(Measure.pi fun _ : {j // j ∉ ({a} : Finset ι)} => μ), ∀ i, |y i| ≤ 1 :=
    Measure.ae_forall_pi_of_ae (P := fun x : ℝ => |x| ≤ 1) μ
      (Filter.mem_of_superset ((mem_ae_iff_prob_eq_one measurableSet_Icc).2 hμ) fun _ => abs_le.2)
  have hpt : ∀ (τ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val ({a} : Finset ι)} ×
      ℕ → T) (y : {j // j ∉ ({a} : Finset ι)} → ℝ), (∀ i, |y i| ≤ 1) →
      log (∑ ρ : {j // j ∉ ({a} : Finset ι)} → ℤˣ,
        (∏ i, (1 + y i * ((ρ i : ℤ) : ℝ)) / 2) * cavityObservable (q + 1) θ a
          (fun I => (glueDisorder (q + 1) ({a} : Finset ι) (fun _ => d)
            (fun I => (n I, fun k => τ (I, k))) I).1)
          (fun I => (glueDisorder (q + 1) ({a} : Finset ι) (fun _ => d)
            (fun I => (n I, fun k => τ (I, k))) I).2) ρ) = g (Dm (τ, y)) := by
    intro τ y hy
    have hr : ∀ I : {I : Finset ι // I.card = q + 1}, ¬ Disjoint I.val ({a} : Finset ι) →
        (glueDisorder (q + 1) ({a} : Finset ι) (fun _ => d)
          (fun I => (n I, fun k => τ (I, k))) I).1 = (ωn I).1 := fun I hI => by
      rw [glueDisorder_of_not_disjoint _ _ _ _ I hI, hωn, glueDisorder_of_not_disjoint _ _ _ _ I hI]
    have hobs : ∀ ρ, cavityObservable (q + 1) θ a
        (fun I => (glueDisorder (q + 1) ({a} : Finset ι) (fun _ => d)
          (fun I => (n I, fun k => τ (I, k))) I).1)
        (fun I => (glueDisorder (q + 1) ({a} : Finset ι) (fun _ => d)
          (fun I => (n I, fun k => τ (I, k))) I).2) ρ =
        cavityObservable (q + 1) θ a (fun I => (ωn I).1)
          (fun I => (glueDisorder (q + 1) ({a} : Finset ι) (fun _ => d)
            (fun I => (n I, fun k => τ (I, k))) I).2) ρ := fun ρ =>
      congrFun (cavityObservable_congr_data (q + 1) θ a (fun I hI => hr I hI)
        (fun _ _ _ _ => rfl)) ρ
    have ht : ∀ j : (Σ I : {I : {I : Finset ι // I.card = q + 1} //
        ¬ Disjoint I.val ({a} : Finset ι)}, Fin (ωn I.val).1),
        (glueDisorder (q + 1) ({a} : Finset ι) (fun _ => d)
          (fun I => (n I, fun k => τ (I, k))) j.1.val).2 (j.2 : ℕ) = τ (j.1, (j.2 : ℕ)) :=
            fun j => by
      rw [glueDisorder_of_not_disjoint _ _ _ _ j.1.val j.1.property]
    have hcl : ∀ i, max (-1) (min 1 (y i)) = y i := fun i => by
      rw [min_eq_right (abs_le.1 (hy i)).2, max_eq_right (abs_le.1 (hy i)).1]
    simp only [hobs]
    rw [hform _ y]
    simp only [hg, hDm, hcl, ht]
  have hbd : ∀ p, |g (Dm p)| ≤ ∑ j : (Σ I : {I : {I : Finset ι // I.card = q + 1} //
      ¬ Disjoint I.val ({a} : Finset ι)}, Fin (ωn I.val).1), Sθ (p.1 (j.1, (j.2 : ℕ))) := by
    intro p
    have h := abs_log_termsCavityAverage_le (q := q) (F := Σ I : {I : {I : Finset ι //
      I.card = q + 1} // ¬ Disjoint I.val ({a} : Finset ι)}, Fin (ωn I.val).1)
      (fun j s => θ (p.1 (j.1, (j.2 : ℕ))) (s ∘ σ j))
      (fun j => Sθ (p.1 (j.1, (j.2 : ℕ)))) (fun j x => hθ _ _)
      (X := fun i => max (-1) (min 1 (p.2 (β (i.1, i.2)))))
      (fun i => abs_max_neg_min_left_le zero_le_one _)
    exact h
  have hdom : Integrable (fun p : ({I : {I : Finset ι // I.card = q + 1} //
      ¬ Disjoint I.val ({a} : Finset ι)} × ℕ → T) × ({j // j ∉ ({a} : Finset ι)} → ℝ) =>
      ∑ j : (Σ I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val ({a} : Finset ι)},
        Fin (ωn I.val).1), Sθ (p.1 (j.1, (j.2 : ℕ))))
      ((Measure.infinitePi fun _ : {I : {I : Finset ι // I.card = q + 1} //
        ¬ Disjoint I.val ({a} : Finset ι)} × ℕ => ν).prod
        (Measure.pi fun _ : {j // j ∉ ({a} : Finset ι)} => μ)) := by
    refine integrable_finsetSum Finset.univ fun j _ => ?_
    exact ((measurePreserving_eval_infinitePi (fun _ : {I : {I : Finset ι // I.card = q + 1} //
      ¬ Disjoint I.val ({a} : Finset ι)} × ℕ => ν) (j.1, (j.2 : ℕ))).integrable_comp_of_integrable
        hSint).comp_fst _
  have hint : Integrable (fun p => g (Dm p)) ((Measure.infinitePi fun _ : {I : {I : Finset ι //
      I.card = q + 1} // ¬ Disjoint I.val ({a} : Finset ι)} × ℕ => ν).prod
        (Measure.pi fun _ : {j // j ∉ ({a} : Finset ι)} => μ)) :=
    hdom.mono' (hgm.comp hDmm).aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]; exact hbd p)
  calc _ = ∫ τ, ∫ y, g (Dm (τ, y)) ∂(Measure.pi fun _ : {j // j ∉ ({a} : Finset ι)} => μ)
        ∂(Measure.infinitePi fun _ : {I : {I : Finset ι // I.card = q + 1} //
          ¬ Disjoint I.val ({a} : Finset ι)} × ℕ => ν) :=
        integral_congr_ae (ae_of_all _ fun τ => integral_congr_ae
          (hbox.mono fun y hy => hpt τ y hy))
    _ = ∫ p, g (Dm p) ∂((Measure.infinitePi fun _ : {I : {I : Finset ι // I.card = q + 1} //
          ¬ Disjoint I.val ({a} : Finset ι)} × ℕ => ν).prod
            (Measure.pi fun _ : {j // j ∉ ({a} : Finset ι)} => μ)) := (integral_prod _ hint).symm
    _ = ∫ z, g z ∂(((Measure.infinitePi fun _ : {I : {I : Finset ι // I.card = q + 1} //
          ¬ Disjoint I.val ({a} : Finset ι)} × ℕ => ν).prod
            (Measure.pi fun _ : {j // j ∉ ({a} : Finset ι)} => μ)).map Dm) :=
        (integral_map hDmm.aemeasurable hgm.aestronglyMeasurable).symm
    _ = _ := by rw [key]

end SpinGlasses

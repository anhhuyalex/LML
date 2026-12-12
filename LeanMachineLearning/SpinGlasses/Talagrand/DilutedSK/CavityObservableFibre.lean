/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityObservableTerms
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesFieldLaw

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
    (n : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 ({a} : Finset ι)} → ℕ)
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
        ¬ Disjoint I.1 ({a} : Finset ι)} × ℕ => ν) =
    ∫ z, log (termsCavityAverage (F := Σ I : {I : {I : Finset ι // I.card = q + 1} //
        ¬ Disjoint I.1 ({a} : Finset ι)}, Fin (glueDisorder (q + 1) ({a} : Finset ι)
          (fun _ => d) (fun I => (n I, d.2)) I.1).1) (fun j => (z j).1) fun i => (z i.1).2 i.2)
      ∂Measure.pi (fun _ : Σ I : {I : {I : Finset ι // I.card = q + 1} //
        ¬ Disjoint I.1 ({a} : Finset ι)}, Fin (glueDisorder (q + 1) ({a} : Finset ι)
          (fun _ => d) (fun I => (n I, d.2)) I.1).1 =>
        (ν.map θ).prod (Measure.pi fun _ : Fin q => μ)) := by
  set ωn := glueDisorder (q + 1) ({a} : Finset ι) (fun _ => d) (fun I => (n I, d.2)) with hωn
  obtain ⟨hdisj, -⟩ := removedSitesBad_blocks (q + 1) ({a} : Finset ι) hn
  obtain ⟨β, σ, hβ, hform⟩ := exists_sum_prod_mul_cavityObservable_eq_termsCavityAverage q a θ
    (fun I => (ωn I).1) hdisj
  have hϕ : Function.Injective (fun j : (Σ I : {I : {I : Finset ι // I.card = q + 1} //
      ¬ Disjoint I.1 ({a} : Finset ι)}, Fin (ωn I.1).1) => (j.1, (j.2 : ℕ))) := by
    rintro ⟨I, a⟩ ⟨I', a'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    simp [Fin.ext h2]
  have key := map_marks_means_eq_pi hθf ν hperm μ hμ hϕ hβ σ
  set Dm := fun (p : ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 ({a} : Finset ι)} ×
      ℕ → T) × ({j // j ∉ ({a} : Finset ι)} → ℝ)) (j : Σ I : {I : {I : Finset ι //
        I.card = q + 1} // ¬ Disjoint I.1 ({a} : Finset ι)}, Fin (ωn I.1).1) =>
      ((fun s => θ (p.1 (j.1, (j.2 : ℕ))) (s ∘ σ j),
        fun k => max (-1) (min 1 (p.2 (β (j, k))))) :
          ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ)) with hDm
  set g : ((Σ I : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 ({a} : Finset ι)},
      Fin (ωn I.1).1) → ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ)) → ℝ := fun z =>
    log (termsCavityAverage (fun j => (z j).1) fun i => (z i.1).2 i.2) with hg
  have hDmm : Measurable Dm := by
    refine measurable_pi_iff.2 fun j => Measurable.prodMk ?_ ?_
    · refine measurable_pi_iff.2 fun s => ?_
      exact (hθf.comp ((measurable_pi_apply _).comp measurable_fst)) |>.eval
    · exact measurable_pi_iff.2 fun k => measurable_const.max (measurable_const.min
        ((measurable_pi_apply _).comp measurable_snd))
  have hgm : Measurable g := by
    refine Real.measurable_log.comp (measurable_termsCavityAverage (fun j s => ?_) fun i => ?_)
    · exact (measurable_pi_apply s).comp ((measurable_fst).comp (measurable_pi_apply j))
    · exact (measurable_pi_apply i.2).comp ((measurable_snd).comp (measurable_pi_apply i.1))
  sorry

end SpinGlasses

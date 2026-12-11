/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricPressure

/-!
# The exact cavity identity for the free energy (Talagrand's (6.114))

Removing a set `A` of sites splits the energy exactly into the energy of the diluted model on the
remaining sites and the cavity energy of the clauses meeting `A`
(`dilutedEnergy_eq_restrict_add`). Summing over the spins of `A` first,

`log Z_N(ω) = log Z_-(ω_-) + log |S|^{|A|} + log ⟨Av_ε exp E_A(·, ε)⟩_-`,

pointwise in the disorder `ω`, where `Z_-` is the partition function of the system on the sites
outside `A` with the clauses avoiding `A` and `⟨·⟩_-` its Gibbs average. The clauses avoiding `A`
carry the same law `Po(m) ⊗ ν^{⊗ℕ}`, so integrating gives (6.114) with no identity in law and no
uniform choice of the sets `i(j, ·)`. The book's `log 2` is `log |S|^{|A|}` for `|A| = 1`.

## Main declarations

* `SpinGlasses.integral_log_sum_exp_dilutedEnergy_eq_cavity`: (6.114) for the clause means `m`.
* `SpinGlasses.dilutedPressure_cavity_identity`:
  `N p_N(γ) - (N-1) p_{N-1}(γ_-) = log |S| + E log ⟨Av ℰ⟩_-` with `γ_- = γ (N-p)/(N-1)`, `A = {a}`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.4, (6.114).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal

namespace SpinGlasses

variable {ι S T : Type*} [Fintype ι] [LinearOrder ι] [Fintype S] [Nonempty S] {p : ℕ}

/-- **The partition function splits along a set `A` of sites.** Summing first over the spins of `A`,
`log Z = log Z_- + log |S|^{|A|} + log ⟨Av_ε exp E_A(·, ε)⟩_-`, where `Z_-` and `⟨·⟩_-` are the
partition function and Gibbs average of the energy of the clauses avoiding `A`, on the sites
outside `A`, and `E_A` is the cavity energy of the clauses meeting `A`, evaluated at the
configuration equal to `ρ` outside `A` and to `ε` on `A`. -/
theorem log_sum_exp_dilutedEnergy_eq_cavity (θ : T → (Fin p → S) → ℝ)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (A : Finset ι) :
    log (∑ σ : ι → S, exp (dilutedEnergy p θ r t σ)) =
      log (∑ ρ : {j // j ∉ A} → S, exp (dilutedEnergy p θ (r ∘ restrictClause A)
        (t ∘ restrictClause A) ρ)) +
      log (Fintype.card ({j // ¬ j ∉ A} → S)) +
      log ((Fintype.card ({j // ¬ j ∉ A} → S) : ℝ)⁻¹ * ∑ ε : {j // ¬ j ∉ A} → S,
        ∑ ρ : {j // j ∉ A} → S,
          (exp (dilutedEnergy p θ (r ∘ restrictClause A) (t ∘ restrictClause A) ρ) /
            ∑ ρ' : {j // j ∉ A} → S, exp (dilutedEnergy p θ (r ∘ restrictClause A)
              (t ∘ restrictClause A) ρ')) *
          exp (dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else r I) t
            ((Equiv.piEquivPiSubtypeProd (fun i : ι => i ∉ A) (fun _ => S)).symm (ρ, ε)))) := by
  set e := Equiv.piEquivPiSubtypeProd (fun i : ι => i ∉ A) (fun _ => S) with he
  set Hm : ({j // j ∉ A} → S) → ℝ := fun ρ => dilutedEnergy p θ (r ∘ restrictClause A)
    (t ∘ restrictClause A) ρ with hHm
  set EA : (ι → S) → ℝ := fun σ => dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else r I)
    t σ with hEA
  have hZ : 0 < ∑ ρ, exp (Hm ρ) := sum_pos (fun ρ _ => exp_pos _) univ_nonempty
  have hcard : (0 : ℝ) < Fintype.card ({j // ¬ j ∉ A} → S) := Nat.cast_pos.2 Fintype.card_pos
  have hrestr : ∀ (ρ : {j // j ∉ A} → S) (ε : {j // ¬ j ∉ A} → S),
      (e.symm (ρ, ε)) ∘ Subtype.val = ρ := fun ρ ε => by
    funext j
    simp [he, Equiv.piEquivPiSubtypeProd_symm_apply, j.2]
  have hsplit : ∑ σ : ι → S, exp (dilutedEnergy p θ r t σ) =
      ∑ ε : {j // ¬ j ∉ A} → S, ∑ ρ : {j // j ∉ A} → S, exp (Hm ρ) * exp (EA (e.symm (ρ, ε))) := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
    refine sum_congr rfl fun ε _ => sum_congr rfl fun ρ _ => ?_
    rw [dilutedEnergy_eq_restrict_add p θ r t _ A, exp_add, hrestr]
  have hinner : ∑ ε : {j // ¬ j ∉ A} → S, ∑ ρ : {j // j ∉ A} → S,
      exp (Hm ρ) * exp (EA (e.symm (ρ, ε))) =
      (∑ ρ, exp (Hm ρ)) * ∑ ε : {j // ¬ j ∉ A} → S, ∑ ρ : {j // j ∉ A} → S,
        (exp (Hm ρ) / ∑ ρ', exp (Hm ρ')) * exp (EA (e.symm (ρ, ε))) := by
    rw [mul_sum]
    refine sum_congr rfl fun ε _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun ρ _ => ?_
    field_simp
  have hpos : 0 < ∑ ε : {j // ¬ j ∉ A} → S, ∑ ρ : {j // j ∉ A} → S,
      (exp (Hm ρ) / ∑ ρ', exp (Hm ρ')) * exp (EA (e.symm (ρ, ε))) :=
    sum_pos (fun ε _ => sum_pos (fun ρ _ => mul_pos (div_pos (exp_pos _) hZ) (exp_pos _))
      univ_nonempty) univ_nonempty
  rw [hsplit, hinner, Real.log_mul hZ.ne' hpos.ne', Real.log_mul (inv_ne_zero hcard.ne')
    hpos.ne', Real.log_inv]
  ring

section Integral

variable [MeasurableSpace T] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **The exact cavity identity (6.114) for the free energy.** For per-clause disorder
`⊗_I (Po(m) ⊗ ν^{⊗ℕ})` and a set `A` of sites, `E log Z_N` is `E log Z_-` for the system on the
sites outside `A` (same clause law, clauses avoiding `A`), plus `log |S|^{|A|}`, plus
`E log ⟨Av_ε exp E_A(·, ε)⟩_-`, where `E_A` is the cavity energy of the clauses meeting `A`. Only
the first moment of `sup |θ|` is used. -/
theorem integral_log_sum_exp_dilutedEnergy_eq_cavity (θ : T → (Fin p → S) → ℝ) (ν : Measure T)
    [IsProbabilityMeasure ν] (B : T → ℝ) (hB : Integrable B ν) (hθB : ∀ x s, |θ x s| ≤ B x)
    (hθm : ∀ s, Measurable fun x => θ x s) (m : ℝ≥0) (A : Finset ι) :
    ∫ ω, log (∑ σ : ι → S, exp (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) σ))
        ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
          (poissonMeasure m).prod (Measure.infinitePi fun _ : ℕ => ν)) =
      ∫ ω, log (∑ ρ : {j // j ∉ A} → S, exp (dilutedEnergy p θ (fun J => (ω J).1)
          (fun J => (ω J).2) ρ))
        ∂Measure.pi (fun _ : {J : Finset {j // j ∉ A} // J.card = p} =>
          (poissonMeasure m).prod (Measure.infinitePi fun _ : ℕ => ν)) +
      log (Fintype.card ({j // ¬ j ∉ A} → S)) +
      ∫ ω, log ((Fintype.card ({j // ¬ j ∉ A} → S) : ℝ)⁻¹ * ∑ ε : {j // ¬ j ∉ A} → S,
          ∑ ρ : {j // j ∉ A} → S,
            (exp (dilutedEnergy p θ (fun J => (ω (restrictClause A J)).1)
                (fun J => (ω (restrictClause A J)).2) ρ) /
              ∑ ρ' : {j // j ∉ A} → S, exp (dilutedEnergy p θ
                (fun J => (ω (restrictClause A J)).1) (fun J => (ω (restrictClause A J)).2) ρ')) *
            exp (dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else (ω I).1)
              (fun I => (ω I).2)
              ((Equiv.piEquivPiSubtypeProd (fun i : ι => i ∉ A) (fun _ => S)).symm (ρ, ε))))
        ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
          (poissonMeasure m).prod (Measure.infinitePi fun _ : ℕ => ν)) := by
  set μ : Measure (ℕ × (ℕ → T)) := (poissonMeasure m).prod (Measure.infinitePi fun _ : ℕ => ν)
    with hμ
  have hmp : MeasurePreserving
      (fun (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T))
        (J : {J : Finset {j // j ∉ A} // J.card = p}) => ω (restrictClause A J))
      (Measure.pi fun _ : {I : Finset ι // I.card = p} => μ)
      (Measure.pi fun _ : {J : Finset {j // j ∉ A} // J.card = p} => μ) :=
    measurePreserving_pi_comp_injective μ (restrictClause_injective A)
  have hI1 := integrable_log_sum_exp_dilutedEnergy (ι := ι) θ ν B hB hθB hθm m
  have hI2 := integrable_log_sum_exp_dilutedEnergy (ι := {j // j ∉ A}) θ ν B hB hθB hθm m
  have hI2' := hmp.integrable_comp_of_integrable hI2
  have hpt : ∀ ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
      log (∑ σ : ι → S, exp (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) σ)) =
        log (∑ ρ : {j // j ∉ A} → S, exp (dilutedEnergy p θ (fun J => (ω (restrictClause A J)).1)
          (fun J => (ω (restrictClause A J)).2) ρ)) +
        log (Fintype.card ({j // ¬ j ∉ A} → S)) +
        log ((Fintype.card ({j // ¬ j ∉ A} → S) : ℝ)⁻¹ * ∑ ε : {j // ¬ j ∉ A} → S,
          ∑ ρ : {j // j ∉ A} → S,
            (exp (dilutedEnergy p θ (fun J => (ω (restrictClause A J)).1)
                (fun J => (ω (restrictClause A J)).2) ρ) /
              ∑ ρ' : {j // j ∉ A} → S, exp (dilutedEnergy p θ
                (fun J => (ω (restrictClause A J)).1) (fun J => (ω (restrictClause A J)).2) ρ')) *
            exp (dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else (ω I).1)
              (fun I => (ω I).2)
              ((Equiv.piEquivPiSubtypeProd (fun i : ι => i ∉ A) (fun _ => S)).symm (ρ, ε)))) :=
    fun ω => log_sum_exp_dilutedEnergy_eq_cavity θ (fun I => (ω I).1) (fun I => (ω I).2) A
  set L : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) → ℝ := fun ω =>
    log (∑ ρ : {j // j ∉ A} → S, exp (dilutedEnergy p θ (fun J => (ω (restrictClause A J)).1)
      (fun J => (ω (restrictClause A J)).2) ρ)) with hL
  set G : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) → ℝ := fun ω =>
    log ((Fintype.card ({j // ¬ j ∉ A} → S) : ℝ)⁻¹ * ∑ ε : {j // ¬ j ∉ A} → S,
          ∑ ρ : {j // j ∉ A} → S,
            (exp (dilutedEnergy p θ (fun J => (ω (restrictClause A J)).1)
                (fun J => (ω (restrictClause A J)).2) ρ) /
              ∑ ρ' : {j // j ∉ A} → S, exp (dilutedEnergy p θ
                (fun J => (ω (restrictClause A J)).1) (fun J => (ω (restrictClause A J)).2) ρ')) *
            exp (dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else (ω I).1)
              (fun I => (ω I).2)
              ((Equiv.piEquivPiSubtypeProd (fun i : ι => i ∉ A) (fun _ => S)).symm (ρ, ε))))
    with hG
  set c : ℝ := log (Fintype.card ({j // ¬ j ∉ A} → S)) with hc
  have hI2'' : Integrable L (Measure.pi fun _ : {I : Finset ι // I.card = p} => μ) :=
    hI2'.congr (ae_of_all _ fun ω => by simp only [hL, Function.comp_apply]; congr!)
  have hGint : Integrable G (Measure.pi fun _ : {I : Finset ι // I.card = p} => μ) := by
    refine ((hI1.sub hI2'').sub (integrable_const c)).congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.sub_apply]
    rw [hpt ω]; ring
  have e1 : ∫ ω, (L ω + c + G ω) ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} => μ) =
      (∫ ω, L ω ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} => μ)) + c +
        ∫ ω, G ω ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} => μ) := by
    rw [integral_add (f := fun ω => L ω + c) (g := G) (hI2''.add (integrable_const c)) hGint,
      integral_add (f := L) (g := fun _ => c) hI2'' (integrable_const c)]
    simp
  rw [integral_congr_ae (ae_of_all _ hpt), e1]
  congr 2
  have h := integral_map hmp.measurable.aemeasurable (hmp.map_eq ▸ hI2.aestronglyMeasurable)
  rw [hmp.map_eq] at h
  rw [hL]
  convert h.symm using 1 <;> congr!

omit [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Removing one site: the spins of `{a}` form `|S|` configurations. -/
theorem card_pi_not_not_mem_singleton (a : ι) :
    Fintype.card ({j // ¬ j ∉ ({a} : Finset ι)} → S) = Fintype.card S := by
  simp

omit [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace T] in
/-- **The mean `γ_- / C(N-2, p-1)` of the system without one site is the mean `γ / C(N-1, p-1)`**
of the system with it, for `γ_- = γ (N - p) / (N - 1)` (Talagrand (6.18)). -/
theorem div_choose_removed_site (hp : 0 < p) (hpN : p < Fintype.card ι) (a : ι) (γ : ℝ) :
    γ * ((Fintype.card ι : ℝ) - p) / ((Fintype.card ι : ℝ) - 1) /
        ((Fintype.card {j // j ∉ ({a} : Finset ι)} - 1).choose (p - 1) : ℝ) =
      γ / ((Fintype.card ι - 1).choose (p - 1) : ℝ) := by
  have hcard : Fintype.card {j // j ∉ ({a} : Finset ι)} = Fintype.card ι - 1 := by
    simp [Fintype.card_subtype_compl]
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι = n + 2 := ⟨Fintype.card ι - 2, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have e1 : n + 2 - 1 - 1 = n := by omega
  have e2 : n + 2 - 1 = n + 1 := by omega
  have hkn : k ≤ n := by omega
  rw [hcard, hn, hk, e1, e2]
  have h := Nat.choose_mul_succ_eq n k
  have hC : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hC' : (0 : ℝ) < ((n + 1).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have h' : (n.choose k : ℝ) * ((n : ℝ) + 1) = ((n + 1).choose k : ℝ) * ((n : ℝ) + 1 - k) := by
    have := congrArg (Nat.cast (R := ℝ)) h
    push_cast [Nat.cast_sub (by omega : k ≤ n + 1)] at this
    linarith
  have hnk : (0 : ℝ) < (n : ℝ) + 1 - k := by
    have : (k : ℝ) ≤ n := by exact_mod_cast hkn
    linarith
  push_cast
  have hn1 : (0 : ℝ) < (n : ℝ) + 2 - 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [div_div, div_eq_div_iff (mul_pos hn1 hC).ne' hC'.ne']
  linear_combination (-γ) * h'

/-- **Lemma 6.4.9, the exact part:** `N p_N(γ) - (N-1) p_{N-1}(γ_-) = log |S| + E log ⟨Av ℰ⟩_-`
for the removal of a site `a`, with `γ_- = γ (N - p) / (N - 1)`, where `ℰ` is the exponential of
the cavity energy of the clauses through `a`. The estimate of Lemma 6.4.9 compares the last term
with `E log ⟨Av ℰ_r⟩_X` and needs Theorem 6.4.1. -/
theorem dilutedPressure_cavity_identity (hp : 0 < p) (hpN : p < Fintype.card ι)
    (θ : T → (Fin p → S) → ℝ) (ν : Measure T) [IsProbabilityMeasure ν]
    (B : T → ℝ) (hB : Integrable B ν) (hθB : ∀ x s, |θ x s| ≤ B x)
    (hθm : ∀ s, Measurable fun x => θ x s) (a : ι) (γ : ℝ) :
    (Fintype.card ι : ℝ) * dilutedPressure ι p θ ν γ -
        (Fintype.card {j // j ∉ ({a} : Finset ι)} : ℝ) * dilutedPressure {j // j ∉ ({a} : Finset ι)}
          p θ ν (γ * ((Fintype.card ι : ℝ) - p) / ((Fintype.card ι : ℝ) - 1)) =
      log (Fintype.card S) + ∫ ω, log ((Fintype.card S : ℝ)⁻¹ *
          ∑ ε : {j // ¬ j ∉ ({a} : Finset ι)} → S,
          ∑ ρ : {j // j ∉ ({a} : Finset ι)} → S,
            (exp (dilutedEnergy p θ (fun J => (ω (restrictClause {a} J)).1)
                (fun J => (ω (restrictClause {a} J)).2) ρ) /
              ∑ ρ' : {j // j ∉ ({a} : Finset ι)} → S, exp (dilutedEnergy p θ
                (fun J => (ω (restrictClause {a} J)).1)
                (fun J => (ω (restrictClause {a} J)).2) ρ')) *
            exp (dilutedEnergy p θ (fun I => if Disjoint I.1 {a} then 0 else (ω I).1)
              (fun I => (ω I).2)
              ((Equiv.piEquivPiSubtypeProd (fun i : ι => i ∉ ({a} : Finset ι))
                (fun _ => S)).symm (ρ, ε))))
        ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
          (poissonMeasure (γ / ((Fintype.card ι - 1).choose (p - 1) : ℝ)).toNNReal).prod
            (Measure.infinitePi fun _ : ℕ => ν)) := by
  have : Nonempty ι := ⟨a⟩
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hN' : (Fintype.card {j // j ∉ ({a} : Finset ι)} : ℝ) ≠ 0 := by
    have : Fintype.card {j // j ∉ ({a} : Finset ι)} = Fintype.card ι - 1 := by
      simp [Fintype.card_subtype_compl]
    rw [Nat.cast_ne_zero, this]; omega
  have hmean := div_choose_removed_site (ι := ι) hp hpN a γ
  have h := integral_log_sum_exp_dilutedEnergy_eq_cavity (ι := ι) θ ν B hB hθB hθm
    (γ / ((Fintype.card ι - 1).choose (p - 1) : ℝ)).toNNReal ({a} : Finset ι)
  simp only [dilutedPressure, mul_inv_cancel_left₀ hN, mul_inv_cancel_left₀ hN', hmean]
  rw [card_pi_not_not_mem_singleton] at h
  rw [sub_eq_iff_eq_add', h, add_assoc]
  congr! 2
  funext ω
  congr!

end Integral

end SpinGlasses

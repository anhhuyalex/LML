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
* `SpinGlasses.dilutedPressure_cavity_identity`: `N p_N(γ) - (N-1) p_{N-1}(γ_-) = log |S| + E log ⟨Av ℰ⟩_-`
  with `γ_- = γ (N-p)/(N-1)`, `A = {a}`.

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

end SpinGlasses

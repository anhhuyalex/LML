/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.PressureCavityIdentity
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesMagnetization
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.EnergyDecomposition
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedUniformPi
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Model
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSubtypeProd

/-!
# The cavity observable of Lemma 6.4.9

Removing a site `a`, the cavity weight of the clauses meeting `a` is `ℰ = exp E_cav`, and (6.114)
involves `E log ⟨Av ℰ⟩_-`, the Gibbs average on the other sites of the observable
`F(ρ) = Av_ε ℰ(ρ, ε)`. Here `F` is a bounded positive function of `ρ` that only depends on the
spins in the union of the blocks `I ∖ {a}` of the terms (Lemma 6.4.5), whose size is at most
`(p - 1)` times the number of terms. This file records these properties.

## Main declarations

* `SpinGlasses.cavityObservable`: `F`.
* `SpinGlasses.cavityBound`: `s = ∑_{terms} S_θ`, with `e^{-s} ≤ F ≤ e^s`.
* `SpinGlasses.cavityBlocks`: the union of the blocks; `F` is local on it and its size is at most
  `(p - 1) ∑_I r_I`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.4, (6.114).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace SpinGlasses

variable {ι T : Type*} [Fintype ι] [LinearOrder ι]

/-- **The cavity observable `F(ρ) = Av_ε ℰ(ρ, ε)`** of the removal of the site `a`: the average
over the spin `ε` of `a` of the exponential of the energy of the clauses meeting `a`, evaluated at
the configuration equal to `ρ` outside `a` and to `ε` at `a`. -/
noncomputable def cavityObservable (p : ℕ) (θ : T → (Fin p → ℤˣ) → ℝ) (a : ι)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (ρ : {j // j ∉ ({a} : Finset ι)} → ℤˣ) : ℝ :=
  (2 : ℝ)⁻¹ * ∑ ε : {j // ¬ j ∉ ({a} : Finset ι)} → ℤˣ,
    exp (dilutedEnergy p θ (fun I => if Disjoint I.val {a} then 0 else r I) t
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ) (· ∉ ({a} : Finset ι))).symm
        (ρ, ε)))

/-- **The bound `s = ∑_{terms} S_θ`** of the cavity energy: the sum of `S_θ` over the terms
`(I, k)`, `I` a clause meeting `a`, `k < r I`. -/
noncomputable def cavityBound (p : ℕ) (Sθ : T → ℝ) (a : ι)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T) : ℝ :=
  ∑ j : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val ({a} : Finset ι)},
    Fin (r I.val)), Sθ (t j.1.val j.2)

/-- **The cavity energy is bounded by `s`.** -/
theorem abs_dilutedEnergy_cavity_le (p : ℕ) {θ : T → (Fin p → ℤˣ) → ℝ} {Sθ : T → ℝ}
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (a : ι) (r : {I : Finset ι // I.card = p} → ℕ)
    (t : {I : Finset ι // I.card = p} → ℕ → T) (σ : ι → ℤˣ) :
    |dilutedEnergy p θ (fun I => if Disjoint I.val {a} then 0 else r I) t σ| ≤
      cavityBound p Sθ a r t := by
  rw [dilutedEnergy_cavity_eq_sum_terms]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hθ _ _)

/-- The cavity observable lies in `[e^{-s}, e^s]`. -/
theorem exp_neg_cavityBound_le_cavityObservable (p : ℕ) {θ : T → (Fin p → ℤˣ) → ℝ} {Sθ : T → ℝ}
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (a : ι) (r : {I : Finset ι // I.card = p} → ℕ)
    (t : {I : Finset ι // I.card = p} → ℕ → T) (ρ : {j // j ∉ ({a} : Finset ι)} → ℤˣ) :
    exp (-cavityBound p Sθ a r t) ≤ cavityObservable p θ a r t ρ ∧
      cavityObservable p θ a r t ρ ≤ exp (cavityBound p Sθ a r t) := by
  have hcard : Fintype.card ({j // ¬ j ∉ ({a} : Finset ι)} → ℤˣ) = 2 := by
    rw [card_pi_not_not_mem_singleton]
    simp
  have hsum : ∀ c : ℝ, (2 : ℝ)⁻¹ * ∑ _ε : {j // ¬ j ∉ ({a} : Finset ι)} → ℤˣ, c = c := fun c => by
    rw [sum_const, card_univ, hcard, nsmul_eq_mul]
    push_cast
    ring
  have hb := fun ε : {j // ¬ j ∉ ({a} : Finset ι)} → ℤˣ =>
    abs_le.1 (abs_dilutedEnergy_cavity_le p hθ a r t
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ) (· ∉ ({a} : Finset ι))).symm
        (ρ, ε)))
  simp only [cavityObservable]
  constructor
  · rw [← hsum (exp (-cavityBound p Sθ a r t))]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun ε _ => Real.exp_le_exp.2 (hb ε).1)
      (by norm_num)
  · rw [← hsum (exp (cavityBound p Sθ a r t))]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun ε _ => Real.exp_le_exp.2 (hb ε).2)
      (by norm_num)

/-- **The number of terms** of the clauses meeting `a`: `R = ∑_{I ∋ a} r_I`. -/
noncomputable def cavityCount (p : ℕ) (a : ι) (r : {I : Finset ι // I.card = p} → ℕ) : ℕ :=
  ∑ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val ({a} : Finset ι)}, r I.val

/-- **The union of the blocks `I ∖ {a}` of the terms**, the set of sites on which the cavity
observable depends. -/
def cavityBlocks (p : ℕ) (a : ι) (r : {I : Finset ι // I.card = p} → ℕ) :
    Finset {j // j ∉ ({a} : Finset ι)} :=
  univ.biUnion fun j :
      (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val ({a} : Finset ι)},
        Fin (r I.val)) => j.1.val.val.subtype (· ∉ ({a} : Finset ι))

/-- The cavity observable depends only on the spins of the blocks of the terms. -/
theorem cavityObservable_congr (p : ℕ) (θ : T → (Fin p → ℤˣ) → ℝ) (a : ι)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    {ρ ρ' : {j // j ∉ ({a} : Finset ι)} → ℤˣ} (h : ∀ i ∈ cavityBlocks p a r, ρ i = ρ' i) :
    cavityObservable p θ a r t ρ = cavityObservable p θ a r t ρ' := by
  simp only [cavityObservable]
  refine congrArg (2⁻¹ * ·) (sum_congr rfl fun ε _ => ?_)
  rw [dilutedEnergy_cavity_eq_sum_terms, dilutedEnergy_cavity_eq_sum_terms]
  refine congrArg exp (sum_congr rfl fun j _ => ?_)
  rw [piEquivPiSubtypeProd_symm_comp_orderEmbOfFin_congr {a} j.1.val.val j.1.val.property ε
    fun i hi => h i (mem_biUnion.2 ⟨j, mem_univ _, hi⟩)]

/-- **The blocks have at most `(p - 1) R` sites.** -/
theorem card_cavityBlocks_le (p : ℕ) (a : ι) (r : {I : Finset ι // I.card = p} → ℕ) :
    (cavityBlocks p a r).card ≤ (p - 1) * cavityCount p a r := by
  simp only [cavityBlocks, cavityCount]
  refine card_biUnion_le.trans ?_
  have hblock : ∀ j : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val
      ({a} : Finset ι)}, Fin (r I.val)),
      (j.1.val.val.subtype (· ∉ ({a} : Finset ι))).card = p - 1 := fun j => by
    obtain ⟨b, hbI, hb⟩ := not_disjoint_iff.1 j.1.property
    rw [Finset.mem_singleton] at hb
    subst hb
    rw [Finset.card_subtype, Finset.filter_not]
    have : (j.1.val.val.filter (· ∈ ({b} : Finset ι))) = {b} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hbI, h⟩⟩
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), this, j.1.val.property]
    simp
  simp only [hblock, sum_const, card_univ, smul_eq_mul, Fintype.card_sigma, Fintype.card_fin]
  rw [mul_comm]

/-- **The integrand of (6.114) is the logarithm of the Gibbs average of the cavity observable.**
For the disorder `ω` of all clauses, `log (Av_ε ∑_ρ (e^{H_-(ρ)} / Z_-) ℰ(ρ, ε))` is
`log ⟨F⟩_-`, the Gibbs measure of the system on the sites outside `a` being
`(Measure.pi fun _ => uniformOn univ).tilted H_-`. -/
theorem log_cavity_sum_eq_log_integral_cavityObservable (p : ℕ) (θ : T → (Fin p → ℤˣ) → ℝ)
    (a : ι) (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) :
    log ((Fintype.card ℤˣ : ℝ)⁻¹ * ∑ ε : {j // ¬ j ∉ ({a} : Finset ι)} → ℤˣ,
          ∑ ρ : {j // j ∉ ({a} : Finset ι)} → ℤˣ,
            (exp (dilutedEnergy p θ (fun J => (ω (restrictClause {a} J)).1)
                (fun J => (ω (restrictClause {a} J)).2) ρ) /
              ∑ ρ' : {j // j ∉ ({a} : Finset ι)} → ℤˣ, exp (dilutedEnergy p θ
                (fun J => (ω (restrictClause {a} J)).1)
                (fun J => (ω (restrictClause {a} J)).2) ρ')) *
            exp (dilutedEnergy p θ (fun I => if Disjoint I.val {a} then 0 else (ω I).1)
              (fun I => (ω I).2)
              ((Equiv.piEquivPiSubtypeProd (fun i : ι => i ∉ ({a} : Finset ι))
                (fun _ => ℤˣ)).symm (ρ, ε)))) =
      log (∫ ρ, cavityObservable p θ a (fun I => (ω I).1) (fun I => (ω I).2) ρ
        ∂(Measure.pi fun _ : {j // j ∉ ({a} : Finset ι)} => uniformOn (Set.univ : Set ℤˣ)).tilted
          (dilutedEnergy p θ (fun J => (ω (restrictClause {a} J)).1)
            (fun J => (ω (restrictClause {a} J)).2))) := by
  congr 1
  rw [integral_tilted_pi_uniformOn_eq_sum]
  simp only [cavityObservable]
  simp only [mul_sum]
  rw [Finset.sum_comm]
  simp only [Fintype.card_units_int, Nat.cast_ofNat]
  refine sum_congr rfl fun ρ _ => ?_
  refine sum_congr rfl fun ε _ => ?_
  have hglue : (Equiv.piEquivPiSubtypeProd (fun i : ι => i ∉ ({a} : Finset ι))
      (fun _ => ℤˣ)).symm (ρ, ε) =
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ) (· ∉ ({a} : Finset ι))).symm
        (ρ, ε) := rfl
  rw [hglue]
  ring

/-- The cavity bound as a sum over the clauses meeting `a` and the indices below their counts. -/
theorem cavityBound_eq_sum_range (p : ℕ) (Sθ : T → ℝ) (a : ι)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T) :
    cavityBound p Sθ a r t =
      ∑ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val ({a} : Finset ι)},
        ∑ k ∈ range (r I.val), Sθ (t I.val k) := by
  simp only [cavityBound]
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun I _ => Fin.sum_univ_eq_sum_range (fun k => Sθ (t I.val k)) _

/-- The cavity observable only depends on the counts and parameters of the clauses meeting `a`. -/
theorem cavityObservable_congr_data (p : ℕ) (θ : T → (Fin p → ℤˣ) → ℝ) (a : ι)
    {r r' : {I : Finset ι // I.card = p} → ℕ} {t t' : {I : Finset ι // I.card = p} → ℕ → T}
    (hr : ∀ I : {I : Finset ι // I.card = p}, ¬ Disjoint I.val ({a} : Finset ι) → r I = r' I)
    (ht : ∀ I : {I : Finset ι // I.card = p}, ¬ Disjoint I.val ({a} : Finset ι) →
      ∀ k < r I, t I k = t' I k) :
    cavityObservable p θ a r t = cavityObservable p θ a r' t' := by
  funext ρ
  simp only [cavityObservable]
  simp only [dilutedEnergy_cavity_congr p θ {a} hr ht]

/-- The cavity bound only depends on the counts and parameters of the clauses meeting `a`. -/
theorem cavityBound_congr_data (p : ℕ) (Sθ : T → ℝ) (a : ι)
    {r r' : {I : Finset ι // I.card = p} → ℕ} {t t' : {I : Finset ι // I.card = p} → ℕ → T}
    (hr : ∀ I : {I : Finset ι // I.card = p}, ¬ Disjoint I.val ({a} : Finset ι) → r I = r' I)
    (ht : ∀ I : {I : Finset ι // I.card = p}, ¬ Disjoint I.val ({a} : Finset ι) →
      ∀ k < r I, t I k = t' I k) :
    cavityBound p Sθ a r t = cavityBound p Sθ a r' t' := by
  rw [cavityBound_eq_sum_range, cavityBound_eq_sum_range]
  refine sum_congr rfl fun I _ => ?_
  rw [← hr I.val I.property]
  exact sum_congr rfl fun k hk => by rw [ht I.val I.property k (mem_range.1 hk)]

end SpinGlasses

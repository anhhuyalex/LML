/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Function.MonotoneCoupling
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.WeakLimit
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.Identities
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Algebra.Star.Real

/-!
# Synchronization of two overlaps

Consider an exchangeable array of pairs `(R l l', T l l')`, and suppose that the array of the pairs
satisfies the Ghirlanda–Guerra identities. If `R` and `T` are positive semidefinite with a bounded
diagonal, then `R`, `T` and `R + T` satisfy the identities, so all three are ultrametric. This is
only possible if the two overlaps are ordered: for two independent copies `(r, t)` and `(r', t')` of
`(R 0 1, T 0 1)` the event `r < r'`, `t' < t` has probability zero. So `(R 0 1, T 0 1)` has the law
of the pair of the two quantile functions at one uniform point.

## Main results

* `ProbabilityTheory.GhirlandaGuerra.ae_prod_not_crossing`: the two overlaps are ordered.
* `ProbabilityTheory.GhirlandaGuerra.map_prodMk_eq_of_monotoneOn`: the law of `(R 0 1, T 0 1)` is
  the law of `(p u, t u)` for any two monotone functions `p`, `t` with the laws of `R 0 1` and
  `T 0 1`.

## References

* [D. Panchenko, *The free energy in a multi-species Sherrington-Kirkpatrick model*, Ann. Probab.,
  2015], Section 4.
* OpenAI, *The free energy of the Ising random perceptron*, 2026, Lemma 5.6.
-/

@[expose] public section

open MeasureTheory Finset

namespace ProbabilityTheory

variable {μ : Measure (ℕ → ℕ → ℝ × ℝ)}

/-- Two symmetric arrays `R` and `T` such that `R`, `T` and `R + T` are ultrametric are ordered
along every row. -/
private theorem not_crossing_of_ultrametric {R T : ℕ → ℕ → ℝ} (hR : ∀ l l', R l l' = R l' l)
    (hT : ∀ l l', T l l' = T l' l)
    (h1 : ∀ l₁ l₂ l₃, l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ → min (R l₁ l₃) (R l₂ l₃) ≤ R l₁ l₂)
    (h2 : ∀ l₁ l₂ l₃, l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ → min (T l₁ l₃) (T l₂ l₃) ≤ T l₁ l₂)
    (h3 : ∀ l₁ l₂ l₃, l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ →
      min (R l₁ l₃ + T l₁ l₃) (R l₂ l₃ + T l₂ l₃) ≤ R l₁ l₂ + T l₁ l₂) :
    ¬(R 0 1 < R 0 2 ∧ T 0 2 < T 0 1) := by
  rintro ⟨hr, ht⟩
  have a1 := h1 0 1 2 (by decide) (by decide) (by decide)
  have a2 := h2 0 2 1 (by decide) (by decide) (by decide)
  have a3 := h3 1 2 0 (by decide) (by decide) (by decide)
  rw [hT 2 1] at a2
  rw [hR 1 0, hR 2 0, hT 1 0, hT 2 0] at a3
  rcases min_le_iff.1 a1 with h | h
  · linarith
  rcases min_le_iff.1 a2 with h' | h'
  · linarith
  rcases min_le_iff.1 a3 with h'' | h'' <;> linarith

/-- **Synchronization** (Panchenko; Lemma 5.6 of the perceptron paper). Let the law `μ` of an
exchangeable array of pairs `(R l l', T l l')` satisfy the Ghirlanda–Guerra identities, where `R`
and `T` are positive semidefinite arrays with a bounded diagonal. Then two independent points with
the law of `(R 0 1, T 0 1)` almost surely do not cross. -/
theorem GhirlandaGuerra.ae_prod_not_crossing [IsProbabilityMeasure μ] (h : GhirlandaGuerra μ)
    (hexch : ∀ e : Equiv.Perm ℕ, {l | e l ≠ l}.Finite → μ.map (fun B l l' => B (e l) (e l')) = μ)
    (hpsd : ∀ᵐ B ∂μ, (Matrix.of fun l l' => (B l l').1).PosSemidef ∧
      (Matrix.of fun l l' => (B l l').2).PosSemidef)
    {C : ℝ} (hC : ∀ᵐ B ∂μ, (B 0 0).1 ≤ C ∧ (B 0 0).2 ≤ C) :
    ∀ᵐ z ∂(μ.map fun B => B 0 1).prod (μ.map fun B => B 0 1),
      ¬(z.1.1 < z.2.1 ∧ z.2.2 < z.1.2) := by
  -- every function of the pair with a positive semidefinite array gives an ultrametric array
  have hult : ∀ (κ : ℝ × ℝ → ℝ) (C' : ℝ), Measurable κ →
      (∀ᵐ B ∂μ, (Matrix.of fun l l' => κ (B l l')).PosSemidef) → (∀ᵐ B ∂μ, κ (B 0 0) ≤ C') →
      ∀ᵐ B ∂μ, ∀ l₁ l₂ l₃, l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ →
        min (κ (B l₁ l₃)) (κ (B l₂ l₃)) ≤ κ (B l₁ l₂) := fun κ C' hκ h1 h2 => by
    have hm : Measurable fun (B : ℕ → ℕ → ℝ × ℝ) l l' => κ (B l l') := by fun_prop
    have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hm.aemeasurable).2 inferInstance
    have hp : Measurable fun (B : ℕ → ℕ → ℝ × ℝ) (n : ℕ) => B n := by fun_prop
    refine ae_of_ae_map hm.aemeasurable ((h.map hκ).ae_min_le_of_exchangeable (C := C')
      (fun e he => ?_) ?_ ?_)
    · rw [Measure.map_map (by fun_prop) hm]
      conv_rhs => rw [← hexch e he, Measure.map_map hm (by fun_prop)]
      rfl
    · exact (ae_map_iff hm.aemeasurable (isClosed_setOfPred_posSemidef (n := ℕ)
        (R := ℝ)).measurableSet).2 h1
    · exact (ae_map_iff hm.aemeasurable (measurableSet_le (by fun_prop) (by fun_prop))).2 h2
  have hcross : ∀ᵐ B ∂μ, ¬((B 0 1).1 < (B 0 2).1 ∧ (B 0 2).2 < (B 0 1).2) := by
    filter_upwards [hpsd, hult Prod.fst C measurable_fst (hpsd.mono fun _ h => h.1)
        (hC.mono fun B hB => hB.1), hult Prod.snd C measurable_snd (hpsd.mono fun _ h => h.2)
        (hC.mono fun B hB => hB.2), hult (fun x => x.1 + x.2) (C + C) (by fun_prop)
        (hpsd.mono fun B hB => hB.1.add hB.2) (hC.mono fun B hB => add_le_add hB.1 hB.2)]
      with B hB h1 h2 h3
    exact not_crossing_of_ultrametric (R := fun l l' => (B l l').1) (T := fun l l' => (B l l').2)
      (fun l l' => by simpa using hB.1.isHermitian.apply l' l)
      (fun l l' => by simpa using hB.2.isHermitian.apply l' l) h1 h2 h3
  -- the product of two copies of the law is at most twice the law of `(B 0 1, B 0 2)`
  have hS : MeasurableSet {z : (ℝ × ℝ) × ℝ × ℝ | z.1.1 < z.2.1 ∧ z.2.2 < z.1.2} :=
    (measurableSet_lt measurable_fst.fst measurable_snd.fst).inter
      (measurableSet_lt measurable_snd.snd measurable_fst.snd)
  have hle : (μ.map fun B => B 0 1).prod (μ.map fun B => B 0 1) ≤
      (2 : ENNReal) • μ.map fun B => (B 0 1, B 0 2) := by
    have hT : Measurable fun x : ({p : Fin 2 × Fin 2 // p.1 ≠ p.2} → ℝ × ℝ) =>
      x ⟨(0, 1), by decide⟩ := by fun_prop
    have hT2 := hT.prodMap (measurable_id (α := ℝ × ℝ))
    have h := Measure.map_mono ((Measure.le_add_right le_rfl).trans_eq (h 2 0).symm) hT2
    rw [Measure.map_smul _ hT2.aemeasurable, Measure.map_map hT2 (by fun_prop)] at h
    refine le_of_eq_of_le ?_ h
    rw [← Measure.map_prod_map _ _ hT measurable_id, Measure.map_map hT (by fun_prop),
      Measure.map_id]
    rfl
  refine ae_iff.2 (le_antisymm ((hle _).trans ?_) zero_le)
  simp only [not_not, smul_apply, smul_eq_mul]
  rw [Measure.map_apply (by fun_prop) hS]
  exact (mul_eq_zero.2 (.inr (ae_iff.1 hcross |>.symm ▸ by simp))).le

/-- **Synchronization, in terms of quantiles.** In the situation of
`GhirlandaGuerra.ae_prod_not_crossing`, let `p` and `t` be monotone functions on a set of full
measure for `ρ`, with the laws of `R 0 1` and `T 0 1`. Then `(R 0 1, T 0 1)` has the law of
`u ↦ (p u, t u)`. The main example is the pair of the quantile functions on `(0, 1)`. -/
theorem GhirlandaGuerra.map_prodMk_eq_of_monotoneOn [IsProbabilityMeasure μ] (h : GhirlandaGuerra μ)
    (hexch : ∀ e : Equiv.Perm ℕ, {l | e l ≠ l}.Finite → μ.map (fun B l l' => B (e l) (e l')) = μ)
    (hpsd : ∀ᵐ B ∂μ, (Matrix.of fun l l' => (B l l').1).PosSemidef ∧
      (Matrix.of fun l l' => (B l l').2).PosSemidef)
    {C : ℝ} (hC : ∀ᵐ B ∂μ, (B 0 0).1 ≤ C ∧ (B 0 0).2 ≤ C) {S : Type*} [MeasurableSpace S]
    [LinearOrder S] {ρ : Measure S} {p t : S → ℝ} (hp : AEMeasurable p ρ) (ht : AEMeasurable t ρ)
    {s : Set S} (hs : ∀ᵐ u ∂ρ, u ∈ s) (hpm : MonotoneOn p s) (htm : MonotoneOn t s)
    (h1 : ρ.map p = μ.map fun B => (B 0 1).1) (h2 : ρ.map t = μ.map fun B => (B 0 1).2) :
    ρ.map (fun u => (p u, t u)) = μ.map fun B => B 0 1 :=
  MeasureTheory.map_prodMk_eq_of_monotoneOn (h.ae_prod_not_crossing hexch hpsd hC) hp ht hs hpm htm
    (h1.trans (Measure.map_map measurable_fst (by fun_prop)).symm)
    (h2.trans (Measure.map_map measurable_snd (by fun_prop)).symm)

end ProbabilityTheory

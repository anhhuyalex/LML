/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.GibbsLocalObservable
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityObservable
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricSolution
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.PropertyC
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricCost
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostLipschitzOn

/-!
# The cavity term of Lemma 6.4.9 for fixed clauses meeting the removed site

For fixed counts `r` and parameters `t` of the clauses meeting `a`, let `F` be the cavity
observable, `K` the union of the blocks of the terms (`|K| ≤ (p - 1) R`), `s` the sum of `S_θ`
over the terms. For the system of the other `N - 1` sites, rate `γ_- = γ (N - p) / (N - 1)`, the
Gibbs average `E log ⟨F⟩_-` is within
`e^{2s} (2 |K| (|K| + 1) K₀ + 2 K₁ |K|³ + 8 |K| γ (p - 1)) / (N - 1)`
of `∫ log ⟨F⟩_y dμ_γ^{⊗(N-1)}(y)`: (6.113) by Property `C` and Theorem 6.4.1 for `|K|` sites with
the fixed point `μ_-` of `T_{γ_-}`, then Lemma 6.3.4 to pass from `μ_-` to `μ_γ`
(`|γ - γ_-| = γ (p - 1) / (N - 1)`).

## Main declaration

* `SpinGlasses.abs_integral_log_cavity_sub_le`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.4, (6.115).
-/

@[expose] public section

open TauCeti

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

variable {T : Type*} [MeasurableSpace T] {q : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι]

/-- **(6.115) for fixed clauses meeting `a`, up to the identification of the law of the terms.**
Let `F` be the cavity observable of the counts `r` and parameters `t`, `K` the union of the blocks
of its terms, `s` its bound, `k = |K|`. Under Property `C` for the system of `N' = N - 1` sites
outside `a`, Theorem 6.4.1 for `k` sites at rate `γ_-` (`hcost`, `K₁ k³ / N'`), fixed points `μm`,
`μ` of `T_{γ_-}`, `T_γ` on `[-1, 1]` and (6.52), the Gibbs average `E log ⟨F⟩_-` is within
`e^{2s} (2 k (k + 1) K₀ + 2 K₁ k³) / N' + 8 e^{2s} k |γ - γ_-|` of `∫ log ⟨F⟩_y dμ^{⊗}(y)`. -/
theorem abs_integral_log_cavity_sub_le {a : ι} [Nonempty {j // j ∉ ({a} : Finset ι)}]
    {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] (hθm : Measurable (Function.uncurry θ))
    {Sθ : T → ℝ} (hSm : Measurable Sθ) (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (hU2 : Integrable (fun t => Sθ t * Real.exp (2 * Sθ t)) ν)
    {γ γm : ℝ≥0} (h632 : 4 * γ * (q + 1) * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν ≤ 1)
    (h632m : 4 * γm * (q + 1) * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν ≤ 1)
    {γ₀ K₀ K₁ : ℝ} (hγm : (γm : ℝ) ≤ γ₀)
    (hC : DilutedPropertyC.{0, 0} (q + 1) θ ν (uniformOn (Set.univ : Set ℤˣ))
      (Fintype.card {j // j ∉ ({a} : Finset ι)}) γ₀ K₀ K₀)
    (lam : ℝ≥0) (hlam : (lam : ℝ) * ((Fintype.card {j // j ∉ ({a} : Finset ι)} : ℕ) - 1).choose q =
      γm)
    (hcost : ∀ k : ℕ, replicaSymmetricCost θ ν γm (Fintype.card {j // j ∉ ({a} : Finset ι)}) k ≤
      K₁ * (k : ℝ) ^ 3 / Fintype.card {j // j ∉ ({a} : Finset ι)})
    {μm μ : Measure ℝ} [IsProbabilityMeasure μm] [IsProbabilityMeasure μ]
    (hμm : μm (Set.Icc (-1 : ℝ) 1) = 1) (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1)
    (hfixm : dilutedFieldOperator θ ν γm μm = μm) (hfix : dilutedFieldOperator θ ν γ μ = μ)
    (r : {I : Finset ι // I.card = q + 1} → ℕ) (t : {I : Finset ι // I.card = q + 1} → ℕ → T) :
    |∫ ω₀, log (∫ ρ, cavityObservable (q + 1) θ a r t ρ ∂(Measure.pi fun _ :
          {j // j ∉ ({a} : Finset ι)} => uniformOn (Set.univ : Set ℤˣ)).tilted
          (dilutedEnergy (q + 1) θ (fun J => (ω₀ J).1) (fun J => (ω₀ J).2)))
        ∂Measure.pi (fun _ : {J : Finset {j // j ∉ ({a} : Finset ι)} // J.card = q + 1} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) -
      ∫ y : {j // j ∉ ({a} : Finset ι)} → ℝ, log (∑ ρ : {j // j ∉ ({a} : Finset ι)} → ℤˣ,
          (∏ i, (1 + y i * ((ρ i : ℤ) : ℝ)) / 2) * cavityObservable (q + 1) θ a r t ρ)
        ∂Measure.pi (fun _ : {j // j ∉ ({a} : Finset ι)} => μ)| ≤
      exp (2 * cavityBound (q + 1) Sθ a r t) *
        ((2 * (cavityBlocks (q + 1) a r).card * ((cavityBlocks (q + 1) a r).card + 1) * K₀ +
            2 * K₁ * ((cavityBlocks (q + 1) a r).card : ℝ) ^ 3) /
          Fintype.card {j // j ∉ ({a} : Finset ι)} +
          8 * (cavityBlocks (q + 1) a r).card * |(γ : ℝ) - γm|) := by
  set ι' := {j // j ∉ ({a} : Finset ι)} with hι'
  set K := cavityBlocks (q + 1) a r with hK
  set s := cavityBound (q + 1) Sθ a r t with hs
  set F := cavityObservable (q + 1) θ a r t with hF
  set N' := Fintype.card ι' with hN'
  have hbd := fun ρ => exp_neg_cavityBound_le_cavityObservable (q + 1) hθ a r t ρ
  have hloc : ∀ ρ ρ' : ι' → ℤˣ, (∀ i ∈ K, ρ i = ρ' i) → F ρ = F ρ' := fun ρ ρ' h =>
    cavityObservable_congr (q + 1) θ a r t h
  have hlam' : (lam : ℝ) * (N' - 1).choose q ≤ γ₀ := hlam.trans_le hγm
  -- the Gibbs average against the product of `μm`
  have hcm : (transportCost (fun z : (ι' → ℝ) × (ι' → ℝ) => ∑ i ∈ K, edist (z.1 i) (z.2 i))
      (magnetizationLaw q (ι := ι') θ ν lam) (Measure.pi fun _ : ι' => μm)).toReal ≤
      K₁ * (K.card : ℝ) ^ 3 / N' :=
    (toReal_transportCost_le_replicaSymmetricCost hθm rfl hlam le_rfl hμm hfixm).trans
      (hcost K.card)
  set A : ℝ := ∫ ω₀, log (∫ ρ, F ρ ∂(Measure.pi fun _ : ι' =>
      uniformOn (Set.univ : Set ℤˣ)).tilted (dilutedEnergy (q + 1) θ (fun J => (ω₀ J).1)
        (fun J => (ω₀ J).2))) ∂Measure.pi (fun _ : {J : Finset ι' // J.card = q + 1} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) with hA
  set B : ℝ := ∫ y : ι' → ℝ, log (∑ ρ : ι' → ℤˣ, (∏ i, (1 + y i * ((ρ i : ℤ) : ℝ)) / 2) * F ρ)
      ∂Measure.pi (fun _ : ι' => μm) with hB
  set C : ℝ := ∫ y : ι' → ℝ, log (∑ ρ : ι' → ℤˣ, (∏ i, (1 + y i * ((ρ i : ℤ) : ℝ)) / 2) * F ρ)
      ∂Measure.pi (fun _ : ι' => μ) with hCdef
  have h1 := abs_integral_log_gibbs_sub_le hC hθm hθ rfl lam hlam' K hloc (fun ρ => (hbd ρ).1)
    (fun ρ => (hbd ρ).2) hμm hcm
  -- from `μm` to `μ`
  have hcμ := transportCost_fixedPoints_le_abs hθm hθ hSm ν γm γ hU2 h632m h632 hμm hμ hfixm hfix
  have hc₂ : transportCost (fun z : (ι' → ℝ) × (ι' → ℝ) => ∑ i ∈ K, edist (z.1 i) (z.2 i))
      (Measure.pi fun _ : ι' => μm) (Measure.pi fun _ : ι' => μ) ≤
      ENNReal.ofReal (K.card * (4 * |(γm : ℝ) - γ|)) := by
    refine (transportCost_pi_finset_le K (fun _ : ι' => μm) (fun _ : ι' => μ)).trans ?_
    calc ∑ i ∈ K, transportCost (fun z : ℝ × ℝ => edist z.1 z.2) μm μ ≤
        ∑ _i ∈ K, 4 * ENNReal.ofReal |(γm : ℝ) - γ| := sum_le_sum fun _ _ => hcμ
      _ = ENNReal.ofReal (K.card * (4 * |(γm : ℝ) - γ|)) := by
        simp [ENNReal.ofReal_mul]
  have hbox : ∀ (m : Measure ℝ) [IsProbabilityMeasure m], m (Set.Icc (-1 : ℝ) 1) = 1 →
      ∀ᵐ x ∂(Measure.pi fun _ : ι' => m), ∀ i, |x i| ≤ 1 := fun m _ hm => by
    rw [ae_all_iff]
    intro i
    have : ∀ᵐ x ∂m, |x| ≤ 1 :=
      (ae_iff.2 ((prob_compl_eq_zero_iff measurableSet_Icc).2 hm)).mono fun x hx => abs_le.2 hx
    exact (measurePreserving_eval (fun _ : ι' => m) i).quasiMeasurePreserving.ae
      (p := fun x : ℝ => |x| ≤ 1) this
  have h2 := abs_integral_log_average_sub_le_of_transportCost K hloc (fun ρ => (hbd ρ).1)
    (fun ρ => (hbd ρ).2) (hbox μm hμm) (hbox μ hμ) hc₂ (by positivity)
  have h3 : |A - C| ≤ |A - B| + |B - C| := abs_sub_le A B C
  have h4 : |A - B| + |B - C| ≤ _ := add_le_add h1 h2
  refine h3.trans (h4.trans (le_of_eq ?_))
  rw [abs_sub_comm (γm : ℝ) γ]
  ring

end SpinGlasses

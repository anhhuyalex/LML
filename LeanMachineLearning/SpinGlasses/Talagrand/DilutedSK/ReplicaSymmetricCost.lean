/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesMixtureCoupling
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.FunctionalOrderParameter

/-!
# The law of the magnetizations and the quantity `D(N, k, γ₀)` of Theorem 6.4.1

`magnetizationLaw` is the law `𝓛(⟨σ_1⟩, …, ⟨σ_N⟩)` of the magnetizations of the diluted system, and
`replicaSymmetricCost γ N k` is the supremum of the `ℓ¹` transport cost (6.68) between the law of
the magnetizations on a set of at most `k` sites and `μ_γ^{⊗k}` (Talagrand's (6.69), without the
supremum over `γ ≤ γ₀`, which is taken by the induction). It is a supremum over *all* sets of at
most `k` sites (and all site types), so it is monotone in `k` and no site-exchangeability of the
law of the magnetizations is needed to compare different sets.

## Main declarations

* `SpinGlasses.magnetizationLaw`.
* `SpinGlasses.replicaSymmetricCost`: the supremum.
* `SpinGlasses.transportCost_magnetizationLaw_le`: the trivial bound `2 |A|`.
* `SpinGlasses.toReal_transportCost_le_replicaSymmetricCost`: every cost is at most the supremum.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], (6.68), (6.69), Theorem 6.4.1.
-/

@[expose] public section

open TauCeti

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SpinGlasses

variable {T : Type*} [MeasurableSpace T]

/-- **The law of the magnetizations `(⟨σ_i⟩)_i`** of the diluted system on the sites `ι`, with
clauses of `q + 1` sites, i.i.d. clause laws `Po(lam) ⊗ ν^ℕ`. -/
noncomputable def magnetizationLaw (q : ℕ) {ι : Type*} [Fintype ι] [LinearOrder ι]
    (θ : T → (Fin (q + 1) → ℤˣ) → ℝ) (ν : Measure T) (lam : ℝ≥0) : Measure (ι → ℝ) :=
  (dilutedDisorder ι (q + 1) ν lam).map
    fun ω i => ∫ σ, ((σ i : ℤ) : ℝ) ∂(Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
      (dilutedEnergy (q + 1) θ (fun I => (ω I).1) (fun I => (ω I).2))

section Basic

variable {q : ℕ} {ι : Type*} [Fintype ι] [LinearOrder ι] {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}

/-- The magnetizations are measurable in the disorder. -/
theorem measurable_magnetizations (hθm : Measurable (Function.uncurry θ)) :
    Measurable fun ω : {I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T) => fun i : ι =>
      ∫ σ, ((σ i : ℤ) : ℝ) ∂(Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
        (dilutedEnergy (q + 1) θ (fun I => (ω I).1) (fun I => (ω I).2)) :=
  measurable_pi_iff.2 fun i => measurable_integral_tilted_dilutedEnergy (q + 1) hθm
    (f := fun σ => ((σ i : ℤ) : ℝ)) (measurable_of_finite _) _

/-- The law of the magnetizations is a probability measure. -/
theorem isProbabilityMeasure_magnetizationLaw (hθm : Measurable (Function.uncurry θ))
    (ν : Measure T) [IsProbabilityMeasure ν] (lam : ℝ≥0) :
    IsProbabilityMeasure (magnetizationLaw q (ι := ι) θ ν lam) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_magnetizations hθm).aemeasurable).2
    inferInstance

/-- The magnetizations lie in `[-1, 1]`. -/
theorem ae_magnetizationLaw_mem_Icc (hθm : Measurable (Function.uncurry θ)) (ν : Measure T)
    (lam : ℝ≥0) : ∀ᵐ m ∂magnetizationLaw q (ι := ι) θ ν lam, ∀ i, m i ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := (ae_map_iff (measurable_magnetizations (ι := ι) hθm).aemeasurable
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc)).2 (ae_of_all (dilutedDisorder ι (q + 1) ν
      lam) fun ω => Set.mem_univ_pi.2 fun i =>
        abs_le.1 (abs_integral_tilted_dilutedEnergy_le_one (q + 1) (θ := θ) ω i))
  exact h.mono fun _ hm => Set.mem_univ_pi.1 hm

/-- The cost of the magnetizations on a set `A` of sites is at most `2 |A|`. -/
theorem transportCost_magnetizationLaw_le (hθm : Measurable (Function.uncurry θ))
    (ν : Measure T) [IsProbabilityMeasure ν] (lam : ℝ≥0) (A : Finset ι) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) :
    transportCost (fun z : (ι → ℝ) × (ι → ℝ) => ∑ i ∈ A, edist (z.1 i) (z.2 i))
      (magnetizationLaw q (ι := ι) θ ν lam) (Measure.pi fun _ : ι => μ) ≤ 2 * A.card := by
  have := isProbabilityMeasure_magnetizationLaw (ι := ι) hθm ν lam
  refine (transportCost_le_lintegral (π := (magnetizationLaw q (ι := ι) θ ν lam).prod
    (Measure.pi fun _ : ι => μ)) ⟨Measure.fst_prod, Measure.snd_prod⟩ _).trans ?_
  have h1 : ∀ᵐ x ∂(magnetizationLaw q (ι := ι) θ ν lam), x ∈ Set.univ.pi fun _ : ι =>
      Set.Icc (-1 : ℝ) 1 :=
    (ae_magnetizationLaw_mem_Icc hθm ν lam).mono fun _ h => Set.mem_univ_pi.2 h
  have h2 : ∀ᵐ y ∂(Measure.pi fun _ : ι => μ), y ∈ Set.univ.pi fun _ : ι => Set.Icc (-1 : ℝ) 1 :=
    (Measure.ae_forall_pi_of_ae μ ((mem_ae_iff_prob_eq_one measurableSet_Icc).2 hμ)).mono
      fun _ h => Set.mem_univ_pi.2 h
  have a1 : ∀ᵐ z ∂((magnetizationLaw q (ι := ι) θ ν lam).prod (Measure.pi fun _ : ι => μ)),
      z.1 ∈ Set.univ.pi fun _ : ι => Set.Icc (-1 : ℝ) 1 := by
    refine ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable ?_
    change ∀ᵐ x ∂((magnetizationLaw q (ι := ι) θ ν lam).prod (Measure.pi fun _ : ι => μ)).fst, _
    rwa [Measure.fst_prod]
  have a2 : ∀ᵐ z ∂((magnetizationLaw q (ι := ι) θ ν lam).prod (Measure.pi fun _ : ι => μ)),
      z.2 ∈ Set.univ.pi fun _ : ι => Set.Icc (-1 : ℝ) 1 := by
    refine ae_of_ae_map (f := Prod.snd) measurable_snd.aemeasurable ?_
    change ∀ᵐ x ∂((magnetizationLaw q (ι := ι) θ ν lam).prod (Measure.pi fun _ : ι => μ)).snd, _
    rwa [Measure.snd_prod]
  have h3 : ∀ᵐ z ∂((magnetizationLaw q (ι := ι) θ ν lam).prod (Measure.pi fun _ : ι => μ)),
      ∑ i ∈ A, edist (z.1 i) (z.2 i) ≤ 2 * A.card := by
    filter_upwards [a1, a2] with z hz1 hz2
    calc ∑ i ∈ A, edist (z.1 i) (z.2 i) ≤ ∑ _i ∈ A, (2 : ℝ≥0∞) := Finset.sum_le_sum fun i _ => by
          have h1 := Set.mem_univ_pi.1 hz1 i
          have h2 := Set.mem_univ_pi.1 hz2 i
          rw [edist_dist, Real.dist_eq]
          calc ENNReal.ofReal |z.1 i - z.2 i| ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (by
                rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
            _ = 2 := by simp
      _ = 2 * A.card := by simp [mul_comm]
  calc ∫⁻ z, ∑ i ∈ A, edist (z.1 i) (z.2 i) ∂((magnetizationLaw q (ι := ι) θ ν lam).prod
        (Measure.pi fun _ : ι => μ))
      ≤ ∫⁻ _z, 2 * (A.card : ℝ≥0∞) ∂((magnetizationLaw q (ι := ι) θ ν lam).prod
        (Measure.pi fun _ : ι => μ)) := lintegral_mono_ae h3
    _ = 2 * A.card := by simp

end Basic

section Cost

variable {q : ℕ} (θ : T → (Fin (q + 1) → ℤˣ) → ℝ) (ν : Measure T)

/-- **The quantity `c γ N k`** behind Talagrand's `D(N, k, γ₀)` (6.69): the supremum, over the
`N`-site systems `ι` of rate `γ` (that is `lam · C(N - 1, q) = γ`), the sets `A` of at most `k`
sites and the fixed points `μ` of `T_γ` among the probability measures on `[-1, 1]`, of the
`ℓ¹` transport cost between the law of the magnetizations `(⟨σ_i⟩)_{i ∈ A}` and `μ^{⊗A}`. -/
noncomputable def replicaSymmetricCost (γ : ℝ≥0) (N k : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ (ι : Type) (_ : Fintype ι) (_ : LinearOrder ι), Fintype.card ι = N ∧
    ∃ lam : ℝ≥0, (lam : ℝ) * (N - 1).choose q = γ ∧ ∃ A : Finset ι, A.card ≤ k ∧
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Icc (-1 : ℝ) 1) = 1 ∧
      dilutedFieldOperator θ ν γ μ = μ ∧
      x = (transportCost (fun z : (ι → ℝ) × (ι → ℝ) => ∑ i ∈ A, edist (z.1 i) (z.2 i))
        (magnetizationLaw q (ι := ι) θ ν lam) (Measure.pi fun _ : ι => μ)).toReal}

variable {θ ν}

/-- `c` is nonnegative. -/
theorem replicaSymmetricCost_nonneg (γ : ℝ≥0) (N k : ℕ) : 0 ≤ replicaSymmetricCost θ ν γ N k := by
  refine Real.sSup_nonneg ?_
  rintro x ⟨ι, _, _, -, lam, -, A, -, μ, -, -, -, rfl⟩
  exact ENNReal.toReal_nonneg

/-- `c γ N k ≤ 2 k`. -/
theorem replicaSymmetricCost_le (hθm : Measurable (Function.uncurry θ)) [IsProbabilityMeasure ν]
    (γ : ℝ≥0) (N k : ℕ) : replicaSymmetricCost θ ν γ N k ≤ 2 * k := by
  refine Real.sSup_le ?_ (by positivity)
  rintro x ⟨ι, _, _, -, lam, -, A, hA, μ, hμp, hμ, -, rfl⟩
  have h := transportCost_magnetizationLaw_le (ι := ι) hθm ν lam A μ hμ
  have hfin : transportCost (fun z : (ι → ℝ) × (ι → ℝ) => ∑ i ∈ A, edist (z.1 i) (z.2 i))
      (magnetizationLaw q (ι := ι) θ ν lam) (Measure.pi fun _ : ι => μ) ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness) h
  have := (ENNReal.toReal_le_toReal hfin (by finiteness)).2 h
  refine this.trans ?_
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hA) (by norm_num)

/-- A cost of a system is at most `c`. -/
theorem toReal_transportCost_le_replicaSymmetricCost (hθm : Measurable (Function.uncurry θ))
    [IsProbabilityMeasure ν] {γ : ℝ≥0} {N k : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι]
    (hN : Fintype.card ι = N) {lam : ℝ≥0} (hlam : (lam : ℝ) * (N - 1).choose q = γ)
    {A : Finset ι} (hA : A.card ≤ k) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) (hfix : dilutedFieldOperator θ ν γ μ = μ) :
    (transportCost (fun z : (ι → ℝ) × (ι → ℝ) => ∑ i ∈ A, edist (z.1 i) (z.2 i))
        (magnetizationLaw q (ι := ι) θ ν lam) (Measure.pi fun _ : ι => μ)).toReal ≤
      replicaSymmetricCost θ ν γ N k := by
  refine le_csSup ⟨2 * k, ?_⟩ ⟨ι, inferInstance, inferInstance, hN, lam, hlam, A, hA, μ,
    inferInstance, hμ, hfix, rfl⟩
  rintro x ⟨ι', _, _, -, lam', -, A', hA', μ', hμp', hμ', -, rfl⟩
  have h := transportCost_magnetizationLaw_le (ι := ι') hθm ν lam' A' μ' hμ'
  have hfin := ne_top_of_le_ne_top (by finiteness) h
  have := (ENNReal.toReal_le_toReal hfin (by finiteness)).2 h
  refine this.trans ?_
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hA') (by norm_num)

/-- `c γ N k` is monotone in `k`. -/
theorem replicaSymmetricCost_mono (hθm : Measurable (Function.uncurry θ)) [IsProbabilityMeasure ν]
    (γ : ℝ≥0) (N : ℕ) {k k' : ℕ} (h : k ≤ k') :
    replicaSymmetricCost θ ν γ N k ≤ replicaSymmetricCost θ ν γ N k' := by
  refine Real.sSup_le ?_ (replicaSymmetricCost_nonneg γ N k')
  rintro x ⟨ι, _, _, hN, lam, hlam, A, hA, μ, hμp, hμ, hfix, rfl⟩
  exact toReal_transportCost_le_replicaSymmetricCost hθm hN hlam (hA.trans h) hμ hfix

end Cost

end SpinGlasses

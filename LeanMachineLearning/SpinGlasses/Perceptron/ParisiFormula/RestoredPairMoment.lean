/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.OverlapLawRounding
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.RandomTreePairMoment
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreshPattern
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.OverlapLawFunctional
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.OverlapLawExistence

/-!
# Restored pair moments at a Ghirlanda–Guerra overlap law

Restore finitely many Gaussian patterns, indexed by `ι`, on a system whose overlap law converges
to a law `Γ` with the Ghirlanda–Guerra identities. The pattern `i` has an independent random type
`t i` with the law `ν`, and the energy `f (t i) (b_i)`. For a bounded family `h` of continuous
functions, the restored pair moment `D(R₁₂) ∏_{i ∈ s} h(t i, b_i(σ¹)) h(t i, b_i(σ²))` is a
continuous function of the array law. At `Γ` it equals `∫ D(x) a(x) ^ |s| dΓ₁₂(x)` for one
nondecreasing `a` with values in `[0, C ^ 2]`, `C = sup |h|`, the same for all weights `D` and sets
`s`. This `a` is an average over the types. So the second moment of the restored covariance is the
one of `a`, for any law of the types; the functions need not be continuous in the type.

This is the restored-moment part of step (b) of the proof of Proposition 6.2 of the Ising
perceptron notes, where all patterns have the same type. The proof rounds `Γ` to finite cascades,
computes the moments on each cascade with the prefix second moment of the transformed marks, extends
it to a monotone step function of the overlap, and passes to the limit with Helly's selection
theorem.

## Main results

* `SpinGlasses.exists_continuousMap_restoredPairMoment`: two replicas.
* `SpinGlasses.exists_continuousMap_restoredVisitMoment`: one replica.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped ENNReal NNReal BoundedContinuousFunction

namespace SpinGlasses

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν] {f : Θ → ℝ → ℝ}

/-- A bound for a weight times a product over the restored patterns. -/
private theorem abs_mul_prod_mul_le {ι : Type*} {s : Finset ι} {x M C : ℝ} {v w : ι → ℝ}
    (hx : |x| ≤ M) (hv : ∀ i, |v i| ≤ C) (hw : ∀ i, |w i| ≤ C) (hC0 : 0 ≤ C) :
    |x * ∏ i ∈ s, v i * w i| ≤ M * (C ^ 2) ^ s.card := by
  refine abs_mul_le_mul_of_abs_le hx (s.abs_prod_le_pow_card fun i _ => ?_)
  rw [abs_mul, sq]
  exact mul_le_mul (hv i) (hw i) (abs_nonneg _) hC0

/-- **Restored pair moments are moments of one monotone function of the overlap.** Let the
functions `f θ` be bounded and Lipschitz, uniformly in the type `θ`, let `ι` index the restored
fields, and let the functions `h θ` be continuous and bounded by `C`.
For every finite set `s ⊆ ι`, bounded continuous weight `D` and replica `b ∈ {0, 1}`, the restored
mean (`IsRestoredMean`) of `D(q(σ⁰, σᵇ)) ∏_{i ∈ s} h(t i, g(σ⁰, i)) h(t i, g(σᵇ, i))` is a
continuous function `Ψ (s, D, b)` of the law of the overlap array.

If `Γ` satisfies the Ghirlanda–Guerra identities and has the diagonal `1`, there is one
nondecreasing `a` with values in `[0, C ^ 2]` such that, for all `s` and `D`,
`Ψ (s, D, 1) Γ = ∫ D(x) a(x) ^ |s|` against the law of `R₁₂` under `Γ`, and
`Ψ (s, D, 0) Γ = D(1) a(1) ^ |s|`.

The paper has one type and `h = f′`. With `b = 1` these are the moments of the restored
covariance `B₁₂`, and with `b = 0` those of its diagonal `B₁₁`; in particular
`a ≤ a(1)` on `[0, 1]`. -/
theorem exists_continuousMap_restoredPairMoment {ι : Type} [Fintype ι]
    [DecidableEq ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {L : ℝ≥0}
    (hfm : Measurable (uncurry f)) (hf : ∀ θ, LipschitzWith L (f θ)) {B : ℝ}
    (hB : ∀ θ x, |f θ x| ≤ B) {h : Θ → ℝ → ℝ} (hhm : Measurable (uncurry h))
    (hh : ∀ θ, Continuous (h θ)) {C : ℝ} (hC : ∀ θ x, |h θ x| ≤ C) :
    ∃ Ψ : Finset ι × (ℝ →ᵇ ℝ) × Fin 2 → C(ProbabilityMeasure (ℕ → ℕ → ℝ), ℝ),
      (∀ s D b, IsRestoredMean ν f
        (fun t p => D (p.1 0 b) * ∏ i ∈ s, h (t i) (p.2 0 i) * h (t i) (p.2 b i))
          (Ψ (s, D, b))) ∧
      ∀ Γ : ProbabilityMeasure (ℕ → ℕ → ℝ),
        IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) →
        ∃ a : ℝ → ℝ, Monotone a ∧ (∀ x, a x ∈ Icc 0 (C ^ 2)) ∧
          ∀ s D, Ψ (s, D, 1) Γ = ∫ x, D x * a x ^ s.card
            ∂(Γ : Measure (ℕ → ℕ → ℝ)).map (fun R => R 0 1) ∧
            Ψ (s, D, 0) Γ = D 1 * a 1 ^ s.card := by
  have habs (u : ℝ →ᵇ ℝ) (x : ℝ) : |u x| ≤ ‖u‖ := u.norm_coe_le_norm x
  obtain ⟨θ₀⟩ := nonempty_of_isProbabilityMeasure ν
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC θ₀ 0)
  have hhi (i : ι) (k : Fin 2) : Measurable
      fun x : (ι → Θ) × (Fin 2 → Fin 2 → ℝ) × (Fin 2 → ι → ℝ) => h (x.1 i) (x.2.2 k i) :=
    hhm.comp (by fun_prop : Measurable
      fun x : (ι → Θ) × (Fin 2 → Fin 2 → ℝ) × (Fin 2 → ι → ℝ) => (x.1 i, x.2.2 k i))
  obtain ⟨Ψ, hΨ, hcas⟩ := exists_continuousMap_integral_tilted_cascade_gaussian (ι := ι) (ν := ν)
    hfm hf hB (R := Fin 2) (J := Finset ι × (ℝ →ᵇ ℝ) × Fin 2)
    (F := fun j t p => j.2.1 (p.1 0 j.2.2) * ∏ i ∈ j.1, h (t i) (p.2 0 i) * h (t i) (p.2 j.2.2 i))
    (fun j => (j.2.1.continuous.measurable.comp (by fun_prop)).mul
      (Finset.measurable_fun_prod _ fun i _ => (hhi i 0).mul (hhi i _))) (fun j t => by fun_prop)
    (fun j => by positivity) fun j t p => abs_mul_prod_mul_le (habs _ _) (fun _ => hC _ _)
      (fun _ => hC _ _) hC0
  refine ⟨Ψ, fun s D b => hΨ (s, D, b), fun Γ hΓ => ?_⟩
  obtain ⟨Γ', hlim, hΓ'⟩ := exists_tendsto_roundedCascade_overlapLaw hΓ
  have hφ (m : ℕ) : ∃ φ : ℝ → ℝ, Monotone φ ∧ (∀ x, φ x ∈ Icc 0 (C ^ 2)) ∧
      ∀ (s : Finset ι) (D : ℝ →ᵇ ℝ), Ψ (s, D, 1) (Γ' m) = ∫ x, D x * φ x ^ s.card
        ∂(roundedCascadeMeasure (Γ.map fun R => R 0 1) m : Measure ℝ) ∧
        Ψ (s, D, 0) (Γ' m) = D 1 * φ 1 ^ s.card := by
    obtain ⟨hΓg, hmap, r, ζ, q, hζ0, hζ1, hmono, hq, hq0, hqr, h01⟩ := hΓ' m
    obtain ⟨G, hGp, hG, hΓeq⟩ := exists_kernel_cascade_of_map_apply_zero_one_eq hζ0 hζ1 hmono
      hq.monotoneOn hq0 (by simpa only [hqr] using hΓg) h01
    obtain ⟨g', hg', heval⟩ := hcas hζ0 hζ1 hmono hq.monotoneOn hq0 G.measurable hG (Γ' m) hΓeq
    obtain ⟨φ, hφ, hφB, hφeq⟩ := exists_monotone_integral_prod_labelLaw_pi_pair_eq
      (volume : Measure unitInterval) (ν := ν) (P := cascadeLaw(ζ)) G.measurable hq
      (H := fun θ x => h θ (g' θ x)) (hhm.comp (measurable_fst.prodMk hg')) (fun θ x => hC θ _) ι
    refine ⟨φ, hφ, hφB, fun s D => ⟨?_, ?_⟩⟩
    · rw [heval, (hφeq D D.continuous.measurable ⟨_, habs D⟩ s).1, ← hΓeq]
      exact congrArg (fun ν : ProbabilityMeasure ℝ => ∫ x, D x * φ x ^ s.card ∂(ν : Measure ℝ))
        hmap
    · rw [heval, (hφeq D D.continuous.measurable ⟨_, habs D⟩ s).2, hqr]
  choose φ hφ hφB hφeq using hφ
  have hsupp : ∀ᵐ x ∂(Γ.map (fun R => R 0 1) : Measure ℝ), x ∈ Icc (0 : ℝ) 1 :=
    (ae_map_iff (Measurable.aemeasurable (by fun_prop)) measurableSet_Icc).2
      hΓ.ae_apply_zero_one_mem_Icc
  obtain ⟨a, ha, haB, hv, θ, hθ, hpt⟩ :=
    exists_monotone_integral_eq_of_tendsto_roundedCascadeMeasure hsupp hφ hφB
      (J := Finset ι × (ℝ →ᵇ ℝ)) (Φ := fun j x y => j.2 x * y ^ j.1.card) (fun j => by fun_prop)
      (fun j => ⟨‖j.2‖ * (C ^ 2) ^ j.1.card, fun x y hy => by
        rw [abs_mul, abs_pow]
        exact mul_le_mul (habs _ _) (pow_le_pow_left₀ (abs_nonneg _)
          ((abs_of_nonneg hy.1).trans_le hy.2) _) (by positivity) (norm_nonneg _)⟩)
      (v := fun j => Ψ (j.1, j.2, 1) Γ)
      fun j => (((Ψ _).continuous.tendsto Γ).comp hlim).congr fun m => (hφeq m j.1 j.2).1
  refine ⟨a, ha, haB, fun s D => ⟨hv (s, D), ?_⟩⟩
  have h1 := hpt 1
  simp only [floor_div_grid_one] at h1
  refine tendsto_nhds_unique ((((Ψ _).continuous.tendsto Γ).comp hlim).comp hθ.tendsto_atTop) ?_
  exact ((h1.pow s.card).const_mul (D 1)).congr fun m => ((hφeq (θ m) s D).2).symm

/-- **Restored one-visit moments are powers of one constant.** Let the functions `f θ` be bounded
and Lipschitz, uniformly in the type `θ`, let `ι` index the restored fields, and let the functions
`k θ` be continuous and bounded by `C`. For every finite set `s ⊆ ι`, the restored mean
(`IsRestoredMean`) of `∏_{i ∈ s} k(t i, g(σ, i))` for one replica `σ` is a continuous function
`Ψ s` of the law of the overlap array. If `Γ` satisfies the Ghirlanda–Guerra identities and has the
diagonal `1`, then there is one `e` with `|e| ≤ C` and `Ψ s Γ = e ^ |s|` for all `s`.

In the paper, for one type, `k = u″ - x u′` gives the moments `𝔼 C = c` and `𝔼 C² = c²` of the
one-replica term `C`, through the two restored patterns. -/
theorem exists_continuousMap_restoredVisitMoment {ι : Type} [Fintype ι]
    [DecidableEq ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {L : ℝ≥0}
    (hfm : Measurable (uncurry f)) (hf : ∀ θ, LipschitzWith L (f θ)) {B : ℝ}
    (hB : ∀ θ x, |f θ x| ≤ B) {k : Θ → ℝ → ℝ} (hkm : Measurable (uncurry k))
    (hk : ∀ θ, Continuous (k θ)) {C : ℝ} (hC : ∀ θ x, |k θ x| ≤ C) :
    ∃ Ψ : Finset ι → C(ProbabilityMeasure (ℕ → ℕ → ℝ), ℝ),
      (∀ s, IsRestoredMean (R := Fin 1) ν f (fun t p => ∏ i ∈ s, k (t i) (p.2 0 i)) (Ψ s)) ∧
      ∀ Γ : ProbabilityMeasure (ℕ → ℕ → ℝ),
        IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) →
        ∃ e ∈ Icc (-C) C, ∀ s, Ψ s Γ = e ^ s.card := by
  obtain ⟨θ₀⟩ := nonempty_of_isProbabilityMeasure ν
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC θ₀ 0)
  have hb (s : Finset ι) (t : ι → Θ) (p : (Fin 1 → Fin 1 → ℝ) × (Fin 1 → ι → ℝ)) :
      |∏ i ∈ s, k (t i) (p.2 0 i)| ≤ C ^ s.card := by
    rw [Finset.abs_prod, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hC _ _
  obtain ⟨Ψ, hΨ, hcas⟩ := exists_continuousMap_integral_tilted_cascade_gaussian (ι := ι) (ν := ν)
    hfm hf hB (R := Fin 1) (J := Finset ι) (F := fun s t p => ∏ i ∈ s, k (t i) (p.2 0 i))
    (fun s => Finset.measurable_fun_prod _ fun i _ => hkm.comp (by fun_prop : Measurable
      fun x : (ι → Θ) × (Fin 1 → Fin 1 → ℝ) × (Fin 1 → ι → ℝ) => (x.1 i, x.2.2 0 i)))
    (fun s t => by fun_prop) (fun s => by positivity) hb
  refine ⟨Ψ, hΨ, fun Γ hΓ => ?_⟩
  obtain ⟨Γ', hΓ', h⟩ := exists_tendsto_cascade_overlapLaw hΓ
  have hc (m : ℕ) : ∃ c ∈ Icc (-C) C, ∀ s, Ψ s (Γ' m) = c ^ s.card := by
    obtain ⟨hΓg, r, ζ, q, hζ0, hζ1, hmono, hq, hq0, hqr, h01⟩ := h m
    obtain ⟨G, hGp, hG, hΓeq⟩ := exists_kernel_cascade_of_map_apply_zero_one_eq hζ0 hζ1 hmono
      hq.monotoneOn hq0 (by simpa only [hqr] using hΓg) h01
    obtain ⟨g', hg', heval⟩ := hcas hζ0 hζ1 hmono hq.monotoneOn hq0 G.measurable hG (Γ' m) hΓeq
    have hcb : |∫ θ, ∫ y, k θ (g' θ y) ∂Measure.pi (fun _ : Fin r =>
        (volume : Measure unitInterval)) ∂ν| ≤ C :=
      abs_integral_le_of_forall_abs_le _ fun θ => abs_integral_le_of_forall_abs_le _ fun y => hC _ _
    exact ⟨_, abs_le.1 hcb, fun s => (heval s).trans
      (integral_integral_integral_prod_labelLaw_pi_visit_eq _ G.measurable (K := Fin 1) 0
        (H := fun θ y => k θ (g' θ y)) (hkm.comp (measurable_fst.prodMk hg')) (fun θ y => hC θ _)
          s)⟩
  choose c hcB hc using hc
  obtain ⟨e, he, θ, hθ, hlim⟩ := isCompact_Icc.tendsto_subseq hcB
  refine ⟨e, he, fun s => tendsto_nhds_unique
    ((((Ψ _).continuous.tendsto Γ).comp hΓ').comp hθ.tendsto_atTop) ?_⟩
  exact (hlim.pow s.card).congr fun m => (hc (θ m) s).symm

end SpinGlasses

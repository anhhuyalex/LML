/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.OverlapLawRounding
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.RandomTreePairMoment
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreshPattern

/-!
# Restored pair moments at a Ghirlanda–Guerra overlap law

Restore finitely many Gaussian patterns, indexed by `ι`, on a system whose overlap law converges
to a law `Γ` with the Ghirlanda–Guerra identities. For a bounded continuous `h`, the restored pair
moment `D(R₁₂) ∏_{i ∈ s} h(b_i(σ¹)) h(b_i(σ²))` is a continuous function of the array law. At `Γ`
it equals `∫ D(x) a(x) ^ |s| dΓ₁₂(x)` for one nondecreasing `a` with values in `[0, ‖h‖ ^ 2]`,
the same for all weights `D` and sets `s`.

This is the restored-moment part of step (b) of the proof of Proposition 6.2 of the Ising
perceptron notes. The proof rounds `Γ` to finite cascades, computes the moments on each cascade
with the prefix second moment of the transformed marks, extends it to a monotone step function of
the overlap, and passes to the limit with Helly's selection theorem.

## Main results

* `exists_continuousMap_restoredPairMoment`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped ENNReal NNReal BoundedContinuousFunction

namespace SpinGlasses

variable {f : ℝ → ℝ}

/-- **Restored pair moments are moments of one monotone function of the overlap.** Let `f` be
bounded and Lipschitz, let `ι` index the restored fields and let `h` be bounded and continuous.
There is, for every finite set `s ⊆ ι`, bounded continuous weight `D` and replica `b ∈ {0, 1}`, a
continuous function `Ψ (s, D, b)` on the laws of overlap arrays with two properties.

* Let `G` be a random probability measure on a space `S` and let `g (·, i)`, `i ∈ ι`, be
  independent centred Gaussian processes on `S`, independent of `G`, each with the covariance
  `q`. Tilt `G` by `exp (∑ i, f (g (·, i)))`. Then the two-replica mean of
  `D(q(σ⁰, σᵇ)) ∏_{i ∈ s} h(g(σ⁰, i)) h(g(σᵇ, i))` under the tilted measure is the value of
  `Ψ (s, D, b)` at the law of the array `q (σ l) (σ l')`.
* If `Γ` satisfies the Ghirlanda–Guerra identities and has the diagonal `1`, there is one
  nondecreasing `a` with values in `[0, ‖h‖ ^ 2]` such that, for all `s` and `D`,
  `Ψ (s, D, 1) Γ = ∫ D(x) a(x) ^ |s|` against the law of `R₁₂` under `Γ`, and
  `Ψ (s, D, 0) Γ = D(1) a(1) ^ |s|`.

The paper has `h = f′`. With `b = 1` these are the moments of the restored covariance `B₁₂`, and
with `b = 0` those of its diagonal `B₁₁`; in particular `a ≤ a(1)` on `[0, 1]`. -/
theorem exists_continuousMap_restoredPairMoment {ι : Type} [Fintype ι]
    [DecidableEq ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {L : ℝ≥0}
    (hf : LipschitzWith L f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) (h : ℝ →ᵇ ℝ) :
    ∃ Ψ : Finset ι × (ℝ →ᵇ ℝ) × Fin 2 → C(ProbabilityMeasure (ℕ → ℕ → ℝ), ℝ),
      (∀ s D b (S : Type) [MeasurableSpace S] (q : S → S → ℝ), Measurable (uncurry q) →
        ∀ (A : Type) [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
          (G : A → Measure S) [∀ a, IsProbabilityMeasure (G a)], Measurable G →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (g : S × ι → Ω → ℝ),
        Measurable (uncurry g) → IsGaussianProcess g P → (∀ x, ∫ ω, g x ω ∂P = 0) →
        (∀ s s' i j, ∫ ω, g (s, i) ω * g (s', j) ω ∂P = if i = j then q s s' else 0) →
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → ℝ),
          (Λ : Measure (ℕ → ℕ → ℝ)) = (μ.bind fun a => Measure.infinitePi fun _ : ℕ => G a).map
            (fun σ l l' => q (σ l) (σ l')) →
          Ψ (s, D, b) Λ = ∫ a, ∫ ω, (∫ s, Real.exp (∑ i, f (g (s, i) ω)) ∂G a)⁻¹ ^ 2 *
            ∫ σ : Fin 2 → S, (D (q (σ 0) (σ b)) *
              ∏ i ∈ s, h (g (σ 0, i) ω) * h (g (σ b, i) ω)) *
              ∏ k, Real.exp (∑ i, f (g (σ k, i) ω)) ∂Measure.pi (fun _ => G a) ∂P ∂μ) ∧
      ∀ Γ : ProbabilityMeasure (ℕ → ℕ → ℝ),
        IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) →
        ∃ a : ℝ → ℝ, Monotone a ∧ (∀ x, a x ∈ Icc 0 (‖h‖ ^ 2)) ∧
          ∀ s D, Ψ (s, D, 1) Γ = ∫ x, D x * a x ^ s.card
            ∂(Γ : Measure (ℕ → ℕ → ℝ)).map (fun R => R 0 1) ∧
            Ψ (s, D, 0) Γ = D 1 * a 1 ^ s.card := by
  have habs (u : ℝ →ᵇ ℝ) (x : ℝ) : |u x| ≤ ‖u‖ :=
    (Real.norm_eq_abs _).symm.trans_le (u.norm_coe_le_norm x)
  have hb (j : Finset ι × (ℝ →ᵇ ℝ) × Fin 2) (p : (Fin 2 → Fin 2 → ℝ) × (Fin 2 → ι → ℝ)) :
      |j.2.1 (p.1 0 j.2.2) * ∏ i ∈ j.1, h (p.2 0 i) * h (p.2 j.2.2 i)| ≤
        ‖j.2.1‖ * (‖h‖ ^ 2) ^ j.1.card := by
    rw [abs_mul, Finset.abs_prod, ← Finset.prod_const]
    refine mul_le_mul (habs _ _) (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_)
      (Finset.prod_nonneg fun _ _ => abs_nonneg _) (norm_nonneg _)
    rw [abs_mul, sq]
    exact mul_le_mul (habs _ _) (habs _ _) (abs_nonneg _) (norm_nonneg _)
  obtain ⟨Ψ, hΨ, hcas⟩ := exists_continuousMap_integral_tilted_cascade_gaussian (ι := ι) hf hB
    (R := Fin 2) (J := Finset ι × (ℝ →ᵇ ℝ) × Fin 2)
    (F := fun j p => j.2.1 (p.1 0 j.2.2) * ∏ i ∈ j.1, h (p.2 0 i) * h (p.2 j.2.2 i))
    (fun j => by fun_prop) hb
  refine ⟨Ψ, fun s D b S _ q hq A _ μ _ G _ hG Ω _ P g hgm hg hg0 hgq Λ hΛ => by
    simpa only [Fintype.card_fin] using hΨ (s, D, b) S q hq A μ G hG Ω P g hgm hg hg0 hgq Λ hΛ,
    fun Γ hΓ => ?_⟩
  obtain ⟨Γ', hlim, hΓ'⟩ := exists_tendsto_roundedCascade_overlapLaw hΓ
  have hφ (m : ℕ) : ∃ φ : ℝ → ℝ, Monotone φ ∧ (∀ x, φ x ∈ Icc 0 (‖h‖ ^ 2)) ∧
      ∀ (s : Finset ι) (D : ℝ →ᵇ ℝ), Ψ (s, D, 1) (Γ' m) = ∫ x, D x * φ x ^ s.card
        ∂(roundedCascadeMeasure (Γ.map fun R => R 0 1) m : Measure ℝ) ∧
        Ψ (s, D, 0) (Γ' m) = D 1 * φ 1 ^ s.card := by
    obtain ⟨hΓg, hmap, r, ζ, q, hζ0, hζ1, hmono, hq, hq0, hqr, h01⟩ := hΓ' m
    obtain ⟨G, hGp, hG, hΓeq⟩ := exists_kernel_cascade_of_map_apply_zero_one_eq hζ0 hζ1 hmono
      hq.monotoneOn hq0 (by simpa only [hqr] using hΓg) h01
    obtain ⟨g', hg', heval⟩ := hcas hζ0 hζ1 hmono hq.monotoneOn hq0 G.measurable hG (Γ' m) hΓeq
    obtain ⟨φ, hφ, hφB, hφeq⟩ := exists_monotone_integral_prod_labelLaw_pi_pair_eq
      (volume : Measure unitInterval) (P := cascadeLaw(ζ)) G.measurable hq
      (H := fun x => h (g' x)) (h.continuous.measurable.comp hg') (fun x => habs h _) ι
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
      (fun j => ⟨‖j.2‖ * (‖h‖ ^ 2) ^ j.1.card, fun x y hy => by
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

end SpinGlasses

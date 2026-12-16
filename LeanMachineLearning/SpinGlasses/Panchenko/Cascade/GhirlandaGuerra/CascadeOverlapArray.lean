/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PiCountable
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.RandomMeasure
public import LeanMachineLearning.SpinGlasses.Panchenko.Cascade.GhirlandaGuerra.CascadeGhirlandaGuerra
public import LeanMachineLearning.SpinGlasses.Panchenko.Cascade.Tree.CascadeGeometry

/-!
# The overlap array of the Ruelle probability cascade

Let `G ω` be the probability measure on the leaves `Fin r → ℕ` of the cascade that gives the leaf
`α` its normalized weight, and let `σ 0, σ 1, …` be a sample from it.  Theorem 2.10 says that the
law of the array of overlap levels `prefixOverlap (σ l) (σ l')` satisfies the predicate
`ProbabilityTheory.GhirlandaGuerra`, which is the hypothesis of the results of Section 2.4.  So
these results apply to the cascade.

## Main statements

* `SpinGlasses.ghirlandaGuerra_cascade_prefixOverlap`: the identities for the overlap levels.
* `SpinGlasses.ghirlandaGuerra_cascade_inner`: the identities for the scalar products of a sample
  from the random measure of Eq. (2.62), which has its atoms at the points `h_α` of a Hilbert space.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Sections 2.3 and 2.4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace SpinGlasses

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (r : ℕ) (ζ : ℕ → ℝ) (nu : (p : ℕ) → ℕ → Measure ℝ) [∀ p k, IsProbabilityMeasure (nu p k)]
  (rate : (p : ℕ) → ℕ → ℝ≥0)
  (𝔡 : ℕ → Measure ((ℕ → ℕ × (ℕ → ℝ)) × (ℕ → ℝ)))
  (D : (Σ p : ℕ, Fin p → ℕ) → Ω → (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → ℝ))
  (u : Ω → (p : ℕ) → (Fin p → ℕ) → ℕ → ℝ≥0∞)
  (hζ0 : ∀ p, 0 < ζ p) (hζ1 : ∀ p, ζ p < 1) (hmono : StrictMono ζ)
  (hmu : ∀ p, zetaPoissonMeasure (ζ p) = Measure.sum fun k => (rate p k : ℝ≥0∞) • nu p k)
  (h𝔡 : ∀ p, 𝔡 p = (Measure.infinitePi fun k =>
    Po(rate p k).prod (Measure.infinitePi fun _ : ℕ => nu p k)).prod
      (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1))
  (hDm : ∀ v, Measurable (D v)) (hD : iIndepFun D P) (hDlaw : ∀ v, HasLaw (D v) (𝔡 v.1) P)
  (hu : u = fun ω p γ m => nthLargestAtom m (poissonCountingMeasure
    (fun k => ((D ⟨p, γ⟩ ω).1 k).1) (fun k l => ((D ⟨p, γ⟩ ω).1 k).2 l)))
  {G : Ω → Measure (Fin r → ℕ)} [∀ ω, IsProbabilityMeasure (G ω)] (hGm : Measurable G)
  (hG : ∀ᵐ ω ∂P, ∀ α, (G ω).real {α} = (cascadeBranchWeight (u ω) α).toReal /
    ∑' b : Fin r → ℕ, (cascadeBranchWeight (u ω) b).toReal)

include hζ0 hζ1 hmono hmu h𝔡 hDm hD hDlaw hu hGm hG in
/-- **The overlap levels of the Ruelle cascade satisfy the Ghirlanda--Guerra identities.**
Theorem 2.10 of Panchenko, for the law of the array of overlap levels `σ^l ∧ σ^{l'}` of a sample
from the random measure `G` on the leaves which gives the leaf `α` the mass `v_α`. -/
theorem ghirlandaGuerra_cascade_prefixOverlap :
    GhirlandaGuerra ((P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => prefixOverlap (σ l) (σ l')) := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => prefixOverlap (σ l) (σ l') := ⟨_, rfl⟩
  obtain ⟨gibbs0, hgibbs0⟩ : ∃ gibbs0 : (m : ℕ) → ((Fin m → Fin m → Fin (r + 1)) → ℝ) → Ω → ℝ,
      ∀ (m : ℕ) (Ξ : (Fin m → Fin m → Fin (r + 1)) → ℝ) (ω : Ω),
        gibbs0 m Ξ ω = ∑' τ : Fin m → Fin r → ℕ, (∏ l, (cascadeBranchWeight (u ω) (τ l)).toReal /
          ∑' b : Fin r → ℕ, (cascadeBranchWeight (u ω) b).toReal) *
          Ξ (fun l l' => prefixOverlap (τ l) (τ l')) := ⟨_, fun _ _ _ => rfl⟩
  have hprob : IsProbabilityMeasure Λ := isProbabilityMeasure_of_eq_map_bind hGm hΛ
  -- averages over the array are averages over the leaves, with the cascade weights
  have key : ∀ (m : ℕ) (g : (Fin m → Fin m → Fin (r + 1)) → ℝ),
      ∫ R, g (fun l l' => R l l') ∂Λ = ∫ ω, gibbs0 m g ω ∂P := fun m g => by
    obtain ⟨C, hC⟩ := Finite.exists_le fun x => ‖g x‖
    rw [integral_map_bind_infinitePi hGm (measurable_of_countable _) hΛ
      (measurable_of_countable g).stronglyMeasurable hC]
    refine integral_congr_ae (hG.mono fun ω hω => ?_)
    simp only [integral_pi_eq_tsum, hω, hgibbs0, smul_eq_mul]
  rw [← hΛ, ghirlandaGuerra_iff_integral_mul]
  intro n j f ψ _ _ _ _
  have h := ghirlandaGuerra r ζ nu rate 𝔡 D u _ gibbs0 hζ0 hζ1 hmono hmu h𝔡 hDm hD hDlaw hu rfl
    hgibbs0 ψ n (fun P => f fun p => P p.1.1 p.1.2) j
  simp only [← key] at h
  exact h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

include hζ0 hζ1 hmono hmu h𝔡 hDm hD hDlaw hu hGm hG in
/-- **The random measure (2.62) of the Ruelle cascade satisfies the Ghirlanda--Guerra identities.**
The atoms of the measure are the points `h_α = cascadePoint e q α` of a Hilbert space, so that
`⟪h_α, h_β⟫ = q (α ∧ β)`. -/
theorem ghirlandaGuerra_cascade_inner {e : (Σ p : Fin r, Fin (p.val + 1) → ℕ) → H}
    (he : Orthonormal ℝ e) {q : Fin (r + 1) → ℝ} (hq : Monotone q) (hq0 : q 0 = 0) :
    GhirlandaGuerra ((P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => ⟪cascadePoint e q (σ l), cascadePoint e q (σ l')⟫) := by
  have h := (ghirlandaGuerra_cascade_prefixOverlap r ζ nu rate 𝔡 D u hζ0 hζ1 hmono hmu h𝔡 hDm hD
    hDlaw hu hGm hG).map (measurable_of_countable q)
  rw [Measure.map_map (by fun_prop)
    (measurable_array_of_uncurry (measurable_of_countable _))] at h
  simpa only [Function.comp_def, ← inner_cascadePoint_eq e he q hq hq0] using h

end SpinGlasses

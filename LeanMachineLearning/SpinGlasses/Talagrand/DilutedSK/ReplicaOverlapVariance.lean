/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Model
public import LeanMachineLearning.ForMathlib.Analysis.Convex.ConcaveSum
public import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.OverlapLipschitz
public import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.GaussianConcaveTilt

/-!
# Lemma 6.7.6: the overlap concentrates under the replica Gibbs measure

Talagrand's Section 6.7. The diluted Hamiltonian of concave terms is concave in the spins
(`concaveOn_dilutedEnergy`, `concaveOn_sum_dilutedEnergy`), so the Gibbs measure of `n` replicas
with the Gaussian reference measure `𝒩(0, w)` is a Gaussian tilted by a concave function, and
Maurey's inequality (`integral_sub_integral_sq_tilted_pi_pi_gaussianReal_le`) bounds the variance of
a Lipschitz function. The overlap `R σ = N⁻¹ ∑_i ∏_l f_l (σ i l)` of (6.180) is
`D^n √(n / N)`-Lipschitz (`abs_overlap_sub_le_mul_norm`, (6.183)), whence
`⟨(R - ⟨R⟩)²⟩ ≤ 64 w D^{2n} n / N` for every realization of the disorder
(`integral_sub_integral_sq_overlap_le`).

## Main declarations

* `SpinGlasses.concaveOn_dilutedEnergy`, `SpinGlasses.concaveOn_sum_dilutedEnergy`.
* `SpinGlasses.integral_sub_integral_sq_overlap_le`: Lemma 6.7.6, (6.182).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 6.7.6.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SpinGlasses

variable {ι κ T : Type*} [LinearOrder ι] [Fintype ι] [Fintype κ]

/-- **The energy is concave in the spins when every term is.** -/
theorem concaveOn_dilutedEnergy {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ}
    (hθ : ∀ t, ConcaveOn ℝ Set.univ (θ t)) (r : {I : Finset ι // I.card = p} → ℕ)
    (t : {I : Finset ι // I.card = p} → ℕ → T) :
    ConcaveOn ℝ Set.univ (dilutedEnergy p θ r t) := by
  refine ConcaveOn.sum convex_univ _ fun I _ => ConcaveOn.sum convex_univ _ fun k _ => ?_
  let L : (ι → ℝ) →ₗ[ℝ] (Fin p → ℝ) :=
    { toFun := fun σ => σ ∘ I.1.orderEmbOfFin I.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have := (hθ (t I k)).comp_linearMap L
  rw [Set.preimage_univ] at this
  exact this

/-- The replica energy `∑_l -H(σ^l)` on `ι → κ → ℝ` is concave when every term is. -/
theorem concaveOn_sum_dilutedEnergy {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ}
    (hθ : ∀ t, ConcaveOn ℝ Set.univ (θ t)) (r : {I : Finset ι // I.card = p} → ℕ)
    (t : {I : Finset ι // I.card = p} → ℕ → T) :
    ConcaveOn ℝ Set.univ fun σ : ι → κ → ℝ => ∑ l, dilutedEnergy p θ r t fun j => σ j l := by
  refine ConcaveOn.sum convex_univ _ fun l _ => ?_
  let L : (ι → κ → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun σ j => σ j l
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have := (concaveOn_dilutedEnergy hθ r t).comp_linearMap L
  rw [Set.preimage_univ] at this
  exact this

/-- **Lemma 6.7.6.** Let every term `θ t` be concave (no sign, Lipschitz or boundedness condition is
needed) and let `G` be the Gibbs measure of the `κ` replicas of the diluted model on the sites `ι`
with the Gaussian reference measure `𝒩(0, w)`: the product of the Gaussians tilted by the replica
energy. For `f_l` bounded by `D` and `D`-Lipschitz, the overlap
`R σ = N⁻¹ ∑_i ∏_l f_l (σ i l)` satisfies `⟨(R - ⟨R⟩)²⟩ ≤ 64 w D^{2n} n / N`, for every
realization `(r, t)` of the disorder. -/
theorem integral_sub_integral_sq_overlap_le {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ}
    (hθ : ∀ t, ConcaveOn ℝ Set.univ (θ t)) {w : ℝ≥0} (hw : w ≠ 0)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (f : κ → ℝ → ℝ) {D : ℝ} (hb : ∀ l x, |f l x| ≤ D)
    (hL : ∀ l x y, |f l x - f l y| ≤ D * |x - y|)
    {G : Measure (ι → κ → ℝ)}
    (hG : G = (Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w).tilted
      fun σ => ∑ l, dilutedEnergy p θ r t fun j => σ j l) :
    Integrable (fun σ => ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (σ i l) -
        ∫ τ, (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (τ i l) ∂G) ^ 2) G ∧
      ∫ σ, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (σ i l) -
        ∫ τ, (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (τ i l) ∂G) ^ 2 ∂G ≤
      64 * w * (D ^ (2 * Fintype.card κ) * Fintype.card κ / Fintype.card ι) := by
  subst hG
  have hD : 0 ≤ D ^ Fintype.card κ := by
    rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | hpos
    · rw [h0]; exact zero_le_one
    · obtain ⟨l⟩ := Fintype.card_pos_iff.1 hpos
      exact pow_nonneg ((abs_nonneg _).trans (hb l 0)) _
  have hA : 0 ≤ D ^ Fintype.card κ * Real.sqrt ((Fintype.card κ : ℝ) / Fintype.card ι) :=
    mul_nonneg hD (Real.sqrt_nonneg _)
  have hF : ∀ x y : ι → κ → ℝ, |(Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (x i l) -
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (y i l)| ≤
      D ^ Fintype.card κ * Real.sqrt ((Fintype.card κ : ℝ) / Fintype.card ι) *
        Real.sqrt (∑ i, ∑ l, (x i l - y i l) ^ 2) := fun x y => by
    have h := abs_overlap_sub_le_mul_norm f hb hL (WithLp.toLp 2 (Function.uncurry x))
      (WithLp.toLp 2 (Function.uncurry y))
    refine h.trans_eq ?_
    rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Function.uncurry_apply_pair]
  obtain ⟨hi, hle⟩ := integral_sub_integral_sq_tilted_pi_pi_gaussianReal_le hw
    (concaveOn_sum_dilutedEnergy hθ r t) hA hF
  refine ⟨hi, hle.trans_eq ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul]
  ring

end SpinGlasses

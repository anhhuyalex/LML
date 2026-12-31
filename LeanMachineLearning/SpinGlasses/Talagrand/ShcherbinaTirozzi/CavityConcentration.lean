/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityDisorderConcentration
import TauCeti.Analysis.Matrix.L2OpNorm
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityEndpoint
import LeanMachineLearning.ForMathlib.Analysis.Convex.Measurable
import LeanMachineLearning.ForMathlib.Probability.Kernel.MeasurableIntegral
import LeanMachineLearning.ForMathlib.Probability.Moments.ReplicaInnerProduct
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityDerivative
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityOverlapConcentration
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.DisorderConcentration
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.LastSpinTail
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.Moments
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# The Shcherbina--Tirozzi model: uniform-in-`t` overlap concentration along `ν_t` (Eq. (3.111))

This file proves **Talagrand, Eq. (3.111)** (uniform-in-`t` Theorem 3.1.18) along the cavity path
`H_{N,M,t}` on `ℝ^(N+1)` with `M ≤ 10 (N + 1)`: for `4 k ≤ N + 1`,
```
ν_t ((R_{1,1} - ρ_t) ^ (2 k)) ≤ (K k / (N + 1)) ^ k,
ν_t ((R_{1,2} - q_t) ^ (2 k)) ≤ (K k / (N + 1)) ^ k,
```
where `ρ_t = ν_t(R_{1,1})`, `q_t = ν_t(R_{1,2})`, and `K` depends only on
`κ₀, h₀, D, R, R_diff` (uniformly in `N, M, k, t, r, rBar`).

The Gaussian disorder `(z, g, g₀)` with `y = √r * z` (`z ~ 𝒩(0, 1)`) is a part of the disorder of
the model with one spin more, so the concentration in the disorder follows from
`DisorderConcentration.lean`. The proof uses the quenched bounds from
`CavityOverlapConcentration.lean` and the disorder gradient bounds from
`CavityDisorderConcentration.lean`.

## Main declarations

* `SpinGlasses.exists_integral_integral_sq_norm_pow_shcherbinaTirozziCavity_le`: quenched
  spin-norm moments along the cavity path, for every size.
* `SpinGlasses.exists_integral_shcherbinaTirozziCavity_selfOverlap_sub_pow_le`: Eq. (3.111) for
  `R_{1,1}`.
* `SpinGlasses.exists_integral_shcherbinaTirozziCavity_overlap_sub_pow_le`: Eq. (3.111) for
  `R_{1,2}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Module Matrix
open scoped RealInnerProductSpace Real NNReal Matrix.Norms.L2Operator Topology
  SpinGlasses.DisorderNotation

namespace SpinGlasses

local notation "B_std[" N ", " M "] " d:arg =>
  ((N : ℝ) + 1) + Real.sqrt (∑ k : Fin M, ∑ i : Fin (N + 1), d.2.1 k i ^ 2) +
    (∑ i : Fin (N + 1), d.2.2 i ^ 2) + d.1 ^ 2

/-- The disorder `(z, g, g₀)` of the cavity path with `N + 1` spins is a part of the disorder of the
model with `N + 2` spins: `z` is the last coordinate of the external field. -/
private theorem measurePreserving_disorder_to_cavityDisorder (N M : ℕ) :
    MeasurePreserving (fun p : Dis[N + 2, M] => ((p.2 (Fin.last (N + 1)),
        (fun k i => p.1 k i.castSucc, fun i => p.2 i.castSucc)) : CavDis[N, M]))
      law[N + 2, M] cavLaw[N, M, 1] := by
  have h1 : MeasurePreserving
      (fun (g : Fin M → Fin (N + 2) → ℝ) k (i : Fin (N + 1)) => g k i.castSucc)
      (Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1)
      (Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1) :=
    measurePreserving_pi _ _ fun _ =>
      measurePreserving_pi_comp_injective (gaussianReal 0 1) (Fin.castSucc_injective (N + 1))
  have h2 := measurePreserving_piFinSuccAbove (fun _ : Fin (N + 2) => gaussianReal 0 1)
    (Fin.last (N + 1))
  have h3 := (measurePreserving_prodAssoc (Measure.pi fun _ : Fin M => Measure.pi
    fun _ : Fin (N + 1) => gaussianReal 0 1) (gaussianReal 0 1) (Measure.pi
      fun _ : Fin (N + 1) => gaussianReal 0 1)).symm MeasurableEquiv.prodAssoc
  have h4 := (Measure.measurePreserving_swap (μ := Measure.pi fun _ : Fin M => Measure.pi
    fun _ : Fin (N + 1) => gaussianReal 0 1) (ν := gaussianReal 0 1)).prod
      (MeasurePreserving.id (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))
  have h := (measurePreserving_prodAssoc _ _ _).comp (h4.comp (h3.comp (h1.prod h2)))
  refine (congrArg (MeasurePreserving · _ _) (funext fun p => ?_)).mp h
  exact Prod.ext rfl (Prod.ext rfl (funext fun i => congrArg p.2 (Fin.succAbove_last_apply i)))

/-- **The cavity disorder is a linear image of the physical disorder with one spin more.** There is
a linear map `U` that carries the law of the disorder with `N + 2` spins to the law of the cavity
disorder `(y, g, g₀)`, where `y` has variance `r ≤ R`. It increases the radius `B^*` and the squared
length by a factor of at most `1 + R`, and it does not increase the operator norm of `g`. -/
private theorem exists_linearMap_measurePreserving_cavityDisorder (N M : ℕ) {r : ℝ≥0} {R : ℝ}
    (hr : (r : ℝ) ≤ R) :
    ∃ U : Dis[N + 2, M] →ₗ[ℝ] CavDis[N, M], MeasurePreserving U law[N + 2, M] cavLaw[N, M, r] ∧
      (∀ p, B_std[N, M] (U p) ≤ (1 + R) *
        (((N + 2 : ℕ) : ℝ) + √(∑ k, ∑ i, p.1 k i ^ 2) + ∑ i, p.2 i ^ 2)) ∧
      (∀ p, ‖Matrix.of (U p).2.1‖ ≤ ‖Matrix.of p.1‖) ∧
      ∀ p, (∑ k, ∑ i, (U p).2.1 k i ^ 2) + (∑ i, (U p).2.2 i ^ 2) + (U p).1 ^ 2 ≤
        (1 + R) * ((∑ k, ∑ i, p.1 k i ^ 2) + ∑ i, p.2 i ^ 2) := by
  have hR : 0 ≤ R := r.coe_nonneg.trans hr
  have hy (x : ℝ) : (√(r : ℝ) * x) ^ 2 ≤ R * x ^ 2 := by
    rw [mul_pow, Real.sq_sqrt r.coe_nonneg]
    exact mul_le_mul_of_nonneg_right hr (sq_nonneg _)
  have hsum (g : Fin M → Fin (N + 2) → ℝ) :
      ∑ k, ∑ i : Fin (N + 1), g k i.castSucc ^ 2 ≤ ∑ k, ∑ i, g k i ^ 2 :=
    Finset.sum_le_sum fun k _ => by
      rw [Fin.sum_univ_castSucc (n := N + 1)]
      exact le_add_of_nonneg_right (sq_nonneg _)
  -- the field loses its last coordinate `x`, which returns with the factor `√r`
  have hfield (g₀ : Fin (N + 2) → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      a + (∑ i : Fin (N + 1), g₀ i.castSucc ^ 2) + (√(r : ℝ) * g₀ (Fin.last (N + 1))) ^ 2 ≤
        (1 + R) * (b + ∑ i, g₀ i ^ 2) := by
    rw [Fin.sum_univ_castSucc (n := N + 1) fun i => g₀ i ^ 2]
    have h0 : 0 ≤ b + ∑ i : Fin (N + 1), g₀ i.castSucc ^ 2 :=
      add_nonneg (ha.trans hab) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith only [hy (g₀ (Fin.last (N + 1))), mul_nonneg hR h0,
      sq_nonneg (g₀ (Fin.last (N + 1))), hab]
  refine ⟨⟨⟨fun p => (√(r : ℝ) * p.2 (Fin.last (N + 1)),
    (fun k i => p.1 k i.castSucc, fun i => p.2 i.castSucc)), fun p q => Prod.ext (mul_add _ _ _)
      rfl⟩, fun c p => Prod.ext (mul_left_comm _ _ _) rfl⟩, ?_, fun p => ?_, fun p => ?_,
    fun p => hfield p.2 (by positivity) (hsum p.1)⟩
  · exact (measurePreserving_sqrt_mul_cavityDisorder N M r).comp
      (measurePreserving_disorder_to_cavityDisorder N M)
  · refine hfield p.2 (by positivity) (add_le_add ?_ (Real.sqrt_le_sqrt (hsum p.1)))
    push_cast
    linarith only
  · exact Matrix.l2_opNorm_submatrix_le (Matrix.of p.1) Function.injective_id
      (Fin.castSucc_injective (N + 1))

/-- A nonnegative function of the disorder that is at most `(A B^*) ^ k` for `k ≤ 4 (N + 1)` has
mean at most `(96 (1 + R) A (N + 1)) ^ k` under the law of the cavity disorder. -/
private theorem integral_le_of_le_cavity_radius_pow {N M k : ℕ} (hM : M ≤ 10 * (N + 1))
    (hk : k ≤ 4 * (N + 1)) {r : ℝ≥0} {R : ℝ} (hr : (r : ℝ) ≤ R) {A : ℝ} (hA : 0 ≤ A)
    {Φ : CavDis[N, M] → ℝ} (hΦ : Measurable Φ) (hΦ0 : ∀ d, 0 ≤ Φ d)
    (hle : ∀ d, Φ d ≤ (A * B_std[N, M] d) ^ k) :
    Integrable Φ cavLaw[N, M, r] ∧
      ∫ d, Φ d ∂cavLaw[N, M, r] ≤ (96 * (1 + R) * A * ((N : ℝ) + 1)) ^ k := by
  have hR : 0 ≤ R := r.coe_nonneg.trans hr
  obtain ⟨U, hU, hB, -, -⟩ := exists_linearMap_measurePreserving_cavityDisorder N M hr
  obtain ⟨hi, hb⟩ := integral_le_of_le_shcherbinaTirozzi_radius_pow (N := N + 2) (M := M)
    (A := A * (1 + R)) (by omega) (by positivity)
    (hΦ.comp hU.measurable).aestronglyMeasurable (fun p => hΦ0 (U p)) fun p => (hle (U p)).trans
      (pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left (hB p) hA).trans_eq
        (mul_assoc _ _ _).symm) k)
  refine ⟨(hU.integrable_comp hΦ.aestronglyMeasurable).1 hi,
    (hU.integral_comp_of_aestronglyMeasurable hΦ.aestronglyMeasurable).symm.trans_le
      (hb.trans (pow_le_pow_left₀ (by positivity) ?_ k))⟩
  have hk' : (k : ℝ) ≤ 4 * ((N : ℝ) + 1) := by exact_mod_cast hk
  calc _ ≤ 8 * (A * (1 + R)) * (12 * ((N : ℝ) + 1)) := by
        gcongr
        push_cast
        linarith only [hk', N.cast_nonneg (α := ℝ)]
    _ = _ := by ring

/-- **Quenched spin-norm moments along the cavity path, for every size:** for
`k ≤ 4 (N + 1)`, `𝔼 ⟨‖σ‖ ^ (2 k)⟩_t ≤ (K (N + 1)) ^ k`, where `K` depends only on
`κ₀, h₀, D, R, R_diff`. -/
theorem exists_integral_integral_sq_norm_pow_shcherbinaTirozziCavity_le
    (κ₀ h₀ D R R_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M k : ℕ) (κ h t rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → 0 ≤ t → t ≤ 1 → rBar ≤ r → (r : ℝ) ≤ R →
      (r : ℝ) - rBar ≤ R_diff → M ≤ 10 * (N + 1) → k ≤ 4 * (N + 1) → Measurable u →
      (∀ x, u x ≤ 0) → (∀ x, -D * (1 + |x|) ≤ u x) →
      ∀ G : CavDis[N, M] → Measure (ℝ^(N + 1)), (∀ d, G d = volume.tilted fun σ =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u) d.2.1 d.2.2 σ) →
      Integrable (fun d => ∫ σ, ‖σ‖ ^ (2 * k) ∂(G d)) cavLaw[N, M, r] ∧
        ∫ d, ∫ σ, ‖σ‖ ^ (2 * k) ∂(G d) ∂cavLaw[N, M, r] ≤ (K * ((N : ℝ) + 1)) ^ k := by
  obtain ⟨K₉, hK₉, h319⟩ :=
    exists_integral_sq_norm_pow_shcherbinaTirozziCavity_le κ₀ h₀ D R_diff hκ₀
  refine ⟨96 * (1 + max R 0) * K₉, by positivity,
    fun N M k κ h t rBar r u hκ hh ht0 ht1 hrr hrR hrr_diff hM hk hu hu0 hD G hG => ?_⟩
  simp only [hG]
  exact integral_le_of_le_cavity_radius_pow hM hk (hrR.trans (le_max_left R 0)) hK₉
    (measurable_integral_tilted (measurable_shcherbinaTirozziCavityHamiltonian κ h r rBar t
      fun _ => hu).neg (measurable_norm.pow_const _))
    (fun d => integral_nonneg fun σ => by positivity) fun d =>
      (h319 N M k κ h r rBar t d.1 u d.2.1 d.2.2 hκ hh ht0 ht1 hrr hrr_diff hM hk hu hu0 hD
        rfl).2

/-- **Concentration of an observable under a random measure driven by the cavity disorder.** The
probability measures `Γ d` depend measurably on the disorder `d = (y, g, g₀)` with `y ~ 𝒩(0, r)`. If
the averages `m d = ∫ f ∂(Γ d)` have the growth and the derivatives of the overlaps, and `f` is
concentrated around `m d` under `Γ d`, then `f` is concentrated around the average of `m`. This
gives Eq. (3.111) for `R_{1,1}` with `Γ d = G d` and for `R_{1,2}` with `Γ d = G d ⊗ G d`. It is the
statement for the disorder with `N + 2` spins, applied to the image of `Γ` under a linear map. -/
private theorem exists_integral_integral_sub_pow_le_of_cavityDisorder_gradient
    {K₉ K₁₁ K₁₆ R : ℝ} (hK₉ : 0 ≤ K₉) (hK₁₁ : 0 ≤ K₁₁) (hK₁₆ : 0 ≤ K₁₆) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M k : ℕ) (r : ℝ≥0), (r : ℝ) ≤ R → M ≤ 10 * (N + 1) → 4 * k ≤ N + 1 →
      ∀ {X : Type} [MeasurableSpace X] (Γ : CavDis[N, M] → Measure X)
        [∀ d, IsProbabilityMeasure (Γ d)] {f : X → ℝ}, Measurable Γ → Measurable f →
      (∀ d, |∫ p, f p ∂(Γ d)| ≤ K₉ * B_std[N, M] d / ((N : ℝ) + 1)) →
      (∀ d Δ : CavDis[N, M], ∃ f' : ℝ,
        HasDerivAt (fun s : ℝ => ∫ p, f p ∂(Γ (d + s • Δ))) f' 0 ∧
        f' ^ 2 ≤ K₁₆ * (B_std[N, M] d / ((N : ℝ) + 1) ^ 2 +
          B_std[N, M] d ^ 2 * ‖Matrix.of d.2.1‖ ^ 2 / ((N : ℝ) + 1) ^ 4) *
          ((∑ k, ∑ i, Δ.2.1 k i ^ 2) + (∑ i, Δ.2.2 i ^ 2) + Δ.1 ^ 2)) →
      (∀ d, Integrable (fun p => (f p - ∫ q, f q ∂(Γ d)) ^ (2 * k)) (Γ d) ∧
        ∫ p, (f p - ∫ q, f q ∂(Γ d)) ^ (2 * k) ∂(Γ d) ≤
          (K₁₁ * k * B_std[N, M] d / ((N : ℝ) + 1) ^ 2) ^ k) →
      Integrable (fun d => ∫ p, (f p - ∫ e, ∫ q, f q ∂(Γ e) ∂cavLaw[N, M, r]) ^ (2 * k) ∂(Γ d))
          cavLaw[N, M, r] ∧
        ∫ d, ∫ p, (f p - ∫ e, ∫ q, f q ∂(Γ e) ∂cavLaw[N, M, r]) ^ (2 * k) ∂(Γ d)
            ∂cavLaw[N, M, r] ≤
          (K * k / ((N : ℝ) + 1)) ^ k := by
  obtain ⟨K, hK, h⟩ := exists_integral_integral_sub_pow_le_of_disorder_gradient
    (K₉ := 2 * ((1 + R) * K₉)) (K₁₁ := 4 * ((1 + R) * K₁₁)) (K₁₆ := 16 * ((1 + R) ^ 3 * K₁₆))
    (by positivity) (by positivity) (by positivity)
  refine ⟨K, hK, fun N M k r hrR hM hk X _ Γ _ f hΓ hf hgrowth hgrad hquench => ?_⟩
  obtain ⟨U, hU, hB, hG, hlen⟩ := exists_linearMap_measurePreserving_cavityDisorder N M hrR
  have hR1 : (1 : ℝ) ≤ 1 + R := le_add_of_nonneg_right hR
  -- replacing `N + 1` by `N + 2` in a denominator costs a power of two
  have hdiv (j : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
      x / ((N : ℝ) + 1) ^ j ≤ 2 ^ j * (y / ((N + 2 : ℕ) : ℝ) ^ j) := by
    have hle : ((N + 2 : ℕ) : ℝ) / 2 ≤ (N : ℝ) + 1 := by
      push_cast
      linarith only [N.cast_nonneg (α := ℝ)]
    refine (div_le_div₀ (hx.trans hxy) hxy (by positivity)
      (pow_le_pow_left₀ (by positivity) hle j)).trans_eq ?_
    rw [div_pow]
    field_simp
  have h1 := h (N + 2) M k (by omega) (by omega) (fun p => Γ (U p)) (hΓ.comp hU.measurable) hf
    (fun p => (hgrowth (U p)).trans ?_) (fun p Δ => ?_) fun p => ⟨(hquench (U p)).1,
      (hquench (U p)).2.trans (pow_le_pow_left₀ (by positivity) ?_ k)⟩
  · have hm : Measurable fun e => ∫ q, f q ∂(Γ e) :=
      (StronglyMeasurable.integral_of_measurable hΓ (f := fun _ => f)
        (hf.comp measurable_snd).stronglyMeasurable).measurable
    rw [hU.integral_comp_of_aestronglyMeasurable hm.aestronglyMeasurable] at h1
    have hm' := StronglyMeasurable.integral_of_measurable hΓ
      (f := fun _ p => (f p - ∫ e, ∫ q, f q ∂(Γ e) ∂cavLaw[N, M, r]) ^ (2 * k))
      (((hf.sub_const _).pow_const _).comp measurable_snd).stronglyMeasurable
    refine ⟨(hU.integrable_comp hm'.aestronglyMeasurable).1 h1.1,
      (hU.integral_comp_of_aestronglyMeasurable hm'.aestronglyMeasurable).symm.trans_le
        (h1.2.trans (pow_le_pow_left₀ (by positivity) ?_ k))⟩
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by push_cast; linarith only)
  · have h2 := hdiv 1 (by positivity) (hB p)
    rw [pow_one, pow_one, pow_one] at h2
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left h2 hK₉).trans_eq (by ring)
  · obtain ⟨f', hd, hb⟩ := hgrad (U p) (U Δ)
    refine ⟨f', by simpa only [map_add, map_smul] using hd, hb.trans ?_⟩
    have h2 := hdiv 2 (by positivity) (hB p)
    have h4 := hdiv 4 (by positivity) (mul_le_mul (pow_le_pow_left₀ (by positivity) (hB p) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hG p) 2) (by positivity) (by positivity))
    have ha0 : 0 ≤ (((N + 2 : ℕ) : ℝ) + √(∑ k, ∑ i, p.1 k i ^ 2) + ∑ i, p.2 i ^ 2) /
      ((N + 2 : ℕ) : ℝ) ^ 2 := by positivity
    have h5 : (2 : ℝ) ^ 2 * (1 + R) ≤ 2 ^ 4 * (1 + R) ^ 2 := by nlinarith only [hR1]
    rw [mul_div_assoc, ← mul_assoc] at h2
    exact (mul_le_mul (mul_le_mul_of_nonneg_left
      (add_le_add (h2.trans (mul_le_mul_of_nonneg_right h5 ha0)) h4) hK₁₆) (hlen Δ)
      (by positivity) (by positivity)).trans_eq (by ring)
  · rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (hdiv 2 (by positivity) (hB p)) (by positivity)).trans_eq
      (by ring)

/-- **Talagrand, Eq. (3.111) (uniform-in-`t` Theorem 3.1.18) for `R_{1,1}`:** for `4 k ≤ N + 1`,
`ν_t ((R_{1,1} - ν_t (R_{1,1})) ^ (2 k)) ≤ (K k / (N + 1)) ^ k`, uniformly in `t ∈ [0, 1]`,
where `K` depends only on `κ₀, h₀, D, R, R_diff`. -/
theorem exists_integral_shcherbinaTirozziCavity_selfOverlap_sub_pow_le
    (κ₀ h₀ D R R_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M k : ℕ) (κ h t rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → 0 ≤ t → t ≤ 1 → rBar ≤ r → (r : ℝ) ≤ R →
      (r : ℝ) - rBar ≤ R_diff → M ≤ 10 * (N + 1) → 4 * k ≤ N + 1 →
      ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) → (∀ x, -D * (1 + |x|) ≤ u x) →
      Differentiable ℝ u → (∀ x, |deriv u x| ≤ D) →
      (∀ a b, |deriv u a - deriv u b| ≤ D * |a - b|) →
      ∀ G : CavDis[N, M] → Measure (ℝ^(N + 1)), (∀ d, G d = volume.tilted fun σ =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u) d.2.1 d.2.2 σ) →
      Integrable (fun d => ∫ σ, (((N : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2 -
            ∫ e, ∫ τ, ((N : ℝ) + 1)⁻¹ * ‖τ‖ ^ 2 ∂(G e) ∂cavLaw[N, M, r]) ^ (2 * k) ∂(G d))
          cavLaw[N, M, r] ∧
        ∫ d, ∫ σ, (((N : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2 -
            ∫ e, ∫ τ, ((N : ℝ) + 1)⁻¹ * ‖τ‖ ^ 2 ∂(G e) ∂cavLaw[N, M, r]) ^ (2 * k) ∂(G d)
            ∂cavLaw[N, M, r] ≤
          (K * k / ((N : ℝ) + 1)) ^ k := by
  obtain ⟨K₉, hK₉, h319⟩ :=
    exists_integral_sq_norm_pow_shcherbinaTirozziCavity_le κ₀ h₀ D R_diff hκ₀
  obtain ⟨K₁₁, hK₁₁, h335⟩ :=
    exists_integral_shcherbinaTirozziCavity_selfOverlap_sub_mean_pow_le κ₀ h₀ D R_diff hκ₀
  obtain ⟨K₁₆, hK₁₆, h316⟩ :=
    exists_hasDerivAt_integral_shcherbinaTirozziCavity_selfOverlap_line κ₀ h₀ D R_diff hκ₀
  obtain ⟨K, hK, hmain⟩ := exists_integral_integral_sub_pow_le_of_cavityDisorder_gradient
    hK₉ hK₁₁ hK₁₆ (le_max_right R 0)
  refine ⟨K, hK,
    fun N M k κ h t rBar r u hκ hh ht0 ht1 hrr hrR hrr_diff hM hk hu hu0 hD hud hD1 hD2
      G hG => ?_⟩
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  have hum := hu.measurable_of_univ
  have hN0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hprob (d : CavDis[N, M]) : IsProbabilityMeasure (G d) := hG d ▸
    isProbabilityMeasure_shcherbinaTirozziCavityGibbs hκ0 hrr ht1 (fun _ => hum) (fun _ => hu0)
      d.2.1 d.2.2
  have hE : Measurable fun p : CavDis[N, M] × ℝ^(N + 1) =>
      -shcherbinaTirozziCavityHamiltonian κ h r rBar t p.1.1 (fun _ => u) p.1.2.1 p.1.2.2 p.2 :=
    (measurable_shcherbinaTirozziCavityHamiltonian κ h r rBar t (fun _ => hum)).neg
  have hsq (d : CavDis[N, M]) := h319 N M 1 κ h r rBar t d.1 u d.2.1 d.2.2
    hκ hh ht0 ht1 hrr hrr_diff hM (by omega) hum hu0 hD (hG d)
  simp only [mul_one, pow_one] at hsq
  have hGm : Measurable G := funext hG ▸ Measure.measurable_tilted volume hE
  have hline (d Δ : CavDis[N, M]) := h316 N M κ h r rBar t d.1 Δ.1 u d.2.1 Δ.2.1 d.2.2 Δ.2.2
    hκ hh ht0 ht1 hrr hrr_diff hM hu hu0 hD hud hD1 hD2
  refine hmain N M k r (hrR.trans (le_max_left R 0)) hM hk G hGm (by fun_prop)
    (fun d => ?_) (fun d Δ => by simp only [hG]; exact hline d Δ)
    fun d => h335 N M k κ h r rBar t d.1 u d.2.1 d.2.2 hκ hh ht0 ht1 hrr hrr_diff hM (by omega)
      hu hu0 hD (G d) (hG d)
  rw [abs_of_nonneg (integral_nonneg fun τ => mul_nonneg (inv_nonneg.2 hN0.le) (sq_nonneg _)),
    integral_const_mul, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hsq d).2 (inv_nonneg.2 hN0.le)

/-- **Talagrand, Eq. (3.111) (uniform-in-`t` Theorem 3.1.18) for `R_{1,2}`:** for `4 k ≤ N + 1`,
`ν_t ((R_{1,2} - ν_t (R_{1,2})) ^ (2 k)) ≤ (K k / (N + 1)) ^ k`, uniformly in `t ∈ [0, 1]`,
where `K` depends only on `κ₀, h₀, D, R, R_diff`. -/
theorem exists_integral_shcherbinaTirozziCavity_overlap_sub_pow_le
    (κ₀ h₀ D R R_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M k : ℕ) (κ h t rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → 0 ≤ t → t ≤ 1 → rBar ≤ r → (r : ℝ) ≤ R →
      (r : ℝ) - rBar ≤ R_diff → M ≤ 10 * (N + 1) → 4 * k ≤ N + 1 →
      ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) → (∀ x, -D * (1 + |x|) ≤ u x) →
      Differentiable ℝ u → (∀ x, |deriv u x| ≤ D) →
      (∀ a b, |deriv u a - deriv u b| ≤ D * |a - b|) →
      ∀ G : CavDis[N, M] → Measure (ℝ^(N + 1)), (∀ d, G d = volume.tilted fun σ =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u) d.2.1 d.2.2 σ) →
      Integrable (fun d => ∫ p, (((N : ℝ) + 1)⁻¹ * ⟪p.1, p.2⟫ -
            ∫ e, ∫ q, ((N : ℝ) + 1)⁻¹ * ⟪q.1, q.2⟫ ∂((G e).prod (G e)) ∂cavLaw[N, M, r]) ^ (2 * k)
            ∂((G d).prod (G d))) cavLaw[N, M, r] ∧
        ∫ d, ∫ p, (((N : ℝ) + 1)⁻¹ * ⟪p.1, p.2⟫ -
            ∫ e, ∫ q, ((N : ℝ) + 1)⁻¹ * ⟪q.1, q.2⟫ ∂((G e).prod (G e)) ∂cavLaw[N, M, r]) ^ (2 * k)
            ∂((G d).prod (G d)) ∂cavLaw[N, M, r] ≤
          (K * k / ((N : ℝ) + 1)) ^ k := by
  obtain ⟨K₉, hK₉, h319⟩ :=
    exists_integral_sq_norm_pow_shcherbinaTirozziCavity_le κ₀ h₀ D R_diff hκ₀
  obtain ⟨K₁₁, hK₁₁, h334⟩ :=
    exists_integral_shcherbinaTirozziCavity_overlap_sub_mean_pow_le κ₀ h₀ D R_diff hκ₀
  obtain ⟨K₁₆, hK₁₆, h316⟩ :=
    exists_hasDerivAt_integral_shcherbinaTirozziCavity_overlap_line κ₀ h₀ D R_diff hκ₀
  obtain ⟨K, hK, hmain⟩ := exists_integral_integral_sub_pow_le_of_cavityDisorder_gradient
    hK₉ hK₁₁ hK₁₆ (le_max_right R 0)
  refine ⟨K, hK,
    fun N M k κ h t rBar r u hκ hh ht0 ht1 hrr hrR hrr_diff hM hk hu hu0 hD hud hD1 hD2
      G hG => ?_⟩
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  have hum := hu.measurable_of_univ
  have hN0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hprob (d : CavDis[N, M]) : IsProbabilityMeasure (G d) := hG d ▸
    isProbabilityMeasure_shcherbinaTirozziCavityGibbs hκ0 hrr ht1 (fun _ => hum) (fun _ => hu0)
      d.2.1 d.2.2
  have hE : Measurable fun p : CavDis[N, M] × ℝ^(N + 1) =>
      -shcherbinaTirozziCavityHamiltonian κ h r rBar t p.1.1 (fun _ => u) p.1.2.1 p.1.2.2 p.2 :=
    (measurable_shcherbinaTirozziCavityHamiltonian κ h r rBar t (fun _ => hum)).neg
  have hsq (d : CavDis[N, M]) := h319 N M 1 κ h r rBar t d.1 u d.2.1 d.2.2
    hκ hh ht0 ht1 hrr hrr_diff hM (by omega) hum hu0 hD (hG d)
  simp only [mul_one, pow_one] at hsq
  have hGm : Measurable G := funext hG ▸ Measure.measurable_tilted volume hE
  have hnorm (d : CavDis[N, M]) : MemLp (fun σ : ℝ^(N + 1) => σ) 2 (G d) :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 (hsq d).1
  have h1 (d : CavDis[N, M]) := (hnorm d).integrable one_le_two
  refine hmain N M k r (hrR.trans (le_max_left R 0)) hM hk (fun d => (G d).prod (G d))
    (hGm.measure_prod hGm) (by fun_prop) (fun d => ?_)
    (fun d Δ => h316 N M κ h r rBar t d.1 Δ.1 u d.2.1 Δ.2.1 d.2.2 Δ.2.2
      hκ hh ht0 ht1 hrr hrr_diff hM hu hu0 hD hud hD1 hD2 (fun s => G (d + s • Δ)) fun _ => hG _)
    fun d => h334 N M k κ h r rBar t d.1 u d.2.1 d.2.2 hκ hh ht0 ht1 hrr hrr_diff hM (by omega)
      hu hu0 hD (G d) (hG d)
  rw [integral_const_mul_inner_prod_self (h1 d),
    abs_of_nonneg (mul_nonneg (inv_nonneg.2 hN0.le) (sq_nonneg _)), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((sq_norm_integral_le_integral_sq_norm (hnorm d)).trans
    (hsq d).2) (inv_nonneg.2 hN0.le)

end SpinGlasses

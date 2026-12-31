/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.PerturbationFamily
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianSeries
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ObservableConcentration
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.GaussianPerturbation

/-!
# The Ghirlanda–Guerra identities at one parameter with a small second difference

Perturb the energy of a random Gibbs measure by the Gaussian series `∑' q, b q y q (c a q ⬝ᵥ ω q)`.
Let `F y` be the mean free energy for the parameters `y`. `PerturbationFamily.lean` proves the
Ghirlanda–Guerra identities on average over `y`. This file has a criterion for a single `y`: the
second difference of `F` in the coordinate `y p` is small. This holds for example at a point where
`F` plus a smooth function of `y` has a maximum, because then `F` is below a parabola that touches
it at `y`. In proofs of upper bounds by comparison on an enlarged space of parameters, all
parameters are fixed by such a condition, so an average over the parameters is not available.

## Main results

* `ProbabilityTheory.mul_abs_gibbs_replica_defect_le_of_second_difference`: one perturbing field.
* `ProbabilityTheory.abs_perturbation_defect_le_of_second_difference`: the countable family;
  `ProbabilityTheory.abs_perturbation_defect_le_of_second_difference_of_measurePreserving`: the same
  for a disorder space that stores the independent parts in another order.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Lemma 5.5.
* [J.-C. Mourrat, *Nonconvex interactions in mean-field spin glasses*, Probab. Math. Phys., 2021],
  Section 4.
* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Sections 3.2 and 3.7.
-/

@[expose] public section

open MeasureTheory Finset Function
open scoped Matrix

namespace ProbabilityTheory

section OneField

variable {α R Ω₀ Ω : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α] [Fintype R] [DecidableEq R] [MeasurableSpace Ω₀] [MeasurableSpace Ω]
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {P : Measure Ω} {X : Ω₀ → α → ℝ} {g : α → Ω → ℝ}
  {C : α → α → ℝ} {s v : ℝ}

/-- **The identities at one value of the coefficient.** Let `φ x` be the free energy of the energy
`X + x s g`, where `g` is an independent Gaussian field with the covariance `C` and `C a a = 1`. Let
`|Φ| ≤ 1` be a function of `n = |R|` replicas, and let `x ≥ 0`. If `𝔼|φ - 𝔼 φ| ≤ v` at the points
`x - y`, `x`, `x + y`, and the second difference `𝔼 φ (x + y) + 𝔼 φ (x - y) - 2 𝔼 φ x` is at most
`κ`, then `y x s²` times the defect in the Ghirlanda–Guerra identities is at most
`log 2 + κ + 3 v`. -/
theorem mul_abs_gibbs_replica_defect_le_of_second_difference
    (hX : ∀ a, AEMeasurable (fun ω => X ω a) P₀)
    (hZ : Integrable (fun ω => Real.log (∑ a, Real.exp (X ω a))) P₀)
    (hg : HasGaussianLaw (fun ω a => g a ω) P) (hg0 : ∀ a, ∫ ω, g a ω ∂P = 0)
    (hC : ∀ a b, C a b = ∫ ω, g a ω * g b ω ∂P) (hC1 : ∀ a, C a a = 1) (hs : 0 ≤ s)
    {φ : ℝ → Ω₀ × Ω → ℝ}
    (hφ : ∀ x ω, φ x ω = Real.log (∑ a, Real.exp (X ω.1 a + x * (s * g a ω.2)))) {x y κ : ℝ}
    (hx : 0 ≤ x) (hy : 0 < y)
    (hv : ∀ t ∈ ({x - y, x, x + y} : Set ℝ),
      ∫ ω, |φ t ω - ∫ ω', φ t ω' ∂(P₀.prod P)| ∂(P₀.prod P) ≤ v)
    (hκ : ∫ ω, φ (x + y) ω ∂(P₀.prod P) + ∫ ω, φ (x - y) ω ∂(P₀.prod P) -
      2 * ∫ ω, φ x ω ∂(P₀.prod P) ≤ κ) {G : Ω₀ × Ω → Measure α}
    (hG : ∀ ω, G ω = Measure.count.tilted fun a => X ω.1 a + x * (s * g a ω.2))
    (r₀ : R) {Φ : (R → α) → ℝ} (hΦ : ∀ σ, |Φ σ| ≤ 1) :
    y * x * s ^ 2 * |(∫ ω, ∫ τ, Φ (fun r => τ (some r)) *
          (∑ r ∈ univ.erase r₀, C (τ (some r₀)) (τ (some r)) -
            Fintype.card R * C (τ (some r₀)) (τ none)) ∂(Measure.pi fun _ : Option R => G ω)
              ∂(P₀.prod P)) +
        (∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => G ω) ∂(P₀.prod P)) *
        ∫ ω, ∫ τ, C (τ 0) (τ 1) ∂(Measure.pi fun _ : Fin 2 => G ω) ∂(P₀.prod P)| ≤
      Real.log 2 + κ + 3 * v := by
  have hP := hg.isProbabilityMeasure
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ ω, ∫ a, g a ω.2 ∂G ω ∂(P₀.prod P) := ⟨_, rfl⟩
  have h1 := abs_gibbs_replica_defect_le hX hg hg0 hC hC1 (mul_nonneg hx hs) hG hm r₀ hΦ
  have h2 := mul_integral_integral_abs_sub_count_tilted_le (P := P₀.prod P)
    (X := fun ω => X ω.1) (b := fun ω a => s * g a ω.2) (fun a => (hX a).comp_fst)
    (fun a => ((hg.eval a).integrable.comp_snd P₀).const_mul s) (hZ.comp_fst P) hφ
    (m := s * m) (t := x) (by simp only [hm, hG, integral_const_mul]) hy hv
  have hscale : ∀ ω a, |s * g a ω - s * m| = s * |g a ω - m| := fun ω a => by
    rw [← mul_sub, abs_mul, abs_of_nonneg hs]
  simp only [hscale, integral_const_mul, ← hG] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hy.le hs)
  linarith

end OneField

variable {α τ Ω₀ : Type*} [Countable τ] {ρ : τ → Type*} [∀ p, Fintype (ρ p)]
  [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {H : Ω₀ → α → ℝ}
  {c : α → ∀ p, ρ p → ℝ} {b : τ → ℝ} [Fintype α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {R : Type*} [Fintype R] [DecidableEq R]
  {G : (τ → ℝ) → (Ω₀ × ∀ p, ρ p → ℝ) → Measure α} {v : ℝ}

/-- **The Ghirlanda–Guerra identities at one point with a small second difference** (Lemma 5.5 of
the perceptron paper, for a fixed size). Let `φ y` be the free energy for the parameters `y`. Let
`x` be bounded parameters, let the weights `b` be nonnegative, and let `b p > 0` and `x p > 0`.
Suppose that, along the coordinate `p`,
`𝔼|φ - 𝔼 φ| ≤ v` at the points `x p - y`, `x p`, `x p + y`, and the second difference of `𝔼 φ` at
`x p` with the step `y` is at most `κ`. Then the defect in the identities for the covariance
`c a p ⬝ᵥ c a' p`, for a function `|Φ| ≤ 1` of `n = |R|` replicas and the parameters `x`, is at most
`(log 2 + κ + 3 v) / (y x_p b_p²)`. -/
theorem abs_perturbation_defect_le_of_second_difference [DecidableEq τ]
    (hH : ∀ a, Measurable fun ω => H ω a)
    (hZ : Integrable (fun ω => Real.log (∑ a, Real.exp (H ω a))) P₀)
    (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) (hc : ∀ a p, c a p ⬝ᵥ c a p = 1)
    (hG : ∀ y ω, G y ω = Measure.count.tilted fun a =>
      H ω.1 a + ∑' q, ((b q * y q) • c a q) ⬝ᵥ ω.2 q)
    {φ : (τ → ℝ) → (Ω₀ × ∀ p, ρ p → ℝ) → ℝ} (hφ : ∀ y ω, φ y ω =
      Real.log (∑ a, Real.exp (H ω.1 a + ∑' q, ((b q * y q) • c a q) ⬝ᵥ ω.2 q)))
    {x : τ → ℝ} {K : ℝ} (hx : ∀ q, |x q| ≤ K) {p : τ} (hbp : 0 < b p) (hxp : 0 < x p) {y κ : ℝ}
    (hy : 0 < y)
    (hv : ∀ t ∈ ({x p - y, x p, x p + y} : Set ℝ), ∫ ω, |φ (update x p t) ω -
      ∫ ω', φ (update x p t) ω' ∂(P₀.prod gaussianField[ρ])| ∂(P₀.prod gaussianField[ρ]) ≤ v)
    (hκ : ∫ ω, φ (update x p (x p + y)) ω ∂(P₀.prod gaussianField[ρ]) +
      ∫ ω, φ (update x p (x p - y)) ω ∂(P₀.prod gaussianField[ρ]) -
        2 * ∫ ω, φ x ω ∂(P₀.prod gaussianField[ρ]) ≤ κ)
    (r₀ : R) {Φ : (R → α) → ℝ} (hΦ : ∀ σ, |Φ σ| ≤ 1) :
    |(∫ ω, ∫ σ, Φ (fun r => σ (some r)) *
          (∑ r ∈ univ.erase r₀, c (σ (some r₀)) p ⬝ᵥ c (σ (some r)) p -
            Fintype.card R * (c (σ (some r₀)) p ⬝ᵥ c (σ none) p))
              ∂(Measure.pi fun _ : Option R => G x ω) ∂(P₀.prod gaussianField[ρ])) +
        (∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => G x ω) ∂(P₀.prod gaussianField[ρ])) *
        ∫ ω, ∫ σ, c (σ 0) p ⬝ᵥ c (σ 1) p ∂(Measure.pi fun _ : Fin 2 => G x ω)
          ∂(P₀.prod gaussianField[ρ])| ≤
      (Real.log 2 + κ + 3 * v) / (y * x p * b p ^ 2) := by
  have hid := fun t => identDistrib_perturbation_update (P₀ := P₀) hH hb hb0 hc
    hx p t
  have hx0 : ∀ q, |update x p 0 q| ≤ K := fun q => by
    rcases eq_or_ne q p with rfl | hq
    · simpa using (abs_nonneg _).trans (hx q)
    · simpa [hq] using hx q
  have hser : ∀ a, Integrable (fun ω : Ω₀ × ∀ p, ρ p → ℝ =>
      ∑' q, ((b q * update x p 0 q) • c a q) ⬝ᵥ ω.2 q) (P₀.prod gaussianField[ρ]) := fun a =>
    (integrable_tsum_dotProduct
      (summable_sqrt_smul_dotProduct hb hb0 hc hx0 a)).comp_snd P₀
  have hH' : ∀ a, AEMeasurable (fun ω : Ω₀ × ∀ p, ρ p → ℝ => H ω.1 a) (P₀.prod gaussianField[ρ]) :=
    fun a => ((hH a).comp measurable_fst).aemeasurable
  have hXZ := (hasDerivAt_integral_log_sum_exp_add_mul_random hH' hser
    (hZ.comp_fst gaussianField[ρ]) 1).1
  simp only [one_mul] at hXZ
  -- the free energies and their deviations, written with an independent field in the direction `p`
  have hlog : Measurable fun u : α → ℝ => Real.log (∑ a, Real.exp (u a)) := by fun_prop
  have h1 := fun t => ((hid t).comp hlog).integral_eq
  have h2 := fun t => ((hid t).comp (u := fun u : α → ℝ => |Real.log (∑ a, Real.exp (u a)) -
    ∫ ω, φ (update x p t) ω ∂(P₀.prod gaussianField[ρ])|) (by fun_prop)).integral_eq
  simp only [comp_def, ← hφ] at h1 h2
  have hR := integral_gibbs_perturbation_update (P₀ := P₀) hH hb hb0 hc hG hx p
    (x p) Φ
  have hR' := integral_gibbs_perturbation_update (P₀ := P₀) hH hb hb0 hc hG hx p
    (x p) fun σ : Option R → α => Φ (fun r => σ (some r)) *
      (∑ r ∈ univ.erase r₀, c (σ (some r₀)) p ⬝ᵥ c (σ (some r)) p -
        Fintype.card R * (c (σ (some r₀)) p ⬝ᵥ c (σ none) p))
  have h2' := integral_gibbs_perturbation_update (P₀ := P₀) hH hb hb0 hc hG hx p
    (x p) fun σ : Fin 2 → α => c (σ 0) p ⬝ᵥ c (σ 1) p
  simp only [update_eq_self] at hR hR' h2'
  rw [le_div_iff₀' (by positivity), hR, hR', h2']
  exact mul_abs_gibbs_replica_defect_le_of_second_difference
    (P₀ := P₀.prod gaussianField[ρ]) (P := Measure.pi fun _ : ρ p => gaussianReal 0 1)
    (X := fun ω a => H ω.1 a + ∑' q, ((b q * update x p 0 q) • c a q) ⬝ᵥ ω.2 q)
    (g := fun a ω => c a p ⬝ᵥ ω) (C := fun a a' => c a p ⬝ᵥ c a' p) (s := b p)
    (φ := fun t ω => Real.log (∑ a, Real.exp
      ((H ω.1.1 a + ∑' q, ((b q * update x p 0 q) • c a q) ⬝ᵥ ω.1.2 q) +
        t * (b p * (c a p ⬝ᵥ ω.2)))))
    (fun a => (hH' a).add (hser a).aemeasurable) hXZ
    (hasGaussianLaw_dotProduct_family fun a => c a p)
    (fun a => integral_dotProduct_pi_gaussianReal (c a p))
    (fun a a' => (integral_dotProduct_mul_dotProduct_pi_gaussianReal (c a p) (c a' p)).symm)
    (fun a => hc a p) hbp.le (fun _ _ => rfl) hxp.le hy
    (fun t ht => by simpa only [h1, h2] using hv t ht) (by simpa only [h1, update_eq_self] using hκ)
    (fun _ => rfl) r₀ hΦ

/-- **The Ghirlanda–Guerra identities at one point with a small second difference**, for a disorder
space `Ω` with a measure-preserving equivalence `e` to the product of the disorder of `H` and the
disorder of the perturbation. This form applies when the independent parts are stored in another
order. -/
theorem abs_perturbation_defect_le_of_second_difference_of_measurePreserving [DecidableEq τ]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (e : Ω ≃ᵐ Ω₀ × ∀ p, ρ p → ℝ)
    (he : MeasurePreserving e P (P₀.prod gaussianField[ρ]))
    (hH : ∀ a, Measurable fun ω => H ω a)
    (hZ : Integrable (fun ω => Real.log (∑ a, Real.exp (H (e ω).1 a))) P)
    (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) (hc : ∀ a p, c a p ⬝ᵥ c a p = 1)
    {G : (τ → ℝ) → Ω → Measure α} (hG : ∀ y ω, G y ω = Measure.count.tilted fun a =>
      H (e ω).1 a + ∑' q, ((b q * y q) • c a q) ⬝ᵥ (e ω).2 q)
    {φ : (τ → ℝ) → Ω → ℝ} (hφ : ∀ y ω, φ y ω =
      Real.log (∑ a, Real.exp (H (e ω).1 a + ∑' q, ((b q * y q) • c a q) ⬝ᵥ (e ω).2 q)))
    {x : τ → ℝ} {K : ℝ} (hx : ∀ q, |x q| ≤ K) {p : τ} (hbp : 0 < b p) (hxp : 0 < x p) {y κ : ℝ}
    (hy : 0 < y)
    (hv : ∀ t ∈ ({x p - y, x p, x p + y} : Set ℝ),
      ∫ ω, |φ (update x p t) ω - ∫ ω', φ (update x p t) ω' ∂P| ∂P ≤ v)
    (hκ : ∫ ω, φ (update x p (x p + y)) ω ∂P + ∫ ω, φ (update x p (x p - y)) ω ∂P -
      2 * ∫ ω, φ x ω ∂P ≤ κ)
    (r₀ : R) {Φ : (R → α) → ℝ} (hΦ : ∀ σ, |Φ σ| ≤ 1) :
    |(∫ ω, ∫ σ, Φ (fun r => σ (some r)) *
          (∑ r ∈ univ.erase r₀, c (σ (some r₀)) p ⬝ᵥ c (σ (some r)) p -
            Fintype.card R * (c (σ (some r₀)) p ⬝ᵥ c (σ none) p))
              ∂(Measure.pi fun _ : Option R => G x ω) ∂P) +
        (∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => G x ω) ∂P) *
        ∫ ω, ∫ σ, c (σ 0) p ⬝ᵥ c (σ 1) p ∂(Measure.pi fun _ : Fin 2 => G x ω)
          ∂P| ≤
      (Real.log 2 + κ + 3 * v) / (y * x p * b p ^ 2) := by
  have hI (g : Ω → ℝ) : ∫ ω, g (e.symm ω) ∂(P₀.prod gaussianField[ρ]) = ∫ ω, g ω ∂P :=
    (he.symm e).integral_comp' g
  have hZ₀ : Integrable (fun ω => Real.log (∑ a, Real.exp (H ω a))) P₀ :=
    ((measurePreserving_fst.comp he).integrable_comp
      (by fun_prop : Measurable _).aestronglyMeasurable).1 hZ
  have h := abs_perturbation_defect_le_of_second_difference (P₀ := P₀) hH hZ₀ hb hb0 hc
    (G := fun y ω => G y (e.symm ω)) (fun y ω => by simp only [hG, e.apply_symm_apply])
    (φ := fun y ω => φ y (e.symm ω)) (fun y ω => by simp only [hφ, e.apply_symm_apply]) hx hbp hxp
    hy (v := v) (κ := κ)
    (fun t ht => by
      rw [hI (φ _), hI fun ω => |φ (update x p t) ω - ∫ ω', φ (update x p t) ω' ∂P|]
      exact hv t ht)
    (by rw [hI (φ _), hI (φ _), hI (φ _)]; exact hκ) r₀ hΦ
  rwa [hI fun ω => ∫ σ, Φ (fun r => σ (some r)) *
      (∑ r ∈ univ.erase r₀, c (σ (some r₀)) p ⬝ᵥ c (σ (some r)) p -
        Fintype.card R * (c (σ (some r₀)) p ⬝ᵥ c (σ none) p))
          ∂(Measure.pi fun _ : Option R => G x ω),
    hI fun ω => ∫ σ, Φ σ ∂(Measure.pi fun _ : R => G x ω),
    hI fun ω => ∫ σ, c (σ 0) p ⬝ᵥ c (σ 1) p ∂(Measure.pi fun _ : Fin 2 => G x ω)] at h

end ProbabilityTheory

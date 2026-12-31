/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiCoordinates
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.RatioExpTilt
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ExchangeableDisorder
import LeanMachineLearning.ForMathlib.Probability.Gibbs.WeakRandomField
import LeanMachineLearning.ForMathlib.Probability.Moments.SumMeanAbsoluteDeviation
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Tilted
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# The Ghirlanda–Guerra identities from weak independent terms of the energy

Let the energy of a configuration `s` in a finite set `S` be `∑ a, U s (x a)`, for independent
points `x a` with the same law `μ`. Suppose that the points in a set `A` have the weak energy `U s x
= ε w s x`, where `w` is bounded, vanishes outside `A`, and has mean zero and the covariance `κ`
with a constant diagonal `κ₀`. An example is a perceptron in which some of the patterns have a weak
activation function.

The sum `W s = ∑ a, w s (x a)` takes the place of the Gaussian perturbation in the usual proof of
the Ghirlanda–Guerra identities. Its average with a function `Φ` of the replicas is computed in two
ways. Since each term is weak, a second-order expansion gives a formula as for Gaussian integration
by parts. If `W` is close to a constant, then the average is almost a product. The comparison gives
the identities for `κ` with an error that is explicit for a finite number of points. No Gaussian
variable and no average over the coefficient `ε` is used.

## Main results

* `ProbabilityTheory.abs_integral_replica_mul_sum_weak_sub_le`: the average of `Φ W` from the
  second-order expansion.
* `ProbabilityTheory.abs_integral_replica_succ_sub_mul_le`: one more point changes the average of
  `Φ` by little.
* `ProbabilityTheory.abs_integral_replica_mul_sub_mul_le`: the average of `Φ W` is almost a product
  if `W` is almost constant. This is a statement for any random energy.
* `ProbabilityTheory.mul_abs_ghirlandaGuerra_defect_weak_le`: the bound for the defect in the
  identities.
* `ProbabilityTheory.tendsto_ghirlandaGuerra_defect_weak`: the identities in the limit.
-/

@[expose] public section

open MeasureTheory Function Set Filter Topology

namespace ProbabilityTheory

/-- **The average of a product with a quantity that is almost constant.** Let `f ω` be a random
energy on a finite set, and let `|Φ| ≤ 1` be a function of the replicas. The mean of `Φ W(τ^{r₀})`
differs from `c` times the mean of `Φ` by at most the mean of `|W - c|`. -/
theorem abs_integral_replica_mul_sub_mul_le {Ω S R : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Finite S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [Fintype R] {f : Ω → S → ℝ} (hf : ∀ s, Measurable fun ω => f ω s)
    {Φ : (R → S) → ℝ} {W : Ω → S → ℝ} (hW : ∀ s, Measurable fun ω => W ω s) {C : ℝ}
    (hWC : ∀ ω s, |W ω s| ≤ C) (hΦ1 : ∀ σ, |Φ σ| ≤ 1) (r₀ : R) (c : ℝ) :
    |∫ ω, ∫ τ, Φ τ * W ω (τ r₀) ∂(Measure.pi fun _ : R => Measure.count.tilted (f ω)) ∂P -
      (∫ ω, ∫ τ, Φ τ ∂(Measure.pi fun _ : R => Measure.count.tilted (f ω)) ∂P) * c| ≤
      ∫ ω, ∫ s, |W ω s - c| ∂(Measure.count.tilted (f ω)) ∂P := by
  have hp (ω : Ω) : IsProbabilityMeasure (Measure.count.tilted (f ω)) :=
    isProbabilityMeasure_tilted .of_finite
  have hi (Θ : Ω → (R → S) → ℝ) (hΘ : ∀ σ, Measurable fun ω => Θ ω σ) (K : ℝ)
      (hK : ∀ ω σ, |Θ ω σ| ≤ K) :=
    integrable_integral_pi_count_tilted_of_bound (μ := P) f hf Θ hΘ K hK
  have hF (ω : Ω) (τ : R → S) : |Φ τ * W ω (τ r₀)| ≤ C := (abs_mul _ _).trans_le
    ((mul_le_of_le_one_left (abs_nonneg _) (hΦ1 τ)).trans (hWC _ _))
  have hD (ω : Ω) (s : S) : |W ω s - c| ≤ C + |c| :=
    (abs_sub _ _).trans (add_le_add (hWC ω s) le_rfl)
  have e (ω : Ω) : ∫ s, |W ω s - c| ∂(Measure.count.tilted (f ω)) =
      ∫ τ, |W ω (τ r₀) - c| ∂(Measure.pi fun _ : R => Measure.count.tilted (f ω)) :=
    (integral_comp_eval (μ := fun _ : R => Measure.count.tilted (f ω)) (i := r₀)
      (f := fun s => |W ω s - c|) (measurable_of_finite _).aestronglyMeasurable).symm
  simp only [e]
  have h1 := hi _ (fun τ => (hW (τ r₀)).const_mul (Φ τ)) C hF
  have h2 := (hi (fun _ => Φ) (fun _ => measurable_const) 1 fun _ => hΦ1).mul_const c
  have h3 := hi (fun ω τ => |W ω (τ r₀) - c|) (fun τ => ((hW _).sub_const c).norm) (C + |c|)
    fun ω τ => (abs_abs _).trans_le (hD ω _)
  rw [← integral_mul_const, ← integral_sub h1 h2]
  refine abs_integral_le_integral_abs.trans (integral_mono (h1.sub h2).abs h3 fun ω => ?_)
  dsimp only
  rw [← integral_mul_const, ← integral_sub .of_finite .of_finite]
  refine abs_integral_le_integral_abs.trans (integral_mono .of_finite .of_finite fun τ => ?_)
  dsimp only
  rw [← mul_sub, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hΦ1 τ)

/-- The comparison of the two formulas for the averages, as a statement for real numbers. -/
private theorem mul_abs_defect_le {XR X1 M ε κ₀ a a' G e c TR T1 δ K : ℝ} (hM : 0 < M)
    (h1 : |XR - M * (ε * (κ₀ * a + G))| ≤ M * TR) (h2 : |X1 - M * (ε * (κ₀ - e))| ≤ M * T1)
    (h3 : |XR - a' * c| ≤ δ) (h4 : |X1 - c| ≤ δ) (ha : |a'| ≤ 1) (hK : |κ₀ - e| ≤ K) :
    |ε| * |G + a * e| ≤ 2 * δ / M + TR + T1 + |ε| * (K * |a' - a|) := by
  have e1 : M * (ε * (G + a * e)) = -(XR - M * (ε * (κ₀ * a + G))) + (XR - a' * c) +
      -(a' * (X1 - c)) + a' * (X1 - M * (ε * (κ₀ - e))) + M * (ε * ((κ₀ - e) * (a' - a))) := by
    ring
  have h (x y : ℝ) (hy : |x| ≤ y) : |a' * x| ≤ y :=
    (abs_mul _ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _) ha).trans hy)
  have h5 : |M * (ε * ((κ₀ - e) * (a' - a)))| ≤ M * (|ε| * (K * |a' - a|)) := by
    rw [abs_mul, abs_of_pos hM, abs_mul, abs_mul]
    gcongr
  have h6 : M * (|ε| * |G + a * e|) ≤ M * (2 * δ / M + TR + T1 + |ε| * (K * |a' - a|)) := by
    calc M * (|ε| * |G + a * e|) = |M * (ε * (G + a * e))| := by
          rw [abs_mul, abs_of_pos hM, abs_mul]
      _ ≤ M * TR + δ + δ + M * T1 + M * (|ε| * (K * |a' - a|)) := by
          rw [e1]
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
            ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ h3)) ?_))
              (h _ _ h2))) h5)
          · rwa [abs_neg]
          · rw [abs_neg]; exact h _ _ h4
      _ = _ := by field_simp; ring
  exact le_of_mul_le_mul_left h6 hM

variable {S X R : Type*} [Finite S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace X] [Fintype R] {μ : Measure X} [IsProbabilityMeasure μ] {U w : S → X → ℝ}
  {A : Set X} {B ε : ℝ} {κ : S → S → ℝ} {Φ : (R → S) → ℝ}

/-- The Gibbs measure on the finite set `S` for the energy `∑ a, U s (x a)`. -/
local notation "gibbs[" x "]" =>
  Measure.tilted (Measure.count : Measure S) fun s => ∑ a, U s (x a)

/-- **The average of the sum of the weak terms.** Let `U s x = ε w s x` for `x ∈ A`, and let `w` be
bounded by `B` and zero outside `A`, with mean zero and the covariance `κ`. Let `|Φ| ≤ 1` be a
function of `n = |R|` replicas. The average of `Φ ∑ a, w (τ^{r₀}) (x a)` over `M + 1` points and the
replicas is `(M + 1) ε` times the average of `Φ (∑ᵣ κ(τ^{r₀}, τʳ) - n κ(τ^{r₀}, τ^{n+1}))` over `M`
points and `n + 1` replicas, up to `(M + 1) O(ε²)`. -/
theorem abs_integral_replica_mul_sum_weak_sub_le (hU : ∀ s, Measurable (U s))
    (hw : ∀ s, Measurable (w s)) (hB : ∀ s x, |w s x| ≤ B)
    (hUw : ∀ x ∈ A, ∀ s, U s x = ε * w s x) (hwA : ∀ x ∉ A, ∀ s, w s x = 0)
    (h0 : ∀ s, ∫ x, w s x ∂μ = 0) (hκ : ∀ s t, ∫ x, w s x * w t x ∂μ = κ s t)
    (hΦ1 : ∀ σ, |Φ σ| ≤ 1) (r₀ : R) (M : ℕ) :
    |∫ x, ∫ τ, Φ τ * ∑ a, w (τ r₀) (x a) ∂(Measure.pi fun _ : R => gibbs[x])
        ∂(Measure.pi fun _ : Fin (M + 1) => μ) -
      (M + 1 : ℝ) * (ε * ∫ x, ∫ τ, Φ (fun r => τ (some r)) *
        (∑ r, κ (τ (some r₀)) (τ (some r)) - Fintype.card R * κ (τ (some r₀)) (τ none))
          ∂(Measure.pi fun _ : Option R => gibbs[x]) ∂(Measure.pi fun _ : Fin M => μ))| ≤
      (M + 1 : ℝ) * (3 * Real.exp (2 * (Fintype.card R * (|ε| * B))) * B *
        (Fintype.card R * (|ε| * B)) ^ 2) := by
  have hE {m : ℕ} (s : S) : Measurable fun x : Fin m → X => ∑ a, U s (x a) :=
    Finset.measurable_fun_sum _ fun a _ => (hU s).comp (measurable_pi_apply a)
  have hp {m : ℕ} (x : Fin m → X) : IsProbabilityMeasure gibbs[x] :=
    isProbabilityMeasure_tilted .of_finite
  have hF (τ : R → S) (y : X) : |Φ τ * w (τ r₀) y| ≤ B := (abs_mul _ _).trans_le
    ((mul_le_of_le_one_left (abs_nonneg _) (hΦ1 τ)).trans (hB _ _))
  -- a pattern outside `A` does not contribute, and a pattern in `A` has the energy `ε w`
  have h1 (x : Fin M → X) (y : X) : ∫ τ, Φ τ * w (τ r₀) y
      ∂(Measure.pi fun _ : R => gibbs[x].tilted fun s => U s y) =
        ∫ τ, Φ τ * w (τ r₀) y ∂(Measure.pi fun _ : R => gibbs[x].tilted fun s => ε * w s y) := by
    by_cases hy : y ∈ A
    · simp only [hUw y hy]
    · simp only [hwA y hy, mul_zero, integral_zero]
  have h2 (x : Fin M → X) := abs_integral_integral_pi_tilted_mul_sub_le (G := gibbs[x]) (P := μ)
    (measurable_from_prod_countable_right hw) hB h0 hκ (measurable_of_finite Φ) hΦ1 r₀ ε
  have h3 := integral_integral_sum_pi_count_tilted_eq_mul_fresh (μ := μ) hU
    (Φ := fun (τ : R → S) y => Φ τ * w (τ r₀) y) (fun τ => (hw _).const_mul _) hF M
  simp only [← Finset.mul_sum, h1] at h3
  have i1 : Integrable (fun x : Fin M → X => ∫ y, ∫ τ, Φ τ * w (τ r₀) y
      ∂(Measure.pi fun _ : R => gibbs[x].tilted fun s => ε * w s y) ∂μ)
        (Measure.pi fun _ : Fin M => μ) := by
    simp only [tilted_tilted (μ := (Measure.count : Measure S)) .of_finite]
    have hp' (x : Fin M → X) (y : X) : IsProbabilityMeasure ((Measure.count : Measure S).tilted
        ((fun s => ∑ a, U s (x a)) + fun s => ε * w s y)) := isProbabilityMeasure_tilted .of_finite
    refine .of_bound (Measurable.stronglyMeasurable (measurable_integral_pi_count_tilted
      (Ω := (Fin M → X) × X) (g := fun p => (fun s => ∑ a, U s (p.1 a)) + fun s => ε * w s p.2)
      (Θ := fun p τ => Φ τ * w (τ r₀) p.2) (fun s => ((hE s).comp measurable_fst).add
        (((hw s).comp measurable_snd).const_mul ε)) fun τ => ((hw _).comp
          measurable_snd).const_mul _)).integral_prod_right'.aestronglyMeasurable B
            (ae_of_all _ fun x => ?_)
    exact abs_integral_le_of_forall_abs_le _ fun y => abs_integral_le_of_forall_abs_le _ fun τ =>
      hF τ y
  have i2 : Integrable (fun x : Fin M → X => ε * ∫ τ, Φ (fun r => τ (some r)) *
      (∑ r, κ (τ (some r₀)) (τ (some r)) - Fintype.card R * κ (τ (some r₀)) (τ none))
        ∂(Measure.pi fun _ : Option R => gibbs[x])) (Measure.pi fun _ : Fin M => μ) :=
    (integrable_integral_pi_count_tilted_det (fun s => (hE s).aemeasurable) _).const_mul ε
  rw [h3, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ M + 1)]
  rw [← integral_const_mul, ← integral_sub i1 i2]
  exact mul_le_mul_of_nonneg_left (abs_integral_le_of_forall_abs_le _ h2) (by positivity)

omit [Nonempty S] [MeasurableSpace X] in
/-- A fresh point with a weak energy changes a replica average by little. For a point outside `A`
the two sides are multiplied by `0`. -/
private theorem abs_integral_pi_tilted_mul_indicator_sub_le (hB : ∀ s x, |w s x| ≤ B)
    (hUw : ∀ x ∈ A, ∀ s, U s x = ε * w s x) (hΦ1 : ∀ σ, |Φ σ| ≤ 1) (ρ : Measure S)
    [IsProbabilityMeasure ρ] (y : X) :
    |(∫ τ, Φ τ ∂(Measure.pi fun _ : R => ρ.tilted fun s => U s y)) * A.indicator 1 y -
        (∫ τ, Φ τ ∂(Measure.pi fun _ : R => ρ)) * A.indicator 1 y| ≤
      Real.exp (2 * (Fintype.card R * (|ε| * B))) - 1 := by
  obtain ⟨s₀⟩ := ρ.nonempty_of_neZero
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB s₀ y)
  by_cases hy : y ∈ A
  · simp only [indicator_of_mem hy, Pi.one_apply, mul_one, hUw y hy]
    rw [Measure.pi_tilted]
    refine (abs_integral_tilted_sub_integral_le_mul (measurable_of_finite Φ).aestronglyMeasurable
      (measurable_of_finite _).aemeasurable (ae_of_all _ hΦ1) (ae_of_all _ fun σ => ?_)).trans_eq
        (one_mul _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun r _ =>
      (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hB (σ r) y) (abs_nonneg ε))).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · simp only [indicator_of_notMem hy, mul_zero, sub_zero, abs_zero]
    exact sub_nonneg.2 (Real.one_le_exp (by positivity))

/-- The averages with and without a fresh point, on the event that the fresh point is in `A`. -/
private theorem abs_integral_integral_tilted_mul_indicator_sub_le (hU : ∀ s, Measurable (U s))
    (hB : ∀ s x, |w s x| ≤ B) (hUw : ∀ x ∈ A, ∀ s, U s x = ε * w s x) (hA : MeasurableSet A)
    (hΦ1 : ∀ σ, |Φ σ| ≤ 1) (M : ℕ) :
    |(∫ x, ∫ y, (∫ τ, Φ τ ∂(Measure.pi fun _ : R => gibbs[x].tilted fun s => U s y)) *
        A.indicator 1 y ∂μ ∂(Measure.pi fun _ : Fin M => μ)) -
      (∫ x, ∫ τ, Φ τ ∂(Measure.pi fun _ : R => gibbs[x]) ∂(Measure.pi fun _ : Fin M => μ)) *
        μ.real A| ≤ Real.exp (2 * (Fintype.card R * (|ε| * B))) - 1 := by
  have hE (s : S) : Measurable fun x : Fin M → X => ∑ a, U s (x a) :=
    Finset.measurable_fun_sum _ fun a _ => (hU s).comp (measurable_pi_apply a)
  have hp (x : Fin M → X) : IsProbabilityMeasure gibbs[x] := isProbabilityMeasure_tilted .of_finite
  have hIm : Measurable (A.indicator (1 : X → ℝ)) := measurable_one.indicator hA
  have hG : Integrable (fun p : (Fin M → X) × X => (∫ τ, Φ τ ∂(Measure.pi fun _ : R =>
      gibbs[p.1].tilted fun s => U s p.2)) * A.indicator 1 p.2)
        ((Measure.pi fun _ : Fin M => μ).prod μ) := by
    simp only [tilted_tilted (μ := (Measure.count : Measure S)) .of_finite]
    exact (integrable_integral_pi_count_tilted_det (g := fun s (p : (Fin M → X) × X) =>
      ((fun s => ∑ a, U s (p.1 a)) + fun s => U s p.2) s) (fun s =>
        (((hE s).comp measurable_fst).add ((hU s).comp measurable_snd)).aemeasurable) _).mul_bdd
          (c := 1) (hIm.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun p => by
            by_cases hy : p.2 ∈ A <;> simp [hy])
  have hG' : Integrable (fun p : (Fin M → X) × X => (∫ τ, Φ τ ∂(Measure.pi fun _ : R =>
      gibbs[p.1])) * A.indicator 1 p.2) ((Measure.pi fun _ : Fin M => μ).prod μ) :=
    (integrable_integral_pi_count_tilted_det (fun s => (hE s).aemeasurable) _).mul_prod
      ((integrable_const 1).indicator hA)
  have e := integral_prod_mul (μ := Measure.pi fun _ : Fin M => μ) (ν := μ)
    (fun x => ∫ τ, Φ τ ∂(Measure.pi fun _ : R => gibbs[x])) (A.indicator (1 : X → ℝ))
  rw [integral_indicator_one hA] at e
  rw [← e, ← integral_prod _ hG, ← integral_sub hG hG']
  exact abs_integral_le_of_forall_abs_le _ fun p =>
    abs_integral_pi_tilted_mul_indicator_sub_le hB hUw hΦ1 gibbs[p.1] p.2

/-- In the average of `Φ` times the number of the points in `A`, this number can be replaced by its
mean. -/
private theorem abs_integral_mul_sum_indicator_sub_le (hU : ∀ s, Measurable (U s))
    (hA : MeasurableSet A) (hΦ1 : ∀ σ, |Φ σ| ≤ 1) (m : ℕ) :
    |(∫ x : Fin m → X, (∫ τ, Φ τ ∂(Measure.pi fun _ : R => gibbs[x])) *
        ∑ a, A.indicator 1 (x a) ∂(Measure.pi fun _ => μ)) -
      (∫ x, ∫ τ, Φ τ ∂(Measure.pi fun _ : R => gibbs[x]) ∂(Measure.pi fun _ : Fin m => μ)) *
        (m * μ.real A)| ≤
      ∫ x : Fin m → X, |∑ a, A.indicator 1 (x a) - m * μ.real A| ∂(Measure.pi fun _ => μ) := by
  have hE (s : S) : Measurable fun x : Fin m → X => ∑ a, U s (x a) :=
    Finset.measurable_fun_sum _ fun a _ => (hU s).comp (measurable_pi_apply a)
  have hp (x : Fin m → X) : IsProbabilityMeasure gibbs[x] := isProbabilityMeasure_tilted .of_finite
  have hFi : Integrable (fun x : Fin m → X => ∫ τ, Φ τ ∂(Measure.pi fun _ : R => gibbs[x]))
      (Measure.pi fun _ => μ) :=
    integrable_integral_pi_count_tilted_det (fun s => (hE s).aemeasurable) _
  have hs : Integrable (fun x : Fin m → X => ∑ a, A.indicator (1 : X → ℝ) (x a))
      (Measure.pi fun _ => μ) := integrable_finsetSum _ fun a _ =>
    integrable_comp_eval (μ := fun _ : Fin m => μ) (i := a)
      ((integrable_const (1 : ℝ)).indicator hA)
  have hb (x : Fin m → X) : ‖∫ τ, Φ τ ∂(Measure.pi fun _ : R => gibbs[x])‖ ≤ 1 :=
    abs_integral_le_of_forall_abs_le _ hΦ1
  rw [← integral_mul_const, ← integral_sub (hs.bdd_mul hFi.1 (ae_of_all _ hb)) (hFi.mul_const _)]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) (hs.sub (integrable_const _)).abs (ae_of_all _ fun x => ?_))
  simp only [← mul_sub, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hb x)

/-- **One more point changes the averages by little.** Let the points in a measurable set `A` have
the weak energy `ε w` with `|w| ≤ B`, and let `|Φ| ≤ 1` be a function of `n = |R|` replicas. The
averages of `Φ` for `M + 1` and for `M` points differ by at most `((M + 1) (exp (2 n |ε| B) - 1) + 𝔼
|#{a | x a ∈ A} - (M + 1) μ(A)|) / ((M + 1) μ(A))`. The energy of the points outside `A` need not be
weak: since the points are exchangeable, the point that is removed may be taken in `A`. -/
theorem abs_integral_replica_succ_sub_mul_le (hU : ∀ s, Measurable (U s))
    (hB : ∀ s x, |w s x| ≤ B) (hUw : ∀ x ∈ A, ∀ s, U s x = ε * w s x) (hA : MeasurableSet A)
    (hΦ1 : ∀ σ, |Φ σ| ≤ 1) (M : ℕ) :
    |∫ x, ∫ τ, Φ τ ∂(Measure.pi fun _ : R => gibbs[x]) ∂(Measure.pi fun _ : Fin (M + 1) => μ) -
      ∫ x, ∫ τ, Φ τ ∂(Measure.pi fun _ : R => gibbs[x]) ∂(Measure.pi fun _ : Fin M => μ)| *
        ((M + 1 : ℝ) * μ.real A) ≤
      (M + 1 : ℝ) * (Real.exp (2 * (Fintype.card R * (|ε| * B))) - 1) +
        ∫ x : Fin (M + 1) → X, |∑ a, A.indicator 1 (x a) - (M + 1 : ℝ) * μ.real A|
          ∂(Measure.pi fun _ => μ) := by
  have hI (y : X) : |A.indicator (1 : X → ℝ) y| ≤ 1 := by
    by_cases hy : y ∈ A <;> simp [hy]
  have h3 := integral_integral_sum_pi_count_tilted_eq_mul_fresh (μ := μ) hU
    (Φ := fun (τ : R → S) y => Φ τ * A.indicator 1 y)
    (fun τ => (measurable_one.indicator hA).const_mul _)
    (fun τ y => (abs_mul _ _).trans_le
      ((mul_le_mul (hΦ1 τ) (hI y) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))) M
  simp only [← Finset.mul_sum, integral_mul_const] at h3
  have h5 := abs_integral_integral_tilted_mul_indicator_sub_le (μ := μ) hU hB hUw hA hΦ1 M
  have h6 := abs_integral_mul_sum_indicator_sub_le (μ := μ) hU hA hΦ1 (M + 1)
  push_cast at h6
  rw [h3] at h6
  set a₁ := ∫ x, ∫ τ, Φ τ ∂(Measure.pi fun _ : R => gibbs[x]) ∂(Measure.pi fun _ : Fin (M + 1) => μ)
  set a₀ := ∫ x, ∫ τ, Φ τ ∂(Measure.pi fun _ : R => gibbs[x]) ∂(Measure.pi fun _ : Fin M => μ)
  set c := ∫ x, ∫ y, (∫ τ, Φ τ ∂(Measure.pi fun _ : R => gibbs[x].tilted fun s => U s y)) *
    A.indicator 1 y ∂μ ∂(Measure.pi fun _ : Fin M => μ)
  have hM : (0 : ℝ) < M + 1 := by positivity
  calc |a₁ - a₀| * ((M + 1 : ℝ) * μ.real A)
      = |(M + 1 : ℝ) * (c - a₀ * μ.real A) -
          ((M + 1 : ℝ) * c - a₁ * ((M + 1 : ℝ) * μ.real A))| := by
        rw [← abs_of_nonneg (mul_nonneg hM.le measureReal_nonneg : 0 ≤ (M + 1 : ℝ) * μ.real A),
          ← abs_mul, abs_of_nonneg (mul_nonneg hM.le measureReal_nonneg)]
        congr 1
        ring
    _ ≤ (M + 1 : ℝ) * |c - a₀ * μ.real A| + |(M + 1 : ℝ) * c - a₁ * ((M + 1 : ℝ) * μ.real A)| := by
        refine (abs_sub _ _).trans_eq ?_
        rw [abs_mul, abs_of_pos hM]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h5 hM.le) h6

omit [Nonempty S] in
/-- The averages of `Φ W` with the term `r = r₀` of the sum split off, where `κ(s, s) = κ₀`. -/
private theorem integral_replica_mul_sum_eq_add [DecidableEq R] {κ₀ : ℝ} (hκ₀ : ∀ s, κ s s = κ₀)
    (Φ : (R → S) → ℝ) (r₀ : R) (c : ℝ) (ρ : Measure S) [IsProbabilityMeasure ρ] :
    ∫ τ, Φ (fun r => τ (some r)) * (∑ r, κ (τ (some r₀)) (τ (some r)) -
        c * κ (τ (some r₀)) (τ none)) ∂(Measure.pi fun _ : Option R => ρ) =
      κ₀ * ∫ τ, Φ τ ∂(Measure.pi fun _ : R => ρ) + ∫ τ, Φ (fun r => τ (some r)) *
        (∑ r ∈ Finset.univ.erase r₀, κ (τ (some r₀)) (τ (some r)) - c * κ (τ (some r₀)) (τ none))
          ∂(Measure.pi fun _ : Option R => ρ) := by
  have e := integral_pi_option ρ fun (σ : R → S) _ => Φ σ
  simp only [integral_const, probReal_univ, one_smul] at e
  rw [← e, ← integral_const_mul, ← integral_add .of_finite .of_finite]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  dsimp only
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀), hκ₀]
  ring

/-- The average of the sum of the weak terms, without a function of the replicas. -/
private theorem abs_integral_sum_weak_sub_le (hU : ∀ s, Measurable (U s))
    (hw : ∀ s, Measurable (w s)) (hB : ∀ s x, |w s x| ≤ B)
    (hUw : ∀ x ∈ A, ∀ s, U s x = ε * w s x) (hwA : ∀ x ∉ A, ∀ s, w s x = 0)
    (h0 : ∀ s, ∫ x, w s x ∂μ = 0) (hκ : ∀ s t, ∫ x, w s x * w t x ∂μ = κ s t) {κ₀ : ℝ}
    (hκ₀ : ∀ s, κ s s = κ₀) {C : ℝ} (hκB : ∀ s t, |κ s t| ≤ C) (M : ℕ) :
    |∫ x, ∫ τ : Unit → S, ∑ a, w (τ ()) (x a) ∂(Measure.pi fun _ => gibbs[x])
        ∂(Measure.pi fun _ : Fin (M + 1) => μ) -
      (M + 1 : ℝ) * (ε * (κ₀ - ∫ x, ∫ τ, κ (τ 0) (τ 1) ∂(Measure.pi fun _ : Fin 2 => gibbs[x])
        ∂(Measure.pi fun _ : Fin M => μ)))| ≤
      (M + 1 : ℝ) * (3 * Real.exp (2 * (|ε| * B)) * B * (|ε| * B) ^ 2) := by
  have hE (s : S) : Measurable fun x : Fin M → X => ∑ a, U s (x a) :=
    Finset.measurable_fun_sum _ fun a _ => (hU s).comp (measurable_pi_apply a)
  have hp (x : Fin M → X) : IsProbabilityMeasure gibbs[x] := isProbabilityMeasure_tilted .of_finite
  have h2 := abs_integral_replica_mul_sum_weak_sub_le (μ := μ) (A := A) (R := Unit)
    (Φ := fun _ => 1) hU hw hB hUw hwA h0 hκ (fun _ => by simp) () M
  simp only [one_mul, Finset.univ_unique, Finset.sum_singleton, Fintype.card_unit, Nat.cast_one,
    PUnit.default_eq_unit, hκ₀] at h2
  have e2 (x : Fin M → X) : ∫ τ, κ (τ 0) (τ 1) ∂(Measure.pi fun _ : Fin 2 => gibbs[x]) =
      ∫ τ : Option Unit → S, κ (τ (some ())) (τ none)
        ∂(Measure.pi fun _ : Option Unit => gibbs[x]) :=
    integral_pi_pair_eq_of_aestronglyMeasurable gibbs[x] (zero_ne_one : (0 : Fin 2) ≠ 1)
      (Option.some_ne_none ()) κ (measurable_of_finite _).aestronglyMeasurable
  have e3 (x : Fin M → X) : ∫ τ : Option Unit → S, (κ₀ - κ (τ (some ())) (τ none))
      ∂(Measure.pi fun _ : Option Unit => gibbs[x]) = κ₀ - ∫ τ, κ (τ 0) (τ 1)
        ∂(Measure.pi fun _ : Fin 2 => gibbs[x]) := by
    rw [e2, integral_sub .of_finite .of_finite]
    simp
  have hK := integrable_integral_pi_count_tilted_of_bound (R := Fin 2)
    (μ := Measure.pi fun _ : Fin M => μ) (fun x s => ∑ a, U s (x a)) hE
    (fun _ τ => κ (τ 0) (τ 1)) (fun _ => measurable_const) C fun _ _ => hκB _ _
  simp only [e3] at h2
  rwa [integral_sub (integrable_const _) hK, integral_const, probReal_univ, one_smul] at h2

/-- **The Ghirlanda–Guerra identities from weak independent terms.** Let `U s x = ε w s x` for `x ∈
A`, and let `w` be bounded by `B` and zero outside `A`, with mean zero and the covariance `κ`, where
`κ s s = κ₀`. Let `|Φ| ≤ 1` be a function of `n = |R|` replicas for `M` independent points. The
defect `𝔼⟨Φ (∑_{r ≠ r₀} κ(τ^{r₀}, τʳ) - n κ(τ^{r₀}, τ^{n+1}))⟩ + 𝔼⟨Φ⟩ 𝔼⟨κ(τ¹, τ²)⟩`, multiplied by
`|ε|`, is at most the sum of three errors: the fluctuations of the energy `W = ∑ a, w s (x a)` of `M
+ 1` points around any constant `c`, divided by `M + 1`; the errors of the second-order expansion;
and the change of `𝔼⟨Φ⟩` from `M` to `M + 1` points. -/
theorem mul_abs_ghirlandaGuerra_defect_weak_le [DecidableEq R] (hU : ∀ s, Measurable (U s))
    (hw : ∀ s, Measurable (w s)) (hB : ∀ s x, |w s x| ≤ B)
    (hUw : ∀ x ∈ A, ∀ s, U s x = ε * w s x) (hwA : ∀ x ∉ A, ∀ s, w s x = 0)
    (h0 : ∀ s, ∫ x, w s x ∂μ = 0) (hκ : ∀ s t, ∫ x, w s x * w t x ∂μ = κ s t) {κ₀ : ℝ}
    (hκ₀ : ∀ s, κ s s = κ₀) (hΦ1 : ∀ σ, |Φ σ| ≤ 1) (r₀ : R) (M : ℕ) (c : ℝ) :
    |ε| * |∫ x, ∫ τ, Φ (fun r => τ (some r)) *
        (∑ r ∈ Finset.univ.erase r₀, κ (τ (some r₀)) (τ (some r)) -
          Fintype.card R * κ (τ (some r₀)) (τ none))
          ∂(Measure.pi fun _ : Option R => gibbs[x]) ∂(Measure.pi fun _ : Fin M => μ) +
      (∫ x, ∫ τ, Φ τ ∂(Measure.pi fun _ : R => gibbs[x]) ∂(Measure.pi fun _ : Fin M => μ)) *
        ∫ x, ∫ τ, κ (τ 0) (τ 1) ∂(Measure.pi fun _ : Fin 2 => gibbs[x])
          ∂(Measure.pi fun _ : Fin M => μ)| ≤
      2 * (∫ x, ∫ s, |∑ a, w s (x a) - c| ∂gibbs[x] ∂(Measure.pi fun _ : Fin (M + 1) => μ)) /
          (M + 1 : ℝ) +
        3 * Real.exp (2 * (Fintype.card R * (|ε| * B))) * B * (Fintype.card R * (|ε| * B)) ^ 2 +
        3 * Real.exp (2 * (|ε| * B)) * B * (|ε| * B) ^ 2 +
        |ε| * (2 * B ^ 2 * |∫ x, ∫ τ, Φ τ ∂(Measure.pi fun _ : R => gibbs[x])
            ∂(Measure.pi fun _ : Fin (M + 1) => μ) -
          ∫ x, ∫ τ, Φ τ ∂(Measure.pi fun _ : R => gibbs[x]) ∂(Measure.pi fun _ : Fin M => μ)|) := by
  have hE {m : ℕ} (s : S) : Measurable fun x : Fin m → X => ∑ a, U s (x a) :=
    Finset.measurable_fun_sum _ fun a _ => (hU s).comp (measurable_pi_apply a)
  have hp {m : ℕ} (x : Fin m → X) : IsProbabilityMeasure gibbs[x] :=
    isProbabilityMeasure_tilted .of_finite
  have hWm (s : S) : Measurable fun x : Fin (M + 1) → X => ∑ a, w s (x a) :=
    Finset.measurable_fun_sum _ fun a _ => (hw s).comp (measurable_pi_apply a)
  have hWC (x : Fin (M + 1) → X) (s : S) : |∑ a, w s (x a)| ≤ (M + 1 : ℝ) * B :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ => hB s _).trans_eq (by simp))
  have hκB (s t : S) : |κ s t| ≤ B ^ 2 := by
    rw [← hκ]
    refine abs_integral_le_of_forall_abs_le _ fun x => ?_
    rw [abs_mul, sq]
    exact mul_le_mul (hB s x) (hB t x) (abs_nonneg _) ((abs_nonneg _).trans (hB s x))
  have h1 := abs_integral_replica_mul_sum_weak_sub_le (μ := μ) (A := A) hU hw hB hUw hwA h0 hκ hΦ1
    r₀ M
  have h2 := abs_integral_sum_weak_sub_le (μ := μ) (A := A) hU hw hB hUw hwA h0 hκ hκ₀ hκB M
  have h3 := abs_integral_replica_mul_sub_mul_le (P := Measure.pi fun _ : Fin (M + 1) => μ) hE hWm
    hWC hΦ1 r₀ c
  have h4 := abs_integral_replica_mul_sub_mul_le (P := Measure.pi fun _ : Fin (M + 1) => μ)
    (R := Unit) (Φ := fun _ => 1) hE hWm hWC (fun _ => by simp) () c
  simp only [one_mul, integral_const, probReal_univ, one_smul] at h4
  have hi := integrable_integral_pi_count_tilted_of_bound (R := R)
    (μ := Measure.pi fun _ : Fin M => μ) (fun x s => ∑ a, U s (x a)) hE (fun _ => Φ)
    (fun _ => measurable_const) 1 fun _ => hΦ1
  have hG : Integrable (fun x => ∫ τ, Φ (fun r => τ (some r)) *
      (∑ r ∈ Finset.univ.erase r₀, κ (τ (some r₀)) (τ (some r)) -
        Fintype.card R * κ (τ (some r₀)) (τ none)) ∂(Measure.pi fun _ : Option R => gibbs[x]))
          (Measure.pi fun _ : Fin M => μ) :=
    integrable_integral_pi_count_tilted_det (fun s => (hE s).aemeasurable) _
  simp only [integral_replica_mul_sum_eq_add hκ₀] at h1
  rw [integral_add (hi.const_mul κ₀) hG, integral_const_mul] at h1
  refine mul_abs_defect_le (by positivity : (0 : ℝ) < M + 1) h1 h2 h3 h4 ?_ ?_
  · exact abs_integral_le_of_forall_abs_le _ fun x => abs_integral_le_of_forall_abs_le _ hΦ1
  · refine (abs_sub _ _).trans ((add_le_add ?_ (abs_integral_le_of_forall_abs_le _ fun x =>
      abs_integral_le_of_forall_abs_le _ fun τ => hκB _ _)).trans_eq (two_mul _).symm)
    exact hκ₀ (Classical.arbitrary S) ▸ hκB _ _

/-- **The Ghirlanda–Guerra identities with an explicit error.** In the situation of
`mul_abs_ghirlandaGuerra_defect_weak_le` let `μ(A) > 0`. The defect in the identities is at most
twice the fluctuations of `W` divided by `(M + 1) |ε|`, plus an error that depends only on `n`, `B`,
`μ(A)`, `ε` and `M` and vanishes for `ε → 0` and `M → ∞`. So the identities hold in the limit if the
fluctuations of `W` are of smaller order than `(M + 1) |ε|`. -/
theorem abs_ghirlandaGuerra_defect_weak_le [DecidableEq R] (hU : ∀ s, Measurable (U s))
    (hw : ∀ s, Measurable (w s)) (hB : ∀ s x, |w s x| ≤ B) (hA : MeasurableSet A)
    (hUw : ∀ x ∈ A, ∀ s, U s x = ε * w s x) (hwA : ∀ x ∉ A, ∀ s, w s x = 0)
    (h0 : ∀ s, ∫ x, w s x ∂μ = 0) (hκ : ∀ s t, ∫ x, w s x * w t x ∂μ = κ s t) {κ₀ : ℝ}
    (hκ₀ : ∀ s, κ s s = κ₀) (hΦ1 : ∀ σ, |Φ σ| ≤ 1) (r₀ : R) (M : ℕ) (c : ℝ) (hε : ε ≠ 0)
    (hp : 0 < μ.real A) :
    |∫ x, ∫ τ, Φ (fun r => τ (some r)) *
        (∑ r ∈ Finset.univ.erase r₀, κ (τ (some r₀)) (τ (some r)) -
          Fintype.card R * κ (τ (some r₀)) (τ none))
          ∂(Measure.pi fun _ : Option R => gibbs[x]) ∂(Measure.pi fun _ : Fin M => μ) +
      (∫ x, ∫ τ, Φ τ ∂(Measure.pi fun _ : R => gibbs[x]) ∂(Measure.pi fun _ : Fin M => μ)) *
        ∫ x, ∫ τ, κ (τ 0) (τ 1) ∂(Measure.pi fun _ : Fin 2 => gibbs[x])
          ∂(Measure.pi fun _ : Fin M => μ)| ≤
      2 * ((∫ x, ∫ s, |∑ a, w s (x a) - c| ∂gibbs[x] ∂(Measure.pi fun _ : Fin (M + 1) => μ)) /
          ((M + 1 : ℝ) * |ε|)) +
        (3 * |ε| * B ^ 3 * (Fintype.card R ^ 2 *
          Real.exp (2 * (Fintype.card R * (|ε| * B))) + Real.exp (2 * (|ε| * B))) +
        2 * B ^ 2 *
          ((Real.exp (2 * (Fintype.card R * (|ε| * B))) - 1 + (√(M + 1))⁻¹) / μ.real A)) := by
  have h1 := mul_abs_ghirlandaGuerra_defect_weak_le (μ := μ) (A := A) hU hw hB hUw hwA h0 hκ hκ₀
    hΦ1 r₀ M c
  have h2 := abs_integral_replica_succ_sub_mul_le (μ := μ) (A := A) hU hB hUw hA hΦ1 M
  have h3 := integral_abs_sum_sub_le_sqrt_of_mem_Icc (μ := fun _ : Fin (M + 1) => μ)
    (a := fun _ => 0) (b := fun _ => 1)
    (fun _ => ((measurable_const (a := (1 : ℝ))).indicator hA).aemeasurable)
    fun _ => ae_of_all _ fun x => by by_cases hx : x ∈ A <;> simp [hx]
  simp only [integral_indicator_const _ hA, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq_eq_abs, sub_zero, abs_of_pos (one_half_pos (α := ℝ))] at h3
  push_cast at h3
  set D := |∫ x, ∫ τ, Φ τ ∂(Measure.pi fun _ : R => gibbs[x])
      ∂(Measure.pi fun _ : Fin (M + 1) => μ) -
    ∫ x, ∫ τ, Φ τ ∂(Measure.pi fun _ : R => gibbs[x]) ∂(Measure.pi fun _ : Fin M => μ)|
  have hM : (0 : ℝ) < M + 1 := by positivity
  have h4 : D ≤ (Real.exp (2 * (Fintype.card R * (|ε| * B))) - 1 + (√(M + 1))⁻¹) / μ.real A := by
    rw [le_div_iff₀ hp]
    refine le_of_mul_le_mul_left ?_ hM
    calc (M + 1 : ℝ) * (D * μ.real A) = D * ((M + 1) * μ.real A) := by ring
      _ ≤ (M + 1 : ℝ) * (Real.exp (2 * (Fintype.card R * (|ε| * B))) - 1) +
          √(M + 1) * (1 / 2) := h2.trans (add_le_add le_rfl h3)
      _ ≤ (M + 1 : ℝ) * (Real.exp (2 * (Fintype.card R * (|ε| * B))) - 1) + √(M + 1) :=
        add_le_add le_rfl (mul_le_of_le_one_right (Real.sqrt_nonneg _) (by norm_num))
      _ = _ := by
        rw [mul_add, ← div_eq_mul_inv, Real.div_sqrt]
  have hε' : 0 < |ε| := abs_pos.2 hε
  refine le_of_mul_le_mul_left (h1.trans ?_) hε'
  calc _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4
          (by positivity : 0 ≤ 2 * B ^ 2)) hε'.le)
    _ = _ := by
      field_simp
      ring

/-- The errors of the expansion and of the number of the points vanish for `ε → 0` and `M → ∞`. -/
private theorem tendsto_weakTermError {ι : Type*} {l : Filter ι} (n B p : ℝ) {e : ι → ℝ}
    {M : ι → ℕ} (he : Tendsto e l (𝓝 0)) (hM : Tendsto M l atTop) :
    Tendsto (fun i => 3 * |e i| * B ^ 3 * (n ^ 2 * Real.exp (2 * (n * (|e i| * B))) +
        Real.exp (2 * (|e i| * B))) + 2 * B ^ 2 *
      ((Real.exp (2 * (n * (|e i| * B))) - 1 + (√(M i + 1))⁻¹) / p)) l (𝓝 0) := by
  have h1 : Tendsto (fun i => (√((M i : ℝ) + 1))⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hM)))
  have h2 : Continuous fun z : ℝ × ℝ => 3 * |z.1| * B ^ 3 *
      (n ^ 2 * Real.exp (2 * (n * (|z.1| * B))) + Real.exp (2 * (|z.1| * B))) +
        2 * B ^ 2 * ((Real.exp (2 * (n * (|z.1| * B))) - 1 + z.2) / p) := by fun_prop
  simpa [Function.comp_def] using (h2.tendsto (0, 0)).comp (he.prodMk_nhds h1)

/-- **The Ghirlanda–Guerra identities in the limit, from weak independent terms.** For every `i`
consider the energy `∑ a, U i s (x a)` of `M i` independent points. The points in `A i`, which have
at least the probability `p > 0`, have the weak energy `ε i w i s x`, where `w i` is bounded by `B`
and zero outside `A i`, with mean zero and the covariance `κ i` with a constant diagonal. If
`ε i → 0`, `M i → ∞`, and the fluctuations of the sum of `w i` over `M i + 1` points are of smaller
order than `(M i + 1) |ε i|`, then the defect in the identities for `κ i` tends to `0`, uniformly
over all functions `|Φ i| ≤ 1` of the replicas. -/
theorem tendsto_ghirlandaGuerra_defect_weak {ι R : Type*} [Fintype R] [DecidableEq R]
    {l : Filter ι} {S X : ι → Type*}
    [∀ i, Finite (S i)] [∀ i, Nonempty (S i)] [∀ i, MeasurableSpace (S i)]
    [∀ i, MeasurableSingletonClass (S i)] [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (μ i)] {U w : ∀ i, S i → X i → ℝ} {A : ∀ i, Set (X i)}
    {ε : ι → ℝ} {κ : ∀ i, S i → S i → ℝ} {κ₀ : ι → ℝ} {Φ : ∀ i, (R → S i) → ℝ} {M : ι → ℕ}
    {c : ι → ℝ} {B p : ℝ} (hU : ∀ i s, Measurable (U i s))
    (hw : ∀ i s, Measurable (w i s)) (hB : ∀ i s x, |w i s x| ≤ B)
    (hA : ∀ i, MeasurableSet (A i)) (hp : 0 < p) (hAp : ∀ᶠ i in l, p ≤ (μ i).real (A i))
    (hUw : ∀ i, ∀ x ∈ A i, ∀ s, U i s x = ε i * w i s x) (hwA : ∀ i, ∀ x ∉ A i, ∀ s, w i s x = 0)
    (h : ∀ᶠ i in l, (∀ s, ∫ x, w i s x ∂μ i = 0) ∧
      (∀ s t, ∫ x, w i s x * w i t x ∂μ i = κ i s t) ∧ ∀ s, κ i s s = κ₀ i)
    (hΦ1 : ∀ i σ, |Φ i σ| ≤ 1) (r₀ : R) (hε : Tendsto ε l (𝓝[≠] 0)) (hM : Tendsto M l atTop)
    (hc : Tendsto (fun i => (∫ x, ∫ s, |∑ a, w i s (x a) - c i|
      ∂(Measure.count.tilted fun s => ∑ a, U i s (x a))
      ∂(Measure.pi fun _ : Fin (M i + 1) => μ i)) /
        ((M i + 1 : ℝ) * |ε i|)) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, ∫ τ, Φ i (fun r => τ (some r)) *
        (∑ r ∈ Finset.univ.erase r₀, κ i (τ (some r₀)) (τ (some r)) -
          Fintype.card R * κ i (τ (some r₀)) (τ none))
          ∂(Measure.pi fun _ : Option R => Measure.count.tilted fun s => ∑ a, U i s (x a))
          ∂(Measure.pi fun _ : Fin (M i) => μ i) +
      (∫ x, ∫ τ, Φ i τ ∂(Measure.pi fun _ : R => Measure.count.tilted fun s => ∑ a, U i s (x a))
        ∂(Measure.pi fun _ : Fin (M i) => μ i)) *
        ∫ x, ∫ τ, κ i (τ 0) (τ 1)
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun s => ∑ a, U i s (x a))
          ∂(Measure.pi fun _ : Fin (M i) => μ i)) l (𝓝 0) := by
  have h1 := (hc.const_mul 2).add (tendsto_weakTermError (Fintype.card R) B p
    (hε.mono_right nhdsWithin_le_nhds) hM)
  rw [mul_zero, zero_add] at h1
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [h, hAp, hε.eventually eventually_mem_nhdsWithin] with i ⟨h0, hκ, hκ₀⟩ hpi hi
  have h2 := abs_ghirlandaGuerra_defect_weak_le (μ := μ i) (A := A i) (hU i) (hw i) (hB i) (hA i)
    (hUw i) (hwA i) h0 hκ hκ₀ (hΦ1 i) r₀ (M i) (c i) hi (hp.trans_le hpi)
  obtain ⟨x⟩ := (μ i).nonempty_of_neZero
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB i (Classical.arbitrary _) x)
  have hx : 0 ≤ Real.exp (2 * (Fintype.card R * (|ε i| * B))) - 1 + (√(M i + 1))⁻¹ :=
    add_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity))) (by positivity)
  refine h2.trans ?_
  gcongr

end ProbabilityTheory

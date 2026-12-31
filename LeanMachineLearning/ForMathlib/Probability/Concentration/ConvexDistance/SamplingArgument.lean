/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

/-!
# The sampling argument for the convex distance inequality (statements only)

This file has no declarations. It records, as comments, the statements with which this library
proved Talagrand's convex distance inequality for products of arbitrary probability spaces. The
inequality was first proved for finite products, by Talagrand's induction. It was then extended to
arbitrary factors by sampling: draw `N` independent points from each factor, apply the finite
inequality to the uniform distribution on the `N ^ n` selected points, and let `N → ∞`. These
statements were proved in this library up to commit `57a27066c`, which contains the proofs.

The inequality is now taken from Tau Ceti
(`TauCeti.measure_mul_lintegral_exp_convexDistance_sq_le`), which proves it directly by induction
for arbitrary factors. The consequences that this library adds are in
`LeanMachineLearning.ForMathlib.Probability.Concentration.ConvexDistance.Product`. The blueprint
contains the argument below, with its proofs in words, in the section "The convex distance
inequality by sampling".

All names are in the namespace `ConvexDistance`. For `x y : ι → Ω`, `mismatchVec x y` is the vector
`i ↦ 1_{x i ≠ y i}`, `convexDist A x` is the distance from `0` to the convex hull of the vectors
`mismatchVec x y` with `y ∈ A`, and `prodMass p S = ∑ y ∈ S, ∏ i, p i (y i)`.

## The scalar inequality

```
theorem exists_lambda_rpow_mul_exp_le_two_sub {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ r ^ (-lam) * Real.exp ((1 - lam) ^ 2 / 4) ≤ 2 - r
```

## The inequality for finite products

`ofReal_convexDist`: the distance to the convex hull is the supremum of the weighted Hamming
distances.
```
theorem ofReal_convexDist {A : Set (ι → Ω)} (hA : A.Nonempty) (x : ι → Ω) :
    ENNReal.ofReal (convexDist A x) = TauCeti.convexDistance A x
```

`convexDist_cons_sq_le`: the geometric step of the induction on the number of coordinates.
```
theorem convexDist_cons_sq_le [Finite Ω] {A : Set (Fin (n + 1) → Ω)} (x' : Fin n → Ω) (t : Ω)
    {B At : Set (Fin n → Ω)}
    (hAt : ∀ y', y' ∈ At ↔ (Fin.cons t y' : Fin (n + 1) → Ω) ∈ A)
    (hB : ∀ y', y' ∈ B ↔ ∃ s, (Fin.cons s y' : Fin (n + 1) → Ω) ∈ A) (hBne : B.Nonempty)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hlam : lam = 0 ∨ At.Nonempty) :
    convexDist A (Fin.cons t x' : Fin (n + 1) → Ω) ^ 2 ≤
      lam * convexDist At x' ^ 2 + (1 - lam) * convexDist B x' ^ 2 + (1 - lam) ^ 2
```

`sum_mul_exp_convexDist_sq_le_of_fintype`: the inequality for weights `p i` on a finite set.
```
theorem sum_mul_exp_convexDist_sq_le_of_fintype [DecidableEq ι] (p : ι → Ω → ℝ)
    (hp0 : ∀ i ω, 0 ≤ p i ω) (hp1 : ∀ i, ∑ ω, p i ω = 1) (A : Finset (ι → Ω))
    (hA : 0 < prodMass p A) :
    ∑ x, (∏ i, p i (x i)) * Real.exp (convexDist (A : Set (ι → Ω)) x ^ 2 / 4) ≤
      (prodMass p A)⁻¹
```

## Sampling

`sum_mul_card_le`: the finite inequality for the uniform distribution on a cube, transported along a
selection of points.
```
private theorem sum_mul_card_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Nonempty κ]
    (A : Set (ι → κ)) (g : (ι → κ) → ℝ≥0∞)
    (hg : A.Nonempty → ∀ x, g x ≤ ENNReal.ofReal
      (Real.exp ((convexDistance A x).toReal ^ 2 / 4))) :
    (∑ x, g x) * ∑ x, A.indicator 1 x ≤ (Fintype.card (ι → κ) : ℝ≥0∞) ^ 2
```

`offDiag_card_pow_mul_le`: the mean of this inequality over independent draws of the points.
```
private theorem offDiag_card_pow_mul_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Nonempty κ] {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {A : Set (∀ i, α i)} (hA : MeasurableSet A)
    {g : (∀ i, α i) → ℝ≥0∞} (hg : Measurable g) (hgA : ∀ x, g x ≤ ENNReal.ofReal
      (Real.exp ((convexDistance A x).toReal ^ 2 / 4))) :
    ((Fintype.card κ * (Fintype.card κ - 1) : ℕ) : ℝ≥0∞) ^ Fintype.card ι *
      ((∫⁻ z, g z ∂Measure.pi μ) * Measure.pi μ A) ≤ (Fintype.card (ι → κ) : ℝ≥0∞) ^ 2
```

`lintegral_exp_convexDistance_sq_mul_measure_le`: the inequality for arbitrary factors.
```
theorem lintegral_exp_convexDistance_sq_mul_measure_le {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {A : Set (∀ i, α i)} (hA : NullMeasurableSet A (Measure.pi μ)) :
    (∫⁻ x, ENNReal.ofReal (Real.exp ((convexDistance A x).toReal ^ 2 / 4)) ∂Measure.pi μ) *
      Measure.pi μ A ≤ 1
```

## References

* M. Talagrand, *Concentration of measure and isoperimetric inequalities in product spaces*,
  Publ. Math. IHÉS 81 (1995), Theorem 4.1.1.
-/

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

/-!
# The argument of the lecture notes for universal approximation (statements only)

This file has no declarations. It records, as comments, the statements of the lemmas with which
Section 2.2 of Telgarsky's *Deep learning theory lecture notes* (version 2021-10-27) proves that
networks with one hidden layer are universal approximators. These lemmas were proved in this library
up to commit `d7bcaffb`, which is the last commit that contains the proofs.

The proofs were replaced by those of Tau Ceti. The theorems themselves are still proved, in
`LeanMachineLearning.Optimization.Approximation.Universal`: `cos_isUniversal`, `exp_isUniversal`,
`sigmoidal_isUniversal` and `relu_isUniversal`. The blueprint contains the argument below, with its
proofs in words, in the section "The argument of the lecture notes".

In all statements `d : ℕ`, and `OneHiddenLayer.UnboundedClass σ d` is the class of the functions
`x ↦ ∑ i, a i * σ (⟪w i, x⟫ + b i)` on `EuclideanSpace ℝ (Fin d)`. Except where another namespace is
given, the names are in the namespace `Approximation.Universal`.

## Products of networks

`cos_mul_mem` (the product formula before Theorem 2.2 of the notes). The proof multiplies the two
sums and uses `2 * cos y * cos z = cos (y + z) + cos (y - z)`.
```
theorem cos_mul_mem (f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf₁ : f₁ ∈ OneHiddenLayer.UnboundedClass (fun z => Real.cos z) d)
    (hf₂ : f₂ ∈ OneHiddenLayer.UnboundedClass (fun z => Real.cos z) d) :
    (fun x => f₁ x * f₂ x) ∈ OneHiddenLayer.UnboundedClass (fun z => Real.cos z) d
```

`exp_mul_mem` (Lemma 2.3 of the notes, step 4 of the proof). The proof multiplies the two sums and
uses `exp (y + z) = exp y * exp z`.
```
theorem exp_mul_mem (f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf₁ : f₁ ∈ OneHiddenLayer.UnboundedClass Real.exp d)
    (hf₂ : f₂ ∈ OneHiddenLayer.UnboundedClass Real.exp d) :
    (fun x => f₁ x * f₂ x) ∈ OneHiddenLayer.UnboundedClass Real.exp d
```

These two proofs used the following rules for the map `affineMap w b x = ⟪w, x⟫ + b` on a real inner
product space `E`, in the namespace `Approximation.OneHiddenLayer`. They follow from the linearity
of the inner product. The third one was used to separate points.
```
lemma affineMap_add (w₁ w₂ : E) (b₁ b₂ : ℝ) (x : E) :
    affineMap (w₁ + w₂) (b₁ + b₂) x = affineMap w₁ b₁ x + affineMap w₂ b₂ x

lemma affineMap_sub (w₁ w₂ : E) (b₁ b₂ : ℝ) (x : E) :
    affineMap (w₁ - w₂) (b₁ - b₂) x = affineMap w₁ b₁ x - affineMap w₂ b₂ x

lemma affineMap_smul_sub_inner (c : ℝ) (u v z : E) :
    affineMap (c • u) (-c * inner ℝ v u) z = c * inner ℝ (z - v) u
```

## Constants and separation of points

`cos_nonvanishing` and `cos_one_mem` (Lemma 2.2 of the notes, step 2 of the proof). The proof uses
the neuron with weight `0` and bias `0`.
```
lemma cos_nonvanishing (x : EuclideanSpace ℝ (Fin d)) :
    ∃ f ∈ OneHiddenLayer.UnboundedClass (fun z => Real.cos z) d, f x ≠ 0

lemma cos_one_mem : (1 : EuclideanSpace ℝ (Fin d) → ℝ) ∈
    OneHiddenLayer.UnboundedClass (fun z => Real.cos z) d
```

`cos_separates_points` (Lemma 2.2 of the notes, step 3 of the proof). The function
`z ↦ cos (⟪z - x', x - x'⟫ / ‖x - x'‖ ^ 2)` has the value `cos 1` at `x` and `1` at `x'`.
```
lemma cos_separates_points (x x' : EuclideanSpace ℝ (Fin d)) (h : x ≠ x') :
    ∃ f ∈ OneHiddenLayer.UnboundedClass (fun z => Real.cos z) d, f x ≠ f x'
```

`exp_one_mem` and `exp_separates_points` (Lemma 2.3 of the notes, steps 2 and 3 of the proof). The
proofs are the same with `exp` in place of `cos`; the two values are `exp 1` and `1`.
```
lemma exp_one_mem : (1 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ OneHiddenLayer.UnboundedClass Real.exp d

lemma exp_separates_points (x x' : EuclideanSpace ℝ (Fin d)) (h : x ≠ x') :
    ∃ f ∈ OneHiddenLayer.UnboundedClass Real.exp d, f x ≠ f x'
```

## The Stone-Weierstrass theorem

`networkSubalgebra` was the subalgebra of the continuous functions that a class of networks forms if
it is closed under products and contains `1`.
```
def networkSubalgebra (σ : ℝ → ℝ)
    (hmul : ∀ f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ,
      f₁ ∈ OneHiddenLayer.UnboundedClass σ d → f₂ ∈ OneHiddenLayer.UnboundedClass σ d →
      (fun x => f₁ x * f₂ x) ∈ OneHiddenLayer.UnboundedClass σ d)
    (hone : (1 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ OneHiddenLayer.UnboundedClass σ d) :
    Subalgebra ℝ C(EuclideanSpace ℝ (Fin d), ℝ)
```

`isUniversal_of_separatesPoints` (the common part of the proofs of Lemmas 2.2 and 2.3 of the notes,
from Theorem 2.2). The proof restricts this subalgebra to a compact set and applies the
Stone-Weierstrass theorem of Mathlib. With the lemmas above it gave `cos_isUniversal` and
`exp_isUniversal`.
```
theorem isUniversal_of_separatesPoints (σ : ℝ → ℝ) (hσ : Continuous σ)
    (hmul : ∀ f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ,
      f₁ ∈ OneHiddenLayer.UnboundedClass σ d → f₂ ∈ OneHiddenLayer.UnboundedClass σ d →
      (fun x => f₁ x * f₂ x) ∈ OneHiddenLayer.UnboundedClass σ d)
    (hone : (1 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ OneHiddenLayer.UnboundedClass σ d)
    (hsep : ∀ x y : EuclideanSpace ℝ (Fin d), x ≠ y →
      ∃ f ∈ OneHiddenLayer.UnboundedClass σ d, f x ≠ f y) :
    IsUniversal (OneHiddenLayer.UnboundedClass σ d)
```

## From the cosine to sigmoidal functions and ReLU

`Approximation.Sigmoidal.exists_sum_sub_le` (the last step of the proof sketch of Theorem 2.3 of the
notes, where the details are left as homework). The proof takes the step function of `g` on a fine
grid and replaces every step by a rescaled and translated copy of `σ`.
```
theorem Sigmoidal.exists_sum_sub_le {σ : ℝ → ℝ} (hσ : Sigmoidal σ) {g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hg : ContinuousOn g (Set.Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c t : ℕ → ℝ) (c₀ K : ℝ), ∀ x ∈ Set.Icc a b,
      |c₀ * σ K + ∑ i ∈ range n, c i * σ (K * (x - t i)) - g x| ≤ ε
```

The proof had three private lemmas. `exists_scale`: a rescaled `σ` is close to `1` to the right of
an interval around `0` and close to `0` to the left of it. `exists_grid_interval`: a point of
`[a, a + n * h]` lies between two neighbouring grid points. `abs_add_sum_sub_mul_sub_le`: summation
by parts with approximate steps, where two steps may be arbitrary.
```
lemma Sigmoidal.exists_scale {σ : ℝ → ℝ} (hσ : Sigmoidal σ) {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h) :
    ∃ K, |σ K - 1| ≤ θ ∧ (∀ y, h ≤ y → |σ (K * y) - 1| ≤ θ) ∧
      ∀ y, y ≤ -h → |σ (K * y)| ≤ θ

lemma exists_grid_interval {a h x : ℝ} {n : ℕ} (hn : n ≠ 0) (h0 : a ≤ x) (h1 : x ≤ a + n * h) :
    ∃ j < n, a + j * h ≤ x ∧ x ≤ a + (j + 1 : ℕ) * h

lemma abs_add_sum_sub_mul_sub_le {n j : ℕ} (hj : j < n) {G s : ℕ → ℝ} {η M : ℝ}
    (hG : ∀ i < n, |G (i + 1) - G i| ≤ η) (hs : ∀ i, |s i| ≤ M)
    (h1 : ∀ i < j, |s i - 1| ≤ 1 / n) (h0 : ∀ i, j + 2 ≤ i → |s i| ≤ 1 / n) :
    |G 0 + ∑ i ∈ range n, (G (i + 1) - G i) * s i - G j| ≤ η * (2 * M + 3)
```

`isUniversal_of_forall_neuron` (the proof sketch of Theorem 2.3 of the notes, there for `τ = cos`).
The proof approximates `g` by a network with the activation `τ` and then replaces each neuron. With
the previous lemma it gave `sigmoidal_isUniversal`.
```
theorem isUniversal_of_forall_neuron {σ τ : ℝ → ℝ}
    (hτ : IsUniversal (OneHiddenLayer.UnboundedClass τ d))
    (h : ∀ S : Set (EuclideanSpace ℝ (Fin d)), IsCompact S → ∀ w b, ∀ ε > 0,
      ∃ f ∈ OneHiddenLayer.UnboundedClass σ d,
        ∀ x ∈ S, |f x - τ (OneHiddenLayer.affineMap w b x)| ≤ ε) :
    IsUniversal (OneHiddenLayer.UnboundedClass σ d)
```

`sigmoidal_relu_sub_relu` (Remark 2.6 of the notes, first item). The function is `0` for `z ≤ 0` and
`1` for `z ≥ 1`. With the previous lemma it gave `relu_isUniversal`.
```
theorem sigmoidal_relu_sub_relu :
    Sigmoidal fun z => NeuralNetwork.relu z - NeuralNetwork.relu (z - 1)
```
-/

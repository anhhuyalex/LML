/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

/-!
# The Dovbysh–Sudakov theorem by the strong law of large numbers (statements only)

This file has no declarations. It records, as comments, the statements with which this library
proved the Dovbysh–Sudakov theorem (Panchenko, *The Sherrington-Kirkpatrick Model*, Section 1.5),
and the reconstruction of the random measure from the array (Lemma 1.7). They were proved in this
library up to commit `9b4798191`, which contains the proofs.

Both results are now taken from Tau Ceti:

* `TauCeti.Probability.exists_isMarkovKernel_eq_bind_map_gram_of_not_finiteDimensional` is the
  theorem for arrays indexed by `ℕ`, for every separable Hilbert space of infinite dimension. This
  library adds infinite index sets and finite permutations, in
  `LeanMachineLearning.ForMathlib.Probability.Exchangeable.DovbyshSudakov.DovbyshSudakovMeasure`.
* `TauCeti.Probability.exists_measurable_forall_ae_eq_map_prodMap` and
  `TauCeti.Probability.exists_measurable_forall_ae_eq_map` are the reconstruction, and
  `TauCeti.Probability.not_exists_forall_ae_eq_map_linearIsometryEquiv` is the counterexample for
  surjective isometries.

The blueprint contains the argument below, with its proofs in words. In the statements, `I` is the
unit interval, `R` is the array of random variables on a probability space `(Ω, P)`, `cholInf` is
the infinite Cholesky factor, `ν` is a probability measure on `X`, and `GramArray[x]` is the
array `⟪(x l).1, (x l').1⟫ + δ_{l l'} (x l).2` of points `x l` of `H × ℝ`.

## Step 1: a Gaussian array with covariance `R`

**Separate exchangeability of the Gaussian array of an exchangeable positive semidefinite
array.**  Here `s (l, i) (ω, ξ) = ∑_{k ≤ l} (cholInf (R ω)) l k * ξ i k` with `ξ` an array of
i.i.d. standard Gaussians, and the probability space is `P ⊗ γ`.
```
theorem identDistrib_gaussianArray_separately (hR : ∀ l l', Measurable fun ω => R ω l l')
    (hpsd : ∀ᵐ ω ∂P, ∀ k : ℕ, (Matrix.of fun l l' : Fin k => R ω l l').PosSemidef)
    (hexch : ∀ e : ℕ ≃ ℕ, IdentDistrib (fun ω l l' => R ω (e l) (e l')) R P P)
    {s : ℕ × ℕ → Ω × (ℕ → ℕ → ℝ) → ℝ}
    (hs : ∀ p z, s p z = ∑ k ∈ range (p.1 + 1), cholInf (R z.1) p.1 k * z.2 p.2 k)
    (e₁ e₂ : ℕ ≃ ℕ) :
    IdentDistrib (fun z (p : ℕ × ℕ) => s (e₁ p.1, e₂ p.2) z) (fun z p => s p z)
      (P.prod (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ => gaussianReal 0 1))
      (P.prod (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ => gaussianReal 0 1))
```

**Strong law of large numbers for the Gaussian array.**  Almost surely,
`n⁻¹ ∑_{i<n} g_{l, i} g_{l', i}` converges to the covariance entry `R_{l, l'}`: given `R`, the
columns of the array are i.i.d. centered Gaussian sequences with covariance `R`.
```
theorem ae_tendsto_gaussianArray_mean (hR : ∀ l l', Measurable fun ω => R ω l l')
    (hpsd : ∀ᵐ ω ∂P, ∀ k : ℕ, (Matrix.of fun l l' : Fin k => R ω l l').PosSemidef)
    {s : ℕ × ℕ → Ω × (ℕ → ℕ → ℝ) → ℝ}
    (hs : ∀ p z, s p z = ∑ k ∈ range (p.1 + 1), cholInf (R z.1) p.1 k * z.2 p.2 k) (l l' : ℕ) :
    ∀ᵐ z ∂(P.prod (Measure.infinitePi fun _ : ℕ =>
        Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)),
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, s (l, i) z * s (l', i) z) atTop
        (𝓝 (R z.1 l l'))
```

## Step 2: the strong law for the Aldous–Hoover representation of the Gaussian array

The Aldous–Hoover noise as one i.i.d. family: the map
`((w, u), σ) ↦ ((w, (u, v)), x)` with `v i = σ (inl i)` and `x p = σ (inr p)` sends
`ν ⊗ ν^{⊗ℕ} ⊗ ν^{⊗(ℕ ⊕ ℕ × ℕ)}` to the noise measure of
`ProbabilityTheory.exists_aldousHoover_representation_separately` (for `ν` the uniform measure).
```
theorem measurePreserving_aldousHooverNoise {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] :
    MeasurePreserving
      (fun m : (X × (ℕ → X)) × (ℕ ⊕ ℕ × ℕ → X) =>
        ((m.1.1, (m.1.2, fun i => m.2 (Sum.inl i))), fun p : ℕ × ℕ => m.2 (Sum.inr p)))
      ((ν.prod (Measure.infinitePi fun _ : ℕ => ν)).prod
        (Measure.infinitePi fun _ : ℕ ⊕ ℕ × ℕ => ν))
      ((ν.prod ((Measure.infinitePi fun _ : ℕ => ν).prod
        (Measure.infinitePi fun _ : ℕ => ν))).prod (Measure.infinitePi fun _ : ℕ × ℕ => ν))
```

**Off-diagonal empirical covariance of an Aldous–Hoover array.**  For `l ≠ l'`, almost surely
`n⁻¹ ∑_{i<n} τ (w, u_l, v_i, x_{l, i}) τ (w, u_{l'}, v_i, x_{l', i})` converges to
`∫ h (w, u_l, v) h (w, u_{l'}, v) dv`, where `h (w, a, v) = ∫ τ (w, a, v, x) dx`.  The sections
`τ (w, a, ·, ·)` are assumed square-integrable for almost every `(w, a)`.
```
theorem ae_tendsto_mean_aldousHoover_offDiag (hτ : Measurable τ)
    (hint : ∀ᵐ q ∂(ν.prod ν),
      Integrable (fun p : X × X => τ (q.1, q.2, p.1, p.2) ^ 2) (ν.prod ν)) {l l' : ℕ}
    (hll' : l ≠ l') :
    ∀ᵐ m ∂((ν.prod (Measure.infinitePi fun _ : ℕ => ν)).prod
        (Measure.infinitePi fun _ : ℕ ⊕ ℕ × ℕ => ν)),
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n,
          τ (m.1.1, m.1.2 l, m.2 (Sum.inl i), m.2 (Sum.inr (l, i))) *
            τ (m.1.1, m.1.2 l', m.2 (Sum.inl i), m.2 (Sum.inr (l', i)))) atTop
        (𝓝 (∫ v, (∫ x, τ (m.1.1, m.1.2 l, v, x) ∂ν) * ∫ x, τ (m.1.1, m.1.2 l', v, x) ∂ν ∂ν))
```

**Diagonal empirical covariance of an Aldous–Hoover array.**  Almost surely
`n⁻¹ ∑_{i<n} τ (w, u_l, v_i, x_{l, i})²` converges to `∫∫ τ (w, u_l, v, x)² dx dv`.
```
theorem ae_tendsto_mean_aldousHoover_diag (hτ : Measurable τ)
    (hint : ∀ᵐ q ∂(ν.prod ν),
      Integrable (fun p : X × X => τ (q.1, q.2, p.1, p.2) ^ 2) (ν.prod ν)) (l : ℕ) :
    ∀ᵐ m ∂((ν.prod (Measure.infinitePi fun _ : ℕ => ν)).prod
        (Measure.infinitePi fun _ : ℕ ⊕ ℕ × ℕ => ν)),
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n,
          τ (m.1.1, m.1.2 l, m.2 (Sum.inl i), m.2 (Sum.inr (l, i))) *
            τ (m.1.1, m.1.2 l, m.2 (Sum.inl i), m.2 (Sum.inr (l, i)))) atTop
        (𝓝 (∫ z : X × X, τ (m.1.1, m.1.2 l, z.1, z.2) ^ 2 ∂(ν.prod ν)))
```

**The empirical covariance of an Aldous–Hoover array with square-integrable `τ`.**  Let
`τ` be measurable such that `τ (w, a, ·, ·)` is square-integrable for almost every `(w, a)`.
There are measurable `h : X³ → ℝ` (the partial integral
of `τ` over the last variable, off a null set where `τ (w, a, ·, ·)` is not square-integrable) and
`a : X² → ℝ ≥ 0` (the Jensen gap) such that, almost surely and for all `l, l'`,
`n⁻¹ ∑_{i<n} τ (w, u_l, v_i, x_{l, i}) τ (w, u_{l'}, v_i, x_{l', i})` converges to
`∫ h (w, u_l, v) h (w, u_{l'}, v) dv + δ_{l, l'} a (w, u_l)`.
```
theorem exists_ae_tendsto_mean_aldousHoover (hτ : Measurable τ)
    (hint : ∀ᵐ q ∂(ν.prod ν),
      Integrable (fun p : X × X => τ (q.1, q.2, p.1, p.2) ^ 2) (ν.prod ν)) :
    ∃ (h : X × X × X → ℝ) (a : X × X → ℝ), Measurable h ∧ Measurable a ∧ (∀ q, 0 ≤ a q) ∧
      (∀ q : X × X, Integrable (fun v => h (q.1, q.2, v) ^ 2) ν) ∧
      ∀ᵐ m ∂((ν.prod (Measure.infinitePi fun _ : ℕ => ν)).prod
          (Measure.infinitePi fun _ : ℕ ⊕ ℕ × ℕ => ν)), ∀ l l' : ℕ,
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n,
            τ (m.1.1, m.1.2 l, m.2 (Sum.inl i), m.2 (Sum.inr (l, i))) *
              τ (m.1.1, m.1.2 l', m.2 (Sum.inl i), m.2 (Sum.inr (l', i)))) atTop
          (𝓝 ((∫ v, h (m.1.1, m.1.2 l, v) * h (m.1.1, m.1.2 l', v) ∂ν) +
            if l = l' then a (m.1.1, m.1.2 l) else 0))
```

**Square-integrable sections from a finite empirical limit.**  If the empirical second moments
`n⁻¹ ∑_{i<n} τ (w, u_0, v_i, x_{0, i})²` converge to a finite limit almost surely, then
`τ (w, a, ·, ·)` is square-integrable for almost every `(w, a)`: given `(w, u_0)`, the terms are
i.i.d. and nonnegative, so a nonintegrable section would force the averages to tend to `∞`.
```
theorem ae_integrable_section_of_ae_exists_tendsto (hτ : Measurable τ)
    (hfin : ∀ᵐ m ∂((ν.prod (Measure.infinitePi fun _ : ℕ => ν)).prod
        (Measure.infinitePi fun _ : ℕ ⊕ ℕ × ℕ => ν)), ∃ c : ℝ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n,
        τ (m.1.1, m.1.2 0, m.2 (Sum.inl i), m.2 (Sum.inr (0, i))) *
          τ (m.1.1, m.1.2 0, m.2 (Sum.inl i), m.2 (Sum.inr (0, i)))) atTop (𝓝 c)) :
    ∀ᵐ q ∂(ν.prod ν), Integrable (fun p : X × X => τ (q.1, q.2, p.1, p.2) ^ 2) (ν.prod ν)
```

## Step 3: the representation by functions on the cube

**Theorem 1.7 (Dovbysh–Sudakov representation), in terms of functions.**  Let `R` be a random
array whose finite principal submatrices are almost surely positive semidefinite and whose law is
invariant under simultaneous permutations of finitely many rows and columns.  Then `R` has the law
of `(∫ h (w, u_l, v) h (w, u_{l'}, v) dv + δ_{l, l'} a (w, u_l))_{l, l'}` for measurable `h` with
square-integrable sections and `a ≥ 0`, with `w` and `(u_l)` i.i.d. uniform.  The form of the book,
with a random measure on `L²(0, 1) × ℝ`, is `ProbabilityTheory.exists_dovbysh_sudakov_measure`.
```
theorem exists_dovbysh_sudakov_representation (hR : ∀ l l', Measurable fun ω => R ω l l')
    (hpsd : ∀ᵐ ω ∂P, ∀ k : ℕ, (Matrix.of fun l l' : Fin k => R ω l l').PosSemidef)
    (hexch : ∀ e : Equiv.Perm ℕ, {l | e l ≠ l}.Finite →
      IdentDistrib (fun ω l l' => R ω (e l) (e l')) R P P) :
    ∃ (h : I × I × I → ℝ) (a : I × I → ℝ), Measurable h ∧ Measurable a ∧ (∀ q : I × I, 0 ≤ a q) ∧
      (∀ q : I × I, Integrable (fun v => h (q.1, q.2, v) ^ 2)) ∧
      IdentDistrib (fun ω (p : ℕ × ℕ) => R ω p.1 p.2)
        (fun (η : I × (ℕ → I)) (p : ℕ × ℕ) =>
          (∫ v, h (η.1, η.2 p.1, v) * h (η.1, η.2 p.2, v)) +
            if p.1 = p.2 then a (η.1, η.2 p.1) else 0) P
        ((volume : Measure I).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure I)))
```

**Dovbysh–Sudakov representation of an exchangeable Gram-type law.** Let `Λ` be a probability
measure on arrays, concentrated on positive semidefinite arrays with unit diagonal, and invariant
under the diagonal action of the permutations of finitely many indices. Then `Λ` is the law of the
off-diagonal Gram array `(∫ h (w, u_l, v) h (w, u_{l'}, v) dv)_{l ≠ l'}` (with unit diagonal) of an
i.i.d. sample `h (w, u_l, ·)` from a random probability measure `η (w)` on the unit ball of `L²(0,
1)`: the parameter `w` is the randomness of the asymptotic Gibbs measure. Every `h (w, u, ·)` lies
in the unit ball, `∫ h (w, u, v)² dv ≤ 1`, because the diagonal residual `a = 1 - ∫ h²` is
nonnegative.
```
theorem exists_dovbysh_sudakov_representation_of_gram {Λ : Measure (ℕ → ℕ → ℝ)}
    [IsProbabilityMeasure Λ]
    (hK : ∀ᵐ A ∂Λ, (Matrix.of A).PosSemidef ∧ ∀ l, A l l = 1)
    (hexch : ∀ e : Equiv.Perm ℕ, {l | e l ≠ l}.Finite →
      Λ.map (fun A l l' => A (e l) (e l')) = Λ) :
    ∃ h : I × I × I → ℝ, Measurable h ∧ (∀ q : I × I, Integrable (fun v => h (q.1, q.2, v) ^ 2)) ∧
      (∀ q : I × I, ∫ v, h (q.1, q.2, v) ^ 2 ≤ 1) ∧
      Λ = Measure.map (fun (η : I × (ℕ → I)) (l l' : ℕ) =>
          if l = l' then (1 : ℝ) else ∫ v, h (η.1, η.2 l, v) * h (η.1, η.2 l', v))
        ((volume : Measure I).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure I)))
```

## The reconstruction of the measure

**The diagonal residual `a₀` is a measurable function of the array.**  There is a Borel function
`A` of an array such that, for every law `η` on `H × ℝ` with `a ≥ 0` and an i.i.d. sample
`(h_l, a_l)_l` from `η`, `a₀ = A R` almost surely, where `R_{l,l'} = ⟪h_l, h_l'⟫ + δ_{l,l'} a_l`.
The function `A` is the infimum over rational weights of the quadratic form `‖g₀ - ∑ c_j g_{j+1}‖²`
computed from the entries of `R` (`iInf_quadForm_eq`); it does not depend on `η`.  The almost sure
input is that `(h₀, a₀)` lies in the support of `η`, hence is a cluster point of the sample
(`ProbabilityTheory.ae_forall_mapClusterPt_of_mem_support`).
```
theorem exists_measurable_diag_residual :
    ∃ A : (ℕ → ℕ → ℝ) → ℝ, Measurable A ∧
      ∀ (η : Measure (H × ℝ)) [IsProbabilityMeasure η], (∀ᵐ q ∂η, 0 ≤ q.2) →
        ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => η), A GramArray[x] = (x 0).2
```

**The diagonal residuals `a_l` and the Gram matrix of the `h_l` are measurable functions of
the array.**  There are Borel functions `a' l` and `Γ · l l'` of an array such that, for every law
`η` on `H × ℝ` with `a ≥ 0`, an i.i.d. sample `(h_l, a_l)_l` from `η` and its array `R`, almost
surely `a' l R = a_l` and `Γ R l l' = ⟪h_l, h_l'⟫` for all `l, l'`.  Here `a' l` applies the
function `A` of `exists_measurable_diag_residual` to the array with the indices `0` and `l`
exchanged (the law of the sample is invariant under this exchange), and off the diagonal
`⟪h_l, h_l'⟫ = R l l'` while on the diagonal `⟪h_l, h_l⟫ = R l l - a_l`.
```
theorem exists_measurable_gram_recovery :
    ∃ (a' : ℕ → (ℕ → ℕ → ℝ) → ℝ) (Γ : (ℕ → ℕ → ℝ) → ℕ → ℕ → ℝ),
      (∀ l, Measurable (a' l)) ∧ (∀ l l', Measurable fun R => Γ R l l') ∧
      ∀ (η : Measure (H × ℝ)) [IsProbabilityMeasure η], (∀ᵐ q ∂η, 0 ≤ q.2) →
        ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => η), ∀ l l',
          a' l GramArray[x] = (x l).2 ∧ Γ GramArray[x] l l' = ⟪(x l).1, (x l').1⟫
```

**Lemma 1.7 (Panchenko §1.5), measurable reconstruction of the Dovbysh–Sudakov measure.**
Let `H` be a separable Hilbert space and `H'` a separable Hilbert space that contains an infinite
orthonormal sequence (for example `H' = H` if `H` has infinite dimension).  There is *one*
measurable map `η'` from arrays to probability measures on `H' × ℝ` such that the following holds
for every law `η` on `H × ℝ` with `a ≥ 0` almost surely.  If `(h_l, a_l)_l` are i.i.d. from `η` and
`R_{l,l'} = ⟪h_l, h_l'⟫ + δ_{l,l'} a_l`, then almost surely `η' R` is the image of `η` under
`(h, a) ↦ (U h, a)` for a linear isometry `U : H → H'` depending on the sample.  Thus `η` is
recovered, up to an isometry, as a measurable function of the array `R` alone.

The reconstructed vectors are the images, under a fixed isometry `J` of `H'` into itself, of the
rows `∑_{k ≤ l} L_{l,k} ε_k` of the Cholesky factor of the Gram matrix of the `h_l`, which is a
measurable function of `R` (`exists_measurable_gram_recovery`).  Without `J` the isometry `U` need
not exist: the rows may span `H'` although the `h_l` do not span `H`.
```
theorem exists_measurable_dovbysh_reconstruction {ε : ℕ → H'} (hε : Orthonormal ℝ ε) :
    ∃ η' : (ℕ → ℕ → ℝ) → ProbabilityMeasure (H' × ℝ), Measurable η' ∧
      ∀ (η : Measure (H × ℝ)) [IsProbabilityMeasure η], (∀ᵐ q ∂η, 0 ≤ q.2) →
        ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => η), ∃ U : H →ₗᵢ[ℝ] H',
          (η' GramArray[x] : Measure (H' × ℝ)) = η.map fun q => (U q.1, q.2)
```

**Lemma 1.7 (Panchenko §1.5) for a random measure.**  Let `H` and `H'` be as in
`exists_measurable_dovbysh_reconstruction`.  There is one measurable map `η'` from arrays to
probability measures on `H' × ℝ` with the following property.  Let `η` be a random probability
measure on `H × ℝ`, that is, a Markov kernel `ω ↦ η ω` on a measure space `(Ω, P)`, with `a ≥ 0`
almost surely.  Let `(h_l, a_l)_l` be i.i.d. from `η ω` conditionally on `ω`: the pair of `ω` and
the sample has the law `P ⊗ₘ K` with `K ω = (η ω)^{⊗ ℕ}`.  Then almost surely `η' R` is the image of
`η ω` under `(h, a) ↦ (U h, a)` for a linear isometry `U : H → H'` depending on the sample and on
`ω`, where `R_{l,l'} = ⟪h_l, h_l'⟫ + δ_{l,l'} a_l`.
```
theorem exists_measurable_dovbysh_reconstruction_kernel {ε : ℕ → H'} (hε : Orthonormal ℝ ε) :
    ∃ η' : (ℕ → ℕ → ℝ) → ProbabilityMeasure (H' × ℝ), Measurable η' ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (η : Kernel Ω (H × ℝ)) [IsMarkovKernel η]
        (K : Kernel Ω (ℕ → H × ℝ)), (∀ ω, K ω = Measure.infinitePi fun _ => η ω) →
        (∀ᵐ ω ∂P, ∀ᵐ q ∂η ω, 0 ≤ q.2) →
        ∀ᵐ p ∂(P ⊗ₘ K), ∃ U : H →ₗᵢ[ℝ] H',
          (η' GramArray[p.2] : Measure (H' × ℝ)) = (η p.1).map fun q => (U q.1, q.2)
```

**The isometry in Lemma 1.7 cannot be chosen surjective.**  In a Hilbert space with a countably
infinite Hilbert basis there is no map `η'` (measurable or not) from arrays to measures such that,
for every law `η` with `a ≥ 0`, the measure `η' R` is almost surely the image of `η` under
`(h, a) ↦ (U h, a)` for a *surjective* linear isometry `U` of `H`, that is, for an orthogonal
operator.  Let `η` be a law on the points `(b n, 0)` which charges all of them, and let `S` be the
shift `S (b n) = b (n + 1)`.  Then `η` and its image under `(h, a) ↦ (S h, a)` give arrays with the
same law, but the first one is carried by no proper closed subspace and the second one is carried by
the orthogonal complement of `b 0`.
```
theorem not_exists_dovbysh_reconstruction_linearIsometryEquiv (b : HilbertBasis ℕ ℝ H) :
    ¬ ∃ η' : (ℕ → ℕ → ℝ) → Measure (H × ℝ),
      ∀ (η : Measure (H × ℝ)) [IsProbabilityMeasure η], (∀ᵐ q ∂η, 0 ≤ q.2) →
        ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => η), ∃ U : H ≃ₗᵢ[ℝ] H,
          η' GramArray[x] = η.map fun q => (U q.1, q.2)
```
-/

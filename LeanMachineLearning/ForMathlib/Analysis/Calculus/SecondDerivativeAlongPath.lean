/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The second derivative of a function along a path

`(f ∘ γ)'' t₀ = γ'(t₀)² • f''(γ t₀) + γ''(t₀) • f'(γ t₀)` for `γ : 𝕜 → 𝕜'` and `f : 𝕜' → F`, where
`𝕜'` is a normed field over `𝕜` and `F` a normed space over `𝕜'`: for instance a real path in the
complex plane and a holomorphic `f` with values in a Banach space. Mathlib's
`iteratedDeriv_scomp_two` is the case of a single field, with `ContDiffAt` hypotheses.
-/

@[expose] public section

open Filter Topology

variable {𝕜 𝕜' F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜'] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace 𝕜' F]
  [IsScalarTower 𝕜 𝕜' F]

/-- **The second-order chain rule along a path**: `f` need only be differentiable near `γ t₀` over
the larger field, with `deriv f` differentiable at `γ t₀`. -/
theorem hasDerivAt_deriv_comp_path {f : 𝕜' → F} {γ : 𝕜 → 𝕜'} {t₀ : 𝕜} {γ'' : 𝕜'}
    (hf : ∀ᶠ z in 𝓝 (γ t₀), DifferentiableAt 𝕜' f z)
    (hf' : DifferentiableAt 𝕜' (deriv f) (γ t₀)) (hγ : ∀ᶠ t in 𝓝 t₀, DifferentiableAt 𝕜 γ t)
    (hγ' : HasDerivAt (deriv γ) γ'' t₀) :
    HasDerivAt (deriv (f ∘ γ))
      (deriv γ t₀ ^ 2 • deriv (deriv f) (γ t₀) + γ'' • deriv f (γ t₀)) t₀ := by
  have hγ0 : HasDerivAt γ (deriv γ t₀) t₀ := hγ.self_of_nhds.hasDerivAt
  have hev : deriv (f ∘ γ) =ᶠ[𝓝 t₀] fun t => deriv γ t • deriv f (γ t) := by
    filter_upwards [hγ, hγ0.continuousAt.eventually hf] with t ht htf
    exact (htf.hasDerivAt.scomp t ht.hasDerivAt).deriv
  have h := hγ'.smul (hf'.hasDerivAt.scomp t₀ hγ0)
  rw [Function.comp_apply, smul_smul, ← sq] at h
  exact h.congr_of_eventuallyEq hev

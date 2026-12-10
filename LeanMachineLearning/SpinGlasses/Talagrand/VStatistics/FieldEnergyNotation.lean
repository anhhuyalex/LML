/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityModel

/-!
# Notation for the proof of Theorem 5.4.3

Talagrand, *Spin Glasses* Vol. I, Section 5.4. The statements of the lemmas in the proof of
Theorem 5.4.3 are long nested integrals; these scoped notations (`open scoped
SpinGlasses.FieldEnergyNotation`) shorten them. All notations are hygienic: every variable that
they bind is an explicit identifier argument, and every parameter is an explicit argument.

* `VK[c, u, K]` is the two-body field energy on the active constraints `K` (the book's `H_{N,M-3}`);
* `Aemp[c, u, γ, J, y, S]` is `A(y) = N⁻¹ ∑_{k ∈ J} u(S_k, y) - γ(y)` of (5.51);
* `𝔼⟨F⟩[ω, x; V, t, P]` is `E⟨F⟩` for the smart-path Gibbs law of the field energy `V` (the book's
  `E⟨·⟩_{t,~}` for `V = VK[c, u, K]`); the identifiers `ω, x` name the disorder and the state in
  the observable `F`;
* `𝔼₂⟨F⟩[ω, τ; V, t, P]` is the same for two replicas `τ`;
* `R₁₂[N, τ, q]` is the overlap `R₁₂ - q` of the two replicas `τ`, over `N + 1` coordinates;
* `𝔼ν⟨F⟩[p, σ; R, V, J, t, q, s, P]` is the book's `ν_{t,v}(F)` (5.33) for the cavity energy;
* `𝔼ᴿ⟨F⟩[ω, σ; R, V, t, P]` is the replica average `E⟨F⟩_{t,~}` of the smart path.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses.FieldEnergyNotation

/-- The two-body field energy on the active constraints `K`:
`c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ K \ {k₁}, u (S k₁) (S k₂)`. -/
scoped notation "VK[" c ", " u ", " K "]" =>
  fun S : Fin _ → ℝ => c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ Finset.erase K k₁, u (S k₁) (S k₂)

/-- The empirical field `A(y) = c ∑_{k ∈ J} u(S_k, y) - γ(y)` of (5.51). -/
scoped notation "Aemp[" c ", " u ", " γ ", " J ", " y ", " S "]" =>
  c * ∑ k ∈ J, u (S k) y - γ y

/-- The expected smart-path Gibbs average of `F` (a function of the disorder `ω` and the state
`x`) for the field energy `V`, at time `t`, over the disorder law `P`. -/
scoped macro "𝔼⟨" F:term "⟩[" ω:ident ", " x:ident "; " V:term ", " t:term ", " P:term "]" :
    term =>
  `(∫ $ω:ident, ∫ $x:ident, $F ∂((smartPathBase _ _).tilted (smartPathFieldEnergy $V $t $ω)) ∂$P)

/-- The same average for two replicas `τ`. -/
scoped macro "𝔼₂⟨" F:term "⟩[" ω:ident ", " τ:ident "; " V:term ", " t:term ", " P:term "]" :
    term =>
  `(∫ $ω:ident, ∫ $τ:ident : Fin 2 → SmartPathState _ _, $F ∂(Measure.pi fun _ : Fin 2 =>
    (smartPathBase _ _).tilted (smartPathFieldEnergy $V $t $ω)) ∂$P)

/-- The overlap `R₁₂ - q` of the two replicas `τ`, over `N + 1` coordinates. -/
scoped notation "R₁₂[" N ", " τ ", " q "]" =>
  ((∑ i, (((τ 0).1.1 i : ℤ) : ℝ) * (((τ 1).1.1 i : ℤ) : ℝ)) +
    (((τ 0).1.2 : ℤ) : ℝ) * (((τ 1).1.2 : ℤ) : ℝ)) / ((N : ℝ) + 1) - q

/-- `𝔼ν⟨F⟩[p, σ; R, V, J, t, q, s, P]` is the quenched replica average
`∫ p, ∫ σ, F ∂(∏_{r ∈ R} tilted law of the cavity energy)` of the book's `ν_{t,v}(F)` (5.33), at the
angle `s` (`v = cos² s`; `s = π / 2` is `v = 0`), with field energy `V`, removed set `J`, and
quenched law `P` of `p = (disorder, z)`. -/
scoped macro "𝔼ν⟨" F:term "⟩[" p:ident ", " σ:ident "; " R:term ", " V:term ", " J:term ", "
    t:term ", " q:term ", " s:term ", " P:term "]" : term =>
  `(∫ $p:ident, ∫ $σ:ident : $R → SmartPathState _ _ × (Fin _ → ℝ), $F
    ∂(Measure.pi fun _ : $R => ((smartPathBase _ _).prod
      (Measure.pi fun _ : Fin _ => gaussianReal 0 1)).tilted
        (cavityFieldEnergy $V $J $t $q $s ($p).1 ($p).2)) ∂$P)

/-- `𝔼ᴿ⟨F⟩[ω, σ; R, V, t, P]` is the replica average `E⟨F⟩_{t,~}` for the smart-path Gibbs law of
the field energy `V` (the book's `E⟨·⟩_{t,~}` for `V = VK[c, u, K]`), `R` replicas. -/
scoped macro "𝔼ᴿ⟨" F:term "⟩[" ω:ident ", " σ:ident "; " R:term ", " V:term ", " t:term ", "
    P:term "]" : term =>
  `(∫ $ω:ident, ∫ $σ:ident : $R → SmartPathState _ _, $F
    ∂(Measure.pi fun _ : $R => (smartPathBase _ _).tilted (smartPathFieldEnergy $V $t $ω)) ∂$P)

end SpinGlasses.FieldEnergyNotation

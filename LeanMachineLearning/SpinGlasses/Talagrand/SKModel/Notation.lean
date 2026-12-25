/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FinPairs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Notation for the SK energy, the cavity path and the `n`-replica average

Many statements about the SK model take a functional `ν` on observables of `n` replicas and the
hypothesis that `ν` is the disorder average of the Gibbs average
`ν Φ = 𝔼_g ∫ Φ d(Gibbs_{g}^{⊗n})`, where `Gibbs_g` is the tilted counting measure on
`Fin (N + 1) → ℤˣ` with the energy `skGibbsEnergy (N + 1) β h g` (written out).  The notation
`skReplicaAverage% N β h ν n` expands to exactly that proposition; it is a macro, not a
definition, so statements using it are syntactically the expanded ones after elaboration.
All macros are hygienic: the parameters `N β h q` are explicit arguments, not captured from
the context.

The other macros spell out the SK energy (`skEnergy%`) and the cavity path of Section 1.6
(`skCavityBase%`, `skCavityEnergy%`, `skCavityKernel%`, `skReplicaOverlapStat%`).

**`skGibbsEnergy` or `skEnergy%`?**  Use the definition `skGibbsEnergy` when a statement is about
the SK model at a general size or is reused through rewriting lemmas (`skGibbsEnergy_succ_eq`
and its relatives).  Use `skEnergy%` inside statements that must match the written-out energy of
`skReplicaAverage%` syntactically, so that callers can apply them without unfolding a definition.

This file imports only the coupling index set `FinPairs` and the Mathlib notions occurring in
the expansions, so it sits at the bottom of the Talagrand import graph.
-/

@[expose] public section

/-- `skReplicaAverage% N β h ν n` is the statement that `ν` is the SK `n`-replica average at
`N β h`:
`∀ Φ, ν Φ = ∫ g, ∫ σ, Φ σ ∂(Measure.pi fun _ : Fin n => count.tilted (energy g))
  ∂(Gaussian disorder)`.
-/
macro "skReplicaAverage% " N:term:max ppSpace β:term:max ppSpace h:term:max ppSpace
    ν:term:max ppSpace n:term:max : term =>
  `(∀ Φ, $ν Φ = ∫ g : SpinGlasses.FinPairs ($N + 1) → ℝ, ∫ σ : Fin $n → Fin ($N + 1) → ℤˣ, Φ σ
      ∂(MeasureTheory.Measure.pi fun _ : Fin $n => MeasureTheory.Measure.count.tilted
        fun a : Fin ($N + 1) → ℤˣ =>
          (Real.sqrt ($N + 1))⁻¹ * $β *
            (∑ p : SpinGlasses.FinPairs ($N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
          $h * ∑ i : Fin ($N + 1), (a i : ℝ))
      ∂(MeasureTheory.Measure.pi fun _ : SpinGlasses.FinPairs ($N + 1) =>
        ProbabilityTheory.gaussianReal 0 1))

/-- `skEnergy% N β h` is the SK energy
`fun g a => (√(N+1))⁻¹ β ∑_{p} g_p a_{p₁} a_{p₂} + h ∑ᵢ aᵢ` of a configuration
`a : Fin (N + 1) → ℤˣ` for the pair disorder `g : FinPairs (N + 1) → ℝ` (the function
`skGibbsEnergy (N + 1) β h`, written out). -/
macro "skEnergy% " N:term:max ppSpace β:term:max ppSpace h:term:max : term =>
  `(fun g a =>
      (Real.sqrt ($N + 1))⁻¹ * $β *
        (∑ p : SpinGlasses.FinPairs ($N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
      $h * ∑ i : Fin ($N + 1), (a i : ℝ))

/-- `skCavityBase% N β h` is the energy of the first `N` spins (the old couplings `g'`) and the
field, as a function of a configuration `a : Fin (N + 1) → ℤˣ`: the part of the interpolating
Hamiltonian (1.147) that does not depend on the angle. -/
macro "skCavityBase% " N:term:max ppSpace β:term:max ppSpace h:term:max : term =>
  `(fun g' a =>
      (Real.sqrt ($N + 1))⁻¹ * $β *
          (∑ p : SpinGlasses.FinPairs $N,
            g' p * (a p.val.1.castSucc : ℝ) * (a p.val.2.castSucc : ℝ)) +
        $h * ∑ i : Fin ($N + 1), (a i : ℝ))

/-- `skCavityEnergy% N β q B` is the interpolating Hamiltonian of Eq. (1.147), as a function of
`s`, `g'`, `ω` and `a`: the angle `s` (`t = cos² s`) interpolates between the new-coupling term
(`cos s`, Gaussian `ω.1`) and the field term (`sin s`, Gaussian `ω.2`) on top of the base energy
`B g' a`.  For `B := skCavityBase% N β h` this is the definition `skCavityPathEnergy N β q h`, which
new statements use. -/
macro "skCavityEnergy% " N:term:max ppSpace β:term:max ppSpace q:term:max ppSpace
    B:term:max : term =>
  `(fun s g' ω a =>
      Real.cos s * ((Real.sqrt ($N + 1))⁻¹ * $β *
        (a (Fin.last $N) : ℝ) * ∑ i : Fin $N, ω.1 i * (a i.castSucc : ℝ)) +
      Real.sin s * ($β * (a (Fin.last $N) : ℝ) * ω.2 * Real.sqrt $q) + $B g' a)

/-- `skCavityKernel% N β q` is the covariance kernel `K a b` of the cavity path (the `last`-spin
product times the overlap of the first `N` spins centred at `q`).  This is the definition
`skCavityPathKernel N β q`, which new statements use. -/
macro "skCavityKernel% " N:term:max ppSpace β:term:max ppSpace q:term:max : term =>
  `(fun a b =>
      $β ^ 2 * (a (Fin.last $N) : ℝ) * (b (Fin.last $N) : ℝ) *
        (($N + 1 : ℝ)⁻¹ *
          ((fun i : Fin $N => (a i.castSucc : ℝ)) ⬝ᵥ fun i : Fin $N =>
            (b i.castSucc : ℝ)) - $q))

/-- `skReplicaOverlapStat% k N q L S a b` is the centred overlap statistic of the pair
`(a j, b j)` of replicas against the fresh replicas `j`:
`fun j ρ => (N+1)⁻¹ ∑_{v : Fin k} X_L X_S - [¬ (L j ∨ S j)] q`, where
`X_L = ρ(a j) v - ρ(j₁) v` if `L j` and `ρ(j₁) v` otherwise (similarly `X_S` with `b j`,
`j₂`). `k` is `N + 1` (all sites) or `N` (the first `N` sites). Like the other macros it uses
no ambient variables. -/
macro "skReplicaOverlapStat% " k:term:max ppSpace N:term:max ppSpace q:term:max ppSpace
    L:term:max ppSpace S:term:max ppSpace a:term:max ppSpace b:term:max : term =>
  `(fun j ρ =>
      (($N + 1 : ℝ)⁻¹ * ∑ v : Fin $k,
        (if $L j then (ρ (.inl ($a j)) v : ℝ) - (ρ (.inr (.inl j)) v : ℝ)
          else (ρ (.inr (.inl j)) v : ℝ)) *
        (if $S j then (ρ (.inl ($b j)) v : ℝ) - (ρ (.inr (.inr j)) v : ℝ)
          else (ρ (.inr (.inr j)) v : ℝ))) - (if $L j || $S j then 0 else $q))

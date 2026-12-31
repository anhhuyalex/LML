/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SinCosBracket
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityBgNotation
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityModel
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityFieldIBP
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityDerivativeBound

/-!
# The first interpolation of Theorem 5.4.3: from the smart path to the decoupled endpoint

Talagrand, Section 5.4, (5.54)--(5.57). For the energy `V_K` of the active constraints `K`, a
constraint `k₀ ∈ K` and the field observable `Φ(Y) = (α u(Y_{k₀}, y) - γ(y)) A_*(Y)`,
`A_*(Y) = c ∑_{k ∈ K \ {k₀}} u(Y_k, y) - γ(y)`, the function `ψ(s) = ν_{t,s}(Φ)` of the angle `s`
of the second interpolation (5.31) with `J = {k₀}` starts at the smart-path average `E⟨Φ⟩_{t,~}`
and ends at the decoupled endpoint, where the field of `k₀` is `√q z_{k₀} + √(1 - q) ξ̂_{k₀}`. The
bound (5.37) for field observables, Lemma 5.3.3 and the integral of `|sin s cos s|` over
`[0, π/2]` bound the difference.

The system is the extended deleted system of the interpolating cavity: a finite nonzero spin law
`ρ` and a background angle `φ` (any real number): the fields off the removed constraint have the
angle `φ`, `Y_k = cos φ S_k + sin φ θ_k`, and the angle `s` of the removed constraint runs from
`φ` (an equivalent representative `≥ π/2 - 2π`) to `π/2`. For `φ = 0` and `ρ` the counting measure
these are the smart-path fields of Section 5.3 (`cavityFieldVec_eq_bg`).

The observable `Φ` is built as a `ReplicaFieldObservable` from the observables `Y ↦ u(Y_{r₀ k}, y)`
of one coordinate (`replicaFieldObservable_of_coords`) and the combinators
`ReplicaFieldObservable.smul`, `.add`, `.sum`, `.mul`. Since `A_*` does not depend on the field
`Y_{k₀}`, the value of `Φ` and its `k₀`-partials are dominated by a multiple of `|A_*|`, which is
what the bound (5.37) of `CavityDerivativeBound` needs.

* `SpinGlasses.exists_replicaFieldObservable_mul_sum_pair`: the observable and its domination;
* `SpinGlasses.integral_integral_pi_tilted_cavityFieldEnergy_zero_eq`: (5.34) for an observable of
  the disorder and the smart-path states;
* `SpinGlasses.cavityFieldVecBg_of_cos_sin_eq`, `SpinGlasses.cavityFieldEnergyBg_of_cos_sin_eq`,
  `SpinGlasses.cavityFieldEnergyBg_self`: the fields and the energy depend on the angle only
  through its cosine and sine, and at `ψ = φ` the set `J` is irrelevant;
* `SpinGlasses.integral_integral_nuBg_singleton_le_exp_mul`: Lemma 5.3.3 for the two-body energy and
  one removed constraint, and `SpinGlasses.integral_integral_cavityBg_singleton_moments_le`, its
  case of the second moments of `A_*` and of the overlap;
* `SpinGlasses.hasDerivAt_and_abs_deriv_cavityBg_singleton_le`: the bound (5.37) of `ψ'`;
* `SpinGlasses.exists_abs_sub_cavity_endpoint_le`: the bound of the difference (5.54)--(5.57),
  with a background angle and a spin law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal

namespace SpinGlasses

/-! ### The field observable -/

/-- **The observable `Φ = (a u(Y_{k₀}, y) - g₁) (c ∑_{k ∈ K \ {k₀}} u(Y_k, y) - g₂)` of the field
vectors of a replica `r₀`** is a `ReplicaFieldObservable` for a two-body potential `u` with the
bounds `PairPotential`. Its value and its partials and second partials in the coordinate `k₀`
(the only partials that do not vanish on the second factor) are dominated by `A |f|` with
`A = |a| D + |g₁|` and `f` the second factor, because that factor does not contain the field
`Y_{r₀ k₀}`. -/
theorem exists_replicaFieldObservable_mul_sum_pair {X R ι : Type*} [MeasurableSpace X] [Fintype R]
    [Fintype ι] [DecidableEq ι] {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotential u w w₁ D) (r₀ : R) (K : Finset ι) (k₀ : ι) (a c g₁ g₂ y : ℝ) :
    ∃ (Φ' : ι → R → X → (R → ι → ℝ) → ℝ) (Φ'' : ι → R → R → X → (R → ι → ℝ) → ℝ)
      (C C' C'' : ℝ), ReplicaFieldObservable (fun (_ : X) (Y : R → ι → ℝ) =>
        (a * u (Y r₀ k₀) y - g₁) * (c * ∑ k ∈ K.erase k₀, u (Y r₀ k) y - g₂)) Φ' Φ'' C C' C'' ∧
      (∀ (_ : X) (Y : R → ι → ℝ),
        |(a * u (Y r₀ k₀) y - g₁) * (c * ∑ k ∈ K.erase k₀, u (Y r₀ k) y - g₂)| ≤
          (|a| * D + |g₁|) * |c * ∑ k ∈ K.erase k₀, u (Y r₀ k) y - g₂|) ∧
      (∀ (r : R) (x : X) (Y : R → ι → ℝ), |Φ' k₀ r x Y| ≤
          (|a| * D + |g₁|) * |c * ∑ k ∈ K.erase k₀, u (Y r₀ k) y - g₂|) ∧
      (∀ (r r' : R) (x : X) (Y : R → ι → ℝ), |Φ'' k₀ r r' x Y| ≤
          (|a| * D + |g₁|) * |c * ∑ k ∈ K.erase k₀, u (Y r₀ k) y - g₂|) := by
  classical
  have hD : 0 ≤ D := hu.D_nonneg
  have one (k : ι) : ReplicaFieldObservable (fun (_ : X) (Y : R → ι → ℝ) => u (Y r₀ k) y)
      (fun k' r _ Y => if r = r₀ ∧ k' = k then w (Y r₀ k) y else 0)
      (fun k' r r' _ Y => if r = r₀ ∧ k' = k then
        if r' = r₀ ∧ k' = k then w₁ (Y r₀ k) y else 0 else 0) D D D := by
    simpa using replicaFieldObservable_of_coords (X := X) (fun _ : Unit => (r₀, k))
      (g := fun x => u (x ()) y) (g' := fun _ x => w (x ()) y) (g'' := fun _ _ x => w₁ (x ()) y)
      (fun x => ((hu.hasDerivAt_fst _ y).comp_hasFDerivAt x
        (hasFDerivAt_apply () x)).congr_fderiv (by simp))
      (fun _ x => ((hu.hasDerivAt_partial _ y).comp_hasFDerivAt x
        (hasFDerivAt_apply () x)).congr_fderiv (by simp))
      (fun _ _ => hu.measurable_partial₂.comp
        (by fun_prop : Measurable fun x : Unit → ℝ => (x (), y)))
      (fun x => hu.abs_le _ y) (fun _ x => hu.abs_partial_le _ y)
      fun _ _ x => hu.abs_partial₂_le _ y
  have hA := ((one k₀).smul a).add (replicaFieldObservable_const (X := X) (R := R) (ι := ι) (-g₁))
  have hB := (ReplicaFieldObservable.sum (K.erase k₀) fun k _ => (one k).smul c).add
    (replicaFieldObservable_const (X := X) (R := R) (ι := ι) (-g₂))
  have hAB := hA.mul hB
  have hF (Y : R → ι → ℝ) : ∑ k ∈ K.erase k₀, c * u (Y r₀ k) y + -g₂ =
      c * ∑ k ∈ K.erase k₀, u (Y r₀ k) y - g₂ := by
    rw [← Finset.mul_sum, sub_eq_add_neg]
  have hz (p : Prop) [Decidable p] (v : ι → ℝ) :
      ∑ j ∈ K.erase k₀, c * (if p ∧ k₀ = j then v j else 0) = 0 :=
    Finset.sum_eq_zero fun j hj => by simp [(Finset.ne_of_mem_erase hj).symm]
  have hle {p : Prop} [Decidable p] {v F : ℝ} (hv : |v| ≤ D) :
      |a * (if p then v else 0) * F| ≤ (|a| * D + |g₁|) * |F| := by
    rw [abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)).trans
      (le_add_of_nonneg_right (abs_nonneg g₁))) (abs_nonneg _)
    split_ifs
    exacts [hv, by rwa [abs_zero]]
  refine ⟨_, _, _, _, _, by simpa only [hF, ← sub_eq_add_neg] using hAB, fun x Y => ?_,
    fun r x Y => ?_, fun r r' x Y => ?_⟩
  · rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add ?_ le_rfl)) (abs_nonneg _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hu.abs_le _ _) (abs_nonneg a)
  · simpa only [hz _ fun j => w (Y r₀ j) y, hF, add_zero, mul_zero, and_true] using
      hle (p := r = r₀) (hu.abs_partial_le _ y)
  · simp only [hz _ fun j => w (Y r₀ j) y, hz _ fun j => if r' = r₀ ∧ k₀ = j then _ else 0,
      add_zero, mul_zero, and_true]
    exact hle (by split_ifs; exacts [hu.abs_partial₂_le _ y, by rwa [abs_zero]])

/-! ### The interpolation -/

open scoped SpinGlasses.FieldEnergyNotation

variable {N M : ℕ}

/-- **(5.34) for observables of the disorder and the states.** At `s = 0` the new coordinates do
not enter the energy, so an observable `F(ω, σ)` of the disorder and the smart-path states of the
replicas has the same average under the interpolating system as under the smart-path Gibbs law. -/
theorem integral_integral_pi_tilted_cavityFieldEnergy_zero_eq {R : Type*} [Fintype R]
    (V : (Fin M → ℝ) → ℝ) (J : Finset (Fin M)) (t q : ℝ)
    {P : Measure (SmartPathDisorder N M)} [IsProbabilityMeasure P]
    (F : SmartPathDisorder N M → (R → SmartPathState N M) → ℝ) :
    ∫ p, ∫ σ : R → SmartPathState N M × (Fin M → ℝ), F p.1 (fun r => (σ r).1)
      ∂(Measure.pi fun _ : R => ((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q 0 p.1 p.2))
      ∂(P.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) =
    ∫ ω, ∫ a, F ω a ∂(Measure.pi fun _ : R =>
      (smartPathBase N M).tilted (smartPathFieldEnergy V t ω)) ∂P := by
  simp only [integral_pi_tilted_cavityFieldEnergy_zero (R := R) V J t q _ _ (F _)]
  exact integral_prod_fun_fst_of_isProbabilityMeasure P
    (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    (fun ω => ∫ a, F ω a ∂(Measure.pi fun _ : R =>
      (smartPathBase N M).tilted (smartPathFieldEnergy V t ω)))



/-- The fields of the interpolating cavity depend on the angle of the removed constraints only
through its cosine and its sine (they are `2π`-periodic in the angle). -/
theorem cavityFieldVecBg_of_cos_sin_eq {s ψ : ℝ} (hc : Real.cos s = Real.cos ψ)
    (hs : Real.sin s = Real.sin ψ) (J : Finset (Fin M)) (t q φ : ℝ) (ω : SmartPathDisorder N M)
    (z : Fin M → ℝ) (x : SmartPathState N M × (Fin M → ℝ)) (k : Fin M) :
    cavityFieldVecBg J t q φ s ω z x k = cavityFieldVecBg J t q φ ψ ω z x k := by
  simp only [cavityFieldVecBg_def]
  split_ifs
  · rw [hc, hs]
  · rfl

/-- The energy of the interpolating cavity depends on the angle of the removed constraints only
through its cosine and its sine. -/
theorem cavityFieldEnergyBg_of_cos_sin_eq {s ψ : ℝ} (hc : Real.cos s = Real.cos ψ)
    (hs : Real.sin s = Real.sin ψ) (V : (Fin M → ℝ) → ℝ) (J : Finset (Fin M)) (t q φ : ℝ)
    (ω : SmartPathDisorder N M) (z : Fin M → ℝ) :
    cavityFieldEnergyBg V J t q φ s ω z = cavityFieldEnergyBg V J t q φ ψ ω z := by
  funext x
  rw [cavityFieldEnergyBg_def, cavityFieldEnergyBg_def,
    funext (cavityFieldVecBg_of_cos_sin_eq hc hs J t q φ ω z x)]

/-- At the angle `ψ = φ` the removed set is irrelevant for the energy as well: this is the
energy of the interpolating system itself. -/
theorem cavityFieldEnergyBg_self (V : (Fin M → ℝ) → ℝ) (J J' : Finset (Fin M)) (t q φ : ℝ)
    (ω : SmartPathDisorder N M) (z : Fin M → ℝ) :
    cavityFieldEnergyBg V J t q φ φ ω z = cavityFieldEnergyBg V J' t q φ φ ω z := by
  funext x
  rw [cavityFieldEnergyBg_def, cavityFieldEnergyBg_def, cavityFieldVecBg_self J J']

/-- **The energy varies by at most `2 α D` with one field.** Two field vectors that agree off
`k₀ ∈ K` have two-body energies over `K` that differ by at most `2 |c| |K| D`: the energy over
`K \ {k₀}` is the same, and for each vector the terms containing `k₀` are at most `|c| |K| D`. -/
theorem abs_pairFieldSum_sub_le_of_eqOn_erase {κ : Type*} [DecidableEq κ] {u : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : ∀ x y, |u x y| ≤ D) (c : ℝ) {K : Finset κ} {k₀ : κ} (hk₀ : k₀ ∈ K) {S S' : κ → ℝ}
    (hS : ∀ k ∈ K.erase k₀, S k = S' k) :
    |c / 2 * (∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S k₁) (S k₂)) -
      c / 2 * (∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S' k₁) (S' k₂))| ≤ 2 * (|c| * K.card * D) := by
  have hsub (T : κ → ℝ) := abs_pairFieldSum_sub_of_subset (c := c) hu (Finset.erase_subset k₀ K) T
  simp only [Finset.sdiff_erase_self hk₀, Finset.card_singleton, Nat.cast_one, mul_one] at hsub
  have hE : (∑ k₁ ∈ K.erase k₀, ∑ k₂ ∈ (K.erase k₀).erase k₁, u (S k₁) (S k₂)) =
      ∑ k₁ ∈ K.erase k₀, ∑ k₂ ∈ (K.erase k₀).erase k₁, u (S' k₁) (S' k₂) :=
    Finset.sum_congr rfl fun k₁ h₁ => Finset.sum_congr rfl fun k₂ h₂ => by
      rw [hS k₁ h₁, hS k₂ (Finset.mem_of_mem_erase h₂)]
  have h1 := hsub S
  rw [hE] at h1
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add h1 ((abs_sub_comm _ _).trans_le (hsub S')))

/-- **Lemma 5.3.3 for one removed constraint of the two-body energy.** The quenched `R`-replica
average of a bounded nonnegative observable at any angle `s` of the removed constraint `k₀ ∈ K` is
at most `exp (2 |R| · 2 |c| |K| D)` times its average in the system without removed constraint. -/
theorem integral_integral_nuBg_singleton_le_exp_mul {R : Type*} [Fintype R] {u w w₁ : ℝ → ℝ → ℝ}
    {D : ℝ} (hu : PairPotential u w w₁ D) (c : ℝ) {K : Finset (Fin M)} {k₀ : Fin M} (hk₀ : k₀ ∈ K)
    {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ] (t q φ s : ℝ)
    {P : Measure (SmartPathDisorder N M × (Fin M → ℝ))} [IsProbabilityMeasure P]
    {G : SmartPathDisorder N M × (Fin M → ℝ) → (R → SmartPathState N M × (Fin M → ℝ)) → ℝ}
    (hG : Measurable fun p : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (R → SmartPathState N M × (Fin M → ℝ)) => G p.1 p.2)
    {C : ℝ} (hG0 : ∀ ω σ, 0 ≤ G ω σ) (hGb : ∀ ω σ, G ω σ ≤ C) :
    𝔼νBg⟨G p σ⟩[p, σ; ρ, R, VK[c, u, K], {k₀}, t, q, φ, s, P] ≤
      Real.exp (2 * Fintype.card R * (2 * (|c| * K.card * D))) *
        𝔼νBg⟨G p σ⟩[p, σ; ρ, R, VK[c, u, K], ∅, t, q, φ, φ, P] := by
  have hV := hu.toFieldOn (M := M) c K
  have h := integral_integral_pi_tilted_cavityFieldEnergyBg_le_exp_mul (R := R) (ρ := ρ)
    hV.measurable hV.measurable hV.le (J := {k₀}) (fun S S' hS =>
      abs_pairFieldSum_sub_le_of_eqOn_erase hu.abs_le c hk₀ fun k hk =>
        hS k (Finset.notMem_singleton.2 (Finset.ne_of_mem_erase hk))) t q φ φ s (P := P) hG hG0 hGb
  simpa only [cavityFieldEnergyBg_self (VK[c, u, K]) {k₀} ∅ t q φ] using h

/-- Off the removed constraint `k₀` the fields do not depend on its angle, so the empirical field
over `K \ {k₀}` is that of the system without removed constraint. -/
theorem empiricalField_erase_cavityFieldVecBg_singleton (c : ℝ) (u : ℝ → ℝ → ℝ) (γ : ℝ → ℝ)
    (K : Finset (Fin M)) (k₀ : Fin M) (y t q φ s : ℝ) (ω : SmartPathDisorder N M) (z : Fin M → ℝ)
    (x : SmartPathState N M × (Fin M → ℝ)) :
    Aemp[c, u, γ, K.erase k₀, y, cavityFieldVecBg {k₀} t q φ s ω z x] =
      Aemp[c, u, γ, K.erase k₀, y, cavityFieldVecBg ∅ t q φ φ ω z x] := by
  congr 2
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [cavityFieldVecBg_of_notMem (Finset.notMem_singleton.2 (Finset.ne_of_mem_erase hk)),
    cavityFieldVecBg_of_notMem (Finset.notMem_empty k)]

/-- **The derivative bound (5.37) along the angle of one removed constraint.** For the observable
`Φ(Y) = (a u(Y_{k₀}, y) - γ(y)) A_*(Y)`, `A_*(Y) = c' ∑_{k ∈ K \ {k₀}} u(Y_k, y) - γ(y)`, the
quenched average `ψ(s)` over the extended cavity at the angle `s` of the removed constraint `k₀` is
differentiable, and `|ψ'(s)|` is bounded by (5.37) with one replica and `p₁ = p₂ = 2`; the factor
`A_*` does not contain the field of `k₀`, so it dominates `Φ` and its partial derivatives. -/
theorem hasDerivAt_and_abs_deriv_cavityBg_singleton_le {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotential u w w₁ D) (K : Finset (Fin M)) (k₀ : Fin M)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold]
    (hstd : ∀ i, IsStdGaussianCoord Pold (fun g => g k₀ i)
      (fun g τ => update g k₀ (update (g k₀) i τ)))
    (hint : ∀ i, Integrable (fun g : Fin M → Fin N → ℝ => g k₀ i) Pold) (v : ℝ≥0) (α c c' : ℝ)
    (γ : ℝ → ℝ) {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ] {t q : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (φ y : ℝ) {ψ : ℝ → ℝ}
    (hψ : ∀ s, ψ s = 𝔼Bg⟨(α * u (cavityFieldVecBg {k₀} t q φ s p.1 p.2 a k₀) y - γ y) *
        Aemp[c', u, γ, K.erase k₀, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a]⟩[p, a; ρ,
        VK[c, u, K], {k₀}, t, q, φ, s,
        (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) (s : ℝ) :
    HasDerivAt ψ (deriv ψ s) s ∧ |deriv ψ s| ≤ 2 * 1 * (2 * 1 + 1) *
      (1 * ((|α| * D + |γ y|) * (1 + |c| * K.card * D) ^ 2 * |Real.sin s * Real.cos s|)) *
        (√(𝔼Bg⟨Aemp[c', u, γ, K.erase k₀, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] ^ 2⟩[p, a; ρ,
            VK[c, u, K], {k₀}, t, q, φ, s,
            (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) *
          √(𝔼νBg⟨Rov[N, (fun r => (σ r).1.1), q] ^ 2⟩[p, σ; ρ, Fin 2, VK[c, u, K], {k₀}, t, q, φ,
            s, (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) +
          1 / ((N : ℝ) + 1) *
            𝔼Bg⟨|Aemp[c', u, γ, K.erase k₀, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a]|⟩[p, a; ρ,
            VK[c, u, K], {k₀}, t, q, φ, s,
            (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) := by
  have hV := hu.toFieldOn (M := M) c K
  have hfb (Y : Fin M → ℝ) : |Aemp[c', u, γ, K.erase k₀, y, Y]| ≤
      |c'| * ((K.erase k₀).card • D) + |γ y| := by
    refine (abs_sub _ _).trans (add_le_add_left ?_ _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_card_nsmul _ _ _ fun k _ => hu.abs_le _ _)) (abs_nonneg _)
  have hfm : Measurable (uncurry fun (_ : Fin 1 → PerceptronSpin N) (Y : Fin 1 → Fin M → ℝ) =>
      Aemp[c', u, γ, K.erase k₀, y, Y 0]) := by
    refine ((Finset.measurable_sum _ fun k _ => ?_).const_mul c').sub_const _
    exact hu.measurable_uncurry.comp (f := fun p : (Fin 1 → PerceptronSpin N) ×
      (Fin 1 → Fin M → ℝ) => (p.2 0 k, y)) (by fun_prop)
  obtain ⟨Φ', Φ'', C, C', C'', hΦ, hΦf, hΦ'f, hΦ''f⟩ := exists_replicaFieldObservable_mul_sum_pair
    (X := Fin 1 → PerceptronSpin N) hu (0 : Fin 1) K k₀ α c' (γ y) (γ y) y
  have hone (s : ℝ) := integral_integral_nuBg_fin_one ρ (VK[c, u, K]) {k₀} t q φ s
    (P := (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
  have hψ' : ψ = fun s => 𝔼νBg⟨(α * u (cavityFieldVecBg {k₀} t q φ s p.1 p.2 (σ 0) k₀) y - γ y) *
      Aemp[c', u, γ, K.erase k₀, y, cavityFieldVecBg {k₀} t q φ s p.1 p.2 (σ 0)]⟩[p, σ; ρ, Fin 1,
      VK[c, u, K], {k₀}, t, q, φ, s,
      (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] :=
    funext fun s => by
      simp only [empiricalField_erase_cavityFieldVecBg_singleton]
      exact (hψ s).trans (hone s fun p a => (α * u (cavityFieldVecBg {k₀} t q φ s p.1 p.2 a k₀) y -
        γ y) * Aemp[c', u, γ, K.erase k₀, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a]).symm
  have hP : ∀ k ∈ ({k₀} : Finset (Fin M)), ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
      (fun g τ => update g k (update (g k) i τ)) := by simpa using hstd
  have hPi : ∀ k ∈ ({k₀} : Finset (Fin M)), ∀ i,
      Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold := by simpa using hint
  have hd := hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergyBg_field_eq (R := Fin 1)
    (ρ := ρ) hV {k₀} ht hq φ v hP hPi hΦ s
  have hb := abs_deriv_integral_integral_pi_tilted_cavityFieldEnergyBg_field_le (R := Fin 1)
    (ρ := ρ) hV {k₀} ht hq φ v hP hPi hfm (fun _ Y => hfb (Y 0)) hΦ
    (add_nonneg (mul_nonneg (abs_nonneg α) hu.D_nonneg) (abs_nonneg _)) hΦf
    (by simpa using hΦ'f) (by simpa using hΦ''f) Real.HolderConjugate.two_two s
  rw [← hψ'] at hd hb
  refine ⟨hd.differentiableAt.hasDerivAt, hb.trans_eq ?_⟩
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow, Fintype.card_fin, Finset.card_singleton,
    Nat.cast_one, empiricalField_erase_cavityFieldVecBg_singleton]
  rw [hone s fun p a => Aemp[c', u, γ, K.erase k₀, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] ^ 2,
    hone s fun p a => |Aemp[c', u, γ, K.erase k₀, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a]|]

/-- **The second moments at any angle of the removed constraint.** The second moments of the
empirical field `A_*` over `K \ {k₀}` and of the overlap `R₁₂ - q`, taken at the angle `s` of the
removed constraint `k₀`, are at most `exp (4 p)` and `exp (8 p)` times those of the system without
removed constraint, for `p = |c| |K| D`. -/
theorem integral_integral_cavityBg_singleton_moments_le {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotential u w w₁ D) (c c' : ℝ) {K : Finset (Fin M)} {k₀ : Fin M} (hk₀ : k₀ ∈ K)
    {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ] {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (γ : ℝ → ℝ) (y t φ s : ℝ) {B : ℝ}
    (hB : ∀ Y : Fin M → ℝ, |Aemp[c', u, γ, K.erase k₀, y, Y]| ≤ B)
    {P : Measure (SmartPathDisorder N M × (Fin M → ℝ))} [IsProbabilityMeasure P] :
    𝔼Bg⟨Aemp[c', u, γ, K.erase k₀, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] ^ 2⟩[p, a; ρ,
        VK[c, u, K], {k₀}, t, q, φ, s, P] ≤ Real.exp (4 * (|c| * K.card * D)) *
      𝔼Bg⟨Aemp[c', u, γ, K.erase k₀, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] ^ 2⟩[p, a; ρ,
        VK[c, u, K], ∅, t, q, φ, φ, P] ∧
    𝔼νBg⟨Rov[N, (fun r => (σ r).1.1), q] ^ 2⟩[p, σ; ρ, Fin 2, VK[c, u, K], {k₀}, t, q, φ, s, P] ≤
      Real.exp (8 * (|c| * K.card * D)) *
        𝔼νBg⟨Rov[N, (fun r => (σ r).1.1), q] ^ 2⟩[p, σ; ρ, Fin 2, VK[c, u, K], ∅, t, q, φ, φ,
          P] := by
  have hAm := measurable_empiricalField (N := N) hu.measurable_uncurry c' γ y (K.erase k₀) ∅ t q φ φ
  have h1m : Measurable fun z : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (Fin 1 → SmartPathState N M × (Fin M → ℝ)) =>
      Aemp[c', u, γ, K.erase k₀, y, cavityFieldVecBg ∅ t q φ φ z.1.1 z.1.2 (z.2 0)] ^ 2 :=
    (hAm.pow_const 2).comp (f := fun z : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (Fin 1 → SmartPathState N M × (Fin M → ℝ)) => (z.1, z.2 0)) (by fun_prop)
  have h2m : Measurable fun z : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (Fin 2 → SmartPathState N M × (Fin M → ℝ)) =>
      (Rov[N, (fun r => (z.2 r).1.1), q]) ^ 2 :=
    (measurable_of_finite fun τ : Fin 2 → PerceptronSpin N => (Rov[N, τ, q]) ^ 2).comp
      (f := fun z : (SmartPathDisorder N M × (Fin M → ℝ)) ×
        (Fin 2 → SmartPathState N M × (Fin M → ℝ)) => fun r => (z.2 r).1.1) (by fun_prop)
  have hone (J s) := integral_integral_nuBg_fin_one ρ (VK[c, u, K]) J t q φ s (fun p a =>
    Aemp[c', u, γ, K.erase k₀, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] ^ 2) P
  constructor
  · have h := integral_integral_nuBg_singleton_le_exp_mul (R := Fin 1) (ρ := ρ) hu c hk₀ t q φ s
      (P := P) (G := fun p σ => Aemp[c', u, γ, K.erase k₀, y,
        cavityFieldVecBg ∅ t q φ φ p.1 p.2 (σ 0)] ^ 2) h1m (fun _ _ => sq_nonneg _) (C := B ^ 2)
      fun p σ => sq_le_sq.2 ((hB (cavityFieldVecBg ∅ t q φ φ p.1 p.2 (σ 0))).trans (le_abs_self B))
    rw [hone, hone] at h
    refine h.trans_eq (congrArg (Real.exp · * _) ?_)
    rw [Fintype.card_fin]
    ring
  · refine (integral_integral_nuBg_singleton_le_exp_mul (R := Fin 2) (ρ := ρ) hu c hk₀ t q φ s
      (P := P) (G := fun _ σ => Rov[N, (fun r => (σ r).1.1), q] ^ 2) h2m (fun _ _ => sq_nonneg _)
      (C := 2 ^ 2) fun _ σ => sq_le_sq.2 ((abs_perceptron_overlap_sub_le_two hq (σ 0).1.1
        (σ 1).1.1).trans (le_abs_self _))).trans_eq (congrArg (Real.exp · * _) ?_)
    rw [Fintype.card_fin]
    push_cast
    ring

/-- **(5.54)--(5.57), the first interpolation in the proof of Theorem 5.4.3, for the extended
deleted system.** With `J = {k₀}`, a finite nonzero spin law `ρ`, a background angle `φ` and
`Φ(σ, Y) = (α u(Y_{k₀}, y) - γ(y)) A_*(Y)`, `A_*(Y) = c ∑_{k ∈ K \ {k₀}} u(Y_k, y) - γ(y)`, the
function `ψ(s) = ν_{t,s}(Φ)` of the angle `s` of the removed constraint starts at the average of
the interpolating system `ψ(φ)` (the fields `Y_k = cos φ S_k + sin φ θ_k`, `J` irrelevant) and, by
(5.37) with `n = 1`, `p₁ = p₂ = 2` and Lemma 5.3.3 (`δ = 2 α D`), satisfies
`|ψ'(s)| ≤ L α D |sin s cos s| (ν(A_*²)^{1/2} ν(R₁₂ - q)²^{1/2} + c (2 α D))`, all averages in
the interpolating system. Integrating over `[a, π/2]`, with `a ≡ φ (mod 2π)`, bounds
`|ψ(φ) - ψ(π/2)|`, where `ψ(π/2)` is the decoupled endpoint, in which the field of `k₀` is
`θ = √q z_{k₀} + √(1 - q) ξ̂_{k₀}`. The constant `C` is universal: it does not depend on `φ`,
`ρ`, `t`, `q`. Book hypotheses used: the standard Gaussian coordinates of the row `k₀` and
`αD ≤ 1` (`E⟨|A_*|⟩ ≤ 2 α D` replaces the book's first-moment term); the symmetry of `u` is not
needed. The overlap `R₁₂` is that of all `N + 1` spins of two extended replicas. -/
theorem exists_abs_sub_cavity_endpoint_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N M : ℕ} {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}, PairPotential u w w₁ D →
      ∀ {K : Finset (Fin M)} {k₀ : Fin M}, k₀ ∈ K → ∀ {Pold : Measure (Fin M → Fin N → ℝ)}
      [IsProbabilityMeasure Pold],
      (∀ i, IsStdGaussianCoord Pold (fun g => g k₀ i)
        (fun g τ => update g k₀ (update (g k₀) i τ))) →
      (∀ k i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold) → ∀ (v : ℝ≥0)
      {c α : ℝ}, c = 1 / ((N : ℝ) + 1) → α = c * K.card → α * D ≤ 1 →
      ∀ {γ : ℝ → ℝ}, (∀ y, |γ y| ≤ α * D) → ∀ {ρ : Measure (PerceptronSpin N)}
      [IsFiniteMeasure ρ] [NeZero ρ] {t q : ℝ},
      t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → ∀ φ y : ℝ,
      |𝔼Bg⟨(α * u (cavityFieldVecBg ∅ t q φ φ p.1 p.2 a k₀) y - γ y) *
          Aemp[c, u, γ, K.erase k₀, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a]⟩[p, a; ρ,
          VK[c, u, K], ∅, t, q, φ, φ,
          (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] -
        𝔼Bg⟨(α * u (√q * p.2 k₀ + √(1 - q) * a.2 k₀) y - γ y) *
          Aemp[c, u, γ, K.erase k₀, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a]⟩[p, a; ρ,
          VK[c, u, K], {k₀}, t, q, φ, Real.pi / 2,
          (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]|
        ≤ C * (α * D) *
          (√(𝔼Bg⟨Aemp[c, u, γ, K.erase k₀, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] ^ 2⟩[p, a; ρ,
              VK[c, u, K], ∅, t, q, φ, φ,
              (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) *
            √(𝔼νBg⟨Rov[N, (fun r => (σ r).1.1), q] ^ 2⟩[p, σ; ρ, Fin 2, VK[c, u, K], ∅, t, q, φ, φ,
              (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) +
            c * (2 * (α * D))) := by
  refine ⟨48 * Real.pi * Real.exp 6, by positivity, ?_⟩
  intro N M u w w₁ D hu K k₀ hk₀ Pold _ hstd hint v c α hc hα hαD γ hγb ρ _ _ t q ht hq φ y
  have hc0 : 0 < c := by rw [hc]; positivity
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hp0 : 0 ≤ α * D := mul_nonneg hα0 hu.D_nonneg
  have hKe : c * (K.erase k₀).card ≤ α :=
    hα ▸ mul_le_mul_of_nonneg_left (Nat.cast_le.2 Finset.card_erase_le) hc0.le
  have hαc : |c| * K.card * D = α * D := by rw [abs_of_pos hc0, hα]
  have hfb := abs_empiricalField_le (ι := Fin M) hu.abs_le hc0.le hKe hγb (y := y)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ∀ s, ψ s =
      𝔼Bg⟨(α * u (cavityFieldVecBg {k₀} t q φ s p.1 p.2 a k₀) y - γ y) *
        Aemp[c, u, γ, K.erase k₀, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a]⟩[p, a; ρ,
        VK[c, u, K], {k₀}, t, q, φ, s, (smartPathDisorder Pold v).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)] := ⟨_, fun _ => rfl⟩
  have hd := hasDerivAt_and_abs_deriv_cavityBg_singleton_le hu K k₀ hstd (hint k₀) v α c c γ ht hq
    φ y hψ
  rw [← hc, hαc, abs_of_nonneg hα0] at hd
  have hm (s : ℝ) := integral_integral_cavityBg_singleton_moments_le (ρ := ρ) hu c c hk₀ hq γ y t φ
    s hfb (P := (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
  rw [hαc] at hm
  have c3 (s : ℝ) := (le_abs_self _).trans (abs_integral_le_of_forall_abs_le
    ((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) fun p =>
      abs_integral_tilted_le_of_forall_abs_le (ν := (smartBase[ρ, M]).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1))
        (e := cavityFieldEnergyBg (VK[c, u, K]) {k₀} t q φ s p.1 p.2)
        (mul_nonneg zero_le_two hp0) fun a =>
          (abs_abs _).trans_le (hfb (cavityFieldVecBg ∅ t q φ φ p.1 p.2 a)))
  obtain ⟨s₀, hs₀, hs₀', hcos, hsin⟩ := Real.exists_angle_le_pi_div_two_of_cos_sin_eq φ
  have hmain := Real.norm_sub_le_of_norm_deriv_le_bracket hs₀ hs₀' (fun s => (hd s).1)
    (fun s _ => (hd s).2) (add_nonneg hp0 (abs_nonneg _)) (by linarith only [hγb y])
    (by nlinarith only [hαD, hp0]) (fun s _ => (hm s).1)
    (fun s _ => (hm s).2) (fun s _ => c3 s) hαD hc0.le
    (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
  rw [hψ, hψ, Real.norm_eq_abs, abs_sub_comm] at hmain
  simp only [cavityFieldVecBg_of_cos_sin_eq hcos hsin, cavityFieldEnergyBg_of_cos_sin_eq hcos hsin,
    cavityFieldVecBg_self {k₀} ∅ t q φ, cavityFieldEnergyBg_self (VK[c, u, K]) {k₀} ∅ t q φ,
    cavityFieldVecBg_pi_div_two (Finset.mem_singleton_self k₀)] at hmain
  exact hmain

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqrtCauchySchwarz
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpCavityMarginal
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpExtendedEndpoint
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.PairTripleKernelBound
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingSystem
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityModel
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointDerivative

/-!
# The triple-kernel bound (5.77) for the interpolating system

Talagrand, *Spin Glasses* Vol. I, Section 5.5, (5.77) and Step 4 of the proof of Theorem 5.5.8;
used for Exercise 5.5.9. The extended-system bound `exists_abs_sub_pairTripleKernelBg_le` holds
at the smart-path time `t = 1` for the external spin law `extSpin[N, b(z')]`; the field transport
`integrable_and_integral_cavityBg_one_eq_interp` identifies its four averages with averages of
the interpolating Gibbs law `ν_s` of `interpEnergy` after integrating over `z'`, and the
Cauchy-Schwarz averaging `abs_integral_le_of_ae_abs_le_sqrt_mul_sqrt` carries the bound through
the `z'` average. The result is (5.77) for `ν_s` with the same constants: for distinct
constraints `k₀, k₁, k₂`, distinct replicas `a, b` and every observable `F` of the spins,
`|α³ ν_s(F ε_a ε_b w(S^a_{k₀}, S^a_{k₁}) w(S^b_{k₀}, S^b_{k₂})) - α r* ν_s(ε_a ε_b F)|` is at most
`Lⁿ α² D ν_s(F²)^{1/2} ν_s((R₁₂ - q)²)^{1/2} + Kc/√(N+1) ν_s(F²)^{1/2}`, `α = (M-3)/(N+1)`.

## Main declarations

* `SpinGlasses.exists_abs_sub_interpPairTripleKernel_le`: (5.77) for the interpolating system.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped NNReal SpinGlasses.FieldEnergyNotation SpinGlasses.InterpTimeNotation

namespace SpinGlasses

namespace FreeEnergyNotation

/-- `𝔼ᵢ[R]⟨F⟩[N, M, ω, τ; V, q, r, s]` is the book's `ν_s(F)` for `R` replicas `τ` of the
interpolating system (5.87), averaged over `ω`; `𝔼ᵢ⟨F⟩[…]` is the case `R = Fin 2`. -/
scoped macro "𝔼ᵢ[" R:term "]⟨" F:term "⟩[" N:term ", " M:term ", " ω:ident ", " τ:ident "; "
    V:term ", " q:term ", " r:term ", " s:term "]" : term =>
  `(∫ $ω:ident, ∫ $τ:ident : $R → InterpState $N $M, $F
    ∂(Measure.pi fun _ : $R => (interpBase $N $M).tilted
      (interpEnergy $N $M $V $q $r $s $ω)) ∂interpDisorderLaw $N $M)

end FreeEnergyNotation

open scoped FreeEnergyNotation

/-- The observable of (5.77), a function of the spins and the fields of the replicas, is measurable
and bounded. -/
private theorem measurable_and_exists_abs_pairTriple_le {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotential u w w₁ D) {ι : Type*} [Finite ι] {N M : ℕ}
    (F : (ι → Fin (N + 1) → ℤˣ) → ℝ) (k₀ k₁ k₂ : Fin M) (a b : ι) :
    (Measurable fun x : ι → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ) => F (fun l => (x l).1) *
      ((((x a).1 (Fin.last N) : ℤ) : ℝ) * (((x b).1 (Fin.last N) : ℤ) : ℝ) *
        (w ((x a).2 k₀) ((x a).2 k₁) * w ((x b).2 k₀) ((x b).2 k₂)))) ∧
    ∃ C : ℝ, ∀ x : ι → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ), |F (fun l => (x l).1) *
      ((((x a).1 (Fin.last N) : ℤ) : ℝ) * (((x b).1 (Fin.last N) : ℤ) : ℝ) *
        (w ((x a).2 k₀) ((x a).2 k₁) * w ((x b).2 k₀) ((x b).2 k₂)))| ≤ C := by
  have := Fintype.ofFinite ι
  obtain ⟨C, hC⟩ := Finite.exists_le fun x ↦ |F x|
  have hs (c : ι) : Measurable fun x : ι → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ) =>
      (((x c).1 (Fin.last N) : ℤ) : ℝ) :=
    (measurable_of_finite fun σ : Fin (N + 1) → ℤˣ => ((σ (Fin.last N) : ℤ) : ℝ)).comp
      (measurable_fst.comp (measurable_pi_apply c))
  have hw (c : ι) (k l : Fin M) : Measurable fun x : ι → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ) =>
      w ((x c).2 k) ((x c).2 l) :=
    hu.measurable_partial.comp (f := fun x : ι → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ) =>
      ((x c).2 k, (x c).2 l)) (by fun_prop)
  refine ⟨((measurable_of_finite F).comp (measurable_pi_iff.2 fun l =>
    measurable_fst.comp (measurable_pi_apply l))).mul
      (((hs a).mul (hs b)).mul ((hw a k₀ k₁).mul (hw b k₀ k₂))), C * (D * D), fun x => ?_⟩
  simp only [abs_mul, abs_unit_intCast, one_mul]
  exact mul_le_mul (hC _) (mul_le_mul (hu.abs_partial_le _ _) (hu.abs_partial_le _ _)
    (abs_nonneg _) hu.D_nonneg) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    ((abs_nonneg _).trans (hC fun l => (x l).1))

/-- **(5.77) for the interpolating system.** Let `u` be a symmetric two-body potential with the
bounds `D ≥ 1` of `PairPotentialTwo`, `c₀ (M/(N+1)) D ≤ 1`, `q, s ∈ [0, 1]`, `α = (M-3)/(N+1)`,
`γ` a fixed point of the operator `T_{α,q}` of (5.67) and `r*` its number. For distinct
constraints `k₀, k₁, k₂`, distinct replicas `a, b` of `ι` (`|ι| = n`) and every observable `F` of
the spins, under the interpolating Gibbs average `ν_s` (any `r`):
`|α³ ν_s(F ε_a ε_b w(S^a_{k₀}, S^a_{k₁}) w(S^b_{k₀}, S^b_{k₂})) - α r* ν_s(ε_a ε_b F)| ≤
Lⁿ α² D ν_s(F²)^{1/2} ν_s((R₁₂ - q)²)^{1/2} + Kc/√(N+1) ν_s(F²)^{1/2}`, where `ε` is the
last spin, `S^a` the interpolated fields of replica `a` and `R₁₂` the overlap of `N + 1` spins.
The constants are those of `exists_abs_sub_pairTripleKernelBg_le`.

Hypotheses, against the book: those of (5.77) (`D ≥ 1`, `αD` small, the fixed point); `s ∈ [0, 1]`
names the interpolation parameter of (5.86); nothing is assumed about `r`.

Proof: (5.77) at `t = 1` with the spin law `extSpin[N, b(z')]` and the angle `φ = arccos √s`
for every `z'`; the four averages are integrable in `z'` with the `z'`-averages the four `ν_s`
averages (`integrable_and_integral_cavityBg_one_eq_interp` for the field term,
`integrable_and_integral_bgEff_one_eq_interp` for the spin terms, after `Fin.snoc_last` and the
split `∑_{i ≤ N} = ∑_{i < N} + (i = N)` of the overlap); then
`abs_integral_le_of_ae_abs_le_sqrt_mul_sqrt`. -/
theorem exists_abs_sub_interpPairTripleKernel_le :
    ∃ c₀ L : ℝ, 0 < c₀ ∧ 0 ≤ L ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) → ∀ n : ℕ,
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {ι : Type*} [Fintype ι], Fintype.card ι = n →
      ∀ {N M : ℕ} {k₀ k₁ k₂ : Fin M} {a b : ι}, k₀ ≠ k₁ → k₀ ≠ k₂ → k₁ ≠ k₂ → a ≠ b →
      ∀ {α : ℝ}, α = ((M : ℝ) - 3) / ((N : ℝ) + 1) → c₀ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 →
      1 ≤ D → ∀ {q r s : ℝ}, q ∈ Set.Icc (0 : ℝ) 1 → s ∈ Set.Icc (0 : ℝ) 1 →
      ∀ {γ : ℝ → ℝ},
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
      ∀ F : (ι → Fin (N + 1) → ℤˣ) → ℝ,
      |α ^ 3 * 𝔼ᵢ[ι]⟨F (fun l => (τ l).1) *
          ((((τ a).1 (Fin.last N) : ℤ) : ℝ) * (((τ b).1 (Fin.last N) : ℤ) : ℝ) *
            (w (interpField N M q s ω (τ a) k₀) (interpField N M q s ω (τ a) k₁) *
              w (interpField N M q s ω (τ b) k₀) (interpField N M q s ω (τ b) k₂)))⟩[N, M, ω, τ;
            pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, r, s] -
        α * rStar[q, γ] * 𝔼ᵢ[ι]⟨((((τ a).1 (Fin.last N) : ℤ) : ℝ) *
            (((τ b).1 (Fin.last N) : ℤ) : ℝ)) * F (fun l => (τ l).1)⟩[N, M, ω, τ;
            pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, r, s]| ≤
        L ^ n * α ^ 2 * D *
          √(𝔼ᵢ[ι]⟨F (fun l => (τ l).1) ^ 2⟩[N, M, ω, τ;
            pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, r, s]) *
          √(𝔼ᵢ[Fin 2]⟨((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) -
            q) ^ 2⟩[N, M, ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, r, s]) +
        Kc / √((N : ℝ) + 1) *
          √(𝔼ᵢ[ι]⟨F (fun l => (τ l).1) ^ 2⟩[N, M, ω, τ;
            pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, r, s]) := by
  obtain ⟨c0, L0, hc0, hL0, H⟩ := exists_abs_sub_pairTripleKernelBg_le
  refine ⟨c0, L0, hc0, hL0, fun {u w w₁ w₂ w₁₁ w₁₂ w₂₂ D} hu hsymm n => ?_⟩
  obtain ⟨Kc, hKc, Hn⟩ := H hu hsymm n
  refine ⟨Kc, hKc, ?_⟩
  intro ι _ hι N M k₀ k₁ k₂ a b h01 h02 h12 hab α hα hc hD1 q r s hq hs γ hγ F
  have hP := hu.toPairPotential
  have hV := hP.toField (M := M) (1 / ((N : ℝ) + 1))
  have hD := hP.D_nonneg
  obtain ⟨φ, -, hcφ, hsφ⟩ := exists_cos_sin_eq_sqrt hs.1 hs.2
  -- the density `α` of the constraints that stay
  have hJ := Finset.card_add_card_compl ({k₀, k₁, k₂} : Finset (Fin M))
  rw [Finset.card_eq_three.2 ⟨k₀, k₁, k₂, h01, h02, h12, rfl⟩, Fintype.card_fin] at hJ
  have hJK : α = ((({k₀, k₁, k₂} : Finset (Fin M))ᶜ).card : ℝ) / ((N : ℝ) + 1) :=
    hα.trans (congrArg (· / _) (sub_eq_of_eq_add' (by exact_mod_cast hJ.symm)))
  -- the pointwise bound (5.77) at `t = 1` for every `z'`
  have hpt (z' : Fin (N + 1) → ℝ) := Hn hι (k₀ := k₀) (k₁ := k₁) (k₂ := k₂) (a := a) (b := b)
    rfl rfl h01 h02 h12 hab 1 hJK hc hD1
    (ρ := extSpin[N, fun i => Real.sqrt (1 - s) * z' i * Real.sqrt r]) (t := 1) (φ := φ)
    ⟨zero_le_one, le_rfl⟩ hq hγ
    (fun σ => F (fun l => Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (σ l).1 (σ l).2))
  -- the four `z'`-averages
  obtain ⟨hGm, CG, hGC⟩ := measurable_and_exists_abs_pairTriple_le hP F k₀ k₁ k₂ a b
  have hX := integrable_and_integral_cavityBg_one_eq_interp (R := ι) hV.measurable
    {k₀, k₁, k₂} q r s φ hcφ hsφ 1 hGm hGC
  have hY := integrable_and_integral_bgEff_one_eq_interp (N := N) (R := ι) hV.measurable
    hV.le q r s φ hcφ hsφ 1 (fun τ' => ((((τ' a) (Fin.last N) : ℤ) : ℝ) *
      (((τ' b) (Fin.last N) : ℤ) : ℝ)) * F τ')
  have hA := integrable_and_integral_bgEff_one_eq_interp (N := N) (R := ι) hV.measurable
    hV.le q r s φ hcφ hsφ 1 (fun τ' => F τ' ^ 2)
  have hB := integrable_and_integral_bgEff_one_eq_interp (N := N) (R := Fin 2) hV.measurable
    hV.le q r s φ hcφ hsφ 1 (fun τ' : Fin 2 → Fin (N + 1) → ℤˣ =>
      ((∑ i, (((τ' 0) i : ℤ) : ℝ) * (((τ' 1) i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) ^ 2)
  beta_reduce at hpt hX hY hA hB
  simp only [Fin.snoc_last] at hX hY
  have hRov (x y : PerceptronSpin N) :
      ∑ i, (((Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) x.1 x.2 i : ℤˣ) : ℤ) : ℝ) *
        (((Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) y.1 y.2 i : ℤˣ) : ℤ) : ℝ) =
      (∑ i, ((x.1 i : ℤ) : ℝ) * ((y.1 i : ℤ) : ℝ)) + ((x.2 : ℤ) : ℝ) * ((y.2 : ℤ) : ℝ) := by
    simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  simp only [hRov] at hB
  have key := abs_integral_le_of_ae_abs_le_sqrt_mul_sqrt
    (μ := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
    (A := L0 ^ n * α ^ 2 * D) (B := Kc / √((N : ℝ) + 1)) (by positivity) (by positivity)
    hA.1 hB.1
    (ae_of_all _ fun z' => integral_nonneg fun p => integral_nonneg fun σ => sq_nonneg _)
    (ae_of_all _ fun z' => integral_nonneg fun p => integral_nonneg fun σ => sq_nonneg _)
    (ae_of_all _ hpt)
  beta_reduce at key
  rwa [integral_sub (hX.1.const_mul (α ^ 3)) (hY.1.const_mul (α * rStar[q, γ])),
    integral_const_mul, integral_const_mul, hX.2, hY.2, hA.2, hB.2] at key

end SpinGlasses

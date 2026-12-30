/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityFieldIBP
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityIBP
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaFieldBound
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import Statlib.ForMathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityGaussianCoordinates

/-!
# Lemma 5.3.2: the bounds (5.35) and (5.37)

Talagrand, Section 5.3, Eq. (5.35). The derivative identity
`hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergy_eq` writes `d/ds 𝔼 ν_{t,s}(f)` as
`2 sin s cos s` times one pair term with kernel `(q − R^t) ∑_{k∈J} ∂_kV ⊗ ∂_kV`. Since
`|q − R^t| ≤ |R₁₂ − q| + 1/(N + 1)` (`abs_sub_cavityCoef_dotProduct_le`), the generic Hölder pair
bound `MeasureTheory.abs_integral_replicaPairAverage_tilted_mul_le` gives (5.35) for any conjugate
exponents; the book's Cauchy–Schwarz is the case `p₁ = p₂ = 2`.

For an observable `Φ` that also depends on the cavity fields, the field integration by parts
`hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergyBg_field_eq` writes the derivative as a
sum over `k ∈ J` of cross-replica terms `fieldCrossTerm` with kernel `sin ψ cos ψ (q − R^t)`; the
fields off `J` have a background angle `φ` and the spins any finite nonzero law `ρ`. When `Φ`
and its field partials are dominated by `A |f|`, the Hölder bound
`MeasureTheory.abs_integral_fieldCrossTerm_tilted_le` gives (5.37).

## Main statements

* `SpinGlasses.abs_deriv_integral_integral_pi_tilted_cavityFieldEnergyBg_field_le`: (5.37) in the
  angle `ψ`, for field-dependent observables, with a background angle `φ` off the removed
  constraints and any finite nonzero spin law `ρ`; the constant is uniform in `φ` and `ρ`.
  `…cavityFieldEnergy_field_le` is the case `φ = 0`, `ρ = count`.
* `SpinGlasses.abs_deriv_integral_integral_pi_tilted_cavityFieldEnergy_le`: (5.35) in the angle
  `s`, for observables of the spins only (the cavity of Section 5.3).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal

namespace SpinGlasses

variable {N M : ℕ}

/-- **Lemma 5.3.2, Eq. (5.35).** Under the hypotheses of
`hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergy_eq`, for conjugate exponents `p₁`, `p₂`
the derivative of `s ↦ 𝔼 ν_{t,s}(f)` is at most
`4 |sin s cos s| n² |J| D² (ν_s(|f|^{p₁})^{1/p₁} ν_s(|R₁₂ - q|^{p₂})^{1/p₂} + ν_s(|f|) / (N + 1))`,
where `n` is the number of replicas and `R₁₂` the overlap of all `N + 1` spins of two replicas. -/
theorem abs_deriv_integral_integral_pi_tilted_cavityFieldEnergy_le {R : Type*} [Fintype R]
    [LinearOrder R] {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ}
    {B D D₂ : ℝ} (hV : SmartPathFieldPotential V V' V'' B D D₂) (J : Finset (Fin M)) {t q : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (v : ℝ≥0)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold]
    (hPold : ∀ k ∈ J, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
      (fun g τ => update g k (update (g k) i τ)))
    (hPoldi : ∀ k i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold)
    (f : (R → PerceptronSpin N) → ℝ) {p₁ p₂ : ℝ} (hp : p₁.HolderConjugate p₂) (s : ℝ) :
    |deriv (fun s => ∫ p, ∫ σ, f (fun r => (σ r).1.1) ∂(Measure.pi fun _ : R =>
        ((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s p.1 p.2))
        ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))) s| ≤
      4 * |Real.sin s * Real.cos s| * (Fintype.card R : ℝ) ^ 2 * (#J * D ^ 2) *
        ((∫ p, ∫ σ, |f (fun r => (σ r).1.1)| ^ p₁ ∂(Measure.pi fun _ : R =>
            ((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
              (cavityFieldEnergy V J t q s p.1 p.2))
            ∂((smartPathDisorder Pold v).prod
              (Measure.pi fun _ : Fin M => gaussianReal 0 1))) ^ (1 / p₁) *
          (∫ p, ∫ τ : Fin 2 → SmartPathState N M × (Fin M → ℝ),
            |((∑ i, (((τ 0).1.1.1 i : ℤ) : ℝ) * (((τ 1).1.1.1 i : ℤ) : ℝ)) +
              (((τ 0).1.1.2 : ℤ) : ℝ) * (((τ 1).1.1.2 : ℤ) : ℝ)) / (N + 1) - q| ^ p₂
            ∂(Measure.pi fun _ : Fin 2 =>
              ((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
                (cavityFieldEnergy V J t q s p.1 p.2))
            ∂((smartPathDisorder Pold v).prod
              (Measure.pi fun _ : Fin M => gaussianReal 0 1))) ^ (1 / p₂) +
          1 / (N + 1) * ∫ p, ∫ σ, |f (fun r => (σ r).1.1)| ∂(Measure.pi fun _ : R =>
            ((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
              (cavityFieldEnergy V J t q s p.1 p.2))
            ∂((smartPathDisorder Pold v).prod
              (Measure.pi fun _ : Fin M => gaussianReal 0 1))) := by
  have hf : Measurable f := measurable_of_finite f
  obtain ⟨C, hfb⟩ := Finite.exists_le fun x ↦ |f x|
  have hFm : Measurable fun σ : R → SmartPathState N M × (Fin M → ℝ) => f fun r => (σ r).1.1 :=
    hf.comp (measurable_pi_iff.2 fun r =>
      (measurable_fst.comp measurable_fst).comp (measurable_pi_apply r))
  have hC : Measurable (uncurry fun x y : SmartPathState N M × (Fin M → ℝ) =>
      q - cavityCoef N t x.1.1 ⬝ᵥ cavityCoef N t y.1.1) :=
    measurable_const.sub (measurable_cavityCoef_dotProduct t)
  have hW : Measurable fun p : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      ((SmartPathState N M × (Fin M → ℝ)) × (SmartPathState N M × (Fin M → ℝ))) =>
      ∑ k ∈ J, V' k (cavityFieldVec J t q s p.1.1 p.1.2 p.2.1) *
        V' k (cavityFieldVec J t q s p.1.1 p.1.2 p.2.2) :=
    Finset.measurable_sum _ fun k _ =>
      ((hV.measurable_partial k).comp (measurable_cavityFieldVec_comp J t q s
        (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
        (measurable_fst.comp measurable_snd))).mul
      ((hV.measurable_partial k).comp (measurable_cavityFieldVec_comp J t q s
        (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
        (measurable_snd.comp measurable_snd)))
  have hWb (p : SmartPathDisorder N M × (Fin M → ℝ)) (x y : SmartPathState N M × (Fin M → ℝ)) :
      |∑ k ∈ J, V' k (cavityFieldVec J t q s p.1 p.2 x) *
        V' k (cavityFieldVec J t q s p.1 p.2 y)| ≤ #J * D ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [abs_mul, sq]
    exact mul_le_mul (hV.abs_partial_le _ _) (hV.abs_partial_le _ _) (abs_nonneg _)
      ((abs_nonneg _).trans (hV.abs_partial_le k (cavityFieldVec J t q s p.1 p.2 x)))
  let b : PerceptronSpin N × PerceptronSpin N → ℝ := fun z =>
    |((∑ i, ((z.1.1 i : ℤ) : ℝ) * ((z.2.1 i : ℤ) : ℝ)) +
      ((z.1.2 : ℤ) : ℝ) * ((z.2.2 : ℤ) : ℝ)) / (N + 1) - q|
  have hd : Measurable (uncurry fun x y : SmartPathState N M × (Fin M → ℝ) => b (x.1.1, y.1.1)) :=
    (measurable_of_finite b).comp (f := fun z : (SmartPathState N M × (Fin M → ℝ)) ×
      (SmartPathState N M × (Fin M → ℝ)) => (z.1.1.1, z.2.1.1)) (by fun_prop)
  have h := abs_integral_replicaPairAverage_tilted_mul_le
    (μ := (smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (P := (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (E := fun g => cavityFieldEnergy V J t q s g.1 g.2)
    (measurable_cavityFieldEnergy (N := N) hV.measurable J t q s) hFm
    (fun σ => hfb _) hC hW hWb hd (fun _ _ => abs_nonneg _)
    (fun x y => abs_perceptron_overlap_sub_le_two hq x.1.1 y.1.1)
    (by positivity : (0 : ℝ) ≤ 1 / (N + 1))
    (fun x y => abs_sub_cavityCoef_dotProduct_le ht q x.1.1 y.1.1) (by positivity) hp
  rw [(hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergy_eq hV J ht hq v hPold hPoldi f
    s).deriv, abs_mul]
  have hsc : |2 * Real.sin s * Real.cos s| = 2 * |Real.sin s * Real.cos s| := by
    rw [mul_assoc, abs_mul, abs_two]
  rw [hsc]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  ring

/-- **Lemma 5.3.2, Eq. (5.37), for field-dependent observables, with a background angle and a
spin law.** Let `ρ` be a finite nonzero spin law and `Φ` an observable of the spins and the cavity
fields of the replicas (the fields off `J` have the background angle `φ`) whose value, field
partials and second field partials are dominated by `A |f|`, the partials only in the removed
coordinates `k ∈ J`. Here `f` is a bounded observable of the spins and the fields. The book's case
is `Φ = f · w(S¹₀, S¹₁) w(S²₀, S²₂)` with `f` a function of the spins and `w` with bounded
derivatives; Theorem 5.4.3 uses `Φ = (α u(S_v, x) − γ(x)) A_*(x)` with `f = A_*` a function of the
other fields. Under the hypotheses of
`hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergyBg_field_eq`, for conjugate exponents
`p₁`, `p₂`, the derivative of `ψ ↦ 𝔼 ν_{t,ψ}(Φ)` is at most
`2n(2n+1) |J| A (1 + D)² |sin ψ cos ψ|
  (ν_ψ(|f|^{p₁})^{1/p₁} ν_ψ(|R₁₂ - q|^{p₂})^{1/p₂} + ν_ψ(|f|) / (N + 1))`,
where `n` is the number of replicas and `R₁₂` the overlap of all `N + 1` spins of two replicas.
The constant depends on `D` only: it is uniform in `φ` and `ρ`. -/
theorem abs_deriv_integral_integral_pi_tilted_cavityFieldEnergyBg_field_le {R : Type*}
    [Fintype R] {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ]
    {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {B D D₂ : ℝ}
    (hV : SmartPathFieldPotential V V' V'' B D D₂) (J : Finset (Fin M)) {t q : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (φ : ℝ) (v : ℝ≥0)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold]
    (hPold : ∀ k ∈ J, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
      (fun g τ => update g k (update (g k) i τ)))
    (hPoldi : ∀ k ∈ J, ∀ i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold)
    {f : (R → PerceptronSpin N) → (R → Fin M → ℝ) → ℝ} (hf : Measurable (uncurry f)) {C₀ : ℝ}
    (hfb : ∀ x Y, |f x Y| ≤ C₀) {Φ : (R → PerceptronSpin N) → (R → Fin M → ℝ) → ℝ}
    {Φ' : Fin M → R → (R → PerceptronSpin N) → (R → Fin M → ℝ) → ℝ}
    {Φ'' : Fin M → R → R → (R → PerceptronSpin N) → (R → Fin M → ℝ) → ℝ} {C C' C'' : ℝ}
    (hΦ : ReplicaFieldObservable Φ Φ' Φ'' C C' C'') {A : ℝ} (hA : 0 ≤ A)
    (hΦf : ∀ x Y, |Φ x Y| ≤ A * |f x Y|) (hΦ'f : ∀ k ∈ J, ∀ r x Y, |Φ' k r x Y| ≤ A * |f x Y|)
    (hΦ''f : ∀ k ∈ J, ∀ r r' x Y, |Φ'' k r r' x Y| ≤ A * |f x Y|) {p₁ p₂ : ℝ}
    (hp : p₁.HolderConjugate p₂) (ψ : ℝ) :
    |deriv (fun ψ => ∫ p, ∫ σ, Φ (fun r => (σ r).1.1)
        (fun r => cavityFieldVecBg J t q φ ψ p.1 p.2 (σ r)) ∂(Measure.pi fun _ : R =>
          ((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
            (cavityFieldEnergyBg V J t q φ ψ p.1 p.2))
        ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))) ψ| ≤
      2 * (Fintype.card R : ℝ) * (2 * (Fintype.card R : ℝ) + 1) *
        (#J * (A * (1 + D) ^ 2 * |Real.sin ψ * Real.cos ψ|)) *
        ((∫ p, ∫ σ, |f (fun r => (σ r).1.1)
              (fun r => cavityFieldVecBg J t q φ ψ p.1 p.2 (σ r))| ^ p₁
            ∂(Measure.pi fun _ : R =>
            ((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
              (cavityFieldEnergyBg V J t q φ ψ p.1 p.2))
            ∂((smartPathDisorder Pold v).prod
              (Measure.pi fun _ : Fin M => gaussianReal 0 1))) ^ (1 / p₁) *
          (∫ p, ∫ τ : Fin 2 → SmartPathState N M × (Fin M → ℝ),
            |((∑ i, (((τ 0).1.1.1 i : ℤ) : ℝ) * (((τ 1).1.1.1 i : ℤ) : ℝ)) +
              (((τ 0).1.1.2 : ℤ) : ℝ) * (((τ 1).1.1.2 : ℤ) : ℝ)) / (N + 1) - q| ^ p₂
            ∂(Measure.pi fun _ : Fin 2 =>
              ((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
                (cavityFieldEnergyBg V J t q φ ψ p.1 p.2))
            ∂((smartPathDisorder Pold v).prod
              (Measure.pi fun _ : Fin M => gaussianReal 0 1))) ^ (1 / p₂) +
          1 / (N + 1) * ∫ p, ∫ σ, |f (fun r => (σ r).1.1)
            (fun r => cavityFieldVecBg J t q φ ψ p.1 p.2 (σ r))| ∂(Measure.pi fun _ : R =>
            ((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
              (cavityFieldEnergyBg V J t q φ ψ p.1 p.2))
            ∂((smartPathDisorder Pold v).prod
              (Measure.pi fun _ : Fin M => gaussianReal 0 1))) := by
  classical
  have : NeZero ((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) :=
    Measure.prod.instNeZero
  have hFm : Measurable fun z : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (R → SmartPathState N M × (Fin M → ℝ)) =>
      f (fun r => (z.2 r).1.1) (fun r => cavityFieldVecBg J t q φ ψ z.1.1 z.1.2 (z.2 r)) :=
    hf.comp (f := fun z : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (R → SmartPathState N M × (Fin M → ℝ)) =>
      ((fun r => (z.2 r).1.1), fun r => cavityFieldVecBg J t q φ ψ z.1.1 z.1.2 (z.2 r)))
      ((measurable_pi_iff.2 fun r => (measurable_fst.comp measurable_fst).comp
        ((measurable_pi_apply r).comp measurable_snd)).prodMk
      (measurable_pi_iff.2 fun r => measurable_cavityFieldVecBg_comp J t q φ ψ
        (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
        ((measurable_pi_apply r).comp measurable_snd)))
  let b : PerceptronSpin N × PerceptronSpin N → ℝ := fun z =>
    |((∑ i, ((z.1.1 i : ℤ) : ℝ) * ((z.2.1 i : ℤ) : ℝ)) +
      ((z.1.2 : ℤ) : ℝ) * ((z.2.2 : ℤ) : ℝ)) / (N + 1) - q|
  have hd : Measurable (uncurry fun x y : SmartPathState N M × (Fin M → ℝ) => b (x.1.1, y.1.1)) :=
    (measurable_of_finite b).comp (f := fun z : (SmartPathState N M × (Fin M → ℝ)) ×
      (SmartPathState N M × (Fin M → ℝ)) => (z.1.1.1, z.2.1.1)) (by fun_prop)
  have h (k : Fin M) (hk : k ∈ J) := abs_integral_fieldCrossTerm_tilted_le
    (μ := (smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (P := (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (E := fun p x => cavityFieldEnergyBg V J t q φ ψ p.1 p.2 x)
    (measurable_cavityFieldEnergyBg (N := N) hV.measurable J t q φ ψ) hFm
    (fun _ _ => hfb _ _)
    (F := fun p σ => Φ (fun r => (σ r).1.1) (fun r => cavityFieldVecBg J t q φ ψ p.1 p.2 (σ r)))
    (F' := fun p r σ => Φ' k r (fun r => (σ r).1.1)
      (fun r => cavityFieldVecBg J t q φ ψ p.1 p.2 (σ r)))
    (F'' := fun p r r' σ => Φ'' k r r' (fun r => (σ r).1.1)
      (fun r => cavityFieldVecBg J t q φ ψ p.1 p.2 (σ r)))
    (v₁ := fun p x => V' k (cavityFieldVecBg J t q φ ψ p.1 p.2 x))
    (U := fun _ x y => Real.sin ψ * Real.cos ψ *
      (q - cavityCoef N t x.1.1 ⬝ᵥ cavityCoef N t y.1.1)) hA
    (fun _ _ => hΦf _ _) (fun _ r _ => hΦ'f k hk r _ _) (fun _ r r' _ => hΦ''f k hk r r' _ _)
    (fun _ _ => hV.abs_partial_le k _) hd (fun _ _ => abs_nonneg _)
    (fun x y => abs_perceptron_overlap_sub_le_two hq x.1.1 y.1.1)
    (by positivity : (0 : ℝ) ≤ 1 / (N + 1)) (abs_nonneg (Real.sin ψ * Real.cos ψ))
    (fun _ x y => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_sub_cavityCoef_dotProduct_le ht q x.1.1 y.1.1)
        (abs_nonneg _)) hp
  rw [(hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergyBg_field_eq (ρ := ρ) hV J ht hq φ v
    hPold hPoldi hΦ ψ).deriv]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_card_nsmul _ _ _ fun k hk => h k hk)).trans_eq ?_
  rw [nsmul_eq_mul]
  ring

/-- **Lemma 5.3.2, Eq. (5.37), for field-dependent observables.** The case `φ = 0`, `ρ = count` of
`abs_deriv_integral_integral_pi_tilted_cavityFieldEnergyBg_field_le`: an observable `Φ` of the
spins and the cavity fields of the replicas whose value, field partials and second field partials
are dominated by `A |f|`; for conjugate exponents `p₁`, `p₂` the derivative of
`s ↦ 𝔼 ν_{t,s}(Φ)` is at most
`2n(2n+1) |J| A (1 + D)² |sin s cos s|
  (ν_s(|f|^{p₁})^{1/p₁} ν_s(|R₁₂ - q|^{p₂})^{1/p₂} + ν_s(|f|) / (N + 1))`. -/
theorem abs_deriv_integral_integral_pi_tilted_cavityFieldEnergy_field_le {R : Type*}
    [Fintype R] {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ}
    {B D D₂ : ℝ} (hV : SmartPathFieldPotential V V' V'' B D D₂) (J : Finset (Fin M)) {t q : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (v : ℝ≥0)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold]
    (hPold : ∀ k ∈ J, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
      (fun g τ => update g k (update (g k) i τ)))
    (hPoldi : ∀ k i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold)
    {f : (R → PerceptronSpin N) → (R → Fin M → ℝ) → ℝ} (hf : Measurable (uncurry f)) {C₀ : ℝ}
    (hfb : ∀ x Y, |f x Y| ≤ C₀) {Φ : (R → PerceptronSpin N) → (R → Fin M → ℝ) → ℝ}
    {Φ' : Fin M → R → (R → PerceptronSpin N) → (R → Fin M → ℝ) → ℝ}
    {Φ'' : Fin M → R → R → (R → PerceptronSpin N) → (R → Fin M → ℝ) → ℝ} {C C' C'' : ℝ}
    (hΦ : ReplicaFieldObservable Φ Φ' Φ'' C C' C'') {A : ℝ} (hA : 0 ≤ A)
    (hΦf : ∀ x Y, |Φ x Y| ≤ A * |f x Y|) (hΦ'f : ∀ k ∈ J, ∀ r x Y, |Φ' k r x Y| ≤ A * |f x Y|)
    (hΦ''f : ∀ k ∈ J, ∀ r r' x Y, |Φ'' k r r' x Y| ≤ A * |f x Y|) {p₁ p₂ : ℝ}
    (hp : p₁.HolderConjugate p₂) (s : ℝ) :
    |deriv (fun s => ∫ p, ∫ σ, Φ (fun r => (σ r).1.1)
        (fun r => cavityFieldVec J t q s p.1 p.2 (σ r)) ∂(Measure.pi fun _ : R =>
          ((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
            (cavityFieldEnergy V J t q s p.1 p.2))
        ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))) s| ≤
      2 * (Fintype.card R : ℝ) * (2 * (Fintype.card R : ℝ) + 1) *
        (#J * (A * (1 + D) ^ 2 * |Real.sin s * Real.cos s|)) *
        ((∫ p, ∫ σ, |f (fun r => (σ r).1.1) (fun r => cavityFieldVec J t q s p.1 p.2 (σ r))| ^ p₁
            ∂(Measure.pi fun _ : R =>
            ((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
              (cavityFieldEnergy V J t q s p.1 p.2))
            ∂((smartPathDisorder Pold v).prod
              (Measure.pi fun _ : Fin M => gaussianReal 0 1))) ^ (1 / p₁) *
          (∫ p, ∫ τ : Fin 2 → SmartPathState N M × (Fin M → ℝ),
            |((∑ i, (((τ 0).1.1.1 i : ℤ) : ℝ) * (((τ 1).1.1.1 i : ℤ) : ℝ)) +
              (((τ 0).1.1.2 : ℤ) : ℝ) * (((τ 1).1.1.2 : ℤ) : ℝ)) / (N + 1) - q| ^ p₂
            ∂(Measure.pi fun _ : Fin 2 =>
              ((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
                (cavityFieldEnergy V J t q s p.1 p.2))
            ∂((smartPathDisorder Pold v).prod
              (Measure.pi fun _ : Fin M => gaussianReal 0 1))) ^ (1 / p₂) +
          1 / (N + 1) * ∫ p, ∫ σ, |f (fun r => (σ r).1.1)
            (fun r => cavityFieldVec J t q s p.1 p.2 (σ r))| ∂(Measure.pi fun _ : R =>
            ((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
              (cavityFieldEnergy V J t q s p.1 p.2))
            ∂((smartPathDisorder Pold v).prod
              (Measure.pi fun _ : Fin M => gaussianReal 0 1))) := by
  have eV : ∀ s, cavityFieldVec (N := N) J t q s = cavityFieldVecBg J t q 0 s := fun s =>
    funext fun ω => funext fun z => funext fun x => cavityFieldVec_eq_bg J t q s ω z x
  have eE : ∀ s, cavityFieldEnergy (N := N) V J t q s = cavityFieldEnergyBg V J t q 0 s :=
    fun s => funext fun ω => funext fun z => funext fun x => cavityFieldEnergy_eq_bg V J t q s ω z x
  simp only [eV, eE]
  exact abs_deriv_integral_integral_pi_tilted_cavityFieldEnergyBg_field_le (ρ := Measure.count)
    hV J ht hq 0 v hPold (fun k _ => hPoldi k) hf hfb hΦ hA hΦf hΦ'f hΦ''f hp s

end SpinGlasses

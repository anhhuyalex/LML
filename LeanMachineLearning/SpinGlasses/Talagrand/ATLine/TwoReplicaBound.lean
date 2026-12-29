/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogSumExpShift
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.GuerraBound
import LeanMachineLearning.SpinGlasses.Panchenko.PoissonDirichlet.GhirlandaGuerra
public import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.CoupledSpins
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.Basic
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.CascadeLaw
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LipschitzIntegrable
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.TripleProduct
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.WeightedSetInterpolation
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.LeafField
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.TruncatedCascadeWeight

/-!
# Guerra's bound for two replicas with a fixed overlap

Let `H` be a centered Gaussian energy of `N` spins with the covariance
`N (a R + c R² / 2) + κ`, where `R` is the overlap. This is the energy on the path between the
Sherrington–Kirkpatrick model (`a = 0`) and a system of independent spins (`c = 0`). The free energy
of two replicas `σ`, `τ` with the energy `H(σ) + H(τ)` and with the overlap `R(σ, τ) = v` is
bounded by an explicit function of the parameters `q, u, e, d, lam, m`.

The bound is an interpolation with a Ruelle cascade of depth one, as in the proof of the Parisi
upper bound. The cascade has the matrices of overlaps

`[[q, u], [u, q]]` for different leaves, and
`[[q + d, u + e d], [u + e d, q + d]]` for equal leaves,

where `e = ±1`. The error of the interpolation is a sum of four squares for every pair of
configurations, so it has a sign. On the diagonal it is `(1 - q - d)² + (v - u - e d)²` up to a
factor. With `d = 0` the bound is replica symmetric.

## Main declarations

* `SpinGlasses.isGaussianProcess_root_add_leaf`: the field with two root variables and one label for
  each leaf.
* `SpinGlasses.integral_log_sum_exp_pair_add_le`: the interpolation for fixed weights of the leaves.
* `SpinGlasses.pairGuerraBound`: the bound as a function of its parameters.
* `SpinGlasses.lipschitzWith_pairGuerraBound_field`: the bound is Lipschitz in the external field.
* `SpinGlasses.integral_log_sum_exp_pair_le`: the bound, for every finite system and for external
  fields that depend on the site. It is a sum over the sites.

## References

* [M. Talagrand, *The Parisi formula*, Ann. of Math. 163, 2006].
* [P. Lopatto, *Replica symmetry up to the de Almeida–Thouless line in the
  Sherrington–Kirkpatrick model*, arXiv:2604.11921, 2026].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal

namespace SpinGlasses

variable {ι : Type*} [Fintype ι]

/-- The law of a family of independent standard Gaussian variables. -/
local notation "γ[" ι "]" => Measure.pi fun _ : ι => gaussianReal 0 1

/-- The covariance of the energy `H(σ) + H(τ)` of two replicas. -/
theorem integral_add_mul_add_of_hasGaussianLaw {S Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : S → Ω → ℝ} (hH : HasGaussianLaw (fun ω s => H s ω) P) (s t s' t' : S) :
    ∫ ω, (H s ω + H t ω) * (H s' ω + H t' ω) ∂P =
      ∫ ω, H s ω * H s' ω ∂P + ∫ ω, H s ω * H t' ω ∂P +
        (∫ ω, H t ω * H s' ω ∂P + ∫ ω, H t ω * H t' ω ∂P) := by
  have hi (s t : S) : Integrable (fun ω => H s ω * H t ω) P :=
    (hH.eval s).memLp_two.integrable_mul (hH.eval t).memLp_two
  rw [← integral_add' (hi _ _) (hi _ _), ← integral_add' (hi _ _) (hi _ _),
    ← integral_add' ((hi _ _).add (hi _ _)) ((hi _ _).add (hi _ _))]
  exact integral_congr_ae (.of_forall fun ω => by simp only [Pi.add_apply]; ring)

section TwoLevelField

variable {S : Type*} [Finite S] (A B L : S → ι → ℝ)

/-- **A field on `S × ℕ` with two root variables and one label for each child of the root.**  It is
Gaussian and centered, and the covariance at `((s, α), (t, β))` is
`A s ⬝ A t + B s ⬝ B t + 1{α = β} L s ⬝ L t`. -/
theorem isGaussianProcess_root_add_leaf :
    IsGaussianProcess (fun (x : S × (Fin 1 → ℕ))
        (z : ((ι → ℝ) × (ι → ℝ)) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → ι → ℝ)) =>
      A x.1 ⬝ᵥ z.1.1 + B x.1 ⬝ᵥ z.1.2 + ∑ i : Fin 1, L x.1 ⬝ᵥ leafLabel z.2 x.2 i)
      ((γ[ι].prod γ[ι]).prod labelLaw(fun _ => γ[ι])) ∧
    (∀ x : S × (Fin 1 → ℕ), ∫ z : ((ι → ℝ) × (ι → ℝ)) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → ι → ℝ),
      (A x.1 ⬝ᵥ z.1.1 + B x.1 ⬝ᵥ z.1.2 + ∑ i : Fin 1, L x.1 ⬝ᵥ leafLabel z.2 x.2 i)
        ∂((γ[ι].prod γ[ι]).prod labelLaw(fun _ => γ[ι])) = 0) ∧
    ∀ x y : S × (Fin 1 → ℕ), ∫ z : ((ι → ℝ) × (ι → ℝ)) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → ι → ℝ),
      (A x.1 ⬝ᵥ z.1.1 + B x.1 ⬝ᵥ z.1.2 + ∑ i : Fin 1, L x.1 ⬝ᵥ leafLabel z.2 x.2 i) *
        (A y.1 ⬝ᵥ z.1.1 + B y.1 ⬝ᵥ z.1.2 + ∑ i : Fin 1, L y.1 ⬝ᵥ leafLabel z.2 y.2 i)
        ∂((γ[ι].prod γ[ι]).prod labelLaw(fun _ => γ[ι])) =
      A x.1 ⬝ᵥ A y.1 + B x.1 ⬝ᵥ B y.1 + if x.2 = y.2 then L x.1 ⬝ᵥ L y.1 else 0 := by
  obtain ⟨h1, h2, h3⟩ := (hasGaussianLaw_dotProduct_family A).add_prod_of_centered
    (hasGaussianLaw_dotProduct_family B) (fun s => integral_dotProduct_pi_gaussianReal _)
    (fun s => integral_dotProduct_pi_gaussianReal _) (id : S → S) id
  simp only [id, integral_dotProduct_mul_dotProduct_pi_gaussianReal] at h1 h2 h3
  have hL := isGaussianProcess_sum_dotProduct_leafLabel (V := ℕ) (r := 1) (ι := ι)
    fun (s : S) (_ : Fin 1) => L s
  have hL2 := fun x => (hL.hasGaussianLaw_eval x).memLp_two
  have hL0 (x : S × (Fin 1 → ℕ)) := integral_sum_dotProduct_leafLabel (V := ℕ) (r := 1) (ι := ι)
    (fun _ => L x.1) x.2
  refine ⟨h1.isGaussianProcess.add_prod hL Prod.fst id, fun x => ?_, fun x y => ?_⟩
  · have := integral_add_prod (μ := γ[ι].prod γ[ι]) (ν := labelLaw(fun _ => γ[ι]))
      (h1.eval x.1).integrable (hL2 x |>.integrable one_le_two)
    rw [this, h2, hL0, add_zero]
  · rw [integral_add_mul_add_prod (h1.eval x.1).memLp_two (h1.eval y.1).memLp_two (hL2 x) (hL2 y)
      (hL0 x) (hL0 y), h3, integral_sum_dotProduct_leafLabel_mul]
    rw [Fin.sum_univ_one, val_prefixOverlap_fin_one]
    by_cases h : x.2 = y.2
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (by simp)]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (by simp)]

end TwoLevelField

/-- The covariance defect in the interpolation is a sum of four squares, up to a constant. -/
private theorem pair_covariance_defect {n a c κ q u e d A B C D : ℝ} (hn : n ≠ 0)
    (he : e ^ 2 = 1) :
    a * A + c / (2 * n) * A ^ 2 + κ + (a * B + c / (2 * n) * B ^ 2 + κ) +
        (a * C + c / (2 * n) * C ^ 2 + κ + (a * D + c / (2 * n) * D ^ 2 + κ)) +
        2 * n * (c * d) * (q + e * u + d) -
      ((a + c * q) * (A + D) + (a + c * u) * (B + C) + c * d * (A + D + e * (B + C))) =
    c / (2 * n) * ((A - n * (q + d)) ^ 2 + (D - n * (q + d)) ^ 2 + (B - n * (u + e * d)) ^ 2 +
      (C - n * (u + e * d)) ^ 2) + (4 * κ - c * n * (q ^ 2 + u ^ 2)) := by
  field_simp
  linear_combination (-(2 * c * n ^ 2 * d ^ 2)) * he

/-- The covariance defect of a pair of equal configurations with the overlap `v` exceeds the defect
of any two pairs by at most `n c ((1 - q - d)² + (v - u - e d)²)`. The number `d'` is `d` for equal
leaves and `0` for different leaves. -/
private theorem pair_covariance_defect_sub_le {n a c κ q u e d v : ℝ} (hn : 0 < n) (hc : 0 ≤ c)
    (he : e ^ 2 = 1) (d' A B C D : ℝ) :
    (a * n + c / (2 * n) * n ^ 2 + κ + (a * (n * v) + c / (2 * n) * (n * v) ^ 2 + κ) +
        (a * (n * v) + c / (2 * n) * (n * v) ^ 2 + κ + (a * n + c / (2 * n) * n ^ 2 + κ)) +
        2 * n * (c * d) * (q + e * u + d) -
      ((a + c * q) * (n + n) + (a + c * u) * (n * v + n * v) +
        c * d * (n + n + e * (n * v + n * v)))) -
      (a * A + c / (2 * n) * A ^ 2 + κ + (a * B + c / (2 * n) * B ^ 2 + κ) +
        (a * C + c / (2 * n) * C ^ 2 + κ + (a * D + c / (2 * n) * D ^ 2 + κ)) +
        2 * n * (c * d') * (q + e * u + d') -
      ((a + c * q) * (A + D) + (a + c * u) * (B + C) + c * d' * (A + D + e * (B + C)))) ≤
    n * c * ((1 - q - d) ^ 2 + (v - u - e * d) ^ 2) := by
  have h1 : c / (2 * n) * ((n - n * (q + d)) ^ 2 + (n - n * (q + d)) ^ 2 +
      (n * v - n * (u + e * d)) ^ 2 + (n * v - n * (u + e * d)) ^ 2) =
        n * c * ((1 - q - d) ^ 2 + (v - u - e * d) ^ 2) := by
    field_simp
    ring
  have h2 : 0 ≤ c / (2 * n) * ((A - n * (q + d')) ^ 2 + (D - n * (q + d')) ^ 2 +
      (B - n * (u + e * d')) ^ 2 + (C - n * (u + e * d')) ^ 2) := by positivity
  rw [pair_covariance_defect hn.ne' he, pair_covariance_defect hn.ne' he, h1]
  linarith

/-- The covariance of the root part of the field of a pair `(x, y)`. -/
private theorem pair_root_dotProduct {s₁ s₂ α β : ℝ} (hs : s₁ ^ 2 + s₂ ^ 2 = α)
    (hs' : s₁ ^ 2 - s₂ ^ 2 = β) (x y x' y' : ι → ℝ) :
    (s₁ • (x + y)) ⬝ᵥ (s₁ • (x' + y')) + (s₂ • (x - y)) ⬝ᵥ (s₂ • (x' - y')) =
      α * (x ⬝ᵥ x' + y ⬝ᵥ y') + β * (x ⬝ᵥ y' + y ⬝ᵥ x') := by
  simp only [smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, sub_dotProduct,
    dotProduct_sub, smul_eq_mul]
  rw [← hs, ← hs']
  ring

/-- The covariance of the leaf part of the field of a pair `(x, y)`. -/
private theorem pair_leaf_dotProduct {s α e : ℝ} (hs : s ^ 2 = α) (he : e ^ 2 = 1)
    (x y x' y' : ι → ℝ) :
    (s • (x + e • y)) ⬝ᵥ (s • (x' + e • y')) =
      α * (x ⬝ᵥ x' + y ⬝ᵥ y' + e * (x ⬝ᵥ y' + y ⬝ᵥ x')) := by
  simp only [smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, smul_eq_mul]
  linear_combination (x ⬝ᵥ x' + e * (x ⬝ᵥ y' + y ⬝ᵥ x') + e ^ 2 * (y ⬝ᵥ y')) * hs +
    α * (y ⬝ᵥ y') * he

section PairBound

variable [Nonempty ι]

/-- The first configuration of a pair, as a real vector. -/
local notation "σ[" p "]" => fun i => ((Prod.fst p i : ℤ) : ℝ)
/-- The second configuration of a pair, as a real vector. -/
local notation "τ[" p "]" => fun i => ((Prod.snd p i : ℤ) : ℝ)

/-- The covariance of a leaf field of depth one with a constant coefficient. -/
private theorem integral_leafField_one_mul {K : ℝ} (hK : 0 ≤ K) (α β : Fin 1 → ℕ) :
    ∫ ℓ, (∑ i : Fin 1, √K * leafLabel ℓ α i) * ∑ i : Fin 1, √K * leafLabel ℓ β i
      ∂labelLaw(fun _ => gaussianReal 0 1) = if α = β then K else 0 := by
  rw [integral_leafField_mul (V := ℕ) (r := 1) (fun _ => √K) α β, val_prefixOverlap_fin_one,
    Fin.sum_univ_one, Real.sq_sqrt hK]
  by_cases h : α = β <;> simp [h]

omit [Nonempty ι] in
/-- **The Gaussian field of the pairs of configurations** on the leaves of the cascade. It is
centered, and its covariance is given by the matrices of overlaps of the two replicas. The sum of
its Boltzmann weights over all pairs, with the external fields `h i` and the coupling `lam`, is a
product over the sites. -/
private theorem exists_pair_field [DecidableEq ι] {α β γ e s₁ s₂ : ℝ} (hγ : 0 ≤ γ) (he : e ^ 2 = 1)
    (hs : s₁ ^ 2 + s₂ ^ 2 = α) (hs' : s₁ ^ 2 - s₂ ^ 2 = β) (h : ι → ℝ) (lam : ℝ) :
    ∃ X : ((ι → ℤˣ) × (ι → ℤˣ)) × (Fin 1 → ℕ) →
        ((ι → ℝ) × (ι → ℝ)) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → ι → ℝ) → ℝ,
      IsGaussianProcess X ((γ[ι].prod γ[ι]).prod labelLaw(fun _ => γ[ι])) ∧
      (∀ x, ∫ z, X x z ∂((γ[ι].prod γ[ι]).prod labelLaw(fun _ => γ[ι])) = 0) ∧
      (∀ x y, ∫ z, X x z * X y z ∂((γ[ι].prod γ[ι]).prod labelLaw(fun _ => γ[ι])) =
        α * (σ[x.1] ⬝ᵥ σ[y.1] + τ[x.1] ⬝ᵥ τ[y.1]) + β * (σ[x.1] ⬝ᵥ τ[y.1] + τ[x.1] ⬝ᵥ σ[y.1]) +
          if x.2 = y.2 then γ * (σ[x.1] ⬝ᵥ σ[y.1] + τ[x.1] ⬝ᵥ τ[y.1] +
            e * (σ[x.1] ⬝ᵥ τ[y.1] + τ[x.1] ⬝ᵥ σ[y.1])) else 0) ∧
      ∀ l z, ∑ p, Real.exp (X (p, l) z +
          (∑ i, h i * (((p.1 i : ℤ) : ℝ) + ((p.2 i : ℤ) : ℝ)) + lam * (σ[p] ⬝ᵥ τ[p]))) =
        Real.exp (∑ k, pairLogCosh lam
          (h k + s₁ * z.1.1 k + s₂ * z.1.2 k + ∑ i : Fin 1, √γ * leafLabel z.2 l i k)
          (h k + s₁ * z.1.1 k - s₂ * z.1.2 k + e * ∑ i : Fin 1, √γ * leafLabel z.2 l i k)) := by
  obtain ⟨hX, hX0, hXc⟩ := isGaussianProcess_root_add_leaf
    (fun p : (ι → ℤˣ) × (ι → ℤˣ) => s₁ • (σ[p] + τ[p])) (fun p => s₂ • (σ[p] - τ[p]))
    fun p => √γ • (σ[p] + e • τ[p])
  refine ⟨_, hX, hX0, fun x y => (hXc x y).trans (by
    rw [pair_root_dotProduct hs hs', pair_leaf_dotProduct (Real.sq_sqrt hγ) he]), fun l z => ?_⟩
  rw [← sum_sum_exp_pair_field]
  refine Finset.sum_congr rfl fun p _ => congrArg _ ?_
  simp only [dotProduct, Fin.sum_univ_one, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- **The comparison for two replicas with a fixed overlap,** for an arbitrary bias `b` and for
every Gaussian field `X` with the covariance of `exists_pair_field`. -/
private theorem integral_log_sum_exp_pair_add_leafField_le {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {H : (ι → ℤˣ) → Ω → ℝ} {a c κ : ℝ}
    (hc : 0 ≤ c) (hH : HasGaussianLaw (fun ω σ => H σ ω) P) (hH0 : ∀ σ, ∫ ω, H σ ω ∂P = 0)
    (hHc : ∀ σ τ : ι → ℤˣ, ∫ ω, H σ ω * H τ ω ∂P =
      a * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)) + c / (2 * Fintype.card ι) *
        ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)) ^ 2 + κ)
    {q u e d : ℝ} (hd : 0 ≤ d) (he : e ^ 2 = 1) (hu : 0 ≤ q + e * u + d) {v : ℝ}
    {T : Finset ((ι → ℤˣ) × (ι → ℤˣ))} [Nonempty T]
    (hTv : ∀ p ∈ T, σ[p] ⬝ᵥ τ[p] = Fintype.card ι * v)
    {X : ((ι → ℤˣ) × (ι → ℤˣ)) × (Fin 1 → ℕ) → Ω' → ℝ} (hX : IsGaussianProcess X P')
    (hX0 : ∀ x, ∫ z, X x z ∂P' = 0) (hXX : ∀ x y, ∫ z, X x z * X y z ∂P' =
      (a + c * q) * (σ[x.1] ⬝ᵥ σ[y.1] + τ[x.1] ⬝ᵥ τ[y.1]) +
        (a + c * u) * (σ[x.1] ⬝ᵥ τ[y.1] + τ[x.1] ⬝ᵥ σ[y.1]) + if x.2 = y.2 then
          c * d * (σ[x.1] ⬝ᵥ σ[y.1] + τ[x.1] ⬝ᵥ τ[y.1] +
            e * (σ[x.1] ⬝ᵥ τ[y.1] + τ[x.1] ⬝ᵥ σ[y.1])) else 0)
    (b : (ι → ℤˣ) × (ι → ℤˣ) → ℝ) {w : (Fin 1 → ℕ) → ℝ} (hw0 : ∀ α, 0 < w α) (hw : Summable w) :
    ∫ ω, Real.log (∑ p : T, Real.exp (H p.val.1 ω + H p.val.2 ω + b p)) ∂P +
        ∫ ℓ, Real.log (∑' α, w α * Real.exp (∑ i : Fin 1,
          √(2 * Fintype.card ι * (c * d) * (q + e * u + d)) * leafLabel ℓ α i))
            ∂labelLaw(fun _ => gaussianReal 0 1) ≤
      ∫ z, Real.log (∑' α, w α * ∑ p : T, Real.exp (X (p, α) z + b p)) ∂P' +
        Fintype.card ι * c * ((1 - q - d) ^ 2 + (v - u - e * d) ^ 2) / 2 := by
  classical
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hK0 : 0 ≤ 2 * Fintype.card ι * (c * d) * (q + e * u + d) := by positivity
  have hW := integral_leafField_one_mul hK0
  obtain ⟨B, hB⟩ := (Set.finite_range fun p : (ι → ℤˣ) × (ι → ℤˣ) =>
    ∫ z, X (p, 0) z * X (p, 0) z ∂P').bddAbove
  have hpair : HasGaussianLaw (fun ω (p : T) => H p.val.1 ω + H p.val.2 ω) P :=
    hH.map_fun (ContinuousLinearMap.pi fun p : T =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι → ℤˣ => ℝ) p.val.1 +
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι → ℤˣ => ℝ) p.val.2)
  refine integral_log_sum_exp_add_integral_log_tsum_le_of_covariance
    (S := T) (A := Fin 1 → ℕ) (H := fun p ω => H p.val.1 ω + H p.val.2 ω)
    (X := fun x => X (x.1, x.2)) (v := max (2 * Fintype.card ι * (c * d) * (q + e * u + d)) B)
    hpair (isGaussianProcess_leafField (V := ℕ) (r := 1) fun _ => _)
    (hX.comp_right fun x : T × (Fin 1 → ℕ) => ((x.1 : (ι → ℤˣ) × (ι → ℤˣ)), x.2))
    (fun p => by
      rw [integral_add (hH.eval _).integrable (hH.eval _).integrable, hH0, hH0, add_zero])
    (integral_leafField fun _ => _) (fun x => hX0 _)
    (fun α => by simp only [sq, hW, ite_true]; exact le_max_left _ _)
    (fun x => ?_) (fun x y => ?_) (fun p => b p) hw0 hw
  · refine le_trans (le_of_eq ?_) ((hB ⟨x.1, rfl⟩).trans (le_max_right _ _))
    simp only [sq, hXX, ite_true]
  · have hx := hTv x.1 x.1.property
    have hx' : τ[x.1.val] ⬝ᵥ σ[x.1.val] = Fintype.card ι * v := (dotProduct_comm _ _).trans hx
    simp only [integral_add_mul_add_of_hasGaussianLaw hH, hHc, hW, hXX, dotProduct_units_cast_self,
      hx, hx', ite_true]
    have key (d' : ℝ) := pair_covariance_defect_sub_le (a := a) (κ := κ) (q := q) (u := u)
      (d := d) (v := v) hn hc he d' (σ[x.1.val] ⬝ᵥ σ[y.1.val]) (σ[x.1.val] ⬝ᵥ τ[y.1.val])
      (τ[x.1.val] ⬝ᵥ σ[y.1.val]) (τ[x.1.val] ⬝ᵥ τ[y.1.val])
    by_cases hxy : x.2 = y.2
    · simp only [hxy, ite_true]
      linarith [key d]
    · simp only [hxy, ite_false]
      linarith [key 0]

/-- **The interpolation for two replicas with a fixed overlap,** for fixed weights `w` of the
leaves. The set `T` consists of pairs of configurations with the overlap `v`, and `lam` is a
Lagrange multiplier for the overlap. -/
theorem integral_log_sum_exp_pair_add_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : (ι → ℤˣ) → Ω → ℝ} {a c κ : ℝ} (hc : 0 ≤ c) (hH : HasGaussianLaw (fun ω σ => H σ ω) P)
    (hH0 : ∀ σ, ∫ ω, H σ ω ∂P = 0)
    (hHc : ∀ σ τ : ι → ℤˣ, ∫ ω, H σ ω * H τ ω ∂P =
      a * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)) + c / (2 * Fintype.card ι) *
        ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)) ^ 2 + κ)
    {q u e d s₁ s₂ : ℝ} (hd : 0 ≤ d) (he : e ^ 2 = 1) (hu : 0 ≤ q + e * u + d)
    (hs : s₁ ^ 2 + s₂ ^ 2 = a + c * q) (hs' : s₁ ^ 2 - s₂ ^ 2 = a + c * u) {v : ℝ}
    {T : Finset ((ι → ℤˣ) × (ι → ℤˣ))} (hT : T.Nonempty)
    (hTv : ∀ p ∈ T, σ[p] ⬝ᵥ τ[p] = Fintype.card ι * v) (h : ι → ℝ) (lam : ℝ)
    {w : (Fin 1 → ℕ) → ℝ} (hw0 : ∀ α, 0 < w α) (hw : Summable w) :
    ∫ ω, Real.log (∑ p ∈ T, Real.exp (H p.1 ω + H p.2 ω +
          ∑ i, h i * (((p.1 i : ℤ) : ℝ) + ((p.2 i : ℤ) : ℝ)))) ∂P +
        ∫ ℓ, Real.log (∑' α, w α * Real.exp (∑ i : Fin 1,
          √(2 * Fintype.card ι * (c * d) * (q + e * u + d)) * leafLabel ℓ α i))
            ∂labelLaw(fun _ => gaussianReal 0 1) ≤
      ∫ z : ((ι → ℝ) × (ι → ℝ)) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → ι → ℝ),
        Real.log (∑' α, w α * Real.exp (∑ k, pairLogCosh lam
          (h k + s₁ * z.1.1 k + s₂ * z.1.2 k + ∑ i : Fin 1, √(c * d) * leafLabel z.2 α i k)
          (h k + s₁ * z.1.1 k - s₂ * z.1.2 k + e * ∑ i : Fin 1, √(c * d) * leafLabel z.2 α i k)))
            ∂((γ[ι].prod γ[ι]).prod labelLaw(fun _ => γ[ι])) +
        Fintype.card ι * (c / 2 * ((1 - q - d) ^ 2 + (v - u - e * d) ^ 2) - lam * v) := by
  classical
  have := hT.to_subtype
  have := hH.isProbabilityMeasure
  obtain ⟨X, hX, hX0, hXX, hsite⟩ :=
    exists_pair_field (mul_nonneg hc hd) he hs hs' h lam
  set b : (ι → ℤˣ) × (ι → ℤˣ) → ℝ := fun p =>
    ∑ i, h i * (((p.1 i : ℤ) : ℝ) + ((p.2 i : ℤ) : ℝ)) + lam * (σ[p] ⬝ᵥ τ[p]) with hb
  have key := integral_log_sum_exp_pair_add_leafField_le hc hH hH0 hHc hd he hu hTv hX hX0 hXX b
    hw0 hw
  -- the coupling is constant on the pairs with the overlap `v`
  have hleft : ∫ ω, Real.log (∑ p : T, Real.exp (H p.val.1 ω + H p.val.2 ω + b p)) ∂P =
      ∫ ω, Real.log (∑ p ∈ T, Real.exp (H p.1 ω + H p.2 ω +
          ∑ i, h i * (((p.1 i : ℤ) : ℝ) + ((p.2 i : ℤ) : ℝ)))) ∂P +
        lam * (Fintype.card ι * v) := by
    have hT' (ω : Ω) := Finset.sum_coe_sort T fun p => Real.exp (H p.1 ω + H p.2 ω +
      ∑ i, h i * (((p.1 i : ℤ) : ℝ) + ((p.2 i : ℤ) : ℝ)))
    have hi : Integrable (fun ω (p : T) => H p.val.1 ω + H p.val.2 ω) P :=
      .of_eval fun p => (hH.eval _).integrable.add (hH.eval _).integrable
    simp only [← hT', ← integral_log_sum_exp_add_add_const hi, hb, hTv _ (Subtype.prop _)]
  -- the sum over all pairs is a product over the sites
  obtain ⟨B, hB⟩ := (Set.finite_range fun p =>
    ∫ z, X (p, 0) z * X (p, 0) z ∂((γ[ι].prod γ[ι]).prod labelLaw(fun _ => γ[ι])) +
      b p ^ 2).bddAbove
  have hright := integral_log_tsum_mul_sum_exp_le_of_subset
    (X := fun (α : Fin 1 → ℕ) p z => X (p, α) z + b p)
    (fun α p => (hX.hasGaussianLaw_eval (p, α)).add_const _)
    (fun α p => by
      rw [integral_add_const_sq (hX.hasGaussianLaw_eval (p, α)).memLp_two (hX0 (p, α))]
      refine le_trans (le_of_eq ?_) (hB ⟨p, rfl⟩)
      simp only [sq (X _ _), hXX, ite_true]) hw0 hw hT
  have hTX (α : Fin 1 → ℕ) (z : ((ι → ℝ) × (ι → ℝ)) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → ι → ℝ)) :=
    Finset.sum_coe_sort T fun p => Real.exp (X (p, α) z + b p)
  have hsite' (α : Fin 1 → ℕ) z : ∑ p, Real.exp (X (p, α) z + b p) = _ := hsite α z
  simp only [hsite'] at hright
  simp only [hleft, hTX] at key
  linarith

/-- **The one-site function in the two-replica bound is Lipschitz** in the two fields `x` and `y`,
with the constant `1` for each of them. The mean over the Gaussian variable `g` is taken with the
parameter `m`. -/
theorem abs_logMeanExp_pairLogCosh_sub_le (lam e δ m x y x' y' : ℝ) :
    |logMeanExp (fun g => pairLogCosh lam (x + δ * g) (y + e * (δ * g))) (gaussianReal 0 1) m -
      logMeanExp (fun g => pairLogCosh lam (x' + δ * g) (y' + e * (δ * g))) (gaussianReal 0 1) m| ≤
      |x - x'| + |y - y'| := by
  have hf (x y : ℝ) := lipschitzWith_pairLogCosh_add lam x y e
  refine abs_logMeanExp_sub_le (fun _ => ?_) ?_ (fun _ => ?_) ?_ (.of_forall fun g =>
    (abs_pairLogCosh_sub_le _ _ _ _ _).trans_eq (by simp only [add_sub_add_right_eq_sub]))
  · simpa only [zero_add] using (hf x y).integrable_comp_add_mul_gaussianReal 0 δ
  · simpa only [zero_add] using (hf x y).integrable_exp_mul_gaussianReal m 0 δ
  · simpa only [zero_add] using (hf x' y').integrable_comp_add_mul_gaussianReal 0 δ
  · simpa only [zero_add] using (hf x' y').integrable_exp_mul_gaussianReal m 0 δ

/-- The one-site function in the two-replica bound is Lipschitz in the two root variables. -/
theorem lipschitzWith_logMeanExp_pairLogCosh (lam h s₁ s₂ e δ m : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K fun y : ℝ × ℝ => logMeanExp (fun g => pairLogCosh lam
      (h + s₁ * y.1 + s₂ * y.2 + δ * g) (h + s₁ * y.1 - s₂ * y.2 + e * (δ * g)))
        (gaussianReal 0 1) m := by
  refine ⟨2 * (Real.nnabs s₁ + Real.nnabs s₂), LipschitzWith.of_dist_le_mul fun y y' =>
    (abs_logMeanExp_pairLogCosh_sub_le _ _ _ _ _ _ _ _).trans ?_⟩
  have h1 : |y.1 - y'.1| ≤ dist y y' := (le_max_left _ _).trans_eq rfl
  have h2 : |y.2 - y'.2| ≤ dist y y' := (le_max_right _ _).trans_eq rfl
  have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg s₁)
  have h4 := mul_le_mul_of_nonneg_left h2 (abs_nonneg s₂)
  rw [← abs_mul] at h3 h4
  have e1 : h + s₁ * y.1 + s₂ * y.2 - (h + s₁ * y'.1 + s₂ * y'.2) =
      s₁ * (y.1 - y'.1) + s₂ * (y.2 - y'.2) := by ring
  have e2 : h + s₁ * y.1 - s₂ * y.2 - (h + s₁ * y'.1 - s₂ * y'.2) =
      s₁ * (y.1 - y'.1) - s₂ * (y.2 - y'.2) := by ring
  rw [e1, e2]
  push_cast [Real.coe_nnabs]
  linarith [abs_add_le (s₁ * (y.1 - y'.1)) (s₂ * (y.2 - y'.2)),
    abs_sub (s₁ * (y.1 - y'.1)) (s₂ * (y.2 - y'.2))]

/-- **The two-replica bound** for one spin, as a function of its parameters: the coefficient `c` of
the interaction, the field `h`, the overlaps `q`, `u` of different leaves, the increments `d`, `e d`
of the overlaps for equal leaves, the coefficients `s₁`, `s₂` of the two root variables, the
Lagrange multiplier `lam`, the parameter `m` of the cascade, and the overlap `v` of the two
replicas. See
`SpinGlasses.integral_log_sum_exp_pair_le`. -/
noncomputable def pairGuerraBound (c h q u e d s₁ s₂ lam m v : ℝ) : ℝ :=
  ∫ y : ℝ × ℝ, logMeanExp (fun g => pairLogCosh lam (h + s₁ * y.1 + s₂ * y.2 + √(c * d) * g)
      (h + s₁ * y.1 - s₂ * y.2 + e * (√(c * d) * g))) (gaussianReal 0 1) m
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1) - lam * v +
    c / 2 * ((1 - q - d) ^ 2 + (v - u - e * d) ^ 2) - m * (c * d) * (q + e * u + d)

/-- The defining formula of `pairGuerraBound`, for rewriting. -/
theorem pairGuerraBound_def (c h q u e d s₁ s₂ lam m v : ℝ) :
    pairGuerraBound c h q u e d s₁ s₂ lam m v =
      ∫ y : ℝ × ℝ, logMeanExp (fun g => pairLogCosh lam (h + s₁ * y.1 + s₂ * y.2 + √(c * d) * g)
          (h + s₁ * y.1 - s₂ * y.2 + e * (√(c * d) * g))) (gaussianReal 0 1) m
            ∂(gaussianReal 0 1).prod (gaussianReal 0 1) - lam * v +
        c / 2 * ((1 - q - d) ^ 2 + (v - u - e * d) ^ 2) - m * (c * d) * (q + e * u + d) := rfl

/-- The one-site function in the two-replica bound is integrable in the two root variables. -/
theorem integrable_logMeanExp_pairLogCosh (lam h s₁ s₂ e δ m : ℝ) :
    Integrable (fun y : ℝ × ℝ => logMeanExp (fun g => pairLogCosh lam
      (h + s₁ * y.1 + s₂ * y.2 + δ * g) (h + s₁ * y.1 - s₂ * y.2 + e * (δ * g)))
        (gaussianReal 0 1) m) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  obtain ⟨L, hL⟩ := lipschitzWith_logMeanExp_pairLogCosh lam h s₁ s₂ e δ m
  exact hL.integrable_comp (((memLp_id_gaussianReal 1).integrable le_rfl).comp_fst _ |>.prodMk
    (((memLp_id_gaussianReal 1).integrable le_rfl).comp_snd _))

/-- **The two-replica bound is Lipschitz in the external field.** So it is integrable for every law
of the field with a finite first moment. -/
theorem lipschitzWith_pairGuerraBound_field (c q u e d s₁ s₂ lam m v : ℝ) :
    LipschitzWith 2 fun h => pairGuerraBound c h q u e d s₁ s₂ lam m v := by
  refine LipschitzWith.of_dist_le_mul fun h h' => ?_
  have hb (y : ℝ × ℝ) := (abs_logMeanExp_pairLogCosh_sub_le lam e (√(c * d)) m
    (h + s₁ * y.1 + s₂ * y.2) (h + s₁ * y.1 - s₂ * y.2) (h' + s₁ * y.1 + s₂ * y.2)
      (h' + s₁ * y.1 - s₂ * y.2)).trans_eq (by
        simp only [add_sub_add_right_eq_sub, sub_sub_sub_cancel_right, two_mul] :
          _ = 2 * |h - h'|)
  simp only [← Real.norm_eq_abs (logMeanExp _ _ _ - _)] at hb
  have key := norm_integral_le_of_ae_norm_le (μ := (gaussianReal 0 1).prod (gaussianReal 0 1))
    (.of_forall hb)
  rw [integral_sub (integrable_logMeanExp_pairLogCosh ..) (integrable_logMeanExp_pairLogCosh ..)]
    at key
  rw [Real.dist_eq, Real.dist_eq, pairGuerraBound_def, pairGuerraBound_def]
  refine (congrArg _ (by ring)).trans_le key

/-- **Guerra's bound for two replicas with a fixed overlap,** in a finite system with the external
fields `h i` at the sites. The set `T` consists of pairs of configurations with the overlap `v`. The
parameters are the overlaps `q`, `u` of different leaves, their increments `d` and `e d` with
`e = ±1`, the Lagrange multiplier `lam` of the overlap, and the parameter `m` of the cascade. -/
theorem integral_log_sum_exp_pair_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : (ι → ℤˣ) → Ω → ℝ} {a c κ : ℝ} (hc : 0 ≤ c) (hH : HasGaussianLaw (fun ω σ => H σ ω) P)
    (hH0 : ∀ σ, ∫ ω, H σ ω ∂P = 0)
    (hHc : ∀ σ τ : ι → ℤˣ, ∫ ω, H σ ω * H τ ω ∂P =
      a * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)) + c / (2 * Fintype.card ι) *
        ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)) ^ 2 + κ)
    {q u e d s₁ s₂ : ℝ} (hd : 0 ≤ d) (he : e ^ 2 = 1) (hu : 0 ≤ q + e * u + d)
    (hs : s₁ ^ 2 + s₂ ^ 2 = a + c * q) (hs' : s₁ ^ 2 - s₂ ^ 2 = a + c * u) {v : ℝ}
    {T : Finset ((ι → ℤˣ) × (ι → ℤˣ))} (hT : T.Nonempty)
    (hTv : ∀ p ∈ T, σ[p] ⬝ᵥ τ[p] = Fintype.card ι * v) (h : ι → ℝ) (lam : ℝ)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    ∫ ω, Real.log (∑ p ∈ T, Real.exp (H p.1 ω + H p.2 ω +
        ∑ i, h i * (((p.1 i : ℤ) : ℝ) + ((p.2 i : ℤ) : ℝ)))) ∂P ≤
      ∑ k, pairGuerraBound c (h k) q u e d s₁ s₂ lam m v := by
  simp only [pairGuerraBound_def]
  have hn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hζ0 : ∀ p < 1, 0 < (fun _ : ℕ => m) p := fun _ _ => hm0
  have hζ1 : ∀ p < 1, (fun _ : ℕ => m) p < 1 := fun _ _ => hm1
  have hmono : StrictMonoOn (fun _ : ℕ => m) (Set.Iio 1) := by intro x hx y hy hxy; grind
  set G : ι → ℝ × ℝ → ℝ := fun k y => logMeanExp (fun g => pairLogCosh lam
      (h k + s₁ * y.1 + s₂ * y.2 + √(c * d) * g) (h k + s₁ * y.1 - s₂ * y.2 + e * (√(c * d) * g)))
        (gaussianReal 0 1) m with hG
  have hGi (k : ι) : Integrable (G k) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    integrable_logMeanExp_pairLogCosh ..
  have hmp (k : ι) : MeasurePreserving (fun y : (ι → ℝ) × (ι → ℝ) => (y.1 k, y.2 k))
      (γ[ι].prod γ[ι]) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) k).prod
      (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) k)
  have hGk (k : ι) : Integrable (fun y : (ι → ℝ) × (ι → ℝ) => G k (y.1 k, y.2 k))
      (γ[ι].prod γ[ι]) := (hmp k).integrable_comp_of_integrable (hGi k)
  have hGs : ∫ y : (ι → ℝ) × (ι → ℝ), ∑ k, G k (y.1 k, y.2 k) ∂(γ[ι].prod γ[ι]) =
      ∑ k, ∫ y, G k y ∂(gaussianReal 0 1).prod (gaussianReal 0 1) := by
    rw [integral_finsetSum _ fun k _ => hGk k]
    exact Finset.sum_congr rfl fun k _ =>
      (hmp k).integral_comp_of_aestronglyMeasurable (hGi k).aestronglyMeasurable
  have h2 := integral_log_tsum_cascadeWeight_mul_exp_linear hζ0 hζ1 hmono
    (c := fun _ => 2 * Fintype.card ι * (c * d) * (q + e * u + d)) (fun _ _ => by positivity)
    (HasLaw.id (μ := cascadeLaw(fun _ : ℕ => m).prod labelLaw(fun _ => gaussianReal 0 1)))
  have h3 := integral_log_tsum_cascadeWeight_mul_exp_root (π := γ[ι].prod γ[ι])
    (Λ := labelLaw(fun _ => γ[ι])) hζ0 hζ1 hmono
    (F := fun α ℓ y => ∑ k, pairLogCosh lam
      (h k + s₁ * y.1 k + s₂ * y.2 k + ∑ i : Fin 1, √(c * d) * leafLabel ℓ α i k)
      (h k + s₁ * y.1 k - s₂ * y.2 k + e * ∑ i : Fin 1, √(c * d) * leafLabel ℓ α i k))
    (fun α => by simp only [leafLabel_def, pairLogCosh_def]; fun_prop)
    (fun α ℓ y => Finset.sum_nonneg fun k _ => pairLogCosh_nonneg _ _ _)
    (J := fun y => ∑ k, G k (y.1 k, y.2 k)) (integrable_finsetSum _ fun k _ => hGk k)
    fun y => by
      have h4 := integral_log_tsum_cascadeWeight_mul_exp_sum hζ0 hζ1 hmono
        (f := fun k x => pairLogCosh lam (h k + s₁ * y.1 k + s₂ * y.2 k + x)
          (h k + s₁ * y.1 k - s₂ * y.2 k + e * x)) (K := fun _ => 1 + Real.nnabs e)
        (fun k => lipschitzWith_pairLogCosh_add _ _ _ _) (fun _ => √(c * d)) HasLaw.id 0
      simpa only [Pi.zero_apply, zero_add, parisiRecursion_succ, parisiRecursion_zero] using h4
  have hA := (ae_cascadeWeight_pos_and_hasSum hζ0 hζ1 hmono HasLaw.id).mono fun w hw =>
    integral_log_sum_exp_pair_add_le hc hH hH0 hHc hd he hu hs hs' hT hTv h lam hw.1 hw.2.summable
  have h5 := h3.1.integral_prod_prod_swap
  have h6 := integral_mono_ae ((integrable_const _).add h2.1.integral_prod_left)
    (h5.1.add (integrable_const _)) hA
  rw [integral_add' (integrable_const _) h2.1.integral_prod_left,
    integral_add' h5.1 (integrable_const _), ← integral_prod _ h2.1, h2.2] at h6
  rw [← h5.2, h3.2, hGs] at h6
  simp only [integral_const, probReal_univ, one_smul, Finset.sum_range_one] at h6
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  linarith

end PairBound
end SpinGlasses

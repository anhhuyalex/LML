/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.BoundedSupportingSlope
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.FinTelescope
import LeanMachineLearning.ForMathlib.LinearAlgebra.DotProductTensor
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogSumExpShift
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.TripleProduct
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.Probability.Gibbs.NestedReplicaPair
import LeanMachineLearning.SpinGlasses.Basic
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiFunctional
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.WeightedSetInterpolation
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.LeafField
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LipschitzIntegrable
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.TruncatedCascadeWeight

/-!
# Guerra's replica symmetry breaking bound

The free energy of a mixed `p`-spin model is at most the Parisi functional, for every choice of the
parameters of the functional (Panchenko, Theorem 3.5).

The interpolation of `WeightedSetInterpolation.lean` is applied to the spin configurations and to
the leaves of a tree whose weights are a Ruelle cascade. The overlap of two leaves is `q(α ∧ β)`,
where `α ∧ β` is the number of common vertices of the two paths. The two end points of the
interpolation are computed with Theorem 2.9 of the book. At one of them the spins are independent
given the external fields, so the sum over the spins is a product over the sites.

The Hamiltonian enters only through its Gaussian law and its covariance `N ξ(R)`.

## Main declarations

* `SpinGlasses.integral_siteField_mul`: the covariance of the external fields.
* `SpinGlasses.integral_log_tsum_cascadeWeight_mul_sum_exp_siteField_add`: the end point with
  independent spins and a field at the sites.
  `SpinGlasses.integral_log_tsum_cascadeWeight_mul_sum_exp_siteField` is the case without a field.
* `SpinGlasses.exists_forall_integral_log_sum_exp_le_parisiFunctional`: the bound for a finite
  system, with explicit error terms.
* `SpinGlasses.exists_forall_inv_card_mul_integral_log_sum_exp_le_parisiFunctional_add`: the bound
  for large systems, uniform in the parameters.
* `SpinGlasses.limsup_inv_mul_integral_log_sum_exp_le_parisiFunctional`: Theorem 3.5.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 3.4.
* [F. Guerra, *Broken replica symmetry bounds in the mean field spin glass model*,
  Comm. Math. Phys. 233, 2003].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix

namespace SpinGlasses

universe u

section Model

variable {r : ℕ} {q : ℕ → ℝ}

/-- The law of a family of independent standard Gaussian variables. -/
local notation "γ[" ι "]" => Measure.pi fun _ : ι => gaussianReal 0 1

/-- The increments of `ψ ∘ q` below the level at which the paths of two leaves separate add up to
`ψ(q(α ∧ β)) - ψ(q 0)`. -/
theorem sum_ite_lt_prefixOverlap_sub (ψ : ℝ → ℝ) (α β : Fin r → ℕ) :
    ∑ i : Fin r, (if i.val < (Fin.prefixOverlap α β).val then ψ (q (i + 1)) - ψ (q i) else 0) =
      ψ (q (Fin.prefixOverlap α β)) - ψ (q 0) := by
  have h := Fin.sum_ite_lt_succ_sub_castSucc (fun i : Fin (r + 1) => ψ (q i))
    (Fin.prefixOverlap α β)
  simpa using h

/-- **The covariance of the external fields.**  Let `y` be a standard Gaussian vector and let the
labels of the vertices be independent standard Gaussian vectors, all indexed by the sites. The
linear form in `s` with the coefficients `√ψ(q 0) y + ∑ i, √(ψ(q(i + 1)) - ψ(q i)) (label i of α)`
has the covariance `(s ⬝ s') ψ(q(α ∧ β))`. This is (3.14) for independent copies of the field `g_ψ`.
-/
theorem integral_siteField_mul {ι : Type*} [Fintype ι] {ψ : ℝ → ℝ} (h0 : 0 ≤ ψ (q 0))
    (hψ : ∀ p < r, ψ (q p) ≤ ψ (q (p + 1))) (s s' : ι → ℝ) (α β : Fin r → ℕ) :
    ∫ z, ((√(ψ (q 0)) • s) ⬝ᵥ z.1 +
          ∑ i : Fin r, (√(ψ (q (i + 1)) - ψ (q i)) • s) ⬝ᵥ leafLabel z.2 α i) *
        ((√(ψ (q 0)) • s') ⬝ᵥ z.1 +
          ∑ i : Fin r, (√(ψ (q (i + 1)) - ψ (q i)) • s') ⬝ᵥ leafLabel z.2 β i)
        ∂(γ[ι].prod labelLaw(fun _ => γ[ι])) = s ⬝ᵥ s' * ψ (q (Fin.prefixOverlap α β)) := by
  have hB := isGaussianProcess_sum_dotProduct_leafLabel (V := ℕ) (r := r) (ι := ι)
    fun (s : ι → ℝ) (i : Fin r) => √(ψ (q (i + 1)) - ψ (q i)) • s
  rw [integral_add_mul_add_prod (memLp_dotProduct_pi_gaussianReal _)
    (memLp_dotProduct_pi_gaussianReal _) (hB.hasGaussianLaw_eval (s, α)).memLp_two
    (hB.hasGaussianLaw_eval (s', β)).memLp_two (integral_sum_dotProduct_leafLabel _ _)
    (integral_sum_dotProduct_leafLabel _ _), integral_dotProduct_mul_dotProduct_pi_gaussianReal,
    integral_sum_dotProduct_leafLabel_mul]
  have hs {a : ℝ} (ha : 0 ≤ a) : (√a • s) ⬝ᵥ (√a • s') = a * s ⬝ᵥ s' := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc, Real.mul_self_sqrt ha]
  have e : ∀ i : Fin r, (if i.val < (Fin.prefixOverlap α β).val then
      (√(ψ (q (i + 1)) - ψ (q i)) • s) ⬝ᵥ (√(ψ (q (i + 1)) - ψ (q i)) • s') else 0) =
        s ⬝ᵥ s' * if i.val < (Fin.prefixOverlap α β).val then ψ (q (i + 1)) - ψ (q i) else 0 :=
    fun i => by
      rw [hs (sub_nonneg.2 (hψ i i.isLt)), mul_comm, mul_ite, mul_zero]
  simp only [e, ← Finset.mul_sum, sum_ite_lt_prefixOverlap_sub ψ]
  rw [hs h0]
  ring

/-- The linear forms in `integral_siteField_mul` are a Gaussian process. -/
theorem isGaussianProcess_siteField {ι S : Type*} [Fintype ι] [Finite S] (ψ : ℝ → ℝ)
    (s : S → ι → ℝ) :
    IsGaussianProcess (fun (x : S × (Fin r → ℕ))
        (z : (ι → ℝ) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → ι → ℝ)) =>
      (√(ψ (q 0)) • s x.1) ⬝ᵥ z.1 +
        ∑ i : Fin r, (√(ψ (q (i + 1)) - ψ (q i)) • s x.1) ⬝ᵥ leafLabel z.2 x.2 i)
      (γ[ι].prod labelLaw(fun _ => γ[ι])) :=
  (hasGaussianLaw_dotProduct_family fun x => √(ψ (q 0)) • s x).isGaussianProcess.add_prod
    (isGaussianProcess_sum_dotProduct_leafLabel (V := ℕ)
      fun x (i : Fin r) => √(ψ (q (i + 1)) - ψ (q i)) • s x) Prod.fst id

/-- The linear forms in `integral_siteField_mul` are centered. -/
theorem integral_siteField {ι : Type*} [Fintype ι] (ψ : ℝ → ℝ) (s : ι → ℝ) (α : Fin r → ℕ) :
    ∫ z, ((√(ψ (q 0)) • s) ⬝ᵥ z.1 +
      ∑ i : Fin r, (√(ψ (q (i + 1)) - ψ (q i)) • s) ⬝ᵥ leafLabel z.2 α i)
        ∂(γ[ι].prod labelLaw(fun _ => γ[ι])) = 0 := by
  have hB := (isGaussianProcess_sum_dotProduct_leafLabel (V := ℕ)
    fun (_ : Unit) (i : Fin r) => √(ψ (q (i + 1)) - ψ (q i)) • s).hasGaussianLaw_eval ((), α)
  rw [integral_add_prod ((memLp_dotProduct_pi_gaussianReal _).integrable one_le_two) hB.integrable,
    integral_dotProduct_pi_gaussianReal, integral_sum_dotProduct_leafLabel, add_zero]

/-- The covariance of the field `∑ i, √(N (ψ(q(i + 1)) - ψ(q i))) (label i of α)` on the leaves is
`N (ψ(q(α ∧ β)) - ψ(q 0))`. -/
theorem integral_sqrt_mul_leafField_mul {N : ℝ} (hN : 0 ≤ N) {ψ : ℝ → ℝ}
    (hψ : ∀ p < r, ψ (q p) ≤ ψ (q (p + 1))) (α β : Fin r → ℕ) :
    ∫ ℓ, (∑ i : Fin r, √(N * (ψ (q (i + 1)) - ψ (q i))) * leafLabel ℓ α i) *
        ∑ i : Fin r, √(N * (ψ (q (i + 1)) - ψ (q i))) * leafLabel ℓ β i
          ∂labelLaw(fun _ => gaussianReal 0 1) =
      N * (ψ (q (Fin.prefixOverlap α β)) - ψ (q 0)) := by
  refine (integral_leafField_mul (fun p => √(N * (ψ (q (p + 1)) - ψ (q p)))) α β).trans ?_
  rw [← sum_ite_lt_prefixOverlap_sub ψ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_ite, mul_zero, Real.sq_sqrt (mul_nonneg hN (sub_nonneg.2 (hψ i i.isLt)))]

/-- The sum over the spins with a field `h` at the sites: `∑_σ exp` of a linear form in `σ` is the
exponential of a sum of `log 2 cosh` over the sites. -/
theorem sum_exp_siteField_add {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ℝ) (b : ℕ → ℝ)
    (h y : ι → ℝ) (ℓ : Fin r → ι → ℝ) :
    ∑ σ : ι → ℤˣ, Real.exp ((a • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ y +
        ∑ i : Fin r, (b i • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ ℓ i + ∑ k, h k * ((σ k : ℤ) : ℝ)) =
      Real.exp (∑ k, Real.log (2 * Real.cosh (a * y k + ∑ i : Fin r, b i * ℓ i k + h k))) := by
  rw [Real.exp_sum, Finset.prod_congr rfl fun k _ =>
    Real.exp_log (mul_pos two_pos (Real.cosh_pos (a * y k + ∑ i : Fin r, b i * ℓ i k + h k))),
    ← Real.sum_exp_sum_units_mul_eq_prod]
  refine Finset.sum_congr rfl fun σ _ => congrArg Real.exp ?_
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  exact congrArg₂ _ (congrArg₂ _ (Finset.sum_congr rfl fun _ _ => by ring)
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring))
      (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

/-- The sum over the spins without a field at the sites. -/
theorem sum_exp_siteField {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ℝ) (b : ℕ → ℝ)
    (y : ι → ℝ) (ℓ : Fin r → ι → ℝ) :
    ∑ σ : ι → ℤˣ, Real.exp ((a • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ y +
        ∑ i : Fin r, (b i • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ ℓ i) =
      Real.exp (∑ k, Real.log (2 * Real.cosh (a * y k + ∑ i : Fin r, b i * ℓ i k))) := by
  simpa only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] using
    sum_exp_siteField_add a b 0 y ℓ

/-- **The end point with independent spins and a field** `h` at the sites. The energy is linear in
the spins, and the external field at every site is the sum of `h k` and of an independent copy of
the same Gaussian field on the leaves of a Ruelle cascade. The free energy is a sum over the sites
of values of the recursion with the terminal functions `y ↦ log (2 cosh (y + h k))`. -/
theorem integral_log_tsum_cascadeWeight_mul_sum_exp_siteField_add {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ℝ) (b : ℕ → ℝ) (h : ι → ℝ) :
    Integrable (fun u => ∫ z, Real.log (∑' α, cascadeWeight(r, u; α) * ∑ σ : ι → ℤˣ, Real.exp
        ((a • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ z.1 +
          ∑ i : Fin r, (b i • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ leafLabel z.2 α i +
            ∑ k, h k * ((σ k : ℤ) : ℝ)))
            ∂(γ[ι].prod labelLaw(fun _ => γ[ι]))) cascadeLaw(ζ) ∧
      ∫ u, ∫ z, Real.log (∑' α, cascadeWeight(r, u; α) * ∑ σ : ι → ℤˣ, Real.exp
        ((a • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ z.1 +
          ∑ i : Fin r, (b i • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ leafLabel z.2 α i +
            ∑ k, h k * ((σ k : ℤ) : ℝ)))
            ∂(γ[ι].prod labelLaw(fun _ => γ[ι])) ∂cascadeLaw(ζ) =
        ∑ k, ∫ x, parisiRecursion (fun y => Real.log (2 * Real.cosh (y + h k))) r ζ b (a * x)
          ∂gaussianReal 0 1 := by
  have hf (k : ι) := Real.lipschitzWith_log_two_mul_cosh_add (h k)
  have hJ (k : ι) : Integrable (fun x => parisiRecursion
      (fun y => Real.log (2 * Real.cosh (y + h k))) r ζ b (a * x)) (gaussianReal 0 1) :=
    (lipschitzWith_parisiRecursion (hf k) r ζ b).integrable_comp
      (((memLp_id_gaussianReal 1).integrable le_rfl).const_mul _)
  have key := integral_log_tsum_cascadeWeight_mul_exp_root (π := γ[ι])
    (Λ := labelLaw(fun _ => γ[ι])) hζ0 hζ1 hmono
    (F := fun α ℓ y => ∑ k, Real.log (2 * Real.cosh (a * y k +
      ∑ i : Fin r, b i * leafLabel ℓ α i k + h k)))
    (fun α => by simp only [leafLabel_def]; fun_prop)
    (fun α ℓ y => Finset.sum_nonneg fun k _ =>
      (abs_nonneg _).trans (Real.abs_le_log_two_mul_cosh _))
    (integrable_sum_comp_eval hJ)
    fun y => integral_log_tsum_cascadeWeight_mul_exp_sum hζ0 hζ1 hmono hf b HasLaw.id
      fun k => a * y k
  simp only [sum_exp_siteField_add]
  refine ⟨key.1.integral_prod_prod_swap.1, key.1.integral_prod_prod_swap.2.symm.trans
    (key.2.trans ?_)⟩
  exact (integral_finsetSum _ fun k _ => integrable_comp_eval (hJ k)).trans
    (Finset.sum_congr rfl fun k _ => integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1)
      (i := k) (hJ k).aestronglyMeasurable)

/-- **The end point with independent spins** (Panchenko, Eq. (2.60)).  If the energy is linear in
the spins and the external field at every site is an independent copy of the same Gaussian field on
the leaves of a Ruelle cascade, then the free energy is the number of sites times the first term of
the Parisi functional. -/
theorem integral_log_tsum_cascadeWeight_mul_sum_exp_siteField {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ℝ) (b : ℕ → ℝ) :
    Integrable (fun u => ∫ z, Real.log (∑' α, cascadeWeight(r, u; α) * ∑ σ : ι → ℤˣ, Real.exp
        ((a • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ z.1 +
          ∑ i : Fin r, (b i • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ leafLabel z.2 α i))
            ∂(γ[ι].prod labelLaw(fun _ => γ[ι]))) cascadeLaw(ζ) ∧
      ∫ u, ∫ z, Real.log (∑' α, cascadeWeight(r, u; α) * ∑ σ : ι → ℤˣ, Real.exp
        ((a • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ z.1 +
          ∑ i : Fin r, (b i • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ leafLabel z.2 α i))
            ∂(γ[ι].prod labelLaw(fun _ => γ[ι])) ∂cascadeLaw(ζ) =
        Fintype.card ι * ∫ x, parisiRecursion (fun y => Real.log (2 * Real.cosh y)) r ζ b (a * x)
          ∂gaussianReal 0 1 := by
  simpa only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] using
      integral_log_tsum_cascadeWeight_mul_sum_exp_siteField_add hζ0 hζ1 hmono (ι := ι) a b 0

universe z

/-- Guerra's interpolation for spins and for the leaves of a tree with fixed positive weights: the
special case of `exists_forall_integral_log_sum_exp_add_integral_log_tsum_le` in which the overlap
of two leaves is `q(α ∧ β)`. -/
theorem exists_forall_integral_log_sum_exp_add_le_leafField {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ {r : ℕ} {q : ℕ → ℝ}, MonotoneOn q (Set.Iic r) → q 0 = 0 → q r = 1 →
      ∀ {ξ ξ' : ℝ → ℝ} {L : ℝ}, (∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
        ξ b + ξ' b * (a - b) ≤ ξ a) → ξ 0 = 0 → 0 ≤ ξ' 0 → 0 ≤ L →
      (∀ x ∈ Set.Icc (-1 : ℝ) 0, -ξ x ≤ L * -x) →
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι] {Ω : Type z} [MeasurableSpace Ω]
        {P : Measure Ω} {H : (ι → ℤˣ) → Ω → ℝ}, HasGaussianLaw (fun ω σ => H σ ω) P →
      (∀ σ, ∫ ω, H σ ω ∂P = 0) →
      (∀ σ τ, ∫ ω, H σ ω * H τ ω ∂P = Fintype.card ι * ξ ((Fintype.card ι : ℝ)⁻¹ *
        ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)))) →
      ∀ {w : (Fin r → ℕ) → ℝ}, (∀ α, 0 < w α) → Summable w →
      ∫ ω, Real.log (∑ σ, Real.exp (H σ ω)) ∂P +
        ∫ ℓ, Real.log (∑' α, w α * Real.exp (∑ i : Fin r, √(Fintype.card ι *
          ((q (i + 1) * ξ' (q (i + 1)) - ξ (q (i + 1))) - (q i * ξ' (q i) - ξ (q i)))) *
            leafLabel ℓ α i)) ∂labelLaw(fun _ => gaussianReal 0 1) ≤
      ∫ z, Real.log (∑' α, w α * ∑ σ : ι → ℤˣ, Real.exp
        ((√(ξ' (q 0)) • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ z.1 + ∑ i : Fin r,
          (√(ξ' (q (i + 1)) - ξ' (q i)) • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ leafLabel z.2 α i))
          ∂(γ[ι].prod labelLaw(fun _ => γ[ι])) + Fintype.card ι * L * δ + C := by
  obtain ⟨C, hC⟩ :=
    exists_forall_integral_log_sum_exp_add_integral_log_tsum_le.{u, 0, u, z, 0, u} hδ
  refine ⟨C, fun {r q} hq hq0 hqr {ξ ξ' L} hξ h0 h0' hL hξL {ι} _ _ _ {Ω} _ {P H} hH hH0 hHc w hw0
    hw => ?_⟩
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hqm : ∀ m ≤ r, q m ∈ Set.Icc (0 : ℝ) 1 := fun m hm =>
    ⟨hq0.symm.trans_le (hq (Nat.zero_le r) hm (Nat.zero_le m)),
      (hq hm (le_refl r) hm).trans_eq hqr⟩
  have hξ2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ξ x + ξ' x * (y - x) ≤ ξ y :=
    fun x hx y hy => hξ y hy x hx
  have hW := integral_sqrt_mul_leafField_mul (q := q) hn.le (ψ := fun b => b * ξ' b - ξ b)
    fun p hp => monotoneOn_mul_sub_of_forall_add_mul_sub_le hξ2 (fun x hx => hx.1)
      (hqm p hp.le) (hqm (p + 1) hp) (hq hp.le hp p.le_succ)
  have hX := integral_siteField_mul (ι := ι) (ψ := ξ') (hq0.symm ▸ h0') fun p hp =>
    monotoneOn_of_forall_add_mul_sub_le hξ2 (hqm p hp.le) (hqm (p + 1) hp) (hq hp.le hp p.le_succ)
  simp only [hq0, zero_mul, h0, sub_zero] at hW
  exact hC (fun σ τ p => (dotProduct_prod_inv_sqrt_mul (κ := Fin (p + 1)) hn.le
      (fun i => ((σ i : ℤ) : ℝ)) fun i => ((τ i : ℤ) : ℝ)).trans (by rw [Fintype.card_fin]))
    (c := fun σ p (k : Fin (p + 1) → ι) =>
      ∏ i, (√(Fintype.card ι))⁻¹ * ((σ (k i) : ℤ) : ℝ))
    (R := fun σ τ : ι → ℤˣ => (Fintype.card ι : ℝ)⁻¹ *
      ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)))
    (fun σ => by rw [dotProduct_units_cast_self]; exact inv_mul_cancel₀ hn.ne')
    (Q := fun α β => q (Fin.prefixOverlap α β)) (fun α β => hqm _ (Fin.is_le _))
    (fun α => by rw [Fin.prefixOverlap_self, Fin.val_last, hqr])
    (ξ := ξ) (ξ' := ξ') (θ := fun b => b * ξ' b - ξ b) (by ring) hL
    (fun x hx b hb => mul_sub_sub_le_mul_negPart hξ h0 h0' hξL hx hb) hn.le hH
    (isGaussianProcess_leafField fun p => √(Fintype.card ι *
      ((q (p + 1) * ξ' (q (p + 1)) - ξ (q (p + 1))) - (q p * ξ' (q p) - ξ (q p)))))
    (isGaussianProcess_siteField ξ' fun (σ : ι → ℤˣ) i => ((σ i : ℤ) : ℝ)) hH0
    (integral_leafField fun p => √(Fintype.card ι *
      ((q (p + 1) * ξ' (q (p + 1)) - ξ (q (p + 1))) - (q p * ξ' (q p) - ξ (q p)))))
    (fun x => integral_siteField ξ' (fun i => ((x.1 i : ℤ) : ℝ)) x.2) hHc hW
    (fun x y => (hX _ _ x.2 y.2).trans (by field_simp)) hw0 hw

/-- **Guerra's bound** (Panchenko, Theorem 3.5), for a finite system.  Let `H` be a centered
Gaussian field on the configurations of finitely many spins `σ i = ±1`, with the covariance `|ι|
ξ(R(σ, τ))`, where `R` is the overlap. Then for all parameters `0 < ζ 0 < … < ζ (r - 1) < 1` and `0
= q 0 ≤ … ≤ q r = 1`,

`𝔼 log ∑_σ exp H(σ) ≤ |ι| (𝓟(ζ, q) + L δ) + C`,

where `C` depends only on `δ > 0`. The hypotheses on `ξ` hold if `ξ` is convex on `[0, 1]` with the
derivative `ξ'`, `ξ(0) = 0` and `ξ'(0) ≥ 0`; convexity on `[-1, 0]` is not needed, only the bound
`-ξ(x) ≤ L |x|`.

The proof applies the interpolation for fixed weights to almost every realization of the weights of
the cascade, and then averages over the weights. -/
theorem exists_forall_integral_log_sum_exp_le_parisiFunctional {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ {r : ℕ} {ζ q : ℕ → ℝ}, (∀ p < r, 0 < ζ p) → (∀ p < r, ζ p < 1) →
      StrictMonoOn ζ (Set.Iio r) → MonotoneOn q (Set.Iic r) → q 0 = 0 → q r = 1 →
      ∀ {ξ ξ' : ℝ → ℝ} {L : ℝ}, (∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
        ξ b + ξ' b * (a - b) ≤ ξ a) → ξ 0 = 0 → 0 ≤ ξ' 0 → 0 ≤ L →
      (∀ x ∈ Set.Icc (-1 : ℝ) 0, -ξ x ≤ L * -x) →
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι] {Ω : Type z} [MeasurableSpace Ω]
        {P : Measure Ω} {H : (ι → ℤˣ) → Ω → ℝ}, HasGaussianLaw (fun ω σ => H σ ω) P →
      (∀ σ, ∫ ω, H σ ω ∂P = 0) →
      (∀ σ τ, ∫ ω, H σ ω * H τ ω ∂P = Fintype.card ι * ξ ((Fintype.card ι : ℝ)⁻¹ *
        ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)))) →
      ∫ ω, Real.log (∑ σ, Real.exp (H σ ω)) ∂P ≤
        Fintype.card ι * (parisiFunctional ξ' (fun b => b * ξ' b - ξ b) r ζ q + L * δ) + C := by
  obtain ⟨C, hC⟩ := exists_forall_integral_log_sum_exp_add_le_leafField.{u, z} hδ
  refine ⟨C, fun {r ζ q} hζ0 hζ1 hmono hq hq0 hqr {ξ ξ' L} hξ h0 h0' hL hξL {ι} _ _ _ {Ω} _ {P H}
    hH hH0 hHc => ?_⟩
  have hn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hqm : ∀ m ≤ r, q m ∈ Set.Icc (0 : ℝ) 1 := fun m hm =>
    ⟨hq0.symm.trans_le (hq (Nat.zero_le r) hm (Nat.zero_le m)),
      (hq hm (le_refl r) hm).trans_eq hqr⟩
  have hstep := fun p (hp : p < r) => monotoneOn_mul_sub_of_forall_add_mul_sub_le
    (fun x hx y hy => hξ y hy x hx) (fun x hx => hx.1) (hqm p hp.le) (hqm (p + 1) hp)
      (hq hp.le hp p.le_succ)
  have hA := (ae_cascadeWeight_pos_and_hasSum hζ0 hζ1 hmono HasLaw.id).mono fun u hu =>
    hC hq hq0 hqr hξ h0 h0' hL hξL hH hH0 hHc hu.1 hu.2.summable
  have h2 := integral_log_tsum_cascadeWeight_mul_exp_linear hζ0 hζ1 hmono
    (c := fun p => Fintype.card ι *
      ((q (p + 1) * ξ' (q (p + 1)) - ξ (q (p + 1))) - (q p * ξ' (q p) - ξ (q p))))
    (fun p hp => mul_nonneg hn (sub_nonneg.2 (hstep p hp)))
    (HasLaw.id (μ := cascadeLaw(ζ).prod labelLaw(fun _ => gaussianReal 0 1)))
  simp only [mul_left_comm (ζ _), ← Finset.mul_sum] at h2
  have h3 := integral_log_tsum_cascadeWeight_mul_sum_exp_siteField hζ0 hζ1 hmono (ι := ι)
    (√(ξ' (q 0))) fun p => √(ξ' (q (p + 1)) - ξ' (q p))
  have h := integral_mono_ae ((integrable_const _).add h2.1.integral_prod_left)
    ((h3.1.add (integrable_const _)).add (integrable_const _)) hA
  rw [integral_add' (integrable_const _) h2.1.integral_prod_left,
    integral_add' (h3.1.add (integrable_const _)) (integrable_const _),
    integral_add' h3.1 (integrable_const _)] at h
  simp only [(integral_prod _ h2.1).symm.trans h2.2, h3.2, integral_const, probReal_univ,
    one_smul] at h
  rw [parisiFunctional]
  linarith

/-- **Guerra's bound for large systems,** uniformly in all the parameters: for every `ε > 0` there
is a size `N₀`, which depends only on `ε` and on `L`, such that `|ι|⁻¹ 𝔼 log ∑_σ exp H(σ) ≤ 𝓟(ζ, q)
+ ε` for all systems with at least `N₀` spins. -/
theorem exists_forall_inv_card_mul_integral_log_sum_exp_le_parisiFunctional_add {ε L : ℝ}
    (hε : 0 < ε) (hL : 0 ≤ L) :
    ∃ N₀ : ℕ, ∀ {r : ℕ} {ζ q : ℕ → ℝ}, (∀ p < r, 0 < ζ p) → (∀ p < r, ζ p < 1) →
      StrictMonoOn ζ (Set.Iio r) → MonotoneOn q (Set.Iic r) → q 0 = 0 → q r = 1 →
      ∀ {ξ ξ' : ℝ → ℝ}, (∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
        ξ b + ξ' b * (a - b) ≤ ξ a) → ξ 0 = 0 → 0 ≤ ξ' 0 →
      (∀ x ∈ Set.Icc (-1 : ℝ) 0, -ξ x ≤ L * -x) →
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι], N₀ ≤ Fintype.card ι →
      ∀ {Ω : Type z} [MeasurableSpace Ω] {P : Measure Ω} {H : (ι → ℤˣ) → Ω → ℝ},
        HasGaussianLaw (fun ω σ => H σ ω) P →
      (∀ σ, ∫ ω, H σ ω ∂P = 0) →
      (∀ σ τ, ∫ ω, H σ ω * H τ ω ∂P = Fintype.card ι * ξ ((Fintype.card ι : ℝ)⁻¹ *
        ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)))) →
      (Fintype.card ι : ℝ)⁻¹ * ∫ ω, Real.log (∑ σ, Real.exp (H σ ω)) ∂P ≤
        parisiFunctional ξ' (fun b => b * ξ' b - ξ b) r ζ q + ε := by
  obtain ⟨C, hC⟩ := exists_forall_integral_log_sum_exp_le_parisiFunctional.{u, z}
    (δ := ε / (2 * (L + 1))) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨N₀ + 1, fun {r ζ q} hζ0 hζ1 hmono hq hq0 hqr {ξ ξ'} hξ h0 h0' hξL {ι} _ _ hι {Ω} _
    {P H} hH hH0 hHc => ?_⟩
  have hn0 : 0 < Fintype.card ι := N₀.succ_pos.trans_le hι
  have : Nonempty ι := Fintype.card_pos_iff.1 hn0
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hn0
  have hNn : (N₀ : ℝ) ≤ Fintype.card ι := Nat.cast_le.2 (N₀.le_succ.trans hι)
  have h1 : C ≤ Fintype.card ι * (ε / 2) := by
    have := (div_lt_iff₀ hε).1 (hN₀.trans_le hNn)
    linarith
  have h2 : L * (ε / (2 * (L + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  rw [inv_mul_le_iff₀ hn]
  refine (hC hζ0 hζ1 hmono hq hq0 hqr hξ h0 h0' hL hξL hH hH0 hHc).trans ?_
  have := mul_le_mul_of_nonneg_left h2 hn.le
  linarith

/-- **Theorem 3.5 (Guerra's bound), Eq. (3.44).**  Let `H N` be centered Gaussian Hamiltonians on
`{-1, 1}^N` with the covariance `N ξ(R)`. Then the upper limit of the free energies
`N⁻¹ 𝔼 log ∑_σ exp H_N(σ)` is at most the Parisi functional, for every choice of its parameters. -/
theorem limsup_inv_mul_integral_log_sum_exp_le_parisiFunctional {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    (hq : MonotoneOn q (Set.Iic r)) (hq0 : q 0 = 0) (hqr : q r = 1) {ξ ξ' : ℝ → ℝ} {L : ℝ}
    (hξ : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, ξ b + ξ' b * (a - b) ≤ ξ a)
    (h0 : ξ 0 = 0) (h0' : 0 ≤ ξ' 0) (hξL : ∀ x ∈ Set.Icc (-1 : ℝ) 0, -ξ x ≤ L * -x)
    {Ω : ℕ → Type z} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)}
    {H : ∀ N, Ω N → (Fin N → ℤˣ) → ℝ} (hG : ∀ N, 0 < N → HasGaussianLaw (fun ω σ => H N ω σ) (μ N))
    (hH0 : ∀ N, 0 < N → ∀ σ, ∫ ω, H N ω σ ∂μ N = 0)
    (hcov : ∀ N, 0 < N → ∀ σ τ, ∫ ω, H N ω σ * H N ω τ ∂μ N =
      N * ξ ((N : ℝ)⁻¹ * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)))) :
    limsup (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω, Real.log (∑ σ, Real.exp (H N ω σ)) ∂μ N) atTop ≤
      parisiFunctional ξ' (fun b => b * ξ' b - ξ b) r ζ q := by
  have hL : ∀ x ∈ Set.Icc (-1 : ℝ) 0, -ξ x ≤ |L| * -x := fun x hx =>
    (hξL x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self L) (neg_nonneg.2 hx.2))
  have hlow : ∀ N : ℕ, 0 < N →
      0 ≤ (N : ℝ)⁻¹ * ∫ ω, Real.log (∑ σ, Real.exp (H N ω σ)) ∂μ N := fun N hN => by
    have := (hG N hN).isProbabilityMeasure
    refine mul_nonneg (by positivity) (le_trans ?_ (log_sum_exp_integral_le
      fun σ => ((hG N hN).eval σ).integrable))
    simp only [hH0 N hN, Real.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact Real.log_natCast_nonneg _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N₀, hN₀⟩ := exists_forall_inv_card_mul_integral_log_sum_exp_le_parisiFunctional_add.{0, z}
    hε (abs_nonneg L)
  refine limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _
    ((eventually_gt_atTop 0).mono hlow)) ?_
  filter_upwards [eventually_ge_atTop N₀, eventually_gt_atTop 0] with N hN hN0
  have h := hN₀ hζ0 hζ1 hmono hq hq0 hqr hξ h0 h0' hL (ι := Fin N)
    (by rwa [Fintype.card_fin]) (H := fun σ ω => H N ω σ) (hG N hN0) (hH0 N hN0)
  simp only [Fintype.card_fin] at h
  exact h (hcov N hN0)

end Model

end SpinGlasses

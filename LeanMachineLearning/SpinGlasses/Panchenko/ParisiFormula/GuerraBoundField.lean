/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.BoundedSupportingSlope
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogCoshShift
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.GuerraBound
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.MeanParisiFunctional
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiFunctionalOfLaw
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.WeightedSetInterpolation
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.LeafField
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.TruncatedCascadeWeight

/-!
# Guerra's bound with an external field, for every number of spins

Let `H` be a centered Gaussian energy on the configurations of `N` spins with the covariance
`N ξ(R)` up to a constant, where `R` is the overlap, and let `h i` be a field at the site `i`.
Suppose that every tangent of `ξ` at a point of `[0, 1]` lies below the graph of `ξ` on `[-1, 1]`.
This holds for the Sherrington-Kirkpatrick model and for every convex `ξ`. Then the mean free energy
is at most the mean over the sites of the Parisi functional with the terminal function
`x ↦ log (2 cosh (x + h i))`, for every number of spins and for every law on `[0, 1]` as the order
parameter. There is no error term.

`GuerraBound.lean` contains the bound without a field for functions `ξ` that satisfy the condition
only on `[0, 1]`. There the bound has an error term that is small for large systems.

If the fields at the sites are independent with an integrable law `ν`, then the bound is the mean of
the Parisi functional over `ν`. A point mass `ν` is a constant field, and a Gaussian law `ν` is a
Gaussian field.

## Main results

* `SpinGlasses.integral_log_sum_exp_add_field_le_sum_parisiFunctionalOfLaw`: a field `h i` at every
  site.
* `SpinGlasses.inv_mul_integral_log_sum_exp_add_random_field_le`: independent random fields.

## References

* [F. Guerra, *Broken replica symmetry bounds in the mean field spin glass model*,
  Comm. Math. Phys. 233, 2003].
* [M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II], Theorem 13.2.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix

namespace SpinGlasses

/-- The law of a family of independent standard Gaussian variables. -/
local notation "γ[" ι "]" => Measure.pi fun _ : ι => gaussianReal 0 1

variable {ξ ξ' : ℝ → ℝ} {r : ℕ} {ζ q : ℕ → ℝ} {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
  [Nonempty ι] [MeasurableSpace Ω] {P : Measure Ω} {H : (ι → ℤˣ) → Ω → ℝ}

/-- The interpolation for fixed positive weights of the leaves, with a field at the sites. -/
private theorem integral_log_sum_exp_add_field_add_le_leafField
    (hξ : ∀ a ∈ Set.Icc (-1 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, ξ b + ξ' b * (a - b) ≤ ξ a)
    (h0' : 0 ≤ ξ' 0) (hq : MonotoneOn q (Set.Iic r)) (hq0 : q 0 = 0) (hqr : q r = 1)
    (hH : HasGaussianLaw (fun ω σ => H σ ω) P) (hH0 : ∀ σ, ∫ ω, H σ ω ∂P = 0)
    (hHc : ∀ σ τ, ∫ ω, H σ ω * H σ ω ∂P - ∫ ω, H σ ω * H τ ω ∂P =
      Fintype.card ι * (ξ 1 - ξ ((Fintype.card ι : ℝ)⁻¹ *
        ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ))))) (h : ι → ℝ)
    {w : (Fin r → ℕ) → ℝ} (hw0 : ∀ α, 0 < w α) (hw : Summable w) :
    ∫ ω, Real.log (∑ σ, Real.exp (H σ ω + ∑ k, h k * ((σ k : ℤ) : ℝ))) ∂P +
        ∫ ℓ, Real.log (∑' α, w α * Real.exp (∑ i : Fin r, √(Fintype.card ι *
          ((q (i + 1) * ξ' (q (i + 1)) - ξ (q (i + 1))) - (q i * ξ' (q i) - ξ (q i)))) *
            leafLabel ℓ α i)) ∂labelLaw(fun _ => gaussianReal 0 1) ≤
      ∫ z, Real.log (∑' α, w α * ∑ σ : ι → ℤˣ, Real.exp
        ((√(ξ' (q 0)) • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ z.1 + ∑ i : Fin r,
          (√(ξ' (q (i + 1)) - ξ' (q i)) • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ leafLabel z.2 α i +
            ∑ k, h k * ((σ k : ℤ) : ℝ))) ∂(γ[ι].prod labelLaw(fun _ => γ[ι])) := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hqm : ∀ m ≤ r, q m ∈ Set.Icc (0 : ℝ) 1 := fun m hm =>
    ⟨hq0.symm.trans_le (hq (Nat.zero_le r) hm (Nat.zero_le m)),
      (hq hm (le_refl r) hm).trans_eq hqr⟩
  have hξ2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ξ x + ξ' x * (y - x) ≤ ξ y :=
    fun x hx y hy => hξ y ⟨by linarith [hy.1], hy.2⟩ x hx
  have hW := integral_sqrt_mul_leafField_mul (q := q) hn.le (ψ := fun b => b * ξ' b - ξ b)
    fun p hp => monotoneOn_mul_sub_of_forall_add_mul_sub_le hξ2 (fun x hx => hx.1)
      (hqm p hp.le) (hqm (p + 1) hp) (hq hp.le hp p.le_succ)
  have hX := integral_siteField_mul (ι := ι) (ψ := ξ') (hq0.symm ▸ h0') fun p hp =>
    monotoneOn_of_forall_add_mul_sub_le hξ2 (hqm p hp.le) (hqm (p + 1) hp) (hq hp.le hp p.le_succ)
  have hlast (α : Fin r → ℕ) : q (Fin.prefixOverlap α α) = 1 := by
    rw [Fin.prefixOverlap_self, Fin.val_last, hqr]
  have hself (σ : ι → ℤˣ) : (fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((σ i : ℤ) : ℝ)) =
      Fintype.card ι := dotProduct_units_cast_self σ
  have key := integral_log_sum_exp_add_integral_log_tsum_le_of_covariance (δ := 0)
    (v := max (Fintype.card ι * ((1 * ξ' 1 - ξ 1) - (q 0 * ξ' (q 0) - ξ (q 0))))
      (Fintype.card ι * ξ' 1)) hH
    (isGaussianProcess_leafField fun p => √(Fintype.card ι *
      ((q (p + 1) * ξ' (q (p + 1)) - ξ (q (p + 1))) - (q p * ξ' (q p) - ξ (q p)))))
    (isGaussianProcess_siteField ξ' fun (σ : ι → ℤˣ) i => ((σ i : ℤ) : ℝ)) hH0
    (integral_leafField fun p => √(Fintype.card ι *
      ((q (p + 1) * ξ' (q (p + 1)) - ξ (q (p + 1))) - (q p * ξ' (q p) - ξ (q p)))))
    (fun x => integral_siteField ξ' (fun i => ((x.1 i : ℤ) : ℝ)) x.2)
    (fun α => by simp only [sq]; rw [hW, hlast]; exact le_max_left _ _)
    (fun x => by simp only [sq]; rw [hX, hlast, hself]; exact le_max_right _ _)
    (fun x y => by
      set R := (fun i => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((y.1 i : ℤ) : ℝ)
      have hR : (Fintype.card ι : ℝ)⁻¹ * R ∈ Set.Icc (-1 : ℝ) 1 :=
        abs_le.1 (abs_inv_mul_units_dotProduct_le_one le_rfl x.1 y.1)
      have h1 := mul_le_mul_of_nonneg_left
        (hξ _ hR _ (hqm _ (Fin.is_le (Fin.prefixOverlap x.2 y.2)))) hn.le
      have h2 := hHc x.1 y.1
      simp only [hW, hX, hlast, hself]
      have h3 : (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ)⁻¹ * R) = R :=
        mul_inv_cancel_left₀ hn.ne' R
      linear_combination h1 + h2 - ξ' (q (Fin.prefixOverlap x.2 y.2)) * h3)
    (fun σ => ∑ k, h k * ((σ k : ℤ) : ℝ)) hw0 hw
  simpa only [zero_div, add_zero] using key

/-- **Guerra's bound with a field for a discrete order parameter.** -/
private theorem integral_log_sum_exp_add_field_le_sum
    (hξ : ∀ a ∈ Set.Icc (-1 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, ξ b + ξ' b * (a - b) ≤ ξ a)
    (h0' : 0 ≤ ξ' 0) (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) (hq : MonotoneOn q (Set.Iic r)) (hq0 : q 0 = 0)
    (hqr : q r = 1) (hH : HasGaussianLaw (fun ω σ => H σ ω) P) (hH0 : ∀ σ, ∫ ω, H σ ω ∂P = 0)
    (hHc : ∀ σ τ, ∫ ω, H σ ω * H σ ω ∂P - ∫ ω, H σ ω * H τ ω ∂P =
      Fintype.card ι * (ξ 1 - ξ ((Fintype.card ι : ℝ)⁻¹ *
        ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ))))) (h : ι → ℝ) :
    ∫ ω, Real.log (∑ σ, Real.exp (H σ ω + ∑ k, h k * ((σ k : ℤ) : ℝ))) ∂P ≤
      ∑ k, (∫ x, parisiRecursion (fun y => Real.log (2 * Real.cosh (y + h k))) r ζ
          (fun p => √(ξ' (q (p + 1)) - ξ' (q p))) (√(ξ' (q 0)) * x) ∂gaussianReal 0 1 -
        (∑ p ∈ Finset.range r, ζ p *
          ((q (p + 1) * ξ' (q (p + 1)) - ξ (q (p + 1))) - (q p * ξ' (q p) - ξ (q p)))) / 2) := by
  have hn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hqm : ∀ m ≤ r, q m ∈ Set.Icc (0 : ℝ) 1 := fun m hm =>
    ⟨hq0.symm.trans_le (hq (Nat.zero_le r) hm (Nat.zero_le m)),
      (hq hm (le_refl r) hm).trans_eq hqr⟩
  have hξ2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ξ x + ξ' x * (y - x) ≤ ξ y :=
    fun x hx y hy => hξ y ⟨by linarith [hy.1], hy.2⟩ x hx
  have hstep := fun p (hp : p < r) => monotoneOn_mul_sub_of_forall_add_mul_sub_le hξ2
    (fun x hx => hx.1) (hqm p hp.le) (hqm (p + 1) hp) (hq hp.le hp p.le_succ)
  have hA := (ae_cascadeWeight_pos_and_hasSum hζ0 hζ1 hmono HasLaw.id).mono fun u hu =>
    integral_log_sum_exp_add_field_add_le_leafField hξ h0' hq hq0 hqr hH hH0 hHc h hu.1
      hu.2.summable
  have h2 := integral_log_tsum_cascadeWeight_mul_exp_linear hζ0 hζ1 hmono
    (c := fun p => Fintype.card ι *
      ((q (p + 1) * ξ' (q (p + 1)) - ξ (q (p + 1))) - (q p * ξ' (q p) - ξ (q p))))
    (fun p hp => mul_nonneg hn (sub_nonneg.2 (hstep p hp)))
    (HasLaw.id (μ := cascadeLaw(ζ).prod labelLaw(fun _ => gaussianReal 0 1)))
  simp only [mul_left_comm (ζ _), ← Finset.mul_sum] at h2
  have h3 := integral_log_tsum_cascadeWeight_mul_sum_exp_siteField_add hζ0 hζ1 hmono (ι := ι)
    (√(ξ' (q 0))) (fun p => √(ξ' (q (p + 1)) - ξ' (q p))) h
  have h4 := integral_mono_ae ((integrable_const _).add h2.1.integral_prod_left) h3.1 hA
  rw [integral_add' (integrable_const _) h2.1.integral_prod_left, ← integral_prod _ h2.1, h2.2,
    h3.2] at h4
  simp only [integral_const, probReal_univ, one_smul] at h4
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

/-- **Guerra's bound with an external field, for every number of spins.** Let `H` be a centered
Gaussian field on the configurations of finitely many spins `σ i = ±1`, with
`𝔼 H(σ)² - 𝔼 H(σ) H(τ) = |ι| (ξ(1) - ξ(R(σ, τ)))` for the overlap `R`. Suppose that the tangents of
`ξ` at the points of `[0, 1]` lie below the graph of `ξ` on `[-1, 1]`. Then for every field `h` and
for every law `μ` on `[0, 1]`,

`𝔼 log ∑_σ exp (H(σ) + ∑ i, h i σ i) ≤ ∑ i, 𝓟_{h i}(μ)`,

where `𝓟_{h i}` is the Parisi functional with the terminal function `x ↦ log (2 cosh (x + h i))`. -/
theorem integral_log_sum_exp_add_field_le_sum_parisiFunctionalOfLaw
    (hξ : ∀ a ∈ Set.Icc (-1 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, ξ b + ξ' b * (a - b) ≤ ξ a)
    (h0' : 0 ≤ ξ' 0) (hc : ContinuousOn ξ (Set.Icc 0 1)) (hc' : ContinuousOn ξ' (Set.Icc 0 1))
    (hH : HasGaussianLaw (fun ω σ => H σ ω) P) (hH0 : ∀ σ, ∫ ω, H σ ω ∂P = 0)
    (hHc : ∀ σ τ, ∫ ω, H σ ω * H σ ω ∂P - ∫ ω, H σ ω * H τ ω ∂P =
      Fintype.card ι * (ξ 1 - ξ ((Fintype.card ι : ℝ)⁻¹ *
        ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ))))) (h : ι → ℝ)
    (μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) :
    ∫ ω, Real.log (∑ σ, Real.exp (H σ ω + ∑ k, h k * ((σ k : ℤ) : ℝ))) ∂P ≤
      ∑ k, parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh (x + h k))) ξ'
        (fun x => x * ξ' x - ξ x) μ := by
  have hf (k : ι) := Real.lipschitzWith_log_two_mul_cosh_add (h k)
  have hm : MonotoneOn ξ' (Set.Icc 0 1) := monotoneOn_of_forall_add_mul_sub_le
    fun x hx y hy => hξ y ⟨by linarith [hy.1], hy.2⟩ x hx
  have hθ : ContinuousOn (fun x => x * ξ' x - ξ x) (Set.Icc 0 1) := (continuousOn_id.mul hc').sub hc
  obtain ⟨μ', hμ', h'⟩ := exists_tendsto_discrete_order_parameter μ
  refine ge_of_tendsto' (tendsto_finsetSum _ fun k _ => ((continuous_parisiFunctionalOfLaw
    (hf k).continuous.measurable (hf k).isBigO_one_add_abs hc' hθ hm h0').tendsto μ).comp hμ')
      fun n => ?_
  obtain ⟨r, ζ, q, hζ0, hζ1, hmono, hq, hq0, hqr, h01⟩ := h' n
  refine (integral_log_sum_exp_add_field_le_sum hξ h0' hζ0 hζ1 hmono hq.monotoneOn hq0 hqr hH hH0
    hHc h).trans_eq (Finset.sum_congr rfl fun k _ => ?_)
  exact (parisiFunctionalOfLaw_eq_integral_parisiRecursion_sub (hf k) hm h0' hθ hζ0 hζ1 hmono
    hq.monotoneOn hq0 hqr h01).symm

/-- The terminal functions `x ↦ log (2 cosh (x + y))` depend measurably on the field `y`. -/
theorem measurable_uncurry_log_two_mul_cosh_add :
    Measurable (Function.uncurry fun y x : ℝ => Real.log (2 * Real.cosh (x + y))) :=
  (Real.continuous_log_two_mul_cosh.comp (continuous_snd.add continuous_fst)).measurable

/-- **Guerra's bound with a random external field, for every number of spins.** Let the fields at
the sites be independent of each other and of `H`, with a law `ν` that has a finite first moment.
Then for every law `μ` on `[0, 1]` the mean free energy per spin is at most `∫ y, 𝓟_y(μ) ∂ν`, where
`𝓟_y` is the Parisi functional with the terminal function `x ↦ log (2 cosh (x + y))`. For a constant
field take a point mass `ν`. -/
theorem inv_mul_integral_log_sum_exp_add_random_field_le
    (hξ : ∀ a ∈ Set.Icc (-1 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, ξ b + ξ' b * (a - b) ≤ ξ a)
    (h0' : 0 ≤ ξ' 0) (hc : ContinuousOn ξ (Set.Icc 0 1)) (hc' : ContinuousOn ξ' (Set.Icc 0 1))
    (hH : HasGaussianLaw (fun ω σ => H σ ω) P) (hH0 : ∀ σ, ∫ ω, H σ ω ∂P = 0)
    (hHc : ∀ σ τ, ∫ ω, H σ ω * H σ ω ∂P - ∫ ω, H σ ω * H τ ω ∂P =
      Fintype.card ι * (ξ 1 - ξ ((Fintype.card ι : ℝ)⁻¹ *
        ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)))))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : Integrable (fun y => y) ν)
    (μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) :
    (Fintype.card ι : ℝ)⁻¹ * ∫ ω : (ι → ℝ) × Ω, Real.log (∑ σ, Real.exp (H σ ω.2 +
        ∑ k, ω.1 k * ((σ k : ℤ) : ℝ))) ∂((Measure.pi fun _ : ι => ν).prod P) ≤
      ∫ y, parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh (x + y))) ξ'
        (fun x => x * ξ' x - ξ x) μ ∂ν := by
  have := hH.isProbabilityMeasure
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hzm : MonotoneOn ξ' (Set.Icc 0 1) := monotoneOn_of_forall_add_mul_sub_le
    fun x hx y hy => hξ y ⟨by linarith [hy.1], hy.2⟩ x hx
  have hθ : ContinuousOn (fun x => x * ξ' x - ξ x) (Set.Icc 0 1) :=
    (continuousOn_id.mul hc').sub hc
  have h0 (σ : ι → ℤˣ) : Integrable (fun h : ι → ℝ => ∑ k, h k * ((σ k : ℤ) : ℝ))
      (Measure.pi fun _ : ι => ν) :=
    integrable_sum_comp_eval fun k => hν.mul_const _
  have h1 : Integrable (fun ω : (ι → ℝ) × Ω => Real.log (∑ σ, Real.exp (H σ ω.2 +
      ∑ k, ω.1 k * ((σ k : ℤ) : ℝ)))) ((Measure.pi fun _ : ι => ν).prod P) :=
    integrable_log_sum_exp fun σ => ((hH.eval σ).integrable.comp_snd _).add ((h0 σ).comp_fst _)
  have h2 := integrable_parisiFunctionalOfLaw_left measurable_uncurry_log_two_mul_cosh_add
    (by simpa using integrable_log_two_mul_cosh_add hν 0) Real.lipschitzWith_log_two_mul_cosh_add
      hzm h0' hθ (μ : Measure (Set.Icc (0 : ℝ) 1))
  rw [inv_mul_le_iff₀ hn, integral_prod _ h1, ← integral_pi_sum_eval ν _ h2]
  exact integral_mono h1.integral_prod_left
    (integrable_sum_comp_eval fun _ => h2) fun h =>
      integral_log_sum_exp_add_field_le_sum_parisiFunctionalOfLaw hξ h0' hc hc' hH hH0 hHc h μ

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogCoshShift
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.SqSub
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.GuerraBoundField
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ReplicaSymmetricOrderParameter
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConstantPathConvexity
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldFunctionalVariation

/-!
# Mixed `p`-spin models with a field: instability of the replica-symmetric value

Let the energy of `N` spins have the covariance `N ξ(R)`, and let the fields `h i` at the sites be
independent with the law `ν`. Let `q` solve the replica-symmetric equation
`q = 𝔼 tanh² (√ξ'(q) z + h)`. If the number `α = ξ''(q) 𝔼 (1 - tanh² (√ξ'(q) z + h))²` is larger
than `1`, then the mean free energy per spin is at most `L` for every number of spins, with one
number `L` that is smaller than the replica-symmetric value

`log 2 + 𝔼 log cosh (√ξ'(q) z + h) + (ξ(1) - ξ(q) - (1 - q) ξ'(q)) / 2`.

For the Sherrington-Kirkpatrick model this is a theorem of Toninelli. The proof is the same for all
these models. The point mass at `q` is not a minimizer of the mean Parisi functional
(`ReplicaSymmetricOrderParameter.lean`), and the functional is an upper bound for every number of
spins (`GuerraBoundField.lean`).

The converse, that `α ≤ 1` implies the replica-symmetric value, is a theorem for the
Sherrington-Kirkpatrick model. It is false for some mixed `p`-spin models.

## Main results

* `SpinGlasses.integral_parisiFunctionalOfLaw_log_cosh_dirac`: the value at a point mass.
* `SpinGlasses.exists_integral_parisiFunctionalOfLaw_log_cosh_lt`: an order parameter with a smaller
  value, if `α > 1`.
* `SpinGlasses.exists_lt_forall_mean_free_energy_le_of_one_lt`: the free energy.

## References

* F. Toninelli, *About the Almeida-Thouless transition line in the Sherrington-Kirkpatrick
  mean-field spin glass model*, Europhys. Lett. 60, 2002.
* [M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II], Theorem 13.3.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix

namespace SpinGlasses

variable {ξ ξ' : ℝ → ℝ} {a q : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-! ### The terminal functions `x ↦ log (2 cosh (x + h))` -/

/-- The first derivative of `x ↦ log (2 cosh (x + h)) + c`. -/
theorem deriv_log_two_mul_cosh_add (h c : ℝ) :
    (deriv fun x => Real.log (2 * Real.cosh (x + h)) + c) = fun x => Real.tanh (x + h) :=
  funext fun x => (((Real.hasDerivAt_log_two_mul_cosh _).comp_add_const x h).add_const c).deriv

/-- The derivative of `x ↦ tanh (x + h)`. -/
theorem deriv_tanh_add (h : ℝ) :
    (deriv fun x => Real.tanh (x + h)) = fun x => 1 - Real.tanh (x + h) ^ 2 :=
  funext fun x => ((Real.hasDerivAt_tanh_one_sub_sq _).comp_add_const x h).deriv

/-- **Gaussian smoothing** with the weight `1` only adds half of the variance to
`x ↦ log (2 cosh (x + h))`. -/
theorem log_integral_exp_log_two_mul_cosh_add (h : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (fun x => Real.log (∫ y, Real.exp (Real.log (2 * Real.cosh (x + √s * y + h)))
      ∂gaussianReal 0 1)) = fun x => Real.log (2 * Real.cosh (x + h)) + s / 2 := by
  funext x
  have h1 := logMeanExp_log_cosh_gaussianReal (x + h) √s
  rw [logMeanExp_one, Real.sq_sqrt hs] at h1
  simp only [Real.exp_log (mul_pos two_pos (Real.cosh_pos _)), Real.exp_log (Real.cosh_pos _),
    integral_const_mul, add_right_comm x] at h1 ⊢
  have h2 : 0 < ∫ y, Real.cosh (x + h + √s * y) ∂gaussianReal 0 1 := by
    rw [show (fun y => Real.cosh (x + h + √s * y)) = fun y => Real.cosh (√s * y + (x + h)) from
      funext fun y => by rw [add_comm], integral_cosh_mul_add_gaussianReal]
    exact mul_pos (Real.exp_pos _) (Real.cosh_pos _)
  rw [Real.log_mul two_ne_zero h2.ne', h1, Real.log_two_mul_cosh, add_assoc]

/-- **The replica-symmetric value of a mixed `p`-spin model with a random field:** it is the value
of the mean Parisi functional at the point mass at `q`. -/
theorem integral_parisiFunctionalOfLaw_log_cosh_dirac (hν : Integrable (fun y => y) ν)
    (hzm : MonotoneOn ξ' (Icc 0 1)) (hz0 : 0 ≤ ξ' 0)
    (hCy : ContinuousOn (fun x => x * ξ' x - ξ x) (Icc 0 1)) (q : Icc (0 : ℝ) 1) :
    ∫ y, parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh (x + y))) ξ'
        (fun x => x * ξ' x - ξ x) (Measure.dirac q) ∂ν =
      Real.log 2 + ∫ p : ℝ × ℝ, Real.log (Real.cosh (√(ξ' q) * p.2 + p.1))
        ∂(ν.prod (gaussianReal 0 1)) + (ξ 1 - ξ q - (1 - q) * ξ' q) / 2 := by
  have hT : 0 ≤ ξ' 1 - ξ' q :=
    sub_nonneg.2 (hzm q.property (right_mem_Icc.2 zero_le_one) q.property.2)
  have hi : Integrable (fun p : ℝ × ℝ => Real.log (Real.cosh (√(ξ' q) * p.2 + p.1)))
      (ν.prod (gaussianReal 0 1)) := by
    have h : Integrable (fun p : ℝ × ℝ => √(ξ' q) * p.2 + p.1) (ν.prod (gaussianReal 0 1)) :=
      ((((memLp_id_gaussianReal 1).integrable le_rfl).const_mul _).comp_snd ν).add
        (hν.comp_fst (gaussianReal 0 1))
    simpa only [pow_one] using integrable_pow_log_cosh_of_integrable_abs_pow (j := 1) h.1
      (by simpa only [pow_one] using h.abs)
  have h1 (y : ℝ) : parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh (x + y))) ξ'
      (fun x => x * ξ' x - ξ x) (Measure.dirac q) =
        ∫ z, Real.log (Real.cosh (√(ξ' q) * z + y)) ∂gaussianReal 0 1 +
          (Real.log 2 + (ξ 1 - ξ q - (1 - q) * ξ' q) / 2) := by
    have hL := Real.lipschitzWith_log_two_mul_cosh_add y
    have hL' : Integrable (fun z => Real.log (Real.cosh (√(ξ' q) * z + y))) (gaussianReal 0 1) :=
      integrable_log_cosh_affine_gaussianReal _ _
    rw [parisiFunctionalOfLaw_dirac hL.continuous.measurable hL.isBigO_one_add_abs hzm hz0 hCy,
      stepPathRecursion_const_eq, parisiRecursion_one_weight_one,
      log_integral_exp_log_two_mul_cosh_add y hT]
    simp only [Real.log_two_mul_cosh, add_right_comm (Real.log 2)]
    rw [integral_add (integrable_const _) hL', integral_const]
    simp only [probReal_univ, one_smul]
    ring
  simp only [h1]
  rw [integral_add hi.integral_prod_left (integrable_const _), integral_prod _ hi, integral_const]
  simp only [probReal_univ, one_smul]
  ring

/-! ### The instability -/

/-- **Toninelli's argument for mixed `p`-spin models with a field.** Let `q` solve
`q = 𝔼 tanh² (√ξ'(q) z + h)`, and let `ξ'` have the right derivative `a` at `q`. If
`a 𝔼 (1 - tanh² (√ξ'(q) z + h))² > 1`, then the mean Parisi functional has a value that is smaller
than the replica-symmetric value. The equation implies `0 ≤ q < 1`. -/
theorem exists_integral_parisiFunctionalOfLaw_log_cosh_lt (hν : Integrable (fun y => y) ν)
    (hzm : MonotoneOn ξ' (Icc 0 1)) (hz0 : 0 ≤ ξ' 0) (hc' : ContinuousOn ξ' (Icc 0 1))
    (hξ : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ξ (ξ' x) (Icc 0 1) x)
    (hξ' : HasDerivWithinAt ξ' a (Icc q 1) q)
    (hfix : ∫ p : ℝ × ℝ, Real.tanh (√(ξ' q) * p.2 + p.1) ^ 2 ∂(ν.prod (gaussianReal 0 1)) = q)
    (hAT : 1 < a * ∫ p : ℝ × ℝ, (1 - Real.tanh (√(ξ' q) * p.2 + p.1) ^ 2) ^ 2
      ∂(ν.prod (gaussianReal 0 1))) :
    ∃ μ : ProbabilityMeasure (Icc (0 : ℝ) 1),
      ∫ y, parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh (x + y))) ξ'
          (fun x => x * ξ' x - ξ x) μ ∂ν <
        Real.log 2 + ∫ p : ℝ × ℝ, Real.log (Real.cosh (√(ξ' q) * p.2 + p.1))
          ∂(ν.prod (gaussianReal 0 1)) + (ξ 1 - ξ q - (1 - q) * ξ' q) / 2 := by
  have hi1 : Integrable (fun p : ℝ × ℝ => Real.tanh (√(ξ' q) * p.2 + p.1) ^ 2)
      (ν.prod (gaussianReal 0 1)) :=
    integrable_tanh_sq (fun p : ℝ × ℝ => √(ξ' q) * p.2 + p.1) (by fun_prop)
  have hi2 : Integrable (fun p : ℝ × ℝ => (1 - Real.tanh (√(ξ' q) * p.2 + p.1) ^ 2) ^ 2)
      (ν.prod (gaussianReal 0 1)) := by
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => (1 - Real.tanh (√(ξ' q) * p.2 + p.1) ^ 2) ^ 2)
        (ν.prod (gaussianReal 0 1)) := ((aestronglyMeasurable_const (b := (1 : ℝ))).sub hi1.1).pow 2
    refine .of_bound (C := 1) hm (ae_of_all _ fun p => ?_)
    have h1 := Real.tanh_sq_lt_one (√(ξ' q) * p.2 + p.1)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (sub_nonneg.2 h1.le) (sub_le_self _ (sq_nonneg _))
  have hq0 : 0 ≤ q := hfix ▸ integral_nonneg fun _ => sq_nonneg _
  have hq1 : q < 1 := by
    rw [← hfix]
    refine (integral_lt_integral_of_ae_lt hi1 (integrable_const 1) (ae_of_all _ fun p =>
      Real.tanh_sq_lt_one _)).trans_eq (by simp)
  have hqm : q ∈ Icc (0 : ℝ) 1 := ⟨hq0, hq1.le⟩
  have hT : 0 ≤ ξ' 1 - ξ' q := sub_nonneg.2 (hzm hqm (right_mem_Icc.2 zero_le_one) hq1.le)
  have hCy : ContinuousOn (fun x => x * ξ' x - ξ x) (Icc 0 1) :=
    (continuousOn_id.mul hc').sub fun x hx => (hξ x hx).continuousWithinAt
  have ha : 0 < a := pos_of_mul_pos_left (zero_lt_one.trans hAT)
    (integral_nonneg fun _ => sq_nonneg _)
  have hb (y : ℝ) := log_cosh_add_add_const_derivative_bounds y (Real.log 2)
  simp only [add_comm _ (Real.log 2), ← Real.log_two_mul_cosh] at hb
  have hd (y : ℝ) := deriv_log_two_mul_cosh_add y 0
  simp only [add_zero] at hd
  obtain ⟨v, -, hv⟩ := exists_eventually_integral_parisiFunctionalOfLaw_mix_lt_dirac
    measurable_uncurry_log_two_mul_cosh_add (by simpa using integrable_log_two_mul_cosh_add hν 0)
    (fun y => (hb y).1) (fun y => (hb y).2.1) (fun y => (hb y).2.2.1) (fun y => (hb y).2.2.2)
    (fun y => by
      rw [hd, deriv_tanh_add]
      exact continuous_const.sub ((Real.continuous_tanh.comp (continuous_add_const y)).pow 2))
    hzm hz0 hCy ⟨q, hqm⟩ hq1
    (fun x hx => (hξ x (Icc_subset_Icc_left hq0 hx)).mono (Icc_subset_Icc_left hq0)) ha hξ'
    (by simp only [log_integral_exp_log_two_mul_cosh_add _ hT, deriv_log_two_mul_cosh_add]
        rwa [integral_prod _ hi1] at hfix)
    (by simp only [log_integral_exp_log_two_mul_cosh_add _ hT, deriv_log_two_mul_cosh_add,
          deriv_tanh_add]
        rwa [integral_prod _ hi2] at hAT)
  obtain ⟨e, he, he0, he1⟩ := (hv.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have : IsProbabilityMeasure (ENNReal.ofReal (1 - e) • Measure.dirac (⟨q, hqm⟩ : Icc (0 : ℝ) 1) +
      ENNReal.ofReal e • Measure.dirac v) := ⟨by
    simp [← ENNReal.ofReal_add (sub_nonneg.2 he1.le) he0.le]⟩
  exact ⟨⟨_, this⟩, he.trans_eq
    (integral_parisiFunctionalOfLaw_log_cosh_dirac hν hzm hz0 hCy ⟨q, hqm⟩)⟩

/-- **Replica symmetry breaking in mixed `p`-spin models with a field.** For every `N ≥ 1` let `H N`
be a centered Gaussian field on the configurations of `N` spins, with
`𝔼 H(σ)² - 𝔼 H(σ) H(τ) = N (ξ(1) - ξ(R(σ, τ)))` for the overlap `R`. Suppose that the tangents of
`ξ` at the points of `[0, 1]` lie below the graph of `ξ` on `[-1, 1]`. Let the fields at the sites
be independent with the law `ν`, and let `q` solve `q = 𝔼 tanh² (√ξ'(q) z + h)`. If
`ξ''(q) 𝔼 (1 - tanh² (√ξ'(q) z + h))² > 1`, then the mean free energies per spin have an upper bound
that is smaller than the replica-symmetric value, for all numbers of spins. -/
theorem exists_lt_forall_mean_free_energy_le_of_one_lt (hν : Integrable (fun y => y) ν)
    (htan : ∀ a ∈ Icc (-1 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ξ b + ξ' b * (a - b) ≤ ξ a)
    (hz0 : 0 ≤ ξ' 0) (hc' : ContinuousOn ξ' (Icc 0 1))
    (hξ : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ξ (ξ' x) (Icc 0 1) x)
    (hξ' : HasDerivWithinAt ξ' a (Icc q 1) q)
    (hfix : ∫ p : ℝ × ℝ, Real.tanh (√(ξ' q) * p.2 + p.1) ^ 2 ∂(ν.prod (gaussianReal 0 1)) = q)
    (hAT : 1 < a * ∫ p : ℝ × ℝ, (1 - Real.tanh (√(ξ' q) * p.2 + p.1) ^ 2) ^ 2
      ∂(ν.prod (gaussianReal 0 1)))
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {H : ∀ N, (Fin N → ℤˣ) → Ω N → ℝ}
    (hH : ∀ N, 0 < N → HasGaussianLaw (fun ω σ => H N σ ω) (P N))
    (hH0 : ∀ N, 0 < N → ∀ σ, ∫ ω, H N σ ω ∂P N = 0)
    (hHc : ∀ N, 0 < N → ∀ σ τ, ∫ ω, H N σ ω * H N σ ω ∂P N - ∫ ω, H N σ ω * H N τ ω ∂P N =
      N * (ξ 1 - ξ ((N : ℝ)⁻¹ *
        ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ))))) :
    ∃ L < Real.log 2 + ∫ p : ℝ × ℝ, Real.log (Real.cosh (√(ξ' q) * p.2 + p.1))
        ∂(ν.prod (gaussianReal 0 1)) + (ξ 1 - ξ q - (1 - q) * ξ' q) / 2,
      ∀ N : ℕ, 0 < N → (N : ℝ)⁻¹ * ∫ ω : (Fin N → ℝ) × Ω N, Real.log (∑ σ, Real.exp (H N σ ω.2 +
        ∑ k, ω.1 k * ((σ k : ℤ) : ℝ))) ∂((Measure.pi fun _ : Fin N => ν).prod (P N)) ≤ L := by
  have hzm : MonotoneOn ξ' (Icc 0 1) := fun a ha b hb hab => (mul_sub_le_of_subgradient
    (fun a ha => htan a ⟨by linarith [ha.1], ha.2⟩) ha hb hab).1
  obtain ⟨μ, hμ⟩ := exists_integral_parisiFunctionalOfLaw_log_cosh_lt hν hzm hz0 hc' hξ hξ' hfix hAT
  refine ⟨_, hμ, fun N hN => ?_⟩
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.1 hN
  simpa only [Fintype.card_fin] using inv_mul_integral_log_sum_exp_add_random_field_le htan hz0
    (fun x hx => (hξ x hx).continuousWithinAt) hc' (hH N hN) (hH0 N hN)
    (by simpa only [Fintype.card_fin] using hHc N hN) ν hν μ

end SpinGlasses

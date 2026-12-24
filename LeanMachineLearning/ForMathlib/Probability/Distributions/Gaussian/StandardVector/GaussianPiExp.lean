/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Hyperbolic
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Exponential and hyperbolic moments of linear forms in independent standard Gaussians

For independent standard Gaussians `g : E → ℝ` (law `Measure.pi fun _ => gaussianReal 0 1`) and
coefficients `c : E → ℝ`, `m : ℝ`:

* `integrable_pow_log_cosh_of_integrable_abs_pow`: `(log cosh Y)^j` is integrable when `|Y|^j` is;
* `integral_exp_sum_mul_gaussianReal`: `𝔼 exp (∑ cₑ gₑ) = exp (∑ cₑ² / 2)`;
* `integral_cosh_sum_mul_gaussianReal`: `𝔼 cosh (∑ cₑ gₑ + m) = cosh m * exp (∑ cₑ² / 2)`.
* `integral_cosh_two_sum_mul_gaussianReal`: the corresponding formula for two independent
  finite Gaussian blocks;
* `integral_cosh_sum_mul_add_mul_gaussianReal`: the product-space formula for a finite block
  and one independent scalar Gaussian.
* `integral_sinh_mul_add_gaussianReal`: `𝔼 sinh (w z + h) = exp (w² / 2) sinh h`;
  `integral_id_mul_sinh_cosh_mul_add_gaussianReal`: `𝔼 [z sinh (a z + y)] = a exp (a²/2) cosh y`
  and `𝔼 [z cosh (a z + y)] = a exp (a²/2) sinh y` (Talagrand, proof of Lemma 4.6.3).

Both come with their integrability statements.  The one-dimensional case is
`integral_exp_mul_gaussianReal_zero_one`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace ProbabilityTheory

/-- Every power of `log cosh Y` is integrable when the same power of `|Y|` is, since
`0 ≤ log cosh y ≤ |y|`. -/
theorem integrable_pow_log_cosh_of_integrable_abs_pow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} (hY : AEStronglyMeasurable Y P) {j : ℕ}
    (h : Integrable (fun ω => |Y ω| ^ j) P) :
    Integrable (fun ω => Real.log (Real.cosh (Y ω)) ^ j) P :=
  h.mono' ((Real.continuous_log_cosh.comp_aestronglyMeasurable hY).pow j)
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Real.log_cosh_nonneg _) j)]
      exact pow_le_pow_left₀ (Real.log_cosh_nonneg _) (Real.log_cosh_le_abs _) j)

/-- Every power of `log cosh (a x + b)` is integrable against any real Gaussian. -/
theorem integrable_pow_log_cosh_affine_gaussianReal (a b : ℝ) (j : ℕ) {m : ℝ} {v : ℝ≥0} :
    Integrable (fun x : ℝ => Real.log (Real.cosh (a * x + b)) ^ j) (gaussianReal m v) := by
  have hx : Integrable (fun x : ℝ => |x| ^ j) (gaussianReal m v) := by
    simpa only [abs_pow] using (TauCeti.integrable_pow_gaussianReal m v j).abs
  have hcont : Continuous fun x : ℝ => Real.log (Real.cosh (a * x + b)) := by fun_prop
  refine Integrable.mono' (((hx.const_mul (|a| ^ j)).add (integrable_const (|b| ^ j))).const_mul
    (2 ^ (j - 1))) (hcont.pow j).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have h0 := Real.log_cosh_nonneg (a * x + b)
  have h1 := Real.log_cosh_le_abs (a * x + b)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 j)]
  refine (pow_le_pow_left₀ h0 h1 j).trans ?_
  have := abs_add_pow_le (a * x) b j
  simpa only [Pi.add_apply, abs_mul, mul_pow] using this

/-- The first-power specialization of affine Gaussian `log cosh` integrability. -/
theorem integrable_log_cosh_affine_gaussianReal (a b : ℝ) :
    Integrable (fun x : ℝ => Real.log (Real.cosh (a * x + b))) (gaussianReal 0 1) := by
  simpa only [pow_one] using integrable_pow_log_cosh_affine_gaussianReal a b 1

end ProbabilityTheory

/-- Moment generating function of a standard Gaussian `𝒩(0, 1)`. -/
theorem integral_exp_mul_gaussianReal_zero_one (t : ℝ) :
    ∫ x, Real.exp (t * x) ∂(gaussianReal 0 1) = Real.exp (t ^ 2 / 2) := by
  simpa using TauCeti.Probability.integral_exp_mul_gaussianReal 0 1 t

/-- A linear combination of coordinates is an inner product with the Euclidean coefficient
vector. -/
private theorem sum_mul_eq_inner_toLp {E : Type*} [Fintype E] (c g : E → ℝ) :
    ∑ e, c e * g e = inner ℝ (WithLp.toLp 2 c) (WithLp.toLp 2 g) := by
  simp [PiLp.inner_apply, mul_comm]

/-- Integrability of the exponential of a linear combination of independent standard Gaussians. -/
theorem integrable_exp_sum_mul_gaussianReal {E : Type*} [Fintype E] (c : E → ℝ) :
    Integrable (fun g : E → ℝ => Real.exp (∑ e, c e * g e))
      (Measure.pi fun _ : E => gaussianReal 0 1) := by
  rw [pi_gaussianReal_eq_map_stdGaussian]
  have hm : Measurable fun g : E → ℝ => Real.exp (∑ e, c e * g e) := by fun_prop
  refine (integrable_map_measure hm.aestronglyMeasurable (by fun_prop)).2 ?_
  simp only [Function.comp_def, sum_mul_eq_inner_toLp c, WithLp.toLp_ofLp]
  exact integrable_exp_inner_stdGaussian _

/-- Integral of the exponential of a linear combination of independent standard Gaussians. -/
theorem integral_exp_sum_mul_gaussianReal {E : Type*} [Fintype E] (c : E → ℝ) :
    ∫ g : E → ℝ, Real.exp (∑ e, c e * g e)
      ∂(Measure.pi fun _ : E => gaussianReal 0 1) =
    Real.exp (∑ e, c e ^ 2 / 2) := by
  have hm : Measurable fun g : E → ℝ => Real.exp (∑ e, c e * g e) := by fun_prop
  rw [pi_gaussianReal_eq_map_stdGaussian, integral_map (by fun_prop) hm.aestronglyMeasurable]
  simp only [sum_mul_eq_inner_toLp c, WithLp.toLp_ofLp]
  rw [integral_exp_inner_stdGaussian, EuclideanSpace.real_norm_sq_eq, Finset.sum_div]

/-- Integrability of a product of exponential linear forms in two independent finite Gaussian
blocks. -/
theorem integrable_exp_prod_mul_gaussianReal {K L : Type*} [Fintype K] [Fintype L]
    (c : K → ℝ) (d : L → ℝ) :
    Integrable (fun ω : (K → ℝ) × (L → ℝ) =>
      Real.exp (∑ i, c i * ω.1 i) * Real.exp (∑ j, d j * ω.2 j))
      ((Measure.pi fun _ : K => gaussianReal 0 1).prod
        (Measure.pi fun _ : L => gaussianReal 0 1)) :=
  (integrable_exp_sum_mul_gaussianReal c).mul_prod
    (integrable_exp_sum_mul_gaussianReal d)

/-- Integrability of a product of an exponential linear form in a finite Gaussian block and an
exponential multiple of an independent scalar Gaussian. -/
theorem integrable_exp_mul_prod_gaussianReal {K : Type*} [Fintype K]
    (c : K → ℝ) (d : ℝ) :
    Integrable (fun ω : (K → ℝ) × ℝ =>
      Real.exp (∑ i, c i * ω.1 i) * Real.exp (d * ω.2))
      ((Measure.pi fun _ : K => gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  (integrable_exp_sum_mul_gaussianReal c).mul_prod
    (integrable_exp_mul_gaussianReal d)

/-- `cosh` of an affine form is the average of the exponentials of `±` the form. -/
theorem cosh_sum_mul_add_eq {E : Type*} [Fintype E] (c : E → ℝ) (m : ℝ) (g : E → ℝ) :
    Real.cosh (∑ e, c e * g e + m) =
      (Real.exp m * Real.exp (∑ e, c e * g e) +
        Real.exp (-m) * Real.exp (∑ e, (-c) e * g e)) / 2 := by
  have hneg : ∑ e, (-c) e * g e = -∑ e, c e * g e := by
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  rw [Real.cosh_eq, hneg, neg_add, Real.exp_add, Real.exp_add]
  ring

/-- Integrability of the hyperbolic cosine of an affine combination of independent Gaussians. -/
theorem integrable_cosh_sum_mul_gaussianReal {E : Type*} [Fintype E] (c : E → ℝ) (m : ℝ) :
    Integrable (fun g : E → ℝ => Real.cosh (∑ e, c e * g e + m))
      (Measure.pi fun _ : E => gaussianReal 0 1) := by
  simp_rw [cosh_sum_mul_add_eq]
  exact (((integrable_exp_sum_mul_gaussianReal c).const_mul _).add
    ((integrable_exp_sum_mul_gaussianReal (-c)).const_mul _)).div_const 2

/-- Integral of the hyperbolic cosine of an affine combination of independent Gaussians. -/
theorem integral_cosh_sum_mul_gaussianReal {E : Type*} [Fintype E] (c : E → ℝ) (m : ℝ) :
    ∫ g : E → ℝ, Real.cosh (∑ e, c e * g e + m)
      ∂(Measure.pi fun _ : E => gaussianReal 0 1) =
    Real.cosh m * Real.exp (∑ e, c e ^ 2 / 2) := by
  simp_rw [cosh_sum_mul_add_eq]
  rw [integral_div, integral_add ((integrable_exp_sum_mul_gaussianReal c).const_mul _)
    ((integrable_exp_sum_mul_gaussianReal (-c)).const_mul _), integral_const_mul,
    integral_const_mul, integral_exp_sum_mul_gaussianReal c,
    integral_exp_sum_mul_gaussianReal (-c)]
  have hsq : (∑ e, (-c) e ^ 2 / 2) = ∑ e, c e ^ 2 / 2 := by
    simp only [Pi.neg_apply, neg_sq]
  rw [hsq, Real.cosh_eq]
  ring

/-- One-dimensional case of `integral_cosh_sum_mul_gaussianReal`:
`𝔼 cosh (w z + h) = exp (w ^ 2 / 2) * cosh h` for `z ~ N(0, 1)`. -/
theorem integral_cosh_mul_add_gaussianReal (w h : ℝ) :
    ∫ z : ℝ, Real.cosh (w * z + h) ∂(gaussianReal 0 1) =
      Real.exp (w ^ 2 / 2) * Real.cosh h := by
  have e := (measurePreserving_funUnique (gaussianReal 0 1) Unit).integral_comp'
    (fun z => Real.cosh (w * z + h))
  simpa [mul_comm, ← e] using integral_cosh_sum_mul_gaussianReal (E := Unit) (fun _ => w) h

/-- **Gaussian shift for `sinh`:** `𝔼 sinh (w z + h) = exp (w ^ 2 / 2) * sinh h` for
`z ~ N(0, 1)`. -/
theorem integral_sinh_mul_add_gaussianReal (w h : ℝ) :
    ∫ z : ℝ, Real.sinh (w * z + h) ∂(gaussianReal 0 1) =
      Real.exp (w ^ 2 / 2) * Real.sinh h := by
  have hp := ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := 0) (v := 1) w
  have hm := ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-w)
  have e : ∀ z : ℝ, Real.sinh (w * z + h) =
      (Real.exp h * Real.exp (w * z) - Real.exp (-h) * Real.exp (-w * z)) / 2 := fun z => by
    rw [Real.sinh_add_eq_exp, neg_mul]
  simp_rw [e]
  rw [integral_div, integral_sub (hp.const_mul _) (hm.const_mul _), integral_const_mul,
    integral_const_mul, integral_exp_mul_gaussianReal_zero_one,
    integral_exp_mul_gaussianReal_zero_one, neg_sq, Real.sinh_eq]
  ring

/-- `cosh` of affine forms in two independent finite Gaussian blocks is the average of the
corresponding positive and negative exponential products. -/
theorem cosh_two_sum_mul_add_eq {K L : Type*} [Fintype K] [Fintype L]
    (c : K → ℝ) (d : L → ℝ) (m : ℝ) (ω : (K → ℝ) × (L → ℝ)) :
    Real.cosh (∑ i, c i * ω.1 i + ∑ j, d j * ω.2 j + m) =
      (Real.exp m *
            (Real.exp (∑ i, c i * ω.1 i) * Real.exp (∑ j, d j * ω.2 j)) +
          Real.exp (-m) *
            (Real.exp (∑ i, (-c) i * ω.1 i) *
              Real.exp (∑ j, (-d) j * ω.2 j))) /
        2 := by
  simpa only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] using
    Real.cosh_add_add_eq (∑ i, c i * ω.1 i) (∑ j, d j * ω.2 j) m

/-- Integrability of `cosh` of an affine combination of two independent finite Gaussian
blocks. -/
theorem integrable_cosh_two_sum_mul_gaussianReal {K L : Type*} [Fintype K] [Fintype L]
    (c : K → ℝ) (d : L → ℝ) (m : ℝ) :
    Integrable (fun ω : (K → ℝ) × (L → ℝ) =>
      Real.cosh (∑ i, c i * ω.1 i + ∑ j, d j * ω.2 j + m))
      ((Measure.pi fun _ : K => gaussianReal 0 1).prod
        (Measure.pi fun _ : L => gaussianReal 0 1)) := by
  simp_rw [cosh_two_sum_mul_add_eq c d m]
  have h1 := integrable_exp_prod_mul_gaussianReal c d
  have h2 := integrable_exp_prod_mul_gaussianReal (-c) (-d)
  exact ((h1.const_mul _).add (h2.const_mul _)).div_const 2

/-- Integral of `cosh` of an affine combination of two independent finite Gaussian blocks. -/
theorem integral_cosh_two_sum_mul_gaussianReal {K L : Type*} [Fintype K] [Fintype L]
    (c : K → ℝ) (d : L → ℝ) (m : ℝ) :
    ∫ ω : (K → ℝ) × (L → ℝ),
      Real.cosh (∑ i, c i * ω.1 i + ∑ j, d j * ω.2 j + m)
      ∂((Measure.pi fun _ : K => gaussianReal 0 1).prod
        (Measure.pi fun _ : L => gaussianReal 0 1)) =
    Real.cosh m * Real.exp ((∑ i, c i ^ 2 + ∑ j, d j ^ 2) / 2) := by
  have hmp := measurePreserving_sumPiEquivProdPi_symm
    (X := fun _ : K ⊕ L => ℝ) (fun _ => gaussianReal 0 1)
  calc
    (∫ ω : (K → ℝ) × (L → ℝ),
        Real.cosh (∑ i, c i * ω.1 i + ∑ j, d j * ω.2 j + m)
        ∂((Measure.pi fun _ : K => gaussianReal 0 1).prod
          (Measure.pi fun _ : L => gaussianReal 0 1))) =
      ∫ ξ : K ⊕ L → ℝ, Real.cosh (∑ k, Sum.elim c d k * ξ k + m)
        ∂(Measure.pi fun _ : K ⊕ L => gaussianReal 0 1) := by
      rw [← hmp.integral_comp']
      congr 1
      funext ω
      simp [MeasurableEquiv.coe_sumPiEquivProdPi_symm, Fintype.sum_sum_type]
    _ = Real.cosh m * Real.exp (∑ k : K ⊕ L, Sum.elim c d k ^ 2 / 2) :=
      integral_cosh_sum_mul_gaussianReal (Sum.elim c d) m
    _ = Real.cosh m * Real.exp ((∑ i, c i ^ 2 + ∑ j, d j ^ 2) / 2) := by
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      rw [← Finset.sum_div, ← Finset.sum_div, ← add_div]


/-- `cosh` of an affine form in a finite Gaussian block and one scalar Gaussian is the average
of the corresponding positive and negative exponential products. -/
theorem cosh_sum_mul_add_mul_eq {K : Type*} [Fintype K] (c : K → ℝ) (d m : ℝ)
    (ω : (K → ℝ) × ℝ) :
    Real.cosh (∑ i, c i * ω.1 i + d * ω.2 + m) =
      (Real.exp m * (Real.exp (∑ i, c i * ω.1 i) * Real.exp (d * ω.2)) +
        Real.exp (-m) *
          (Real.exp (∑ i, (-c) i * ω.1 i) * Real.exp (-d * ω.2))) / 2 := by
  simpa only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] using
    Real.cosh_add_add_eq (∑ i, c i * ω.1 i) (d * ω.2) m

/-- Integrability of `cosh` of an affine combination of a finite Gaussian block and one
independent scalar Gaussian. -/
theorem integrable_cosh_sum_mul_add_mul_gaussianReal {K : Type*} [Fintype K]
    (c : K → ℝ) (d m : ℝ) :
    Integrable (fun ω : (K → ℝ) × ℝ =>
      Real.cosh (∑ i, c i * ω.1 i + d * ω.2 + m))
      ((Measure.pi fun _ : K => gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  simp_rw [cosh_sum_mul_add_mul_eq c d m]
  have h1 := integrable_exp_mul_prod_gaussianReal c d
  have h2 := integrable_exp_mul_prod_gaussianReal (-c) (-d)
  exact ((h1.const_mul _).add (h2.const_mul _)).div_const 2

/-- Integral of `cosh` of an affine combination of a finite Gaussian block and one independent
scalar Gaussian. -/
theorem integral_cosh_sum_mul_add_mul_gaussianReal {K : Type*} [Fintype K]
    (c : K → ℝ) (d m : ℝ) :
    ∫ ω : (K → ℝ) × ℝ, Real.cosh (∑ i, c i * ω.1 i + d * ω.2 + m)
      ∂((Measure.pi fun _ : K => gaussianReal 0 1).prod (gaussianReal 0 1)) =
    Real.cosh m * Real.exp ((∑ i, c i ^ 2 + d ^ 2) / 2) := by
  simp_rw [cosh_sum_mul_add_mul_eq c d m]
  have h1 := integrable_exp_mul_prod_gaussianReal c d
  have h2 := integrable_exp_mul_prod_gaussianReal (-c) (-d)
  rw [integral_div, integral_add (h1.const_mul _) (h2.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_prod_mul (fun g : K → ℝ => Real.exp (∑ i, c i * g i))
      (fun z : ℝ => Real.exp (d * z)),
    integral_prod_mul (fun g : K → ℝ => Real.exp (∑ i, (-c) i * g i))
      (fun z : ℝ => Real.exp (-d * z)),
    integral_exp_sum_mul_gaussianReal c, integral_exp_sum_mul_gaussianReal (-c),
    integral_exp_mul_gaussianReal_zero_one d,
    integral_exp_mul_gaussianReal_zero_one (-d)]
  have hc : ∑ i, (-c) i ^ 2 / 2 = ∑ i, c i ^ 2 / 2 := by
    simp only [Pi.neg_apply, neg_sq]
  have hd : (-d) ^ 2 / 2 = d ^ 2 / 2 := by ring
  rw [hc, hd]
  have hsum : ∑ i, c i ^ 2 / 2 + d ^ 2 / 2 =
      (∑ i, c i ^ 2 + d ^ 2) / 2 := by
    rw [← Finset.sum_div, ← add_div]
  have hv : Real.exp (∑ i, c i ^ 2 / 2) * Real.exp (d ^ 2 / 2) =
      Real.exp ((∑ i, c i ^ 2 + d ^ 2) / 2) := by
    rw [← Real.exp_add, hsum]
  rw [hv, Real.cosh_eq]
  ring

/-- `Z exp (c Z)` is integrable for `Z ~ 𝒩(0, 1)`. -/
theorem integrable_id_mul_exp_mul_gaussianReal (c : ℝ) :
    Integrable (fun x => x * Real.exp (c * x)) (gaussianReal 0 1) := by
  refine Integrable.mono' (integrable_exp_mul_abs_gaussianReal (1 + |c|)) (by fun_prop)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc |x| * Real.exp (c * x) ≤ Real.exp |x| * Real.exp (|c| * |x|) :=
        mul_le_mul (by linarith [Real.add_one_le_exp |x|])
          (Real.exp_le_exp.2 ((le_abs_self _).trans_eq (abs_mul c x)))
          (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp ((1 + |c|) * |x|) := by rw [← Real.exp_add]; congr 1; ring

/-- Gaussian integration by parts for the exponential: `𝔼[Z exp (c Z)] = c exp (c² / 2)` for
`Z ~ 𝒩(0, 1)`. -/
theorem integral_id_mul_exp_mul_gaussianReal_zero_one (c : ℝ) :
    ∫ t, t * Real.exp (c * t) ∂(gaussianReal 0 1) = c * Real.exp (c ^ 2 / 2) := by
  have hF : ∀ x, HasDerivAt (fun y => Real.exp (c * y)) (c * Real.exp (c * x)) x := fun x => by
    have h := ((hasDerivAt_id' x).const_mul c).exp
    convert h using 1
    ring
  have hF' : Integrable (fun x => c * Real.exp (c * x)) (gaussianReal 0 1) :=
    (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) c).const_mul c
  have h := integral_id_smul_gaussianReal_eq (v := 1) hF (integrable_id_mul_exp_mul_gaussianReal c)
    hF'
  simp only [smul_eq_mul, NNReal.coe_one, one_mul] at h
  rw [h, integral_const_mul, integral_exp_mul_gaussianReal_zero_one]

/-- **Gaussian integration by parts for `sinh` and `cosh` of an affine argument:**
for `Z ~ 𝒩(0, 1)`, `𝔼[Z sinh (a Z + y)] = a exp (a² / 2) cosh y` and
`𝔼[Z cosh (a Z + y)] = a exp (a² / 2) sinh y`. -/
theorem integral_id_mul_sinh_cosh_mul_add_gaussianReal (a y : ℝ) :
    ∫ z, z * Real.sinh (a * z + y) ∂(gaussianReal 0 1) =
        a * Real.exp (a ^ 2 / 2) * Real.cosh y ∧
    ∫ z, z * Real.cosh (a * z + y) ∂(gaussianReal 0 1) =
        a * Real.exp (a ^ 2 / 2) * Real.sinh y := by
  have hp := integrable_id_mul_exp_mul_gaussianReal a
  have hm := integrable_id_mul_exp_mul_gaussianReal (-a)
  have ep : ∫ z, z * (Real.exp y * Real.exp (a * z)) ∂(gaussianReal 0 1) =
      Real.exp y * (a * Real.exp (a ^ 2 / 2)) := by
    simp_rw [mul_left_comm _ (Real.exp y)]
    rw [integral_const_mul, integral_id_mul_exp_mul_gaussianReal_zero_one]
  have em : ∫ z, z * (Real.exp (-y) * Real.exp (-a * z)) ∂(gaussianReal 0 1) =
      Real.exp (-y) * (-a * Real.exp (a ^ 2 / 2)) := by
    simp_rw [mul_left_comm _ (Real.exp (-y))]
    rw [integral_const_mul, integral_id_mul_exp_mul_gaussianReal_zero_one, neg_sq]
  have hp' : Integrable (fun z => z * (Real.exp y * Real.exp (a * z))) (gaussianReal 0 1) := by
    simpa only [mul_left_comm _ (Real.exp y)] using hp.const_mul (Real.exp y)
  have hm' : Integrable (fun z => z * (Real.exp (-y) * Real.exp (-a * z)))
      (gaussianReal 0 1) := by
    simpa only [mul_left_comm _ (Real.exp (-y))] using hm.const_mul (Real.exp (-y))
  have es : ∀ z, z * Real.sinh (a * z + y) = (z * (Real.exp y * Real.exp (a * z)) -
      z * (Real.exp (-y) * Real.exp (-a * z))) / 2 := fun z => by
    rw [Real.sinh_add_eq_exp, neg_mul]; ring
  have ec : ∀ z, z * Real.cosh (a * z + y) = (z * (Real.exp y * Real.exp (a * z)) +
      z * (Real.exp (-y) * Real.exp (-a * z))) / 2 := fun z => by
    rw [Real.cosh_eq, Real.exp_add, show -(a * z + y) = -y + -a * z by ring, Real.exp_add]
    ring
  constructor
  · simp_rw [es]
    rw [integral_div, integral_sub hp' hm', ep, em, Real.cosh_eq]
    ring
  · simp_rw [ec]
    rw [integral_div, integral_add hp' hm', ep, em, Real.sinh_eq]
    ring

/-- Integrability of `exp (u ⬝ y)` against i.i.d. standard Gaussians. -/
theorem integrable_exp_dotProduct_gaussianReal {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    Integrable (fun y : ι → ℝ => Real.exp (u ⬝ᵥ y))
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
  integrable_exp_sum_mul_gaussianReal u

/-- Integrability of `exp (c * (u ⬝ y))` against i.i.d. standard Gaussians. -/
theorem integrable_exp_const_mul_dotProduct_gaussianReal {ι : Type*} [Fintype ι] (c : ℝ)
    (u : ι → ℝ) :
    Integrable (fun y : ι → ℝ => Real.exp (c * (u ⬝ᵥ y)))
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  simpa only [smul_dotProduct, smul_eq_mul] using integrable_exp_dotProduct_gaussianReal (c • u)

/-- `𝔼 exp (c (u ⬝ y)) ≤ exp (c² / 2)` for a standard Gaussian `y` and `∑ uᵢ² ≤ 1`. -/
theorem integral_exp_const_mul_dotProduct_gaussianReal_le {ι : Type*} [Fintype ι] (c : ℝ)
    {u : ι → ℝ} (hu : ∑ i, u i ^ 2 ≤ 1) :
    ∫ y : ι → ℝ, Real.exp (c * (u ⬝ᵥ y)) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤
      Real.exp (c ^ 2 / 2) := by
  have heq : (fun y : ι → ℝ => Real.exp (c * (u ⬝ᵥ y))) =
      fun y => Real.exp (∑ i, (c * u i) * y i) := by
    ext y
    simp only [dotProduct, Finset.mul_sum, mul_assoc]
  rw [heq, integral_exp_sum_mul_gaussianReal, Real.exp_le_exp, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ two_pos.le
  simp only [mul_pow, ← Finset.mul_sum]
  exact mul_le_of_le_one_right (sq_nonneg c) hu

/-- `𝔼 exp (c N^{-1/2} ∑ mᵢ yᵢ) ≤ exp (c² / 2)` for `y` a standard Gaussian vector on any
finite index type, when `∑ mᵢ² ≤ N` (which forces `N ≥ 0`). -/
theorem integral_exp_const_mul_sqrt_inv_dotProduct_gaussianReal_le {ι : Type*} [Fintype ι]
    {N : ℝ} (c : ℝ) {m : ι → ℝ} (hm : ∑ i, m i ^ 2 ≤ N) :
    ∫ y : ι → ℝ, Real.exp (c * ((fun i => (Real.sqrt N)⁻¹ * m i) ⬝ᵥ y))
      ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤
    Real.exp (c ^ 2 / 2) := by
  have hN : 0 ≤ N := (Finset.sum_nonneg fun i _ => sq_nonneg (m i)).trans hm
  refine integral_exp_const_mul_dotProduct_gaussianReal_le c ?_
  simp only [mul_pow, ← Finset.mul_sum, inv_pow, Real.sq_sqrt hN]
  rcases hN.eq_or_lt with rfl | hN0
  · simp
  · rw [inv_mul_le_iff₀ hN0, mul_one]
    exact hm

/-- `𝔼 exp (c N^{-1/2} ∑ mᵢ yᵢ) ≤ exp (c² / 2)` for `y` a standard Gaussian vector indexed by any
finite type of cardinality `N` and `|mᵢ| ≤ 1`. -/
theorem integral_exp_sum_ising_moment_le_fintype {ι : Type*} [Fintype ι] (c : ℝ)
    (m : ι → ℝ) (hm : ∀ i, |m i| ≤ 1) :
    ∫ y : ι → ℝ, Real.exp (c * ((fun i => (Real.sqrt (Fintype.card ι))⁻¹ * m i) ⬝ᵥ y))
      ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤
    Real.exp (c ^ 2 / 2) := by
  refine integral_exp_const_mul_sqrt_inv_dotProduct_gaussianReal_le c ?_
  refine (Finset.sum_le_sum fun i _ => ?_).trans_eq
    (show ∑ _ : ι, (1 : ℝ) = Fintype.card ι by simp)
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (hm i)

/-- `𝔼 exp (c N^{-1/2} ∑ mᵢ yᵢ) ≤ exp (c² / 2)` for `y` standard Gaussian and `|mᵢ| ≤ 1`. The case
`ι = Fin N` of `integral_exp_sum_ising_moment_le_fintype`. -/
theorem integral_exp_sum_ising_moment_le {N : ℕ} (c : ℝ)
    (m : Fin N → ℝ) (hm : ∀ i, |m i| ≤ 1) :
    ∫ y : Fin N → ℝ, Real.exp (c * ((fun i => (Real.sqrt N)⁻¹ * m i) ⬝ᵥ y))
      ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) ≤
    Real.exp (c ^ 2 / 2) := by
  simpa only [Fintype.card_fin] using integral_exp_sum_ising_moment_le_fintype c m hm

/-- The product of two `cosh`s of linear forms in the same Gaussian vector `w`, with a common
coefficient `c` and offset `h`, is the average of the `cosh` of the sum and of the difference. -/
theorem cosh_mul_cosh_sum_mul_eq {E : Type*} [Fintype E] (c h : ℝ) (s t w : E → ℝ) :
    Real.cosh (c * ∑ e, w e * s e + h) * Real.cosh (c * ∑ e, w e * t e + h) =
      (Real.cosh (∑ e, (c * (s e + t e)) * w e + 2 * h) +
        Real.cosh (∑ e, (c * (s e - t e)) * w e + 0)) / 2 := by
  rw [Real.cosh_mul_cosh]
  have h1 : ∑ e, (c * (s e + t e)) * w e = c * ∑ e, w e * s e + c * ∑ e, w e * t e := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  have h2 : ∑ e, (c * (s e - t e)) * w e = c * ∑ e, w e * s e - c * ∑ e, w e * t e := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [h1, h2]
  congr 3 <;> ring_nf

/-- Integrability of a product of two `cosh`s of linear forms in independent Gaussians. -/
theorem integrable_cosh_mul_cosh_sum_mul_gaussianReal {E : Type*} [Fintype E] (c h : ℝ)
    (s t : E → ℝ) :
    Integrable (fun w : E → ℝ =>
        Real.cosh (c * ∑ e, w e * s e + h) * Real.cosh (c * ∑ e, w e * t e + h))
      (Measure.pi fun _ : E => gaussianReal 0 1) := by
  simp_rw [cosh_mul_cosh_sum_mul_eq]
  exact ((integrable_cosh_sum_mul_gaussianReal _ _).add
    (integrable_cosh_sum_mul_gaussianReal _ _)).div_const 2

/-- Gaussian second moment of two `cosh`s of linear forms:
`𝔼 cosh (c ⟨w, s⟩ + h) cosh (c ⟨w, t⟩ + h)
  = (cosh (2h) exp (c² ∑ (s+t)²/2) + exp (c² ∑ (s-t)²/2)) / 2`. -/
theorem integral_cosh_mul_cosh_sum_mul_gaussianReal {E : Type*} [Fintype E] (c h : ℝ)
    (s t : E → ℝ) :
    ∫ w : E → ℝ, Real.cosh (c * ∑ e, w e * s e + h) * Real.cosh (c * ∑ e, w e * t e + h)
      ∂(Measure.pi fun _ : E => gaussianReal 0 1) =
      (Real.cosh (2 * h) * Real.exp (∑ e, (c * (s e + t e)) ^ 2 / 2) +
        Real.exp (∑ e, (c * (s e - t e)) ^ 2 / 2)) / 2 := by
  simp_rw [cosh_mul_cosh_sum_mul_eq]
  rw [integral_div, integral_add (integrable_cosh_sum_mul_gaussianReal _ _)
    (integrable_cosh_sum_mul_gaussianReal _ _), integral_cosh_sum_mul_gaussianReal,
    integral_cosh_sum_mul_gaussianReal, Real.cosh_zero]
  ring

/-- A coordinate of an i.i.d. standard Gaussian vector lies in every `L^p`. -/
theorem memLp_coord_pi_gaussianReal {ι : Type*} [Fintype ι] (i : ι) (p : NNReal) :
    MemLp (fun y : ι → ℝ => y i) p (Measure.pi fun _ : ι => gaussianReal 0 1) :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) p).comp_measurePreserving
    (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i)

/-- An affine function of `∑ |yᵢ|` lies in every `L^p` under the i.i.d. standard Gaussian
law. -/
theorem memLp_const_add_mul_sum_abs_pi_gaussianReal {ι : Type*} [Fintype ι] (a b : ℝ)
    (p : NNReal) :
    MemLp (fun y : ι → ℝ => a + b * ∑ i, |y i|) p
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have h : ∀ i : ι, MemLp (fun y : ι → ℝ => |y i|) p
      (Measure.pi fun _ : ι => gaussianReal 0 1) := fun i =>
    (memLp_coord_pi_gaussianReal i p).abs
  exact (memLp_const a).add ((memLp_finsetSum Finset.univ fun i _ => h i).const_mul b)

/-- Every power of an affine function of `∑ |yᵢ|` is integrable under the i.i.d. standard
Gaussian law. -/
theorem integrable_const_add_mul_sum_abs_pow_pi_gaussianReal {ι : Type*} [Fintype ι] (a b : ℝ)
    (n : ℕ) :
    Integrable (fun y : ι → ℝ => (a + b * ∑ i, |y i|) ^ n)
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have h : MemLp (fun y : ι → ℝ => a + b * ∑ i, |y i|) (n : ENNReal)
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
    simpa only [ENNReal.coe_natCast] using
      memLp_const_add_mul_sum_abs_pi_gaussianReal (ι := ι) a b n
  exact h.integrable_norm_pow'.mono' (h.aestronglyMeasurable.pow n)
    (ae_of_all _ fun y => (norm_pow _ _).le)

/-- A product of powers of two affine functions of `∑ |yᵢ|` is integrable under the i.i.d. standard
Gaussian law. -/
theorem integrable_const_add_mul_sum_abs_pow_mul_pow_pi_gaussianReal {ι : Type*} [Fintype ι]
    (a b c d : ℝ) (m n : ℕ) :
    Integrable (fun y : ι → ℝ => (a + b * ∑ i, |y i|) ^ m * (c + d * ∑ i, |y i|) ^ n)
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  refine (integrable_const_add_mul_sum_abs_pow_pi_gaussianReal (|a| + |c|) (|b| + |d|)
    (m + n)).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  have hs : 0 ≤ ∑ i, |y i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h (a b : ℝ) : |a + b * (∑ i, |y i|)| ≤ |a| + |b| * ∑ i, |y i| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hs])
  have hbs := mul_nonneg (abs_nonneg b) hs
  have hds := mul_nonneg (abs_nonneg d) hs
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, pow_add]
  gcongr
  · linarith only [h a b, abs_nonneg c, hds]
  · linarith only [h c d, abs_nonneg a, hbs]

/-- An exponential of `∑ k, |w k|` times a power of `1 + ∑ k, |w k|` is integrable for a standard
Gaussian vector `w`. -/
theorem integrable_exp_mul_one_add_sum_abs_pow_pi_gaussianReal {K : Type*} [Fintype K]
    (c : ℝ) (n : ℕ) :
    Integrable (fun w : K → ℝ => Real.exp (c * (1 + ∑ k, |w k|)) * (1 + ∑ k, |w k|) ^ n)
      (Measure.pi fun _ : K => gaussianReal 0 1) := by
  have h := ((Integrable.fintype_prod (μ := fun _ : K => gaussianReal 0 1) fun _ =>
    integrable_exp_mul_abs_gaussianReal (|c| + 1)).const_mul
      (Real.exp (|c| + 1))).const_mul (n.factorial : ℝ)
  simp only [← Real.exp_sum, ← Finset.mul_sum] at h
  refine h.mono' (by fun_prop) (ae_of_all _ fun w => ?_)
  have hs : 0 ≤ ∑ k, |w k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 := Real.pow_div_factorial_le_exp (1 + ∑ k, |w k|) (by linarith) n
  rw [div_le_iff₀ (by positivity)] at h1
  rw [Real.norm_of_nonneg (by positivity), ← Real.exp_add]
  refine (mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self c)
    (by linarith))) h1 (by positivity) (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc, ← Real.exp_add, mul_comm]
  congr 2
  ring

/-- Integrability of arbitrary real powers of `cosh(w * z + h)` against any real Gaussian. -/
theorem integrable_cosh_rpow_affine_gaussianReal (t w h : ℝ) {m : ℝ} {v : ℝ≥0} :
    Integrable (fun z : ℝ => Real.cosh (w * z + h) ^ t) (gaussianReal m v) := by
  have hcont : Continuous (fun z : ℝ => Real.cosh (w * z + h) ^ t) :=
    (Real.continuous_cosh.comp (by fun_prop)).rpow_const
      (fun z => Or.inl (Real.cosh_pos _).ne')
  refine ((integrable_exp_mul_abs_gaussianReal (m := m) (v := v) (|t| * |w|)).const_mul
    (Real.exp (|t| * |h|))).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.cosh_pos _).le _),
    Real.rpow_def_of_pos (Real.cosh_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.2
  calc Real.log (Real.cosh (w * z + h)) * t
      ≤ |t| * Real.log (Real.cosh (w * z + h)) := by
        simpa [mul_comm] using
          mul_le_mul_of_nonneg_right (le_abs_self t) (Real.log_cosh_nonneg _)
    _ ≤ |t| * |w * z + h| :=
      mul_le_mul_of_nonneg_left (Real.log_cosh_le_abs _) (abs_nonneg t)
    _ ≤ |t| * (|w| * |z| + |h|) := by
      gcongr
      simpa only [abs_mul] using abs_add_le (w * z) h
    _ = |t| * |h| + |t| * |w| * |z| := by ring

/-- Gaussian expectation of a weighted sum of affine exponentials. -/
theorem integral_sum_mul_exp_add_mul_gaussianReal {ι : Type*} [Fintype ι]
    (w a b : ι → ℝ) :
    (∫ z : ℝ, ∑ i, w i * Real.exp (a i + b i * z) ∂(gaussianReal 0 1)) =
      ∑ i, w i * Real.exp (a i + b i ^ 2 / 2) := by
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    simp_rw [Real.exp_add]
    rw [integral_const_mul, integral_const_mul, integral_exp_mul_gaussianReal_zero_one]
  · intro i _
    simp_rw [Real.exp_add]
    exact ((integrable_exp_mul_gaussianReal (b i)).const_mul (Real.exp (a i))).const_mul (w i)

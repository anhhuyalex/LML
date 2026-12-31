/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelPath
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelBound
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance

/-!
# The derivative of the free entropy of a generalized linear model with two replicas

The derivative `glmEntropyDeriv` of the free entropy along the interpolation contains sums of
squares of integrals. Each square is an integral over two independent copies of the hidden
variables, and the sums become functions of the overlap `∑ i, x i * x' i` of the two signals. This
is the form in which the concentration of the overlap is used.

## Main declarations

* `MeasureTheory.sum_sq_integral_mul_eq_integral_prod`: the identity for general families.
* `ProbabilityTheory.glmEntropyDeriv_eq_integral_prod`: the derivative with two replicas.
* `ProbabilityTheory.glmEntropyDeriv_interpolation_eq`: the case of the adaptive interpolation.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Appendix A.5, equation (170).
-/

public section

open MeasureTheory Real Set

namespace MeasureTheory

/-- **Sums of squares of integrals as an integral over two replicas.** For families `x`, `g` and a
function `f` for which all `x i * g k`, `g k` and `x i * f` are integrable, the sums of the squares
of their integrals, with the weights `α`, `γ` and `δ`, are the integral over two independent copies
of a function of the two overlaps `∑ i, x i p.1 * x i p.2` and `∑ k, g k p.1 * g k p.2`. -/
theorem sum_sq_integral_mul_eq_integral_prod {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Fintype κ] {P : Measure Ω} [SFinite P] {x : ι → Ω → ℝ} {g : κ → Ω → ℝ} {f : Ω → ℝ}
    (hxg : ∀ i k, Integrable (fun ω => x i ω * g k ω) P) (hg : ∀ k, Integrable (g k) P)
    (hxf : ∀ i, Integrable (fun ω => x i ω * f ω) P) (α γ δ : ℝ) :
    α * ∑ k, ∑ i, (∫ ω, x i ω * g k ω ∂P) ^ 2 + γ * ∑ k, (∫ ω, g k ω ∂P) ^ 2 +
        δ * ∑ i, (∫ ω, x i ω * f ω ∂P) ^ 2 =
      ∫ p, (α * ∑ i, x i p.1 * x i p.2 + γ) * ∑ k, g k p.1 * g k p.2 +
        δ * (∑ i, x i p.1 * x i p.2) * (f p.1 * f p.2) ∂P.prod P := by
  have e1 := integral_prod_sum_mul_eq_sum_sq_integral_of_integrable P Finset.univ
    (fun (j : κ × ι) ω => x j.2 ω * g j.1 ω) fun j _ => hxg j.2 j.1
  have e2 := integral_prod_sum_mul_eq_sum_sq_integral_of_integrable P Finset.univ g fun k _ => hg k
  have e3 := integral_prod_sum_mul_eq_sum_sq_integral_of_integrable P Finset.univ
    (fun i ω => x i ω * f ω) fun i _ => hxf i
  have i1 : Integrable (fun p : Ω × Ω =>
      ∑ j : κ × ι, x j.2 p.1 * g j.1 p.1 * (x j.2 p.2 * g j.1 p.2)) (P.prod P) :=
    integrable_finsetSum _ fun j _ => (hxg j.2 j.1).mul_prod (hxg j.2 j.1)
  have i2 : Integrable (fun p : Ω × Ω => ∑ k, g k p.1 * g k p.2) (P.prod P) :=
    integrable_finsetSum _ fun k _ => (hg k).mul_prod (hg k)
  have i3 : Integrable (fun p : Ω × Ω => ∑ i, x i p.1 * f p.1 * (x i p.2 * f p.2)) (P.prod P) :=
    integrable_finsetSum _ fun i _ => (hxf i).mul_prod (hxf i)
  rw [← Fintype.sum_prod_type' fun k i => (∫ ω, x i ω * g k ω ∂P) ^ 2, ← e1, ← e2, ← e3]
  simp only [← integral_const_mul]
  rw [← integral_add (i1.const_mul α) (i2.const_mul γ),
    ← integral_add ((i1.const_mul α).fun_add (i2.const_mul γ)) (i3.const_mul δ)]
  refine integral_congr_ae (.of_forall fun p => ?_)
  have h1 : ∑ j : κ × ι, x j.2 p.1 * g j.1 p.1 * (x j.2 p.2 * g j.1 p.2) =
      (∑ i, x i p.1 * x i p.2) * ∑ k, g k p.1 * g k p.2 := by
    rw [Fintype.sum_prod_type_right, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have h3 : ∑ i, x i p.1 * f p.1 * (x i p.2 * f p.2) =
      (∑ i, x i p.1 * x i p.2) * (f p.1 * f p.2) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  beta_reduce
  rw [h1, h3]
  ring

end MeasureTheory

namespace ProbabilityTheory

variable {κ ι : Type*} [Fintype ι] [Fintype κ] {μ : Measure ℝ} [IsProbabilityMeasure μ]
  {B C m M : ℝ} {h : (κ → ℝ) × ℝ → ℝ}

local notation "𝒫" => Measure.prod (Measure.pi fun _ : ι => μ)
  (Measure.pi fun _ : κ => gaussianReal 0 1)

/-- The directional derivatives of the likelihood are integrable. -/
private theorem integrable_fderiv_glmStatistic [DecidableEq κ] (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (H : HasLogBoundedDerivs h C) (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hh : ∀ u, h u ∈ Icc (m * exp u.2) (M * exp u.2)) (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ))
    (k : κ) : Integrable (fun ξ => fderiv ℝ h (glmStatistic ξ.1 ξ.2 p) (Pi.single k 1, 0)) 𝒫 := by
  have hD : Continuous fun u => fderiv ℝ h u (Pi.single k 1, 0) :=
    (H.contDiff.continuous_fderiv two_ne_zero).clm_apply continuous_const
  exact ((integrable_comp_glmStatistic hB H.contDiff.continuous hm hM hh p).const_mul C).mono'
    (hD.comp (continuous_clm_apply.1 continuous_glmStatistic p)).aestronglyMeasurable
    (.of_forall fun ξ => H.abs_fderiv_apply_le _ (by simp [Prod.norm_def, Pi.norm_single]))

/-- **The derivative of the free entropy with two replicas.** Let the coordinates of the signal be
bounded, let the likelihood `h` lie between two multiples of the exponential of the side channel,
and let its first two derivatives be at most `C * h`. Then the sums of squares in the derivative of
the free entropy are an integral over two independent copies of the hidden variables, and they
depend on the two signals through their overlap and through the statistics. -/
theorem glmEntropyDeriv_eq_integral_prod [DecidableEq κ] (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (H : HasLogBoundedDerivs h C) (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hh : ∀ u, h u ∈ Icc (m * exp u.2) (M * exp u.2)) (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ))
    (α γ δ θ : ℝ) : glmEntropyDeriv μ h α γ δ θ p =
      (∫ q, (α * ∑ i, q.1.1 i * q.2.1 i + γ) *
          ∑ k, fderiv ℝ h (glmStatistic q.1.1 q.1.2 p) (Pi.single k 1, 0) *
            fderiv ℝ h (glmStatistic q.2.1 q.2.2 p) (Pi.single k 1, 0) +
        δ * (∑ i, q.1.1 i * q.2.1 i) *
          (h (glmStatistic q.1.1 q.1.2 p) * h (glmStatistic q.2.1 q.2.2 p)) ∂Measure.prod 𝒫 𝒫) /
          glmPartition μ h p +
      (log (glmPartition μ h p) + 1) * ∫ ξ, (α * ∑ i, ξ.1 i ^ 2 + γ + θ) *
        ∑ k, fderiv ℝ (fderiv ℝ h) (glmStatistic ξ.1 ξ.2 p) (Pi.single k 1, 0)
          (Pi.single k 1, 0) ∂𝒫 := by
  have hi := integrable_comp_glmStatistic hB H.contDiff.continuous hm hM hh p
  have hg := integrable_fderiv_glmStatistic hB H hm hM hh p
  have hx (i : ι) : ∀ᵐ ξ ∂𝒫, ‖ξ.1 i‖ ≤ B :=
    (ae_forall_abs_eval_fst_le hB).mono fun ξ h => h i
  have hxm (i : ι) : AEStronglyMeasurable (fun ξ : (ι → ℝ) × (κ → ℝ) => ξ.1 i) 𝒫 := by fun_prop
  have h1 (i : ι) (k : κ) : Integrable (fun ξ : (ι → ℝ) × (κ → ℝ) =>
      ξ.1 i * fderiv ℝ h (glmStatistic ξ.1 ξ.2 p) (Pi.single k 1, 0)) 𝒫 :=
    (hg k).bdd_mul (hxm i) (hx i)
  have h2 (i : ι) : Integrable (fun ξ : (ι → ℝ) × (κ → ℝ) =>
      ξ.1 i * h (glmStatistic ξ.1 ξ.2 p)) 𝒫 := hi.bdd_mul (hxm i) (hx i)
  have key := sum_sq_integral_mul_eq_integral_prod h1 hg h2 α γ δ
  rw [glmEntropyDeriv_def, key]

/-- The difference between the overlap of two bounded signals and a number is bounded. -/
private theorem ae_abs_overlap_sub_le (hB : ∀ᵐ x ∂μ, |x| ≤ B) (q : ℝ) :
    ∀ᵐ v ∂Measure.prod 𝒫 𝒫, ‖(Fintype.card ι : ℝ)⁻¹ * ∑ i, v.1.1 i * v.2.1 i - q‖ ≤
      |(Fintype.card ι : ℝ)⁻¹| * ∑ _i : ι, B * B + |q| := by
  have hx : ∀ᵐ ξ ∂𝒫, ∀ i, |ξ.1 i| ≤ B := ae_forall_abs_eval_fst_le hB
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx,
    Measure.quasiMeasurePreserving_snd.ae hx] with v h1 h2
  refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
  rw [Real.norm_eq_abs, abs_mul]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (h1 i) (h2 i) (abs_nonneg _) ((abs_nonneg _).trans (h1 i))

/-- Completion of the product of `S / n - q` and `G - n * r * L` under an integral. -/
private theorem integral_overlap_mul_add_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S G L : Ω → ℝ} {n q r : ℝ} (hn : n ≠ 0)
    (hF : Integrable (fun v => (n⁻¹ * S v - q) * (G v - n * r * L v)) P) (hL : Integrable L P) :
    ∫ v, (-(2 * n)⁻¹ * S v + q / 2) * G v + r / 2 * S v * L v ∂P =
      -(∫ v, (n⁻¹ * S v - q) * (G v - n * r * L v) ∂P) / 2 + n * r * q / 2 * ∫ v, L v ∂P := by
  rw [show ∀ a : ℝ, -a / 2 = -2⁻¹ * a from fun a => by ring]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hF.const_mul _) (hL.const_mul _)]
  refine integral_congr_ae (.of_forall fun v => ?_)
  beta_reduce
  field_simp
  ring

/-- **The derivative of the free entropy along the adaptive interpolation.** This is the case in
which the entries of the matrix have the variance `(1 - t) / n`, the known field has the variance
`∫₀ᵗ q`, the hidden field `ρ t - ∫₀ᵗ q`, and the side channel has the strength `∫₀ᵗ r`. The first
term contains the difference between the overlap of two replicas and `q`. The last term contains the
difference between `ρ` and the mean square of the signal. -/
theorem glmEntropyDeriv_interpolation_eq [DecidableEq κ] [Nonempty ι] (hB : ∀ᵐ x ∂μ, |x| ≤ B)
    (H : HasLogBoundedDerivs h C) (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hh : ∀ u, h u ∈ Icc (m * exp u.2) (M * exp u.2)) (p : (ℝ × ℝ) × ((κ × ι) ⊕ κ ⊕ ι → ℝ))
    (q r ρ : ℝ) :
    glmEntropyDeriv μ h (-(2 * (Fintype.card ι : ℝ))⁻¹) (q / 2) (r / 2) ((ρ - q) / 2) p =
      -((∫ v, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, v.1.1 i * v.2.1 i - q) *
          (∑ k, fderiv ℝ h (glmStatistic v.1.1 v.1.2 p) (Pi.single k 1, 0) *
            fderiv ℝ h (glmStatistic v.2.1 v.2.2 p) (Pi.single k 1, 0) -
              Fintype.card ι * r * (h (glmStatistic v.1.1 v.1.2 p) *
                h (glmStatistic v.2.1 v.2.2 p))) ∂Measure.prod 𝒫 𝒫) / glmPartition μ h p) / 2 +
        Fintype.card ι * r * q / 2 * glmPartition μ h p +
      (log (glmPartition μ h p) + 1) / 2 *
        ∫ ξ, (ρ - (Fintype.card ι : ℝ)⁻¹ * ∑ i, ξ.1 i ^ 2) *
          ∑ k, fderiv ℝ (fderiv ℝ h) (glmStatistic ξ.1 ξ.2 p) (Pi.single k 1, 0)
            (Pi.single k 1, 0) ∂𝒫 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  have hi := integrable_comp_glmStatistic hB H.contDiff.continuous hm hM hh p
  have hg := integrable_fderiv_glmStatistic hB H hm hM hh p
  set n : ℝ := (Fintype.card ι : ℝ)
  set G : ((ι → ℝ) × (κ → ℝ)) × ((ι → ℝ) × (κ → ℝ)) → ℝ := fun v =>
    ∑ k, fderiv ℝ h (glmStatistic v.1.1 v.1.2 p) (Pi.single k 1, 0) *
      fderiv ℝ h (glmStatistic v.2.1 v.2.2 p) (Pi.single k 1, 0) with hG
  set L : ((ι → ℝ) × (κ → ℝ)) × ((ι → ℝ) × (κ → ℝ)) → ℝ := fun v =>
    h (glmStatistic v.1.1 v.1.2 p) * h (glmStatistic v.2.1 v.2.2 p) with hL
  have iG : Integrable G (Measure.prod 𝒫 𝒫) :=
    integrable_finsetSum _ fun k _ => (hg k).mul_prod (hg k)
  have iL : Integrable L (Measure.prod 𝒫 𝒫) := hi.mul_prod hi
  have iF : Integrable (fun v => (n⁻¹ * ∑ i, v.1.1 i * v.2.1 i - q) * (G v - n * r * L v))
      (Measure.prod 𝒫 𝒫) := (iG.sub (iL.const_mul (n * r))).bdd_mul (by fun_prop)
      (ae_abs_overlap_sub_le hB q)
  have hZ : ∫ v, L v ∂Measure.prod 𝒫 𝒫 = glmPartition μ h p ^ 2 := by
    rw [hL, integral_prod_mul (fun ξ : (ι → ℝ) × (κ → ℝ) => h (glmStatistic ξ.1 ξ.2 p))
      fun ξ : (ι → ℝ) × (κ → ℝ) => h (glmStatistic ξ.1 ξ.2 p), glmPartition_def, sq]
  rw [glmEntropyDeriv_eq_integral_prod hB H hm hM hh p]
  have e2 : ∫ ξ, (-(2 * n)⁻¹ * ∑ i, ξ.1 i ^ 2 + q / 2 + (ρ - q) / 2) *
        ∑ k, fderiv ℝ (fderiv ℝ h) (glmStatistic ξ.1 ξ.2 p) (Pi.single k 1, 0)
          (Pi.single k 1, 0) ∂𝒫 =
      2⁻¹ * ∫ ξ, (ρ - n⁻¹ * ∑ i, ξ.1 i ^ 2) *
        ∑ k, fderiv ℝ (fderiv ℝ h) (glmStatistic ξ.1 ξ.2 p) (Pi.single k 1, 0)
          (Pi.single k 1, 0) ∂𝒫 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    beta_reduce
    rw [mul_inv]
    ring
  rw [integral_overlap_mul_add_eq hn iF iL, hZ, e2]
  rw [add_div, mul_div_assoc, sq, mul_self_div_self]
  ring

end ProbabilityTheory

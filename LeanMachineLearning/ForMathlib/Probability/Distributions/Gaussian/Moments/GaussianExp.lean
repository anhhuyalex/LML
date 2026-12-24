/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Independence.IntegralTsumMul
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Exponential moments of Gaussian random variables

A random variable `Z` with `HasGaussianLaw` has `exp (t Z)` integrable with
`𝔼 exp (t Z) = exp (t 𝔼 Z + t² Var Z / 2)` (`integral_exp_mul_of_hasGaussianLaw`).  Together with
Hölder's inequality this gives the Cauchy--Schwarz bound
`‖X exp Z‖₁ ≤ √a exp v` for a centered Gaussian `Z` with `𝔼 Z² ≤ v` and `𝔼 X² ≤ a`
(`eLpNorm_one_mul_exp_le`; more generally for a sub-Gaussian `Z`,
`eLpNorm_one_mul_exp_le_of_hasSubgaussianMGF`; for vector-valued `X`,
`eLpNorm_one_exp_smul_le` and `eLpNorm_one_exp_smul_le_of_hasSubgaussianMGF`), which controls
the Gibbs weights of a Gaussian energy in
`ForMathlib/Probability/Gibbs/Gaussian/IntegrationByPartsCountable.lean`.  A centered Gaussian with
second moment at most `v` is sub-Gaussian with parameter `v`
(`HasGaussianLaw.hasSubgaussianMGF_of_integral_sq_le`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A Gaussian variable has the corresponding Gaussian law. -/
theorem hasGaussianLaw_hasLaw {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P) :
    HasLaw Z (gaussianReal P[Z] Var[Z; P].toNNReal) P :=
  ⟨hZ.aemeasurable, hZ.map_eq_gaussianReal⟩

/-- **Exponential moments of a Gaussian variable:** `𝔼 exp (t Z) = exp (t 𝔼 Z + t² Var Z / 2)`. -/
theorem integral_exp_mul_of_hasGaussianLaw {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P) (t : ℝ) :
    ∫ ω, Real.exp (t * Z ω) ∂P = Real.exp (t * P[Z] + Var[Z; P] * t ^ 2 / 2) := by
  have h := mgf_gaussianReal (hasGaussianLaw_hasLaw hZ) t
  have hv : ((Var[Z; P].toNNReal : ℝ≥0) : ℝ) = Var[Z; P] :=
    Real.coe_toNNReal _ (variance_nonneg _ _)
  rw [hv] at h
  rw [mul_comm t]
  exact h

/-- `exp (t Z)` is integrable for a Gaussian variable `Z`. -/
theorem integrable_exp_mul_of_hasGaussianLaw {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * Z ω)) P := by
  have := integrable_exp_mul_gaussianReal (μ := P[Z]) (v := Var[Z; P].toNNReal) t
  rw [← hZ.map_eq_gaussianReal] at this
  exact (integrable_map_measure (by fun_prop) hZ.aemeasurable).1 this

/-- The mean of a square-integrable variable is at most `√v` if its second moment is at most `v`. -/
theorem integral_le_sqrt_of_integral_sq_le [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : MemLp Z 2 P) {v : ℝ} (hv : ∫ ω, Z ω ^ 2 ∂P ≤ v) : P[Z] ≤ √v := by
  refine Real.le_sqrt_of_sq_le (le_trans ?_ hv)
  have h0 := variance_nonneg Z P
  rw [variance_eq_sub hZ] at h0
  simpa using h0

/-- `𝔼 exp Z ≤ exp (√v + v / 2)` for a Gaussian `Z`, not necessarily centered, with `𝔼 Z² ≤ v`. -/
theorem HasGaussianLaw.integral_exp_le {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P) {v : ℝ}
    (hv : ∫ ω, Z ω ^ 2 ∂P ≤ v) :
    ∫ ω, Real.exp (Z ω) ∂P ≤ Real.exp (√v + v / 2) := by
  have hP := hZ.isProbabilityMeasure
  have h := integral_exp_mul_of_hasGaussianLaw hZ 1
  simp only [one_mul, one_pow, mul_one] at h
  have h1 := integral_le_sqrt_of_integral_sq_le hZ.memLp_two hv
  have h2 := (variance_le_expectation_sq hZ.memLp_two.aestronglyMeasurable).trans hv
  rw [h]
  exact Real.exp_le_exp.2 (by linarith)

/-- A Gaussian variable minus its mean is sub-Gaussian with parameter its variance, hence with any
bound `v` of its second moment. -/
theorem HasGaussianLaw.hasSubgaussianMGF_sub_integral_of_integral_sq_le {Z : Ω → ℝ}
    (hZ : HasGaussianLaw Z P) {v : ℝ} (hv : ∫ ω, Z ω ^ 2 ∂P ≤ v) :
    HasSubgaussianMGF (fun ω => Z ω - P[Z]) v.toNNReal P := by
  have hP := hZ.isProbabilityMeasure
  have hexp : ∀ t : ℝ, (fun ω => Real.exp (t * (Z ω - P[Z]))) =
      fun ω => Real.exp (-(t * P[Z])) * Real.exp (t * Z ω) := fun t => by
    funext ω
    rw [← Real.exp_add]
    ring_nf
  refine ⟨fun t => ?_, fun t => ?_⟩
  · rw [hexp]
    exact (integrable_exp_mul_of_hasGaussianLaw hZ t).const_mul _
  · rw [mgf, hexp, integral_const_mul, integral_exp_mul_of_hasGaussianLaw hZ, ← Real.exp_add]
    have hvar : Var[Z; P] ≤ v.toNNReal :=
      (variance_le_expectation_sq hZ.aemeasurable.aestronglyMeasurable).trans
        (hv.trans (Real.le_coe_toNNReal v))
    exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg t])

/-- A centered Gaussian variable with second moment at most `v` is sub-Gaussian with parameter
`v`. -/
theorem HasGaussianLaw.hasSubgaussianMGF_of_integral_sq_le {Z : Ω → ℝ}
    (hZ : HasGaussianLaw Z P) (h0 : ∫ ω, Z ω ∂P = 0) {v : ℝ} (hv : ∫ ω, Z ω ^ 2 ∂P ≤ v) :
    HasSubgaussianMGF Z v.toNNReal P := by
  simpa only [h0, sub_zero] using hZ.hasSubgaussianMGF_sub_integral_of_integral_sq_le hv

/-- **Cauchy–Schwarz bound for a variable times the exponential of a sub-Gaussian variable:**
if `Z` is sub-Gaussian with parameter `v` and `𝔼 X² ≤ a`, then `‖X exp Z‖₁ ≤ √a exp v`. -/
theorem eLpNorm_one_mul_exp_le_of_hasSubgaussianMGF {X Z : Ω → ℝ} {v : ℝ≥0}
    (hZ : HasSubgaussianMGF Z v P) (hX : MemLp X 2 P) {a : ℝ} (ha : ∫ ω, X ω ^ 2 ∂P ≤ a) :
    eLpNorm (fun ω => X ω * Real.exp (Z ω)) 1 P ≤ ENNReal.ofReal (√a * Real.exp v) := by
  have ha0 : 0 ≤ a := (integral_nonneg fun _ => sq_nonneg _).trans ha
  have hexp2 : ∀ ω, Real.exp (Z ω) ^ 2 = Real.exp (2 * Z ω) := fun ω => by
    rw [← Real.exp_natCast_mul]; norm_num
  have hE : MemLp (fun ω => Real.exp (Z ω)) 2 P := by
    refine (memLp_two_iff_integrable_sq
      (Real.measurable_exp.comp_aemeasurable hZ.aemeasurable).aestronglyMeasurable).2 ?_
    exact (hZ.integrable_exp_mul 2).congr (ae_of_all _ fun ω => (hexp2 ω).symm)
  have hEn : eLpNorm (fun ω => Real.exp (Z ω)) 2 P ≤ ENNReal.ofReal (Real.exp v) := by
    refine eLpNorm_two_le_ofReal_of_integral_sq_le hE (Real.exp_pos _).le ?_
    rw [integral_congr_ae (ae_of_all _ hexp2), ← Real.exp_natCast_mul]
    refine (hZ.mgf_le 2).trans (le_of_eq ?_)
    push_cast
    ring_nf
  have hXn : eLpNorm X 2 P ≤ ENNReal.ofReal (√a) := by
    refine eLpNorm_two_le_ofReal_of_integral_sq_le hX (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt ha0]; exact ha
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm (μ := P) (p := 2) (q := 2) (r := 1)
    (fun x y : ℝ => x * y) 1 continuous_mul hX.aestronglyMeasurable hE.aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => by simp [nnNorm_mul])
    (hpqr := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩)
  calc eLpNorm (fun ω => X ω * Real.exp (Z ω)) 1 P
      ≤ eLpNorm X 2 P * eLpNorm (fun ω => Real.exp (Z ω)) 2 P :=
        by simpa only [ENNReal.coe_one, one_mul] using h
    _ ≤ ENNReal.ofReal (√a) * ENNReal.ofReal (Real.exp v) := mul_le_mul' hXn hEn
    _ = ENNReal.ofReal (√a * Real.exp v) := (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm

/-- **Cauchy–Schwarz bound for a vector-valued variable times the exponential of a sub-Gaussian
variable:** if `Z` is sub-Gaussian with parameter `v`, `X` is valued in a real normed space and
`𝔼 ‖X‖² ≤ a`, then `‖exp Z • X‖₁ ≤ √a exp v`. -/
theorem eLpNorm_one_exp_smul_le_of_hasSubgaussianMGF {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : Ω → E} {Z : Ω → ℝ} {v : ℝ≥0}
    (hZ : HasSubgaussianMGF Z v P) (hX : MemLp X 2 P) {a : ℝ} (ha : ∫ ω, ‖X ω‖ ^ 2 ∂P ≤ a) :
    eLpNorm (fun ω => Real.exp (Z ω) • X ω) 1 P ≤ ENNReal.ofReal (√a * Real.exp v) := by
  have h := eLpNorm_one_mul_exp_le_of_hasSubgaussianMGF hZ hX.norm ha
  refine le_trans (eLpNorm_mono ((Real.measurable_exp.comp_aemeasurable
    hZ.aemeasurable).aestronglyMeasurable.smul hX.aestronglyMeasurable) fun ω => le_of_eq ?_) h
  rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_norm, mul_comm]

/-- **Cauchy–Schwarz bound for a variable times the exponential of a Gaussian:**
if `Z` is a centered Gaussian with `𝔼 Z² ≤ v` and `𝔼 X² ≤ a`, then
`‖X exp Z‖₁ ≤ √a exp v`. -/
theorem eLpNorm_one_mul_exp_le {X Z : Ω → ℝ} (hZ : HasGaussianLaw Z P) (hZ0 : ∫ ω, Z ω ∂P = 0)
    (hX : MemLp X 2 P) {a v : ℝ} (ha : ∫ ω, X ω ^ 2 ∂P ≤ a) (hv : ∫ ω, Z ω ^ 2 ∂P ≤ v) :
    eLpNorm (fun ω => X ω * Real.exp (Z ω)) 1 P ≤ ENNReal.ofReal (√a * Real.exp v) := by
  have hv0 : 0 ≤ v := (integral_nonneg fun _ => sq_nonneg _).trans hv
  have h := eLpNorm_one_mul_exp_le_of_hasSubgaussianMGF
    (HasGaussianLaw.hasSubgaussianMGF_of_integral_sq_le hZ hZ0 hv) hX ha
  rwa [Real.coe_toNNReal v hv0] at h

/-- **Cauchy–Schwarz bound for a vector-valued variable times the exponential of a Gaussian:**
if `Z` is a centered Gaussian with `𝔼 Z² ≤ v`, `X` is valued in a real normed space and
`𝔼 ‖X‖² ≤ a`, then `‖exp Z • X‖₁ ≤ √a exp v`. -/
theorem eLpNorm_one_exp_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Ω → E}
    {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P) (hZ0 : ∫ ω, Z ω ∂P = 0)
    (hX : MemLp X 2 P) {a v : ℝ} (ha : ∫ ω, ‖X ω‖ ^ 2 ∂P ≤ a) (hv : ∫ ω, Z ω ^ 2 ∂P ≤ v) :
    eLpNorm (fun ω => Real.exp (Z ω) • X ω) 1 P ≤ ENNReal.ofReal (√a * Real.exp v) := by
  have hv0 : 0 ≤ v := (integral_nonneg fun _ => sq_nonneg _).trans hv
  have h := eLpNorm_one_exp_smul_le_of_hasSubgaussianMGF
    (HasGaussianLaw.hasSubgaussianMGF_of_integral_sq_le hZ hZ0 hv) hX ha
  rwa [Real.coe_toNNReal v hv0] at h

/-- **A series weighted by exponentials of sub-Gaussian variables is a.s. summable and
integrable:** if the `Z b` are sub-Gaussian with a common parameter `v` and `X b` satisfy
`𝔼 (X b)² ≤ a`, then for `G ≥ 0` summable, `∑_b G b |X b| exp (Z b)` converges a.s. and is
integrable. -/
theorem ae_summable_and_integrable_tsum_mul_exp_of_hasSubgaussianMGF {κ : Type*}
    [Countable κ] {X Z : κ → Ω → ℝ} {G : κ → ℝ} (hG0 : ∀ b, 0 ≤ G b) (hG : Summable G)
    {v : ℝ≥0} (hZ : ∀ b, HasSubgaussianMGF (Z b) v P) (hX : ∀ b, MemLp (X b) 2 P) {a : ℝ}
    (ha : ∀ b, ∫ ω, X b ω ^ 2 ∂P ≤ a) :
    (∀ᵐ ω ∂P, Summable fun b => G b * (|X b ω| * Real.exp (Z b ω))) ∧
      Integrable (fun ω => ∑' b, G b * (|X b ω| * Real.exp (Z b ω))) P := by
  set K : ℝ := √a * Real.exp v with hK
  set f : κ → Ω → ℝ := fun b ω => G b * (|X b ω| * Real.exp (Z b ω)) with hf
  have hfm : ∀ b, AEStronglyMeasurable (f b) P := fun b =>
    (((hX b).aestronglyMeasurable.norm.mul (Real.measurable_exp.comp_aemeasurable
      (hZ b).aemeasurable).aestronglyMeasurable).const_mul (G b))
  have hnorm : ∀ b, eLpNorm (f b) 1 P ≤ ENNReal.ofReal (G b) * ENNReal.ofReal K := fun b => by
    have h1 := eLpNorm_one_mul_exp_le_of_hasSubgaussianMGF (hZ b) (hX b).abs (a := a)
      (by simpa using ha b)
    have : f b = G b • fun ω => |X b ω| * Real.exp (Z b ω) := rfl
    rw [this, eLpNorm_const_smul, Real.eNorm_eq_ofReal (hG0 b)]
    exact mul_le_mul' le_rfl h1
  have hsum : ∑' b, eLpNorm (f b) 1 P ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hnorm)
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg hG0 hG]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine ⟨?_, integrable_tsum_of_tsum_eLpNorm_one_ne_top hfm hsum⟩
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top le_rfl hsum] with ω hω
  refine hω.congr fun b => ?_
  simp only [hf, Real.norm_eq_abs]
  exact abs_of_nonneg (mul_nonneg (hG0 b) (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le))

/-- **A Gaussian-weighted series with summable coefficients is a.s. summable and integrable:**
if `Z b` are Gaussians with `𝔼 (Z b)² ≤ v` and `X b` satisfy `𝔼 (X b)² ≤ a`, then for
`G ≥ 0` summable, `∑_b G b |X b| exp (Z b)` converges a.s. and is integrable.  The `Z b` need not
be centered: their means are at most `√v`, and `exp (𝔼 Z b)` is absorbed into `G b`. -/
theorem ae_summable_and_integrable_tsum_mul_exp {κ : Type*}
    [Countable κ] {X Z : κ → Ω → ℝ} {G : κ → ℝ} (hG0 : ∀ b, 0 ≤ G b) (hG : Summable G)
    (hZ : ∀ b, HasGaussianLaw (Z b) P)
    (hX : ∀ b, MemLp (X b) 2 P) {a v : ℝ}
    (ha : ∀ b, ∫ ω, X b ω ^ 2 ∂P ≤ a) (hv : ∀ b, ∫ ω, Z b ω ^ 2 ∂P ≤ v) :
    (∀ᵐ ω ∂P, Summable fun b => G b * (|X b ω| * Real.exp (Z b ω))) ∧
      Integrable (fun ω => ∑' b, G b * (|X b ω| * Real.exp (Z b ω))) P := by
  have hm : ∀ b, P[Z b] ≤ √v := fun b =>
    have hP := (hZ b).isProbabilityMeasure
    integral_le_sqrt_of_integral_sq_le (hZ b).memLp_two (hv b)
  have hexp : ∀ b ω, G b * Real.exp P[Z b] * (|X b ω| * Real.exp (Z b ω - P[Z b])) =
      G b * (|X b ω| * Real.exp (Z b ω)) := fun b ω => by
    rw [Real.exp_sub]
    field_simp
  simpa only [hexp] using ae_summable_and_integrable_tsum_mul_exp_of_hasSubgaussianMGF
    (G := fun b => G b * Real.exp P[Z b]) (Z := fun b ω => Z b ω - P[Z b])
    (fun b => mul_nonneg (hG0 b) (Real.exp_pos _).le)
    ((hG.mul_right (Real.exp √v)).of_nonneg_of_le
      (fun b => mul_nonneg (hG0 b) (Real.exp_pos _).le)
      fun b => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hm b)) (hG0 b))
    (fun b => (hZ b).hasSubgaussianMGF_sub_integral_of_integral_sq_le (hv b)) hX ha
/-- **The partition function of a Gaussian family is finite** ([Panchenko, 2013, Eq. (1.40)]): if
`Z b` are Gaussians with `𝔼 (Z b)² ≤ v` and `G ≥ 0` is summable, then `∑_b G b exp (Z b)` converges
a.s. and is integrable. -/
theorem ae_summable_and_integrable_tsum_exp {κ : Type*} [Countable κ] {Z : κ → Ω → ℝ} {G : κ → ℝ}
    (hG0 : ∀ b, 0 ≤ G b) (hG : Summable G) (hZ : ∀ b, HasGaussianLaw (Z b) P) {v : ℝ}
    (hv : ∀ b, ∫ ω, Z b ω ^ 2 ∂P ≤ v) :
    (∀ᵐ ω ∂P, Summable fun b => G b * Real.exp (Z b ω)) ∧
      Integrable (fun ω => ∑' b, G b * Real.exp (Z b ω)) P := by
  simpa using ae_summable_and_integrable_tsum_mul_exp (X := fun _ _ => (1 : ℝ)) hG0 hG hZ
    (fun b => have hP := (hZ b).isProbabilityMeasure; memLp_const 1) (a := 1)
    (fun b => have hP := (hZ b).isProbabilityMeasure; by simp) hv

end ProbabilityTheory

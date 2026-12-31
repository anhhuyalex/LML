/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartition
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedBound
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Gaussian integration by parts for a Gibbs measure with a linear Gaussian energy

Let `μ` be a finite measure on a measurable space `α` (the base law of the spins), and let the
energy be `D a + ∑ₖ zₖ Xₖ a` with bounded measurable `D`, `Xₖ` and a Gaussian parameter vector
`z`. The Gibbs average `⟨Y⟩_z = ∫ Y d(μ.tilted (D + ∑ₖ zₖ Xₖ))` is a smooth function of `z`, with
`∂ₗ ⟨Y⟩ = ⟨Y Xₗ⟩ - ⟨Y⟩⟨Xₗ⟩`, and Gaussian integration by parts gives
`𝔼 Zₖ ⟨Y⟩_Z = ∑ₗ 𝔼[Zₖ Zₗ] 𝔼[⟨Y Xₗ⟩_Z - ⟨Y⟩_Z ⟨Xₗ⟩_Z]`.
The base law is arbitrary: finite or continuous.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Finset
open scoped BigOperators

namespace MeasureTheory

variable {α K : Type*} [MeasurableSpace α] [Fintype K] {μ : Measure α} [IsFiniteMeasure μ]
  {D Y : α → ℝ} {X : K → α → ℝ} {Eb B M : ℝ}

/-- The `l`-th coordinate, as a continuous linear form on `ℝᴷ`. -/
local notation "π[" l "]" => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) l

/-- The energy `D + ∑ₖ zₖ Xₖ`. -/
local notation "E[" z ", " a "]" => D a + Finset.sum Finset.univ fun k => z k * X k a

/-- The Gibbs law with energy `D + ∑ₖ zₖ Xₖ`. -/
local notation "ν[" z "]" => μ.tilted fun a => E[z, a]

/-- **The Gibbs average as a smooth function of the parameters.** For `μ ≠ 0` and bounded
measurable data, `z ↦ ⟨Y⟩_z` is Fréchet differentiable and its partial derivative in the direction
`l` is `⟨Y Xₗ⟩ - ⟨Y⟩⟨Xₗ⟩` (the covariance of `Y` with the feature `Xₗ`). For energies that are not
linear in the parameter see `MeasureTheory.hasFDerivAt_integral_tilted_of_dominated`. -/
theorem hasFDerivAt_integral_tilted_linear [NeZero μ]
    (hD : Measurable D) (hX : ∀ k, Measurable (X k)) (hY : Measurable Y)
    (hDb : ∀ a, |D a| ≤ Eb) (hXb : ∀ k a, |X k a| ≤ B) (hYb : ∀ a, |Y a| ≤ M) (z₀ : K → ℝ) :
    HasFDerivAt (fun z : K → ℝ => ∫ a, Y a ∂ν[z])
      (∑ l, (∫ a, Y a * X l a ∂ν[z₀] - (∫ a, Y a ∂ν[z₀]) * ∫ a, X l a ∂ν[z₀]) • π[l]) z₀ := by
  have hN := hasFDerivAt_integral_mul_exp_linear (μ := μ) hD hX hY hDb hXb hYb z₀
  have hZ := hasFDerivAt_integral_mul_exp_linear (μ := μ) (Y := fun _ => 1) (M := 1) hD hX
    measurable_const hDb hXb (fun _ => by simp) z₀
  simp only [one_mul] at hZ
  have hpos := (integral_exp_pos (integrable_exp_linear (μ := μ) hD hX hDb hXb z₀)).ne'
  simp only [integral_tilted_eq_div, div_eq_mul_inv]
  refine (hN.mul ((hasDerivAt_inv hpos).comp_hasFDerivAt z₀ hZ)).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, sum_apply, smul_eq_mul, ContinuousLinearMap.proj_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib, Function.comp_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  field_simp
  ring

/-- **Derivative of a Gibbs average along a path of parameters.** If `t ↦ z t` has derivative
`z'` at `t`, then `t ↦ ⟨Y⟩_{z t}` has derivative `∑ₗ z'ₗ (⟨Y Xₗ⟩ - ⟨Y⟩⟨Xₗ⟩)` at `t`. The path need
be differentiable only at `t`. -/
theorem hasDerivAt_integral_tilted_linear_path [NeZero μ]
    (hD : Measurable D) (hX : ∀ k, Measurable (X k)) (hY : Measurable Y)
    (hDb : ∀ a, |D a| ≤ Eb) (hXb : ∀ k a, |X k a| ≤ B) (hYb : ∀ a, |Y a| ≤ M)
    {z : ℝ → K → ℝ} {z' : K → ℝ} {t : ℝ} (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s => ∫ a, Y a ∂ν[z s])
      (∑ l, z' l * (∫ a, Y a * X l a ∂ν[z t] - (∫ a, Y a ∂ν[z t]) * ∫ a, X l a ∂ν[z t])) t :=
  ((hasFDerivAt_integral_tilted_linear hD hX hY hDb hXb hYb (z t)).comp_hasDerivAt t
    hz).congr_deriv (by simp [mul_comm])

/-- The Gibbs average is continuous in the parameters. -/
theorem continuous_integral_tilted_linear [NeZero μ]
    (hD : Measurable D) (hX : ∀ k, Measurable (X k)) (hY : Measurable Y)
    (hDb : ∀ a, |D a| ≤ Eb) (hXb : ∀ k a, |X k a| ≤ B) (hYb : ∀ a, |Y a| ≤ M) :
    Continuous fun z : K → ℝ => ∫ a, Y a ∂ν[z] :=
  continuous_iff_continuousAt.2 fun z =>
    (hasFDerivAt_integral_tilted_linear hD hX hY hDb hXb hYb z).continuousAt

/-- **Derivative of an expected Gibbs average along a random parameter path.** Let `z s ω` be a
random path of parameters, differentiable in `s` near `t` with derivative `z' s ω`, and dominated
near `t` by an integrable function. Then `s ↦ 𝔼 ⟨Y⟩_{z s}` is differentiable at `t`, and its
derivative is `𝔼 ∑ₗ z'ₗ (⟨Y Xₗ⟩ - ⟨Y⟩⟨Xₗ⟩)`. The Gaussian parameters may be unbounded. -/
theorem hasDerivAt_integral_integral_tilted_linear_path [NeZero μ] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (hD : Measurable D) (hX : ∀ k, Measurable (X k)) (hY : Measurable Y)
    (hDb : ∀ a, |D a| ≤ Eb) (hXb : ∀ k a, |X k a| ≤ B) (hYb : ∀ a, |Y a| ≤ M)
    {z z' : ℝ → Ω → K → ℝ} {t δ : ℝ} (hδ : 0 < δ)
    (hz : ∀ ω, ∀ s ∈ Metric.ball t δ, HasDerivAt (fun r => z r ω) (z' s ω) s)
    (hzm : ∀ s, AEMeasurable (z s) P) {g : Ω → ℝ} (hg : Integrable g P)
    (hgb : ∀ ω, ∀ s ∈ Metric.ball t δ, ∀ l, |z' s ω l| ≤ g ω) :
    HasDerivAt (fun s => ∫ ω, ∫ a, Y a ∂ν[z s ω] ∂P)
      (∫ ω, ∑ l, z' t ω l * (∫ a, Y a * X l a ∂ν[z t ω] -
        (∫ a, Y a ∂ν[z t ω]) * ∫ a, X l a ∂ν[z t ω]) ∂P) t := by
  obtain ⟨a₀⟩ := Measure.nonempty_of_neZero μ
  have hM : 0 ≤ M := (abs_nonneg _).trans (hYb a₀)
  exact hasDerivAt_integral_comp_pi_path
    (hasFDerivAt_integral_tilted_linear hD hX hY hDb hXb hYb) (C := 2 * M * B)
    (fun w l => abs_integral_mul_sub_integral_mul_le_of_abs_le hM
      ((abs_nonneg _).trans (hXb l a₀)) hYb (hXb l)) (Metric.ball_mem_nhds t hδ) hz hzm
    (.of_bound ((continuous_integral_tilted_linear hD hX hY hDb hXb
      hYb).measurable.comp_aemeasurable (hzm t)).aestronglyMeasurable M (ae_of_all _ fun ω =>
        abs_integral_tilted_le_of_forall_abs_le hM hYb)) hg hgb

section IntegrationByParts

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : K → Ω → ℝ}

/-- The energy `D + ∑ₖ Zₖ(ω) Xₖ` with the random parameters `Z`. -/
local notation "E_[" ω ", " a "]" => D a + Finset.sum Finset.univ fun k => Z k ω * X k a

/-- The Gibbs law with the random parameters `Z`. -/
local notation "ν_[" ω "]" => μ.tilted fun a => E_[ω, a]

/-- **Gaussian integration by parts in coordinates.** For a centered Gaussian vector `Z` and a
function `F` whose derivative at `w` is `∑ₗ cₗ(w) dwₗ`, with exponentially bounded value and partial
derivatives, `𝔼 [Zᵢ F(Z)] = ∑ₗ 𝔼[Zᵢ Zₗ] 𝔼[cₗ(Z)]`. -/
theorem integral_mul_comp_eq_sum_of_hasFDerivAt_sum_smul_proj
    (hZ : HasGaussianLaw (fun ω k => Z k ω) P) (hmean : ∀ k, ∫ ω, Z k ω ∂P = 0) (i : K)
    {F : (K → ℝ) → ℝ} {c : (K → ℝ) → K → ℝ} (hF : ∀ w, HasFDerivAt F (∑ l, c w l • π[l]) w)
    {C d C' d' : ℝ} (hC : ∀ w, |F w| ≤ C * Real.exp (d * ∑ k, |w k|))
    (hC' : ∀ w l, |c w l| ≤ C' * Real.exp (d' * ∑ k, |w k|)) :
    ∫ ω, Z i ω * F (fun k => Z k ω) ∂P =
      ∑ l, (∫ ω, Z i ω * Z l ω ∂P) * ∫ ω, c (fun k => Z k ω) l ∂P := by
  classical
  have h := integral_mul_comp_eq_sum_integral_mul hZ hmean i
    (fun w => (hF w).differentiableAt) hC (D := fun _ => C') (d := fun _ => d') fun l w => by
      rw [(hF w).fderiv, sum_smul_proj_apply_single]
      exact hC' w l
  simpa only [(hF _).fderiv, sum_smul_proj_apply_single] using h

/-- **Gaussian integration by parts for a Gibbs average with a linear Gaussian energy.**
The base law `μ` is an arbitrary nonzero finite measure; `D`, `Xₖ`, `Y` are bounded and measurable.
For a centered Gaussian vector `Z`,
`𝔼 [Zᵢ ⟨Y⟩_Z] = ∑ₗ 𝔼[Zᵢ Zₗ] 𝔼[⟨Y Xₗ⟩_Z - ⟨Y⟩_Z ⟨Xₗ⟩_Z]`. -/
theorem integral_mul_integral_tilted_linear_eq_sum [NeZero μ]
    (hZ : HasGaussianLaw (fun ω k => Z k ω) P) (hmean : ∀ k, ∫ ω, Z k ω ∂P = 0) (i : K)
    (hD : Measurable D) (hX : ∀ k, Measurable (X k)) (hY : Measurable Y)
    (hDb : ∀ a, |D a| ≤ Eb) (hXb : ∀ k a, |X k a| ≤ B) (hYb : ∀ a, |Y a| ≤ M) :
    ∫ ω, Z i ω * ∫ a, Y a ∂ν_[ω] ∂P = ∑ l, (∫ ω, Z i ω * Z l ω ∂P) *
      ∫ ω, (∫ a, Y a * X l a ∂ν_[ω] -
        (∫ a, Y a ∂ν_[ω]) * ∫ a, X l a ∂ν_[ω]) ∂P := by
  obtain ⟨a₀⟩ := Measure.nonempty_of_neZero μ
  have hM : 0 ≤ M := (abs_nonneg _).trans (hYb a₀)
  refine integral_mul_comp_eq_sum_of_hasFDerivAt_sum_smul_proj hZ hmean i
    (hasFDerivAt_integral_tilted_linear (μ := μ) hD hX hY hDb hXb hYb)
    (C := M) (d := 0) (C' := 2 * M * B) (d' := 0) (fun w => ?_) fun w l => ?_
  · simpa using abs_integral_tilted_le_of_forall_abs_le hM hYb
  · simpa using abs_integral_mul_sub_integral_mul_le_of_abs_le hM
      ((abs_nonneg _).trans (hXb l a₀)) hYb (hXb l)

/-- A function of at most exponential growth, evaluated at the log-partition function, grows at
most exponentially in the `ℓ¹` norm of the parameters. -/
private theorem abs_comp_log_partition_le [NeZero μ] (hD : Measurable D)
    (hX : ∀ k, Measurable (X k)) (hDb : ∀ a, |D a| ≤ Eb) (hXb : ∀ k a, |X k a| ≤ B)
    {H : ℝ → ℝ} {C c d : ℝ} (hH : ∀ t, |H t| ≤ C * Real.exp (c * |t|)) (hcd : |c| ≤ d)
    (z : K → ℝ) :
    |H (Real.log (∫ a, Real.exp E[z, a] ∂μ))| ≤
      C * Real.exp (d * (|Real.log (μ.real univ)| + Eb)) * Real.exp (d * B * ∑ k, |z k|) := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hH 0)) (Real.exp_pos _)
  rw [mul_assoc, ← Real.exp_add]
  refine (hH _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
  refine (mul_le_mul ((le_abs_self c).trans hcd) (abs_log_partition_le hD hX hDb hXb z)
    (abs_nonneg _) ((abs_nonneg c).trans hcd)).trans_eq ?_
  rw [← Finset.sum_mul]
  ring

/-- **Gaussian integration by parts for a Gibbs average times a function of the log-partition
function.** For a centered Gaussian vector `Z`, `L(z) = log ∫ e^{D + ∑ zₖ Xₖ} dμ` and a
differentiable `G` such that `G` and `G'` grow at most exponentially,
`𝔼 [Zᵢ ⟨Y⟩ G(L)] = ∑ₗ 𝔼[Zᵢ Zₗ] 𝔼[(⟨Y Xₗ⟩ - ⟨Y⟩⟨Xₗ⟩) G(L) + ⟨Y⟩⟨Xₗ⟩ G'(L)]`,
where the averages and `L` are taken at the parameters `Z`. -/
theorem integral_mul_integral_tilted_linear_mul_comp_log_eq_sum [NeZero μ]
    (hZ : HasGaussianLaw (fun ω k => Z k ω) P) (hmean : ∀ k, ∫ ω, Z k ω ∂P = 0) (i : K)
    (hD : Measurable D) (hX : ∀ k, Measurable (X k)) (hY : Measurable Y)
    (hDb : ∀ a, |D a| ≤ Eb) (hXb : ∀ k a, |X k a| ≤ B) (hYb : ∀ a, |Y a| ≤ M)
    {G : ℝ → ℝ} (hG : Differentiable ℝ G) {CG cG CG' cG' : ℝ}
    (hGb : ∀ t, |G t| ≤ CG * Real.exp (cG * |t|))
    (hGd : ∀ t, |deriv G t| ≤ CG' * Real.exp (cG' * |t|)) :
    ∫ ω, Z i ω * ((∫ a, Y a ∂ν_[ω]) *
        G (Real.log (∫ a, Real.exp E_[ω, a] ∂μ))) ∂P =
      ∑ l, (∫ ω, Z i ω * Z l ω ∂P) *
        ∫ ω, ((∫ a, Y a * X l a ∂ν_[ω] -
              (∫ a, Y a ∂ν_[ω]) * ∫ a, X l a ∂ν_[ω]) *
            G (Real.log (∫ a, Real.exp E_[ω, a] ∂μ)) +
          (∫ a, Y a ∂ν_[ω]) * (∫ a, X l a ∂ν_[ω]) *
            deriv G (Real.log (∫ a, Real.exp E_[ω, a] ∂μ))) ∂P := by
  obtain ⟨a₀⟩ := Measure.nonempty_of_neZero μ
  have hM : 0 ≤ M := (abs_nonneg _).trans (hYb a₀)
  have hB (l : K) : 0 ≤ B := (abs_nonneg _).trans (hXb l a₀)
  have hY' (w : K → ℝ) : |∫ a, Y a ∂ν[w]| ≤ M := abs_integral_tilted_le_of_forall_abs_le hM hYb
  have hGw := abs_comp_log_partition_le (μ := μ) hD hX hDb hXb hGb (le_max_left |cG| |cG'|)
  have hG'w := abs_comp_log_partition_le (μ := μ) hD hX hDb hXb hGd (le_max_right |cG| |cG'|)
  have hF (w : K → ℝ) := ((hasFDerivAt_integral_tilted_linear (μ := μ) hD hX hY hDb hXb hYb w).mul
    ((hG _).hasDerivAt.comp_hasFDerivAt w
      (hasFDerivAt_log_partition_linear (μ := μ) hD hX hDb hXb w))).congr_fderiv
      (g' := ∑ l, ((∫ a, Y a * X l a ∂ν[w] - (∫ a, Y a ∂ν[w]) * ∫ a, X l a ∂ν[w]) *
          G (Real.log (∫ a, Real.exp E[w, a] ∂μ)) +
        (∫ a, Y a ∂ν[w]) * (∫ a, X l a ∂ν[w]) *
          deriv G (Real.log (∫ a, Real.exp E[w, a] ∂μ))) • π[l]) (by
    simp only [Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, ← add_smul,
      Function.comp_apply]
    exact Finset.sum_congr rfl fun l _ => by congr 1; ring)
  refine integral_mul_comp_eq_sum_of_hasFDerivAt_sum_smul_proj hZ hmean i hF
    (fun w => (abs_mul_le_mul_of_abs_le (hY' w) (hGw w)).trans_eq (mul_assoc _ _ _).symm)
    (C' := 2 * M * B * (CG * Real.exp (max |cG| |cG'| * (|Real.log (μ.real univ)| + Eb))) +
      M * B * (CG' * Real.exp (max |cG| |cG'| * (|Real.log (μ.real univ)| + Eb))))
    (d' := max |cG| |cG'| * B) fun w l => ?_
  have hXw : |∫ a, X l a ∂ν[w]| ≤ B := abs_integral_tilted_le_of_forall_abs_le (hB l) (hXb l)
  rw [add_mul, mul_assoc (2 * M * B), mul_assoc (M * B)]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_mul_le_mul_of_abs_le
      (abs_integral_mul_sub_integral_mul_le_of_abs_le hM (hB l) hYb (hXb l)) (hGw w))
    (abs_mul_le_mul_of_abs_le (abs_mul_le_mul_of_abs_le (hY' w) hXw) (hG'w w)))

end IntegrationByParts

end MeasureTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreeEnergyLimit
import LeanMachineLearning.ForMathlib.Analysis.Convex.PointwiseMovingPoint
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiTranspose
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PressureDifferentiability
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RestrictedBoltzmannMachine
import TauCeti.Probability.Moments.Convex

/-!
# The symmetry between the layers of a restricted Boltzmann machine

A restricted Boltzmann machine with two layers of signs has the same free energy if the layers are
exchanged and the matrix of the couplings is transposed. For `N` visible and `M` hidden units, the
exchange replaces the inverse temperature `β` by `β √(M / N)`. In the limit `M / N → α`, the
variational value `𝒫(α, β)` of the Ising perceptron with the activation `log cosh (β x)` satisfies
`𝒫(α, β) = α 𝒫(1 / α, β √α)`. This is an identity between two variational problems over different
functions of the overlap. The proof uses the Parisi formula for both of them.

After the exchange the inverse temperature `β √(M / N)` depends on `N`. The free energy is a convex
function of the inverse temperature, so the Parisi formula also holds for inverse temperatures that
converge.

## Main results

* `SpinGlasses.perceptronFreeEnergy_log_cosh_transpose`: the symmetry for finitely many units.
* `SpinGlasses.tendsto_integral_perceptronFreeEnergy_comp_mul`: the Parisi formula for the
  activations `f (b N * y)` with `b N → β`, for a convex function `f` of linear growth.
* `SpinGlasses.perceptronParisiValue_log_cosh_eq_mul_inv`: `𝒫(α, β) = α 𝒫(1 / α, β √α)`.

## References

* A. Barra, G. Genovese, F. Guerra, *Equilibrium statistical mechanics of bipartite spin systems*,
  2011, arXiv:1012.1261, Section 3, for the symmetry of the high temperature region.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open TauCeti.Probability (rademacherMeasure)
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

variable {N M : ℕ} {α β : ℝ}

/-- For a convex function `f` and fixed patterns, the free energy of the perceptron with the
activation `y ↦ f (t y)` is a convex function of `t`. -/
theorem convexOn_perceptronFreeEnergy_comp_mul {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (x : Fin M → Fin N → ℝ) :
    ConvexOn ℝ univ fun t => perceptronFreeEnergy (fun y => f (t * y)) x := by
  refine ⟨convex_univ, fun s _ t _ a b ha hb hab => ?_⟩
  refine (perceptronFreeEnergy_mono x (?_ : _ ≤ (a • fun y => f (s * y)) + b • fun y => f (t * y)))
    |>.trans ((convexOn_perceptronFreeEnergy x).2 trivial trivial ha hb hab)
  intro y
  have h := hf.2 (mem_univ (s * y)) (mem_univ (t * y)) ha hb hab
  simp only [smul_eq_mul] at h
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc] using h

/-- **The Parisi formula with a convergent sequence of inverse temperatures.** Let `f` be a convex
function with `|f x| ≤ C (1 + |x|)`, let `M N / N → α` with `α ≥ 0`, and let `b N → β`. Then the
mean free energy per spin for the activations `y ↦ f (b N * y)` converges to the variational value
for the activation `y ↦ f (β y)`. -/
theorem tendsto_integral_perceptronFreeEnergy_comp_mul {f : ℝ → ℝ} {M : ℕ → ℕ} {b : ℕ → ℝ}
    (hf : ConvexOn ℝ univ f) (hfO : f =O[⊤] fun x => 1 + |x|) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (hb : Tendsto b atTop (𝓝 β)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy (fun y => f (b N * y)) x
      ∂patternLaw[M N, N]) atTop (𝓝 (perceptronParisiValue (fun y => f (β * y)) α)) := by
  have hfc : Continuous f := continuousOn_univ.1 (hf.continuousOn isOpen_univ)
  have hO (t : ℝ) : (fun y => f (t * y)) =O[⊤] fun x => 1 + |x| := by
    refine (hfO.comp_tendsto (k := fun y => t * y) tendsto_top).trans ?_
    refine Asymptotics.isBigO_top.2 ⟨max 1 |t|, fun y => ?_⟩
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg (by positivity : 0 ≤ 1 + |t| * |y|), abs_of_nonneg
      (by positivity : 0 ≤ 1 + |y|), mul_add, mul_one]
    exact add_le_add (le_max_left _ _)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  have hm (t : ℝ) : Measurable fun y => f (t * y) := by fun_prop
  refine ConvexOn.tendsto_comp (F := fun (N : ℕ) t => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy
    (fun y => f (t * y)) x ∂patternLaw[M N, N]) isOpen_univ
    ((eventually_ne_atTop 0).mono fun N hN => ?_)
    (fun t _ => tendsto_integral_perceptronFreeEnergy (hm t) (hO t) hα hM) (mem_univ β) hb
  have hint (t : ℝ) : Integrable (fun x => perceptronFreeEnergy (fun y => f (t * y)) x)
      patternLaw[M N, N] :=
    have h := integrable_and_integrable_exp_of_isBigO (hm t) (hO t)
    integrable_perceptronFreeEnergy_of_integrable hN (hm t) h.1 h.2 _
  refine ConvexOn.smul (c := (N : ℝ)⁻¹) (by positivity) ⟨convex_univ, fun s _ t _ a c ha hc h => ?_⟩
  simp only [smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hint s).const_mul a) ((hint t).const_mul c)]
  exact integral_mono (hint _) (((hint s).const_mul a).add ((hint t).const_mul c)) fun x =>
    (convexOn_perceptronFreeEnergy_comp_mul hf x).2 trivial trivial ha hc h

/-- **The symmetry between two layers of signs, for finitely many units.** The free energy for the
matrix of patterns `x`, with `N` spins and `M` patterns, is the free energy for the transposed
matrix, with `M` spins, `N` patterns and the inverse temperature `β √(M / N)`. -/
theorem perceptronFreeEnergy_log_cosh_transpose (β : ℝ) (x : Fin M → Fin N → ℝ) :
    perceptronFreeEnergy (fun y => Real.log (Real.cosh (β * √(M / N) * y)))
      (fun i a => x a i) = perceptronFreeEnergy (fun y => Real.log (Real.cosh (β * y))) x := by
  have hi (c y : ℝ) : Integrable (fun h => Real.exp (c * y * h)) rademacherMeasure :=
    TauCeti.Probability.integrable_exp_mul_id_rademacherMeasure _
  simp only [← TauCeti.Probability.cgf_id_rademacherMeasure]
  rw [← bipartiteFreeEnergy_rademacherMeasure (hi _), ← bipartiteFreeEnergy_rademacherMeasure
    (hi _), ← bipartiteFreeEnergy_transpose _ _ ((β / √N) • Matrix.of x)]
  congr 1
  ext i a
  have hM : (√M : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 a.pos)).ne'
  simp only [Matrix.smul_apply, Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul,
    Real.sqrt_div (Nat.cast_nonneg M)]
  field_simp

/-- The symmetry for `α ≥ 1`. With `⌈α N⌉` patterns for `N` spins and `⌊m / α⌋` patterns for `m`
spins, the second sequence at `m = ⌈α N⌉` gives back `N`. -/
private theorem perceptronParisiValue_log_cosh_eq_mul_inv_of_one_le (hα : 1 ≤ α) (β : ℝ) :
    perceptronParisiValue (fun y => Real.log (Real.cosh (β * y))) α =
      α * perceptronParisiValue (fun y => Real.log (Real.cosh (β * √α * y))) α⁻¹ := by
  have hα0 : 0 < α := one_pos.trans_le hα
  have hconv : ConvexOn ℝ univ fun y => Real.log (Real.cosh y) := by
    simpa only [← TauCeti.Probability.cgf_id_rademacherMeasure,
      TauCeti.Probability.integrableExpSet_id_rademacherMeasure] using
      TauCeti.convexOn_cgf (X := id) (μ := rademacherMeasure)
  have hO (c : ℝ) : (fun y => Real.log (Real.cosh (c * y))) =O[⊤] fun y => 1 + |y| := by
    refine Asymptotics.isBigO_top.2 ⟨|c|, fun y => (Real.abs_log_cosh_le_abs _).trans ?_⟩
    rw [abs_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 + |y|)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (abs_nonneg c)
  have hK : Tendsto (fun m : ℕ => (⌊α⁻¹ * m⌋₊ : ℝ) / m) atTop (𝓝 α⁻¹) :=
    tendsto_natFloor_mul_natCast_div (inv_nonneg.2 hα0.le)
  have hM : Tendsto (fun N : ℕ => (⌈α * N⌉₊ : ℝ) / N) atTop (𝓝 α) :=
    tendsto_natCeil_mul_natCast_div hα0.le
  have hMt : Tendsto (fun N : ℕ => ⌈α * N⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hα0)
  have hKM (N : ℕ) : ⌊α⁻¹ * (⌈α * N⌉₊ : ℕ)⌋₊ = N := by
    refine (Nat.floor_eq_iff (by positivity)).2 ⟨?_, ?_⟩
    · exact (le_inv_mul_iff₀ hα0).2 (Nat.le_ceil _)
    · refine (inv_mul_lt_iff₀ hα0).2 ((Nat.ceil_lt_add_one (by positivity)).trans_le ?_)
      linarith only [hα]
  have hA := tendsto_integral_perceptronFreeEnergy (by fun_prop) (hO β) hα0.le hM
  have hb : Tendsto (fun m : ℕ => β * √((m : ℝ) / ⌊α⁻¹ * m⌋₊)) atTop (𝓝 (β * √α)) := by
    refine ((Real.continuous_sqrt.tendsto _).comp ?_).const_mul β
    simpa only [inv_div, inv_inv] using hK.inv₀ (inv_ne_zero hα0.ne')
  have hB := (tendsto_integral_perceptronFreeEnergy_comp_mul hconv
    (by simpa only [one_mul] using hO 1) (inv_nonneg.2 hα0.le) hK hb).comp hMt
  refine tendsto_nhds_unique hA ((hM.mul hB).congr' ?_)
  filter_upwards [eventually_ne_atTop 0, hMt.eventually_ne_atTop 0] with N hN hN'
  simp only [Function.comp_apply]
  rw [hKM N]
  have hsw := measurePreserving_pi_pi_swap fun (_ : Fin ⌈α * N⌉₊) (_ : Fin N) => gaussianReal 0 1
  rw [← hsw.map_eq, integral_map hsw.measurable.aemeasurable
    (measurable_perceptronFreeEnergy (by fun_prop)).aestronglyMeasurable]
  simp only [perceptronFreeEnergy_log_cosh_transpose]
  rw [← mul_assoc, div_mul_eq_mul_div, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hN'), one_div]

/-- **The symmetry between the layers in the limit:** `𝒫(α, β) = α 𝒫(1 / α, β √α)` for `α > 0`
and every real number `β`, where `𝒫(α, β)` is the variational value of the Ising perceptron with the
activation `log cosh (β x)`. The condition `α β⁴ ≤ 1` for the annealed value is invariant under this
symmetry. -/
theorem perceptronParisiValue_log_cosh_eq_mul_inv (hα : 0 < α) (β : ℝ) :
    perceptronParisiValue (fun y => Real.log (Real.cosh (β * y))) α =
      α * perceptronParisiValue (fun y => Real.log (Real.cosh (β * √α * y))) α⁻¹ := by
  rcases le_total 1 α with h | h
  · exact perceptronParisiValue_log_cosh_eq_mul_inv_of_one_le h β
  have h1 := perceptronParisiValue_log_cosh_eq_mul_inv_of_one_le ((one_le_inv₀ hα).2 h) (β * √α)
  have h2 : β * √α * √α⁻¹ = β := by
    rw [mul_assoc, Real.sqrt_inv, mul_inv_cancel₀ (Real.sqrt_pos.2 hα).ne', mul_one]
  rw [h2, inv_inv] at h1
  rw [h1, mul_inv_cancel_left₀ hα.ne']

end SpinGlasses

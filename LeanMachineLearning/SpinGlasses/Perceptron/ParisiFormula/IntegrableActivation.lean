/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreeEnergyLimit
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.IntegrableStepPath

/-!
# The Parisi formula of the Ising perceptron for integrable activation functions

The limit theorem holds for every measurable `f` such that `f(G)` and `exp f(G)` are integrable for
a standard Gaussian `G`. No bound for the growth of `f` is needed.

The function `f` is replaced by `min (max f (-J)) K`. The lower truncation changes the free energy
with `M` patterns by at most `M 𝔼 (-J - f(G))⁺`, and the upper one, after the lower one, by at most
`M exp J 𝔼 (exp f(G) - exp K)⁺`. The values of all step paths have the same bounds with `M = 1`.

## Main results

* `SpinGlasses.exists_bounded_forall_abs_perceptronFreeEnergy_sub_le`: the approximation by a
  bounded function.
* `SpinGlasses.tendsto_integral_abs_perceptronFreeEnergy_sub_of_integrable`,
  `SpinGlasses.tendsto_integral_perceptronFreeEnergy_of_integrable`,
  `SpinGlasses.tendsto_measureReal_perceptronFreeEnergy_sub_of_integrable`: the free energy per spin
  converges to the variational value in `L¹`, in mean and in probability.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Theorem 8.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics

namespace SpinGlasses

variable {f : ℝ → ℝ} {α ε : ℝ} {M : ℕ → ℕ}

/-- **Bounded activation functions are enough** (OpenAI, (8.8)-(8.11)). Let `f(G)` and `exp f(G)` be
integrable. For `α ≥ 0` and `ε > 0` there is a bounded measurable function `g` such that the
variational values of `f` and `g` at `α` differ by at most `ε`, and such that for all `N ≥ 1` and
all `M` the free energies with `M` patterns differ by at most a random variable with a mean of at
most `ε M`. -/
theorem exists_bounded_forall_abs_perceptronFreeEnergy_sub_le (hf : Measurable f)
    (hi : Integrable f (gaussianReal 0 1))
    (he : Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1)) (hα : 0 ≤ α) (hε : 0 < ε) :
    ∃ (g : ℝ → ℝ) (C : ℝ), Measurable g ∧ (∀ x, |g x| ≤ C) ∧
      |perceptronParisiValue g α - perceptronParisiValue f α| ≤ ε ∧
      ∀ N M : ℕ, N ≠ 0 → ∃ Ψ : (Fin M → Fin N → ℝ) → ℝ, Integrable Ψ patternLaw[M, N] ∧
        (∀ x, |perceptronFreeEnergy g x - perceptronFreeEnergy f x| ≤ Ψ x) ∧
        ∫ x, Ψ x ∂patternLaw[M, N] ≤ ε * M := by
  set δ := ε / (α + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hαδ : α * δ ≤ ε := by
    rw [hδ, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  -- the lower truncation
  obtain ⟨J, hJV, hJ, hJ0⟩ := ((eventually_forall_abs_stepPathRecursion_truncation_sub_le (T := 1)
    hf (by simpa using hi) (by simpa using he) hδ0).and
      (((tendsto_integral_max_neg_sub_atTop hi).eventually_le_const (half_pos hε)).and
        (eventually_ge_atTop 0))).exists
  set u : ℝ → ℝ := fun y => max (f y) (-J) with hu
  have hum : Measurable u := hf.max measurable_const
  obtain ⟨hui, hue⟩ := integrable_max_and_integrable_exp_max hi he (-J)
  -- the upper truncation
  obtain ⟨K, hKV, hK, hK0⟩ := (hJV.and ((((tendsto_integral_exp_sub_exp_min_atTop hum.aemeasurable
    hue).const_mul (Real.exp J)).eventually_le_const (u := ε / 2)
        (by simpa using hε)).and
      (eventually_ge_atTop 0))).exists
  set g : ℝ → ℝ := fun y => min (u y) K with hg
  have hgm : Measurable g := hum.min measurable_const
  have hgu (y : ℝ) : g y ≤ u y := min_le_left _ _
  have hgJ (y : ℝ) : -J ≤ g y := le_min (le_max_right _ _)
    ((neg_nonpos.2 hJ0).trans hK0)
  have hgC (y : ℝ) : |g y| ≤ J + K := abs_le.2 ⟨by linarith [hgJ y],
    by linarith [min_le_right (u y) K]⟩
  obtain ⟨hgi, hge⟩ := integrable_and_integrable_exp_of_isBigO hgm
    (isBigO_one_add_abs_of_forall_abs_le hgC)
  refine ⟨g, J + K, hgm, hgC, ?_, fun N M hN => ?_⟩
  · have h1 := perceptronParisiValue_le_add_of_integrable (ε := δ) hf hi he hgm hgi hge hα
      fun k ζ q hq hq1 => by linarith only [(abs_le.1 (hKV k ζ q hq hq1)).1]
    have h2 := perceptronParisiValue_le_add_of_integrable (ε := δ) hgm hgi hge hf hi he hα
      fun k ζ q hq hq1 => by linarith only [(abs_le.1 (hKV k ζ q hq hq1)).2]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · let φ : ℝ → ℝ := fun y => max (-J - f y) 0 +
      Real.exp J * (Real.exp (u y) - Real.exp (g y))
    have hφ0 (y : ℝ) : 0 ≤ φ y := add_nonneg (le_max_right _ _)
      (mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (Real.exp_le_exp.2 (hgu y))))
    have hri : Integrable (fun y => max (-J - f y) 0) (gaussianReal 0 1) :=
      ((integrable_const _).sub hi).sup (integrable_const 0)
    have hφi : Integrable φ (gaussianReal 0 1) := hri.add ((hue.sub hge).const_mul _)
    have hφ : ∫ y, φ y ∂gaussianReal 0 1 ≤ ε := by
      refine (integral_add hri ((hue.sub hge).const_mul (Real.exp J))).trans_le ?_
      rw [integral_const_mul]
      exact (add_le_add hJ hK).trans_eq (add_halves ε)
    have key := exists_integrable_abs_log_sum_exp_sub_le
      (μ := fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1)
      (g := fun _ (σ : Fin N → ℤˣ) x => f patternField[N, σ, x])
      (g' := fun _ σ x => g patternField[N, σ, x]) (fun _ σ => hf.comp (by fun_prop))
      (fun _ σ => hgm.comp (by fun_prop)) (φ := fun _ σ x => φ patternField[N, σ, x])
      (fun _ _ _ => hφ0 _) (fun _ σ => integrable_comp_patternField hN hφi σ) (δ := fun _ => ε)
      (fun _ σ => (integral_comp_patternField hN hφi.1 σ).trans_le hφ) (fun _ x P _ => by
        have h1 := log_integral_exp_max_sub_mem_Icc (μ := P)
          (f := fun σ => f patternField[N, σ, x]) Measurable.of_discrete.aemeasurable (J := J)
          .of_finite .of_finite
        have h2 := log_integral_exp_sub_mem_Icc_of_le (μ := P)
          (f := fun σ => u patternField[N, σ, x]) (g := fun σ => g patternField[N, σ, x])
          Measurable.of_discrete.aemeasurable .of_finite (fun _ => hgJ _) fun _ => hgu _
        rw [integral_add .of_finite .of_finite, integral_const_mul, abs_le]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]) fun _ => -Real.log (2 ^ N)
    simpa only [← perceptronFreeEnergy_eq_log_sum_exp, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_comm ε] using key

/-- The free energy is integrable if `f(G)` and `exp f(G)` are. -/
theorem integrable_perceptronFreeEnergy_of_integrable {N : ℕ} (hN : N ≠ 0) (hf : Measurable f)
    (hi : Integrable f (gaussianReal 0 1))
    (he : Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1)) (m : ℕ) :
    Integrable (fun x => perceptronFreeEnergy f x) patternLaw[m, N] := by
  obtain ⟨g, C, hg, hgC, -, h⟩ := exists_bounded_forall_abs_perceptronFreeEnergy_sub_le hf hi he
    le_rfl one_pos
  obtain ⟨Ψ, hΨ, h1, -⟩ := h N m hN
  have hF := (variance_perceptronFreeEnergy_le hN hg (integrable_exp_abs_of_isBigO hg
    (isBigO_one_add_abs_of_forall_abs_le hgC)) m).1.integrable one_le_two
  refine (hF.abs.add hΨ).mono' (measurable_perceptronFreeEnergy hf).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have h2 := abs_sub_abs_le_abs_sub (perceptronFreeEnergy f x) (perceptronFreeEnergy g x)
  rw [abs_sub_comm] at h2
  rw [Real.norm_eq_abs, Pi.add_apply]
  linarith [h1 x]

/-- **The Parisi formula for integrable activation functions** (OpenAI, Theorem 8.3). If `f(G)` and
`exp f(G)` are integrable, then the free energy per spin converges in `L¹` to the variational
value. -/
theorem tendsto_integral_abs_perceptronFreeEnergy_sub_of_integrable (hf : Measurable f)
    (hi : Integrable f (gaussianReal 0 1))
    (he : Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1)) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * perceptronFreeEnergy f x -
      perceptronParisiValue f α| ∂patternLaw[M N, N]) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  set ε := η / (α + 3) with hε
  have hε0 : 0 < ε := by positivity
  have hεη : ε * (α + 1) + ε + ε = η := by rw [hε]; field_simp; ring
  obtain ⟨g, C, hg, hgC, hP, h⟩ := exists_bounded_forall_abs_perceptronFreeEnergy_sub_le hf hi he
    hα hε0
  have hgO := isBigO_one_add_abs_of_forall_abs_le hgC
  have hL (N : ℕ) (hN : N ≠ 0) : MemLp (fun x => (N : ℝ)⁻¹ * perceptronFreeEnergy g x -
      perceptronParisiValue g α) 2 patternLaw[M N, N] :=
    ((variance_perceptronFreeEnergy_le hN hg (integrable_exp_abs_of_isBigO hg hgO)
      (M N)).1.const_mul _).sub (memLp_const _)
  have hlim := tendsto_integral_abs_of_tendsto_integral_sq ((eventually_ne_atTop 0).mono hL)
    (tendsto_integral_sq_perceptronFreeEnergy_sub hg hgO hα hM)
  filter_upwards [eventually_ne_atTop 0, hlim.eventually_lt_const hε0,
    hM.eventually_le_const (lt_add_one α)] with N hN h1 h2
  obtain ⟨Ψ, hΨ, h3, h4⟩ := h N (M N) hN
  have hDg := ((hL N hN).integrable one_le_two).abs
  rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  calc ∫ x, |(N : ℝ)⁻¹ * perceptronFreeEnergy f x - perceptronParisiValue f α| ∂patternLaw[M N, N]
      ≤ ∫ x, ((N : ℝ)⁻¹ * Ψ x + |(N : ℝ)⁻¹ * perceptronFreeEnergy g x -
          perceptronParisiValue g α| + ε) ∂patternLaw[M N, N] := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          (((hΨ.const_mul _).add hDg).add (integrable_const _)) (ae_of_all _ fun x => ?_)
        have h5 : |(N : ℝ)⁻¹ * perceptronFreeEnergy f x - (N : ℝ)⁻¹ * perceptronFreeEnergy g x| ≤
            (N : ℝ)⁻¹ * Ψ x := by
          rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (h3 x) (by positivity)
        have h6 := abs_sub_le ((N : ℝ)⁻¹ * perceptronFreeEnergy f x)
          ((N : ℝ)⁻¹ * perceptronFreeEnergy g x) (perceptronParisiValue f α)
        have h7 := abs_sub_le ((N : ℝ)⁻¹ * perceptronFreeEnergy g x) (perceptronParisiValue g α)
          (perceptronParisiValue f α)
        dsimp only
        linarith
    _ = (N : ℝ)⁻¹ * ∫ x, Ψ x ∂patternLaw[M N, N] + ∫ x, |(N : ℝ)⁻¹ * perceptronFreeEnergy g x -
          perceptronParisiValue g α| ∂patternLaw[M N, N] + ε := by
        refine (integral_add ((hΨ.const_mul _).add hDg) (integrable_const ε)).trans ?_
        rw [integral_add' (hΨ.const_mul _) hDg, integral_const_mul]
        simp
    _ < η := by
        have h8 : (N : ℝ)⁻¹ * ∫ x, Ψ x ∂patternLaw[M N, N] ≤ ε * (α + 1) :=
          calc (N : ℝ)⁻¹ * ∫ x, Ψ x ∂patternLaw[M N, N] ≤ (N : ℝ)⁻¹ * (ε * M N) := by gcongr
            _ = ε * (M N / N) := by ring
            _ ≤ ε * (α + 1) := by gcongr
        linarith

/-- The mean free energy per spin converges to the variational value if `f(G)` and `exp f(G)` are
integrable. -/
theorem tendsto_integral_perceptronFreeEnergy_of_integrable (hf : Measurable f)
    (hi : Integrable f (gaussianReal 0 1))
    (he : Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1)) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy f x ∂patternLaw[M N, N]) atTop
      (𝓝 (perceptronParisiValue f α)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg)
    ((eventually_ne_atTop 0).mono fun N hN => ?_)
    (tendsto_integral_abs_perceptronFreeEnergy_sub_of_integrable hf hi he hα hM)
  have hF := integrable_perceptronFreeEnergy_of_integrable hN hf hi he (M N)
  refine le_trans (le_of_eq ?_) abs_integral_le_integral_abs
  rw [integral_sub (hF.const_mul _) (integrable_const _), integral_const_mul, Real.dist_eq]
  simp

/-- The free energy per spin converges in probability to the variational value if `f(G)` and
`exp f(G)` are integrable. -/
theorem tendsto_measureReal_perceptronFreeEnergy_sub_of_integrable (hf : Measurable f)
    (hi : Integrable f (gaussianReal 0 1))
    (he : Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1)) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (hε : 0 < ε) :
    Tendsto (fun N : ℕ => patternLaw[M N, N].real {x | ε ≤ |(N : ℝ)⁻¹ * perceptronFreeEnergy f x -
      perceptronParisiValue f α|}) atTop (𝓝 0) :=
  tendsto_measureReal_le_abs_of_tendsto_integral_abs ((eventually_ne_atTop 0).mono fun N hN =>
    ((integrable_perceptronFreeEnergy_of_integrable hN hf hi he (M N)).const_mul _).sub
      (integrable_const _))
    (tendsto_integral_abs_perceptronFreeEnergy_sub_of_integrable hf hi he hα hM) hε

end SpinGlasses

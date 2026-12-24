/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpDensityProductAverage
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpProbabilityDensity
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpSectionMeasurable
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdateL1Contraction
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# The marginal density of one coordinate of a density on a product

For a probability density `f` on `L → α` with respect to `η^{⊗ L}` (`L` finite), the density with
respect to `η` of the law of one coordinate is `y ↦ ∫ f (update ε ℓ y) dη^{⊗ L}(ε)`. It is
packaged as an element `marginalDensity η f ℓ` of `L¹(η)`: this is the object on which the
transport costs of Talagrand's Section 6.6 are measured.

## Main declarations

* `MeasureTheory.marginalDensity`: the marginal density as a class in `L¹(η)`.
* `MeasureTheory.coeFn_marginalDensity`, `MeasureTheory.marginalDensity_nonneg`,
  `MeasureTheory.integral_marginalDensity`: it is a probability density.
* `MeasureTheory.integral_mul_marginalDensity`: the integral of a test function against it.
* `MeasureTheory.marginalDensity_eq_of_forall_integral_eq`: it is determined by these integrals.
* `MeasureTheory.norm_marginalDensity_sub_eq`: the `L¹` distance of two marginal densities.
* `MeasureTheory.norm_marginalDensity_sub_le`: marginalizing is a contraction of `L¹`.
* `MeasureTheory.measurable_marginalDensity`: measurability in a parameter.
-/

@[expose] public section

open MeasureTheory Function

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] (η : Measure α) [IsProbabilityMeasure η]
  {L : Type*} [Fintype L] [DecidableEq L]

open scoped Classical in
/-- **The marginal density of one coordinate** of a density `f` on `L → α` with respect to
`η^{⊗ L}`: the class in `L¹(η)` of `y ↦ ∫ f (update ε ℓ y) dη^{⊗ L}(ε)`. -/
noncomputable def marginalDensity (f : (L → α) → ℝ) (ℓ : L) : Lp ℝ 1 η :=
  if h : MemLp (fun y => ∫ ε, f (update ε ℓ y) ∂Measure.pi fun _ : L => η) 1 η then h.toLp _
  else 0

variable {η} {f : (L → α) → ℝ} {ℓ : L}

/-- The marginal of an integrable function is in `L¹(η)`. -/
theorem memLp_integral_update_pi (hf : Integrable f (Measure.pi fun _ : L => η)) (ℓ : L) :
    MemLp (fun y => ∫ ε, f (update ε ℓ y) ∂Measure.pi fun _ : L => η) 1 η :=
  memLp_one_iff_integrable.2 (integrable_update_pi (fun _ : L => η) ℓ hf).integral_prod_right

/-- Almost everywhere, `marginalDensity η f ℓ` is the marginal function. -/
theorem coeFn_marginalDensity (hf : Integrable f (Measure.pi fun _ : L => η)) (ℓ : L) :
    ⇑(marginalDensity η f ℓ) =ᵐ[η] fun y => ∫ ε, f (update ε ℓ y) ∂Measure.pi fun _ : L => η := by
  have hmem := memLp_integral_update_pi hf ℓ
  have : marginalDensity η f ℓ = hmem.toLp _ := by
    simp only [marginalDensity, hmem, ↓reduceDIte]
  rw [this]
  exact hmem.coeFn_toLp

/-- The marginal density of a nonnegative function is nonnegative. -/
theorem marginalDensity_nonneg (hf : Integrable f (Measure.pi fun _ : L => η))
    (hf0 : ∀ ε, 0 ≤ f ε) (ℓ : L) : 0 ≤ᵐ[η] marginalDensity η f ℓ := by
  filter_upwards [coeFn_marginalDensity hf ℓ] with y hy
  rw [hy]
  exact integral_nonneg fun _ => hf0 _

/-- The marginal density of a probability density has integral one. -/
theorem integral_marginalDensity (hf : Integrable f (Measure.pi fun _ : L => η))
    (hf1 : ∫ ε, f ε ∂Measure.pi (fun _ : L => η) = 1) (ℓ : L) :
    ∫ y, marginalDensity η f ℓ y ∂η = 1 := by
  rw [integral_congr_ae (coeFn_marginalDensity hf ℓ)]
  have hP := integrable_update_pi (fun _ : L => η) ℓ hf
  rw [integral_integral_swap (f := fun y x => f (update x ℓ y)) (by exact hP.swap),
    ← integral_pi_eq_integral_update (fun _ : L => η) ℓ hf, hf1]

/-- **A test function against the marginal density.** For a bounded measurable `g`,
`∫ g · marginalDensity f ℓ dη = ∫ g (ε ℓ) f ε dη^{⊗ L}`. -/
theorem integral_mul_marginalDensity (hf : Integrable f (Measure.pi fun _ : L => η))
    {g : α → ℝ} (hg : Measurable g) {M : ℝ} (hgM : ∀ y, |g y| ≤ M) (ℓ : L) :
    ∫ y, g y * marginalDensity η f ℓ y ∂η = ∫ ε, g (ε ℓ) * f ε ∂Measure.pi fun _ : L => η := by
  have hgm : Measurable fun ε : L → α => g (ε ℓ) := hg.comp (measurable_pi_apply ℓ)
  have hh : Integrable (fun ε : L → α => g (ε ℓ) * f ε) (Measure.pi fun _ : L => η) :=
    hf.bdd_mul hgm.aestronglyMeasurable (ae_of_all _ fun ε => by
      rw [Real.norm_eq_abs]; exact hgM _)
  have hP := integrable_update_pi (fun _ : L => η) ℓ hh
  rw [integral_pi_eq_integral_update (fun _ : L => η) ℓ hh,
    integral_integral_swap (f := fun x t => g (update x ℓ t ℓ) * f (update x ℓ t))
      (by exact hP)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_marginalDensity hf ℓ] with y hy
  rw [hy, ← integral_const_mul]
  simp

/-- The integral of the marginal density over a measurable set. -/
theorem setIntegral_marginalDensity {s : Set α} (hs : MeasurableSet s) {F : (L → α) → ℝ}
    (hF : Integrable F (Measure.pi fun _ : L => η)) (ℓ : L) :
    ∫ y in s, marginalDensity η F ℓ y ∂η =
      ∫ ε, s.indicator (fun _ => (1 : ℝ)) (ε ℓ) * F ε ∂Measure.pi fun _ : L => η := by
  have := integral_mul_marginalDensity hF (g := s.indicator fun _ => (1 : ℝ))
    (measurable_const.indicator hs) (M := 1)
    (fun y => by by_cases hy : y ∈ s <;> simp [hy]) ℓ
  rw [← this, ← integral_indicator hs]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ s <;> simp [hy]

/-- **The law of one coordinate has the marginal density.** If `G` has the density `f` with respect
to `η^{⊗ L}`, the law of the coordinate `ℓ` under `G` has the density `marginalDensity η f ℓ` with
respect to `η`. -/
theorem map_pi_withDensity_eval_eq_withDensity_marginalDensity
    (hf : Integrable f (Measure.pi fun _ : L => η)) (hf0 : ∀ ε, 0 ≤ f ε) (ℓ : L) :
    ((Measure.pi fun _ : L => η).withDensity fun ε => ENNReal.ofReal (f ε)).map
        (fun ε : L → α => ε ℓ) =
      η.withDensity fun y => ENNReal.ofReal (marginalDensity η f ℓ y) := by
  refine Measure.ext fun s hs => ?_
  have hev : Measurable fun ε : L → α => ε ℓ := measurable_pi_apply ℓ
  rw [Measure.map_apply hev hs, withDensity_apply _ (hev hs), withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrableOn (ae_of_all _ fun ε => hf0 ε),
    ← ofReal_integral_eq_lintegral_ofReal (L1.integrable_coeFn _).integrableOn
      (ae_restrict_of_ae (marginalDensity_nonneg hf hf0 ℓ)),
    setIntegral_marginalDensity hs hf ℓ, ← integral_indicator (hev hs)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ε => ?_)
  by_cases h : ε ℓ ∈ s <;> simp [h]

/-- **Marginal densities are determined by the test functions.** Two integrable functions, on
`L → α` and on `L' → α`, whose averages against `1_s (ε ℓ)` agree for every measurable `s` have the
same marginal density at `ℓ` resp. `ℓ'`. -/
theorem marginalDensity_eq_of_forall_integral_eq {L' : Type*} [Fintype L'] [DecidableEq L']
    {f' : (L' → α) → ℝ} {ℓ' : L'}
    (hf : Integrable f (Measure.pi fun _ : L => η))
    (hf' : Integrable f' (Measure.pi fun _ : L' => η))
    (h : ∀ s : Set α, MeasurableSet s →
      ∫ ε, s.indicator (fun _ => (1 : ℝ)) (ε ℓ) * f ε ∂Measure.pi (fun _ : L => η) =
        ∫ ε, s.indicator (fun _ => (1 : ℝ)) (ε ℓ') * f' ε ∂Measure.pi fun _ : L' => η) :
    marginalDensity η f ℓ = marginalDensity η f' ℓ' := by
  refine Lp.ext ?_
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := η)
    (fun s _ _ => (L1.integrable_coeFn _).integrableOn)
    (fun s _ _ => (L1.integrable_coeFn _).integrableOn) fun s hs _ => ?_
  rw [setIntegral_marginalDensity hs hf ℓ, setIntegral_marginalDensity hs hf' ℓ', h s hs]

/-- The `L¹` distance of two marginal densities is the integral of the distance of the marginal
functions. -/
theorem norm_marginalDensity_sub_eq {f f' : (L → α) → ℝ}
    (hf : Integrable f (Measure.pi fun _ : L => η))
    (hf' : Integrable f' (Measure.pi fun _ : L => η)) (ℓ : L) :
    ‖marginalDensity η f ℓ - marginalDensity η f' ℓ‖ =
      ∫ y, |(∫ ε, f (update ε ℓ y) ∂Measure.pi fun _ : L => η) -
        ∫ ε, f' (update ε ℓ y) ∂Measure.pi fun _ : L => η| ∂η := by
  rw [norm_sub_eq_integral_abs_sub]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_marginalDensity hf ℓ, coeFn_marginalDensity hf' ℓ] with y h1 h2
  rw [h1, h2]

/-- **The marginal density is `1`-Lipschitz in `L¹`.** -/
theorem norm_marginalDensity_sub_le {f f' : (L → α) → ℝ}
    (hf : Integrable f (Measure.pi fun _ : L => η))
    (hf' : Integrable f' (Measure.pi fun _ : L => η))
    (ℓ : L) :
    ‖marginalDensity η f ℓ - marginalDensity η f' ℓ‖ ≤
      ∫ ε, |f ε - f' ε| ∂Measure.pi fun _ : L => η :=
  (norm_marginalDensity_sub_eq hf hf' ℓ).trans_le
    (integral_abs_integral_update_sub_le (fun _ : L => η) ℓ hf hf')

section Param

variable {Θ : Type*} [MeasurableSpace Θ] [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)]
  [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)]

/-- **Measurability of the marginal density in a parameter.** -/
theorem measurable_marginalDensity {F : Θ → (L → α) → ℝ}
    (hFm : Measurable fun p : Θ × (L → α) => F p.1 p.2)
    (hF : ∀ θ, Integrable (F θ) (Measure.pi fun _ : L => η)) (ℓ : L) :
    Measurable fun θ => marginalDensity η (F θ) ℓ := by
  have hsec : Measurable fun p : Θ × α =>
      ∫ ε, F p.1 (update ε ℓ p.2) ∂Measure.pi fun _ : L => η := by
    have h : StronglyMeasurable (Function.uncurry fun (p : Θ × α) (ε : L → α) =>
        F p.1 (update ε ℓ p.2)) := by
      have hm : Measurable fun z : (Θ × α) × (L → α) => (z.1.1, update z.2 ℓ z.1.2) :=
        (measurable_fst.comp measurable_fst).prodMk
          (measurable_update'.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
      exact (hFm.comp hm).stronglyMeasurable
    exact (h.integral_prod_right').measurable
  have hmem : ∀ θ, MemLp (fun y => ∫ ε, F θ (update ε ℓ y) ∂Measure.pi fun _ : L => η) 1 η :=
    fun θ => memLp_integral_update_pi (hF θ) ℓ
  have h := measurable_toLp_section (p := 1) one_ne_zero ENNReal.one_ne_top hsec hmem
  convert h using 2 with θ
  simp only [marginalDensity, hmem θ, ↓reduceDIte]

end Param

end MeasureTheory

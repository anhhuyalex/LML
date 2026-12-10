/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ProductTiltedMarginal
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedTilted
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedMeasurable
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityPath
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyBase

/-!
# Section 5.5, free energy: effective energy and marginalization

Talagrand, *Spin Glasses* Vol. I, Section 5.5, the interpolating system (5.86)--(5.87) and the
proof of Theorem 5.5.8. Convention: the repository's `N + 1` is the book's `N`.

The interpolating system carries, besides the spins and the smart-path Gaussian coordinates, one
more Gaussian layer `ξ̂` (the book's `ξ_k`, giving `θ_k = √q z_k + √(1 - q) ξ_k`). Integrating
`ξ̂` out replaces the energy `V(c S + Θ(ξ̂))` by the *effective field energy*
`V_eff(S) = log ∫ exp V(c S + Θ(ξ̂)) dν(ξ̂)`, which is again a field energy in the sense of
`SmartPathFieldPotential`. Hence every statement of the smart-path chain that is proved for a
general field energy applies to the interpolating system for observables of the smart-path state
(the observables of the extended state, which involve `ξ̂`, are not covered).

* `effectiveFieldEnergy`, `effectiveFieldPartial`, `effectiveFieldPartial₂`: the effective energy
  `V_eff` for a coefficient vector `c`, an auxiliary field `Θ` and a probability law `ν`, and its
  first and second partial derivatives (`c_k` times Gibbs averages of the partials of `V`);
* `SmartPathFieldPotential.effective`: `V_eff` satisfies the field-energy hypotheses with the
  same `B` and `D` and with `D₂ + D²` in place of `D₂` (needs `|c_k| ≤ 1`);
* `integral_pi_tilted_add_effectiveFieldEnergy`: the replica average of an observable of the
  first coordinates under the Gibbs law of `D(a) + V(c S₀(a) + Θ(b))` on a product space is the
  replica average under the Gibbs law of `D(a) + V_eff(S₀(a))` (instance of
  `integral_pi_tilted_prod_add`);
* `SmartPathFieldPotential.cavityEffective`, `integral_pi_tilted_cavityFieldEnergy_marginal`: the
  case of the cavity system of Section 5.3 (`cavityFieldVec`), with `c_k = cos s` and
  `Θ_k = sin s (√q z_k + √(1-q) ξ̂_k)` on the removed constraints and `c_k = 1`, `Θ_k = 0` off
  them: the `(σ, ξ₀)` marginal of the interpolating Gibbs law is the smart-path Gibbs law of
  `V_eff` (`smartPathFieldEnergy`);
* `SmartPathFieldPotential.interpEffective`, `integral_pi_tilted_interpEnergy_marginal`,
  `integral_interp_marginal`: the same (`c_k = √s`, `Θ_k = √(1-s)(√q z_k + √(1-q) ξ_k)`) for the
  interpolating system `interpEnergy` of `FreeEnergyBase` (spin marginal; the external field
  stays in the spin energy).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Filter Topology
open scoped SpinGlasses.FreeEnergyNotation

namespace SpinGlasses

variable {M : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- **Effective field energy.** Integrating an auxiliary Gaussian layer out of a field energy `V`:
`V_eff(S) = log ∫ exp V(c S + Θ(b)) dν(b)`, where `c S + Θ(b)` is the coordinatewise field
`(c_j S_j + Θ(b)_j)_j`. With `c_k = cos s`, `Θ_k = sin s · θ_k` on the removed constraints this is
the effective energy of the cavity system; with `c = √s` and `Θ_k = √(1 - s) θ_k` that of the
interpolating system. -/
noncomputable def effectiveFieldEnergy (V : (Fin M → ℝ) → ℝ) (c : Fin M → ℝ)
    (Θ : Ξ → Fin M → ℝ) (ν : Measure Ξ) (S : Fin M → ℝ) : ℝ :=
  Real.log (∫ b, Real.exp (V fun j => c j * S j + Θ b j) ∂ν)

/-- **First partial of the effective energy:** `c_k` times the Gibbs average of `∂_k V` over the
auxiliary variable, `c_k ⟨∂_k V(c S + Θ)⟩`, the average being against `ν` tilted by
`V(c S + Θ(·))`. -/
noncomputable def effectiveFieldPartial (V : (Fin M → ℝ) → ℝ) (V' : Fin M → (Fin M → ℝ) → ℝ)
    (c : Fin M → ℝ) (Θ : Ξ → Fin M → ℝ) (ν : Measure Ξ) (k : Fin M) (S : Fin M → ℝ) : ℝ :=
  c k * ∫ b, V' k (fun j => c j * S j + Θ b j)
    ∂ν.tilted (fun b => V fun j => c j * S j + Θ b j)

/-- **Second partial of the effective energy:**
`c_k² (⟨∂_k² V⟩ + ⟨(∂_k V)²⟩ - ⟨∂_k V⟩²)`, the averages being as in `effectiveFieldPartial`. -/
noncomputable def effectiveFieldPartial₂ (V : (Fin M → ℝ) → ℝ) (V' V'' : Fin M → (Fin M → ℝ) → ℝ)
    (c : Fin M → ℝ) (Θ : Ξ → Fin M → ℝ) (ν : Measure Ξ) (k : Fin M) (S : Fin M → ℝ) : ℝ :=
  c k * c k * (∫ b, V'' k (fun j => c j * S j + Θ b j)
      ∂ν.tilted (fun b => V fun j => c j * S j + Θ b j) +
    (∫ b, V' k (fun j => c j * S j + Θ b j) * V' k (fun j => c j * S j + Θ b j)
        ∂ν.tilted (fun b => V fun j => c j * S j + Θ b j) -
      (∫ b, V' k (fun j => c j * S j + Θ b j)
        ∂ν.tilted (fun b => V fun j => c j * S j + Θ b j)) ^ 2))

section Helpers

variable {c : Fin M → ℝ} {Θ : Ξ → Fin M → ℝ}

/-- The coordinatewise field `(S, b) ↦ (c_j S_j + Θ(b)_j)_j` is jointly measurable. -/
theorem measurable_affineField (hΘ : Measurable Θ) :
    Measurable fun p : (Fin M → ℝ) × Ξ => fun j => c j * p.1 j + Θ p.2 j :=
  measurable_pi_iff.2 fun j =>
    (((measurable_pi_apply j).comp measurable_fst).const_mul _).add
      ((measurable_pi_apply j).comp (hΘ.comp measurable_snd))

/-- The coordinatewise field is measurable in the auxiliary variable `b` for fixed `S`. -/
theorem measurable_affineField_right (hΘ : Measurable Θ) (S : Fin M → ℝ) :
    Measurable fun b => fun j => c j * S j + Θ b j :=
  (measurable_affineField hΘ).comp (measurable_const.prodMk measurable_id)

omit [MeasurableSpace Ξ] in
/-- Changing the coordinate `k` of `S` to `r` changes the coordinatewise field `c S + Θ(b)` in the
coordinate `k` only, to `c_k r + Θ(b)_k`. -/
theorem affineField_update (S : Fin M → ℝ) (k : Fin M) (r : ℝ) (b : Ξ) :
    (fun j => c j * Function.update S k r j + Θ b j) =
      Function.update (fun j => c j * S j + Θ b j) k (c k * r + Θ b k) := by
  funext j
  by_cases h : j = k
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- The operator norm of the functional `x ↦ ∑ a_k x_k` on `ℝ^M` (sup norm) is at most `∑ |a_k|`. -/
theorem norm_sum_smul_proj_le (a : Fin M → ℝ) :
    ‖∑ k, a k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℝ) k‖ ≤
      ∑ k, |a k| := by
  have := Weights.norm_weighted_sum_le a
    (fun k => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℝ) k) (B := 1)
    fun k => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      simpa only [ContinuousLinearMap.proj_apply, one_mul] using norm_le_pi_norm x k
  simpa only [Real.norm_eq_abs, mul_one] using this

omit [MeasurableSpace Ξ] in
/-- Chain rule along one coordinate: if `y ↦ f(update P k y)` has derivative `g(update P k x)`
at every `x` and every `P`, then `x ↦ f(c · update S k x + Θ(b))` has derivative
`c_k g(c · update S k r + Θ(b))` at `r`. -/
theorem hasDerivAt_affineField_update {f g : (Fin M → ℝ) → ℝ} (k : Fin M)
    (h : ∀ (P : Fin M → ℝ) (x : ℝ), HasDerivAt (fun y => f (Function.update P k y))
      (g (Function.update P k x)) x) (S : Fin M → ℝ) (b : Ξ) (r : ℝ) :
    HasDerivAt (fun x => f fun j => c j * Function.update S k x j + Θ b j)
      (c k * g fun j => c j * Function.update S k r j + Θ b j) r := by
  have h1 := (h (fun j => c j * S j + Θ b j) (c k * r + Θ b k)).comp r
    (((hasDerivAt_id r).const_mul (c k)).add_const (Θ b k))
  have e : (fun x => f fun j => c j * Function.update S k x j + Θ b j) =
      (fun y => f (Function.update (fun j => c j * S j + Θ b j) k y)) ∘
        (fun x => c k * id x + Θ b k) := by
    funext x
    simp only [Function.comp_apply, id_eq]
    rw [affineField_update]
  rw [e]
  refine h1.congr_deriv ?_
  rw [affineField_update]
  ring

end Helpers

section Potential

variable {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {B D D₂ : ℝ}
  {c : Fin M → ℝ} {Θ : Ξ → Fin M → ℝ} {ν : Measure Ξ} [IsProbabilityMeasure ν]

/-- The Boltzmann weight `exp V(c S + Θ(·))` is integrable against the probability law `ν`. -/
theorem integrable_exp_affineField (hV : SmartPathFieldPotential V V' V'' B D D₂)
    (hΘ : Measurable Θ) (S : Fin M → ℝ) :
    Integrable (fun b => Real.exp (V fun j => c j * S j + Θ b j)) ν :=
  integrable_exp_of_ae_le (hV.measurable.comp (measurable_affineField_right hΘ S)).aemeasurable
    (ae_of_all _ fun _ => hV.le _)

/-- The Gibbs law of the auxiliary variable, `ν` tilted by `V(c S + Θ(·))`, is a probability
measure. -/
theorem isProbabilityMeasure_tilted_affineField (hV : SmartPathFieldPotential V V' V'' B D D₂)
    (hΘ : Measurable Θ) (S : Fin M → ℝ) :
    IsProbabilityMeasure (ν.tilted fun b => V fun j => c j * S j + Θ b j) :=
  isProbabilityMeasure_tilted_of_ae_le
    (hV.measurable.comp (measurable_affineField_right hΘ S)).aemeasurable
    (ae_of_all _ fun _ => hV.le _)

/-- `|V_eff| ≤ B` if `|V| ≤ B`. -/
theorem abs_effectiveFieldEnergy_le (hV : SmartPathFieldPotential V V' V'' B D D₂)
    (hΘ : Measurable Θ) (S : Fin M → ℝ) : |effectiveFieldEnergy V c Θ ν S| ≤ B :=
  abs_log_integral_exp_le_of_ae_abs_le
    (hV.measurable.comp (measurable_affineField_right hΘ S)).aemeasurable
    (ae_of_all _ fun _ => hV.abs_le _)

/-- The effective energy is Fréchet differentiable with partials `effectiveFieldPartial`:
differentiation under the integral sign (`hasFDerivAt_log_integral_exp_of_dominated`), using
`|c_k| ≤ 1` and `|∂_k V| ≤ D`. -/
theorem hasFDerivAt_effectiveFieldEnergy (hV : SmartPathFieldPotential V V' V'' B D D₂)
    (hc : ∀ k, |c k| ≤ 1) (hΘ : Measurable Θ) (S : Fin M → ℝ) :
    HasFDerivAt (effectiveFieldEnergy V c Θ ν)
      (∑ k, effectiveFieldPartial V V' c Θ ν k S •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℝ) k) S := by
  have hVm := hV.measurable
  have hAff := measurable_affineField_right (c := c) hΘ
  have hE' : ∀ (p : Fin M → ℝ) (b : Ξ),
      HasFDerivAt (fun q : Fin M → ℝ => V fun j => c j * q j + Θ b j)
      (∑ k, (c k * V' k fun j => c j * p j + Θ b j) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℝ) k) p := by
    intro p b
    have h2 : HasFDerivAt (fun q : Fin M → ℝ => fun j => c j * q j + Θ b j)
        (ContinuousLinearMap.pi fun j => c j • ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin M => ℝ) j) p :=
      hasFDerivAt_pi'.2 fun j =>
        (((hasFDerivAt_apply j p).const_mul (c j)).add_const (Θ b j))
    have h3 := (hV.hasFDerivAt fun j => c j * p j + Θ b j).comp p h2
    refine h3.congr_fderiv ?_
    ext x
    simp only [sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.pi_apply]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hint := integrable_exp_affineField (c := c) (ν := ν) hV hΘ S
  have hmeasE : ∀ p : Fin M → ℝ, Measurable fun b => V fun j => c j * p j + Θ b j :=
    fun p => hVm.comp (hAff p)
  have hmeasE' : Measurable fun b => ∑ k, (c k * V' k fun j => c j * S j + Θ b j) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℝ) k :=
    Finset.measurable_sum _ fun k _ =>
      (((hV.measurable_partial k).comp (hAff S)).const_mul (c k)).smul_const _
  have key := hasFDerivAt_log_integral_exp_of_dominated (μ := ν)
    (E := fun p b => V fun j => c j * p j + Θ b j)
    (E' := fun p b => ∑ k, (c k * V' k fun j => c j * p j + Θ b j) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℝ) k)
    (p₀ := S) (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun p => (hmeasE p).exp.aestronglyMeasurable) hint
    ((hmeasE S).exp.aestronglyMeasurable.smul hmeasE'.aestronglyMeasurable)
    (b := fun _ => Real.exp B * ∑ _k : Fin M, D) (integrable_const _)
    (ae_of_all _ fun b p _ => by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul (Real.exp_le_exp.2 (hV.le _)) ?_ (norm_nonneg _) (Real.exp_pos _).le
      refine (norm_sum_smul_proj_le _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      exact (mul_le_mul (hc k) (hV.abs_partial_le k _) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _))
    (ae_of_all _ fun b p _ => hE' p b)
  have := isProbabilityMeasure_tilted_affineField (c := c) (ν := ν) hV hΘ S
  have hI : ∀ k, Integrable (fun b => c k * V' k fun j => c j * S j + Θ b j)
      (ν.tilted fun b => V fun j => c j * S j + Θ b j) := fun k =>
    Integrable.of_bound (C := D)
      (((hV.measurable_partial k).comp (hAff S)).const_mul (c k)).aestronglyMeasurable
      (ae_of_all _ fun b => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hc k) (hV.abs_partial_le k _) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _))
  refine key.congr_fderiv ?_
  rw [integral_finsetSum _ fun k _ => (hI k).smul_const _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_smul_const, integral_const_mul]
  rfl

/-- The partial `effectiveFieldPartial k` has, along the coordinate `k`, the derivative
`effectiveFieldPartial₂ k = c_k² (⟨∂_k² V⟩ + ⟨(∂_k V)²⟩ - ⟨∂_k V⟩²)`: the derivative of a moving
observable under a moving tilt (`hasDerivAt_integral_tilted_moving`). -/
theorem hasDerivAt_effectiveFieldPartial (hV : SmartPathFieldPotential V V' V'' B D D₂)
    (hc : ∀ k, |c k| ≤ 1) (hΘ : Measurable Θ) (k : Fin M) (S : Fin M → ℝ) :
    HasDerivAt (fun r => effectiveFieldPartial V V' c Θ ν k (Function.update S k r))
      (effectiveFieldPartial₂ V V' V'' c Θ ν k S) (S k) := by
  have hVm := hV.measurable
  have hAff := measurable_affineField_right (c := c) hΘ
  have hd1 := hasDerivAt_affineField_update (c := c) (Θ := Θ) k
    (fun P x => hV.hasDerivAt_comp_update P k x) S
  have hd2 := hasDerivAt_affineField_update (c := c) (Θ := Θ) k
    (fun P x => hV.hasDerivAt_partial_comp_update P k x) S
  have mV' : ∀ r, Measurable fun b => V' k fun j => c j * Function.update S k r j + Θ b j :=
    fun r => (hV.measurable_partial k).comp (hAff _)
  have mV'' : ∀ r, Measurable fun b => V'' k fun j => c j * Function.update S k r j + Θ b j :=
    fun r => (hV.measurable_partial₂ k).comp (hAff _)
  have mE : ∀ r, Measurable fun b => V fun j => c j * Function.update S k r j + Θ b j :=
    fun r => hVm.comp (hAff _)
  have key := hasDerivAt_integral_tilted_moving (μ := ν) (t := S k) (s := Set.univ)
    Filter.univ_mem
    (e := fun r b => V fun j => c j * Function.update S k r j + Θ b j)
    (e' := fun r b => c k * V' k fun j => c j * Function.update S k r j + Θ b j)
    (Eventually.of_forall fun r => (mE r).exp.aestronglyMeasurable)
    (integrable_exp_affineField hV hΘ _)
    (((mV' _).const_mul _).mul (mE _).exp).aestronglyMeasurable
    (b := fun _ => D * Real.exp B) (integrable_const _)
    (ae_of_all _ fun b r _ => by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul ((mul_le_mul (hc k) (hV.abs_partial_le k _) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul _)) (Real.exp_le_exp.2 (hV.le _)) (Real.exp_pos _).le
        (hV.D_nonneg k))
    (ae_of_all _ fun b r _ => hd1 b r)
    (F := fun r b => V' k fun j => c j * Function.update S k r j + Θ b j)
    (F' := fun r b => c k * V'' k fun j => c j * Function.update S k r j + Θ b j)
    (Eventually.of_forall fun r => (mV' r).aestronglyMeasurable)
    (((mV'' _).const_mul _).aestronglyMeasurable) (C := D)
    (ae_of_all _ fun b r _ => hV.abs_partial_le k _)
    (b₂ := fun _ => D₂ * Real.exp B) (integrable_const _)
    (ae_of_all _ fun b r _ => by
      rw [abs_mul]
      refine mul_le_mul ((mul_le_mul (hc k) (hV.abs_partial₂_le k _) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul _)) (Real.exp_le_exp.2 (hV.le _)) (Real.exp_pos _).le
        (hV.D₂_nonneg k))
    (ae_of_all _ fun b r _ => hd2 b r)
  refine (key.const_mul (c k)).congr_deriv ?_
  simp only [Function.update_eq_self, effectiveFieldPartial₂]
  have e1 : ∀ μ' : Measure Ξ, (∫ b, (V' k fun j => c j * S j + Θ b j) *
      (c k * V' k fun j => c j * S j + Θ b j) ∂μ') =
      c k * ∫ b, (V' k fun j => c j * S j + Θ b j) * (V' k fun j => c j * S j + Θ b j) ∂μ' :=
    fun μ' => by rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun b => by ring)
  rw [e1, integral_const_mul, integral_const_mul]
  ring

/-- `|∂_k V_eff| ≤ D` if `|∂_k V| ≤ D` and `|c_k| ≤ 1`. -/
theorem abs_effectiveFieldPartial_le (hV : SmartPathFieldPotential V V' V'' B D D₂)
    (hc : ∀ k, |c k| ≤ 1) (hΘ : Measurable Θ) (k : Fin M) (S : Fin M → ℝ) :
    |effectiveFieldPartial V V' c Θ ν k S| ≤ D := by
  have := isProbabilityMeasure_tilted_affineField (c := c) (ν := ν) hV hΘ S
  rw [effectiveFieldPartial, abs_mul]
  exact (mul_le_mul (hc k) (abs_integral_le_of_forall_abs_le _ fun b => hV.abs_partial_le k _)
    (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- `|∂_k² V_eff| ≤ D₂ + D²` if `|∂_k V| ≤ D`, `|∂_k² V| ≤ D₂` and `|c_k| ≤ 1`: the variance
term `⟨(∂_k V)²⟩ - ⟨∂_k V⟩²` lies in `[-D², D²]`. -/
theorem abs_effectiveFieldPartial₂_le (hV : SmartPathFieldPotential V V' V'' B D D₂)
    (hc : ∀ k, |c k| ≤ 1) (hΘ : Measurable Θ) (k : Fin M) (S : Fin M → ℝ) :
    |effectiveFieldPartial₂ V V' V'' c Θ ν k S| ≤ D₂ + D ^ 2 := by
  have := isProbabilityMeasure_tilted_affineField (c := c) (ν := ν) hV hΘ S
  rw [effectiveFieldPartial₂, abs_mul, abs_mul]
  have hD := hV.D_nonneg k
  have hX := abs_integral_le_of_forall_abs_le (ν.tilted fun b => V fun j => c j * S j + Θ b j)
    (f := fun b => V'' k fun j => c j * S j + Θ b j) fun b => hV.abs_partial₂_le k _
  have hZ := abs_integral_le_of_forall_abs_le (ν.tilted fun b => V fun j => c j * S j + Θ b j)
    (f := fun b => V' k fun j => c j * S j + Θ b j) fun b => hV.abs_partial_le k _
  have hY1 := abs_integral_le_of_forall_abs_le (ν.tilted fun b => V fun j => c j * S j + Θ b j)
    (f := fun b => (V' k fun j => c j * S j + Θ b j) * (V' k fun j => c j * S j + Θ b j))
    (M := D * D) fun b => by
      rw [abs_mul]
      exact mul_le_mul (hV.abs_partial_le k _) (hV.abs_partial_le k _) (abs_nonneg _) hD
  have hY0 : 0 ≤ ∫ b, (V' k fun j => c j * S j + Θ b j) * (V' k fun j => c j * S j + Θ b j)
      ∂ν.tilted (fun b => V fun j => c j * S j + Θ b j) :=
    integral_nonneg fun b => mul_self_nonneg _
  generalize (∫ b, V'' k (fun j => c j * S j + Θ b j)
      ∂ν.tilted (fun b => V fun j => c j * S j + Θ b j)) = X at *
  generalize (∫ b, (V' k fun j => c j * S j + Θ b j) * (V' k fun j => c j * S j + Θ b j)
      ∂ν.tilted (fun b => V fun j => c j * S j + Θ b j)) = Y at *
  generalize (∫ b, V' k (fun j => c j * S j + Θ b j)
      ∂ν.tilted (fun b => V fun j => c j * S j + Θ b j)) = Z at *
  have hZ2 : Z ^ 2 ≤ D * D := by
    rw [← sq_abs, sq]
    exact mul_le_mul hZ hZ (abs_nonneg _) hD
  have hinner : |X + (Y - Z ^ 2)| ≤ D₂ + D ^ 2 := by
    rw [abs_le] at hX hY1 ⊢
    have := sq_nonneg Z
    constructor <;> nlinarith [hX.1, hX.2, hY1.2]
  calc |c k| * |c k| * |X + (Y - Z ^ 2)| ≤ 1 * 1 * (D₂ + D ^ 2) := by
        refine mul_le_mul (mul_le_mul (hc k) (hc k) (abs_nonneg _) zero_le_one) hinner
          (abs_nonneg _) (by positivity)
    _ = D₂ + D ^ 2 := by ring

omit [IsProbabilityMeasure ν] in
/-- The first partial of the effective energy is measurable in `S` (no assumption on `ν`). -/
theorem measurable_effectiveFieldPartial (hV : SmartPathFieldPotential V V' V'' B D D₂)
    (hΘ : Measurable Θ) (k : Fin M) : Measurable (effectiveFieldPartial V V' c Θ ν k) :=
  (stronglyMeasurable_integral_tilted_dep (μ := ν)
    (e := fun (S : Fin M → ℝ) (b : Ξ) => V fun j => c j * S j + Θ b j)
    (Y := fun (S : Fin M → ℝ) (b : Ξ) => V' k fun j => c j * S j + Θ b j)
    (hV.measurable.comp (measurable_affineField hΘ))
    ((hV.measurable_partial k).comp (measurable_affineField hΘ)).stronglyMeasurable
    ).measurable.const_mul _

omit [IsProbabilityMeasure ν] in
/-- The second partial of the effective energy is measurable in `S` (no assumption on `ν`). -/
theorem measurable_effectiveFieldPartial₂ (hV : SmartPathFieldPotential V V' V'' B D D₂)
    (hΘ : Measurable Θ) (k : Fin M) : Measurable (effectiveFieldPartial₂ V V' V'' c Θ ν k) := by
  have hE := hV.measurable.comp (measurable_affineField (c := c) hΘ)
  have h1 := (stronglyMeasurable_integral_tilted_dep (μ := ν)
    (e := fun (S : Fin M → ℝ) (b : Ξ) => V fun j => c j * S j + Θ b j)
    (Y := fun (S : Fin M → ℝ) (b : Ξ) => V'' k fun j => c j * S j + Θ b j) hE
    ((hV.measurable_partial₂ k).comp (measurable_affineField hΘ)).stronglyMeasurable).measurable
  have h2 := (stronglyMeasurable_integral_tilted_dep (μ := ν)
    (e := fun (S : Fin M → ℝ) (b : Ξ) => V fun j => c j * S j + Θ b j)
    (Y := fun (S : Fin M → ℝ) (b : Ξ) =>
      (V' k fun j => c j * S j + Θ b j) * (V' k fun j => c j * S j + Θ b j)) hE
    ((((hV.measurable_partial k).comp (measurable_affineField hΘ)).mul
      ((hV.measurable_partial k).comp (measurable_affineField hΘ))).stronglyMeasurable)).measurable
  have h3 := (stronglyMeasurable_integral_tilted_dep (μ := ν)
    (e := fun (S : Fin M → ℝ) (b : Ξ) => V fun j => c j * S j + Θ b j)
    (Y := fun (S : Fin M → ℝ) (b : Ξ) => V' k fun j => c j * S j + Θ b j) hE
    ((hV.measurable_partial k).comp (measurable_affineField hΘ)).stronglyMeasurable).measurable
  exact (h1.add (h2.sub (h3.pow_const 2))).const_mul _

/-- **The effective field energy is again a field energy.** If `V` satisfies the hypotheses
`SmartPathFieldPotential` with constants `(B, D, D₂)`, `|c_k| ≤ 1` and `Θ` is measurable, then
`V_eff` satisfies them with `(B, D, D₂ + D²)`: the partials are `c_k` times Gibbs averages of the
partials of `V`, and the second partials are `c_k² (⟨∂_k² V⟩ + ⟨(∂_k V)²⟩ - ⟨∂_k V⟩²)`. -/
theorem SmartPathFieldPotential.effective (hV : SmartPathFieldPotential V V' V'' B D D₂)
    (hc : ∀ k, |c k| ≤ 1) (hΘ : Measurable Θ) :
    SmartPathFieldPotential (effectiveFieldEnergy V c Θ ν) (effectiveFieldPartial V V' c Θ ν)
      (effectiveFieldPartial₂ V V' V'' c Θ ν) B D (D₂ + D ^ 2) where
  hasFDerivAt := hasFDerivAt_effectiveFieldEnergy hV hc hΘ
  hasDerivAt_partial := hasDerivAt_effectiveFieldPartial hV hc hΘ
  abs_le := abs_effectiveFieldEnergy_le hV hΘ
  abs_partial_le := abs_effectiveFieldPartial_le hV hc hΘ
  abs_partial₂_le := abs_effectiveFieldPartial₂_le hV hc hΘ
  measurable_partial := measurable_effectiveFieldPartial hV hΘ
  measurable_partial₂ := measurable_effectiveFieldPartial₂ hV hΘ

end Potential

section Marginal

variable {A : Type*} [MeasurableSpace A]

/-- **Integrating out the auxiliary field (marginalization).** On a product space `A × Ξ` with a
probability law `ν` on the auxiliary factor, the Gibbs law with energy
`D(a) + V(c S₀(a) + Θ(b))` (`V` bounded above and measurable) has the same replica averages of
observables of the first coordinates as the Gibbs law on `A` with energy `D(a) + V_eff(S₀(a))`.
This is `integral_pi_tilted_prod_add` for `W(a, b) = V(c S₀(a) + Θ(b))`. -/
theorem integral_pi_tilted_add_effectiveFieldEnergy (μ₀ : Measure A) [IsFiniteMeasure μ₀]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] {D : A → ℝ} (hD : Measurable D) {M₀ : ℝ}
    (hDM : ∀ a, D a ≤ M₀) {V : (Fin M → ℝ) → ℝ} (hV : Measurable V) {B : ℝ}
    (hB : ∀ S, V S ≤ B) {c : Fin M → ℝ} {Θ : Ξ → Fin M → ℝ} (hΘ : Measurable Θ)
    {S₀ : A → Fin M → ℝ} (hS₀ : Measurable S₀) {R F : Type*} [Fintype R] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : (R → A) → F}
    (hf : AEStronglyMeasurable f (Measure.pi fun _ : R => μ₀.tilted
      fun a => D a + effectiveFieldEnergy V c Θ ν (S₀ a))) :
    (∫ x : R → A × Ξ, f (fun r => (x r).1) ∂(Measure.pi fun _ : R => (μ₀.prod ν).tilted
      fun p : A × Ξ => D p.1 + V fun j => c j * S₀ p.1 j + Θ p.2 j)) =
      ∫ a, f a ∂(Measure.pi fun _ : R => μ₀.tilted
        fun a => D a + effectiveFieldEnergy V c Θ ν (S₀ a)) := by
  have hW : Measurable fun p : A × Ξ => V fun j => c j * S₀ p.1 j + Θ p.2 j :=
    hV.comp (measurable_pi_iff.2 fun j =>
      (((measurable_pi_apply j).comp (hS₀.comp measurable_fst)).const_mul _).add
        ((measurable_pi_apply j).comp (hΘ.comp measurable_snd)))
  exact integral_pi_tilted_prod_add μ₀ ν hD hDM
    (W := fun a b => V fun j => c j * S₀ a j + Θ b j) hW (C := B) (fun a b => hB _) hf

end Marginal

section Cavity

variable {N : ℕ}

/-- The interpolated field vector of the cavity system is the coordinatewise field `c S + Θ(ξ̂)`
with `c_k = cos s`, `Θ_k = sin s · (√q z_k + √(1 - q) ξ̂_k)` on `J` and `c_k = 1`, `Θ_k = 0`
off `J`. -/
theorem cavityFieldVec_eq_affine (J : Finset (Fin M)) (t q s : ℝ) (ω : SmartPathDisorder N M)
    (z : Fin M → ℝ) (x : SmartPathState N M × (Fin M → ℝ)) :
    cavityFieldVec J t q s ω z x = fun j =>
      (if j ∈ J then Real.cos s else 1) * smartPathField t ω x.1 j +
        (if j ∈ J then Real.sin s * (Real.sqrt q * z j + Real.sqrt (1 - q) * x.2 j) else 0) := by
  funext j
  rw [cavityFieldVec_def]
  split_ifs <;> simp

/-- The auxiliary field `ξ̂ ↦ Θ(ξ̂)` of the cavity system is measurable. -/
theorem measurable_cavityShift (J : Finset (Fin M)) (q s : ℝ) (z : Fin M → ℝ) :
    Measurable fun (ξ : Fin M → ℝ) (k : Fin M) =>
      if k ∈ J then Real.sin s * (Real.sqrt q * z k + Real.sqrt (1 - q) * ξ k) else 0 :=
  measurable_pi_iff.2 fun k => by
    split_ifs
    · exact (((measurable_pi_apply k).const_mul _).const_add _).const_mul _
    · exact measurable_const

/-- The coefficients `cos s` and `1` of the cavity system are at most `1` in absolute value. -/
theorem abs_cavityCoeff_le (J : Finset (Fin M)) (s : ℝ) (k : Fin M) :
    |if k ∈ J then Real.cos s else 1| ≤ 1 := by
  split_ifs
  · exact Real.abs_cos_le_one s
  · simp

/-- **The cavity effective energy is a field energy** with the constants `(B, D, D₂ + D²)`,
for every set `J` of removed constraints, every angle `s` and every `q`, `z`. -/
theorem SmartPathFieldPotential.cavityEffective {V : (Fin M → ℝ) → ℝ}
    {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {B D D₂ : ℝ}
    (hV : SmartPathFieldPotential V V' V'' B D D₂) (J : Finset (Fin M)) (q s : ℝ)
    (z : Fin M → ℝ) :
    ∃ V'e V''e : Fin M → (Fin M → ℝ) → ℝ,
      SmartPathFieldPotential (effectiveFieldEnergy V (fun k => if k ∈ J then Real.cos s else 1)
        (fun (ξ : Fin M → ℝ) k =>
          if k ∈ J then Real.sin s * (Real.sqrt q * z k + Real.sqrt (1 - q) * ξ k) else 0)
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)) V'e V''e B D (D₂ + D ^ 2) :=
  ⟨_, _, hV.effective (ν := Measure.pi fun _ : Fin M => gaussianReal 0 1)
    (abs_cavityCoeff_le J s) (measurable_cavityShift J q s z)⟩

/-- **The `(σ, ξ₀)` marginal of the cavity interpolating Gibbs law is a smart-path Gibbs law.**
At fixed disorder `ω` and fixed `z`, replica averages of observables of the smart-path states
`(σ, ξ₀)` under the Gibbs law of `cavityFieldEnergy` (5.32), which also carries the Gaussian
layer `ξ̂`, equal those under the smart-path Gibbs law of the field energy
`effectiveFieldEnergy V c Θ ν` with the cavity `c`, `Θ`. Combined with
`SmartPathFieldPotential.cavityEffective`, the derivative and Gronwall stack for field energies
applies to it. -/
theorem integral_pi_tilted_cavityFieldEnergy_marginal {R F : Type*} [Fintype R]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {V : (Fin M → ℝ) → ℝ} (hVm : Measurable V)
    {B : ℝ} (hB : ∀ S, V S ≤ B) (J : Finset (Fin M)) (t q s : ℝ) (ω : SmartPathDisorder N M)
    (z : Fin M → ℝ) {f : (R → SmartPathState N M) → F}
    (hf : AEStronglyMeasurable f (Measure.pi fun _ : R => (smartPathBase N M).tilted
      (smartPathFieldEnergy (effectiveFieldEnergy V (fun k => if k ∈ J then Real.cos s else 1)
        (fun (ξ : Fin M → ℝ) k =>
          if k ∈ J then Real.sin s * (Real.sqrt q * z k + Real.sqrt (1 - q) * ξ k) else 0)
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)) t ω))) :
    (∫ x : R → SmartPathState N M × (Fin M → ℝ), f (fun r => (x r).1)
      ∂(Measure.pi fun _ : R => ((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s ω z))) =
      ∫ a, f a ∂(Measure.pi fun _ : R => (smartPathBase N M).tilted
        (smartPathFieldEnergy (effectiveFieldEnergy V (fun k => if k ∈ J then Real.cos s else 1)
        (fun (ξ : Fin M → ℝ) k =>
          if k ∈ J then Real.sin s * (Real.sqrt q * z k + Real.sqrt (1 - q) * ξ k) else 0)
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)) t ω)) := by
  have hS₀ : Measurable fun (a : SmartPathState N M) (j : Fin M) => smartPathField t ω a j :=
    measurable_pi_iff.2 fun k => by
      simp only [smartPathField_eq, smartPathFieldNoAux_eq]
      fun_prop
  have hD : Measurable fun a : SmartPathState N M =>
      ((a.1.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * ω.2 := by fun_prop
  have e : cavityFieldEnergy V J t q s ω z = fun p : SmartPathState N M × (Fin M → ℝ) =>
      ((p.1.1.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * ω.2 + V fun j =>
        (if j ∈ J then Real.cos s else 1) * smartPathField t ω p.1 j +
          (if j ∈ J then Real.sin s * (Real.sqrt q * z j + Real.sqrt (1 - q) * p.2 j) else 0) := by
    funext p
    rw [cavityFieldEnergy_def, cavityFieldVec_eq_affine]
  rw [e]
  exact integral_pi_tilted_add_effectiveFieldEnergy (smartPathBase N M)
    (Measure.pi fun _ : Fin M => gaussianReal 0 1) hD
    (M₀ := Real.sqrt (1 - t) * |ω.2|) (fun a => by
      calc ((a.1.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * ω.2
          ≤ |((a.1.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * ω.2| := le_abs_self _
        _ = Real.sqrt (1 - t) * |ω.2| := by
          rw [abs_mul, abs_mul, abs_units_cast_eq_one, one_mul,
            abs_of_nonneg (Real.sqrt_nonneg _)])
    hVm hB (measurable_cavityShift J q s z) hS₀ hf

end Cavity

section Interp

/-- The auxiliary field `ξ ↦ Θ(ξ)` of the interpolating system is measurable. -/
theorem measurable_interpShift (q s : ℝ) (z : Fin M → ℝ) :
    Measurable fun (ξ : Fin M → ℝ) (k : Fin M) =>
      Real.sqrt (1 - s) * (Real.sqrt q * z k + Real.sqrt (1 - q) * ξ k) :=
  measurable_pi_iff.2 fun k => (((measurable_pi_apply k).const_mul _).const_add _).const_mul _

/-- **The interpolating effective energy is a field energy** with the constants
`(B, D, D₂ + D²)` for `s ≤ 1` (so that `|√s| ≤ 1`) and every `q`, `z`. -/
theorem SmartPathFieldPotential.interpEffective {V : (Fin M → ℝ) → ℝ}
    {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {B D D₂ : ℝ}
    (hV : SmartPathFieldPotential V V' V'' B D D₂) {s : ℝ} (hs : s ≤ 1) (q : ℝ)
    (z : Fin M → ℝ) :
    ∃ V'e V''e : Fin M → (Fin M → ℝ) → ℝ,
      SmartPathFieldPotential (effectiveFieldEnergy V (fun _ => Real.sqrt s)
        (fun (ξ : Fin M → ℝ) k =>
          Real.sqrt (1 - s) * (Real.sqrt q * z k + Real.sqrt (1 - q) * ξ k))
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)) V'e V''e B D (D₂ + D ^ 2) :=
  ⟨_, _, hV.effective (ν := Measure.pi fun _ : Fin M => gaussianReal 0 1)
    (fun _ => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.2 hs |>.trans_eq (by simp))
    (measurable_interpShift q s z)⟩

/-- **Spin marginal of the interpolating Gibbs law.** At fixed disorder `ω = ((g, z), z')`,
replica averages of spin observables under the Gibbs law of `interpEnergy` (5.87) on the state
`(σ, ξ)` equal those under the Gibbs law on the spins (counting measure) with the energy
`∑_i σ_i √(1 - s) z'_i √r + V_eff(S(σ))`, `S_k(σ) = (N+1)^{-1/2} ∑_i g_{ki} σ_i`, `V_eff` being
`effectiveFieldEnergy` with `c = √s`, `Θ = √(1 - s) θ`. -/
theorem integral_pi_tilted_interpEnergy_marginal {N : ℕ} {R : Type*} [Fintype R]
    {V : (Fin M → ℝ) → ℝ} (hVm : Measurable V) {B : ℝ} (hB : ∀ S, V S ≤ B) (q r s : ℝ)
    (ω : InterpDisorder N M) (f : (R → Fin (N + 1) → ℤˣ) → ℝ) :
    (∫ x : R → InterpState N M, f (fun i => (x i).1)
      ∂(Measure.pi fun _ : R => (interpBase N M).tilted (interpEnergy N M V q r s ω))) =
      ∫ σ, f σ ∂(Measure.pi fun _ : R => (Measure.count : Measure (Fin (N + 1) → ℤˣ)).tilted
        fun σ => ∑ i, ((σ i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r +
          (effectiveFieldEnergy V (fun _ => Real.sqrt s)
        (fun (ξ : Fin M → ℝ) k =>
          Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * ξ k))
        (Measure.pi fun _ : Fin M => gaussianReal 0 1))
            (fun k => (Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((σ i : ℤ) : ℝ))) := by
  have e : interpEnergy N M V q r s ω = fun p : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ) =>
      ∑ i, ((p.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r +
        V fun k => Real.sqrt s * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((p.1 i : ℤ) : ℝ)) +
          Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * p.2 k) := by
    funext p
    rw [add_comm]
    rfl
  have hD : Measurable fun σ : Fin (N + 1) → ℤˣ =>
      ∑ i, ((σ i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r :=
    measurable_of_countable _
  have hS₀ : Measurable fun (σ : Fin (N + 1) → ℤˣ) (k : Fin M) =>
      (Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((σ i : ℤ) : ℝ) := measurable_of_countable _
  obtain ⟨M₀, hM₀⟩ := (Set.finite_range fun σ : Fin (N + 1) → ℤˣ =>
    ∑ i, ((σ i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r).bddAbove
  change (∫ x : R → InterpState N M, f (fun i => (x i).1)
      ∂(Measure.pi fun _ : R => ((Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted (interpEnergy N M V q r s ω))) = _
  rw [e]
  exact integral_pi_tilted_add_effectiveFieldEnergy (Measure.count : Measure (Fin (N + 1) → ℤˣ))
    (Measure.pi fun _ : Fin M => gaussianReal 0 1) hD
    (M₀ := M₀) (fun σ => hM₀ ⟨σ, rfl⟩) hVm hB (measurable_interpShift q s ω.1.2) hS₀
    (measurable_of_countable f).aestronglyMeasurable

/-- **The `𝔼ᵢ` form of the spin marginal.** The interpolating average `ν_s` (`𝔼ᵢ⟨·⟩`) of a spin
observable `f ω` of two replicas is the average over `ω` of the two-replica Gibbs average with
the spin energy of `integral_pi_tilted_interpEnergy_marginal`. -/
theorem integral_interp_marginal {N : ℕ} {V : (Fin M → ℝ) → ℝ} (hVm : Measurable V) {B : ℝ}
    (hB : ∀ S, V S ≤ B) (q r s : ℝ) (f : InterpDisorder N M → (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) :
    𝔼ᵢ⟨f ω (fun i => (τ i).1)⟩[N, M, ω, τ; V, q, r, s] =
      ∫ ω, ∫ σ, f ω σ ∂(Measure.pi fun _ : Fin 2 =>
        (Measure.count : Measure (Fin (N + 1) → ℤˣ)).tilted
          fun σ => ∑ i, ((σ i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r +
            (effectiveFieldEnergy V (fun _ => Real.sqrt s)
        (fun (ξ : Fin M → ℝ) k =>
          Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * ξ k))
        (Measure.pi fun _ : Fin M => gaussianReal 0 1))
              (fun k => (Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((σ i : ℤ) : ℝ)))
        ∂interpDisorderLaw N M :=
  integral_congr_ae (ae_of_all _ fun ω =>
    integral_pi_tilted_interpEnergy_marginal hVm hB q r s ω (f ω))

end Interp

end SpinGlasses

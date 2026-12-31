/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityPath
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpCavityPath
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaFieldDerivative
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import Statlib.ForMathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathDifferentiation
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# The derivative of the second cavity interpolation

Talagrand, Section 5.3, first step of the proof of Lemma 5.3.2: the derivative of
`s ↦ 𝔼 ν_{t,s}(F)` along the angle `s` of the interpolation (5.31) (`v = cos² s`). The field of a
removed constraint `k ∈ J` moves with speed `−sin s · S_{k,t} + cos s · θ_k`
(`cavityFieldDeriv`), so the energy moves with `∑_k ∂_kV(S̃) (−sin s S_{k,t} + cos s θ_k)`
(`cavityFieldEnergyBgDeriv`). The derivative of the quenched replica average is the expected replica
difference of this energy derivative
(`hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergyBg`). Only integrable old rows are
assumed; the observable is any bounded measurable function of the replicas.

The statements are for the cavity with a *background angle* `φ` (the fields off `J` have the angle
`φ`, `cavityFieldVecBg`, `cavityFieldEnergyBg` in `InterpCavityPath`) and any finite nonzero spin
law `ρ`: the speed of a removed field does not depend on `φ`, because the fields off `J` do not
move. The cavity of Section 5.3 itself is the case `φ = 0`, `ρ = count`
(`cavityFieldVec_eq_bg`, `cavityFieldEnergy_eq_bg`, `smartPathBase N M = smartBase[count, M]`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped NNReal

namespace SpinGlasses

variable {N M : ℕ}

/-- **The speed of the interpolated field.** On `k ∈ J`, `−sin s · S_{k,t} + cos s · θ_k` with
`θ_k = √q z_k + √(1 - q) ξ̂_k`; zero elsewhere (the fields off `J` do not move, whatever their
background angle). -/
noncomputable def cavityFieldDeriv (J : Finset (Fin M)) (t q s : ℝ) (ω : SmartPathDisorder N M)
    (z : Fin M → ℝ) (x : SmartPathState N M × (Fin M → ℝ)) (k : Fin M) : ℝ :=
  if k ∈ J then -Real.sin s * smartPathField t ω x.1 k +
    Real.cos s * (Real.sqrt q * z k + Real.sqrt (1 - q) * x.2 k)
  else 0

/-- Unfolding of `cavityFieldDeriv` (the definition applied to a coordinate `k`). -/
theorem cavityFieldDeriv_def (J : Finset (Fin M)) (t q s : ℝ) (ω : SmartPathDisorder N M)
    (z : Fin M → ℝ) (x : SmartPathState N M × (Fin M → ℝ)) (k : Fin M) :
    cavityFieldDeriv J t q s ω z x k = if k ∈ J then -Real.sin s * smartPathField t ω x.1 k +
      Real.cos s * (Real.sqrt q * z k + Real.sqrt (1 - q) * x.2 k) else 0 := rfl

/-- **The speed of the interpolating energy:** `∑_{k∈J} ∂_kV(S̃) · (dS̃_k / ds)`, along the angle
`s` on `J`, with the background angle `φ` off `J`. -/
noncomputable def cavityFieldEnergyBgDeriv (V' : Fin M → (Fin M → ℝ) → ℝ) (J : Finset (Fin M))
    (t q φ s : ℝ) (ω : SmartPathDisorder N M) (z : Fin M → ℝ)
    (x : SmartPathState N M × (Fin M → ℝ)) : ℝ :=
  ∑ k ∈ J, V' k (cavityFieldVecBg J t q φ s ω z x) * cavityFieldDeriv J t q s ω z x k

/-- Unfolding of `cavityFieldEnergyBgDeriv`. -/
theorem cavityFieldEnergyBgDeriv_def (V' : Fin M → (Fin M → ℝ) → ℝ) (J : Finset (Fin M))
    (t q φ s : ℝ) (ω : SmartPathDisorder N M) (z : Fin M → ℝ)
    (x : SmartPathState N M × (Fin M → ℝ)) :
    cavityFieldEnergyBgDeriv V' J t q φ s ω z x =
      ∑ k ∈ J, V' k (cavityFieldVecBg J t q φ s ω z x) * cavityFieldDeriv J t q s ω z x k := rfl

/-- The field vector moves along the angle with the speed `cavityFieldDeriv`: the fields off `J`
are constant in `s`. -/
theorem hasDerivAt_cavityFieldVecBg (J : Finset (Fin M)) (t q φ s : ℝ)
    (ω : SmartPathDisorder N M) (z : Fin M → ℝ) (x : SmartPathState N M × (Fin M → ℝ)) :
    HasDerivAt (fun s => cavityFieldVecBg J t q φ s ω z x) (cavityFieldDeriv J t q s ω z x) s := by
  refine hasDerivAt_pi.2 fun k => ?_
  by_cases hk : k ∈ J
  · simp only [cavityFieldVecBg_of_mem hk, cavityFieldDeriv_def, hk, ite_true]
    refine (((Real.hasDerivAt_cos s).mul_const (smartPathField t ω x.1 k)).add
      ((Real.hasDerivAt_sin s).mul_const _)).congr_deriv ?_
    ring
  · simp only [cavityFieldVecBg_of_notMem hk, cavityFieldDeriv_def, hk, ite_false]
    exact hasDerivAt_const _ _

/-- The chain rule along the angle. -/
theorem hasDerivAt_cavityFieldEnergyBg {V : (Fin M → ℝ) → ℝ} {V' : Fin M → (Fin M → ℝ) → ℝ}
    (hV : ∀ S, HasFDerivAt V
      (∑ k, V' k S • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℝ) k) S)
    (J : Finset (Fin M)) (t q φ s : ℝ) (ω : SmartPathDisorder N M) (z : Fin M → ℝ)
    (x : SmartPathState N M × (Fin M → ℝ)) :
    HasDerivAt (fun s => cavityFieldEnergyBg V J t q φ s ω z x)
      (cavityFieldEnergyBgDeriv V' J t q φ s ω z x) s := by
  have h := (hV (cavityFieldVecBg J t q φ s ω z x)).comp_hasDerivAt s
    (hasDerivAt_cavityFieldVecBg J t q φ s ω z x)
  simp only [cavityFieldEnergyBg_def]
  refine (h.const_add _).congr_deriv ?_
  simp only [cavityFieldEnergyBgDeriv_def, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact (Finset.sum_subset (Finset.subset_univ J) fun k _ hk => by
    simp only [cavityFieldDeriv_def, hk, ite_false, mul_zero]).symm

/-- The angular speed `cavityFieldDeriv` of one field is jointly measurable in the disorder
`(ω, z)` and the state `(x, ξ)`. -/
theorem measurable_cavityFieldDeriv (J : Finset (Fin M)) (t q s : ℝ) (k : Fin M) :
    Measurable fun p : (SmartPathDisorder N M × (Fin M → ℝ)) ×
        (SmartPathState N M × (Fin M → ℝ)) => cavityFieldDeriv J t q s p.1.1 p.1.2 p.2 k := by
  have hS : Measurable fun p : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (SmartPathState N M × (Fin M → ℝ)) => smartPathField t p.1.1 p.2.1 k := by
    simp only [smartPathField_eq, smartPathFieldNoAux_eq]
    fun_prop
  simp only [cavityFieldDeriv_def]
  split_ifs
  · exact (hS.const_mul _).add (by fun_prop)
  · exact measurable_const

/-- The speed `cavityFieldEnergyBgDeriv` of the interpolating energy is jointly measurable in
the disorder `(ω, z)` and the state, when the partials `V' k` (`k ∈ J`) are measurable. -/
theorem measurable_cavityFieldEnergyBgDeriv {V' : Fin M → (Fin M → ℝ) → ℝ}
    (J : Finset (Fin M)) (hV' : ∀ k ∈ J, Measurable (V' k)) (t q φ s : ℝ) :
    Measurable fun p : (SmartPathDisorder N M × (Fin M → ℝ)) ×
        (SmartPathState N M × (Fin M → ℝ)) =>
      cavityFieldEnergyBgDeriv V' J t q φ s p.1.1 p.1.2 p.2 := by
  simp only [cavityFieldEnergyBgDeriv_def]
  exact Finset.measurable_sum _ fun k hk =>
    ((hV' k hk).comp (measurable_cavityFieldVecBg J t q φ s)).mul
      (measurable_cavityFieldDeriv J t q s k)

/-- The field speeds are measurable along measurable families of disorders and states (proved
coordinatewise, like `measurable_cavityFieldVecBg_comp`). -/
theorem measurable_cavityFieldDeriv_comp {β : Type*} [MeasurableSpace β] (J : Finset (Fin M))
    (t q s : ℝ) (k : Fin M) {ω : β → SmartPathDisorder N M} {z : β → Fin M → ℝ}
    {x : β → SmartPathState N M × (Fin M → ℝ)} (hω : Measurable ω) (hz : Measurable z)
    (hx : Measurable x) : Measurable fun b => cavityFieldDeriv J t q s (ω b) (z b) (x b) k := by
  simp only [cavityFieldDeriv_def, smartPathField_eq, smartPathFieldNoAux_eq]
  split_ifs <;> fun_prop

/-- A field of the smart path is bounded by its Gaussian inputs. -/
theorem abs_smartPathField_le (t : ℝ) (ω : SmartPathDisorder N M) (x : SmartPathState N M)
    (k : Fin M) :
    |smartPathField t ω x k| ≤ (Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, |ω.1.1 k i| +
      Real.sqrt (t / (N + 1)) * |ω.1.2 k| + Real.sqrt ((1 - t) / (N + 1)) * |x.2 k| := by
  rw [smartPathField_eq, smartPathFieldNoAux_eq]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)) (by positivity)
    rw [abs_mul, abs_unit_intCast, mul_one]
  · simp only [abs_mul, abs_unit_intCast, mul_one, abs_of_nonneg (Real.sqrt_nonneg _), le_refl]
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- **Envelope of one field speed:** a disorder part plus an auxiliary part. -/
theorem abs_cavityFieldDeriv_le (J : Finset (Fin M)) (t q s : ℝ) (ω : SmartPathDisorder N M)
    (z : Fin M → ℝ) (x : SmartPathState N M × (Fin M → ℝ)) (k : Fin M) :
    |cavityFieldDeriv J t q s ω z x k| ≤
      ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, |ω.1.1 k i| + Real.sqrt (t / (N + 1)) * |ω.1.2 k| +
        Real.sqrt q * |z k|) +
      (Real.sqrt ((1 - t) / (N + 1)) * |x.1.2 k| + Real.sqrt (1 - q) * |x.2 k|) := by
  rw [cavityFieldDeriv_def]
  split_ifs
  · have hS := abs_smartPathField_le t ω x.1 k
    have hθ : |Real.sqrt q * z k + Real.sqrt (1 - q) * x.2 k| ≤
        Real.sqrt q * |z k| + Real.sqrt (1 - q) * |x.2 k| := by
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (TauCeti.abs_neg_sin_mul_add_cos_mul_le s _ _).trans
      ((add_le_add hS hθ).trans_eq (by ring))
  · rw [abs_zero]
    positivity

/-- **Envelope of the energy speed:** a disorder factor times an auxiliary factor. -/
theorem abs_cavityFieldEnergyBgDeriv_le {V' : Fin M → (Fin M → ℝ) → ℝ} {D : ℝ} (hD0 : 0 ≤ D)
    (J : Finset (Fin M)) (hD : ∀ k ∈ J, ∀ S, |V' k S| ≤ D) (t q φ s : ℝ)
    (ω : SmartPathDisorder N M) (z : Fin M → ℝ) (x : SmartPathState N M × (Fin M → ℝ)) :
    |cavityFieldEnergyBgDeriv V' J t q φ s ω z x| ≤
      (D * (1 + ∑ k ∈ J, ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, |ω.1.1 k i| +
        Real.sqrt (t / (N + 1)) * |ω.1.2 k| + Real.sqrt q * |z k|))) *
      (1 + ∑ k ∈ J, (Real.sqrt ((1 - t) / (N + 1)) * |x.1.2 k| + Real.sqrt (1 - q) * |x.2 k|)) := by
  set u : Fin M → ℝ := fun k => (Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, |ω.1.1 k i| +
    Real.sqrt (t / (N + 1)) * |ω.1.2 k| + Real.sqrt q * |z k| with hu
  set w : Fin M → ℝ := fun k =>
    Real.sqrt ((1 - t) / (N + 1)) * |x.1.2 k| + Real.sqrt (1 - q) * |x.2 k| with hw
  have hu0 : ∀ k, 0 ≤ u k := fun k => by positivity
  have hw0 : ∀ k, 0 ≤ w k := fun k => by positivity
  have hk (k : Fin M) (hk : k ∈ J) :
      |V' k (cavityFieldVecBg J t q φ s ω z x) * cavityFieldDeriv J t q s ω z x k| ≤
        D * (u k + w k) :=
    abs_mul_le_mul_of_abs_le (hD k hk _) (abs_cavityFieldDeriv_le J t q s ω z x k)
  rw [cavityFieldEnergyBgDeriv_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k hk' => hk k hk').trans ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hD0
  have hU := Finset.sum_nonneg fun k (_ : k ∈ J) => hu0 k
  have hW := Finset.sum_nonneg fun k (_ : k ∈ J) => hw0 k
  generalize ∑ k ∈ J, u k = U at hU ⊢
  generalize ∑ k ∈ J, w k = W at hW ⊢
  exact (le_add_of_nonneg_right (add_nonneg zero_le_one (mul_nonneg hU hW))).trans_eq (by ring)

/-- The interpolating energy with a background angle is bounded in absolute value, uniformly in the
configuration. -/
theorem abs_cavityFieldEnergyBg_le {V : (Fin M → ℝ) → ℝ} {B : ℝ} (hB : ∀ S, |V S| ≤ B)
    (J : Finset (Fin M)) (t q φ s : ℝ) (ω : SmartPathDisorder N M) (z : Fin M → ℝ)
    (x : SmartPathState N M × (Fin M → ℝ)) :
    |cavityFieldEnergyBg V J t q φ s ω z x| ≤ B + Real.sqrt (1 - t) * |ω.2| := by
  have hb : |((x.1.1.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * ω.2| = Real.sqrt (1 - t) * |ω.2| := by
    simp only [abs_mul, abs_unit_intCast, abs_of_nonneg (Real.sqrt_nonneg _), one_mul]
  rw [cavityFieldEnergyBg_def, add_comm B]
  exact (abs_add_le _ _).trans (add_le_add hb.le (hB _))

/-- The interpolating energy of Section 5.3 (without background angle) is bounded in absolute
value, uniformly in the configuration. -/
theorem abs_cavityFieldEnergy_le {V : (Fin M → ℝ) → ℝ} {B : ℝ} (hB : ∀ S, |V S| ≤ B)
    (J : Finset (Fin M)) (t q s : ℝ) (ω : SmartPathDisorder N M) (z : Fin M → ℝ)
    (x : SmartPathState N M × (Fin M → ℝ)) :
    |cavityFieldEnergy V J t q s ω z x| ≤ B + Real.sqrt (1 - t) * |ω.2| := by
  rw [cavityFieldEnergy_eq_bg]
  exact abs_cavityFieldEnergyBg_le hB J t q 0 s ω z x

/-- **The cavity envelope is integrable.** For old rows with integrable entries and any `w`, the
product of `exp (w |y|)` with the disorder part of the field-speed envelope (a sum over the
removed constraints `J`) is integrable; only the rows `k ∈ J` need integrable entries. -/
theorem integrable_exp_mul_cavityEnvelope {Pold : Measure (Fin M → Fin N → ℝ)}
    [IsFiniteMeasure Pold] (J : Finset (Fin M))
    (hPold : ∀ k ∈ J, ∀ i, Integrable (fun g : Fin M → Fin N → ℝ => |g k i|) Pold)
    (v : ℝ≥0) (t q w : ℝ) :
    Integrable (fun p : SmartPathDisorder N M × (Fin M → ℝ) =>
      Real.exp (w * |p.1.2|) * (1 + ∑ k ∈ J, ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, |p.1.1.1 k i| +
        Real.sqrt (t / (N + 1)) * |p.1.1.2 k| + Real.sqrt q * |p.2 k|)))
      ((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) := by
  set γ := Measure.pi fun _ : Fin M => gaussianReal 0 1 with hγ
  have hzabs (k : Fin M) : Integrable (fun z : Fin M → ℝ => |z k|) γ :=
    integrable_comp_eval (μ := fun _ : Fin M => gaussianReal 0 1) (i := k)
      (f := fun x : ℝ => |x|) (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
  have hy : Integrable (fun y : ℝ => Real.exp (w * |y|)) (gaussianReal 0 v) :=
    integrable_exp_mul_abs_gaussianReal _
  have hy0 : Integrable (fun ω : SmartPathDisorder N M => Real.exp (w * |ω.2|))
      (smartPathDisorder Pold v) := hy.comp_snd (Pold.prod γ)
  have h : Integrable (fun p : SmartPathDisorder N M × (Fin M → ℝ) =>
      Real.exp (w * |p.1.2|) + ∑ k ∈ J, ((Real.sqrt (N + 1 : ℕ))⁻¹ *
          ∑ i, |p.1.1.1 k i| * Real.exp (w * |p.1.2|) +
        Real.sqrt (t / (N + 1)) * (|p.1.1.2 k| * Real.exp (w * |p.1.2|)) +
        Real.sqrt q * (Real.exp (w * |p.1.2|) * |p.2 k|)))
      ((smartPathDisorder Pold v).prod γ) := by
    refine (hy0.comp_fst γ).add (integrable_finsetSum _ fun k hk => ?_)
    refine (((integrable_finsetSum _ fun i _ => ?_).const_mul _).add ?_).add ?_
    · exact (((hPold k hk i).comp_fst γ).mul_prod hy).comp_fst γ
    · exact ((((hzabs k).comp_snd Pold).mul_prod hy).comp_fst γ).const_mul _
    · exact (hy0.mul_prod (hzabs k)).const_mul _
  refine h.congr (ae_of_all _ fun p => ?_)
  dsimp only
  rw [mul_add, mul_one, Finset.mul_sum]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ => ?_)
  rw [← Finset.sum_mul]
  ring

/-- **The derivative of the second interpolation, for a moving observable.** For a spin law `ρ`
(finite, nonzero), a field energy `V` with partials `|∂_kV| ≤ D` and `|V| ≤ B`, old rows whose
entries in the rows `k ∈ J` are integrable and an observable `Φ(σ⃗, Y⃗)` of the replicas and of
their interpolated field vectors, bounded and differentiable in the fields with bounded partials
`Φ'_{k,r}`, the quenched replica average of `Φ(σ⃗, S̃(σ⃗))` is differentiable in the angle `s` on
`J` (with the background angle `φ` off `J`). Its derivative is the expected sum of the field
derivative `⟨∑_r ∑_{k∈J} Φ'_{k,r} · dS̃_k(σ_r)/ds⟩` and of the replica difference of the energy
speed. -/
theorem hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergyBg_field {R : Type*} [Fintype R]
    {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ]
    {V : (Fin M → ℝ) → ℝ} {V' : Fin M → (Fin M → ℝ) → ℝ}
    (hV : ∀ S, HasFDerivAt V
      (∑ k, V' k S • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℝ) k) S)
    {B D : ℝ} (hB : ∀ S, |V S| ≤ B) (hD0 : 0 ≤ D) (J : Finset (Fin M))
    (hD : ∀ k ∈ J, ∀ S, |V' k S| ≤ D) (t q φ : ℝ) (v : ℝ≥0)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold]
    (hPold : ∀ k ∈ J, ∀ i, Integrable (fun g : Fin M → Fin N → ℝ => |g k i|) Pold)
    {Φ : (R → SmartPathState N M × (Fin M → ℝ)) → (R → Fin M → ℝ) → ℝ}
    {Φ' : Fin M → R → (R → SmartPathState N M × (Fin M → ℝ)) → (R → Fin M → ℝ) → ℝ}
    (hΦ : Measurable (uncurry Φ)) {C C' : ℝ} (hΦb : ∀ σ Y, |Φ σ Y| ≤ C)
    (hΦ'b : ∀ k ∈ J, ∀ r σ Y, |Φ' k r σ Y| ≤ C')
    (hΦd : ∀ σ Y, HasFDerivAt (Φ σ) (∑ r, ∑ k, Φ' k r σ Y •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℝ) k).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : R => Fin M → ℝ) r)) Y) (s : ℝ) :
    HasDerivAt (fun s => ∫ p, ∫ σ, Φ σ (fun r => cavityFieldVecBg J t q φ s p.1 p.2 (σ r))
        ∂(Measure.pi fun _ : R => ((smartBase[ρ, M]).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
            (cavityFieldEnergyBg V J t q φ s p.1 p.2))
        ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)))
      (∫ p, ((∫ σ, ∑ r, ∑ k ∈ J, Φ' k r σ (fun r => cavityFieldVecBg J t q φ s p.1 p.2 (σ r)) *
            cavityFieldDeriv J t q s p.1 p.2 (σ r) k
            ∂(Measure.pi fun _ : R => ((smartBase[ρ, M]).prod
              (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
                (cavityFieldEnergyBg V J t q φ s p.1 p.2))) +
          replicaDiff (((smartBase[ρ, M]).prod
            (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
              (cavityFieldEnergyBg V J t q φ s p.1 p.2))
            (fun σ => Φ σ (fun r => cavityFieldVecBg J t q φ s p.1 p.2 (σ r)))
            (cavityFieldEnergyBgDeriv V' J t q φ s p.1 p.2))
        ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))) s := by
  have hVm : Measurable V :=
    (continuous_iff_continuousAt.2 fun S => (hV S).continuousAt).measurable
  set γ := Measure.pi fun _ : Fin M => gaussianReal 0 1 with hγ
  have hγne : NeZero γ := by rw [hγ]; infer_instance
  have hb₀ : Integrable (fun x : SmartPathState N M × (Fin M → ℝ) => 1 + ∑ k ∈ J,
      (Real.sqrt ((1 - t) / (N + 1)) * |x.1.2 k| + Real.sqrt (1 - q) * |x.2 k|))
      ((smartBase[ρ, M]).prod γ) :=
    (integrable_const _).add (integrable_finsetSum _ fun k _ =>
      (((integrable_abs_snd_smartPathBase k).comp_fst γ).const_mul _).add
        (((integrable_abs_eval_pi_gaussianReal 0 1 k).comp_snd (smartBase[ρ, M])).const_mul _))
  refine hasDerivAt_integral_integral_pi_tilted_comp_field
    (P := (smartPathDisorder Pold v).prod γ) (μ := (smartBase[ρ, M]).prod γ)
    (E := fun s p x => cavityFieldEnergyBg V J t q φ s p.1 p.2 x)
    (E' := fun s p x => cavityFieldEnergyBgDeriv V' J t q φ s p.1 p.2 x)
    (S := fun s p x => cavityFieldVecBg J t q φ s p.1 p.2 x)
    (S' := fun s p x => cavityFieldDeriv J t q s p.1 p.2 x)
    (A := fun p => B + Real.sqrt (1 - t) * |p.1.2|)
    (B := fun p => 1 + ∑ k ∈ J, ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, |p.1.1.1 k i| +
      Real.sqrt (t / (N + 1)) * |p.1.1.2 k| + Real.sqrt q * |p.2 k|))
    Filter.univ_mem (fun r _ => measurable_cavityFieldEnergyBg hVm J t q φ r)
    (fun r _ => measurable_cavityFieldVecBg J t q φ r) J
    (fun r _ p x => abs_cavityFieldEnergyBg_le hB J t q φ r p.1 p.2 x) (hb₀.const_mul D) hb₀
    (fun r _ p x => (abs_cavityFieldEnergyBgDeriv_le hD0 J hD t q φ r p.1 p.2 x).trans_eq
      (by ring))
    (fun r _ k hk p x => by
      simpa only [cavityFieldEnergyBgDeriv_def, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        hk, ite_true] using abs_cavityFieldEnergyBgDeriv_le
          (V' := fun j _ => if j = k then 1 else 0) zero_le_one J
            (fun j _ S => by split_ifs <;> simp) t q φ r p.1 p.2 x)
    (fun r _ k hk p x => by simp only [cavityFieldDeriv_def, hk, ite_false])
    (fun p x r _ => hasDerivAt_cavityFieldEnergyBg hV J t q φ r p.1 p.2 x)
    (fun p x r _ => hasDerivAt_cavityFieldVecBg J t q φ r p.1 p.2 x) hΦ hΦb hΦ'b hΦd ?_
  refine ((integrable_exp_mul_cavityEnvelope J hPold v t q
    (2 * ((Fintype.card R : ℝ) * Real.sqrt (1 - t)))).const_mul
      (Real.exp (2 * ((Fintype.card R : ℝ) * B)))).congr (ae_of_all _ fun p => ?_)
  dsimp only
  rw [← mul_assoc, ← Real.exp_add]
  ring_nf

/-- **The derivative of the second interpolation (Lemma 5.3.2, first step).** For a spin law `ρ`
(finite, nonzero), a field energy `V` with partials `|∂_kV| ≤ D` and `|V| ≤ B`, old rows whose
entries in the rows `k ∈ J` are integrable, any variance `v` of the last field, any set `J` of
removed constraints, any `q`, any background angle `φ` and any bounded measurable observable `F`
of the replicas, the quenched replica average is differentiable in the angle `s`, with derivative
the expected replica difference of the energy speed `cavityFieldEnergyBgDeriv`. -/
theorem hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergyBg {R : Type*} [Fintype R]
    {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ]
    {V : (Fin M → ℝ) → ℝ} {V' : Fin M → (Fin M → ℝ) → ℝ}
    (hV : ∀ S, HasFDerivAt V
      (∑ k, V' k S • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℝ) k) S)
    {B D : ℝ} (hB : ∀ S, |V S| ≤ B) (hD0 : 0 ≤ D) (J : Finset (Fin M))
    (hD : ∀ k ∈ J, ∀ S, |V' k S| ≤ D) (t q φ : ℝ) (v : ℝ≥0)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold]
    (hPold : ∀ k ∈ J, ∀ i, Integrable (fun g : Fin M → Fin N → ℝ => |g k i|) Pold)
    {F : (R → SmartPathState N M × (Fin M → ℝ)) → ℝ} (hF : Measurable F) {C : ℝ}
    (hFb : ∀ σ, |F σ| ≤ C) (s : ℝ) :
    HasDerivAt (fun s => ∫ p, ∫ σ, F σ ∂(Measure.pi fun _ : R =>
        ((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergyBg V J t q φ s p.1 p.2))
        ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)))
      (∫ p, replicaDiff (((smartBase[ρ, M]).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergyBg V J t q φ s p.1 p.2)) F
          (cavityFieldEnergyBgDeriv V' J t q φ s p.1 p.2)
        ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))) s := by
  have h := hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergyBg_field (ρ := ρ) hV hB
    hD0 J hD t q φ v hPold (Φ := fun σ _ => F σ) (Φ' := fun _ _ _ _ => 0)
    (hF.comp measurable_fst) (fun σ _ => hFb σ)
    (fun _ _ _ _ _ => (abs_zero (α := ℝ)).le)
    (fun σ Y => by
        simpa only [zero_smul, Finset.sum_const_zero] using hasFDerivAt_const (F σ) Y) s
  simpa only [zero_mul, Finset.sum_const_zero, integral_zero, zero_add] using h

end SpinGlasses

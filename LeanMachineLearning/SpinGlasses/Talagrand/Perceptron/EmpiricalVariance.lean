/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.InterpolatingHamiltonian
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.InterpolatingSmartPath
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.RemovedTermMoment
import LeanMachineLearning.ForMathlib.Probability.Gibbs.JointReplicaLaw
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ConstraintCavityComparison
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import Statlib.ForMathlib.MeasureTheory.Measure.Prod
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ConstraintCavityEndpoint
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.CavityRotation
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.TiltedSteinRatio
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEquivariance
import LeanMachineLearning.SpinGlasses.Basic
import TauCeti.Algebra.Ring.Int.Units

/-!
# The last constraint along the `s`-interpolating path (Talagrand Section 2.4)

Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Section 2.4, Eq. (2.84), and the
tools for the empirical variance of `u'`: the constraints are exchangeable, which gives Eq. (2.86),
and the last constraint is almost independent of the others.

For `N + 1` spins and `M` constraints at load `α = M / (N + 1)`, write
$$f(\sigma^1, \sigma^2) =
  \frac{1}{N + 1} \sum_{k < M} u'(S_{k, s}^1)\,u'(S_{k, s}^2) - r.$$

## Main declarations

* `SpinGlasses.abs_deriv_interpolating_pressure_add_le_cauchy_schwarz`: Eq. (2.84), Cauchy-Schwarz
  bound separating the pressure derivative error into the overlap second moment and the empirical
  variance of `u'`.
* `SpinGlasses.integral_interpolating_constraint_swap`: the constraints are exchangeable under the
  averaged interpolating Gibbs measure.
* `SpinGlasses.exists_law_deriv_mul_deriv`: the joint law of the products `u'(S_k^1) u'(S_k^2)`,
  which is exchangeable.
* `SpinGlasses.integral_empirical_variance_split_le`: Eq. (2.86), the last constraint is split off
  from the second moment of `f`.
* `SpinGlasses.integral_integral_interpolating_succ_eq_new_field`: the average with `M + 1`
  constraints is the average with `M` constraints and one new field.
* `SpinGlasses.exists_abs_integral_last_constraint_mul_le`: in the average with an observable of the
  first `M` constraints, `u'(S_M^{r₁}) u'(S_M^{r₂})` can be replaced by `r̂(q)`.

Lemma 2.4.3, the bound of the empirical variance, is the case `k = 1` of Theorem 2.5.2. It is
`SpinGlasses.integral_interpolating_deriv_empirical_variance_le` in the module
`EmpiricalVarianceHighMoments`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology

namespace SpinGlasses

/-! ### Notation for the interpolating system with `L` spins and `M` constraints -/

/-- The disorder: the rows `g`, the shared Gaussians `z` and the external field `z'`. -/
local notation "Ω[" M ", " L "]" => ((Fin M → Fin L → ℝ) × (Fin M → ℝ)) × (Fin L → ℝ)

/-- The states: the spins and the auxiliary coordinates. -/
local notation "𝓢[" M ", " L "]" => (Fin L → ℤˣ) × (Fin M → ℝ)

/-- The Gaussian law of the disorder. -/
local notation "ℙ[" M ", " L "]" => Measure.prod (Measure.prod
  (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin L => gaussianReal 0 1)
  (Measure.pi fun _ : Fin M => gaussianReal 0 1)) (Measure.pi fun _ : Fin L => gaussianReal 0 1)

/-- The reference measure of the states. -/
local notation "μ[" M ", " L "]" => Measure.prod (Measure.count : Measure (Fin L → ℤˣ))
  (Measure.pi fun _ : Fin M => gaussianReal 0 1)

/-- The interpolating field of the constraint `k`. -/
local notation "S[" L ", " s ", " q "](" ω ", " x ", " k ")" =>
  Real.sqrt s * ((Real.sqrt (L : ℕ))⁻¹ * ∑ i, Prod.fst (Prod.fst ω) k i *
    ((Prod.fst x i : ℤ) : ℝ)) +
    Real.sqrt (1 - s) * (Real.sqrt q * Prod.snd (Prod.fst ω) k +
      Real.sqrt (1 - q) * Prod.snd x k)

/-- The interpolating energy. -/
local notation "E[" M ", " L ", " u ", " s ", " q ", " r "](" ω ", " x ")" =>
  (∑ k : Fin M, u S[L, s, q](ω, x, k)) +
    ∑ i : Fin L, ((Prod.fst x i : ℤ) : ℝ) * Real.sqrt (1 - s) * Prod.snd ω i * Real.sqrt r

/-- The interpolating Gibbs law of one replica. -/
local notation "ν[" M ", " L ", " u ", " s ", " q ", " r "](" ω ")" =>
  Measure.tilted μ[M, L] fun x : 𝓢[M, L] => E[M, L, u, s, q, r](ω, x)

section CauchySchwarz

/-- The observable `(N + 1)⁻¹ ∑_k u'(a_k) u'(b_k) - r` is bounded when `|u'| ≤ D₁`. -/
theorem abs_empVar_obs_le {N M : ℕ} {u : ℝ → ℝ} {D₁ : ℝ} (hD : ∀ x, |deriv u x| ≤ D₁)
    (r : ℝ) (a b : Fin M → ℝ) :
    |((N : ℝ) + 1)⁻¹ * ∑ k : Fin M, deriv u (a k) * deriv u (b k) - r| ≤
      ((M : ℝ) / ((N : ℝ) + 1)) * |D₁| ^ 2 + |r| := by
  refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
  have hsum : |∑ k : Fin M, deriv u (a k) * deriv u (b k)| ≤ (M : ℝ) * |D₁| ^ 2 := by
    refine ((Finset.abs_sum_le_card_mul_of_abs_le _ (C := |D₁| ^ 2) fun k => ?_).trans_eq
      (by simp))
    rw [abs_mul, sq]
    exact mul_le_mul ((hD _).trans (le_abs_self D₁)) ((hD _).trans (le_abs_self D₁))
      (abs_nonneg _) (abs_nonneg D₁)
  calc ((N : ℝ) + 1)⁻¹ * |∑ k : Fin M, deriv u (a k) * deriv u (b k)|
      ≤ ((N : ℝ) + 1)⁻¹ * ((M : ℝ) * |D₁| ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((M : ℝ) / ((N : ℝ) + 1)) * |D₁| ^ 2 := by ring

/-- Joint measurability of the two-replica observable `c * ∑_k u'(S_k(x⁰)) u'(S_k(x¹)) - r`
from joint measurability of each field `S_k`. -/
private lemma measurable_empVar_obs_joint {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {M : ℕ} (u : ℝ → ℝ) (c r : ℝ) {S : Ω → X → Fin M → ℝ}
    (hS : ∀ k, Measurable fun p : Ω × X => S p.1 p.2 k) :
    Measurable fun p : Ω × (Fin 2 → X) =>
      c * ∑ k : Fin M, deriv u (S p.1 (p.2 0) k) * deriv u (S p.1 (p.2 1) k) - r := by
  have hS_l (l : Fin 2) (k : Fin M) :
      Measurable fun p : Ω × (Fin 2 → X) => S p.1 (p.2 l) k :=
    (hS k).comp (measurable_fst.prodMk ((measurable_pi_apply l).comp measurable_snd))
  refine ((Finset.measurable_sum _ fun k _ => ?_).const_mul _).sub_const r
  exact ((measurable_deriv u).comp (hS_l 0 k)).mul ((measurable_deriv u).comp (hS_l 1 k))

/-- **Eq. (2.84): Cauchy-Schwarz bound on the regrouped `s`-interpolating pressure derivative.**
If `p'(s)` satisfies `hasDerivAt_interpolating_pressure_regrouped` (so `s ∈ (0, 1)`, `q ∈ [0, 1]`,
`r ≥ 0`), then by the Cauchy-Schwarz inequality under the joint law of the
disorder and the two replicas,
`|p'(s) + (r / 2)(1 - q)| ≤ (1 / 2) * ν_s((R_{1,2} - q)²)^{1/2} * ν_s(f²)^{1/2}`. -/
theorem abs_deriv_interpolating_pressure_add_le_cauchy_schwarz
    {N M : ℕ} {u : ℝ → ℝ} {B D₁ D₂ : ℝ} (hu : SmartPathPotential₂ u B D₁ D₂)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr0 : 0 ≤ r) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ d,
      HasDerivAt (fun s' => ((N : ℝ) + 1)⁻¹ * ∫ ω, Real.log (∫ x : 𝓢[M, N + 1],
        Real.exp (E[M, N + 1, u, s', q, r](ω, x)) ∂μ[M, N + 1]) ∂ℙ[M, N + 1]) d s ∧
      |d + (r / 2) * (1 - q)| ≤
        (1 / 2) *
          (∫ ω, ∫ σ : Fin 2 → 𝓢[M, N + 1],
              (((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ) - q) ^ 2
              ∂(Measure.pi fun _ : Fin 2 => ν[M, N + 1, u, s, q, r](ω)) ∂ℙ[M, N + 1]) ^
            (1 / (2 : ℝ)) *
          (∫ ω, ∫ σ : Fin 2 → 𝓢[M, N + 1],
              (((N : ℝ) + 1)⁻¹ * ∑ k : Fin M, deriv u (S[N + 1, s, q](ω, σ 0, k)) *
                deriv u (S[N + 1, s, q](ω, σ 1, k)) - r) ^ 2
              ∂(Measure.pi fun _ : Fin 2 => ν[M, N + 1, u, s, q, r](ω)) ∂ℙ[M, N + 1]) ^
            (1 / (2 : ℝ)) := by
  let R_obs (σ : Fin 2 → 𝓢[M, N + 1]) : ℝ :=
    ((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)
  let S_fn (ω : Ω[M, N + 1]) (x : 𝓢[M, N + 1]) (k : Fin M) : ℝ := S[N + 1, s, q](ω, x, k)
  let f (ω : Ω[M, N + 1]) (σ : Fin 2 → 𝓢[M, N + 1]) : ℝ :=
    ((N : ℝ) + 1)⁻¹ * ∑ k : Fin M, deriv u (S_fn ω (σ 0) k) * deriv u (S_fn ω (σ 1) k) - r
  refine ⟨_, hasDerivAt_interpolating_pressure_regrouped (N := N) (M := M) hu hq hr0 hs, ?_⟩
  obtain ⟨Q, hQ, hQi⟩ := exists_isProbabilityMeasure_forall_integral_integral_pi_tilted_eq
    (ι := Fin 2) (measurable_interpEnergy_joint (L := N + 1) (M := M) hu.measurable s q r)
    ℙ[M, N + 1] (isProbabilityMeasure_tilted_interpEnergy (L := N + 1) hu.measurable hu.le s q r)
  have hX : Measurable fun p : Ω[M, N + 1] × (Fin 2 → 𝓢[M, N + 1]) => R_obs p.2 - q :=
    by fun_prop
  have hF : Measurable fun p : Ω[M, N + 1] × (Fin 2 → 𝓢[M, N + 1]) => f p.1 p.2 :=
    measurable_empVar_obs_joint u ((N : ℝ) + 1)⁻¹ r (S := S_fn)
      fun k => measurable_interpField_joint (L := N + 1) (M := M) s q k
  have hXb (σ) : |R_obs σ - q| ≤ 2 := abs_spin_overlap_sub_le_two hq (σ 0).1 (σ 1).1
  have hFb (ω) (σ : Fin 2 → 𝓢[M, N + 1]) :=
    abs_empVar_obs_le (N := N) hu.abs_deriv_le r (S_fn ω (σ 0)) (S_fn ω (σ 1))
  have hsq {b x : ℝ} (hx : |x| ≤ b) : ‖x ^ 2‖ ≤ b ^ 2 :=
    (norm_pow x 2).trans_le (pow_le_pow_left₀ (norm_nonneg x) hx 2)
  have h0 (G : Ω[M, N + 1] × (Fin 2 → 𝓢[M, N + 1]) → ℝ) : 0 ≤ ∫ p, G p ^ 2 ∂Q :=
    integral_nonneg fun _ => sq_nonneg _
  have h := abs_integral_mul_le_of_integral_sq_le
    (MemLp.of_bound (p := 2) hX.aestronglyMeasurable 2 (.of_forall fun p => hXb p.2))
    (MemLp.of_bound (p := 2) hF.aestronglyMeasurable _ (.of_forall fun p => hFb p.1 p.2))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sq_sqrt (h0 _)).ge (Real.sq_sqrt (h0 _)).ge
  rw [← hQi (G := fun _ σ => (R_obs σ - q) ^ 2) (hX.pow_const 2)
      fun _ σ => hsq (hXb σ), ← hQi (G := fun ω σ => f ω σ ^ 2) (hF.pow_const 2)
      fun ω σ => hsq (hFb ω σ), ← hQi (G := fun ω σ => (R_obs σ - q) * f ω σ)
      (hX.mul hF) fun ω σ => abs_mul_le_mul_of_abs_le (hXb σ) (hFb ω σ)] at h
  have habs (x : ℝ) : |-(r / 2) * (1 - q) - 1 / 2 * x + r / 2 * (1 - q)| = 1 / 2 * |x| := by
    rw [show -(r / 2) * (1 - q) - 1 / 2 * x + r / 2 * (1 - q) = -(1 / 2 * x) by ring, abs_neg,
      abs_mul, abs_of_pos one_half_pos]
  rw [habs, mul_assoc, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_left h one_half_pos.le

end CauchySchwarz

section Exchangeability

variable {L M : ℕ} {ι : Type*} [Fintype ι] {u : ℝ → ℝ}

/-- **The constraints can be permuted.** Exchanging the constraints `j₁` and `j₂` in the disorder
and in the states does not change the average of a function of all interpolating fields. -/
theorem integral_interpolating_constraint_swap (hu : Measurable u) (s q r : ℝ) (j₁ j₂ : Fin M)
    {Ψ : (ι → Fin M → ℝ) → ℝ} (hΨ : Measurable Ψ) :
    ∫ ω, ∫ σ : ι → 𝓢[M, L], Ψ (fun l j => S[L, s, q](ω, σ l, Equiv.swap j₁ j₂ j))
        ∂(Measure.pi fun _ : ι => ν[M, L, u, s, q, r](ω)) ∂ℙ[M, L] =
      ∫ ω, ∫ σ : ι → 𝓢[M, L], Ψ (fun l j => S[L, s, q](ω, σ l, j))
        ∂(Measure.pi fun _ : ι => ν[M, L, u, s, q, r](ω)) ∂ℙ[M, L] := by
  have hS : Measurable fun p : Ω[M, L] × (ι → 𝓢[M, L]) =>
      Ψ fun l j => S[L, s, q](p.1, p.2 l, j) :=
    hΨ.comp (measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun j =>
      measurable_interpField_replica_joint s q j l)
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_))
    ((measurePreserving_interpConstraintDisorderSwap (L := L) j₁
      j₂).integral_comp_of_aestronglyMeasurable (measurable_integral_pi_tilted (μ := μ[M, L])
        (measurable_interpEnergy_joint hu s q r) hS).aestronglyMeasurable)
  have hν : ν[M, L, u, s, q, r](interpConstraintDisorderSwap j₁ j₂ ω) =
      ν[M, L, u, s, q, r](ω).map (interpConstraintStateSwap j₁ j₂) := by
    rw [map_tilted_measurableEquiv (interpConstraintStateSwap j₁ j₂)
      (measurePreserving_interpConstraintStateSwap j₁ j₂)]
    congr 1; funext x
    dsimp only [Function.comp_apply]
    rw [interpConstraintStateSwap_symm_apply]
    dsimp only [interpConstraintDisorderSwap]
    congr 1
    rw [← Equiv.sum_comp (Equiv.swap j₁ j₂)]
    exact Finset.sum_congr rfl fun _ _ => by simp
  dsimp only
  rw [hν, integral_pi_map_equiv _ (interpConstraintStateSwap j₁ j₂)]
  simp [interpConstraintDisorderSwap, interpConstraintStateSwap_apply]

/-- **The joint law of the products `u'(S_j^1) u'(S_j^2)`.** One probability measure `Q` on
`Fin M → ℝ` represents the averages of all continuous functions of these `M` products. The
coordinates are bounded by `|D₁| ^ 2`, and `Q` does not change when two of them are exchanged. -/
theorem exists_law_deriv_mul_deriv (hu : Measurable u) {B D₁ : ℝ} (hB : ∀ x, u x ≤ B)
    (hD₁ : ∀ x, |deriv u x| ≤ D₁) (L M : ℕ) (s q r : ℝ) :
    ∃ Q : Measure (Fin M → ℝ), IsProbabilityMeasure Q ∧ (∀ j, ∀ᵐ x ∂Q, |x j| ≤ |D₁| ^ 2) ∧
      (∀ {G : (Fin M → ℝ) → ℝ}, Continuous G →
        ∫ ω, ∫ σ : Fin 2 → 𝓢[M, L],
          G (fun j => deriv u S[L, s, q](ω, σ 0, j) * deriv u S[L, s, q](ω, σ 1, j))
          ∂(Measure.pi fun _ : Fin 2 => ν[M, L, u, s, q, r](ω)) ∂ℙ[M, L] = ∫ x, G x ∂Q) ∧
      ∀ (j₁ j₂ : Fin M) {G : (Fin M → ℝ) → ℝ}, Continuous G →
        ∫ x, G (fun j => x (Equiv.swap j₁ j₂ j)) ∂Q = ∫ x, G x ∂Q := by
  have hu' : Measurable (deriv u) := measurable_deriv u
  obtain ⟨Q, hQ, hQi⟩ := exists_isProbabilityMeasure_forall_integral_integral_pi_tilted_eq
    (ι := Fin 2) (measurable_interpEnergy_joint (L := L) (M := M) hu s q r) ℙ[M, L]
    (isProbabilityMeasure_tilted_interpEnergy (L := L) hu hB s q r)
  have hT : Measurable fun (p : Ω[M, L] × (Fin 2 → 𝓢[M, L])) (j : Fin M) =>
      deriv u S[L, s, q](p.1, p.2 0, j) * deriv u S[L, s, q](p.1, p.2 1, j) :=
    measurable_pi_iff.2 fun j => (hu'.comp (measurable_interpField_replica_joint s q j 0)).mul
      (hu'.comp (measurable_interpField_replica_joint s q j 1))
  have hTb (x y : ℝ) : |deriv u x * deriv u y| ≤ |D₁| ^ 2 :=
    abs_mul_le_sq_of_abs_le ((hD₁ x).trans (le_abs_self D₁)) ((hD₁ y).trans (le_abs_self D₁))
  have hQ' {G : (Fin M → ℝ) → ℝ} (hG : Continuous G) :
      ∫ ω, ∫ σ : Fin 2 → 𝓢[M, L],
        G (fun j => deriv u S[L, s, q](ω, σ 0, j) * deriv u S[L, s, q](ω, σ 1, j))
        ∂(Measure.pi fun _ : Fin 2 => ν[M, L, u, s, q, r](ω)) ∂ℙ[M, L] = ∫ x, G x ∂(Q.map
          fun (p : Ω[M, L] × (Fin 2 → 𝓢[M, L])) (j : Fin M) =>
            deriv u S[L, s, q](p.1, p.2 0, j) * deriv u S[L, s, q](p.1, p.2 1, j)) := by
    obtain ⟨C, hC⟩ := (isCompact_univ_pi fun _ : Fin M =>
      isCompact_Icc (a := -|D₁| ^ 2) (b := |D₁| ^ 2)).exists_bound_of_continuousOn hG.continuousOn
    rw [integral_map hT.aemeasurable hG.measurable.aestronglyMeasurable]
    exact hQi (G := fun ω σ =>
      G fun j => deriv u S[L, s, q](ω, σ 0, j) * deriv u S[L, s, q](ω, σ 1, j))
      (hG.measurable.comp hT) fun ω σ => hC _ fun j _ => abs_le.1 (hTb _ _)
  refine ⟨_, inferInstance, fun j => ?_, hQ',
    fun j₁ j₂ G hG => ?_⟩
  · exact (ae_map_iff hT.aemeasurable (measurableSet_le (measurable_pi_apply j).norm
      measurable_const)).2 (ae_of_all _ fun p => hTb _ _)
  · rw [← hQ' hG, ← hQ' (G := fun x => G fun j => x (Equiv.swap j₁ j₂ j)) (by fun_prop)]
    exact integral_interpolating_constraint_swap hu s q r j₁ j₂
      (Ψ := fun v => G fun j => deriv u (v 0 j) * deriv u (v 1 j))
      (hG.measurable.comp (by fun_prop))

/-- **Eq. (2.86): the last constraint is split off.** For `N + 1` spins and `M + 1` constraints,
let `α = (M + 1) / (N + 1)`, let `f = (N + 1)⁻¹ ∑_{k ≤ M} u'(S_k^1) u'(S_k^2) - r`, and let `f⁻` be
the same quantity without the last constraint. The constraints are exchangeable, therefore
`ν_s(f²) = ν_s((α u'(S_M^1) u'(S_M^2) - r) f)`, which is at most
`ν_s((α u'(S_M^1) u'(S_M^2) - r) f⁻) + (α D₁² + |r|) D₁² / (N + 1)`. -/
theorem integral_empirical_variance_split_le {N M : ℕ} (hu : Measurable u) {B D₁ : ℝ}
    (hB : ∀ x, u x ≤ B) (hD₁ : ∀ x, |deriv u x| ≤ D₁) (s q r : ℝ) :
    ∫ ω, ∫ σ : Fin 2 → 𝓢[M + 1, N + 1], (((N : ℝ) + 1)⁻¹ * ∑ k : Fin (M + 1),
        deriv u S[N + 1, s, q](ω, σ 0, k) * deriv u S[N + 1, s, q](ω, σ 1, k) - r) ^ 2
        ∂(Measure.pi fun _ : Fin 2 => ν[M + 1, N + 1, u, s, q, r](ω)) ∂ℙ[M + 1, N + 1] ≤
      ∫ ω, ∫ σ : Fin 2 → 𝓢[M + 1, N + 1], (((M + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) *
          (deriv u S[N + 1, s, q](ω, σ 0, Fin.last M) *
            deriv u S[N + 1, s, q](ω, σ 1, Fin.last M)) - r) *
          (((N : ℝ) + 1)⁻¹ * ∑ k : Fin M, deriv u S[N + 1, s, q](ω, σ 0, k.castSucc) *
            deriv u S[N + 1, s, q](ω, σ 1, k.castSucc) - r)
        ∂(Measure.pi fun _ : Fin 2 => ν[M + 1, N + 1, u, s, q, r](ω)) ∂ℙ[M + 1, N + 1] +
      (((M + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) * |D₁| ^ 2 + |r|) * |D₁| ^ 2 / ((N : ℝ) + 1) := by
  obtain ⟨Q, hQ, hQb, hQi, hQs⟩ := exists_law_deriv_mul_deriv hu hB hD₁ (N + 1) (M + 1) s q r
  have h := integral_mul_sum_sub_sq_le_of_symm
    (T := fun (j : Fin (M + 1)) (x : Fin (M + 1) → ℝ) => x j)
    (fun j => (measurable_pi_apply j).aestronglyMeasurable)
    (inv_nonneg.2 (by positivity : 0 ≤ (N : ℝ) + 1)) hQb r (Fin.last M) fun j => by
      have h := hQs (Fin.last M) j
        (G := fun x : Fin (M + 1) → ℝ => x (Fin.last M) * (((N : ℝ) + 1)⁻¹ * ∑ l, x l - r))
        (by fun_prop)
      simpa only [Equiv.swap_apply_left, Equiv.sum_comp (Equiv.swap (Fin.last M) j)] using h
  rw [hQi (G := fun x : Fin (M + 1) → ℝ => (((N : ℝ) + 1)⁻¹ * ∑ k, x k - r) ^ 2) (by fun_prop),
    hQi (G := fun x : Fin (M + 1) → ℝ => (((M + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) * x (Fin.last M) - r) *
      (((N : ℝ) + 1)⁻¹ * ∑ k : Fin M, x k.castSucc - r)) (by fun_prop)]
  refine h.trans_eq (congrArg₂ _ (congrArg (integral Q) (funext fun x => ?_)) ?_)
  · rw [Fin.sum_univ_castSucc, Fintype.card_fin]
    ring
  · rw [Fintype.card_fin]
    ring

end Exchangeability

/-- The standard Gaussian law of a vector with the index set `K`. -/
local notation "γ[" K "]" => Measure.pi fun _ : K => gaussianReal 0 1

/-- The coefficients of the row and of the shared Gaussian of a constraint in its field. -/
local notation "X[" L ", " s ", " q "]" => fun τ : Fin L → ℤˣ =>
  Sum.elim (fun i : Fin L => Real.sqrt s * (Real.sqrt (L : ℕ))⁻¹ * ((τ i : ℤ) : ℝ))
    fun _ : Unit => Real.sqrt (1 - s) * Real.sqrt q

/-- The coefficient of the auxiliary coordinate of a constraint in its field. -/
local notation "b[" s ", " q "]" => fun _ : Unit => Real.sqrt (1 - s) * Real.sqrt (1 - q)

section LastConstraint

/-- **The last constraint as a new field.** The average over the disorder and the replicas of the
interpolating system with `M + 1` constraints, of a function of the first `M` constraints and of the
last field, is the average for the system with `M` constraints to which the term `u (S)` is added in
the energy. Here `S` is the scalar product of a new standard Gaussian vector, shared by the
replicas, with a vector that depends on the spins, plus `√(1 - s) √(1 - q) ξ` with a new standard
Gaussian variable `ξ` that the replicas do not share. -/
theorem integral_integral_interpolating_succ_eq_new_field {L M : ℕ} {R : Type*} [Fintype R]
    {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B) (s q r : ℝ)
    {Ψ : Ω[M, L] → (R → 𝓢[M, L]) → (R → ℝ) → ℝ}
    (hΨ : Measurable fun p : Ω[M, L] × (R → 𝓢[M, L]) × (R → ℝ) => Ψ p.1 p.2.1 p.2.2) :
    ∫ ω, ∫ σ : R → 𝓢[M + 1, L], Ψ ((Fin.init ω.1.1, Fin.init ω.1.2), ω.2)
        (fun l => ((σ l).1, Fin.init (σ l).2)) (fun l => S[L, s, q](ω, σ l, Fin.last M))
        ∂(Measure.pi fun _ : R => ν[M + 1, L, u, s, q, r](ω)) ∂ℙ[M + 1, L] =
      ∫ p : Ω[M, L] × (Fin L ⊕ Unit → ℝ), ∫ a : R → 𝓢[M, L] × (Unit → ℝ),
        Ψ p.1 (fun l => (a l).1) (fun l => X[L, s, q] (a l).1.1 ⬝ᵥ p.2 + b[s, q] ⬝ᵥ (a l).2)
        ∂(Measure.pi fun _ : R => (ν[M, L, u, s, q, r](p.1).prod γ[Unit]).tilted
          fun x => u (X[L, s, q] x.1.1 ⬝ᵥ p.2 + b[s, q] ⬝ᵥ x.2))
        ∂(ℙ[M, L].prod γ[Fin L ⊕ Unit]) := by
  have hS := measurable_dotProduct_label_add_dotProduct_label (K_aux := Unit)
    (measurable_fst : Measurable (Prod.fst : 𝓢[M, L] → Fin L → ℤˣ)) X[L, s, q] fun _ => b[s, q]
  have hφ := ((MeasurePreserving.id μ[M, L]).prod (measurePreserving_funUnique
    (gaussianReal 0 1) Unit).symm).comp (measurePreserving_interpStateLastSplit L M)
  have hfield (ω : Ω[M + 1, L]) (x : 𝓢[M + 1, L]) : S[L, s, q](ω, x, Fin.last M) =
      X[L, s, q] x.1 ⬝ᵥ Sum.elim (ω.1.1 (Fin.last M)) (fun _ => ω.1.2 (Fin.last M)) +
        b[s, q] ⬝ᵥ fun _ => x.2 (Fin.last M) := by
    rw [sumElim_dotProduct_sumElim]
    simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton, Finset.mul_sum]
    rw [mul_add, ← add_assoc, ← mul_assoc, ← mul_assoc]
    refine congrArg₂ _ (congrArg₂ _ (Finset.sum_congr rfl fun i _ => ?_) rfl) rfl
    ring
  refine Eq.trans ?_ (integral_integral_pi_tilted_eq_of_split _ _ μ[M, L] γ[Unit]
    (measurable_interpEnergy_joint hu s q r)
    (fun ω => integrable_exp_of_ae_le (measurable_interpEnergy_slice hu s q r ω).aemeasurable
      (ae_of_all _ (interpEnergy_le hB s q r ω)))
    (measurePreserving_interpConstraintDisorder_lastSplit L M) hφ
    (V := fun w x => u (X[L, s, q] x.1.1 ⬝ᵥ w + b[s, q] ⬝ᵥ x.2)) (hu.comp hS)
    (E' := fun ω x => E[M + 1, L, u, s, q, r](ω, x)) (fun ω x => ?_)
    (G := fun p a => Ψ p.1 (fun l => (a l).1)
      (fun l => X[L, s, q] (a l).1.1 ⬝ᵥ p.2 + b[s, q] ⬝ᵥ (a l).2))
    (hΨ.comp ((measurable_fst.comp measurable_fst).prodMk (Measurable.prodMk (by fun_prop)
      (Measurable.of_eval fun l => hS.comp (by fun_prop : Measurable fun p :
        (Ω[M, L] × (Fin L ⊕ Unit → ℝ)) × (R → 𝓢[M, L] × (Unit → ℝ)) => (p.1.2, p.2 l)))))))
  · simp only [Function.comp_apply, interpStateLastSplit_apply, hfield]
    rfl
  · rw [Fin.sum_univ_castSucc, hfield, add_right_comm]
    simp only [Function.comp_apply, interpStateLastSplit_apply]
    rfl

/-- The field of a constraint has the variance one, and its covariance for two replicas differs from
`q` by at most the distance of the overlap from `q`. -/
private lemma interp_field_dotProducts {N : ℕ} {s q : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) :
    (∀ τ, X[N + 1, s, q] τ ⬝ᵥ X[N + 1, s, q] τ + b[s, q] ⬝ᵥ b[s, q] = 1) ∧
      ∀ τ τ', |q - X[N + 1, s, q] τ ⬝ᵥ X[N + 1, s, q] τ'| ≤
        |((N : ℝ) + 1)⁻¹ * ∑ i, ((τ i : ℤ) : ℝ) * ((τ' i : ℤ) : ℝ) - q| := by
  have hX (τ τ' : Fin (N + 1) → ℤˣ) : X[N + 1, s, q] τ ⬝ᵥ X[N + 1, s, q] τ' =
      s * (((N : ℝ) + 1)⁻¹ * ∑ i, ((τ i : ℤ) : ℝ) * ((τ' i : ℤ) : ℝ)) + (1 - s) * q := by
    have hL : (Real.sqrt (N + 1 : ℕ))⁻¹ * (Real.sqrt (N + 1 : ℕ))⁻¹ = ((N : ℝ) + 1)⁻¹ := by
      rw [Real.inv_sqrt_mul_self (Nat.cast_nonneg _), Nat.cast_succ]
    rw [sumElim_dotProduct_sumElim]
    simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton, Finset.mul_sum]
    refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => ?_) ?_
    · linear_combination (Real.sqrt (N + 1 : ℕ))⁻¹ ^ 2 * ((τ i : ℤ) : ℝ) * ((τ' i : ℤ) : ℝ) *
        Real.mul_self_sqrt hs.1 + s * ((τ i : ℤ) : ℝ) * ((τ' i : ℤ) : ℝ) * hL
    · linear_combination q * Real.mul_self_sqrt (sub_nonneg.2 hs.2) +
        Real.sqrt (1 - s) ^ 2 * Real.mul_self_sqrt hq.1
  refine ⟨fun τ => ?_, fun τ τ' => ?_⟩
  · have h1 : ∑ i, ((τ i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ) = (N : ℝ) + 1 := by simp [← sq]
    rw [hX, h1, inv_mul_cancel₀ (by positivity)]
    simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton]
    linear_combination (1 - q) * Real.mul_self_sqrt (sub_nonneg.2 hs.2) +
      Real.sqrt (1 - s) ^ 2 * Real.mul_self_sqrt (sub_nonneg.2 hq.2)
  · have hsub : q - X[N + 1, s, q] τ ⬝ᵥ X[N + 1, s, q] τ' =
        s * (q - ((N : ℝ) + 1)⁻¹ * ∑ i, ((τ i : ℤ) : ℝ) * ((τ' i : ℤ) : ℝ)) := by
      rw [hX]; ring
    rw [hsub, abs_mul, abs_of_nonneg hs.1, abs_sub_comm]
    exact mul_le_of_le_one_left (abs_nonneg _) hs.2

/-- **The last constraint is almost independent of the others.** Let `f` be a bounded measurable
observable of any finite number of replicas that depends only on the first `M` constraints (their
disorder and the auxiliary coordinates) and on the spins. Under the interpolating Gibbs measure
with `M + 1` constraints, the product `u'(S_M^{r₁}) u'(S_M^{r₂})` of the last constraint can be
replaced by `r̂(q)`. For Hölder conjugate exponents `p₁, p₂` the error is at most
`K ν_s(|f|^{p₁})^{1/p₁} ν_s(|R_{1,2} - q|^{p₂})^{1/p₂}`.

This is Proposition 2.3.5 (`exists_abs_integral_deriv_mul_deriv_sub_rhat_mul_le_holder`) for the
system with `M` constraints and one new field. All spins of the new field have the same weight,
therefore the covariance of the field is a function of the overlap, and the term of order
`1 / (N + 1)` of Eq. (2.62) does not appear. -/
theorem exists_abs_integral_last_constraint_mul_le.{uR} (R : Type uR) [Fintype R] (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (N M : ℕ) {s q r : ℝ}, s ∈ Icc (0 : ℝ) 1 → q ∈ Icc (0 : ℝ) 1 →
        ∀ {u : ℝ → ℝ}, (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        ∀ {r₁ r₂ : R}, r₁ ≠ r₂ →
        ∀ {f₀ : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ) →
          (R → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) → ℝ}, Measurable (Function.uncurry f₀) →
        ∀ {C : ℝ}, (∀ ω a, |f₀ ω a| ≤ C) → ∀ {p₁ p₂ : ℝ}, p₁.HolderConjugate p₂ →
        |∫ ω, ∫ σ, (deriv u S[N + 1, s, q](ω, σ r₁, Fin.last M) *
              deriv u S[N + 1, s, q](ω, σ r₂, Fin.last M) - perceptronRhat u q) *
            f₀ ((Fin.init ω.1.1, Fin.init ω.1.2), ω.2) (fun l => ((σ l).1, Fin.init (σ l).2))
            ∂(Measure.pi fun _ : R => ν[M + 1, N + 1, u, s, q, r](ω)) ∂ℙ[M + 1, N + 1]| ≤
          K * ((∫ ω, ∫ σ, |f₀ ((Fin.init ω.1.1, Fin.init ω.1.2), ω.2)
                fun l => ((σ l).1, Fin.init (σ l).2)| ^ p₁
                ∂(Measure.pi fun _ : R => ν[M + 1, N + 1, u, s, q, r](ω)) ∂ℙ[M + 1, N + 1]) ^
                  (1 / p₁) *
              (∫ ω, ∫ σ, |((N : ℝ) + 1)⁻¹ *
                  ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ) - q| ^ p₂
                ∂(Measure.pi fun _ : Fin 2 => ν[M + 1, N + 1, u, s, q, r](ω)) ∂ℙ[M + 1, N + 1]) ^
                  (1 / p₂)) := by
  obtain ⟨K, hK0, hK⟩ :=
    exists_abs_integral_deriv_mul_deriv_sub_rhat_mul_le_holder.{uR, 0, 0, 0, 0, 0} R D
  refine ⟨K, hK0, ?_⟩
  intro N M s q r hs hq u hd hb r₁ r₂ hr f₀ hf₀ C hf₀C p₁ p₂ hp
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hu' : Measurable (deriv u) := measurable_deriv u
  obtain ⟨hvar, hcov⟩ := interp_field_dotProducts (N := N) hs hq
  have hf_m : Measurable fun p : Ω[M, N + 1] × (R → 𝓢[M, N + 1]) × (R → ℝ) => f₀ p.1 p.2.1 :=
    hf₀.comp (by fun_prop : Measurable fun p : Ω[M, N + 1] × (R → 𝓢[M, N + 1]) × (R → ℝ) =>
      (p.1, p.2.1))
  -- the averages with the last constraint are averages with a new field
  have hW := integral_integral_interpolating_succ_eq_new_field (L := N + 1) hu.measurable hu.le
    s q r (Ψ := fun ω a S => f₀ ω a * (deriv u (S r₁) * deriv u (S r₂)))
    (hf_m.mul (by fun_prop))
  have hU := integral_integral_interpolating_succ_eq_new_field (L := N + 1) hu.measurable hu.le
    s q r (Ψ := fun ω a (_ : R → ℝ) => f₀ ω a) hf_m
  have hA := integral_integral_interpolating_succ_eq_new_field (L := N + 1) hu.measurable hu.le
    s q r (Ψ := fun ω a (_ : R → ℝ) => |f₀ ω a| ^ p₁) (hf_m.norm.pow_const p₁)
  have hB := integral_integral_interpolating_succ_eq_new_field (L := N + 1) (M := M) hu.measurable
    hu.le s q r (Ψ := fun _ (a : Fin 2 → 𝓢[M, N + 1]) (_ : Fin 2 → ℝ) => |((N : ℝ) + 1)⁻¹ *
      ∑ i, (((a 0).1 i : ℤ) : ℝ) * (((a 1).1 i : ℤ) : ℝ) - q| ^ p₂)
    ((by fun_prop : Measurable fun p : Ω[M, N + 1] × (Fin 2 → 𝓢[M, N + 1]) × (Fin 2 → ℝ) =>
      ((N : ℝ) + 1)⁻¹ * ∑ i, (((p.2.1 0).1 i : ℤ) : ℝ) * (((p.2.1 1).1 i : ℤ) : ℝ) -
        q).norm.pow_const p₂)
  have h := hK ℙ[M, N + 1] μ[M, N + 1]
    (measurable_interpEnergy_joint (L := N + 1) (M := M) hu.measurable s q r)
    (fun ω => integrable_exp_of_ae_le
      (measurable_interpEnergy_slice (L := N + 1) (M := M) hu.measurable s q r ω).aemeasurable
      (ae_of_all μ[M, N + 1] (interpEnergy_le hu.le s q r ω)))
    (π := Prod.fst) measurable_fst X[N + 1, s, q] b[s, q] hq hvar hd hb hf₀ hf₀C (ε := 0)
    (d := fun τ τ' => |((N : ℝ) + 1)⁻¹ * ∑ i, ((τ i : ℤ) : ℝ) * ((τ' i : ℤ) : ℝ) - q|)
    (fun _ _ => abs_nonneg _) (fun τ τ' => (hcov τ τ').trans_eq (add_zero _).symm) hr hp
  simp only [zero_mul, add_zero, ← hW, ← hU, ← hA, ← hB] at h
  refine (congrArg abs ?_).trans_le h
  have hSm (l : R) := hu'.comp
    (measurable_interpField_replica_joint (L := N + 1) (M := M + 1) s q (Fin.last M) l)
  exact integral_integral_pi_tilted_sub_const_mul
    (measurable_interpEnergy_joint (L := N + 1) (M := M + 1) hu.measurable s q r)
    ℙ[M + 1, N + 1] ((hSm r₁).mul (hSm r₂)) (hf₀.comp (by simp only [Fin.init_def]; fun_prop :
      Measurable fun p : Ω[M + 1, N + 1] × (R → 𝓢[M + 1, N + 1]) =>
        (((Fin.init p.1.1.1, Fin.init p.1.1.2), p.1.2), fun l => ((p.2 l).1, Fin.init (p.2 l).2))))
    (fun _ _ => abs_mul_le_sq_of_abs_le (hu.abs_deriv_le_abs _) (hu.abs_deriv_le_abs _))
    (fun _ _ => hf₀C _ _) (perceptronRhat u q)

end LastConstraint

end SpinGlasses

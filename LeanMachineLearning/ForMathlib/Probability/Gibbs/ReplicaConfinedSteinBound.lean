/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FreshReplicas
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfinedStein
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Analysis.Calculus.TiltedDerivBound
import LeanMachineLearning.ForMathlib.Analysis.Convex.LogConcaveMarginal
import LeanMachineLearning.ForMathlib.Analysis.Normed.Group.PolyGrowth
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfined
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfinedGaussianProduct
import Mathlib.RingTheory.Finiteness.Prod

/-!
# A covariance bound for the square-root path of confined Gibbs states

The derivative along `v ↦ √v X + √(1 - v) Y` computed in `Gibbs/ReplicaConfinedStein` is a sum of
six groups of replica averages, each against one covariance
`E[S'(σᵃ) S(σᵇ)] = (X(xᵃ) ⬝ᵥ X(xᵇ) - Y ⬝ᵥ Y - 1_{a = b} c²) / 2`.
Here the derivative is bounded by a constant, which depends only on the number of replicas and on
the bounds of `u'`, `u''` and `ψ`, times the sum of the averages of `|f| |covariance|` over two
fresh replicas. The constant does not depend on the dimension of the configuration space.

## Main statements

* `MeasureTheory.exists_hasDerivAt_integral_integral_pi_tilted_prod_gaussianReal_sqrt_abs_le`
* `MeasureTheory.continuousOn_integral_integral_pi_tilted_prod_gaussianReal_sqrt`
* `MeasureTheory.integrable_prod_pi_tilted_prod_gaussianReal_sqrt`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Set Filter Matrix Asymptotics
open scoped NNReal Topology

namespace MeasureTheory

universe u

variable {E K : Type*} {R : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The pairs of replicas in the six covariance groups are different pairs of replicas. -/
private theorem sum_covariance_groups_le [Fintype R] [DecidableEq R]
    {T : Option (Option R) → Option (Option R) → ℝ} (hT : ∀ a b, 0 ≤ T a b) :
    (∑ i : R, T (some (some i)) (some (some i))) +
      (∑ i : R, ∑ j ∈ Finset.univ.erase i, T (some (some i)) (some (some j))) +
      (∑ i : R, T (some (some i)) none) + T none none + (∑ j : R, T none (some (some j))) +
      T none (some none) ≤ ∑ a, ∑ b, T a b := by
  have h1 := Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset R)) =>
    hT (some (some i)) (some none)
  have h2 := Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) => hT (some none) b
  rw [← Finset.sum_add_distrib]
  simp only [fun i => Finset.add_sum_erase Finset.univ (fun j => T (some (some i)) (some (some j)))
    (Finset.mem_univ i), Fintype.sum_option, Finset.sum_add_distrib] at h2 ⊢
  linarith only [h1, h2]

section SqrtPath

variable [Fintype K] [Fintype R] {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
  {κ : ℝ} (hκ : 0 < κ) {B₀ c₀ : Ω → ℝ} (hB₀ : ∀ ω, 0 ≤ B₀ ω)
  (hmom : ∀ deg : ℕ, Integrable (fun ω => (1 + B₀ ω + c₀ ω) ^ deg) P₀)
  {E₀ : Ω → E → ℝ} (hE₀m : Measurable fun p : Ω × E => E₀ p.1 p.2)
  (hE₀_conf : ∀ ω x, E₀ ω x ≤ B₀ ω * ‖x‖ - κ * ‖x‖ ^ 2)
  (hE₀_low : ∀ ω x, ‖x‖ ≤ 1 → -c₀ ω ≤ E₀ ω x)
  (X : E → K → ℝ) (Y : K → ℝ) (hXm : ∀ k, Measurable fun x => X x k)
  {L_X : ℝ} {n_X : ℕ} (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X)
  (horth : ∀ x, X x ⬝ᵥ Y = 0) (c_ξ : ℝ)
  {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu₂ : Differentiable ℝ (deriv u)) (hu0 : ∀ x, u x ≤ 0)
  {D₁ D₂ : ℝ} (hD₁ : ∀ x, |deriv u x| ≤ D₁) (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂)
  {f : (R → E) → ℝ} {C_f : ℝ} {m_f : ℕ}

/-- The law of the shared Gaussian vector `w`. -/
local notation "γK" => Measure.pi fun _ : K => gaussianReal 0 1

/-- The field `√v (X x ⬝ᵥ w) + √(1 - v) (Y ⬝ᵥ w + c_ξ ξ)` at the state `p = (x, ξ)`. -/
local notation "S[" v ", " w ", " p "]" =>
  Real.sqrt v * (X (Prod.fst p) ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + c_ξ * Prod.snd p)

/-- The Gibbs law of one replica for the energy `E₀ ω x + u (S[v, w, (x, ξ)])`. -/
local notation "ν[" ω ", " v ", " w "]" =>
  Measure.tilted (μ.prod (gaussianReal 0 1)) fun p : E × ℝ => E₀ ω (Prod.fst p) + u (S[v, w, p])

/-- The observable `|f|` times the absolute covariance of the fields of the replicas `a`, `b`. -/
local notation "absCov[" a ", " b ", " σ "]" => |f (fun r => Prod.fst (σ (some (some r))))| *
  |X (Prod.fst (σ a)) ⬝ᵥ X (Prod.fst (σ b)) - (Y ⬝ᵥ Y + ite (a = b) (c_ξ ^ 2) 0)|

/-- The quenched average of `absCov` over the replicas of `f` and two fresh ones. -/
local notation "avgCov[" v ", " a ", " b "]" =>
  ∫ ω, ∫ w, ∫ σ : Option (Option R) → E × ℝ, absCov[a, b, σ]
    ∂(Measure.pi fun _ : Option (Option R) => ν[ω, v, w]) ∂γK ∂P₀

include hκ hB₀ hmom hE₀m hE₀_conf hE₀_low hXm hXb hu hu0 hD₁ in
/-- **Joint integrability on `P₀.prod γK`** of the quenched replica average at `v ∈ [0, 1]`, for
Fubini between `P₀` and the law of the shared Gaussian vector. -/
theorem integrable_prod_pi_tilted_prod_gaussianReal_sqrt {ι : Type*} [Fintype ι]
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) {G : (K → ℝ) → (ι → E × ℝ) → ℝ}
    (hGm : Measurable fun p : (K → ℝ) × (ι → E × ℝ) => G p.1 p.2)
    {C_G : ℝ} {m : ℕ} (hGb : ∀ w σ, |G w σ| ≤ C_G * ∏ o, (1 + ‖σ o‖) ^ m) :
    Integrable (fun p : Ω × (K → ℝ) => ∫ σ : ι → E × ℝ, G p.2 σ
      ∂(Measure.pi fun _ : ι => ν[p.1, v, p.2])) (P₀.prod γK) := by
  obtain ⟨W, -, hWi, hW⟩ := exists_forall_abs_integral_pi_tilted_prod_gaussianReal_sqrt_le
    (ι := ι) μ hκ hB₀ hE₀m hE₀_conf hE₀_low X Y hXm hXb c_ξ hu hu0 hD₁ m
  replace hWi : Integrable W γK := by simpa only [pow_zero, one_mul] using hWi 0
  obtain ⟨hm, hb⟩ := hW hv0 hv1 hGm (abs_nonneg C_G) fun w σ =>
    (hGb w σ).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  exact (((hmom _).mul_prod hWi).const_mul |C_G|).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun p => (Real.norm_eq_abs _).trans_le ((hb p.1 p.2).trans_eq (mul_assoc _ _ _)))

include hκ hB₀ hmom hE₀m hE₀_conf hE₀_low hXm hXb hu hu0 hD₁ in
/-- **Continuity on `[0, 1]` of the disorder-averaged Gibbs expectation along the square-root
cavity path** (including the endpoints `v = 0` and `v = 1` where `√v` and `√(1 - v)` are continuous
but not differentiable). -/
theorem continuousOn_integral_integral_pi_tilted_prod_gaussianReal_sqrt
    (ψ : R → ℝ → ℝ) (hψc : ∀ r, Continuous (ψ r)) {M₀ : ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀)
    (hf : Measurable f) (hfb : ∀ a, |f a| ≤ C_f * ∏ r, (1 + ‖a r‖) ^ m_f) :
    ContinuousOn
      (fun v => ∫ ω, ∫ w, ∫ σ : R → E × ℝ, f (fun r => (σ r).1) * ∏ r, ψ r (S[v, w, σ r])
        ∂(Measure.pi fun _ : R => ν[ω, v, w]) ∂γK ∂P₀) (Icc 0 1) := by
  have hψm : ∀ r, Measurable (ψ r) := fun r => (hψc r).measurable
  have hum : Measurable u := hu.continuous.measurable
  have hP₀ : IsFiniteMeasure P₀ := (integrable_const_iff_isFiniteMeasure one_ne_zero).1
    (by simpa only [pow_zero] using hmom 0 : Integrable (fun _ => (1 : ℝ)) P₀)
  have hG (v : ℝ) (w : K → ℝ) (σ : R → E × ℝ) :
      |f (fun r => (σ r).1) * ∏ r, ψ r (S[v, w, σ r])| ≤
        |C_f| * |M₀| ^ Fintype.card R * ∏ r, (1 + ‖σ r‖) ^ m_f :=
    (abs_mul_le_mul_of_abs_le (abs_comp_le_prod_of_injective hfb norm_fst_le injective_id σ)
      (Finset.univ.abs_prod_le_pow_card fun r _ => (hM₀ r _).trans (le_abs_self _))).trans_eq
      (mul_right_comm _ _ _)
  have hGm (v : ℝ) : Measurable fun p : (K → ℝ) × (R → E × ℝ) =>
      f (fun r => (p.2 r).1) * ∏ r, ψ r (S[v, p.1, p.2 r]) := by fun_prop [dotProduct]
  obtain ⟨W, -, hWi, hW⟩ := exists_forall_abs_integral_pi_tilted_prod_gaussianReal_sqrt_le
    (ι := R) μ hκ hB₀ hE₀m hE₀_conf hE₀_low X Y hXm hXb c_ξ hu hu0 hD₁ m_f
  replace hWi : Integrable W γK := by simpa only [pow_zero, one_mul] using hWi 0
  have hI (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) := hW hv.1 hv.2 (hGm v) (by positivity) (hG v)
  -- the two averages over the disorder are one integral for the product measure
  refine ContinuousOn.congr (f := fun v => ∫ p : Ω × (K → ℝ), ∫ σ : R → E × ℝ,
    f (fun r => (σ r).1) * ∏ r, ψ r (S[v, p.2, σ r]) ∂(Measure.pi fun _ : R => ν[p.1, v, p.2])
      ∂(P₀.prod γK)) ?_ fun v hv => (integral_prod _
    (integrable_prod_pi_tilted_prod_gaussianReal_sqrt μ P₀ hκ hB₀ hmom hE₀m hE₀_conf hE₀_low X Y
      hXm hXb c_ξ hu hu0 hD₁ hv.1 hv.2 (hGm v) (hG v))).symm
  refine continuousOn_of_dominated (fun v hv => (hI v hv).1.aestronglyMeasurable)
    (fun v hv => ae_of_all _ fun p => (Real.norm_eq_abs _).trans_le ((hI v hv).2 p.1 p.2))
    ((((hmom _).mul_prod hWi).const_mul _).congr (ae_of_all _ fun p => (mul_assoc _ _ _).symm))
    (ae_of_all _ fun p => ?_)
  -- at fixed disorder, this is the continuity of a replica average under a confined energy
  have hE : Measurable (E₀ p.1) := hE₀m.of_uncurry_left
  simp only [tilted_prod_gaussianReal_zero_one]
  exact continuousOn_integral_pi_tilted_of_confining (μ := μ.prod volume) (lt_min hκ one_half_pos)
    (fun v _ => by fun_prop [dotProduct])
    (fun v _ => prod_gaussian_exponent_confining hκ (hB₀ p.1) (hE₀_conf p.1) hu0 _)
    (fun x => (by have := hu.continuous; fun_prop : Continuous _).continuousOn)
    (fun v _ => ((hGm v).comp measurable_prodMk_left).aestronglyMeasurable) (fun v _ => hG v p.2)
    fun σ => (by fun_prop : Continuous _).continuousOn

include hκ hB₀ hmom hE₀m hE₀_conf hE₀_low hXm hXb hu hu0 hD₁ in
/-- **A quenched average at `v ∈ [0, 1]` is bounded through an observable of more replicas.** If
`|G w|`, read on the replicas `e i` of a larger system, is at most `c H`, then the quenched average
of `G` is at most `c` times the quenched average of `H`. -/
private theorem abs_integral_integral_pi_tilted_prod_gaussianReal_sqrt_le_of_injective
    {ι ι' : Type*} [Fintype ι] [Fintype ι'] {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    {e : ι → ι'} (he : Injective e) {G : (K → ℝ) → (ι → E × ℝ) → ℝ} (hGm : ∀ w, Measurable (G w))
    {H : (ι' → E × ℝ) → ℝ} (hHm : Measurable H) {C : ℝ} {m : ℕ}
    (hHb : ∀ σ, |H σ| ≤ C * ∏ o, (1 + ‖σ o‖) ^ m) {c : ℝ}
    (hGH : ∀ w σ, |G w fun i => σ (e i)| ≤ c * H σ) :
    |∫ ω, ∫ w, ∫ σ, G w σ ∂(Measure.pi fun _ : ι => ν[ω, v, w]) ∂γK ∂P₀| ≤
      c * ∫ ω, ∫ w, ∫ σ, H σ ∂(Measure.pi fun _ : ι' => ν[ω, v, w]) ∂γK ∂P₀ := by
  have hP₀ : IsFiniteMeasure P₀ := (integrable_const_iff_isFiniteMeasure one_ne_zero).1
    (by simpa only [pow_zero] using hmom 0 : Integrable (fun _ => (1 : ℝ)) P₀)
  have hum : Measurable u := hu.continuous.measurable
  have hi := integrable_prod_pi_tilted_prod_gaussianReal_sqrt μ P₀ hκ hB₀ hmom hE₀m hE₀_conf
    hE₀_low X Y hXm hXb c_ξ hu hu0 hD₁ hv0 hv1 (G := fun _ => H) (hHm.comp measurable_snd)
    fun _ => hHb
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.integral_prod_left.const_mul _)
    (hi.prod_right_ae.mono fun ω hω => ?_)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hω.const_mul _) (ae_of_all _ fun w => ?_)
  have hE : Measurable (E₀ ω) := hE₀m.of_uncurry_left
  have hprob : IsProbabilityMeasure ν[ω, v, w] :=
    isProbabilityMeasure_tilted_prod_gaussianReal_of_confining μ hκ hE (hE₀_conf ω) hum hu0
      (by fun_prop [dotProduct])
  have hHi : Integrable H (Measure.pi fun _ : ι' => ν[ω, v, w]) := by
    simp only [tilted_prod_gaussianReal_zero_one]
    exact integrable_pi_tilted_of_confining (μ := μ.prod volume) (lt_min hκ one_half_pos)
      (by fun_prop [dotProduct]) (prod_gaussian_exponent_confining hκ (hB₀ ω) (hE₀_conf ω) hu0 _)
      hHm.aestronglyMeasurable hHb
  rw [← integral_pi_comp_injective ν[ω, v, w] he (G w) (hGm w).aestronglyMeasurable,
    ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hHi.const_mul _) (ae_of_all _ (hGH w))

variable [DecidableEq R]

include hXb in
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The covariance observable of a pair of replicas has polynomial growth. -/
private theorem abs_mul_abs_covariance_le
    (hfb : ∀ a, |f a| ≤ C_f * ∏ r, (1 + ‖a r‖) ^ m_f) (a b : Option (Option R))
    (σ : Option (Option R) → E × ℝ) :
    |absCov[a, b, σ]| ≤ |C_f| * ((∑ _k : K, |L_X| ^ 2) + (∑ k : K, Y k ^ 2) + c_ξ ^ 2) *
      ∏ o, (1 + ‖σ o‖) ^ (m_f + 2 * n_X) := by
  have hcov : |X (σ a).1 ⬝ᵥ X (σ b).1 - (Y ⬝ᵥ Y + if a = b then c_ξ ^ 2 else 0)| ≤
      ((∑ _k : K, |L_X| ^ 2) + (∑ k : K, Y k ^ 2) + c_ξ ^ 2) *
        ∏ o, (1 + ‖σ o‖) ^ (2 * n_X) := by
    split_ifs with h
    · exact h ▸ abs_variance_le_mul_prod hXb c_ξ σ a
    · simpa only [add_zero] using abs_covariance_le_mul_prod hXb c_ξ σ a b
  rw [← abs_mul, abs_abs]
  exact abs_mul_le_mul_prod_one_add_norm_pow (abs_comp_le_prod_of_injective hfb norm_fst_le
    ((Option.some_injective _).comp (Option.some_injective R)) σ) hcov

include hκ hB₀ hmom hE₀m hE₀_conf hE₀_low hXm hXb horth hu hu₂ hu0 hD₁ hD₂ in
/-- **Covariance bound for the derivative along the square-root path** (the model-free form of
Talagrand's Eq. (3.96)). Under the hypotheses of
`hasDerivAt_integral_integral_pi_tilted_prod_gaussianReal_sqrt`, the quenched average of
`f(x) ∏_r ψ_r(S_v(σʳ))` has a derivative at `v₀ ∈ (0, 1)` whose absolute value is at most
`(n + 1)² B ^ (n + 2)` times `∑_{a, b} ν(|f| |X(xᵃ) ⬝ᵥ X(xᵇ) - Y ⬝ᵥ Y - 1_{a = b} c²|)`, where
`n = |R|`, the replicas `a, b` run over `R` and two fresh ones, and
`B = 1 + |M₀| + |M₁| + |M₂| + |D₁| + |D₂|`. -/
theorem exists_hasDerivAt_integral_integral_pi_tilted_prod_gaussianReal_sqrt_abs_le
    (ψ : R → ℝ → ℝ) (hψd : ∀ r, Differentiable ℝ (ψ r))
    (hψ₂d : ∀ r, Differentiable ℝ (deriv (ψ r)))
    {M₀ M₁ M₂ : ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀) (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁)
    (hM₂ : ∀ r x, |deriv (deriv (ψ r)) x| ≤ M₂) (hf : Measurable f)
    (hfb : ∀ a, |f a| ≤ C_f * ∏ r, (1 + ‖a r‖) ^ m_f) {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ D : ℝ, HasDerivAt
        (fun v => ∫ ω, ∫ w, ∫ σ : R → E × ℝ, f (fun r => (σ r).1) * ∏ r, ψ r (S[v, w, σ r])
          ∂(Measure.pi fun _ : R => ν[ω, v, w]) ∂γK ∂P₀) D v₀ ∧
      |D| ≤ ((Fintype.card R : ℝ) + 1) ^ 2 *
        (1 + |M₀| + |M₁| + |M₂| + |D₁| + |D₂|) ^ (Fintype.card R + 2) *
          ∑ a, ∑ b, avgCov[v₀, a, b] := by
  obtain ⟨-, -, -, -, -, -, hd⟩ :=
    hasDerivAt_integral_integral_pi_tilted_prod_gaussianReal_sqrt μ P₀ hκ hB₀ hmom hE₀m
      hE₀_conf hE₀_low X Y hXm hXb horth c_ξ hu hu₂ hu0 hD₁ hD₂ ψ hψd hψ₂d hM₀ hM₁ hM₂ hf hfb hv₀
  refine ⟨_, hd, ?_⟩
  have hψm r : Measurable (ψ r) := (hψd r).continuous.measurable
  have hum' : Measurable (deriv u) := measurable_deriv u
  have hP := abs_mul_mul_tiltedDeriv_prod_le hM₀ hM₁ hM₂ hD₁ hD₂ le_rfl
  have hss : Injective fun r : R => some (some r) :=
    (Option.some_injective _).comp (Option.some_injective R)
  have hT a b : 0 ≤ avgCov[v₀, a, b] := by positivity
  have hos := Option.map_injective (Option.some_injective R)
  -- every group is controlled by one of the pair averages
  have key {ι : Type u} [Fintype ι] {e : ι → Option (Option R)} (he : Injective e)
      (a b : Option (Option R)) {G : (K → ℝ) → (ι → E × ℝ) → ℝ} (hGm : ∀ w, Measurable (G w)) :=
    abs_integral_integral_pi_tilted_prod_gaussianReal_sqrt_le_of_injective μ P₀ hκ hB₀ hmom hE₀m
      hE₀_conf hE₀_low X Y hXm hXb c_ξ hu hu0 hD₁ hv₀.1.le hv₀.2.le he hGm
      (H := fun σ => absCov[a, b, σ])
      (by simp only [← Real.norm_eq_abs]; fun_prop [dotProduct])
      (abs_mul_abs_covariance_le X Y hXb c_ξ hfb a b)
      (c := (1 + |M₀| + |M₁| + |M₂| + |D₁| + |D₂|) ^ (Fintype.card R + 2))
  refine (abs_half_mul_covariance_groups_le (Nat.cast_nonneg _)
    (Finset.abs_sum_le_mul_sum_of_abs_le _ fun i _ => key hss (some (some i)) (some (some i))
      (fun w => by fun_prop [dotProduct]) fun w σ => ?_)
    (Finset.abs_sum_le_mul_sum_of_abs_le _ fun i _ => Finset.abs_sum_le_mul_sum_of_abs_le _
      fun j hj => key hss (some (some i)) (some (some j))
        (fun w => by fun_prop [dotProduct]) fun w σ => ?_)
    (Finset.abs_sum_le_mul_sum_of_abs_le _ fun i _ => key hos (some (some i)) none
      (fun w => by fun_prop [dotProduct]) fun w σ => ?_)
    (key hos none none (fun w => by fun_prop [dotProduct]) fun w σ => ?_)
    (Finset.abs_sum_le_mul_sum_of_abs_le _ fun j _ => key hos none (some (some j))
      (fun w => by fun_prop [dotProduct]) fun w σ => ?_)
    (key injective_id none (some none) (fun w => by fun_prop [dotProduct])
      fun w σ => ?_)).trans (mul_le_mul_of_nonneg_left (sum_covariance_groups_le hT)
        (by positivity))
  · simpa only [reduceIte] using (hP _ _ fun r => S[v₀, w, σ (some (some r))]).1 i
  · have hne : (some (some i) : Option (Option R)) ≠ some (some j) := fun h =>
      Finset.ne_of_mem_erase hj (hss h).symm
    simpa only [hne, reduceIte, add_zero] using
      (hP _ _ fun r => S[v₀, w, σ (some (some r))]).2.1 i j hj
  · simpa only [reduceCtorEq, reduceIte, add_zero, Option.map_some, Option.map_none] using
      (hP _ _ fun r => S[v₀, w, σ (some (some r))]).2.2.1 i _
  · simpa only [reduceIte, Option.map_some, Option.map_none] using
      (hP _ _ fun r => S[v₀, w, σ (some (some r))]).2.2.2.1 _
  · simpa only [reduceCtorEq, reduceIte, add_zero, Option.map_some, Option.map_none] using
      (hP _ _ fun r => S[v₀, w, σ (some (some r))]).2.2.1 j _
  · simpa only [reduceCtorEq, reduceIte, add_zero, id_eq] using
      (hP _ _ fun r => S[v₀, w, σ (some (some r))]).2.2.2.2 _ _

end SqrtPath

end MeasureTheory

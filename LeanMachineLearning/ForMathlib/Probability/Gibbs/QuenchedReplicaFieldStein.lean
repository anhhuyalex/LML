/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.UniformlyBounded
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiOptionMul
import LeanMachineLearning.ForMathlib.Probability.Gibbs.QuenchedReplicaAverage
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaDiffStein
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianCoord
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedPi

/-!
# Gaussian integration by parts for a product of functions of a field

The energy of one replica `x` is `u (S ω x)`, for a random field `S`. The observable is an
integrable function of the replicas times a product `∏ r, ψ r (S ω (σ r))`. The Gaussian coordinates
belong to the disorder `ω` or to the replicas, and the field moves with an integrable slope along
each of them. The state space, the disorder and the field are arbitrary. For example, the field can
be a linear form of a Gaussian vector whose coefficients depend on the state.

The function `u` is bounded from above by `B`. The hypothesis `exp B ≤ K ω ∫ exp (u (S ω x)) dμ`
bounds the density of a replica by `K ω`, and the powers of `K` have to be integrable for the
disorder. If `u` is bounded, then `K` is a constant.

The derivative of a factor is written `ψ' r - ψ r u'`, so that `ψ' r exp u` is the derivative of
`ψ r exp u`: the derivatives of the factors and of the Boltzmann weights then combine to `ψ' r`.

## Main statements

* `ProbabilityTheory.integral_integral_pi_tilted_sum_add_sum_mul_prod_comp_field`: integration by
  parts in finitely many coordinates of the disorder and of one replica, with a function of the log
  partition function as a further factor;
* `ProbabilityTheory.hasDerivAt_integral_integral_pi_tilted_mul_prod_comp_field`: the derivative of
  the quenched average when the field moves with a parameter.
-/

public section

open MeasureTheory
open scoped Topology

namespace ProbabilityTheory

/-- Let `ψ r` have the derivative `ψ' r - ψ r * v`. Along paths `s r` with derivatives `a r`, the
product `∏ r, ψ r (s r)` has the derivative
`∑ j, a j ψ' j ∏ r ≠ j, ψ r - (∏ r, ψ r) ∑ j, a j v`. -/
private theorem hasDerivAt_prod_comp_of_sub_mul {R : Type*} [Fintype R] [DecidableEq R]
    {ψ ψ' : R → ℝ → ℝ} {v : ℝ → ℝ} {s : R → ℝ → ℝ} {a : R → ℝ} {t : ℝ}
    (hψ : ∀ r, HasDerivAt (ψ r) (ψ' r (s r t) - ψ r (s r t) * v (s r t)) (s r t))
    (hs : ∀ r, HasDerivAt (s r) (a r) t) :
    HasDerivAt (fun q => ∏ r, ψ r (s r q))
      (∑ j, a j * (ψ' j (s j t) * ∏ r ∈ Finset.univ.erase j, ψ r (s r t)) -
        (∏ r, ψ r (s r t)) * ∑ j, v (s j t) * a j) t := by
  refine (HasDerivAt.fun_finsetProd fun r _ => (hψ r).comp t (hs r)).congr_deriv ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.mul_prod_erase _ _ hj]
  simp only [Function.comp_apply, smul_eq_mul]
  ring

/-- A real function that is differentiable everywhere is measurable. -/
private theorem measurable_of_forall_hasDerivAt {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) :
    Measurable f :=
  (show Differentiable ℝ f from fun x => (h x).differentiableAt).continuous.measurable

/-- A finite product of bounded factors is bounded. -/
private theorem abs_prod_comp_le {R X : Type*} {ψ : R → ℝ → ℝ} {M₀ : R → ℝ}
    (hM₀ : ∀ r x, |ψ r x| ≤ M₀ r) (y : R → X → ℝ) (s : Finset R) (x : X) :
    |∏ r ∈ s, ψ r (y r x)| ≤ ∏ r ∈ s, M₀ r := by
  exact s.abs_prod_le_prod fun r _ => hM₀ r _

/-- A function of the disorder, a function of the replicas and a bounded function have an integrable
product, if the first two are integrable. -/
private theorem integrable_mul_mul_of_exists_abs_le {Ω Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] {P : Measure Ω} {ν : Measure Y} {w : Ω → ℝ} {V : Y → ℝ}
    {G : Ω × Y → ℝ} (hw : Integrable w P) (hV : Integrable V ν) (hG : Measurable G)
    (hb : ∃ C, ∀ p, |G p| ≤ C) : Integrable (fun p => w p.1 * (V p.2 * G p)) (P.prod ν) :=
  ((hw.mul_prod hV).mul_bdd hG.aestronglyMeasurable (ae_of_all _ hb.choose_spec)).congr
    (ae_of_all _ fun _ => mul_assoc _ _ _)

/-- Products of continuous functions of a jointly measurable field are jointly measurable. -/
private theorem measurable_prod_comp_field {Ω X R R' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {S : Ω → X → ℝ} (hS : Measurable fun p : Ω × X => S p.1 p.2)
    {ψ : R → ℝ → ℝ} (hψ : ∀ r, Measurable (ψ r)) (s : Finset R) (e : R → R') :
    Measurable fun p : Ω × (R' → X) => ∏ r ∈ s, ψ r (S p.1 (p.2 (e r))) :=
  Finset.measurable_prod _ fun r _ => (hψ r).comp
    (hS.comp (measurable_fst.prodMk ((measurable_pi_apply _).comp measurable_snd)))

/-- **Gaussian integration by parts in a coordinate of the disorder, for a product of functions of
a field.** Let `c` be a standard Gaussian coordinate of the disorder law `P`, let the field `S ω x`
have the integrable derivative `a x` along the lines of `c`, and let the energy be `u (S ω x)`. Let
`ψ r` have the derivative `ψ' r - ψ r u'` with `ψ r`, `ψ' r` bounded. If the function `F` of the
replicas and the products `F a(σ_j)` are integrable, then
`𝔼 [⟨c F ∏ r, ψ r (S σ_r)⟩ g(log Z)] =
𝔼 [⟨F ∑ j, a(σ_j) ψ' j (S σ_j) ∏ r ≠ j, ψ r (S σ_r)⟩ g(log Z)] +
𝔼 [⟨F (∏ r, ψ r (S σ_r)) u'(S σ_none) a(σ_none)⟩ (g' - |R| g)(log Z)]`. -/
private theorem integral_integral_pi_tilted_coord_mul_prod_comp_field
    {Ω X R : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [Fintype R] [DecidableEq R]
    {P : Measure Ω} [SFinite P] {μ : Measure X} [IsFiniteMeasure μ] [NeZero μ]
    {c : Ω → ℝ} {upd : Ω → ℝ → Ω} (hP : IsStdGaussianCoord P c upd)
    (hupd : ∀ ω, upd ω (c ω) = ω)
    {S : Ω → X → ℝ} (hS : Measurable fun p : Ω × X => S p.1 p.2) {a : X → ℝ} (ha : Measurable a)
    (hai : Integrable a μ) (hSd : ∀ ω x τ, HasDerivAt (fun q => S (upd ω q) x) (a x) τ)
    {u : ℝ → ℝ} (hu : Differentiable ℝ u) {B D : ℝ} (hB : ∀ x, u x ≤ B)
    (hD : ∀ x, |deriv u x| ≤ D) {K : Ω → ℝ} (hKm : Measurable K)
    (hK : ∀ ω, Real.exp B ≤ K ω * ∫ x, Real.exp (u (S ω x)) ∂μ)
    (hKi : Integrable (fun ω => K ω ^ (Fintype.card R + 1)) P)
    (hKc : Integrable (fun ω => K ω ^ (Fintype.card R + 1) * c ω) P) {ψ ψ' : R → ℝ → ℝ}
    (hψ : ∀ r x, HasDerivAt (ψ r) (ψ' r x - ψ r x * deriv u x) x) (hψ'm : ∀ r, Measurable (ψ' r))
    {M₀ M₁ : R → ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀ r) (hM₁ : ∀ r x, |ψ' r x| ≤ M₁ r)
    {g : ℝ → ℝ} (hg : Differentiable ℝ g) {C C' : ℝ}
    (hgC : ∀ ω, |g (Real.log (∫ x, Real.exp (u (S ω x)) ∂μ))| ≤ C)
    (hgC' : ∀ ω, |deriv g (Real.log (∫ x, Real.exp (u (S ω x)) ∂μ))| ≤ C')
    {F : (R → X) → ℝ} (hF : Integrable F (Measure.pi fun _ => μ))
    (hFa : ∀ j, Integrable (fun σ => F σ * a (σ j)) (Measure.pi fun _ => μ)) :
    ∫ ω, (∫ σ, c ω * (F σ * ∏ r, ψ r (S ω (σ r)))
        ∂(Measure.pi fun _ : R => μ.tilted fun x => u (S ω x))) *
        g (Real.log (∫ x, Real.exp (u (S ω x)) ∂μ)) ∂P =
      ∫ ω, (∫ σ, F σ * ∑ j, a (σ j) *
          (ψ' j (S ω (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S ω (σ r)))
        ∂(Measure.pi fun _ : R => μ.tilted fun x => u (S ω x))) *
        g (Real.log (∫ x, Real.exp (u (S ω x)) ∂μ)) ∂P +
      ∫ ω, (∫ σ : Option R → X, F (fun r => σ (some r)) * (∏ r, ψ r (S ω (σ (some r)))) *
          (deriv u (S ω (σ none)) * a (σ none))
        ∂(Measure.pi fun _ : Option R => μ.tilted fun x => u (S ω x))) *
        (deriv g (Real.log (∫ x, Real.exp (u (S ω x)) ∂μ)) -
          Fintype.card R * g (Real.log (∫ x, Real.exp (u (S ω x)) ∂μ))) ∂P := by
  have hψm r := measurable_of_forall_hasDerivAt (hψ r)
  have hSr (r : R) : Measurable fun p : Ω × (R → X) => S p.1 (p.2 r) :=
    hS.comp (measurable_fst.prodMk ((measurable_pi_apply r).comp measurable_snd))
  have hprm (s : Finset R) : Measurable fun p : Ω × (R → X) => ∏ r ∈ s, ψ r (S p.1 (p.2 r)) :=
    Finset.measurable_prod _ fun r _ => (hψm r).comp (hSr r)
  have hprb := abs_prod_comp_le hM₀ fun r (p : Ω × (R → X)) => S p.1 (p.2 r)
  have hj j := integrable_mul_mul_of_exists_abs_le hKi (hFa j)
    ((((hψ'm j).comp (hSr j)).mul (hprm (Finset.univ.erase j))).sub
      ((hprm Finset.univ).mul ((measurable_deriv u).comp (hSr j))))
    (exists_abs_le_sub (exists_abs_le_mul ⟨M₁ j, fun p => hM₁ j _⟩ ⟨_, hprb _⟩)
      (exists_abs_le_mul ⟨_, hprb _⟩ ⟨D, fun p => hD _⟩))
  have h := hP.integral_integral_pi_tilted_mul_comp_log (μ := μ) (A := B)
    (b := fun x => D * |a x|)
    hupd (E := fun ω x => u (S ω x)) (E' := fun ω x => deriv u (S ω x) * a x)
    (hu.continuous.measurable.comp hS)
    (((measurable_deriv u).comp hS).mul (ha.comp measurable_snd)) (fun _ _ => hB _) hKm hK
    (hai.abs.const_mul D) (fun _ _ => abs_mul_le_mul_of_abs_le (hD _) le_rfl)
    (fun ω x τ => (hu _).hasDerivAt.comp τ (hSd ω x τ))
    (Ψ := fun ω σ => F σ * ∏ r, ψ r (S ω (σ r)))
    (Ψ' := fun ω σ => F σ * (∑ j, a (σ j) *
      (ψ' j (S ω (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S ω (σ r))) -
        (∏ r, ψ r (S ω (σ r))) * ∑ j, deriv u (S ω (σ j)) * a (σ j)))
    ((integrable_mul_mul_of_exists_abs_le hKc hF (hprm Finset.univ) ⟨_, hprb _⟩).congr
      (ae_of_all _ fun p => mul_assoc _ _ _))
    (integrable_mul_mul_of_exists_abs_le hKi hF (hprm Finset.univ) ⟨_, hprb _⟩)
    ((integrable_finsetSum _ fun j _ => hj j).congr (ae_of_all _ fun p => by
      simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring))
    (fun j => (integrable_mul_mul_of_exists_abs_le hKi (hFa j).abs
      ((continuous_abs.measurable.comp (hprm Finset.univ)).mul_const D) (exists_abs_le_mul
        ⟨_, fun p => (abs_abs _).trans_le (hprb Finset.univ p)⟩ ⟨_, fun _ ↦ le_rfl⟩)).congr
      (ae_of_all _ fun p => by simp only [Function.comp_apply, abs_mul]; ring))
    (fun ω σ => ((hasDerivAt_prod_comp_of_sub_mul (fun r => hψ r _)
      fun r => hSd ω (σ r) (c ω)).congr_deriv (by simp only [hupd])).const_mul _) hg hgC hgC'
  refine h.trans (congrArg (· + _) (integral_congr_ae (ae_of_all _ fun ω => ?_)))
  refine congrArg (· * _) (integral_congr_ae (ae_of_all _ fun σ => ?_))
  ring

/-- **Gaussian integration by parts in a coordinate of one replica, for a product of functions of a
field.** Let `c` be a standard Gaussian coordinate of the base law `μ`, let the field `S` have the
derivative `a` along the lines of `c`, and let the energy be `u ∘ S`. Let `ψ r` have the derivative
`ψ' r - ψ r u'` with `ψ r`, `ψ' r` bounded. If `F a(σ_i)` and `F c(σ_i)` are integrable and
`F` does not move along the lines of the replica `i`, then
`⟨c(σ_i) F ∏ r, ψ r (S σ_r)⟩ = ⟨F a(σ_i) ψ' i (S σ_i) ∏ r ≠ i, ψ r (S σ_r)⟩`. -/
private theorem integral_pi_tilted_coord_mul_prod_comp_field
    {X R : Type*} [MeasurableSpace X] [Fintype R] [DecidableEq R]
    {μ : Measure X} [SigmaFinite μ] {c : X → ℝ} {upd : X → ℝ → X} (hμ : IsStdGaussianCoord μ c upd)
    (hupd : ∀ x, upd x (c x) = x) {S a : X → ℝ} (hS : Measurable S)
    (hSd : ∀ x, HasDerivAt (fun q => S (upd x q)) (a x) (c x))
    {u : ℝ → ℝ} (hu : Differentiable ℝ u) {B : ℝ} (hB : ∀ x, u x ≤ B) {ψ ψ' : R → ℝ → ℝ}
    (hψ : ∀ r x, HasDerivAt (ψ r) (ψ' r x - ψ r x * deriv u x) x) (hψ'm : ∀ r, Measurable (ψ' r))
    {M₀ M₁ : R → ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀ r) (hM₁ : ∀ r x, |ψ' r x| ≤ M₁ r) (i : R)
    {F : (R → X) → ℝ} (hFa : Integrable (fun σ => F σ * a (σ i)) (Measure.pi fun _ => μ))
    (hcF : Integrable (fun σ => F σ * c (σ i)) (Measure.pi fun _ => μ))
    (hFupd : ∀ σ τ, F (Function.update σ i (upd (σ i) τ)) = F σ) :
    ∫ σ, c (σ i) * (F σ * ∏ r, ψ r (S (σ r)))
        ∂(Measure.pi fun _ : R => μ.tilted fun x => u (S x)) =
      ∫ σ, F σ * (a (σ i) * (ψ' i (S (σ i)) * ∏ r ∈ Finset.univ.erase i, ψ r (S (σ r))))
        ∂(Measure.pi fun _ : R => μ.tilted fun x => u (S x)) := by
  have hψm r := measurable_of_forall_hasDerivAt (hψ r)
  have hSr (r : R) : Measurable fun σ : R → X => S (σ r) := hS.comp (measurable_pi_apply r)
  have hprm (s : Finset R) : Measurable fun σ : R → X => ∏ r ∈ s, ψ r (S (σ r)) :=
    Finset.measurable_prod _ fun r _ => (hψm r).comp (hSr r)
  have hprb := abs_prod_comp_le hM₀ fun r (σ : R → X) => S (σ r)
  have h := hμ.integral_pi_tilted_mul_eq_of_integrable (J := R) (B := B) hupd
    (E := fun x => u (S x)) (E' := fun x => deriv u (S x) * a x)
    (hu.continuous.measurable.comp hS) (fun x => hB _)
    (fun x => ((hu _).hasDerivAt.comp _ (hSd x)).congr_deriv (by rw [hupd])) i
    (Φ := fun σ => F σ * ∏ r, ψ r (S (σ r)))
    (Φ' := fun σ => F σ * (a (σ i) * (ψ' i (S (σ i)) * ∏ r ∈ Finset.univ.erase i, ψ r (S (σ r))) -
      (∏ r, ψ r (S (σ r))) * (deriv u (S (σ i)) * a (σ i))))
    ((hcF.mul_bdd (hprm Finset.univ).aestronglyMeasurable (ae_of_all _ (hprb _))).congr
      (ae_of_all _ fun σ => by ring))
    ((hFa.mul_bdd (((hψ'm i).comp (hSr i)).mul (hprm _)).aestronglyMeasurable
      (ae_of_all _ fun σ => abs_mul_le_mul_of_abs_le (hM₁ i _) (hprb _ σ))).congr
      (ae_of_all _ fun σ => by simp only [Pi.mul_apply, Function.comp_apply]; ring))
    (fun σ => by
      have hd := hasDerivAt_prod_comp_of_sub_mul (t := c (σ i)) (fun r => hψ r _)
        (s := fun r t => S (Function.update σ i (upd (σ i) t) r))
        (a := fun r => if r = i then a (σ i) else 0) fun r => by
          rcases eq_or_ne r i with rfl | hr
          · simpa only [Function.update_self, ite_true] using hSd (σ r)
          · simpa only [Function.update_of_ne hr, hr, ite_false] using hasDerivAt_const _ _
      simp only [hupd, Function.update_eq_self, ite_mul, zero_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hd
      simp only [hFupd]
      exact hd.const_mul _)
  exact h.trans (integral_congr_ae (ae_of_all _ fun σ => by ring))

/-- **Gaussian integration by parts in finitely many coordinates of the disorder, for a product of
functions of a field.** Let `c k` be standard Gaussian coordinates of the disorder law `P`, let the
field `S ω x` have the integrable derivative `a k x` along the lines of `c k`, and let the energy be
`u (S ω x)`. Let `ψ r` have the derivative `ψ' r - ψ r u'` with `ψ r`, `ψ' r` bounded. If `F k` and
`F k a k(σ_j)` are integrable, then, with `Q j = ψ' j (S σ_j) ∏ r ≠ j, ψ r (S σ_r)`,
`𝔼 [⟨(∑ k, F k c k) ∏ r, ψ r (S σ_r)⟩ g(log Z)] = ∑ j, 𝔼 [⟨(∑ k, F k a k(σ_j)) Q j⟩ g(log Z)]
+ 𝔼 [⟨(∑ k, F k a k(σ_none)) (∏ r, ψ r (S σ_r)) u'(S σ_none)⟩ (g' - |R| g)(log Z)]`,
where the replica `none` is fresh. -/
private theorem integral_integral_pi_tilted_sum_mul_prod_comp_field
    {Ω X R κ : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [Fintype R] [DecidableEq R]
    [Fintype κ] {P : Measure Ω} [SFinite P] {μ : Measure X} [IsFiniteMeasure μ] [NeZero μ]
    {c : κ → Ω → ℝ} {upd : κ → Ω → ℝ → Ω} (hP : ∀ k, IsStdGaussianCoord P (c k) (upd k))
    (hupd : ∀ k ω, upd k ω (c k ω) = ω)
    {S : Ω → X → ℝ} (hS : Measurable fun p : Ω × X => S p.1 p.2) {a : κ → X → ℝ}
    (ha : ∀ k, Measurable (a k)) (hai : ∀ k, Integrable (a k) μ)
    (hSd : ∀ k ω x τ, HasDerivAt (fun q => S (upd k ω q) x) (a k x) τ)
    {u : ℝ → ℝ} (hu : Differentiable ℝ u) {B D : ℝ} (hB : ∀ x, u x ≤ B)
    (hD : ∀ x, |deriv u x| ≤ D) {K : Ω → ℝ} (hKm : Measurable K)
    (hK : ∀ ω, Real.exp B ≤ K ω * ∫ x, Real.exp (u (S ω x)) ∂μ)
    (hKi : Integrable (fun ω => K ω ^ (Fintype.card R + 1)) P)
    (hKc : ∀ k, Integrable (fun ω => K ω ^ (Fintype.card R + 1) * c k ω) P) {ψ ψ' : R → ℝ → ℝ}
    (hψ : ∀ r x, HasDerivAt (ψ r) (ψ' r x - ψ r x * deriv u x) x) (hψ'm : ∀ r, Measurable (ψ' r))
    {M₀ M₁ : R → ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀ r) (hM₁ : ∀ r x, |ψ' r x| ≤ M₁ r)
    {g : ℝ → ℝ} (hg : Differentiable ℝ g) {C C' : ℝ}
    (hgC : ∀ ω, |g (Real.log (∫ x, Real.exp (u (S ω x)) ∂μ))| ≤ C)
    (hgC' : ∀ ω, |deriv g (Real.log (∫ x, Real.exp (u (S ω x)) ∂μ))| ≤ C')
    {F : κ → (R → X) → ℝ} (hF : ∀ k, Integrable (F k) (Measure.pi fun _ => μ))
    (hFa : ∀ k j, Integrable (fun σ => F k σ * a k (σ j)) (Measure.pi fun _ => μ)) :
    ∫ ω, (∫ σ, (∑ k, F k σ * c k ω) * ∏ r, ψ r (S ω (σ r))
        ∂(Measure.pi fun _ : R => μ.tilted fun x => u (S ω x))) *
        g (Real.log (∫ x, Real.exp (u (S ω x)) ∂μ)) ∂P =
      ∑ j, ∫ ω, (∫ σ, (∑ k, F k σ * a k (σ j)) *
          (ψ' j (S ω (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S ω (σ r)))
        ∂(Measure.pi fun _ : R => μ.tilted fun x => u (S ω x))) *
        g (Real.log (∫ x, Real.exp (u (S ω x)) ∂μ)) ∂P +
      ∫ ω, (∫ σ : Option R → X, (∑ k, F k (fun r => σ (some r)) * a k (σ none)) *
          (∏ r, ψ r (S ω (σ (some r)))) * deriv u (S ω (σ none))
        ∂(Measure.pi fun _ : Option R => μ.tilted fun x => u (S ω x))) *
        (deriv g (Real.log (∫ x, Real.exp (u (S ω x)) ∂μ)) -
          Fintype.card R * g (Real.log (∫ x, Real.exp (u (S ω x)) ∂μ))) ∂P := by
  have hψm r := measurable_of_forall_hasDerivAt (hψ r)
  have hE := hu.continuous.measurable.comp hS
  have hLm := (hE.exp.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.log
  have hgm := hg.continuous.measurable.comp hLm
  have hg'm := ((measurable_deriv g).comp hLm).sub (hgm.const_mul (Fintype.card R : ℝ))
  obtain ⟨CR, hCR⟩ : ∃ C, ∀ ω, |deriv g (Real.log (∫ x, Real.exp (u (S ω x)) ∂μ)) -
      Fintype.card R * g (Real.log (∫ x, Real.exp (u (S ω x)) ∂μ))| ≤ C :=
    exists_abs_le_sub ⟨C', hgC'⟩ (exists_abs_le_mul ⟨_, fun _ ↦ le_rfl⟩ ⟨C, hgC⟩)
  have hSr {R' : Type _} (r : R') : Measurable fun p : Ω × (R' → X) => S p.1 (p.2 r) :=
    hS.comp (measurable_fst.prodMk ((measurable_pi_apply r).comp measurable_snd))
  have hT k j := integrable_mul_mul_of_exists_abs_le hKi (hFa k j)
    (((hψ'm j).comp (hSr j)).mul (measurable_prod_comp_field hS hψm (Finset.univ.erase j) id))
    (exists_abs_le_mul ⟨M₁ j, fun p => hM₁ j _⟩ ⟨_, abs_prod_comp_le hM₀ _ _⟩)
  have h1 := integral_integral_pi_tilted_finset_sum_mul (P := P) (μ := μ) (ι := R)
    (Finset.univ : Finset κ) hE (fun _ _ => hB _) hKm hK (Nat.le_succ _)
    (X := fun k p => c k p.1 * (F k p.2 * ∏ r, ψ r (S p.1 (p.2 r))))
    (fun k _ => (integrable_mul_mul_of_exists_abs_le (hKc k) (hF k)
      (measurable_prod_comp_field hS hψm _ id) ⟨_, abs_prod_comp_le hM₀ _ _⟩).congr
        (ae_of_all _ fun p => mul_assoc _ _ _)) hgm hgC
  have h2 j := integral_integral_pi_tilted_finset_sum_mul (P := P) (μ := μ) (ι := R)
    (Finset.univ : Finset κ) hE (fun _ _ => hB _) hKm hK (Nat.le_succ _) (fun k _ => hT k j) hgm hgC
  have h3 k := integral_integral_pi_tilted_finset_sum_mul (P := P) (μ := μ) (ι := R)
    (Finset.univ : Finset R) hE (fun _ _ => hB _) hKm hK (Nat.le_succ _) (fun j _ => hT k j) hgm hgC
  have h4 := integral_integral_pi_tilted_finset_sum_mul (P := P) (μ := μ) (ι := Option R)
    (Finset.univ : Finset κ) hE (fun _ _ => hB _) hKm hK Fintype.card_option.le
    (X := fun k p => F k (fun r => p.2 (some r)) * a k (p.2 none) *
      ((∏ r, ψ r (S p.1 (p.2 (some r)))) * deriv u (S p.1 (p.2 none))))
    (fun k _ => integrable_mul_mul_of_exists_abs_le hKi
      (Integrable.pi_option_mul (μ := fun _ => μ) (hF k) (hai k))
      ((measurable_prod_comp_field hS hψm _ some).mul ((measurable_deriv u).comp (hSr none)))
      (exists_abs_le_mul
        ⟨_, abs_prod_comp_le hM₀ (fun r (p : Ω × (Option R → X)) => S p.1 (p.2 (some r))) _⟩
        ⟨D, fun p => hD _⟩)) hg'm hCR
  have h5 k := integral_integral_pi_tilted_coord_mul_prod_comp_field (hP k) (hupd k) hS (ha k)
    (hai k) (hSd k) hu hB hD hKm hK hKi (hKc k) hψ hψ'm hM₀ hM₁ hg hgC hgC' (hF k) (hFa k)
  have hN k ω : ∫ σ : Option R → X, F k (fun r => σ (some r)) * (∏ r, ψ r (S ω (σ (some r)))) *
        (deriv u (S ω (σ none)) * a k (σ none))
        ∂(Measure.pi fun _ : Option R => μ.tilted fun x => u (S ω x)) =
      ∫ σ : Option R → X, F k (fun r => σ (some r)) * a k (σ none) *
        ((∏ r, ψ r (S ω (σ (some r)))) * deriv u (S ω (σ none)))
        ∂(Measure.pi fun _ : Option R => μ.tilted fun x => u (S ω x)) :=
    integral_congr_ae (ae_of_all _ fun σ => by ring)
  simp only [Finset.mul_sum, ← mul_assoc (F _ _) (a _ _), hN] at h5
  simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, id_eq] at h1 h2 h3 h4
  have h6 := Finset.sum_congr (s₁ := Finset.univ) rfl fun k _ =>
    (h5 k).trans (congrArg (· + _) (h3 k))
  rw [Finset.sum_add_distrib, Finset.sum_comm, ← h4, ← Finset.sum_congr rfl fun j _ => h2 j] at h6
  rw [h6] at h1
  simp only [Finset.sum_mul, mul_assoc, mul_left_comm (c _ _)] at h1 ⊢
  exact h1

/-- **Gaussian integration by parts in several coordinates of one replica.** The version of
`integral_integral_pi_tilted_sum_mul_prod_comp_field` for standard Gaussian coordinates `c k` of the
base law of the replicas, at a fixed disorder. The normalizer does not depend on them, and only the
replica `i` moves. Hence there is no fresh replica. -/
private theorem integral_pi_tilted_sum_mul_prod_comp_field
    {X R κ : Type*} [MeasurableSpace X] [Fintype R] [DecidableEq R] [Fintype κ]
    {μ : Measure X} [IsFiniteMeasure μ] {c : κ → X → ℝ} {upd : κ → X → ℝ → X}
    (hμ : ∀ k, IsStdGaussianCoord μ (c k) (upd k)) (hupd : ∀ k x, upd k x (c k x) = x)
    {S : X → ℝ} (hS : Measurable S) {a : κ → X → ℝ}
    (hSd : ∀ k x, HasDerivAt (fun q => S (upd k x q)) (a k x) (c k x))
    {u : ℝ → ℝ} (hu : Differentiable ℝ u) {B : ℝ} (hB : ∀ x, u x ≤ B) {ψ ψ' : R → ℝ → ℝ}
    (hψ : ∀ r x, HasDerivAt (ψ r) (ψ' r x - ψ r x * deriv u x) x) (hψ'm : ∀ r, Measurable (ψ' r))
    {M₀ M₁ : R → ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀ r) (hM₁ : ∀ r x, |ψ' r x| ≤ M₁ r) (i : R)
    {F : κ → (R → X) → ℝ}
    (hFa : ∀ k, Integrable (fun σ => F k σ * a k (σ i)) (Measure.pi fun _ => μ))
    (hcF : ∀ k, Integrable (fun σ => F k σ * c k (σ i)) (Measure.pi fun _ => μ))
    (hFupd : ∀ k σ τ, F k (Function.update σ i (upd k (σ i) τ)) = F k σ) :
    ∫ σ, (∑ k, F k σ * c k (σ i)) * ∏ r, ψ r (S (σ r))
        ∂(Measure.pi fun _ : R => μ.tilted fun x => u (S x)) =
      ∫ σ, (∑ k, F k σ * a k (σ i)) * (ψ' i (S (σ i)) * ∏ r ∈ Finset.univ.erase i, ψ r (S (σ r)))
        ∂(Measure.pi fun _ : R => μ.tilted fun x => u (S x)) := by
  have hψm r := measurable_of_forall_hasDerivAt (hψ r)
  have hSr (r : R) : Measurable fun σ : R → X => S (σ r) := hS.comp (measurable_pi_apply r)
  have hprm (s : Finset R) : Measurable fun σ : R → X => ∏ r ∈ s, ψ r (S (σ r)) :=
    Finset.measurable_prod _ fun r _ => (hψm r).comp (hSr r)
  have htilt {Y : (R → X) → ℝ} (hY : Integrable Y (Measure.pi fun _ => μ)) :
      Integrable Y (Measure.pi fun _ : R => μ.tilted fun x => u (S x)) := by
    rw [pi_tilted_eq_tilted_pi]
    exact integrable_tilted_of_ae_le (C := ∑ _r : R, B) (Finset.measurable_sum _ fun r _ =>
      hu.continuous.measurable.comp (hSr r)).aemeasurable
      (ae_of_all _ fun σ => Finset.sum_le_sum fun r _ => hB _) hY
  have h1 k := htilt ((hcF k).mul_bdd (hprm Finset.univ).aestronglyMeasurable
    (ae_of_all _ (abs_prod_comp_le hM₀ _ _)))
  have h2 k := htilt ((hFa k).mul_bdd
    (((hψ'm i).comp (hSr i)).mul (hprm (Finset.univ.erase i))).aestronglyMeasurable
    (ae_of_all _ fun σ => abs_mul_le_mul_of_abs_le (hM₁ i _)
      (abs_prod_comp_le hM₀ (fun r (σ : R → X) => S (σ r)) _ σ)))
  simp only [Pi.mul_apply, Function.comp_apply] at h2
  have h3 k := integral_pi_tilted_coord_mul_prod_comp_field (hμ k) (hupd k) hS (hSd k)
    hu hB hψ hψ'm hM₀ hM₁ i (hFa k) (hcF k) (hFupd k)
  calc _ = ∑ k, ∫ σ, F k σ * c k (σ i) * ∏ r, ψ r (S (σ r))
        ∂(Measure.pi fun _ : R => μ.tilted fun x => u (S x)) := by
        rw [← integral_finsetSum _ fun k _ => h1 k]
        simp only [Finset.sum_mul]
    _ = _ := Finset.sum_congr rfl fun k _ => by
        simpa only [mul_left_comm (c k _), mul_assoc] using h3 k
    _ = _ := by
        simp only [← mul_assoc (F _ _) (a _ _)]
        rw [← integral_finsetSum _ fun k _ => h2 k]
        simp only [Finset.sum_mul]

/-- **Gaussian integration by parts for a product of functions of a field, in coordinates of the
disorder and of one replica.** The field `S ω x` has the integrable derivative `a k x` along the
lines of the standard Gaussian coordinates `c k` of the disorder law `P`, and the derivative
`a' k x` along the lines of the standard Gaussian coordinates `c' k` of the base law `μ`. The energy
is `u (S ω x)`, and `ψ r` has the derivative `ψ' r - ψ r u'` with `ψ r`, `ψ' r` bounded. Let `F k`,
`F k a k(σ_j)`, `F' k a' k(σ_i)` and `F' k c' k(σ_i)` be integrable, and let `F' k` be constant
along the lines of `c' k` in the replica `i`. The function `u` is at most `B`, and the disorder has
the weight `K ω ^ (|R| + 1)` with `exp B ≤ K ω Z ω`. With
`Q j = ψ' j (S σ_j) ∏ r ≠ j, ψ r (S σ_r)`,
`𝔼 [⟨(∑ k, F k c k + ∑ k, F' k c' k(σ_i)) ∏ r, ψ r (S σ_r)⟩ g(log Z)]
= ∑ j, 𝔼 [⟨(∑ k, F k a k(σ_j) + 𝟙(i = j) ∑ k, F' k a' k(σ_j)) Q j⟩ g(log Z)]
+ 𝔼 [⟨(∑ k, F k a k(σ_none)) (∏ r, ψ r (S σ_r)) u'(S σ_none)⟩ (g' - |R| g)(log Z)]`,
where the replica `none` is fresh. -/
theorem integral_integral_pi_tilted_sum_add_sum_mul_prod_comp_field
    {Ω X R κ κ' : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [Fintype R] [DecidableEq R]
    [Fintype κ] [Fintype κ'] {P : Measure Ω} [SFinite P] {μ : Measure X}
    [IsFiniteMeasure μ] [NeZero μ] {c : κ → Ω → ℝ} {upd : κ → Ω → ℝ → Ω}
    (hP : ∀ k, IsStdGaussianCoord P (c k) (upd k))
    (hupd : ∀ k ω, upd k ω (c k ω) = ω) {c' : κ' → X → ℝ} {upd' : κ' → X → ℝ → X}
    (hμ : ∀ k, IsStdGaussianCoord μ (c' k) (upd' k)) (hupd' : ∀ k x, upd' k x (c' k x) = x)
    {S : Ω → X → ℝ} (hS : Measurable fun p : Ω × X => S p.1 p.2)
    {a : κ → X → ℝ} (ha : ∀ k, Measurable (a k)) (hai : ∀ k, Integrable (a k) μ)
    (hSd : ∀ k ω x τ, HasDerivAt (fun q => S (upd k ω q) x) (a k x) τ)
    {a' : κ' → X → ℝ}
    (hSd' : ∀ k ω x, HasDerivAt (fun q => S ω (upd' k x q)) (a' k x) (c' k x))
    {u : ℝ → ℝ} (hu : Differentiable ℝ u) {B D : ℝ} (hB : ∀ x, u x ≤ B)
    (hD : ∀ x, |deriv u x| ≤ D) {K : Ω → ℝ} (hKm : Measurable K)
    (hK : ∀ ω, Real.exp B ≤ K ω * ∫ x, Real.exp (u (S ω x)) ∂μ)
    (hKi : Integrable (fun ω => K ω ^ (Fintype.card R + 1)) P)
    (hKc : ∀ k, Integrable (fun ω => K ω ^ (Fintype.card R + 1) * c k ω) P) {ψ ψ' : R → ℝ → ℝ}
    (hψ : ∀ r x, HasDerivAt (ψ r) (ψ' r x - ψ r x * deriv u x) x) (hψ'm : ∀ r, Measurable (ψ' r))
    {M₀ M₁ : R → ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀ r) (hM₁ : ∀ r x, |ψ' r x| ≤ M₁ r)
    {g : ℝ → ℝ} (hg : Differentiable ℝ g) {C C' : ℝ}
    (hgC : ∀ ω, |g (Real.log (∫ x, Real.exp (u (S ω x)) ∂μ))| ≤ C)
    (hgC' : ∀ ω, |deriv g (Real.log (∫ x, Real.exp (u (S ω x)) ∂μ))| ≤ C') (i : R)
    {F : κ → (R → X) → ℝ} (hF : ∀ k, Integrable (F k) (Measure.pi fun _ => μ))
    (hFa : ∀ k j, Integrable (fun σ => F k σ * a k (σ j)) (Measure.pi fun _ => μ))
    {F' : κ' → (R → X) → ℝ}
    (hFa' : ∀ k, Integrable (fun σ => F' k σ * a' k (σ i)) (Measure.pi fun _ => μ))
    (hcF' : ∀ k, Integrable (fun σ => F' k σ * c' k (σ i)) (Measure.pi fun _ => μ))
    (hF'upd : ∀ k σ τ, F' k (Function.update σ i (upd' k (σ i) τ)) = F' k σ) :
    ∫ ω, (∫ σ, (∑ k, F k σ * c k ω + ∑ k, F' k σ * c' k (σ i)) * ∏ r, ψ r (S ω (σ r))
        ∂(Measure.pi fun _ : R => μ.tilted fun x => u (S ω x))) *
        g (Real.log (∫ x, Real.exp (u (S ω x)) ∂μ)) ∂P =
      ∑ j, ∫ ω, (∫ σ, (∑ k, F k σ * a k (σ j) + if i = j then ∑ k, F' k σ * a' k (σ j) else 0) *
          (ψ' j (S ω (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S ω (σ r)))
        ∂(Measure.pi fun _ : R => μ.tilted fun x => u (S ω x))) *
        g (Real.log (∫ x, Real.exp (u (S ω x)) ∂μ)) ∂P +
      ∫ ω, (∫ σ : Option R → X, (∑ k, F k (fun r => σ (some r)) * a k (σ none)) *
          (∏ r, ψ r (S ω (σ (some r)))) * deriv u (S ω (σ none))
        ∂(Measure.pi fun _ : Option R => μ.tilted fun x => u (S ω x))) *
        (deriv g (Real.log (∫ x, Real.exp (u (S ω x)) ∂μ)) -
          Fintype.card R * g (Real.log (∫ x, Real.exp (u (S ω x)) ∂μ))) ∂P := by
  have hψm r := measurable_of_forall_hasDerivAt (hψ r)
  have hE := hu.continuous.measurable.comp hS
  have hgm : Measurable fun ω => g (Real.log (∫ x, Real.exp (u (S ω x)) ∂μ)) :=
    hg.continuous.measurable.comp
      (hE.exp.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.log
  have hprm := measurable_prod_comp_field (R' := R) hS hψm Finset.univ id
  have hprb := abs_prod_comp_le hM₀ (fun r (p : Ω × (R → X)) => S p.1 (p.2 r)) Finset.univ
  have hQ {V : (R → X) → ℝ} (hV : Integrable V (Measure.pi fun _ => μ)) (j : R) :=
    integrable_mul_mul_of_exists_abs_le hKi hV
      (((hψ'm j).comp (hS.comp (measurable_fst.prodMk
        ((measurable_pi_apply j).comp measurable_snd)))).mul
          (measurable_prod_comp_field hS hψm (Finset.univ.erase j) id))
      (exists_abs_le_mul ⟨M₁ j, fun p => hM₁ j _⟩ ⟨_, abs_prod_comp_le hM₀ _ _⟩)
  have hL := integral_integral_pi_tilted_add_mul (P := P) (μ := μ) (ι := R) hE (fun _ _ => hB _)
    hKm hK (Nat.le_succ _) (X := fun p => (∑ k, F k p.2 * c k p.1) * ∏ r, ψ r (S p.1 (p.2 r)))
    (Y := fun p => (∑ k, F' k p.2 * c' k (p.2 i)) * ∏ r, ψ r (S p.1 (p.2 r)))
    ((integrable_finsetSum Finset.univ fun k _ => integrable_mul_mul_of_exists_abs_le (hKc k) (hF k)
      hprm ⟨_, hprb⟩).congr (ae_of_all _ fun p => by
        simp only [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by simp only [id_eq, Nat.succ_eq_add_one]; ring))
    (integrable_mul_mul_of_exists_abs_le hKi (integrable_finsetSum _ fun k _ => hcF' k)
      hprm ⟨_, hprb⟩) hgm hgC
  have hR j := integral_integral_pi_tilted_add_mul (P := P) (μ := μ) (ι := R) hE (fun _ _ => hB _)
    hKm hK (Nat.le_succ _) (X := fun p => (∑ k, F k p.2 * a k (p.2 j)) *
      (ψ' j (S p.1 (p.2 j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S p.1 (p.2 r))))
    (Y := fun p => (if i = j then ∑ k, F' k p.2 * a' k (p.2 j) else 0) *
      (ψ' j (S p.1 (p.2 j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S p.1 (p.2 r))))
    (hQ (integrable_finsetSum _ fun k _ => hFa k j) j)
    (hQ (V := fun σ => if i = j then ∑ k, F' k σ * a' k (σ j) else 0) (by
      split_ifs with h
      · exact integrable_finsetSum _ fun k _ => h ▸ hFa' k
      · exact integrable_zero _ _ _) j) hgm hgC
  have h1 := integral_integral_pi_tilted_sum_mul_prod_comp_field hP hupd hS ha hai hSd hu hB hD hKm
    hK hKi hKc hψ hψ'm hM₀ hM₁ hg hgC hgC' hF hFa
  have h2 ω := integral_pi_tilted_sum_mul_prod_comp_field hμ hupd' (S := S ω)
    (hS.comp measurable_prodMk_left) (hSd' · ω) hu hB hψ hψ'm hM₀ hM₁ i hFa' hcF' hF'upd
  simp only [← add_mul] at hL hR
  rw [h1] at hL
  simp only [h2] at hL
  simp only [hR, Finset.sum_add_distrib]
  rw [add_right_comm]
  refine hL.trans (congrArg (HAdd.hAdd _) ?_)
  rw [Finset.sum_eq_single i]
  · simp only [ite_true]
  · intro j _ hj
    simp [hj.symm]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- The sum of covariances which the integration by parts produces for a linear field, as a dot
product. -/
theorem sum_mul_mul_eq_mul_dotProduct {K α : Type*} [Fintype K] [NonUnitalSemiring α] (c : α)
    (v v' : K → α) : ∑ k, c * v k * v' k = c * (v ⬝ᵥ v') := by
  simp only [dotProduct, Finset.mul_sum, mul_assoc]

/-- The envelope of a function of the replicas, times the velocity of the field of the replica `i`,
times a product in which the factor `i` is replaced by a factor with the bound `V`. -/
private theorem abs_mul_velocity_mul_prod_le {R : Type*} [Fintype R] [DecidableEq R]
    {ψ : R → ℝ → ℝ} {M₀ : R → ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀ r) (i : R) {v V a b : ℝ} (hv : |v| ≤ V)
    (ha : |a| ≤ b) (F : ℝ) (y : R → ℝ) :
    |F * a * (v * ∏ r ∈ Finset.univ.erase i, ψ r (y r))| ≤
      |F| * b * (V * ∏ r ∈ Finset.univ.erase i, M₀ r) :=
  abs_mul_le_mul_of_abs_le (abs_mul_le_mul_of_abs_le le_rfl ha) (abs_mul_le_mul_of_abs_le hv
    (Finset.abs_prod_le_prod _ fun r _ => hM₀ r _))

section MovingField

variable {Ω X R : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [Fintype R] [DecidableEq R]
  {P : Measure Ω} [SFinite P] {μ : Measure X} [IsFiniteMeasure μ] [NeZero μ]
  {S S' : ℝ → Ω → X → ℝ} {t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t)
  (hS : ∀ r ∈ s, Measurable fun p : Ω × X => S r p.1 p.2)
  (hSd : ∀ ω x, ∀ r ∈ s, HasDerivAt (fun q => S q ω x) (S' r ω x) r)
  {b : Ω → X → ℝ} (hb : ∀ ω, Integrable (b ω) μ) (hS'b : ∀ r ∈ s, ∀ ω x, |S' r ω x| ≤ b ω x)
  {u : ℝ → ℝ} (hu : Differentiable ℝ u) {B D : ℝ} (hB : ∀ x, u x ≤ B)
  (hD : ∀ x, |deriv u x| ≤ D) {K : Ω → ℝ} (hKm : Measurable K)
  (hK : ∀ r ∈ s, ∀ ω, Real.exp B ≤ K ω * ∫ x, Real.exp (u (S r ω x)) ∂μ)
  (hKi : Integrable (fun ω => K ω ^ (Fintype.card R + 1)) P)
  {ψ : R → ℝ → ℝ} (hψd : ∀ r, Differentiable ℝ (ψ r))
  {M₀ M₁ : R → ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀ r) (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁ r)
  {F : (R → X) → ℝ} (hF : Integrable F (Measure.pi fun _ => μ))
  (hFb : ∀ i, Integrable (fun p : Ω × (R → X) =>
    K p.1 ^ (Fintype.card R + 1) * (|F p.2| * b p.1 (p.2 i))) (P.prod (Measure.pi fun _ => μ)))
  (hFμ : Integrable (fun p : Ω × (R → X) =>
    K p.1 ^ (Fintype.card R + 1) * (|F p.2| * ∫ x, b p.1 x ∂μ))
    (P.prod (Measure.pi fun _ => μ)))

omit [SFinite P] [IsFiniteMeasure μ] [NeZero μ] in
include hs hS hSd hF hψd in
/-- The term of the replica `i` in the derivative is measurable. -/
private theorem aestronglyMeasurable_velocity_mul_prod {v : ℝ → ℝ} (hv : Measurable v)
    (i : R) :
    AEStronglyMeasurable (fun p : Ω × (R → X) => F p.2 * S' t p.1 (p.2 i) *
      (v (S t p.1 (p.2 i)) * ∏ r ∈ Finset.univ.erase i, ψ r (S t p.1 (p.2 r))))
      (P.prod (Measure.pi fun _ => μ)) := by
  have ht := mem_of_mem_nhds hs
  have hS' : Measurable fun p : Ω × X => S' t p.1 p.2 :=
    (stronglyMeasurable_of_hasDerivAt_param_of_eventually (G := fun p r => S r p.1 p.2)
      (fun p => hSd p.1 p.2 t ht)
      (Filter.eventually_of_mem hs fun r hr => (hS r hr).stronglyMeasurable)).measurable
  have hi : Measurable fun p : Ω × (R → X) => (p.1, p.2 i) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  exact (hF.1.comp_snd.mul (hS'.comp hi).aestronglyMeasurable).mul
    ((hv.comp ((hS t ht).comp hi)).mul (measurable_prod_comp_field (hS t ht)
      (fun r => (hψd r).continuous.measurable) (Finset.univ.erase i) id)).aestronglyMeasurable

omit [NeZero μ] in
include hs hS hSd hS'b hu hB hD hKm hK hψd hM₀ hM₁ hF hFb in
/-- The quenched average of the sum over the replicas is the sum of the quenched averages. -/
private theorem integral_integral_pi_tilted_sum_velocity_mul_prod :
    ∑ i, ∫ ω, ∫ σ, F σ * S' t ω (σ i) *
        ((deriv (ψ i) (S t ω (σ i)) + ψ i (S t ω (σ i)) * deriv u (S t ω (σ i))) *
          ∏ r ∈ Finset.univ.erase i, ψ r (S t ω (σ r)))
        ∂(Measure.pi fun _ : R => μ.tilted fun x => u (S t ω x)) ∂P =
      ∫ ω, ∫ σ, ∑ i, F σ * S' t ω (σ i) *
        ((deriv (ψ i) (S t ω (σ i)) + ψ i (S t ω (σ i)) * deriv u (S t ω (σ i))) *
          ∏ r ∈ Finset.univ.erase i, ψ r (S t ω (σ r)))
        ∂(Measure.pi fun _ : R => μ.tilted fun x => u (S t ω x)) ∂P := by
  have ht := mem_of_mem_nhds hs
  have h := integral_integral_pi_tilted_finset_sum_mul (P := P) (μ := μ) (ι := R)
    (Finset.univ : Finset R) (hu.continuous.measurable.comp (hS t ht)) (fun _ _ => hB _) hKm
    (hK t ht) (Nat.le_succ _) (X := fun i p => F p.2 * S' t p.1 (p.2 i) *
      ((deriv (ψ i) (S t p.1 (p.2 i)) + ψ i (S t p.1 (p.2 i)) * deriv u (S t p.1 (p.2 i))) *
        ∏ r ∈ Finset.univ.erase i, ψ r (S t p.1 (p.2 r))))
    (fun i _ => integrable_pow_mul_of_abs_le hKm
      (fun ω => (one_le_measureReal_mul_of_exp_le_mul (fun x => hB _) (hK t ht ω)).1.le)
      (Y := fun p => |F p.2| * b p.1 (p.2 i) * ((M₁ i + M₀ i * D) *
        ∏ r ∈ Finset.univ.erase i, M₀ r))
      (((hFb i).mul_const _).congr (ae_of_all _ fun p => mul_assoc _ _ _))
      (aestronglyMeasurable_velocity_mul_prod hs hS hSd hψd hF
        (v := fun x => deriv (ψ i) x + ψ i x * deriv u x) ((measurable_deriv _).add
          ((hψd i).continuous.measurable.mul (measurable_deriv u))) i)
      fun p => abs_mul_velocity_mul_prod_le hM₀ i ((abs_add_le _ _).trans (add_le_add (hM₁ i _)
        (abs_mul_le_mul_of_abs_le (hM₀ i _) (hD _)))) (hS'b t ht p.1 _) (F p.2) _)
    (h := fun _ => 1) measurable_const (C := 1) (fun _ => by simp)
  simpa only [mul_one] using h.symm

include hs hS hSd hb hS'b hu hB hD hKm hK hKi hψd hM₀ hM₁ hF hFb hFμ in
/-- The derivative of the quenched average, before the terms of the factors and of the Boltzmann
weights are combined. -/
private theorem hasDerivAt_integral_integral_pi_tilted_mul_prod_comp_field_uncombined :
    HasDerivAt (fun t => ∫ ω, ∫ σ, F σ * ∏ r, ψ r (S t ω (σ r))
        ∂(Measure.pi fun _ : R => μ.tilted fun x => u (S t ω x)) ∂P)
      (∫ ω, ∫ σ, (∑ i, F σ * S' t ω (σ i) *
          (deriv (ψ i) (S t ω (σ i)) * ∏ r ∈ Finset.univ.erase i, ψ r (S t ω (σ r))) +
          F σ * (∏ r, ψ r (S t ω (σ r))) * ∑ i, deriv u (S t ω (σ i)) * S' t ω (σ i))
          ∂(Measure.pi fun _ : R => μ.tilted fun x => u (S t ω x)) ∂P -
        Fintype.card R * ∫ ω, ∫ σ : Option R → X, F (fun r => σ (some r)) *
          (∏ r, ψ r (S t ω (σ (some r)))) * (deriv u (S t ω (σ none)) * S' t ω (σ none))
          ∂(Measure.pi fun _ : Option R => μ.tilted fun x => u (S t ω x)) ∂P) t := by
  refine hasDerivAt_integral_integral_pi_tilted_of_integrable_envelope (P := P) (μ := μ)
    hs (E := fun t ω x => u (S t ω x)) (E' := fun t ω x => deriv u (S t ω x) * S' t ω x)
    (fun t ht => hu.continuous.measurable.comp (hS t ht))
    (fun t _ ω x => hB _) hKm hK (fun ω => (hb ω).const_mul D)
    (fun t ht ω x => abs_mul_le_mul_of_abs_le (hD _) (hS'b t ht ω x))
    (fun ω x t ht => (hu _).hasDerivAt.comp t (hSd ω x t ht))
    (Ψ := fun t ω σ => F σ * ∏ r, ψ r (S t ω (σ r)))
    (Ψ' := fun t ω σ => ∑ i, F σ * S' t ω (σ i) *
      (deriv (ψ i) (S t ω (σ i)) * ∏ r ∈ Finset.univ.erase i, ψ r (S t ω (σ r))))
    (fun t ht => hF.1.comp_snd.mul (measurable_prod_comp_field (hS t ht)
      (fun r => (hψd r).continuous.measurable) _ id).aestronglyMeasurable)
    (c := fun ω σ => |F σ| * ∏ r, M₀ r)
    (β := fun ω σ => ∑ i, |F σ| * b ω (σ i) * (M₁ i * ∏ r ∈ Finset.univ.erase i, M₀ r))
    (fun t _ ω σ => abs_mul_le_mul_of_abs_le le_rfl (Finset.abs_prod_le_prod _ fun r _ => hM₀ r _))
    (fun t ht ω σ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      abs_mul_velocity_mul_prod_le hM₀ i (hM₁ i _) (hS'b t ht ω _) (F σ) _))
    (fun ω σ t ht => ((HasDerivAt.fun_finsetProd fun r _ =>
      (hψd r _).hasDerivAt.comp t (hSd ω (σ r) t ht)).const_mul (F σ)).congr_deriv (by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by
          simp only [Function.comp_apply, smul_eq_mul]; ring))
    (((hKi.mul_prod hF.abs).mul_const _).congr (ae_of_all _ fun p => mul_assoc _ _ _))
    ((integrable_finsetSum Finset.univ fun i _ => (hFb i).mul_const (M₁ i *
      ∏ r ∈ Finset.univ.erase i, M₀ r)).congr (ae_of_all _ fun p => by
        beta_reduce
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _))
    (fun i => ((hFb i).mul_const ((∏ r, M₀ r) * D)).congr (ae_of_all _ fun p => by ring))
    ((hFμ.mul_const ((∏ r, M₀ r) * D)).congr (ae_of_all _ fun p => by
      simp only [integral_const_mul]; ring))

include hs hS hSd hb hS'b hu hB hD hKm hK hKi hψd hM₀ hM₁ hF hFb hFμ in
/-- **Derivative of a quenched average of a product of functions of a moving field.** The energy is
`u (S r ω x)`, and for the parameters `r` near `t` the field has the velocity `S' r ω x` with an
envelope `b ω x`. The function `u` is at most `B` and has a bounded derivative, and
`exp B ≤ K ω Z r ω`. The functions `ψ r` are bounded with bounded derivatives. If `F`, `F b(σ_i)`
and `F ∫ b dμ` are integrable with the weight `K ω ^ (|R| + 1)`, then
`d/dt 𝔼 ⟨F ∏ r, ψ r (S σ_r)⟩ = ∑ i, 𝔼 ⟨F S'(σ_i) (ψ i' + ψ i u')(S σ_i) ∏ r ≠ i, ψ r (S σ_r)⟩
- |R| 𝔼 ⟨F S'(σ_none) (∏ r, ψ r (S σ_r)) u'(S σ_none)⟩`, where the replica `none` is fresh. -/
theorem hasDerivAt_integral_integral_pi_tilted_mul_prod_comp_field :
    HasDerivAt (fun t => ∫ ω, ∫ σ, F σ * ∏ r, ψ r (S t ω (σ r))
        ∂(Measure.pi fun _ : R => μ.tilted fun x => u (S t ω x)) ∂P)
      (∑ i, ∫ ω, ∫ σ, F σ * S' t ω (σ i) *
          ((deriv (ψ i) (S t ω (σ i)) + ψ i (S t ω (σ i)) * deriv u (S t ω (σ i))) *
            ∏ r ∈ Finset.univ.erase i, ψ r (S t ω (σ r)))
          ∂(Measure.pi fun _ : R => μ.tilted fun x => u (S t ω x)) ∂P -
        Fintype.card R * ∫ ω, ∫ σ : Option R → X, F (fun r => σ (some r)) * S' t ω (σ none) *
          (∏ r, ψ r (S t ω (σ (some r)))) * deriv u (S t ω (σ none))
          ∂(Measure.pi fun _ : Option R => μ.tilted fun x => u (S t ω x)) ∂P) t := by
  refine (hasDerivAt_integral_integral_pi_tilted_mul_prod_comp_field_uncombined hs hS hSd hb
    hS'b hu hB hD hKm hK hKi hψd hM₀ hM₁ hF hFb hFμ).congr_deriv ?_
  rw [integral_integral_pi_tilted_sum_velocity_mul_prod hs hS hSd hS'b hu hB hD hKm hK hψd hM₀ hM₁
    hF hFb]
  congr 1
  · refine integral_congr_ae (ae_of_all _ fun ω => integral_congr_ae (ae_of_all _ fun σ => ?_))
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.mul_prod_erase _ _ hi]
    ring
  · refine congrArg _ (integral_congr_ae (ae_of_all _ fun ω =>
      integral_congr_ae (ae_of_all _ fun σ => ?_)))
    ring

end MovingField

end ProbabilityTheory

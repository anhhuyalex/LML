/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSiteExponentialMoment
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.EnergyDecomposition
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Disorder
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaOverlapFluctuation
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionRemovedTerm
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.CompoundSecondMoment
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import TauCeti.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Model
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProductMeasure
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.GibbsSiteDensity
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.PureState
import Statlib.ForMathlib.MeasureTheory.Constructions.Pi

/-!
# The free energy of the replica Gibbs measure and the effect of one clause

Talagrand's proof of Lemma 6.7.7 bounds the fluctuations of the free energy
`φ (x) = N⁻¹ log ⟨exp (x N R)⟩` of the replica Gibbs measure in the disorder, by the martingale
decomposition over independent clauses (6.187)-(6.191). This file sets up the objects
(`replicaEnergy`, `clauseEnergy`, `replicaFreeEnergy`), the measurability of the energy in the
disorder, the decomposition of the energy when one clause is replaced
(`replicaEnergy_update_eq_add`), and the pointwise estimate of the effect of the clause on the free
energy (`sq_replicaFreeEnergy_update_sub_le`), together with the growth bound of a clause term from
(6.173) (`sq_sum_replica_theta_le`).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Function

universe u1 u2 u3 v

namespace SpinGlasses

variable {ι : Type u1} {κ : Type u2} {T : Type v} [Fintype ι] [LinearOrder ι] [Fintype κ]

/-- The energy `∑_l -H_ω(σ^l)` of the `κ` replicas of the diluted model for the disorder
`ω = (r, t)` (counts and parameters of every clause). -/
noncomputable def replicaEnergy (p : ℕ) (θ : T → (Fin p → ℝ) → ℝ)
    (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) (σ : ι → κ → ℝ) : ℝ :=
  ∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) fun j => σ j l

/-- Unfolding `replicaEnergy`. -/
theorem replicaEnergy_def (p : ℕ) (θ : T → (Fin p → ℝ) → ℝ)
    (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) (σ : ι → κ → ℝ) :
    replicaEnergy p θ ω σ =
      ∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) fun j => σ j l := rfl

/-- The replica energy of non positive terms is non positive. -/
theorem replicaEnergy_nonpos {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ} (hθ0 : ∀ t s, θ t s ≤ 0)
    (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) (σ : ι → κ → ℝ) :
    replicaEnergy p θ ω σ ≤ 0 :=
  Finset.sum_nonpos fun _ _ => Finset.sum_nonpos fun _ _ => Finset.sum_nonpos fun _ _ => hθ0 _ _

/-- For a fixed disorder the replica energy is a measurable function of the configuration. -/
theorem measurable_replicaEnergy {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ} (hθm : ∀ t, Measurable (θ t))
    (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) :
    Measurable (replicaEnergy p θ ω : (ι → κ → ℝ) → ℝ) :=
  Finset.measurable_sum _ fun l _ => (measurable_dilutedEnergy p hθm _ _).comp
    (measurable_pi_iff.2 fun j => (measurable_pi_apply l).comp (measurable_pi_apply j))

/-- The replica energy is jointly measurable in the disorder and the configuration. -/
theorem measurable_replicaEnergy_uncurry {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ} [MeasurableSpace T]
    (hθm : Measurable (Function.uncurry θ)) :
    Measurable (Function.uncurry fun (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T))
      (σ : ι → κ → ℝ) => replicaEnergy p θ ω σ) := by
  refine Finset.measurable_sum _ fun l _ => ?_
  exact measurable_dilutedEnergy_comp p hθm measurable_fst
    (measurable_pi_iff.2 fun j => (measurable_pi_apply l).comp
      ((measurable_pi_apply j).comp measurable_snd))

/-- The energy of the terms of the clause `I` with the count and parameters `c`, summed over the
replicas. -/
noncomputable def clauseEnergy (p : ℕ) (θ : T → (Fin p → ℝ) → ℝ) (I : {I : Finset ι // I.card = p})
    (c : ℕ × (ℕ → T)) (σ : ι → κ → ℝ) : ℝ :=
  ∑ l, ∑ k ∈ range c.1, θ (c.2 k) ((fun j => σ j l) ∘ I.val.orderEmbOfFin I.property)

omit [Fintype ι] in
/-- Unfolding `clauseEnergy`. -/
theorem clauseEnergy_def (p : ℕ) (θ : T → (Fin p → ℝ) → ℝ) (I : {I : Finset ι // I.card = p})
    (c : ℕ × (ℕ → T)) (σ : ι → κ → ℝ) :
    clauseEnergy p θ I c σ =
      ∑ l, ∑ k ∈ range c.1, θ (c.2 k) ((fun j => σ j l) ∘ I.val.orderEmbOfFin I.property) := rfl

omit [Fintype ι] in
/-- The energy of a clause with non positive terms is non positive. -/
theorem clauseEnergy_nonpos {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ} (hθ0 : ∀ t s, θ t s ≤ 0)
    (I : {I : Finset ι // I.card = p}) (c : ℕ × (ℕ → T)) (σ : ι → κ → ℝ) :
    clauseEnergy p θ I c σ ≤ 0 :=
  Finset.sum_nonpos fun _ _ => Finset.sum_nonpos fun _ _ => hθ0 _ _

omit [Fintype ι] in
/-- For a fixed clause the clause energy is a measurable function of the configuration. -/
theorem measurable_clauseEnergy {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ}
    (hθm : ∀ t, Measurable (θ t)) (I : {I : Finset ι // I.card = p}) (c : ℕ × (ℕ → T)) :
    Measurable (clauseEnergy p θ I c : (ι → κ → ℝ) → ℝ) :=
  Finset.measurable_sum _ fun l _ => Finset.measurable_sum _ fun _ _ =>
    (hθm _).comp (measurable_pi_iff.2 fun _ =>
      (measurable_pi_apply l).comp (measurable_pi_apply _))

omit [Fintype ι] in
/-- The energy of a clause is jointly measurable in the clause and the configuration. -/
theorem measurable_clauseEnergy_uncurry {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ} [MeasurableSpace T]
    (hθm : Measurable (Function.uncurry θ)) (I : {I : Finset ι // I.card = p}) :
    Measurable (Function.uncurry fun (c : ℕ × (ℕ → T)) (σ : ι → κ → ℝ) =>
      clauseEnergy p θ I c σ) := by
  have hg : Measurable fun q : ℕ × ((ℕ → T) × (ι → κ → ℝ)) =>
      clauseEnergy p θ I (q.1, q.2.1) q.2.2 := measurable_from_prod_countable_right fun n =>
    Finset.measurable_sum _ fun l _ => Finset.measurable_sum (range n) fun k _ =>
      hθm.comp (f := fun y : (ℕ → T) × (ι → κ → ℝ) =>
        (y.1 k, (fun j => y.2 j l) ∘ I.val.orderEmbOfFin I.property)) (by fun_prop)
  -- elaborate the composition before comparing it with the goal (much cheaper unification)
  have h := hg.comp (f := fun q : (ℕ × (ℕ → T)) × (ι → κ → ℝ) => (q.1.1, (q.1.2, q.2)))
    (by fun_prop)
  exact h

/-- **Adding a clause.** Replacing the clause `I` by `c` adds the terms of `c` to the energy of the
disorder in which `I` is empty (`c₀` with no terms). -/
theorem replicaEnergy_update_eq_add (p : ℕ) [DecidableEq {I : Finset ι // I.card = p}]
    (θ : T → (Fin p → ℝ) → ℝ) (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T))
    (I : {I : Finset ι // I.card = p}) (c c₀ : ℕ × (ℕ → T)) (hc₀ : c₀.1 = 0) (σ : ι → κ → ℝ) :
    replicaEnergy p θ (Function.update ω I c) σ = replicaEnergy p θ (Function.update ω I c₀) σ +
      clauseEnergy p θ I c σ := by
  simp only [replicaEnergy_def, clauseEnergy_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [dilutedEnergy_eq_update_zero_add p θ _ _ I]
  congr 1
  · have hr : Function.update (fun J => (Function.update ω I c J).1) I 0 =
        fun J => (Function.update ω I c₀ J).1 := by
      funext J
      by_cases h : J = I
      · subst h; simp [hc₀]
      · simp [Function.update_of_ne h]
    rw [hr]
    refine dilutedEnergy_congr_param p θ _ (fun J k hk => ?_) _
    by_cases h : J = I
    · subst h; simp [hc₀] at hk
    · simp [Function.update_of_ne h]
  · simp

open scoped NNReal

/-- The free energy `φ_ω (x) = N⁻¹ log ⟨exp (x N R)⟩_ω` of the overlap `N R = ∑_i ∏_l f_l (σ i l)`
under the replica Gibbs measure of the disorder `ω` (Gaussian reference measure `𝒩(0, w)`):
the function whose fluctuation (4.138) is bounded in Talagrand's proof of Lemma 6.7.7. -/
noncomputable def replicaFreeEnergy (p : ℕ) (θ : T → (Fin p → ℝ) → ℝ) (w : ℝ≥0) (f : κ → ℝ → ℝ)
    (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) (x : ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * cgf (fun σ : ι → κ → ℝ => ∑ i, ∏ l, f l (σ i l))
    ((Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w).tilted
      (replicaEnergy p θ ω)) x

/-- **Removing one clause changes the free energy by the second moment of its energy.** For `c₀`
with no terms, `(φ_{ω[I := c]} (x) - φ_{ω[I := c₀]} (x))² ≤ 2 N⁻² (⟨e²⟩_x + ⟨e²⟩_0)` where
`e` is the energy of the clause `c`, `⟨·⟩_x` the Gibbs average of the disorder `ω[I := c₀]`
tilted by `x N R` and `⟨·⟩_0` without the tilt (Talagrand (6.189)-(6.191)). -/
theorem sq_replicaFreeEnergy_update_sub_le {p : ℕ} [DecidableEq {I : Finset ι // I.card = p}]
    {θ : T → (Fin p → ℝ) → ℝ} (hθm : ∀ t, Measurable (θ t)) (hθ0 : ∀ t s, θ t s ≤ 0) (w : ℝ≥0)
    (f : κ → ℝ → ℝ) {D : ℝ} (hfm : ∀ l, Measurable (f l)) (hb : ∀ l x, |f l x| ≤ D)
    (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) (I : {I : Finset ι // I.card = p})
    (c c₀ : ℕ × (ℕ → T)) (hc₀ : c₀.1 = 0) (x : ℝ)
    (hei : MemLp (clauseEnergy p θ I c) 2 ((Measure.pi fun _ : ι => Measure.pi fun _ : κ =>
      gaussianReal 0 w).tilted (replicaEnergy p θ (Function.update ω I c₀))))
    (heix : MemLp (clauseEnergy p θ I c) 2 ((Measure.pi fun _ : ι => Measure.pi fun _ : κ =>
      gaussianReal 0 w).tilted fun σ => replicaEnergy p θ (Function.update ω I c₀) σ +
        x * ∑ i, ∏ m, f m (σ i m))) :
    (replicaFreeEnergy p θ w f (Function.update ω I c) x -
        replicaFreeEnergy p θ w f (Function.update ω I c₀) x) ^ 2 ≤
      2 * ((Fintype.card ι : ℝ)⁻¹) ^ 2 *
        ((∫ σ, clauseEnergy p θ I c σ ^ 2 ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ =>
            gaussianReal 0 w).tilted fun σ => replicaEnergy p θ (Function.update ω I c₀) σ +
              x * ∑ i, ∏ m, f m (σ i m)) +
          ∫ σ, clauseEnergy p θ I c σ ^ 2 ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ =>
            gaussianReal 0 w).tilted (replicaEnergy p θ (Function.update ω I c₀))) := by
  set μ₀ : Measure (ι → κ → ℝ) := Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w
    with hμ₀
  set X : (ι → κ → ℝ) → ℝ := fun σ => ∑ i, ∏ m, f m (σ i m) with hX
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  set g : (ι → κ → ℝ) → ℝ := replicaEnergy p θ (Function.update ω I c₀) with hg
  have hgm : Measurable g := measurable_replicaEnergy hθm _
  have hg0 : ∀ σ, g σ ≤ 0 := replicaEnergy_nonpos hθ0 _
  have hXm : Measurable X := by fun_prop
  have hXb (σ) : |X σ| ≤ N * D ^ Fintype.card κ :=
    Finset.abs_sum_le_card_mul_of_abs_le _ fun _ => univ.abs_prod_le_pow_card fun l _ => hb l _
  have hgi : Integrable (fun σ => Real.exp (g σ)) μ₀ :=
    integrable_exp_of_ae_le hgm.aemeasurable (ae_of_all _ hg0)
  have hsplit : replicaEnergy p θ (Function.update ω I c) =
      fun σ => g σ + clauseEnergy p θ I c σ := funext fun σ =>
    replicaEnergy_update_eq_add p θ ω I c c₀ hc₀ σ
  have key := sq_cgf_tilted_add_sub_cgf_tilted_le (μ := μ₀) (g := g) (e := clauseEnergy p θ I c)
    (X := X) hgi hgm.aemeasurable hXm hXb (clauseEnergy_nonpos hθ0 I c)
    (measurable_clauseEnergy hθm I c).aemeasurable hei heix
  simp only [replicaFreeEnergy, hsplit]
  rw [← mul_sub, mul_pow]
  calc N⁻¹ ^ 2 * (cgf X (μ₀.tilted fun σ => g σ + clauseEnergy p θ I c σ) x -
        cgf X (μ₀.tilted g) x) ^ 2
      ≤ N⁻¹ ^ 2 * (2 * ((∫ a, clauseEnergy p θ I c a ^ 2 ∂μ₀.tilted fun a => g a + x * X a) +
          ∫ a, clauseEnergy p θ I c a ^ 2 ∂μ₀.tilted g)) :=
        mul_le_mul_of_nonneg_left key (sq_nonneg _)
    _ = _ := by ring

omit [Fintype ι] in
/-- The clause energy is a sum over the terms of the clause of a function of the term's
parameter. -/
theorem clauseEnergy_eq_sum_range (p : ℕ) (θ : T → (Fin p → ℝ) → ℝ)
    (I : {I : Finset ι // I.card = p}) (c : ℕ × (ℕ → T)) (σ : ι → κ → ℝ) :
    clauseEnergy p θ I c σ = ∑ k ∈ range c.1,
      ∑ l, θ (c.2 k) ((fun j => σ j l) ∘ I.val.orderEmbOfFin I.property) := by
  simp only [clauseEnergy_def]
  exact Finset.sum_comm

omit [Fintype ι] in
/-- **Growth of a clause term under (6.173).** If `|θ t s - θ t s'| ≤ A ∑ |s_j - s'_j|`, the
square of the sum over the replicas of `θ t` at the spins of a clause is at most
`2 n² θ t 0 ^ 2 + 2 A² n p ∑_{l, j} σ_{I j, l}²` (`n` replicas, `p` spins per clause). -/
theorem sq_sum_replica_theta_le {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ} {A : ℝ≥0}
    (hA : ∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j)) (t : T)
    (I : {I : Finset ι // I.card = p}) (σ : ι → κ → ℝ) :
    (∑ l, θ t ((fun j => σ j l) ∘ I.val.orderEmbOfFin I.property)) ^ 2 ≤
      2 * (Fintype.card κ : ℝ) ^ 2 * θ t 0 ^ 2 + 2 * (A : ℝ) ^ 2 * Fintype.card κ * p *
        ∑ l, ∑ j : Fin p, σ (I.val.orderEmbOfFin I.property j) l ^ 2 := by
  set a : ℝ := |θ t 0| with ha
  set v : κ → ℝ := fun l => ∑ j : Fin p, |σ (I.val.orderEmbOfFin I.property j) l| with hv
  have h1 : ∀ l, |θ t ((fun j => σ j l) ∘ I.val.orderEmbOfFin I.property)| ≤ a + A * v l :=
      fun l => by
    have := hA t ((fun j => σ j l) ∘ I.val.orderEmbOfFin I.property) 0
    simp only [Pi.zero_apply, Real.dist_eq, sub_zero, Function.comp_apply] at this
    have h2 := abs_sub_abs_le_abs_sub (θ t ((fun j => σ j l) ∘ I.val.orderEmbOfFin I.property))
        (θ t 0)
    simp only [hv]
    linarith
  have h2 : |∑ l, θ t ((fun j => σ j l) ∘ I.val.orderEmbOfFin I.property)| ≤
      Fintype.card κ * a + A * ∑ l, v l := by
    calc _ ≤ ∑ l, |θ t ((fun j => σ j l) ∘ I.val.orderEmbOfFin I.property)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l, (a + A * v l) := Finset.sum_le_sum fun l _ => h1 l
      _ = _ := by simp [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h3 : (∑ l, v l) ^ 2 ≤ Fintype.card κ * p * ∑ l, ∑ j : Fin p,
      σ (I.val.orderEmbOfFin I.property j) l ^ 2 := by
    calc (∑ l, v l) ^ 2 ≤ Fintype.card κ * ∑ l, v l ^ 2 := by
          simpa using sq_sum_le_card_mul_sum_sq (s := (univ : Finset κ)) (f := v)
      _ ≤ Fintype.card κ * ∑ l, (p * ∑ j : Fin p, σ (I.val.orderEmbOfFin I.property j) l ^ 2) := by
          gcongr with l _
          have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin p)))
            (f := fun j => |σ (I.val.orderEmbOfFin I.property j) l|)
          simpa [hv, sq_abs] using this
      _ = Fintype.card κ * p * ∑ l, ∑ j : Fin p, σ (I.val.orderEmbOfFin I.property j) l ^ 2 := by
          rw [← Finset.mul_sum, ← mul_assoc]
  have h4 : (∑ l, θ t ((fun j => σ j l) ∘ I.val.orderEmbOfFin I.property)) ^ 2 ≤
      (Fintype.card κ * a + A * ∑ l, v l) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  calc _ ≤ (Fintype.card κ * a + A * ∑ l, v l) ^ 2 := h4
    _ ≤ 2 * (Fintype.card κ * a) ^ 2 + 2 * (A * ∑ l, v l) ^ 2 := by
        nlinarith [sq_nonneg (Fintype.card κ * a - A * ∑ l, v l)]
    _ ≤ _ := by
        have ha2 : a ^ 2 = θ t 0 ^ 2 := sq_abs _
        have : (A * ∑ l, v l) ^ 2 = (A : ℝ) ^ 2 * (∑ l, v l) ^ 2 := by ring
        rw [this, mul_pow, ha2]
        have := mul_le_mul_of_nonneg_left h3 (sq_nonneg (A : ℝ))
        nlinarith

omit [Fintype ι] in
/-- **A clause energy is square integrable when the spins are.** If every coordinate `σ s l` is in
`L²(G)` and `θ` satisfies (6.173), the energy of a clause is in `L²(G)`. -/
theorem memLp_clauseEnergy {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ} {A : ℝ≥0}
    (hA : ∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    {G : Measure (ι → κ → ℝ)} [IsFiniteMeasure G]
    (hG : ∀ s l, MemLp (fun σ : ι → κ → ℝ => σ s l) 2 G)
    (I : {I : Finset ι // I.card = p}) (c : ℕ × (ℕ → T)) :
    MemLp (clauseEnergy p θ I c) 2 G := by
  have hθm : ∀ t, Measurable (θ t) := fun t =>
    (continuous_of_abs_sub_le_mul_sum_dist (hA t)).measurable
  have hce : clauseEnergy p θ I c = fun σ : ι → κ → ℝ => ∑ l : κ, ∑ k ∈ range c.1,
      θ (c.2 k) ((fun j => σ j l) ∘ I.val.orderEmbOfFin I.property) := funext fun σ => rfl
  rw [hce]
  refine memLp_finsetSum (Finset.univ : Finset κ) (f := fun (l : κ) (σ : ι → κ → ℝ) =>
    ∑ k ∈ range c.1, θ (c.2 k) ((fun j => σ j l) ∘ I.val.orderEmbOfFin I.property)) fun l _ => ?_
  refine memLp_finsetSum (range c.1) (f := fun (k : ℕ) (σ : ι → κ → ℝ) =>
    θ (c.2 k) ((fun j => σ j l) ∘ I.val.orderEmbOfFin I.property)) fun k _ => ?_
  have hg : MemLp (fun σ : ι → κ → ℝ => |θ (c.2 k) 0| + A * ∑ j : Fin p,
      |σ (I.val.orderEmbOfFin I.property j) l|) 2 G :=
    (memLp_const _).add
      ((memLp_finsetSum (Finset.univ : Finset (Fin p)) fun j _ => (hG _ _).abs).const_mul (A : ℝ))
  refine hg.mono' ?_ (ae_of_all _ fun σ => ?_)
  · exact ((hθm _).comp (measurable_pi_iff.2 fun _ =>
      (measurable_pi_apply l).comp (measurable_pi_apply _))).aestronglyMeasurable
  · have := hA (c.2 k) ((fun j => σ j l) ∘ I.val.orderEmbOfFin I.property) 0
    simp only [Pi.zero_apply, Real.dist_eq, sub_zero, Function.comp_apply] at this
    have h2 := abs_sub_abs_le_abs_sub
        (θ (c.2 k) ((fun j => σ j l) ∘ I.val.orderEmbOfFin I.property))
      (θ (c.2 k) 0)
    rw [Real.norm_eq_abs]
    linarith

omit [Fintype ι] in
/-- **The mean energy of a random clause under a Gibbs measure (6.191).** Let the clause `c` be
`Po(lam) ⊗ ν^{⊗ℕ}`-distributed, and `G` a probability measure on the replica configurations in
which every spin is square integrable. Under (6.173) and `E θ(0)² < ∞` (6.178),
`E ∫ (clause energy)² dG ≤ (lam + lam²) (2 n² E θ(0)² + 2 A² n p ∑_{l, j} ∫ σ_{I j, l}² dG)`. -/
theorem lintegral_ofReal_integral_sq_clauseEnergy_le {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ}
    [MeasurableSpace T] {A : ℝ≥0} (hθm : Measurable (Function.uncurry θ))
    (hA : ∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (ν : Measure T) [IsProbabilityMeasure ν] (hθ0 : Integrable (fun t => θ t 0 ^ 2) ν)
    {G : Measure (ι → κ → ℝ)} [IsProbabilityMeasure G]
    (hG : ∀ s l, MemLp (fun σ : ι → κ → ℝ => σ s l) 2 G) (I : {I : Finset ι // I.card = p})
    (lam : ℝ≥0) :
    ∫⁻ c : ℕ × (ℕ → T), ENNReal.ofReal (∫ σ, clauseEnergy p θ I c σ ^ 2 ∂G)
        ∂(poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν) ≤
      ENNReal.ofReal (((lam : ℝ) + (lam : ℝ) ^ 2) * (2 * (Fintype.card κ : ℝ) ^ 2 *
        ∫ t, θ t 0 ^ 2 ∂ν + 2 * (A : ℝ) ^ 2 * Fintype.card κ * p *
          ∑ l, ∑ j : Fin p, ∫ σ, σ (I.val.orderEmbOfFin I.property j) l ^ 2 ∂G)) := by
  set b : (ι → κ → ℝ) → T → ℝ := fun σ t => ∑ l, θ t
      ((fun j => σ j l) ∘ I.val.orderEmbOfFin I.property)
    with hbdef
  have hb : Measurable (Function.uncurry b) := Finset.measurable_sum _ fun l _ =>
    hθm.comp (f := fun q : (ι → κ → ℝ) × T =>
      (q.2, (fun j => q.1 j l) ∘ I.val.orderEmbOfFin I.property)) (by fun_prop)
  set K1 : ℝ := 2 * (A : ℝ) ^ 2 * Fintype.card κ * p with hK1
  set S : (ι → κ → ℝ) → ℝ := fun σ => ∑ l, ∑ j : Fin p, σ (I.val.orderEmbOfFin I.property j) l ^ 2
    with hS
  have hSi : Integrable S G :=
    integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun j _ => (hG _ _).integrable_sq
  have hSint : ∫ σ, S σ ∂G =
      ∑ l, ∑ j : Fin p, ∫ σ, σ (I.val.orderEmbOfFin I.property j) l ^ 2 ∂G := by
    simp only [hS]
    rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun j _ => (hG _ _).integrable_sq]
    simp only [integral_finsetSum _ fun j _ => (hG _ _).integrable_sq]
  have hnn (z : ℝ) (hz : 0 ≤ z) (σ : ι → κ → ℝ) :
      0 ≤ 2 * (Fintype.card κ : ℝ) ^ 2 * z + K1 * S σ := by positivity
  have hA0 : ∀ c : ℕ × (ℕ → T), ENNReal.ofReal (∫ σ, clauseEnergy p θ I c σ ^ 2 ∂G) =
      ∫⁻ σ, ENNReal.ofReal ((∑ k ∈ range c.1, b σ (c.2 k)) ^ 2) ∂G := fun c => by
    rw [ofReal_integral_eq_lintegral_ofReal (memLp_clauseEnergy hA hG I c).integrable_sq
      (ae_of_all _ fun σ => sq_nonneg _)]
    refine lintegral_congr fun σ => ?_
    rw [clauseEnergy_eq_sum_range]
  have hstep (σ : ι → κ → ℝ) : ∫⁻ t, ENNReal.ofReal (b σ t ^ 2) ∂ν ≤
      ENNReal.ofReal (2 * (Fintype.card κ : ℝ) ^ 2 * ∫ t, θ t 0 ^ 2 ∂ν + K1 * S σ) := by
    refine (lintegral_mono fun t => ENNReal.ofReal_le_ofReal
      (by simpa [hbdef, hK1, hS, mul_assoc] using sq_sum_replica_theta_le hA t I σ :
        _ ≤ 2 * (Fintype.card κ : ℝ) ^ 2 * θ t 0 ^ 2 + K1 * S σ)).trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun t =>
      2 * (Fintype.card κ : ℝ) ^ 2 * θ t 0 ^ 2 + K1 * S σ)
      ((hθ0.const_mul _).add (integrable_const _))
      (ae_of_all _ fun t => hnn _ (sq_nonneg _) σ), integral_add (hθ0.const_mul _)
      (integrable_const _), integral_const_mul]
    simp
  have hmean : ∫ σ, (2 * (Fintype.card κ : ℝ) ^ 2 * ∫ t, θ t 0 ^ 2 ∂ν + K1 * S σ) ∂G =
      2 * (Fintype.card κ : ℝ) ^ 2 * ∫ t, θ t 0 ^ 2 ∂ν +
        K1 * ∑ l, ∑ j : Fin p, ∫ σ, σ (I.val.orderEmbOfFin I.property j) l ^ 2 ∂G := by
    rw [integral_add (integrable_const _) (hSi.const_mul _), integral_const_mul K1 S, hSint]
    simp
  simp only [hA0]
  refine (lintegral_lintegral_sq_sum_range_poisson_infinitePi_le ν G hb lam).trans
    ((mul_le_mul_right (lintegral_mono hstep) _).trans_eq ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal (f := fun σ =>
    2 * (Fintype.card κ : ℝ) ^ 2 * ∫ t, θ t 0 ^ 2 ∂ν + K1 * S σ)
    ((integrable_const _).add (hSi.const_mul _))
    (ae_of_all _ (hnn _ (integral_nonneg fun _ => sq_nonneg _))),
    ← ENNReal.ofReal_mul (by positivity), hmean]

omit [Fintype ι] in
/-- **The mean energy of a random clause under a Gibbs measure (6.191), as an integral.** The
hypotheses are those of `lintegral_ofReal_integral_sq_clauseEnergy_le`, and `S` bounds the sum of
the second moments of the spins of the clause. -/
theorem integrable_and_integral_integral_sq_clauseEnergy_le {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ}
    [MeasurableSpace T] {A : ℝ≥0} (hθm : Measurable (Function.uncurry θ))
    (hA : ∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (ν : Measure T) [IsProbabilityMeasure ν] (hθ0 : Integrable (fun t => θ t 0 ^ 2) ν)
    {G : Measure (ι → κ → ℝ)} [IsProbabilityMeasure G]
    (hG : ∀ s l, MemLp (fun σ : ι → κ → ℝ => σ s l) 2 G) (I : {I : Finset ι // I.card = p})
    (lam : ℝ≥0) {S : ℝ}
    (hS : ∑ l, ∑ j : Fin p, ∫ σ, σ (I.val.orderEmbOfFin I.property j) l ^ 2 ∂G ≤ S) :
    Integrable (fun c : ℕ × (ℕ → T) => ∫ σ, clauseEnergy p θ I c σ ^ 2 ∂G)
        ((poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ∧
      ∫ c : ℕ × (ℕ → T), ∫ σ, clauseEnergy p θ I c σ ^ 2 ∂G
        ∂(poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν) ≤
      ((lam : ℝ) + (lam : ℝ) ^ 2) * (2 * (Fintype.card κ : ℝ) ^ 2 * ∫ t, θ t 0 ^ 2 ∂ν +
        2 * (A : ℝ) ^ 2 * Fintype.card κ * p * S) := by
  have hS0 : 0 ≤ S := (sum_nonneg fun l _ => sum_nonneg fun j _ =>
    integral_nonneg fun σ => sq_nonneg _).trans hS
  have hM0 : 0 ≤ ∫ t, θ t 0 ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  exact TauCeti.MeasureTheory.integrable_and_integral_le_of_lintegral_ofReal_le
    (E := ⟨_, by positivity⟩) (((measurable_clauseEnergy_uncurry hθm I).pow_const
      2).stronglyMeasurable.integral_prod_right' (ν := G)).aestronglyMeasurable
    (ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _)
    ((lintegral_ofReal_integral_sq_clauseEnergy_le hθm hA ν hθ0 hG I lam).trans
      ((ENNReal.ofReal_le_ofReal (by gcongr)).trans_eq (ENNReal.ofReal_eq_coe_nnreal _)))

/-- **One-site second moment of the replica Gibbs measure tilted by `x N R`.** There is `K`
depending only on `w` and `A` such that for every disorder, `x ≥ 0`, site `s` and replica `l`, the
spin `σ s l` is square integrable and `⟨σ_{s l}²⟩ ≤ K exp (K (A r_s + x D ^ n))`, `r_s` the number
of terms through `s`. -/
theorem exists_integral_sq_replica_tilted_le {w : ℝ≥0} (hw : w ≠ 0) (A : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ι : Type u1) (κ : Type u2) (T : Type u3) [Fintype ι] [LinearOrder ι]
      [Fintype κ] (p : ℕ) {θ : T → (Fin p → ℝ) → ℝ},
      (∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j)) →
      (∀ t s, θ t s ≤ 0) → ∀ (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T))
      (f : κ → ℝ → ℝ) {D : ℝ}, (∀ l x, |f l x| ≤ D) →
      (∀ l x y, |f l x - f l y| ≤ D * |x - y|) → ∀ {x : ℝ}, 0 ≤ x → ∀ (s : ι) (l : κ),
      MemLp (fun σ : ι → κ → ℝ => σ s l) 2 ((Measure.pi fun _ : ι => Measure.pi fun _ : κ =>
        gaussianReal 0 w).tilted fun σ => replicaEnergy p θ ω σ + x * ∑ i, ∏ m, f m (σ i m)) ∧
      ∫ σ, σ s l ^ 2 ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ =>
        gaussianReal 0 w).tilted (fun σ => replicaEnergy p θ ω σ + x * ∑ i, ∏ m, f m (σ i m)) ≤
        K * exp (K * (A * (∑ I with s ∈ I.val, ((ω I).1 : ℝ)) + x * D ^ Fintype.card κ)) := by
  obtain ⟨K, hK0, hK⟩ := exists_integral_exp_mul_abs_replica_tilted_le.{u1, u2, u3}
    hw A (a := 1) zero_le_one
  refine ⟨2 * K, by positivity, fun ι κ T _ _ _ p θ hA hθ0 ω f D hb hL x hx s l => ?_⟩
  obtain ⟨hint, hle⟩ := hK ι κ T p hA hθ0 (fun I => (ω I).1) (fun I => (ω I).2) f hb hL hx s l
  set G := (Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w).tilted
    fun σ => replicaEnergy p θ ω σ + x * ∑ i, ∏ m, f m (σ i m) with hG
  have hmeas : Measurable fun σ : ι → κ → ℝ => σ s l :=
    (measurable_pi_apply l).comp (measurable_pi_apply s)
  have hsq : ∀ σ : ι → κ → ℝ, (σ s l) ^ 2 ≤ 2 * exp (1 * |σ s l|) := fun σ => by
    have := Real.quadratic_le_exp_of_nonneg (abs_nonneg (σ s l))
    rw [sq_abs] at this
    rw [one_mul]
    nlinarith [abs_nonneg (σ s l)]
  have hi2 : Integrable (fun σ : ι → κ → ℝ => σ s l ^ 2) G :=
    (hint.const_mul 2).mono' (hmeas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun σ => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq σ)
  refine ⟨(memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).2 hi2, ?_⟩
  have hbound : ∫ σ, σ s l ^ 2 ∂G ≤ 2 * ∫ σ, exp (1 * |σ s l|) ∂G := by
    rw [← integral_const_mul]
    exact integral_mono hi2 (hint.const_mul 2) hsq
  have hle' : ∫ σ, exp (1 * |σ s l|) ∂G ≤ K * exp (K * (A * (∑ I with s ∈ I.val, ((ω I).1 : ℝ)) +
      x * D ^ Fintype.card κ)) := hle
  have hL0 : 0 ≤ A * (∑ I with s ∈ I.val, ((ω I).1 : ℝ)) + x * D ^ Fintype.card κ := by
    have := pow_card_nonneg_of_abs_le hb
    positivity
  calc ∫ σ, σ s l ^ 2 ∂G ≤ 2 * (K * exp (K * (A * (∑ I with s ∈ I.val, ((ω I).1 : ℝ)) +
        x * D ^ Fintype.card κ))) := hbound.trans (by linarith)
    _ ≤ _ := by
        have h1 : exp (K * (A * (∑ I with s ∈ I.val, ((ω I).1 : ℝ)) + x * D ^ Fintype.card κ)) ≤
            exp (2 * K * (A * (∑ I with s ∈ I.val, ((ω I).1 : ℝ)) +
              x * D ^ Fintype.card κ)) := exp_le_exp.2 (by nlinarith)
        nlinarith

end SpinGlasses

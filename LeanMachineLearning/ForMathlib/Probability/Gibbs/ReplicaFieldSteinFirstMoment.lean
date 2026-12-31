/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionStein
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaFieldStein
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiUnique
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiFinMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianCoord
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaDiffStein

/-!
# Gaussian integration by parts for a first moment of a Gibbs average

Let `ν_ω = μ.tilted (E ω)` be a Gibbs law whose energy `E ω a` moves along a Gaussian coordinate
with slope `b(a) v₁(ω, a)` (the speed `v₁` moving at slope `b v₂`). Stein's lemma in that
coordinate gives, for a one-replica observable `β v₁`,
`𝔼[c ⟨β v₁⟩] = 𝔼[⟨β b (v₂ + v₁²)⟩ - ⟨β v₁⟩⟨b v₁⟩]`
(`ProbabilityTheory.IsStdGaussianCoord.integral_mul_integral_tilted_mul`), and in a coordinate `d`
of the base law, the replica-free analogue
`⟨d β v₁⟩ = ⟨β b (v₂ + v₁²)⟩` (`IsStdGaussianCoord.integral_tilted_mul_mul`).

## Main declarations

* `ProbabilityTheory.integral_integral_coord_sum_tilted_eq`: for a speed
  `h = ∑_j β_j c_j + β_d d` that is a combination of quenched coordinates `c_j` and one base
  coordinate `d`, with zero covariance of the field and its speed
  (`∑_j b_j β_j + b_d β_d = 0`), `𝔼 ⟨h v₁⟩ = - 𝔼 ⟨(∑_j β_j(τ¹) b_j(τ²)) v₁(τ¹) v₁(τ²)⟩`, the
  right-hand side being a two-replica average; and the integrability of `ω ↦ ⟨h v₁⟩`.
  The same-replica terms cancel exactly, with no heuristic principle.
* `ProbabilityTheory.integral_integral_coord_sum_tilted_mul_comp_log_eq`: the same with a factor
  `g(log Z)`, where `Z` is the partition function. The right-hand side has the factor
  `(g' - g)(log Z)`. The theorem above is the case `g = 1`.
-/

@[expose] public section

open MeasureTheory Function Finset

namespace ProbabilityTheory

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- **Stein in a quenched coordinate, with a function of the free energy.** Let `c` be a standard
Gaussian coordinate of the disorder, along whose lines the energy has slope `b v₁` and the speed
`v₁` has slope `b v₂`. Then `𝔼[c ⟨β v₁⟩ g(log Z)]` equals
`𝔼[⟨β b (v₂ + v₁²)⟩ g(log Z) + ⟨β v₁⟩ ⟨b v₁⟩ (g' - g)(log Z)]`, and both sides are
integrable. -/
theorem IsStdGaussianCoord.integral_mul_integral_tilted_field_mul_comp_log {μ : Measure α}
    [NeZero μ] {P : Measure Ω} {c : Ω → ℝ} {upd : Ω → ℝ → Ω} (hP : IsStdGaussianCoord P c upd)
    (hupd : ∀ ω, upd ω (c ω) = ω) {E v₁ v₂ : Ω → α → ℝ} {b β : α → ℝ}
    (hE : Measurable (uncurry E)) (hv₁ : Measurable (uncurry v₁)) (hv₂ : Measurable (uncurry v₂))
    (hb : Measurable b) (hβ : Measurable β)
    (hexp : ∀ ω, Integrable (fun a => Real.exp (E ω a)) μ) {D₁ D₂ Bb Bβ : ℝ}
    (hv₁b : ∀ ω a, |v₁ ω a| ≤ D₁) (hv₂b : ∀ ω a, |v₂ ω a| ≤ D₂) (hbb : ∀ a, |b a| ≤ Bb)
    (hββ : ∀ a, |β a| ≤ Bβ)
    (hEd : ∀ ω a r, HasDerivAt (fun q => E (upd ω q) a) (b a * v₁ (upd ω r) a) r)
    (hv₁d : ∀ ω a r, HasDerivAt (fun q => v₁ (upd ω q) a) (b a * v₂ (upd ω r) a) r)
    {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hcg : Integrable (fun ω => c ω * g (Real.log (∫ a, Real.exp (E ω a) ∂μ))) P)
    (hgi : Integrable (fun ω => g (Real.log (∫ a, Real.exp (E ω a) ∂μ))) P)
    (hg' : Integrable (fun ω => deriv g (Real.log (∫ a, Real.exp (E ω a) ∂μ))) P) :
    Integrable (fun ω => c ω * ((∫ a, β a * v₁ ω a ∂μ.tilted (E ω)) *
        g (Real.log (∫ a, Real.exp (E ω a) ∂μ)))) P ∧
    Integrable (fun ω => (∫ a, β a * b a * (v₂ ω a + v₁ ω a * v₁ ω a) ∂μ.tilted (E ω)) *
          g (Real.log (∫ a, Real.exp (E ω a) ∂μ)) +
        (∫ a, β a * v₁ ω a ∂μ.tilted (E ω)) * (∫ a, b a * v₁ ω a ∂μ.tilted (E ω)) *
          (deriv g (Real.log (∫ a, Real.exp (E ω a) ∂μ)) -
            g (Real.log (∫ a, Real.exp (E ω a) ∂μ)))) P ∧
    ∫ ω, c ω * ((∫ a, β a * v₁ ω a ∂μ.tilted (E ω)) *
        g (Real.log (∫ a, Real.exp (E ω a) ∂μ))) ∂P =
      ∫ ω, ((∫ a, β a * b a * (v₂ ω a + v₁ ω a * v₁ ω a) ∂μ.tilted (E ω)) *
          g (Real.log (∫ a, Real.exp (E ω a) ∂μ)) +
        (∫ a, β a * v₁ ω a ∂μ.tilted (E ω)) * (∫ a, b a * v₁ ω a ∂μ.tilted (E ω)) *
          (deriv g (Real.log (∫ a, Real.exp (E ω a) ∂μ)) -
            g (Real.log (∫ a, Real.exp (E ω a) ∂μ)))) ∂P := by
  have h := hP.integral_mul_integral_tilted_mul_comp_log (μ := μ) hupd hE
    (E' := fun ω a => b a * v₁ ω a) (h := fun ω a => β a * v₁ ω a)
    (h' := fun ω a => β a * (b a * v₂ ω a)) (by fun_prop) (by fun_prop) (by fun_prop) hexp
    (fun ω a => abs_mul_le_mul_of_abs_le (hbb a) (hv₁b ω a))
    (fun ω a => abs_mul_le_mul_of_abs_le (hββ a) (hv₁b ω a))
    (fun ω a => abs_mul_le_mul_of_abs_le (hββ a) (abs_mul_le_mul_of_abs_le (hbb a) (hv₂b ω a)))
    hEd (fun ω a r => (hv₁d ω a r).const_mul (β a)) hg hcg hgi hg'
  have e (ω : Ω) (a : α) : β a * (b a * v₂ ω a) + β a * v₁ ω a * (b a * v₁ ω a) =
      β a * b a * (v₂ ω a + v₁ ω a * v₁ ω a) := by ring
  simpa only [e] using h

/-- **Stein in a quenched coordinate, first moment.** Let `c` be a standard Gaussian coordinate
of the disorder `P` along the lines `upd ω ·`, along which the energy has slope `b v₁` and the speed
`v₁` has slope `b v₂`. Then `𝔼[c ⟨β v₁⟩] = 𝔼[⟨β b (v₂ + v₁²)⟩ - ⟨β v₁⟩ ⟨b v₁⟩]`. This is the case
`g = 1` of `integral_mul_integral_tilted_mul_comp_log`. -/
theorem IsStdGaussianCoord.integral_mul_integral_tilted_mul {μ : Measure α} [NeZero μ]
    {P : Measure Ω} [IsFiniteMeasure P] {c : Ω → ℝ} {upd : Ω → ℝ → Ω}
    (hP : IsStdGaussianCoord P c upd) (hc : Integrable c P) (hupd : ∀ ω, upd ω (c ω) = ω)
    {E v₁ v₂ : Ω → α → ℝ} {b β : α → ℝ} (hE : Measurable (uncurry E))
    (hv₁ : Measurable (uncurry v₁)) (hv₂ : Measurable (uncurry v₂)) (hb : Measurable b)
    (hβ : Measurable β) (hexp : ∀ ω, Integrable (fun a => Real.exp (E ω a)) μ) {D₁ D₂ Bb Bβ : ℝ}
    (hv₁b : ∀ ω a, |v₁ ω a| ≤ D₁) (hv₂b : ∀ ω a, |v₂ ω a| ≤ D₂) (hbb : ∀ a, |b a| ≤ Bb)
    (hββ : ∀ a, |β a| ≤ Bβ)
    (hEd : ∀ ω a r, HasDerivAt (fun q => E (upd ω q) a) (b a * v₁ (upd ω r) a) r)
    (hv₁d : ∀ ω a r, HasDerivAt (fun q => v₁ (upd ω q) a) (b a * v₂ (upd ω r) a) r) :
    ∫ ω, c ω * ∫ a, β a * v₁ ω a ∂μ.tilted (E ω) ∂P =
      ∫ ω, ((∫ a, β a * b a * (v₂ ω a + v₁ ω a * v₁ ω a) ∂μ.tilted (E ω)) -
        (∫ a, β a * v₁ ω a ∂μ.tilted (E ω)) * ∫ a, b a * v₁ ω a ∂μ.tilted (E ω)) ∂P := by
  have h := hP.integral_mul_integral_tilted_field_mul_comp_log hupd hE hv₁ hv₂ hb hβ hexp hv₁b
    hv₂b hbb hββ hEd hv₁d (g := fun _ => 1) (differentiable_const 1) (by simpa using hc)
    (integrable_const 1) (by simp)
  simpa [← sub_eq_add_neg] using h.2.2

/-- **Stein in a base coordinate, first moment.** Let `d` be a standard Gaussian coordinate of the
base law `μ`, along whose lines the energy has slope `b v₁` and the speed `v₁` has slope `b v₂`,
and `β` is constant along them. Then `⟨d β v₁⟩ = ⟨β b (v₂ + v₁²)⟩`. -/
theorem IsStdGaussianCoord.integral_tilted_mul_mul {μ : Measure α} [IsFiniteMeasure μ]
    {d : α → ℝ} {upd : α → ℝ → α} (hμ : IsStdGaussianCoord μ d upd) (hd : Integrable d μ)
    (hupd : ∀ a, upd a (d a) = a) {E v₁ v₂ b β : α → ℝ} (hE : Measurable E)
    (hv₁ : Measurable v₁) (hv₂ : Measurable v₂) (hb : Measurable b) (hβ : Measurable β)
    {B D₁ D₂ Bb Bβ : ℝ} (hEb : ∀ a, E a ≤ B) (hv₁b : ∀ a, |v₁ a| ≤ D₁)
    (hv₂b : ∀ a, |v₂ a| ≤ D₂) (hbb : ∀ a, |b a| ≤ Bb) (hββ : ∀ a, |β a| ≤ Bβ)
    (hEd : ∀ a, HasDerivAt (fun τ => E (upd a τ)) (b a * v₁ a) (d a))
    (hv₁d : ∀ a, HasDerivAt (fun τ => v₁ (upd a τ)) (b a * v₂ a) (d a))
    (hβ_upd : ∀ a τ, β (upd a τ) = β a) :
    ∫ a, d a * (β a * v₁ a) ∂μ.tilted E =
      ∫ a, β a * b a * (v₂ a + v₁ a * v₁ a) ∂μ.tilted E := by
  have hmul {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y :=
    abs_mul_le_mul_of_abs_le hx hy
  have h := hμ.integral_pi_tilted_mul_eq (J := Unit) hd hupd hE (E' := fun a => b a * v₁ a)
    (hb.mul hv₁) hEb (D := Bb * D₁) (fun a => hmul (hbb a) (hv₁b a)) hEd ()
    (Φ := fun σ => β (σ ()) * v₁ (σ ())) (Φ' := fun σ => β (σ ()) * (b (σ ()) * v₂ (σ ())))
    (by fun_prop) (by fun_prop) (C := Bβ * D₁) (C' := Bβ * (Bb * D₂))
    (fun σ => hmul (hββ _) (hv₁b _)) (fun σ => hmul (hββ _) (hmul (hbb _) (hv₂b _)))
    (fun σ => by
      simp only [update_self, hβ_upd]
      exact (hv₁d (σ ())).const_mul (β (σ ())))
  rcases eq_zero_or_neZero μ with rfl | _
  · simp
  have hL := integral_pi_unique (ι := Unit) (μ.tilted E) (fun a => d a * (β a * v₁ a))
  have hR := integral_pi_unique (ι := Unit) (μ.tilted E)
    (fun a => β a * (b a * v₂ a) + β a * v₁ a * (b a * v₁ a))
  refine (hL.symm.trans h).trans (hR.trans (integral_congr_ae (ae_of_all _ fun a => ?_)))
  ring

/-- The average of a speed `(∑ j, β j x j + βd d) v`, for bounded `β j`, `βd` and `v`. -/
private theorem integral_coord_sum_mul_eq {ι : Type*} [Fintype ι] {ν : Measure α}
    [IsFiniteMeasure ν] (x : ι → ℝ) {β : ι → α → ℝ} {βd d v : α → ℝ} (hβ : ∀ j, Measurable (β j))
    (hv : Measurable v) {Bβ D : ℝ} (hββ : ∀ j a, |β j a| ≤ Bβ) (hvb : ∀ a, |v a| ≤ D)
    (hd : Integrable (fun a => d a * (βd a * v a)) ν) :
    ∫ a, (∑ j, β j a * x j + βd a * d a) * v a ∂ν =
      (∑ j, x j * ∫ a, β j a * v a ∂ν) + ∫ a, d a * (βd a * v a) ∂ν := by
  have hi (j : ι) : Integrable (fun a => x j * (β j a * v a)) ν :=
    (integrable_of_measurable_bound ((hβ j).mul hv)
      fun a => abs_mul_le_mul_of_abs_le (hββ j a) (hvb a)).const_mul _
  have e (a : α) : (∑ j, β j a * x j + βd a * d a) * v a =
      (∑ j, x j * (β j a * v a)) + d a * (βd a * v a) := by
    rw [add_mul, Finset.sum_mul]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => by ring) (by ring)
  simp only [e]
  rw [integral_add (integrable_finsetSum _ fun j _ => hi j) hd,
    integral_finsetSum _ fun j _ => hi j]
  simp only [integral_const_mul]

/-- The same-replica terms cancel if the field and its speed are uncorrelated. -/
private theorem sum_integral_mul_add_integral_mul_eq_zero {ι : Type*} [Fintype ι] {ν : Measure α}
    [IsFiniteMeasure ν] {b β : ι → α → ℝ} {bd βd w : α → ℝ} (hb : ∀ j, Measurable (b j))
    (hβ : ∀ j, Measurable (β j)) (hbd : Measurable bd) (hβd : Measurable βd) (hw : Measurable w)
    {Bb Bβ D : ℝ} (hbb : ∀ j a, |b j a| ≤ Bb) (hββ : ∀ j a, |β j a| ≤ Bβ)
    (hbdb : ∀ a, |bd a| ≤ Bb) (hβdb : ∀ a, |βd a| ≤ Bβ) (hwb : ∀ a, |w a| ≤ D)
    (hcancel : ∀ a, ∑ j, b j a * β j a + bd a * βd a = 0) :
    (∑ j, ∫ a, β j a * b j a * w a ∂ν) + ∫ a, βd a * bd a * w a ∂ν = 0 := by
  have hi {f h : α → ℝ} (hf : Measurable f) (hh : Measurable h) (hfb : ∀ a, |f a| ≤ Bβ)
      (hhb : ∀ a, |h a| ≤ Bb) : Integrable (fun a => f a * h a * w a) ν :=
    integrable_of_measurable_bound ((hf.mul hh).mul hw) fun a =>
      abs_mul_le_mul_of_abs_le (abs_mul_le_mul_of_abs_le (hfb a) (hhb a)) (hwb a)
  rw [← integral_finsetSum _ fun j _ => hi (hβ j) (hb j) (hββ j) (hbb j),
    ← integral_add (integrable_finsetSum _ fun j _ => hi (hβ j) (hb j) (hββ j) (hbb j))
      (hi hβd hbd hβdb hbdb)]
  refine (integral_congr_ae (ae_of_all _ fun a => ?_)).trans (integral_zero _ _)
  have h := hcancel a
  simp only [mul_comm (b _ a), mul_comm (bd a)] at h
  simp only [← Finset.sum_mul, ← add_mul, h, zero_mul]

/-- The average of `(∑ j, β j (τ 0) b j (τ 1)) v(τ 0) v(τ 1)` for two independent replicas. -/
private theorem integral_pi_fin_two_sum_mul_eq {ι : Type*} [Fintype ι] {ν : Measure α}
    [IsFiniteMeasure ν] {b β : ι → α → ℝ} {v : α → ℝ} (hb : ∀ j, Measurable (b j))
    (hβ : ∀ j, Measurable (β j)) (hv : Measurable v) {Bb Bβ D : ℝ} (hbb : ∀ j a, |b j a| ≤ Bb)
    (hββ : ∀ j a, |β j a| ≤ Bβ) (hvb : ∀ a, |v a| ≤ D) :
    ∫ τ : Fin 2 → α, (∑ j, β j (τ 0) * b j (τ 1)) * (v (τ 0) * v (τ 1))
        ∂(Measure.pi fun _ : Fin 2 => ν) =
      ∑ j, (∫ a, β j a * v a ∂ν) * ∫ a, b j a * v a ∂ν := by
  have e (τ : Fin 2 → α) : (∑ j, β j (τ 0) * b j (τ 1)) * (v (τ 0) * v (τ 1)) =
      ∑ j, (β j (τ 0) * v (τ 0)) * (b j (τ 1) * v (τ 1)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun j _ => integrable_of_measurable_bound
    (M := Bβ * D * (Bb * D)) (by fun_prop) fun τ => abs_mul_le_mul_of_abs_le
      (abs_mul_le_mul_of_abs_le (hββ j _) (hvb _)) (abs_mul_le_mul_of_abs_le (hbb j _) (hvb _))]
  exact Finset.sum_congr rfl fun j _ =>
    integral_pi_fin_two_mul_fun ν (fun a => β j a * v a) (fun a => b j a * v a)

/-- **First moment of a Gibbs average whose speed is moved by Gaussian coordinates, with a function
of the free energy.** The speed is `h(ω, a) = ∑_j β_j(a) c_j(ω) + β_d(a) d(a)`, a combination of
standard Gaussian coordinates `c_j` of the disorder (along which the energy has slope `b_j v₁`) and
one standard Gaussian coordinate `d` of the base law (slope `b_d v₁`). If the field and its speed
are uncorrelated, `∑_j b_j β_j + b_d β_d = 0`, and if `c_j g(log Z)`, `g(log Z)` and `g'(log Z)`
are integrable, then `ω ↦ ⟨h v₁⟩_ω g(log Z_ω)` is integrable, with the integral
`𝔼[⟨(∑_j β_j(τ¹) b_j(τ²)) v₁(τ¹) v₁(τ²)⟩ (g' - g)(log Z)]`. The average on the right is over
independent replicas `τ¹, τ²` of `μ.tilted (E ω)`. -/
theorem integral_integral_coord_sum_tilted_mul_comp_log_eq {ι : Type*} [Fintype ι]
    {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ] {P : Measure Ω} {c : ι → Ω → ℝ}
    {upd : ι → Ω → ℝ → Ω} (hP : ∀ j, IsStdGaussianCoord P (c j) (upd j))
    (hupd : ∀ j ω, upd j ω (c j ω) = ω) {d : α → ℝ}
    {updb : α → ℝ → α} (hμ : IsStdGaussianCoord μ d updb) (hd : Integrable d μ)
    (hupdb : ∀ a, updb a (d a) = a) {E v₁ v₂ : Ω → α → ℝ} {b β : ι → α → ℝ} {bd βd : α → ℝ}
    (hE : Measurable (uncurry E)) (hv₁ : Measurable (uncurry v₁))
    (hv₂ : Measurable (uncurry v₂)) (hb : ∀ j, Measurable (b j)) (hβ : ∀ j, Measurable (β j))
    (hbd : Measurable bd) (hβd : Measurable βd) (hEb : ∀ ω, ∃ B, ∀ a, E ω a ≤ B)
    {D₁ D₂ Bb Bβ : ℝ} (hv₁b : ∀ ω a, |v₁ ω a| ≤ D₁) (hv₂b : ∀ ω a, |v₂ ω a| ≤ D₂)
    (hbb : ∀ j a, |b j a| ≤ Bb) (hββ : ∀ j a, |β j a| ≤ Bβ) (hbdb : ∀ a, |bd a| ≤ Bb)
    (hβdb : ∀ a, |βd a| ≤ Bβ)
    (hEd : ∀ j ω a r, HasDerivAt (fun q => E (upd j ω q) a) (b j a * v₁ (upd j ω r) a) r)
    (hv₁d : ∀ j ω a r, HasDerivAt (fun q => v₁ (upd j ω q) a) (b j a * v₂ (upd j ω r) a) r)
    (hEd' : ∀ ω a, HasDerivAt (fun τ => E ω (updb a τ)) (bd a * v₁ ω a) (d a))
    (hv₁d' : ∀ ω a, HasDerivAt (fun τ => v₁ ω (updb a τ)) (bd a * v₂ ω a) (d a))
    (hβd_upd : ∀ a τ, βd (updb a τ) = βd a)
    (hcancel : ∀ a, ∑ j, b j a * β j a + bd a * βd a = 0)
    {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hcg : ∀ j, Integrable (fun ω => c j ω * g (Real.log (∫ a, Real.exp (E ω a) ∂μ))) P)
    (hgi : Integrable (fun ω => g (Real.log (∫ a, Real.exp (E ω a) ∂μ))) P)
    (hg' : Integrable (fun ω => deriv g (Real.log (∫ a, Real.exp (E ω a) ∂μ))) P) :
    Integrable (fun ω => (∫ a, (∑ j, β j a * c j ω + βd a * d a) * v₁ ω a ∂μ.tilted (E ω)) *
      g (Real.log (∫ a, Real.exp (E ω a) ∂μ))) P ∧
    ∫ ω, (∫ a, (∑ j, β j a * c j ω + βd a * d a) * v₁ ω a ∂μ.tilted (E ω)) *
        g (Real.log (∫ a, Real.exp (E ω a) ∂μ)) ∂P =
      ∫ ω, (∫ τ : Fin 2 → α, (∑ j, β j (τ 0) * b j (τ 1)) * (v₁ ω (τ 0) * v₁ ω (τ 1))
          ∂(Measure.pi fun _ : Fin 2 => μ.tilted (E ω))) *
        (deriv g (Real.log (∫ a, Real.exp (E ω a) ∂μ)) -
          g (Real.log (∫ a, Real.exp (E ω a) ∂μ))) ∂P := by
  have hexp (ω : Ω) : Integrable (fun a => Real.exp (E ω a)) μ :=
    integrable_exp_of_ae_le hE.of_uncurry_left.aemeasurable (ae_of_all _ (hEb ω).choose_spec)
  have hν (ω : Ω) : IsProbabilityMeasure (μ.tilted (E ω)) := isProbabilityMeasure_tilted (hexp ω)
  have hwb (ω : Ω) (a : α) : |v₂ ω a + v₁ ω a * v₁ ω a| ≤ D₂ + D₁ * D₁ :=
    (abs_add_le _ _).trans (add_le_add (hv₂b ω a)
      (abs_mul_le_mul_of_abs_le (hv₁b ω a) (hv₁b ω a)))
  have hpt (ω : Ω) : ∫ a, (∑ j, β j a * c j ω + βd a * d a) * v₁ ω a ∂μ.tilted (E ω) =
      (∑ j, c j ω * ∫ a, β j a * v₁ ω a ∂μ.tilted (E ω)) +
        ∫ a, βd a * bd a * (v₂ ω a + v₁ ω a * v₁ ω a) ∂μ.tilted (E ω) := by
    obtain ⟨B, hB⟩ := hEb ω
    rw [integral_coord_sum_mul_eq (ν := μ.tilted (E ω)) (fun j => c j ω) hβ hv₁.of_uncurry_left hββ
      (hv₁b ω) (integrable_tilted_of_ae_le hE.of_uncurry_left.aemeasurable (ae_of_all _ hB)
        (hd.mul_bdd (hβd.mul hv₁.of_uncurry_left).aestronglyMeasurable (ae_of_all _ fun a =>
          abs_mul_le_mul_of_abs_le (hβdb a) (hv₁b ω a)))),
      hμ.integral_tilted_mul_mul hd hupdb hE.of_uncurry_left hv₁.of_uncurry_left
        hv₂.of_uncurry_left hbd hβd hB (hv₁b ω) (hv₂b ω) hbdb hβdb (hEd' ω) (hv₁d' ω) hβd_upd]
  have hst (j : ι) := (hP j).integral_mul_integral_tilted_field_mul_comp_log (hupd j) hE hv₁ hv₂
    (hb j) (hβ j) hexp hv₁b hv₂b (hbb j) (hββ j) (hEd j) (hv₁d j) hg (hcg j) hgi hg'
  have hi2 := hgi.bdd_mul (f := fun ω =>
      ∫ a, βd a * bd a * (v₂ ω a + v₁ ω a * v₁ ω a) ∂μ.tilted (E ω))
    (measurable_integral_tilted_dep hE (Y := fun ω a =>
      βd a * bd a * (v₂ ω a + v₁ ω a * v₁ ω a)) (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun ω => abs_integral_le_of_forall_abs_le _ fun a => abs_mul_le_mul_of_abs_le
      (abs_mul_le_mul_of_abs_le (hβdb a) (hbdb a)) (hwb ω a))
  have hpt' (ω : Ω) := (congrArg (· * g (Real.log (∫ a, Real.exp (E ω a) ∂μ))) (hpt ω)).trans
    ((add_mul _ _ _).trans (congrArg (· + _) ((Finset.sum_mul _ _ _).trans
      (Finset.sum_congr rfl fun j _ => mul_assoc _ _ _))))
  simp only [hpt']
  refine ⟨(integrable_finsetSum _ fun j _ => (hst j).1).add hi2, ?_⟩
  have hsum := (integral_finsetSum Finset.univ fun j _ => (hst j).1).trans
    ((Finset.sum_congr rfl fun j _ => (hst j).2.2).trans
      (integral_finsetSum Finset.univ fun j _ => (hst j).2.1).symm)
  rw [integral_add (integrable_finsetSum _ fun j _ => (hst j).1) hi2, hsum,
    ← integral_add (integrable_finsetSum _ fun j _ => (hst j).2.1) hi2]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have h0 := sum_integral_mul_add_integral_mul_eq_zero (ν := μ.tilted (E ω)) hb hβ hbd hβd
    (w := fun a => v₂ ω a + v₁ ω a * v₁ ω a)
    (hv₂.of_uncurry_left.add (hv₁.of_uncurry_left.mul hv₁.of_uncurry_left)) hbb hββ hbdb hβdb
    (hwb ω) hcancel
  beta_reduce
  rw [integral_pi_fin_two_sum_mul_eq hb hβ hv₁.of_uncurry_left hbb hββ (hv₁b ω),
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  linear_combination g (Real.log (∫ a, Real.exp (E ω a) ∂μ)) * h0

/-- **First moment of a Gibbs average whose speed is moved by Gaussian coordinates.** The case
`g = 1` of `integral_integral_coord_sum_tilted_mul_comp_log_eq`: for integrable coordinates `c_j`,
`ω ↦ ⟨h v₁⟩_ω` is integrable and
`𝔼 ⟨h v₁⟩ = - 𝔼 ⟨(∑_j β_j(τ¹) b_j(τ²)) v₁(τ¹) v₁(τ²)⟩`, the average of independent replicas
`τ¹, τ²` of `μ.tilted (E ω)`. -/
theorem integral_integral_coord_sum_tilted_eq {ι : Type*} [Fintype ι] {μ : Measure α}
    [IsFiniteMeasure μ] [NeZero μ] {P : Measure Ω} [IsFiniteMeasure P] {c : ι → Ω → ℝ}
    {upd : ι → Ω → ℝ → Ω} (hP : ∀ j, IsStdGaussianCoord P (c j) (upd j))
    (hc : ∀ j, Integrable (c j) P) (hupd : ∀ j ω, upd j ω (c j ω) = ω) {d : α → ℝ}
    {updb : α → ℝ → α} (hμ : IsStdGaussianCoord μ d updb) (hd : Integrable d μ)
    (hupdb : ∀ a, updb a (d a) = a) {E v₁ v₂ : Ω → α → ℝ} {b β : ι → α → ℝ} {bd βd : α → ℝ}
    (hE : Measurable (uncurry E)) (hv₁ : Measurable (uncurry v₁))
    (hv₂ : Measurable (uncurry v₂)) (hb : ∀ j, Measurable (b j)) (hβ : ∀ j, Measurable (β j))
    (hbd : Measurable bd) (hβd : Measurable βd)
    (hEb : ∀ ω, ∃ B, ∀ a, E ω a ≤ B)
    {D₁ D₂ Bb Bβ : ℝ} (hv₁b : ∀ ω a, |v₁ ω a| ≤ D₁) (hv₂b : ∀ ω a, |v₂ ω a| ≤ D₂)
    (hbb : ∀ j a, |b j a| ≤ Bb) (hββ : ∀ j a, |β j a| ≤ Bβ) (hbdb : ∀ a, |bd a| ≤ Bb)
    (hβdb : ∀ a, |βd a| ≤ Bβ)
    (hEd : ∀ j ω a r, HasDerivAt (fun q => E (upd j ω q) a) (b j a * v₁ (upd j ω r) a) r)
    (hv₁d : ∀ j ω a r, HasDerivAt (fun q => v₁ (upd j ω q) a) (b j a * v₂ (upd j ω r) a) r)
    (hEd' : ∀ ω a, HasDerivAt (fun τ => E ω (updb a τ)) (bd a * v₁ ω a) (d a))
    (hv₁d' : ∀ ω a, HasDerivAt (fun τ => v₁ ω (updb a τ)) (bd a * v₂ ω a) (d a))
    (hβd_upd : ∀ a τ, βd (updb a τ) = βd a)
    (hcancel : ∀ a, ∑ j, b j a * β j a + bd a * βd a = 0) :
    Integrable (fun ω => ∫ a, (∑ j, β j a * c j ω + βd a * d a) * v₁ ω a ∂μ.tilted (E ω)) P ∧
    ∫ ω, ∫ a, (∑ j, β j a * c j ω + βd a * d a) * v₁ ω a ∂μ.tilted (E ω) ∂P =
      -∫ ω, ∫ τ : Fin 2 → α, (∑ j, β j (τ 0) * b j (τ 1)) * (v₁ ω (τ 0) * v₁ ω (τ 1))
        ∂(Measure.pi fun _ : Fin 2 => μ.tilted (E ω)) ∂P := by
  have h := integral_integral_coord_sum_tilted_mul_comp_log_eq hP hupd hμ hd hupdb hE hv₁ hv₂ hb
    hβ hbd hβd hEb hv₁b hv₂b hbb hββ hbdb hβdb hEd hv₁d hEd' hv₁d' hβd_upd hcancel
    (g := fun _ => 1) (differentiable_const 1) (fun j => by simpa using hc j)
    (integrable_const 1) (by simp)
  simpa [integral_neg] using h

end ProbabilityTheory

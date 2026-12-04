/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.UniqueMaximizerEnvelope
public import LeanMachineLearning.ForMathlib.Analysis.Convex.DerivConvergence
public import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.GaussianTiltedFreeEnergy
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurieWeiss.Maximizers
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurieWeiss.Pressure

/-!
# The pressure of the Curie--Weiss model is differentiable in the field

At a field `h` for which `φ t = β t² / 2 + h t + binEntropy ((1 + t) / 2)` has a unique maximizer
`m` on `[-1, 1]`, the limiting pressure `Φ h = sup_{[-1, 1]} φ` is differentiable in the field
with derivative `m` (the envelope theorem). Since the finite-volume pressures are convex in the
field, their derivatives, the Gibbs averages of the magnetization per spin, converge to `m`
(Krzakala and Zdeborova, Chapter 1, (1.12)). This gives a second proof of the law of large
numbers for the magnetization, independent of the Gibbs mass estimates of `Concentration.lean`.

## Main declarations

* `SpinGlasses.hasDerivAt_sSup_sq_add_binEntropy`: `Φ' h = m` at a unique maximizer.
* `SpinGlasses.convexOn_inv_card_mul_log_sum_exp_sq_add`: convexity in the field.
* `SpinGlasses.hasDerivAt_inv_card_mul_log_sum_exp_sq_add`: derivative in the field, the Gibbs
  average of the magnetization per spin.
* `SpinGlasses.tendsto_gibbs_mean_magnetization`: the Gibbs mean magnetization tends to `m`.
-/

@[expose] public section

open Finset Filter Topology Set

namespace SpinGlasses

/-- **Differentiability of the limiting pressure in the field** (envelope theorem): if `m` is the
unique maximizer of `φ t = β t² / 2 + h t + binEntropy ((1 + t) / 2)` on `[-1, 1]`, then
`h ↦ sup_{[-1, 1]} φ` has derivative `m` at `h`. -/
theorem hasDerivAt_sSup_sq_add_binEntropy {β h m : ℝ} (hm : m ∈ Icc (-1 : ℝ) 1)
    (hmax : IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2))
      (Icc (-1 : ℝ) 1) m)
    (huniq : ∀ t ∈ Icc (-1 : ℝ) 1,
      IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2))
        (Icc (-1 : ℝ) 1) t → t = m) :
    HasDerivAt (fun h' : ℝ => sSup ((fun t : ℝ => β * t ^ 2 / 2 + h' * t +
      Real.binEntropy ((1 + t) / 2)) '' Icc (-1 : ℝ) 1)) m h := by
  have hfun : ∀ h' : ℝ, (fun t : ℝ => β * t ^ 2 / 2 + h' * t + Real.binEntropy ((1 + t) / 2)) =
      fun t => (β * t ^ 2 / 2 + Real.binEntropy ((1 + t) / 2)) + h' * id t := fun h' => by
    funext t; simp only [id]; ring
  simp only [hfun] at hmax huniq ⊢
  exact hasDerivAt_sSup_image_add_mul_of_unique_isMaxOn isCompact_Icc
    (by fun_prop) (by fun_prop) hm hmax huniq

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Convexity of the finite-volume pressure in the field.** -/
theorem convexOn_inv_card_mul_log_sum_exp_sq_add (β : ℝ) :
    ConvexOn ℝ Set.univ (fun h : ℝ => (Fintype.card ι : ℝ)⁻¹ * Real.log (∑ σ : ι → ℤˣ,
      Real.exp (β / (2 * Fintype.card ι) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
        h * ∑ i, ((σ i : ℤ) : ℝ)))) := by
  have hc : (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have := (convexOn_log_sum_exp_add_mul
    (fun σ : ι → ℤˣ => β / (2 * Fintype.card ι) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2)
    (fun σ : ι → ℤˣ => ∑ i, ((σ i : ℤ) : ℝ))).smul hc
  simpa only [smul_eq_mul] using this

/-- **Derivative of the finite-volume pressure in the field**: the Gibbs average of the
magnetization per spin. -/
theorem hasDerivAt_inv_card_mul_log_sum_exp_sq_add (β h : ℝ) :
    HasDerivAt (fun h' : ℝ => (Fintype.card ι : ℝ)⁻¹ * Real.log (∑ σ : ι → ℤˣ,
      Real.exp (β / (2 * Fintype.card ι) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
        h' * ∑ i, ((σ i : ℤ) : ℝ))))
      ((∑ σ : ι → ℤˣ, Real.exp (β / (2 * Fintype.card ι) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
        h * ∑ i, ((σ i : ℤ) : ℝ)) * ((∑ i, ((σ i : ℤ) : ℝ)) / Fintype.card ι)) /
        ∑ σ : ι → ℤˣ, Real.exp (β / (2 * Fintype.card ι) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
          h * ∑ i, ((σ i : ℤ) : ℝ))) h := by
  set E : (ι → ℤˣ) → ℝ := fun σ => ∑ i, ((σ i : ℤ) : ℝ) with hE
  have hS : HasDerivAt (fun h' : ℝ => ∑ σ : ι → ℤˣ,
      Real.exp (β / (2 * Fintype.card ι) * E σ ^ 2 + h' * E σ))
      (∑ σ : ι → ℤˣ, Real.exp (β / (2 * Fintype.card ι) * E σ ^ 2 + h * E σ) * E σ) h :=
    HasDerivAt.fun_sum fun σ _ => by
      simpa using (((hasDerivAt_id' h).mul_const (E σ)).const_add
        (β / (2 * Fintype.card ι) * E σ ^ 2)).exp
  have hpos : 0 < ∑ σ : ι → ℤˣ, Real.exp (β / (2 * Fintype.card ι) * E σ ^ 2 + h * E σ) :=
    Finset.sum_pos (fun σ _ => Real.exp_pos _) univ_nonempty
  convert (hS.log hpos.ne').const_mul ((Fintype.card ι : ℝ)⁻¹) using 1
  have hsum : ∑ σ : ι → ℤˣ, Real.exp (β / (2 * Fintype.card ι) * E σ ^ 2 + h * E σ) *
      (E σ / Fintype.card ι) = (Fintype.card ι : ℝ)⁻¹ * ∑ σ : ι → ℤˣ,
        Real.exp (β / (2 * Fintype.card ι) * E σ ^ 2 + h * E σ) * E σ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by ring
  simp only [hE] at hsum ⊢
  rw [hsum]
  ring

/-- **The Gibbs mean magnetization converges to the unique maximizer** (Krzakala--Zdeborova,
Chapter 1, (1.12), the law of large numbers for the magnetization). Let `m` be the unique
maximizer of `φ t = β t² / 2 + h t + binEntropy ((1 + t) / 2)` on `[-1, 1]`. Along any family of
finite spin types whose cardinalities tend to infinity, the Gibbs average of the magnetization
per spin tends to `m`. -/
theorem tendsto_gibbs_mean_magnetization {κ : Type*} {l : Filter κ} {ι : κ → Type*}
    [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (hcard : Tendsto (fun n => Fintype.card (ι n)) l atTop) {β h m : ℝ}
    (hm : m ∈ Icc (-1 : ℝ) 1)
    (hmax : IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2))
      (Icc (-1 : ℝ) 1) m)
    (huniq : ∀ t ∈ Icc (-1 : ℝ) 1,
      IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2))
        (Icc (-1 : ℝ) 1) t → t = m) :
    Tendsto (fun n => (∑ σ : ι n → ℤˣ,
        Real.exp (β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
          h * ∑ i, ((σ i : ℤ) : ℝ)) * ((∑ i, ((σ i : ℤ) : ℝ)) / Fintype.card (ι n))) /
        ∑ σ : ι n → ℤˣ, Real.exp (β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
          h * ∑ i, ((σ i : ℤ) : ℝ))) l (𝓝 m) := by
  have hg := hasDerivAt_sSup_sq_add_binEntropy hm hmax huniq
  have := tendsto_deriv_of_convexOn_tendsto_of_mem_Ioo (l := l)
    (f := fun n h' => (Fintype.card (ι n) : ℝ)⁻¹ * Real.log (∑ σ : ι n → ℤˣ,
      Real.exp (β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
        h' * ∑ i, ((σ i : ℤ) : ℝ))))
    (d := fun n => (∑ σ : ι n → ℤˣ,
        Real.exp (β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
          h * ∑ i, ((σ i : ℤ) : ℝ)) * ((∑ i, ((σ i : ℤ) : ℝ)) / Fintype.card (ι n))) /
        ∑ σ : ι n → ℤˣ, Real.exp (β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
          h * ∑ i, ((σ i : ℤ) : ℝ)))
    (g := fun h' => sSup ((fun t : ℝ => β * t ^ 2 / 2 + h' * t +
      Real.binEntropy ((1 + t) / 2)) '' Icc (-1 : ℝ) 1)) (a := h - 1) (b := h + 1)
    ⟨by linarith, by linarith⟩
    (fun n => (convexOn_inv_card_mul_log_sum_exp_sq_add β).subset (subset_univ _)
      (convex_Ioo _ _))
    (fun n => hasDerivAt_inv_card_mul_log_sum_exp_sq_add β h)
    (fun h' _ => tendsto_inv_card_mul_log_sum_exp_sq_add hcard β h') hg.differentiableAt
  rwa [hg.deriv] at this

/-- **Mean magnetization with a positive field**: for `β ≥ 0`, `h > 0` and a positive root
`m = tanh (β m + h)`, the Gibbs mean magnetization tends to `m`. -/
theorem tendsto_gibbs_mean_magnetization_of_pos {κ : Type*} {l : Filter κ} {ι : κ → Type*}
    [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (hcard : Tendsto (fun n => Fintype.card (ι n)) l atTop) {β h m : ℝ} (hβ : 0 ≤ β)
    (hh : 0 < h) (hm : 0 < m) (hroot : Real.tanh (β * m + h) = m) :
    Tendsto (fun n => (∑ σ : ι n → ℤˣ,
        Real.exp (β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
          h * ∑ i, ((σ i : ℤ) : ℝ)) * ((∑ i, ((σ i : ℤ) : ℝ)) / Fintype.card (ι n))) /
        ∑ σ : ι n → ℤˣ, Real.exp (β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
          h * ∑ i, ((σ i : ℤ) : ℝ))) l (𝓝 m) := by
  have hm1 : m ∈ Icc (-1 : ℝ) 1 := by
    rw [← hroot]; exact ⟨(Real.neg_one_lt_tanh _).le, (Real.tanh_lt_one _).le⟩
  exact tendsto_gibbs_mean_magnetization hcard hm1
    ((isMaxOn_sq_add_binEntropy_iff_of_pos hβ hh hm hroot hm1).2 rfl)
    fun t ht hmax => (isMaxOn_sq_add_binEntropy_iff_of_pos hβ hh hm hroot ht).1 hmax

/-- **Mean magnetization without field, `β ≤ 1`**: the Gibbs mean magnetization tends to `0`. -/
theorem tendsto_gibbs_mean_magnetization_of_le_one {κ : Type*} {l : Filter κ} {ι : κ → Type*}
    [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (hcard : Tendsto (fun n => Fintype.card (ι n)) l atTop) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    Tendsto (fun n => (∑ σ : ι n → ℤˣ,
        Real.exp (β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
          0 * ∑ i, ((σ i : ℤ) : ℝ)) * ((∑ i, ((σ i : ℤ) : ℝ)) / Fintype.card (ι n))) /
        ∑ σ : ι n → ℤˣ, Real.exp (β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
          0 * ∑ i, ((σ i : ℤ) : ℝ))) l (𝓝 0) :=
  tendsto_gibbs_mean_magnetization hcard (m := 0) ⟨by norm_num, by norm_num⟩
    ((isMaxOn_sq_add_binEntropy_iff_of_le_one hβ hβ1 ⟨by norm_num, by norm_num⟩).2 rfl)
    fun t ht hmax => (isMaxOn_sq_add_binEntropy_iff_of_le_one hβ hβ1 ht).1 hmax

end SpinGlasses

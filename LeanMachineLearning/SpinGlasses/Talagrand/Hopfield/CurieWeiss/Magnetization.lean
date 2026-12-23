/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.UniqueMaximizerEnvelope
public import LeanMachineLearning.ForMathlib.Analysis.Convex.DerivConvergence
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpDeriv
public import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.GaussianTiltedFreeEnergy
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.BinaryEntropyQuadraticMax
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
* `SpinGlasses.tendsto_gibbs_mean_magnetization`: the Gibbs mean magnetization tends to `m`.
* `SpinGlasses.hasDerivAt_gibbs_mean_magnetization`: the susceptibility identity (1.11).
* `SpinGlasses.hasDerivWithinAt_sSup_sq_add_binEntropy_zero_of_one_lt`: for `β > 1` the one-sided
  field derivatives at zero are `±m`.

The finite-volume inputs are not Curie--Weiss specific and are used in their general form:
`convexOn_log_sum_exp_add_mul` (convexity in the field, for any finite type, energy and observable)
and `hasDerivAt_log_sum_exp_add_mul` (its derivative, the Gibbs average of the observable).
-/

@[expose] public section

open Finset Filter MeasureTheory Topology Set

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
  exact hasDerivAt_sSup_image_add_mul isCompact_Icc (by fun_prop) (by fun_prop) hm hmax
    fun t ht h => congrArg id (huniq t ht h)

/-- **The Gibbs mean magnetization converges to the unique maximizer** (Krzakala--Zdeborova,
Chapter 1, (1.12), the law of large numbers for the magnetization). Let `m` be the unique
maximizer of `φ t = β t² / 2 + h t + binEntropy ((1 + t) / 2)` on `[-1, 1]`. Along any family of
finite spin types whose cardinalities tend to infinity, the Gibbs average of the total spin
divided by the number of spins, `N⁻¹ ⟨∑ σ i⟩`, tends to `m`. -/
theorem tendsto_gibbs_mean_magnetization {κ : Type*} {l : Filter κ} {ι : κ → Type*}
    [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (hcard : Tendsto (fun n => Fintype.card (ι n)) l atTop) {β h m : ℝ}
    (hm : m ∈ Icc (-1 : ℝ) 1)
    (hmax : IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2))
      (Icc (-1 : ℝ) 1) m)
    (huniq : ∀ t ∈ Icc (-1 : ℝ) 1,
      IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2))
        (Icc (-1 : ℝ) 1) t → t = m) :
    Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ * ((∑ σ : ι n → ℤˣ,
        Real.exp (β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
          h * ∑ i, ((σ i : ℤ) : ℝ)) * ∑ i, ((σ i : ℤ) : ℝ)) /
        ∑ σ : ι n → ℤˣ, Real.exp (β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
          h * ∑ i, ((σ i : ℤ) : ℝ)))) l (𝓝 m) := by
  have hg := hasDerivAt_sSup_sq_add_binEntropy hm hmax huniq
  have hconv : ∀ n, ConvexOn ℝ (Ioo (h - 1) (h + 1))
      (fun h' : ℝ => (Fintype.card (ι n) : ℝ)⁻¹ * Real.log (∑ σ : ι n → ℤˣ,
        Real.exp (β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
          h' * ∑ i, ((σ i : ℤ) : ℝ)))) := fun n => by
    have hc : (0 : ℝ) ≤ (Fintype.card (ι n) : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    have := (convexOn_log_sum_exp_add_mul
      (fun σ : ι n → ℤˣ => β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2)
      (fun σ : ι n → ℤˣ => ∑ i, ((σ i : ℤ) : ℝ))).smul hc
    refine ConvexOn.subset ?_ (subset_univ _) (convex_Ioo _ _)
    simpa only [smul_eq_mul] using this
  have key := tendsto_deriv_of_convexOn_tendsto_of_mem_Ioo (l := l)
    (f := fun n h' => (Fintype.card (ι n) : ℝ)⁻¹ * Real.log (∑ σ : ι n → ℤˣ,
      Real.exp (β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
        h' * ∑ i, ((σ i : ℤ) : ℝ))))
    (d := fun n => (Fintype.card (ι n) : ℝ)⁻¹ * ((∑ σ : ι n → ℤˣ,
        Real.exp (β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
          h * ∑ i, ((σ i : ℤ) : ℝ)) * ∑ i, ((σ i : ℤ) : ℝ)) /
        ∑ σ : ι n → ℤˣ, Real.exp (β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
          h * ∑ i, ((σ i : ℤ) : ℝ))))
    (g := fun h' => sSup ((fun t : ℝ => β * t ^ 2 / 2 + h' * t +
      Real.binEntropy ((1 + t) / 2)) '' Icc (-1 : ℝ) 1)) (a := h - 1) (b := h + 1)
    ⟨by linarith, by linarith⟩ (.of_forall hconv)
    (.of_forall fun n => (hasDerivAt_log_sum_exp_add_mul
      (fun σ : ι n → ℤˣ => β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2)
      (fun σ : ι n → ℤˣ => ∑ i, ((σ i : ℤ) : ℝ)) h).const_mul _)
    (fun h' _ => tendsto_inv_card_mul_log_sum_exp_sq_add hcard β h') hg.differentiableAt
  rwa [hg.deriv] at key

/-- **The susceptibility is a variance**, for any finite state space `S`, any energy `d` and any
observable `M`, normalized by `N ≠ 0`: for the Gibbs measure with the energy `d + β h M`, the
derivative in the field `h` of the mean of `M / N` is `β N` times the variance of `M / N`. -/
theorem _root_.MeasureTheory.hasDerivAt_integral_count_tilted_div {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (d M : S → ℝ) (β h : ℝ) {N : ℝ} (hN : N ≠ 0) :
    HasDerivAt (fun h => ∫ σ, M σ / N ∂(Measure.count.tilted fun σ => d σ + h * (β * M σ)))
      (β * N * (∫ σ, (M σ / N) ^ 2 ∂(Measure.count.tilted fun σ => d σ + h * (β * M σ)) -
        (∫ σ, M σ / N ∂(Measure.count.tilted fun σ => d σ + h * (β * M σ))) ^ 2)) h := by
  simp only [integral_count_tilted_smul, smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div]
  refine (hasDerivAt_sum_exp_add_mul_mul_div d (fun σ => β * M σ)
    (fun σ => M σ / N) h).congr_deriv ?_
  have h1 (w : S → ℝ) : ∑ σ, w σ * (M σ / N * (β * M σ)) = β * N * ∑ σ, w σ * (M σ / N) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ => by field_simp
  have h2 (w : S → ℝ) : ∑ σ, w σ * (β * M σ) = β * N * ∑ σ, w σ * (M σ / N) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ => by field_simp
  simp only [h1, h2]
  ring

/-- **The susceptibility is the variance** (Krzakala--Zdeborova, Chapter 1, (1.11)): for the
Curie--Weiss Gibbs measure with the energy `β / (2 N) (∑ σ)² + β h ∑ σ`, the derivative in the field
`h` of the mean magnetization per spin `⟨S̄⟩` is `β N (⟨S̄²⟩ - ⟨S̄⟩²)`. -/
theorem hasDerivAt_gibbs_mean_magnetization {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (β h : ℝ) :
    HasDerivAt (fun h => ∫ σ : ι → ℤˣ, (∑ i, ((σ i : ℤ) : ℝ)) / Fintype.card ι
        ∂(Measure.count.tilted fun σ : ι → ℤˣ => β / (2 * Fintype.card ι) *
          (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * (β * ∑ i, ((σ i : ℤ) : ℝ))))
      (β * Fintype.card ι * (∫ σ : ι → ℤˣ, ((∑ i, ((σ i : ℤ) : ℝ)) / Fintype.card ι) ^ 2
        ∂(Measure.count.tilted fun σ : ι → ℤˣ => β / (2 * Fintype.card ι) *
          (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * (β * ∑ i, ((σ i : ℤ) : ℝ))) -
        (∫ σ : ι → ℤˣ, (∑ i, ((σ i : ℤ) : ℝ)) / Fintype.card ι
          ∂(Measure.count.tilted fun σ : ι → ℤˣ => β / (2 * Fintype.card ι) *
            (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * (β * ∑ i, ((σ i : ℤ) : ℝ)))) ^ 2)) h :=
  hasDerivAt_integral_count_tilted_div _ _ β h (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- **Mean magnetization with a positive field**: for `β ≥ 0`, `h > 0` and a positive root
`m = tanh (β m + h)`, the Gibbs mean magnetization tends to `m`. -/
theorem tendsto_gibbs_mean_magnetization_of_pos {κ : Type*} {l : Filter κ} {ι : κ → Type*}
    [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (hcard : Tendsto (fun n => Fintype.card (ι n)) l atTop) {β h m : ℝ} (hβ : 0 ≤ β)
    (hh : 0 < h) (hm : 0 < m) (hroot : Real.tanh (β * m + h) = m) :
    Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ * ((∑ σ : ι n → ℤˣ,
        Real.exp (β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
          h * ∑ i, ((σ i : ℤ) : ℝ)) * ∑ i, ((σ i : ℤ) : ℝ)) /
        ∑ σ : ι n → ℤˣ, Real.exp (β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
          h * ∑ i, ((σ i : ℤ) : ℝ)))) l (𝓝 m) := by
  have hm1 : m ∈ Icc (-1 : ℝ) 1 := by
    rw [← hroot]; exact ⟨(Real.neg_one_lt_tanh _).le, (Real.tanh_lt_one _).le⟩
  exact tendsto_gibbs_mean_magnetization hcard hm1
    ((Real.isMaxOn_sq_add_binEntropy_iff_of_pos hβ hh hm hroot hm1).2 rfl)
    fun t ht hmax => (Real.isMaxOn_sq_add_binEntropy_iff_of_pos hβ hh hm hroot ht).1 hmax

/-- Above the critical inverse temperature the Curie–Weiss pressure has no field derivative
at zero. The two spontaneous magnetizations give two distinct slopes for the same pressure
at zero. Thus the differentiability hypothesis of Gärtner–Ellis fails at coexistence. -/
theorem not_differentiableAt_sSup_sq_add_binEntropy_zero_of_one_lt {β : ℝ} (hβ : 1 < β) :
    ¬ DifferentiableAt ℝ (fun h : ℝ => sSup ((fun t : ℝ =>
      β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2)) '' Icc (-1 : ℝ) 1)) 0 := by
  intro hd
  obtain ⟨m, hm, hm₁, hroot⟩ := Real.exists_pos_tanh_mul_add_eq_self (Or.inr ⟨rfl, hβ⟩)
  rw [add_zero] at hroot
  have hmem : m ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hm₁.le⟩
  have hneg : -m ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  let G (t : ℝ) := β * t ^ 2 / 2 + Real.binEntropy ((1 + t) / 2)
  have hφ (h : ℝ) (t : ℝ) : G t + h * t =
      β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2) := by dsimp [G]; ring
  have hd' : DifferentiableAt ℝ (fun h : ℝ =>
      sSup ((fun t : ℝ => G t + h * t) '' Icc (-1 : ℝ) 1)) 0 := by
    simpa only [hφ] using hd
  have hbdd : ∀ᶠ h : ℝ in 𝓝 0, BddAbove ((fun t : ℝ => G t + h * t) '' Icc (-1 : ℝ) 1) :=
    .of_forall fun h => by
      simpa only [hφ] using
        (isCompact_Icc.image (Real.continuous_sq_add_binEntropy β h)).bddAbove
  have hmax {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (hs : t = m ∨ t = -m) :
      IsMaxOn (fun t : ℝ => G t + 0 * t) (Icc (-1 : ℝ) 1) t := by
    simpa only [hφ] using (Real.isMaxOn_sq_add_binEntropy_iff_of_one_lt hβ hm hroot ht).2 hs
  have hplus := hd'.hasDerivAt.eq_of_isMaxOn_sSup_image_add_mul hbdd hmem (hmax hmem (.inl rfl))
  have hminus := hd'.hasDerivAt.eq_of_isMaxOn_sSup_image_add_mul hbdd hneg (hmax hneg (.inr rfl))
  linarith

/-- **The kink of the Curie–Weiss pressure**: for `β > 1` and the positive spontaneous
magnetization `m = tanh (β m)`, the pressure has right derivative `m` and left derivative `-m`
at zero field. -/
theorem hasDerivWithinAt_sSup_sq_add_binEntropy_zero_of_one_lt {β m : ℝ} (hβ : 1 < β)
    (hm : 0 < m) (hroot : Real.tanh (β * m) = m) :
    HasDerivWithinAt (fun h : ℝ => sSup ((fun t : ℝ =>
        β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2)) '' Icc (-1 : ℝ) 1)) m (Ioi 0) 0 ∧
      HasDerivWithinAt (fun h : ℝ => sSup ((fun t : ℝ =>
        β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2)) '' Icc (-1 : ℝ) 1)) (-m)
          (Iio 0) 0 := by
  have hm1 : m < 1 := hroot ▸ Real.tanh_lt_one _
  have hΦ : (fun h : ℝ => sSup ((fun t : ℝ => β * t ^ 2 / 2 + h * t +
      Real.binEntropy ((1 + t) / 2)) '' Icc (-1 : ℝ) 1)) = fun h => sSup ((fun t : ℝ =>
      (β * t ^ 2 / 2 + Real.binEntropy ((1 + t) / 2)) + h * t) '' Icc (-1 : ℝ) 1) := by
    funext h; exact congrArg sSup (image_congr fun t _ => by ring)
  have hiff : ∀ t ∈ Icc (-1 : ℝ) 1, IsMaxOn (fun t : ℝ =>
      (β * t ^ 2 / 2 + Real.binEntropy ((1 + t) / 2)) + 0 * t) (Icc (-1 : ℝ) 1) t ↔
      t = m ∨ t = -m := fun t ht => by
    rw [← Real.isMaxOn_sq_add_binEntropy_iff_of_one_lt hβ hm hroot ht]
    simp only [zero_mul, add_zero]
  have hmem : m ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hm1.le⟩
  have hneg : -m ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [hΦ]
  constructor
  · refine hasDerivWithinAt_Ioi_sSup_image_add_mul (ℓ := fun t => t) isCompact_Icc
      (by fun_prop) continuousOn_id hmem ((hiff m hmem).2 (.inl rfl)) fun t ht h => ?_
    rcases (hiff t ht).1 h with rfl | rfl <;> linarith
  · refine hasDerivWithinAt_Iio_sSup_image_add_mul (ℓ := fun t => t) isCompact_Icc
      (by fun_prop) continuousOn_id hneg ((hiff _ hneg).2 (.inr rfl)) fun t ht h => ?_
    rcases (hiff t ht).1 h with rfl | rfl <;> linarith

/-- **Mean magnetization without field, `β ≤ 1`**: the Gibbs mean magnetization tends to `0`. -/
theorem tendsto_gibbs_mean_magnetization_of_le_one {κ : Type*} {l : Filter κ} {ι : κ → Type*}
    [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (hcard : Tendsto (fun n => Fintype.card (ι n)) l atTop) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ * ((∑ σ : ι n → ℤˣ,
        Real.exp (β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
          0 * ∑ i, ((σ i : ℤ) : ℝ)) * ∑ i, ((σ i : ℤ) : ℝ)) /
        ∑ σ : ι n → ℤˣ, Real.exp (β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
          0 * ∑ i, ((σ i : ℤ) : ℝ)))) l (𝓝 0) :=
  tendsto_gibbs_mean_magnetization hcard (m := 0) ⟨by norm_num, by norm_num⟩
    ((Real.isMaxOn_sq_add_binEntropy_iff_of_le_one hβ hβ1 ⟨by norm_num, by norm_num⟩).2 rfl)
    fun t ht hmax => (Real.isMaxOn_sq_add_binEntropy_iff_of_le_one hβ hβ1 ht).1 hmax

end SpinGlasses

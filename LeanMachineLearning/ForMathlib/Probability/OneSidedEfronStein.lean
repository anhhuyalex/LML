/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PhiEntropy.ExpDrop
import LeanMachineLearning.ForMathlib.Probability.Moments.EVarianceLowerSemicontinuity
import LeanMachineLearning.ForMathlib.Probability.Moments.LaplaceTransformVariance
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Concentration.EfronStein

/-!
# One-sided Efron-Stein inequalities

Let `f` be a function of independent coordinates, and replace the coordinate `x i` by an independent
copy `y`. The Efron-Stein inequality bounds `Var f` by half the sum over `i` of the mean squared
change of `f`. The change has a symmetric law, so its positive and its negative part have the same
second moment, and it is enough to control the drops `max (f x - f (update x i y)) 0`.

This is useful if `f` can only be bounded from below near `x`, as for a convex function, or for a
supremum, where a maximizer at `x` is still available at the new point.

## Main results

* `ProbabilityTheory.evariance_pi_le_sum_lintegral_sq_max`: the one-sided inequality, without an
  integrability assumption.
* `ProbabilityTheory.evariance_pi_le_sum_lintegral_sub_sq`: the Efron-Stein inequality with
  functions `a i` of the other coordinates. The versions
  `ProbabilityTheory.evariance_pi_le_lintegral_of_sum_lintegral_le` and
  `ProbabilityTheory.evariance_pi_le_lintegral_of_sum_sq_le` have a bound for the sums.
* `ProbabilityTheory.memLp_and_variance_pi_le_integral_of_sum_lintegral_le`: if the sum of the mean
  squared drops of `f` at `x` is at most `V x`, then `f` is square integrable and `Var f ≤ E V`.
* `ProbabilityTheory.memLp_and_variance_pi_le_integral_of_sum_sq_max_le`: the same for a bound that
  holds for almost every new point.
* `ProbabilityTheory.memLp_and_variance_pi_le_integral_of_sum_sq_sub_le`: the same for functions
  `a i` that do not depend on the coordinate `i`, if `∑ i, (f - a i)² ≤ V`.
* `ProbabilityTheory.entropy_exp_pi_le_of_sum_lintegral_le`,
  `ProbabilityTheory.entropy_exp_pi_le_of_sum_sq_max_le`: under the same two bounds for the drops,
  `Ent(exp (s f)) ≤ s² / 2 E[V exp (s f)]` for `s ≥ 0`.
* `ProbabilityTheory.entropy_exp_pi_le_of_sum_lintegral_rise_le`: the same for the rises, with a
  constant that depends on a bound for the single rises.

## References

* R. van Handel, *Probability in High Dimension*, Corollary 2.4 and Lemma 3.16.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 3.1, and Theorem 6.15 for the entropy. The constant `1 / 2` for the drops is
  better by a factor of two than the constant that follows from this theorem.
-/

open MeasureTheory ProbabilityTheory Function Filter Set
open scoped ENNReal Topology

public section

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (P i)] {f V : (∀ i, α i) → ℝ}

/-- The one-sided inequality for a square integrable function. -/
private theorem evariance_pi_le_sum_lintegral_of_memLp (hf : Measurable f)
    (hL : MemLp f 2 (Measure.pi P)) :
    evariance f (Measure.pi P) ≤ ∑ i, ∫⁻ x, ∫⁻ y,
      ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂(P i) ∂(Measure.pi P) := by
  refine (TauCeti.Probability.efronStein P hf hL).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hu : Measurable fun q : (∀ j, α j) × α i ↦ f (update q.1 i q.2) := hf.comp measurable_update'
  have hK : Measurable (uncurry fun x y ↦ ENNReal.ofReal ((f x - f (update x i y)) ^ 2)) := by
    simp only [uncurry_def]
    fun_prop
  have hM : Measurable (uncurry fun x y ↦
      ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2)) := by
    simp only [uncurry_def]
    fun_prop
  refine (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  calc ∫⁻ x, 2 * evariance (fun y ↦ f (update x i y)) (P i) ∂Measure.pi P
      = ∫⁻ x, ∫⁻ y, ∫⁻ z, ENNReal.ofReal ((f (update x i y) - f (update x i z)) ^ 2)
          ∂P i ∂P i ∂Measure.pi P := by
        refine lintegral_congr fun x ↦ ?_
        have hx : Measurable fun y ↦ f (update x i y) := hf.comp (measurable_update x)
        rw [← lintegral_prod_sq_sub_eq_two_mul_evariance hx.aemeasurable,
          lintegral_prod _ (by fun_prop)]
    _ = ∫⁻ x, ∫⁻ z, ENNReal.ofReal ((f x - f (update x i z)) ^ 2) ∂P i ∂Measure.pi P := by
        rw [← TauCeti.lintegral_pi_update P hK.lintegral_prod_right i]
        simp only [update_idem]
    _ = ∫⁻ x, ∫⁻ y, 2 * ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2)
          ∂P i ∂Measure.pi P := by
        refine TauCeti.lintegral_lintegral_update_eq_of_add_eq P i hK (hM.const_mul 2) fun x z ↦ ?_
        simp only [update_idem, update_eq_self]
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
          ← ENNReal.ofReal_mul zero_le_two]
        rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        rcases le_total (f x) (f (update x i z)) with h | h
        · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]
          ring
        · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]
          ring
    _ = ∫⁻ x, 2 * ∫⁻ y, ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2)
          ∂P i ∂Measure.pi P :=
        lintegral_congr fun x ↦ lintegral_const_mul' _ _ ENNReal.ofNat_ne_top

/-- **The one-sided Efron-Stein inequality.** The variance of a function of independent coordinates
is at most the sum over the coordinates of the mean squared drop of the function when the coordinate
is replaced by an independent copy. Both sides may be infinite. -/
theorem evariance_pi_le_sum_lintegral_sq_max (hf : Measurable f) :
    evariance f (Measure.pi P) ≤ ∑ i, ∫⁻ x, ∫⁻ y,
      ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂(P i) ∂(Measure.pi P) := by
  refine evariance_le_of_forall_truncation_le hf.aemeasurable fun n ↦ ?_
  have hg : Measurable fun x ↦ max (-(n : ℝ)) (min n (f x)) := by fun_prop
  refine (evariance_pi_le_sum_lintegral_of_memLp hg ?_).trans
    (Finset.sum_le_sum fun i _ ↦ lintegral_mono fun x ↦ lintegral_mono fun y ↦ ?_)
  · exact MemLp.of_bound hg.aestronglyMeasurable n
      (ae_of_all _ fun x ↦ abs_max_neg_min_left_le n.cast_nonneg _)
  · refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _) ?_ 2)
    grind

/-- **The Efron-Stein inequality with functions of the other coordinates.** If `a i` does not depend
on the coordinate `i`, then the variance of `f` is at most the sum of the means of `(f - a i) ^ 2`.
Both sides may be infinite. -/
theorem evariance_pi_le_sum_lintegral_sub_sq (hf : Measurable f) {a : ι → (∀ i, α i) → ℝ}
    (ha : ∀ i, Measurable (a i)) (hai : ∀ i x y, a i (update x i y) = a i x) :
    evariance f (Measure.pi P) ≤
      ∑ i, ∫⁻ x, ENNReal.ofReal ((f x - a i x) ^ 2) ∂Measure.pi P := by
  refine evariance_le_of_forall_truncation_le hf.aemeasurable fun k ↦ ?_
  have hT : Measurable fun x ↦ max (-(k : ℝ)) (min k (f x)) := by fun_prop
  refine (TauCeti.Probability.efronStein P hT (MemLp.of_bound hT.aestronglyMeasurable k
    (ae_of_all _ fun x ↦ abs_max_neg_min_left_le k.cast_nonneg _))).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)
  have hK : Measurable fun x ↦ ENNReal.ofReal ((f x - a i x) ^ 2) :=
    ((hf.sub (ha i)).pow_const 2).ennreal_ofReal
  rw [← TauCeti.lintegral_pi_update P hK i]
  refine lintegral_mono fun x ↦ (evariance_le_lintegral_eNorm_sub_sq
    (hT.comp (measurable_update x)).aestronglyMeasurable
    (max (-(k : ℝ)) (min k (a i x)))).trans (lintegral_mono fun y ↦ ?_)
  rw [hai, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  refine ENNReal.ofReal_le_ofReal (sq_le_sq.2 ?_)
  grind

omit [∀ i, IsProbabilityMeasure (P i)] [DecidableEq ι] in
private theorem sum_lintegral_le_lintegral {h : ι → (∀ i, α i) → ℝ≥0∞} {W : (∀ i, α i) → ℝ≥0∞}
    (hh : ∀ i, Measurable (h i)) (hW : ∀ᵐ x ∂Measure.pi P, ∑ i, h i x ≤ W x) :
    ∑ i, ∫⁻ x, h i x ∂Measure.pi P ≤ ∫⁻ x, W x ∂Measure.pi P := by
  rw [← lintegral_finsetSum _ fun i _ ↦ hh i]
  exact lintegral_mono_ae hW

/-- The one-sided Efron-Stein inequality with an upper bound `W` for the sum of the mean squared
drops. -/
theorem evariance_pi_le_lintegral_of_sum_lintegral_le (hf : Measurable f)
    {W : (∀ i, α i) → ℝ≥0∞} (hW : ∀ᵐ x ∂Measure.pi P,
      ∑ i, ∫⁻ y, ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂P i ≤ W x) :
    evariance f (Measure.pi P) ≤ ∫⁻ x, W x ∂Measure.pi P :=
  (evariance_pi_le_sum_lintegral_sq_max hf).trans <| sum_lintegral_le_lintegral (fun _ ↦
    ((((hf.comp measurable_fst).sub (hf.comp measurable_update')).max
      measurable_const).pow_const 2).ennreal_ofReal.lintegral_prod_right') hW

/-- The Efron-Stein inequality for functions of the other coordinates, with an upper bound `W` for
the sum of the squares. -/
theorem evariance_pi_le_lintegral_of_sum_sq_le (hf : Measurable f) {a : ι → (∀ i, α i) → ℝ}
    (ha : ∀ i, Measurable (a i)) (hai : ∀ i x y, a i (update x i y) = a i x)
    {W : (∀ i, α i) → ℝ≥0∞}
    (hW : ∀ᵐ x ∂Measure.pi P, ENNReal.ofReal (∑ i, (f x - a i x) ^ 2) ≤ W x) :
    evariance f (Measure.pi P) ≤ ∫⁻ x, W x ∂Measure.pi P := by
  refine (evariance_pi_le_sum_lintegral_sub_sq hf ha hai).trans (sum_lintegral_le_lintegral
    (fun i ↦ ((hf.sub (ha i)).pow_const 2).ennreal_ofReal) ?_)
  simpa only [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _] using hW

/-- A finite bound for the extended variance gives square integrability. -/
private theorem memLp_and_variance_le_integral_of_evariance_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {X V : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    (hV : Integrable V μ) (hV0 : 0 ≤ᵐ[μ] V)
    (h : evariance X μ ≤ ∫⁻ ω, ENNReal.ofReal (V ω) ∂μ) :
    MemLp X 2 μ ∧ Var[X; μ] ≤ ∫ ω, V ω ∂μ := by
  rw [← ofReal_integral_eq_lintegral_ofReal hV hV0] at h
  exact ⟨(evariance_lt_top_iff_memLp hX).1 (h.trans_lt ENNReal.ofReal_lt_top),
    ENNReal.toReal_le_of_le_ofReal (integral_nonneg_of_ae hV0) h⟩

omit [DecidableEq ι] in
/-- A sum of integrals over the coordinates is the integral of the sum over the product space. -/
private theorem sum_lintegral_eq_lintegral_pi {h : ∀ i, α i → ℝ≥0∞} (hh : ∀ i, Measurable (h i)) :
    ∑ i, ∫⁻ y, h i y ∂P i = ∫⁻ y, ∑ i, h i (y i) ∂Measure.pi P := by
  rw [lintegral_finsetSum (f := fun i (y : ∀ i, α i) ↦ h i (y i)) _
    fun i _ ↦ (hh i).comp (measurable_pi_apply i)]
  exact Finset.sum_congr rfl fun i _ ↦
    ((measurePreserving_eval P i).lintegral_comp (hh i)).symm

/-- A bound for the sum of the squared drops of `f` towards a second point `y` bounds the mean drops
under resampling. -/
theorem sum_lintegral_sq_max_le (hf : Measurable f) {x : ∀ i, α i} {v : ℝ}
    (h : ∀ᵐ y ∂Measure.pi P, ∑ i, max (f x - f (update x i (y i))) 0 ^ 2 ≤ v) :
    ∑ i, ∫⁻ y, ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal v := by
  have hu (i : ι) : Measurable fun y ↦ f (update x i y) := hf.comp (measurable_update x)
  rw [sum_lintegral_eq_lintegral_pi fun i ↦ by have := hu i; fun_prop]
  refine (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal v) ?_).trans_eq (by simp)
  filter_upwards [h] with y hy
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _]
  exact ENNReal.ofReal_le_ofReal hy

/-- If `g i ≤ f` does not depend on the coordinate `i`, for instance if it is the infimum of `f`
over this coordinate, then the mean squared drops of `f` are at most the squares of `f - g i`. -/
theorem ae_sum_lintegral_sq_max_le_of_le {g : ι → (∀ i, α i) → ℝ}
    (hgi : ∀ i x y, g i (update x i y) = g i x) (hgf : ∀ᵐ x ∂Measure.pi P, ∀ i, g i x ≤ f x) :
    ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y, ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂(P i) ≤
      ENNReal.ofReal (∑ i, (f x - g i x) ^ 2) := by
  filter_upwards [hgf, ae_all_iff.2 fun i ↦ TauCeti.ae_ae_pi_update P i hgf] with x hx hu
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _]
  refine Finset.sum_le_sum fun i _ ↦ (lintegral_mono_ae
    (g := fun _ ↦ ENNReal.ofReal ((f x - g i x) ^ 2)) ((hu i).mono fun y hy ↦ ?_)).trans_eq
    (by rw [lintegral_const, measure_univ, mul_one])
  have h := hy i
  rw [hgi] at h
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _)
    (max_le (by linarith) (sub_nonneg.2 (hx i))) 2)

/-- **The drops of a function of `f`.** Let `φ` be increasing on a set `S` of values of `f`, with
`(φ u - φ v)² ≤ ρ u (u - v)²` for `v ≤ u`. If the sum of the mean squared drops of `f` is at most
`V`, then the one of `φ ∘ f` is at most `ρ (f) V`. -/
theorem ae_sum_lintegral_sq_max_comp_le {S : Set ℝ} (hfS : ∀ᵐ x ∂Measure.pi P, f x ∈ S)
    {φ ρ : ℝ → ℝ} (hφm : MonotoneOn φ S) (hρ : ∀ u ∈ S, 0 ≤ ρ u)
    (hφ : ∀ u ∈ S, ∀ v ∈ S, v ≤ u → (φ u - φ v) ^ 2 ≤ ρ u * (u - v) ^ 2)
    (h : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (V x)) :
    ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (φ (f x) - φ (f (update x i y))) 0 ^ 2) ∂(P i) ≤
        ENNReal.ofReal (ρ (f x) * V x) := by
  have key {u v : ℝ} (hu : u ∈ S) (hv : v ∈ S) :
      max (φ u - φ v) 0 ^ 2 ≤ ρ u * max (u - v) 0 ^ 2 := by
    rcases le_total u v with huv | huv
    · rw [max_eq_right (sub_nonpos.2 (hφm hu hv huv)), max_eq_right (sub_nonpos.2 huv)]
      simp
    · rw [max_eq_left (sub_nonneg.2 (hφm hv hu huv)), max_eq_left (sub_nonneg.2 huv)]
      exact hφ u hu v hv huv
  filter_upwards [h, hfS, ae_all_iff.2 fun i ↦ TauCeti.ae_ae_pi_update P i hfS] with x hx hxS hu
  calc ∑ i, ∫⁻ y, ENNReal.ofReal (max (φ (f x) - φ (f (update x i y))) 0 ^ 2) ∂(P i)
      ≤ ∑ i, ∫⁻ y, ENNReal.ofReal (ρ (f x)) *
          ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂(P i) :=
        Finset.sum_le_sum fun i _ ↦ lintegral_mono_ae ((hu i).mono fun y hy ↦
          (ENNReal.ofReal_le_ofReal (key hxS hy)).trans_eq (ENNReal.ofReal_mul (hρ _ hxS)))
    _ ≤ ENNReal.ofReal (ρ (f x) * V x) := by
        simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← Finset.mul_sum]
        exact (mul_le_mul_right hx _).trans_eq (ENNReal.ofReal_mul (hρ _ hxS)).symm

/-- The drops of `√f` are at most the drops of `f` divided by `√f`. If the sum of the mean squared
drops of `f ≥ 0` is at most `V f`, then the one of `√f` is at most `V`. -/
theorem ae_sum_lintegral_sq_max_sqrt_le (hf0 : 0 ≤ᵐ[Measure.pi P] f) (hV : 0 ≤ᵐ[Measure.pi P] V)
    (h : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (V x * f x)) :
    ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (√(f x) - √(f (update x i y))) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (V x) := by
  have h' := ae_sum_lintegral_sq_max_comp_le (S := Set.Ici 0) (φ := Real.sqrt) (ρ := fun u ↦ u⁻¹)
    hf0 (fun _ _ _ _ h ↦ Real.sqrt_le_sqrt h) (fun u hu ↦ inv_nonneg.2 hu)
    (fun u hu v hv huv ↦ ?_) h
  · filter_upwards [h', hV] with x hx hVx
    refine hx.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_left_comm]
    exact mul_le_of_le_one_right hVx inv_mul_le_one
  · rcases (Set.mem_Ici.1 hu).eq_or_lt with h0 | h0
    · simp [← h0, huv.trans_eq h0.symm |>.antisymm hv]
    · have := Real.sq_sqrt_sub_le h0 (Real.sqrt_nonneg v)
      rwa [Real.sq_sqrt hv, div_eq_inv_mul] at this

/-- **The variance under a bound for the mean squared drops.** Let the sum over the coordinates of
the mean squared drop of `f` under resampling be at most `V`. Then `f` is square integrable and
`Var f ≤ E V`. -/
theorem memLp_and_variance_pi_le_integral_of_sum_lintegral_le (hf : Measurable f)
    (hV : Integrable V (Measure.pi P)) (hV0 : 0 ≤ᵐ[Measure.pi P] V)
    (h : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (V x)) :
    MemLp f 2 (Measure.pi P) ∧ Var[f; Measure.pi P] ≤ ∫ x, V x ∂Measure.pi P :=
  memLp_and_variance_le_integral_of_evariance_le hf.aestronglyMeasurable hV hV0
    (evariance_pi_le_lintegral_of_sum_lintegral_le hf h)

/-- **The variance under a bound for the squared drops.** Let the sum over the coordinates of the
squared drops of `f`, when the coordinate `x i` is replaced by `y i`, be at most `V x` for almost
all `x` and `y`. Then `f` is square integrable and `Var f ≤ E V`. -/
theorem memLp_and_variance_pi_le_integral_of_sum_sq_max_le (hf : Measurable f)
    (hV : Integrable V (Measure.pi P))
    (h : ∀ᵐ x ∂Measure.pi P, ∀ᵐ y ∂Measure.pi P,
      ∑ i, max (f x - f (update x i (y i))) 0 ^ 2 ≤ V x) :
    MemLp f 2 (Measure.pi P) ∧ Var[f; Measure.pi P] ≤ ∫ x, V x ∂Measure.pi P := by
  refine memLp_and_variance_pi_le_integral_of_sum_lintegral_le hf hV ?_
    (h.mono fun x hx ↦ sum_lintegral_sq_max_le hf hx)
  filter_upwards [h] with x hx
  obtain ⟨y, hy⟩ := hx.exists
  exact (Finset.sum_nonneg fun i _ ↦ sq_nonneg _).trans hy

/-- **The variance under a bound for the distances to functions of the other coordinates.** Let
`a i` be a function that does not depend on the coordinate `i`, and let `∑ i, (f - a i)² ≤ V`. Then
`f` is square integrable and `Var f ≤ E V`. -/
theorem memLp_and_variance_pi_le_integral_of_sum_sq_sub_le {a : ι → (∀ i, α i) → ℝ}
    (hf : Measurable f) (hV : Integrable V (Measure.pi P)) (ha : ∀ i, Measurable (a i))
    (hai : ∀ i x y, a i (update x i y) = a i x)
    (hv : ∀ᵐ x ∂Measure.pi P, ∑ i, (f x - a i x) ^ 2 ≤ V x) :
    MemLp f 2 (Measure.pi P) ∧ Var[f; Measure.pi P] ≤ ∫ x, V x ∂Measure.pi P :=
  memLp_and_variance_le_integral_of_evariance_le hf.aestronglyMeasurable hV
    (hv.mono fun _ hx ↦ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans hx)
    (evariance_pi_le_lintegral_of_sum_sq_le hf ha hai
      (hv.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx))

/-- A bound `k ≤ c w` for the functions of the differences gives a bound for the entropy. -/
private theorem entropy_exp_pi_le_of_le_mul (hf : Measurable f) {s c : ℝ} (hc : 0 ≤ c)
    (hV : 0 ≤ᵐ[Measure.pi P] V)
    (hVe : Integrable (fun x ↦ V x * Real.exp (s * f x)) (Measure.pi P)) {k w : ℝ → ℝ}
    (hk : Measurable k)
    (hent : ENNReal.ofReal ((Measure.pi P).entropy fun x ↦ Real.exp (s * f x)) ≤
      ∑ i, ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (s * f x) * k (f x - f (update x i y))) ∂P i
        ∂Measure.pi P)
    (hkw : ∀ᵐ x ∂Measure.pi P, ∀ i, ∀ᵐ y ∂P i,
      k (f x - f (update x i y)) ≤ c * w (f x - f (update x i y)))
    (hle : ∀ᵐ x ∂Measure.pi P,
      ∑ i, ∫⁻ y, ENNReal.ofReal (w (f x - f (update x i y))) ∂P i ≤ ENNReal.ofReal (V x)) :
    (Measure.pi P).entropy (fun x ↦ Real.exp (s * f x)) ≤
      c * ∫ x, V x * Real.exp (s * f x) ∂Measure.pi P := by
  have hn : 0 ≤ᵐ[Measure.pi P] fun x ↦ c * (V x * Real.exp (s * f x)) :=
    hV.mono fun x hx ↦ mul_nonneg hc (mul_nonneg hx (Real.exp_pos _).le)
  rw [← integral_const_mul, ← ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hn),
    ofReal_integral_eq_lintegral_ofReal (hVe.const_mul _) hn]
  refine hent.trans ?_
  have hu (i : ι) : Measurable fun q : (∀ j, α j) × α i ↦ f (update q.1 i q.2) :=
    hf.comp measurable_update'
  rw [← lintegral_finsetSum _ fun i _ ↦ by
    refine Measurable.lintegral_prod_right ?_
    simp only [uncurry_def]
    have := hu i
    fun_prop]
  refine lintegral_mono_ae ?_
  filter_upwards [hle, hkw] with x hx hdx
  rw [mul_comm (V x), mul_left_comm, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul hc]
  refine le_trans ?_ (mul_le_mul_right (mul_le_mul_right hx _) _)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ((hdx i).mono fun y hy ↦ ?_)
  rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hy (Real.exp_pos _).le)

omit [DecidableEq ι] [∀ i, IsProbabilityMeasure (P i)] in
private theorem integrable_mul_mul_exp_mul {s : ℝ}
    (hfe : Integrable (fun x ↦ f x * Real.exp (s * f x)) (Measure.pi P)) :
    Integrable (fun x ↦ s * f x * Real.exp (s * f x)) (Measure.pi P) :=
  (hfe.const_mul s).congr (.of_forall fun _ ↦ (mul_assoc _ _ _).symm)

/-- **The entropy under a bound for the mean squared drops.** Under the assumptions of
`memLp_and_variance_pi_le_integral_of_sum_lintegral_le`, `Ent(exp (s f)) ≤ s² / 2 E[V exp (s f)]`
for `s ≥ 0`. -/
theorem entropy_exp_pi_le_of_sum_lintegral_le (hf : Measurable f) {s : ℝ} (hs : 0 ≤ s)
    (hfe : Integrable (fun x ↦ f x * Real.exp (s * f x)) (Measure.pi P))
    (hVe : Integrable (fun x ↦ V x * Real.exp (s * f x)) (Measure.pi P))
    (hV : 0 ≤ᵐ[Measure.pi P] V)
    (h : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (V x)) :
    (Measure.pi P).entropy (fun x ↦ Real.exp (s * f x)) ≤
      s ^ 2 / 2 * ∫ x, V x * Real.exp (s * f x) ∂Measure.pi P := by
  have hent := ofReal_entropy_exp_pi_le_sum_lintegral_drop (hf.const_mul s)
    (integrable_mul_mul_exp_mul hfe)
  simp only [← mul_sub] at hent
  refine entropy_exp_pi_le_of_le_mul hf (by positivity) hV hVe
    (k := fun d ↦ Real.exp (-max (s * d) 0) + max (s * d) 0 - 1) (w := fun d ↦ max d 0 ^ 2)
    (by fun_prop) hent (.of_forall fun x i ↦ .of_forall fun y ↦ ?_) h
  have h1 : max (s * (f x - f (update x i y))) 0 = s * max (f x - f (update x i y)) 0 := by
    rw [mul_max_of_nonneg _ _ hs, mul_zero]
  have h2 := Real.exp_neg_le_tangent_add_sq (v := 0)
    (mul_nonneg hs (le_max_right (f x - f (update x i y)) 0)) le_rfl
  simp only [h1]
  rw [neg_zero, Real.exp_zero] at h2
  linarith

/-- **The entropy under a bound for the mean squared rises.** Let `V` bound the sum of the mean
squared rises `r = (f (update x i y) - f x)₊`, and let `exp (s r) (s r - 1) + 1 ≤ c r²`. Then
`Ent(exp (s f)) ≤ c E[V exp (s f)]` for `s ≥ 0`. The constant `c` depends on a bound for the rises,
since the exponential at the resampled point is estimated by the one at the point itself. -/
theorem entropy_exp_pi_le_of_sum_lintegral_rise_le (hf : Measurable f) {s c : ℝ} (hs : 0 ≤ s)
    (hc : 0 ≤ c) (hfe : Integrable (fun x ↦ f x * Real.exp (s * f x)) (Measure.pi P))
    (hVe : Integrable (fun x ↦ V x * Real.exp (s * f x)) (Measure.pi P))
    (hV : 0 ≤ᵐ[Measure.pi P] V)
    (h : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f (update x i y) - f x) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (V x))
    (hd : ∀ᵐ x ∂Measure.pi P, ∀ i, ∀ᵐ y ∂P i, Real.exp (s * max (f (update x i y) - f x) 0) *
      (s * max (f (update x i y) - f x) 0 - 1) + 1 ≤ c * max (f (update x i y) - f x) 0 ^ 2) :
    (Measure.pi P).entropy (fun x ↦ Real.exp (s * f x)) ≤
      c * ∫ x, V x * Real.exp (s * f x) ∂Measure.pi P := by
  have hent := ofReal_entropy_exp_pi_le_sum_lintegral_rise (hf.const_mul s)
    (integrable_mul_mul_exp_mul hfe)
  have h1 (a b : ℝ) : max (s * a - s * b) 0 = s * max (a - b) 0 := by
    rw [← mul_sub, mul_max_of_nonneg _ _ hs, mul_zero]
  simp only [h1] at hent
  have h2 (a b : ℝ) : -(b - a) = a - b := neg_sub b a
  refine entropy_exp_pi_le_of_le_mul hf hc hV hVe
    (k := fun d ↦ Real.exp (s * max (-d) 0) * (s * max (-d) 0 - 1) + 1)
    (w := fun d ↦ max (-d) 0 ^ 2) (by fun_prop) ?_ ?_ ?_
  · simpa only [h2] using hent
  · simpa only [h2] using hd
  · simpa only [h2] using h

/-- **The entropy under a bound for the squared drops.** Under the assumptions of
`memLp_and_variance_pi_le_integral_of_sum_sq_max_le`, `Ent(exp (s f)) ≤ s² / 2 E[V exp (s f)]` for
`s ≥ 0`. -/
theorem entropy_exp_pi_le_of_sum_sq_max_le (hf : Measurable f) {s : ℝ} (hs : 0 ≤ s)
    (hfe : Integrable (fun x ↦ f x * Real.exp (s * f x)) (Measure.pi P))
    (hVe : Integrable (fun x ↦ V x * Real.exp (s * f x)) (Measure.pi P))
    (h : ∀ᵐ x ∂Measure.pi P, ∀ᵐ y ∂Measure.pi P,
      ∑ i, max (f x - f (update x i (y i))) 0 ^ 2 ≤ V x) :
    (Measure.pi P).entropy (fun x ↦ Real.exp (s * f x)) ≤
      s ^ 2 / 2 * ∫ x, V x * Real.exp (s * f x) ∂Measure.pi P := by
  refine entropy_exp_pi_le_of_sum_lintegral_le hf hs hfe hVe ?_
    (h.mono fun x hx ↦ sum_lintegral_sq_max_le hf hx)
  filter_upwards [h] with x hx
  obtain ⟨y, hy⟩ := hx.exists
  exact (Finset.sum_nonneg fun i _ ↦ sq_nonneg _).trans hy

end ProbabilityTheory

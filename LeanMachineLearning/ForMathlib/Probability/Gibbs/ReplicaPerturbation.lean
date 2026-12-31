/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.DensityPerturbation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.ProductDensityL1
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
public import Mathlib.Algebra.Order.Chebyshev
import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegralRatio
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedPi

/-!
# Replica averages under a small perturbation of the weight

If `ρ` is a probability measure and `δ` a bounded energy, the `ι`-replica average of an observable
under `ρ.tilted δ` is close to that under `ρ` when `ρ(δ²)` is small, with an exponential factor in
the sup norm of `δ` only.  The bound follows from the weighted tilt comparison
`abs_integral_tilted_sub_integral_tilted_le_weighted` and `Measure.pi_tilted`.

* `MeasureTheory.abs_integral_pi_tilted_sub_le`: the comparison.

For weights that are only integrable, normalized replica averages are Lipschitz in the weight for
the `L¹` distance.

* `MeasureTheory.abs_inv_pow_mul_integral_pi_le`: normalized averages of a bounded function are
  bounded.
* `MeasureTheory.abs_inv_pow_mul_integral_pi_sub_le`: the comparison of two integrable weights.
* `MeasureTheory.abs_inv_pow_mul_integral_pi_min_sub_le`: the comparison of a square-integrable
  weight with its truncation.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

/-- **Replica averages under a small bounded energy perturbation.** Let `ρ` be a probability
measure and `δ` a measurable energy with `|δ| ≤ S`. For an `ι`-replica observable `F` bounded by
`A`, the average over `ι` independent copies of `ρ.tilted δ` differs from that over `ρ` by at most
`e^{2 |ι| S} (l A² + l⁻¹ |ι|² ρ(δ²)) / 2` for every `l > 0`. -/
theorem abs_integral_pi_tilted_sub_le {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (ρ : Measure X) [IsProbabilityMeasure ρ] {δ : X → ℝ} (hδ : Measurable δ) {S : ℝ}
    (hS : ∀ x, |δ x| ≤ S) {F : (ι → X) → ℝ} (hF : Measurable F) {A : ℝ} (hA : ∀ τ, |F τ| ≤ A)
    {l : ℝ} (hl : 0 < l) :
    |∫ τ, F τ ∂(Measure.pi fun _ : ι => ρ.tilted δ) - ∫ τ, F τ ∂(Measure.pi fun _ : ι => ρ)| ≤
      Real.exp (2 * ((Fintype.card ι : ℝ) * S)) *
        ((l * A ^ 2 + l⁻¹ * ((Fintype.card ι : ℝ) ^ 2 * ∫ x, δ x ^ 2 ∂ρ)) / 2) := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure ρ
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS x₀)
  have hw0 : 0 ≤ (Fintype.card ι : ℝ) * S := by positivity
  have hW : Measurable fun τ : ι → X => ∑ i, δ (τ i) :=
    Finset.measurable_sum _ fun i _ => hδ.comp (measurable_pi_apply i)
  have hWb (τ : ι → X) : |∑ i, δ (τ i)| ≤ (Fintype.card ι : ℝ) * S :=
    Finset.abs_sum_le_card_mul_of_abs_le _ fun i => hS (τ i)
  have h := abs_integral_tilted_sub_integral_tilted_le_weighted
    (ν := Measure.pi fun _ : ι => ρ) (W₀ := fun _ => 0) (W₁ := fun τ => ∑ i, δ (τ i)) (g := F)
    aemeasurable_const hW.aemeasurable hF.aemeasurable (w := (Fintype.card ι : ℝ) * S) (G := A)
    (ae_of_all _ fun _ => by simpa using hw0) (ae_of_all _ hWb) (ae_of_all _ hA) hl
  rw [← pi_tilted_eq_tilted_pi (μ := ρ) (E := δ), show (fun _ : ι → X => (0 : ℝ)) = 0 from rfl,
    tilted_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  have hFm : ∫ τ, F τ ^ 2 ∂(Measure.pi fun _ : ι => ρ) ≤ A ^ 2 := by
    have : ∀ τ, F τ ^ 2 ≤ A ^ 2 := fun τ => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hA τ) 2
    calc _ ≤ ∫ τ, A ^ 2 ∂(Measure.pi fun _ : ι => ρ) :=
          integral_mono_of_nonneg (ae_of_all _ fun τ => sq_nonneg _) (integrable_const _)
            (ae_of_all _ this)
      _ = A ^ 2 := by simp
  have hδ2 : ∫ τ, (∑ i, δ (τ i) - 0) ^ 2 ∂(Measure.pi fun _ : ι => ρ) ≤
      (Fintype.card ι : ℝ) ^ 2 * ∫ x, δ x ^ 2 ∂ρ := by
    have hi (i : ι) : Integrable (fun τ : ι → X => δ (τ i) ^ 2) (Measure.pi fun _ : ι => ρ) :=
      integrable_of_measurable_bound (M := S ^ 2)
        ((hδ.comp (measurable_pi_apply i)).pow_const 2) fun τ => by
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hS _) 2
    have hpt (τ : ι → X) : (∑ i, δ (τ i) - 0) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, δ (τ i) ^ 2 := by
      rw [sub_zero]
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => δ (τ i))
    calc _ ≤ ∫ τ, (Fintype.card ι : ℝ) * ∑ i, δ (τ i) ^ 2 ∂(Measure.pi fun _ : ι => ρ) :=
          integral_mono_of_nonneg (ae_of_all _ fun τ => sq_nonneg _)
            ((integrable_finsetSum _ fun i _ => hi i).const_mul _) (ae_of_all _ hpt)
      _ = (Fintype.card ι : ℝ) * ∑ i : ι, ∫ τ, δ (τ i) ^ 2 ∂(Measure.pi fun _ : ι => ρ) := by
          rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i]
      _ = (Fintype.card ι : ℝ) ^ 2 * ∫ x, δ x ^ 2 ∂ρ := by
          have : ∀ i : ι, ∫ τ, δ (τ i) ^ 2 ∂(Measure.pi fun _ : ι => ρ) = ∫ x, δ x ^ 2 ∂ρ :=
            fun i => (measurePreserving_eval (fun _ : ι => ρ) i)
              |>.integral_comp_of_aestronglyMeasurable (g := fun x => δ x ^ 2)
                (hδ.pow_const 2).aestronglyMeasurable
          simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have := mul_le_mul_of_nonneg_left hFm hl.le
  have := mul_le_mul_of_nonneg_left hδ2 (inv_nonneg.2 hl.le)
  linarith

/-- **Normalized replica averages of a bounded function are bounded.** Let `W ≥ 0` be a weight and
let `|F| ≤ A` be an observable of `|ι|` replicas. The replica average of `F` for the weight `W`,
divided by the power `|ι|` of `∫ W`, is at most `A` in absolute value. If `W` is not integrable, the
average is `0` or there are no replicas. -/
theorem abs_inv_pow_mul_integral_pi_le {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {ρ : Measure X} [SigmaFinite ρ] {W : X → ℝ} (hW0 : ∀ x, 0 ≤ W x) {F : (ι → X) → ℝ} {A : ℝ}
    (hA0 : 0 ≤ A) (hA : ∀ τ, |F τ| ≤ A) :
    |(∫ x, W x ∂ρ)⁻¹ ^ Fintype.card ι *
      ∫ τ, F τ * ∏ i, W (τ i) ∂(Measure.pi fun _ : ι => ρ)| ≤ A := by
  have h := norm_inv_integral_smul_integral_smul_le (μ := Measure.pi fun _ : ι => ρ)
    (w := fun τ => ∏ i, W (τ i)) (f := F)
    (ae_of_all _ fun τ => Finset.prod_nonneg fun i _ => hW0 _) hA0 (ae_of_all _ hA)
  simpa only [integral_fintype_prod_eq_pow, inv_pow, smul_eq_mul, Real.norm_eq_abs, mul_comm (F _)]
    using h

/-- **Normalized replica averages depend on the weight in a Lipschitz way in `L¹`.** Let `W, W' ≥ 0`
be integrable weights with positive integrals, and let `|F| ≤ A` be an observable of `|ι|` replicas.
The normalized replica averages of `F` for the two weights differ by at most
`2 |ι| A ∫ |W - W'| / ∫ W'`. -/
theorem abs_inv_pow_mul_integral_pi_sub_le {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {ρ : Measure X} [SigmaFinite ρ] {W W' : X → ℝ} (hW : Integrable W ρ) (hW' : Integrable W' ρ)
    (hW0 : ∀ x, 0 ≤ W x) (hW'0 : ∀ x, 0 ≤ W' x) (hpos : 0 < ∫ x, W x ∂ρ)
    (hpos' : 0 < ∫ x, W' x ∂ρ) {F : (ι → X) → ℝ}
    (hF : AEStronglyMeasurable F (Measure.pi fun _ : ι => ρ)) {A : ℝ} (hA : ∀ τ, |F τ| ≤ A) :
    |(∫ x, W x ∂ρ)⁻¹ ^ Fintype.card ι * ∫ τ, F τ * ∏ i, W (τ i) ∂(Measure.pi fun _ : ι => ρ) -
      (∫ x, W' x ∂ρ)⁻¹ ^ Fintype.card ι * ∫ τ, F τ * ∏ i, W' (τ i) ∂(Measure.pi fun _ : ι => ρ)| ≤
      A * (Fintype.card ι * (2 * (∫ x, |W x - W' x| ∂ρ) / ∫ x, W' x ∂ρ)) := by
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have hi {w : X → ℝ} (hw : Integrable w ρ) :
      Integrable (fun τ : ι → X => ∏ i, w (τ i) / ∫ x, w x ∂ρ) (Measure.pi fun _ : ι => ρ) :=
    Integrable.fintype_prod (f := fun (_ : ι) x => w x / ∫ x, w x ∂ρ) fun _ => hw.div_const _
  have hFi {w : X → ℝ} (hw : Integrable w ρ) : Integrable
      (fun τ : ι → X => F τ * ∏ i, w (τ i) / ∫ x, w x ∂ρ) (Measure.pi fun _ : ι => ρ) :=
      (hi hw).bdd_mul (c := A) hF (ae_of_all _ fun τ => (Real.norm_eq_abs _).trans_le (hA τ))
  have e (w : X → ℝ) : (∫ x, w x ∂ρ)⁻¹ ^ Fintype.card ι *
      ∫ τ, F τ * ∏ i, w (τ i) ∂(Measure.pi fun _ : ι => ρ) =
      ∫ τ, F τ * ∏ i, w (τ i) / ∫ x, w x ∂ρ ∂(Measure.pi fun _ : ι => ρ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
    ring
  rw [e, e, ← integral_sub (hFi hW) (hFi hW')]
  have hint {w : X → ℝ} (h : 0 < ∫ x, w x ∂ρ) : ∫ x, w x / ∫ x, w x ∂ρ ∂ρ = 1 := by
    rw [integral_div, div_self h.ne']
  have hd := integral_abs_prod_sub_prod_le_sum (E := fun _ : ι => X) (μ := fun _ : ι => ρ)
    (a := fun _ x => W x / ∫ x, W x ∂ρ) (b := fun _ x => W' x / ∫ x, W' x ∂ρ)
    (fun _ x => div_nonneg (hW0 x) hpos.le) (fun _ x => div_nonneg (hW'0 x) hpos'.le)
    (fun _ => hW.div_const _) (fun _ => hW'.div_const _) (fun _ => hint hpos) fun _ => hint hpos'
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hd
  have : Nonempty X := by
    by_contra h
    have := not_nonempty_iff.1 h
    simp [Measure.eq_zero_of_isEmpty] at hpos
  obtain ⟨τ₀⟩ : Nonempty (ι → X) := inferInstance
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA τ₀)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (((hi hW).sub (hi hW')).abs.const_mul A)
    (ae_of_all _ fun τ => ?_)).trans ?_
  · rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right (hA τ) (abs_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left
      (integral_abs_div_integral_sub_div_integral_le_div hW hW' hW0 hpos hpos')
      (Nat.cast_nonneg _))) hA0

/-- **Normalized replica averages change little when the weight is truncated.** Let `W ≥ c > 0` be a
square-integrable weight and let `|F| ≤ A` be an observable of `|ι|` replicas. The normalized
replica averages of `F` for the weights `min W k` and `W` differ by at most
`2 |ι| A ∫ W² / (c k)`. -/
theorem abs_inv_pow_mul_integral_pi_min_sub_le {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {ρ : Measure X} [IsProbabilityMeasure ρ] {W : X → ℝ} (hW : MemLp W 2 ρ) {c k : ℝ} (hc : 0 < c)
    (hk : c ≤ k) (hcW : ∀ x, c ≤ W x) {F : (ι → X) → ℝ}
    (hF : AEStronglyMeasurable F (Measure.pi fun _ : ι => ρ)) {A : ℝ} (hA : ∀ τ, |F τ| ≤ A) :
    |(∫ x, min (W x) k ∂ρ)⁻¹ ^ Fintype.card ι *
        ∫ τ, F τ * ∏ i, min (W (τ i)) k ∂(Measure.pi fun _ : ι => ρ) -
      (∫ x, W x ∂ρ)⁻¹ ^ Fintype.card ι * ∫ τ, F τ * ∏ i, W (τ i) ∂(Measure.pi fun _ : ι => ρ)| ≤
      A * (Fintype.card ι * (2 / c)) / k * ∫ x, W x ^ 2 ∂ρ := by
  have hk0 := hc.trans_le hk
  have hWi : Integrable W ρ := hW.integrable one_le_two
  have hmi : Integrable (fun x => min (W x) k) ρ := hWi.inf (integrable_const k)
  have hcm (x : X) : c ≤ min (W x) k := le_min (hcW x) hk
  have hpos {w : X → ℝ} (hw : Integrable w ρ) (h : ∀ x, c ≤ w x) : c ≤ ∫ x, w x ∂ρ := by
    simpa using integral_mono (integrable_const c) hw h
  have hA0 : 0 ≤ A := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure ρ
    exact (abs_nonneg _).trans (hA fun _ => x)
  have h1 : ∫ x, |min (W x) k - W x| ∂ρ ≤ (∫ x, W x ^ 2 ∂ρ) / k := by
    rw [← integral_div]
    exact integral_mono (hmi.sub hWi).abs (hW.integrable_sq.div_const _) fun x =>
      abs_min_sub_le_sq_div _ hk0
  have h2 := hpos hWi hcW
  have h3 : 0 ≤ ∫ x, |min (W x) k - W x| ∂ρ := integral_nonneg fun _ => abs_nonneg _
  refine (abs_inv_pow_mul_integral_pi_sub_le hmi hWi (fun x => hc.le.trans (hcm x))
    (fun x => hc.le.trans (hcW x)) (hc.trans_le (hpos hmi hcm)) (hc.trans_le h2) hF hA).trans ?_
  calc _ ≤ A * (Fintype.card ι * (2 * ((∫ x, W x ^ 2 ∂ρ) / k) / c)) := by gcongr
    _ = _ := by ring

end MeasureTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Model
import LeanMachineLearning.ForMathlib.Analysis.Convex.ConcaveSum
import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.OverlapLipschitz
import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.GaussianConcaveTilt
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.TiltedQuadraticShift
import LeanMachineLearning.ForMathlib.Analysis.Convex.ProductSemiconcave
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Disorder
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted.GibbsMeanFluctuation
public import Mathlib.Probability.Distributions.Poisson.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import TauCeti.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
import Statlib.ForMathlib.MeasureTheory.Constructions.Pi

/-!
# The overlap concentrates under the replica Gibbs measure and in the disorder

Talagrand's Section 6.7. The diluted Hamiltonian of concave terms is concave in the spins
(`concaveOn_dilutedEnergy`, `concaveOn_sum_dilutedEnergy`), so the Gibbs measure of `n` replicas
with the Gaussian reference measure `𝒩(0, w)` is a Gaussian tilted by a concave function, and
Maurey's inequality (`integral_sub_integral_sq_tilted_pi_pi_gaussianReal_le`) bounds the variance of
a Lipschitz function. The overlap `R σ = N⁻¹ ∑_i ∏_l f_l (σ i l)` of (6.180) is
`D^n √(n / N)`-Lipschitz (`abs_overlap_sub_le_mul_norm`, (6.183)), whence
`⟨(R - ⟨R⟩)²⟩ ≤ w D^{2n} n / N` for every realization of the disorder
(`integral_sub_integral_sq_overlap_le`).

Talagrand's proof of Lemma 6.7.7 (the Gibbs overlap is nearly constant in the disorder) applies
Lemma 4.5.2 to the random convex function
`φ (λ) = N⁻¹ log ∫ exp (-∑_l H_N(σ^l) - κ ∑ ‖σ^l‖² + λ N R)`, whose derivative at `0` is `⟨R⟩`.
Here the free energy is normalized by the Gibbs measure at `λ = 0` (`φ ω λ = N⁻¹ log ⟨exp (λ N R)⟩`;
the derivative at `0` is the same) and the Gaussian reference measure `𝒩(0, w)` carries the
confining quadratic. The curvature input is the variance bound of
`integral_sub_integral_sq_overlap_tilted_le` (concavity of (6.186)), which holds for every
realization of the disorder, so the good event is everything. The only input not proved here is
the fluctuation (4.138) of the free energy around its mean (`hmom`), which the book proves by the
martingale decomposition (6.188)-(6.191); this theorem is therefore *conditional* on it.

## Main declarations

* `SpinGlasses.concaveOn_dilutedEnergy`, `SpinGlasses.concaveOn_sum_dilutedEnergy`.
* `SpinGlasses.integral_sub_integral_sq_overlap_le`: Lemma 6.7.6, (6.182).
* `SpinGlasses.integral_sq_sub_integral_gibbs_overlap_le`: `E (⟨R⟩ - E ⟨R⟩)² ≤ 9 K √C₂`, where
  `K = 2 w D^{2n} n` and `C₂` bounds the free energy fluctuation, given `C₂ ≤ lam₀⁴ K²`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemmas 6.7.6 and 6.7.7,
  (6.182)-(6.191).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace SpinGlasses

section GibbsVariance

variable {ι κ T : Type*} [LinearOrder ι] [Fintype ι] [Fintype κ]

/-- **The energy is concave in the spins when every term is.** -/
theorem concaveOn_dilutedEnergy {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ}
    (hθ : ∀ t, ConcaveOn ℝ Set.univ (θ t)) (r : {I : Finset ι // I.card = p} → ℕ)
    (t : {I : Finset ι // I.card = p} → ℕ → T) :
    ConcaveOn ℝ Set.univ (dilutedEnergy p θ r t) := by
  refine ConcaveOn.sum convex_univ _ fun I _ => ConcaveOn.sum convex_univ _ fun k _ => ?_
  let L : (ι → ℝ) →ₗ[ℝ] (Fin p → ℝ) :=
    { toFun := fun σ => σ ∘ I.val.orderEmbOfFin I.property
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have := (hθ (t I k)).comp_linearMap L
  rw [Set.preimage_univ] at this
  exact this

/-- The replica energy `∑_l -H(σ^l)` on `ι → κ → ℝ` is concave when every term is. -/
theorem concaveOn_sum_dilutedEnergy {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ}
    (hθ : ∀ t, ConcaveOn ℝ Set.univ (θ t)) (r : {I : Finset ι // I.card = p} → ℕ)
    (t : {I : Finset ι // I.card = p} → ℕ → T) :
    ConcaveOn ℝ Set.univ fun σ : ι → κ → ℝ => ∑ l, dilutedEnergy p θ r t fun j => σ j l := by
  refine ConcaveOn.sum convex_univ _ fun l _ => ?_
  let L : (ι → κ → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun σ j => σ j l
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have := (concaveOn_dilutedEnergy hθ r t).comp_linearMap L
  rw [Set.preimage_univ] at this
  exact this

omit [LinearOrder ι] in
/-- A bound `|f l x| ≤ D` forces `0 ≤ D ^ n` (`n = |κ|`), also when there is no replica. -/
theorem pow_card_nonneg_of_abs_le {f : κ → ℝ → ℝ} {D : ℝ} (hb : ∀ l x, |f l x| ≤ D) :
    0 ≤ D ^ Fintype.card κ := by
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | hpos
  · rw [h0]; exact zero_le_one
  · obtain ⟨l⟩ := Fintype.card_pos_iff.1 hpos
    exact pow_nonneg ((abs_nonneg _).trans (hb l 0)) _

omit [LinearOrder ι] in
/-- The overlap `R σ = N⁻¹ ∑_i ∏_l f_l (σ i l)` is `D ^ n √(n / N)`-Lipschitz for the Euclidean norm
of the `ι × κ` array (Talagrand (6.183)), in the form needed for the concave-tilt variance bound. -/
theorem abs_overlap_sub_le_mul_sqrt_sum {f : κ → ℝ → ℝ} {D : ℝ} (hb : ∀ l x, |f l x| ≤ D)
    (hL : ∀ l x y, |f l x - f l y| ≤ D * |x - y|) (x y : ι → κ → ℝ) :
    |(Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (x i l) -
        (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (y i l)| ≤
      D ^ Fintype.card κ * Real.sqrt ((Fintype.card κ : ℝ) / Fintype.card ι) *
        Real.sqrt (∑ i, ∑ l, (x i l - y i l) ^ 2) := by
  have h := abs_overlap_sub_le_mul_norm f hb hL (WithLp.toLp 2 (Function.uncurry x))
    (WithLp.toLp 2 (Function.uncurry y))
  refine h.trans_eq ?_
  rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Function.uncurry_apply_pair]

omit [LinearOrder ι] in
/-- The square of the Lipschitz constant `D ^ n √(n / N)` of the overlap. -/
theorem overlap_lipschitz_constant_sq {D : ℝ} :
    (D ^ Fintype.card κ * Real.sqrt ((Fintype.card κ : ℝ) / Fintype.card ι)) ^ 2 =
      D ^ (2 * Fintype.card κ) * Fintype.card κ / Fintype.card ι := by
  rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm (Fintype.card κ) 2]
  ring

/-- **Lemma 6.7.6.** Let every term `θ t` be concave (no sign, Lipschitz or boundedness condition is
needed) and let `G` be the Gibbs measure of the `κ` replicas of the diluted model on the sites `ι`
with the Gaussian reference measure `𝒩(0, w)`: the product of the Gaussians tilted by the replica
energy. For `f_l` bounded by `D` and `D`-Lipschitz, the overlap
`R σ = N⁻¹ ∑_i ∏_l f_l (σ i l)` satisfies `⟨(R - ⟨R⟩)²⟩ ≤ w D^{2n} n / N`, for every
realization `(r, t)` of the disorder. -/
theorem integral_sub_integral_sq_overlap_le {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ}
    (hθ : ∀ t, ConcaveOn ℝ Set.univ (θ t)) {w : ℝ≥0} (hw : w ≠ 0)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (f : κ → ℝ → ℝ) {D : ℝ} (hb : ∀ l x, |f l x| ≤ D)
    (hL : ∀ l x y, |f l x - f l y| ≤ D * |x - y|)
    {G : Measure (ι → κ → ℝ)}
    (hG : G = (Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w).tilted
      fun σ => ∑ l, dilutedEnergy p θ r t fun j => σ j l) :
    Integrable (fun σ => ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (σ i l) -
        ∫ τ, (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (τ i l) ∂G) ^ 2) G ∧
      ∫ σ, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (σ i l) -
        ∫ τ, (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (τ i l) ∂G) ^ 2 ∂G ≤
      w * (D ^ (2 * Fintype.card κ) * Fintype.card κ / Fintype.card ι) := by
  subst hG
  obtain ⟨hi, hle⟩ := integral_sub_integral_sq_tilted_pi_pi_gaussianReal_le_mul hw
    (concaveOn_sum_dilutedEnergy hθ r t)
    (mul_nonneg (pow_card_nonneg_of_abs_le hb) (Real.sqrt_nonneg _))
    (abs_overlap_sub_le_mul_sqrt_sum hb hL)
  exact ⟨hi, hle.trans_eq (by rw [overlap_lipschitz_constant_sq])⟩

/-- **The variance bound for the overlap-tilted measure (Talagrand Lemma 6.7.7, (6.186)).**
Let `f_l` be `C²` with `|f_l|, |f_l'|, |f_l''| ≤ D`, `M = D ^ n (n + 1)` and `0 ≤ lam` with
`lam M w ≤ 1 / 2`. For the Gibbs measure of the `n` replicas tilted by the extra energy
`lam ∑_i ∏_l f_l (σ i l) = lam N R` (the function `φ` of the book, whose derivative is `⟨R⟩`),
`⟨(R - ⟨R⟩_lam)²⟩_lam ≤ 2 w D^{2n} n / N` for every realization of the disorder. The energy is
semiconcave, `lam N R - (lam M / 2) ‖σ‖²` being concave, and a quadratic term is moved to the
Gaussian reference measure (variance `w' = w / (1 - lam M w) ≤ 2 w`). -/
theorem integral_sub_integral_sq_overlap_tilted_le {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ}
    (hθ : ∀ t, ConcaveOn ℝ Set.univ (θ t)) {w : ℝ≥0} (hw : w ≠ 0)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (f : κ → ℝ → ℝ) {D : ℝ} (hf : ∀ l, ContDiff ℝ 2 (f l)) (hb : ∀ l x, |f l x| ≤ D)
    (hd : ∀ l x, |deriv (f l) x| ≤ D) (hdd : ∀ l x, |deriv (deriv (f l)) x| ≤ D) {lam : ℝ}
    (hlam : 0 ≤ lam)
    (hlamw : lam * (D ^ Fintype.card κ * (Fintype.card κ + 1)) * w ≤ 1 / 2)
    {G : Measure (ι → κ → ℝ)}
    (hG : G = (Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w).tilted
      fun σ => ∑ l, dilutedEnergy p θ r t (fun j => σ j l) +
        lam * ∑ i, ∏ l, f l (σ i l)) :
    Integrable (fun σ => ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (σ i l) -
        ∫ τ, (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (τ i l) ∂G) ^ 2) G ∧
      ∫ σ, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (σ i l) -
        ∫ τ, (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (τ i l) ∂G) ^ 2 ∂G ≤
      2 * w * (D ^ (2 * Fintype.card κ) * Fintype.card κ / Fintype.card ι) := by
  set M : ℝ := D ^ Fintype.card κ * (Fintype.card κ + 1) with hM
  have hDn := pow_card_nonneg_of_abs_le hb
  have hw0 : (0 : ℝ) < w := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hw)
  have hden : 0 < 1 - lam * M * w := by linarith
  set wr : ℝ := w / (1 - lam * M * w) with hwr
  have hwr0 : 0 < wr := div_pos hw0 hden
  let w' : ℝ≥0 := wr.toNNReal
  have hw'r : (w' : ℝ) = wr := Real.coe_toNNReal _ hwr0.le
  have hw' : w' ≠ 0 := by
    intro h; rw [← NNReal.coe_eq_zero, hw'r] at h; exact hwr0.ne' h
  have hc : 1 / (2 * (w' : ℝ)) = 1 / (2 * (w : ℝ)) - lam * M / 2 := by
    rw [hw'r, hwr]
    field_simp
  have hconc : ConcaveOn ℝ Set.univ fun σ : ι → κ → ℝ =>
      (∑ l, dilutedEnergy p θ r t (fun j => σ j l) + lam * ∑ i, ∏ l, f l (σ i l)) -
        lam * M / 2 * ∑ i, ∑ l, σ i l ^ 2 := by
    have h := (concaveOn_sum_dilutedEnergy (κ := κ) hθ r t).add
      (concaveOn_sum_prod_sub_sq (ι := ι) f hlam hf hb hd hdd (le_refl M))
    convert h using 1
    funext σ
    simp only [Pi.add_apply]
    ring
  have hG' : G = (Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w').tilted
      fun σ => (∑ l, dilutedEnergy p θ r t (fun j => σ j l) + lam * ∑ i, ∏ l, f l (σ i l)) -
        lam * M / 2 * ∑ i, ∑ l, σ i l ^ 2 := by
    rw [hG]
    exact pi_pi_gaussianReal_tilted_eq hw hw' hc _
  subst hG'
  obtain ⟨hi, hle⟩ := integral_sub_integral_sq_tilted_pi_pi_gaussianReal_le_mul hw' hconc
    (mul_nonneg hDn (Real.sqrt_nonneg _)) (abs_overlap_sub_le_mul_sqrt_sum hb (fun l x y => by
      have := Convex.norm_image_sub_le_of_norm_deriv_le (f := f l) (s := Set.univ) (C := D)
        (fun x _ => ((hf l).differentiable (by norm_num)) x) (fun x _ => by
          simpa [Real.norm_eq_abs] using hd l x) convex_univ (Set.mem_univ y) (Set.mem_univ x)
      simpa [Real.norm_eq_abs] using this))
  refine ⟨hi, hle.trans ?_⟩
  rw [overlap_lipschitz_constant_sq]
  have hq : 0 ≤ D ^ (2 * Fintype.card κ) * Fintype.card κ / Fintype.card ι := by
    rw [pow_mul]; positivity
  have : (w' : ℝ) ≤ 2 * w := by
    rw [hw'r, hwr, div_le_iff₀ hden]
    nlinarith
  exact mul_le_mul_of_nonneg_right this hq

end GibbsVariance

section DisorderFluctuation

open Set

universe u v

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ]

/-- **Lemma 6.7.7, conditional form (6.184).** Let `θ t` be concave and non positive, jointly
measurable in `(t, s)`, `f_l` of class `C²` with `|f_l|, |f_l'|, |f_l''| ≤ D`, `w > 0` the variance
of the Gaussian reference measure, and `lam₀ > 0` with `lam₀ M w ≤ 1 / 2`, `M = D ^ n (n + 1)`. Let
`G ω` be the Gibbs measure of the `n` replicas for the disorder `ω = (r, t)`, `⟨R⟩_ω` the Gibbs
average of `R σ = N⁻¹ ∑_i ∏_l f_l (σ i l)`, and `φ ω x = N⁻¹ log ⟨exp (x N R)⟩_ω`. If
`E (φ x - E φ x)² ≤ C₂` for `x ∈ [0, lam₀]` (the fluctuation (4.138) of the free energy) and
`C₂ ≤ lam₀⁴ K²` for some `K ≥ 2 w D^{2n} n`, then `E (⟨R⟩ - E ⟨R⟩)² ≤ 9 K √C₂`. -/
theorem integral_sq_sub_integral_gibbs_overlap_le {T : Type v} [MeasurableSpace T] {p : ℕ}
    {θ : T → (Fin p → ℝ) → ℝ} (hθm : Measurable (Function.uncurry θ))
    (hθc : ∀ t, ConcaveOn ℝ Set.univ (θ t)) (hθ0 : ∀ t s, θ t s ≤ 0)
    (ν : Measure T) [IsProbabilityMeasure ν] (lam : ℝ≥0) {w : ℝ≥0} (hw : w ≠ 0)
    (hN : 0 < Fintype.card ι) (f : κ → ℝ → ℝ) {D : ℝ} (hf : ∀ l, ContDiff ℝ 2 (f l))
    (hb : ∀ l x, |f l x| ≤ D) (hd : ∀ l x, |deriv (f l) x| ≤ D)
    (hdd : ∀ l x, |deriv (deriv (f l)) x| ≤ D) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hlam₀w : lam₀ * (D ^ Fintype.card κ * (Fintype.card κ + 1)) * w ≤ 1 / 2) {C₂ : ℝ}
    (hC₂0 : 0 ≤ C₂)
    (hmom : ∀ x ∈ Icc 0 lam₀, ∫ ω, ((Fintype.card ι : ℝ)⁻¹ * cgf (fun σ : ι → κ → ℝ =>
          ∑ i, ∏ l, f l (σ i l)) ((Measure.pi fun _ : ι => Measure.pi fun _ : κ =>
            gaussianReal 0 w).tilted fun σ => ∑ l, dilutedEnergy p θ (fun I => (ω I).1)
              (fun I => (ω I).2) fun j => σ j l) x -
        ∫ ω', (Fintype.card ι : ℝ)⁻¹ * cgf (fun σ : ι → κ → ℝ => ∑ i, ∏ l, f l (σ i l))
          ((Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w).tilted
            fun σ => ∑ l, dilutedEnergy p θ (fun I => (ω' I).1) (fun I => (ω' I).2)
              fun j => σ j l) x
          ∂dilutedDisorder ι p ν lam) ^ 2
        ∂dilutedDisorder ι p ν lam ≤ C₂)
    {Kv : ℝ} (hKv : 2 * w * (D ^ (2 * Fintype.card κ) * Fintype.card κ) ≤ Kv)
    (hC₂ : C₂ ≤ lam₀ ^ 4 * Kv ^ 2) :
    ∫ ω, ((∫ σ, (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (σ i l)
          ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w).tilted
            fun σ => ∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
              fun j => σ j l) -
        ∫ ω', ∫ σ, (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∏ l, f l (σ i l)
          ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 w).tilted
            fun σ => ∑ l, dilutedEnergy p θ (fun I => (ω' I).1) (fun I => (ω' I).2)
              fun j => σ j l
          ∂dilutedDisorder ι p ν lam) ^ 2
      ∂dilutedDisorder ι p ν lam ≤
      9 * (Kv * √C₂) := by
  have hNpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have hfm (l : κ) : Measurable (f l) := (hf l).continuous.measurable
  have hEm : Measurable (Function.uncurry fun (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T))
      (σ : ι → κ → ℝ) => ∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
        fun j => σ j l) := Finset.measurable_sum _ fun l _ =>
    measurable_dilutedEnergy_comp p hθm measurable_fst (by fun_prop)
  have hE0 (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) (σ : ι → κ → ℝ) :
      ∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) (fun j => σ j l) ≤ 0 :=
    sum_nonpos fun l _ => dilutedEnergy_nonpos hθ0 _ _ _
  have hXb (σ : ι → κ → ℝ) : |∑ i, ∏ l, f l (σ i l)| ≤ Fintype.card ι * D ^ Fintype.card κ :=
    Finset.abs_sum_le_card_mul_of_abs_le _ fun _ => univ.abs_prod_le_pow_card fun l _ => hb l _
  have hD : 0 ≤ D ^ Fintype.card κ :=
    (abs_nonneg _).trans (univ.abs_prod_le_pow_card fun l _ => hb l 0)
  have hKv0 : 0 ≤ Kv := le_trans (by rw [pow_mul]; positivity) hKv
  have key := integral_sq_sub_integral_gibbs_mean_le (P := dilutedDisorder ι p ν lam) hEm hE0
    (X := fun σ : ι → κ → ℝ => ∑ i, ∏ l, f l (σ i l)) (by fun_prop) hXb (inv_nonneg.2 hNpos.le)
    hlam₀ (mul_nonneg hKv0 hNpos.le) (fun ω t ht => ?_) hC₂0 hmom
    (by rwa [mul_comm Kv, inv_mul_cancel_left₀ hNpos.ne'])
  · simp only [integral_const_mul] at key ⊢
    refine key.trans_eq ?_
    rw [mul_comm Kv, inv_mul_cancel_left₀ hNpos.ne']
    norm_num
  · rw [tilted_tilted (integrable_exp_of_ae_le hEm.of_uncurry_left.aemeasurable
      (ae_of_all _ (hE0 ω)))]
    have h := (integral_sub_integral_sq_overlap_tilted_le hθc hw (fun I => (ω I).1)
      (fun I => (ω I).2) f hf hb hd hdd ht.1 (le_trans (by gcongr; exact ht.2) hlam₀w) rfl).2
    simp only [integral_const_mul, ← mul_sub, mul_pow] at h
    have h' := mul_le_mul_of_nonneg_left h (sq_nonneg (Fintype.card ι : ℝ))
    have hcancel (x : ℝ) :
        (Fintype.card ι : ℝ) ^ 2 * ((Fintype.card ι : ℝ)⁻¹ ^ 2 * x) = x := by field_simp
    rw [hcancel] at h'
    refine h'.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hKv hNpos.le))
    field_simp

end DisorderFluctuation

end SpinGlasses

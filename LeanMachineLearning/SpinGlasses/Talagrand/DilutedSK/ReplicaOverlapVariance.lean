/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Model
public import LeanMachineLearning.ForMathlib.Analysis.Convex.ConcaveSum
public import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.OverlapLipschitz
public import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.GaussianConcaveTilt
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.TiltedQuadraticShift
public import LeanMachineLearning.ForMathlib.Analysis.Convex.ProductSemiconcave

/-!
# Lemma 6.7.6: the overlap concentrates under the replica Gibbs measure

Talagrand's Section 6.7. The diluted Hamiltonian of concave terms is concave in the spins
(`concaveOn_dilutedEnergy`, `concaveOn_sum_dilutedEnergy`), so the Gibbs measure of `n` replicas
with the Gaussian reference measure `𝒩(0, w)` is a Gaussian tilted by a concave function, and
Maurey's inequality (`integral_sub_integral_sq_tilted_pi_pi_gaussianReal_le`) bounds the variance of
a Lipschitz function. The overlap `R σ = N⁻¹ ∑_i ∏_l f_l (σ i l)` of (6.180) is
`D^n √(n / N)`-Lipschitz (`abs_overlap_sub_le_mul_norm`, (6.183)), whence
`⟨(R - ⟨R⟩)²⟩ ≤ w D^{2n} n / N` for every realization of the disorder
(`integral_sub_integral_sq_overlap_le`).

## Main declarations

* `SpinGlasses.concaveOn_dilutedEnergy`, `SpinGlasses.concaveOn_sum_dilutedEnergy`.
* `SpinGlasses.integral_sub_integral_sq_overlap_le`: Lemma 6.7.6, (6.182).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 6.7.6.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SpinGlasses

variable {ι κ T : Type*} [LinearOrder ι] [Fintype ι] [Fintype κ]

/-- **The energy is concave in the spins when every term is.** -/
theorem concaveOn_dilutedEnergy {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ}
    (hθ : ∀ t, ConcaveOn ℝ Set.univ (θ t)) (r : {I : Finset ι // I.card = p} → ℕ)
    (t : {I : Finset ι // I.card = p} → ℕ → T) :
    ConcaveOn ℝ Set.univ (dilutedEnergy p θ r t) := by
  refine ConcaveOn.sum convex_univ _ fun I _ => ConcaveOn.sum convex_univ _ fun k _ => ?_
  let L : (ι → ℝ) →ₗ[ℝ] (Fin p → ℝ) :=
    { toFun := fun σ => σ ∘ I.1.orderEmbOfFin I.2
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
  have hM0 : 0 ≤ M := mul_nonneg hDn (by positivity)
  have hw0 : (0 : ℝ) < w := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hw)
  have hx : lam * M * w ≤ 1 / 2 := hlamw
  have hx0 : 0 ≤ lam * M * w := by positivity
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

end SpinGlasses

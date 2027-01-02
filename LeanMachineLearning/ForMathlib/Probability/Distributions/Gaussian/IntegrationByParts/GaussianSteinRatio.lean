/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector

import TauCeti.Analysis.Calculus.Deriv.InvPow
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExpMulBound
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Gaussian integration by parts for a ratio with a normalizer

Talagrand's cavity computation (Section 2.3, the "term created by the denominator") integrates by
parts a quantity `F(X) / Z(Y)^n`, where the numerator `F` depends on one Gaussian family `X` and
the normalizer `Z` on another family `Y` (`Z` is positive and bounded below). With `W` a centered
Gaussian variable jointly Gaussian with `(X, Y)` (the families `X`, `Y` may have any mean),

`𝔼[W F(X) / Z(Y)^n] = ∑ₗ 𝔼[W Xₗ] 𝔼[∂ₗF(X) / Z(Y)^n]
  - n ∑ₘ 𝔼[W Yₘ] 𝔼[F(X) ∂ₘZ(Y) / Z(Y)^{n+1}]`.

All of these are instances of the integration by parts of `F(X) H(Z(Y))`.

* `integral_smul_comp_smul_eq_integral_fderiv`: `F(X) H(Z(Y))` for vector-valued `X`, `Y`, `F`.
* `integral_mul_mul_comp_eq_sum`: its coordinate form.
* `integral_mul_div_pow_eq_sum`: `H(t) = t⁻ⁿ`.
* `integral_mul_div_pow_mul_comp_log_eq_sum`, `integral_mul_div_mul_comp_log_eq_sum`:
  `H(t) = t⁻ⁿ G(log t)` when `Z ∈ [z₀, z₁]` (`z₀ > 0`).
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

section Product

variable {E E' V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup V] [NormedSpace ℝ V] {F : E → V} {Z : E' → ℝ}
  {s : Set ℝ} {H H' : ℝ → ℝ}

/-- The derivative of `(x, y) ↦ H(Z(y)) F(x)`. -/
private theorem hasFDerivAt_comp_snd_smul_comp_fst (hF : Differentiable ℝ F)
    (hZ : Differentiable ℝ Z) (hZs : ∀ y, Z y ∈ s) (hH : ∀ t ∈ s, HasDerivAt H (H' t) t)
    (p : E × E') :
    HasFDerivAt (fun p : E × E' => H (Z p.2) • F p.1)
      (H (Z p.2) • (fderiv ℝ F p.1).comp (ContinuousLinearMap.fst ℝ E E') +
        ((H' (Z p.2) • fderiv ℝ Z p.2).comp (ContinuousLinearMap.snd ℝ E E')).smulRight
          (F p.1)) p :=
  (((hH _ (hZs p.2)).comp_hasFDerivAt p.2 (hZ p.2).hasFDerivAt).comp p hasFDerivAt_snd).smul
    ((hF p.1).hasFDerivAt.comp p hasFDerivAt_fst)

/-- The derivative of `(x, y) ↦ H(Z(y)) F(x)` in the direction `v`. -/
private theorem fderiv_comp_snd_smul_comp_fst_apply (hF : Differentiable ℝ F)
    (hZ : Differentiable ℝ Z) (hZs : ∀ y, Z y ∈ s) (hH : ∀ t ∈ s, HasDerivAt H (H' t) t)
    (p v : E × E') :
    fderiv ℝ (fun p : E × E' => H (Z p.2) • F p.1) p v =
      H (Z p.2) • fderiv ℝ F p.1 v.1 + (H' (Z p.2) * fderiv ℝ Z p.2 v.2) • F p.1 := by
  rw [(hasFDerivAt_comp_snd_smul_comp_fst hF hZ hZs hH p).fderiv]
  simp

variable {C c D d DZ dZ M M' : ℝ}

omit [NormedSpace ℝ E] [NormedSpace ℝ E'] in
/-- If `H` is bounded on the range of `Z`, then `(x, y) ↦ H(Z(y)) F(x)` grows at most
exponentially when `F` does. -/
private theorem norm_comp_snd_smul_comp_fst_le (hFg : ∀ x, ‖F x‖ ≤ C * Real.exp (c * ‖x‖))
    (hZs : ∀ y, Z y ∈ s) (hHb : ∀ t ∈ s, |H t| ≤ M) (p : E × E') :
    ‖H (Z p.2) • F p.1‖ ≤ M * |C| * Real.exp (|c| * ‖p‖) := by
  rw [norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul (hHb _ (hZs _)) ((hFg _).trans
    (Real.mul_exp_mul_le_abs_mul_exp_abs_mul C c (norm_nonneg _) (norm_fst_le p)))
    (norm_nonneg _) ((abs_nonneg _).trans (hHb _ (hZs 0)))

/-- If `H` and `H'` are bounded on the range of `Z`, then the derivative of
`(x, y) ↦ H(Z(y)) F(x)` grows at most exponentially when `F`, `DF` and `DZ` do. -/
private theorem norm_fderiv_comp_snd_smul_comp_fst_le (hF : Differentiable ℝ F)
    (hFg : ∀ x, ‖F x‖ ≤ C * Real.exp (c * ‖x‖))
    (hFg' : ∀ x, ‖fderiv ℝ F x‖ ≤ D * Real.exp (d * ‖x‖)) (hZ : Differentiable ℝ Z)
    (hZg : ∀ y, ‖fderiv ℝ Z y‖ ≤ DZ * Real.exp (dZ * ‖y‖)) (hZs : ∀ y, Z y ∈ s)
    (hH : ∀ t ∈ s, HasDerivAt H (H' t) t) (hHb : ∀ t ∈ s, |H t| ≤ M)
    (hH'b : ∀ t ∈ s, |H' t| ≤ M') (p : E × E') :
    ‖fderiv ℝ (fun p : E × E' => H (Z p.2) • F p.1) p‖ ≤
      (M * |D| + M' * |DZ| * |C|) * Real.exp ((|d| + |dZ| + |c|) * ‖p‖) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hHb _ (hZs 0))
  have hM' : 0 ≤ M' := (abs_nonneg _).trans (hH'b _ (hZs 0))
  set R := Real.exp ((|d| + |dZ| + |c|) * ‖p‖) with hR
  have hD : ‖fderiv ℝ F p.1‖ ≤ |D| * R := (hFg' _).trans
    (Real.mul_exp_mul_le_mul_exp_mul (le_abs_self D) (abs_nonneg D)
      (by linarith [le_abs_self d, abs_nonneg dZ, abs_nonneg c]) (by positivity)
      (norm_nonneg _) (norm_fst_le p))
  have hZC : ‖fderiv ℝ Z p.2‖ * ‖F p.1‖ ≤ |DZ| * |C| * R := by
    refine (mul_le_mul ((hZg _).trans (Real.mul_exp_mul_le_abs_mul_exp_abs_mul DZ dZ
      (norm_nonneg _) (norm_snd_le p))) ((hFg _).trans (Real.mul_exp_mul_le_abs_mul_exp_abs_mul
        C c (norm_nonneg _) (norm_fst_le p))) (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm, ← Real.exp_add, ← add_mul]
    exact Real.mul_exp_mul_le_mul_exp_mul le_rfl (by positivity) (by linarith [abs_nonneg d])
      (by positivity) (norm_nonneg _) le_rfl
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [fderiv_comp_snd_smul_comp_fst_apply hF hZ hZs hH]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, norm_mul, Real.norm_eq_abs]
  calc |H (Z p.2)| * ‖fderiv ℝ F p.1 v.1‖ + |H' (Z p.2)| * ‖fderiv ℝ Z p.2 v.2‖ * ‖F p.1‖
      ≤ M * (‖fderiv ℝ F p.1‖ * ‖v‖) + M' * (‖fderiv ℝ Z p.2‖ * ‖v‖) * ‖F p.1‖ := by
        gcongr
        · exact hHb _ (hZs _)
        · exact (fderiv ℝ F p.1).le_opNorm_of_le (norm_fst_le v)
        · exact hH'b _ (hZs _)
        · exact (fderiv ℝ Z p.2).le_opNorm_of_le (norm_snd_le v)
    _ = (M * ‖fderiv ℝ F p.1‖ + M' * (‖fderiv ℝ Z p.2‖ * ‖F p.1‖)) * ‖v‖ := by ring
    _ ≤ (M * (|D| * R) + M' * (|DZ| * |C| * R)) * ‖v‖ := by gcongr
    _ = _ := by ring

end Product

/-- **Gaussian integration by parts for `F(X) H(Z(Y))`**, vector-valued. Let `(W, X, Y)` be a
Gaussian vector with `W` centered, `F` differentiable with exponential growth, `Z` a differentiable
function with values in `s` and derivative of exponential growth, and `H` differentiable on `s`
with `H` and `H'` bounded on `s`. Then
`𝔼[W H(Z(Y)) F(X)] = 𝔼[H(Z(Y)) DF(X)(𝔼[W X])] + 𝔼[H'(Z(Y)) DZ(Y)(𝔼[W Y]) F(X)]`. -/
theorem integral_smul_comp_smul_eq_integral_fderiv {Ω E E' V : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {W : Ω → ℝ} {X : Ω → E} {Y : Ω → E'}
    (hWXY : HasGaussianLaw (fun ω => (W ω, X ω, Y ω)) P) (hW : ∫ ω, W ω ∂P = 0)
    {F : E → V} (hF : Differentiable ℝ F) {C c D d : ℝ}
    (hFg : ∀ x, ‖F x‖ ≤ C * Real.exp (c * ‖x‖))
    (hFg' : ∀ x, ‖fderiv ℝ F x‖ ≤ D * Real.exp (d * ‖x‖))
    {Z : E' → ℝ} (hZ : Differentiable ℝ Z) {DZ dZ : ℝ}
    (hZg : ∀ y, ‖fderiv ℝ Z y‖ ≤ DZ * Real.exp (dZ * ‖y‖))
    {s : Set ℝ} (hZs : ∀ y, Z y ∈ s) {H H' : ℝ → ℝ} (hH : ∀ t ∈ s, HasDerivAt H (H' t) t)
    {M M' : ℝ} (hHb : ∀ t ∈ s, |H t| ≤ M) (hH'b : ∀ t ∈ s, |H' t| ≤ M') :
    ∫ ω, W ω • (H (Z (Y ω)) • F (X ω)) ∂P =
      (∫ ω, H (Z (Y ω)) • fderiv ℝ F (X ω) (∫ ω', W ω' • X ω' ∂P) ∂P) +
        ∫ ω, (H' (Z (Y ω)) * fderiv ℝ Z (Y ω) (∫ ω', W ω' • Y ω' ∂P)) • F (X ω) ∂P := by
  have hXY : HasGaussianLaw (fun ω => (X ω, Y ω)) P := hWXY.snd
  have hWX : Integrable (fun ω => W ω • X ω) P :=
    memLp_one_iff_integrable.1 (hWXY.fst.memLp_two.smul hXY.fst.memLp_two)
  have hWY : Integrable (fun ω => W ω • Y ω) P :=
    memLp_one_iff_integrable.1 (hWXY.fst.memLp_two.smul hXY.snd.memLp_two)
  have hΦd : Differentiable ℝ fun p : E × E' => H (Z p.2) • F p.1 := fun p =>
    (hasFDerivAt_comp_snd_smul_comp_fst hF hZ hZs hH p).differentiableAt
  have hΦ' := norm_fderiv_comp_snd_smul_comp_fst_le hF hFg hFg' hZ hZg hZs hH hHb hH'b
  have h := integral_smul_comp_eq_integral_fderiv_apply (X := fun ω => (X ω, Y ω)) hWXY hW
    hΦd (norm_comp_snd_smul_comp_fst_le hFg hZs hHb) hΦ'
  rw [show ∫ ω, W ω • (X ω, Y ω) ∂P = (∫ ω, W ω • X ω ∂P, ∫ ω, W ω • Y ω ∂P) from
    integral_pair hWX hWY] at h
  set a := ∫ ω, W ω • X ω ∂P
  set b := ∫ ω, W ω • Y ω ∂P
  have h1 := hXY.integrable_fderiv_apply_of_exp_growth hΦd hΦ' (a, 0)
  have h2 := hXY.integrable_fderiv_apply_of_exp_growth hΦd hΦ' (0, b)
  simp only [fderiv_comp_snd_smul_comp_fst_apply hF hZ hZs hH, map_zero, smul_zero, mul_zero,
    zero_smul, add_zero, zero_add] at h h1 h2
  rwa [integral_add h1 h2] at h

variable {Ω κ₁ κ₂ κ₃ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [Finite κ₁] [Fintype κ₂] [Fintype κ₃] [DecidableEq κ₂] [DecidableEq κ₃]

omit [Fintype κ₂] [Fintype κ₃] [DecidableEq κ₂] [DecidableEq κ₃] in
/-- One variable of a block and two other blocks of a Gaussian family, as a Gaussian triple. -/
private theorem hasGaussianLaw_prodMk_of_sumElim [Finite κ₂] [Finite κ₃] {W : κ₁ → Ω → ℝ}
    {X : κ₂ → Ω → ℝ} {Y : κ₃ → Ω → ℝ}
    (hWXY : HasGaussianLaw (fun ω s => Sum.elim W (Sum.elim X Y) s ω) P)
    (i : κ₁) : HasGaussianLaw (fun ω => (W i ω, (fun l => X l ω), fun m => Y m ω)) P :=
  have := Fintype.ofFinite κ₁
  have := Fintype.ofFinite κ₂
  have := Fintype.ofFinite κ₃
  hWXY.map_fun ((ContinuousLinearMap.proj (Sum.inl i)).prod
    ((ContinuousLinearMap.pi fun l => ContinuousLinearMap.proj (Sum.inr (Sum.inl l))).prod
      (ContinuousLinearMap.pi fun m => ContinuousLinearMap.proj (Sum.inr (Sum.inr m)))))

/-- **Gaussian integration by parts for `F(X) H(Z(Y))`**, coordinate form. With `(W, X, Y)` a
Gaussian family in which `W i` is centered,
`𝔼[W i F(X) H(Z(Y))] = ∑ₗ 𝔼[W i Xₗ] 𝔼[∂ₗF(X) H(Z(Y))]
  + ∑ₘ 𝔼[W i Yₘ] 𝔼[F(X) ∂ₘZ(Y) H'(Z(Y))]`. -/
theorem integral_mul_mul_comp_eq_sum {W : κ₁ → Ω → ℝ} {X : κ₂ → Ω → ℝ} {Y : κ₃ → Ω → ℝ}
    (hWXY : HasGaussianLaw (fun ω s => Sum.elim W (Sum.elim X Y) s ω) P) {i : κ₁}
    (hW : ∫ ω, W i ω ∂P = 0)
    {F : (κ₂ → ℝ) → ℝ} (hF : Differentiable ℝ F) {C c : ℝ}
    (hFg : ∀ x, |F x| ≤ C * Real.exp (c * ∑ l, |x l|)) {D d : κ₂ → ℝ}
    (hFg' : ∀ l x, |fderiv ℝ F x (Pi.single l 1)| ≤ D l * Real.exp (d l * ∑ l, |x l|))
    {Z : (κ₃ → ℝ) → ℝ} (hZ : Differentiable ℝ Z) {DZ dZ : κ₃ → ℝ}
    (hZg : ∀ m y, |fderiv ℝ Z y (Pi.single m 1)| ≤ DZ m * Real.exp (dZ m * ∑ m, |y m|))
    {s : Set ℝ} (hZs : ∀ y, Z y ∈ s) {H H' : ℝ → ℝ} (hH : ∀ t ∈ s, HasDerivAt H (H' t) t)
    {M M' : ℝ} (hHb : ∀ t ∈ s, |H t| ≤ M) (hH'b : ∀ t ∈ s, |H' t| ≤ M') :
    ∫ ω, W i ω * (F (fun l => X l ω) * H (Z fun m => Y m ω)) ∂P =
      (∑ l, (∫ ω, W i ω * X l ω ∂P) *
        ∫ ω, fderiv ℝ F (fun k => X k ω) (Pi.single l 1) * H (Z fun m => Y m ω) ∂P) +
      ∑ m, (∫ ω, W i ω * Y m ω ∂P) *
        ∫ ω, F (fun l => X l ω) * fderiv ℝ Z (fun k => Y k ω) (Pi.single m 1) *
          H' (Z fun k => Y k ω) ∂P := by
  have htrip := hasGaussianLaw_prodMk_of_sumElim hWXY i
  have hXYG : HasGaussianLaw (fun ω => ((fun l => X l ω), fun m => Y m ω)) P := htrip.snd
  have hFn (x : κ₂ → ℝ) := (hFg x).trans (mul_exp_mul_sum_abs_le_mul_exp_norm C c x)
  have hF' := norm_fderiv_le_of_abs_fderiv_pi_single_le hFg'
  have hZ' := norm_fderiv_le_of_abs_fderiv_pi_single_le hZg
  have h := integral_smul_comp_smul_eq_integral_fderiv htrip hW hF hFn hF' hZ hZ' hZs hH hHb hH'b
  have hcovX : ∀ l, (∫ ω, W i ω • (fun l => X l ω) ∂P) l = ∫ ω, W i ω * X l ω ∂P :=
    integral_smul_pi_apply_eq_integral_mul htrip.fst.memLp_two hXYG.fst.memLp_two
  have hcovY : ∀ m, (∫ ω, W i ω • (fun m => Y m ω) ∂P) m = ∫ ω, W i ω * Y m ω ∂P :=
    integral_smul_pi_apply_eq_integral_mul htrip.fst.memLp_two hXYG.snd.memLp_two
  -- the partial derivatives of `H(Z(y)) F(x)` are integrable
  have hi (v : (κ₂ → ℝ) × (κ₃ → ℝ)) := hXYG.integrable_fderiv_apply_of_exp_growth
    (fun p => (hasFDerivAt_comp_snd_smul_comp_fst hF hZ hZs hH p).differentiableAt)
    (norm_fderiv_comp_snd_smul_comp_fst_le hF hFn hF' hZ hZ' hZs hH hHb hH'b) v
  simp only [fderiv_comp_snd_smul_comp_fst_apply hF hZ hZs hH] at hi
  have hi1 (l : κ₂) : Integrable (fun ω =>
      fderiv ℝ F (fun k => X k ω) (Pi.single l 1) * H (Z fun m => Y m ω)) P :=
    (hi (Pi.single l 1, 0)).congr (ae_of_all _ fun ω => by simp [mul_comm])
  have hi2 (m : κ₃) : Integrable (fun ω => F (fun l => X l ω) *
      fderiv ℝ Z (fun k => Y k ω) (Pi.single m 1) * H' (Z fun k => Y k ω)) P :=
    (hi (0, Pi.single m 1)).congr (ae_of_all _ fun ω => by
      simp only [map_zero, smul_eq_mul]
      ring)
  have e1 : ∀ ω, H (Z fun m => Y m ω) • fderiv ℝ F (fun k => X k ω)
        (∫ ω, W i ω • (fun l => X l ω) ∂P) =
      ∑ l, (∫ ω, W i ω * X l ω ∂P) *
        (fderiv ℝ F (fun k => X k ω) (Pi.single l 1) * H (Z fun m => Y m ω)) := fun ω => by
    rw [ContinuousLinearMap.apply_eq_sum_smul_single (fderiv ℝ F _), smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hcovX l, smul_eq_mul]
    ring
  have e2 : ∀ ω, (H' (Z fun m => Y m ω) * fderiv ℝ Z (fun k => Y k ω)
        (∫ ω, W i ω • (fun m => Y m ω) ∂P)) • F (fun l => X l ω) =
      ∑ m, (∫ ω, W i ω * Y m ω ∂P) * (F (fun l => X l ω) *
        fderiv ℝ Z (fun k => Y k ω) (Pi.single m 1) * H' (Z fun k => Y k ω)) := fun ω => by
    rw [ContinuousLinearMap.apply_eq_sum_smul_single (fderiv ℝ Z _), smul_eq_mul, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hcovY m, smul_eq_mul]
    ring
  simp only [e1, e2] at h
  rw [integral_finsetSum _ fun l _ => (hi1 l).const_mul _,
    integral_finsetSum _ fun m _ => (hi2 m).const_mul _] at h
  simp only [integral_const_mul, smul_eq_mul] at h
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_)) h
  ring

/-- **Gaussian integration by parts with a normalizer:** the case `H(t) = t⁻ⁿ` of
`integral_mul_mul_comp_eq_sum`, for a normalizer `Z ≥ z₀ > 0`. -/
theorem integral_mul_div_pow_eq_sum {W : κ₁ → Ω → ℝ} {X : κ₂ → Ω → ℝ} {Y : κ₃ → Ω → ℝ}
    (hWXY : HasGaussianLaw (fun ω s => Sum.elim W (Sum.elim X Y) s ω) P) {i : κ₁}
    (hW : ∫ ω, W i ω ∂P = 0)
    {F : (κ₂ → ℝ) → ℝ} (hF : Differentiable ℝ F) {C c : ℝ}
    (hFg : ∀ x, |F x| ≤ C * Real.exp (c * ∑ l, |x l|)) {D d : κ₂ → ℝ}
    (hFg' : ∀ l x, |fderiv ℝ F x (Pi.single l 1)| ≤ D l * Real.exp (d l * ∑ l, |x l|))
    {Z : (κ₃ → ℝ) → ℝ} (hZ : Differentiable ℝ Z) {z₀ : ℝ} (hz₀ : 0 < z₀)
    (hZb : ∀ y, z₀ ≤ Z y) {DZ dZ : κ₃ → ℝ}
    (hZg : ∀ m y, |fderiv ℝ Z y (Pi.single m 1)| ≤ DZ m * Real.exp (dZ m * ∑ m, |y m|))
    (n : ℕ) :
    ∫ ω, W i ω * (F (fun l => X l ω) / Z (fun m => Y m ω) ^ n) ∂P =
      (∑ l, (∫ ω, W i ω * X l ω ∂P) *
        ∫ ω, fderiv ℝ F (fun k => X k ω) (Pi.single l 1) / Z (fun m => Y m ω) ^ n ∂P) -
      n * ∑ m, (∫ ω, W i ω * Y m ω ∂P) *
        ∫ ω, F (fun l => X l ω) * fderiv ℝ Z (fun k => Y k ω) (Pi.single m 1) /
          Z (fun k => Y k ω) ^ (n + 1) ∂P := by
  have hpos : ∀ t ∈ Set.Ici z₀, 0 < t := fun t ht => hz₀.trans_le ht
  have hinv : ∀ (k : ℕ), ∀ t ∈ Set.Ici z₀, |(t ^ k)⁻¹| ≤ (z₀ ^ k)⁻¹ := fun k t ht => by
    rw [abs_of_pos (inv_pos.2 (pow_pos (hpos t ht) k))]
    exact inv_anti₀ (pow_pos hz₀ k) (pow_le_pow_left₀ hz₀.le ht k)
  have h := integral_mul_mul_comp_eq_sum hWXY hW hF hFg hFg' hZ hZg (s := Set.Ici z₀)
    hZb (H := fun t => (t ^ n)⁻¹) (H' := fun t => -(n * (t ^ (n + 1))⁻¹))
    (fun t ht => by
      simpa only [inv_pow, neg_mul] using TauCeti.hasDerivAt_inv_pow n (hpos t ht).ne')
    (hinv n)
    (M' := n * (z₀ ^ (n + 1))⁻¹) (fun t ht => by
      rw [abs_neg, abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (hinv (n + 1) t ht) (Nat.cast_nonneg n))
  have hneg : ∀ m, (∫ ω, W i ω * Y m ω ∂P) * ∫ ω, F (fun l => X l ω) *
        fderiv ℝ Z (fun k => Y k ω) (Pi.single m 1) *
          -((n : ℝ) * (Z (fun k => Y k ω) ^ (n + 1))⁻¹) ∂P =
      -((n : ℝ) * ((∫ ω, W i ω * Y m ω ∂P) * ∫ ω, F (fun l => X l ω) *
        fderiv ℝ Z (fun k => Y k ω) (Pi.single m 1) / Z (fun k => Y k ω) ^ (n + 1) ∂P)) := by
    intro m
    rw [mul_left_comm (n : ℝ), ← integral_const_mul (n : ℝ), ← mul_neg, ← integral_neg]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    ring
  simp only [hneg] at h
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← sub_eq_add_neg] at h
  simpa only [div_eq_mul_inv] using h

/-- **Gaussian integration by parts for `(F(X) / Z(Y)^n) * G(log Z(Y))`**, the case
`H(t) = t⁻ⁿ G(log t)` of `integral_mul_mul_comp_eq_sum`.
With `(W, X, Y)` jointly Gaussian and `W i` centered, `F` bounded with bounded partials,
`Z ∈ [z₀, z₁]` (`z₀ > 0`) with bounded partials, and `G : ℝ → ℝ` differentiable on
`[log z₀, log z₁]` with `|G|`, `|deriv G|` bounded there,
`𝔼[W (F(X) / Z(Y)^n) G(log Z(Y))] =
  ∑_l 𝔼[W X_l] 𝔼[(∂_l F(X) / Z(Y)^n) G(log Z(Y))]
  + ∑_m 𝔼[W Y_m] 𝔼[(F(X) ∂_m Z(Y) / Z(Y)^{n+1}) (G'(log Z(Y)) - n G(log Z(Y)))]`. -/
theorem integral_mul_div_pow_mul_comp_log_eq_sum
    {W : κ₁ → Ω → ℝ} {X : κ₂ → Ω → ℝ} {Y : κ₃ → Ω → ℝ}
    (hWXY : HasGaussianLaw (fun ω s => Sum.elim W (Sum.elim X Y) s ω) P) {i : κ₁}
    (hW : ∫ ω, W i ω ∂P = 0)
    {F : (κ₂ → ℝ) → ℝ} (hF : Differentiable ℝ F) {CF : ℝ} (hFb : ∀ x, |F x| ≤ CF)
    {DF : κ₂ → ℝ} (hFd : ∀ l x, |fderiv ℝ F x (Pi.single l 1)| ≤ DF l)
    {Z : (κ₃ → ℝ) → ℝ} (hZ : Differentiable ℝ Z) {z₀ z₁ : ℝ} (hz₀ : 0 < z₀)
    (hZb : ∀ y, z₀ ≤ Z y) (hZu : ∀ y, Z y ≤ z₁)
    {DZ : κ₃ → ℝ} (hZd : ∀ m y, |fderiv ℝ Z y (Pi.single m 1)| ≤ DZ m)
    {G : ℝ → ℝ} (hG : ∀ t ∈ Set.Icc (Real.log z₀) (Real.log z₁), DifferentiableAt ℝ G t)
    {CG CG' : ℝ}
    (hGb : ∀ t ∈ Set.Icc (Real.log z₀) (Real.log z₁), |G t| ≤ CG)
    (hGd : ∀ t ∈ Set.Icc (Real.log z₀) (Real.log z₁), |deriv G t| ≤ CG')
    (n : ℕ) :
    ∫ ω, W i ω * ((F (fun l => X l ω) / Z (fun m => Y m ω) ^ n) *
        G (Real.log (Z (fun m => Y m ω)))) ∂P =
      (∑ l, (∫ ω, W i ω * X l ω ∂P) *
        ∫ ω, (fderiv ℝ F (fun k => X k ω) (Pi.single l 1) / Z (fun m => Y m ω) ^ n) *
          G (Real.log (Z (fun m => Y m ω))) ∂P) +
      (∑ m, (∫ ω, W i ω * Y m ω ∂P) *
        ∫ ω, (F (fun l => X l ω) * fderiv ℝ Z (fun k => Y k ω) (Pi.single m 1) /
          Z (fun k => Y k ω) ^ (n + 1)) *
            (deriv G (Real.log (Z (fun k => Y k ω))) -
              (n : ℝ) * G (Real.log (Z (fun k => Y k ω)))) ∂P) := by
  have hmem : ∀ t ∈ Set.Icc z₀ z₁, Real.log t ∈ Set.Icc (Real.log z₀) (Real.log z₁) :=
    fun t ht => ⟨Real.log_le_log hz₀ ht.1, Real.log_le_log (hz₀.trans_le ht.1) ht.2⟩
  have hpos : ∀ t ∈ Set.Icc z₀ z₁, 0 < t := fun t ht => hz₀.trans_le ht.1
  have hinv : ∀ (k : ℕ), ∀ t ∈ Set.Icc z₀ z₁, |(t ^ k)⁻¹| ≤ (z₀ ^ k)⁻¹ := fun k t ht => by
    rw [abs_of_pos (inv_pos.2 (pow_pos (hpos t ht) k))]
    exact inv_anti₀ (pow_pos hz₀ k) (pow_le_pow_left₀ hz₀.le ht.1 k)
  have hH : ∀ t ∈ Set.Icc z₀ z₁, HasDerivAt (fun t : ℝ => (t ^ n)⁻¹ * G (Real.log t))
      ((t ^ (n + 1))⁻¹ * (deriv G (Real.log t) - n * G (Real.log t))) t := fun t ht => by
    have ht0 := (hpos t ht).ne'
    have hp : HasDerivAt (fun t : ℝ => (t ^ n)⁻¹) (-(n * (t ^ (n + 1))⁻¹)) t := by
      simpa only [inv_pow, neg_mul] using TauCeti.hasDerivAt_inv_pow n ht0
    refine (hp.mul
      ((hG _ (hmem t ht)).hasDerivAt.comp t (Real.hasDerivAt_log ht0))).congr_deriv ?_
    rw [pow_succ, mul_inv]
    simp only [Function.comp_apply]
    ring
  have h := integral_mul_mul_comp_eq_sum hWXY hW hF (C := CF) (c := 0)
    (fun x => by simpa using hFb x) (D := DF) (d := fun _ => 0)
    (fun l x => by simpa using hFd l x) hZ (DZ := DZ) (dZ := fun _ => 0)
    (fun m y => by simpa using hZd m y) (s := Set.Icc z₀ z₁) (fun y => ⟨hZb y, hZu y⟩) hH
    (M := (z₀ ^ n)⁻¹ * CG) (fun t ht =>
      abs_mul_le_mul_of_abs_le (hinv n t ht) (hGb _ (hmem t ht)))
    (M' := (z₀ ^ (n + 1))⁻¹ * (CG' + n * CG)) (fun t ht => by
      rw [abs_mul]
      refine mul_le_mul (hinv (n + 1) t ht) ((abs_sub _ _).trans
        (add_le_add (hGd _ (hmem t ht)) ?_)) (abs_nonneg _)
        (inv_nonneg.2 (pow_nonneg hz₀.le _))
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (hGb _ (hmem t ht)) (Nat.cast_nonneg n))
  have e0 : ∀ a z g : ℝ, a / z ^ n * g = a * ((z ^ n)⁻¹ * g) := fun a z g => by ring
  have e1 : ∀ a z g : ℝ, a / z ^ (n + 1) * g = a * ((z ^ (n + 1))⁻¹ * g) := fun a z g => by ring
  simp only [e0, e1]
  exact h

/-- **Gaussian integration by parts for `(F(X) / Z(Y)) * G(log Z(Y))`** (`n = 1` specialization). -/
theorem integral_mul_div_mul_comp_log_eq_sum
    {W : κ₁ → Ω → ℝ} {X : κ₂ → Ω → ℝ} {Y : κ₃ → Ω → ℝ}
    (hWXY : HasGaussianLaw (fun ω s => Sum.elim W (Sum.elim X Y) s ω) P) {i : κ₁}
    (hW : ∫ ω, W i ω ∂P = 0)
    {F : (κ₂ → ℝ) → ℝ} (hF : Differentiable ℝ F) {CF : ℝ} (hFb : ∀ x, |F x| ≤ CF)
    {DF : κ₂ → ℝ} (hFd : ∀ l x, |fderiv ℝ F x (Pi.single l 1)| ≤ DF l)
    {Z : (κ₃ → ℝ) → ℝ} (hZ : Differentiable ℝ Z) {z₀ z₁ : ℝ} (hz₀ : 0 < z₀)
    (hZb : ∀ y, z₀ ≤ Z y) (hZu : ∀ y, Z y ≤ z₁)
    {DZ : κ₃ → ℝ} (hZd : ∀ m y, |fderiv ℝ Z y (Pi.single m 1)| ≤ DZ m)
    {G : ℝ → ℝ} (hG : ∀ t ∈ Set.Icc (Real.log z₀) (Real.log z₁), DifferentiableAt ℝ G t)
    {CG CG' : ℝ}
    (hGb : ∀ t ∈ Set.Icc (Real.log z₀) (Real.log z₁), |G t| ≤ CG)
    (hGd : ∀ t ∈ Set.Icc (Real.log z₀) (Real.log z₁), |deriv G t| ≤ CG') :
    ∫ ω, W i ω * ((F (fun l => X l ω) / Z (fun m => Y m ω)) *
        G (Real.log (Z (fun m => Y m ω)))) ∂P =
      (∑ l, (∫ ω, W i ω * X l ω ∂P) *
        ∫ ω, (fderiv ℝ F (fun k => X k ω) (Pi.single l 1) / Z (fun m => Y m ω)) *
          G (Real.log (Z (fun m => Y m ω))) ∂P) +
      (∑ m, (∫ ω, W i ω * Y m ω ∂P) *
        ∫ ω, (F (fun l => X l ω) * fderiv ℝ Z (fun k => Y k ω) (Pi.single m 1) /
          Z (fun k => Y k ω) ^ 2) *
            (deriv G (Real.log (Z (fun k => Y k ω))) - G (Real.log (Z (fun k => Y k ω)))) ∂P) := by
  simpa only [pow_one, Nat.cast_one, one_mul] using
    integral_mul_div_pow_mul_comp_log_eq_sum hWXY hW hF hFb hFd hZ hz₀ hZb hZu hZd
      hG hGb hGd 1

end ProbabilityTheory

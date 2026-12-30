/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.SeriesWithinSet
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.Elliptope
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.WeightedExpTsum
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianExp
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.PositivityComparison
public import TauCeti.Probability.Distributions.Gaussian.Affine
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogTsum
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.FreeEnergyComparison

/-!
# Guerra's interpolation for a weighted set

Guerra's upper bound for the free energy compares two Gaussian fields on pairs `(s, a)`: a spin
configuration `s`, and a leaf `a` of a Ruelle cascade. At one end of the interpolation the energies
of `s` and of `a` are added, so the partition function is a product. At the other end the energy is
linear in the spins, with an external field that depends on `a`.

The comparison does not use the structure of the two sets. It holds for every finite set `S` with an
overlap that is a kernel of scalar products, and for every countable set `A` with positive weights
and an overlap with values in `[0, 1]`. It is proved for finite subsets of `A` by the Gaussian
comparison up to negative overlaps (`PositivityComparison.lean`), and then for `A` by a limit.

The function `ξ` enters through one inequality, which follows from the existence of supporting lines
on `[0, 1]`. Neither derivatives nor power series are needed.

## Main declarations

* `SpinGlasses.integrable_log_tsum_mul_sum_exp`: free energies of countable weighted families are
  limits of the free energies of finite ones.
* `SpinGlasses.add_integral_log_tsum_le_of_forall_finset`: an inequality for all finite sets of
  indices holds for the whole index set.
* `SpinGlasses.integral_log_sum_exp_add_integral_log_tsum_le_of_covariance`: the comparison for
  any three Gaussian fields, with a constant error.
* `SpinGlasses.exists_forall_integral_log_sum_exp_add_integral_log_tsum_le`: the interpolation
  bound.
* `SpinGlasses.mul_sub_sub_le_mul_negPart`: the inequality for `ξ`.
* `SpinGlasses.continuousOn_and_monotoneOn_mixed_pSpin`: the functions `ξ'` and `θ` of a mixed
  `p`-spin model are continuous and nondecreasing.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 3.4.
* [F. Guerra, *Broken replica symmetry bounds in the mean field spin glass model*,
  Comm. Math. Phys. 233, 2003].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped Matrix

namespace SpinGlasses

/-- **The free energy of a countable weighted family of finite Gaussian systems.**  Let `X a s` be
Gaussian variables with second moments at most `v`, and let `w a` be nonnegative weights with a
finite sum, not all zero. Then `log ∑ₐ w(a) ∑ₛ exp X(a, s)` is integrable, and its mean is the limit
of the means for finite sets of indices `a`. -/
theorem integrable_log_tsum_mul_sum_exp {A S Ω : Type*} [Countable A] [Fintype S] [Nonempty S]
    [MeasurableSpace Ω] {P : Measure Ω} {X : A → S → Ω → ℝ} {v : ℝ}
    (hX : ∀ a s, HasGaussianLaw (X a s) P) (hv : ∀ a s, ∫ ω, X a s ω ^ 2 ∂P ≤ v) {w : A → ℝ}
    (hw0 : ∀ a, 0 ≤ w a) (hw : Summable w) {a₀ : A} (ha₀ : 0 < w a₀) :
    Integrable (fun ω => Real.log (∑' a, w a * ∑ s, Real.exp (X a s ω))) P ∧
      Tendsto (fun F : Finset A => ∫ ω, Real.log (∑ a ∈ F, w a * ∑ s, Real.exp (X a s ω)) ∂P)
        atTop (𝓝 (∫ ω, Real.log (∑' a, w a * ∑ s, Real.exp (X a s ω)) ∂P)) := by
  have hP := (hX a₀ (Classical.arbitrary S)).isProbabilityMeasure
  obtain ⟨hI, hs, hlog⟩ := integrable_and_summable_integral_mul_sum_exp (P := P) (H := X)
    (fun a s => by simpa using (hX a s).integrable_exp_mul_gaussianReal 1)
    (fun a s => (hX a s).integral_exp_le (hv a s)) hw0 hw ha₀ fun s => (hX a₀ s).integrable
  exact integrable_log_tsum_and_tendsto_integral_log_sum
    (fun a => ae_of_all _ fun ω => mul_nonneg (hw0 a) (by positivity)) hI hs
    (ae_of_all _ fun ω => mul_pos ha₀ (by positivity)) hlog

/-- **Restricting the finite sums to a subset decreases the free energy** of a countable weighted
family of finite Gaussian systems. -/
theorem integral_log_tsum_mul_sum_exp_le_of_subset {A S Ω : Type*} [Countable A] [Nonempty A]
    [Fintype S] [MeasurableSpace Ω] {P : Measure Ω} {X : A → S → Ω → ℝ} {v : ℝ}
    (hX : ∀ a s, HasGaussianLaw (X a s) P) (hv : ∀ a s, ∫ ω, X a s ω ^ 2 ∂P ≤ v) {w : A → ℝ}
    (hw0 : ∀ a, 0 < w a) (hw : Summable w) {T : Finset S} (hT : T.Nonempty) :
    ∫ ω, Real.log (∑' a, w a * ∑ s ∈ T, Real.exp (X a s ω)) ∂P ≤
      ∫ ω, Real.log (∑' a, w a * ∑ s, Real.exp (X a s ω)) ∂P := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have := hT.to_subtype
  have : Nonempty S := hT.to_type
  have hX' (F : Finset A) (hF : a₀ ∈ F) {S' : Type _} [Fintype S'] [Nonempty S'] (φ : S' → S) :
      Integrable (fun ω => Real.log (∑ a ∈ F, w a * ∑ s, Real.exp (X a (φ s) ω))) P := by
    have h := (integrable_log_tsum_mul_sum_exp (A := F) (X := fun a s => X a (φ s))
      (fun a s => hX a _) (fun a s => hv a _) (w := fun a => w a) (fun a => (hw0 a).le)
      (hasSum_fintype _).summable (a₀ := ⟨a₀, hF⟩) (hw0 _)).1
    exact h.congr (.of_forall fun ω => by
      dsimp only
      rw [tsum_fintype, Finset.sum_coe_sort F fun a => w a * ∑ s, Real.exp (X a (φ s) ω)])
  have h1 := (integrable_log_tsum_mul_sum_exp (X := fun a (s : T) => X a s)
    (fun a s => hX a _) (fun a s => hv a _) (fun a => (hw0 a).le) hw (hw0 a₀)).2
  have h2 := (integrable_log_tsum_mul_sum_exp hX hv (fun a => (hw0 a).le) hw (hw0 a₀)).2
  have hT' (a : A) (ω : Ω) : ∑ s : T, Real.exp (X a s ω) = ∑ s ∈ T, Real.exp (X a s ω) :=
    Finset.sum_coe_sort T fun s => Real.exp (X a s ω)
  simp only [hT'] at h1
  refine le_of_tendsto_of_tendsto h1 h2 ((Filter.eventually_finset_mem_atTop a₀).mono
    fun F hF => ?_)
  have h3 := hX' F hF ((↑) : T → S)
  simp only [hT'] at h3
  refine integral_mono h3 (hX' F hF id) fun ω => Real.log_le_log ?_ ?_
  · exact Finset.sum_pos (fun a _ => mul_pos (hw0 a)
      (Finset.sum_pos (fun _ _ => Real.exp_pos _) hT)) ⟨a₀, hF⟩
  · exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => (Real.exp_pos _).le) (hw0 a).le

section WeightedComparison

variable {A S Ω₂ Ω₃ : Type*} [Countable A] [Fintype S] [Nonempty S] [MeasurableSpace Ω₂]
  [MeasurableSpace Ω₃] {P₂ : Measure Ω₂} {P₃ : Measure Ω₃} {W : A → Ω₂ → ℝ} {X : S × A → Ω₃ → ℝ}
  {v : ℝ} {w : A → ℝ}

/-- **From finite sets of indices to a countable weighted set.**  An inequality between the free
energies of two Gaussian systems with the weights `w a`, up to additive constants, holds for the
whole index set if it holds for all finite subsets. -/
theorem add_integral_log_tsum_le_of_forall_finset [Nonempty A]
    (hW : ∀ a, HasGaussianLaw (W a) P₂) (hX : ∀ x, HasGaussianLaw (X x) P₃)
    (hWv : ∀ a, ∫ ω, W a ω ^ 2 ∂P₂ ≤ v) (hXv : ∀ x, ∫ ω, X x ω ^ 2 ∂P₃ ≤ v)
    (hw0 : ∀ a, 0 < w a) (hw : Summable w) {C₁ C₂ : ℝ}
    (h : ∀ F : Finset A, F.Nonempty →
      C₁ + ∫ ω, Real.log (∑ a ∈ F, w a * Real.exp (W a ω)) ∂P₂ ≤
        ∫ ω, Real.log (∑ a ∈ F, w a * ∑ s, Real.exp (X (s, a) ω)) ∂P₃ + C₂) :
    C₁ + ∫ ω, Real.log (∑' a, w a * Real.exp (W a ω)) ∂P₂ ≤
      ∫ ω, Real.log (∑' a, w a * ∑ s, Real.exp (X (s, a) ω)) ∂P₃ + C₂ := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hlW := integrable_log_tsum_mul_sum_exp (S := Unit) (X := fun a _ => W a)
    (fun a _ => hW a) (fun a _ => hWv a) (fun a => (hw0 a).le) hw (hw0 a₀)
  have hlX := integrable_log_tsum_mul_sum_exp (X := fun a s => X (s, a))
    (fun a s => hX (s, a)) (fun a s => hXv (s, a)) (fun a => (hw0 a).le) hw (hw0 a₀)
  simp only [univ_unique, sum_singleton] at hlW
  exact le_of_tendsto_of_tendsto (hlW.2.const_add _) (hlX.2.add_const _)
    ((eventually_finset_mem_atTop a₀).mono fun F hF => h F ⟨a₀, hF⟩)

/-- **Gaussian comparison with a countable weighted set.**  Let `H` be a centered Gaussian field on
a finite set `S`, let `W` be one on a countable set `A` with the weights `w`, and let `X` be one on
`S × A`. Let `D` be the covariance of the independent sum `H(s) + W(a)` minus the covariance of `X`.
If `D(x, x) - D(x, y) ≤ δ` for all `x, y`, then for every bias `b` on `S`

`𝔼 log ∑ₛ exp (H(s) + b(s)) + 𝔼 log ∑ₐ w(a) exp W(a) ≤
  𝔼 log ∑ₐ w(a) ∑ₛ exp (X(s, a) + b(s)) + δ / 2`. -/
theorem integral_log_sum_exp_add_integral_log_tsum_le_of_covariance [Nonempty A] {Ω₁ : Type*}
    [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} {H : S → Ω₁ → ℝ} {δ : ℝ}
    (hH : HasGaussianLaw (fun ω s => H s ω) P₁) (hW : IsGaussianProcess W P₂)
    (hX : IsGaussianProcess X P₃) (hH0 : ∀ s, ∫ ω, H s ω ∂P₁ = 0)
    (hW0 : ∀ a, ∫ ω, W a ω ∂P₂ = 0) (hX0 : ∀ x, ∫ ω, X x ω ∂P₃ = 0)
    (hWv : ∀ a, ∫ ω, W a ω ^ 2 ∂P₂ ≤ v) (hXv : ∀ x, ∫ ω, X x ω ^ 2 ∂P₃ ≤ v)
    (hle : ∀ x y, (∫ ω, H x.1 ω * H x.1 ω ∂P₁ + ∫ ω, W x.2 ω * W x.2 ω ∂P₂ -
        ∫ ω, X x ω * X x ω ∂P₃) -
      (∫ ω, H x.1 ω * H y.1 ω ∂P₁ + ∫ ω, W x.2 ω * W y.2 ω ∂P₂ - ∫ ω, X x ω * X y ω ∂P₃) ≤ δ)
    (b : S → ℝ) (hw0 : ∀ a, 0 < w a) (hw : Summable w) :
    ∫ ω, Real.log (∑ s, Real.exp (H s ω + b s)) ∂P₁ +
        ∫ ω, Real.log (∑' a, w a * Real.exp (W a ω)) ∂P₂ ≤
      ∫ ω, Real.log (∑' a, w a * ∑ s, Real.exp (X (s, a) ω + b s)) ∂P₃ + δ / 2 := by
  have := hX.isProbabilityMeasure
  obtain ⟨B, hB⟩ := (Set.finite_range fun s => b s ^ 2).bddAbove
  have hbias (x : S × A) : ∫ ω, (X x ω + b x.1) ^ 2 ∂P₃ ≤ v + B := by
    rw [integral_add_const_sq (hX.hasGaussianLaw_eval x).memLp_two (hX0 x)]
    exact add_le_add (hXv x) (hB ⟨x.1, rfl⟩)
  refine add_integral_log_tsum_le_of_forall_finset (X := fun x ω => X x ω + b x.1)
    (v := max v (v + B)) hW.hasGaussianLaw_eval
    (fun x => (hX.hasGaussianLaw_eval x).add_const _) (fun a => (hWv a).trans (le_max_left _ _))
    (fun x => (hbias x).trans (le_max_right _ _)) hw0 hw fun F hF => ?_
  have := hF.to_subtype
  have key := integral_log_sum_exp_add_sub_le_half_of_covariance
    (X := fun (x : S × F) => X (x.1, x.2)) (Y₂ := fun a : F => W a)
    (hX.comp_right fun x : S × F => (x.1, (x.2 : A))).hasGaussianLaw_pi hH
    (hW.comp_right ((↑) : F → A)).hasGaussianLaw_pi (fun x => hX0 _) hH0 (fun a => hW0 a)
    (fun x y => hle (x.1, x.2) (y.1, y.2)) b fun a => Real.log (w a)
  have hlog : ∀ (a : A) (t : ℝ), Real.exp (t + Real.log (w a)) = w a * Real.exp t := fun a t => by
    rw [Real.exp_add, Real.exp_log (hw0 a), mul_comm]
  simp only [← add_assoc, hlog, Fintype.sum_prod_type_right, ← mul_sum] at key
  simp only [← sum_coe_sort F]
  linarith

end WeightedComparison
universe u v w z₁ z₂ z₃

/-- **Guerra's interpolation for any weighted set.**  Let `S` be a finite set with an overlap `R`
(`R s s = 1`, and the powers of `R` are kernels of scalar products), and let `A` be a countable set
with positive weights `w` of finite sum and with an overlap `Q` in `[0, 1]`, `Q a a = 1`. Let `H`,
`W` and `X` be centered Gaussian fields on `S`, `A` and `S × A` with the covariances `N ξ(R)`, `N
θ(Q)` and `N R ξ'(Q)`. If `x ξ'(q) - ξ(x) - θ(q) ≤ L x⁻` for `x ∈ [-1, 1]` and `q ∈ [0, 1]`, with
`ξ(1) + θ(1) = ξ'(1)`, then

`𝔼 log ∑ₛ exp H(s) + 𝔼 log ∑ₐ w(a) exp W(a) ≤ 𝔼 log ∑ₐ w(a) ∑ₛ exp X(s, a) + N L δ + C`,

where `C` depends only on `δ > 0`. In the proof of Theorem 3.5 of the book, `S` is the set of spin
configurations and `A` the set of leaves of a Ruelle cascade; neither is needed for this step. -/
theorem exists_forall_integral_log_sum_exp_add_integral_log_tsum_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ {S : Type u} [Fintype S] [Nonempty S] {ρ : ℕ → Type w} [∀ p, Fintype (ρ p)]
      {c : S → ∀ p, ρ p → ℝ} {R : S → S → ℝ},
      (∀ s s' p, c s p ⬝ᵥ c s' p = R s s' ^ (p + 1)) → (∀ s, R s s = 1) →
      ∀ {A : Type v} [Countable A] [Nonempty A] {Q : A → A → ℝ}, (∀ a b, Q a b ∈ Set.Icc 0 1) →
      (∀ a, Q a a = 1) →
      ∀ {ξ ξ' θ : ℝ → ℝ} {L : ℝ}, ξ 1 + θ 1 = ξ' 1 → 0 ≤ L →
      (∀ x ∈ Set.Icc (-1) 1, ∀ q ∈ Set.Icc 0 1, x * ξ' q - ξ x - θ q ≤ L * x⁻) →
      ∀ {Ω₁ : Type z₁} {Ω₂ : Type z₂} {Ω₃ : Type z₃} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
        [MeasurableSpace Ω₃] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {P₃ : Measure Ω₃}
        {H : S → Ω₁ → ℝ} {W : A → Ω₂ → ℝ} {X : S × A → Ω₃ → ℝ} {N : ℝ}, 0 ≤ N →
      HasGaussianLaw (fun ω s => H s ω) P₁ → IsGaussianProcess W P₂ → IsGaussianProcess X P₃ →
      (∀ s, ∫ ω, H s ω ∂P₁ = 0) → (∀ a, ∫ ω, W a ω ∂P₂ = 0) → (∀ x, ∫ ω, X x ω ∂P₃ = 0) →
      (∀ s s', ∫ ω, H s ω * H s' ω ∂P₁ = N * ξ (R s s')) →
      (∀ a b, ∫ ω, W a ω * W b ω ∂P₂ = N * θ (Q a b)) →
      (∀ x y, ∫ ω, X x ω * X y ω ∂P₃ = N * (R x.1 y.1 * ξ' (Q x.2 y.2))) →
      ∀ {w : A → ℝ}, (∀ a, 0 < w a) → Summable w →
        ∫ ω, Real.log (∑ s, Real.exp (H s ω)) ∂P₁ +
            ∫ ω, Real.log (∑' a, w a * Real.exp (W a ω)) ∂P₂ ≤
          ∫ ω, Real.log (∑' a, w a * ∑ s, Real.exp (X (s, a) ω)) ∂P₃ + N * L * δ + C := by
  obtain ⟨C, hC⟩ :=
    exists_forall_integral_log_sum_exp_le_of_covariance_le_negPart.{max u v, w, z₃, max z₁ z₂} hδ
  refine ⟨C, fun {S} _ _ ρ _ c R hc hR A _ _ Q hQ hQ1 ξ ξ' θ L h1 hL hξ Ω₁ Ω₂ Ω₃ _ _ _ P₁ P₂ P₃ H W
    X N hN hH hW hX hH0 hW0 hX0 hHc hWc hXc w hw0 hw => ?_⟩
  have := hH.isProbabilityMeasure
  have := hW.isProbabilityMeasure
  have := hX.isProbabilityMeasure
  have hHi : ∀ s, MemLp (H s) 2 P₁ := fun s => (hH.eval s).memLp_two
  have hWi : ∀ a, MemLp (W a) 2 P₂ := fun a => (hW.hasGaussianLaw_eval a).memLp_two
  have hR1 : ∀ s s', R s s' ∈ Set.Icc (-1) 1 := fun s s' =>
    abs_le.1 (Matrix.abs_le_one_of_dotProduct_eq (c := fun s => c s 0) (fun _ _ => by simp [hc]) hR
      s s')
  -- the inequality for a finite set of indices
  have hfin : ∀ F : Finset A, F.Nonempty → ∫ ω, Real.log (∑ s, Real.exp (H s ω)) ∂P₁ +
      ∫ ω, Real.log (∑ a ∈ F, w a * Real.exp (W a ω)) ∂P₂ ≤
        ∫ ω, Real.log (∑ a ∈ F, w a * ∑ s, Real.exp (X (s, a) ω)) ∂P₃ + N * L * δ + C := by
    intro F hF
    have := hF.to_subtype
    have hWF : HasGaussianLaw (fun ω (a : F) => W a ω) P₂ :=
      (hW.comp_right ((↑) : F → A)).hasGaussianLaw_pi
    have hXF : HasGaussianLaw (fun ω (x : S × F) => X (x.1, x.2) ω) P₃ :=
      (hX.comp_right fun x : S × F => (x.1, (x.2 : A))).hasGaussianLaw_pi
    obtain ⟨hY, hY0, hcov⟩ :=
      hH.add_prod_of_centered hWF hH0 (fun a => hW0 a) (κ := S × F) Prod.fst Prod.snd
    simp only [hHc, hWc] at hcov
    have key := hC (α := S × F) (c := fun x => c x.1) (K := fun x y => R x.1 y.1)
      (fun x y p => hc _ _ p) (fun x => hR _) hXF hY
      (fun x => hX0 _) hY0 (M := N * L) (by positivity)
      (fun x y => by
        simp only [hcov, hXc, hR, hQ1, one_mul, ← h1]
        nlinarith [mul_le_mul_of_nonneg_left (hξ _ (hR1 x.1 y.1) _ (hQ x.2 y.2)) hN])
      fun x => Real.log (w x.2)
    have hlog : ∀ (a : A) (t : ℝ), Real.exp (t + Real.log (w a)) = w a * Real.exp t := fun a t => by
      rw [Real.exp_add, Real.exp_log (hw0 a), mul_comm]
    have hsplit := integral_log_sum_exp_add_prod (Y₁ := H)
      (Y₂ := fun (a : F) ω => W a ω + Real.log (w a)) (fun s => (hHi s).integrable one_le_two)
      fun a => ((hWi a).integrable one_le_two).add (integrable_const _)
    simp only [← add_assoc] at hsplit
    rw [hsplit] at key
    simp only [hlog, Fintype.sum_prod_type_right, ← mul_sum] at key
    simp only [← sum_coe_sort F]
    exact key
  have hθv := le_max_left (N * θ 1) (N * ξ' 1)
  have hξv := le_max_right (N * θ 1) (N * ξ' 1)
  have key := add_integral_log_tsum_le_of_forall_finset (C₂ := N * L * δ + C)
    hW.hasGaussianLaw_eval hX.hasGaussianLaw_eval (fun a => by simpa only [sq, hWc, hQ1] using hθv)
    (fun x => by simpa only [sq, hXc, hQ1, hR, one_mul] using hξv) hw0 hw
    fun F hF => (hfin F hF).trans_eq (add_assoc _ _ _)
  exact key.trans_eq (add_assoc _ _ _).symm

section Subgradient

variable {ξ ξ' : ℝ → ℝ}

/-- If `ξ' b` is the slope of a line below the graph of `ξ` that touches it at `b`, for all `b` in
`[0, 1]`, then `ξ'` and `θ(x) = x ξ'(x) - ξ(x)` are nondecreasing on `[0, 1]`. -/
theorem mul_sub_le_of_subgradient (h : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
    ξ b + ξ' b * (a - b) ≤ ξ a) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) :
    ξ' a ≤ ξ' b ∧ a * ξ' a - ξ a ≤ b * ξ' b - ξ b := by
  have h1 := h a ha b hb
  have h2 := h b hb a ha
  have hm : ξ' a ≤ ξ' b := by
    rcases hab.eq_or_lt with rfl | hlt
    · exact le_rfl
    · refine le_of_mul_le_mul_right ?_ (sub_pos.2 hlt)
      linarith
  exact ⟨hm, by nlinarith [mul_le_mul_of_nonneg_left hm ha.1]⟩

/-- **The sign of the derivative in Guerra's interpolation.**  If `ξ` has supporting lines with the
slopes `ξ'` on `[0, 1]`, `ξ(0) = 0` and `ξ'(0) ≥ 0`, then `x ξ'(q) - ξ(x) - θ(q) ≤ 0` for `x ∈ [0,
1]`. On `[-1, 0]`, where `ξ` need not be convex, the bound is `L |x|`. -/
theorem mul_sub_sub_le_mul_negPart (h : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
    ξ b + ξ' b * (a - b) ≤ ξ a) (h0 : ξ 0 = 0) (h0' : 0 ≤ ξ' 0) {L : ℝ}
    (hL : ∀ x ∈ Set.Icc (-1 : ℝ) 0, -ξ x ≤ L * -x) {x q : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) : x * ξ' q - ξ x - (q * ξ' q - ξ q) ≤ L * x⁻ := by
  rcases le_total 0 x with h0x | hx0
  · rw [negPart_eq_zero.2 h0x, mul_zero]
    linarith [h x ⟨h0x, hx.2⟩ q hq]
  · have hm := mul_sub_le_of_subgradient h (Set.left_mem_Icc.2 zero_le_one) hq hq.1
    rw [negPart_eq_neg.2 hx0]
    have := mul_nonpos_of_nonpos_of_nonneg hx0 (h0'.trans hm.1)
    rw [h0] at hm
    linarith [hL x ⟨hx.1, hx0⟩, hm.2]

end Subgradient

/-- **The functions of a mixed `p`-spin model, with any constant term.** Let `ξ(x) = ∑ₚ a p x^p`
with `a p ≥ 0` and `∑ₚ p a p < ∞`. The functions `ξ'` and `θ(x) = x ξ'(x) - ξ(x)` of the Parisi
functional are continuous on `[-1, 1]` and nondecreasing on `[0, 1]`, and `ξ'(0) ≥ 0`. -/
theorem continuousOn_and_monotoneOn_mixed_pSpin_of_nonneg {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p)
    (hs : Summable fun p : ℕ => p * a p) :
    ContinuousOn (fun x => ∑' p : ℕ, p * a p * x ^ (p - 1)) (Set.Icc (-1) 1) ∧
      ContinuousOn (fun x => x * (∑' p : ℕ, p * a p * x ^ (p - 1)) - ∑' p, a p * x ^ p)
        (Set.Icc (-1) 1) ∧
      MonotoneOn (fun x => ∑' p : ℕ, p * a p * x ^ (p - 1)) (Set.Icc 0 1) ∧
      MonotoneOn (fun x => x * (∑' p : ℕ, p * a p * x ^ (p - 1)) - ∑' p, a p * x ^ p)
        (Set.Icc 0 1) ∧
      0 ≤ ∑' p : ℕ, p * a p * (0 : ℝ) ^ (p - 1) := by
  have hξ' := continuousOn_tsum_mul_pow hs.abs (fun p => p - 1)
  have hmul := fun x hx y hy hxy => mul_sub_le_of_subgradient
    (fun x hx y hy => tsum_mul_pow_add_mul_sub_le ha hs (x := x) (y := y) hx hy)
    (a := x) (b := y) hx hy hxy
  exact ⟨hξ', (continuousOn_id.mul hξ').sub (continuousOn_tsum_mul_pow
    (summable_of_summable_natCast_mul ha hs).abs fun p => p), fun x hx y hy hxy =>
      (hmul x hx y hy hxy).1, fun x hx y hy hxy => (hmul x hx y hy hxy).2,
    tsum_nonneg fun p => mul_nonneg (mul_nonneg p.cast_nonneg (ha p)) (by positivity)⟩

/-- **The functions of a mixed `p`-spin model.** Let `ξ(x) = ∑ₚ a p x^p` with `a p ≥ 0`, `a 0 = 0`
and `∑ₚ p a p < ∞`. The functions `ξ'` and `θ(x) = x ξ'(x) - ξ(x)` of the Parisi functional are
continuous on `[-1, 1]` and nondecreasing on `[0, 1]`, and `ξ'(0) ≥ 0` and `θ(0) = 0`. -/
theorem continuousOn_and_monotoneOn_mixed_pSpin {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (ha0 : a 0 = 0)
    (hs : Summable fun p : ℕ => p * a p) :
    ContinuousOn (fun x => ∑' p : ℕ, p * a p * x ^ (p - 1)) (Set.Icc (-1) 1) ∧
      ContinuousOn (fun x => x * (∑' p : ℕ, p * a p * x ^ (p - 1)) - ∑' p, a p * x ^ p)
        (Set.Icc (-1) 1) ∧
      MonotoneOn (fun x => ∑' p : ℕ, p * a p * x ^ (p - 1)) (Set.Icc 0 1) ∧
      MonotoneOn (fun x => x * (∑' p : ℕ, p * a p * x ^ (p - 1)) - ∑' p, a p * x ^ p)
        (Set.Icc 0 1) ∧
      0 ≤ ∑' p : ℕ, p * a p * (0 : ℝ) ^ (p - 1) ∧
      (0 : ℝ) * (∑' p : ℕ, p * a p * (0 : ℝ) ^ (p - 1)) - ∑' p, a p * (0 : ℝ) ^ p = 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := continuousOn_and_monotoneOn_mixed_pSpin_of_nonneg ha hs
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  rw [zero_mul, zero_sub, neg_eq_zero]
  exact (tsum_congr fun p => by rcases p with _ | p <;> simp [ha0]).trans tsum_zero

end SpinGlasses

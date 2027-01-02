/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathModel
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ConstraintCavityCovariance
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.Wick
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.WidelySpread
import LeanMachineLearning.SpinGlasses.Perceptron.CavityConstraint.Interpolation
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathBounds

/-!
# Averages of derivatives in the cavity in `M` on the discrete cube

Along the interpolation (9.73) the fields of the replicas are linear forms in one standard Gaussian
vector. On a good disorder, independent copies of the Gibbs measure give widely spread fields except
with exponentially small probability. Hence the mean over the Gaussians of a replica average of a
derivative of `V` is controlled by the size of `V` itself, not of the derivative (Talagrand,
*Mean Field Models for Spin Glasses*, Volume II, (9.85) and (9.86)).
-/

public section

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace Nat Matrix

namespace SpinGlasses

variable {N M n : ℕ} {t v q : ℝ}

private theorem half_min_le_add (hN : N ≠ 0) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hq1 : q ≤ 1 / 2)
    {δ : ℝ} (hδ : 0 < δ) :
    min δ 1 / 2 ≤ √(1 - v) * √(1 - q) * (√2)⁻¹ + √v * √(N / (N + 1)) * (√2)⁻¹ * δ := by
  have hhalf : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt zero_le_two]
  have h2 : (√2)⁻¹ = √(1 / 2) := by rw [one_div, Real.sqrt_inv]
  have hq' : (√2)⁻¹ ≤ √(1 - q) := by
    rw [h2]
    exact Real.sqrt_le_sqrt (by linarith)
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hN)
  have hN' : (√2)⁻¹ ≤ √(N / (N + 1)) := by
    rw [h2]
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hsum : 1 ≤ √(1 - v) + √v := by
    have h1 : 1 - v ≤ √(1 - v) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    have h3 : v ≤ √v := Real.le_sqrt_of_sq_le (by nlinarith)
    linarith
  set m := min δ 1 with hm
  have hm0 : 0 < m := lt_min hδ one_pos
  have hA : √(1 - v) * m / 2 ≤ √(1 - v) * √(1 - q) * (√2)⁻¹ := by
    calc √(1 - v) * m / 2 ≤ √(1 - v) * ((√2)⁻¹ * (√2)⁻¹) := by
          rw [hhalf, ← div_eq_mul_inv]
          exact div_le_div_of_nonneg_right
            (mul_le_of_le_one_right (Real.sqrt_nonneg _) (min_le_right _ _)) zero_le_two
      _ ≤ √(1 - v) * √(1 - q) * (√2)⁻¹ := by
          rw [← mul_assoc]
          gcongr
  have hB : √v * m / 2 ≤ √v * √(N / (N + 1)) * (√2)⁻¹ * δ := by
    calc √v * m / 2 ≤ √v * ((√2)⁻¹ * (√2)⁻¹) * δ := by
          rw [hhalf, mul_div_assoc, div_eq_inv_mul m, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_left _ _)
            (by norm_num)) (Real.sqrt_nonneg _)
      _ ≤ √v * √(N / (N + 1)) * (√2)⁻¹ * δ := by
          rw [← mul_assoc (√v)]
          gcongr
  nlinarith [mul_le_mul_of_nonneg_right hsum hm0.le]

/-- The replicas' fields are widely spread if their normalized spins are. Here the field of the
replica `l` is the linear form with coefficients `cavityVec` in the Gaussians. -/
private theorem exists_dual_cavityVec (hN : N ≠ 0) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hq1 : q ≤ 1 / 2)
    {δ : ℝ} (hδ : 0 < δ) (σ : Fin (n + 1) → PerceptronSpin N)
    (z : Fin (n + 1) → EuclideanSpace ℝ (Fin N)) (hz : ∀ l, ‖z l‖ ≤ 1)
    (hsz : ∀ l, δ ≤ ⟪WithLp.toLp 2 fun i => (√(N : ℝ))⁻¹ * (((σ l).1 i : ℤ) : ℝ), z l⟫)
    (horth : ∀ l l', l' ≠ l →
      ⟪WithLp.toLp 2 fun i => (√(N : ℝ))⁻¹ * (((σ l').1 i : ℤ) : ℝ), z l⟫ = 0) :
    ∃ g : Fin (n + 1) → EuclideanSpace ℝ ((Fin N ⊕ Unit) ⊕ (Unit ⊕ (Fin (n + 1) ⊕ Fin (n + 1)))),
      (∀ l, ‖g l‖ ≤ 1) ∧
      (∀ l, min δ 1 / 2 ≤ ⟪WithLp.toLp 2 (cavityVec (√v • cavityCoef N t (σ l))
        (√(1 - v) * √q) (√v * √((1 - t) / (N + 1))) (√(1 - v) * √(1 - q)) l), g l⟫) ∧
      ∀ l l', l ≠ l' → ⟪WithLp.toLp 2 (cavityVec (√v • cavityCoef N t (σ l'))
        (√(1 - v) * √q) (√v * √((1 - t) / (N + 1))) (√(1 - v) * √(1 - q)) l'), g l⟫ = 0 := by
  set ι : EuclideanSpace ℝ (Fin N) →
      EuclideanSpace ℝ ((Fin N ⊕ Unit) ⊕ (Unit ⊕ (Fin (n + 1) ⊕ Fin (n + 1)))) :=
    fun w => WithLp.toLp 2 (Sum.elim (Sum.elim w 0) 0) with hι
  have hιι (a b : EuclideanSpace ℝ (Fin N)) : ⟪ι a, ι b⟫ = ⟪a, b⟫ := by
    simp [hι, PiLp.inner_apply, Fintype.sum_sum_type]
  set e : Fin (n + 1) → EuclideanSpace ℝ ((Fin N ⊕ Unit) ⊕ (Unit ⊕ (Fin (n + 1) ⊕ Fin (n + 1)))) :=
    fun l => EuclideanSpace.single (.inr (.inr (.inr l))) 1 with he
  set s : Fin (n + 1) → EuclideanSpace ℝ (Fin N) :=
    fun l => WithLp.toLp 2 fun i => (√(N : ℝ))⁻¹ * (((σ l).1 i : ℤ) : ℝ) with hs
  set a : ℝ := √(1 - v) * √(1 - q) with ha
  set b : ℝ := √v * √(N / (N + 1)) with hb
  set X : Fin (n + 1) → EuclideanSpace ℝ ((Fin N ⊕ Unit) ⊕ (Unit ⊕ (Fin (n + 1) ⊕ Fin (n + 1)))) :=
    fun l => WithLp.toLp 2 (cavityVec (√v • cavityCoef N t (σ l))
      (√(1 - v) * √q) (√v * √((1 - t) / (N + 1))) (√(1 - v) * √(1 - q)) l) with hX
  set y := fun l => X l - a • e l - b • ι (s l) with hy
  have hXeq (l) : a • e l + b • ι (s l) + y l = X l := by simp only [hy]; abel
  have hcoord (l) (i : Fin N) : y l (.inl (.inl i)) = 0 := by
    have hN' : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hN))).ne'
    have hbs : b * ((√(N : ℝ))⁻¹ * (((σ l).1 i : ℤ) : ℝ)) =
        √v * ((√(N + 1 : ℕ))⁻¹ * (((σ l).1 i : ℤ) : ℝ)) := by
      rw [hb, Real.sqrt_div (Nat.cast_nonneg _), Nat.cast_add_one]
      field_simp
    simp [hy, hX, he, hι, hs, cavityVec, cavityCoef, hbs]
  have hcoord' (l l') : y l (.inr (.inr (.inr l'))) = 0 := by
    simp only [hy, hX, he, hι, cavityVec, PiLp.sub_apply, PiLp.smul_apply,
      PiLp.single_apply, Sum.elim_inr, Pi.zero_apply, smul_eq_mul,
      Sum.inr.injEq, Pi.single_apply, ha]
    split_ifs <;> simp_all
  have hdual := exists_dual_add_orthonormal (x := fun l => ι (s l)) (y := y)
    (z := fun l => ι (z l)) (e := e) (δ := δ) (a := a) (a' := (√2)⁻¹) (b := b) (b' := (√2)⁻¹)
    (fun l => by rw [norm_eq_sqrt_real_inner, hιι, ← norm_eq_sqrt_real_inner]; exact hz l)
    (fun l => by rw [hιι]; exact hsz l)
    (fun l l' h => by rw [hιι]; exact horth l l' h.symm)
    ((EuclideanSpace.orthonormal_single).comp _ fun l l' h => by simpa using h)
    (fun l l' => by simp [he, hι, EuclideanSpace.inner_single_left])
    (fun l l' => by simp [he, hι, EuclideanSpace.inner_single_left])
    (fun l l' => by
      simp [hι, PiLp.inner_apply, Fintype.sum_sum_type, hcoord])
    (fun l l' => by simp [he, EuclideanSpace.inner_single_right, hcoord'])
    (mul_nonneg (by positivity) (by positivity))
    (by rw [inv_pow, Real.sq_sqrt zero_le_two]; norm_num)
  obtain ⟨g, hg, hgx, hgo⟩ := hdual
  refine ⟨g, hg, fun l => ?_, fun l l' h => ?_⟩
  · refine le_trans ?_ (hXeq l ▸ hgx l)
    exact half_min_le_add hN hv0 hv1 hq1 hδ
  · have := hgo l l' h
    rwa [hXeq l'] at this

/-- **The mean of an average of a high derivative over replicas** (Talagrand, Volume II, (9.85) and
(9.86)). The replicas are independent copies of the Gibbs measure of a good disorder, and the field
of the replica `l` is `√v S_v + √(1 - v) θ` along (9.73), written as a linear form in one standard
Gaussian vector. The average is controlled by the size of `V`, up to an exponentially small term
times the size of the derivative. -/
theorem exists_forall_abs_integral_replica_iteratedFDeriv_le (n : ℕ) :
    ∃ ε δ L : ℝ, 0 < ε ∧ 0 < δ ∧ 0 < L ∧ ∀ (N M : ℕ) (u : ℝ → ℝ) (t τ v q : ℝ)
      (ω : SmartPathDisorder N M) (A : Finset (Fin N → ℤˣ)), N ≠ 0 → Measurable u →
      (∀ y, u y ≤ 0) → (∀ y, τ ≤ y → u y = 0) → 0 ≤ t → t ≤ 1 → 0 ≤ v → v ≤ 1 → q ≤ 1 / 2 →
      (∀ k, |ω.1.2 k| ≤ √(N + 1 : ℕ)) → M * exp (-((N + 1 : ℕ) / 2)) ≤ 1 / 2 →
      (∀ σ ∈ A, ∀ k, τ + 2 ≤ (√(N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((σ i : ℤ) : ℝ)) →
      2 ^ N * exp (-(ε * N)) ≤ A.card →
      ∀ (k : ℕ) (m : Fin k → Fin (n + 1)) (V : (Fin (n + 1) → ℝ) → ℝ), ContDiff ℝ k V →
        (∀ j ≤ k, ∃ C, ∀ y, ‖iteratedFDeriv ℝ j V y‖ ≤ C) → ∀ B D : ℝ, (∀ y, |V y| ≤ B) →
        (∀ y, |iteratedFDeriv ℝ k V y (fun i => Pi.single (m i) 1)| ≤ D) →
        ∀ f : (Fin (n + 1) → SmartPathState N M) → ℝ, Measurable f → ∀ F : ℝ, (∀ x, |f x| ≤ F) →
        let x : (Fin (n + 1) → SmartPathState N M) → Fin (n + 1) →
            EuclideanSpace ℝ ((Fin N ⊕ Unit) ⊕ (Unit ⊕ (Fin (n + 1) ⊕ Fin (n + 1)))) :=
          fun xs l => WithLp.toLp 2 (cavityVec (√v • cavityCoef N t (xs l).1) (√(1 - v) * √q)
            (√v * √((1 - t) / (N + 1))) (√(1 - v) * √(1 - q)) l)
        let G := Measure.pi fun _ : Fin (n + 1) =>
          (smartPathBase N M).tilted (smartPathEnergy u t ω)
        |∫ g, ∫ xs, f xs * iteratedFDeriv ℝ k V (fun l => ⟪x xs l, g⟫)
            (fun i => Pi.single (m i) 1) ∂G ∂stdGaussian _| ≤
          √(k ! : ℝ) * δ⁻¹ ^ k * B * ∫ xs, |f xs| ∂G + F * D * (L * exp (-(N / L))) := by
  obtain ⟨ε, δ, L, hε, hδ, hL, H⟩ := exists_forall_measureReal_pi_smartPath_not_widelySpread_le n
  have hm : 0 < min δ 1 / 2 := div_pos (lt_min hδ one_pos) two_pos
  refine ⟨ε, min δ 1 / 2, L, hε, hm, hL, ?_⟩
  intro N M u t τ v q ω A hN hu hu0 huτ ht0 ht1 hv0 hv1 hq1 hg hM hA hAc k m V hV hb B D hB hD f
    hf F hF x G
  set ν := (smartPathBase N M).tilted (smartPathEnergy u t ω) with hν
  have : IsProbabilityMeasure ν :=
    isProbabilityMeasure_tilted (integrable_exp_perceptron_smart_path_energy hu hu0 ω t)
  have hx : Measurable x := by
    have h : Measurable fun σs : Fin (n + 1) → PerceptronSpin N => fun l =>
        WithLp.toLp 2 (cavityVec (R := Fin (n + 1)) (√v • cavityCoef N t (σs l)) (√(1 - v) * √q)
          (√v * √((1 - t) / (N + 1))) (√(1 - v) * √(1 - q)) l) := measurable_of_finite _
    exact h.comp (Measurable.of_eval fun l => (measurable_pi_apply l).fst)
  set A' : Set (Fin (n + 1) → SmartPathState N M) := {xs | ¬ ∀ l, ∃ z : EuclideanSpace ℝ (Fin N),
    ‖z‖ ≤ 1 ∧ δ ≤ ⟪WithLp.toLp 2 fun i => (√(N : ℝ))⁻¹ * (((xs l).1.1 i : ℤ) : ℝ), z⟫ ∧
    ∀ l', l' ≠ l → ⟪WithLp.toLp 2 fun i => (√(N : ℝ))⁻¹ * (((xs l').1.1 i : ℤ) : ℝ), z⟫ = 0}
  have hA' : G.real A' ≤ L * exp (-(N / L)) := H N M u t τ ω A hu hu0 huτ ht0 ht1 hg hM hA hAc
  have hspread (xs) (hxs : xs ∉ A') : ∃ g : Fin (n + 1) → EuclideanSpace ℝ _, (∀ l, ‖g l‖ ≤ 1) ∧
      (∀ l, min δ 1 / 2 ≤ ⟪x xs l, g l⟫) ∧ ∀ l l', l ≠ l' → ⟪x xs l', g l⟫ = 0 := by
    have h := not_not.1 hxs
    choose z hz hsz horth using h
    exact exists_dual_cavityVec hN hv0 hv1 hq1 hδ (fun l => (xs l).1) z hz hsz horth
  refine (abs_integral_integral_mul_iteratedFDeriv_le_of_widelySpread hx hm hspread m hV hb hB hD
    hf hF).trans (add_le_add_right (mul_le_mul_of_nonneg_left hA' (mul_nonneg ?_ ?_)) _)
  · exact (abs_nonneg _).trans (hF fun _ => (1, 0))
  · exact (abs_nonneg _).trans (hD 0)

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.UniformlyBounded
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiCoordinates
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
public import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Cavity.Derivative
import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Geometry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FreshReplicas
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaCavity
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Bounds for the cavity derivative (Talagrand Corollary 1.12.5)

The pointwise estimate behind (1.378) and (1.379): the contraction of the error matrix against two
spin vectors of squared length at most `d` costs the factor `d`, and the error matrix
`R⁻ - q(ℓ, ℓ')` has squared Frobenius norm at most `4 d²`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators
namespace SpinGlasses

variable {α : Type*}

/-- The squared Frobenius norm of the overlap error `R⁻ - Q` is at most `4 d²` when `‖Q‖_F ≤ d`
(the two estimates of Eq. (1.382)). -/
theorem sum_sq_overlap_error_le {d N : ℕ} (ξ : α → Fin d → ℝ)
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d) (Q : Fin d → Fin d → ℝ)
    (hQ : ∑ u, ∑ v, Q u v ^ 2 ≤ (d : ℝ) ^ 2) (x y : Fin (N + 1) → α) :
    ∑ u, ∑ v, (skVectorCavityOverlap ξ N x y u v - Q u v) ^ 2 ≤ 4 * (d : ℝ) ^ 2 := by
  have hR : ∑ u, ∑ v, skVectorCavityOverlap ξ N x y u v ^ 2 ≤ (d : ℝ) ^ 2 := by
    have := sum_sq_sk_vector_trunc_overlap_le N d (fun i u => ξ (x i.castSucc) u)
      (fun i u => ξ (y i.castSucc) u) (fun i => hbound _) (fun i => hbound _)
    simpa only [skVectorCavityOverlap] using this
  calc ∑ u, ∑ v, (skVectorCavityOverlap ξ N x y u v - Q u v) ^ 2
      ≤ ∑ u, ∑ v, (2 * skVectorCavityOverlap ξ N x y u v ^ 2 + 2 * Q u v ^ 2) :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by
          nlinarith [sq_nonneg (skVectorCavityOverlap ξ N x y u v + Q u v)]
    _ = 2 * ∑ u, ∑ v, skVectorCavityOverlap ξ N x y u v ^ 2 + 2 * ∑ u, ∑ v, Q u v ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 4 * (d : ℝ) ^ 2 := by linarith

/-- **The pointwise estimate of Corollary 1.12.5.** For spins `ε`, `ε'` with squared length at most
`d`, the contraction of the cavity overlap error `R⁻ - Q` against `ε ⊗ ε'` is at most
`d · ‖R⁻ - Q‖_F`. -/
theorem abs_sum_spin_overlap_error_le_sqrt {d N : ℕ} (ξ : α → Fin d → ℝ)
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d) (Q : Fin d → Fin d → ℝ) (x y : Fin (N + 1) → α) :
    |∑ u, ∑ v, ξ (x (Fin.last N)) u * ξ (y (Fin.last N)) v *
        (skVectorCavityOverlap ξ N x y u v - Q u v)| ≤
      d * Real.sqrt (∑ u, ∑ v, (skVectorCavityOverlap ξ N x y u v - Q u v) ^ 2) :=
  abs_sum_sum_spin_mul_le_sqrt ξ hbound (x (Fin.last N)) (y (Fin.last N)) _

/-- **The pointwise estimate of Corollary 1.12.5 (1.379).** The contraction of the cavity overlap
error is at most `2 d²` when `‖Q‖_F ≤ d`. -/
theorem abs_sum_spin_overlap_error_le {d N : ℕ} (ξ : α → Fin d → ℝ)
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d) (Q : Fin d → Fin d → ℝ)
    (hQ : ∑ u, ∑ v, Q u v ^ 2 ≤ (d : ℝ) ^ 2) (x y : Fin (N + 1) → α) :
    |∑ u, ∑ v, ξ (x (Fin.last N)) u * ξ (y (Fin.last N)) v *
        (skVectorCavityOverlap ξ N x y u v - Q u v)| ≤ 2 * (d : ℝ) ^ 2 := by
  refine (abs_sum_spin_overlap_error_le_sqrt ξ hbound Q x y).trans ?_
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  calc (d : ℝ) * Real.sqrt (∑ u, ∑ v, (skVectorCavityOverlap ξ N x y u v - Q u v) ^ 2)
      ≤ d * Real.sqrt (4 * (d : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sum_sq_overlap_error_le ξ hbound Q hQ x y)) hd
    _ = 2 * (d : ℝ) ^ 2 := by
        rw [show 4 * (d : ℝ) ^ 2 = (2 * d) ^ 2 by ring, Real.sqrt_sq (by positivity)]
        ring

section Avg

variable {D : Type*} [Fintype D] [MeasurableSpace α] {Ω R : Type*} [MeasurableSpace Ω]
  [Fintype R] (μ : Measure α) [IsProbabilityMeasure μ] (ξ : α → D → ℝ)
  (hξ : ∀ u, Measurable (fun a => ξ a u)) {r : ℝ}
  (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ r) (N : ℕ) (β : ℝ) (ρ q : D → D → ℝ)
  {P : Measure Ω} [IsProbabilityMeasure P]
  {g : FinPairs N → Ω → ℝ} {g' : Fin N → Ω → ℝ} {Y : D → Ω → ℝ}
  (hgm : ∀ p, Measurable (g p)) (hg'm : ∀ i, Measurable (g' i)) (hYm : ∀ u, Measurable (Y u))
  (t : ℝ)
include hξ hbound hgm hg'm hYm

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] hξ hbound hgm hg'm hYm in
/-- Scaling the observable scales the expectation. -/
theorem skVectorCavityAverage_const_mul (c : ℝ)
    (G : (Option (Option R) → Fin (N + 1) → α) → ℝ) :
    skVectorCavityAverage μ ξ N β ρ q P g g' Y t (fun σ => c * G σ) =
      c * skVectorCavityAverage μ ξ N β ρ q P g g' Y t G := by
  simp only [skVectorCavityAverage_def]
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => integral_const_mul _ _)

/-- **Monotonicity of `ν_t`**: if `|G| ≤ H` pointwise and `H` is bounded and measurable then
`|ν_t(G)| ≤ ν_t(H)`. -/
theorem abs_skVectorCavityAverage_le
    (G H : (Option (Option R) → Fin (N + 1) → α) → ℝ) (hH : Measurable H)
    (hHb : ∃ B, ∀ σ, |H σ| ≤ B) (hGH : ∀ σ, |G σ| ≤ H σ) :
    |skVectorCavityAverage μ ξ N β ρ q P g g' Y t G| ≤ skVectorCavityAverage μ ξ N β ρ q P g g' Y
      t H := by
  have hint := integrable_integral_skVectorCavityAverage (R := R) (P := P) μ ξ hξ N β ρ
    q hgm hg'm
    hYm t H hH hHb
  simp only [skVectorCavityAverage_def]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall fun ω => ?_)
  have := isProbabilityMeasure_tilted_skVectorCavityEnergy μ ξ hξ hbound N β ρ q
    (fun p => g p ω) (fun i => g' i ω) (fun u => Y u ω) t
  obtain ⟨B, hB⟩ := hHb
  exact norm_integral_le_of_norm_le (integrable_of_measurable_bound (m := Measure.pi
    fun _ : Option (Option R) => (Measure.pi fun _ : Fin (N + 1) => μ).tilted
      (skVectorCavityEnergy ξ N β ρ q (fun p => g p ω) (fun i => g' i ω) (fun u => Y u ω) t))
    hH hB)
    (Filter.Eventually.of_forall fun σ => by simpa [Real.norm_eq_abs] using hGH σ)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] hξ hbound hgm hg'm hYm in
/-- `ν_t` is a positive functional. -/
theorem skVectorCavityAverage_nonneg (G : (Option (Option R) → Fin (N + 1) → α) → ℝ)
    (hG : ∀ σ, 0 ≤ G σ) : 0 ≤ skVectorCavityAverage μ ξ N β ρ q P g g' Y t G :=
  integral_nonneg fun _ => integral_nonneg fun σ => hG σ

/-- **Cauchy--Schwarz for `ν_t`**: `|ν_t(G H)| ≤ ν_t(G²)^{1/2} ν_t(H²)^{1/2}` for bounded measurable
`G`, `H`. -/
theorem abs_skVectorCavityAverage_mul_le
    (G H : (Option (Option R) → Fin (N + 1) → α) → ℝ) (hG : Measurable G) (hH : Measurable H)
    (hGb : ∃ B, ∀ σ, |G σ| ≤ B) (hHb : ∃ B, ∀ σ, |H σ| ≤ B) :
    |skVectorCavityAverage μ ξ N β ρ q P g g' Y t (fun σ => G σ * H σ)| ≤
      Real.sqrt (skVectorCavityAverage μ ξ N β ρ q P g g' Y t (fun σ => G σ ^ 2)) *
        Real.sqrt (skVectorCavityAverage μ ξ N β ρ q P g g' Y t (fun σ => H σ ^ 2)) := by
  have hprob := fun ω => isProbabilityMeasure_tilted_skVectorCavityEnergy μ ξ hξ hbound N β ρ q
    (fun p => g p ω) (fun i => g' i ω) (fun u => Y u ω) t
  have hint {f : (Option (Option R) → Fin (N + 1) → α) → ℝ} (hf : Measurable f)
      (hfb : ∃ B, ∀ σ, |f σ| ≤ B) :=
    integrable_integral_skVectorCavityAverage (P := P) μ ξ hξ N β ρ q hgm hg'm hYm t f hf hfb
  have hsq {f : (Option (Option R) → Fin (N + 1) → α) → ℝ} (hf : Measurable f)
      (hfb : ∃ B, ∀ σ, |f σ| ≤ B) := hint (hf.pow_const 2) (by
    simpa only [sq] using exists_abs_le_mul hfb hfb)
  have hLp {f : (Option (Option R) → Fin (N + 1) → α) → ℝ} (hf : Measurable f)
      (hfb : ∃ B, ∀ σ, |f σ| ≤ B) (ω : Ω) : MemLp f 2 (Measure.pi fun _ : Option (Option R) =>
        (Measure.pi fun _ : Fin (N + 1) => μ).tilted (skVectorCavityEnergy ξ N β ρ q
          (fun p => g p ω) (fun i => g' i ω) (fun u => Y u ω) t)) :=
    hfb.elim fun B hB => .of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)
  exact (abs_integral_integral_mul_le_of_integral_sq_le (U := fun _ => G) (V := fun _ => H)
    (hLp hG hGb) (hLp hH hHb) (hint (hG.mul hH) (exists_abs_le_mul hGb hHb)).1 (hsq hG hGb)
    (hsq hH hHb) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sq_sqrt (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)).ge
    (Real.sq_sqrt (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)).ge).2

omit [IsProbabilityMeasure P] hgm hg'm hYm in
/-- **Replica exchangeability of `ν_t`**: a function of two distinct replicas has the same
expectation for any two distinct replicas. -/
theorem skVectorCavityAverage_pair_eq {x y x' y' : Option (Option R)} (hxy : x ≠ y) (hxy' : x' ≠ y')
    (φ : (Fin (N + 1) → α) → (Fin (N + 1) → α) → ℝ)
    (hφ : Measurable fun p : (Fin (N + 1) → α) × (Fin (N + 1) → α) => φ p.1 p.2) :
    skVectorCavityAverage μ ξ N β ρ q P g g' Y t (fun σ => φ (σ x) (σ y)) =
      skVectorCavityAverage μ ξ N β ρ q P g g' Y t (fun σ => φ (σ x') (σ y')) := by
  simp only [skVectorCavityAverage_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  have := isProbabilityMeasure_tilted_skVectorCavityEnergy μ ξ hξ hbound N β ρ q
    (fun p => g p ω) (fun i => g' i ω) (fun u => Y u ω) t
  exact integral_pi_pair_eq_of_aestronglyMeasurable _ hxy hxy' φ hφ.aestronglyMeasurable

omit [IsProbabilityMeasure P] hgm hg'm hYm in
/-- **Replica exchangeability of `ν_t` for a single replica.** -/
theorem skVectorCavityAverage_diag_eq {x x' : Option (Option R)}
    (φ : (Fin (N + 1) → α) → (Fin (N + 1) → α) → ℝ)
    (hφ : Measurable fun p : (Fin (N + 1) → α) × (Fin (N + 1) → α) => φ p.1 p.2) :
    skVectorCavityAverage μ ξ N β ρ q P g g' Y t (fun σ => φ (σ x) (σ x)) =
      skVectorCavityAverage μ ξ N β ρ q P g g' Y t (fun σ => φ (σ x') (σ x')) := by
  simp only [skVectorCavityAverage_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  have := isProbabilityMeasure_tilted_skVectorCavityEnergy μ ξ hξ hbound N β ρ q
    (fun p => g p ω) (fun i => g' i ω) (fun u => Y u ω) t
  exact integral_pi_diag_eq_of_aestronglyMeasurable _ φ
    (hφ.comp (measurable_id.prodMk measurable_id)).aestronglyMeasurable

end Avg

/-- The expectation of a function of the old replicas does not depend on the extra replicas. -/
theorem skVectorCavityAverage_old {D : Type*} [Fintype D] [MeasurableSpace α] {N : ℕ} {Ω R : Type*}
    [MeasurableSpace Ω] [Fintype R] (μ : Measure α) [IsProbabilityMeasure μ] (ξ : α → D → ℝ)
    (hξ : ∀ u, Measurable (fun a => ξ a u)) {r : ℝ}
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ r) (β : ℝ)
    (ρ q : D → D → ℝ) (G : (R → Fin (N + 1) → α) → ℝ) (hG : Measurable G)
    {P : Measure Ω} {g : FinPairs N → Ω → ℝ} {g' : Fin N → Ω → ℝ} {Y : D → Ω → ℝ} (t : ℝ) :
    skVectorCavityAverage μ ξ N β ρ q P g g' Y t (fun σ : Option (Option R) → Fin (N + 1) → α =>
        G fun c => σ (some (some c))) =
      ∫ ω, ∫ σ : R → Fin (N + 1) → α, G σ ∂(Measure.pi fun _ : R =>
        (Measure.pi fun _ : Fin (N + 1) => μ).tilted (skVectorCavityEnergy ξ N β ρ q
          (fun p => g p ω) (fun i => g' i ω) (fun u => Y u ω) t)) ∂P := by
  simp only [skVectorCavityAverage_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  have := isProbabilityMeasure_tilted_skVectorCavityEnergy μ ξ hξ hbound N β ρ q
    (fun p => g p ω) (fun i => g' i ω) (fun u => Y u ω) t
  exact integral_pi_comp_injective _ (ρ := fun c : R => some (some c))
    (fun a b hab => Option.some_injective _ (Option.some_injective _ hab)) G hG.aestronglyMeasurable

/-- **One term of Eq. (1.378)**: Cauchy--Schwarz in the spins and then for `ν_t`. -/
theorem abs_skVectorCavityAverage_mul_kernel_le_sqrt {d N : ℕ} {Ω R : Type*} [MeasurableSpace Ω]
    [Fintype R] [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (ξ : α → Fin d → ℝ)
    (hξ : ∀ u, Measurable (fun a => ξ a u)) (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d) (β : ℝ)
    (ρ q : Fin d → Fin d → ℝ) {P : Measure Ω} [IsProbabilityMeasure P]
    {g : FinPairs N → Ω → ℝ} {g' : Fin N → Ω → ℝ} {Y : Fin d → Ω → ℝ}
    (hgm : ∀ p, Measurable (g p)) (hg'm : ∀ i, Measurable (g' i)) (hYm : ∀ u, Measurable (Y u))
    (t : ℝ) (F : (R → Fin (N + 1) → α) → ℝ) (hF : Measurable F) {M : ℝ} (hFb : ∀ σ, |F σ| ≤ M)
    (x y : Option (Option R)) (Q : Fin d → Fin d → ℝ)
    (hQ : ∑ u, ∑ v, Q u v ^ 2 ≤ (d : ℝ) ^ 2) :
    |skVectorCavityAverage μ ξ N β ρ q P g g' Y t (fun σ =>
        F (fun c => σ (some (some c))) * skVectorCavityKernel ξ N β Q (σ x) (σ y))| ≤
      β ^ 2 / 2 * d * (√(skVectorCavityAverage μ ξ N β ρ q P g g' Y t
          (fun σ => (F fun c => σ (some (some c))) ^ 2)) *
        √(skVectorCavityAverage μ ξ N β ρ q P g g' Y t (fun σ => ∑ u, ∑ v,
          (skVectorCavityOverlap ξ N (σ x) (σ y) u v - Q u v) ^ 2))) := by
  set S : (Option (Option R) → Fin (N + 1) → α) → ℝ := fun σ => ∑ u, ∑ v,
    (skVectorCavityOverlap ξ N (σ x) (σ y) u v - Q u v) ^ 2 with hS
  have hFm : Measurable fun σ : Option (Option R) → Fin (N + 1) → α =>
      |F fun c => σ (some (some c))| := continuous_abs.measurable.comp (hF.comp (by fun_prop))
  have hFab : ∃ B, ∀ σ : Option (Option R) → Fin (N + 1) → α,
      |(|F fun c => σ (some (some c))|)| ≤ B := ⟨M, fun σ => (abs_abs _).trans_le (hFb _)⟩
  have hSm : Measurable fun σ => √(S σ) := by
    refine Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun u _ =>
      Finset.measurable_sum _ fun v _ => Measurable.pow_const (Measurable.sub_const ?_ _) 2)
    exact (measurable_skVectorCavityOverlap hξ N u v).comp
      (f := fun σ : Option (Option R) → Fin (N + 1) → α => (σ x, σ y)) (by fun_prop)
  have hSb : ∃ B, ∀ σ, |√(S σ)| ≤ B := ⟨√(4 * (d : ℝ) ^ 2), fun σ =>
    (abs_of_nonneg (Real.sqrt_nonneg _)).trans_le
      (Real.sqrt_le_sqrt (sum_sq_overlap_error_le ξ hbound Q hQ (σ x) (σ y)))⟩
  have hS0 (σ : Option (Option R) → Fin (N + 1) → α) : 0 ≤ S σ :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => sq_nonneg _
  have hc : 0 ≤ β ^ 2 / 2 * (d : ℝ) := by positivity
  have hmono := abs_skVectorCavityAverage_le (P := P) μ ξ hξ hbound N β ρ q hgm hg'm hYm t
    (fun σ => F (fun c => σ (some (some c))) * skVectorCavityKernel ξ N β Q (σ x) (σ y))
    (fun σ => β ^ 2 / 2 * d * (|F fun c => σ (some (some c))| * √(S σ)))
    (measurable_const.mul (hFm.mul hSm))
    (exists_abs_le_mul ⟨_, fun _ ↦ le_rfl⟩ (exists_abs_le_mul hFab hSb)) fun σ => by
      have h := abs_sum_spin_overlap_error_le_sqrt ξ hbound Q (σ x) (σ y)
      rw [skVectorCavityKernel_def, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ β ^ 2 / 2)]
      calc _ ≤ |F fun c => σ (some (some c))| * (β ^ 2 / 2 * (d * √(S σ))) := by gcongr
        _ = _ := by ring
  have hcs := abs_skVectorCavityAverage_mul_le (P := P) μ ξ hξ hbound N β ρ q hgm hg'm hYm t
    _ _ hFm hSm hFab hSb
  simp only [sq_abs, Real.sq_sqrt (hS0 _)] at hcs
  rw [skVectorCavityAverage_const_mul] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hcs) hc)

/-- **Corollary 1.12.5, Eq. (1.379)**, for any number `n` of replicas.  If the matrices `q`, `ρ`
satisfy `‖q‖_F, ‖ρ‖_F ≤ d` (as the fixed point of Eqs. (1.372)--(1.373) does), the derivative of the
cavity path is bounded by `2 n (2 n + 1) β² d² ν_t(|f|)`. -/
theorem abs_deriv_skVectorCavityAverage_le {d N : ℕ} {Ω R : Type*} [MeasurableSpace Ω] [Fintype R]
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (ξ : α → Fin d → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u))
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d) (β : ℝ) (ρ q : Fin d → Fin d → ℝ)
    (hq : ∀ u v, q u v = q v u) (hq2 : ∑ u, ∑ v, q u v ^ 2 ≤ (d : ℝ) ^ 2)
    (hρ2 : ∑ u, ∑ v, ρ u v ^ 2 ≤ (d : ℝ) ^ 2)
    (F : (R → Fin (N + 1) → α) → ℝ) (hF : Measurable F) {M : ℝ}
    (hFb : ∀ σ, |F σ| ≤ M)
    {P : Measure Ω}
    {g : FinPairs N → Ω → ℝ} {g' : Fin N → Ω → ℝ} {Y : Fin d → Ω → ℝ}
    (hn : SKVectorCavityGaussianData P N β q g g' Y) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    |deriv (fun s => ∫ ω, ∫ σ : R → Fin (N + 1) → α, F σ ∂(Measure.pi fun _ : R =>
        (Measure.pi fun _ : Fin (N + 1) => μ).tilted (skVectorCavityEnergy ξ N β ρ q
          (fun p => g p ω) (fun i => g' i ω) (fun u => Y u ω) s)) ∂P) t| ≤
      2 * Fintype.card R * (2 * Fintype.card R + 1) * β ^ 2 * (d : ℝ) ^ 2 *
        skVectorCavityAverage μ ξ N β ρ q P g g' Y t
          (fun σ => |F fun c => σ (some (some c))|) := by
  have := hn.hasGaussianLaw.isProbabilityMeasure
  obtain ⟨_⟩ : Nonempty (LinearOrder R) :=
    ⟨LinearOrder.lift' (Fintype.equivFin R) (Fintype.equivFin R).injective⟩
  have hker (Q : Fin d → Fin d → ℝ) (hQ : ∑ u, ∑ v, Q u v ^ 2 ≤ (d : ℝ) ^ 2)
      (x y : Fin (N + 1) → α) : |skVectorCavityKernel ξ N β Q x y| ≤ β ^ 2 * (d : ℝ) ^ 2 := by
    rw [skVectorCavityKernel_def, abs_mul, abs_of_nonneg (by positivity : 0 ≤ β ^ 2 / 2)]
    refine (mul_le_mul_of_nonneg_left (abs_sum_spin_overlap_error_le ξ hbound Q hQ x y)
      (by positivity)).trans_eq ?_
    ring
  rw [(hasDerivAt_skVectorCavityAverage_kernel μ ξ hξ hbound N β ρ q hq F hF hFb hn ht0 ht1).deriv,
    skVectorCavityAverage_old μ ξ hξ hbound β ρ q (fun σ => |F σ|)
      (continuous_abs.measurable.comp hF) t]
  refine (abs_two_mul_integral_replicaPairAverage_add_le_integral_abs
    (E := fun ω => skVectorCavityEnergy ξ N β ρ q (fun p => g p ω) (fun i => g' i ω)
      (fun u => Y u ω) t)
    (measurable_skVectorCavityEnergy_joint ξ hξ N β ρ q hn.measurable_old_coupling
      hn.measurable_new_coupling hn.measurable_field t)
    (fun ω => isProbabilityMeasure_tilted_skVectorCavityEnergy μ ξ hξ hbound N β ρ q _ _ _ t)
    hF hFb (measurable_skVectorCavityKernel hξ N β q) (hker q hq2)
    (H₁ := fun x => skVectorCavityKernel ξ N β ρ x x)
    ((measurable_skVectorCavityKernel hξ N β ρ).comp (f := fun x => (x, x)) (by fun_prop))
    fun x => hker ρ hρ2 x x).trans_eq ?_
  ring

/-- **Corollary 1.12.5, Eq. (1.378)**, for `n = 2` replicas.  Here `ν_t(f²)`, the diagonal error
`ν_t(‖R⁻_{1,1} - ρ‖_F²)` and the off-diagonal error `ν_t(‖R⁻_{1,2} - q‖_F²)` are the averages of
the function `F` of the first two replicas and of the matrix overlaps of the replicas `1`, `2`. -/
theorem abs_deriv_skVectorCavityAverage_le_sqrt {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (ξ : α → Fin d → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u))
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d) (β : ℝ) (ρ q : Fin d → Fin d → ℝ)
    (hq : ∀ u v, q u v = q v u) (hq2 : ∑ u, ∑ v, q u v ^ 2 ≤ (d : ℝ) ^ 2)
    (hρ2 : ∑ u, ∑ v, ρ u v ^ 2 ≤ (d : ℝ) ^ 2)
    (F : (Fin 2 → Fin (N + 1) → α) → ℝ) (hF : Measurable F) {M : ℝ}
    (hFb : ∀ σ, |F σ| ≤ M)
    {P : Measure Ω}
    {g : FinPairs N → Ω → ℝ} {g' : Fin N → Ω → ℝ} {Y : Fin d → Ω → ℝ}
    (hn : SKVectorCavityGaussianData P N β q g g' Y) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    |deriv (fun s => ∫ ω, ∫ σ : Fin 2 → Fin (N + 1) → α, F σ ∂(Measure.pi fun _ : Fin 2 =>
        (Measure.pi fun _ : Fin (N + 1) => μ).tilted (skVectorCavityEnergy ξ N β ρ q
          (fun p => g p ω) (fun i => g' i ω) (fun u => Y u ω) s)) ∂P) t| ≤
      8 * β ^ 2 * d * Real.sqrt (skVectorCavityAverage μ ξ N β ρ q P g g' Y t
          (fun σ => (F fun c => σ (some (some c))) ^ 2)) *
        (Real.sqrt (skVectorCavityAverage μ ξ N β ρ q P g g' Y t (fun σ => ∑ u, ∑ v,
            (skVectorCavityOverlap ξ N (σ (some (some (0 : Fin 2))))
              (σ (some (some (0 : Fin 2)))) u v - ρ u v) ^ 2)) +
          Real.sqrt (skVectorCavityAverage μ ξ N β ρ q P g g' Y t (fun σ => ∑ u, ∑ v,
            (skVectorCavityOverlap ξ N (σ (some (some (0 : Fin 2))))
              (σ (some (some (1 : Fin 2)))) u v - q u v) ^ 2))) := by
  have := hn.hasGaussianLaw.isProbabilityMeasure
  have hφ (Q : Fin d → Fin d → ℝ) :
      Measurable fun p : (Fin (N + 1) → α) × (Fin (N + 1) → α) =>
        ∑ u, ∑ v, (skVectorCavityOverlap ξ N p.1 p.2 u v - Q u v) ^ 2 :=
    Finset.measurable_sum _ fun u _ => Finset.measurable_sum _ fun v _ =>
      ((measurable_skVectorCavityOverlap hξ N u v).sub_const _).pow_const 2
  obtain ⟨A, hA⟩ := exists_abs_skVectorCavityKernel_le hbound N β q
  obtain ⟨A₁, hA₁⟩ := exists_abs_skVectorCavityKernel_le hbound N β ρ
  have term := abs_skVectorCavityAverage_mul_kernel_le_sqrt (P := P) μ ξ hξ hbound β ρ q
    hn.measurable_old_coupling hn.measurable_new_coupling hn.measurable_field t F hF hFb
  have hoff {x y : Option (Option (Fin 2))} (hxy : x ≠ y) := skVectorCavityAverage_pair_eq (P := P)
    (g := g) (g' := g') (Y := Y) μ ξ hξ hbound N β ρ q t hxy
    (by simp : some (some (0 : Fin 2)) ≠ some (some 1))
    (fun a b => ∑ u, ∑ v, (skVectorCavityOverlap ξ N a b u v - q u v) ^ 2) (hφ q)
  have hdiag (x : Option (Option (Fin 2))) := skVectorCavityAverage_diag_eq (P := P)
    (g := g) (g' := g') (Y := Y) μ ξ hξ hbound N β ρ q t (x := x) (x' := some (some (0 : Fin 2)))
    (fun a b => ∑ u, ∑ v, (skVectorCavityOverlap ξ N a b u v - ρ u v) ^ 2) (hφ ρ)
  rw [(hasDerivAt_skVectorCavityAverage_kernel μ ξ hξ hbound N β ρ q hq F hF hFb hn ht0 ht1).deriv]
  refine (abs_two_mul_integral_replicaPairAverage_add_le
    (E := fun ω => skVectorCavityEnergy ξ N β ρ q (fun p => g p ω) (fun i => g' i ω)
      (fun u => Y u ω) t)
    (measurable_skVectorCavityEnergy_joint ξ hξ N β ρ q hn.measurable_old_coupling
      hn.measurable_new_coupling hn.measurable_field t)
    (fun ω => isProbabilityMeasure_tilted_skVectorCavityEnergy μ ξ hξ hbound N β ρ q _ _ _ t)
    hF hFb (measurable_skVectorCavityKernel hξ N β q) hA
    (H₁ := fun x => skVectorCavityKernel ξ N β ρ x x)
    ((measurable_skVectorCavityKernel hξ N β ρ).comp (f := fun x => (x, x)) (by fun_prop))
    (fun x => hA₁ x x) (fun x y hxy => (term x y q hq2).trans_eq (by rw [hoff hxy]))
    fun o => (term (some o) (some o) ρ hρ2).trans_eq (by rw [hdiag])).trans ?_
  have h0 : 0 ≤ β ^ 2 * d * √(skVectorCavityAverage μ ξ N β ρ q P g g' Y t
      (fun σ => (F fun c => σ (some (some c))) ^ 2)) *
      √(skVectorCavityAverage μ ξ N β ρ q P g g' Y t (fun σ => ∑ u, ∑ v,
        (skVectorCavityOverlap ξ N (σ (some (some (0 : Fin 2)))) (σ (some (some (0 : Fin 2))))
          u v - ρ u v) ^ 2)) := by positivity
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  linarith

end SpinGlasses

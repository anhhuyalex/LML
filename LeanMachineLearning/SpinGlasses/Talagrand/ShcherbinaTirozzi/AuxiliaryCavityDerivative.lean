/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Normed.Group.PolyGrowth
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.Data.Matrix.DotProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSuccAbove
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEstimates
import LeanMachineLearning.ForMathlib.Probability.WeightedFieldCoefficients

import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaGaussianSplit
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfinedSteinBound
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityDerivative
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityGibbs
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfined
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.LastSpinTail

/-!
# The Shcherbina--Tirozzi model: the derivative along the auxiliary cavity path

For a system on `ℝ^(N+1)` with `M` old constraints and one isolated constraint, the auxiliary path
replaces the isolated field `S_{t}(σ)` by `S_v = √v S_t(σ) + √(1 - v) (√q z + √(ρ - q) ξ)`
(Talagrand, *Spin Glasses*, Vol. I, Eqs. (3.89)--(3.90)); this is `shcherbinaTirozziAuxField`. The
disorder is `((y, (g, g₀)), z)`, and the isolated constraint reads the last row of `g`. Each replica
carries its own `ξ`.

This file proves Lemma 3.2.8: the derivative in `v` of
`ν_{t,v} (f(σ) ∏_l ψ_l (S_v^l))` is bounded by the averages of `|f|` times the deviations of the
overlaps `(N + 1)⁻¹ (∑_{i < N} σᵃ_i σᵇ_i + t σᵃ_N σᵇ_N)` from `ρ` (if `a = b`) or `q`
(if `a ≠ b`). The overlap carries the factor `t` on the last spin, which is what the covariance
of the field is; Eq. (3.96) is printed with the full overlap and an error `ν (|f|) / N`.

The general results on Gaussian paths average over the last row and `z` after the other variables.
`integrable_and_integral_shcherbinaTirozziAuxCavity_eq` passes between the two orders.

## Main declarations

* `SpinGlasses.exists_hasDerivAt_shcherbinaTirozziAuxCavity_abs_le`: Lemma 3.2.8.
* `SpinGlasses.exists_hasDerivAt_integral_shcherbinaTirozziAuxCavity_abs_le`: Lemma 3.2.8 for a
  common bound on the averages of the overlap deviations.
* `SpinGlasses.continuousOn_integral_shcherbinaTirozziAuxCavity`: continuity of
  `v ↦ ν_{t,v}(f ∏_l ψ_l(S_v^l))` on `[0, 1]`.
* `SpinGlasses.integral_shcherbinaTirozziAuxCavity_eq_split`: a part of the variance of `ξ`
  integrated out.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal Topology Matrix RealInnerProductSpace SpinGlasses.DisorderNotation

namespace SpinGlasses

universe u

variable {N M : ℕ} {R : Type u} [Fintype R]

/-- The auxiliary field as `√v (X x ⬝ᵥ w) + √(1 - v) (Y ⬝ᵥ w + √(ρ - q) ξ)`: the coefficient
vectors `X x`, `Y` of the shared Gaussians, their covariances, and the growth of `X`. -/
theorem exists_auxCavity_field_coefficients (N : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (q : ℝ) :
    ∃ (X : ℝ^(N + 1) → Fin (N + 1) ⊕ Unit → ℝ) (Y : Fin (N + 1) ⊕ Unit → ℝ),
      (∀ x w, X x ⬝ᵥ w = (Real.sqrt (N + 1))⁻¹ *
          ((∑ i : Fin N, w (Sum.inl i.castSucc) * x i.castSucc) +
            Real.sqrt t * (w (Sum.inl (Fin.last N)) * x (Fin.last N)))) ∧
      (∀ w, Y ⬝ᵥ w = Real.sqrt q * w (Sum.inr ())) ∧ (∀ x, X x ⬝ᵥ Y = 0) ∧
      Y ⬝ᵥ Y = Real.sqrt q * Real.sqrt q ∧
      (∀ x y, X x ⬝ᵥ X y = ((N : ℝ) + 1)⁻¹ *
        ((∑ i : Fin N, x i.castSucc * y i.castSucc) +
          t * (x (Fin.last N) * y (Fin.last N)))) ∧
      (∀ k, Measurable fun x => X x k) ∧ (∀ k x, |X x k| ≤ 1 * (1 + ‖x‖) ^ 1) ∧
      X = (fun x => Sum.elim
        (fun i => (Real.sqrt (N + 1))⁻¹ * ((if i = Fin.last N then Real.sqrt t else 1) * x i))
        (0 : Unit → ℝ)) ∧ Y = Sum.elim (0 : Fin (N + 1) → ℝ) (fun _ : Unit => Real.sqrt q) := by
  have hcast : ∀ i : Fin N, (i.castSucc : Fin (N + 1)) ≠ Fin.last N := fun i =>
    (Fin.castSucc_lt_last i).ne
  have hsN : |(Real.sqrt (N + 1))⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (le_add_of_nonneg_left (Nat.cast_nonneg N)))
  have hs (i : Fin (N + 1)) :
      |(Real.sqrt (N + 1))⁻¹ * (if i = Fin.last N then Real.sqrt t else 1)| ≤ 1 := by
    have h1 : |if i = Fin.last N then Real.sqrt t else 1| ≤ 1 := by
      split
      · rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.2 ht1
      · simp
    exact (abs_mul_le_mul_of_abs_le hsN h1).trans_eq (one_mul 1)
  obtain ⟨X, Y, hX, hY, horth, hYY, hXX, hXm, hXb, hX_eq, hY_eq⟩ :=
    exists_weighted_field_coefficients
      (fun i : Fin (N + 1) => (Real.sqrt (N + 1))⁻¹ * if i = Fin.last N then Real.sqrt t else 1)
      zero_le_one hs (Real.sqrt q)
  refine ⟨X, Y, fun x w => ?_, hY, horth, hYY, fun x y => ?_, hXm,
    fun k x => by simpa only [pow_one] using hXb k x, ?_, hY_eq⟩
  · rw [hX, Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
    simp only [hcast, reduceIte, mul_one]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring
  · have hs2 : (Real.sqrt (N + 1))⁻¹ ^ 2 = ((N : ℝ) + 1)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (by positivity)]
    have ht : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0
    rw [hXX, Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
    simp only [hcast, reduceIte, mul_one, mul_pow, hs2, ht]
    ring
  · rw [hX_eq]
    simp only [mul_assoc]

/-- All polynomial moments of the confinement constants of the cavity Hamiltonian are finite
under the old disorder. -/
theorem integrable_cavity_confinement_pow (κ h : ℝ) (r : ℝ≥0) {rBar : ℝ}
    (hrr : rBar ≤ r) (u : Fin M → ℝ → ℝ) {D₁ : ℝ} (hD0 : 0 ≤ D₁) (deg : ℕ) :
    Integrable (fun d : ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) =>
        (1 + (|h| * (∑ i, |d.2.2 i|) + |d.1|) +
          (|κ| + (|h| * (∑ i, |d.2.2 i|) + |d.1|) + ((r : ℝ) - rBar) / 2 +
            ∑ k, (|u k 0| + D₁ * ∑ i, |d.2.1 k i|))) ^ deg)
      ((gaussianReal 0 r).prod
        ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))) := by
  have hpos : ∀ d : ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)),
      0 ≤ 1 + (|h| * (∑ i, |d.2.2 i|) + |d.1|) +
        (|κ| + (|h| * (∑ i, |d.2.2 i|) + |d.1|) + ((r : ℝ) - rBar) / 2 +
          ∑ k, (|u k 0| + D₁ * ∑ i, |d.2.1 k i|)) := fun d => by
    have h1 : 0 ≤ ∑ i, |d.2.2 i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : 0 ≤ ∑ k, (|u k 0| + D₁ * ∑ i, |d.2.1 k i|) := Finset.sum_nonneg fun k _ =>
      add_nonneg (abs_nonneg _) (mul_nonneg hD0 (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    have h3 : 0 ≤ |h| * (∑ i, |d.2.2 i|) + |d.1| :=
      add_nonneg (mul_nonneg (abs_nonneg _) h1) (abs_nonneg _)
    linarith [abs_nonneg κ]
  set A : ℝ := 1 + |κ| + (2 * |h| + 2) + ((r : ℝ) - rBar) / 2 + ((∑ k, |u k 0|) + D₁)
  refine integrable_of_abs_le_cavity_disorder_pow r (by fun_prop) (K := A ^ deg) (d := deg)
    fun d => ?_
  rw [abs_of_nonneg (pow_nonneg (hpos d) _), ← mul_pow]
  exact pow_le_pow_left₀ (hpos d) (one_add_cavity_confinement_le κ h hrr u hD0 d) deg

/-- **The exponent of the cavity path is confining,** with constants `B₀` and `c₀` that depend on
the disorder and have finite moments of all orders: `-H ≤ B₀ ‖σ‖ - κ ‖σ‖²` everywhere, and
`-c₀ ≤ -H` on the unit ball. These are the assumptions on the static part of the energy in the
theorems on Gaussian paths of confined Gibbs measures. -/
theorem exists_cavity_exponent_confinement {κ h : ℝ} (r : ℝ≥0) {rBar : ℝ} (hrr : rBar ≤ r) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu0 : ∀ x, u x ≤ 0) {D₁ : ℝ}
    (hD₁ : ∀ x, |deriv u x| ≤ D₁) :
    ∃ B₀ c₀ : CavDis[N, M] → ℝ, (∀ d, 0 ≤ B₀ d) ∧
      (∀ deg : ℕ, Integrable (fun d => (1 + B₀ d + c₀ d) ^ deg) cavLaw[N, M, r]) ∧
      (Measurable fun p : CavDis[N, M] × ℝ^(N + 1) =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t p.1.1 (fun _ => u) p.1.2.1 p.1.2.2 p.2) ∧
      (∀ (d : CavDis[N, M]) (σ : ℝ^(N + 1)),
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u) d.2.1 d.2.2 σ ≤
          B₀ d * ‖σ‖ - κ * ‖σ‖ ^ 2) ∧
      ∀ (d : CavDis[N, M]) (σ : ℝ^(N + 1)), ‖σ‖ ≤ 1 →
        -c₀ d ≤ -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u) d.2.1 d.2.2 σ :=
  ⟨_, _, fun _ => by positivity,
    integrable_cavity_confinement_pow κ h r hrr (fun _ => u) ((abs_nonneg _).trans (hD₁ 0)),
    measurable_cavity_exponent (fun _ => hu.continuous.measurable) t,
    fun d σ =>
      neg_shcherbinaTirozziCavityHamiltonian_le κ h d.1 hrr ht0 ht1 (fun _ => hu0) d.2.1 d.2.2 σ,
    fun d _ hσ => le_neg_shcherbinaTirozziCavityHamiltonian_of_norm_le_one κ h d.1 hrr ht0 ht1
      (fun _ => hu) (fun _ => hD₁) d.2.1 d.2.2 hσ⟩

/-- The overlap whose last term carries the factor `t ∈ [0, 1]` is the inner product of the images
of the spins under a map that does not increase the norm. -/
theorem exists_contraction_inner_eq_truncated (N : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ T : ℝ^(N + 1) → ℝ^(N + 1), Measurable T ∧ (∀ x, ‖T x‖ ≤ ‖x‖) ∧
      ∀ x y, ⟪T x, T y⟫ =
        (∑ i : Fin N, x i.castSucc * y i.castSucc) + t * (x (Fin.last N) * y (Fin.last N)) := by
  let T (x : ℝ^(N + 1)) : ℝ^(N + 1) :=
    WithLp.toLp 2 fun i => (if i = Fin.last N then Real.sqrt t else 1) * x i
  have hT : Continuous T := by
    dsimp only [T]
    fun_prop
  refine ⟨T, hT.measurable, fun x => ?_, fun x y => ?_⟩
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp only [T]
    rw [mul_pow]
    refine mul_le_of_le_one_left (sq_nonneg _) ?_
    split
    · rwa [Real.sq_sqrt ht0]
    · rw [one_pow]
  · rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_castSucc (n := N)]
    simp only [T, (Fin.castSucc_lt_last _).ne, reduceIte, one_mul]
    refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => mul_comm _ _) ?_
    linear_combination (x (Fin.last N) * y (Fin.last N)) * Real.mul_self_sqrt ht0

/-- The product of a spin observable, read on all but two replicas, and a centered overlap whose
last term carries the factor `t` is measurable and has polynomial growth. -/
theorem measurable_and_abs_mul_truncated_overlap_le {R : Type*} [Fintype R] {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) {f : (R → ℝ^(N + 1)) → ℝ} (hf : Measurable f) {C : ℝ} {m : ℕ}
    (hfb : ∀ σ, |f σ| ≤ C * ∏ l, (1 + ‖σ l‖) ^ m) (a b : Option (Option R)) (c : ℝ) :
    (Measurable fun σ : Option (Option R) → ℝ^(N + 1) =>
      |f fun l => σ (some (some l))| * |cavOverlap[N, t, σ a, σ b] - c|) ∧
    ∀ σ : Option (Option R) → ℝ^(N + 1),
      |(|f fun l => σ (some (some l))| * |cavOverlap[N, t, σ a, σ b] - c|)| ≤
        |C| * (|((N : ℝ) + 1)⁻¹| + |c|) * ∏ l, (1 + ‖σ l‖) ^ (m + 2) := by
  refine ⟨(continuous_abs.measurable.comp (hf.comp (measurable_pi_iff.2 fun l =>
    measurable_pi_apply (some (some l))))).mul (continuous_abs.measurable.comp (by fun_prop)),
    fun σ => ?_⟩
  obtain ⟨T, -, hT, hTi⟩ := exists_contraction_inner_eq_truncated N ht0 ht1
  have h₁ := abs_comp_le_prod_of_injective hfb (g := id) (fun _ => le_rfl)
    ((Option.some_injective _).comp (Option.some_injective R)) σ
  have h₂ := abs_scaled_inner_sub_le_prod_one_add_norm hT ((N : ℝ) + 1)⁻¹ c a b σ
  rw [hTi] at h₂
  simp only [abs_mul, abs_abs]
  refine (mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)).trans_eq ?_
  simp only [pow_add, Finset.prod_mul_distrib]
  ring

/-- The last row of the constraint matrix and `z` can be split off from the disorder of the
auxiliary path. They form a standard Gaussian vector `w : Fin (N + 1) ⊕ Unit → ℝ` that is
independent of the disorder of the first `M` constraints. -/
theorem measurePreserving_auxDisorder_to_shared (r : ℝ≥0) :
    MeasurePreserving (fun w : AuxDis[N, M] => ((w.1.1, (fun j => w.1.2.1 j.castSucc, w.1.2.2)),
        Sum.elim (w.1.2.1 (Fin.last M)) (fun _ : Unit => w.2))) auxLaw[N, M, r]
      (cavLaw[N, M, r].prod (Measure.pi fun _ : Fin (N + 1) ⊕ Unit => gaussianReal 0 1)) := by
  let P := cavLaw[N, M, r]
  set γ_row := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
  set P_old := Measure.pi fun _ : Fin M => γ_row
  have hunit := (measurePreserving_funUnique (gaussianReal 0 1) Unit).symm
  have hsum := (measurePreserving_sumPiEquivProdPi_symm
    (X := fun _ : Fin (N + 1) ⊕ Unit => ℝ) (fun _ => gaussianReal 0 1)).comp
    ((MeasurePreserving.id γ_row).prod hunit)
  have hrows := measurePreserving_piSuccAbove_prod γ_row γ_row (Fin.last M)
  simp only [Fin.succAbove_last] at hrows
  have s1 := ((MeasurePreserving.id (gaussianReal 0 r)).prod hrows).prod
    (MeasurePreserving.id (gaussianReal 0 1))
  have s2 := ((measurePreserving_prodAssoc (gaussianReal 0 r) (P_old.prod γ_row) γ_row).symm).prod
    (MeasurePreserving.id (gaussianReal 0 1))
  have s_mid := (measurePreserving_prodAssoc P γ_row (gaussianReal 0 1)).comp (s2.comp s1)
  have s_end := ((MeasurePreserving.id P).prod hsum).comp s_mid
  convert s_end using 1
  ext p : 1
  refine Prod.ext ?_ ?_
  · simp [MeasurableEquiv.prodAssoc]
  · ext k
    cases k <;>
      simp [MeasurableEquiv.prodAssoc,
        MeasurableEquiv.coe_sumPiEquivProdPi_symm, Equiv.sumPiEquivProdPi_symm_apply]

/-- **The averages `ν_{t,v}(f ∏_l ψ_l(S_v^l))` with the last row and `z` integrated separately.**
For a spin observable `f` of polynomial growth and bounded measurable factors `ψ_l`, the replica
average is integrable over the disorder. The field is written with its coefficient vectors `X`, `Y`.
-/
theorem integrable_and_integral_shcherbinaTirozziAuxCavity_eq {κ h : ℝ} (hκ : 0 < κ) (r : ℝ≥0)
    {rBar : ℝ} (hrr : rBar ≤ r) {t v : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (q ρ : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu0 : ∀ x, u x ≤ 0) {D₁ : ℝ}
    (hD₁ : ∀ x, |deriv u x| ≤ D₁) {ψ : R → ℝ → ℝ} (hψ : ∀ l, Measurable (ψ l)) {M₀ : ℝ}
    (hM₀ : ∀ l x, |ψ l x| ≤ M₀) {f : (R → ℝ^(N + 1)) → ℝ} (hf : Measurable f) {C : ℝ} {m : ℕ}
    (hfb : ∀ σ, |f σ| ≤ C * ∏ l, (1 + ‖σ l‖) ^ m)
    {X : ℝ^(N + 1) → Fin (N + 1) ⊕ Unit → ℝ} {Y : Fin (N + 1) ⊕ Unit → ℝ}
    (hX : ∀ x w, X x ⬝ᵥ w = (Real.sqrt (N + 1))⁻¹ *
      ((∑ i : Fin N, w (Sum.inl i.castSucc) * x i.castSucc) +
        Real.sqrt t * (w (Sum.inl (Fin.last N)) * x (Fin.last N))))
    (hY : ∀ w, Y ⬝ᵥ w = Real.sqrt q * w (Sum.inr ()))
    (hXm : ∀ k, Measurable fun x => X x k) (hXb : ∀ k x, |X x k| ≤ 1 * (1 + ‖x‖) ^ 1) :
    Integrable (fun w => ∫ σ : R → ℝ^(N + 1) × ℝ,
        f (fun l => (σ l).1) * ∏ l, ψ l (shcherbinaTirozziAuxField t v q ρ w (σ l))
        ∂(Measure.pi fun _ : R => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w))
        auxLaw[N, M, r] ∧
      ∫ w, ∫ σ : R → ℝ^(N + 1) × ℝ,
          f (fun l => (σ l).1) * ∏ l, ψ l (shcherbinaTirozziAuxField t v q ρ w (σ l))
          ∂(Measure.pi fun _ : R => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
          ∂auxLaw[N, M, r] =
        ∫ d, ∫ w, ∫ σ : R → ℝ^(N + 1) × ℝ, f (fun l => (σ l).1) * ∏ l, ψ l
            (Real.sqrt v * (X (σ l).1 ⬝ᵥ w) +
              Real.sqrt (1 - v) * (Y ⬝ᵥ w + Real.sqrt (ρ - q) * (σ l).2))
          ∂(Measure.pi fun _ : R =>
            ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted fun p =>
              -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u) d.2.1 d.2.2 p.1 +
                u (Real.sqrt v * (X p.1 ⬝ᵥ w) +
                  Real.sqrt (1 - v) * (Y ⬝ᵥ w + Real.sqrt (ρ - q) * p.2)))
          ∂(Measure.pi fun _ : Fin (N + 1) ⊕ Unit => gaussianReal 0 1) ∂cavLaw[N, M, r] := by
  let S (w : Fin (N + 1) ⊕ Unit → ℝ) (p : ℝ^(N + 1) × ℝ) : ℝ :=
    Real.sqrt v * (X p.1 ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + Real.sqrt (ρ - q) * p.2)
  have hm : Measurable fun p : (Fin (N + 1) ⊕ Unit → ℝ) × (R → ℝ^(N + 1) × ℝ) =>
      f (fun l => (p.2 l).1) * ∏ l, ψ l (S p.1 (p.2 l)) := by
    simp only [S, hX, hY]
    exact (hf.comp (by fun_prop)).mul
      (Finset.measurable_prod _ fun l _ => (hψ l).comp (by fun_prop))
  have hb (w : Fin (N + 1) ⊕ Unit → ℝ) (σ : R → ℝ^(N + 1) × ℝ) :
      |f (fun l => (σ l).1) * ∏ l, ψ l (S w (σ l))| ≤
        |C| * M₀ ^ Fintype.card R * ∏ l, (1 + ‖σ l‖) ^ m := by
    have hf' := abs_comp_le_prod_of_injective hfb (g := Prod.fst) norm_fst_le injective_id σ
    have hp : |∏ l, ψ l (S w (σ l))| ≤ M₀ ^ Fintype.card R :=
      Finset.univ.abs_prod_le_pow_card fun l _ => hM₀ l _
    rw [abs_mul, mul_right_comm]
    exact mul_le_mul hf' hp (abs_nonneg _) ((abs_nonneg _).trans hf')
  obtain ⟨_, _, hB₀, hmom, hEm, hE_le, hE_low⟩ :=
    exists_cavity_exponent_confinement (N := N) (M := M) (κ := κ) (h := h) r hrr ht0 ht1 hu hu0 hD₁
  have hint := integrable_prod_pi_tilted_prod_gaussianReal_sqrt (ι := R)
    (volume : Measure (ℝ^(N + 1))) cavLaw[N, M, r] hκ hB₀ hmom hEm hE_le hE_low
    X Y hXm hXb (Real.sqrt (ρ - q)) hu hu0 hD₁ hv.1 hv.2 hm hb
  have hfield (w : AuxDis[N, M]) (p : ℝ^(N + 1) × ℝ) :
      S (Sum.elim (w.1.2.1 (Fin.last M)) fun _ => w.2) p =
        shcherbinaTirozziAuxField t v q ρ w p := by
    simp only [S, hX, hY]
    rfl
  have hmp := measurePreserving_auxDisorder_to_shared (N := N) (M := M) r
  have h1 := (hmp.integrable_comp hint.aestronglyMeasurable).2 hint
  have h2 := (hmp.integral_comp_of_aestronglyMeasurable hint.aestronglyMeasurable).trans
    (integral_prod _ hint)
  have hpt (w : AuxDis[N, M]) : ∫ σ : R → ℝ^(N + 1) × ℝ,
        f (fun l => (σ l).1) * ∏ l, ψ l (shcherbinaTirozziAuxField t v q ρ w (σ l))
          ∂(Measure.pi fun _ : R => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w) =
      ∫ σ : R → ℝ^(N + 1) × ℝ, f (fun l => (σ l).1) *
          ∏ l, ψ l (S (Sum.elim (w.1.2.1 (Fin.last M)) fun _ => w.2) (σ l))
        ∂(Measure.pi fun _ : R =>
          ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted fun p =>
            -shcherbinaTirozziCavityHamiltonian κ h r rBar t w.1.1 (fun _ => u)
              (fun j => w.1.2.1 j.castSucc) w.1.2.2 p.1 +
                u (S (Sum.elim (w.1.2.1 (Fin.last M)) fun _ => w.2) p)) := by
    simp only [hfield, shcherbinaTirozziAuxGibbs_def]
  exact ⟨h1.congr (ae_of_all _ fun w => (hpt w).symm),
    (integral_congr_ae (ae_of_all _ hpt)).trans h2⟩

/-- **Talagrand, Lemma 3.2.8**: along the auxiliary cavity path, for any factors `ψ r` with two
bounded derivatives (for instance `1`, `u'`, `u'' + u'²`) and any observable `f` of the spins of
polynomial growth, `v ↦ ν_{t,v} (f ∏_r ψ_r (S_v^r))` is differentiable on `(0, 1)` and its
derivative is at most `(n + 1)² B ^ (n + 2)` times
`∑_{a, b} ν_{t,v} (|f| |R^t_{a,b} - (ρ if a = b, else q)|)`, where `n = |R|`, the replicas `a, b`
run over `R` and two fresh ones, and `B` is `1` plus the sum of the bounds on `ψ`, `ψ'`, `ψ''`,
`u'`, `u''`. The constant does not depend on `N`, `M`, `κ`, `h` or `t`. -/
theorem exists_hasDerivAt_shcherbinaTirozziAuxCavity_abs_le [DecidableEq R] {κ h : ℝ}
    (hκ : 0 < κ) (r : ℝ≥0) {rBar : ℝ} (hrr : rBar ≤ r) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {q ρ : ℝ} (hq : 0 ≤ q) (hqρ : q ≤ ρ) {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (hu₂ : Differentiable ℝ (deriv u)) (hu0 : ∀ x, u x ≤ 0) {D₁ D₂ : ℝ}
    (hD₁ : ∀ x, |deriv u x| ≤ D₁) (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂)
    (ψ : R → ℝ → ℝ) (hψd : ∀ r, Differentiable ℝ (ψ r))
    (hψ₂d : ∀ r, Differentiable ℝ (deriv (ψ r))) {M₀ M₁ M₂ : ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀)
    (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁) (hM₂ : ∀ r x, |deriv (deriv (ψ r)) x| ≤ M₂)
    {f : (R → ℝ^(N + 1)) → ℝ} (hf : Measurable f) {C : ℝ} {m : ℕ}
    (hfb : ∀ σ, |f σ| ≤ C * ∏ l, (1 + ‖σ l‖) ^ m) {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ d : ℝ, HasDerivAt (fun v => ∫ w, ∫ σ : R → ℝ^(N + 1) × ℝ,
          f (fun l => (σ l).1) * ∏ l, ψ l (shcherbinaTirozziAuxField t v q ρ w (σ l))
          ∂(Measure.pi fun _ : R => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
          ∂auxLaw[N, M, r]) d v₀ ∧
      |d| ≤ ((Fintype.card R : ℝ) + 1) ^ 2 *
        (1 + |M₀| + |M₁| + |M₂| + |D₁| + |D₂|) ^ (Fintype.card R + 2) *
          ∑ a : Option (Option R), ∑ b : Option (Option R),
            ∫ w, ∫ σ : Option (Option R) → ℝ^(N + 1) × ℝ, |f fun l => (σ (some (some l))).1| *
              |cavOverlap[N, t, (σ a).1, (σ b).1] - if a = b then ρ else q|
            ∂(Measure.pi fun _ : Option (Option R) =>
              shcherbinaTirozziAuxGibbs κ h r rBar t v₀ q ρ u w) ∂auxLaw[N, M, r] := by
  -- the field as a linear form in the shared Gaussians
  obtain ⟨X, Y, hX, hY, horth, hYY, hXX, hXm, hXb, -, -⟩ :=
    exists_auxCavity_field_coefficients N ht0 ht1 q
  have hcov (a b : Option (Option R)) (x y : ℝ^(N + 1)) :
      X x ⬝ᵥ X y - (Y ⬝ᵥ Y + if a = b then Real.sqrt (ρ - q) ^ 2 else 0) =
        cavOverlap[N, t, x, y] - if a = b then ρ else q := by
    rw [hXX, hYY, Real.mul_self_sqrt hq, Real.sq_sqrt (sub_nonneg.2 hqρ)]
    split <;> ring
  obtain ⟨_, _, hB₀, hmom, hEm, hE_le, hE_low⟩ :=
    exists_cavity_exponent_confinement (N := N) (M := M) (κ := κ) (h := h) r hrr ht0 ht1 hu hu0 hD₁
  obtain ⟨d, hd, hdb⟩ :=
    exists_hasDerivAt_integral_integral_pi_tilted_prod_gaussianReal_sqrt_abs_le
      (volume : Measure (ℝ^(N + 1))) cavLaw[N, M, r] hκ hB₀ hmom hEm hE_le hE_low
      X Y hXm hXb horth (Real.sqrt (ρ - q)) hu hu₂ hu0 hD₁ hD₂ ψ hψd hψ₂d hM₀ hM₁ hM₂ hf hfb hv₀
  refine ⟨d, hd.congr_of_eventuallyEq ?_, hdb.trans_eq (congrArg _ ?_)⟩
  · filter_upwards [isOpen_Ioo.mem_nhds hv₀] with s hs
    exact (integrable_and_integral_shcherbinaTirozziAuxCavity_eq (N := N) (M := M) (h := h) hκ r hrr
      ht0 ht1 (Ioo_subset_Icc_self hs) q ρ hu hu0 hD₁ (fun l => (hψd l).continuous.measurable) hM₀
      hf hfb hX hY hXm hXb).2
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    obtain ⟨hFm, hFb⟩ := measurable_and_abs_mul_truncated_overlap_le ht0 ht1 hf hfb a b
      (if a = b then ρ else q)
    have h := (integrable_and_integral_shcherbinaTirozziAuxCavity_eq (N := N) (M := M) (h := h) hκ
      r hrr ht0 ht1 (Ioo_subset_Icc_self hv₀) q ρ hu hu0 hD₁ (ψ := fun _ _ => 1)
      (fun _ => measurable_const) (M₀ := 1) (by simp) hFm hFb hX hY hXm hXb).2
    simp only [Finset.prod_const_one, mul_one] at h
    simp only [hcov]
    exact h.symm

/-- **Talagrand, Lemma 3.2.8, for a common bound on the overlap deviations:** if `c` bounds every
average `ν_{t,v}(|f| |R^t_{a,b} - (ρ if a = b else q)|)`, where `a, b` run over the `n` replicas of
`f` and two fresh ones, then the derivative is at most `(n + 1)² B ^ (n + 2) (n + 2)² c`. Here `B`
is `1` plus the sum of the bounds on `ψ`, `ψ'`, `ψ''`, `u'`, `u''`. -/
theorem exists_hasDerivAt_integral_shcherbinaTirozziAuxCavity_abs_le [DecidableEq R] {κ h : ℝ}
    (hκ : 0 < κ) (r : ℝ≥0) {rBar : ℝ} (hrr : rBar ≤ r) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {q ρ : ℝ} (hq : 0 ≤ q) (hqρ : q ≤ ρ) {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (hu₂ : Differentiable ℝ (deriv u)) (hu0 : ∀ x, u x ≤ 0) {D₁ D₂ : ℝ}
    (hD₁ : ∀ x, |deriv u x| ≤ D₁) (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂)
    {ψ : R → ℝ → ℝ} (hψd : ∀ l, Differentiable ℝ (ψ l))
    (hψ₂d : ∀ l, Differentiable ℝ (deriv (ψ l))) {M₀ M₁ M₂ : ℝ} (hM₀ : ∀ l x, |ψ l x| ≤ M₀)
    (hM₁ : ∀ l x, |deriv (ψ l) x| ≤ M₁) (hM₂ : ∀ l x, |deriv (deriv (ψ l)) x| ≤ M₂)
    {f : (R → ℝ^(N + 1)) → ℝ} (hf : Measurable f) {C : ℝ} {m : ℕ}
    (hfb : ∀ σ, |f σ| ≤ C * ∏ l, (1 + ‖σ l‖) ^ m) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1)
    {c : ℝ} (hc : ∀ a b : Option (Option R), ∫ w, ∫ σ : Option (Option R) → ℝ^(N + 1) × ℝ,
        |f fun l => (σ (some (some l))).1| *
          |cavOverlap[N, t, (σ a).1, (σ b).1] - if a = b then ρ else q|
        ∂(Measure.pi fun _ : Option (Option R) =>
          shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w) ∂auxLaw[N, M, r] ≤ c) :
    ∃ d : ℝ, HasDerivAt (fun v => ∫ w, ∫ σ : R → ℝ^(N + 1) × ℝ,
        f (fun l => (σ l).1) * ∏ l, ψ l (shcherbinaTirozziAuxField t v q ρ w (σ l))
        ∂(Measure.pi fun _ : R => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
        ∂auxLaw[N, M, r]) d v ∧
      |d| ≤ ((Fintype.card R : ℝ) + 1) ^ 2 *
        (1 + |M₀| + |M₁| + |M₂| + |D₁| + |D₂|) ^ (Fintype.card R + 2) *
          (((Fintype.card R : ℝ) + 2) ^ 2 * c) := by
  obtain ⟨d, hd, hdb⟩ := exists_hasDerivAt_shcherbinaTirozziAuxCavity_abs_le (N := N) (M := M)
    (h := h) hκ r hrr ht0 ht1 hq hqρ hu hu₂ hu0 hD₁ hD₂ ψ hψd hψ₂d hM₀ hM₁ hM₂ hf hfb hv
  refine ⟨d, hd, hdb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hc a b).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_option]
  push_cast
  ring

/-- **Continuity of `v ↦ ν_{t,v}(f ∏_l ψ_l(S_v^l))` on `[0, 1]`**. -/
theorem continuousOn_integral_shcherbinaTirozziAuxCavity {κ h : ℝ} (hκ : 0 < κ) (r : ℝ≥0)
    {rBar : ℝ} (hrr : rBar ≤ r) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (q ρ : ℝ) {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hu0 : ∀ x, u x ≤ 0) {D₁ : ℝ} (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    {ψ : R → ℝ → ℝ} (hψ : ∀ l, Continuous (ψ l)) {M₀ : ℝ} (hM₀ : ∀ l x, |ψ l x| ≤ M₀)
    {f : (R → ℝ^(N + 1)) → ℝ} (hf : Measurable f) {C : ℝ} {m : ℕ}
    (hfb : ∀ σ, |f σ| ≤ C * ∏ l, (1 + ‖σ l‖) ^ m) :
    ContinuousOn (fun v => ∫ w, ∫ σ : R → ℝ^(N + 1) × ℝ,
      f (fun l => (σ l).1) * ∏ l, ψ l (shcherbinaTirozziAuxField t v q ρ w (σ l))
      ∂(Measure.pi fun _ : R => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
      ∂auxLaw[N, M, r]) (Icc 0 1) := by
  obtain ⟨X, Y, hX, hY, -, -, -, hXm, hXb, -, -⟩ := exists_auxCavity_field_coefficients N ht0 ht1 q
  obtain ⟨_, _, hB₀, hmom, hEm, hE_le, hE_low⟩ :=
    exists_cavity_exponent_confinement (N := N) (M := M) (κ := κ) (h := h) r hrr ht0 ht1 hu hu0 hD₁
  exact (continuousOn_integral_integral_pi_tilted_prod_gaussianReal_sqrt
    (volume : Measure (ℝ^(N + 1))) cavLaw[N, M, r] hκ hB₀ hmom hEm hE_le hE_low
    X Y hXm hXb (Real.sqrt (ρ - q)) hu hu0 hD₁ ψ hψ hM₀ hf hfb).congr fun _ hv =>
      (integrable_and_integral_shcherbinaTirozziAuxCavity_eq (N := N) (M := M) (h := h) hκ r hrr
        ht0 ht1 hv q ρ hu hu0 hD₁ (fun l => (hψ l).measurable) hM₀ hf hfb hX hY hXm hXb).2

/-- The coefficients of the split path are orthogonal, measurable and have linear coordinate growth.
Their diagonal and off-diagonal covariance differences equal the original ones multiplied by the
time scale `A`. -/
theorem auxCavity_split_field_coefficients (N : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {q ρ A : ℝ} (hq : 0 ≤ q) (hqρ : q ≤ ρ) (hA₀ : 0 ≤ A) (hA₁ : A ≤ 1)
    {X : ℝ^(N + 1) → (Fin (N + 1) ⊕ Unit) ⊕ Fin 2 → ℝ} {Y : (Fin (N + 1) ⊕ Unit) ⊕ Fin 2 → ℝ}
    (hX : X = fun x => Sum.elim (Real.sqrt A • Sum.elim (fun i => (Real.sqrt (N + 1))⁻¹ *
      ((if i = Fin.last N then Real.sqrt t else 1) * x i)) (0 : Unit → ℝ))
        ![Real.sqrt (1 - A) * Real.sqrt q, 0])
    (hY : Y = Sum.elim (Real.sqrt A • Sum.elim (0 : Fin (N + 1) → ℝ) (fun _ => Real.sqrt q))
      ![0, Real.sqrt (1 - A) * Real.sqrt q]) :
    (∀ x, X x ⬝ᵥ Y = 0) ∧
      (∀ x y (p : Prop) [Decidable p],
        X x ⬝ᵥ X y - (Y ⬝ᵥ Y + if p then Real.sqrt (A * (ρ - q)) ^ 2 else 0) =
          A * (cavOverlap[N, t, x, y] - if p then ρ else q)) ∧
      (∀ k, Measurable fun x => X x k) ∧
      ∀ k x, |X x k| ≤ (1 + Real.sqrt q) * (1 + ‖x‖) ^ 1 := by
  subst hX hY
  obtain ⟨X₀, Y₀, -, -, horth, hYY, hXX, hXm, hXb, rfl, rfl⟩ :=
    exists_auxCavity_field_coefficients N ht0 ht1 q
  set s := Real.sqrt (1 - A) * Real.sqrt q with hs_def
  have h (x y : ℝ^(N + 1)) := dotProduct_sub_dotProduct_sumElim_smul (Real.sqrt A) s
    (Sum.elim (fun i => (Real.sqrt (N + 1))⁻¹ *
      ((if i = Fin.last N then Real.sqrt t else 1) * x i)) (0 : Unit → ℝ))
    (Sum.elim (fun i => (Real.sqrt (N + 1))⁻¹ *
      ((if i = Fin.last N then Real.sqrt t else 1) * y i)) (0 : Unit → ℝ))
    (Sum.elim (0 : Fin (N + 1) → ℝ) (fun _ => Real.sqrt q))
  refine ⟨fun x => ?_, fun x y p _ => ?_, ?_, ?_⟩
  · rw [(h x x).2, horth x, mul_zero]
  · have h1 := (h x y).1
    simp only [Real.sq_sqrt hA₀, hXX x y, hYY, Real.mul_self_sqrt hq] at h1
    rw [← sub_sub, h1, Real.sq_sqrt (mul_nonneg hA₀ (sub_nonneg.2 hqρ))]
    split <;> ring
  · rintro (k | j)
    · exact (hXm k).const_mul _
    · exact measurable_const
  · intro k x
    have hq' := Real.sqrt_nonneg q
    have hx := norm_nonneg x
    have hA : Real.sqrt A ≤ 1 := Real.sqrt_le_one.2 hA₁
    rcases k with i | j
    · simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg A)]
      refine (mul_le_of_le_one_left (abs_nonneg _) hA).trans ((hXb i x).trans ?_)
      gcongr
      linarith
    · have hs : |s| ≤ Real.sqrt q := by
        rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hq')]
        exact mul_le_of_le_one_left hq' (Real.sqrt_le_one.2 (by linarith))
      have hj : |(![s, 0] : Fin 2 → ℝ) j| ≤ Real.sqrt q := by
        fin_cases j
        · simpa using hs
        · simp
      exact hj.trans (by
        rw [pow_one]
        nlinarith [mul_nonneg hq' hx])

/-- **The auxiliary path with a part of the variance of `ξ` integrated out.** For `0 ≤ A < 1` the
average at time `A w` is an average at time `w`, in which `u` is replaced by the logarithm of
`W(y) = 𝔼 exp u(y + √((1 - A)(ρ - q)) z)` and each factor `g j` by its average with weight
`exp u`. The coefficients of the shared field are multiplied by `√A`, and there are two further
Gaussian coordinates. -/
theorem integral_shcherbinaTirozziAuxCavity_eq_split
    {κ h : ℝ} (hκ : 0 < κ) (r : ℝ≥0) {rBar : ℝ} (hrr : rBar ≤ r)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (hu₀ : ∀ x, u x ≤ 0) {D₁ : ℝ} (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    {f : (R → ℝ^(N + 1)) → ℝ} (hf : Measurable f)
    {C : ℝ} {m : ℕ} (hfb : ∀ σ, |f σ| ≤ C * ∏ i, (1 + ‖σ i‖) ^ m)
    {g : R → ℝ → ℝ} (hg : ∀ j, Measurable (g j)) {B : ℝ} (hgB : ∀ j y, |g j y| ≤ B)
    {q ρ A w : ℝ} (hqρ : q ≤ ρ) (hA₀ : 0 ≤ A) (hA₁ : A < 1) (hw : w ∈ Icc (0 : ℝ) 1)
    {W : ℝ → ℝ} (hW : W = fun y =>
      ∫ z, Real.exp (u (y + Real.sqrt ((1 - A) * (ρ - q)) * z)) ∂(gaussianReal 0 1))
    {X : ℝ^(N + 1) → (Fin (N + 1) ⊕ Unit) ⊕ Fin 2 → ℝ} {Y : (Fin (N + 1) ⊕ Unit) ⊕ Fin 2 → ℝ}
    (hX : X = fun x => Sum.elim (Real.sqrt A • Sum.elim (fun i => (Real.sqrt (N + 1))⁻¹ *
      ((if i = Fin.last N then Real.sqrt t else 1) * x i)) (0 : Unit → ℝ))
        ![Real.sqrt (1 - A) * Real.sqrt q, 0])
    (hY : Y = Sum.elim (Real.sqrt A • Sum.elim (0 : Fin (N + 1) → ℝ) (fun _ => Real.sqrt q))
      ![0, Real.sqrt (1 - A) * Real.sqrt q])
    {S : ((Fin (N + 1) ⊕ Unit) ⊕ Fin 2 → ℝ) → ℝ^(N + 1) × ℝ → ℝ}
    (hS : S = fun ω p => Real.sqrt w * (X p.1 ⬝ᵥ ω) +
      Real.sqrt (1 - w) * (Y ⬝ᵥ ω + Real.sqrt (A * (ρ - q)) * p.2)) :
    ∫ ω, ∫ σ : R → ℝ^(N + 1) × ℝ,
        f (fun j => (σ j).1) * ∏ j, g j (shcherbinaTirozziAuxField t (A * w) q ρ ω (σ j))
        ∂(Measure.pi fun _ : R => shcherbinaTirozziAuxGibbs κ h r rBar t (A * w) q ρ u ω)
        ∂auxLaw[N, M, r] =
      ∫ d, ∫ ω, ∫ σ : R → ℝ^(N + 1) × ℝ, f (fun j => (σ j).1) * ∏ j,
          (∫ z, g j (S ω (σ j) + Real.sqrt ((1 - A) * (ρ - q)) * z) *
            Real.exp (u (S ω (σ j) + Real.sqrt ((1 - A) * (ρ - q)) * z)) ∂(gaussianReal 0 1)) /
              W (S ω (σ j))
        ∂(Measure.pi fun _ : R =>
          ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted fun p =>
            -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u) d.2.1 d.2.2 p.1 +
              Real.log (W (S ω p)))
        ∂(Measure.pi fun _ : (Fin (N + 1) ⊕ Unit) ⊕ Fin 2 => gaussianReal 0 1)
        ∂cavLaw[N, M, r] := by
  subst hW hX hY hS
  have hum := hu.continuous.measurable
  obtain ⟨X₀, Y₀, hXdot, hYdot, -, -, -, hXm, hXb, rfl, rfl⟩ :=
    exists_auxCavity_field_coefficients N ht₀ ht₁ q
  refine (integrable_and_integral_shcherbinaTirozziAuxCavity_eq (N := N) (M := M) (h := h) hκ r hrr
    ht₀ ht₁ ⟨mul_nonneg hA₀ hw.1, (mul_le_of_le_one_right hA₀ hw.2).trans hA₁.le⟩ q ρ hu hu₀ hD₁ hg
    hgB hf hfb hXdot hYdot hXm hXb).2.trans (integral_congr_ae (ae_of_all _ fun d => ?_))
  have hEm : Measurable fun x => -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u)
      d.2.1 d.2.2 x :=
    (measurable_shcherbinaTirozziCavityHamiltonian_apply κ h r rBar t d.1 (fun _ => hum) d.2.1
      d.2.2).neg
  have hconf (x : ℝ^(N + 1)) := (neg_shcherbinaTirozziCavityHamiltonian_le κ h d.1 hrr ht₀ ht₁
    (fun _ => hu₀) d.2.1 d.2.2 x).trans_eq (congrArg (· - _) (zero_add _).symm)
  have hfi := integrable_pi_mul_exp_of_confining (μ := volume) hκ hEm.aestronglyMeasurable hconf
    hf.aestronglyMeasurable hfb
  simp only [Real.exp_sum, mul_comm (f _)] at hfi
  have h := integral_integral_pi_tilted_prod_gaussianReal_sqrt_eq_split
    (integrable_exp_of_confining (μ := volume) hκ hEm.aestronglyMeasurable hconf) hEm
    _ (fun i => hXm (Sum.inl i)) hum hu₀ hf hfi hg hgB q (sub_nonneg.2 hqρ) hA₀ hA₁ hw.1 hw.2
    rfl rfl rfl
  refine Eq.trans ?_ h
  have hfield (ω : Fin (N + 1) ⊕ Unit → ℝ) (x : ℝ^(N + 1)) (ξ : ℝ) :
      Real.sqrt (A * w) * (Sum.elim (fun i => (Real.sqrt (N + 1))⁻¹ *
          ((if i = Fin.last N then Real.sqrt t else 1) * x i)) (0 : Unit → ℝ) ⬝ᵥ ω) +
        Real.sqrt (1 - A * w) * (Sum.elim (0 : Fin (N + 1) → ℝ) (fun _ : Unit => Real.sqrt q) ⬝ᵥ ω +
          Real.sqrt (ρ - q) * ξ) =
      Real.sqrt (A * w) * ((fun i => (Real.sqrt (N + 1))⁻¹ *
          ((if i = Fin.last N then Real.sqrt t else 1) * x i)) ⬝ᵥ fun i => ω (Sum.inl i)) +
        Real.sqrt (1 - A * w) * Real.sqrt q * ω (Sum.inr ()) +
          Real.sqrt (1 - A * w) * Real.sqrt (ρ - q) * ξ := by
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add, Finset.univ_unique,
      Finset.sum_singleton]
    ring
  simp only [hfield]
  rfl

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.SmoothCutoff
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExponentialRate
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.RandomHalfspaces
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.StdGaussianNeighborhood
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.DisorderConcentration
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.ExternalFieldShift
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.FreeEnergyLimit
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintPerturbation
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardFunctionalLowerBound
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.SoftPartitionLowerBound

import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintUpperBound
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.OverlapNotation
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.Convexity
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintUniqueness
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Hard constraints under a Gaussian confinement: the lower bound

Let `σ` be a Gaussian vector of `ℝ^N` with independent coordinates of variance `1 / (2 κ)`, and let
the disorder `g k`, `g₀` consist of independent standard Gaussian variables. For `M ≤ α₀ N` with
`α₀ < 2`, the partition function

`Z = 𝔼_σ [1_{⟪g k, σ⟫ ≥ √N τ_k for all k} exp (h ⟪g₀, σ⟫)]`

is at least `exp (N (F - ε))`, outside an event whose probability is exponentially small in `N`.
Here `F` is any lower bound for the mean free energy of steep smooth penalties for the thresholds
`τ_k`, normalized for the Gaussian probability measure. For thresholds `τ_k ≤ τ` with `τ ≥ 0` the
replica-symmetric value of the hard constraints with the threshold `τ` is such a bound. With the
upper bound this proves Theorem 8.3.1 of Talagrand's book.

The proof differs from the one in the book, which compares soft and hard constraints through
Theorem 8.2.4. It has the following steps.

* With probability at least one half, the points that violate the constraints by a small amount, in
  the sum of the squares, have the right Gaussian measure (`SoftPartitionLowerBound`).
* By the concentration of the Gaussian measure, all but an exponentially small part of the disorder
  is close to a disorder with this property.
* The constraints can be solved with some room, by Gordon's inequality. Since they are convex, a
  small move of the slightly violating points towards such solutions repairs all the violations
  (`ConstraintRepair`, `HardConstraintPerturbation`).

## Main results

* `SpinGlasses.exists_measureReal_hardPartition_lt_exp_le_of_le_freeEnergy`: the lower bound by the
  free energy of steep penalties, for a threshold for each constraint.
* `SpinGlasses.exists_measureReal_shcherbinaTirozzi_hardPartition_lt_exp_le_of_le_add`: the lower
  bound by the replica-symmetric value for `τ`, for thresholds that are a little larger than `τ`.
* `SpinGlasses.exists_measureReal_shcherbinaTirozzi_hardPartition_lt_exp_le`: the same bound for
  thresholds of at most `τ`.
* `SpinGlasses.exists_measureReal_not_shcherbinaTirozzi_hardPartition_mem_Ico_le`: both bounds
  together, for constant thresholds.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Springer, 2011, Theorem 8.3.1.
* M. Shcherbina, B. Tirozzi, *Rigorous solution of the Gardner problem*, Comm. Math. Phys. 234
  (2003), 383-422.
-/

public section

open MeasureTheory ProbabilityTheory Set Module
open scoped Real RealInnerProductSpace Matrix SpinGlasses.ConstraintOverlaps
  SpinGlasses.DisorderNotation

namespace SpinGlasses

variable {N M : ℕ}

/-- **Disorders far from a set of probability at least one half are rare.** All but
`2 exp (-t² N / 8)` of the disorder is within the distance `t √N` of the set, if `t √N ≥ 4`. -/
private theorem measureReal_not_exists_near_le {A : Set Dis[N, M]}
    (hA : MeasurableSet A) (hAP : 1 / 2 ≤ law[N, M].real A) {t : ℝ} (ht : 0 ≤ t)
    (htN : 16 ≤ t ^ 2 * N) :
    law[N, M].real {d | ¬∃ d' ∈ A, ∑ k, ‖(WithLp.toLp 2 (d.1 k) : ℝ^N) - WithLp.toLp 2 (d'.1 k)‖ ^ 2
      + ‖(WithLp.toLp 2 d.2 : ℝ^N) - WithLp.toLp 2 d'.2‖ ^ 2 ≤ t ^ 2 * N} ≤
      2 * Real.exp (-(t ^ 2 * N / 8)) := by
  have hmp := measurePreserving_stdGaussian_shcherbinaTirozziDisorder N M
  set Ψ := fun ω : EuclideanSpace ℝ ((Fin M × Fin N) ⊕ Fin N) =>
    ((fun k i => ω (Sum.inl (k, i)), fun i => ω (Sum.inr i)) :
      Dis[N, M]) with hΨ
  set Φ := fun d : Dis[N, M] =>
    (WithLp.toLp 2 (Sum.elim (fun p => d.1 p.1 p.2) d.2) :
      EuclideanSpace ℝ ((Fin M × Fin N) ⊕ Fin N)) with hΦ
  have hΦm : Measurable Φ := (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 (by
    rintro (p | i) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop))
  have hΦΨ : Φ ∘ Ψ = id := by
    funext ω
    ext (p | i) <;> rfl
  have hΦmp : MeasurePreserving Φ law[N, M] (stdGaussian _) :=
    ⟨hΦm, by rw [← hmp.map_eq, Measure.map_map hΦm hmp.measurable, hΦΨ, Measure.map_id]⟩
  have hs : 4 ≤ t * √N := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt N.cast_nonneg]
    linarith only [htN]
  have hAE : 1 / 2 ≤ (stdGaussian _).real (Ψ ⁻¹' A) := by
    rwa [hmp.measureReal_preimage hA.nullMeasurableSet]
  have h1 := measureReal_stdGaussian_le_infDist_le hAE hs
  rw [← hΦmp.measureReal_preimage (measurableSet_le measurable_const
    (Metric.continuous_infDist_pt _).measurable).nullMeasurableSet, neg_div, mul_pow,
    Real.sq_sqrt N.cast_nonneg] at h1
  refine (measureReal_mono fun d hd => ?_).trans h1
  by_contra hlt
  have hne : (Ψ ⁻¹' A).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty.1 hemp, measureReal_empty] at hAE
    norm_num at hAE
  obtain ⟨ω, hω, hdist⟩ := (Metric.infDist_lt_iff hne).1 (not_le.1 hlt)
  refine hd ⟨Ψ ω, hω, ?_⟩
  have h2 := pow_le_pow_left₀ dist_nonneg hdist.le 2
  simp only [mul_pow, Real.sq_sqrt N.cast_nonneg, dist_eq_norm, EuclideanSpace.norm_sq_eq,
    Fintype.sum_sum_type, Fintype.sum_prod_type] at h2 ⊢
  exact h2

/-- **The constraints can be solved with room**, outside an exponentially small event, for the
disorder of the model. The thresholds enter only through the bound for the sum of the fourth powers
of their positive parts. -/
private theorem exists_measureReal_not_solvable_le {α₀ T : ℝ} (hα₀ : α₀ < 2) (hT : 0 ≤ T) :
    ∃ δ c R c' : ℝ, 0 < δ ∧ 0 < c ∧ 0 < c' ∧ ∀ (N M : ℕ) (τ : Fin M → ℝ), (M : ℝ) ≤ α₀ * N →
      ∑ k, max (τ k) 0 ^ 4 ≤ T * N →
      law[N, M].real {d | ¬∀ v : Fin M → ℝ, ∑ k, v k ^ 2 ≤ c ^ 2 * N →
        ∃ r : ℝ^N, ‖r‖ ^ 2 ≤ R ^ 2 * N ∧
          ∀ k, τ k + δ + v k ≤ (√N)⁻¹ * ⟪WithLp.toLp 2 (d.1 k), r⟫} ≤
        4 * Real.exp (-c' * N) := by
  set α₁ := max α₀ 0 with hα₁
  obtain ⟨R, hR, m, hm, hsum⟩ := exists_radius_forall_sum_integral_le (α := α₁)
    (C := α₁ + T) (le_max_right _ _) (max_lt hα₀ two_pos) (by positivity)
  obtain ⟨δ, hδ, c, hc, c', hc', hsolve⟩ := exists_forall_measureReal_pi_not_forall_exists_le_exp
    (α := α₁) (one_pos.trans_le hR) hm
  refine ⟨δ, c, R, c', hδ, hc, hc', fun N M τ hM hτ => ?_⟩
  have hM' : (Fintype.card (Fin M) : ℝ) ≤ α₁ * Fintype.card (Fin N) := by
    simpa only [Fintype.card_fin] using
      hM.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) N.cast_nonneg)
  have h1 := hsolve (Fin M) (Fin N) τ hM' (hsum (Fin M) _ _ hM' (by
    refine (Finset.sum_le_sum (g := fun k => 1 + max (τ k) 0 ^ 4) fun k _ => ?_).trans ?_
    · linarith only [sq_nonneg (max (τ k) 0 ^ 2 - 1), sq_nonneg (max (τ k) 0 ^ 2)]
    · rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_one, Finset.card_univ]
      linarith only [hM', hτ, congrArg (fun n : ℕ => T * (n : ℝ)) (Fintype.card_fin N)]))
  simp only [Fintype.card_fin] at h1
  have hle (S : Set (Fin M → Fin N → ℝ)) : law[N, M] (Prod.fst ⁻¹' S) ≤
      (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1) S :=
    (Measure.le_map_apply measurable_fst.aemeasurable S).trans_eq
      (by rw [measurePreserving_fst.map_eq])
  refine le_trans ?_ ((ENNReal.toReal_mono (measure_ne_top _ _) (hle _)).trans h1)
  refine measureReal_mono (fun d hd => ?_) (measure_ne_top _ _)
  refine mt (fun hall v hv => ?_) hd
  obtain ⟨r, hr, hk⟩ := hall v hv
  refine ⟨WithLp.toLp 2 r, by simpa [EuclideanSpace.norm_sq_eq] using hr, fun k =>
    (hk k).trans_eq ?_⟩
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]

/-- A dimension above `1 + 16 / t²` is positive and satisfies `16 ≤ t² N`. -/
private theorem pos_and_le_sq_mul_of_lt {N : ℕ} {t : ℝ} (ht : 0 < t) (h : 1 + 16 / t ^ 2 < N) :
    0 < N ∧ 16 ≤ t ^ 2 * N := by
  have h1 : 0 < 16 / t ^ 2 := by positivity
  refine ⟨Nat.cast_pos.1 (h1.trans (by linarith only [h])), ?_⟩
  linarith only [(div_le_iff₀ (by positivity)).1 (by linarith only [h] : 16 / t ^ 2 ≤ N)]

/-- Two exponentially small quantities are at most `K exp (-n / K)` for a large `K`. -/
private theorem add_exp_le_mul_exp_neg_div {a c' K n : ℝ} (hn : 0 ≤ n) (ha : 0 < a) (hc' : 0 < c')
    (hK : max 6 (min a c')⁻¹ ≤ K) :
    2 * Real.exp (-(a * n)) + 4 * Real.exp (-c' * n) ≤ K * Real.exp (-n / K) := by
  have hc : 0 < min a c' := lt_min ha hc'
  have h1 : Real.exp (-(a * n)) ≤ Real.exp (-(min a c' * n)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hn))
  have h2 : Real.exp (-c' * n) ≤ Real.exp (-(min a c' * n)) := by
    rw [neg_mul]
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hn))
  have h3 : Real.exp (-(min a c' * n)) = Real.exp (-n / (min a c')⁻¹) := by
    rw [div_inv_eq_mul]; ring_nf
  have h4 := Real.mul_exp_neg_div_le_mul_exp_neg_div (inv_pos.2 hc) (le_max_right 6 _) hn
  have h5 := Real.mul_exp_neg_div_le_mul_exp_neg_div (x := n)
    (show 0 < max 6 (min a c')⁻¹ by positivity) hK hn
  have h6 : Real.exp (-n / (min a c')⁻¹) ≤ Real.exp (-n / max 6 (min a c')⁻¹) := by
    refine Real.exp_le_exp.2 ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hn (inv_pos.2 hc) (le_max_right _ _)
  have h7 := mul_le_mul_of_nonneg_right (le_max_left 6 (min a c')⁻¹)
    (Real.exp_pos (-n / max 6 (min a c')⁻¹)).le
  rw [h3] at h1 h2
  linarith only [h1, h2, h5, h6, h7]

/-- **The free energy of steep penalties bounds the partition function of the hard constraints from
below.** Fix a compact set of the parameters with load less than two, bounds `T, C ≥ 0` and `ε > 0`.
There is a steepness `δ > 0` with the following property. Let the concave nondecreasing penalties
`u k ≤ 0` satisfy `τ k - y ≤ δ (1 - u k y)` for all `y`, with thresholds such that
`∑ k, (τ k)₊ ^ 4 ≤ T N`. Let `F + (1 + log (2 κ)) / 2 ≥ -C`, and let the mean free energy of the
penalties, without its constant `log (2 π e) / 2`, be at least `F`. Then, outside an event of
probability at most `K exp (-N / K)`, the partition function of the hard constraints with the
thresholds `τ k`, for the Gaussian probability measure of variance `1 / (2 κ)`, is at least
`exp (N (F + (1 + log (2 κ)) / 2 - ε))`. The constant `K` depends also on the bound `D` for the
penalties. -/
theorem exists_measureReal_hardPartition_lt_exp_le_of_le_freeEnergy
    {κ₀ κ₁ α₀ h₀ T C ε : ℝ} (hκ₀ : 0 < κ₀) (hα₀ : α₀ < 2) (hT : 0 ≤ T) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ δ > 0, ∀ D : ℝ, ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h : ℝ) (τ : Fin M → ℝ) (u : Fin M → ℝ → ℝ)
      (F : ℝ), κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ → (M : ℝ) ≤ α₀ * N → ∑ k, max (τ k) 0 ^ 4 ≤ T * N →
      (∀ k, ConcaveOn ℝ univ (u k)) → (∀ k, Monotone (u k)) → (∀ k y, u k y ≤ 0) →
      (∀ k y, -D * (1 + |y|) ≤ u k y) → (∀ k, Differentiable ℝ (u k)) →
      (∀ k y, |deriv (u k) y| ≤ D) → (∀ k y, τ k - y ≤ δ * (1 - u k y)) →
      -C ≤ F + (1 + Real.log (2 * κ)) / 2 →
      F ≤ (N : ℝ)⁻¹ * ∫ d : Dis[N, M], Real.log (∫ σ, Real.exp
        (-shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ)) ∂law[N, M] -
          Real.log (2 * π * Real.exp 1) / 2 →
      law[N, M].real {d | ∫ σ in {σ : ℝ^N | ∀ k, τ k ≤ (Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ i},
          Real.exp (h * ∑ i, d.2 i * σ i)
          ∂((stdGaussian (ℝ^N)).map fun x => (Real.sqrt (2 * κ))⁻¹ • x) <
        Real.exp (N * (F + (1 + Real.log (2 * κ)) / 2 - ε))} ≤ K * Real.exp (-N / K) := by
  obtain ⟨ρ, hρ, htyp⟩ := exists_measurableSet_exp_le_stdGaussian_real_sum_violation_sq_le
    (κ₁ := κ₁) (h₀ := h₀) hκ₀ hα₀ hT hC (half_pos hε)
  obtain ⟨δ₁, c, R, c', hδ₁, hc, hc', hsolve⟩ := exists_measureReal_not_solvable_le hα₀ hT
  obtain ⟨t, η, ht, -, hη, hpert⟩ := exists_exp_neg_mul_le_hardConstraint_of_norm_sub_sq_le
    (κ₁ := κ₁) (α₀ := α₀) (h₀ := h₀) (R := R) hκ₀ hδ₁ hc hρ (half_pos hε)
  obtain ⟨δ, hδ, htyp⟩ := htyp η hη
  refine ⟨δ, hδ, fun D => ?_⟩
  obtain ⟨N₀, hN₀⟩ := htyp D
  obtain ⟨K, hK, hlarge⟩ := Real.exists_forall_le_mul_exp_neg_div_of_lt (max N₀ (1 + 16 / t ^ 2))
    (by positivity : 0 < max 6 (min (t ^ 2 / 8) c')⁻¹)
  refine ⟨K, hK, fun N M κ h τ u F hκ hκ' hh hM hτ hu hum hu0 hgrow hud hD hpen hCF hF =>
    hlarge N _ N.cast_nonneg measureReal_le_one fun hN => ?_⟩
  obtain ⟨hN0, htN⟩ := pos_and_le_sq_mul_of_lt ht ((le_max_right _ _).trans_lt hN)
  obtain ⟨A, hA, hAP, hAl⟩ := hN₀ N M κ h τ u F
    (by exact_mod_cast ((le_max_left _ _).trans_lt hN).le) hκ hκ' hh hM hτ hu hum hu0 hgrow hud hD
    hpen hCF hF
  have hexp := add_exp_le_mul_exp_neg_div (n := N) N.cast_nonneg (a := t ^ 2 / 8) (by positivity)
    hc' le_rfl
  rw [show t ^ 2 / 8 * N = t ^ 2 * N / 8 by ring] at hexp
  refine (measureReal_mono (s₂ := _ ∪ _) fun d hd => ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (measureReal_not_exists_near_le hA hAP ht.le htN)
      (hsolve N M τ hM hτ)).trans hexp))
  by_contra hgood
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hgood
  obtain ⟨⟨d', hd', hnear⟩, hs⟩ := hgood
  obtain ⟨hy', hvol⟩ := hAl d' hd'
  have key := hpert N M τ κ h (fun k => WithLp.toLp 2 (d.1 k)) (fun k => WithLp.toLp 2 (d'.1 k))
    (WithLp.toLp 2 d.2) (WithLp.toLp 2 d'.2) hN0 hM hκ hκ' hh hnear hy' hs
  refine absurd hd.out (not_lt.2 ?_)
  rw [setIntegral_hardConstraint_eq_shift (hκ₀.trans_le hκ)]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hvol (Real.exp_pos _).le).trans key)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (le_of_eq (by ring))

/-- The sum of the fourth powers of thresholds `τ k ≤ T`. -/
private theorem sum_max_pow_four_le {N M : ℕ} {α T : ℝ} (hT : 0 ≤ T) (hM : (M : ℝ) ≤ α * N)
    {τ : Fin M → ℝ} (hτ : ∀ k, τ k ≤ T) : ∑ k, max (τ k) 0 ^ 4 ≤ max α 0 * T ^ 4 * N := by
  refine (Finset.sum_le_card_nsmul _ _ (T ^ 4) fun k _ =>
    pow_le_pow_left₀ (le_max_right _ _) (max_le (hτ k) hT) 4).trans ?_
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right (hM.trans (mul_le_mul_of_nonneg_right
    (le_max_left α 0) N.cast_nonneg)) (show 0 ≤ T ^ 4 by positivity)]

/-- **Lower bound for the hard constraints with some room.** Let `(q₀, ρ₀)` be the
critical point of the replica-symmetric functional `F` of the hard constraint with the threshold `τ`
for the load `M / N ≤ α₀ < 2`. There is `δ > 0` such that for all thresholds `τ' k ≤ τ + δ`, outside
an event of probability at most `K exp (-N / K)`, the partition function for the Gaussian
probability measure of variance `1 / (2 κ)` is at least
`exp (N (F(q₀, ρ₀) + (1 + log (2 κ)) / 2 - ε))`. The constants `δ` and `K` depend only on
`κ₀, κ₁, h₀, α₀, τ, ε`. -/
theorem exists_measureReal_shcherbinaTirozzi_hardPartition_lt_exp_le_of_le_add
    {κ₀ κ₁ α₀ h₀ τ ε : ℝ} (hκ₀ : 0 < κ₀) (hα₀ : α₀ < 2) (hτ : 0 ≤ τ) (hε : 0 < ε) :
    ∃ δ > 0, ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h q₀ ρ₀ : ℝ), κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ →
      (M : ℝ) ≤ α₀ * N → 0 ≤ q₀ → q₀ < ρ₀ →
      HasDerivWithinAt (fun q => shcherbinaTirozziHardFunctional (M / N) κ h τ q ρ₀) 0
        (Ici 0) q₀ →
      HasDerivAt (fun ρ => shcherbinaTirozziHardFunctional (M / N) κ h τ q₀ ρ) 0 ρ₀ →
      ∀ τ' : Fin M → ℝ, (∀ k, τ' k ≤ τ + δ) →
      law[N, M].real {d | ∫ σ in {σ : ℝ^N | ∀ k, τ' k ≤ (Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ i},
          Real.exp (h * ∑ i, d.2 i * σ i)
          ∂((stdGaussian (ℝ^N)).map fun x => (Real.sqrt (2 * κ))⁻¹ • x) <
        Real.exp (N * (shcherbinaTirozziHardFunctional (M / N) κ h τ q₀ ρ₀ +
          (1 + Real.log (2 * κ)) / 2 - ε))} ≤ K * Real.exp (-N / K) := by
  obtain ⟨C, hC, hRS⟩ := exists_neg_le_shcherbinaTirozziHardFunctional κ₀ κ₁ α₀ h₀ τ hκ₀ hα₀ hτ
  obtain ⟨δ', hδ', hhard⟩ := exists_measureReal_hardPartition_lt_exp_le_of_le_freeEnergy
    (κ₁ := κ₁) (h₀ := h₀) (T := max α₀ 0 * (τ + 1) ^ 4) (C := C + ε / 2) hκ₀ hα₀ (by positivity)
    (by positivity) (half_pos hε)
  obtain ⟨δ₁, hδ₁, hlim⟩ := exists_abs_shcherbinaTirozzi_freeEnergy_sub_hard_le_of_large
    (κ₁ := κ₁) (h₀ := h₀) hκ₀ hα₀ hτ (half_pos hε)
  obtain ⟨D, hcut⟩ := exists_forall_exists_contDiff_concaveOn_nonpos_steep
    (lt_min hδ₁ (half_pos hδ')) 4
  obtain ⟨u, hs, hconc, hum, hu0, huτ, hlow, hpen, hD⟩ := hcut τ
  have hdiff (k : ℕ) (hk : k < 4) : Differentiable ℝ (iteratedDeriv k u) :=
    (contDiff_infty.1 hs 4).differentiable_iteratedDeriv k (by exact_mod_cast hk)
  have hud : Differentiable ℝ u := by simpa only [iteratedDeriv_zero] using hdiff 0 (by norm_num)
  have hD1 : ∀ x, |deriv u x| ≤ D := by
    simpa only [iteratedDeriv_one] using hD 1 le_rfl (by norm_num)
  obtain ⟨D', hDD', hgrow⟩ := exists_ge_neg_mul_one_add_abs_of_abs_deriv_le hud hD1
  obtain ⟨N₀, hN₀⟩ := hlim hconc huτ ((Real.exp_le_exp.2 (hum (sub_le_sub_left
    (min_le_left _ _) τ))).trans (hlow.trans (min_le_left _ _))) hdiff hD
  obtain ⟨K, hK, hhard⟩ := hhard D'
  obtain ⟨K', hK', hlarge⟩ := Real.exists_forall_le_mul_exp_neg_div_of_lt N₀ hK
  refine ⟨min 1 (δ' / 2), by positivity, K', hK', fun N M κ h q₀ ρ₀ hκ hκ' hh hM hq₀ hqρ hcq hcρ τ'
    hτ' => hlarge N _ N.cast_nonneg measureReal_le_one fun hN => ?_⟩
  have hN0 : (0 : ℝ) < N := N₀.cast_nonneg.trans_lt hN
  rw [Nat.cast_lt] at hN
  have hT : ∑ k, max (τ' k) 0 ^ 4 ≤ max α₀ 0 * (τ + 1) ^ 4 * N := sum_max_pow_four_le
    (by positivity) hM fun k => (hτ' k).trans (add_le_add_right (min_le_left _ _) _)
  have hlow := hRS _ κ h q₀ ρ₀ (by positivity) ((div_le_iff₀ hN0).2 hM) hκ hκ' hh hq₀ hqρ hcq hcρ
  have hsteep (k : Fin M) (y : ℝ) : τ' k - y ≤ δ' * (1 - u y) := by
    have h1 := (hpen y).trans (mul_le_mul_of_nonneg_right (min_le_right δ₁ (δ' / 2))
      (sub_nonneg.2 ((hu0 y).trans zero_le_one)))
    have h2 := (hτ' k).trans (add_le_add_right (min_le_right 1 (δ' / 2)) τ)
    linarith only [h1, h2, mul_nonneg hδ'.le (neg_nonneg.2 (hu0 y))]
  have h1 := hhard N M κ h τ' (fun _ => u)
    (shcherbinaTirozziHardFunctional (M / N) κ h τ q₀ ρ₀ - ε / 2) hκ hκ' hh hM hT (fun _ => hconc)
    (fun _ => hum) (fun _ => hu0) (fun _ => hgrow) (fun _ => hud) (fun _ y => (hD1 y).trans hDD')
    hsteep (by linarith only [hlow]) ?_
  · refine le_trans (le_of_eq ?_) h1
    congr! 5
    ring
  · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    push_cast at hM hcq hcρ ⊢
    have h2 := (abs_le.1 (hN₀ n M (by omega) rfl ((div_le_iff₀ (by positivity)).2 hM) hκ hκ'
      hh hq₀ hqρ hcq hcρ).2).1
    rw [show 2 * Real.exp 1 * π = 2 * π * Real.exp 1 by ring] at h2
    linarith only [h2]

/-- **Lower bound for the hard constraints under a Gaussian confinement** (the lower half of
Talagrand, Theorem 8.3.1, (8.38)). Let `(q₀, ρ₀)` be the critical point of the replica-symmetric
functional `F` of the hard constraint for the load `M / N ≤ α₀ < 2`. For every `ε > 0`, outside
an event of probability at most `K exp (-N / K)`, the partition function of the hard constraints
with thresholds `τ' k ≤ τ`, for the Gaussian probability measure of variance `1 / (2 κ)`, is at
least `exp (N (F(q₀, ρ₀) + (1 + log (2 κ)) / 2 - ε))`. The constant `K` depends only on
`κ₀, κ₁, h₀, α₀, τ, ε`. -/
theorem exists_measureReal_shcherbinaTirozzi_hardPartition_lt_exp_le
    {κ₀ κ₁ α₀ h₀ τ ε : ℝ} (hκ₀ : 0 < κ₀) (hα₀ : α₀ < 2) (hτ : 0 ≤ τ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h q₀ ρ₀ : ℝ), κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ →
      (M : ℝ) ≤ α₀ * N → 0 ≤ q₀ → q₀ < ρ₀ →
      HasDerivWithinAt (fun q => shcherbinaTirozziHardFunctional (M / N) κ h τ q ρ₀) 0
        (Ici 0) q₀ →
      HasDerivAt (fun ρ => shcherbinaTirozziHardFunctional (M / N) κ h τ q₀ ρ) 0 ρ₀ →
      ∀ τ' : Fin M → ℝ, (∀ k, τ' k ≤ τ) →
      ∀ P : Measure Dis[N, M],
      P = (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin N => gaussianReal 0 1) →
      P.real {d | ∫ σ in {σ : ℝ^N | ∀ k, τ' k ≤ (Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ i},
          Real.exp (h * ∑ i, d.2 i * σ i)
          ∂((stdGaussian (ℝ^N)).map fun x => (Real.sqrt (2 * κ))⁻¹ • x) <
        Real.exp (N * (shcherbinaTirozziHardFunctional (M / N) κ h τ q₀ ρ₀ +
          (1 + Real.log (2 * κ)) / 2 - ε))} ≤
        K * Real.exp (-N / K) := by
  obtain ⟨δ, hδ, K, hK, hlow⟩ :=
    exists_measureReal_shcherbinaTirozzi_hardPartition_lt_exp_le_of_le_add (κ₁ := κ₁) (h₀ := h₀)
      hκ₀ hα₀ hτ hε
  refine ⟨K, hK, fun N M κ h q₀ ρ₀ hκ hκ' hh hM hq₀ hqρ hcq hcρ τ' hτ' P hP => ?_⟩
  rw [hP]
  exact hlow N M κ h q₀ ρ₀ hκ hκ' hh hM hq₀ hqρ hcq hcρ τ' fun k =>
    (hτ' k).trans (le_add_of_nonneg_right hδ.le)

/-- **The hard constraints under a Gaussian confinement** (Talagrand, Theorem 8.3.1, (8.38)). For
the load `M / N ≤ α₀ < 2` and every `ε > 0`, outside an event of probability at most
`K exp (-N / K)`, the partition function `Z` of the constraints `τ ≤ N^{-1/2} ⟪g k, σ⟫` for the
Gaussian probability measure of variance `1 / (2 κ)` is positive, and `log Z / N` differs from
`F(q₀, ρ₀) + (1 + log (2 κ)) / 2` by less than `ε`. The constant `K` depends only on
`κ₀, κ₁, h₀, α₀, τ, ε`. The statement avoids the logarithm of zero by bounding `Z` itself. -/
theorem exists_measureReal_not_shcherbinaTirozzi_hardPartition_mem_Ico_le
    {κ₀ κ₁ α₀ h₀ τ ε : ℝ} (hκ₀ : 0 < κ₀) (hα₀ : α₀ < 2) (hτ : 0 ≤ τ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h q₀ ρ₀ : ℝ), κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ →
      (M : ℝ) ≤ α₀ * N → 0 ≤ q₀ → q₀ < ρ₀ →
      HasDerivWithinAt (fun q => shcherbinaTirozziHardFunctional (M / N) κ h τ q ρ₀) 0
        (Ici 0) q₀ →
      HasDerivAt (fun ρ => shcherbinaTirozziHardFunctional (M / N) κ h τ q₀ ρ) 0 ρ₀ →
      ∀ P : Measure Dis[N, M],
      P = (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin N => gaussianReal 0 1) →
      P.real {d | ∫ σ in {σ : ℝ^N | ∀ k, τ ≤ (Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ i},
          Real.exp (h * ∑ i, d.2 i * σ i)
          ∂((stdGaussian (ℝ^N)).map fun x => (Real.sqrt (2 * κ))⁻¹ • x) ∉
        Ico (Real.exp (N * (shcherbinaTirozziHardFunctional (M / N) κ h τ q₀ ρ₀ +
            (1 + Real.log (2 * κ)) / 2 - ε)))
          (Real.exp (N * (shcherbinaTirozziHardFunctional (M / N) κ h τ q₀ ρ₀ +
            (1 + Real.log (2 * κ)) / 2 + ε)))} ≤
        K * Real.exp (-N / K) := by
  obtain ⟨K₁, hK₁, h₁⟩ := exists_measureReal_shcherbinaTirozzi_hardPartition_lt_exp_le
    (κ₁ := κ₁) (h₀ := h₀) hκ₀ hα₀ hτ hε
  obtain ⟨K₂, hK₂, h₂⟩ := exists_measureReal_exp_le_shcherbinaTirozzi_hardPartition_le
    (κ₁ := κ₁) (h₀ := h₀) hκ₀ hα₀ hτ hε
  refine ⟨K₁ + K₂, by positivity, fun N M κ h q₀ ρ₀ hκ hκ' hh hM hq₀ hqρ hcq hcρ P hP => ?_⟩
  have hprob : IsProbabilityMeasure P := by rw [hP]; infer_instance
  have h3 := h₁ N M κ h q₀ ρ₀ hκ hκ' hh hM hq₀ hqρ hcq hcρ (fun _ => τ) (fun _ => le_rfl) P hP
  have h4 := h₂ N M κ h q₀ ρ₀ hκ hκ' hh hM hq₀ hqρ hcq hcρ (fun _ => τ) (fun _ => le_rfl) P hP
  refine (measureReal_mono (s₂ := _ ∪ _) fun d hd => ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add h3 h4).trans
      (Real.mul_exp_neg_div_add_mul_exp_neg_div_le hK₁ hK₂ N.cast_nonneg)))
  simpa only [mem_union, mem_ofPred_eq, mem_Ico, not_and_or, not_le, not_lt] using hd

end SpinGlasses

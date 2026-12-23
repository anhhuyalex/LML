/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExponentialRate
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.RandomHalfspaces
import LeanMachineLearning.ForMathlib.Probability.StdGaussianNeighborhood
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.DisorderConcentration
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.ExternalFieldShift
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintPerturbation
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.SoftPartitionLowerBound

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintUpperBound

/-!
# Hard constraints under a Gaussian confinement: the lower bound

Let `σ` be a Gaussian vector of `ℝ^N` with independent coordinates of variance `1 / (2 κ)`, and let
the disorder `g k`, `g₀` consist of independent standard Gaussian variables. For `M ≤ α₀ N` with
`α₀ < 2`, the partition function

`Z = 𝔼_σ [1_{⟪g k, σ⟫ ≥ √N τ_k for all k} exp (h ⟪g₀, σ⟫)]`

is at least `exp (N (F - ε))`, outside an event whose probability is exponentially small in `N`.
Here `F` is the replica-symmetric value of the hard constraints with threshold `τ ≥ 0`, normalized
for the Gaussian probability measure, and all thresholds `τ_k ≤ τ` are allowed. With the upper
bound this proves Theorem 8.3.1 of Talagrand's book.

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

* `SpinGlasses.exists_measureReal_shcherbinaTirozzi_hardPartition_lt_exp_le`: the lower bound.
* `SpinGlasses.exists_measureReal_not_shcherbinaTirozzi_hardPartition_mem_Ico_le`: both bounds
  together, for constant thresholds.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Springer, 2011, Theorem 8.3.1.
* M. Shcherbina, B. Tirozzi, *Rigorous solution of the Gardner problem*, Comm. Math. Phys. 234
  (2003), 383-422.
-/

public section

open MeasureTheory ProbabilityTheory Set Module
open scoped Real RealInnerProductSpace Matrix

namespace SpinGlasses

/-- Notation for Euclidean space. -/
local notation "ℝ^" n:arg => EuclideanSpace ℝ (Fin n)

variable {N M : ℕ}

/-- The law of the disorder. -/
local notation "law[" N ", " M "]" =>
  Measure.prod (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1)
    (Measure.pi fun _ : Fin N => gaussianReal 0 1)

/-- **Disorders far from a set of probability at least one half are rare.** All but
`2 exp (-t² N / 8)` of the disorder is within the distance `t √N` of the set, if `t √N ≥ 4`. -/
private theorem measureReal_not_exists_near_le {A : Set ((Fin M → Fin N → ℝ) × (Fin N → ℝ))}
    (hA : MeasurableSet A) (hAP : 1 / 2 ≤ law[N, M].real A) {t : ℝ} (ht : 0 ≤ t)
    (htN : 16 ≤ t ^ 2 * N) :
    law[N, M].real {d | ¬∃ d' ∈ A, ∑ k, ‖(WithLp.toLp 2 (d.1 k) : ℝ^N) - WithLp.toLp 2 (d'.1 k)‖ ^ 2
      + ‖(WithLp.toLp 2 d.2 : ℝ^N) - WithLp.toLp 2 d'.2‖ ^ 2 ≤ t ^ 2 * N} ≤
      2 * Real.exp (-(t ^ 2 * N / 8)) := by
  have hmp := measurePreserving_stdGaussian_shcherbinaTirozziDisorder N M
  set Ψ := fun ω : EuclideanSpace ℝ ((Fin M × Fin N) ⊕ Fin N) =>
    ((fun k i => ω (Sum.inl (k, i)), fun i => ω (Sum.inr i)) :
      (Fin M → Fin N → ℝ) × (Fin N → ℝ)) with hΨ
  set Φ := fun d : (Fin M → Fin N → ℝ) × (Fin N → ℝ) =>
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
  rw [mul_pow, Real.sq_sqrt N.cast_nonneg, dist_eq_norm, EuclideanSpace.norm_sq_eq,
    Fintype.sum_sum_type, Fintype.sum_prod_type] at h2
  simp only [EuclideanSpace.norm_sq_eq]
  exact h2

/-- **The constraints can be solved with room**, outside an exponentially small event, for the
disorder of the model and a constant threshold. -/
private theorem exists_measureReal_not_solvable_le {α₀ : ℝ} (hα₀ : α₀ < 2) (τ : ℝ) :
    ∃ δ c R c' : ℝ, 0 < δ ∧ 0 < c ∧ 0 < c' ∧ ∀ N M : ℕ, (M : ℝ) ≤ α₀ * N →
      law[N, M].real {d | ¬∀ v : Fin M → ℝ, ∑ k, v k ^ 2 ≤ c ^ 2 * N →
        ∃ r : ℝ^N, ‖r‖ ^ 2 ≤ R ^ 2 * N ∧
          ∀ k, τ + δ + v k ≤ (√N)⁻¹ * ⟪WithLp.toLp 2 (d.1 k), r⟫} ≤
        4 * Real.exp (-c' * N) := by
  set α₁ := max α₀ 0 with hα₁
  obtain ⟨R, hR, m, hm, hsum⟩ := exists_radius_forall_sum_integral_le (α := α₁)
    (C := α₁ * τ ^ 2) (le_max_right _ _) (max_lt hα₀ two_pos) (by positivity)
  obtain ⟨δ, hδ, c, hc, c', hc', hsolve⟩ := exists_forall_measureReal_pi_not_forall_exists_le_exp
    (α := α₁) (one_pos.trans_le hR) hm
  refine ⟨δ, c, R, c', hδ, hc, hc', fun N M hM => ?_⟩
  have hM' : (Fintype.card (Fin M) : ℝ) ≤ α₁ * Fintype.card (Fin N) := by
    simpa only [Fintype.card_fin] using
      hM.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) N.cast_nonneg)
  have h1 := hsolve (Fin M) (Fin N) (fun _ => τ) hM' (hsum (Fin M) _ _ hM' (by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    linarith only [mul_le_mul_of_nonneg_right hM' (sq_nonneg τ)]))
  simp only [Fintype.card_fin] at h1
  have hle (S : Set (Fin M → Fin N → ℝ)) : law[N, M] (Prod.fst ⁻¹' S) ≤
      (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1) S :=
    (Measure.le_map_apply measurable_fst.aemeasurable S).trans_eq
      (by rw [measurePreserving_fst.map_eq])
  refine le_trans ?_ ((ENNReal.toReal_mono (measure_ne_top _ _) (hle _)).trans h1)
  refine measureReal_mono (fun d hd => ?_) (measure_ne_top _ _)
  refine mt (fun hall v hv => ?_) hd
  obtain ⟨r, hr, hk⟩ := hall v hv
  refine ⟨WithLp.toLp 2 r, by simpa [EuclideanSpace.norm_sq_eq] using hr, fun k => ?_⟩
  refine (hk k).trans_eq ?_
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]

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
      ∀ P : Measure ((Fin M → Fin N → ℝ) × (Fin N → ℝ)),
      P = (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin N => gaussianReal 0 1) →
      P.real {d | ∫ σ in {σ : ℝ^N | ∀ k, τ' k ≤ (Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ i},
          Real.exp (h * ∑ i, d.2 i * σ i)
          ∂((stdGaussian (ℝ^N)).map fun x => (Real.sqrt (2 * κ))⁻¹ • x) <
        Real.exp (N * (shcherbinaTirozziHardFunctional (M / N) κ h τ q₀ ρ₀ +
          (1 + Real.log (2 * κ)) / 2 - ε))} ≤
        K * Real.exp (-N / K) := by
  obtain ⟨ρ, hρ, htyp⟩ := exists_measurableSet_exp_le_stdGaussian_real_sum_violation_sq_le
    (κ₁ := κ₁) (h₀ := h₀) hκ₀ hα₀ hτ (half_pos hε)
  obtain ⟨δ, c, R, c', hδ, hc, hc', hsolve⟩ := exists_measureReal_not_solvable_le hα₀ τ
  obtain ⟨t, η, ht, -, hη, hpert⟩ := exists_exp_neg_mul_le_hardConstraint_of_norm_sub_sq_le
    (κ₁ := κ₁) (α₀ := α₀) (h₀ := h₀) (R := R) hκ₀ hδ hc hρ (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := htyp η hη
  set K₁ : ℝ := max 6 (min (t ^ 2 / 8) c')⁻¹ with hK₁
  refine ⟨max K₁ (max (Real.exp 1) (max N₀ (1 + 16 / t ^ 2))), by positivity,
    fun N M κ h q₀ ρ₀ hκ hκ' hh hM hq₀ hqρ hcq hcρ τ' hτ' P hP => ?_⟩
  have hprob : IsProbabilityMeasure P := by rw [hP]; infer_instance
  rcases le_or_gt (N : ℝ) (max N₀ (1 + 16 / t ^ 2)) with hN | hN
  · exact measureReal_le_one.trans (Real.one_le_mul_exp_neg_div
      ((le_max_left _ _).trans (le_max_right _ _))
      (hN.trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hNt : 1 + 16 / t ^ 2 < N := (le_max_right _ _).trans_lt hN
  have h16 : 0 < 16 / t ^ 2 := by positivity
  have hN0 : 0 < N := by
    have : (0 : ℝ) < N := by linarith only [hNt, h16]
    exact_mod_cast this
  have htN : 16 ≤ t ^ 2 * N := by
    have := (div_le_iff₀ (by positivity)).1 (by linarith only [hNt] : 16 / t ^ 2 ≤ N)
    linarith only [this]
  obtain ⟨A, hA, hAP, hAl⟩ := hN₀ N M κ h q₀ ρ₀
    (by exact_mod_cast ((le_max_left _ _).trans_lt hN).le) hκ hκ' hh hM hq₀ hqρ hcq hcρ
  have hfar := measureReal_not_exists_near_le hA hAP ht.le htN
  have hgordon := hsolve N M hM
  rw [hP]
  refine (measureReal_mono (s₂ := _ ∪ _) fun d hd => ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add hfar hgordon).trans ?_))
  · by_contra hgood
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hgood
    obtain ⟨⟨d', hd', hnear⟩, hs⟩ := hgood
    obtain ⟨hy', hvol⟩ := hAl d' hd'
    have key := hpert N M τ κ h (fun k => WithLp.toLp 2 (d.1 k))
      (fun k => WithLp.toLp 2 (d'.1 k)) (WithLp.toLp 2 d.2) (WithLp.toLp 2 d'.2) hN0 hM hκ hκ' hh
      hnear hy' hs
    refine absurd hd.out (not_lt.2 ?_)
    rw [setIntegral_hardConstraint_eq_shift (hκ₀.trans_le hκ)]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hvol (Real.exp_pos _).le).trans (key.trans
      (mul_le_mul_of_nonneg_left (measureReal_mono fun x hx k => (hτ' k).trans (hx k))
        (Real.exp_pos _).le)))
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 (le_of_eq ?_)
    ring
  · have h1 := add_exp_le_mul_exp_neg_div (n := N) N.cast_nonneg (a := t ^ 2 / 8) (by positivity)
      hc' (le_max_left K₁ (max (Real.exp 1) (max N₀ (1 + 16 / t ^ 2))))
    rwa [show t ^ 2 / 8 * N = t ^ 2 * N / 8 by ring] at h1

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
      ∀ P : Measure ((Fin M → Fin N → ℝ) × (Fin N → ℝ)),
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
  have h5 {K : ℝ} (hK : 0 < K) (hle : K ≤ K₁ + K₂) :
      Real.exp (-N / K) ≤ Real.exp (-N / (K₁ + K₂)) := by
    refine Real.exp_le_exp.2 ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left N.cast_nonneg hK hle
  refine (measureReal_mono (s₂ := _ ∪ _) fun d hd => ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add h3 h4).trans ?_))
  · simpa only [mem_union, mem_ofPred_eq, mem_Ico, not_and_or, not_le, not_lt] using hd
  · rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h5 hK₁ (by linarith only [hK₂])) hK₁.le)
      (mul_le_mul_of_nonneg_left (h5 hK₂ (by linarith only [hK₁])) hK₂.le)

end SpinGlasses

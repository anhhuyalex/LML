/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.AveragedOverlaps
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalizedOverlapRate
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.SmoothedSpins
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.SpinOverlap

/-!
# Second moments of the overlaps of the Hopfield model with the rate `K / N`

Let `N` be the number of sites and `M ≤ m⁴ N / (L β)` the number of patterns. The bounds of
`SpinOverlap.lean` give `K / √N` for the second moments of the centred overlaps. Here they are
improved to the correct order `K / N`, for the spin Gibbs measure and for the distance to the mean
under the disorder and the Gibbs measure.

## Main results

* `SpinGlasses.exists_const_hopfieldGibbs_overlap_fluctuation_le`: the mean square fluctuations of
  `m_{k₀}`, of `∑_{k ≠ k₀} m_k²`, of `∑_{k ≠ k₀} m_k(σ¹) m_k(σ²)` and of `R_{1,2}` are at most
  `K / N`.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Theorem 10.7.1. In the book the
  overlaps are compared with the solution of the replica-symmetric equations, in a larger region;
  here they are compared with their means.
-/

public section

open MeasureTheory ProbabilityTheory Metric
open scoped RealInnerProductSpace

namespace SpinGlasses

universe u v w

section Transfer

variable {Ω ι κ : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ζ : ι × κ → Ω → ℤˣ}

/-- `D exp (-x / D) √(b⁴) ≤ D² b² / x`. -/
theorem mul_exp_mul_sqrt_le {D x b Q : ℝ} (hD : 0 < D) (hx : 0 < x) (hQ : Q ≤ b ^ 4) :
    D * Real.exp (-(x / D)) * √Q ≤ D ^ 2 * b ^ 2 / x := by
  have h1 : Real.exp (-(x / D)) ≤ D / x := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    linarith [Real.add_one_le_exp (x / D)]
  have h2 : √Q ≤ b ^ 2 := Real.sqrt_le_iff.2 ⟨sq_nonneg b, hQ.trans_eq (by ring)⟩
  calc D * Real.exp (-(x / D)) * √Q ≤ D * (D / x) * b ^ 2 := by gcongr
    _ = _ := by ring

/-- **Second moments of a function of the magnetization, one replica.** Let `g` have quadratic
growth, and let the Gaussian noise change its mean by a constant. If the mean square distance of `g`
to `c` for the smoothed Gibbs measure is at most `S` up to an exponentially small multiple of the
fourth moment, then the mean square fluctuations of `g (m(σ))` are at most `S + O(1 / N)`. -/
private theorem integral_integral_sq_sub_mean_hopfieldGibbs_le (k₀ : κ)
    (hN : 0 < Fintype.card ι) (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (hM : Fintype.card κ ≤ Fintype.card ι) {β : ℝ} (hβ : 1 ≤ β) (h : ι → ℝ)
    {g : EuclideanSpace ℝ κ → ℝ} (hgm : Measurable g) {c₀ : ℝ}
    (hg : ∀ z, |g z| ≤ c₀ * (1 + ‖z‖ ^ 2)) {C : ℝ}
    (hgi : ∀ x, Integrable (fun y => g (x + y))
      ((stdGaussian (EuclideanSpace ℝ κ)).map fun y => (Real.sqrt (β * Fintype.card ι))⁻¹ • y))
    (hmean : ∀ x, ∫ y, g (x + y) ∂(stdGaussian (EuclideanSpace ℝ κ)).map
      (fun y => (Real.sqrt (β * Fintype.card ι))⁻¹ • y) = g x + C) {S D c : ℝ} (hD : 0 < D)
    (htrans : (∀ ω, MemLp (fun z => (g z - c) ^ 2) 2
        (hopfieldSmoothedGibbs β h patternRows[ζ, ω])) →
      ∫ ω, ∫ z, (g z - c) ^ 2 ∂hopfieldSmoothedGibbs β h patternRows[ζ, ω] ∂P ≤
        S + D * Real.exp (-(Fintype.card ι / D)) *
          √(∫ ω, ∫ z, ((g z - c) ^ 2) ^ 2 ∂hopfieldSmoothedGibbs β h patternRows[ζ, ω] ∂P)) :
    ∫ ω, ∫ σ, (g (hopfieldMagnetization (fun i k => ζ (i, k) ω) σ) -
        ∫ ω, ∫ σ, g (hopfieldMagnetization (fun i k => ζ (i, k) ω) σ)
          ∂hopfieldGibbs[β, h, fun i k => ζ (i, k) ω] ∂P) ^ 2
        ∂hopfieldGibbs[β, h, fun i k => ζ (i, k) ω] ∂P ≤
      S + D ^ 2 * (1536 * (c₀ + |c|)) ^ 2 / Fintype.card ι := by
  have : Nonempty κ := ⟨k₀⟩
  have hβ0 : 0 < β := one_pos.trans_le hβ
  have hint := fun ω => integrable_sub_pow_hopfieldSmoothedGibbs patternRows[ζ, ω] hβ0 hN h hgm hg
  have hω := integrable_comp_pivot_array (F := ℝ) k₀ hpiv fun q => (hlaw q).aemeasurable
  have hsq : ∀ z, ((g z - c) ^ 2) ^ 2 = (g z - c) ^ (4 * 1) := fun z => by ring
  rw [integral_integral_sub_pow_eq_of_forall_integral_eq _ (fun ω g hg =>
    integral_hopfieldMagnetizationGibbs_eq_spin β h (fun i k => ζ (i, k) ω) hN
      hg.stronglyMeasurable) hgm 2]
  refine (integral_integral_magnetizationGibbs_sub_pow_le k₀ hN hpiv hlaw hβ0 h hgm hg hgi hmean
    1).trans ?_
  have hmem : ∀ ω, MemLp g 2 (hopfieldSmoothedGibbs β h patternRows[ζ, ω]) := fun ω =>
    (memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).2 (by simpa using hint ω 0 2)
  refine (integral_integral_sub_mean_sq_le_sub_const_sq (.of_forall hmem)
    (hω fun a => ∫ z, g z ∂hopfieldSmoothedGibbs β h fun i =>
      WithLp.toLp 2 fun l => ((a (i, l) : ℤ) : ℝ)) c
    (hω fun a => ∫ z, (g z - c) ^ 2 ∂hopfieldSmoothedGibbs β h fun i =>
      WithLp.toLp 2 fun l => ((a (i, l) : ℤ) : ℝ))).trans ?_
  refine (htrans fun ω => (memLp_two_iff_integrable_sq
    ((hgm.sub_const c).pow_const 2).aestronglyMeasurable).2 ?_).trans ?_
  · simpa only [hsq] using hint ω c (4 * 1)
  · simp only [hsq]
    exact add_le_add_right (mul_exp_mul_sqrt_le hD (Nat.cast_pos.2 hN)
      (integral_integral_sub_pow_hopfieldSmoothedGibbs_le k₀ hN hpiv hind hlaw hM hβ h hgm hg c
        (j := 1) hN).2) _

/-- **Second moments of a function of the magnetizations of two replicas.** This is
`integral_integral_sq_sub_mean_hopfieldGibbs_le` for two replicas. -/
private theorem integral_integral_sq_sub_mean_hopfieldGibbs_prod_le (k₀ : κ)
    (hN : 0 < Fintype.card ι) (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (hM : Fintype.card κ ≤ Fintype.card ι) {β : ℝ} (hβ : 1 ≤ β) (h : ι → ℝ)
    {g : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ} (hgm : Measurable g) {c₀ : ℝ}
    (hg : ∀ z, |g z| ≤ c₀ * (1 + ‖z‖ ^ 2)) {C : ℝ}
    (hgi : ∀ x, Integrable (fun y => g (x + y))
      (((stdGaussian (EuclideanSpace ℝ κ)).map
        fun y => (Real.sqrt (β * Fintype.card ι))⁻¹ • y).prod
      ((stdGaussian (EuclideanSpace ℝ κ)).map fun y => (Real.sqrt (β * Fintype.card ι))⁻¹ • y)))
    (hmean : ∀ x, ∫ y, g (x + y) ∂((stdGaussian (EuclideanSpace ℝ κ)).map
        fun y => (Real.sqrt (β * Fintype.card ι))⁻¹ • y).prod
      ((stdGaussian (EuclideanSpace ℝ κ)).map fun y => (Real.sqrt (β * Fintype.card ι))⁻¹ • y) =
        g x + C) {S D c : ℝ} (hD : 0 < D)
    (htrans : (∀ ω, MemLp (fun z => (g z - c) ^ 2) 2
        ((hopfieldSmoothedGibbs β h patternRows[ζ, ω]).prod
          (hopfieldSmoothedGibbs β h patternRows[ζ, ω]))) →
      ∫ ω, ∫ z, (g z - c) ^ 2 ∂(hopfieldSmoothedGibbs β h patternRows[ζ, ω]).prod
          (hopfieldSmoothedGibbs β h patternRows[ζ, ω]) ∂P ≤
        S + D * Real.exp (-(Fintype.card ι / D)) *
          √(∫ ω, ∫ z, ((g z - c) ^ 2) ^ 2 ∂(hopfieldSmoothedGibbs β h patternRows[ζ, ω]).prod
            (hopfieldSmoothedGibbs β h patternRows[ζ, ω]) ∂P)) :
    ∫ ω, ∫ s, (g (hopfieldMagnetization (fun i k => ζ (i, k) ω) s.1,
          hopfieldMagnetization (fun i k => ζ (i, k) ω) s.2) -
        ∫ ω, ∫ s, g (hopfieldMagnetization (fun i k => ζ (i, k) ω) s.1,
            hopfieldMagnetization (fun i k => ζ (i, k) ω) s.2)
          ∂(hopfieldGibbs[β, h, fun i k => ζ (i, k) ω].prod
            hopfieldGibbs[β, h, fun i k => ζ (i, k) ω]) ∂P) ^ 2
        ∂(hopfieldGibbs[β, h, fun i k => ζ (i, k) ω].prod
          hopfieldGibbs[β, h, fun i k => ζ (i, k) ω]) ∂P ≤
      S + D ^ 2 * (1536 * (c₀ + |c|)) ^ 2 / Fintype.card ι := by
  have : Nonempty κ := ⟨k₀⟩
  have hβ0 : 0 < β := one_pos.trans_le hβ
  have hint := fun ω =>
    integrable_sub_pow_prod_hopfieldSmoothedGibbs patternRows[ζ, ω] hβ0 hN h hgm hg
  have hω := integrable_comp_pivot_array (F := ℝ) k₀ hpiv fun q => (hlaw q).aemeasurable
  have hsq : ∀ z, ((g z - c) ^ 2) ^ 2 = (g z - c) ^ (4 * 1) := fun z => by ring
  rw [integral_integral_sub_pow_eq_of_forall_integral_eq (fun ω (s : (ι → ℤˣ) × (ι → ℤˣ)) =>
      (hopfieldMagnetization (fun i k => ζ (i, k) ω) s.1,
        hopfieldMagnetization (fun i k => ζ (i, k) ω) s.2)) (fun ω g hg =>
    integral_prod_hopfieldMagnetizationGibbs_eq_spin β h (fun i k => ζ (i, k) ω) hN
      hg.stronglyMeasurable) hgm 2]
  refine (integral_integral_magnetizationGibbs_prod_sub_pow_le k₀ hN hpiv hlaw hβ0 h hgm hg hgi
    hmean 1).trans ?_
  have hmem : ∀ ω, MemLp g 2 ((hopfieldSmoothedGibbs β h patternRows[ζ, ω]).prod
      (hopfieldSmoothedGibbs β h patternRows[ζ, ω])) := fun ω =>
    (memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).2 (by simpa using hint ω 0 2)
  refine (integral_integral_sub_mean_sq_le_sub_const_sq (.of_forall hmem)
    (hω fun a => ∫ z, g z ∂(hopfieldSmoothedGibbs β h fun i =>
      WithLp.toLp 2 fun l => ((a (i, l) : ℤ) : ℝ)).prod (hopfieldSmoothedGibbs β h fun i =>
      WithLp.toLp 2 fun l => ((a (i, l) : ℤ) : ℝ))) c
    (hω fun a => ∫ z, (g z - c) ^ 2 ∂(hopfieldSmoothedGibbs β h fun i =>
      WithLp.toLp 2 fun l => ((a (i, l) : ℤ) : ℝ)).prod (hopfieldSmoothedGibbs β h fun i =>
      WithLp.toLp 2 fun l => ((a (i, l) : ℤ) : ℝ)))).trans ?_
  refine (htrans fun ω => (memLp_two_iff_integrable_sq
    ((hgm.sub_const c).pow_const 2).aestronglyMeasurable).2 ?_).trans ?_
  · simpa only [hsq] using hint ω c (4 * 1)
  · simp only [hsq]
    exact add_le_add_right (mul_exp_mul_sqrt_le hD (Nat.cast_pos.2 hN)
      (integral_integral_sub_pow_prod_hopfieldSmoothedGibbs_le k₀ hN hpiv hind hlaw hM hβ h hgm hg
        c (j := 1) hN).2) _

/-- The integral of a function bounded by `C` for a probability measure is bounded by `C`. -/
private theorem norm_integral_le_of_norm_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} {C : ℝ} (hf : ∀ x, ‖f x‖ ≤ C) : ‖∫ x, f x ∂μ‖ ≤ C :=
  (norm_integral_le_of_norm_le_const (.of_forall hf)).trans_eq (by simp)

/-- The overlap of the mean spins is at most the number of sites. -/
private theorem abs_sum_tanh_mul_tanh_le (y z : ι → ℝ) :
    |∑ i, Real.tanh (y i) * Real.tanh (z i)| ≤ Fintype.card ι := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans
    (by simp))
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_tanh_lt_one _).le).trans
    (Real.abs_tanh_lt_one _).le

/-- **Second moments of the spin overlap.** If the mean square distance of the overlap of the mean
spins to `c` for the smoothed Gibbs measure is at most `S` up to an exponentially small multiple of
the fourth moment, then the mean square fluctuations of `∑ i, σ¹ i σ² i` are at most `S + O(N)`. -/
private theorem integral_integral_sq_sub_mean_spinOverlap_le (k₀ : κ)
    (hN : 0 < Fintype.card ι) (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    {β : ℝ} (hβ : 0 < β) (h : ι → ℝ) {S D c : ℝ} (hD : 0 < D) (hc : |c| ≤ Fintype.card ι)
    (htrans : (∀ ω, MemLp (fun p => (∑ i, Real.tanh (β * ⟪patternRows[ζ, ω] i, p.1⟫ + h i) *
          Real.tanh (β * ⟪patternRows[ζ, ω] i, p.2⟫ + h i) - c) ^ 2) 2
        ((hopfieldSmoothedGibbs β h patternRows[ζ, ω]).prod
          (hopfieldSmoothedGibbs β h patternRows[ζ, ω]))) →
      ∫ ω, ∫ p, (∑ i, Real.tanh (β * ⟪patternRows[ζ, ω] i, p.1⟫ + h i) *
            Real.tanh (β * ⟪patternRows[ζ, ω] i, p.2⟫ + h i) - c) ^ 2
          ∂(hopfieldSmoothedGibbs β h patternRows[ζ, ω]).prod
          (hopfieldSmoothedGibbs β h patternRows[ζ, ω]) ∂P ≤
        S + D * Real.exp (-(Fintype.card ι / D)) *
          √(∫ ω, ∫ p, ((∑ i, Real.tanh (β * ⟪patternRows[ζ, ω] i, p.1⟫ + h i) *
              Real.tanh (β * ⟪patternRows[ζ, ω] i, p.2⟫ + h i) - c) ^ 2) ^ 2
            ∂(hopfieldSmoothedGibbs β h patternRows[ζ, ω]).prod
            (hopfieldSmoothedGibbs β h patternRows[ζ, ω]) ∂P)) :
    ∫ ω, ∫ x, (∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ) -
        ∫ ω, ∫ x, ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ)
          ∂(hopfieldGibbs[β, h, fun i k => ζ (i, k) ω].prod
            hopfieldGibbs[β, h, fun i k => ζ (i, k) ω]) ∂P) ^ 2
        ∂(hopfieldGibbs[β, h, fun i k => ζ (i, k) ω].prod
          hopfieldGibbs[β, h, fun i k => ζ (i, k) ω]) ∂P ≤
      S + (4 * D ^ 2 + 1) * Fintype.card ι := by
  have hNr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  have hprob : ∀ η : ι → κ → ℤˣ, IsProbabilityMeasure hopfieldGibbs[β, h, η] := fun η =>
    isProbabilityMeasure_tilted .of_finite
  have hω := integrable_comp_pivot_array (F := ℝ) k₀ hpiv fun q => (hlaw q).aemeasurable
  have hb : ∀ ω (p : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ),
      |∑ i, Real.tanh (β * ⟪patternRows[ζ, ω] i, p.1⟫ + h i) *
        Real.tanh (β * ⟪patternRows[ζ, ω] i, p.2⟫ + h i) - c| ≤ 2 * Fintype.card ι := fun ω p =>
    (abs_sub _ _).trans ((add_le_add (abs_sum_tanh_mul_tanh_le _ _) hc).trans_eq (by ring))
  refine (integral_integral_sub_mean_sq_le_sub_const_sq (.of_forall fun ω => .of_discrete)
    (hω fun a => ∫ x, ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ)
      ∂(hopfieldGibbs[β, h, fun i k => a (i, k)].prod hopfieldGibbs[β, h, fun i k => a (i, k)]))
    c (hω fun a => ∫ x, (∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ) - c) ^ 2
      ∂(hopfieldGibbs[β, h, fun i k => a (i, k)].prod
        hopfieldGibbs[β, h, fun i k => a (i, k)]))).trans ?_
  have hcont : ∀ ω, Continuous fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ =>
      ∑ i, Real.tanh (β * ⟪patternRows[ζ, ω] i, p.1⟫ + h i) *
        Real.tanh (β * ⟪patternRows[ζ, ω] i, p.2⟫ + h i) - c := fun ω =>
    (continuous_finsetSum _ fun i _ => (Real.continuous_tanh.comp (by fun_prop)).mul
      (Real.continuous_tanh.comp (by fun_prop))).sub continuous_const
  have hrows := integrable_comp_pivot_array (F := ℝ) k₀ hpiv (fun q => (hlaw q).aemeasurable)
    fun a => ∫ p, (∑ i, Real.tanh (β * ⟪(WithLp.toLp 2 fun l => ((a (i, l) : ℤ) : ℝ) :
          EuclideanSpace ℝ κ), p.1⟫ + h i) * Real.tanh (β * ⟪(WithLp.toLp 2 fun l =>
          ((a (i, l) : ℤ) : ℝ) : EuclideanSpace ℝ κ), p.2⟫ + h i) - c) ^ 2
        ∂(hopfieldSmoothedGibbs β h fun i => WithLp.toLp 2 fun l => ((a (i, l) : ℤ) : ℝ)).prod
          (hopfieldSmoothedGibbs β h fun i => WithLp.toLp 2 fun l => ((a (i, l) : ℤ) : ℝ))
  have h4 : ∫ ω, ∫ p, ((∑ i, Real.tanh (β * ⟪patternRows[ζ, ω] i, p.1⟫ + h i) *
        Real.tanh (β * ⟪patternRows[ζ, ω] i, p.2⟫ + h i) - c) ^ 2) ^ 2
      ∂(hopfieldSmoothedGibbs β h patternRows[ζ, ω]).prod
        (hopfieldSmoothedGibbs β h patternRows[ζ, ω]) ∂P ≤ (2 * Fintype.card ι : ℝ) ^ 4 := by
    refine (Real.le_norm_self _).trans (norm_integral_le_of_norm_le fun ω =>
      norm_integral_le_of_norm_le fun p => ?_)
    rw [← pow_mul, norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb ω p) _
  refine (integral_mono (hω fun a => ∫ x, (∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ) - c) ^ 2
      ∂(hopfieldGibbs[β, h, fun i k => a (i, k)].prod hopfieldGibbs[β, h, fun i k => a (i, k)]))
    (hrows.add (integrable_const (Fintype.card ι : ℝ))) fun ω =>
      integral_sq_overlap_sub_le_integral_smoothedGibbs (fun i k => ζ (i, k) ω) hβ hN h
        (fun i k => rfl) c).trans ?_
  rw [integral_add' hrows (integrable_const _), integral_const, probReal_univ, one_smul]
  have h5 := htrans fun ω => MemLp.of_bound ((hcont ω).pow 2).aestronglyMeasurable
    ((2 * Fintype.card ι : ℝ) ^ 2) (.of_forall fun p => ?_)
  · have h6 := mul_exp_mul_sqrt_le hD hNr h4
    have h7 : D ^ 2 * (2 * Fintype.card ι : ℝ) ^ 2 / Fintype.card ι =
        4 * D ^ 2 * Fintype.card ι := by
      field_simp
      ring
    linarith
  · rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb ω p) _

/-- **The mean magnetization along a pattern other than `k₀` vanishes**, by the symmetry
`ζ (·, j) ↦ -ζ (·, j)`. -/
theorem hopfieldMeanMagnetization_eq_zero (k₀ : κ) (hN : 0 < Fintype.card ι)
    (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (β : ℝ) (h : ι → ℝ) {j : κ} (hj : j ≠ k₀) : hopfieldMeanMagnetization[P, β, h, ζ; j] = 0 := by
  rw [← integral_integral_coord_magnetizationGibbs_eq_zero k₀ hpiv hind hlaw β h hj]
  exact integral_congr_ae (.of_forall fun ω => (integral_hopfieldMagnetizationGibbs_eq_spin β _
    (fun i k => ζ (i, k) ω) hN (g := fun z => z j)
    (Continuous.stronglyMeasurable (by fun_prop))).symm)

end Transfer

section Constants

/-- The integral of a function that is bounded on the ball, for two replicas of the localized Gibbs
measure. -/
theorem norm_integral_localizedGibbs_prod_le {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {B : Set E}
    (hB : IsCompact B) (hB0 : volume B ≠ 0) (β a h : ℝ) (s : Finset ι) (x : ι → E)
    {f : E × E → ℝ} {C : ℝ} (hf : ∀ y ∈ B, ∀ z ∈ B, ‖f (y, z)‖ ≤ C) :
    ‖∫ p, f p ∂(localizedGibbs B β a h s x).prod (localizedGibbs B β a h s x)‖ ≤ C := by
  have hprob := isProbabilityMeasure_localizedGibbs (β := β) (a := a) (h := h) (s := s) (x := x)
    hB hB0
  have hmem := ae_mem_localizedGibbs (β := β) (a := a) (h := h) (s := s) (x := x) hB
  refine (norm_integral_le_of_norm_le_const (C := C) ?_).trans_eq (by simp)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hmem,
    Measure.quasiMeasurePreserving_snd.ae hmem] with p h1 h2 using hf _ h1 _ h2

/-- The two loads that appear in the proof follow from the load of the theorem. -/
theorem hopfield_loads_le_of_le {L₀ L₀' L₁ β m N M : ℝ} (hL₀ : 1 ≤ L₀) (hL₁ : 1 ≤ L₁) (hβ : 1 < β)
    (hm : 0 < m) (hm1 : m < 1) (hN : 0 < N) (hM : M ≤ m ^ 4 / (max L₀ L₀' * L₁ ^ 2 * β) * N) :
    M ≤ m ^ 4 / (L₁ * β) * N ∧ M ≤ N * m ^ 4 / (L₀ * L₁ ^ 2 * β) ∧
      (0 < L₀' → M ≤ N * m ^ 4 / (L₀' * L₁ ^ 2 * β)) ∧ M ≤ N := by
  have hβ0 : 0 < β := one_pos.trans hβ
  have hmax : 1 ≤ max L₀ L₀' := hL₀.trans (le_max_left _ _)
  have hsq : L₁ ≤ max L₀ L₀' * L₁ ^ 2 :=
    (le_self_pow₀ hL₁ two_ne_zero).trans (le_mul_of_one_le_left (by positivity) hmax)
  have h1 : M ≤ m ^ 4 / (L₁ * β) * N := hM.trans (by gcongr)
  refine ⟨h1, hM.trans ?_, fun h0 => hM.trans ?_, h1.trans ?_⟩
  · rw [mul_comm N, mul_div_right_comm]
    gcongr
    exact le_max_left _ _
  · rw [mul_comm N, mul_div_right_comm]
    gcongr
    exact le_max_right _ _
  · refine mul_le_of_le_one_left hN.le (div_le_one_of_le₀ ?_ (by positivity))
    exact (pow_le_one₀ hm.le hm1.le).trans (one_le_mul_of_one_le_of_one_le hL₁ hβ.le)

/-- **Transfer from the localized to the smoothed Gibbs measure, one replica.** This is Talagrand
(4.146), with the localized average written for independent uniform rows. -/
theorem exists_const_smoothedGibbs_le_localizedGibbs :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ {L : ℝ}, 1 ≤ L → ∀ {β h m : ℝ}, 1 ≤ β → 0 < h → 0 < m →
      Real.tanh (β * m + h) = m → ∃ D : ℝ, 1 ≤ D ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ Fintype.card ι * m ^ 4 / (L₀ * L ^ 2 * β) →
      ∀ f : (ι → EuclideanSpace ℝ κ) → EuclideanSpace ℝ κ → ℝ,
      (∀ x z, 0 ≤ f x z) →
      (∀ ω, MemLp (f patternRows[ζ, ω]) 2 (hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω]))
          →
      ∫ ω, ∫ z, f patternRows[ζ, ω] z ∂(hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω]) ∂P ≤
        ∫ e, ∫ z, f (fun i => pivotRow k₀ (e i)) z
          ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀; e] ∂signMatrixLaw[ι, κ] +
        D * Real.exp (-(Fintype.card ι / D)) * √(∫ ω, ∫ z, f patternRows[ζ, ω] z ^ 2
          ∂(hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω]) ∂P) := by
  obtain ⟨L₀, hL₀, H⟩ := exists_const_integral_smoothedGibbs_le_integral_restricted_add.{u, v, w}
  refine ⟨L₀, hL₀, fun {L} hL {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨D, hD, H⟩ := H hL hβ hh hm hroot
  refine ⟨D, hD, fun {Ω ι κ _ P _ _ _ _} k₀ {ζ} hpiv hind hlaw hN hM f hf0 hf => ?_⟩
  have h1 := H k₀ hpiv hind hlaw hN hM f hf0 hf
  have h2 := integral_comp_pivot_rows_eq k₀ hpiv hind hlaw fun x => ∫ z, f x z
    ∂localizedGibbs hopfieldBall[L, β, m; k₀] β (β * Fintype.card ι) h Finset.univ x
  simp only [localizedGibbs_def] at h2 ⊢
  rwa [← h2]

/-- **Transfer from the localized to the smoothed Gibbs measure, two replicas.** This is Talagrand
(4.146) for `Ḡ ⊗ Ḡ`, with the localized average written for independent uniform rows. -/
theorem exists_const_smoothedGibbs_prod_le_localizedGibbs_prod :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ {L : ℝ}, 1 ≤ L → ∀ {β h m : ℝ}, 1 ≤ β → 0 < h → 0 < m →
      Real.tanh (β * m + h) = m → ∃ D : ℝ, 1 ≤ D ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ Fintype.card ι * m ^ 4 / (L₀ * L ^ 2 * β) →
      ∀ f : (ι → EuclideanSpace ℝ κ) → EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ,
      (∀ x z, 0 ≤ f x z) →
      (∀ ω, MemLp (f patternRows[ζ, ω]) 2 ((hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ,
          ω]).prod
            (hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω]))) →
      ∫ ω, ∫ z, f patternRows[ζ, ω] z ∂((hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ,
          ω]).prod
            (hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω])) ∂P ≤
        ∫ e, ∫ z, f (fun i => pivotRow k₀ (e i)) z
          ∂(hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀; e].prod
            hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀; e]) ∂signMatrixLaw[ι, κ]
                +
        D * Real.exp (-(Fintype.card ι / D)) * √(∫ ω, ∫ z, f patternRows[ζ, ω] z ^ 2
          ∂((hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω]).prod
            (hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω])) ∂P) := by
  obtain ⟨L₀, hL₀, H⟩ :=
      exists_const_integral_smoothedGibbs_prod_le_integral_restricted_prod_add.{u, v, w}
  refine ⟨L₀, hL₀, fun {L} hL {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨D, hD, H⟩ := H hL hβ hh hm hroot
  refine ⟨D, hD, fun {Ω ι κ _ P _ _ _ _} k₀ {ζ} hpiv hind hlaw hN hM f hf0 hf => ?_⟩
  have h1 := H k₀ hpiv hind hlaw hN hM f hf0 hf
  have h2 := integral_comp_pivot_rows_eq k₀ hpiv hind hlaw fun x => ∫ z, f x z
    ∂(localizedGibbs hopfieldBall[L, β, m; k₀] β (β * Fintype.card ι) h Finset.univ x).prod
      (localizedGibbs hopfieldBall[L, β, m; k₀] β (β * Fintype.card ι) h Finset.univ x)
  simp only [localizedGibbs_def] at h2 ⊢
  rwa [← h2]

/-- **From the localized to the smoothed Gibbs measure.** The mean square distance to a constant `c`
of a Lipschitz function, of the overlap of a Lipschitz map and of the overlap of the mean spins is
at most `K / N` (respectively `K N`), up to an exponentially small multiple of the fourth moment.
-/
private theorem exists_const_smoothedGibbs_sq_sub_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∃ K : ℝ, 0 < K ∧ ∃ D : ℝ, 0 < D ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      Fintype.card κ ≤ Fintype.card ι ∧
      (∀ (F : EuclideanSpace ℝ κ → ℝ) (A b : ℝ), Continuous F → 0 ≤ A →
        (∀ y z, ‖y‖ ≤ 2 → ‖z‖ ≤ 2 → |F y - F z| ≤ A * ‖y - z‖) → (∀ z, ‖z‖ ≤ 2 → |F z| ≤ b) →
        ∃ c : ℝ, |c| ≤ b ∧
        ((∀ ω, MemLp (fun z => (F z - c) ^ 2) 2
          (hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω])) →
        ∫ ω, ∫ z, (F z - c) ^ 2 ∂hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω] ∂P ≤
          K * (A ^ 2 + b ^ 2) / Fintype.card ι + D * Real.exp (-(Fintype.card ι / D)) *
            √(∫ ω, ∫ z, ((F z - c) ^ 2) ^ 2
              ∂hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω] ∂P))) ∧
      (∀ (T : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) (A b : ℝ), Continuous T → 0 ≤ A →
        (∀ y z, ‖y‖ ≤ 2 → ‖z‖ ≤ 2 → ‖T y - T z‖ ≤ A * ‖y - z‖) →
        (∀ z, ‖z‖ ≤ 2 → ‖T z‖ ≤ b) → ∃ c : ℝ, |c| ≤ b ^ 2 ∧
        ((∀ ω, MemLp (fun p => (⟪T p.1, T p.2⟫ - c) ^ 2) 2
          ((hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω]).prod
            (hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω]))) →
        ∫ ω, ∫ p, (⟪T p.1, T p.2⟫ - c) ^ 2
            ∂(hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω]).prod
              (hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω]) ∂P ≤
          K * (A ^ 2 + b ^ 2) ^ 2 / Fintype.card ι + D * Real.exp (-(Fintype.card ι / D)) *
            √(∫ ω, ∫ p, ((⟪T p.1, T p.2⟫ - c) ^ 2) ^ 2
              ∂(hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω]).prod
                (hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω]) ∂P))) ∧
      ∃ c : ℝ, |c| ≤ Fintype.card ι ∧
        ((∀ ω, MemLp (fun p => (∑ i, Real.tanh (β * ⟪patternRows[ζ, ω] i, p.1⟫ + h) *
            Real.tanh (β * ⟪patternRows[ζ, ω] i, p.2⟫ + h) - c) ^ 2) 2
          ((hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω]).prod
            (hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω]))) →
        ∫ ω, ∫ p, (∑ i, Real.tanh (β * ⟪patternRows[ζ, ω] i, p.1⟫ + h) *
              Real.tanh (β * ⟪patternRows[ζ, ω] i, p.2⟫ + h) - c) ^ 2
            ∂(hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω]).prod
              (hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω]) ∂P ≤
          K * Fintype.card ι + D * Real.exp (-(Fintype.card ι / D)) *
            √(∫ ω, ∫ p, ((∑ i, Real.tanh (β * ⟪patternRows[ζ, ω] i, p.1⟫ + h) *
                Real.tanh (β * ⟪patternRows[ζ, ω] i, p.2⟫ + h) - c) ^ 2) ^ 2
              ∂(hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω]).prod
                (hopfieldSmoothedGibbs β (fun _ => h) patternRows[ζ, ω]) ∂P)) := by
  obtain ⟨L₀, hL₀, ht1⟩ := exists_const_smoothedGibbs_le_localizedGibbs.{u, v, w}
  obtain ⟨L₀', hL₀', ht2⟩ := exists_const_smoothedGibbs_prod_le_localizedGibbs_prod.{u, v, w}
  obtain ⟨L₁, hL₁, hH⟩ := exists_const_localizedGibbs_overlap_fluctuation_le.{u, v, v}
  refine ⟨max L₀ L₀' * L₁ ^ 2, one_le_mul_of_one_le_of_one_le (hL₀.trans (le_max_left _ _))
    (one_le_pow₀ hL₁), fun {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨D₁, hD₁, ht1⟩ := ht1 hL₁ hβ.le hh hm hroot
  obtain ⟨D₂, hD₂, ht2⟩ := ht2 hL₁ hβ.le hh hm hroot
  obtain ⟨K, hK, hH⟩ := hH L₁ le_rfl β hβ h m hh.le hm hroot
  refine ⟨K, hK, max D₁ D₂, lt_max_of_lt_left (one_pos.trans_le hD₁), ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hpiv hind hlaw hN hM
  classical
  have hm1 : m < 1 := hroot ▸ Real.tanh_lt_one _
  have hNr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  obtain ⟨hl1, hl2, hl3, hl4⟩ := hopfield_loads_le_of_le hL₀ hL₁ hβ hm hm1 hNr hM
  have hl3 := hl3 (one_pos.trans_le hL₀')
  obtain ⟨hF, hT, hR⟩ := hH ι κ k₀ hN hl1
  have hB : IsCompact hopfieldBall[L₁, β, m; k₀] := isCompact_closedBall _ _
  have hβ0 : 0 < β := one_pos.trans hβ
  have hB0 : volume hopfieldBall[L₁, β, m; k₀] ≠ 0 :=
    (Metric.measure_closedBall_pos _ _ (by positivity)).ne'
  have hB2 : ∀ z ∈ hopfieldBall[L₁, β, m; k₀], ‖z‖ ≤ 2 := fun z hz =>
    norm_le_two_of_mem_hopfieldBall hL₁ hβ.le hm.le hm1.le hz
  have hexp : ∀ D, 1 ≤ D → D ≤ max D₁ D₂ → ∀ Q : ℝ, D * Real.exp (-(Fintype.card ι / D)) * √Q ≤
      max D₁ D₂ * Real.exp (-(Fintype.card ι / max D₁ D₂)) * √Q := fun D h1 h2 Q => by gcongr
  have ht1 := ht1 k₀ hpiv hind hlaw hN hl2
  have ht2 := ht2 k₀ hpiv hind hlaw hN hl3
  refine ⟨by exact_mod_cast hl4, fun F A b hFc hA hlip hb => ?_, fun T A b hTc hA hlip hb => ?_, ?_⟩
  · have h1 := hF F A b hFc hA (fun y hy z hz => hlip y z (hB2 y hy) (hB2 z hz))
      fun z hz => hb z (hB2 z hz)
    obtain ⟨c, hc⟩ : ∃ c, c = ∫ e, ∫ z, F z ∂hopfieldLocalizedGibbs[ι, β, h,
      hopfieldBall[L₁, β, m; k₀], k₀; e] ∂signMatrixLaw[ι, κ] := ⟨_, rfl⟩
    refine ⟨c, ?_, fun hmem => (ht1 (fun _ z => (F z - c) ^ 2) (fun _ _ => sq_nonneg _) hmem).trans
      (add_le_add (hc ▸ h1) (hexp _ hD₁ (le_max_left _ _) _))⟩
    rw [hc]
    exact norm_integral_le_of_norm_le fun e =>
      norm_integral_localizedGibbs_le hB hB0 (fun z hz => hb z (hB2 z hz)) _ _
  · have h1 := hT _ T A b hTc hA (fun y hy z hz => hlip y z (hB2 y hy) (hB2 z hz))
      fun z hz => hb z (hB2 z hz)
    obtain ⟨c, hc⟩ : ∃ c, c = ∫ e, ∫ p, ⟪T p.1, T p.2⟫ ∂hopfieldLocalizedGibbs[ι, β, h,
      hopfieldBall[L₁, β, m; k₀], k₀; e].prod hopfieldLocalizedGibbs[ι, β, h,
      hopfieldBall[L₁, β, m; k₀], k₀; e] ∂signMatrixLaw[ι, κ] := ⟨_, rfl⟩
    refine ⟨c, ?_, fun hmem => (ht2 (fun _ p => (⟪T p.1, T p.2⟫ - c) ^ 2) (fun _ _ => sq_nonneg _)
      hmem).trans (add_le_add (hc ▸ h1) (hexp _ hD₂ (le_max_right _ _) _))⟩
    rw [hc]
    refine norm_integral_le_of_norm_le fun e =>
      norm_integral_localizedGibbs_prod_le hB hB0 _ _ _ _ _ fun y hy z hz => ?_
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul (hb y (hB2 y hy)) (hb z (hB2 z hz))
      (norm_nonneg _) ((norm_nonneg _).trans (hb y (hB2 y hy)))).trans_eq (sq b).symm)
  · obtain ⟨c, hc⟩ : ∃ c, c = ∫ e, ∫ p, ∑ j, Real.tanh (β * ⟪pivotRow k₀ (e j), p.1⟫ + h) *
        Real.tanh (β * ⟪pivotRow k₀ (e j), p.2⟫ + h) ∂hopfieldLocalizedGibbs[ι, β, h,
      hopfieldBall[L₁, β, m; k₀], k₀; e].prod hopfieldLocalizedGibbs[ι, β, h,
      hopfieldBall[L₁, β, m; k₀], k₀; e] ∂signMatrixLaw[ι, κ] := ⟨_, rfl⟩
    refine ⟨c, ?_, fun hmem => (ht2 (fun x p => (∑ i, Real.tanh (β * ⟪x i, p.1⟫ + h) *
      Real.tanh (β * ⟪x i, p.2⟫ + h) - c) ^ 2) (fun _ _ => sq_nonneg _)
      hmem).trans (add_le_add (hc ▸ hR) (hexp _ hD₂ (le_max_right _ _) _))⟩
    rw [hc]
    exact norm_integral_le_of_norm_le fun e =>
      norm_integral_localizedGibbs_prod_le hB hB0 _ _ _ _ _ fun y _ z _ =>
        (Real.norm_eq_abs _).trans_le (abs_sum_tanh_mul_tanh_le _ _)

end Constants

/-- **Fluctuations of order `K / N` of the overlaps.** There is `L ≥ 1` such that for `β > 1`,
`h > 0` and the positive root `m = tanh (β m + h)` there is `K` with the following property. Let the
pattern `k₀` be identically one and the other entries of the patterns independent uniform signs, and
let `N ≥ 1` and `M ≤ m⁴ N / (L β)`. Then each of the following quantities has mean square distance
at most `K / N` to its mean under the disorder and the Gibbs measure:
* the magnetization `m_{k₀}`;
* the sum `∑_{k ≠ k₀} m_k²`;
* the overlap `∑_{k ≠ k₀} m_k(σ¹) m_k(σ²)` of the other magnetizations of two replicas;
* the overlap `R_{1,2} = N⁻¹ ∑ i, σ¹ i σ² i`. -/
theorem exists_const_hopfieldGibbs_overlap_fluctuation_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∫ ω, ∫ σ, (hopfieldMagnetization (fun i k => ζ (i, k) ω) σ k₀ -
            hopfieldMeanMagnetization[P, β, fun _ => h, ζ; k₀]) ^ 2
          ∂hopfieldGibbs[β, fun _ => h, fun i k => ζ (i, k) ω] ∂P ≤ K / Fintype.card ι ∧
      ∫ ω, ∫ σ, (∑ k ∈ Finset.univ.filter (· ≠ k₀),
              hopfieldMagnetization (fun i k => ζ (i, k) ω) σ k ^ 2 -
            hopfieldMeanNoiseSq[P, β, fun _ => h, ζ; k₀]) ^ 2
          ∂hopfieldGibbs[β, fun _ => h, fun i k => ζ (i, k) ω] ∂P ≤ K / Fintype.card ι ∧
      ∫ ω, ∫ x, (∑ k ∈ Finset.univ.filter (· ≠ k₀),
              hopfieldMagnetization (fun i k => ζ (i, k) ω) x.1 k *
                hopfieldMagnetization (fun i k => ζ (i, k) ω) x.2 k -
            hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀]) ^ 2
          ∂(hopfieldGibbs[β, fun _ => h, fun i k => ζ (i, k) ω].prod
            hopfieldGibbs[β, fun _ => h, fun i k => ζ (i, k) ω]) ∂P ≤ K / Fintype.card ι ∧
      ∫ ω, ∫ x, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ) -
            hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)]) ^ 2
          ∂(hopfieldGibbs[β, fun _ => h, fun i k => ζ (i, k) ω].prod
            hopfieldGibbs[β, fun _ => h, fun i k => ζ (i, k) ω]) ∂P ≤ K / Fintype.card ι := by
  obtain ⟨L, hL, H⟩ := exists_const_smoothedGibbs_sq_sub_le.{u, v, w}
  refine ⟨L, hL, fun {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨K, hK, D, hD, H⟩ := H hβ hh hm hroot
  refine ⟨400 * K + D ^ 2 * (1536 * 5) ^ 2 + (4 * D ^ 2 + 1), by positivity, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hpiv hind hlaw hN hM
  obtain ⟨hMN, hF, hT, hR⟩ := H k₀ hpiv hind hlaw hN hM
  have hβ0 : 0 < β := one_pos.trans hβ
  have hNr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  have hnum : ∀ u c : ℝ, u ≤ 400 * K → |c| ≤ 4 → u / Fintype.card ι +
      D ^ 2 * (1536 * (1 + |c|)) ^ 2 / Fintype.card ι ≤
      (400 * K + D ^ 2 * (1536 * 5) ^ 2 + (4 * D ^ 2 + 1)) / Fintype.card ι := fun u c h1 h2 => by
    rw [← add_div]
    have : D ^ 2 * (1536 * (1 + |c|)) ^ 2 ≤ D ^ 2 * (1536 * 5) ^ 2 := by
      gcongr
      linarith
    exact div_le_div_of_nonneg_right (by linarith [sq_nonneg D]) hNr.le
  have : Nonempty κ := ⟨k₀⟩
  have hγ : ∀ j : κ, _ := fun j => integrable_and_integral_coord_map_smul_stdGaussian (κ := κ)
    (c := (√(β * Fintype.card ι))⁻¹) j
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨c, hc, h1⟩ := hF (fun z => z k₀) 1 2 (by fun_prop) zero_le_one
      (fun y z _ _ => by simpa using PiLp.norm_apply_le (y - z) k₀)
      fun z hz => (PiLp.norm_apply_le z k₀).trans hz
    exact (integral_integral_sq_sub_mean_hopfieldGibbs_le k₀ hN hpiv hind hlaw hMN hβ.le _
      (g := fun z => z k₀) (Continuous.measurable (by fun_prop)) (c₀ := 1)
      (fun z => (PiLp.norm_apply_le z k₀).trans
        (by nlinarith [sq_nonneg (‖z‖ - 1), norm_nonneg z]))
      (fun x => (integrable_and_integral_coord_add_of_centered hγ k₀ x).1)
      (fun x => (integrable_and_integral_coord_add_of_centered hγ k₀ x).2) hD h1).trans
      (hnum _ _ (by linarith) (hc.trans (by norm_num)))
  · obtain ⟨c, hc, h1⟩ := hF (fun z => ∑ k ∈ Finset.univ.filter (· ≠ k₀), z k ^ 2) (2 * 2) (2 ^ 2)
      (by fun_prop) (by norm_num) (fun y z hy hz => abs_sum_filter_ne_sq_sub_le_of_norm_le k₀ hy hz)
      fun z hz => by
        rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)]
        exact (sum_filter_ne_sq_le_norm_sq k₀ z).trans (pow_le_pow_left₀ (norm_nonneg _) hz 2)
    exact (integral_integral_sq_sub_mean_hopfieldGibbs_le k₀ hN hpiv hind hlaw hMN hβ.le _
      (g := fun z => ∑ k ∈ Finset.univ.filter (· ≠ k₀), z k ^ 2)
      (Continuous.measurable (by fun_prop)) (c₀ := 1)
      (fun z => by
        rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)]
        linarith [sum_filter_ne_sq_le_norm_sq k₀ z])
      (fun x => (integrable_and_integral_offPivotSq_add_of_centered hγ k₀ x).1)
      (fun x => (integrable_and_integral_offPivotSq_add_of_centered hγ k₀ x).2) hD h1).trans
      (hnum _ _ (by linarith) (hc.trans (by norm_num)))
  · obtain ⟨c, hc, h1⟩ := hT (offPivotProj k₀) 1 2 (offPivotProj k₀).continuous_of_finiteDimensional
      zero_le_one (fun y z _ _ => by
        rw [← map_sub, one_mul]
        exact norm_offPivotProj_le k₀ _) fun z hz => (norm_offPivotProj_le k₀ z).trans hz
    simp only [inner_offPivotProj_eq] at h1
    exact (integral_integral_sq_sub_mean_hopfieldGibbs_prod_le k₀ hN hpiv hind hlaw hMN hβ.le _
      (g := fun p => ∑ k ∈ Finset.univ.filter (· ≠ k₀), p.1 k * p.2 k)
      (Continuous.measurable (by fun_prop)) (c₀ := 1)
      (fun p => (abs_sum_filter_ne_mul_le k₀ p.1 p.2).trans (by
        nlinarith [norm_fst_le p, norm_snd_le p, norm_nonneg p.1, norm_nonneg p.2, norm_nonneg p]))
      (fun x => (integrable_and_integral_overlap_add_prod_of_centered hγ k₀ x).1)
      (fun x => (integrable_and_integral_overlap_add_prod_of_centered hγ k₀ x).2) hD h1).trans
      (hnum _ _ (by linarith) (hc.trans (by norm_num)))
  · obtain ⟨c, hc, h1⟩ := hR
    have h2 := integral_integral_sq_sub_mean_spinOverlap_le k₀ hN hpiv hlaw hβ0 _ hD hc h1
    simp only [integral_const_mul, ← mul_sub, mul_pow]
    calc _ ≤ ((Fintype.card ι : ℝ)⁻¹) ^ 2 * (K * Fintype.card ι +
          (4 * D ^ 2 + 1) * Fintype.card ι) := by gcongr
      _ = (K + (4 * D ^ 2 + 1)) / Fintype.card ι := by field_simp
      _ ≤ _ := by
        gcongr
        nlinarith [sq_nonneg D]

end SpinGlasses

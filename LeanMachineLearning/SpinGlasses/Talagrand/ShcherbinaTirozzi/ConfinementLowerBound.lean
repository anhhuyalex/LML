/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.InnerPowMoments
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintExistence
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintLowerBound
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintUpperBound
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardFunctionalLowerBound

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.ConfinementMonotonicity

/-!
# The confinement which gives a prescribed self-overlap, for loads less than two

In the Shcherbina--Tirozzi model with one potential `u k ≤ 0` per constraint, let the load be
`M / N ≤ a < 2` and let every `u k` be bounded below on `[0, ∞)` or on `(-∞, 0]`. This holds for
monotone potentials. Then the mean self-overlap `𝔼⟨R₁₁⟩` takes every value `ρ` in a compact subset
of `(0, ∞)` at some confinement `κ ∈ [κ₀, κ₁]`, where `κ₀ > 0` and `κ₁` do not depend on `N`.

The lower bound `κ₀` uses the load. The half-spaces on which the potentials are bounded below have
a common cone, and outside an exponentially unlikely event the Gaussian measure of this cone is at
least `exp (-C N)`. This measure does not change under dilations, so the mean free energy `F(κ)`
is at least `log (1 / κ) / 2 - C'` for small `κ`. A lower bound for `F(κ) - F(1)` is a lower bound
for the self-overlap at `κ`. On the unlikely event a bound with the norm of the disorder is used,
and the Cauchy--Schwarz inequality.

## Main results

* `SpinGlasses.exists_measureReal_stdGaussian_cone_lt_exp_le`: the Gaussian measure of the random
  cone.
* `SpinGlasses.exists_le_shcherbinaTirozzi_freeEnergy_of_load_lt_two`: the free energy at small
  confinement.
* `SpinGlasses.exists_confinement_selfOverlap_eq`: the confinement with a prescribed self-overlap.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Springer, 2011, Section 8.3.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Real SpinGlasses.ConstraintOverlaps

namespace SpinGlasses

/-- The logarithm of the partition function at the disorder `d`. -/
local notation "logZ[" κ ", " h ", " u ", " d "]" =>
  Real.log (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h u (Prod.fst d) (Prod.snd d) σ))

/-- The mean free energy. -/
local notation "free[" N ", " M ", " κ ", " h ", " u "]" =>
  (N : ℝ)⁻¹ * ∫ d : Dis[N, M], logZ[κ, h, u, d] ∂law[N, M]

variable {N M : ℕ} {κ h D : ℝ} {u : Fin M → ℝ → ℝ}

/-- **The Gaussian measure of the intersection of `M` random half-spaces is at least
`exp (-C N)`,** outside an event of probability at most `K exp (-N / K)`, if `M ≤ a N` with
`a < 2`. The constants depend only on `a`. -/
theorem exists_measureReal_stdGaussian_cone_lt_exp_le {a : ℝ} (ha : a < 2) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 < K ∧ ∀ N M : ℕ, (M : ℝ) ≤ a * N →
      law[N, M].real {d | (stdGaussian (ℝ^N)).real {σ : ℝ^N | ∀ k, 0 ≤ ∑ i, d.1 k i * σ i} <
        Real.exp (-(C * N))} ≤ K * Real.exp (-N / K) := by
  have ha' : max a 0 < 2 := max_lt ha two_pos
  obtain ⟨C, hC, hRS⟩ := exists_neg_le_shcherbinaTirozziHardFunctional (1 / 2) (1 / 2) (max a 0) 0 0
    one_half_pos ha' le_rfl
  obtain ⟨K, hK, H⟩ := exists_measureReal_shcherbinaTirozzi_hardPartition_lt_exp_le (κ₀ := 1 / 2)
    (κ₁ := 1 / 2) (h₀ := 0) one_half_pos ha' le_rfl one_pos
  refine ⟨C + 1, K, by positivity, hK, fun N M hM => ?_⟩
  replace hM : (M : ℝ) ≤ max a 0 * N :=
    hM.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) N.cast_nonneg)
  have hα : (M : ℝ) / N ≤ max a 0 := div_le_of_le_mul₀ N.cast_nonneg (le_max_right _ _) hM
  obtain ⟨q, ρ, hq, hqρ, hcq, hcρ⟩ := exists_shcherbinaTirozziHardFunctional_critical (h := 0)
    (by positivity : (0 : ℝ) ≤ M / N) (hα.trans_lt ha') one_half_pos (le_refl 0)
  have h1 := hRS (M / N) (1 / 2) 0 q ρ (by positivity) hα le_rfl le_rfl abs_zero.le hq hqρ hcq hcρ
  refine (measureReal_mono fun d hd => ?_).trans (H N M (1 / 2) 0 q ρ le_rfl le_rfl abs_zero.le hM
    hq hqρ hcq hcρ (fun _ => 0) (fun _ => le_rfl) _ rfl)
  have e : {σ : ℝ^N | ∀ k, 0 ≤ (Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ i} =
      {σ : ℝ^N | ∀ k, 0 ≤ ∑ i, d.1 k i * σ i} := by
    ext σ
    refine forall_congr' fun k => ?_
    rcases N.eq_zero_or_pos with rfl | hN
    · simp
    · exact mul_nonneg_iff_of_pos_left (by positivity)
  simp only [mem_ofPred_eq, zero_mul, Real.exp_zero, setIntegral_const, smul_eq_mul, mul_one, e,
    mul_one_div_cancel (two_ne_zero' ℝ), Real.sqrt_one, inv_one, one_smul, Measure.map_id'] at hd ⊢
  refine hd.trans_le (Real.exp_le_exp.2 ?_)
  rw [mul_one_div_cancel (two_ne_zero' ℝ)] at h1
  nlinarith only [h1, (N.cast_nonneg : (0 : ℝ) ≤ N)]

/-- The Gaussian measure of the cone does not change under a dilation. -/
private theorem map_smul_stdGaussian_real_cone {c : ℝ} (hc : 0 < c) (g : Fin M → Fin N → ℝ) :
    ((stdGaussian (ℝ^N)).map fun x => c • x).real
      {σ : ℝ^N | ∀ k, 0 ≤ (Real.sqrt N)⁻¹ * ∑ i, g k i * σ i} =
        (stdGaussian (ℝ^N)).real {σ : ℝ^N | ∀ k, 0 ≤ ∑ i, g k i * σ i} := by
  rw [map_measureReal_apply (by fun_prop)]
  · congr 1
    ext σ
    refine forall_congr' fun k => ?_
    have e : ∑ i, g k i * (c • σ) i = c * ∑ i, g k i * σ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [PiLp.smul_apply, smul_eq_mul]; ring
    rw [e]
    rcases N.eq_zero_or_pos with rfl | hN
    · simp
    · rw [mul_nonneg_iff_of_pos_left (by positivity), mul_nonneg_iff_of_pos_left hc]
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_le measurable_const (by fun_prop)

/-- The partition function without external field is bounded below by the measure of the cone, if
the potentials are at least `-D` on `[0, ∞)`. -/
private theorem le_log_partition_of_cone (hκ : 0 < κ) (hu : ∀ k, Measurable (u k))
    (hu0 : ∀ k x, u k x ≤ 0) (hu1 : ∀ k x, 0 ≤ x → -D ≤ u k x) {d : Dis[N, M]} {L : ℝ}
    (hL : Real.exp (-L) ≤ (stdGaussian (ℝ^N)).real {σ : ℝ^N | ∀ k, 0 ≤ ∑ i, d.1 k i * σ i}) :
    N / 2 * Real.log (π / κ) - D * M - L ≤ logZ[κ, 0, u, d] := by
  set v : Fin M → ℝ → ℝ := fun k x => min (u k x + D) 0 with hv
  have hvm (k) : Measurable (v k) := ((hu k).add_const D).min measurable_const
  have hv0 (k x) : v k x ≤ 0 := min_le_right _ _
  have h1 := setIntegral_exp_gaussian_le_shcherbinaTirozzi_partition (h := 0) (τ := fun _ => 0) hκ
    hvm hv0 (fun k x hx => min_eq_right (by linarith only [hu1 k x hx])) d.1 d.2
  simp only [zero_mul, Real.exp_zero, setIntegral_const, smul_eq_mul, mul_one] at h1
  rw [map_smul_stdGaussian_real_cone (by positivity)] at h1
  have hi := integrable_exp_neg_shcherbinaTirozziHamiltonian (h := 0) hκ hvm hv0 d.1 d.2
  have hZ := integral_exp_pos hi
  have h2 := (Real.le_log_iff_exp_le (by positivity)).2 (hL.trans h1)
  rw [Real.log_mul (by positivity) hZ.ne', Real.log_rpow (by positivity)] at h2
  have h3 : logZ[κ, 0, v, d] ≤ logZ[κ, 0, u, d] + D * M := by
    refine log_integral_exp_le_log_integral_exp_add hi
      (integrable_exp_neg_shcherbinaTirozziHamiltonian hκ hu hu0 d.1 d.2)
      (ae_of_all _ fun σ => ?_)
    have h4 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
      min_le_left (u k ((Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ i) + D) 0
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h4
    simp only [shcherbinaTirozziHamiltonian, hv]
    linarith only [h4]
  rw [← inv_div κ π, Real.log_inv]
  linarith only [h2, h3]

/-- The mean of the squared norm of the constraint matrix. -/
private theorem integrable_and_integral_sum_sq (N M : ℕ) :
    Integrable (fun d : Dis[N, M] => ∑ k, ∑ i, d.1 k i ^ 2) law[N, M] ∧
      ∫ d : Dis[N, M], ∑ k, ∑ i, d.1 k i ^ 2 ∂law[N, M] = M * N := by
  have hmp (k : Fin M) (i : Fin N) : MeasurePreserving (fun d : Dis[N, M] => d.1 k i) law[N, M]
      (gaussianReal 0 1) :=
    ((measurePreserving_eval (fun _ : Fin N => gaussianReal 0 1) i).comp
      (measurePreserving_eval (fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1)
        k)).comp measurePreserving_fst
  have hi (k : Fin M) (i : Fin N) : Integrable (fun d : Dis[N, M] => d.1 k i ^ 2) law[N, M] :=
    (hmp k i).integrable_comp_of_integrable (g := fun x : ℝ => x ^ 2)
      (memLp_id_gaussianReal 2).integrable_sq
  have h1 (k : Fin M) (i : Fin N) : ∫ d : Dis[N, M], d.1 k i ^ 2 ∂law[N, M] = 1 := by
    have h := integral_map (f := fun x : ℝ => x ^ 2) (hmp k i).aemeasurable (by fun_prop)
    rw [(hmp k i).map_eq] at h
    exact h.symm.trans integral_sq_gaussianReal_zero_one
  refine ⟨integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun i _ => hi k i, ?_⟩
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun i _ => hi k i]
  simp only [integral_finsetSum _ fun i _ => hi _ i, h1, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- **A lower bound for the free energy from a lower bound outside an event `B`.** On `B` the
growth of the potentials gives a bound with the norm of the disorder. By the Cauchy--Schwarz
inequality, the event costs at most `D (M / N) √(P(B) / κ)`. -/
private theorem le_freeEnergy_of_forall_notMem (hκ : 0 < κ) (hN : 0 < N) (hD : 0 ≤ D)
    (hu : ∀ k, Measurable (u k)) (hu0 : ∀ k x, u k x ≤ 0) (huD : ∀ k x, -D * (1 + |x|) ≤ u k x)
    {B : Set Dis[N, M]} (hB : MeasurableSet B) {L : ℝ} (hL : 0 ≤ L)
    (H : ∀ d ∉ B, N / 2 * Real.log (π / κ) - D * M - L * N ≤ logZ[κ, h, u, d]) :
    Real.log (π / κ) / 2 - D * (M / N) - L - D * (M / N) * √(law[N, M].real B / κ) ≤
      free[N, M, κ, h, u] := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  obtain ⟨hSi, hSe⟩ := integrable_and_integral_sum_sq N M
  set S : Dis[N, M] → ℝ := fun d => ∑ k, ∑ i, d.1 k i ^ 2 with hS
  have hS0 (d) : 0 ≤ S d := by positivity
  have hm : Measurable fun d => √(M / (κ * N) * S d) := by fun_prop
  have hX : MemLp (B.indicator fun _ => (1 : ℝ)) 2 law[N, M] :=
    (memLp_const 1).indicator hB.nullMeasurableSet
  have hY : MemLp (fun d => √(M / (κ * N) * S d)) 2 law[N, M] := by
    refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ((hSi.const_mul _).congr
      (ae_of_all _ fun d => (Real.sq_sqrt (by have := hS0 d; positivity)).symm))
  have hCS := (le_abs_self _).trans (abs_integral_mul_le_of_integral_sq_le hX hY
    (Real.sqrt_nonneg (law[N, M].real B)) (Real.sqrt_nonneg (M ^ 2 / κ)) ?_ ?_)
  · have hpt (d) : N / 2 * Real.log (π / κ) - D * M - L * N -
        D * (B.indicator (fun _ => (1 : ℝ)) d * √(M / (κ * N) * S d)) ≤ logZ[κ, h, u, d] := by
      by_cases hd : d ∈ B
      · have hZ := integral_exp_pos
          (integrable_exp_neg_shcherbinaTirozziHamiltonian (h := h) hκ hu hu0 d.1 d.2)
        have h2 := Real.log_le_log (inv_pos.2 hZ)
          (inv_integral_exp_neg_shcherbinaTirozziHamiltonian_le hκ hu hu0 huD d.1 d.2)
        rw [Real.log_inv, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
          Real.log_rpow (by positivity), ← inv_div π κ, Real.log_inv] at h2
        rw [indicator_of_mem hd, one_mul]
        linarith only [h2, mul_nonneg hL hN0.le]
      · rw [indicator_of_notMem hd, zero_mul, mul_zero, sub_zero]
        exact H d hd
    have hint := (hX.integrable_mul hY).const_mul D
    have h3 := integral_mono ((integrable_const _).sub hint)
      (integrable_log_integral_exp_neg_shcherbinaTirozziHamiltonian (N := N) (h := h) hκ hu hu0 huD)
      hpt
    simp only [Pi.sub_apply, Pi.mul_apply] at h3 hint
    rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ, one_smul,
      integral_const_mul] at h3
    have e : √(law[N, M].real B) * √(M ^ 2 / κ) = M * √(law[N, M].real B / κ) := by
      rw [← Real.sqrt_mul measureReal_nonneg, ← mul_div_assoc, mul_comm (law[N, M].real B),
        mul_div_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq M.cast_nonneg]
    rw [e] at hCS
    rw [le_inv_mul_iff₀ hN0]
    refine le_trans (le_of_eq ?_) ((sub_le_sub_left (mul_le_mul_of_nonneg_left hCS hD) _).trans h3)
    field_simp
  · rw [Real.sq_sqrt measureReal_nonneg]
    have e (d) : B.indicator (fun _ => (1 : ℝ)) d ^ 2 = B.indicator 1 d := by
      by_cases hd : d ∈ B <;> simp [hd]
    simp only [e]
    exact (integral_indicator_one hB).le
  · rw [Real.sq_sqrt (by positivity)]
    simp only [fun d => Real.sq_sqrt (show 0 ≤ M / (κ * N) * S d by have := hS0 d; positivity)]
    rw [integral_const_mul, hSe]
    exact le_of_eq (by field_simp)

/-- The free energy does not change if some of the potentials are reflected. -/
private theorem integral_log_partition_comp_sign (hκ : 0 < κ) (hu : ∀ k, Measurable (u k))
    (hu0 : ∀ k x, u k x ≤ 0) (huD : ∀ k x, -D * (1 + |x|) ≤ u k x) {s : Fin M → ℝ}
    (hs : ∀ k, s k = 1 ∨ s k = -1) :
    ∫ d : Dis[N, M], logZ[κ, h, fun k x => u k (s k * x), d] ∂law[N, M] =
      ∫ d : Dis[N, M], logZ[κ, h, u, d] ∂law[N, M] := by
  have hs1 (k : Fin M) : MeasurePreserving (fun x => s k * x) (gaussianReal 0 1)
      (gaussianReal 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    rcases hs k with h | h <;> simp [h]
  have hmp : MeasurePreserving (fun d : Dis[N, M] => (fun k i => s k * d.1 k i, d.2)) law[N, M]
      law[N, M] :=
    (measurePreserving_pi _ _ fun k => measurePreserving_pi _ _ fun _ => hs1 k).prod
      (MeasurePreserving.id _)
  have h1 := integral_map hmp.aemeasurable (by
    rw [hmp.map_eq]
    exact (integrable_log_integral_exp_neg_shcherbinaTirozziHamiltonian (N := N) (h := h) hκ hu hu0
      huD).aestronglyMeasurable)
  rw [hmp.map_eq] at h1
  rw [h1]
  refine integral_congr_ae (ae_of_all _ fun d => ?_)
  simp only [shcherbinaTirozziHamiltonian, mul_assoc, ← Finset.mul_sum]
  simp only [mul_left_comm (s _)]

/-- **The free energy at small confinement, for loads less than two.** Let `M ≤ a N` with `a < 2`,
and let every potential be at least `-D` on `[0, ∞)` or on `(-∞, 0]`. Then
`F(κ) ≥ log (π / κ) / 2 - (C + D a) - D a √(K exp (-N / K) / κ)`, where `C` and `K` depend only on
`a`. -/
theorem exists_le_shcherbinaTirozzi_freeEnergy_of_load_lt_two {a : ℝ} (ha : a < 2) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 < K ∧ ∀ (N M : ℕ) (κ h D : ℝ) (u : Fin M → ℝ → ℝ), 0 < N →
      (M : ℝ) ≤ a * N → 0 < κ → 0 ≤ D → (∀ k, Measurable (u k)) → (∀ k x, u k x ≤ 0) →
      (∀ k x, -D * (1 + |x|) ≤ u k x) →
      (∀ k, (∀ x, 0 ≤ x → -D ≤ u k x) ∨ ∀ x, x ≤ 0 → -D ≤ u k x) →
      Real.log (π / κ) / 2 - (C + D * a) - D * a * √(K * Real.exp (-N / K) / κ) ≤
        free[N, M, κ, h, u] := by
  obtain ⟨C, K, hC, hK, H⟩ := exists_measureReal_stdGaussian_cone_lt_exp_le ha
  refine ⟨C, K, hC, hK, fun N M κ h D u hN hM hκ hD hu hu0 huD hu1 => ?_⟩
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hs (k : Fin M) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ x, 0 ≤ x → -D ≤ u k (s * x) := by
    rcases hu1 k with h | h
    · exact ⟨1, .inl rfl, fun x hx => by simpa using h x hx⟩
    · exact ⟨-1, .inr rfl, fun x hx => h _ (by linarith only [hx])⟩
  choose s hs hs1 using hs
  have habs (k : Fin M) (x : ℝ) : |s k * x| = |x| := by rcases hs k with h | h <;> simp [h]
  set B : Set Dis[N, M] := {d | (stdGaussian (ℝ^N)).real
    {σ : ℝ^N | ∀ k, 0 ≤ ∑ i, d.1 k i * σ i} < Real.exp (-(C * N))} with hB
  have h1 := le_freeEnergy_of_forall_notMem (h := 0) (u := fun k x => u k (s k * x)) hκ hN hD
    (fun k => (hu k).comp (measurable_const_mul _)) (fun k x => hu0 k _)
    (fun k x => by simpa only [habs] using huD k (s k * x))
    (measurableSet_toMeasurable law[N, M] B) hC fun d hd =>
    le_log_partition_of_cone hκ (fun k => (hu k).comp (measurable_const_mul _))
      (fun k x => hu0 k _) hs1 (not_lt.1 fun h => hd (subset_toMeasurable _ _ h))
  rw [integral_log_partition_comp_sign hκ hu hu0 huD hs, measureReal_def, measure_toMeasurable,
    ← measureReal_def] at h1
  have hα : (M : ℝ) / N ≤ a := (div_le_iff₀ hN0).2 hM
  have ha0 : 0 ≤ a := le_trans (by positivity) hα
  have h2 : D * (M / N) ≤ D * a := mul_le_mul_of_nonneg_left hα hD
  have h3 := mul_le_mul h2 (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (H N M hM) hκ.le))
    (Real.sqrt_nonneg _) (by positivity)
  have h4 := mul_le_mul_of_nonneg_left
    (integral_log_shcherbinaTirozziPartition_zero_field_le (N := N) (h := h) hκ hu hu0 huD)
    (inv_nonneg.2 hN0.le)
  linarith only [h1, h2, h3, h4]

/-- An exponentially small quantity is eventually at most a given positive number. -/
private theorem exists_forall_mul_exp_neg_div_le {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → K * Real.exp (-N / K) ≤ ε := by
  have h : Filter.Tendsto (fun N : ℕ => K * Real.exp (-((N : ℝ) / K))) Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_div_const hK)).const_mul K
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (h.eventually_le_const hε)
  exact ⟨N₀, fun N hN => by simpa only [neg_div] using hN₀ N hN⟩

/-- **The self-overlap is large at a small confinement**, uniformly in `N`, for loads less than
two. -/
theorem exists_forall_lt_selfOverlap {a : ℝ} (ha : a < 2) {D : ℝ} (hD : 0 ≤ D) (h₀ ρ₁ : ℝ) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ κ₀ ≤ 1 ∧ ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ (N M : ℕ) (h : ℝ) (u : Fin M → ℝ → ℝ),
      N₀ ≤ N → (M : ℝ) ≤ a * N → |h| ≤ h₀ → (∀ k, Measurable (u k)) → (∀ k x, u k x ≤ 0) →
      (∀ k x, -D * (1 + |x|) ≤ u k x) →
      (∀ k, (∀ x, 0 ≤ x → -D ≤ u k x) ∨ ∀ x, x ≤ 0 → -D ≤ u k x) →
      ∀ κ, 0 < κ → κ ≤ κ₀ → ρ₁ < selfOverlap[N, M, κ, h, u] := by
  obtain ⟨C, K, hC, hK, H⟩ := exists_le_shcherbinaTirozzi_freeEnergy_of_load_lt_two ha
  set A : ℝ := C + 2 * (D * |a|) + h₀ ^ 2 / 4 + |ρ₁| + 1 with hA
  have hA0 : 0 < A := by positivity
  set κ₀ := Real.exp (-(2 * A)) with hκ₀
  have hκ₀0 : 0 < κ₀ := Real.exp_pos _
  obtain ⟨N₀, hN₀⟩ := exists_forall_mul_exp_neg_div_le hK hκ₀0
  have hκ₀1 : κ₀ ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [hA0])
  refine ⟨κ₀, hκ₀0, hκ₀1, max N₀ 1, by positivity,
    fun N M h u hN hM hh hu hu0 huD hu1 κ hκ hκ' => ?_⟩
  have hN1 : 0 < N := (le_max_right _ _).trans hN
  have hM' := le_ten_mul_of_le_mul ha hM
  refine lt_of_lt_of_le ?_ (antitoneOn_selfOverlap (h := h) hN1 hM' hu hu0 huD hκ hκ₀0 hκ')
  have h1 := H N M κ₀ h D u hN1 hM hκ₀0 hD hu hu0 huD hu1
  have h2 := shcherbinaTirozzi_freeEnergy_le (h := h) one_pos hN1 hu hu0 huD
  have h3 := sub_mul_selfOverlap_le_freeEnergy_sub (h := h) hκ₀0 one_pos hN1 hM' hu hu0 huD
  have h4 : 0 ≤ selfOverlap[N, M, κ₀, h, u] :=
    integral_nonneg fun _ => integral_nonneg fun _ => by positivity
  have h5 : √(K * Real.exp (-N / K) / κ₀) ≤ 1 :=
    Real.sqrt_le_one.2 ((div_le_one hκ₀0).2 (hN₀ N ((le_max_left _ _).trans hN)))
  have h6 : h ^ 2 ≤ h₀ ^ 2 := sq_le_sq' (abs_le.1 hh).1 (abs_le.1 hh).2
  have ha0 : D * a ≤ D * |a| := mul_le_mul_of_nonneg_left (le_abs_self a) hD
  have h7 : D * a * √(K * Real.exp (-N / K) / κ₀) ≤ D * |a| :=
    (mul_le_mul_of_nonneg_right ha0 (Real.sqrt_nonneg _)).trans
      (mul_le_of_le_one_right (by positivity) h5)
  rw [Real.log_div Real.pi_ne_zero hκ₀0.ne', hκ₀, Real.log_exp, ← hκ₀] at h1
  rw [div_one, mul_one] at h2
  linarith only [h1, h2, h3, h6, h7, ha0, hA, le_abs_self ρ₁, mul_nonneg hκ₀0.le h4]

/-- **The self-overlap is small at a large confinement**, uniformly in `N`. No condition on the
half-lines is needed, and the load may be up to ten. -/
theorem exists_forall_selfOverlap_lt {a : ℝ} (ha : a ≤ 10) {D : ℝ} (hD : 0 ≤ D) (h₀ : ℝ) {ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀) :
    ∃ κ₁ : ℝ, 1 ≤ κ₁ ∧ ∀ (N M : ℕ) (h : ℝ) (u : Fin M → ℝ → ℝ), 0 < N → (M : ℝ) ≤ a * N →
      |h| ≤ h₀ → (∀ k, Measurable (u k)) → (∀ k x, u k x ≤ 0) →
      (∀ k x, -D * (1 + |x|) ≤ u k x) →
      ∀ κ, κ₁ ≤ κ → selfOverlap[N, M, κ, h, u] < ρ₀ := by
  set A : ℝ := Real.log 2 / 2 + h₀ ^ 2 / 2 + 2 * (D * 10) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨1 + 2 * A / ρ₀, by linarith only [div_nonneg (mul_nonneg zero_le_two hA0) hρ₀.le],
    fun N M h u hN hM hh hu hu0 huD κ hκ => ?_⟩
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hκ1 : 1 ≤ κ := le_trans (le_add_of_nonneg_right (by positivity)) hκ
  have hκ0 : 0 < κ := one_pos.trans_le hκ1
  have hM10 : (M : ℝ) ≤ 10 * N := hM.trans (mul_le_mul_of_nonneg_right ha hN0.le)
  have hM' : M ≤ 10 * N := by exact_mod_cast hM10
  have h1 := le_freeEnergy_of_forall_notMem (h := h) hκ0 hN hD hu hu0 huD
    MeasurableSet.univ (le_refl 0) fun d hd => (hd (mem_univ d)).elim
  have h2 := shcherbinaTirozzi_freeEnergy_le (h := h) (half_pos hκ0) hN hu hu0 huD
  have h3 := sub_mul_selfOverlap_le_freeEnergy_sub (h := h) hκ0 (half_pos hκ0) hN hM' hu hu0 huD
  have h4 : D * (M / N) ≤ D * 10 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hN0).2 hM10) hD
  have h5 : D * (M / N) * √(law[N, M].real univ / κ) ≤ D * 10 := by
    refine (mul_le_of_le_one_right (by positivity) (Real.sqrt_le_one.2 ?_)).trans h4
    rw [probReal_univ]
    exact (div_le_one hκ0).2 hκ1
  have h6 : h ^ 2 / (4 * (κ / 2)) ≤ h₀ ^ 2 / 2 := by
    refine div_le_div₀ (sq_nonneg _) (sq_le_sq' (abs_le.1 hh).1 (abs_le.1 hh).2) two_pos ?_
    linarith only [hκ1]
  have h7 : Real.log (π / (κ / 2)) = Real.log 2 + Real.log (π / κ) := by
    rw [← Real.log_mul two_ne_zero (by positivity)]
    congr 1
    field_simp
  have h8 : 2 * A < κ * ρ₀ := by
    have h9 : 2 * A / ρ₀ < κ := lt_of_lt_of_le (by linarith only) hκ
    exact (div_lt_iff₀ hρ₀).1 h9
  refine lt_of_mul_lt_mul_left ?_ hκ0.le
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8, hA]

/-- **The confinement which gives a prescribed self-overlap.** Let the load be at most `a < 2`, and
let the potentials satisfy `-D (1 + |x|) ≤ u k x ≤ 0`, with `u k ≥ -D` on `[0, ∞)` or on
`(-∞, 0]`; for monotone potentials the last condition follows from the first. Then there are
`0 < κ₀ ≤ κ₁` such that for all large `N` every `ρ ∈ [ρ₀, ρ₁]` is the mean self-overlap at some
`κ ∈ [κ₀, κ₁]`. This `κ` minimizes `F(κ') + κ' ρ` over `κ' > 0`, where `F` is the mean free energy.
The bounds `κ₀, κ₁` and the threshold for `N` do not depend on `N`, `M`, `h` or the potentials. -/
theorem exists_confinement_selfOverlap_eq {a : ℝ} (ha : a < 2) {D : ℝ} (hD : 0 ≤ D) (h₀ ρ₁ : ℝ)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ κ₀ κ₁ : ℝ, 0 < κ₀ ∧ κ₀ ≤ κ₁ ∧ ∃ N₀ : ℕ, ∀ (N M : ℕ) (h : ℝ) (u : Fin M → ℝ → ℝ),
      N₀ ≤ N → (M : ℝ) ≤ a * N → |h| ≤ h₀ → (∀ k, Measurable (u k)) → (∀ k x, u k x ≤ 0) →
      (∀ k x, -D * (1 + |x|) ≤ u k x) →
      (∀ k, (∀ x, 0 ≤ x → -D ≤ u k x) ∨ ∀ x, x ≤ 0 → -D ≤ u k x) →
      ∀ ρ ∈ Icc ρ₀ ρ₁, ∃ κ ∈ Icc κ₀ κ₁, selfOverlap[N, M, κ, h, u] = ρ ∧
        ∀ κ', 0 < κ' → free[N, M, κ, h, u] + κ * ρ ≤ free[N, M, κ', h, u] + κ' * ρ := by
  obtain ⟨κ₀, hκ₀, hκ₀1, N₀, hN₀, H₀⟩ := exists_forall_lt_selfOverlap ha hD h₀ ρ₁
  obtain ⟨κ₁, hκ₁, H₁⟩ := exists_forall_selfOverlap_lt (ha.le.trans (by norm_num)) hD h₀ hρ₀
  refine ⟨κ₀, κ₁, hκ₀, hκ₀1.trans hκ₁, N₀, fun N M h u hN hM hh hu hu0 huD hu1 ρ hρ => ?_⟩
  have hN1 : 0 < N := hN₀.trans_le hN
  have hM' := le_ten_mul_of_le_mul ha hM
  obtain ⟨κ, hκ, hκρ⟩ := intermediate_value_Icc' (hκ₀1.trans hκ₁)
    ((continuousOn_selfOverlap (h := h) hN1 hM' hu hu0 huD).mono fun κ hκ => hκ₀.trans_le hκ.1)
    ⟨(H₁ N M h u hN1 hM hh hu hu0 huD κ₁ le_rfl).le.trans hρ.1,
      hρ.2.trans (H₀ N M h u hN hM hh hu hu0 huD hu1 κ₀ hκ₀ le_rfl).le⟩
  refine ⟨κ, hκ, hκρ, fun κ' hκ' => ?_⟩
  have h1 := sub_mul_selfOverlap_le_freeEnergy_sub (h := h) (hκ₀.trans_le hκ.1) hκ' hN1 hM' hu hu0
    huD
  dsimp only at hκρ
  rw [hκρ] at h1
  linarith only [h1]

/-- A monotone or antitone potential satisfies the condition on a half-line. -/
theorem forall_neg_le_or_of_monotone_or_antitone {D : ℝ} {u : ℝ → ℝ} (h0 : -D ≤ u 0)
    (hu : Monotone u ∨ Antitone u) :
    (∀ x, 0 ≤ x → -D ≤ u x) ∨ ∀ x, x ≤ 0 → -D ≤ u x :=
  hu.imp (fun h _ hx => h0.trans (h hx)) fun h _ hx => h0.trans (h hx)

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivBounds
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExpSqBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.GramKernel
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEstimates

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSAccuracy

/-!
# Sharp overlap stability along the Shcherbina--Tirozzi cavity path

At the physical replica-symmetric parameters, both cavity overlap means are within
`K / (N + 1)` of their values at time one (Talagrand, Lemma 3.2.11, Eq. (3.112)).
The fourth moment of an overlap gives a second-moment bound for its product with two
last spins. The cavity derivative estimate then gives the sharp rate by the mean value
theorem. The first rate covers small systems, and the zero-row path is constant.

## Main declarations

* `SpinGlasses.exists_integral_shcherbinaTirozziAuxCavity_overlap_sub_one_pow_four_le`: the fourth
  moment of an overlap about its mean at time one is of order `1/(N+1)²`.
* `SpinGlasses.exists_integral_shcherbinaTirozziAuxCavity_sq_prod_last_overlap_le`: the second
  moment of a product of last spins times a centered overlap is of order `1/(N+1)`.
* `SpinGlasses.exists_hasDerivAt_shcherbinaTirozziCavity_prod_last_mul_overlap_sub_abs_le`: the
  derivative of the average of such a product along the cavity path is of order `1/(N+1)`.
* `SpinGlasses.exists_abs_shcherbinaTirozziCavity_overlaps_sub_le_div_of_rsParameters`:
  Lemma 3.2.11, Eq. (3.112).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace SpinGlasses.DisorderNotation

namespace SpinGlasses

/-- The fourth moment of the overlap about its mean at cavity time one is of order
the squared inverse system size, uniformly along the auxiliary cavity path. -/
theorem exists_integral_shcherbinaTirozziAuxCavity_overlap_sub_one_pow_four_le
    {J : Type*} [Fintype J] (κ₀ h₀ D Q R R_diff C : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t v q ρ rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ)
      (i j : J) (c : ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → t ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 →
      0 ≤ q → q ≤ ρ → ρ ≤ Q → rBar ≤ r → (r : ℝ) ≤ R → (r : ℝ) - rBar ≤ R_diff →
      M + 1 ≤ 10 * (N + 1) → 8 ≤ N + 1 → ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) →
      (∀ x, |deriv (deriv u) x| ≤ D) → -D ≤ u 0 →
      (∫ d, ∫ σ : J → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪σ i, σ j⟫
        ∂(Measure.pi fun _ : J => cavGibbs[N, M + 1, κ, h, r, rBar, 1, u, d])
        ∂cavLaw[N, M + 1, r]) = c →
      |c| ≤ C →
      (∀ w : AuxDis[N, M], MemLp
        (fun σ : J → ℝ^(N + 1) × ℝ => ((N : ℝ) + 1)⁻¹ * ⟪(σ i).1, (σ j).1⟫ - c) 4
        (Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)) ∧
      Integrable (fun w => ∫ σ, (((N : ℝ) + 1)⁻¹ * ⟪(σ i).1, (σ j).1⟫ - c) ^ 4
        ∂(Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w))
        auxLaw[N, M, r] ∧
      ∫ w, ∫ σ, (((N : ℝ) + 1)⁻¹ * ⟪(σ i).1, (σ j).1⟫ - c) ^ 4
        ∂(Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
        ∂auxLaw[N, M, r] ≤ K / ((N : ℝ) + 1) ^ 2 := by
  obtain ⟨B, hB, hmom⟩ :=
    exists_integral_shcherbinaTirozziCavity_overlap_sub_one_pow_le κ₀ h₀ D R R_diff hκ₀
  obtain ⟨L, hL, htransport⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_overlap_pow_four_le (R_rep := J)
      κ₀ h₀ D Q R R_diff C hκ₀
  let U := L * ((B * 2) ^ 2 + 1)
  refine ⟨U, by dsimp only [U]; positivity, ?_⟩
  intro N M κ h t v q ρ rBar r u i j c hκ hh ht hv hq0 hqρ hρQ hrr hrR hdiff hM hN
    hu hu0 hu1 hu2 hD hD₂ huD hmean hc
  let G (w : AuxDis[N, M]) := shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w
  let F (σ : J → ℝ^(N + 1) × ℝ) := ((N : ℝ) + 1)⁻¹ * ⟪(σ i).1, (σ j).1⟫ - c
  let n : ℝ := (N : ℝ) + 1
  have hn : 1 ≤ n := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have hinv : n⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn
  have hκpos := hκ₀.trans_le hκ
  have hstate := shcherbinaTirozziAuxCavity_state_properties
    (R_rep := J) (N := N) (M := M) (h := h) (r := r) (v := v) (q := q) (ρ := ρ)
    hκpos hrr ht.1 ht.2 hu1.continuous.measurable hu0
    (show (κ⁻¹ + 1)⁻¹ < κ from inv_lt_of_inv_lt₀ hκpos (by linarith))
  have (w : AuxDis[N, M]) : IsProbabilityMeasure (G w) := hstate.1 w
  have hFLp (w : AuxDis[N, M]) : MemLp F 4 (Measure.pi fun _ : J => G w) := by
    have hp : AEStronglyMeasurable (fun p : ℝ^(N + 1) × ℝ => p.1) (G w) :=
      measurable_fst.aestronglyMeasurable
    have h := memLp_bilin_sub_pi_of_integrable_exp_sq_norm (G w) (n⁻¹ • innerSL ℝ)
      hp (show 0 < κ⁻¹ + 1 by positivity) (hstate.2.1 w) hp hp
      (fun _ => le_rfl) (fun _ => le_rfl) c i j 4
    change MemLp (fun σ : J → ℝ^(N + 1) × ℝ => n⁻¹ * ⟪(σ i).1, (σ j).1⟫ - c) 4
      (Measure.pi fun _ : J => G w)
    simpa only [Nat.cast_ofNat, smul_apply, smul_eq_mul, innerSL_apply_apply ℝ]
      using h
  have hm := (hmom i j N (M + 1) 2 κ h t rBar r u hκ hh ht hrr hrR hdiff hM hN
    hu hu0 huD hu1 hu2 hD hD₂).2
  dsimp only at hm
  rw [hmean] at hm
  obtain ⟨hFi, hFb⟩ := htransport N M κ h t v q ρ rBar r u i j c hκ hh ht.1 ht.2 hv
    hq0 hqρ hρQ hrr hrR hdiff (Nat.le_succ M |>.trans hM) hu hu0 hu1 hu2 hD hD₂ huD hc
  have hFour :
      ∫ w, ∫ σ, F σ ^ 4 ∂(Measure.pi fun _ : J => G w) ∂auxLaw[N, M, r] ≤ U / n ^ 2 := by
    refine hFb.trans ?_
    calc
      _ ≤ L * ((B * 2 / n) ^ 2 + n⁻¹ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (add_le_add hm ?_) hL.le
        exact pow_le_pow_of_le_one (by positivity) hinv (by decide)
      _ = _ := by
        dsimp only [U]
        rw [div_pow, inv_pow]
        simp only [div_eq_mul_inv]
        ring
  exact ⟨hFLp, hFi, hFour⟩

/-- The truncated overlap about the full overlap mean at cavity time one has the same
fourth-moment rate as the full overlap along the auxiliary cavity path. -/
theorem exists_integral_shcherbinaTirozziAuxCavity_truncated_overlap_sub_one_pow_four_le
    {J : Type*} [Fintype J] (κ₀ h₀ D Q R R_diff C : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t v q ρ rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ)
      (i j : J) (c : ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → t ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 →
      0 ≤ q → q ≤ ρ → ρ ≤ Q → rBar ≤ r → (r : ℝ) ≤ R → (r : ℝ) - rBar ≤ R_diff →
      M + 1 ≤ 10 * (N + 1) → 8 ≤ N + 1 → ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) →
      (∀ x, |deriv (deriv u) x| ≤ D) → -D ≤ u 0 →
      (∫ d, ∫ σ : J → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪σ i, σ j⟫
        ∂(Measure.pi fun _ : J => cavGibbs[N, M + 1, κ, h, r, rBar, 1, u, d])
        ∂cavLaw[N, M + 1, r]) = c →
      |c| ≤ C →
      (∀ w : AuxDis[N, M], MemLp
        (fun σ : J → ℝ^(N + 1) × ℝ => cavOverlap[N, t, (σ i).1, (σ j).1] - c) 4
        (Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)) ∧
      Integrable (fun w => ∫ σ, (cavOverlap[N, t, (σ i).1, (σ j).1] - c) ^ 4
        ∂(Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w))
        auxLaw[N, M, r] ∧
      ∫ w, ∫ σ, (cavOverlap[N, t, (σ i).1, (σ j).1] - c) ^ 4
        ∂(Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
        ∂auxLaw[N, M, r] ≤ K / ((N : ℝ) + 1) ^ 2 := by
  obtain ⟨U, hU, hmoment⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_overlap_sub_one_pow_four_le (J := J)
      κ₀ h₀ D Q R R_diff C hκ₀
  obtain ⟨K, hK, hKκ, hlast⟩ :=
    exists_integral_exp_sq_shcherbinaTirozziAuxCavity_last_le κ₀ h₀ D R hκ₀
  let B : ℝ := 24 * K ^ 5
  refine ⟨8 * (U + B), by dsimp only [B]; positivity, ?_⟩
  intro N M κ h t v q ρ rBar r u i j c hκ hh ht hv hq0 hqρ hρQ hrr hrR hdiff hM hN
    hu hu0 hu1 hu2 hD hD₂ huD hmean hc
  let G (w : AuxDis[N, M]) := shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w
  let F (σ : J → ℝ^(N + 1) × ℝ) := cavOverlap[N, t, (σ i).1, (σ j).1] - c
  obtain ⟨hULp, hUi, hUb⟩ := hmoment N M κ h t v q ρ rBar r u i j c hκ hh ht hv
    hq0 hqρ hρQ hrr hrR hdiff hM hN hu hu0 hu1 hu2 hD hD₂ huD hmean hc
  let n : ℝ := (N : ℝ) + 1
  let Y (σ : J → ℝ^(N + 1) × ℝ) := (σ i).1 (Fin.last N) * (σ j).1 (Fin.last N)
  obtain ⟨hLast_i, hLast_b⟩ := hlast N M κ h t v q ρ rBar r u D
    hκ hh ht.1 ht.2 hv.1 hv.2 hrr hrR (Nat.le_succ M |>.trans hM) hu hu0 hu1 hu2 hD hD₂
  have hK_lt : K⁻¹ < κ := inv_lt_of_div_le_of_one_lt hκ₀ hκ (by norm_num) hKκ
  have hY₄ := integral_shcherbinaTirozziAuxCavity_mul_four_last_sq_le_of_exp_sq (R_big := J)
    (N := N) (M := M) (h := h) (s := v) (q := q) (ρ := ρ) ht.1 ht.2 hrr
    hu1.continuous.measurable hu0 hK hK_lt i j i j hLast_i hLast_b
  have hYeq (σ : J → ℝ^(N + 1) × ℝ) :
      ((σ i).1 (Fin.last N) * (σ j).1 (Fin.last N) *
        (σ i).1 (Fin.last N) * (σ j).1 (Fin.last N)) ^ 2 = Y σ ^ 4 := by
    dsimp only [Y]
    ring
  simp_rw [hYeq] at hY₄
  let κ' := κ⁻¹ + 1
  have hκpos := hκ₀.trans_le hκ
  have hstate := shcherbinaTirozziAuxCavity_state_properties
    (R_rep := J) (N := N) (M := M) (h := h) (r := r) (v := v) (q := q) (ρ := ρ)
    hκpos hrr ht.1 ht.2 hu1.continuous.measurable hu0
    (show κ'⁻¹ < κ from inv_lt_of_inv_lt₀ hκpos (by dsimp [κ']; linarith))
  have (w : AuxDis[N, M]) : IsProbabilityMeasure (G w) := hstate.1 w
  have hcoord : Measurable fun p : ℝ^(N + 1) × ℝ => p.1 (Fin.last N) := by
    fun_prop
  have hYLp (w : AuxDis[N, M]) : MemLp Y 4 (Measure.pi fun _ : J => G w) := by
    have hp : AEStronglyMeasurable (fun p : ℝ^(N + 1) × ℝ => p.1) (G w) :=
      measurable_fst.aestronglyMeasurable
    simpa only [Y, ContinuousLinearMap.mul_apply', sub_zero, Nat.cast_ofNat] using
      memLp_bilin_sub_pi_of_integrable_exp_sq_norm (G w) (ContinuousLinearMap.mul ℝ ℝ) hp
        (show 0 < κ' by dsimp [κ']; positivity) (hstate.2.1 w)
        hcoord.aestronglyMeasurable hcoord.aestronglyMeasurable
        (fun p => PiLp.norm_apply_le p.1 _) (fun p => PiLp.norm_apply_le p.1 _) 0 i j 4
  let Z (σ : J → ℝ^(N + 1) × ℝ) := ((N : ℝ) + 1)⁻¹ * ⟪(σ i).1, (σ j).1⟫ - c
  let a := (t - 1) * n⁻¹
  let E (σ : J → ℝ^(N + 1) × ℝ) := a * Y σ
  have hF_eq (σ : J → ℝ^(N + 1) × ℝ) : F σ = Z σ + E σ := by
    dsimp only [F, Z, E, a, Y, n]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_castSucc (n := N)]
    simp_rw [mul_comm ((σ j).1 _) ((σ i).1 _)]
    ring
  have hELp (w : AuxDis[N, M]) : MemLp E 4 (Measure.pi fun _ : J => G w) :=
    (hYLp w).const_mul a
  have hE_i : Integrable (fun w =>
      ∫ σ, E σ ^ 4 ∂(Measure.pi fun _ : J => G w)) auxLaw[N, M, r] := by
    simp only [E, mul_pow, integral_const_mul]
    exact hY₄.1.const_mul (a ^ 4)
  have ha (w : AuxDis[N, M]) :
      (∫ σ, F σ ^ 4 ∂(Measure.pi fun _ : J => G w)) ≤
        8 * ((∫ σ, Z σ ^ 4 ∂(Measure.pi fun _ : J => G w)) +
          (∫ σ, E σ ^ 4 ∂(Measure.pi fun _ : J => G w))) := by
    have hp {H : (J → ℝ^(N + 1) × ℝ) → ℝ} (h : MemLp H 4 (Measure.pi fun _ : J => G w)) :
        Integrable (fun σ => H σ ^ 4) (Measure.pi fun _ : J => G w) := by
      simpa only [Real.norm_eq_abs, (show Even 4 by decide).pow_abs] using
        h.integrable_norm_pow (by norm_num)
    simp_rw [hF_eq]
    simpa only [Nat.reduceMul, Nat.reduceSub, show (2 : ℝ) ^ 3 = 8 by norm_num] using
      (integral_add_pow_two_mul_le (X := Z) (Y := E) (k := 2) (hULp w).aestronglyMeasurable
        (hELp w).aestronglyMeasurable (hp (hULp w)) (hp (hELp w))).2
  have hcoord_meas (k : J) : Measurable (fun σ : J → ℝ^(N + 1) × ℝ => (σ k).1) :=
    measurable_fst.comp (measurable_pi_apply k)
  have hZm : Measurable Z :=
    (((hcoord_meas i).inner (hcoord_meas j)).const_mul _).sub_const _
  have hYm : Measurable Y :=
    (hcoord.comp (measurable_pi_apply i)).mul (hcoord.comp (measurable_pi_apply j))
  have hFn : F = fun σ => Z σ + E σ := funext hF_eq
  have hFm : Measurable F := by
    rw [hFn]
    exact hZm.add (hYm.const_mul _)
  have hdom := (hUi.add hE_i).const_mul 8
  have hFi : Integrable (fun w => ∫ σ, F σ ^ 4 ∂(Measure.pi fun _ : J => G w))
      auxLaw[N, M, r] :=
    hdom.mono' (hstate.2.2 _ (hFm.pow_const 4)).aestronglyMeasurable
      (ae_of_all _ fun w => by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => by positivity)]
        exact ha w)
  have hE_b : (∫ w, ∫ σ, E σ ^ 4 ∂(Measure.pi fun _ : J => G w) ∂auxLaw[N, M, r]) ≤
      B / n ^ 2 := by
    simp only [E, mul_pow, integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hY₄.2 (by positivity)).trans ?_
    have hn1 : 1 ≤ n := le_add_of_nonneg_left (Nat.cast_nonneg N)
    have hnon : 0 ≤ n⁻¹ := by dsimp only [n]; positivity
    have ha_le : |a| ≤ n⁻¹ := by
      rw [show a = -(1 - t) * n⁻¹ by dsimp only [a]; ring, abs_mul, abs_neg,
        abs_of_nonneg (sub_nonneg.2 ht.2), abs_of_nonneg hnon]
      exact mul_le_of_le_one_left hnon (sub_le_self _ ht.1)
    calc
      a ^ 4 * B ≤ n⁻¹ ^ 4 * B := by
        rw [← (show Even 4 by decide).pow_abs a]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ha_le 4)
          (by dsimp only [B]; positivity)
      _ ≤ n⁻¹ ^ 2 * B :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hnon (inv_le_one_of_one_le₀ hn1) (by omega))
          (by dsimp only [B]; positivity)
      _ = B / n ^ 2 := by rw [div_eq_mul_inv, inv_pow, mul_comm]
  have hFLp (w : AuxDis[N, M]) : MemLp F 4 (Measure.pi fun _ : J => G w) := by
    rw [hFn]
    exact (hULp w).add (hELp w)
  refine ⟨hFLp, hFi, (integral_mono hFi hdom ha).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add hUi hE_i]
  exact (mul_le_mul_of_nonneg_left (add_le_add hUb hE_b) (by norm_num)).trans_eq
    (by rw [← add_div, mul_div_assoc])

/-- The unmarked product of two truncated deviations and an observable is controlled
by the observable's second moment times the inverse system size. -/
theorem exists_integral_shcherbinaTirozziAuxCavity_abs_mul_truncated_overlap_mul_le
    {J : Type*} [Fintype J] (κ₀ h₀ D Q R R_diff C : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t v q ρ rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ)
      (i j k l : J) (c₁ c₂ : ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → t ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 →
      0 ≤ q → q ≤ ρ → ρ ≤ Q → rBar ≤ r → (r : ℝ) ≤ R → (r : ℝ) - rBar ≤ R_diff →
      M + 1 ≤ 10 * (N + 1) → 8 ≤ N + 1 → ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) →
      (∀ x, |deriv (deriv u) x| ≤ D) → -D ≤ u 0 →
      (∫ d, ∫ σ : J → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪σ i, σ j⟫
        ∂(Measure.pi fun _ : J => cavGibbs[N, M + 1, κ, h, r, rBar, 1, u, d])
        ∂cavLaw[N, M + 1, r]) = c₁ →
      (∫ d, ∫ σ : J → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪σ k, σ l⟫
        ∂(Measure.pi fun _ : J => cavGibbs[N, M + 1, κ, h, r, rBar, 1, u, d])
        ∂cavLaw[N, M + 1, r]) = c₂ →
      |c₁| ≤ C → |c₂| ≤ C →
      ∀ {F : (J → ℝ^(N + 1) × ℝ) → ℝ}, Measurable F →
      (∀ w : AuxDis[N, M], MemLp F 2
        (Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)) →
      Integrable (fun w => ∫ σ, F σ ^ 2
        ∂(Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w))
        auxLaw[N, M, r] →
      Integrable (fun w => ∫ σ, |F σ * (cavOverlap[N, t, (σ i).1, (σ j).1] - c₁) *
          (cavOverlap[N, t, (σ k).1, (σ l).1] - c₂)|
        ∂(Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w))
        auxLaw[N, M, r] ∧
      ∫ w, ∫ σ, |F σ * (cavOverlap[N, t, (σ i).1, (σ j).1] - c₁) *
          (cavOverlap[N, t, (σ k).1, (σ l).1] - c₂)|
        ∂(Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
        ∂auxLaw[N, M, r] ≤
        K / ((N : ℝ) + 1) * Real.sqrt (∫ w, ∫ σ, F σ ^ 2
          ∂(Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
          ∂auxLaw[N, M, r]) := by
  obtain ⟨K, hK, hmoment⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_truncated_overlap_sub_one_pow_four_le (J := J)
      κ₀ h₀ D Q R R_diff C hκ₀
  refine ⟨Real.sqrt K, Real.sqrt_pos.2 hK, ?_⟩
  intro N M κ h t v q ρ rBar r u i j k l c₁ c₂ hκ hh ht hv hq0 hqρ hρQ hrr hrR hdiff hM hN
    hu hu0 hu1 hu2 hD hD₂ huD hm₁ hm₂ hc₁ hc₂ F hF hFLp hFi
  let G (w : AuxDis[N, M]) := shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w
  let U (a b : J) (c : ℝ) (σ : J → ℝ^(N + 1) × ℝ) := cavOverlap[N, t, (σ a).1, (σ b).1] - c
  have hargs := fun a b c => hmoment N M κ h t v q ρ rBar r u a b c hκ hh ht hv
    hq0 hqρ hρQ hrr hrR hdiff hM hN hu hu0 hu1 hu2 hD hD₂ huD
  obtain ⟨hULp, hUi, hUb⟩ := hargs i j c₁ hm₁ hc₁
  obtain ⟨hVLp, hVi, hVb⟩ := hargs k l c₂ hm₂ hc₂
  have hκpos := hκ₀.trans_le hκ
  have hstate := shcherbinaTirozziAuxCavity_state_properties
    (R_rep := J) (N := N) (M := M) (h := h) (r := r) (v := v) (q := q) (ρ := ρ)
    hκpos hrr ht.1 ht.2 hu1.continuous.measurable hu0
    (show (κ⁻¹ + 1)⁻¹ < κ from inv_lt_of_inv_lt₀ hκpos (by linarith))
  have hUm (a b : J) (c : ℝ) : Measurable (U a b c) := by
    dsimp only [U]
    fun_prop
  let τ (w : AuxDis[N, M]) := Measure.pi fun _ : J => G w
  have hFm : Measurable (fun σ => |F σ * U i j c₁ σ * U k l c₂ σ|) :=
    continuous_abs.measurable.comp ((hF.mul (hUm i j c₁)).mul (hUm k l c₂))
  have hprod := integral_integral_abs_mul_mul_le_of_memLp (μ := τ)
    (F := fun _ => F) (U := fun _ => U i j c₁) (V := fun _ => U k l c₂)
    hFLp hULp hVLp
    (hstate.2.2 _ (((hUm i j c₁).mul (hUm k l c₂)).pow_const 2)).aestronglyMeasurable
    (hstate.2.2 _ hFm).aestronglyMeasurable hFi hUi hVi
  let n : ℝ := (N : ℝ) + 1
  have hn : 0 < n := by dsimp only [n]; positivity
  have hb : 0 ≤ K / n ^ 2 := by positivity
  refine ⟨hprod.1, hprod.2.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul (Real.sqrt_le_sqrt hUb) (Real.sqrt_le_sqrt hVb) (by positivity) (by positivity)))
    (by positivity)).trans_eq ?_
  rw [← sq, Real.sq_sqrt hb, Real.sqrt_div hK.le, Real.sqrt_sq hn.le, mul_comm]

/-- The square of a family of last spins times a centered overlap, both read on replicas chosen by
the injection `e`, times two more last spins, has mean of order `1/(N+1)` along the auxiliary path
if the overlap is centered at its mean at time one on the cavity path. -/
theorem exists_integral_shcherbinaTirozziAuxCavity_sq_prod_last_overlap_le
    (J I L : Type*) [Fintype J] [Fintype I] [Fintype L] (κ₀ h₀ D Q R R_diff C : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t v q ρ rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ)
      {e : L → J} (a : I → L) (i j : L) (o₁ o₂ : J), Function.Injective e →
      κ₀ ≤ κ → |h| ≤ h₀ → t ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 →
      0 ≤ q → q ≤ ρ → ρ ≤ Q → rBar ≤ r → (r : ℝ) ≤ R → (r : ℝ) - rBar ≤ R_diff →
      M + 1 ≤ 10 * (N + 1) → 8 ≤ N + 1 → ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) →
      (∀ x, |deriv (deriv u) x| ≤ D) → -D ≤ u 0 →
      ∀ m : ℝ, |m| ≤ C →
      (∫ d, ∫ σ : L → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪σ i, σ j⟫
        ∂(Measure.pi fun _ : L => cavGibbs[N, M + 1, κ, h, r, rBar, 1, u, d])
        ∂cavLaw[N, M + 1, r]) = m →
      Integrable (fun w => ∫ σ : J → ℝ^(N + 1) × ℝ,
          ((∏ z, (σ (e (a z))).1 (Fin.last N)) *
              (((N : ℝ) + 1)⁻¹ * ⟪(σ (e i)).1, (σ (e j)).1⟫ - m) *
            ((σ o₁).1 (Fin.last N) * (σ o₂).1 (Fin.last N))) ^ 2
          ∂(Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w))
          auxLaw[N, M, r] ∧
        ∫ w, ∫ σ : J → ℝ^(N + 1) × ℝ,
          ((∏ z, (σ (e (a z))).1 (Fin.last N)) *
              (((N : ℝ) + 1)⁻¹ * ⟪(σ (e i)).1, (σ (e j)).1⟫ - m) *
            ((σ o₁).1 (Fin.last N) * (σ o₂).1 (Fin.last N))) ^ 2
          ∂(Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
          ∂auxLaw[N, M, r] ≤ K / ((N : ℝ) + 1) := by
  obtain ⟨K₄, hK₄, hprod⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_prod_last_sq_le ((I ⊕ Fin 2) × Fin 2)
      κ₀ h₀ D R hκ₀
  obtain ⟨K₂, hK₂, hover⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_overlap_sub_one_pow_four_le (J := J)
      κ₀ h₀ D Q R R_diff C hκ₀
  refine ⟨Real.sqrt K₄ * Real.sqrt K₂, mul_pos (Real.sqrt_pos.2 hK₄) (Real.sqrt_pos.2 hK₂), ?_⟩
  intro N M κ h t v q ρ rBar r u e a i j o₁ o₂ he hκ hh ht hv hq0 hqρ hρQ hrr hrR hdiff hM hN
    hconc hu0 hu1 hu2 hD hD₂ huD m hm hmean
  have hκpos := hκ₀.trans_le hκ
  have hmean : (∫ d, ∫ σ : J → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪σ (e i), σ (e j)⟫
      ∂(Measure.pi fun _ : J => cavGibbs[N, M + 1, κ, h, r, rBar, 1, u, d])
      ∂cavLaw[N, M + 1, r]) = m := by
    refine (integral_congr_ae (ae_of_all _ fun d => ?_)).trans hmean
    have := isProbabilityMeasure_shcherbinaTirozziCavityGibbs (h := h) (y := d.1) hκpos hrr le_rfl
      (fun _ => hu1.continuous.measurable) (fun _ => hu0) d.2.1 d.2.2
    exact integral_pi_comp_injective _ he
      (fun σ : L → ℝ^(N + 1) => ((N : ℝ) + 1)⁻¹ * ⟪σ i, σ j⟫) (by fun_prop)
  let G (w : AuxDis[N, M]) := shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w
  let lab : I ⊕ Fin 2 → J := Sum.elim (e ∘ a) ![o₁, o₂]
  let P (σ : J → ℝ^(N + 1) × ℝ) := ∏ z, (σ (lab z)).1 (Fin.last N)
  let X (σ : J → ℝ^(N + 1) × ℝ) := ((N : ℝ) + 1)⁻¹ * ⟪(σ (e i)).1, (σ (e j)).1⟫ - m
  have hP (σ : J → ℝ^(N + 1) × ℝ) : P σ = (∏ z, (σ (e (a z))).1 (Fin.last N)) *
      ((σ o₁).1 (Fin.last N) * (σ o₂).1 (Fin.last N)) := by
    simp only [P, lab, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Function.comp_apply]
  have hsq (σ : J → ℝ^(N + 1) × ℝ) :
      (∏ z : (I ⊕ Fin 2) × Fin 2, (σ (lab z.1)).1 (Fin.last N)) = P σ ^ 2 := by
    rw [Fintype.prod_prod_type]
    simp only [Fin.prod_univ_two, ← sq, P, Finset.prod_pow]
  obtain ⟨hPLp, hPi, hPb⟩ := hprod (J := J) N M κ h t v q ρ rBar r u D (fun z => lab z.1)
    hκ hh ht hv hrr hrR (Nat.le_succ M |>.trans hM) hconc hu0 hu1 hu2 hD hD₂
  simp only [hsq] at hPLp hPi hPb
  obtain ⟨hXLp, hXi, hXb⟩ := hover N M κ h t v q ρ rBar r u (e i) (e j) m hκ hh ht hv hq0 hqρ hρQ
    hrr hrR hdiff hM hN hconc hu0 hu1 hu2 hD hD₂ huD hmean hm
  have hstate := shcherbinaTirozziAuxCavity_state_properties
    (R_rep := J) (N := N) (M := M) (h := h) (r := r) (v := v) (q := q) (ρ := ρ)
    hκpos hrr ht.1 ht.2 hu1.continuous.measurable hu0
    (show (κ⁻¹ + 1)⁻¹ < κ from inv_lt_of_inv_lt₀ hκpos (by linarith))
  have (w : AuxDis[N, M]) : IsProbabilityMeasure (G w) := hstate.1 w
  have hXLp2 (w : AuxDis[N, M]) :
      MemLp (fun σ => X σ ^ 2) 2 (Measure.pi fun _ : J => G w) := by
    refine (memLp_two_iff_integrable_sq ((hXLp w).aestronglyMeasurable.pow 2)).2 ?_
    change Integrable (fun σ => (X σ ^ 2) ^ 2) (Measure.pi fun _ : J => G w)
    simpa only [← pow_mul, Nat.reduceMul, Real.norm_eq_abs, (show Even 4 by decide).pow_abs]
      using (hXLp w).integrable_norm_pow (by norm_num)
  have hcoord (k : J) : Measurable (fun σ : J → ℝ^(N + 1) × ℝ => (σ k).1) :=
    measurable_fst.comp (measurable_pi_apply k)
  have hPm : Measurable P := Finset.measurable_prod _ fun z _ =>
    ((PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) (Fin.last N)).measurable).comp
      (hcoord (lab z))
  have hXm : Measurable X :=
    (((hcoord (e i)).inner (hcoord (e j))).const_mul _).sub_const _
  have hn : 0 < (N : ℝ) + 1 := by positivity
  have h4 (x : ℝ) : (x ^ 2) ^ 2 = x ^ 4 := by ring
  have h := abs_integral_integral_mul_le_of_integral_sq_le
    (U := fun _ σ => P σ ^ 2) (V := fun _ σ => X σ ^ 2) hPLp hXLp2
    (hstate.2.2 _ ((hPm.pow_const 2).mul (hXm.pow_const 2))).aestronglyMeasurable
    hPi (by simpa only [h4] using hXi) (Real.sqrt_nonneg K₄)
    (Real.sqrt_nonneg (K₂ / ((N : ℝ) + 1) ^ 2))
    (hPb.trans_eq (Real.sq_sqrt hK₄.le).symm)
    (by simpa only [h4, Real.sq_sqrt (by positivity : 0 ≤ K₂ / ((N : ℝ) + 1) ^ 2)] using hXb)
  have hF (σ : J → ℝ^(N + 1) × ℝ) : ((∏ z, (σ (e (a z))).1 (Fin.last N)) *
      (((N : ℝ) + 1)⁻¹ * ⟪(σ (e i)).1, (σ (e j)).1⟫ - m) *
        ((σ o₁).1 (Fin.last N) * (σ o₂).1 (Fin.last N))) ^ 2 = P σ ^ 2 * X σ ^ 2 := by
    rw [hP]
    ring
  simp only [hF]
  refine ⟨h.1, (le_abs_self _).trans (h.2.trans_eq ?_)⟩
  rw [Real.sqrt_div hK₂.le, Real.sqrt_sq hn.le, mul_div_assoc]

/-- **The derivative along the path.** At the replica-symmetric parameters, the average of a
product of last spins times a centered overlap has a derivative of order `1/(N+1)` in `t`. -/
theorem exists_hasDerivAt_shcherbinaTirozziCavity_prod_last_mul_overlap_sub_abs_le
    (R I : Type) [Fintype R] [Fintype I] (κ₀ h₀ D Q B_r B_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t q ρ r rBar : ℝ) (u : ℝ → ℝ) (a : I → R) (i j : R)
      [Decidable (i = j)],
      κ₀ ≤ κ → |h| ≤ h₀ → t ∈ Ioo (0 : ℝ) 1 → 0 ≤ q → q ≤ ρ → ρ ≤ Q → M + 1 ≤ 10 * (N + 1) →
      8 ≤ N + 1 → ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → -D ≤ u 0 →
      (∀ k < 4, Differentiable ℝ (iteratedDeriv k u)) →
      (∀ k, 1 ≤ k → k ≤ 4 → ∀ x, |iteratedDeriv k u x| ≤ D) →
      r = shcherbinaTirozziR u (((M : ℝ) + 1) / ((N : ℝ) + 1)) q (Real.sqrt (ρ - q)) →
      rBar = shcherbinaTirozziRBar u (((M : ℝ) + 1) / ((N : ℝ) + 1)) q (Real.sqrt (ρ - q)) →
      (r.toNNReal : ℝ) = r → rBar ≤ r.toNNReal → (r.toNNReal : ℝ) ≤ B_r →
      (r.toNNReal : ℝ) - rBar ≤ B_diff →
      (∫ d, ∫ x : ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2
        ∂(cavGibbs[N, M + 1, κ, h, r.toNNReal, rBar, 1, u, d]) ∂cavLaw[N, M + 1, r.toNNReal]) = ρ →
      (∫ d, ∫ p : Fin 2 → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪p 0, p 1⟫
        ∂(Measure.pi fun _ : Fin 2 => cavGibbs[N, M + 1, κ, h, r.toNNReal, rBar, 1, u, d])
        ∂cavLaw[N, M + 1, r.toNNReal]) = q →
      ∃ d', HasDerivAt (fun s => ∫ d, ∫ σ : R → ℝ^(N + 1), (∏ z, σ (a z) (Fin.last N)) *
            (((N : ℝ) + 1)⁻¹ * ⟪σ i, σ j⟫ - if i = j then ρ else q)
          ∂(Measure.pi fun _ : R => cavGibbs[N, M + 1, κ, h, r.toNNReal, rBar, s, u, d])
          ∂cavLaw[N, M + 1, r.toNNReal]) d' t ∧ |d'| ≤ K / ((N : ℝ) + 1) := by
  classical
  let _ : LinearOrder R := LinearOrder.lift' _ (Fintype.equivFin R).injective
  obtain ⟨K_d, hK_d, hderiv⟩ :=
    exists_hasDerivAt_shcherbinaTirozziCavity_abs_le_of_mul_last_sq_le (R_rep := R)
      κ₀ h₀ D Q B_r B_diff hκ₀
  obtain ⟨K₁, hK₁, haux₁⟩ := exists_integral_shcherbinaTirozziAuxCavity_sq_prod_last_overlap_le
    (Option R) I R κ₀ h₀ D Q B_r B_diff Q hκ₀
  obtain ⟨K₂, hK₂, haux₂⟩ := exists_integral_shcherbinaTirozziAuxCavity_sq_prod_last_overlap_le
    (Option (Option R)) I R κ₀ h₀ D Q B_r B_diff Q hκ₀
  obtain ⟨E, hE, hErr⟩ := exists_shcherbinaTirozziCavity_error_le κ₀ h₀ D B_r B_diff hκ₀
  refine ⟨K_d * Real.sqrt (max K₁ K₂) * E, by positivity, fun N M κ h t q ρ r rBar u a i j _ hκ hh
    ht hq0 hqρ hρQ hM hN hconc hu0 huD hud huDk hr hrBar hcoe hrr hrR hdiff hρ hq => ?_⟩
  obtain ⟨⟨hu1, hu2, hu3, hu4⟩, hD1, hD2, hD3, hD4⟩ :=
    differentiable_and_norm_deriv_le_of_iteratedDeriv_four hud huDk
  have hκpos := hκ₀.trans_le hκ
  have hn : 0 < (N : ℝ) + 1 := by positivity
  have ht' := Ioo_subset_Icc_self ht
  have hm : |if i = j then ρ else q| ≤ Q := by
    split_ifs
    exacts [(abs_of_nonneg (hq0.trans hqρ)).trans_le hρQ,
      (abs_of_nonneg hq0).trans_le (hqρ.trans hρQ)]
  have hmean := integral_shcherbinaTirozziCavity_overlap_eq_ite (N := N) (M := M + 1) (h := h)
    hκpos hrr le_rfl hu1.continuous.measurable hu0 i j
  rw [hρ, hq] at hmean
  have hA (K' : ℝ) (hK' : K' ≤ max K₁ K₂) : K' / ((N : ℝ) + 1) ≤
      Real.sqrt (max K₁ K₂ / ((N : ℝ) + 1)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    exact div_le_div_of_nonneg_right hK' hn.le
  subst hr hrBar
  obtain ⟨d, hd, hdb⟩ := hderiv N M κ h t q ρ _ _ u
    (f := fun σ => (∏ z, σ (a z) (Fin.last N)) *
      (((N : ℝ) + 1)⁻¹ * ⟪σ i, σ j⟫ - if i = j then ρ else q))
    hκ hh ht.1 ht.2 hq0 hqρ hρQ
    ((Nat.le_succ M).trans hM) hconc hu0 hu1 hu2 hu3 hu4 hD1 hD2 hD3 hD4 huD (by fun_prop)
    (fun σ => abs_mul_le_mul_prod_one_add_norm_pow (abs_prod_apply_le_prod_one_add_norm_pow σ a)
      (abs_scaled_inner_sub_le_prod_one_add_norm (X := id) (fun _ => le_rfl) _ _ i j σ))
    (Real.sqrt_nonneg (max K₁ K₂ / ((N : ℝ) + 1))) rfl rfl (hcoe.symm.trans_le hrR)
    (by rwa [hcoe] at hdiff) (fun o v hv => by
      have h' := haux₁ N M κ h t v q ρ _ _ u a i j o o (Option.some_injective R) hκ hh ht'
        (Ioo_subset_Icc_self hv) hq0 hqρ hρQ hrr hrR hdiff hM hN hconc hu0 hu1 hu2 hD1 hD2 huD _
        hm hmean
      simp only [← pow_two] at h'
      exact ⟨h'.1, h'.2.trans (hA K₁ (le_max_left _ _))⟩)
    (fun b c v hv => by
      have h' := haux₂ N M κ h t v q ρ _ _ u a i j b c
        ((Option.some_injective _).comp (Option.some_injective R)) hκ hh ht'
        (Ioo_subset_Icc_self hv) hq0 hqρ hρQ hrr hrR hdiff hM hN hconc hu0 hu1 hu2 hD1 hD2 huD _
        hm hmean
      exact ⟨h'.1, h'.2.trans (hA K₂ (le_max_right _ _))⟩)
  refine ⟨d, hd, hdb.trans ((mul_le_mul_of_nonneg_left (hErr N (M + 1) κ h t q ρ _ _ u hκ hh ht'
    hrr hrR hdiff hM (by omega) hconc hu0 (neg_mul_one_add_abs_le_of_abs_deriv_le hu1 hD1 huD)
    hu1 hu2 hD1 hD2 hρ hq) (by positivity)).trans_eq ?_)⟩
  rw [Real.sqrt_div (by positivity), mul_div_assoc', mul_div_assoc', div_mul_eq_mul_div, div_div,
    Real.mul_self_sqrt hn.le]

/-- Without constraints, the zero-variance cavity field vanishes and the averaged state
is independent of time. The coupling law may be any s-finite measure. -/
private theorem integral_apply_shcherbinaTirozziCavity_eq_of_no_constraints
    {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (κ h t : ℝ) (u : ℝ → ℝ)
    (P : Measure ((Fin 0 → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) [SFinite P]
    (F : Measure (ℝ^(N + 1)) → E) :
    let μ := (gaussianReal 0 0).prod P
    let G (s : ℝ) (d : CavDis[N, 0]) :=
      (volume : Measure (ℝ^(N + 1))).tilted fun x =>
        -shcherbinaTirozziCavityHamiltonian κ h 0 0 s d.1 (fun _ => u) d.2.1 d.2.2 x
    (∫ d, F (G t d) ∂μ) = (∫ d, F (G 1 d) ∂μ) := by
  intro μ G
  have hμ : μ = Measure.map (Prod.mk (0 : ℝ)) P := by
    dsimp only [μ]
    rw [gaussianReal_zero_var, Measure.dirac_prod]
  have hG (d : (Fin 0 → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :
      G t (0, d) = G 1 (0, d) := by
    dsimp only [G]
    simp [shcherbinaTirozziCavityHamiltonian]
  have hz : ∀ᵐ d ∂μ, d.1 ∈ ({0} : Set ℝ) := by
    rw [hμ, ae_map_iff measurable_prodMk_left.aemeasurable
      ((measurableSet_singleton (0 : ℝ)).preimage measurable_fst)]
    exact ae_of_all _ fun _ => rfl
  refine integral_congr_ae (hz.mono fun ⟨y, d⟩ hy => ?_)
  change y = 0 at hy
  subst y
  exact congrArg F (hG d)

/-- **Talagrand, Lemma 3.2.11 (Eq. (3.112)).** At the physical replica-symmetric parameters,
both overlap means move by at most `K / (N + 1)` along the cavity path with `N + 1` spins.
The constant depends only on the lower confinement bound and the field and potential bounds. -/
theorem exists_abs_shcherbinaTirozziCavity_overlaps_sub_le_div_of_rsParameters
    (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t : ℝ) (u : ℝ → ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → t ∈ Icc (0 : ℝ) 1 → M ≤ 10 * (N + 1) →
      ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → -D ≤ u 0 →
      (∀ k < 4, Differentiable ℝ (iteratedDeriv k u)) →
      (∀ k, 1 ≤ k → k ≤ 4 → ∀ x, |iteratedDeriv k u x| ≤ D) →
      let P := (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
      let G (d : (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
        (volume : Measure (ℝ^(N + 1))).tilted fun σ =>
          -shcherbinaTirozziHamiltonian κ h (fun _ => u) d.1 d.2 σ
      let ρ := ∫ d, ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂G d ∂P
      let q := ∫ d, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ x, x i ∂G d) ^ 2 ∂P
      let r := shcherbinaTirozziR u (M / (N + 1)) q (Real.sqrt (ρ - q))
      let rBar := shcherbinaTirozziRBar u (M / (N + 1)) q (Real.sqrt (ρ - q))
      let Gc (s : ℝ) (d : CavDis[N, M]) :=
        (volume : Measure (ℝ^(N + 1))).tilted fun x =>
          -shcherbinaTirozziCavityHamiltonian κ h r.toNNReal rBar s d.1 (fun _ => u) d.2.1 d.2.2 x
      |(∫ d, ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂Gc t d ∂cavLaw[N, M, r.toNNReal]) - ρ| ≤
        K / ((N : ℝ) + 1) ∧
      |(∫ d, ∫ p : Fin 2 → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪p 0, p 1⟫
        ∂(Measure.pi fun _ : Fin 2 => Gc t d) ∂cavLaw[N, M, r.toNNReal]) - q| ≤
        K / ((N : ℝ) + 1) := by
  obtain ⟨Q, -, hphys⟩ := exists_shcherbinaTirozzi_physical_parameter_bounds κ₀ h₀ D hκ₀
  obtain ⟨K₀, hK₀, hweak⟩ :=
    exists_abs_shcherbinaTirozziCavity_overlaps_sub_le_of_rsParameters κ₀ h₀ D 10 hκ₀
  obtain ⟨K₁, hK₁, hder⟩ :=
    exists_hasDerivAt_shcherbinaTirozziCavity_prod_last_mul_overlap_sub_abs_le (Fin 2) (Fin 0)
      κ₀ h₀ D Q (10 * D ^ 2) (10 * (2 * D ^ 2 + D)) hκ₀
  let K := 3 * K₀ + K₁
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  intro N M κ h t u hκ hh ht hM hconc hu0 huD hu hD P G ρ q r rBar Gc
  let n : ℝ := (N : ℝ) + 1
  have hn0 : 0 < n := by dsimp only [n]; positivity
  obtain ⟨⟨hu1, hu2, -⟩, hD₁, hD₂, -⟩ :=
    differentiable_and_norm_deriv_le_of_iteratedDeriv_four hu hD
  have hgrow := neg_mul_one_add_abs_le_of_abs_deriv_le hu1 hD₁ huD
  obtain ⟨hq0, hqρ, hρQ, hr0, hrR, hrr, hdiff⟩ :=
    hphys N M κ h D u hκ hh hM hconc hu0 hgrow hu1 hu2 hD₁ hD₂
  let μ := cavLaw[N, M, r.toNNReal]
  let mρ (s : ℝ) := ∫ d, ∫ x, n⁻¹ * ‖x‖ ^ 2 ∂Gc s d ∂μ
  let mq (s : ℝ) := ∫ d, ∫ p : Fin 2 → ℝ^(N + 1), n⁻¹ * ⟪p 0, p 1⟫
        ∂(Measure.pi fun _ : Fin 2 => Gc s d) ∂μ
  have hone (Φ : Measure (ℝ^(N + 1)) → ℝ) :
      (∫ d, Φ (Gc 1 d) ∂μ) = ∫ e, Φ (G e) ∂P :=
    integral_apply_shcherbinaTirozziCavity_one κ h r.toNNReal rBar (fun _ => u)
      (gaussianReal 0 r.toNNReal) P Φ
  have hρ1 : mρ 1 = ρ := hone fun ν => ∫ x, n⁻¹ * ‖x‖ ^ 2 ∂ν
  have hκpos := hκ₀.trans_le hκ
  have hum := hu1.continuous.measurable
  have hq1 : mq 1 = q := by
    refine (hone fun ν => ∫ p : Fin 2 → ℝ^(N + 1), n⁻¹ * ⟪p 0, p 1⟫
      ∂(Measure.pi fun _ : Fin 2 => ν)).trans (integral_congr_ae (ae_of_all _ fun d => ?_))
    have := isProbabilityMeasure_shcherbinaTirozziGibbs (h := h) hκpos (fun _ => hum)
      (fun _ => hu0) d.1 d.2
    have hi : Integrable (fun σ : ℝ^(N + 1) => σ) (G d) :=
      (memLp_id_shcherbinaTirozziGibbs (h := h) hκpos (fun _ => hum) (fun _ => hu0)
        d.1 d.2).integrable one_le_two
    refine (integral_pi_overlap_eq_mean_sq_inner (G d) hi rfl _
      (show (0 : Fin 2) ≠ 1 by decide)).trans ?_
    exact congrArg (n⁻¹ * ·) (by
      simpa only [Real.norm_eq_abs, sq_abs] using
        (real_inner_self_eq_norm_sq _).trans (norm_integral_sq_eq_sum_norm_sq hi))
  change |mρ t - ρ| ≤ K / n ∧ |mq t - q| ≤ K / n
  rw [← hρ1, ← hq1]
  by_cases hN : 8 ≤ N + 1
  swap
  · have hα : 0 ≤ (M : ℝ) / n := by positivity
    have hα10 : (M : ℝ) / n ≤ 10 := by
      rw [div_le_iff₀ hn0]
      dsimp only [n]
      exact_mod_cast hM
    obtain ⟨hρw, hqw⟩ : |mρ t - mρ 1| ≤ K₀ / Real.sqrt n ∧
        |mq t - mq 1| ≤ K₀ / Real.sqrt n :=
      hweak N M κ h t (M / n) q (Real.sqrt (ρ - q)) u hκ hh ht.1 ht.2
        hα hα10 hM hconc hu0 hgrow hu1 hu2 hD₁ hD₂
    have hsize : n ≤ 9 := by
      have hm : N + 1 ≤ 9 := by omega
      dsimp only [n]
      exact_mod_cast hm
    have hroot : Real.sqrt n ≤ 3 := (Real.sqrt_le_iff).2 ⟨by norm_num, by linarith⟩
    have hbound : K₀ / Real.sqrt n ≤ K / n := by
      calc
        _ = K₀ * Real.sqrt n / (Real.sqrt n) ^ 2 := by
          field_simp [(Real.sqrt_pos.2 hn0).ne']
        _ = K₀ * Real.sqrt n / n := by rw [Real.sq_sqrt hn0.le]
        _ ≤ (3 * K₀) / n :=
          div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hroot hK₀.le).trans_eq
            (mul_comm _ _)) hn0.le
        _ ≤ K / n := div_le_div_of_nonneg_right (by dsimp only [K]; linarith) hn0.le
    exact ⟨hρw.trans hbound, hqw.trans hbound⟩
  cases M with
  | zero =>
    have rz : r = 0 := by simp [r, shcherbinaTirozziR]
    have rbz : rBar = 0 := by simp [rBar, shcherbinaTirozziRBar]
    have hav (F : Measure (ℝ^(N + 1)) → ℝ) :
        (∫ d, F (Gc t d) ∂μ) = (∫ d, F (Gc 1 d) ∂μ) := by
      simpa only [Gc, μ, rz, rbz, Real.toNNReal_zero, NNReal.coe_zero] using
        integral_apply_shcherbinaTirozziCavity_eq_of_no_constraints κ h t u P F
    have hmρ : mρ t = mρ 1 := hav fun ν => ∫ x, n⁻¹ * ‖x‖ ^ 2 ∂ν
    have hmq : mq t = mq 1 := hav fun ν => ∫ p : Fin 2 → ℝ^(N + 1), n⁻¹ * ⟪p 0, p 1⟫
      ∂(Measure.pi fun _ : Fin 2 => ν)
    exact ⟨by simpa only [hmρ, sub_self, abs_zero] using (show 0 ≤ K / n by positivity),
      by simpa only [hmq, sub_self, abs_zero] using (show 0 ≤ K / n by positivity)⟩
  | succ M =>
    have hcoe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr0
    have hrr' := hrr.trans_eq hcoe.symm
    have key (i j : Fin 2) := by
      have hmv := norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo
        (continuousOn_integral_integral_pi_shcherbinaTirozziCavity (N := N) (M := M + 1) (h := h)
          hκpos r.toNNReal hrr' hu0 hu1 hD₁ (f := fun σ : Fin 2 → ℝ^(N + 1) =>
            ((N : ℝ) + 1)⁻¹ * ⟪σ i, σ j⟫ - if i = j then ρ else q) (by fun_prop)
          (abs_scaled_inner_sub_le_prod_one_add_norm (X := id) (fun _ => le_rfl) _ _ i j))
        (fun s hs => by
          obtain ⟨d, hd, hb⟩ := hder N M κ h s q ρ r rBar u Fin.elim0 i j hκ hh hs hq0 hqρ hρQ hM
            hN hconc hu0 huD hu hD (by simp only [r, Nat.cast_succ])
            (by simp only [rBar, Nat.cast_succ]) hcoe hrr' (hcoe.trans_le hrR) (by rwa [hcoe])
            hρ1 hq1
          simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul] at hd
          exact ⟨d, hd, hb⟩)
        (x := 1) (y := t) ⟨zero_le_one, le_rfl⟩ ht
      rw [integral_shcherbinaTirozziCavity_overlap_sub hκpos r.toNNReal hrr' ht hu0 hu1 hD₁,
        integral_shcherbinaTirozziCavity_overlap_sub hκpos r.toNNReal hrr'
          ⟨zero_le_one, le_rfl⟩ hu0 hu1 hD₁,
        integral_shcherbinaTirozziCavity_overlap_eq_ite hκpos hrr' ht.2 hum hu0 i j,
        integral_shcherbinaTirozziCavity_overlap_eq_ite hκpos hrr' le_rfl hum hu0 i j,
        sub_sub_sub_cancel_right] at hmv
      have hK : K₁ / n * |t - 1| ≤ K / n :=
        (mul_le_of_le_one_right (by positivity) (by
          rw [abs_le]
          constructor <;> linarith only [ht.1, ht.2])).trans
          (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hn0.le)
      exact hmv.trans hK
    have h₀ := key 0 0
    have h₁ := key 0 1
    simp only [ite_true] at h₀
    simp only [show (0 : Fin 2) ≠ 1 by decide, ite_false] at h₁
    exact ⟨h₀, h₁⟩

end SpinGlasses

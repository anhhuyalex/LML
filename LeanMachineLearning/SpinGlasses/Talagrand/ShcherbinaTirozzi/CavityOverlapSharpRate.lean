/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExpSqBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.GramKernel
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEstimates

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSAccuracy

/-!
# Sharp overlap stability along the Shcherbina--Tirozzi cavity path

At the physical replica-symmetric parameters, both cavity overlap means are within
`K / (N + 1)` of their values at time one (Talagrand, Lemma 3.2.11, Eq. (3.112)).
The fourth moment of an overlap gives a second-moment bound for its product with two
last spins. The cavity derivative estimate then gives the sharp rate by the mean value
theorem. The first rate covers small systems, and the zero-row path is constant.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace SpinGlasses

local notation "ℝ^" n:arg => EuclideanSpace ℝ (Fin n)

local notation "Dis[" N ", " M "]" => ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))

local notation "cavLaw[" N ", " M ", " r "]" =>
  Measure.prod (gaussianReal 0 r)
    (Measure.prod
      (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
      (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))

local notation "AuxDis[" N ", " M "]" => Dis[N, M + 1] × ℝ

local notation "auxLaw[" N ", " M ", " r "]" => Measure.prod cavLaw[N, M + 1, r] (gaussianReal 0 1)

local notation "cfield[" N ", " t ", " g ", " k ", " σ "]" =>
  (Real.sqrt (N + 1))⁻¹ * ((∑ i : Fin N, g k (Fin.castSucc i) * σ (Fin.castSucc i)) +
    Real.sqrt t * (g k (Fin.last N) * σ (Fin.last N)))

/-- The fourth moment of the overlap about its mean at cavity time one is of order
the squared inverse system size, uniformly along the auxiliary cavity path. -/
theorem exists_integral_shcherbinaTirozziAuxCavity_overlap_sub_one_pow_four_le
    {J : Type*} [Fintype J] (κ₀ h₀ D Q R R_diff C : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t v q ρ rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ)
      (i j : J),
      κ₀ ≤ κ → |h| ≤ h₀ → t ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 →
      0 ≤ q → q ≤ ρ → ρ ≤ Q → rBar ≤ r → (r : ℝ) ≤ R → (r : ℝ) - rBar ≤ R_diff →
      M + 1 ≤ 10 * (N + 1) → 8 ≤ N + 1 → ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) →
      (∀ x, |deriv (deriv u) x| ≤ D) → -D ≤ u 0 →
      let G_full (s : ℝ) (d : Dis[N, M + 1]) :=
        (volume : Measure (ℝ^(N + 1))).tilted fun σ =>
          -shcherbinaTirozziCavityHamiltonian κ h r rBar s d.1 (fun _ => u) d.2.1 d.2.2 σ
      let X (σ : J → ℝ^(N + 1)) := ((N : ℝ) + 1)⁻¹ * ⟪σ i, σ j⟫
      let c := ∫ d, ∫ σ, X σ ∂(Measure.pi fun _ : J => G_full 1 d) ∂cavLaw[N, M + 1, r]
      |c| ≤ C →
      let E_old : AuxDis[N, M] → ℝ^(N + 1) → ℝ := fun w σ =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t w.1.1 (fun _ => u)
          (fun k => w.1.2.1 k.castSucc) w.1.2.2 σ
      let S (w : AuxDis[N, M]) (p : ℝ^(N + 1) × ℝ) :=
        Real.sqrt v * cfield[N, t, w.1.2.1, Fin.last M, p.1] +
          Real.sqrt (1 - v) * (Real.sqrt q * w.2 + Real.sqrt (ρ - q) * p.2)
      let G (w : AuxDis[N, M]) :=
        ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted
          fun p => E_old w p.1 + u (S w p)
      let F (σ : J → ℝ^(N + 1) × ℝ) := X (fun k => (σ k).1) - c
      (∀ w, MemLp F 4 (Measure.pi fun _ : J => G w)) ∧
      Integrable (fun w => ∫ σ, F σ ^ 4 ∂(Measure.pi fun _ : J => G w)) auxLaw[N, M, r] ∧
        (∫ w, ∫ σ, F σ ^ 4 ∂(Measure.pi fun _ : J => G w) ∂auxLaw[N, M, r]) ≤
        K / ((N : ℝ) + 1) ^ 2 := by
  obtain ⟨B, hB, hmom⟩ :=
    exists_integral_shcherbinaTirozziCavity_overlap_sub_one_pow_le κ₀ h₀ D R R_diff hκ₀
  obtain ⟨L, hL, htransport⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_overlap_pow_four_le (R_rep := J)
      κ₀ h₀ D Q R R_diff C hκ₀
  let U := L * ((B * 2) ^ 2 + 1)
  refine ⟨U, by dsimp only [U]; positivity, ?_⟩
  intro N M κ h t v q ρ rBar r u i j hκ hh ht hv hq0 hqρ hρQ hrr hrR hdiff hM hN
    hu hu0 hu1 hu2 hD hD₂ huD G_full X c hc E_old S G F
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
      (i j : J),
      κ₀ ≤ κ → |h| ≤ h₀ → t ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 →
      0 ≤ q → q ≤ ρ → ρ ≤ Q → rBar ≤ r → (r : ℝ) ≤ R → (r : ℝ) - rBar ≤ R_diff →
      M + 1 ≤ 10 * (N + 1) → 8 ≤ N + 1 → ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) →
      (∀ x, |deriv (deriv u) x| ≤ D) → -D ≤ u 0 →
      let G_full (s : ℝ) (d : Dis[N, M + 1]) :=
        (volume : Measure (ℝ^(N + 1))).tilted fun σ =>
          -shcherbinaTirozziCavityHamiltonian κ h r rBar s d.1 (fun _ => u) d.2.1 d.2.2 σ
      let X (σ : J → ℝ^(N + 1)) := ((N : ℝ) + 1)⁻¹ * ⟪σ i, σ j⟫
      let c := ∫ d, ∫ σ, X σ ∂(Measure.pi fun _ : J => G_full 1 d) ∂cavLaw[N, M + 1, r]
      |c| ≤ C →
      let E_old : AuxDis[N, M] → ℝ^(N + 1) → ℝ := fun w σ =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t w.1.1 (fun _ => u)
          (fun k => w.1.2.1 k.castSucc) w.1.2.2 σ
      let S (w : AuxDis[N, M]) (p : ℝ^(N + 1) × ℝ) :=
        Real.sqrt v * cfield[N, t, w.1.2.1, Fin.last M, p.1] +
          Real.sqrt (1 - v) * (Real.sqrt q * w.2 + Real.sqrt (ρ - q) * p.2)
      let G (w : AuxDis[N, M]) :=
        ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted
          fun p => E_old w p.1 + u (S w p)
      let F (σ : J → ℝ^(N + 1) × ℝ) :=
        ((N : ℝ) + 1)⁻¹ * ((∑ k : Fin N, (σ i).1 k.castSucc * (σ j).1 k.castSucc) +
          t * ((σ i).1 (Fin.last N) * (σ j).1 (Fin.last N))) - c
      (∀ w, MemLp F 4 (Measure.pi fun _ : J => G w)) ∧
      Integrable (fun w => ∫ σ, F σ ^ 4 ∂(Measure.pi fun _ : J => G w)) auxLaw[N, M, r] ∧
        (∫ w, ∫ σ, F σ ^ 4 ∂(Measure.pi fun _ : J => G w) ∂auxLaw[N, M, r]) ≤
        K / ((N : ℝ) + 1) ^ 2 := by
  obtain ⟨U, hU, hmoment⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_overlap_sub_one_pow_four_le (J := J)
      κ₀ h₀ D Q R R_diff C hκ₀
  obtain ⟨K, hK, hKκ, hlast⟩ :=
    exists_integral_exp_sq_shcherbinaTirozziAuxCavity_last_le κ₀ h₀ D R hκ₀
  let B : ℝ := 24 * K ^ 5
  refine ⟨8 * (U + B), by dsimp only [B]; positivity, ?_⟩
  intro N M κ h t v q ρ rBar r u i j hκ hh ht hv hq0 hqρ hρQ hrr hrR hdiff hM hN
    hu hu0 hu1 hu2 hD hD₂ huD G_full X c hc E_old S G F
  obtain ⟨hULp, hUi, hUb⟩ := hmoment N M κ h t v q ρ rBar r u i j hκ hh ht hv
    hq0 hqρ hρQ hrr hrR hdiff hM hN hu hu0 hu1 hu2 hD hD₂ huD hc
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
  let Z (σ : J → ℝ^(N + 1) × ℝ) := X (fun k => (σ k).1) - c
  let a := (t - 1) * n⁻¹
  let E (σ : J → ℝ^(N + 1) × ℝ) := a * Y σ
  have hF_eq (σ : J → ℝ^(N + 1) × ℝ) : F σ = Z σ + E σ := by
    dsimp only [F, Z, X, E, a, Y, n]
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
  refine ⟨fun w => ?_, hFi, ?_⟩
  · rw [hFn]
    exact (hULp w).add (hELp w)
  · refine (integral_mono hFi hdom ha).trans ?_
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add hUi hE_i]
    exact (mul_le_mul_of_nonneg_left (add_le_add hUb hE_b) (by norm_num)).trans_eq
      (by rw [← add_div, mul_div_assoc])


/-- The unmarked product of two truncated deviations and an observable is controlled
by the observable's second moment times the inverse system size. -/
theorem exists_integral_shcherbinaTirozziAuxCavity_abs_mul_truncated_overlap_mul_le
    {J : Type*} [Fintype J] (κ₀ h₀ D Q R R_diff C : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t v q ρ rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ)
      (i j k l : J),
      κ₀ ≤ κ → |h| ≤ h₀ → t ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 →
      0 ≤ q → q ≤ ρ → ρ ≤ Q → rBar ≤ r → (r : ℝ) ≤ R → (r : ℝ) - rBar ≤ R_diff →
      M + 1 ≤ 10 * (N + 1) → 8 ≤ N + 1 → ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) →
      (∀ x, |deriv (deriv u) x| ≤ D) → -D ≤ u 0 →
      let G_full (d : Dis[N, M + 1]) :=
        (volume : Measure (ℝ^(N + 1))).tilted fun σ =>
          -shcherbinaTirozziCavityHamiltonian κ h r rBar 1 d.1 (fun _ => u) d.2.1 d.2.2 σ
      let X (a b : J) (σ : J → ℝ^(N + 1)) := ((N : ℝ) + 1)⁻¹ * ⟪σ a, σ b⟫
      let c (a b : J) := ∫ d, ∫ σ, X a b σ ∂(Measure.pi fun _ : J => G_full d)
        ∂cavLaw[N, M + 1, r]
      |c i j| ≤ C → |c k l| ≤ C →
      let E_old : AuxDis[N, M] → ℝ^(N + 1) → ℝ := fun w σ =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t w.1.1 (fun _ => u)
          (fun a => w.1.2.1 a.castSucc) w.1.2.2 σ
      let S (w : AuxDis[N, M]) (p : ℝ^(N + 1) × ℝ) :=
        Real.sqrt v * cfield[N, t, w.1.2.1, Fin.last M, p.1] +
          Real.sqrt (1 - v) * (Real.sqrt q * w.2 + Real.sqrt (ρ - q) * p.2)
      let G (w : AuxDis[N, M]) :=
        ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted
          fun p => E_old w p.1 + u (S w p)
      let U (a b : J) (σ : J → ℝ^(N + 1) × ℝ) :=
        ((N : ℝ) + 1)⁻¹ * ((∑ x : Fin N, (σ a).1 x.castSucc * (σ b).1 x.castSucc) +
          t * ((σ a).1 (Fin.last N) * (σ b).1 (Fin.last N))) - c a b
      ∀ {F : (J → ℝ^(N + 1) × ℝ) → ℝ}, Measurable F →
      (∀ w, MemLp F 2 (Measure.pi fun _ : J => G w)) →
      Integrable (fun w => ∫ σ, F σ ^ 2 ∂(Measure.pi fun _ : J => G w)) auxLaw[N, M, r] →
      Integrable (fun w =>
        ∫ σ, |F σ * U i j σ * U k l σ| ∂(Measure.pi fun _ : J => G w)) auxLaw[N, M, r] ∧
      (∫ w, ∫ σ, |F σ * U i j σ * U k l σ| ∂(Measure.pi fun _ : J => G w) ∂auxLaw[N, M, r]) ≤
        K / ((N : ℝ) + 1) * Real.sqrt
          (∫ w, ∫ σ, F σ ^ 2 ∂(Measure.pi fun _ : J => G w) ∂auxLaw[N, M, r]) := by
  obtain ⟨K, hK, hmoment⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_truncated_overlap_sub_one_pow_four_le (J := J)
      κ₀ h₀ D Q R R_diff C hκ₀
  refine ⟨Real.sqrt K, Real.sqrt_pos.2 hK, ?_⟩
  intro N M κ h t v q ρ rBar r u i j k l hκ hh ht hv hq0 hqρ hρQ hrr hrR hdiff hM hN
    hu hu0 hu1 hu2 hD hD₂ huD G_full X c hc₁ hc₂ E_old S G U F hF hFLp hFi
  have hargs := fun a b => hmoment N M κ h t v q ρ rBar r u a b hκ hh ht hv
    hq0 hqρ hρQ hrr hrR hdiff hM hN hu hu0 hu1 hu2 hD hD₂ huD
  obtain ⟨hULp, hUi, hUb⟩ := hargs i j hc₁
  obtain ⟨hVLp, hVi, hVb⟩ := hargs k l hc₂
  have hκpos := hκ₀.trans_le hκ
  have hstate := shcherbinaTirozziAuxCavity_state_properties
    (R_rep := J) (N := N) (M := M) (h := h) (r := r) (v := v) (q := q) (ρ := ρ)
    hκpos hrr ht.1 ht.2 hu1.continuous.measurable hu0
    (show (κ⁻¹ + 1)⁻¹ < κ from inv_lt_of_inv_lt₀ hκpos (by linarith))
  have hcoord (a : J) (x : Fin (N + 1)) :
      Measurable (fun σ : J → ℝ^(N + 1) × ℝ => (σ a).1 x) :=
    (PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) x).measurable.comp
      (measurable_fst.comp (measurable_pi_apply a))
  have hUm (a b : J) : Measurable (U a b) := by
    have hlast := ((hcoord a (Fin.last N)).mul (hcoord b (Fin.last N))).const_mul t
    have hsum := Finset.measurable_sum Finset.univ
      fun (x : Fin N) _ => (hcoord a x.castSucc).mul (hcoord b x.castSucc)
    exact ((hsum.add hlast).const_mul _).sub_const _
  let τ (w : AuxDis[N, M]) := Measure.pi fun _ : J => G w
  have hFm : Measurable (fun σ => |F σ * U i j σ * U k l σ|) :=
    continuous_abs.measurable.comp ((hF.mul (hUm i j)).mul (hUm k l))
  have hprod := integral_integral_abs_mul_mul_le_of_memLp (μ := τ)
    (F := fun _ => F) (U := fun _ => U i j) (V := fun _ => U k l)
    hFLp hULp hVLp
    (hstate.2.2 _ (((hUm i j).mul (hUm k l)).pow_const 2)).aestronglyMeasurable
    (hstate.2.2 _ hFm).aestronglyMeasurable hFi hUi hVi
  let n : ℝ := (N : ℝ) + 1
  have hn : 0 < n := by dsimp only [n]; positivity
  have hb : 0 ≤ K / n ^ 2 := by positivity
  refine ⟨hprod.1, hprod.2.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul (Real.sqrt_le_sqrt hUb) (Real.sqrt_le_sqrt hVb) (by positivity) (by positivity)))
    (by positivity)).trans_eq ?_
  rw [← sq, Real.sq_sqrt hb, Real.sqrt_div hK.le, Real.sqrt_sq hn.le, mul_comm]

/-- Along the auxiliary path, a centered overlap times two last spins has second moment
of order the inverse system size. Here the overlap is centered at its mean at time one
on the cavity path. -/
theorem exists_integral_shcherbinaTirozziAuxCavity_overlap_sub_one_mul_last_pair_sq_le
    {J : Type*} [Fintype J] (κ₀ h₀ D Q R R_diff C : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t v q ρ rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ)
      (a b i j : J),
      κ₀ ≤ κ → |h| ≤ h₀ → t ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 →
      0 ≤ q → q ≤ ρ → ρ ≤ Q → rBar ≤ r → (r : ℝ) ≤ R → (r : ℝ) - rBar ≤ R_diff →
      M + 1 ≤ 10 * (N + 1) → 8 ≤ N + 1 → ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) →
      (∀ x, |deriv (deriv u) x| ≤ D) → -D ≤ u 0 →
      let G_full (s : ℝ) (d : Dis[N, M + 1]) :=
        (volume : Measure (ℝ^(N + 1))).tilted fun σ =>
          -shcherbinaTirozziCavityHamiltonian κ h r rBar s d.1 (fun _ => u) d.2.1 d.2.2 σ
      let X (σ : J → ℝ^(N + 1)) := ((N : ℝ) + 1)⁻¹ * ⟪σ i, σ j⟫
      let c := ∫ d, ∫ σ, X σ ∂(Measure.pi fun _ : J => G_full 1 d) ∂cavLaw[N, M + 1, r]
      |c| ≤ C →
      let E_old : AuxDis[N, M] → ℝ^(N + 1) → ℝ := fun w σ =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t w.1.1 (fun _ => u)
          (fun k => w.1.2.1 k.castSucc) w.1.2.2 σ
      let S (w : AuxDis[N, M]) (p : ℝ^(N + 1) × ℝ) :=
        Real.sqrt v * cfield[N, t, w.1.2.1, Fin.last M, p.1] +
          Real.sqrt (1 - v) * (Real.sqrt q * w.2 + Real.sqrt (ρ - q) * p.2)
      let G (w : AuxDis[N, M]) :=
        ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted
          fun p => E_old w p.1 + u (S w p)
      let F (σ : J → ℝ^(N + 1) × ℝ) := X (fun k => (σ k).1) - c
      let Y (σ : J → ℝ^(N + 1) × ℝ) := (σ a).1 (Fin.last N) * (σ b).1 (Fin.last N)
      Integrable (fun w => ∫ σ, (F σ * Y σ) ^ 2 ∂(Measure.pi fun _ : J => G w))
        auxLaw[N, M, r] ∧
        (∫ w, ∫ σ, (F σ * Y σ) ^ 2 ∂(Measure.pi fun _ : J => G w) ∂auxLaw[N, M, r]) ≤
        K / ((N : ℝ) + 1) := by
  obtain ⟨U, hU, hmoment⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_overlap_sub_one_pow_four_le (J := J)
      κ₀ h₀ D Q R R_diff C hκ₀
  obtain ⟨K, hK, hprod⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_mul_last_pair_sq_le κ₀ h₀ D R hκ₀
  refine ⟨K * Real.sqrt U, mul_pos hK (Real.sqrt_pos.2 hU), ?_⟩
  intro N M κ h t v q ρ rBar r u a b i j hκ hh ht hv hq0 hqρ hρQ hrr hrR hdiff hM hN
    hu hu0 hu1 hu2 hD hD₂ huD G_full X c hc E_old S G F Y
  let n : ℝ := (N : ℝ) + 1
  have hpos : 0 < n := by dsimp only [n]; positivity
  have hf (k : J) : Measurable fun σ : J → ℝ^(N + 1) × ℝ => (σ k).1 :=
    measurable_fst.comp (measurable_pi_apply k)
  have hFm : Measurable F := (((hf i).inner (hf j)).const_mul _).sub_const _
  obtain ⟨hFLp, hFi, hFour⟩ := hmoment N M κ h t v q ρ rBar r u i j hκ hh ht hv
    hq0 hqρ hρQ hrr hrR hdiff hM hN hu hu0 hu1 hu2 hD hD₂ huD hc
  obtain ⟨hi, hb⟩ := hprod N M κ h t v q ρ rBar r u D a b hκ hh ht hv hrr hrR
    (Nat.le_succ M |>.trans hM) hu hu0 hu1 hu2 hD hD₂ hFm hFLp hFi
  exact ⟨hi, hb.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hFour) hK.le).trans_eq (by
    rw [Real.sqrt_div hU.le, Real.sqrt_sq hpos.le, mul_div_assoc]))⟩

/-- The centered overlap changes by order `1/(N+1)` along the cavity path at the
replica-symmetric parameters, for a system with at least one constraint and eight spins. -/
private theorem exists_abs_shcherbinaTirozziCavity_overlap_sub_one_le_div_of_rs
    {J : Type} [Fintype J] [LinearOrder J] (κ₀ h₀ D Q : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t q ρ : ℝ) (u : ℝ → ℝ) (i j : J),
      κ₀ ≤ κ → |h| ≤ h₀ → t ∈ Icc (0 : ℝ) 1 → 0 ≤ q → q ≤ ρ → ρ ≤ Q →
      M + 1 ≤ 10 * (N + 1) → 8 ≤ N + 1 →
      ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → -D ≤ u 0 →
      Differentiable ℝ u → Differentiable ℝ (deriv u) →
      Differentiable ℝ (deriv (deriv u)) → Differentiable ℝ (deriv (deriv (deriv u))) →
      (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D) →
      (∀ x, |deriv (deriv (deriv u)) x| ≤ D) →
      (∀ x, |deriv (deriv (deriv (deriv u))) x| ≤ D) →
      let α : ℝ := ((M : ℝ) + 1) / ((N : ℝ) + 1)
      let r := shcherbinaTirozziR u α q (Real.sqrt (ρ - q))
      let rBar := shcherbinaTirozziRBar u α q (Real.sqrt (ρ - q))
      let P := cavLaw[N, M + 1, r.toNNReal]
      let G (s : ℝ) (d : Dis[N, M + 1]) :=
        (volume : Measure (ℝ^(N + 1))).tilted fun x =>
          -shcherbinaTirozziCavityHamiltonian κ h r.toNNReal rBar s d.1 (fun _ => u) d.2.1 d.2.2 x
      let X (σ : J → ℝ^(N + 1)) := ((N : ℝ) + 1)⁻¹ * ⟪σ i, σ j⟫
      (∫ d, ∫ p : Fin 2 → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪p 0, p 1⟫
        ∂(Measure.pi fun _ : Fin 2 => G 1 d) ∂P) = q →
      (∫ d, ∫ x : ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂(G 1 d) ∂P) = ρ →
      |(∫ d, ∫ σ, X σ ∂(Measure.pi fun _ : J => G t d) ∂P) -
        ∫ d, ∫ σ, X σ ∂(Measure.pi fun _ : J => G 1 d) ∂P| ≤ K / ((N : ℝ) + 1) := by
  let R := 10 * D ^ 2
  let Rdiff := 10 * (|D| + 2 * D ^ 2)
  obtain ⟨K₁, hK₁, hprod⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_overlap_sub_one_mul_last_pair_sq_le
      (J := Option (Option J)) κ₀ h₀ D Q R Rdiff Q hκ₀
  obtain ⟨K₂, hK₂, hmoment⟩ :=
    exists_integral_shcherbinaTirozziCavity_overlap_sub_one_pow_le κ₀ h₀ D R Rdiff hκ₀
  obtain ⟨K₃, hK₃, hcancel⟩ :=
    exists_hasDerivAt_shcherbinaTirozziCavity_abs_le_of_mul_last_sq_le (R_rep := J)
      κ₀ h₀ D Q R Rdiff hκ₀
  let K := K₃ * Real.sqrt K₁ * (2 * Real.sqrt K₂ + 1)
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  intro N M κ h t q ρ u i j hκ hh ht hq0 hqρ hρQ hM hN hconc hu0 huD
    hu1 hu2 hu3 hu4 hD₁ hD₂ hD₃ hD₄ α r rBar P G X hq hρ
  let n : ℝ := (N : ℝ) + 1
  have hn : 1 ≤ n := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  have hα : 0 ≤ α := by dsimp only [α]; positivity
  have hα10 : α ≤ 10 := by
    dsimp only [α]
    rw [div_le_iff₀ hn0]
    dsimp only [n]
    exact_mod_cast hM
  obtain ⟨hr0, hrR, hrr, hdiff⟩ := shcherbinaTirozzi_rsParameters_uniform_bounds
    hconc hu1 hu2 hD₁ hD₂ hα hα10 q (Real.sqrt (ρ - q))
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD₁ 0)
  have hdiff' : r - rBar ≤ Rdiff := by simpa only [Rdiff, abs_of_nonneg hD0] using hdiff
  have hcoe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr0
  have hrr' : rBar ≤ (r.toNNReal : ℝ) := hcoe.symm ▸ hrr
  have hrR' : (r.toNNReal : ℝ) ≤ R := hcoe.symm ▸ hrR
  have hdiff'' : (r.toNNReal : ℝ) - rBar ≤ Rdiff := hcoe.symm ▸ hdiff'
  have hκpos := hκ₀.trans_le hκ
  have hum := hu1.continuous.measurable
  have hprob (s : ℝ) (hs : s ≤ 1) (d : Dis[N, M + 1]) : IsProbabilityMeasure (G s d) :=
    isProbabilityMeasure_shcherbinaTirozziCavityGibbs hκpos hrr' hs (fun _ => hum) (fun _ => hu0)
      d.2.1 d.2.2
  let c := ∫ d, ∫ σ, X σ ∂(Measure.pi fun _ : J => G 1 d) ∂P
  let f (σ : J → ℝ^(N + 1)) := X σ - c
  have hXm : Measurable X :=
    ((measurable_pi_apply i).inner (measurable_pi_apply j)).const_mul _
  have hfm : Measurable f := hXm.sub_const _
  have hXb (σ : J → ℝ^(N + 1)) : |X σ| ≤ |n⁻¹| * ∏ l, (1 + ‖σ l‖) ^ 2 := by
    simpa only [sub_zero, abs_zero, add_zero] using
      abs_scaled_inner_sub_le_prod_one_add_norm
        (X := fun x : ℝ^(N + 1) => x) (fun _ => le_rfl) n⁻¹ 0 i j σ
  have hfb (σ : J → ℝ^(N + 1)) : |f σ| ≤ (|n⁻¹| + |c|) * ∏ l, (1 + ‖σ l‖) ^ 2 :=
    abs_scaled_inner_sub_le_prod_one_add_norm
      (X := fun x : ℝ^(N + 1) => x) (fun _ => le_rfl) n⁻¹ c i j σ
  have hc : |c| ≤ Q := by
    by_cases hij : i = j
    · have e (d : Dis[N, M + 1]) :
          (∫ σ, X σ ∂(Measure.pi fun _ : J => G 1 d)) =
            ∫ x, n⁻¹ * ‖x‖ ^ 2 ∂G 1 d := by
        simpa only [X, ← hij, real_inner_self_eq_norm_sq] using
          integral_pi_eval (G 1 d) i (fun x : ℝ^(N + 1) => n⁻¹ * ‖x‖ ^ 2)
            ((measurable_norm.pow_const 2).const_mul _).aestronglyMeasurable
      have ec : c = ρ := (integral_congr_ae (ae_of_all _ e)).trans hρ
      rw [ec, abs_of_nonneg (hq0.trans hqρ)]
      exact hρQ
    · have e (d : Dis[N, M + 1]) :
          (∫ σ, X σ ∂(Measure.pi fun _ : J => G 1 d)) =
            ∫ p : Fin 2 → ℝ^(N + 1), n⁻¹ * ⟪p 0, p 1⟫
              ∂(Measure.pi fun _ : Fin 2 => G 1 d) := by
        let B (x y : ℝ^(N + 1)) : ℝ := n⁻¹ * ⟪x, y⟫
        have hB : Measurable fun p : ℝ^(N + 1) × ℝ^(N + 1) => B p.1 p.2 :=
          (measurable_fst.inner measurable_snd).const_mul _
        exact (integral_pi_pair_eq_prod (G 1 d) hij B hB).trans
          (integral_pi_pair_eq_prod (G 1 d) (show (0 : Fin 2) ≠ 1 by decide) B hB).symm
      have ec : c = q := (integral_congr_ae (ae_of_all _ e)).trans hq
      rw [ec, abs_of_nonneg hq0]
      exact hqρ.trans hρQ
  have hShift (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      (∫ d, ∫ σ, f σ ∂(Measure.pi fun _ : J => G s d) ∂P) =
        (∫ d, ∫ σ, X σ ∂(Measure.pi fun _ : J => G s d) ∂P) - c := by
    have hpt (d : Dis[N, M + 1]) :
        (∫ σ, f σ ∂(Measure.pi fun _ : J => G s d)) =
          (∫ σ, X σ ∂(Measure.pi fun _ : J => G s d)) - c := by
      have := hprob s hs.2 d
      have hXi : Integrable X (Measure.pi fun _ : J => G s d) :=
        integrable_pi_tilted_of_confining hκpos
          (measurable_shcherbinaTirozziCavityHamiltonian_apply κ h r.toNNReal rBar s d.1
            (fun _ => hum) d.2.1 d.2.2).neg.aestronglyMeasurable
          (fun x => by
            rw [zero_add]
            exact neg_shcherbinaTirozziCavityHamiltonian_le κ h d.1 hrr' hs.1 hs.2 (fun _ => hu0)
              d.2.1 d.2.2 x)
          hXm.aestronglyMeasurable hXb
      exact integral_sub_const_of_isProbabilityMeasure (Measure.pi fun _ : J => G s d) X c hXi
    have hi : Integrable (fun d => ∫ σ, X σ ∂(Measure.pi fun _ : J => G s d)) P :=
      integrable_integral_pi_shcherbinaTirozziCavity (h := h) hκpos r.toNNReal hrr' hs
        hu0 hu1 hD₁ (fun _ => hXb) (hXm.comp measurable_snd)
    simp_rw [hpt]
    exact integral_sub_const_of_isProbabilityMeasure P
      (fun d => ∫ σ, X σ ∂(Measure.pi fun _ : J => G s d)) c hi
  let Ψ (s : ℝ) := ∫ d, ∫ σ, f σ ∂(Measure.pi fun _ : J => G s d) ∂P
  have hcont : ContinuousOn Ψ (Icc 0 1) :=
    continuousOn_integral_integral_pi_shcherbinaTirozziCavity (h := h) hκpos r.toNNReal
      hrr' hu0 hu1 hD₁ hfm hfb
  have hder (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      ∃ z, HasDerivAt Ψ z s ∧ |z| ≤ K / n := by
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    let A := Real.sqrt (K₁ / n)
    let E (w : AuxDis[N, M]) (σ : ℝ^(N + 1)) :=
      -shcherbinaTirozziCavityHamiltonian κ h r.toNNReal rBar s w.1.1 (fun _ => u)
        (fun k => w.1.2.1 k.castSucc) w.1.2.2 σ
    let H (v : ℝ) (w : AuxDis[N, M]) :=
      ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted
        fun p => E w p.1 + u (Real.sqrt v * cfield[N, s, w.1.2.1, Fin.last M, p.1] +
          Real.sqrt (1 - v) * (Real.sqrt q * w.2 + Real.sqrt (ρ - q) * p.2))
    let Y (a b : Option (Option J)) (σ : Option (Option J) → ℝ^(N + 1) × ℝ) :=
      (f (fun l => (σ (some (some l))).1) *
        ((σ a).1 (Fin.last N) * (σ b).1 (Fin.last N))) ^ 2
    let paux := auxLaw[N, M, r.toNNReal]
    let ν₂ (a b : Option (Option J)) (v : ℝ) (w : AuxDis[N, M]) :=
      ∫ σ, Y a b σ ∂(Measure.pi fun _ : Option (Option J) => H v w)
    have h₂ (a b : Option (Option J)) (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) :
        Integrable (ν₂ a b v) paux ∧ ∫ w, ν₂ a b v w ∂paux ≤ A ^ 2 := by
      have hc' :
          (∫ d, ∫ σ : Option (Option J) → ℝ^(N + 1),
            n⁻¹ * ⟪σ (some (some i)), σ (some (some j))⟫
              ∂(Measure.pi fun _ : Option (Option J) => G 1 d) ∂P) = c :=
        integral_congr_ae (ae_of_all _ fun d => by
          have := hprob 1 le_rfl d
          exact integral_pi_comp_injective (G 1 d) (Option.some_injective _ |>.comp
            (Option.some_injective _)) X hXm.aestronglyMeasurable)
      have h := hprod N M κ h s v q ρ rBar r.toNNReal u a b (some (some i))
        (some (some j)) hκ hh hs' ⟨hv.1.le, hv.2.le⟩ hq0 hqρ hρQ hrr' hrR' hdiff''
        hM hN hconc hu0 hu1 hu2 hD₁ hD₂ huD
      dsimp only at h
      rw [hc'] at h
      simpa only [A, Real.sq_sqrt (by positivity : 0 ≤ K₁ / n)] using h hc
    let Y₁ (a : Option J) (σ : Option J → ℝ^(N + 1) × ℝ) :=
      (f (fun l => (σ (some l)).1) * (σ a).1 (Fin.last N) ^ 2) ^ 2
    let ν₁ (a : Option J) (v : ℝ) (w : AuxDis[N, M]) :=
      ∫ σ, Y₁ a σ ∂(Measure.pi fun _ : Option J => H v w)
    have h₁ (a : Option J) (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) :
        Integrable (ν₁ a v) paux ∧ ∫ w, ν₁ a v w ∂paux ≤ A ^ 2 := by
      have hp (w : AuxDis[N, M]) : IsProbabilityMeasure (H v w) :=
        (shcherbinaTirozziAuxCavity_state_properties (R_rep := Option J)
          (N := N) (M := M) (h := h) (r := r.toNNReal) (q := q) (ρ := ρ) (v := v)
          hκpos hrr' hs.1.le hs.2.le hum hu0
          (show (κ⁻¹ + 1)⁻¹ < κ from inv_lt_of_inv_lt₀ hκpos (by linarith))).1 w
      have hm : Measurable (Y₁ a) := by
        have hspin : Measurable fun σ : Option J → ℝ^(N + 1) × ℝ =>
            fun l : J => (σ (some l)).1 :=
          Measurable.of_eval fun l => measurable_fst.comp (measurable_pi_apply (some l))
        have hlast : Measurable fun σ : Option J → ℝ^(N + 1) × ℝ =>
            (σ a).1 (Fin.last N) :=
          ((PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) (Fin.last N)).measurable).comp
            (measurable_fst.comp (measurable_pi_apply a))
        exact ((hfm.comp hspin).mul (hlast.pow_const 2)).pow_const 2
      have e : ν₂ (some a) (some a) v = ν₁ a v := by
        funext w
        have := hp w
        simpa only [ν₂, Y, ν₁, Y₁, pow_two] using
          integral_pi_comp_injective (H v w) (Option.some_injective _) (Y₁ a)
            hm.aestronglyMeasurable
      simpa only [e] using h₂ (some a) (some a) v hv
    obtain ⟨z, hz, hb⟩ := hcancel N M κ h s q ρ u hκ hh hs.1 hs.2 hq0 hqρ hρQ
      (Nat.le_succ M |>.trans hM) hconc hu0 hu1 hu2 hu3 hu4 hD₁ hD₂ hD₃ hD₄ huD
        hfm hfb (show 0 ≤ A from Real.sqrt_nonneg _) hrR hdiff' h₁ h₂
    have hm_q := (hmoment (0 : Fin 2) 1 N (M + 1) 1 κ h s rBar r.toNNReal u hκ hh hs'
      hrr' hrR' hdiff'' hM (by omega) hconc hu0 huD hu1 hu2 hD₁ hD₂).2
    dsimp only at hm_q
    rw [hq] at hm_q
    have hm_ρ := (hmoment (0 : Fin 1) 0 N (M + 1) 1 κ h s rBar r.toNNReal u hκ hh hs'
      hrr' hrR' hdiff'' hM (by omega) hconc hu0 huD hu1 hu2 hD₁ hD₂).2
    have hmarg (v : ℝ) (hv : v ≤ 1) (g : ℝ → ℝ) (hg : Measurable g) :
        (∫ d, ∫ σ : Fin 1 → ℝ^(N + 1), g (n⁻¹ * ⟪σ 0, σ 0⟫)
            ∂(Measure.pi fun _ : Fin 1 => G v d) ∂P) =
          ∫ d, ∫ x, g (n⁻¹ * ‖x‖ ^ 2) ∂G v d ∂P :=
      integral_congr_ae (ae_of_all _ fun d => by
        simpa only [real_inner_self_eq_norm_sq] using
          integral_pi_eval (G v d) (0 : Fin 1) (fun x : ℝ^(N + 1) => g (n⁻¹ * ‖x‖ ^ 2))
            (hg.comp ((measurable_norm.pow_const 2).const_mul _)).aestronglyMeasurable)
    dsimp only at hm_ρ
    have he := hmarg 1 le_rfl id measurable_id
    simp only [id_eq] at he
    rw [he, hρ] at hm_ρ
    simp only [Nat.reduceMul] at hm_ρ
    rw [hmarg s hs.2.le (fun x => (x - ρ) ^ 2) ((measurable_id.sub_const _).pow_const 2)] at hm_ρ
    have hS := Real.sqrt_le_sqrt hm_q
    have hT := Real.sqrt_le_sqrt hm_ρ
    simp only [Nat.cast_one, mul_one, pow_one] at hS hT
    have hroot : Real.sqrt (K₂ / n) = Real.sqrt K₂ / Real.sqrt n := Real.sqrt_div hK₂.le _
    have hsmall : n⁻¹ ≤ (Real.sqrt n)⁻¹ := by
      apply inv_anti₀ (Real.sqrt_pos.2 hn0)
      exact (Real.sqrt_le_sqrt (le_mul_of_one_le_right hn0.le hn)).trans_eq (by
        rw [← pow_two, Real.sqrt_sq hn0.le])
    have hterm : Real.sqrt (∫ d, ∫ p : Fin 2 → ℝ^(N + 1), (n⁻¹ * ⟪p 0, p 1⟫ - q) ^ 2
          ∂(Measure.pi fun _ : Fin 2 => G s d) ∂P) +
        Real.sqrt (∫ d, ∫ x, (n⁻¹ * ‖x‖ ^ 2 - ρ) ^ 2 ∂G s d ∂P) + n⁻¹ ≤
          (2 * Real.sqrt K₂ + 1) / Real.sqrt n := by
      change _ ≤ _ at hS hT
      rw [hroot] at hS hT
      rw [add_div, two_mul, add_div, one_div]
      exact add_le_add (add_le_add hS hT) hsmall
    have ha : A = Real.sqrt K₁ / Real.sqrt n := Real.sqrt_div hK₁.le _
    refine ⟨z, hz, hb.trans ?_⟩
    refine (mul_le_mul_of_nonneg_left hterm (by positivity : 0 ≤ K₃ * A)).trans_eq ?_
    calc
      _ = K / (Real.sqrt n) ^ 2 := by
        dsimp only [K]
        rw [ha]
        simp only [div_eq_mul_inv]
        ring
      _ = _ := by rw [Real.sq_sqrt hn0.le]
  have hv := norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo hcont hder
    (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩) ht
  have hzero : Ψ 1 = 0 := (hShift 1 ⟨zero_le_one, le_rfl⟩).trans (sub_self c)
  have htime : |t - 1| ≤ 1 := by rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]; linarith [ht.1]
  rw [hzero, sub_zero] at hv
  change |(∫ d, ∫ σ, f σ ∂(Measure.pi fun _ : J => G t d) ∂P)| ≤ _ at hv
  rw [hShift t ht] at hv
  exact hv.trans (mul_le_of_le_one_right (by positivity) htime)

/-- Without constraints, the zero-variance cavity field vanishes and the averaged state
is independent of time. The coupling law may be any s-finite measure. -/
private theorem integral_apply_shcherbinaTirozziCavity_eq_of_no_constraints
    {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (κ h t : ℝ) (u : ℝ → ℝ)
    (P : Measure ((Fin 0 → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) [SFinite P]
    (F : Measure (ℝ^(N + 1)) → E) :
    let μ := (gaussianReal 0 0).prod P
    let G (s : ℝ) (d : Dis[N, 0]) :=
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
      let Gc (s : ℝ) (d : Dis[N, M]) :=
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
  obtain ⟨K₁, hK₁, hdiag⟩ := exists_abs_shcherbinaTirozziCavity_overlap_sub_one_le_div_of_rs
    (J := Fin 1) κ₀ h₀ D Q hκ₀
  obtain ⟨K₂, hK₂, hoff⟩ := exists_abs_shcherbinaTirozziCavity_overlap_sub_one_le_div_of_rs
    (J := Fin 2) κ₀ h₀ D Q hκ₀
  let K := 3 * K₀ + K₁ + K₂
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  intro N M κ h t u hκ hh ht hM hconc hu0 huD hu hD P G ρ q r rBar Gc
  let n : ℝ := (N : ℝ) + 1
  have hn0 : 0 < n := by dsimp only [n]; positivity
  have hu1 : Differentiable ℝ u := by
    simpa only [iteratedDeriv_zero] using hu 0 (by omega)
  have hu2 : Differentiable ℝ (deriv u) := by
    simpa only [iteratedDeriv_one] using hu 1 (by omega)
  have hu3 : Differentiable ℝ (deriv (deriv u)) := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hu 2 (by omega)
  have hu4 : Differentiable ℝ (deriv (deriv (deriv u))) := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hu 3 (by omega)
  have hD₁ : ∀ x, |deriv u x| ≤ D := by
    simpa only [iteratedDeriv_one] using hD 1 le_rfl (by omega)
  have hD₂ : ∀ x, |deriv (deriv u) x| ≤ D := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hD 2 (by omega) (by omega)
  have hD₃ : ∀ x, |deriv (deriv (deriv u)) x| ≤ D := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hD 3 (by omega) (by omega)
  have hD₄ : ∀ x, |deriv (deriv (deriv (deriv u))) x| ≤ D := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hD 4 (by omega) le_rfl
  have hgrow := neg_mul_one_add_abs_le_of_abs_deriv_le hu1 hD₁ huD
  obtain ⟨hq0, hqρ, hρQ, hr0, -, hrr, -⟩ :=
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
    let α := ((M : ℝ) + 1) / n
    let r' := shcherbinaTirozziR u α q (Real.sqrt (ρ - q))
    let rBar' := shcherbinaTirozziRBar u α q (Real.sqrt (ρ - q))
    have er : r = r' := by dsimp only [r, r', α]; rw [Nat.cast_succ]
    have eBar : rBar = rBar' := by dsimp only [rBar, rBar', α]; rw [Nat.cast_succ]
    let G' (s : ℝ) (d : Dis[N, M + 1]) :=
      (volume : Measure (ℝ^(N + 1))).tilted fun x =>
        -shcherbinaTirozziCavityHamiltonian κ h r'.toNNReal rBar' s d.1 (fun _ => u) d.2.1 d.2.2 x
    let μ' := cavLaw[N, M + 1, r'.toNNReal]
    have eg : Gc = G' := by dsimp only [Gc, G']; rw [er, eBar]
    have eμ : μ = μ' := by dsimp only [μ, μ']; rw [er]
    have hq₁ : (∫ d, ∫ p : Fin 2 → ℝ^(N + 1), n⁻¹ * ⟪p 0, p 1⟫
        ∂(Measure.pi fun _ : Fin 2 => G' 1 d) ∂μ') = q := by
      simpa only [mq, eg, eμ] using hq1
    have hρ₁ : (∫ d, ∫ x, n⁻¹ * ‖x‖ ^ 2 ∂G' 1 d ∂μ') = ρ := by
      simpa only [mρ, eg, eμ] using hρ1
    have hdiag' := hdiag N M κ h t q ρ u 0 0 hκ hh ht hq0 hqρ hρQ hM hN hconc hu0 huD
      hu1 hu2 hu3 hu4 hD₁ hD₂ hD₃ hD₄ hq₁ hρ₁
    have hoff' := hoff N M κ h t q ρ u 0 1 hκ hh ht hq0 hqρ hρQ hM hN hconc hu0 huD
      hu1 hu2 hu3 hu4 hD₁ hD₂ hD₃ hD₄ hq₁ hρ₁
    have hqd : |mq t - mq 1| ≤ K₂ / n := by
      rw [show mq = fun s => ∫ d, ∫ p : Fin 2 → ℝ^(N + 1), n⁻¹ * ⟪p 0, p 1⟫
        ∂(Measure.pi fun _ : Fin 2 => G' s d) ∂μ' by simp only [mq, eg, eμ]]
      exact hoff'
    have hρd : |mρ t - mρ 1| ≤ K₁ / n := by
      have hrr' : rBar ≤ (r.toNNReal : ℝ) := by rwa [Real.coe_toNNReal r hr0]
      have he (s : ℝ) (hs : s ≤ 1) :
          (∫ d, ∫ p : Fin 1 → ℝ^(N + 1), n⁻¹ * ⟪p 0, p 0⟫
            ∂(Measure.pi fun _ : Fin 1 => Gc s d) ∂μ) = mρ s :=
        integral_congr_ae (ae_of_all _ fun d => by
          have : IsProbabilityMeasure (Gc s d) :=
            isProbabilityMeasure_shcherbinaTirozziCavityGibbs hκpos hrr' hs (fun _ => hum)
              (fun _ => hu0) d.2.1 d.2.2
          simpa only [real_inner_self_eq_norm_sq] using
            integral_pi_eval (Gc s d) (0 : Fin 1) (fun x : ℝ^(N + 1) => n⁻¹ * ‖x‖ ^ 2)
              ((measurable_norm.pow_const 2).const_mul _).aestronglyMeasurable)
      rw [← he t ht.2, ← he 1 le_rfl]
      rw [eg, eμ]
      exact hdiag'
    exact ⟨hρd.trans (div_le_div_of_nonneg_right (by dsimp only [K]; linarith) hn0.le),
      hqd.trans (div_le_div_of_nonneg_right (by dsimp only [K]; linarith) hn0.le)⟩

end SpinGlasses

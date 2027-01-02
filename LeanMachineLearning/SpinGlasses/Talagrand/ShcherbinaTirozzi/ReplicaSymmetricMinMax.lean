/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothingVariances

import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.FreeEnergyExpansion

import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.PathMinimax
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.ConstraintPotential
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.Convexity
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.OverlapNotation

/-!
# The minimax formula for the free energy with one potential for each constraint

If the number of constraints is at most `a N` with `a < 2`, then the mean free energy is, up to
`K / √N`, the value `sup_ρ inf_q` of the replica-symmetric functional. The constant `K` does not
depend on the potentials, so every constraint may have its own threshold. From load one on, the
potentials must be bounded below on `[0, ∞)`.

This is a case of `exists_free_energy_minimax_bounds_of_load_lt_two`, which needs two derivatives
only.

The file also has two properties of the functional. On a line of constant `ρ`, the derivative in `q`
is `g(q) / (2 (ρ - q)²)` with a function `g` that has slope at least `1 - a`. On a ray
`√q = c (ρ - q)`, the functional is the sum of a concave function and `(1 - a) / 2 * log (ρ - q)`.

## Main declarations

* `SpinGlasses.concaveOn_rsFunctional_ray_sub_log` and `SpinGlasses.rsFunctional_line`: the
  functional on rays and on lines.
* `SpinGlasses.exists_free_energy_minimax_bounds`: the minimax formula.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses, Volume I*, Section 3.3.
* A. Y. Chen, A. El Alaoui, *How abundant are good interpolators?*, arXiv:2606.06469.
-/

public section

open MeasureTheory ProbabilityTheory Module Set Filter
open scoped RealInnerProductSpace Real Topology SpinGlasses.DisorderNotation

namespace SpinGlasses

open scoped ConstraintOverlaps

/-- The derivative of the free energy of one constraint along a curve in the quadrant of the two
variances. -/
theorem IsConstraintPotential.hasDerivAt_log_gaussian_average {D : ℝ} {u : ℝ → ℝ}
    (hu : IsConstraintPotential D u) {q v : ℝ → ℝ} {q' v' t : ℝ} (hq : HasDerivAt q q' t)
    (hv : HasDerivAt v v' t) (hq0 : ∀ᶠ s in 𝓝 t, 0 ≤ q s) (hv0 : ∀ᶠ s in 𝓝 t, 0 ≤ v s) :
    HasDerivAt (fun s => rowFree[u, (q s), (v s)])
      (v' / 2 * rowRBar[u, (q t), (v t)] +
        q' / 2 * (rowRBar[u, (q t), (v t)] - rowR[u, (q t), (v t)])) t := by
  obtain ⟨K, -, hK⟩ := IsConstraintPotential.exists_abs_log_gaussian_average_expansion_le D
  set r := rowR[u, (q t), (v t)]
  set rB := rowRBar[u, (q t), (v t)]
  have hE : HasDerivAt (fun s => rowFree[u, (q s), (v s)] - rowFree[u, (q t), (v t)] -
      ((v s - v t) / 2 * rB + (q s - q t) / 2 * (rB - r))) 0 t := by
    rw [hasDerivAt_iff_isLittleO]
    simp only [sub_self, zero_div, zero_mul, add_zero, sub_zero, smul_zero]
    have hO : (fun s => |q s - q t| + |v s - v t|) =O[𝓝 t] fun s => s - t :=
      hq.isBigO_sub.norm_left.add hv.isBigO_sub.norm_left
    have ho : (fun s => s - t) =o[𝓝 t] fun _ => (1 : ℝ) := by
      rw [Asymptotics.isLittleO_one_iff]
      simpa using (continuous_sub_right t).tendsto t
    have h2 : (fun s => (|q s - q t| + |v s - v t|) ^ 2) =o[𝓝 t] fun s => s - t := by
      simpa only [pow_two, mul_one] using hO.mul_isLittleO (hO.trans_isLittleO ho)
    refine Asymptotics.IsBigO.trans_isLittleO (.of_bound K ?_) h2
    filter_upwards [hq0, hv0] with s hs hs'
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (hK u hu _ _ _ _ hq0.self_of_nhds hs hv0.self_of_nhds hs').1
  have hl := (((hv.sub_const (v t)).div_const 2).mul_const rB).add
    (((hq.sub_const (q t)).div_const 2).mul_const (rB - r))
  refine (((hE.add hl).add_const rowFree[u, (q t), (v t)]).congr_deriv
    (zero_add _)).congr_of_eventuallyEq (.of_forall fun s => ?_)
  simp only [Pi.add_apply]
  ring

/-- The gradient of the replica-symmetric functional in the variables `q` and `v = ρ - q`, along a
curve. -/
theorem hasDerivAt_shcherbinaTirozzi_rsFunctional {N M : ℕ} {κ h D : ℝ} {u : Fin M → ℝ → ℝ}
    (hu : ∀ k, IsConstraintPotential D (u k)) {ρ q : ℝ → ℝ} {ρ' q' t : ℝ} (hρ : HasDerivAt ρ ρ' t)
    (hq : HasDerivAt q q' t) (hq0 : ∀ᶠ s in 𝓝 t, 0 ≤ q s) (hv0 : q t < ρ t) :
    HasDerivAt (fun s => rsFunctional[N, κ, h, u, (ρ s), (q s)])
      (q' * (1 / (2 * (ρ t - q t)) - κ + (N : ℝ)⁻¹ * ∑ k,
          (rowRBar[u k, (q t), (ρ t - q t)] - rowR[u k, (q t), (ρ t - q t)]) / 2) +
        (ρ' - q') * (1 / (2 * (ρ t - q t)) - q t / (2 * (ρ t - q t) ^ 2) - κ + h ^ 2 / 2 +
          (N : ℝ)⁻¹ * ∑ k, rowRBar[u k, (q t), (ρ t - q t)] / 2)) t := by
  have hv := hρ.sub hq
  have hvt : 0 < ρ t - q t := sub_pos.2 hv0
  have hv1 : ∀ᶠ s in 𝓝 t, 0 ≤ ρ s - q s :=
    (hv.continuousAt.eventually (lt_mem_nhds (by simpa using hvt))).mono fun s hs => hs.le
  have hs := (HasDerivAt.fun_sum fun (k : Fin M) (_ : k ∈ Finset.univ) =>
    (hu k).hasDerivAt_log_gaussian_average hq hv hq0 hv1).const_mul (N : ℝ)⁻¹
  have h1 := hq.div (hv.const_mul 2) (by simpa using hvt.ne')
  have h2 := (hv.log (by simpa using hvt.ne')).div_const 2
  have h3 := hρ.const_mul κ
  have h4 := (hv.const_mul (h ^ 2)).div_const 2
  refine ((((hs.add h1).add h2).sub h3).add h4).congr_deriv ?_
  simp only [Pi.sub_apply]
  simp only [mul_add q', mul_add (ρ' - q'), Finset.mul_sum]
  have e : ∑ k, (N : ℝ)⁻¹ * ((ρ' - q') / 2 * rowRBar[u k, (q t), (ρ t - q t)] +
      q' / 2 * (rowRBar[u k, (q t), (ρ t - q t)] - rowR[u k, (q t), (ρ t - q t)])) =
      ∑ k, q' * ((N : ℝ)⁻¹ * ((rowRBar[u k, (q t), (ρ t - q t)] -
        rowR[u k, (q t), (ρ t - q t)]) / 2)) +
      ∑ k, (ρ' - q') * ((N : ℝ)⁻¹ * (rowRBar[u k, (q t), (ρ t - q t)] / 2)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  field_simp
  ring

/-- On a line of constant `ρ`, the function `(ρ - q)² r - q` is nonincreasing in `q`. -/
theorem IsConstraintPotential.antitoneOn_sq_mul_sub {D : ℝ} {u : ℝ → ℝ}
    (hu : IsConstraintPotential D u) (ρ : ℝ) :
    AntitoneOn (fun q => (ρ - q) ^ 2 * rowR[u, q, (ρ - q)] - q) (Ico 0 ρ) := by
  obtain ⟨C, hC1, hC⟩ := IsConstraintPotential.exists_isLogBoundedDerivSeq D
  obtain ⟨f, hf, f0, f1, -⟩ := hC u hu
  simpa only [gaussianAverageRatio_def, f0, f1] using hf.antitoneOn_sq_mul_integral_ratio_one_sq_sub
    hC1 (by simpa only [f0, Real.log_exp] using hu.concaveOn) ρ

/-- On a ray `√q = c v`, the free energy of one constraint plus `log v / 2` is concave in `v`. -/
theorem IsConstraintPotential.concaveOn_ray {D : ℝ} {u : ℝ → ℝ} (hu : IsConstraintPotential D u)
    {c : ℝ} (hc : 0 ≤ c) :
    ConcaveOn ℝ (Ioi 0) fun v => rowFree[u, (c ^ 2 * v ^ 2), v] + Real.log v / 2 := by
  obtain ⟨C, -, hC⟩ := IsConstraintPotential.exists_isLogBoundedDerivSeq D
  obtain ⟨f, hf, f0, -, -⟩ := hC u hu
  have h := hf.concaveOn_integral_log_ray (by simpa only [f0, Real.log_exp] using hu.concaveOn) c
  simp only [f0] at h
  refine h.congr fun v hv => ?_
  rw [← mul_pow, Real.sqrt_sq (mul_nonneg hc (mem_Ioi.1 hv).le)]

/-- **The functional on a ray** `√q = c v` is the sum of a concave function and
`(1 - a) / 2 * log v`, if the number of constraints is at most `a N`. -/
theorem concaveOn_rsFunctional_ray_sub_log {N M : ℕ} {κ h D a c : ℝ} {u : Fin M → ℝ → ℝ}
    (hN : 0 < N) (hu : ∀ k, IsConstraintPotential D (u k)) (hκ : 0 ≤ κ) (hc : 0 ≤ c)
    (hM : (M : ℝ) ≤ a * N) :
    ConcaveOn ℝ (Ioi 0) fun v =>
      rsFunctional[N, κ, h, u, (c ^ 2 * v ^ 2 + v), (c ^ 2 * v ^ 2)] -
        (1 - a) / 2 * Real.log v := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ConcaveOn ℝ (Ioi 0) fun v =>
      ∑ k, (rowFree[u k, (c ^ 2 * v ^ 2), v] + Real.log v / 2) := by
    refine ConcaveOn.congr (f := ∑ k, fun v => rowFree[u k, (c ^ 2 * v ^ 2), v] + Real.log v / 2)
      ?_ fun v _ => Finset.sum_apply _ _ _
    exact Finset.sum_induction _ (ConcaveOn ℝ (Ioi 0)) (fun _ _ => ConcaveOn.add)
      (concaveOn_const 0 (convex_Ioi 0)) fun k _ => (hu k).concaveOn_ray hc
  have h2 : ConcaveOn ℝ (Ioi 0) Real.log := strictConcaveOn_log_Ioi.concaveOn
  have h3 : ConvexOn ℝ (Ioi 0) fun v : ℝ => v ^ 2 :=
    (even_two.convexOn_pow (𝕜 := ℝ)).subset (subset_univ _) (convex_Ioi 0)
  have h4 : ConcaveOn ℝ (Ioi 0) fun v : ℝ => (c ^ 2 / 2 - κ + h ^ 2 / 2) * v :=
    ⟨convex_Ioi 0, fun x _ y _ a b _ _ _ => by simp only [smul_eq_mul]; linarith⟩
  have ha : 0 ≤ (a - M / N) / 2 := by
    have : (M : ℝ) / N ≤ a := (div_le_iff₀ hN0).2 hM
    linarith only [this]
  refine ((((h1.smul (inv_nonneg.2 hN0.le)).add (h2.smul ha)).sub
    (h3.smul (mul_nonneg hκ (sq_nonneg c)))).add h4).congr fun v hv => ?_
  have hv0 : v ≠ 0 := (mem_Ioi.1 hv).ne'
  simp only [Pi.add_apply, Pi.sub_apply, smul_eq_mul, add_sub_cancel_left, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- **The functional on a line of constant `ρ`** is continuous on `[0, ρ)`, and its derivative is
`g / (2 (ρ - q)²)`, where `g` has slope at least `1 - a` if the number of constraints is at most
`a N`. -/
theorem rsFunctional_line {N M : ℕ} {κ h D a ρ : ℝ} {u : Fin M → ℝ → ℝ} (hN : 0 < N)
    (hu : ∀ k, IsConstraintPotential D (u k)) (hM : (M : ℝ) ≤ a * N) {g : ℝ → ℝ}
    (hg : ∀ q, g q = q - (ρ - q) ^ 2 *
      (h ^ 2 + (N : ℝ)⁻¹ * ∑ k, rowR[u k, q, (ρ - q)])) :
    ContinuousOn (fun q => rsFunctional[N, κ, h, u, ρ, q]) (Ico 0 ρ) ∧
      (∀ q ∈ Ioo 0 ρ, HasDerivAt (fun q => rsFunctional[N, κ, h, u, ρ, q])
        (g q / (2 * (ρ - q) ^ 2)) q) ∧
      ∀ q ∈ Ico 0 ρ, ∀ q' ∈ Ico 0 ρ, q ≤ q' → (1 - a) * (q' - q) ≤ g q' - g q := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq q' hq' hqq => ?_⟩
  · have hq2 : √q ^ 2 = q := Real.sq_sqrt hq.1
    have h1 := hasDerivAt_shcherbinaTirozzi_rsFunctional (N := N) (κ := κ) (h := h) hu
      (ρ := fun _ => ρ)
      (q := fun t => t ^ 2) (t := √q) (hasDerivAt_const _ _) ((hasDerivAt_id √q).pow 2)
      (.of_forall fun t => sq_nonneg t) (by rw [hq2]; exact hq.2)
    have h2 := ContinuousAt.comp_continuousWithinAt (f := fun q => √q) (s := Ico 0 ρ) (x := q)
      h1.continuousAt Real.continuous_sqrt.continuousWithinAt
    refine h2.congr (fun x hx => ?_) ?_
    · simp only [Function.comp_apply, Real.sq_sqrt hx.1]
    · simp only [Function.comp_apply, hq2]
  · refine (hasDerivAt_shcherbinaTirozzi_rsFunctional (N := N) (κ := κ) (h := h) hu
      (ρ := fun _ => ρ)
      (q := fun t => t) (hasDerivAt_const _ _) (hasDerivAt_id q)
      ((lt_mem_nhds hq.1).mono fun s hs => hs.le) hq.2).congr_deriv ?_
    have hv : ρ - q ≠ 0 := (sub_pos.2 hq.2).ne'
    rw [hg]
    simp only [← Finset.sum_div, Finset.sum_sub_distrib]
    field_simp
    ring
  · have key (k : Fin M) : (ρ - q') ^ 2 * rowR[u k, q', (ρ - q')] -
        (ρ - q) ^ 2 * rowR[u k, q, (ρ - q)] ≤ q' - q := by
      have := (hu k).antitoneOn_sq_mul_sub ρ hq hq' hqq
      simp only at this
      linarith only [this]
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => key k
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Fin.sum_const, nsmul_eq_mul] at hsum
    have h2 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hN0.le)
    have h3 : (N : ℝ)⁻¹ * (M * (q' - q)) ≤ a * (q' - q) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 hqq)
      rw [inv_mul_le_iff₀ hN0, mul_comm]
      exact hM
    have h4 : (ρ - q') ^ 2 * h ^ 2 ≤ (ρ - q) ^ 2 * h ^ 2 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.2 hq'.2.le) (by linarith only [hqq]) 2) (sq_nonneg h)
    rw [hg, hg]
    linarith only [h2, h3, h4]

/-- **The minimax formula for the free energy with one potential for each constraint**, for the
potentials of the cavity method, which have four bounded derivatives. Let the number of constraints
be at most `a N` with `a < 2`, and let `F` be the mean free energy without the constant
`log (2 π e) / 2`. If `a` is not less than one, let every potential be at least `-D` on `[0, ∞)`.
Up to `K / √N`,
* there is `ρ ∈ (0, Q]` such that `F` is at most the functional at `(ρ, q)` for every `q ∈ [0, ρ)`;
* for every `ρ > 0` there is `q ∈ [0, ρ)` such that the functional at `(ρ, q)` is at most `F`.

So `F` is `sup_ρ inf_q` of the functional, up to `K / √N`. The constants do not depend on the
potentials. -/
theorem exists_free_energy_minimax_bounds (κ₀ κ₁ h₀ D a : ℝ) (hκ₀ : 0 < κ₀) (ha : a < 2) :
    ∃ (K Q : ℝ) (N₀ : ℕ), 0 ≤ K ∧ 0 ≤ Q ∧ 0 < N₀ ∧
      ∀ (N M : ℕ) (κ h : ℝ) (u : Fin M → ℝ → ℝ),
      N₀ ≤ N → κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ → (M : ℝ) ≤ a * N →
      (∀ j, IsConstraintPotential D (u j)) → (a < 1 ∨ ∀ j y, 0 ≤ y → -D ≤ u j y) →
      ∀ F : ℝ, F = (N : ℝ)⁻¹ * ∫ d : Dis[N, M], Real.log (∫ σ, Real.exp
          (-shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ)) ∂law[N, M] -
        Real.log (2 * π * Real.exp 1) / 2 →
      (∃ ρ, 0 < ρ ∧ ρ ≤ Q ∧ ∀ q, 0 ≤ q → q < ρ →
        F ≤ rsFunctional[N, κ, h, u, ρ, q] + K / √N) ∧
      ∀ ρ, 0 < ρ → ∃ q, 0 ≤ q ∧ q < ρ ∧ rsFunctional[N, κ, h, u, ρ, q] ≤ F + K / √N := by
  obtain ⟨K, Q, N₀, hK, hQ, hN₀, H⟩ := exists_free_energy_minimax_bounds_of_load_lt_two hκ₀ κ₁ h₀
    (abs_nonneg D) ha
  refine ⟨K, Q, N₀, hK, hQ, hN₀, fun N M κ h u hN hκ hκ' hh hM hu hu1 F hF => ?_⟩
  have hu' (k) : IsConstraintPotential |D| (u k) := by
    rw [abs_of_nonneg (hu k).bound_nonneg]
    exact hu k
  exact H N M κ h u F hN hκ hκ' hh hM (fun k => (hu k).concaveOn)
    (fun k => (hu' k).isSoftPotential)
    (hu1.imp_right fun h k => .inl fun y hy => (neg_le_neg (le_abs_self D)).trans (h k y hy))
    (fun k => (hu k).deriv_bounds.1.continuous) hF

end SpinGlasses

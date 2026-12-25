/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.HalfLine
import LeanMachineLearning.ForMathlib.Analysis.Convex.SmoothCutoff
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.LogTailApproximation
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.ReplicaSymmetricMinMax
import TauCeti.Analysis.Convex.Function.Topology

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardFunctionalThresholdLaw
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.ConstraintPotential
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.OverlapNotation

/-!
# Convexity of the replica-symmetric functional of hard constraints

The functional of smooth penalties has two convexity properties, on a line of constant radius and on
a ray `√q = c (ρ - q)`. Both pass to hard constraints with any law of thresholds, since penalties
which are steep below the threshold approximate the hard constraint. On the ray they give: the
infimum over the overlap of the functional without confinement is a concave nondecreasing function
of the radius.

## Main results

* `SpinGlasses.exists_isConstraintPotential_rowFree_sub_le`: penalties for thresholds in `[-L, L]`,
  with a common bound for their derivatives, whose free energy per constraint is close to the hard
  one, uniformly for variances bounded away from zero.
* `SpinGlasses.convexOn_thresholdLawHardFunctional_line`: with `s = 1 / (ρ - q)`, the functional
  plus `(1 - a) / 2 * log s` is convex in `s` on a line of constant `ρ`, if the load is at most `a`.
* `SpinGlasses.concaveOn_thresholdLawHardFunctional_ray`: with `v = ρ - q`, the functional minus
  `(1 - a) / 2 * log v` is concave in `v` on a ray.
* `SpinGlasses.exists_forall_exists_thresholdLawHardFunctional_le_add_mul`: for a load at most one,
  the infimum over `q` has a supporting line with nonnegative slope at every radius.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume I, Springer, 2011, Section 3.3.
* A. Y. Chen, A. El Alaoui, *How abundant are good interpolators?*, arXiv:2606.06469.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace SpinGlasses

open scoped ConstraintOverlaps

local notation "γ" => gaussianReal 0 1

/-! ### Penalties which are steep below the threshold -/

/-- A penalty that vanishes above the threshold has a larger free energy than the hard
constraint. -/
theorem rowHard_le_rowFree {u : ℝ → ℝ} {t : ℝ} (hu : Measurable u) (hu0 : ∀ y, u y ≤ 0)
    (hut : ∀ y, t ≤ y → u y = 0) (q : ℝ) {v : ℝ} (hv : 0 < v) :
    rowHard[t, q, v] ≤ rowFree[u, q, v] := by
  have hexp (y : ℝ) : Real.exp (u y) ≤ 1 := Real.exp_le_one_iff.2 (hu0 y)
  have hi (z : ℝ) : Integrable (fun ξ => Real.exp (u (√q * z + √v * ξ))) γ :=
    (integrable_const (1 : ℝ)).mono' (hu.comp (by fun_prop)).exp.aestronglyMeasurable
      (ae_of_all _ fun ξ => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact hexp _)
  have hle (z : ℝ) : Measure.real γ (Ici ((t - √q * z) / √v)) ≤
      ∫ ξ, Real.exp (u (√q * z + √v * ξ)) ∂γ := by
    rw [← integral_indicator_one measurableSet_Ici]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Ici) (hi z)
      fun ξ => ?_
    by_cases hξ : ξ ∈ Ici ((t - √q * z) / √v)
    · have h := (div_le_iff₀ (Real.sqrt_pos.2 hv)).1 (mem_Ici.1 hξ)
      rw [indicator_of_mem hξ, hut _ (by linarith only [h]), Real.exp_zero, Pi.one_apply]
    · rw [indicator_of_notMem hξ]
      exact (Real.exp_pos _).le
  have hone (z : ℝ) : ∫ ξ, Real.exp (u (√q * z + √v * ξ)) ∂γ ≤ 1 :=
    (integral_mono (hi z) (integrable_const 1) fun ξ => hexp _).trans_eq (by simp)
  have h := integral_mono_of_nonneg (μ := γ)
    (f := fun z => -Real.log (∫ ξ, Real.exp (u (√q * z + √v * ξ)) ∂γ))
    (ae_of_all _ fun z =>
      neg_nonneg.2 (Real.log_nonpos (measureReal_nonneg.trans (hle z)) (hone z)))
    (integrable_log_gaussianTail t q v).neg
    (ae_of_all _ fun z => neg_le_neg
      (Real.log_le_log (measureReal_gaussianReal_Ici_pos _) (hle z)))
  simp only [Pi.neg_apply, integral_neg] at h
  exact neg_le_neg_iff.1 h

/-- **Penalties for thresholds in a bounded interval.** Let `|t| ≤ L`. For every small steepness
`δ` there is a penalty for the threshold `t`, with a bound `D` for the penalty and its derivatives
that does not depend on `t`, whose free energy exceeds the one of the hard constraint by at most `η`
as long as `q ≤ Q` and `v ≥ v₀`. -/
theorem exists_isConstraintPotential_rowFree_sub_le (L Q : ℝ) {v₀ η : ℝ} (hv₀ : 0 < v₀)
    (hη : 0 < η) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ D : ℝ, ∀ t : ℝ, |t| ≤ L → ∃ u : ℝ → ℝ,
      IsConstraintPotential D u ∧ Monotone u ∧ (∀ y, t ≤ y → u y = 0) ∧
      (∀ y, t - y ≤ δ * (1 - u y)) ∧
      ∀ q v, q ≤ Q → v₀ ≤ v → rowFree[u, q, v] ≤ rowHard[t, q, v] + η := by
  have hX : MemLp (fun z : ℝ => √Q * |z| + |L|) 2 γ :=
    ((memLp_id_gaussianReal 2).abs.const_mul √Q).add (memLp_const |L|)
  obtain ⟨δ₀, hδ₀, H⟩ := exists_integral_log_integral_exp_sub_log_gaussianTail_le hX 0
    (Real.sqrt_pos.2 hv₀) hη
  refine ⟨δ₀, hδ₀, fun δ hδ hδδ => ?_⟩
  obtain ⟨D, hD⟩ := exists_forall_exists_contDiff_concaveOn_nonpos_steep hδ 4
  refine ⟨D * (1 + |L|), fun t ht => ?_⟩
  obtain ⟨u, hs, hconc, hmono, hu0, hut, hcut, hsteep, hder⟩ := hD t
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hder 1 le_rfl (by norm_num) 0)
  have hud : Differentiable ℝ u := hs.differentiable (by simp)
  refine ⟨u, ⟨hconc, hu0, fun x => ?_, contDiff_infty.1 hs 4, fun j h1 h4 x =>
    (hder j h1 h4 x).trans (le_mul_of_one_le_right hD0 (le_add_of_nonneg_right (abs_nonneg L)))⟩,
    hmono, hut, hsteep, fun q v hq hv => ?_⟩
  · refine le_trans ?_ (neg_mul_one_add_abs_le_of_eq_zero_of_abs_deriv_le hud (hut t le_rfl)
      (fun x => by simpa only [iteratedDeriv_one] using hder 1 le_rfl (by norm_num) x) x)
    have h1 : D * (1 + |t|) ≤ D * (1 + |L|) :=
      mul_le_mul_of_nonneg_left (by linarith only [ht, le_abs_self L]) hD0
    exact mul_le_mul_of_nonneg_right (neg_le_neg h1) (by positivity)
  · obtain ⟨-, -, -, h⟩ := H (u := fun y => u (y + t))
      (hud.continuous.measurable.comp (by fun_prop))
      (fun x => hu0 _) (fun x hx => hut _ (by linarith only [hx]))
      (fun x hx => (Real.exp_le_exp.2 (hmono (by linarith only [hx, hδδ]))).trans (hcut.trans hδδ))
      (Y := fun z => √q * z - t) (by fun_prop) (ae_of_all _ fun z => by
        have h1 : |√q * z| ≤ √Q * |z| := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg q)]
          exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hq) (abs_nonneg z)
        rw [abs_of_nonneg (a := √Q * |z| + |L|) (by positivity)]
        linarith only [abs_sub (√q * z) t, h1, ht, le_abs_self L])
      (Real.sqrt_le_sqrt hv)
    have e (z ξ : ℝ) : √q * z - t + √v * ξ + t = √q * z + √v * ξ := by ring
    simp only [e, zero_sub, neg_sub] at h
    linarith only [h]

/-- Penalties for one threshold whose free energies converge to the one of the hard constraint, at
every pair of variances. -/
theorem exists_seq_isConstraintPotential_tendsto_rowFree (t : ℝ) :
    ∃ (D : ℕ → ℝ) (u : ℕ → ℝ → ℝ), (∀ n, IsConstraintPotential (D n) (u n)) ∧
      ∀ q v : ℝ, 0 < v → Tendsto (fun n => rowFree[u n, q, v]) atTop (𝓝 rowHard[t, q, v]) := by
  have h (n : ℕ) : ∃ (D : ℝ) (u : ℝ → ℝ), IsConstraintPotential D u ∧
      (∀ y, t ≤ y → u y = 0) ∧ ∀ q v : ℝ, q ≤ n → 1 / ((n : ℝ) + 1) ≤ v →
        rowFree[u, q, v] ≤ rowHard[t, q, v] + 1 / ((n : ℝ) + 1) := by
    obtain ⟨δ, hδ, H⟩ := exists_isConstraintPotential_rowFree_sub_le |t| n
      (Nat.one_div_pos_of_nat (α := ℝ) (n := n)) (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
    obtain ⟨D, hD⟩ := H δ hδ le_rfl
    obtain ⟨u, hu, -, hut, -, h⟩ := hD t le_rfl
    exact ⟨D, u, hu, hut, h⟩
  choose D u hu hut hle using h
  refine ⟨D, u, hu, fun q v hv => ?_⟩
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using h0.const_add rowHard[t, q, v])
    (.of_forall fun n => rowHard_le_rowFree (hu n).measurable (hu n).nonpos (hut n) q hv) ?_
  filter_upwards [h0.eventually_le_const hv, eventually_ge_atTop ⌈q⌉₊] with n h1 h2
  exact hle n q v ((Nat.le_ceil q).trans (by exact_mod_cast h2)) h1

/-! ### One threshold -/

/-- On a ray `√q = c v`, the mean logarithm of the Gaussian tail plus `log v / 2` is concave in
`v`. -/
theorem concaveOn_rowHard_ray (t : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ConcaveOn ℝ (Ioi 0) fun v => rowHard[t, (c ^ 2 * v ^ 2), v] + Real.log v / 2 := by
  obtain ⟨D, u, hu, hlim⟩ := exists_seq_isConstraintPotential_tendsto_rowFree t
  refine neg_convexOn_iff.1 (TauCeti.convexOn_of_tendsto (l := atTop)
    (.of_forall fun n => ((hu n).concaveOn_ray hc).neg) fun v hv => ?_)
  exact ((hlim _ v hv).add_const _).neg

/-- On a line of constant `ρ`, the free energy of one penalty minus `log s / 2` is convex in
`s = 1 / (ρ - q)`. -/
theorem IsConstraintPotential.convexOn_line {D : ℝ} {u : ℝ → ℝ} (hu : IsConstraintPotential D u)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ConvexOn ℝ (Ici ρ⁻¹) fun s => rowFree[u, (ρ - s⁻¹), s⁻¹] - Real.log s / 2 := by
  obtain ⟨hcont, hder, hslope⟩ := rsFunctional_line (N := 1) (M := 1) (κ := 0) (h := 0) (a := 1)
    (ρ := ρ) (u := fun _ => u) one_pos (fun _ => hu) (by norm_num) (fun q => rfl)
  have hconv := convexOn_comp_sub_inv_of_hasDerivAt_div_sq hρ hcont hder
    fun q hq q' hq' hqq => sub_nonneg.1 (by simpa using hslope q hq q' hq' hqq)
  have hlin : ConvexOn ℝ (Ici ρ⁻¹) fun s : ℝ => -(ρ / 2) * s + 1 / 2 :=
    ⟨convex_Ici _, fun x _ y _ a b _ _ hab => le_of_eq (by
      simp only [smul_eq_mul]
      linear_combination (1 / 2 : ℝ) * hab.symm)⟩
  refine (hconv.add hlin).congr fun s hs => ?_
  have h0 : 0 < s := (inv_pos.2 hρ).trans_le hs
  simp only [Pi.add_apply, Finset.univ_unique, Finset.sum_singleton, Nat.cast_one, inv_one,
    one_mul, sub_sub_cancel, Real.log_inv]
  field_simp
  ring

/-- On a line of constant `ρ`, the mean logarithm of the Gaussian tail minus `log s / 2` is convex
in `s = 1 / (ρ - q)`. -/
theorem convexOn_rowHard_line (t : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ConvexOn ℝ (Ici ρ⁻¹) fun s => rowHard[t, (ρ - s⁻¹), s⁻¹] - Real.log s / 2 := by
  obtain ⟨D, u, hu, hlim⟩ := exists_seq_isConstraintPotential_tendsto_rowFree t
  refine TauCeti.convexOn_of_tendsto (l := atTop) (.of_forall fun n => (hu n).convexOn_line hρ)
    fun s hs => ?_
  exact (hlim _ _ (inv_pos.2 ((inv_pos.2 hρ).trans_le hs))).sub_const _

/-! ### A law of thresholds -/

variable {ν : Measure ℝ} [IsFiniteMeasure ν] {a κ h : ℝ}

/-- **The functional of hard constraints on a line of constant `ρ`**: with `s = 1 / (ρ - q)`, the
functional plus `(1 - a) / 2 * log s` is convex in `s ≥ 1 / ρ`, if the load is at most `a`. -/
theorem convexOn_thresholdLawHardFunctional_line (hνa : ν.real univ ≤ a)
    (hν : Integrable (fun t => max t 0 ^ 2) ν) (κ h : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ConvexOn ℝ (Ici ρ⁻¹) fun s =>
      thresholdLawHardFunctional ν κ h (ρ - s⁻¹) ρ + (1 - a) / 2 * Real.log s := by
  have hpos {s : ℝ} (hs : s ∈ Ici ρ⁻¹) : 0 < s := (inv_pos.2 hρ).trans_le hs
  have hsub : Ici ρ⁻¹ ⊆ Ioi 0 := fun s hs => hpos hs
  have hint {s : ℝ} (hs : s ∈ Ici ρ⁻¹) : Integrable (fun t => rowHard[t, (ρ - s⁻¹), s⁻¹]) ν :=
    integrable_integral_log_gaussianTail hν (sub_nonneg.2 (inv_le_of_inv_le₀ hρ hs))
      (inv_pos.2 (hpos hs))
  have h1 := integral_convexOn_of_integrand_ae (convex_Ici ρ⁻¹)
    (ae_of_all ν fun t => convexOn_rowHard_line t hρ)
    fun s hs => (hint hs).sub (integrable_const _)
  have h2 : ConcaveOn ℝ (Ici ρ⁻¹) Real.log :=
    strictConcaveOn_log_Ioi.concaveOn.subset hsub (convex_Ici _)
  have h3 : ConvexOn ℝ (Ici ρ⁻¹) fun s : ℝ => s⁻¹ := by
    simpa only [zpow_neg_one] using (convexOn_zpow (-1)).subset hsub (convex_Ici _)
  have h4 : ConvexOn ℝ (Ici ρ⁻¹) fun s : ℝ => ρ / 2 * s + (-(1 / 2) - κ * ρ) :=
    ⟨convex_Ici _, fun x _ y _ a b _ _ hab => le_of_eq (by
      simp only [smul_eq_mul]
      linear_combination (1 / 2 + κ * ρ) * hab)⟩
  refine (((h1.sub (h2.smul (by linarith only [hνa] : 0 ≤ (a - ν.real univ) / 2))).add
    (h3.smul (by positivity : 0 ≤ h ^ 2 / 2))).add h4).congr fun s hs => ?_
  have h0 := hpos hs
  simp only [Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  simp only [integral_sub (hint hs) (integrable_const _), integral_const,
    thresholdLawHardFunctional_def, sub_sub_cancel, Real.log_inv, smul_eq_mul]
  field_simp
  ring

/-- **The functional of hard constraints on a ray** `√q = c v`, `v = ρ - q`: the functional minus
`(1 - a) / 2 * log v` is concave in `v`, if the load is at most `a`. -/
theorem concaveOn_thresholdLawHardFunctional_ray (hνa : ν.real univ ≤ a)
    (hν : Integrable (fun t => max t 0 ^ 2) ν) (hκ : 0 ≤ κ) (h : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ConcaveOn ℝ (Ioi 0) fun v =>
      thresholdLawHardFunctional ν κ h (c ^ 2 * v ^ 2) (c ^ 2 * v ^ 2 + v) -
        (1 - a) / 2 * Real.log v := by
  have hint {v : ℝ} (hv : v ∈ Ioi (0 : ℝ)) :
      Integrable (fun t => rowHard[t, (c ^ 2 * v ^ 2), v]) ν :=
    integrable_integral_log_gaussianTail hν (by positivity) hv
  have h1 := integral_concaveOn_of_integrand_ae (convex_Ioi 0)
    (ae_of_all ν fun t => concaveOn_rowHard_ray t hc)
    fun v hv => (hint hv).add (integrable_const _)
  have h2 : ConcaveOn ℝ (Ioi 0) Real.log := strictConcaveOn_log_Ioi.concaveOn
  have h3 : ConvexOn ℝ (Ioi 0) fun v : ℝ => v ^ 2 :=
    (even_two.convexOn_pow (𝕜 := ℝ)).subset (subset_univ _) (convex_Ioi 0)
  have h4 : ConcaveOn ℝ (Ioi 0) fun v : ℝ => (c ^ 2 / 2 - κ + h ^ 2 / 2) * v :=
    ⟨convex_Ioi 0, fun x _ y _ a b _ _ _ => le_of_eq (by simp only [smul_eq_mul]; ring)⟩
  refine (((h1.add (h2.smul (by linarith only [hνa] : 0 ≤ (a - ν.real univ) / 2))).sub
    (h3.smul (mul_nonneg hκ (sq_nonneg c)))).add h4).congr fun v hv => ?_
  have h0 : 0 < v := hv
  simp only [Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  simp only [integral_add (hint hv) (integrable_const _), integral_const,
    thresholdLawHardFunctional_def, add_sub_cancel_left, smul_eq_mul]
  field_simp
  ring

/-- **The infimum over the overlap is a concave nondecreasing function of the radius**, for a load
at most one and without confinement. This is stated without the infimum: for every `q₁ < ρ₁` there
is a slope `m ≥ 0` such that at every radius `ρ > 0` some overlap gives at most the value at
`(q₁, ρ₁)` plus `m (ρ - ρ₁)`. -/
theorem exists_forall_exists_thresholdLawHardFunctional_le_add_mul (hν1 : ν.real univ ≤ 1)
    (hν : Integrable (fun t => max t 0 ^ 2) ν) (h : ℝ) {q₁ ρ₁ : ℝ} (hq₁ : 0 ≤ q₁)
    (hqρ₁ : q₁ < ρ₁) :
    ∃ m : ℝ, 0 ≤ m ∧ ∀ ρ, 0 < ρ → ∃ q, 0 ≤ q ∧ q < ρ ∧
      thresholdLawHardFunctional ν 0 h q ρ ≤
        thresholdLawHardFunctional ν 0 h q₁ ρ₁ + m * (ρ - ρ₁) := by
  have hv₁ : 0 < ρ₁ - q₁ := sub_pos.2 hqρ₁
  set v₁ := ρ₁ - q₁ with hv₁'
  set c := √q₁ / v₁ with hc'
  have hc : 0 ≤ c := by positivity
  have hcv : c ^ 2 * v₁ ^ 2 = q₁ := by
    rw [hc', div_pow, Real.sq_sqrt hq₁, div_mul_cancel₀ _ (by positivity)]
  set G : ℝ → ℝ := fun v =>
    thresholdLawHardFunctional ν 0 h (c ^ 2 * v ^ 2) (c ^ 2 * v ^ 2 + v) with hG
  have hconc : ConcaveOn ℝ (Ioi 0) G := by
    simpa only [sub_self, zero_div, zero_mul, sub_zero] using
      concaveOn_thresholdLawHardFunctional_ray hν1 hν le_rfl h hc
  obtain ⟨c₀, B, C, hc₀, hB, hC, H⟩ := exists_forall_le_thresholdLawHardFunctional one_lt_two
    (integral_nonneg fun t => sq_nonneg (max t 0) : 0 ≤ ∫ t, max t 0 ^ 2 ∂ν)
  have hbdd : ∃ᶠ v in atTop, -B - C ≤ G v := by
    refine ((eventually_ge_atTop (1 : ℝ)).mono fun v hv => ?_).frequently
    have h0 : 0 < v := one_pos.trans_le hv
    refine le_trans ?_ (H ν hν1 hν le_rfl 0 0 h (c ^ 2 * v ^ 2) _ le_rfl (by positivity)
      (lt_add_of_pos_right _ h0))
    rw [add_sub_cancel_left, sub_div]
    have h1 : 0 ≤ c₀ * (c ^ 2 * v ^ 2 + v) / v := by positivity
    linarith only [h1, div_le_self hB hv, Real.log_nonneg hv]
  obtain ⟨m, hm, hline⟩ := hconc.exists_forall_le_add_mul_sub hbdd hv₁
  have hd : 0 < 1 + 2 * c ^ 2 * v₁ := by positivity
  refine ⟨m / (1 + 2 * c ^ 2 * v₁), by positivity, fun ρ hρ => ?_⟩
  -- the point of the ray with radius `ρ`
  obtain ⟨v, ⟨hv0, -⟩, hv⟩ : ∃ v ∈ Icc 0 ρ, c ^ 2 * v ^ 2 + v = ρ :=
    intermediate_value_Icc hρ.le (f := fun v => c ^ 2 * v ^ 2 + v) (by fun_prop)
      ⟨by simpa using hρ.le, le_add_of_nonneg_left (by positivity)⟩
  have hv0' : 0 < v := hv0.lt_of_ne fun e => hρ.ne' (by rw [← hv, ← e]; ring)
  refine ⟨c ^ 2 * v ^ 2, by positivity, hv ▸ lt_add_of_pos_right _ hv0', ?_⟩
  have h1 := hline v hv0'
  have h2 : v - v₁ ≤ (ρ - ρ₁) / (1 + 2 * c ^ 2 * v₁) := by
    rw [le_div_iff₀ hd, ← hv, show ρ₁ = c ^ 2 * v₁ ^ 2 + v₁ by rw [hcv, hv₁']; ring]
    linarith only [mul_nonneg (sq_nonneg c) (sq_nonneg (v - v₁))]
  have h3 := mul_le_mul_of_nonneg_left h2 hm
  simp only [hG, hcv, hv] at h1
  rw [show q₁ + v₁ = ρ₁ by rw [hv₁']; ring] at h1
  rw [div_mul_eq_mul_div, mul_div_assoc]
  linarith only [h1, h3]

end SpinGlasses

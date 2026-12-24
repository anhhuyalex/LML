/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.NestedSqAdd

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaVariancePathConfined
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityGibbs
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.LastSpinTail

/-!
# The Shcherbina--Tirozzi model: the derivative along the cavity path

Along the cavity path `H_{N,M,t}` of Eq. (3.61) on `ℝ^(N+1)`, write `ε` for the last spin and
`S_k = (N + 1)^{-1/2} (∑_{i < N} g_{k,i} σ_i + √t g_{k,N} ε)`. This file differentiates
`ν_t (f) = 𝔼 ⟨f⟩_t` for a replica observable `f` of polynomial growth (Talagrand, *Spin Glasses*,
Vol. I, Proposition 3.2.1). With `U_k = u' (S_k) ε`, `V_k = (u'' + u'²) (S_k) ε²`, `D` the replica
difference and `P` the two-fresh-replica average,
`ν_t' (f) = (N + 1)⁻¹ ∑_k 𝔼 [D (V_k) / 2 + P (U_k ⊗ U_k)] - 𝔼 [r P (ε ⊗ ε) + r̄ D (ε²) / 2]`.

The proof applies the derivative of a quenched replica average in the variances to the standard
Gaussian coordinates `g_{k,N}` and `y / √r`.

## Main declarations

* `SpinGlasses.hasDerivAt_neg_shcherbinaTirozziCavityHamiltonian`: the derivative of `-H` in `t`.
* `SpinGlasses.neg_shcherbinaTirozziCavityHamiltonian_le`,
  `SpinGlasses.le_neg_shcherbinaTirozziCavityHamiltonian_of_norm_le_one`: confinement of `-H`
  and its lower bound on the unit ball, uniformly in `t ∈ [0, 1]`.
* `SpinGlasses.hasDerivAt_integral_integral_pi_shcherbinaTirozziCavity`: Proposition 3.2.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped NNReal Topology ENNReal SpinGlasses.DisorderNotation

namespace SpinGlasses

variable {N M : ℕ} {R : Type*} [Fintype R]

/-- The derivative in `t` of the exponent `-H_{N,M,t}` of the cavity path. -/
theorem hasDerivAt_neg_shcherbinaTirozziCavityHamiltonian (κ h r rBar y : ℝ) {u : Fin M → ℝ → ℝ}
    (hu : ∀ k, Differentiable ℝ (u k)) (g : Fin M → Fin (N + 1) → ℝ) (g₀ : Fin (N + 1) → ℝ)
    (σ : ℝ^(N + 1)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun s => -shcherbinaTirozziCavityHamiltonian κ h r rBar s y u g g₀ σ)
      ((∑ k, (Real.sqrt (N + 1))⁻¹ * g k (Fin.last N) / (2 * Real.sqrt t) *
          (deriv (u k) ((Real.sqrt (N + 1))⁻¹ * ((∑ i : Fin N, g k i.castSucc * σ i.castSucc) +
            Real.sqrt t * (g k (Fin.last N) * σ (Fin.last N)))) * σ (Fin.last N))) +
        (-(y / (2 * Real.sqrt (1 - t))) * σ (Fin.last N) +
          (r - rBar) / 2 * σ (Fin.last N) ^ 2)) t := by
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  have hfield : ∀ k : Fin M, HasDerivAt
      (fun s => u k ((Real.sqrt (N + 1))⁻¹ * ((∑ i : Fin N, g k i.castSucc * σ i.castSucc) +
        Real.sqrt s * (g k (Fin.last N) * σ (Fin.last N)))))
      ((Real.sqrt (N + 1))⁻¹ * g k (Fin.last N) / (2 * Real.sqrt t) *
        (deriv (u k) ((Real.sqrt (N + 1))⁻¹ * ((∑ i : Fin N, g k i.castSucc * σ i.castSucc) +
          Real.sqrt t * (g k (Fin.last N) * σ (Fin.last N)))) * σ (Fin.last N))) t := fun k => by
    have h := (((Real.hasDerivAt_sqrt ht0.ne').mul_const
      (g k (Fin.last N) * σ (Fin.last N))).const_add
        (∑ i : Fin N, g k i.castSucc * σ i.castSucc)).const_mul (Real.sqrt (N + 1))⁻¹
    refine ((hu k _).hasDerivAt.comp t h).congr_deriv ?_
    ring
  have hy : HasDerivAt (fun s => σ (Fin.last N) * (Real.sqrt (1 - s) * y))
      (σ (Fin.last N) * (-(1 / (2 * Real.sqrt (1 - t))) * y)) t := by
    have h := (Real.hasDerivAt_sqrt h1t.ne').comp t ((hasDerivAt_id t).const_sub 1)
    simp only [Function.comp_def, mul_neg, mul_one] at h
    exact (h.mul_const y).const_mul _
  have hq : HasDerivAt (fun s => (1 - s) * (r - rBar) * σ (Fin.last N) ^ 2 / 2)
      (-(r - rBar) * σ (Fin.last N) ^ 2 / 2) t := by
    have h := ((((hasDerivAt_id t).const_sub 1).mul_const (r - rBar)).mul_const
      (σ (Fin.last N) ^ 2)).div_const 2
    refine h.congr_deriv ?_
    ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hfield k
  have htot := ((((hsum.const_sub (κ * ‖σ‖ ^ 2)).sub_const (h * ∑ i, g₀ i * σ i)).sub hy).add
    hq).neg
  refine htot.congr_deriv ?_
  ring

/-- The exponent of the cavity path is confined, uniformly in `t ∈ [0, 1]`:
`-H ≤ (|h| ‖g₀‖ + |y|) ‖σ‖ - κ ‖σ‖²`. -/
theorem neg_shcherbinaTirozziCavityHamiltonian_le (κ h y : ℝ) {r rBar t : ℝ}
    (hrr : rBar ≤ r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {u : Fin M → ℝ → ℝ} (hu0 : ∀ k x, u k x ≤ 0)
    (g : Fin M → Fin (N + 1) → ℝ) (g₀ : Fin (N + 1) → ℝ) (σ : ℝ^(N + 1)) :
    -shcherbinaTirozziCavityHamiltonian κ h r rBar t y u g g₀ σ ≤
      (|h| * ∑ i, |g₀ i| + |y|) * ‖σ‖ - κ * ‖σ‖ ^ 2 := by
  have hcoord : ∀ i, |σ i| ≤ ‖σ‖ := fun i => by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le σ i
  have hfield : h * ∑ i, g₀ i * σ i ≤ |h| * (∑ i, |g₀ i|) * ‖σ‖ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)) (abs_nonneg h)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hcoord i) (abs_nonneg _)
  have hlast : σ (Fin.last N) * (Real.sqrt (1 - t) * y) ≤ |y| * ‖σ‖ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm |y|]
    refine mul_le_mul (hcoord _) (mul_le_of_le_one_left (abs_nonneg y) ?_)
      (by positivity) (norm_nonneg _)
    exact Real.sqrt_le_one.2 (by linarith)
  have hq : 0 ≤ (1 - t) * (r - rBar) * σ (Fin.last N) ^ 2 / 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hrr)) (sq_nonneg _))
      zero_le_two
  have hU : ∑ k, u k ((Real.sqrt (N + 1))⁻¹ * ((∑ i : Fin N, g k i.castSucc * σ i.castSucc) +
      Real.sqrt t * (g k (Fin.last N) * σ (Fin.last N)))) ≤ 0 :=
    Finset.sum_nonpos fun k _ => hu0 k _
  rw [shcherbinaTirozziCavityHamiltonian, add_mul]
  linarith

/-- On the unit ball the exponent of the cavity path is bounded below by a quantity which grows
linearly in the disorder. -/
theorem le_neg_shcherbinaTirozziCavityHamiltonian_of_norm_le_one (κ h y : ℝ) {r rBar t : ℝ}
    (hrr : rBar ≤ r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {u : Fin M → ℝ → ℝ} {D : ℝ}
    (hu : ∀ k, Differentiable ℝ (u k)) (hD : ∀ k x, |deriv (u k) x| ≤ D)
    (g : Fin M → Fin (N + 1) → ℝ) (g₀ : Fin (N + 1) → ℝ) {σ : ℝ^(N + 1)} (hσ : ‖σ‖ ≤ 1) :
    -(|κ| + (|h| * ∑ i, |g₀ i| + |y|) + (r - rBar) / 2 +
        ∑ k, (|u k 0| + D * ∑ i, |g k i|)) ≤
      -shcherbinaTirozziCavityHamiltonian κ h r rBar t y u g g₀ σ := by
  have hcoord : ∀ i, |σ i| ≤ 1 := fun i =>
    le_trans (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le σ i) hσ
  have hs1 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.2 ht1
  have hsN : (Real.sqrt (N + 1))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (le_add_of_nonneg_left (Nat.cast_nonneg N)))
  have hlip : ∀ k x, -(|u k 0| + D * |x|) ≤ u k x := fun k x =>
    neg_le_of_abs_le (norm_le_norm_zero_add_of_norm_deriv_le (hu k) (hD k) x)
  have hS : ∀ k : Fin M, |(Real.sqrt (N + 1))⁻¹ *
      ((∑ i : Fin N, g k i.castSucc * σ i.castSucc) +
        Real.sqrt t * (g k (Fin.last N) * σ (Fin.last N)))| ≤ ∑ i, |g k i| := fun k => by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    refine (mul_le_of_le_one_left (abs_nonneg _) hsN).trans ?_
    rw [Fin.sum_univ_castSucc (fun i => |g k i|)]
    refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)) ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hcoord _)
    · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul]
      refine (mul_le_of_le_one_left (by positivity) hs1).trans ?_
      exact mul_le_of_le_one_right (abs_nonneg _) (hcoord _)
  have hU : -(∑ k, (|u k 0| + D * ∑ i, |g k i|)) ≤
      ∑ k, u k ((Real.sqrt (N + 1))⁻¹ * ((∑ i : Fin N, g k i.castSucc * σ i.castSucc) +
        Real.sqrt t * (g k (Fin.last N) * σ (Fin.last N)))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun k _ => le_trans
      (neg_le_neg (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hS k)
        ((abs_nonneg _).trans (hD k 0))))) (hlip k _)
  have hκn : κ * ‖σ‖ ^ 2 ≤ |κ| :=
    (mul_le_mul_of_nonneg_right (le_abs_self κ) (sq_nonneg _)).trans
      (mul_le_of_le_one_right (abs_nonneg κ) (pow_le_one₀ (norm_nonneg _) hσ))
  have hfield : -(|h| * ∑ i, |g₀ i|) ≤ h * ∑ i, g₀ i * σ i := by
    refine (neg_le_neg ?_).trans (neg_abs_le _)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)) (abs_nonneg h)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hcoord i)
  have hlast : -|y| ≤ σ (Fin.last N) * (Real.sqrt (1 - t) * y) := by
    refine (neg_le_neg ?_).trans (neg_abs_le _)
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (mul_le_of_le_one_left (by positivity) (hcoord _)).trans ?_
    exact mul_le_of_le_one_left (abs_nonneg y) (Real.sqrt_le_one.2 (by linarith))
  have hq : (1 - t) * (r - rBar) * σ (Fin.last N) ^ 2 / 2 ≤ (r - rBar) / 2 := by
    refine div_le_div_of_nonneg_right ?_ zero_le_two
    have h1 : σ (Fin.last N) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (hcoord _)
    exact (mul_le_of_le_one_right (mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hrr)) h1).trans
      (mul_le_of_le_one_left (sub_nonneg.2 hrr) (by linarith))
  rw [shcherbinaTirozziCavityHamiltonian]
  linarith

/-- A polynomial in the absolute values of all disorder variables, which dominates every quantity
of the cavity path. -/
local notation "size " p:arg =>
  (1 + |Prod.fst p| + (∑ k, ∑ i, |Prod.fst (Prod.snd p) k i|) +
    ∑ i, |Prod.snd (Prod.snd p) i|)

/-- A polynomial in the absolute values of all disorder variables of the cavity path is
integrable. -/
theorem integrable_cavity_disorder_pow (r : ℝ≥0) (d : ℕ) :
    Integrable (fun p : CavDis[N, M] => size p ^ d) cavLaw[N, M, r] := by
  set P : Measure ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
    (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) with hP
  have hid : ∀ v : ℝ≥0, MemLp (fun x : ℝ => x) d (gaussianReal 0 v) := fun v =>
    memLp_id_gaussianReal (μ := 0) (v := v) d
  have hy : MemLp (fun p : CavDis[N, M] => p.1) d ((gaussianReal 0 r).prod P) :=
    (hid r).comp_measurePreserving measurePreserving_fst
  have hg : ∀ k i, MemLp (fun p : CavDis[N, M] => p.2.1 k i) d ((gaussianReal 0 r).prod P) :=
    fun k i => (hid 1).comp_measurePreserving
      (((measurePreserving_eval (fun _ : Fin (N + 1) => gaussianReal 0 1) i).comp
        (measurePreserving_eval
          (fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) k)).comp
        (measurePreserving_fst.comp measurePreserving_snd))
  have hg0 : ∀ i, MemLp (fun p : CavDis[N, M] => p.2.2 i) d ((gaussianReal 0 r).prod P) := fun i =>
    (hid 1).comp_measurePreserving
      ((measurePreserving_eval (fun _ : Fin (N + 1) => gaussianReal 0 1) i).comp
        (measurePreserving_snd.comp measurePreserving_snd))
  have hsum : MemLp (fun p : CavDis[N, M] => 1 + |p.1| + (∑ k, ∑ i, |p.2.1 k i|) + ∑ i, |p.2.2 i|)
      d ((gaussianReal 0 r).prod P) :=
    (((memLp_const 1).add hy.abs).add (memLp_finsetSum _ fun k _ =>
      memLp_finsetSum _ fun i _ => (hg k i).abs)).add
        (memLp_finsetSum _ fun i _ => (hg0 i).abs)
  refine hsum.integrable_norm_pow'.congr (ae_of_all _ fun p => ?_)
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity)]

/-- The size of the disorder is at least `1`, and it bounds each variable used below. -/
theorem cavity_disorder_size_bounds (p : CavDis[N, M]) :
    1 ≤ size p ∧ |p.1| ≤ size p ∧ (∑ k, ∑ i, |p.2.1 k i|) ≤ size p ∧
      (∑ i, |p.2.2 i|) ≤ size p ∧ ∀ k, |p.2.1 k (Fin.last N)| ≤ size p := by
  have h1 : 0 ≤ ∑ k, ∑ i, |p.2.1 k i| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h2 : 0 ≤ ∑ i, |p.2.2 i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h3 := abs_nonneg p.1
  refine ⟨by linarith, by linarith, by linarith, by linarith, fun k => ?_⟩
  have h4 : |p.2.1 k (Fin.last N)| ≤ ∑ j, ∑ i, |p.2.1 j i| :=
    (Finset.single_le_sum (f := fun i => |p.2.1 k i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (Fin.last N))).trans
      (Finset.single_le_sum (f := fun j => ∑ i, |p.2.1 j i|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k))
  linarith

/-- The linear and constant parts of the confinement bounds of the cavity energy are at most a
constant times the size of the disorder, uniformly in `t ∈ [0, 1]`. -/
theorem one_add_cavity_confinement_le (κ h : ℝ) {r rBar : ℝ} (hrr : rBar ≤ r)
    (u : Fin M → ℝ → ℝ) {D : ℝ} (hD0 : 0 ≤ D) (p : CavDis[N, M]) :
    1 + (|h| * (∑ i, |p.2.2 i|) + |p.1|) +
        (|κ| + (|h| * (∑ i, |p.2.2 i|) + |p.1|) + (r - rBar) / 2 +
          ∑ k, (|u k 0| + D * ∑ i, |p.2.1 k i|)) ≤
      (1 + |κ| + (2 * |h| + 2) + (r - rBar) / 2 + ((∑ k, |u k 0|) + D)) * size p := by
  obtain ⟨hs1, hsy, hsg, hsg0, -⟩ := cavity_disorder_size_bounds p
  set s : ℝ := size p
  have hsum : ∑ k, (|u k 0| + D * ∑ i, |p.2.1 k i|) =
      (∑ k, |u k 0|) + D * ∑ k, ∑ i, |p.2.1 k i| := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have h1 : |h| * (∑ i, |p.2.2 i|) ≤ |h| * s := mul_le_mul_of_nonneg_left hsg0 (abs_nonneg _)
  have h2 : D * (∑ k, ∑ i, |p.2.1 k i|) ≤ D * s := mul_le_mul_of_nonneg_left hsg hD0
  have h3 : ∀ c : ℝ, 0 ≤ c → c ≤ c * s := fun c hc => le_mul_of_one_le_right hc hs1
  have h5 := h3 |κ| (abs_nonneg _)
  have h6 := h3 ((r - rBar) / 2) (div_nonneg (sub_nonneg.2 hrr) zero_le_two)
  have h7 := h3 (∑ k, |u k 0|) (by positivity)
  rw [hsum]
  nlinarith

/-- Scaling the first coordinate by `√r` turns `cavLaw[N, M, 1]` into `cavLaw[N, M, r]`. -/
theorem measurePreserving_sqrt_mul_cavityDisorder (N M : ℕ) (r : ℝ≥0) :
    MeasurePreserving (fun d : CavDis[N, M] => (Real.sqrt (r : ℝ) * d.1, d.2))
      cavLaw[N, M, 1] cavLaw[N, M, r] := by
  have h1 : MeasurePreserving (fun z : ℝ => Real.sqrt (r : ℝ) * z)
      (gaussianReal 0 1) (gaussianReal 0 r) := by
    refine ⟨measurable_const.mul measurable_id, ?_⟩
    rw [gaussianReal_map_const_mul]
    simp [Real.sq_sqrt r.coe_nonneg]
  exact h1.prod (MeasurePreserving.id _)

/-- A measurable function of the disorder bounded by a power of its size is integrable. -/
theorem integrable_of_abs_le_cavity_disorder_pow (r : ℝ≥0) {Φ : CavDis[N, M] → ℝ}
    (hΦ : Measurable Φ) {K : ℝ} {d : ℕ} (hΦb : ∀ p, |Φ p| ≤ K * size p ^ d) :
    Integrable Φ cavLaw[N, M, r] :=
  ((integrable_cavity_disorder_pow r d).const_mul K).mono' hΦ.aestronglyMeasurable
    (ae_of_all _ fun p => by simpa only [Real.norm_eq_abs] using hΦb p)

private theorem measurable_cavity_coord (i : Fin (N + 1)) :
    Measurable fun σ : ℝ^(N + 1) => σ i := by
  fun_prop

/-- The constraint fields of the cavity path are jointly measurable in the disorder and the
spins. -/
theorem measurable_cavity_field (t : ℝ) (k : Fin M) :
    Measurable fun q : CavDis[N, M] × ℝ^(N + 1) => cfield[N, t, q.1.2.1, k, q.2] := by
  have hg : ∀ i : Fin (N + 1), Measurable fun q : CavDis[N, M] × ℝ^(N + 1) => q.1.2.1 k i :=
    fun i => (measurable_pi_apply i).comp ((measurable_pi_apply k).comp
      (measurable_fst.comp (measurable_snd.comp measurable_fst)))
  have hσ : ∀ i : Fin (N + 1), Measurable fun q : CavDis[N, M] × ℝ^(N + 1) => q.2 i :=
    fun i => (measurable_cavity_coord i).comp measurable_snd
  exact (((Finset.measurable_sum _ fun i _ => (hg i.castSucc).mul (hσ i.castSucc)).add
    (((hg (Fin.last N)).mul (hσ (Fin.last N))).const_mul (Real.sqrt t))).const_mul _)

/-- The last spin and its square grow at most quadratically. -/
private theorem abs_last_spin_le (x : ℝ^(N + 1)) :
    |x (Fin.last N)| ≤ 1 * (1 + ‖x‖) ^ 2 ∧ |x (Fin.last N) ^ 2| ≤ 1 * (1 + ‖x‖) ^ 2 := by
  have h1 : |x (Fin.last N)| ≤ ‖x‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x (Fin.last N)
  refine ⟨by nlinarith [norm_nonneg x], ?_⟩
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [abs_pow, one_mul]
  exact h2.trans (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) 2)

section Path

variable (κ h : ℝ) (r : ℝ≥0) (rBar : ℝ) (u : ℝ → ℝ)

/-- The Gibbs measure of the cavity path at time `t` for the disorder `p`. -/
local notation "gibbs⟨" t ", " p "⟩" =>
  Measure.tilted (volume : Measure (ℝ^(N + 1))) fun σ : ℝ^(N + 1) =>
    -shcherbinaTirozziCavityHamiltonian κ h (NNReal.toReal r) rBar t (Prod.fst p) (fun _ => u)
      (Prod.fst (Prod.snd p)) (Prod.snd (Prod.snd p)) σ

variable {κ h r rBar u}

/-- The exponent of the cavity path is jointly measurable in the disorder and the spins. -/
theorem measurable_cavity_exponent {u : Fin M → ℝ → ℝ} (hum : ∀ k, Measurable (u k)) (t : ℝ) :
    Measurable fun q : CavDis[N, M] × ℝ^(N + 1) =>
      -shcherbinaTirozziCavityHamiltonian κ h r rBar t q.1.1 u q.1.2.1 q.1.2.2 q.2 :=
  (measurable_shcherbinaTirozziCavityHamiltonian κ h r rBar t hum).neg

private theorem measurable_cavity_exponent_apply (hum : Measurable u) (t : ℝ) (p : CavDis[N, M]) :
    Measurable fun σ : ℝ^(N + 1) =>
      -shcherbinaTirozziCavityHamiltonian κ h r rBar t p.1 (fun _ => u) p.2.1 p.2.2 σ :=
  (measurable_shcherbinaTirozziCavityHamiltonian_apply κ h r rBar t p.1 (fun _ => hum) p.2.1
    p.2.2).neg

private theorem cavity_exponent_le (hrr : rBar ≤ r) (hu0 : ∀ x, u x ≤ 0) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (p : CavDis[N, M]) (σ : ℝ^(N + 1)) :
    -shcherbinaTirozziCavityHamiltonian κ h r rBar t p.1 (fun _ => u) p.2.1 p.2.2 σ ≤
      0 + (|h| * (∑ i, |p.2.2 i|) + |p.1|) * ‖σ‖ - κ * ‖σ‖ ^ 2 := by
  rw [zero_add]
  exact neg_shcherbinaTirozziCavityHamiltonian_le κ h p.1 hrr ht0 ht1 (fun _ => hu0) p.2.1 p.2.2 σ

/-- The moments of the cavity Gibbs measure are polynomial in the disorder, uniformly in
`t ∈ [0, 1]`. -/
theorem exists_integral_one_add_norm_pow_cavity_le (hκ : 0 < κ) (hrr : rBar ≤ r)
    (hu1 : Differentiable ℝ u) (hu0 : ∀ x, u x ≤ 0) {D : ℝ} (hD : ∀ x, |deriv u x| ≤ D) (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ p : CavDis[N, M],
      ∫ x, (1 + ‖x‖) ^ k ∂(gibbs⟨t, p⟩) ≤ A * size p ^ k := by
  have hum : Measurable u := hu1.continuous.measurable
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  obtain ⟨K, hK0, hK⟩ := exists_integral_one_add_norm_pow_tilted_le
    (volume : Measure (ℝ^(N + 1))) hκ k
  set A0 : ℝ := 1 + |κ| + (2 * |h| + 2) + ((r : ℝ) - rBar) / 2 +
    ((∑ _k : Fin M, |u 0|) + D) with hA0
  refine ⟨K * A0 ^ k, by positivity, fun t ht0 ht1 p => ?_⟩
  set B : ℝ := |h| * (∑ i, |p.2.2 i|) + |p.1| with hB
  have hB0 : 0 ≤ B := add_nonneg (mul_nonneg (abs_nonneg h)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (abs_nonneg _)
  set c : ℝ := |κ| + B + ((r : ℝ) - rBar) / 2 +
    ∑ j, (|u 0| + D * ∑ i, |p.2.1 j i|) with hc
  have hc0 : 0 ≤ c := by
    have : 0 ≤ ∑ j, (|u 0| + D * ∑ i, |p.2.1 j i|) := Finset.sum_nonneg fun j _ =>
      add_nonneg (abs_nonneg _) (mul_nonneg hD0 (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    positivity
  have h1 := hK _ (measurable_cavity_exponent_apply (κ := κ) (h := h) (r := r) (rBar := rBar)
      hum t p) B c hB0 hc0 (fun x => by
      simpa only [zero_add] using cavity_exponent_le (κ := κ) (h := h) hrr hu0 ht0 ht1 p x)
    (fun x hx => le_neg_shcherbinaTirozziCavityHamiltonian_of_norm_le_one κ h p.1 hrr ht0
      ht1 (fun _ => hu1) (fun _ => hD) p.2.1 p.2.2 hx)
  have h2 : 1 + B + c ≤ A0 * size p :=
    one_add_cavity_confinement_le κ h hrr (fun _ => u) hD0 p
  refine h1.trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 k) hK0

/-- The standard Gaussian coordinates of the cavity path whose coefficients depend on the time:
`g_{k,N}` for each constraint `k`, and the field. -/
private def cavityCoord : Fin M ⊕ Unit → CavDis[N, M] → ℝ
  | .inl k, w => w.2.1 k (Fin.last N)
  | .inr _, w => w.1

/-- The line of the disorder along which one coordinate moves. -/
private def cavityLine : Fin M ⊕ Unit → CavDis[N, M] → ℝ → CavDis[N, M]
  | .inl k, w, τ => (w.1, (update w.2.1 k (update (w.2.1 k) (Fin.last N) τ), w.2.2))
  | .inr _, w, τ => (τ, w.2)

/-- The derivative of the energy in a coordinate, without its coefficient. -/
private noncomputable def cavityEnergyDeriv (u : ℝ → ℝ) (s : ℝ) :
    Fin M ⊕ Unit → CavDis[N, M] → ℝ^(N + 1) → ℝ
  | .inl k, w, x => deriv u cfield[N, s, w.2.1, k, x] * x (Fin.last N)
  | .inr _, _, x => x (Fin.last N)

/-- The second derivative of the energy in a coordinate, without its coefficient. -/
private noncomputable def cavityEnergyDeriv₂ (u : ℝ → ℝ) (s : ℝ) :
    Fin M ⊕ Unit → CavDis[N, M] → ℝ^(N + 1) → ℝ
  | .inl k, w, x => deriv (deriv u) cfield[N, s, w.2.1, k, x] * x (Fin.last N) ^ 2
  | .inr _, _, _ => 0

/-- The coefficients of the coordinates in the energy, or their derivatives in the time. -/
private noncomputable def cavityCoeff (N M : ℕ) (α β : ℝ) : Fin M ⊕ Unit → ℝ :=
  Sum.elim (fun _ => (Real.sqrt (N + 1))⁻¹ * α) fun _ => β

/-- The derivatives of the energy in one coordinate are measurable. -/
private theorem measurable_cavityEnergyDeriv (u : ℝ → ℝ) (s : ℝ) (j : Fin M ⊕ Unit) :
    Measurable (uncurry (cavityEnergyDeriv (N := N) u s j)) ∧
      Measurable (uncurry (cavityEnergyDeriv₂ (N := N) u s j)) := by
  have hlast : Measurable fun q : CavDis[N, M] × ℝ^(N + 1) => q.2 (Fin.last N) :=
    (measurable_cavity_coord _).comp measurable_snd
  rcases j with k | ⟨⟩
  exacts [⟨((measurable_deriv u).comp (measurable_cavity_field s k)).mul hlast,
    ((measurable_deriv (deriv u)).comp (measurable_cavity_field s k)).mul (hlast.pow_const 2)⟩,
    ⟨hlast, measurable_const⟩]

private theorem isStdGaussianCoord_cavityCoord (j : Fin M ⊕ Unit) :
    IsStdGaussianCoord cavLaw[N, M, 1] (cavityCoord j) (cavityLine j) := by
  rcases j with k | ⟨⟩
  · exact (((isStdGaussianCoord_gaussianReal.pi (μ := fun _ : Fin (N + 1) => gaussianReal 0 1)
      (j := Fin.last N)).pi (μ := fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) =>
        gaussianReal 0 1) (j := k)).prod_left).prod_right
  · exact isStdGaussianCoord_gaussianReal.prod_left

private theorem cavityLine_self (j : Fin M ⊕ Unit) (w : CavDis[N, M]) :
    cavityLine j w (cavityCoord j w) = w := by
  rcases j with k | ⟨⟩ <;> simp [cavityLine, cavityCoord]

/-- Moving one coordinate to `τ` increases the size of the disorder by at most `|τ|`. -/
private theorem size_cavityLine_le (j : Fin M ⊕ Unit) (w : CavDis[N, M]) (τ : ℝ) :
    size (cavityLine j w τ) ≤ size w + |τ| := by
  rcases j with k | ⟨⟩
  · have h1 (j i) : |update w.2.1 k (update (w.2.1 k) (Fin.last N) τ) j i| ≤
        |w.2.1 j i| + if j = k then (if i = Fin.last N then |τ| else 0) else 0 := by
      rcases eq_or_ne j k with rfl | hj
      · rcases eq_or_ne i (Fin.last N) with rfl | hi <;> simp [*]
      · simp [hj]
    have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 j i
    simp only [Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_ite_eq',
      Finset.sum_const_zero, Finset.mem_univ, ite_true] at h2
    dsimp only [cavityLine]
    linarith only [h2]
  · dsimp only [cavityLine]
    linarith only [abs_nonneg w.1]

/-- The derivatives of the energy of the cavity path and of its first derivative along the line of
a coordinate. The field is written as `√r` times a standard Gaussian coordinate. -/
private theorem hasDerivAt_cavity_energy_line (hu1 : Differentiable ℝ u)
    (hu2 : Differentiable ℝ (deriv u)) (t : ℝ) (j : Fin M ⊕ Unit) (w : CavDis[N, M])
    (x : ℝ^(N + 1)) (τ : ℝ) :
    HasDerivAt (fun q => -shcherbinaTirozziCavityHamiltonian κ h r rBar t
        (Real.sqrt r * (cavityLine j w q).1) (fun _ => u) (cavityLine j w q).2.1
          (cavityLine j w q).2.2 x)
      (cavityCoeff N M (Real.sqrt t) (Real.sqrt (1 - t) * Real.sqrt r) j *
        cavityEnergyDeriv u t j (cavityLine j w τ) x) τ ∧
    HasDerivAt (fun q => cavityEnergyDeriv u t j (cavityLine j w q) x)
      (cavityCoeff N M (Real.sqrt t) (Real.sqrt (1 - t) * Real.sqrt r) j *
        cavityEnergyDeriv₂ u t j (cavityLine j w τ) x) τ := by
  rcases j with k | ⟨⟩
  · -- the field of the `k`-th constraint is affine in `g_{k,N}`
    have hfield : HasDerivAt (fun q => cfield[N, t, (cavityLine (.inl k) w q).2.1, k, x])
        ((Real.sqrt (N + 1))⁻¹ * Real.sqrt t * x (Fin.last N)) τ := by
      simp only [cavityLine, update_self, update_of_ne (Fin.castSucc_lt_last _).ne]
      refine (((((hasDerivAt_id τ).mul_const (x (Fin.last N))).const_mul (Real.sqrt t)).const_add
        _).const_mul (Real.sqrt (N + 1))⁻¹).congr_deriv ?_
      ring
    have h1 (j : Fin M) : HasDerivAt
        (fun q => u cfield[N, t, (cavityLine (.inl k) w q).2.1, j, x])
        (if j = k then cavityCoeff N M (Real.sqrt t) (Real.sqrt (1 - t) * Real.sqrt r) (.inl k) *
          cavityEnergyDeriv u t (.inl k) (cavityLine (.inl k) w τ) x else 0) τ := by
      rcases eq_or_ne j k with rfl | hj
      · rw [ite_eq_left rfl]
        refine ((hu1 _).hasDerivAt.comp τ hfield).congr_deriv ?_
        dsimp only [cavityCoeff, cavityEnergyDeriv, Sum.elim_inl]
        ring
      · simp only [ite_eq_right hj, cavityLine, update_of_ne hj]
        exact hasDerivAt_const τ _
    have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => h1 j
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ k)] at h2
    refine ⟨(((((h2.const_sub (κ * ‖x‖ ^ 2)).sub_const (h * ∑ i, w.2.2 i * x i)).sub_const
      (x (Fin.last N) * (Real.sqrt (1 - t) * (Real.sqrt r * w.1)))).add_const
        ((1 - t) * ((r : ℝ) - rBar) * x (Fin.last N) ^ 2 / 2)).neg.congr_deriv (neg_neg _)),
      (((hu2 _).hasDerivAt.comp τ hfield).mul_const _).congr_deriv ?_⟩
    dsimp only [cavityCoeff, cavityEnergyDeriv₂, Sum.elim_inl]
    ring
  · refine ⟨((((((hasDerivAt_id τ).const_mul (Real.sqrt r)).const_mul
      (Real.sqrt (1 - t))).const_mul (x (Fin.last N))).const_sub (κ * ‖x‖ ^ 2 -
        ∑ k, u cfield[N, t, w.2.1, k, x] - h * ∑ i, w.2.2 i * x i)).add_const
          ((1 - t) * ((r : ℝ) - rBar) * x (Fin.last N) ^ 2 / 2)).neg.congr_deriv ?_,
      (hasDerivAt_const τ _).congr_deriv (mul_zero _).symm⟩
    dsimp only [cavityCoeff, cavityEnergyDeriv, Sum.elim_inr]
    ring

/-- One constant for the cavity path: it bounds `1`, `D`, `D₂` and `(r - r̄) / 2`, and it gives the
quadratic confinement of the energy in terms of the size of the standardized disorder, uniformly in
`t ∈ [0, 1]`. -/
private theorem exists_cavity_energy_bounds (M N : ℕ) (κ h : ℝ) (hrr : rBar ≤ r)
    (hu1 : Differentiable ℝ u) (hu0 : ∀ x, u x ≤ 0) {D : ℝ} (hD : ∀ x, |deriv u x| ≤ D) (D₂ : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ D ≤ C ∧ D₂ ≤ C ∧ ((r : ℝ) - rBar) / 2 ≤ C ∧
      ∀ t, 0 ≤ t → t ≤ 1 → ∀ (w : CavDis[N, M]) (x : ℝ^(N + 1)),
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t (Real.sqrt r * w.1) (fun _ => u) w.2.1
          w.2.2 x ≤ C * size w * ‖x‖ - κ * ‖x‖ ^ 2 ∧
        (‖x‖ ≤ 1 → -(C * size w) ≤ -shcherbinaTirozziCavityHamiltonian κ h r rBar t
          (Real.sqrt r * w.1) (fun _ => u) w.2.1 w.2.2 x) := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hrr0 : 0 ≤ ((r : ℝ) - rBar) / 2 := div_nonneg (sub_nonneg.2 hrr) zero_le_two
  obtain ⟨A, hA⟩ : ∃ A, A = 1 + |κ| + (2 * |h| + 2) + ((r : ℝ) - rBar) / 2 +
    ((∑ _k : Fin M, |u 0|) + D) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hA ▸ by positivity
  have hA1 : 0 ≤ A * (1 + Real.sqrt r) := by positivity
  have hD₂ := le_abs_self D₂
  have hD₂0 := abs_nonneg D₂
  refine ⟨A * (1 + Real.sqrt r) + (D + |D₂| + ((r : ℝ) - rBar) / 2 + 1), by linarith, by linarith,
    by linarith, by linarith, fun t ht0 ht1 w x => ?_⟩
  -- the size of the disorder with the field `√r z` is at most `1 + √r` times the size with `z`
  have h1 : 1 + |Real.sqrt r * w.1| + (∑ k, ∑ i, |w.2.1 k i|) + ∑ i, |w.2.2 i| ≤
      (1 + Real.sqrt r) * size w := by
    have h2 : 0 ≤ Real.sqrt r * (1 + (∑ k, ∑ i, |w.2.1 k i|) + ∑ i, |w.2.2 i|) := by positivity
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    linarith only [h2, abs_nonneg w.1]
  have h2 := (one_add_cavity_confinement_le κ h hrr (fun _ => u) hD0
    (Real.sqrt r * w.1, w.2)).trans ((mul_le_mul_of_nonneg_left h1 (hA ▸ hA0)).trans
      ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (hA ▸
        le_add_of_nonneg_right (by positivity) :
          _ ≤ A * (1 + Real.sqrt r) + (D + |D₂| + ((r : ℝ) - rBar) / 2 + 1)) (by positivity))))
  have h3 : 0 ≤ |h| * (∑ i, |w.2.2 i|) + |Real.sqrt r * w.1| := by positivity
  have h4 : 0 ≤ ∑ k : Fin M, (|u 0| + D * ∑ i, |w.2.1 k i|) := by positivity
  refine ⟨(neg_shcherbinaTirozziCavityHamiltonian_le κ h _ hrr ht0 ht1 (fun _ => hu0) w.2.1 w.2.2
    x).trans (sub_le_sub_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)) _), fun hx =>
      (neg_le_neg ?_).trans (le_neg_shcherbinaTirozziCavityHamiltonian_of_norm_le_one κ h _ hrr
        ht0 ht1 (fun _ => hu1) (fun _ => hD) w.2.1 w.2.2 hx)⟩
  · linarith only [h2, h3, h4, abs_nonneg κ, hrr0]
  · linarith only [h2, h3]

/-- The coefficients of the coordinates have bounded derivatives near a time in `(0, 1)`. -/
private theorem abs_cavityCoeff_le {t s : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hs0 : t / 2 ≤ s)
    (hs1 : s ≤ (1 + t) / 2) (c : ℝ) (j : Fin M ⊕ Unit) :
    |cavityCoeff N M (1 / (2 * Real.sqrt s)) (-(Real.sqrt c / (2 * Real.sqrt (1 - s)))) j| ≤
      (Real.sqrt (N + 1))⁻¹ * (1 / (2 * Real.sqrt (t / 2))) +
        Real.sqrt c / (2 * Real.sqrt ((1 - t) / 2)) := by
  have h1 : 0 < Real.sqrt (t / 2) := Real.sqrt_pos.2 (half_pos ht0)
  have h2 : 0 < Real.sqrt ((1 - t) / 2) := Real.sqrt_pos.2 (half_pos (sub_pos.2 ht1))
  rcases j with k | ⟨⟩
  · dsimp only [cavityCoeff, Sum.elim_inl]
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs0) zero_le_two)) (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))
  · dsimp only [cavityCoeff, Sum.elim_inr]
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by linarith only [hs1])) zero_le_two)).trans
        (le_add_of_nonneg_left (by positivity))

/-- Proposition 3.2.1 for the standardized disorder, before the coefficients are multiplied out. -/
private theorem hasDerivAt_integral_integral_pi_cavity_standardized [LinearOrder R] (hκ : 0 < κ)
    (hrr : rBar ≤ r) (hu0 : ∀ x, u x ≤ 0) (hu1 : Differentiable ℝ u)
    (hu2 : Differentiable ℝ (deriv u)) {D D₂ : ℝ} (hD : ∀ x, |deriv u x| ≤ D)
    (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {f : (R → ℝ^(N + 1)) → ℝ} (hf : Measurable f) {C : ℝ} {m : ℕ}
    (hfb : ∀ σ, |f σ| ≤ C * ∏ l, (1 + ‖σ l‖) ^ m)
    {G : ℝ → CavDis[N, M] → Measure (ℝ^(N + 1))}
    (hG : G = fun s w => gibbs⟨s, ((Real.sqrt r * w.1, w.2) : CavDis[N, M])⟩) :
    (∀ j, Integrable (fun w => replicaDiff (G t w) f fun x =>
        cavityEnergyDeriv₂ u t j w x + cavityEnergyDeriv u t j w x ^ 2) cavLaw[N, M, 1]) ∧
      (∀ j, Integrable (fun w => replicaPairAverage (G t w) f fun x y =>
        cavityEnergyDeriv u t j w x * cavityEnergyDeriv u t j w y) cavLaw[N, M, 1]) ∧
      HasDerivAt (fun s => ∫ w, ∫ σ, f σ ∂(Measure.pi fun _ : R => G s w) ∂cavLaw[N, M, 1])
        ((∫ w, replicaDiff (G t w) f (fun x => ((r : ℝ) - rBar) / 2 * x (Fin.last N) ^ 2)
            ∂cavLaw[N, M, 1]) +
          ∑ j, cavityCoeff N M (1 / (2 * Real.sqrt t))
              (-(Real.sqrt r / (2 * Real.sqrt (1 - t)))) j *
            cavityCoeff N M (Real.sqrt t) (Real.sqrt (1 - t) * Real.sqrt r) j *
            ((∫ w, replicaDiff (G t w) f (fun x => cavityEnergyDeriv₂ u t j w x +
                cavityEnergyDeriv u t j w x ^ 2) ∂cavLaw[N, M, 1]) +
              2 * ∫ w, replicaPairAverage (G t w) f (fun x y =>
                cavityEnergyDeriv u t j w x * cavityEnergyDeriv u t j w y)
                ∂cavLaw[N, M, 1])) t := by
  subst hG
  obtain ⟨C₀, hC1, hCD, hCD₂, hCr, hconf⟩ := exists_cavity_energy_bounds M N κ h hrr hu1 hu0 hD D₂
  have hlast : Measurable fun q : CavDis[N, M] × ℝ^(N + 1) => q.2 (Fin.last N) :=
    (measurable_cavity_coord _).comp measurable_snd
  have hsqrt : Measurable fun w : CavDis[N, M] => (√r * w.1, w.2) := by fun_prop
  have hC₂ {y z : ℝ} {x : ℝ^(N + 1)} (hy : |y| ≤ C₀) (hz : |z| ≤ 1 * (1 + ‖x‖) ^ 2) :
      |y * z| ≤ C₀ * (1 + ‖x‖) ^ 2 :=
    abs_mul_le_mul_of_abs_le hy (hz.trans_eq (one_mul _))
  have hs01 {s} (hs : s ∈ Set.Icc (t / 2) ((1 + t) / 2)) : 0 < s ∧ s < 1 :=
    ⟨by linarith only [hs.1, ht0], by linarith only [hs.2, ht1]⟩
  have hline := hasDerivAt_cavity_energy_line (N := N) (M := M) (κ := κ) (h := h) (r := r)
    (rBar := rBar) hu1 hu2 t
  refine (hasDerivAt_integral_integral_pi_tilted_of_gaussianCoord_of_confining
    (volume : Measure (ℝ^(N + 1))) hκ (fun w => (cavity_disorder_size_bounds w).1)
    (integrable_cavity_disorder_pow 1) isStdGaussianCoord_cavityCoord (fun j => ?_) cavityLine_self
    (fun j w => ?_) size_cavityLine_le
    (Icc_mem_nhds (by linarith) (by linarith) : Set.Icc (t / 2) ((1 + t) / 2) ∈ 𝓝 t)
    (e := fun s w x => -shcherbinaTirozziCavityHamiltonian κ h r rBar s (Real.sqrt r * w.1)
      (fun _ => u) w.2.1 w.2.2 x)
    (fun s _ => (measurable_cavity_exponent (fun _ => hu1.continuous.measurable) s).comp
      ((hsqrt.comp measurable_fst).prodMk measurable_snd))
    (v := fun _ _ x => ((r : ℝ) - rBar) / 2 * x (Fin.last N) ^ 2)
    (fun _ _ => (hlast.pow_const 2).const_mul _) (a := cavityEnergyDeriv u)
    (fun s _ j => (measurable_cavityEnergyDeriv u s j).1)
    (fun j => (measurable_cavityEnergyDeriv u t j).2)
    (b' := fun s => cavityCoeff N M (1 / (2 * Real.sqrt s))
      (-(Real.sqrt r / (2 * Real.sqrt (1 - s))))) (fun w x s hs => ?_)
    (fun j w x τ => (hline j w x τ).1) (fun j w x τ => (hline j w x τ).2)
    (fun s hs => abs_cavityCoeff_le ht0 ht1 hs.1 hs.2 r) (zero_le_one.trans hC1)
    (fun _ _ _ x => hC₂ ((abs_of_nonneg (div_nonneg (sub_nonneg.2 hrr) zero_le_two)).trans_le hCr)
      (abs_last_spin_le x).2) (fun s _ j w x => ?_) (fun j w x => ?_)
    (fun s hs w x => (hconf s (hs01 hs).1.le (hs01 hs).2.le w x).1)
    (fun s hs w x => (hconf s (hs01 hs).1.le (hs01 hs).2.le w x).2) hf hfb).2
  · rcases j with k | ⟨⟩
    exacts [show Measurable fun w : CavDis[N, M] => w.2.1 k (Fin.last N) by fun_prop,
      measurable_fst]
  · rcases j with k | ⟨⟩
    exacts [(cavity_disorder_size_bounds w).2.2.2.2 k, (cavity_disorder_size_bounds w).2.1]
  · refine (hasDerivAt_neg_shcherbinaTirozziCavityHamiltonian κ h r rBar _ (fun _ => hu1) w.2.1
      w.2.2 x (hs01 hs).1 (hs01 hs).2).congr_deriv ?_
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, cavityCoeff,
      cavityCoord, cavityEnergyDeriv, Sum.elim_inl, Sum.elim_inr]
    rw [add_comm (((r : ℝ) - rBar) / 2 * _), add_assoc]
    exact congrArg₂ _ (Finset.sum_congr rfl fun k _ => by ring) (by ring)
  · rcases j with k | ⟨⟩
    · exact hC₂ ((hD _).trans hCD) (abs_last_spin_le x).1
    · exact (abs_last_spin_le x).1.trans (mul_le_mul_of_nonneg_right hC1 (by positivity))
  · rcases j with k | ⟨⟩
    · exact hC₂ ((hD₂ _).trans hCD₂) (abs_last_spin_le x).2
    · exact abs_zero.trans_le (by positivity)

/-- The product of a coefficient and its derivative is one half of the derivative of its square: the
variance `t / (N + 1)` of the couplings, and the variance `(1 - t) r` of the field. -/
private theorem cavityCoeff_deriv_mul_cavityCoeff (r : ℝ≥0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (j : Fin M ⊕ Unit) :
    cavityCoeff N M (1 / (2 * √t)) (-(√r / (2 * √(1 - t)))) j *
        cavityCoeff N M √t (√(1 - t) * √r) j =
      Sum.elim (fun _ => ((N : ℝ) + 1)⁻¹ / 2) (fun _ => -((r : ℝ) / 2)) j := by
  have h1 := (Real.sqrt_pos.2 ht0).ne'
  have h2 := (Real.sqrt_pos.2 (sub_pos.2 ht1)).ne'
  have h3 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ N + 1)
  have h4 := Real.sq_sqrt r.coe_nonneg
  rcases j with k | ⟨⟩ <;> dsimp only [cavityCoeff, Sum.elim_inl, Sum.elim_inr] <;> field_simp
  · linarith only [h3]
  · linarith only [h4]

/-- Proposition 3.2.1 with one term for each Gaussian coordinate: the couplings `g_{k,N}` and the
field `y`, which is `√r` times a standard Gaussian variable. -/
private theorem hasDerivAt_integral_integral_pi_cavity_coord [LinearOrder R] (hκ : 0 < κ)
    (hrr : rBar ≤ r) (hu0 : ∀ x, u x ≤ 0) (hu1 : Differentiable ℝ u)
    (hu2 : Differentiable ℝ (deriv u)) {D D₂ : ℝ} (hD : ∀ x, |deriv u x| ≤ D)
    (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {f : (R → ℝ^(N + 1)) → ℝ} (hf : Measurable f) {C : ℝ} {m : ℕ}
    (hfb : ∀ σ, |f σ| ≤ C * ∏ l, (1 + ‖σ l‖) ^ m)
    {G : ℝ → CavDis[N, M] → Measure (ℝ^(N + 1))} (hG : ∀ s p, G s p = gibbs⟨s, p⟩) :
    (∀ j, Integrable (fun p => replicaDiff (G t p) f fun x =>
        cavityEnergyDeriv₂ u t j p x + cavityEnergyDeriv u t j p x ^ 2) cavLaw[N, M, r]) ∧
      (∀ j, Integrable (fun p => replicaPairAverage (G t p) f fun x y =>
        cavityEnergyDeriv u t j p x * cavityEnergyDeriv u t j p y) cavLaw[N, M, r]) ∧
      HasDerivAt (fun s => ∫ p, ∫ σ, f σ ∂(Measure.pi fun _ : R => G s p) ∂cavLaw[N, M, r])
        ((((r : ℝ) - rBar) / 2 * ∫ p, replicaDiff (G t p) f (fun x => x (Fin.last N) ^ 2)
            ∂cavLaw[N, M, r]) +
          ∑ j : Fin M ⊕ Unit, Sum.elim (fun _ => ((N : ℝ) + 1)⁻¹ / 2) (fun _ => -((r : ℝ) / 2)) j *
            ((∫ p, replicaDiff (G t p) f (fun x => cavityEnergyDeriv₂ u t j p x +
                cavityEnergyDeriv u t j p x ^ 2) ∂cavLaw[N, M, r]) +
              2 * ∫ p, replicaPairAverage (G t p) f (fun x y =>
                cavityEnergyDeriv u t j p x * cavityEnergyDeriv u t j p y)
                ∂cavLaw[N, M, r])) t := by
  obtain rfl : G = fun s p => gibbs⟨s, p⟩ := funext₂ hG
  obtain ⟨h₁, h₂, hder⟩ := hasDerivAt_integral_integral_pi_cavity_standardized (N := N) (M := M)
    (h := h) hκ hrr hu0 hu1 hu2 hD hD₂ ht0 ht1 hf hfb rfl
  have hTi {Ψ : CavDis[N, M] → ℝ} (hΨ : Measurable Ψ) :
      (Integrable (fun w : CavDis[N, M] => Ψ (√r * w.1, w.2)) cavLaw[N, M, 1] ↔
        Integrable Ψ cavLaw[N, M, r]) ∧
      ∫ w : CavDis[N, M], Ψ (√r * w.1, w.2) ∂cavLaw[N, M, 1] = ∫ p, Ψ p ∂cavLaw[N, M, r] :=
    have hT := measurePreserving_sqrt_mul_cavityDisorder N M r
    ⟨hT.integrable_comp hΨ.aestronglyMeasurable,
      hT.integral_comp_of_aestronglyMeasurable hΨ.aestronglyMeasurable⟩
  -- the derivatives of the energy do not depend on the field
  have e₁ (j) (w : CavDis[N, M]) :
      cavityEnergyDeriv u t j (√r * w.1, w.2) = cavityEnergyDeriv u t j w := by
    rcases j with k | ⟨⟩ <;> rfl
  have e₂ (j) (w : CavDis[N, M]) :
      cavityEnergyDeriv₂ u t j (√r * w.1, w.2) = cavityEnergyDeriv₂ u t j w := by
    rcases j with k | ⟨⟩ <;> rfl
  have hE (s) : Measurable (uncurry fun (p : CavDis[N, M]) (σ : ℝ^(N + 1)) =>
      -shcherbinaTirozziCavityHamiltonian κ h r rBar s p.1 (fun _ => u) p.2.1 p.2.2 σ) :=
    measurable_cavity_exponent (fun _ => hu1.continuous.measurable) s
  have ha (j) := measurable_cavityEnergyDeriv (N := N) (M := M) u t j
  have hDi {φ : CavDis[N, M] → ℝ^(N + 1) → ℝ} (hφ : Measurable (uncurry φ)) :=
    hTi (Ψ := fun p => replicaDiff gibbs⟨t, p⟩ f (φ p))
      (measurable_replicaDiff_tilted (hE t) hφ hf)
  have hD₁ (j) := hDi
    (φ := fun p x => cavityEnergyDeriv₂ u t j p x + cavityEnergyDeriv u t j p x ^ 2)
    (by simpa only [uncurry_def] using (ha j).2.fun_add ((ha j).1.pow_const 2))
  have hD₀ := (hDi (φ := fun _ x => x (Fin.last N) ^ 2)
    (((measurable_cavity_coord _).comp measurable_snd).pow_const 2)).2
  have hP (j) := hTi (Ψ := fun p => replicaPairAverage gibbs⟨t, p⟩ f fun x y =>
    cavityEnergyDeriv u t j p x * cavityEnergyDeriv u t j p y)
    (measurable_replicaPairAverage_tilted (hE t)
      (((ha j).1.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
        ((ha j).1.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))) hf)
  have hm (s) := (hTi (Ψ := fun p => ∫ σ, f σ ∂(Measure.pi fun _ : R => gibbs⟨s, p⟩))
    (measurable_integral_pi_tilted (ι := R) (hE s)
    (hf.comp measurable_snd))).2
  simp only [e₁, e₂] at hD₁ hP
  refine ⟨fun j => (hD₁ j).1.1 (h₁ j), fun j => (hP j).1.1 (h₂ j), (hder.congr_of_eventuallyEq
    (.of_forall fun s => (hm s).symm)).congr_deriv ?_⟩
  simp only [cavityCoeff_deriv_mul_cavityCoeff r ht0 ht1, replicaDiff_const_mul,
    integral_const_mul, (hD₁ _).2, (hP _).2, hD₀]

end Path

/-- **Talagrand, Proposition 3.2.1** (Eqs. (3.62)--(3.66)): for `κ > 0`, `r̄ ≤ r`, `u ≤ 0` with `u`
and `u'` differentiable and `u', u''` bounded, `t ∈ (0, 1)`, and a measurable observable `f` on
`(ℝ^(N+1))^R` of polynomial growth, the derivative of `ν_t (f) = 𝔼 ⟨f⟩_t` along the cavity path is
`(N + 1)⁻¹ ∑_k (𝔼 D (V_k) / 2 + 𝔼 P (U_k ⊗ U_k)) - (r 𝔼 P (ε ⊗ ε) + r̄ 𝔼 D (ε²) / 2)`, where
`D = replicaDiff G_t f`, `P = replicaPairAverage G_t f`, `ε` is the last spin, `U_k = u' (S_k) ε`
and `V_k = (u'' + u'²) (S_k) ε²`. In the book's notation, Term I is
`(N + 1)⁻¹ ∑_k 𝔼 [D (V_k) / 2]`, Term II is `(N + 1)⁻¹ ∑_k 𝔼 [P (U_k ⊗ U_k)]`, Term III is
`-r 𝔼 [P (ε ⊗ ε)]`, and Terms IV + V combine `-r 𝔼 [D (ε²) / 2] + (r - r̄) 𝔼 [D (ε²) / 2]` into
`-r̄ 𝔼 [D (ε²) / 2]`. -/
theorem hasDerivAt_integral_integral_pi_shcherbinaTirozziCavity [LinearOrder R] {κ h : ℝ}
    (hκ : 0 < κ) (r : ℝ≥0) {rBar : ℝ} (hrr : rBar ≤ r) {u : ℝ → ℝ} (hu0 : ∀ x, u x ≤ 0)
    (hu1 : Differentiable ℝ u) (hu2 : Differentiable ℝ (deriv u)) {D D₂ : ℝ}
    (hD : ∀ x, |deriv u x| ≤ D) (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) {f : (R → ℝ^(N + 1)) → ℝ} (hf : Measurable f) {C : ℝ} {m : ℕ}
    (hfb : ∀ σ, |f σ| ≤ C * ∏ l, (1 + ‖σ l‖) ^ m)
    {G : ℝ → CavDis[N, M] → Measure (ℝ^(N + 1))}
    (hG : ∀ s p, G s p = (volume : Measure (ℝ^(N + 1))).tilted fun σ =>
      -shcherbinaTirozziCavityHamiltonian κ h r rBar s p.1 (fun _ => u) p.2.1 p.2.2 σ)
    {U V : Fin M → CavDis[N, M] → ℝ^(N + 1) → ℝ}
    (hU : ∀ k p σ, U k p σ = deriv u cfield[N, t, p.2.1, k, σ] * σ (Fin.last N))
    (hV : ∀ k p σ, V k p σ = (deriv (deriv u) cfield[N, t, p.2.1, k, σ] +
      deriv u cfield[N, t, p.2.1, k, σ] ^ 2) * σ (Fin.last N) ^ 2) :
    (∀ k, Integrable (fun p => replicaDiff (G t p) f (V k p)) cavLaw[N, M, r]) ∧
      (∀ k, Integrable (fun p => replicaPairAverage (G t p) f (fun a b => U k p a * U k p b))
        cavLaw[N, M, r]) ∧
      Integrable (fun p => replicaPairAverage (G t p) f
        (fun a b => a (Fin.last N) * b (Fin.last N))) cavLaw[N, M, r] ∧
      Integrable (fun p => replicaDiff (G t p) f (fun σ => σ (Fin.last N) ^ 2)) cavLaw[N, M, r] ∧
      HasDerivAt (fun s => ∫ p, ∫ σ, f σ ∂(Measure.pi fun _ : R => G s p) ∂cavLaw[N, M, r])
        (((N : ℝ) + 1)⁻¹ * (∑ k : Fin M,
            ((∫ p, replicaDiff (G t p) f (V k p) ∂cavLaw[N, M, r]) / 2 +
            ∫ p, replicaPairAverage (G t p) f (fun a b => U k p a * U k p b) ∂cavLaw[N, M, r])) -
          (r * (∫ p, replicaPairAverage (G t p) f
              (fun a b => a (Fin.last N) * b (Fin.last N)) ∂cavLaw[N, M, r]) +
            rBar * (∫ p, replicaDiff (G t p) f (fun σ => σ (Fin.last N) ^ 2)
              ∂cavLaw[N, M, r]) / 2)) t := by
  obtain ⟨h₁, h₂, hder⟩ := hasDerivAt_integral_integral_pi_cavity_coord hκ hrr hu0 hu1 hu2 hD hD₂
    ht0 ht1 hf hfb hG
  have eU (k p) : cavityEnergyDeriv u t (.inl k) p = U k p := funext fun σ => (hU k p σ).symm
  have eV (k) (p : CavDis[N, M]) : (fun x => cavityEnergyDeriv₂ u t (.inl k) p x +
      cavityEnergyDeriv u t (.inl k) p x ^ 2) = V k p := by
    funext x
    rw [hV]
    dsimp only [cavityEnergyDeriv, cavityEnergyDeriv₂]
    ring
  have eε (p : CavDis[N, M]) : (fun x => cavityEnergyDeriv₂ u t (.inr ()) p x +
      cavityEnergyDeriv u t (.inr ()) p x ^ 2) = fun x => x (Fin.last N) ^ 2 :=
    funext fun _ => zero_add _
  have i₁ (k) := h₁ (.inl k)
  have i₂ (k) := h₂ (.inl k)
  have i₄ := h₁ (.inr ())
  have i₃ : Integrable (fun p => replicaPairAverage (G t p) f
    (fun a b => a (Fin.last N) * b (Fin.last N))) cavLaw[N, M, r] := h₂ (.inr ())
  simp only [eV] at i₁
  simp only [eU] at i₂
  simp only [eε] at i₄
  refine ⟨i₁, i₂, i₃, i₄, hder.congr_deriv ?_⟩
  have e₁ (k) := congrArg (fun φ => ∫ p, replicaDiff (G t p) f (φ p) ∂cavLaw[N, M, r])
    (funext (eV k))
  have e₂ (k) : ∫ p, replicaPairAverage (G t p) f (fun x y => cavityEnergyDeriv u t (.inl k) p x *
      cavityEnergyDeriv u t (.inl k) p y) ∂cavLaw[N, M, r] =
        ∫ p, replicaPairAverage (G t p) f (fun a b => U k p a * U k p b) ∂cavLaw[N, M, r] := by
    simp only [eU]
  have e₃ := congrArg (fun φ => ∫ p, replicaDiff (G t p) f (φ p) ∂cavLaw[N, M, r]) (funext eε)
  have e₄ : ∫ p, replicaPairAverage (G t p) f (fun x y => cavityEnergyDeriv u t (.inr ()) p x *
      cavityEnergyDeriv u t (.inr ()) p y) ∂cavLaw[N, M, r] = ∫ p, replicaPairAverage (G t p) f
        (fun a b => a (Fin.last N) * b (Fin.last N)) ∂cavLaw[N, M, r] := rfl
  simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
    Sum.elim_inl, Sum.elim_inr, e₁, e₂, e₃, e₄, Finset.mul_sum]
  rw [← add_assoc, add_right_comm, add_comm, sub_eq_add_neg]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => by ring) (by ring)

/-- An integrable bound uniform over the cavity path for polynomially bounded observables. -/
private theorem exists_integrable_bound_integral_pi_shcherbinaTirozziCavity {κ h : ℝ} (hκ : 0 < κ)
    (r : ℝ≥0) {rBar : ℝ} (hrr : rBar ≤ r)
    {u : ℝ → ℝ} (hu0 : ∀ x, u x ≤ 0) (hu1 : Differentiable ℝ u)
    {D : ℝ} (hD : ∀ x, |deriv u x| ≤ D)
    {f : CavDis[N, M] → (R → ℝ^(N + 1)) → ℝ} {C : ℝ} {m : ℕ}
    (hfb : ∀ p σ, |f p σ| ≤ C * ∏ l, (1 + ‖σ l‖) ^ m) :
    let G (s : ℝ) (p : CavDis[N, M]) : Measure (ℝ^(N + 1)) :=
      volume.tilted fun σ =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar s p.1 (fun _ => u) p.2.1 p.2.2 σ
    ∃ B : CavDis[N, M] → ℝ, Integrable B cavLaw[N, M, r] ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ p : CavDis[N, M], ‖∫ σ : R → ℝ^(N + 1), f p σ ∂(Measure.pi fun _ : R => G t p)‖ ≤ B p := by
  intro G
  have hum : Measurable u := hu1.continuous.measurable
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hfb 0 0))
    (Finset.prod_pos fun _ _ => by positivity)
  obtain ⟨A0, -, hA0⟩ := exists_integral_one_add_norm_pow_cavity_le (N := N) (M := M) (κ := κ)
    (h := h) (r := r) (rBar := rBar) (u := u) hκ hrr hu1 hu0 hD m
  have hdom_out : Integrable (fun p : CavDis[N, M] => C * A0 ^ Fintype.card R *
      size p ^ (m * Fintype.card R)) cavLaw[N, M, r] :=
    (integrable_cavity_disorder_pow r (m * Fintype.card R)).const_mul _
  have hbound_out : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ p : CavDis[N, M], ‖∫ σ : R → ℝ^(N + 1), f p σ ∂(Measure.pi fun _ : R => G t p)‖ ≤
        C * A0 ^ Fintype.card R * size p ^ (m * Fintype.card R) := by
    intro t ht p
    rw [Real.norm_eq_abs]
    have h1 := abs_integral_pi_tilted_le_of_confining (μ := volume) hκ
      (measurable_cavity_exponent_apply (κ := κ) (h := h) (r := r) (rBar := rBar) hum t p)
      (cavity_exponent_le (κ := κ) (h := h) hrr hu0 ht.1 ht.2 p) (hfb p)
    refine h1.trans ?_
    have h2 := pow_le_pow_left₀ (integral_nonneg fun _ => by positivity)
      (hA0 t ht.1 ht.2 p) (Fintype.card R)
    rw [mul_pow, ← pow_mul] at h2
    exact (mul_le_mul_of_nonneg_left h2 hC0).trans_eq (by ring)
  exact ⟨_, hdom_out, hbound_out⟩

/-- A polynomially bounded replica observable has an integrable cavity Gibbs expectation. -/
theorem integrable_integral_pi_shcherbinaTirozziCavity {κ h : ℝ} (hκ : 0 < κ)
    (r : ℝ≥0) {rBar : ℝ} (hrr : rBar ≤ r) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    {u : ℝ → ℝ} (hu0 : ∀ x, u x ≤ 0) (hu1 : Differentiable ℝ u)
    {D : ℝ} (hD : ∀ x, |deriv u x| ≤ D)
    {f : CavDis[N, M] → (R → ℝ^(N + 1)) → ℝ} {C : ℝ} {m : ℕ}
    (hfb : ∀ p σ, |f p σ| ≤ C * ∏ l, (1 + ‖σ l‖) ^ m)
    (hf : Measurable fun p : CavDis[N, M] × (R → ℝ^(N + 1)) => f p.1 p.2) :
    let G (s : ℝ) (p : CavDis[N, M]) : Measure (ℝ^(N + 1)) :=
      volume.tilted fun σ =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar s p.1 (fun _ => u) p.2.1 p.2.2 σ
    Integrable (fun p : CavDis[N, M] => ∫ σ : R → ℝ^(N + 1), f p σ
      ∂(Measure.pi fun _ : R => G t p)) cavLaw[N, M, r] := by
  intro G
  obtain ⟨B, hBi, hB⟩ :=
    exists_integrable_bound_integral_pi_shcherbinaTirozziCavity hκ r hrr hu0 hu1 hD hfb
  have hmeas : Measurable fun p : CavDis[N, M] =>
      ∫ σ : R → ℝ^(N + 1), f p σ ∂(Measure.pi fun _ : R => G t p) :=
    measurable_integral_pi_tilted
      (measurable_cavity_exponent (κ := κ) (h := h) (r := r) (rBar := rBar)
        (fun _ => hu1.continuous.measurable) t) hf
  exact hBi.mono' hmeas.aestronglyMeasurable (ae_of_all _ (hB t ht))

/-- A polynomially bounded replica observable is integrable under the replicated cavity Gibbs
measure for every disorder. -/
theorem integrable_pi_shcherbinaTirozziCavity {κ h : ℝ} (hκ : 0 < κ) {r : ℝ≥0} {rBar : ℝ}
    (hrr : rBar ≤ r) {t : ℝ} (ht : t ∈ Set.Icc 0 1) {u : ℝ → ℝ} (hu : Measurable u)
    (hu0 : ∀ x, u x ≤ 0) {f : (R → ℝ^(N + 1)) → ℝ} (hf : Measurable f) {C : ℝ} {m : ℕ}
    (hfb : ∀ σ, |f σ| ≤ C * ∏ l, (1 + ‖σ l‖) ^ m) (d : CavDis[N, M]) :
    Integrable f (Measure.pi fun _ : R => cavGibbs[N, M, κ, h, r, rBar, t, u, d]) :=
  integrable_pi_tilted_of_confining hκ
    (measurable_cavity_exponent_apply hu t d).aestronglyMeasurable
    (cavity_exponent_le hrr hu0 ht.1 ht.2 d) hf.aestronglyMeasurable hfb

/-- The quenched average of a polynomially bounded replica observable is at most the square root of
the quenched average of its square. -/
theorem abs_integral_shcherbinaTirozziCavity_le_sqrt_integral_sq {κ h : ℝ} (hκ : 0 < κ)
    (r : ℝ≥0) {rBar : ℝ} (hrr : rBar ≤ r) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    {u : ℝ → ℝ} (hu0 : ∀ x, u x ≤ 0) (hu1 : Differentiable ℝ u)
    {D : ℝ} (hD : ∀ x, |deriv u x| ≤ D) {f : (R → ℝ^(N + 1)) → ℝ} (hf : Measurable f)
    {C : ℝ} {m : ℕ} (hfb : ∀ σ, |f σ| ≤ C * ∏ l, (1 + ‖σ l‖) ^ m) :
    |∫ d, ∫ σ, f σ ∂(Measure.pi fun _ : R => cavGibbs[N, M, κ, h, r, rBar, t, u, d])
        ∂cavLaw[N, M, r]| ≤
      Real.sqrt (∫ d, ∫ σ, f σ ^ 2
        ∂(Measure.pi fun _ : R => cavGibbs[N, M, κ, h, r, rBar, t, u, d]) ∂cavLaw[N, M, r]) := by
  have hum := hu1.continuous.measurable
  have (d : CavDis[N, M]) : IsProbabilityMeasure cavGibbs[N, M, κ, h, r, rBar, t, u, d] :=
    isProbabilityMeasure_shcherbinaTirozziCavityGibbs hκ hrr ht.2 (fun _ => hum) (fun _ => hu0)
      d.2.1 d.2.2
  have hsq (σ : R → ℝ^(N + 1)) : |f σ ^ 2| ≤ C * C * ∏ l, (1 + ‖σ l‖) ^ (m + m) := by
    rw [sq]
    exact abs_mul_le_mul_prod_one_add_norm_pow (hfb σ) (hfb σ)
  exact (integrable_and_abs_integral_integral_le_sqrt (U := fun _ => f)
    (fun d => (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
      (integrable_pi_shcherbinaTirozziCavity hκ hrr ht hum hu0 (hf.pow_const 2) hsq d))
    (integrable_integral_pi_shcherbinaTirozziCavity hκ r hrr ht hu0 hu1 hD (fun _ => hfb)
      (hf.comp measurable_snd)).aestronglyMeasurable
    (integrable_integral_pi_shcherbinaTirozziCavity hκ r hrr ht hu0 hu1 hD (fun _ => hsq)
      ((hf.pow_const 2).comp measurable_snd))).2

/-- Site averaging for physical Gibbs replicas with a polynomially bounded observable.
Confinement and the bound on the first derivative of the potential give the two integrability
facts used by `integral_integral_pi_mul_last_eq_mul_overlap`. -/
theorem integral_integral_pi_mul_last_eq_mul_overlap_of_polynomial_growth
    {N M : ℕ} {κ h : ℝ} (hκ : 0 < κ) {u : ℝ → ℝ} (hu0 : ∀ x, u x ≤ 0)
    (hu1 : Differentiable ℝ u) {D : ℝ} (hD : ∀ x, |deriv u x| ≤ D)
    {R : Type*} [Fintype R] (a b : R) {F : (R → ℝ^(N + 1)) → ℝ} (hFm : Measurable F)
    {C : ℝ} {m : ℕ} (hFb : ∀ σ, |F σ| ≤ C * ∏ l, (1 + ‖σ l‖) ^ m)
    (hF : ∀ (π : Equiv.Perm (Fin (N + 1))) σ,
      F (fun r => (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π).symm (σ r)) = F σ) :
    let P := (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
    let G (d : (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
      (volume : Measure (ℝ^(N + 1))).tilted fun σ =>
        -shcherbinaTirozziHamiltonian κ h (fun _ => u) d.1 d.2 σ
    (∫ d, ∫ σ, F σ * (σ a (Fin.last N) * σ b (Fin.last N))
        ∂(Measure.pi fun _ : R => G d) ∂P) =
      ∫ d, ∫ σ, F σ * (((N : ℝ) + 1)⁻¹ * ∑ i, σ a i * σ b i)
        ∂(Measure.pi fun _ : R => G d) ∂P := by
  intro P G
  have hum : Measurable u := hu1.continuous.measurable
  let Φ (i : Fin (N + 1)) (σ : R → ℝ^(N + 1)) := F σ * (σ a i * σ b i)
  have hcoord (i : Fin (N + 1)) (r : R) : Measurable fun σ : R → ℝ^(N + 1) => σ r i := by
    fun_prop
  have hΦm (i) : Measurable (Φ i) := hFm.mul ((hcoord i a).mul (hcoord i b))
  have hε (i : Fin (N + 1)) (r : R) (σ : R → ℝ^(N + 1)) :
      |σ r i| ≤ 1 * ∏ l, (1 + ‖σ l‖) ^ 1 :=
    abs_comp_eval_le_prod (f := fun x : ℝ^(N + 1) => x i) (fun x => by
      rw [one_mul, pow_one]
      exact ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le x i)).trans
        (le_add_of_nonneg_left zero_le_one)) σ r
  have hΦb (i : Fin (N + 1)) (σ : R → ℝ^(N + 1)) :
      |Φ i σ| ≤ C * (1 * 1) * ∏ l, (1 + ‖σ l‖) ^ (m + (1 + 1)) :=
    abs_mul_le_mul_prod_one_add_norm_pow (hFb σ)
      (abs_mul_le_mul_prod_one_add_norm_pow (hε i a σ) (hε i b σ))
  refine integral_integral_pi_mul_last_eq_mul_overlap κ h a b F hF
    (fun i d => ?_) (fun i => ?_)
  · have hconf (x : ℝ^(N + 1)) : -shcherbinaTirozziHamiltonian κ h (fun _ => u) d.1 d.2 x ≤
        0 + (|h| * ∑ j, |d.2 j|) * ‖x‖ - κ * ‖x‖ ^ 2 := by
      have := neg_shcherbinaTirozziCavityHamiltonian_le κ h 0 (r := 0) (rBar := 0) (t := 1)
        le_rfl zero_le_one le_rfl (fun _ => hu0) d.1 d.2 x
      simpa only [shcherbinaTirozziCavityHamiltonian_one, abs_zero, add_zero, zero_add]
        using this
    exact integrable_pi_tilted_of_confining (μ := volume) hκ
      (measurable_shcherbinaTirozziHamiltonian_apply κ h (fun _ => hum)
        d.1 d.2).neg.aestronglyMeasurable hconf
      (hΦm i).aestronglyMeasurable (fun σ => (Real.norm_eq_abs _).trans_le (hΦb i σ))
  · have hcav := integrable_integral_pi_shcherbinaTirozziCavity (N := N) (M := M) (R := R)
      (h := h) hκ 0 (rBar := 0) le_rfl (t := 1) ⟨zero_le_one, le_rfl⟩ hu0 hu1 hD
      (f := fun _ => Φ i) (fun _ σ => hΦb i σ) ((hΦm i).comp measurable_snd)
    simp only [shcherbinaTirozziCavityHamiltonian_one] at hcav
    have hm : Measurable fun d => ∫ σ, Φ i σ ∂(Measure.pi fun _ : R => G d) :=
      measurable_integral_pi_tilted
        (measurable_shcherbinaTirozziHamiltonian κ h (fun _ => hum)).neg
        ((hΦm i).comp measurable_snd)
    exact (measurePreserving_snd.integrable_comp hm.aestronglyMeasurable).1 hcav

/-- **Continuity on `[0, 1]` of `t ↦ ν_t(f)`** along the cavity path (including both endpoints
`t = 0` and `t = 1`), for any measurable replica observable `f` of polynomial growth. -/
theorem continuousOn_integral_integral_pi_shcherbinaTirozziCavity {κ h : ℝ} (hκ : 0 < κ)
    (r : ℝ≥0) {rBar : ℝ} (hrr : rBar ≤ r) {u : ℝ → ℝ} (hu0 : ∀ x, u x ≤ 0)
    (hu1 : Differentiable ℝ u) {D : ℝ} (hD : ∀ x, |deriv u x| ≤ D)
    {f : (R → ℝ^(N + 1)) → ℝ} (hf : Measurable f) {C : ℝ} {m : ℕ}
    (hfb : ∀ σ, |f σ| ≤ C * ∏ l, (1 + ‖σ l‖) ^ m) :
    ContinuousOn
      (fun t => ∫ p : CavDis[N, M], ∫ σ : R → ℝ^(N + 1), f σ
        ∂(Measure.pi fun _ : R => (volume : Measure (ℝ^(N + 1))).tilted fun σ =>
          -shcherbinaTirozziCavityHamiltonian κ h r rBar t p.1 (fun _ => u) p.2.1 p.2.2 σ)
        ∂cavLaw[N, M, r])
      (Set.Icc 0 1) := by
  have hum : Measurable u := hu1.continuous.measurable
  have huc : Continuous u := hu1.continuous
  obtain ⟨B, hB, hle⟩ := exists_integrable_bound_integral_pi_shcherbinaTirozziCavity
    (N := N) (M := M) hκ r hrr hu0 hu1 hD (f := fun _ => f) (fun _ => hfb)
  refine continuousOn_of_dominated (fun t _ => (measurable_integral_pi_tilted
    (measurable_cavity_exponent (κ := κ) (h := h) (r := r) (rBar := rBar) (fun _ => hum) t)
    (hf.comp measurable_snd)).aestronglyMeasurable) (fun t ht => ae_of_all _ (hle t ht)) hB
    (ae_of_all _ fun p => ?_)
  refine continuousOn_integral_pi_tilted_of_confining (μ := volume) hκ (A := 0)
    (B := |h| * (∑ i, |p.2.2 i|) + |p.1|) (Ψ := fun _ => f)
    (fun t _ => measurable_cavity_exponent_apply (κ := κ) (h := h) (r := r) (rBar := rBar) hum t p)
    (fun t ht σ => ?_) (fun σ => ?_) (fun _ _ => hf.aestronglyMeasurable) (fun _ _ => hfb)
    fun _ => continuousOn_const
  · exact cavity_exponent_le hrr hu0 ht.1 ht.2 p σ
  · simp only [shcherbinaTirozziCavityHamiltonian_def]
    exact Continuous.continuousOn (by fun_prop)

end SpinGlasses

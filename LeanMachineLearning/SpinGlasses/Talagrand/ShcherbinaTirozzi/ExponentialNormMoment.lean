/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.GramKernel
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ExpMoment
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MeanAbsoluteDeviation

import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.DisorderConcentration
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.OverlapNotation
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.PathOverlapConcentration
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.Convexity
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfined
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.Moments

/-!
# Exponential moments of the self-overlap in the Shcherbina--Tirozzi model

For a system with one potential per constraint, the self-overlap `R₁₁ = ‖σ‖² / N` has bounded
exponential moments of every order under the averaged Gibbs measure, once `N` is large. The error
terms which compare the overlaps with their means and carry an exponential weight in `R₁₁` are
therefore of order `1 / √N`.

## Main declarations

* `SpinGlasses.exists_integral_exp_mul_selfOverlap_shcherbinaTirozziGibbs_le`:
  `𝔼⟨exp (t R₁₁)⟩ ≤ C` for `N ≥ N₀`.
* `SpinGlasses.shcherbinaTirozzi_overlap_nonneg_and_le_selfOverlap`: `0 ≤ 𝔼⟨R₁₂⟩ ≤ 𝔼⟨R₁₁⟩`.
* `SpinGlasses.exists_weighted_overlap_error_le`: the weighted error is at most `K / √N`.
-/

public section

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace Real SpinGlasses.DisorderNotation

namespace SpinGlasses

open scoped ConstraintOverlaps

/-- An exponential moment of `‖σ‖² / N` at fixed disorder follows from the moment of
`exp (κ ‖σ‖² / 2)` by Jensen's inequality. -/
private theorem integrable_exp_and_integral_le_of_half_sq_norm {N : ℕ} {κ κ₀ t K B : ℝ}
    {G : Measure (ℝ^N)} [IsProbabilityMeasure G] (hN : (0 : ℝ) < N) (hκ₀ : 0 < κ₀) (hκ : κ₀ ≤ κ)
    (ht : 0 ≤ t) (hKB : 0 ≤ K * B) (hp : 2 * t / (κ * N) ≤ 1)
    (hi : Integrable (fun σ : ℝ^N => Real.exp (κ / 2 * ‖σ‖ ^ 2)) G)
    (hle : ∫ σ : ℝ^N, Real.exp (κ / 2 * ‖σ‖ ^ 2) ∂G ≤ Real.exp (K * B)) :
    Integrable (fun σ : ℝ^N => Real.exp (t * ((N : ℝ)⁻¹ * ‖σ‖ ^ 2))) G ∧
      ∫ σ : ℝ^N, Real.exp (t * ((N : ℝ)⁻¹ * ‖σ‖ ^ 2)) ∂G ≤
        Real.exp (8 * t * K / (κ₀ * N) * (B / 4)) := by
  have hκ0 := hκ₀.trans_le hκ
  have h := integral_exp_mul_le_exp_mul_of_integral_exp_le (s := 2 * t / (κ * N)) (by positivity)
    hp hi hle
  have e (x : ℝ^N) : 2 * t / (κ * N) * (κ / 2 * ‖x‖ ^ 2) = t * ((N : ℝ)⁻¹ * ‖x‖ ^ 2) := by
    field_simp
  simp only [e] at h
  refine ⟨h.1, h.2.trans (Real.exp_le_exp.2 ?_)⟩
  calc 2 * t / (κ * N) * (K * B) ≤ 2 * t / (κ₀ * N) * (K * B) := by gcongr
    _ = 8 * t * K / (κ₀ * N) * (B / 4) := by ring

/-- The self-overlap `‖σ‖² / N` has bounded exponential moments of every order `t` under the
averaged Gibbs measure, for `N ≥ N₀`, uniformly in the potentials. -/
theorem exists_integral_exp_mul_selfOverlap_shcherbinaTirozziGibbs_le (κ₀ h₀ D : ℝ)
    (hκ₀ : 0 < κ₀) {t : ℝ} (ht : 0 ≤ t) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ 0 < N₀ ∧ ∀ (N M : ℕ) (κ h : ℝ) (u : Fin M → ℝ → ℝ),
      N₀ ≤ N → κ₀ ≤ κ → |h| ≤ h₀ → M ≤ 10 * N → (∀ k, Measurable (u k)) →
      (∀ k x, u k x ≤ 0) → (∀ k x, -D * (1 + |x|) ≤ u k x) →
      (∀ d : Dis[N, M], Integrable (fun σ : ℝ^N => Real.exp (t * ((N : ℝ)⁻¹ * ‖σ‖ ^ 2)))
        gibbs[κ, h, u, d]) ∧
      Integrable (fun d : Dis[N, M] => ∫ σ : ℝ^N, Real.exp (t * ((N : ℝ)⁻¹ * ‖σ‖ ^ 2))
        ∂gibbs[κ, h, u, d]) law[N, M] ∧
      ∫ d : Dis[N, M], ∫ σ : ℝ^N, Real.exp (t * ((N : ℝ)⁻¹ * ‖σ‖ ^ 2))
        ∂gibbs[κ, h, u, d] ∂law[N, M] ≤ C := by
  obtain ⟨K, hK, hK'⟩ :=
    exists_integral_exp_half_sq_norm_shcherbinaTirozziGibbs_le_exp κ₀ h₀ D hκ₀
  refine ⟨Real.exp (32 * t * K / κ₀), ⌈2 * t / κ₀⌉₊ + ⌈8 * t * K / κ₀⌉₊ + 1, (Real.exp_pos _).le,
    by omega, fun N M κ h u hN hκ hh hM hu hu0 hD => ?_⟩
  have hκ0 := hκ₀.trans_le hκ
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h1 : 2 * t / κ₀ ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
  have h2 : 8 * t * K / κ₀ ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
  rw [div_le_iff₀ hκ₀] at h1 h2
  have hp1 : 2 * t / (κ * N) ≤ 1 := by
    rw [div_le_one (by positivity), mul_comm κ]
    exact h1.trans (mul_le_mul_of_nonneg_left hκ hN0.le)
  have hp2 : 8 * t * K / (κ₀ * N) ≤ 1 := by
    rw [div_le_one (by positivity), mul_comm κ₀]
    exact h2
  let B (d : Dis[N, M]) : ℝ := N + Real.sqrt (∑ k, ∑ i, d.1 k i ^ 2) + ∑ i, d.2 i ^ 2
  have hB (d : Dis[N, M]) : 0 ≤ B d := by
    have : 0 ≤ ∑ i, d.2 i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  have hquenched (d : Dis[N, M]) :
      Integrable (fun σ : ℝ^N => Real.exp (t * ((N : ℝ)⁻¹ * ‖σ‖ ^ 2))) gibbs[κ, h, u, d] ∧
      ∫ σ : ℝ^N, Real.exp (t * ((N : ℝ)⁻¹ * ‖σ‖ ^ 2)) ∂gibbs[κ, h, u, d] ≤
        Real.exp (8 * t * K / (κ₀ * N) * (B d / 4)) := by
    have : IsProbabilityMeasure gibbs[κ, h, u, d] :=
      isProbabilityMeasure_shcherbinaTirozziGibbs hκ0 hu hu0 d.1 d.2
    exact integrable_exp_and_integral_le_of_half_sq_norm hN0 hκ₀ hκ ht (mul_nonneg hK (hB d)) hp1
      (integral_exp_half_sq_norm_shcherbinaTirozziGibbs_le (h := h) hκ0 hu hu0 d.1 d.2).1
      (hK' N M κ h u d.1 d.2 hκ hh hM hu hu0 hD)
  have hrad := integral_exp_shcherbinaTirozzi_radius_div_four_le (N := N) (M := M) (by omega)
  have h4 := integral_exp_mul_le_exp_mul_of_integral_exp_le (s := 8 * t * K / (κ₀ * N))
    (by positivity) hp2 hrad.1 hrad.2
  have hm : Measurable fun d : Dis[N, M] => ∫ σ : ℝ^N, Real.exp (t * ((N : ℝ)⁻¹ * ‖σ‖ ^ 2))
      ∂gibbs[κ, h, u, d] :=
    measurable_integral_tilted (measurable_shcherbinaTirozziHamiltonian κ h hu).neg (by fun_prop)
  have hi := h4.1.mono' hm.aestronglyMeasurable (ae_of_all _ fun d => by
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le)]
    exact (hquenched d).2)
  refine ⟨fun d => (hquenched d).1, hi, (integral_mono hi h4.1 fun d => (hquenched d).2).trans
    (h4.2.trans_eq (congrArg Real.exp ?_))⟩
  field_simp
  ring

/-- The Gibbs average of the overlap of two replicas is a multiple of `∑ i, ⟨σ i⟩²`. -/
theorem integral_mul_inner_shcherbinaTirozziGibbs {N M : ℕ} {κ h : ℝ} (hκ : 0 < κ)
    {u : Fin M → ℝ → ℝ} (hu : ∀ k, Measurable (u k)) (hu0 : ∀ k x, u k x ≤ 0) (c : ℝ)
    (d : Dis[N, M]) :
    ∫ p : ℝ^N × ℝ^N, c * ⟪p.1, p.2⟫ ∂(gibbs[κ, h, u, d].prod gibbs[κ, h, u, d]) =
      c * ∑ i, (∫ x : ℝ^N, x i ∂gibbs[κ, h, u, d]) ^ 2 :=
  (integral_const_mul _ _).trans (congrArg (c * ·) (integral_prod_inner_eq_sum_sq_integral_apply
    ((memLp_id_shcherbinaTirozziGibbs hκ hu hu0 d.1 d.2).integrable one_le_two)))

/-- The mean overlap `q = 𝔼⟨R₁₂⟩` and the mean self-overlap `ρ = 𝔼⟨R₁₁⟩` satisfy `0 ≤ q ≤ ρ`, and
`ρ` is at most the mean of `exp R₁₁`. -/
theorem shcherbinaTirozzi_overlap_nonneg_and_le_selfOverlap {N M : ℕ} {κ h C : ℝ} (hκ : 0 < κ)
    {u : Fin M → ℝ → ℝ} (hu : ∀ k, Measurable (u k)) (hu0 : ∀ k x, u k x ≤ 0)
    (hexp : ∀ d : Dis[N, M], Integrable (fun σ : ℝ^N => Real.exp (1 * ((N : ℝ)⁻¹ * ‖σ‖ ^ 2)))
      gibbs[κ, h, u, d])
    (hexpi : Integrable (fun d : Dis[N, M] => ∫ σ : ℝ^N, Real.exp (1 * ((N : ℝ)⁻¹ * ‖σ‖ ^ 2))
      ∂gibbs[κ, h, u, d]) law[N, M])
    (hC : ∫ d : Dis[N, M], ∫ σ : ℝ^N, Real.exp (1 * ((N : ℝ)⁻¹ * ‖σ‖ ^ 2))
      ∂gibbs[κ, h, u, d] ∂law[N, M] ≤ C) :
    0 ≤ ∫ d : Dis[N, M], ∫ p : ℝ^N × ℝ^N, (N : ℝ)⁻¹ * ⟪p.1, p.2⟫
        ∂(gibbs[κ, h, u, d].prod gibbs[κ, h, u, d]) ∂law[N, M] ∧
      ∫ d : Dis[N, M], ∫ p : ℝ^N × ℝ^N, (N : ℝ)⁻¹ * ⟪p.1, p.2⟫
        ∂(gibbs[κ, h, u, d].prod gibbs[κ, h, u, d]) ∂law[N, M] ≤
          ∫ d : Dis[N, M], ∫ σ : ℝ^N, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂gibbs[κ, h, u, d] ∂law[N, M] ∧
      ∫ d : Dis[N, M], ∫ σ : ℝ^N, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂gibbs[κ, h, u, d] ∂law[N, M] ≤ C := by
  have hmem (d : Dis[N, M]) : MemLp (fun σ : ℝ^N => σ) 2 gibbs[κ, h, u, d] :=
    memLp_id_shcherbinaTirozziGibbs hκ hu hu0 d.1 d.2
  have hq (d : Dis[N, M]) : ∫ p : ℝ^N × ℝ^N, (N : ℝ)⁻¹ * ⟪p.1, p.2⟫
      ∂(gibbs[κ, h, u, d].prod gibbs[κ, h, u, d]) =
        (N : ℝ)⁻¹ * ∑ i, (∫ x : ℝ^N, x i ∂gibbs[κ, h, u, d]) ^ 2 :=
    integral_mul_inner_shcherbinaTirozziGibbs hκ hu hu0 _ d
  have hRe (d : Dis[N, M]) : ∫ σ : ℝ^N, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂gibbs[κ, h, u, d] ≤
      ∫ σ : ℝ^N, Real.exp (1 * ((N : ℝ)⁻¹ * ‖σ‖ ^ 2)) ∂gibbs[κ, h, u, d] :=
    integral_mono_of_nonneg (ae_of_all _ fun σ => by positivity) (hexp d) (ae_of_all _ fun σ => by
      have := Real.add_one_le_exp (1 * ((N : ℝ)⁻¹ * ‖σ‖ ^ 2))
      linarith only [this])
  have hR0 (d : Dis[N, M]) : 0 ≤ ∫ σ : ℝ^N, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂gibbs[κ, h, u, d] :=
    integral_nonneg fun _ => by positivity
  have hRm : Measurable fun d : Dis[N, M] => ∫ σ : ℝ^N, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂gibbs[κ, h, u, d] :=
    measurable_integral_tilted (measurable_shcherbinaTirozziHamiltonian κ h hu).neg (by fun_prop)
  have hRi := hexpi.mono' hRm.aestronglyMeasurable (ae_of_all _ fun d => by
    rw [Real.norm_of_nonneg (hR0 d)]
    exact hRe d)
  simp_rw [hq]
  obtain ⟨h1, h2⟩ := shcherbinaTirozzi_overlap_nonneg_and_le hκ hu hu0 (fun _ => rfl) hRi
  exact ⟨h1, h2, (integral_mono hRi hexpi hRe).trans hC⟩

/-- Under the Gibbs measure the centered self-overlap and the centered overlap have moments of
all orders. -/
theorem memLp_shcherbinaTirozzi_overlaps_sub {N M : ℕ} {κ h : ℝ} (hκ : 0 < κ)
    {u : Fin M → ℝ → ℝ} (hu : ∀ k, Measurable (u k)) (hu0 : ∀ k x, u k x ≤ 0) (d : Dis[N, M])
    (ρ q : ℝ) (r : NNReal) :
    MemLp (fun σ : ℝ^N => (N : ℝ)⁻¹ * ‖σ‖ ^ 2 - ρ) r gibbs[κ, h, u, d] ∧
      MemLp (fun p : ℝ^N × ℝ^N => (N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - q) r
        (gibbs[κ, h, u, d].prod gibbs[κ, h, u, d]) := by
  have hprob : IsProbabilityMeasure gibbs[κ, h, u, d] :=
    isProbabilityMeasure_shcherbinaTirozziGibbs hκ hu hu0 d.1 d.2
  have hconf (σ : ℝ^N) : -shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ ≤
      0 + ‖WithLp.toLp 2 (fun i => h * d.2 i)‖ * ‖σ‖ - κ * ‖σ‖ ^ 2 := by
    have h1 := Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) =>
      hu0 k ((Real.sqrt N)⁻¹ * ∑ i, d.1 k i * σ i)
    have h2 := real_inner_le_norm (WithLp.toLp 2 (fun i => h * d.2 i)) σ
    rw [neg_shcherbinaTirozziHamiltonian_eq]
    linarith only [h1, h2]
  have h2 : MemLp (fun σ : ℝ^N => ‖σ‖ ^ 2) r gibbs[κ, h, u, d] := by
    refine memLp_of_poly_bound_of_confining hκ
      (measurable_shcherbinaTirozziHamiltonian_apply κ h hu d.1 d.2).neg.aestronglyMeasurable
      hconf (by fun_prop) (C := 1) (m := 2) (fun σ => ?_) r
    rw [Real.norm_of_nonneg (by positivity), one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith only) 2
  refine ⟨(h2.const_mul _).sub (memLp_const ρ), MemLp.sub ?_ (memLp_const q)⟩
  refine ((((h2.comp_fst gibbs[κ, h, u, d]).add (h2.comp_snd gibbs[κ, h, u, d])).mono
    (by fun_prop) (ae_of_all _ fun p => ?_)) : MemLp (fun p : ℝ^N × ℝ^N => ⟪p.1, p.2⟫) r
      (gibbs[κ, h, u, d].prod gibbs[κ, h, u, d])).const_mul _
  have h3 := norm_inner_le_norm (𝕜 := ℝ) p.1 p.2
  have h5 := two_mul_le_add_sq ‖p.1‖ ‖p.2‖
  simp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)]
  nlinarith only [h3, h5, sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]

/-- Under the Gibbs measure the squares of the centered overlaps are square integrable. -/
theorem memLp_two_shcherbinaTirozzi_overlaps_sub_sq {N M : ℕ} {κ h : ℝ} (hκ : 0 < κ)
    {u : Fin M → ℝ → ℝ} (hu : ∀ k, Measurable (u k)) (hu0 : ∀ k x, u k x ≤ 0) (d : Dis[N, M])
    (ρ q : ℝ) :
    MemLp (fun σ : ℝ^N => ((N : ℝ)⁻¹ * ‖σ‖ ^ 2 - ρ) ^ 2) 2 gibbs[κ, h, u, d] ∧
      MemLp (fun p : ℝ^N × ℝ^N => ((N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - q) ^ 2) 2
        (gibbs[κ, h, u, d].prod gibbs[κ, h, u, d]) := by
  have hprob : IsProbabilityMeasure gibbs[κ, h, u, d] :=
    isProbabilityMeasure_shcherbinaTirozziGibbs hκ hu hu0 d.1 d.2
  obtain ⟨m1, m2⟩ := memLp_shcherbinaTirozzi_overlaps_sub (h := h) hκ hu hu0 d ρ q 4
  have : ENNReal.HolderTriple (4 : NNReal) (4 : NNReal) 2 := ⟨by
    have h1 : (4 : ENNReal)⁻¹ = 2⁻¹ * 2⁻¹ := by
      rw [← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
      norm_num
    simp only [ENNReal.coe_ofNat, h1, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]⟩
  simp only [pow_two (_ - _)]
  exact ⟨m1.mul (r := 2) m1, m2.mul (r := 2) m2⟩

/-- The dominating function of the weighted overlap errors and its integral. -/
private theorem integrable_weighted_sum_and_integral_le {A : Type*} [MeasurableSpace A]
    {P : Measure A} {X Y E J : A → ℝ} {n K C C' c : ℝ} (hX : Integrable X P)
    (hX' : ∫ x, X x ∂P ≤ K / n) (hY : Integrable Y P) (hY' : ∫ x, Y x ∂P ≤ K / n)
    (hE : Integrable E P) (hE' : ∫ x, E x ∂P ≤ C) (hJ : Integrable J P)
    (hJ' : ∫ x, J x ∂P ≤ C') (hK : 0 ≤ K) (hC : 0 ≤ C) (hC' : 0 ≤ C') (hc : 0 ≤ c) :
    Integrable (fun x => Real.sqrt n * (X x + Y x) + (Real.sqrt n)⁻¹ * E x + c * J x) P ∧
      ∫ x, Real.sqrt n * (X x + Y x) + (Real.sqrt n)⁻¹ * E x + c * J x ∂P ≤
        (2 * K + C + C') * ((Real.sqrt n)⁻¹ + c) := by
  have h1 : Integrable (fun x => Real.sqrt n * (X x + Y x)) P := (hX.add hY).const_mul _
  have h2 : Integrable (fun x => (Real.sqrt n)⁻¹ * E x) P := hE.const_mul _
  have h12 : Integrable (fun x => Real.sqrt n * (X x + Y x) + (Real.sqrt n)⁻¹ * E x) P := h1.add h2
  refine ⟨h12.add (hJ.const_mul c), ?_⟩
  simp only [integral_add h12 (hJ.const_mul c), integral_add h1 h2, integral_const_mul,
    integral_add hX hY]
  have e : Real.sqrt n * (K / n) = K * (Real.sqrt n)⁻¹ := by
    rw [mul_div_assoc', mul_comm, mul_div_assoc, Real.sqrt_div_self]
  have hs : 0 ≤ (Real.sqrt n)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have a1 := mul_le_mul_of_nonneg_left (add_le_add hX' hY') (Real.sqrt_nonneg n)
  have a2 := mul_le_mul_of_nonneg_left hE' hs
  have a3 := mul_le_mul_of_nonneg_left hJ' hc
  have a4 : 0 ≤ (2 * K + C) * c + C' * (Real.sqrt n)⁻¹ := by positivity
  rw [mul_add, mul_add, e] at a1
  linarith only [a1, a2, a3, a4]

/-- Young's inequality for `(a + b) J` with the weight `s`. -/
private theorem add_mul_le_sqrt_mul_add {s a b J X Y E : ℝ} (hs : 0 < s) (ha : a ^ 2 ≤ X)
    (hb : b ^ 2 ≤ Y) (hJ : J ^ 2 ≤ E) : (a + b) * J ≤ s * (X + Y) + s⁻¹ * E := by
  have h1 : (a + b) * J ≤ s * (a ^ 2 + b ^ 2) + s⁻¹ * J ^ 2 := by
    have h2 : s * (a ^ 2 + b ^ 2) + s⁻¹ * J ^ 2 - (a + b) * J =
        s * (a - s⁻¹ * J / 2) ^ 2 + s * (b - s⁻¹ * J / 2) ^ 2 + s⁻¹ * J ^ 2 / 2 := by
      field_simp
      ring
    have h3 : 0 ≤ s * (a - s⁻¹ * J / 2) ^ 2 + s * (b - s⁻¹ * J / 2) ^ 2 + s⁻¹ * J ^ 2 / 2 := by
      positivity
    linarith only [h2, h3]
  exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add ha hb) hs.le)
    (mul_le_mul_of_nonneg_left hJ (inv_nonneg.2 hs.le)))

/-- The square of an exponential moment is at most the moment of twice the order. -/
private theorem sq_integral_exp_mul_le {A : Type*} [MeasurableSpace A] {P : Measure A}
    [IsProbabilityMeasure P] {f : A → ℝ} {t : ℝ}
    (h : Integrable (fun x => Real.exp (2 * t * f x)) P) :
    (∫ x, Real.exp (t * f x) ∂P) ^ 2 ≤ ∫ x, Real.exp (2 * t * f x) ∂P := by
  have hexp (x : A) : Real.exp (t * f x) ^ 2 = Real.exp (2 * t * f x) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h' := pow_integral_le_integral_pow_of_even (P := P) even_two
    (f := fun x => Real.exp (t * f x)) (by simpa only [hexp] using h)
  simpa only [hexp] using h'

/-- The weighted overlap error at fixed disorder. -/
private theorem add_integral_abs_mul_integral_exp_le {N : ℕ} {G : Measure (ℝ^N)}
    [IsProbabilityMeasure G] {ρ q t s : ℝ} (hs : 0 < s)
    (m₁ : MemLp (fun σ : ℝ^N => (N : ℝ)⁻¹ * ‖σ‖ ^ 2 - ρ) 2 G)
    (m₂ : MemLp (fun p : ℝ^N × ℝ^N => (N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - q) 2 (G.prod G))
    (h : Integrable (fun σ : ℝ^N => Real.exp (2 * t * ((N : ℝ)⁻¹ * ‖σ‖ ^ 2))) G) (a b : ℝ) :
    ((∫ σ : ℝ^N, |(N : ℝ)⁻¹ * ‖σ‖ ^ 2 - a| ∂G) +
        ∫ p : ℝ^N × ℝ^N, |(N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - b| ∂(G.prod G)) *
        ∫ σ : ℝ^N, Real.exp (t * ((N : ℝ)⁻¹ * ‖σ‖ ^ 2)) ∂G ≤
      s * ((∫ σ : ℝ^N, ((N : ℝ)⁻¹ * ‖σ‖ ^ 2 - ρ) ^ 2 ∂G) +
          ∫ p : ℝ^N × ℝ^N, ((N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - q) ^ 2 ∂(G.prod G)) +
        s⁻¹ * (∫ σ : ℝ^N, Real.exp (2 * t * ((N : ℝ)⁻¹ * ‖σ‖ ^ 2)) ∂G) +
        (|ρ - a| + |q - b|) * ∫ σ : ℝ^N, Real.exp (t * ((N : ℝ)⁻¹ * ‖σ‖ ^ 2)) ∂G := by
  have hJ0 : 0 ≤ ∫ σ : ℝ^N, Real.exp (t * ((N : ℝ)⁻¹ * ‖σ‖ ^ 2)) ∂G :=
    integral_nonneg fun _ => (Real.exp_pos _).le
  have g1 := integral_norm_sub_le_add_norm_sub (m₁.integrable one_le_two) a
  have g2 := integral_norm_sub_le_add_norm_sub (m₂.integrable one_le_two) b
  simp only [Real.norm_eq_abs] at g1 g2
  have hy := add_mul_le_sqrt_mul_add hs (sq_integral_abs_le_integral_sq m₁.integrable_sq)
    (sq_integral_abs_le_integral_sq m₂.integrable_sq) (sq_integral_exp_mul_le h)
  refine (mul_le_mul_of_nonneg_right (add_le_add g1 g2) hJ0).trans ?_
  linarith only [hy]

/-- **Weighted overlap errors.** Let `ρ = 𝔼⟨R₁₁⟩` and `q = 𝔼⟨R₁₂⟩`. For `N ≥ N₀` and all numbers
`a, b`, the quantity `(⟨|R₁₁ - a|⟩ + ⟨|R₁₂ - b|⟩) ⟨exp (t R₁₁)⟩` is dominated by an integrable
function of the disorder with integral at most `K (1 / √N + |ρ - a| + |q - b|)`, uniformly in the
potentials. -/
theorem exists_weighted_overlap_error_le (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) {t : ℝ} (ht : 0 ≤ t) :
    ∃ (K Q : ℝ) (N₀ : ℕ), 0 ≤ K ∧ 0 ≤ Q ∧ 0 < N₀ ∧
      ∀ (N M : ℕ) (κ h : ℝ) (u : Fin M → ℝ → ℝ),
      N₀ ≤ N → κ₀ ≤ κ → |h| ≤ h₀ → M ≤ 10 * N → (∀ k, ConcaveOn ℝ Set.univ (u k)) →
      (∀ k x, u k x ≤ 0) → (∀ k x, -D * (1 + |x|) ≤ u k x) → (∀ k, Differentiable ℝ (u k)) →
      (∀ k x, |deriv (u k) x| ≤ D) → (∀ k x y, |deriv (u k) x - deriv (u k) y| ≤ D * |x - y|) →
      ∀ ρ q : ℝ,
      ρ = ∫ d : Dis[N, M], ∫ σ : ℝ^N, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂gibbs[κ, h, u, d] ∂law[N, M] →
      q = ∫ d : Dis[N, M], ∫ p : ℝ^N × ℝ^N, (N : ℝ)⁻¹ * ⟪p.1, p.2⟫
        ∂(gibbs[κ, h, u, d].prod gibbs[κ, h, u, d]) ∂law[N, M] →
      0 ≤ q ∧ q ≤ ρ ∧ ρ ≤ Q ∧
        (∀ d : Dis[N, M], Integrable (fun σ : ℝ^N => Real.exp (t * ((N : ℝ)⁻¹ * ‖σ‖ ^ 2)))
          gibbs[κ, h, u, d]) ∧
        ∀ a b : ℝ, ∃ W : Dis[N, M] → ℝ, Integrable W law[N, M] ∧
          ∫ d, W d ∂law[N, M] ≤ K * ((Real.sqrt N)⁻¹ + |ρ - a| + |q - b|) ∧
          ∀ d : Dis[N, M],
          ((∫ σ : ℝ^N, |(N : ℝ)⁻¹ * ‖σ‖ ^ 2 - a| ∂gibbs[κ, h, u, d]) +
            ∫ p : ℝ^N × ℝ^N, |(N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - b|
              ∂(gibbs[κ, h, u, d].prod gibbs[κ, h, u, d])) *
            ∫ σ : ℝ^N, Real.exp (t * ((N : ℝ)⁻¹ * ‖σ‖ ^ 2)) ∂gibbs[κ, h, u, d] ≤ W d := by
  obtain ⟨Q, N₁, hQ, hN₁, h1⟩ := exists_integral_exp_mul_selfOverlap_shcherbinaTirozziGibbs_le
    κ₀ h₀ D hκ₀ zero_le_one
  obtain ⟨C, N₂, hC, hN₂, h2⟩ := exists_integral_exp_mul_selfOverlap_shcherbinaTirozziGibbs_le
    κ₀ h₀ D hκ₀ (t := 2 * t) (by positivity)
  obtain ⟨C', N₃, hC', hN₃, h3⟩ := exists_integral_exp_mul_selfOverlap_shcherbinaTirozziGibbs_le
    κ₀ h₀ D hκ₀ ht
  obtain ⟨K, hK, hK'⟩ := exists_integral_shcherbinaTirozzi_overlaps_sub_sq_le κ₀ h₀ D hκ₀
  refine ⟨2 * K + C + C', Q, max N₁ (max N₂ N₃), by positivity, hQ,
    hN₁.trans_le (le_max_left _ _), fun N M κ h u hN hκ hh hM huc hu0 hD hu hu'
      hu'' ρ q hρ hq => ?_⟩
  obtain ⟨hNa, hNb, hNc⟩ : N₁ ≤ N ∧ N₂ ≤ N ∧ N₃ ≤ N := by simpa only [max_le_iff] using hN
  have hum (k : Fin M) : Measurable (u k) := (hu k).continuous.measurable
  have hκ0 := hκ₀.trans_le hκ
  have hNpos : 0 < N := hN₁.trans_le hNa
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hNpos)
  obtain ⟨a1, a2, a3⟩ := h1 N M κ h u hNa hκ hh hM hum hu0 hD
  obtain ⟨b1, b2, b3⟩ := h2 N M κ h u hNb hκ hh hM hum hu0 hD
  obtain ⟨e1, e2, e3⟩ := h3 N M κ h u hNc hκ hh hM hum hu0 hD
  obtain ⟨hq0, hqρ, hρQ⟩ := shcherbinaTirozzi_overlap_nonneg_and_le_selfOverlap hκ0 hum hu0 a1 a2 a3
  have hc := hK' N M κ h u hκ hh hM hNpos huc hu0 hD hu hu' hu''
  simp only [← hρ, ← hq] at hq0 hqρ hρQ hc
  refine ⟨hq0, hqρ, hρQ, e1, fun a b => ?_⟩
  let X (d : Dis[N, M]) := ∫ σ : ℝ^N, ((N : ℝ)⁻¹ * ‖σ‖ ^ 2 - ρ) ^ 2 ∂gibbs[κ, h, u, d]
  let Y (d : Dis[N, M]) := ∫ p : ℝ^N × ℝ^N, ((N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - q) ^ 2
    ∂(gibbs[κ, h, u, d].prod gibbs[κ, h, u, d])
  let E (d : Dis[N, M]) := ∫ σ : ℝ^N, Real.exp (2 * t * ((N : ℝ)⁻¹ * ‖σ‖ ^ 2))
    ∂gibbs[κ, h, u, d]
  let J (d : Dis[N, M]) := ∫ σ : ℝ^N, Real.exp (t * ((N : ℝ)⁻¹ * ‖σ‖ ^ 2)) ∂gibbs[κ, h, u, d]
  obtain ⟨hW, hWle⟩ := integrable_weighted_sum_and_integral_le (X := X) (Y := Y) (E := E) (J := J)
    hc.1.1 hc.1.2 hc.2.1 hc.2.2 b2 b3 e2 e3 hK hC hC'
    (add_nonneg (abs_nonneg (ρ - a)) (abs_nonneg (q - b)))
  refine ⟨_, hW, hWle.trans_eq (by ring), fun d => ?_⟩
  have : IsProbabilityMeasure gibbs[κ, h, u, d] :=
    isProbabilityMeasure_shcherbinaTirozziGibbs hκ0 hum hu0 d.1 d.2
  obtain ⟨m1, m2⟩ := memLp_shcherbinaTirozzi_overlaps_sub (h := h) hκ0 hum hu0 d ρ q 2
  exact add_integral_abs_mul_integral_exp_le hs m1 m2 (b1 d) a b

/-- **Weighted squares of the overlap errors.** For `N ≥ N₀` the quantity
`(⟨(R₁₁ - ρ)²⟩ + ⟨(R₁₂ - q)²⟩) ⟨exp (t R₁₁)⟩` is dominated by an integrable function of the
disorder with integral at most `K / N`, uniformly in the potentials. -/
theorem exists_weighted_overlap_error_sq_le (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) {t : ℝ} (ht : 0 ≤ t) :
    ∃ (K : ℝ) (N₀ : ℕ), 0 ≤ K ∧ 0 < N₀ ∧ ∀ (N M : ℕ) (κ h : ℝ) (u : Fin M → ℝ → ℝ),
      N₀ ≤ N → κ₀ ≤ κ → |h| ≤ h₀ → M ≤ 10 * N → (∀ k, ConcaveOn ℝ Set.univ (u k)) →
      (∀ k x, u k x ≤ 0) → (∀ k x, -D * (1 + |x|) ≤ u k x) → (∀ k, Differentiable ℝ (u k)) →
      (∀ k x, |deriv (u k) x| ≤ D) → (∀ k x y, |deriv (u k) x - deriv (u k) y| ≤ D * |x - y|) →
      ∀ ρ q : ℝ,
      ρ = ∫ d : Dis[N, M], ∫ σ : ℝ^N, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂gibbs[κ, h, u, d] ∂law[N, M] →
      q = ∫ d : Dis[N, M], ∫ p : ℝ^N × ℝ^N, (N : ℝ)⁻¹ * ⟪p.1, p.2⟫
        ∂(gibbs[κ, h, u, d].prod gibbs[κ, h, u, d]) ∂law[N, M] →
      ∃ W : Dis[N, M] → ℝ, Integrable W law[N, M] ∧ ∫ d, W d ∂law[N, M] ≤ K / N ∧
        ∀ d : Dis[N, M],
          ((∫ σ : ℝ^N, ((N : ℝ)⁻¹ * ‖σ‖ ^ 2 - ρ) ^ 2 ∂gibbs[κ, h, u, d]) +
            ∫ p : ℝ^N × ℝ^N, ((N : ℝ)⁻¹ * ⟪p.1, p.2⟫ - q) ^ 2
              ∂(gibbs[κ, h, u, d].prod gibbs[κ, h, u, d])) *
            ∫ σ : ℝ^N, Real.exp (t * ((N : ℝ)⁻¹ * ‖σ‖ ^ 2)) ∂gibbs[κ, h, u, d] ≤ W d := by
  obtain ⟨C, N₂, hC, hN₂, h2⟩ := exists_integral_exp_mul_selfOverlap_shcherbinaTirozziGibbs_le
    κ₀ h₀ D hκ₀ (t := 2 * t) (by positivity)
  obtain ⟨Kρ, hKρ, hρc⟩ := exists_integral_shcherbinaTirozzi_selfOverlap_sub_pow_le κ₀ h₀ D hκ₀
  obtain ⟨Kq, hKq, hqc⟩ := exists_integral_shcherbinaTirozzi_overlap_sub_pow_le κ₀ h₀ D hκ₀
  refine ⟨4 * Kρ ^ 2 + 4 * Kq ^ 2 + C, max 8 N₂, by positivity, by omega,
    fun N M κ h u hN hκ hh hM huc hu0 hD hu hu' hu'' ρ q hρ hq => ?_⟩
  obtain ⟨hNa, hNb⟩ : 8 ≤ N ∧ N₂ ≤ N := by simpa only [max_le_iff] using hN
  have hum (k : Fin M) : Measurable (u k) := (hu k).continuous.measurable
  have hκ0 := hκ₀.trans_le hκ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨b1, b2, b3⟩ := h2 N M κ h u hNb hκ hh hM hum hu0 hD
  obtain ⟨c1, c2⟩ := hρc N M 2 κ h u hκ hh hM (by omega) huc hu0 hD hu hu' hu''
    (fun d => gibbs[κ, h, u, d]) (fun _ => rfl) law[N, M] rfl
  obtain ⟨c3, c4⟩ := hqc N M 2 κ h u hκ hh hM (by omega) huc hu0 hD hu hu' hu''
    (fun d => gibbs[κ, h, u, d]) (fun _ => rfl) law[N, M] rfl
  simp only [← hρ, ← hq] at c1 c2 c3 c4
  have hXY := (c1.add c3).const_mul (N : ℝ)
  have hE := b2.const_mul (N : ℝ)⁻¹
  refine ⟨_, hXY.add hE, ?_, fun d => ?_⟩
  · refine (integral_add hXY hE).trans_le ?_
    rw [integral_const_mul, integral_const_mul]
    simp only [Pi.add_apply]
    rw [integral_add c1 c3]
    calc _ ≤ (N : ℝ) * ((Kρ * (2 : ℕ) / N) ^ 2 + (Kq * (2 : ℕ) / N) ^ 2) + (N : ℝ)⁻¹ * C := by
          gcongr
      _ = _ := by
          push_cast
          field_simp
          ring
  have : IsProbabilityMeasure gibbs[κ, h, u, d] :=
    isProbabilityMeasure_shcherbinaTirozziGibbs hκ0 hum hu0 d.1 d.2
  obtain ⟨m1, m2⟩ := memLp_two_shcherbinaTirozzi_overlaps_sub_sq (h := h) hκ0 hum hu0 d ρ q
  have f1 := pow_integral_le_integral_pow_of_even even_two m1.integrable_sq
  have f2 := pow_integral_le_integral_pow_of_even even_two m2.integrable_sq
  simp only [← pow_mul] at f1 f2
  exact add_mul_le_sqrt_mul_add hNpos f1 f2 (sq_integral_exp_mul_le (b1 d))

end SpinGlasses

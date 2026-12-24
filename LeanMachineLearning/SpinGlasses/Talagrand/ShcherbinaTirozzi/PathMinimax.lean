/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.PathSumRule

import LeanMachineLearning.ForMathlib.Analysis.Convex.ConcaveSum
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogVarianceFunctional
import LeanMachineLearning.ForMathlib.Order.ApproximateMinimax
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothingConcavity
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.PathEndpoints

/-!
# The minimax formula for the free energy, for loads less than two

Let `F(κ)` be the mean free energy of the Shcherbina–Tirozzi model with `M ≤ a N` constraints, where
`a < 2`, without the constant `log (2 π e) / 2`. Let `Ψ(ρ, q)` be the replica-symmetric functional.
This file proves

`F(κ) = sup_{ρ > 0} inf_{0 ≤ q < ρ} Ψ(ρ, q) + O(N^{-1/2})`.

The infimum over `q` is taken first, for every fixed `ρ`, and then the supremum over `ρ`. The
constant in the error does not depend on the potentials, which may be different for all constraints.

First let the self-overlap `ρ` be prescribed. The minimum `V(ρ)` of `F(κ') + κ' ρ` over the
confinement `κ' > 0` is `inf_q (Ψ(ρ, q) + κ ρ)`, up to `O(N^{-1/2})`. Both inequalities follow from
the sum rule on the adaptive interpolation path. For the upper bound the overlap `q` of the path is
fixed. For the lower bound `q` depends on the parameter `r` of the path, and the free energy of one
constraint is concave in `q`. The formula for `F(κ)` follows with the convexity of `F`.

## Main results

* `SpinGlasses.exists_confined_free_energy_bounds`: the formula for a prescribed self-overlap.
* `SpinGlasses.exists_selfOverlap_mem_Icc`: the self-overlap is in a compact subset of `(0, ∞)`.
* `SpinGlasses.exists_free_energy_minimax_bounds_of_load_lt_two`: the minimax formula.
* `SpinGlasses.exists_abs_free_energy_sub_iSup_iInf_le`: the same with a supremum of infima.
* `SpinGlasses.iSup_iInf_rsFunctional_zero`: the value for zero potentials.

## References

* F. Camilli, P. Contucci, E. Mingione, arXiv:2612.04291, Theorem 2.1 and Proposition 3.4.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace SpinGlasses.ConstraintOverlaps

namespace SpinGlasses

variable {N M : ℕ}

/-- The law of the disorder `(g, v, g₀)`, with independent standard Gaussian entries. -/
local notation "pathLaw[" N ", " M "]" => Measure.prod
  (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1)
  (Measure.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    (Measure.pi fun _ : Fin N => gaussianReal 0 1))

/-- The disorder `(g, v, g₀)` of the path. -/
local notation "PathDis[" N ", " M "]" => ((Fin M → Fin N → ℝ) × (Fin M → ℝ) × (Fin N → ℝ))

/-- The mean free energy. -/
local notation "free[" N ", " M ", " κ ", " h ", " u "]" =>
  (N : ℝ)⁻¹ * ∫ d : Dis[N, M],
    Real.log (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h u (Prod.fst d) (Prod.snd d) σ))
      ∂law[N, M]

/-- The constant `log (2 π e) / 2`. -/
private theorem log_two_mul_pi_mul_exp_one_mul {v : ℝ} (hv : 0 < v) :
    Real.log (2 * Real.pi * v) = Real.log (2 * Real.pi * Real.exp 1) - 1 + Real.log v := by
  rw [Real.log_mul (by positivity) hv.ne', Real.log_mul (by positivity) (Real.exp_pos 1).ne',
    Real.log_exp]
  ring

/-- The constant and the free energy of one Gaussian spin. -/
private theorem log_two_mul_pi_mul_exp_one_eq {κ : ℝ} (hκ : 0 < κ) :
    Real.log (2 * Real.pi * Real.exp 1) =
      Real.log (Real.pi / κ) + Real.log (2 * κ) + 1 := by
  have h1 := log_two_mul_pi_mul_exp_one_mul hκ
  rw [Real.log_div Real.pi_ne_zero hκ.ne', Real.log_mul two_ne_zero hκ.ne']
  rw [Real.log_mul (by positivity) hκ.ne', Real.log_mul two_ne_zero Real.pi_ne_zero] at h1
  linarith only [h1]

/-- The end of the path at `κ = 1 / (2 (ρ - q))`: the parameter `r` cancels. -/
private theorem end_value_eq {ρ q r s : ℝ} (hq : q < ρ) :
    Real.log (Real.pi / (1 / (2 * (ρ - q)))) / 2 + (s + r) / (4 * (1 / (2 * (ρ - q)))) +
        1 / (2 * (ρ - q)) * ρ - 1 / 2 * r * (ρ - q) =
      q / (2 * (ρ - q)) + Real.log (ρ - q) / 2 + s * (ρ - q) / 2 +
        Real.log (2 * Real.pi * Real.exp 1) / 2 := by
  have hv : 0 < ρ - q := sub_pos.2 hq
  have h1 : Real.pi / (1 / (2 * (ρ - q))) = 2 * Real.pi * (ρ - q) := by field_simp
  have h2 : 1 / (2 * (ρ - q)) * ρ = q / (2 * (ρ - q)) + 1 / 2 := by
    field_simp
    ring
  rw [h1, log_two_mul_pi_mul_exp_one_mul hv, h2]
  field_simp
  ring

/-- **From the sum rule to an infimum over `q`.** Let `φ (1, q, r)` be the minimum over `κ > 0` of
`P q + log (π / κ) / 2 + (s + r) / (4 κ) + κ ρ`, where `P ≤ 0` is concave. The sum rules on the
path, with the error `η`, show that `φ₀` is the infimum over `q ∈ [0, ρ)` of
`P q + q / (2 (ρ - q)) + log (ρ - q) / 2 + s (ρ - q) / 2 + log (2 π e) / 2`, up to `η` and `ε`. -/
private theorem bounds_of_sum_rule {φ : ℝ × ℝ × ℝ → ℝ} {P E : ℝ → ℝ} {φ₀ ρ r₁ s η ε : ℝ}
    (hρ : 0 < ρ) (hs : 0 ≤ s) (hε : 0 < ε) (hP : ConcaveOn ℝ (Ico 0 ρ) P)
    (hP0 : ∀ q ∈ Ico 0 ρ, P q ≤ 0)
    (hE : ∀ q, E q = P q + q / (2 * (ρ - q)) + Real.log (ρ - q) / 2 + s * (ρ - q) / 2 +
      Real.log (2 * Real.pi * Real.exp 1) / 2)
    (hle : ∀ q ∈ Ico 0 ρ, ∀ r ∈ Icc 0 r₁, ∀ κ, 0 < κ →
      φ (1, q, r) ≤ P q + (Real.log (Real.pi / κ) / 2 + (s + r) / (4 * κ)) + κ * ρ)
    (heq : ∀ q ∈ Ico 0 ρ, ∀ r ∈ Icc 0 r₁, ∃ κ, 0 < κ ∧
      φ (1, q, r) = P q + (Real.log (Real.pi / κ) / 2 + (s + r) / (4 * κ)) + κ * ρ)
    (H : ∀ ψ : ℝ → ℝ, (∀ r ∈ Icc 0 r₁, ψ r ∈ Icc 0 ρ) → ∃ n : ℕ, 0 < n ∧ ∃ r : ℕ → ℝ,
      (∀ i < n, r i ∈ Icc 0 r₁) ∧ ∀ θ : ℝ × ℝ × ℝ,
      θ = (1, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ψ (r i), (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, r i) →
      |φ θ - φ₀ - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, 1 / 2 * r i * (ρ - ψ (r i))| ≤ η) :
    (∀ q ∈ Ico 0 ρ, φ₀ ≤ E q + η) ∧ ∃ q ∈ Ico 0 ρ, E q ≤ φ₀ + η + ε := by
  constructor
  · intro q hq
    obtain ⟨r, hr, h2⟩ := exists_abs_sub_le_of_sum_rule H ⟨hq.1, hq.2.le⟩
    have hv : 0 < ρ - q := sub_pos.2 hq.2
    have h3 := hle q hq r hr (1 / (2 * (ρ - q))) (by positivity)
    rw [hE]
    linarith only [h3, (abs_le.1 h2).1, end_value_eq (r := r) (s := s) hq.2]
  · choose v hv0 _ hv hvmin using fun r : ℝ => exists_forall_log_add_div_add_mul_le
      (by positivity : 0 ≤ s + |r|) hρ
    obtain ⟨r, hr, h2⟩ := exists_forall_add_sub_le_of_sum_rule hρ hP hP0
      (G := fun r => Real.log (2 * Real.pi * v r) / 2 + (s + |r|) * v r / 2 + ρ / (2 * v r))
      (fun q hq r hr => by
        obtain ⟨κ, hκ, h3⟩ := heq q hq r hr
        have h4 := hvmin r κ hκ
        rw [abs_of_nonneg hr.1] at h4 ⊢
        linarith only [h3, h4])
      (fun ψ hψ => (H ψ hψ).imp fun n hn => ⟨hn.1, hn.2.imp fun r hr => ⟨hr.1, fun θ hθ =>
        (le_abs_self _).trans (hr.2 θ hθ)⟩⟩) hε
    have h3 : (s + |r|) * v r ^ 2 ∈ Ico 0 ρ :=
      ⟨by positivity, by linarith only [hv r, hv0 r]⟩
    refine ⟨_, h3, ?_⟩
    have h5 := h2 _ h3
    have h6 := end_value_eq (r := r) (s := s) h3.2
    have h7 : ρ - (s + |r|) * v r ^ 2 = v r := by linarith only [hv r]
    have h9 : Real.pi / (1 / (2 * v r)) = 2 * Real.pi * v r := by field_simp
    have h10 : (s + r) / (4 * (1 / (2 * v r))) = (s + r) * v r / 2 := by
      have := (hv0 r).ne'
      field_simp
      ring
    rw [h7, h9, h10, one_div_mul_eq_div] at h6
    rw [h7] at h5
    rw [hE, h7]
    simp only [abs_of_nonneg hr.1] at h5 h6 ⊢
    linarith only [h5, h6]

/-- **The free energy with a prescribed self-overlap.** Let `M ≤ a N` with `a < 2`, and let the
potentials be concave and nonpositive, with `-D (1 + |y|) ≤ u k y` and two continuous derivatives
bounded by `D`. If `a` is not less than one, let `u k ≥ -D` on a half-line. For `ρ ∈ [ρ₀, ρ₁]` let
`A κ'` be the mean free energy at the confinement `κ'` without the constant `log (2 π e) / 2`, plus
`κ' ρ`. Then `A` has a minimum over all `κ' > 0`, and up to `K / √N` the minimum is the infimum over
`q ∈ [0, ρ)` of the replica-symmetric functional at `(ρ, q)` without the term `-κ ρ`. The constant
`K` depends only on `a`, `D`, `h₀`, `ρ₀` and `ρ₁`. -/
theorem exists_confined_free_energy_bounds {a : ℝ} (ha : a < 2) {D : ℝ} (hD0 : 0 ≤ D) (h₀ ρ₁ : ℝ)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ (K : ℝ) (N₀ : ℕ), 0 ≤ K ∧ 0 < N₀ ∧ ∀ (N M : ℕ) (h ρ : ℝ) (u : Fin M → ℝ → ℝ) (A : ℝ → ℝ),
      N₀ ≤ N → (M : ℝ) ≤ a * N → |h| ≤ h₀ → ρ ∈ Icc ρ₀ ρ₁ →
      (∀ k, ConcaveOn ℝ Set.univ (u k)) → (∀ k y, u k y ≤ 0) →
      (∀ k y, -D * (1 + |y|) ≤ u k y) →
      (a < 1 ∨ ∀ k, (∀ y, 0 ≤ y → -D ≤ u k y) ∨ ∀ y, y ≤ 0 → -D ≤ u k y) →
      (∀ k, Differentiable ℝ (u k)) → (∀ k, Differentiable ℝ (deriv (u k))) →
      (∀ k, Continuous (deriv (deriv (u k)))) → (∀ k y, |deriv (u k) y| ≤ D) →
      (∀ k y, |deriv (deriv (u k)) y| ≤ D) →
      (∀ κ', A κ' = free[N, M, κ', h, u] - Real.log (2 * Real.pi * Real.exp 1) / 2 + κ' * ρ) →
      ∃ κ, 0 < κ ∧ (∀ κ', 0 < κ' → A κ ≤ A κ') ∧
        (∀ q, 0 ≤ q → q < ρ → A κ ≤ rsFunctional[N, 0, h, u, ρ, q] + K / √N) ∧
        ∃ q, 0 ≤ q ∧ q < ρ ∧ rsFunctional[N, 0, h, u, ρ, q] ≤ A κ + K / √N := by
  have hr₁ : 0 ≤ 2 * D ^ 2 := by positivity
  obtain ⟨κ₀, κ₁, K, hκ₀, -, hK, N₀, hN₀, H⟩ := exists_path_sum_rule ha hD0 h₀ ρ₁ hr₁
    (mul_le_mul_of_nonneg_right ha.le (sq_nonneg D)) hρ₀
  refine ⟨K + 1, N₀, by positivity, hN₀, ?_⟩
  intro N M h ρ u A hN hM hh hρ huc hu0 huD hu1 hu hu' hu'' hD hD₂ hA
  have hN1 : 0 < N := hN₀.trans_le hN
  have hρ0 : 0 < ρ := hρ₀.trans_le hρ.1
  have hl (k) := (hu k).lipschitzWith_of_abs_deriv_le (hD k)
  obtain ⟨κ, -, hκ, hsum, -⟩ := H N M h ρ u _ _ _ hN hM hh hρ huc hu0 huD hu1 hu hu' hu'' hD hD₂
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl
  have hP (κ' : ℝ) (hκ' : 0 < κ') := path_freeEnergy_zero (N := N) (ρ := ρ) (h := h) hκ'
    (fun k => (hu k).continuous.measurable) hu0 huD (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl
  have hE (κ' q r : ℝ) (hκ' : 0 < κ') (hr : 0 ≤ r) := path_freeEnergy_one (N := N) (ρ := ρ)
    (h := h) hκ' hN1 hl hu0 huD (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) q hr
  have h0 : (0 : ℝ × ℝ × ℝ) ∈ adaptivePathRegion ρ (2 * D ^ 2) := by
    simp [adaptivePathRegion_def]
  have h1 (q r : ℝ) (hq : q ∈ Icc 0 ρ) (hr : r ∈ Icc 0 (2 * D ^ 2)) :
      ((1, q, r) : ℝ × ℝ × ℝ) ∈ adaptivePathRegion ρ (2 * D ^ 2) := by
    simpa [adaptivePathRegion_def] using ⟨hq, hr⟩
  have hκ0 := hκ₀.trans_le (hκ 0 h0).1.1
  have e0 := hA (κ 0)
  rw [← hP _ hκ0] at e0
  have hNi : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  have hPc : ConcaveOn ℝ (Ico 0 ρ) fun q => (N : ℝ)⁻¹ * ∑ k, rowFree[u k, q, (ρ - q)] :=
    (ConcaveOn.sum (convex_Ico 0 ρ) Finset.univ fun k _ => concaveOn_integral_log_integral_exp_line
      (huc k) (hu0 k) (hu k) (hu' k) (hD k) (hD₂ k) ρ).smul hNi
  have hη : (K + 1) / √N = K / √N + 1 / √N := add_div ..
  have hη0 : 0 < 1 / √(N : ℝ) := by positivity
  obtain ⟨b1, q, hq, b2⟩ := bounds_of_sum_rule hρ0 (sq_nonneg h) hη0 hPc
    (fun q _ => mul_nonpos_of_nonneg_of_nonpos hNi (Finset.sum_nonpos fun k _ =>
      integral_nonpos fun z => log_integral_exp_nonpos (ae_of_all _ fun ξ => hu0 k _)))
    (fun _ => rfl)
    (fun q hq r hr κ' hκ' => ((hκ _ (h1 q r ⟨hq.1, hq.2.le⟩ hr)).2.2 κ' hκ').trans_eq
      (congrArg (· + _) (hE κ' q r hκ' hr.1)))
    (fun q hq r hr => by
      have hκr := hκ₀.trans_le (hκ _ (h1 q r ⟨hq.1, hq.2.le⟩ hr)).1.1
      exact ⟨_, hκr, congrArg (· + _) (hE _ q r hκr hr.1)⟩) hsum
  refine ⟨κ 0, hκ0, fun κ' hκ' => ?_, fun q hq hqρ => ?_, q, hq.1, hq.2, ?_⟩
  · have h2 := (hκ 0 h0).2.2 κ' hκ'
    rw [e0, hA, ← hP _ hκ']
    linarith only [h2]
  · rw [e0]
    linarith only [b1 q ⟨hq, hqρ⟩, hη, hη0]
  · rw [e0]
    linarith only [b2, hη]

/-- The mean of the constants of the potentials for a load of at most ten. -/
private theorem inv_mul_sum_const_le (hN : 0 < N) (hM : M ≤ 10 * N) (D : ℝ) :
    (N : ℝ)⁻¹ * ∑ _k : Fin M, D ≤ 10 * |D| := by
  have hM' : (M : ℝ) ≤ 10 * N := by exact_mod_cast hM
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_le_iff₀ (Nat.cast_pos.2 hN)]
  linarith only [mul_le_mul_of_nonneg_left (le_abs_self D) (Nat.cast_nonneg (α := ℝ) M),
    mul_le_mul_of_nonneg_right hM' (abs_nonneg D)]

/-- **The mean self-overlap is in a compact subset of `(0, ∞)`**, uniformly in `N`, in the
potentials, in the confinement `κ ∈ [κ₀, κ₁]`, and in the field `|h| ≤ h₀`, for loads of at most
ten. The free energy is at least a constant. -/
theorem exists_selfOverlap_mem_Icc {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (κ₁ h₀ D : ℝ) :
    ∃ m₀ m₁ C : ℝ, 0 < m₀ ∧ m₀ ≤ m₁ ∧ ∀ (N M : ℕ) (κ h : ℝ) (u : Fin M → ℝ → ℝ), 0 < N →
      M ≤ 10 * N → κ ∈ Icc κ₀ κ₁ → |h| ≤ h₀ → (∀ k, Measurable (u k)) → (∀ k x, u k x ≤ 0) →
      (∀ k x, -D * (1 + |x|) ≤ u k x) →
      selfOverlap[N, M, κ, h, u] ∈ Icc m₀ m₁ ∧ -C ≤ free[N, M, κ, h, u] := by
  set B : ℝ := 10 * |D| * (1 + √(1 / κ₀)) with hB
  set E : ℝ := h₀ ^ 2 / (4 * κ₀) with hE
  have hB0 : 0 ≤ B := by positivity
  have hE0 : 0 ≤ E := by positivity
  set L : ℝ := Real.exp (2 * (E + B + 1)) with hL
  have hL0 : 0 < L := Real.exp_pos _
  set m₀ : ℝ := (L * (|κ₁| + κ₀))⁻¹ with hm₀
  refine ⟨m₀, max m₀ (2 * (Real.log 2 / 2 + 2 * E + B) / κ₀),
    B - Real.log (Real.pi / (|κ₁| + κ₀)) / 2, by positivity, le_max_left _ _, ?_⟩
  intro N M κ h u hN hM hκ hh hu hu0 huD
  have hκ0 : 0 < κ := hκ₀.trans_le hκ.1
  have hκ1 : κ ≤ |κ₁| + κ₀ := hκ.2.trans ((le_abs_self κ₁).trans (le_add_of_nonneg_right hκ₀.le))
  have hh2 : h ^ 2 / (4 * κ) ≤ E := div_le_div₀ (sq_nonneg _)
    (sq_le_sq' (abs_le.1 hh).1 (abs_le.1 hh).2) (by positivity)
    (mul_le_mul_of_nonneg_left hκ.1 (by norm_num))
  have hb : (N : ℝ)⁻¹ * (∑ _k : Fin M, D) * (1 + √(1 / κ)) ≤ B :=
    mul_le_mul (inv_mul_sum_const_le hN hM D) (add_le_add_right (Real.sqrt_le_sqrt
      (one_div_le_one_div_of_le hκ₀ hκ.1)) 1) (by positivity) (by positivity)
  have h1 := le_shcherbinaTirozzi_freeEnergy (h := h) (b := fun _ => D) hκ0 hN hu hu0 huD
  set m := selfOverlap[N, M, κ, h, u]
  have hm : 0 ≤ m := integral_nonneg fun _ => integral_nonneg fun _ => by positivity
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hLκ : 0 < L * κ := by positivity
    have h2 := shcherbinaTirozzi_freeEnergy_le (h := h) hLκ hN hu hu0 huD
    have h3 := sub_mul_selfOverlap_le_freeEnergy_sub (h := h) hκ0 hLκ hN hM hu hu0 huD
    have h4 : Real.log (Real.pi / (L * κ)) = Real.log (Real.pi / κ) - 2 * (E + B + 1) := by
      rw [mul_comm, ← div_div, Real.log_div (by positivity) hL0.ne', hL, Real.log_exp]
    have hL1 : κ ≤ L * κ :=
      le_mul_of_one_le_left hκ0.le (Real.one_le_exp_iff.2 (by positivity))
    have h5 : h ^ 2 / (4 * (L * κ)) ≤ h ^ 2 / (4 * κ) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left hL1 (by norm_num))
    have h6 : 1 ≤ L * (|κ₁| + κ₀) * m := by
      have h7 : L * κ * m ≤ L * (|κ₁| + κ₀) * m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ1 hL0.le) hm
      rw [h4] at h2
      linarith only [h1, h2, h3, h5, h7, hh2, hb, mul_nonneg hκ0.le hm]
    exact (inv_le_iff_one_le_mul₀' (by positivity)).2 h6
  · refine le_trans ?_ (le_max_right _ _)
    have h2 := mul_selfOverlap_le (h := h) (b := fun _ => D) hκ0 hN hM hu hu0 huD
    have h3 : h ^ 2 / (2 * κ) = 2 * (h ^ 2 / (4 * κ)) := by
      field_simp
      norm_num
    rw [le_div_iff₀ hκ₀]
    linarith only [h2, h3, hh2, hb, mul_le_mul_of_nonneg_right hκ.1 hm]
  · have h2 : Real.log (Real.pi / (|κ₁| + κ₀)) ≤ Real.log (Real.pi / κ) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_left Real.pi_pos.le hκ0 hκ1)
    linarith only [h1, h2, hb]

/-- **The minimax formula for the free energy, for loads less than two.** Let the number of
constraints be at most `a N` with `a < 2`. The potentials are concave and nonpositive, with
`-D (1 + |y|) ≤ u k y`, and they have two continuous derivatives bounded by `D`. If `a` is not less
than one, let `u k ≥ -D` on a half-line. Let `F` be the mean free energy without the constant
`log (2 π e) / 2`. Up to `K / √N`,
* there is `ρ ∈ (0, Q]` such that `F` is at most the functional at `(ρ, q)` for every `q ∈ [0, ρ)`;
* for every `ρ > 0` there is `q ∈ [0, ρ)` such that the functional at `(ρ, q)` is at most `F`.

So `F` is `sup_{ρ > 0} inf_{0 ≤ q < ρ}` of the functional, up to `K / √N`: the infimum over `q` is
taken for a fixed `ρ`. The constants depend only on `κ₀`, `κ₁`, `h₀`, `D` and `a`. -/
theorem exists_free_energy_minimax_bounds_of_load_lt_two {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (κ₁ h₀ : ℝ)
    {D : ℝ} (hD0 : 0 ≤ D) {a : ℝ} (ha : a < 2) :
    ∃ (K Q : ℝ) (N₀ : ℕ), 0 ≤ K ∧ 0 ≤ Q ∧ 0 < N₀ ∧ ∀ (N M : ℕ) (κ h : ℝ) (u : Fin M → ℝ → ℝ)
      (F : ℝ), N₀ ≤ N → κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ → (M : ℝ) ≤ a * N →
      (∀ k, ConcaveOn ℝ Set.univ (u k)) → (∀ k y, u k y ≤ 0) →
      (∀ k y, -D * (1 + |y|) ≤ u k y) →
      (a < 1 ∨ ∀ k, (∀ y, 0 ≤ y → -D ≤ u k y) ∨ ∀ y, y ≤ 0 → -D ≤ u k y) →
      (∀ k, Differentiable ℝ (u k)) → (∀ k, Differentiable ℝ (deriv (u k))) →
      (∀ k, Continuous (deriv (deriv (u k)))) → (∀ k y, |deriv (u k) y| ≤ D) →
      (∀ k y, |deriv (deriv (u k)) y| ≤ D) →
      F = free[N, M, κ, h, u] - Real.log (2 * Real.pi * Real.exp 1) / 2 →
      (∃ ρ, 0 < ρ ∧ ρ ≤ Q ∧ ∀ q, 0 ≤ q → q < ρ →
        F ≤ rsFunctional[N, κ, h, u, ρ, q] + K / √N) ∧
      ∀ ρ, 0 < ρ → ∃ q, 0 ≤ q ∧ q < ρ ∧ rsFunctional[N, κ, h, u, ρ, q] ≤ F + K / √N := by
  obtain ⟨m₀, m₁, C, hm₀, hm, H1⟩ := exists_selfOverlap_mem_Icc hκ₀ κ₁ h₀ D
  obtain ⟨c₁, Q₁, hc₁, -, H2⟩ := exists_forall_mem_Icc_of_neg_le hκ₀ h₀
    (C + Real.log (2 * Real.pi * Real.exp 1) / 2)
  obtain ⟨K, N₀, hK, hN₀, H3⟩ := exists_confined_free_energy_bounds ha hD0 h₀ (max m₁ Q₁)
    (lt_min hm₀ hc₁)
  refine ⟨K, m₁, N₀, hK, hm₀.le.trans hm, hN₀, ?_⟩
  intro N M κ h u F hN hκ hκ' hh hM huc hu0 huD hu1 hu hu' hu'' hD hD₂ hF
  have hN1 : 0 < N := hN₀.trans_le hN
  have hκ0 := hκ₀.trans_le hκ
  have hM10 := le_ten_mul_of_le_mul ha hM
  have hum (k) := (hu k).continuous.measurable
  obtain ⟨hmI, hCF⟩ := H1 N M κ h u hN1 hM10 ⟨hκ, hκ'⟩ hh hum hu0 huD
  have hKN : 0 ≤ K / √N := by positivity
  constructor
  · refine ⟨selfOverlap[N, M, κ, h, u], hm₀.trans_le hmI.1, hmI.2, fun q hq hqρ => ?_⟩
    obtain ⟨κ', hκ'0, -, h1, -⟩ := H3 N M h _ u _ hN hM hh
      ⟨(min_le_left _ _).trans hmI.1, hmI.2.trans (le_max_left _ _)⟩ huc hu0 huD hu1 hu hu' hu''
      hD hD₂ fun _ => rfl
    have h2 := sub_mul_selfOverlap_le_freeEnergy_sub (h := h) hκ0 hκ'0 hN1 hM10 hum hu0 huD
    have h3 := h1 q hq hqρ
    rw [hF]
    linarith only [h2, h3]
  · intro ρ hρ
    by_cases hρI : ρ ∈ Icc c₁ Q₁
    · obtain ⟨κ', -, h1, -, q, hq, hqρ, h2⟩ := H3 N M h ρ u _ hN hM hh
        ⟨(min_le_right _ _).trans hρI.1, hρI.2.trans (le_max_right _ _)⟩ huc hu0 huD hu1 hu hu'
        hu'' hD hD₂ fun _ => rfl
      refine ⟨q, hq, hqρ, ?_⟩
      have h3 := h1 κ hκ0
      rw [hF]
      linarith only [h2, h3]
    · have h1 := mt (H2 κ h ρ hκ hh hρ) hρI
      push Not at h1
      obtain ⟨q, hq, hqρ, h2⟩ := h1
      refine ⟨q, hq, hqρ, ?_⟩
      have h3 : (N : ℝ)⁻¹ * ∑ k, rowFree[u k, q, (ρ - q)] ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (Finset.sum_nonpos fun k _ =>
          integral_nonpos fun z => log_integral_exp_nonpos (ae_of_all _ fun ξ => hu0 k _))
      rw [hF]
      linarith only [h2, h3, hCF, hKN]

/-- For a fixed `ρ` the replica-symmetric functional is bounded below in `q ∈ [0, ρ)`. -/
theorem bddBelow_rsFunctional_line (κ h : ℝ) {ρ D : ℝ} (hρ : 0 < ρ) {l : NNReal}
    {u : Fin M → ℝ → ℝ} (hu : ∀ k, LipschitzWith l (u k)) (hu0 : ∀ k y, u k y ≤ 0)
    (huD : ∀ k y, -D * (1 + |y|) ≤ u k y) :
    BddBelow (range fun q : Ico 0 ρ => rsFunctional[N, κ, h, u, ρ, (q : ℝ)]) := by
  refine ⟨(N : ℝ)⁻¹ * ∑ _k : Fin M, -(|D| * (1 + √ρ + √ρ)) + Real.log ρ / 2 - 1 / 2 - κ * ρ, ?_⟩
  rintro _ ⟨⟨q, hq, hqρ⟩, rfl⟩
  have hv : 0 < ρ - q := sub_pos.2 hqρ
  have h1 : (N : ℝ)⁻¹ * ∑ _k : Fin M, -(|D| * (1 + √ρ + √ρ)) ≤
      (N : ℝ)⁻¹ * ∑ k, rowFree[u k, q, (ρ - q)] := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => le_trans ?_
      (integrable_and_neg_mul_le_integral_log_integral_exp (hu k) (hu0 k) (huD k) _ _).2)
      (by positivity)
    rw [abs_of_nonneg (Real.sqrt_nonneg q), abs_of_nonneg (Real.sqrt_nonneg (ρ - q))]
    exact neg_le_neg (mul_le_mul (le_abs_self D) (add_le_add
      (add_le_add_right (Real.sqrt_le_sqrt hqρ.le) 1) (Real.sqrt_le_sqrt (by linarith only [hq])))
      (by positivity) (abs_nonneg D))
  have h2 := Real.log_le_sub_one_of_pos (div_pos hρ hv)
  rw [Real.log_div hρ.ne' hv.ne'] at h2
  have h3 : q / (2 * (ρ - q)) = ρ / (ρ - q) / 2 - 1 / 2 := by
    field_simp
    ring
  have h4 : 0 ≤ h ^ 2 * (ρ - q) / 2 := by positivity
  dsimp only
  linarith only [h1, h2, h3, h4]

/-- **The minimax formula with a supremum of infima.** Under the hypotheses of
`exists_free_energy_minimax_bounds_of_load_lt_two`, the mean free energy without the constant
`log (2 π e) / 2` differs from `sup_{ρ > 0} inf_{0 ≤ q < ρ}` of the replica-symmetric functional by
at most `K / √N`. The supremum over `ρ` is outside, and the infimum over `q` is inside. -/
theorem exists_abs_free_energy_sub_iSup_iInf_le {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (κ₁ h₀ : ℝ)
    {D : ℝ} (hD0 : 0 ≤ D) {a : ℝ} (ha : a < 2) :
    ∃ (K : ℝ) (N₀ : ℕ), 0 ≤ K ∧ 0 < N₀ ∧ ∀ (N M : ℕ) (κ h : ℝ) (u : Fin M → ℝ → ℝ),
      N₀ ≤ N → κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ → (M : ℝ) ≤ a * N →
      (∀ k, ConcaveOn ℝ Set.univ (u k)) → (∀ k y, u k y ≤ 0) →
      (∀ k y, -D * (1 + |y|) ≤ u k y) →
      (a < 1 ∨ ∀ k, (∀ y, 0 ≤ y → -D ≤ u k y) ∨ ∀ y, y ≤ 0 → -D ≤ u k y) →
      (∀ k, Differentiable ℝ (u k)) → (∀ k, Differentiable ℝ (deriv (u k))) →
      (∀ k, Continuous (deriv (deriv (u k)))) → (∀ k y, |deriv (u k) y| ≤ D) →
      (∀ k y, |deriv (deriv (u k)) y| ≤ D) →
      |free[N, M, κ, h, u] - Real.log (2 * Real.pi * Real.exp 1) / 2 -
        ⨆ ρ : Ioi (0 : ℝ), ⨅ q : Ico 0 (ρ : ℝ), rsFunctional[N, κ, h, u, (ρ : ℝ), (q : ℝ)]| ≤
          K / √N := by
  obtain ⟨K, Q, N₀, hK, -, hN₀, H⟩ :=
    exists_free_energy_minimax_bounds_of_load_lt_two hκ₀ κ₁ h₀ hD0 ha
  refine ⟨K, N₀, hK, hN₀, ?_⟩
  intro N M κ h u hN hκ hκ' hh hM huc hu0 huD hu1 hu hu' hu'' hD hD₂
  obtain ⟨⟨ρ, hρ, -, h1⟩, h2⟩ := H N M κ h u _ hN hκ hκ' hh hM huc hu0 huD hu1 hu hu' hu'' hD hD₂
    rfl
  exact abs_sub_iSup_iInf_le (κ := fun ρ : Ioi (0 : ℝ) => Ico 0 (ρ : ℝ))
    (f := fun ρ q => rsFunctional[N, κ, h, u, (ρ : ℝ), (q : ℝ)])
    (fun ρ => bddBelow_rsFunctional_line κ h ρ.property
      (fun k => (hu k).lipschitzWith_of_abs_deriv_le (hD k)) hu0 huD)
    (fun ρ => by
      obtain ⟨q, hq, hqρ, h3⟩ := h2 ρ ρ.property
      exact ⟨⟨q, hq, hqρ⟩, h3⟩) ⟨⟨ρ, hρ⟩, fun q => h1 q q.property.1 q.property.2⟩

/-- **The minimax formula for zero potentials.** Then the spins are independent, and the supremum of
infima, plus the constant `log (2 π e) / 2`, is exactly the free energy
`log (π / κ) / 2 + h² / (4 κ)` of independent Gaussian spins. -/
theorem iSup_iInf_rsFunctional_zero {κ : ℝ} (hκ : 0 < κ) (h : ℝ) :
    (⨆ ρ : Ioi (0 : ℝ), ⨅ q : Ico 0 (ρ : ℝ),
        rsFunctional[N, κ, h, (fun (_ : Fin M) (_ : ℝ) => (0 : ℝ)), (ρ : ℝ), (q : ℝ)]) +
      Real.log (2 * Real.pi * Real.exp 1) / 2 = Real.log (Real.pi / κ) / 2 + h ^ 2 / (4 * κ) := by
  obtain ⟨h1, h2⟩ := exists_forall_log_variance_minimax hκ h
  have hρ : 0 < 1 / (2 * κ) + h ^ 2 / (4 * κ ^ 2) := by positivity
  have e (ρ q : ℝ) : rsFunctional[N, κ, h, (fun (_ : Fin M) (_ : ℝ) => (0 : ℝ)), ρ, q] =
      q / (2 * (ρ - q)) + Real.log (ρ - q) / 2 - κ * ρ + h ^ 2 * (ρ - q) / 2 := by simp
  have hb (ρ : Ioi (0 : ℝ)) := bddBelow_rsFunctional_line (N := N) (M := M) (D := 0) (l := 0) κ h
    ρ.property (fun _ => LipschitzWith.const 0) (fun _ _ => le_rfl) fun _ _ => by simp
  simp only [e] at hb ⊢
  have h3 := abs_sub_iSup_iInf_le (κ := fun ρ : Ioi (0 : ℝ) => Ico 0 (ρ : ℝ))
    (F := h ^ 2 / (4 * κ) - Real.log (2 * κ) / 2 - 1 / 2) (ε := 0) hb
    (fun ρ => by
      obtain ⟨q, hq, hqρ, h3⟩ := h1 ρ ρ.property
      exact ⟨⟨q, hq, hqρ⟩, h3.trans_eq (add_zero _).symm⟩)
    ⟨⟨_, hρ⟩, fun q => (h2 q q.property.2).trans_eq (add_zero _).symm⟩
  rw [← sub_eq_zero.1 (abs_nonpos_iff.1 h3), log_two_mul_pi_mul_exp_one_eq hκ]
  ring

end SpinGlasses

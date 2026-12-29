/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.UniformReplicaSymmetry
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenLimit
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPointSmoothness
public import Aesop.BuiltinRules
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Energy
import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.OverlapMomentBound
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenTheorem
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPointResidual

/-!
# Hanen's theorem up to the de Almeida–Thouless line

For a nonzero field and parameters strictly below the de Almeida–Thouless line, the moments of
`√N (⟨σ₁σ₂⟩ - ⟨σ₁⟩⟨σ₂⟩)` in the SK model converge to the moments of the law
`β g ch⁻² Y₁ ch⁻² Y₂ / √(1 - β² α)`, with an error `O(N^{-1/2})` that is uniform on compact sets of
parameters. Talagrand (Section 1.11) proves this for `β < 1/2`.

The proof of the general theorem needs uniform replica symmetry also for the parameters
`(β √(N/(N+1)), h)` of the system with one spin less. For `h ≠ 0` the solution `q` of the fixed
point equation is a `C¹` function of `(β, h)`, so for large `N` these parameters stay in a compact
set strictly below the line, and `q` moves by `O(1/N)`.

## Main results

* `SpinGlasses.exists_isUniformlyReplicaSymmetric_reduced_of_isCompact`: the parameters of the
  reduced systems.
* `SpinGlasses.sk_spin_covariance_moment_approx_of_isCompact`: the expansion of the moments,
  uniformly on compact sets.
* `SpinGlasses.tendsto_sqrt_pow_mul_integral_sk_covariance_pow_of_almeidaThouless_lt_one`: the
  limits of the moments.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Real

namespace SpinGlasses

/-- **The strict de Almeida–Thouless condition is stable under a small change of `β`**, uniformly on
a compact set `Θ` of parameters with `h ≠ 0`. Here `Q (β, h)` is a solution of the fixed point
equation. -/
theorem exists_pos_forall_almeidaThouless_mul_lt_one {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsCompact Θ)
    (hh : ∀ {β h q : ℝ}, (β, h, q) ∈ Θ → h ≠ 0) {Q : ℝ × ℝ → ℝ}
    (hQ : ∀ p : ℝ × ℝ, ∫ z, Real.tanh (p.1 * √(Q p) * z + p.2) ^ 2 ∂gaussianReal 0 1 = Q p)
    (hQΘ : ∀ {β h q : ℝ}, (β, h, q) ∈ Θ → Q (β, h) = q)
    (hAT : ∀ {β h q : ℝ}, (β, h, q) ∈ Θ →
      β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 < 1) :
    ∃ ε > 0, ∀ s : ℝ, |s - 1| < ε → ∀ x ∈ Θ, (x.1 * s) ^ 2 * ∫ z, (1 - Real.tanh
      (x.1 * s * √(Q (x.1 * s, x.2.1)) * z + x.2.1) ^ 2) ^ 2 ∂gaussianReal 0 1 < 1 := by
  refine Metric.eventually_nhds_iff.1
    (hΘ.eventually_forall_of_forall_eventually fun ⟨β, h, q⟩ hx => ?_)
  obtain ⟨δ, hδ, hloc⟩ := exists_pos_eventually_almeidaThouless_le (hAT hx)
  have hr : Continuous fun z : ℝ × ℝ × ℝ × ℝ => (z.2.1 * z.1, z.2.2.1) := by fun_prop
  have hc : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ => Q (z.2.1 * z.1, z.2.2.1)) (1, β, h, q) :=
    ContinuousAt.comp (g := Q) (contDiffAt_fixedPoint (fun p _ => hQ p) (hh hx)).continuousAt
      hr.continuousAt
  have h1 : Tendsto (fun z : ℝ × ℝ × ℝ × ℝ =>
      (z.2.1 * z.1, z.2.2.1, Q (z.2.1 * z.1, z.2.2.1))) (𝓝 (1, β, h, q)) (𝓝 (β, h, q)) := by
    have h2 := (hr.fst.continuousAt.prodMk (hr.snd.continuousAt.prodMk hc)).tendsto
    simpa only [mul_one, hQΘ hx] using h2
  exact (h1.eventually hloc).mono fun z hz => hz.trans_lt (sub_lt_self 1 hδ)

/-- The factor `√(N / (N + 1))` tends to `1` from below, with the rate `1 / (N + 1)`. -/
private theorem exists_forall_sqrt_div_add_one_mem_Icc {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, √((N : ℝ) / ((N : ℝ) + 1)) ∈ Set.Icc (1 - ε) 1 ∧
      1 - √((N : ℝ) / ((N : ℝ) + 1)) ≤ 1 / ((N : ℝ) + 1) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
  refine ⟨N₀, fun N hN => ?_⟩
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h2 : 1 - √((N : ℝ) / ((N : ℝ) + 1)) ≤ 1 / ((N : ℝ) + 1) := Real.one_sub_sqrt_div_add_one_le N
  refine ⟨⟨?_, Real.sqrt_le_one.2 ((div_le_one hN1).2 (by linarith))⟩, h2⟩
  have h3 : 1 / ((N : ℝ) + 1) ≤ ε := by
    rw [div_le_comm₀ hN1 hε]
    exact hN₀.le.trans ((Nat.cast_le.2 hN).trans (by linarith))
  linarith

/-- **The reduced parameters below the de Almeida–Thouless line.** Let `Θ` be a compact set of
solutions `(β, h, q)` of the fixed point equation with `h ≠ 0`, strictly below the de
Almeida–Thouless line. There are a uniformly replica symmetric set `Θ'` and constants `L`, `N₀` such
that, for `N ≥ N₀` and `(β, h, q) ∈ Θ`, some `(β √(N/(N+1)), h, q')` belongs to `Θ'` and satisfies
`|q - q'| ≤ L/(N+1)`. -/
theorem exists_isUniformlyReplicaSymmetric_reduced_of_isCompact {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsCompact Θ) (hh : ∀ {β h q : ℝ}, (β, h, q) ∈ Θ → h ≠ 0)
    (hfix : ∀ {β h q : ℝ}, (β, h, q) ∈ Θ →
      ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hAT : ∀ {β h q : ℝ}, (β, h, q) ∈ Θ →
      β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 < 1) :
    ∃ (Θ' : Set (ℝ × ℝ × ℝ)) (L : ℝ) (N₀ : ℕ), IsUniformlyReplicaSymmetric Θ' ∧
      ∀ β h q : ℝ, (β, h, q) ∈ Θ → ∀ N ≥ N₀, ∃ q' : ℝ,
        (β * √((N : ℝ) / ((N : ℝ) + 1)), h, q') ∈ Θ' ∧ |q - q'| ≤ L / ((N : ℝ) + 1) := by
  choose Q hQ01 hQ using fun p : ℝ × ℝ => exists_fixedPoint p.1 p.2
  have hC1 {p : ℝ × ℝ} (hp : p.2 ≠ 0) : ContDiffAt ℝ 1 Q p :=
    contDiffAt_fixedPoint (fun p _ => (hQ p).symm) hp
  have hQq {β h q : ℝ} (hx : (β, h, q) ∈ Θ) : Q (β, h) = q :=
    fixedPoint_unique (.inr (hh hx)) (hQ (β, h)).symm (hfix hx)
  -- the parameters after multiplication of `β` by `s`
  let r : (ℝ × ℝ × ℝ) × ℝ → ℝ × ℝ := fun y => (y.1.1 * y.2, y.1.2.1)
  have hr : Continuous r := by fun_prop
  let G : (ℝ × ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ := fun y => ((r y).1, (r y).2, Q (r y))
  have hGc {y : (ℝ × ℝ × ℝ) × ℝ} (hy : y.1 ∈ Θ) : ContinuousAt G y :=
    (hr.fst.continuousAt).prodMk ((hr.snd.continuousAt).prodMk
      ((hC1 (p := r y) (hh hy)).continuousAt.comp hr.continuousAt))
  obtain ⟨ε, hε, hεs⟩ := exists_pos_forall_almeidaThouless_mul_lt_one hΘ hh
    (fun p => (hQ p).symm) hQq hAT
  set S : Set ℝ := Set.Icc (1 - ε / 2) 1 with hS
  have hSΘ {s : ℝ} (hs : s ∈ S) := hεs s (by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hs.2)]
    linarith [hs.1])
  have hK : IsCompact (Θ ×ˢ S) := hΘ.prod isCompact_Icc
  have hURS : IsUniformlyReplicaSymmetric (G '' (Θ ×ˢ S)) := by
    refine isUniformlyReplicaSymmetric_of_isCompact
      (hK.image_of_continuousOn fun y hy => (hGc hy.1).continuousWithinAt) ?_ ?_ ?_ <;>
      rintro _ _ _ ⟨y, hy, hyx⟩ <;>
      obtain ⟨rfl, rfl, rfl⟩ := by simpa [G] using hyx
    · exact hh hy.1
    · exact (hQ (r y)).symm
    · exact hSΘ hy.2 y.1 hy.1
  -- the solution is Lipschitz on the compact set of these parameters
  obtain ⟨C, hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (f := Q) (hK.image hr) (by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨C, t, ht, hCt⟩ := (hC1 (p := r y) (hh hy.1)).exists_lipschitzOnWith
      exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hCt⟩)
  obtain ⟨B, hB⟩ := hΘ.bddAbove_image (f := fun x : ℝ × ℝ × ℝ => |x.1|) (by fun_prop)
  have hBx {β h q : ℝ} (hx : (β, h, q) ∈ Θ) : |β| ≤ B := hB ⟨_, hx, rfl⟩
  obtain ⟨N₀, hN₀⟩ := exists_forall_sqrt_div_add_one_mem_Icc (half_pos hε)
  refine ⟨G '' (Θ ×ˢ S), C * B, N₀, hURS, fun β h q hx N hN => ?_⟩
  obtain ⟨hsS, hs2⟩ := hN₀ N hN
  set s : ℝ := √((N : ℝ) / ((N : ℝ) + 1)) with hs
  have hs1 : s ≤ 1 := hsS.2
  refine ⟨Q (β * s, h), ⟨((β, h, q), s), ⟨hx, hsS⟩, rfl⟩, ?_⟩
  have h1 := hC.dist_le_mul (β, h) ⟨((β, h, q), 1), ⟨hx, by linarith, le_rfl⟩, by simp [r]⟩
    (β * s, h) ⟨((β, h, q), s), ⟨hx, hsS⟩, rfl⟩
  have h2 : dist (β, h) (β * s, h) = |β| * (1 - s) := dist_prod_same_right.trans (by
    rw [Real.dist_eq, ← mul_one_sub, abs_mul, abs_of_nonneg (sub_nonneg.2 hs1)])
  rw [hQq hx, Real.dist_eq, h2] at h1
  refine h1.trans ?_
  rw [mul_div_assoc, div_eq_mul_one_div B]
  have hB0 : 0 ≤ B := (abs_nonneg β).trans (hBx hx)
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hBx hx) hs2 (sub_nonneg.2 hs1) hB0) C.coe_nonneg

/-- **Hanen's theorem below the de Almeida–Thouless line, uniformly on compact sets.** Let `Θ` be a
compact set of solutions `(β, h, q)` of the fixed point equation with `h ≠ 0`, strictly below the de
Almeida–Thouless line. Then, uniformly over `Θ`, the `k`-th moment of `⟨σ₁σ₂⟩ - ⟨σ₁⟩⟨σ₂⟩` in the SK
model with `N + 1` spins is
`a(k) (β² / ((N+1) (1 - β² α)))^{k/2} (𝔼 ch^{-2k} Y)² + O((N+1)^{-(k+1)/2})`, where `a(k) = 𝔼 g^k`
and `α = 1 - 2q + 𝔼 th⁴ Y`. -/
theorem sk_spin_covariance_moment_approx_of_isCompact {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsCompact Θ) (hh : ∀ {β h q : ℝ}, (β, h, q) ∈ Θ → h ≠ 0)
    (hfix : ∀ {β h q : ℝ}, (β, h, q) ∈ Θ →
      ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hAT : ∀ {β h q : ℝ}, (β, h, q) ∈ Θ →
      β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 < 1) (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ β h q : ℝ, (β, h, q) ∈ Θ → ∀ (N : ℕ) (i₁ i₂ : Fin (N + 1)), i₁ ≠ i₂ →
      |∫ g : FinPairs (N + 1) → ℝ,
          ((∫ σ, (σ i₁ : ℝ) * (σ i₂ : ℝ)
              ∂(Measure.count.tilted (skGibbsEnergy (N + 1) β h g))) -
            (∫ σ, (σ i₁ : ℝ) ∂(Measure.count.tilted (skGibbsEnergy (N + 1) β h g))) *
            (∫ σ, (σ i₂ : ℝ) ∂(Measure.count.tilted (skGibbsEnergy (N + 1) β h g)))) ^ k
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) -
        (∫ x : ℝ, x ^ k ∂gaussianReal 0 1) *
          (β ^ 2 / (((N : ℝ) + 1) * (1 - β ^ 2 *
            ((∫ z : ℝ, Real.tanh (β * √q * z + h) ^ 4 ∂gaussianReal 0 1) - 2 * q + 1)))) ^
              (k / 2) *
          (∫ z : ℝ, (Real.cosh (β * z * √q + h) ^ (2 * k))⁻¹ ∂gaussianReal 0 1) ^ 2| ≤
        K / ((N : ℝ) + 1) ^ (((k + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨Θ', L, N₀, hΘ', hred⟩ :=
    exists_isUniformlyReplicaSymmetric_reduced_of_isCompact hΘ hh hfix hAT
  exact sk_spin_covariance_moment_approx_of_isUniformlyReplicaSymmetric
    (isUniformlyReplicaSymmetric_of_isCompact hΘ hh hfix hAT) hΘ' L N₀ hred k

/-- **Hanen's theorem as a limit, below the de Almeida–Thouless line.** Let `h ≠ 0`, let
`q = 𝔼 tanh² (β √q z + h)`, and assume the strict de Almeida–Thouless condition. For every `k`,
`(√(n+2))^k 𝔼(⟨σ₀σ₁⟩ - ⟨σ₀⟩⟨σ₁⟩)^k` in the SK model with `n + 2` spins tends to
`a_k (β²/(1 - β²α))^{k/2} (𝔼 ch^{-2k} Y)²`, where `a_k = 𝔼 g^k` and `α = 1 - 2q + 𝔼 th⁴ Y`. -/
theorem tendsto_sqrt_pow_mul_integral_sk_covariance_pow_of_almeidaThouless_lt_one {β h q : ℝ}
    (hh : h ≠ 0) (hfix : ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hAT : β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 < 1) (k : ℕ) :
    Tendsto (fun n : ℕ => √((n : ℝ) + 2) ^ k * ∫ g : FinPairs (n + 2) → ℝ,
        ((∫ σ, (σ 0 : ℝ) * (σ 1 : ℝ) ∂(Measure.count.tilted (skGibbsEnergy (n + 2) β h g))) -
          (∫ σ, (σ 0 : ℝ) ∂(Measure.count.tilted (skGibbsEnergy (n + 2) β h g))) *
          (∫ σ, (σ 1 : ℝ) ∂(Measure.count.tilted (skGibbsEnergy (n + 2) β h g)))) ^ k
        ∂(Measure.pi fun _ : FinPairs (n + 2) => gaussianReal 0 1)) atTop
      (𝓝 ((∫ x : ℝ, x ^ k ∂gaussianReal 0 1) * √(β ^ 2 / (1 - β ^ 2 *
          ((∫ z : ℝ, Real.tanh (β * √q * z + h) ^ 4 ∂gaussianReal 0 1) - 2 * q + 1))) ^ k *
        (∫ z : ℝ, (Real.cosh (β * z * √q + h) ^ (2 * k))⁻¹ ∂gaussianReal 0 1) ^ 2)) := by
  obtain ⟨Θ', L, N₀, hΘ', hred⟩ := exists_isUniformlyReplicaSymmetric_reduced_of_isCompact
    (Θ := {(β, h, q)}) isCompact_singleton
    (fun hx => by obtain ⟨rfl, rfl, rfl⟩ := by simpa using hx
                  exact hh)
    (fun hx => by obtain ⟨rfl, rfl, rfl⟩ := by simpa using hx
                  exact hfix)
    (fun hx => by obtain ⟨rfl, rfl, rfl⟩ := by simpa using hx
                  exact hAT)
  exact tendsto_sqrt_pow_mul_integral_sk_covariance_pow
    (isUniformlyReplicaSymmetric_singleton hh hfix hAT) hΘ' L N₀ hred rfl k

end SpinGlasses

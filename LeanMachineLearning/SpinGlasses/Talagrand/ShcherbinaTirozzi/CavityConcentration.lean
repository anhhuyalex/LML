/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityDisorderConcentration
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# The Shcherbina--Tirozzi model: uniform-in-`t` overlap concentration along `ν_t` (Eq. (3.111))

This file proves **Talagrand, Eq. (3.111)** (uniform-in-`t` Theorem 3.1.18) along the cavity path
`H_{N,M,t}` on `ℝ^(N+1)` with `M ≤ 10 (N + 1)`: for `4 k ≤ N + 1`,
```
ν_t ((R_{1,1} - ρ_t) ^ (2 k)) ≤ (K k / (N + 1)) ^ k,
ν_t ((R_{1,2} - q_t) ^ (2 k)) ≤ (K k / (N + 1)) ^ k,
```
where `ρ_t = ν_t(R_{1,1})`, `q_t = ν_t(R_{1,2})`, and `K` depends only on
`κ₀, h₀, D, R, R_diff` (uniformly in `N, M, k, t, r, rBar`).

The Gaussian disorder `(z, g, g₀)` with `y = √r * z` (`z ~ 𝒩(0, 1)`) is a part of the disorder of
the model with one spin more, so the concentration in the disorder follows from
`DisorderConcentration.lean`. The proof uses the quenched bounds from
`CavityOverlapConcentration.lean` and the disorder gradient bounds from
`CavityDisorderConcentration.lean`.

## Main declarations

* `SpinGlasses.exists_integral_integral_sq_norm_pow_shcherbinaTirozziCavity_le`: quenched
  spin-norm moments along the cavity path, for every size.
* `SpinGlasses.exists_integral_shcherbinaTirozziCavity_selfOverlap_sub_pow_le`: Eq. (3.111) for
  `R_{1,1}`.
* `SpinGlasses.exists_integral_shcherbinaTirozziCavity_overlap_sub_pow_le`: Eq. (3.111) for
  `R_{1,2}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Module Matrix
open scoped RealInnerProductSpace Real NNReal Matrix.Norms.L2Operator Topology
  SpinGlasses.DisorderNotation

namespace SpinGlasses

local notation "B_std[" N ", " M "] " d:arg =>
  ((N : ℝ) + 1) + Real.sqrt (∑ k : Fin M, ∑ i : Fin (N + 1), d.2.1 k i ^ 2) +
    (∑ i : Fin (N + 1), d.2.2 i ^ 2) + d.1 ^ 2

/-- The disorder `(z, g, g₀)` of the cavity path with `N + 1` spins is a part of the disorder of the
model with `N + 2` spins: `z` is the last coordinate of the external field. -/
private theorem measurePreserving_disorder_to_cavityDisorder (N M : ℕ) :
    MeasurePreserving (fun p : Dis[N + 2, M] => ((p.2 (Fin.last (N + 1)),
        (fun k i => p.1 k i.castSucc, fun i => p.2 i.castSucc)) : CavDis[N, M]))
      law[N + 2, M] cavLaw[N, M, 1] := by
  have h1 : MeasurePreserving
      (fun (g : Fin M → Fin (N + 2) → ℝ) k (i : Fin (N + 1)) => g k i.castSucc)
      (Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1)
      (Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1) :=
    measurePreserving_pi _ _ fun _ =>
      measurePreserving_pi_comp_injective (gaussianReal 0 1) (Fin.castSucc_injective (N + 1))
  have h2 := measurePreserving_piFinSuccAbove (fun _ : Fin (N + 2) => gaussianReal 0 1)
    (Fin.last (N + 1))
  have h3 := (measurePreserving_prodAssoc (Measure.pi fun _ : Fin M => Measure.pi
    fun _ : Fin (N + 1) => gaussianReal 0 1) (gaussianReal 0 1) (Measure.pi
      fun _ : Fin (N + 1) => gaussianReal 0 1)).symm MeasurableEquiv.prodAssoc
  have h4 := (Measure.measurePreserving_swap (μ := Measure.pi fun _ : Fin M => Measure.pi
    fun _ : Fin (N + 1) => gaussianReal 0 1) (ν := gaussianReal 0 1)).prod
      (MeasurePreserving.id (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))
  have h := (measurePreserving_prodAssoc _ _ _).comp (h4.comp (h3.comp (h1.prod h2)))
  refine (congrArg (MeasurePreserving · _ _) (funext fun p => ?_)).mp h
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  change p.2 ((Fin.last (N + 1)).succAbove i) = _
  rw [Fin.succAbove_last]

/-- Exponential moment of `B_std / 4` under `cavLaw[N, M, 1]`:
`𝔼 exp (B_std / 4) ≤ exp (5 (N + 1))`. -/
private theorem integral_exp_cavity_radius_div_four_le {N M : ℕ} (hM : M ≤ 10 * (N + 1)) :
    Integrable (fun d : CavDis[N, M] => Real.exp (B_std[N, M] d / 4)) cavLaw[N, M, 1] ∧
      ∫ d : CavDis[N, M], Real.exp (B_std[N, M] d / 4) ∂cavLaw[N, M, 1] ≤
        Real.exp (5 * ((N : ℝ) + 1)) := by
  have hB0 := integral_exp_shcherbinaTirozzi_radius_div_four_le (N := N + 1) (M := M) (by omega)
  have hy : Integrable (fun z : ℝ => Real.exp (z ^ 2 / 4)) (gaussianReal 0 1) := by
    have h := integrable_exp_mul_sq_gaussianReal (l := 1 / 4) (by norm_num)
    exact h.congr (ae_of_all _ fun z => congrArg Real.exp (by ring))
  have hy_val : ∫ z : ℝ, Real.exp (z ^ 2 / 4) ∂(gaussianReal 0 1) ≤ Real.exp 1 := by
    have heq : (fun z : ℝ => Real.exp (z ^ 2 / 4)) = fun z => Real.exp ((1 / 4 : ℝ) * z ^ 2) :=
      funext fun z => congrArg Real.exp (by ring)
    rw [heq, integral_exp_mul_sq_gaussianReal (l := 1 / 4) (by norm_num)]
    have h1 : (Real.sqrt (1 - 2 * (1 / 4 : ℝ)))⁻¹ = Real.sqrt 2 := by
      rw [show (1 - 2 * (1 / 4 : ℝ)) = 2⁻¹ by norm_num, Real.sqrt_inv, inv_inv]
    rw [h1]
    have h2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith [Real.add_one_le_exp (1 : ℝ)]
  let f₁ : ℝ → ℝ := fun z => Real.exp (z ^ 2 / 4)
  let f₂ : (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) → ℝ := fun p =>
    Real.exp ((((N + 1 : ℕ) : ℝ) + Real.sqrt (∑ k, ∑ i, p.1 k i ^ 2) +
      ∑ i, p.2 i ^ 2) / 4)
  have hsplit : ∀ d : CavDis[N, M], Real.exp (B_std[N, M] d / 4) = f₁ d.1 * f₂ d.2 := fun d => by
    dsimp only [f₁, f₂]
    rw [← Real.exp_add]; congr 1; push_cast; ring
  simp_rw [hsplit]
  refine ⟨hy.mul_prod hB0.1, ?_⟩
  rw [integral_prod_mul f₁ f₂]
  have h1 : (∫ z : ℝ, f₁ z ∂(gaussianReal 0 1)) *
      ∫ p, f₂ p ∂((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) =>
          gaussianReal 0 1).prod (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)) ≤
      Real.exp 1 * Real.exp (4 * ((N + 1 : ℕ) : ℝ)) :=
    mul_le_mul hy_val hB0.2 (integral_nonneg fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le
  refine h1.trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) N]

/-- Moments of `B_std` of every order under `cavLaw[N, M, 1]`; the bound keeps its dependence
on the order. -/
private theorem integral_cavity_radius_pow_le_of_load_le {N M : ℕ} (hM : M ≤ 10 * (N + 1))
    (k : ℕ) :
    Integrable (fun d : CavDis[N, M] => B_std[N, M] d ^ k) cavLaw[N, M, 1] ∧
      ∫ d : CavDis[N, M], B_std[N, M] d ^ k ∂cavLaw[N, M, 1] ≤
        (8 * ((k : ℝ) + 5 * ((N : ℝ) + 1))) ^ k := by
  have hexp := integral_exp_cavity_radius_div_four_le hM
  have h0 : 0 ≤ᵐ[cavLaw[N, M, 1]] fun d : CavDis[N, M] => B_std[N, M] d / 4 :=
    ae_of_all _ fun d => div_nonneg (add_nonneg (add_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg d.1)) (by norm_num)
  have hmom := integral_pow_le_of_integral_exp_le h0 hexp.1 hexp.2 k
  have hpow : ∀ d : CavDis[N, M], B_std[N, M] d ^ k = (4 : ℝ) ^ k * (B_std[N, M] d / 4) ^ k :=
    fun d => by rw [← mul_pow]; congr 1; ring
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  simp_rw [hpow]
  refine ⟨hmom.1.const_mul _, ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hmom.2 (by positivity)).trans ?_
  calc (4 : ℝ) ^ k * (2 ^ k * ((k : ℝ) ^ k + (5 * ((N : ℝ) + 1)) ^ k))
      ≤ 4 ^ k * (2 ^ k * ((k : ℝ) + 5 * ((N : ℝ) + 1)) ^ k) := by
        gcongr
        exact pow_add_pow_le (Nat.cast_nonneg _) (by positivity) hk0
    _ = (8 * ((k : ℝ) + 5 * ((N : ℝ) + 1))) ^ k := by rw [← mul_pow, ← mul_pow]; ring_nf

/-- `k`-th moment of `B_std` under `cavLaw[N, M, 1]`: for `k ≤ N + 1`,
`𝔼 (B_std ^ k) ≤ (48 (N + 1)) ^ k`. -/
private theorem integral_cavity_radius_pow_le {N M k : ℕ} (hM : M ≤ 10 * (N + 1))
    (hk : k ≤ N + 1) :
    Integrable (fun d : CavDis[N, M] => B_std[N, M] d ^ k) cavLaw[N, M, 1] ∧
      ∫ d : CavDis[N, M], B_std[N, M] d ^ k ∂cavLaw[N, M, 1] ≤ (48 * ((N : ℝ) + 1)) ^ k := by
  obtain ⟨hi, hb⟩ := integral_cavity_radius_pow_le_of_load_le hM k
  refine ⟨hi, hb.trans (pow_le_pow_left₀ (by positivity) ?_ _)⟩
  have hk' : (k : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hk
  linarith

/-- **Quenched spin-norm moments along the cavity path, for every size:** for
`k ≤ 4 (N + 1)`, `𝔼 ⟨‖σ‖ ^ (2 k)⟩_t ≤ (K (N + 1)) ^ k`, where `K` depends only on
`κ₀, h₀, D, R, R_diff`. -/
theorem exists_integral_integral_sq_norm_pow_shcherbinaTirozziCavity_le
    (κ₀ h₀ D R R_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M k : ℕ) (κ h t rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → 0 ≤ t → t ≤ 1 → rBar ≤ r → (r : ℝ) ≤ R →
      (r : ℝ) - rBar ≤ R_diff → M ≤ 10 * (N + 1) → k ≤ 4 * (N + 1) → Measurable u →
      (∀ x, u x ≤ 0) → (∀ x, -D * (1 + |x|) ≤ u x) →
      let G (d : CavDis[N, M]) : Measure (ℝ^(N + 1)) := volume.tilted fun σ =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u) d.2.1 d.2.2 σ
      Integrable (fun d => ∫ σ, ‖σ‖ ^ (2 * k) ∂(G d)) cavLaw[N, M, r] ∧
        ∫ d, ∫ σ, ‖σ‖ ^ (2 * k) ∂(G d) ∂cavLaw[N, M, r] ≤ (K * ((N : ℝ) + 1)) ^ k := by
  obtain ⟨K₉, hK₉, h319⟩ :=
    exists_integral_sq_norm_pow_shcherbinaTirozziCavity_le κ₀ h₀ D R_diff hκ₀
  refine ⟨K₉ * (1 + max R 0) * 72, by positivity,
    fun N M k κ h t rBar r u hκ hh ht0 ht1 hrr hrR hrr_diff hM hk hu hu0 hD => ?_⟩
  intro G
  have hR : 0 ≤ R := r.coe_nonneg.trans hrR
  simp only [max_eq_left hR]
  have hmpS := measurePreserving_sqrt_mul_cavityDisorder N M r
  have hE : Measurable fun p : CavDis[N, M] × ℝ^(N + 1) =>
      -shcherbinaTirozziCavityHamiltonian κ h r rBar t p.1.1 (fun _ => u) p.1.2.1 p.1.2.2 p.2 :=
    (measurable_shcherbinaTirozziCavityHamiltonian κ h r rBar t (fun _ => hu)).neg
  have hm : Measurable fun d => ∫ σ, ‖σ‖ ^ (2 * k) ∂(G d) :=
    measurable_integral_tilted hE (measurable_norm.pow_const _)
  obtain ⟨hBi, hBle⟩ := integral_cavity_radius_pow_le_of_load_le (N := N) (M := M) hM k
  have hpt (d : CavDis[N, M]) :
      ∫ σ, ‖σ‖ ^ (2 * k) ∂(G (Real.sqrt (r : ℝ) * d.1, d.2)) ≤
        (K₉ * (1 + R)) ^ k * B_std[N, M] d ^ k := by
    have h1 := (h319 N M k κ h r rBar t (Real.sqrt (r : ℝ) * d.1) u d.2.1 d.2.2
      hκ hh ht0 ht1 hrr hrr_diff hM hk hu hu0 hD).2
    refine h1.trans ?_
    rw [← mul_pow, mul_assoc]
    have hr1 : (Real.sqrt (r : ℝ) * d.1) ^ 2 ≤ R * d.1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt r.coe_nonneg]
      exact mul_le_mul_of_nonneg_right hrR (sq_nonneg _)
    have hnn : 0 ≤ ((N : ℝ) + 1) + Real.sqrt (∑ k, ∑ i, d.2.1 k i ^ 2) +
        ∑ i, d.2.2 i ^ 2 := add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    refine pow_le_pow_left₀ (mul_nonneg hK₉ (add_nonneg hnn (sq_nonneg _)))
      (mul_le_mul_of_nonneg_left ?_ hK₉) k
    nlinarith [sq_nonneg d.1]
  have hi : Integrable (fun d => ∫ σ, ‖σ‖ ^ (2 * k) ∂(G (Real.sqrt (r : ℝ) * d.1, d.2)))
      cavLaw[N, M, 1] :=
    (hBi.const_mul ((K₉ * (1 + R)) ^ k)).mono' (hm.comp hmpS.measurable).aestronglyMeasurable
      (ae_of_all _ fun d => by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => by positivity)]
        exact hpt d)
  refine ⟨(hmpS.integrable_comp hm.aestronglyMeasurable).1 hi, ?_⟩
  rw [← hmpS.map_eq, integral_map hmpS.measurable.aemeasurable hm.aestronglyMeasurable]
  refine (integral_mono hi (hBi.const_mul _) hpt).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hBle (by positivity)).trans ?_
  rw [← mul_pow]
  have hk' : (k : ℝ) ≤ 4 * ((N : ℝ) + 1) := by exact_mod_cast hk
  refine pow_le_pow_left₀ (by positivity) ?_ k
  have h72 : 8 * ((k : ℝ) + 5 * ((N : ℝ) + 1)) ≤ 72 * ((N : ℝ) + 1) := by linarith
  exact (mul_le_mul_of_nonneg_left h72 (by positivity)).trans_eq (by ring)

/-- **Concentration of a function of the standardized cavity disorder `(z, g, g₀)`.** -/
private theorem exists_integral_sub_integral_pow_le_of_cavityDisorder_gradient (K₉ K₁₆ : ℝ)
    (hK₉ : 0 ≤ K₉) (hK₁₆ : 0 ≤ K₁₆) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M k : ℕ), M ≤ 10 * (N + 1) → 4 * k ≤ N + 1 →
      ∀ f : CavDis[N, M] → ℝ, Measurable f →
      (∀ d, |f d| ≤ K₉ * B_std[N, M] d / ((N : ℝ) + 1)) →
      (∀ d Δ : CavDis[N, M], ∃ f' : ℝ,
        HasDerivAt (fun s : ℝ => f (d + s • Δ)) f' 0 ∧
        f' ^ 2 ≤ K₁₆ * (B_std[N, M] d / ((N : ℝ) + 1) ^ 2 +
          B_std[N, M] d ^ 2 * ‖Matrix.of d.2.1‖ ^ 2 / ((N : ℝ) + 1) ^ 4) *
          ((∑ k, ∑ i, Δ.2.1 k i ^ 2) + (∑ i, Δ.2.2 i ^ 2) + Δ.1 ^ 2)) →
      Integrable (fun d => (f d - ∫ e, f e ∂cavLaw[N, M, 1]) ^ (2 * k)) cavLaw[N, M, 1] ∧
        ∫ d, (f d - ∫ e, f e ∂cavLaw[N, M, 1]) ^ (2 * k) ∂cavLaw[N, M, 1] ≤
          (K * k / ((N : ℝ) + 1)) ^ k := by
  obtain ⟨K, hK, h⟩ := exists_integral_sub_integral_pow_le_of_disorder_gradient (2 * K₉)
    (16 * K₁₆) (by positivity) (by positivity)
  refine ⟨K, hK, fun N M k hM hk f hf hgrowth hgrad => ?_⟩
  let T (p : Dis[N + 2, M]) : CavDis[N, M] :=
    (p.2 (Fin.last (N + 1)), (fun k i => p.1 k i.castSucc, fun i => p.2 i.castSucc))
  let B (p : Dis[N + 2, M]) : ℝ :=
    ((N + 2 : ℕ) : ℝ) + Real.sqrt (∑ k, ∑ i, p.1 k i ^ 2) + ∑ i, p.2 i ^ 2
  have hmp : MeasurePreserving T law[N + 2, M] cavLaw[N, M, 1] :=
    measurePreserving_disorder_to_cavityDisorder N M
  have hc : ((N + 2 : ℕ) : ℝ) = (N : ℝ) + 1 + 1 := by push_cast; ring
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hsum (g : Fin M → Fin (N + 2) → ℝ) :
      ∑ k, ∑ i : Fin (N + 1), g k i.castSucc ^ 2 ≤ ∑ k, ∑ i, g k i ^ 2 :=
    Finset.sum_le_sum fun k _ => by
      rw [Fin.sum_univ_castSucc (n := N + 1)]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have hB0 (p : Dis[N + 2, M]) : 0 ≤ B_std[N, M] (T p) := by positivity
  have hB (p : Dis[N + 2, M]) : B_std[N, M] (T p) ≤ B p := by
    dsimp only [B, T]
    rw [Fin.sum_univ_castSucc (n := N + 1) fun i => p.2 i ^ 2, hc]
    linarith only [Real.sqrt_le_sqrt (hsum p.1)]
  have hG (p : Dis[N + 2, M]) : ‖Matrix.of (T p).2.1‖ ≤ ‖Matrix.of p.1‖ :=
    Matrix.l2_opNorm_submatrix_le (Matrix.of p.1) Function.injective_id
      (Fin.castSucc_injective (N + 1))
  have hdiv (j : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
      x / ((N : ℝ) + 1) ^ j ≤ 2 ^ j * (y / ((N + 2 : ℕ) : ℝ) ^ j) := by
    have hle : ((N + 2 : ℕ) : ℝ) / 2 ≤ (N : ℝ) + 1 := by rw [hc]; linarith only [hN0]
    refine (div_le_div₀ (hx.trans hxy) hxy (by positivity)
      (pow_le_pow_left₀ (by positivity) hle j)).trans_eq ?_
    rw [div_pow]
    field_simp
  have hgr (p : Dis[N + 2, M]) : |f (T p)| ≤ 2 * K₉ * B p / ((N + 2 : ℕ) : ℝ) := by
    have h1 := hdiv 1 (hB0 p) (hB p)
    rw [pow_one, pow_one, pow_one] at h1
    refine (hgrowth (T p)).trans ?_
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left h1 hK₉).trans_eq (by ring)
  have hgd (p Δ : Dis[N + 2, M]) : ∃ f' : ℝ, HasDerivAt (fun s : ℝ => f (T (p + s • Δ))) f' 0 ∧
      f' ^ 2 ≤ 16 * K₁₆ * (B p / ((N + 2 : ℕ) : ℝ) ^ 2 +
        B p ^ 2 * ‖Matrix.of p.1‖ ^ 2 / ((N + 2 : ℕ) : ℝ) ^ 4) *
          ((∑ k, ∑ i, Δ.1 k i ^ 2) + ∑ i, Δ.2 i ^ 2) := by
    obtain ⟨f', hd, hb⟩ := hgrad (T p) (T Δ)
    refine ⟨f', hd, hb.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))⟩
    · have h2 := hdiv 2 (hB0 p) (hB p)
      have h4 := hdiv 4 (by positivity) (mul_le_mul (pow_le_pow_left₀ (hB0 p) (hB p) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (hG p) 2) (by positivity) (by positivity))
      have h0 : 0 ≤ B p / ((N + 2 : ℕ) : ℝ) ^ 2 := by positivity
      refine (mul_le_mul_of_nonneg_left (add_le_add h2 h4) hK₁₆).trans ?_
      rw [mul_comm (16 : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith only [h0]) hK₁₆
    · rw [Fin.sum_univ_castSucc (n := N + 1) fun i => Δ.2 i ^ 2, ← add_assoc]
      exact add_le_add_left (add_le_add_left (hsum Δ.1) _) _
  obtain ⟨hi, hle⟩ := h (N + 2) M k (by omega) (by omega) (fun p => f (T p))
    (hf.comp hmp.measurable) hgr hgd _ rfl
  have he : ∫ p, f (T p) ∂law[N + 2, M] = ∫ d, f d ∂cavLaw[N, M, 1] :=
    hmp.integral_comp_of_aestronglyMeasurable hf.aestronglyMeasurable
  rw [he] at hi hle
  have hm : AEStronglyMeasurable (fun d => (f d - ∫ e, f e ∂cavLaw[N, M, 1]) ^ (2 * k))
      cavLaw[N, M, 1] := ((hf.sub_const _).pow_const _).aestronglyMeasurable
  refine ⟨(hmp.integrable_comp hm).1 hi, (hmp.integral_comp_of_aestronglyMeasurable
    hm).symm.trans_le (hle.trans (pow_le_pow_left₀ (by positivity) ?_ k))⟩
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by rw [hc]; linarith)

/-- **Concentration of an observable under a random measure driven by the cavity disorder.** The
probability measures `Γ d` depend on the disorder `d = (y, g, g₀)` with `y ~ 𝒩(0, r)`. If the
averages `m d = ∫ f ∂(Γ d)` have the growth and the derivatives of
`exists_integral_sub_integral_pow_le_of_cavityDisorder_gradient`, and `f` is concentrated around
`m d` under `Γ d`, then `f` is concentrated around the average of `m`. This gives Eq. (3.111) for
`R_{1,1}` with `Γ d = G d` and for `R_{1,2}` with `Γ d = G d ⊗ G d`. -/
private theorem exists_integral_integral_sub_pow_le_of_cavityDisorder_gradient
    {K₉ K₁₁ K₁₆ R : ℝ} (hK₉ : 0 ≤ K₉) (hK₁₁ : 0 ≤ K₁₁) (hK₁₆ : 0 ≤ K₁₆) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M k : ℕ) (r : ℝ≥0), (r : ℝ) ≤ R → M ≤ 10 * (N + 1) → 4 * k ≤ N + 1 →
      ∀ {X : Type} [MeasurableSpace X] (Γ : CavDis[N, M] → Measure X)
        [∀ d, IsProbabilityMeasure (Γ d)] {f : X → ℝ}, Measurable f →
      (∀ F : CavDis[N, M] → X → ℝ, Measurable (Function.uncurry F) →
        (∀ d, Integrable (F d) (Γ d)) → Measurable fun d => ∫ p, F d p ∂(Γ d)) →
      (∀ d, Integrable f (Γ d)) →
      (∀ d, |∫ p, f p ∂(Γ d)| ≤ K₉ * B_std[N, M] d / ((N : ℝ) + 1)) →
      (∀ d Δ : CavDis[N, M], ∃ f' : ℝ,
        HasDerivAt (fun s : ℝ => ∫ p, f p ∂(Γ (d + s • Δ))) f' 0 ∧
        f' ^ 2 ≤ K₁₆ * (B_std[N, M] d / ((N : ℝ) + 1) ^ 2 +
          B_std[N, M] d ^ 2 * ‖Matrix.of d.2.1‖ ^ 2 / ((N : ℝ) + 1) ^ 4) *
          ((∑ k, ∑ i, Δ.2.1 k i ^ 2) + (∑ i, Δ.2.2 i ^ 2) + Δ.1 ^ 2)) →
      (∀ d, Integrable (fun p => (f p - ∫ q, f q ∂(Γ d)) ^ (2 * k)) (Γ d) ∧
        ∫ p, (f p - ∫ q, f q ∂(Γ d)) ^ (2 * k) ∂(Γ d) ≤
          (K₁₁ * k * B_std[N, M] d / ((N : ℝ) + 1) ^ 2) ^ k) →
      Integrable (fun d => ∫ p, (f p - ∫ e, ∫ q, f q ∂(Γ e) ∂cavLaw[N, M, r]) ^ (2 * k) ∂(Γ d))
          cavLaw[N, M, r] ∧
        ∫ d, ∫ p, (f p - ∫ e, ∫ q, f q ∂(Γ e) ∂cavLaw[N, M, r]) ^ (2 * k) ∂(Γ d)
            ∂cavLaw[N, M, r] ≤
          (K * k / ((N : ℝ) + 1)) ^ k := by
  obtain ⟨K₁₇, hK₁₇, h317⟩ := exists_integral_sub_integral_pow_le_of_cavityDisorder_gradient
    (K₉ * (1 + R)) (K₁₆ * (1 + R) ^ 3) (by positivity) (by positivity)
  refine ⟨4 * (48 * K₁₁ * (1 + R) + K₁₇), by positivity,
    fun N M k r hrR hM hk X _ Γ _ f hf hmeas hfi hgrowth₀ hgrad₀ hquench => ?_⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  have hN0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hkN : k ≤ N + 1 := by omega
  let S : CavDis[N, M] → CavDis[N, M] := fun d => (Real.sqrt (r : ℝ) * d.1, d.2)
  have hmpS : MeasurePreserving S cavLaw[N, M, 1] cavLaw[N, M, r] :=
    measurePreserving_sqrt_mul_cavityDisorder N M r
  have hS_line (d Δ : CavDis[N, M]) (s : ℝ) : S (d + s • Δ) = S d + s • S Δ :=
    Prod.ext (by simp only [S, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring) rfl
  obtain ⟨m, hm⟩ : ∃ m : CavDis[N, M] → ℝ, ∀ d, ∫ q, f q ∂(Γ d) = m d := ⟨_, fun _ => rfl⟩
  have hmm : Measurable m := (funext hm) ▸ hmeas (fun _ => f) (hf.comp measurable_snd) hfi
  simp only [hm] at hgrowth₀ hgrad₀ hquench ⊢
  have hB0 (d : CavDis[N, M]) : 0 ≤ B_std[N, M] d :=
    add_nonneg (add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (sq_nonneg _)
  have hr1 (x : ℝ) : (Real.sqrt (r : ℝ) * x) ^ 2 ≤ R * x ^ 2 := by
    rw [mul_pow, Real.sq_sqrt r.coe_nonneg]
    exact mul_le_mul_of_nonneg_right hrR (sq_nonneg _)
  have hB_scale (d : CavDis[N, M]) : B_std[N, M] (S d) ≤ (1 + R) * B_std[N, M] d := by
    have hnn : 0 ≤ ((N : ℝ) + 1) + Real.sqrt (∑ k, ∑ i, d.2.1 k i ^ 2) +
        ∑ i, d.2.2 i ^ 2 := add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    change ((N : ℝ) + 1) + Real.sqrt (∑ k, ∑ i, d.2.1 k i ^ 2) + (∑ i, d.2.2 i ^ 2) +
      (Real.sqrt (r : ℝ) * d.1) ^ 2 ≤ _
    nlinarith only [hr1 d.1, sq_nonneg d.1, mul_nonneg hR hnn]
  have hgrowth (d : CavDis[N, M]) :
      |m (S d)| ≤ (K₉ * (1 + R)) * B_std[N, M] d / ((N : ℝ) + 1) := by
    refine (hgrowth₀ (S d)).trans (div_le_div_of_nonneg_right ?_ hN0.le)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB_scale d) hK₉
  have hgrad (d Δ : CavDis[N, M]) : ∃ f' : ℝ,
      HasDerivAt (fun s : ℝ => m (S (d + s • Δ))) f' 0 ∧
      f' ^ 2 ≤ (K₁₆ * (1 + R) ^ 3) * (B_std[N, M] d / ((N : ℝ) + 1) ^ 2 +
        B_std[N, M] d ^ 2 * ‖Matrix.of d.2.1‖ ^ 2 / ((N : ℝ) + 1) ^ 4) *
        ((∑ k, ∑ i, Δ.2.1 k i ^ 2) + (∑ i, Δ.2.2 i ^ 2) + Δ.1 ^ 2) := by
    obtain ⟨f', hf', hb⟩ := hgrad₀ (S d) (S Δ)
    refine ⟨f', by simpa only [hS_line] using hf', hb.trans ?_⟩
    have hR1 : (1 : ℝ) ≤ 1 + R := by linarith
    have h1 : B_std[N, M] (S d) ≤ (1 + R) ^ 2 * B_std[N, M] d :=
      (hB_scale d).trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hR1 two_ne_zero) (hB0 d))
    have h2 : B_std[N, M] (S d) ^ 2 ≤ (1 + R) ^ 2 * B_std[N, M] d ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (hB0 _) (hB_scale d) 2
    have hΔ0 : 0 ≤ (∑ k, ∑ i, Δ.2.1 k i ^ 2) + ∑ i, Δ.2.2 i ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hΔ : (∑ k, ∑ i, (S Δ).2.1 k i ^ 2) + (∑ i, (S Δ).2.2 i ^ 2) + (S Δ).1 ^ 2 ≤
        (1 + R) * ((∑ k, ∑ i, Δ.2.1 k i ^ 2) + (∑ i, Δ.2.2 i ^ 2) + Δ.1 ^ 2) := by
      change (∑ k, ∑ i, Δ.2.1 k i ^ 2) + (∑ i, Δ.2.2 i ^ 2) + (Real.sqrt (r : ℝ) * Δ.1) ^ 2 ≤ _
      nlinarith only [hr1 Δ.1, sq_nonneg Δ.1, mul_nonneg hR hΔ0]
    calc _ ≤ K₁₆ * ((1 + R) ^ 2 * B_std[N, M] d / ((N : ℝ) + 1) ^ 2 +
            (1 + R) ^ 2 * B_std[N, M] d ^ 2 * ‖Matrix.of d.2.1‖ ^ 2 / ((N : ℝ) + 1) ^ 4) *
          ((1 + R) * ((∑ k, ∑ i, Δ.2.1 k i ^ 2) + (∑ i, Δ.2.2 i ^ 2) + Δ.1 ^ 2)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add
            (div_le_div_of_nonneg_right h1 (by positivity))
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
              (by positivity))) hK₁₆) hΔ (add_nonneg hΔ0 (sq_nonneg _)) ?_
          have := hB0 d
          positivity
      _ = _ := by ring
  have h17 := h317 N M k hM hk (fun d => m (S d)) (hmm.comp hmpS.measurable) hgrowth hgrad
  have hmean_eq : ∫ e, m (S e) ∂cavLaw[N, M, 1] = ∫ e, m e ∂cavLaw[N, M, r] := by
    rw [← hmpS.map_eq, integral_map hmpS.measurable.aemeasurable hmm.aestronglyMeasurable]
  rw [hmean_eq] at h17
  set c : ℝ := ∫ e, m e ∂cavLaw[N, M, r]
  -- a bound for the standardized disorder gives the bound for `cavLaw[N, M, r]`
  have htransfer {g : CavDis[N, M] → ℝ} (hg : Measurable g) {a : ℝ}
      (h : Integrable (fun d => g (S d)) cavLaw[N, M, 1] ∧ ∫ d, g (S d) ∂cavLaw[N, M, 1] ≤ a) :
      Integrable g cavLaw[N, M, r] ∧ ∫ d, g d ∂cavLaw[N, M, r] ≤ a := by
    refine ⟨(hmpS.integrable_comp hg.aestronglyMeasurable).1 h.1, ?_⟩
    rw [← hmpS.map_eq, integral_map hmpS.measurable.aemeasurable hg.aestronglyMeasurable]
    exact h.2
  have h17' := htransfer ((hmm.sub_const c).pow_const (2 * k)) h17
  have hq_meas : Measurable fun d : CavDis[N, M] => ∫ p, (f p - m d) ^ (2 * k) ∂(Γ d) :=
    hmeas (fun d p => (f p - m d) ^ (2 * k))
      (((hf.comp measurable_snd).sub (hmm.comp measurable_fst)).pow_const _)
      fun d => (hquench d).1
  have h12 := htransfer hq_meas (a := (48 * K₁₁ * (1 + R) * k / ((N : ℝ) + 1)) ^ k) (by
    have hrad := integral_cavity_radius_pow_le (N := N) (M := M) hM hkN
    have hpt (d : CavDis[N, M]) : ∫ p, (f p - m (S d)) ^ (2 * k) ∂(Γ (S d)) ≤
        (K₁₁ * (1 + R) * k / ((N : ℝ) + 1) ^ 2) ^ k * B_std[N, M] d ^ k := by
      refine (hquench (S d)).2.trans ?_
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ k
      calc K₁₁ * k * B_std[N, M] (S d) / ((N : ℝ) + 1) ^ 2
          ≤ K₁₁ * k * ((1 + R) * B_std[N, M] d) / ((N : ℝ) + 1) ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hB_scale d) (by positivity))
              (by positivity)
        _ = K₁₁ * (1 + R) * k / ((N : ℝ) + 1) ^ 2 * B_std[N, M] d := by ring
    have hi : Integrable (fun d => ∫ p, (f p - m (S d)) ^ (2 * k) ∂(Γ (S d))) cavLaw[N, M, 1] :=
      Integrable.mono' (hrad.1.const_mul _) (hq_meas.comp hmpS.measurable).aestronglyMeasurable
        (ae_of_all _ fun d => by
          rw [Real.norm_of_nonneg (integral_nonneg fun p => (even_two_mul k).pow_nonneg _)]
          exact hpt d)
    refine ⟨hi, (integral_mono hi (hrad.1.const_mul _) hpt).trans ?_⟩
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hrad.2 (by positivity)).trans_eq ?_
    rw [← mul_pow]; congr 1; field_simp)
  have hmc : Measurable fun d => ∫ p, (f p - c) ^ (2 * k) ∂(Γ d) :=
    hmeas (fun _ p => (f p - c) ^ (2 * k)) (((hf.sub_const c).pow_const _).comp measurable_snd)
      fun d => by
        simpa only [sub_add_sub_cancel] using (integral_add_pow_two_mul_le (μ := Γ d)
          (X := fun p => f p - m d) (Y := fun _ => m d - c)
          (hf.sub_const _).aestronglyMeasurable aestronglyMeasurable_const (hquench d).1
          (integrable_const _)).1
  have h := integral_integral_sub_pow_le_of_center (P := cavLaw[N, M, r]) (G := Γ) hf hk0 c hmc
    (fun d => (hquench d).1) (a := 48 * K₁₁ * (1 + R) * k / ((N : ℝ) + 1))
    (b := K₁₇ * k / ((N : ℝ) + 1)) (by positivity) (by positivity) h12.1 h12.2 h17'.1 h17'.2
  refine ⟨h.1, h.2.trans_eq ?_⟩
  congr 1; ring

/-- **Talagrand, Eq. (3.111) (uniform-in-`t` Theorem 3.1.18) for `R_{1,1}`:** for `4 k ≤ N + 1`,
`ν_t ((R_{1,1} - ν_t (R_{1,1})) ^ (2 k)) ≤ (K k / (N + 1)) ^ k`, uniformly in `t ∈ [0, 1]`,
where `K` depends only on `κ₀, h₀, D, R, R_diff`. -/
theorem exists_integral_shcherbinaTirozziCavity_selfOverlap_sub_pow_le
    (κ₀ h₀ D R R_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M k : ℕ) (κ h t rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → 0 ≤ t → t ≤ 1 → rBar ≤ r → (r : ℝ) ≤ R →
      (r : ℝ) - rBar ≤ R_diff → M ≤ 10 * (N + 1) → 4 * k ≤ N + 1 →
      ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) → (∀ x, -D * (1 + |x|) ≤ u x) →
      Differentiable ℝ u → (∀ x, |deriv u x| ≤ D) →
      (∀ a b, |deriv u a - deriv u b| ≤ D * |a - b|) →
      let G : CavDis[N, M] → Measure (ℝ^(N + 1)) := fun d =>
        volume.tilted fun σ =>
          -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u) d.2.1 d.2.2 σ
      Integrable (fun d => ∫ σ, (((N : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2 -
            ∫ e, ∫ τ, ((N : ℝ) + 1)⁻¹ * ‖τ‖ ^ 2 ∂(G e) ∂cavLaw[N, M, r]) ^ (2 * k) ∂(G d))
          cavLaw[N, M, r] ∧
        ∫ d, ∫ σ, (((N : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2 -
            ∫ e, ∫ τ, ((N : ℝ) + 1)⁻¹ * ‖τ‖ ^ 2 ∂(G e) ∂cavLaw[N, M, r]) ^ (2 * k) ∂(G d)
            ∂cavLaw[N, M, r] ≤
          (K * k / ((N : ℝ) + 1)) ^ k := by
  obtain ⟨K₉, hK₉, h319⟩ :=
    exists_integral_sq_norm_pow_shcherbinaTirozziCavity_le κ₀ h₀ D R_diff hκ₀
  obtain ⟨K₁₁, hK₁₁, h335⟩ :=
    exists_integral_shcherbinaTirozziCavity_selfOverlap_sub_mean_pow_le κ₀ h₀ D R_diff hκ₀
  obtain ⟨K₁₆, hK₁₆, h316⟩ :=
    exists_hasDerivAt_integral_shcherbinaTirozziCavity_selfOverlap_line κ₀ h₀ D R_diff hκ₀
  obtain ⟨K, hK, hmain⟩ := exists_integral_integral_sub_pow_le_of_cavityDisorder_gradient
    hK₉ hK₁₁ hK₁₆ (le_max_right R 0)
  refine ⟨K, hK,
    fun N M k κ h t rBar r u hκ hh ht0 ht1 hrr hrR hrr_diff hM hk hu hu0 hD hud hD1 hD2 => ?_⟩
  intro G
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  have hum := hu.measurable_of_univ
  have hN0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hprob (d : CavDis[N, M]) : IsProbabilityMeasure (G d) :=
    isProbabilityMeasure_shcherbinaTirozziCavityGibbs hκ0 hrr ht1 (fun _ => hum) (fun _ => hu0)
      d.2.1 d.2.2
  have hE : Measurable fun p : CavDis[N, M] × ℝ^(N + 1) =>
      -shcherbinaTirozziCavityHamiltonian κ h r rBar t p.1.1 (fun _ => u) p.1.2.1 p.1.2.2 p.2 :=
    (measurable_shcherbinaTirozziCavityHamiltonian κ h r rBar t (fun _ => hum)).neg
  have hsq (d : CavDis[N, M]) := h319 N M 1 κ h r rBar t d.1 u d.2.1 d.2.2
    hκ hh ht0 ht1 hrr hrr_diff hM (by omega) hum hu0 hD
  simp only [mul_one, pow_one] at hsq
  refine hmain N M k r (hrR.trans (le_max_left R 0)) hM hk G (by fun_prop)
    (fun F hF _ => measurable_integral_tilted_dep hE hF) (fun d => (hsq d).1.const_mul _)
    (fun d => ?_) (fun d Δ => h316 N M κ h r rBar t d.1 Δ.1 u d.2.1 Δ.2.1 d.2.2 Δ.2.2
      hκ hh ht0 ht1 hrr hrr_diff hM hu hu0 hD hud hD1 hD2)
    fun d => h335 N M k κ h r rBar t d.1 u d.2.1 d.2.2 hκ hh ht0 ht1 hrr hrr_diff hM (by omega)
      hu hu0 hD (G d) rfl
  rw [abs_of_nonneg (integral_nonneg fun τ => mul_nonneg (inv_nonneg.2 hN0.le) (sq_nonneg _)),
    integral_const_mul, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hsq d).2 (inv_nonneg.2 hN0.le)

/-- **Talagrand, Eq. (3.111) (uniform-in-`t` Theorem 3.1.18) for `R_{1,2}`:** for `4 k ≤ N + 1`,
`ν_t ((R_{1,2} - ν_t (R_{1,2})) ^ (2 k)) ≤ (K k / (N + 1)) ^ k`, uniformly in `t ∈ [0, 1]`,
where `K` depends only on `κ₀, h₀, D, R, R_diff`. -/
theorem exists_integral_shcherbinaTirozziCavity_overlap_sub_pow_le
    (κ₀ h₀ D R R_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M k : ℕ) (κ h t rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → 0 ≤ t → t ≤ 1 → rBar ≤ r → (r : ℝ) ≤ R →
      (r : ℝ) - rBar ≤ R_diff → M ≤ 10 * (N + 1) → 4 * k ≤ N + 1 →
      ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) → (∀ x, -D * (1 + |x|) ≤ u x) →
      Differentiable ℝ u → (∀ x, |deriv u x| ≤ D) →
      (∀ a b, |deriv u a - deriv u b| ≤ D * |a - b|) →
      let G : CavDis[N, M] → Measure (ℝ^(N + 1)) := fun d =>
        volume.tilted fun σ =>
          -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u) d.2.1 d.2.2 σ
      Integrable (fun d => ∫ p, (((N : ℝ) + 1)⁻¹ * ⟪p.1, p.2⟫ -
            ∫ e, ∫ q, ((N : ℝ) + 1)⁻¹ * ⟪q.1, q.2⟫ ∂((G e).prod (G e)) ∂cavLaw[N, M, r]) ^ (2 * k)
            ∂((G d).prod (G d))) cavLaw[N, M, r] ∧
        ∫ d, ∫ p, (((N : ℝ) + 1)⁻¹ * ⟪p.1, p.2⟫ -
            ∫ e, ∫ q, ((N : ℝ) + 1)⁻¹ * ⟪q.1, q.2⟫ ∂((G e).prod (G e)) ∂cavLaw[N, M, r]) ^ (2 * k)
            ∂((G d).prod (G d)) ∂cavLaw[N, M, r] ≤
          (K * k / ((N : ℝ) + 1)) ^ k := by
  obtain ⟨K₉, hK₉, h319⟩ :=
    exists_integral_sq_norm_pow_shcherbinaTirozziCavity_le κ₀ h₀ D R_diff hκ₀
  obtain ⟨K₁₁, hK₁₁, h334⟩ :=
    exists_integral_shcherbinaTirozziCavity_overlap_sub_mean_pow_le κ₀ h₀ D R_diff hκ₀
  obtain ⟨K₁₆, hK₁₆, h316⟩ :=
    exists_hasDerivAt_integral_shcherbinaTirozziCavity_overlap_line κ₀ h₀ D R_diff hκ₀
  obtain ⟨K, hK, hmain⟩ := exists_integral_integral_sub_pow_le_of_cavityDisorder_gradient
    hK₉ hK₁₁ hK₁₆ (le_max_right R 0)
  refine ⟨K, hK,
    fun N M k κ h t rBar r u hκ hh ht0 ht1 hrr hrR hrr_diff hM hk hu hu0 hD hud hD1 hD2 => ?_⟩
  intro G
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  have hum := hu.measurable_of_univ
  have hN0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hprob (d : CavDis[N, M]) : IsProbabilityMeasure (G d) :=
    isProbabilityMeasure_shcherbinaTirozziCavityGibbs hκ0 hrr ht1 (fun _ => hum) (fun _ => hu0)
      d.2.1 d.2.2
  have hE : Measurable fun p : CavDis[N, M] × ℝ^(N + 1) =>
      -shcherbinaTirozziCavityHamiltonian κ h r rBar t p.1.1 (fun _ => u) p.1.2.1 p.1.2.2 p.2 :=
    (measurable_shcherbinaTirozziCavityHamiltonian κ h r rBar t (fun _ => hum)).neg
  have hsq (d : CavDis[N, M]) := h319 N M 1 κ h r rBar t d.1 u d.2.1 d.2.2
    hκ hh ht0 ht1 hrr hrr_diff hM (by omega) hum hu0 hD
  simp only [mul_one, pow_one] at hsq
  have hnorm (d : CavDis[N, M]) : MemLp (fun σ : ℝ^(N + 1) => σ) 2 (G d) :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 (hsq d).1
  have h1 (d : CavDis[N, M]) := (hnorm d).integrable one_le_two
  refine hmain N M k r (hrR.trans (le_max_left R 0)) hM hk (fun d => (G d).prod (G d))
    (by fun_prop) (fun F hF hFi => measurable_integral_prod_tilted_dep hE hF hFi)
    (fun d => ((h1 d).inner_fst_snd (h1 d)).const_mul _) (fun d => ?_)
    (fun d Δ => h316 N M κ h r rBar t d.1 Δ.1 u d.2.1 Δ.2.1 d.2.2 Δ.2.2
      hκ hh ht0 ht1 hrr hrr_diff hM hu hu0 hD hud hD1 hD2 (fun s => G (d + s • Δ)) fun _ => rfl)
    fun d => h334 N M k κ h r rBar t d.1 u d.2.1 d.2.2 hκ hh ht0 ht1 hrr hrr_diff hM (by omega)
      hu hu0 hD (G d) rfl
  rw [integral_const_mul_inner_prod_self (h1 d),
    abs_of_nonneg (mul_nonneg (inv_nonneg.2 hN0.le) (sq_nonneg _)), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((sq_norm_integral_le_integral_sq_norm (hnorm d)).trans
    (hsq d).2) (inv_nonneg.2 hN0.le)

end SpinGlasses

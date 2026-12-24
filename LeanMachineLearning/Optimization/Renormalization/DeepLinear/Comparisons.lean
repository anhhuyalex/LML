/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Comparisons of finite width kernel formulas

The first order average kernels of deep linear networks, compared with two other derivations
(Appendix D.6 of Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural
networks* (2024)). L. Aitchison, *Why bigger is not always better* (2020) gives a recursion for the
zero temperature kernels; Q. Li and H. Sompolinsky, *Statistical mechanics of deep linear neural
networks* (2021) give kernels in terms of the root of an implicit equation, whose limit at small
load `α = p / n` is taken here.

## Main results

* `NeuralNetwork.DeepLinear.eq_smul_of_aitchison_recurrence`: the linearized recursion has a unique
  solution, `n_d n_ℓ ∑_{l ≤ ℓ} n_l⁻¹ Δ` ((D.211)-(D.219) of the thesis).
* `NeuralNetwork.DeepLinear.exists_unique_pos_root_liSompolinsky`: the implicit equation (D.223)
  has a unique positive root.
* `NeuralNetwork.DeepLinear.tendsto_root_liSompolinsky`: the root tends to one as `α → 0`, so the
  matrix entries (D.221) tend to the layer index.
-/

public section

open Filter Finset Set
open scoped Topology

namespace NeuralNetwork.DeepLinear

/-- **The linearized Aitchison recursion has a unique solution** ((D.211)-(D.219)). `K ℓ` is the
`1/n_ℓ` correction of the kernel of layer `ℓ`, extended by `K 0 = 0`, and `Δ = G_yy - G_xx`. -/
theorem eq_smul_of_aitchison_recurrence {M : Type*} [AddCommGroup M] [Module ℝ M] {d : ℕ}
    (hd : 2 ≤ d) {n : ℕ → ℝ} (hn : ∀ ℓ, n ℓ ≠ 0) {K : ℕ → M} (h0 : K 0 = 0) (nd : ℝ) (Δ : M)
    (hfirst : 3 ≤ d → K 2 = (1 + n 2 / n 1) • K 1)
    (hmid : ∀ ℓ, 2 ≤ ℓ → ℓ + 2 ≤ d →
      K (ℓ + 1) - (1 + n (ℓ + 1) / n ℓ) • K ℓ + (n ℓ / n (ℓ - 1)) • K (ℓ - 1) = 0)
    (hlast : nd • Δ - K (d - 1) + (n (d - 1) / n (d - 2)) • K (d - 2) = 0)
    {ℓ : ℕ} (hℓ : ℓ + 1 ≤ d) :
    K ℓ = (nd * n ℓ * ∑ l ∈ range ℓ, (n (l + 1))⁻¹) • Δ := by
  set D : ℕ → M := fun j => K (j + 1) - (n (j + 1) / n j) • K j with hD
  have hD0 : D 0 = K 1 := by simp [hD, h0]
  have hstep : ∀ j, j + 3 ≤ d → D (j + 1) = D j := by
    intro j hj
    rcases j with _ | j
    · rw [hD0]
      simp only [hD, zero_add, one_add_one_eq_two]
      rw [hfirst (by omega), add_smul, one_smul, add_sub_cancel_right]
    · have h := hmid (j + 2) (by omega) (by omega)
      rw [add_smul, one_smul, show j + 2 - 1 = j + 1 from by omega] at h
      rw [← sub_eq_zero, ← h]
      simp only [hD]
      abel
  have hconst : ∀ j, j + 2 ≤ d → D j = D 0 := by
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih => exact fun hj => (hstep j (by omega)).trans (ih (by omega))
  have hend : D 0 = nd • Δ := by
    rw [← hconst (d - 2) (by omega)]
    simp only [hD, show d - 2 + 1 = d - 1 from by omega]
    rw [sub_eq_zero.1 (show nd • Δ - (K (d - 1) - (n (d - 1) / n (d - 2)) • K (d - 2)) = 0 by
      rw [← hlast]; abel)]
  induction ℓ with
  | zero => simp [h0]
  | succ ℓ ih =>
    have h : K (ℓ + 1) = D ℓ + (n (ℓ + 1) / n ℓ) • K ℓ := (sub_add_cancel _ _).symm
    rw [h, hconst ℓ (by omega), hend, ih (by omega), smul_smul, ← add_smul, sum_range_succ]
    congr 1
    have h1 := hn ℓ
    have h2 := hn (ℓ + 1)
    field_simp
    ring

/-- **The implicit equation of Li and Sompolinsky has a unique positive root** ((D.223)), for a
load `0 < α < 1` and `a = σ^(-2(d-1)) ω ≥ 0`, with `k = d - 1`. -/
theorem exists_unique_pos_root_liSompolinsky {α a : ℝ} (hα : 0 < α) (hα1 : α < 1) (ha : 0 ≤ a)
    (k : ℕ) : ∃! z : ℝ, 0 < z ∧ 1 - α = z - α * a / z ^ k := by
  have h1 : 0 < 1 - α := sub_pos.2 hα1
  set f : ℝ → ℝ := fun z => z - α * a / z ^ k with hf
  have hmono : StrictMonoOn f (Ioi 0) := fun x hx y _ hxy => by
    have : α * a / y ^ k ≤ α * a / x ^ k :=
      div_le_div_of_nonneg_left (mul_nonneg hα.le ha) (pow_pos hx _)
        (pow_le_pow_left₀ (le_of_lt hx) hxy.le _)
    simp only [hf]
    linarith
  set b := 1 - α + α * a / (1 - α) ^ k with hb
  have hle : 1 - α ≤ b := le_add_of_nonneg_right (div_nonneg (mul_nonneg hα.le ha)
    (pow_nonneg h1.le _))
  have hcont : ContinuousOn f (Icc (1 - α) b) :=
    continuousOn_id.sub (continuousOn_const.div (continuousOn_pow k)
      fun z hz => (pow_pos (h1.trans_le hz.1) _).ne')
  have hmem : 1 - α ∈ Icc (f (1 - α)) (f b) := by
    refine ⟨sub_le_self _ (div_nonneg (mul_nonneg hα.le ha) (pow_nonneg h1.le _)), ?_⟩
    have : α * a / b ^ k ≤ α * a / (1 - α) ^ k :=
      div_le_div_of_nonneg_left (mul_nonneg hα.le ha) (pow_pos h1 _)
        (pow_le_pow_left₀ h1.le hle _)
    simp only [hf]
    linarith
  obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc hle hcont hmem
  have hz0 : 0 < z := h1.trans_le hz.1
  exact ⟨z, ⟨hz0, hfz.symm⟩, fun y hy => hmono.injOn hy.1 hz0 (hy.2.symm.trans hfz.symm)⟩

/-- **The root tends to one at small load**, so `∑_{i < ℓ} z^i`, the entry (D.221) without its
power of `z`, tends to `ℓ` ((D.224)-(D.225)). -/
theorem tendsto_root_liSompolinsky {a : ℝ} (ha : 0 ≤ a) (k ℓ : ℕ) {z : ℝ → ℝ}
    (hz : ∀ᶠ α in 𝓝[>] 0, 0 < z α ∧ 1 - α = z α - α * a / z α ^ k) :
    Tendsto z (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun α => (z α ^ k)⁻¹ * ∑ i ∈ range ℓ, z α ^ i) (𝓝[>] 0) (𝓝 ℓ) := by
  have hlo : Tendsto (fun α : ℝ => 1 - α) (𝓝[>] 0) (𝓝 1) :=
    ((continuous_const.sub continuous_id).tendsto' 0 1 (sub_zero 1)).mono_left nhdsWithin_le_nhds
  have hα0 : Tendsto (fun α : ℝ => α * a) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul a)).mono_left nhdsWithin_le_nhds
  have hhi : Tendsto (fun α : ℝ => 1 - α + α * a / (1 - α) ^ k) (𝓝[>] 0) (𝓝 1) := by
    have h := hlo.add (hα0.div (hlo.pow k) (by simp))
    rwa [zero_div, add_zero] at h
  have hlim : Tendsto z (𝓝[>] 0) (𝓝 1) := by
    have hsmall : ∀ᶠ α : ℝ in 𝓝[>] 0, α < 1 :=
      nhdsWithin_le_nhds (eventually_lt_nhds one_pos)
    have hboth : ∀ᶠ α in 𝓝[>] 0, 1 - α ≤ z α ∧ z α ≤ 1 - α + α * a / (1 - α) ^ k := by
      filter_upwards [hz, hsmall, self_mem_nhdsWithin] with α ⟨hzpos, heq⟩ h1 (hpos : 0 < α)
      have hαa : 0 ≤ α * a := mul_nonneg hpos.le ha
      have hlow : 1 - α ≤ z α := by
        have := div_nonneg hαa (pow_nonneg hzpos.le k)
        linarith
      have : α * a / z α ^ k ≤ α * a / (1 - α) ^ k :=
        div_le_div_of_nonneg_left hαa (pow_pos (sub_pos.2 h1) _)
          (pow_le_pow_left₀ (sub_pos.2 h1).le hlow _)
      exact ⟨hlow, by linarith⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi (hboth.mono fun _ h => h.1)
      (hboth.mono fun _ h => h.2)
  refine ⟨hlim, ?_⟩
  have h := ((hlim.pow k).inv₀ (by simp)).mul
    (tendsto_finsetSum (range ℓ) fun i _ => hlim.pow i)
  simpa using h

end NeuralNetwork.DeepLinear

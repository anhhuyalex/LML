/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostEmpiricalApprox
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostEmpiricalLLN
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostMomentCompact
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.OperatorScaling
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostEmbedding
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostEmpirical
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostQuadratic
import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg

/-!
# Cavity operators A and B for the assignment problem (Talagrand, Section 7.6)

We formalize Propositions 7.6.2 and 7.6.5 of Talagrand's *Mean Field Models for Spin Glasses*
(Volume I) using the sampling-operator approach (gate G4 of the Chapter 7 plan):

* **Operator `A` (Proposition 7.6.2):** For `α > 0`, `κ ≥ 1 + α`, `0 < β ≤ α / 160`, and any
  probability measure `μ` on `[0, 1]` with `∫ x dμ ≥ α / 4`, there exists a unique probability
  measure `A(μ)` on `[0, ∞)` (with finite 4th moment) satisfying (7.82) for every finite family
  `u : Fin M → [0, 1]` with `N ≤ M ≤ κ N`, `β N ≥ 1`, and `M⁻¹ ∑ u ≥ α / 4`. Moreover,
  `Δ(A(μ), A(μ')) ≤ L₁ β² (∫ x dμ - ∫ x dμ')² + L₂ β³ Δ(μ, μ')` (7.83).
* **Operator `B` (Proposition 7.6.5):** For `β > 0` (`β ≤ 2`) and any probability measure `ν` on
  `[0, ∞)` with finite 4th moment `∫ x⁴ dν ≤ C`, there exists a unique probability measure `B(ν)`
  on `[0, 1]` satisfying (7.87) for every finite family `w : Fin N → [0, ∞)` with `β N ≥ 1`.
  Moreover, `Δ(B(ν), B(ν')) ≤ (2 / β²) Δ(ν, ν')` (7.88).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 7.6,
  Propositions 7.6.2 and 7.6.5.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal

namespace SpinGlasses

local notation "weightLaw[" γ "]" =>
  Measure.map (fun x : ℝ => exp (-(γ * x))) (volume.restrict (Icc (0 : ℝ) 1))

/-! ### The row-ratio and column-ratio limit laws: sampling forms (7.82) and (7.87)

The book's operator `A` sends the limit law `μ` of the column ratios
`u = Z(S, T ∖ {j}) / Z(S, T) ∈ [0, 1]` to the limit law `ν = A(μ)` of the row ratios
`w = Z(S ∖ {i}, T) / Z(S, T) = (∑ₗ a(ℓ) u(ℓ))⁻¹`; its operator `B` sends `ν` back to the
column-ratio law `μ = B(ν)` of `u = (1 + ∑ₖ a(k) w(k))⁻¹`. The book defines `A(μ)` and `B(ν)` by
the Poisson formulas (7.9)–(7.10), but its proofs in Section 7.6 use only the approximation
properties (7.82) and (7.87). These properties determine the two laws (`exists_isRowRatioLimitLaw`,
`exists_isColumnRatioLimitLaw`) and are the form in which Theorem 7.1.2 is stated (gate G4 of the
Chapter 7 plan). Each predicate is used by the existence
statement, by the Lipschitz bound, by the subsequence steps of Propositions 7.6.4 and 7.6.6 and by
the uniqueness class of Theorem 7.1.2. -/

/-- **`ν` is the row-ratio limit law of `μ`:** `ν = A(μ)` for the operator `A` of Talagrand
(7.9), characterized by its approximation property (7.82). In the sampling sense: for every
`N ≤ M ≤ κ N` with `β N ≥ 1` and every `u : Fin M → [0, 1]` with mean at least `α₀ / 4`, the law
of `(∑ₗ a(ℓ) u(ℓ))⁻¹` for i.i.d. weights `a(ℓ) = exp (-β N X_ℓ)` is within
`K₁ (1 / N + |M / N - (1 + α)|) + L₁ β² (∫ x dμ - M⁻¹ ∑ u)² + L₂ β³ Δ(μ, μ_u)` of `ν` in `Δ`, where
`μ_u` is the empirical measure of `u`. -/
def IsRowRatioLimitLaw (α α₀ κ β K₁ L₁ L₂ : ℝ) (μ ν : Measure ℝ) : Prop :=
  ∀ {N M : ℕ}, 1 ≤ β * N → N ≤ M → (M : ℝ) ≤ κ * N →
    ∀ {u : Fin M → ℝ}, 0 ≤ u → u ≤ 1 → α₀ / 4 ≤ (M : ℝ)⁻¹ * ∑ l : Fin M, u l →
      transportCost (fun x y : ℝ => edist x y ^ 2) ν
          ((Measure.pi fun _ : Fin M => weightLaw[β * N]).map
            fun a => (∑ l : Fin M, a l * u l)⁻¹) ≤
        ENNReal.ofReal (K₁ * (1 / (N : ℝ) + |(M : ℝ) / N - (1 + α)|) +
          L₁ * β ^ 2 * (∫ x, x ∂μ - (M : ℝ)⁻¹ * ∑ l : Fin M, u l) ^ 2) +
        ENNReal.ofReal (L₂ * β ^ 3) *
          transportCost (fun x y : ℝ => edist x y ^ 2) μ (empiricalMeasure u)

/-- **`μ` is the column-ratio limit law of `ν`:** `μ = B(ν)` for the operator `B` of Talagrand
(7.10), characterized by its approximation property (7.87). In the sampling sense: for every
`N` with `β N ≥ 1` and every `w : Fin N → [0, ∞)`, the law of `(1 + ∑ₖ a(k) w(k))⁻¹` for i.i.d.
weights `a(k) = exp (-β N X_k)` is within
`(18 / (β² N) + 32 / (β⁴ N²)) N⁻¹ ∑ w² + (32 / β²) Δ(ν, ν_w)` of `μ` in `Δ`, where `ν_w` is the
empirical measure of `w`. -/
def IsColumnRatioLimitLaw (β : ℝ) (ν μ : Measure ℝ) : Prop :=
  ∀ {N : ℕ}, 1 ≤ β * N → ∀ {w : Fin N → ℝ}, 0 ≤ w →
    transportCost (fun x y : ℝ => edist x y ^ 2) μ
        ((Measure.pi fun _ : Fin N => weightLaw[β * N]).map
          fun a => (1 + ∑ k : Fin N, a k * w k)⁻¹) ≤
      ENNReal.ofReal ((18 / (β ^ 2 * N) + 32 / (β ^ 4 * N ^ 2)) *
        ((N : ℝ)⁻¹ * ∑ k : Fin N, w k ^ 2)) +
      ENNReal.ofReal (32 / β ^ 2) *
        transportCost (fun x y : ℝ => edist x y ^ 2) ν (empiricalMeasure w)

/-! ### Section 1: The row-ratio limit law, operator `A` (Talagrand, Proposition 7.6.2) -/

section RowRatioLimitLaw

/-- **Fourth-moment bound for the finite-`N` `A`-law.** For `α > 0`, `0 < β ≤ α / 160`,
`1 ≤ β * N`, `N ≤ M`, and `u : Fin M → [0, 1]` with `M⁻¹ ∑ u ≥ α / 4`, the law
`λ = (weightLaw[β * N]^M).map (fun a => (∑ l, a l * u l)⁻¹)` is a probability measure on `[0, ∞)`
with `∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂λ ≤ ENNReal.ofReal (2 * (16 * e / α * β) ^ 4)`. -/
theorem lintegral_enorm_pow_four_map_inv_sum_le
    {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ : β ≤ α / 160)
    {N M : ℕ} (hN : 1 ≤ β * N) (hNM : N ≤ M)
    {u : Fin M → ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hmean : α / 4 ≤ (M : ℝ)⁻¹ * ∑ l : Fin M, u l) :
    let Q := Measure.pi fun _ : Fin M => weightLaw[β * N]
    let law := Q.map fun a => (∑ l : Fin M, a l * u l)⁻¹
    IsProbabilityMeasure law ∧
      law (Ici (0 : ℝ)) = 1 ∧
      ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂law ≤ ENNReal.ofReal (2 * (16 * exp 1 / α * β) ^ 4) := by
  intro Q law
  have : IsProbabilityMeasure weightLaw[β * N] := isProbabilityMeasure_map_exp_neg_mul (β * N)
  have hN0 : 0 < (N : ℝ) := by
    by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hβ0.le h]
  have hMpos : 0 < M := (Nat.cast_pos.1 hN0).trans_le hNM
  have hM0 : 0 < (M : ℝ) := Nat.cast_pos.2 hMpos
  have hNM_r : (N : ℝ) ≤ M := Nat.cast_le.2 hNM
  have hfm : Measurable fun a : Fin M → ℝ => (∑ l : Fin M, a l * u l)⁻¹ := by fun_prop
  have hprob : IsProbabilityMeasure law := ⟨by
    rw [Measure.map_apply hfm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have h01 : ∀ᵐ t ∂weightLaw[β * N], t ∈ Icc (0 : ℝ) 1 :=
    (ae_map_exp_neg_mul_mem_Icc (by positivity)).mono fun _ ht =>
      ⟨(exp_pos _).le.trans ht.1, ht.2⟩
  have hbox_Q := ae_forall_mem_Icc_pi (ι := Fin M) h01
  have hsupp : law (Ici (0 : ℝ)) = 1 := by
    rw [Measure.map_apply hfm measurableSet_Ici, ← measure_univ (μ := Q)]
    refine measure_congr ?_
    filter_upwards [hbox_Q] with a ha
    simp only [eq_iff_iff, Set.mem_preimage, Set.mem_Ici, Set.mem_univ, iff_true]
    exact inv_nonneg.2 (sum_nonneg fun l _ => mul_nonneg (ha l).1 (hu0 l))
  -- Fourth-moment bound from `integral_rpow_neg_sum_mul_pi_le`
  have hsum_u : α * N / 8 ≤ ∑ l : Fin M, u l := by
    have h1 : (M : ℝ) * (α / 4) ≤ ∑ l : Fin M, u l := by
      have := mul_le_mul_of_nonneg_left hmean hM0.le
      rwa [mul_inv_cancel_left₀ hM0.ne'] at this
    nlinarith
  have hθs : 8 ≤ (2 * (β * N))⁻¹ * (α * N / 8) := by
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨hpos, hint, hle⟩ := integral_rpow_neg_sum_mul_pi_le (ι := Fin M) h01
    (by positivity : (0 : ℝ) ≤ (2 * (β * N))⁻¹)
    (fun t ht => integral_exp_neg_mul_map_exp_neg_mul_le hN ht) hu0 hu1 hsum_u (q := 4)
    (by norm_num) (by linarith)
  have hmom : ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂law ≤ ENNReal.ofReal (2 * (16 * exp 1 / α * β) ^ 4) := by
    rw [lintegral_map (continuous_enorm.measurable.pow_const 4) hfm]
    have hrew : ∀ᵐ a ∂Q,
        ‖(∑ l : Fin M, a l * u l)⁻¹‖ₑ ^ (4 : ℝ) =
          ENNReal.ofReal ((∑ l : Fin M, u l * a l) ^ (-4 : ℝ)) := by
      filter_upwards [hpos] with a ha
      have hcomm : ∑ l : Fin M, a l * u l = ∑ l : Fin M, u l * a l :=
        sum_congr rfl fun l _ => mul_comm _ _
      rw [hcomm, Real.enorm_eq_ofReal (inv_nonneg.2 ha.le),
        ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 ha.le) (by norm_num),
        inv_rpow ha.le, rpow_neg ha.le]
    rw [lintegral_congr_ae hrew,
      ← ofReal_integral_eq_lintegral_ofReal hint (hpos.mono fun a ha => rpow_nonneg ha.le _)]
    refine ENNReal.ofReal_le_ofReal (hle.trans_eq ?_)
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]
    congr 2
    field_simp; ring
  exact ⟨hprob, hsupp, hmom⟩

/-- **Talagrand, Proposition 7.6.2 (existence, uniqueness, approximation (7.82), and Lipschitz
bound (7.83) for the operator `A`, the row-ratio limit law).**
Given `α > 0` and `κ ≥ 1 + α`, there exist explicit constants `K₁, L₁, L₂, C₄ ≥ 0` depending only
on `α` and `κ` such that for every `0 < β ≤ α / 160` and every probability measure `μ` on `[0, 1]`
with `∫ x dμ ≥ α / 4`, there exists a unique probability measure `Aμ` on `[0, ∞)` (with 4th moment
at most `C₄`) such that for every `N, M` with `N ≤ M ≤ κ N`, `β N ≥ 1`, and `u : Fin M → [0, 1]`
with `M⁻¹ ∑ u ≥ α / 4`,
```
Δ(Aμ, L((∑ a_N u)⁻¹)) ≤ ENNReal.ofReal (K₁ * (1 / N + |M / N - (1 + α)|)
    + L₁ * β^2 * (∫ x dμ - M⁻¹ ∑ u)^2)
  + ENNReal.ofReal (L₂ * β^3) * Δ(μ, empiricalMeasure u).
```
Moreover, if `μ'` is another probability measure on `[0, 1]` with `∫ x dμ' ≥ α / 4` and `Aμ'`
satisfies the same property for `μ'`, then (7.83) holds:
```
Δ(Aμ, Aμ') ≤ ENNReal.ofReal (L₁ * β^2 * (∫ x dμ - ∫ x dμ')^2)
  + ENNReal.ofReal (L₂ * β^3) * Δ(μ, μ').
```
Here we include the missing hypotheses `β N ≥ 1`, `N ≤ M ≤ κ N`, and `∫ x dμ ≥ α / 4`
(finding F7), and `β ≤ α / 160` (finding F9). -/
theorem exists_isRowRatioLimitLaw (α α₀ κ : ℝ) (hα : 0 < α) (hα₀ : 0 < α₀) (hκ : 1 + α ≤ κ) :
    ∃ K₁ L₁ L₂ C₄ : ℝ, 0 ≤ K₁ ∧ 0 ≤ L₁ ∧ 0 ≤ L₂ ∧ 0 ≤ C₄ ∧
      ∀ {β : ℝ}, 0 < β → β ≤ α₀ / 160 →
        (∀ {μ : Measure ℝ} [IsProbabilityMeasure μ],
          μ (Icc (0 : ℝ) 1) = 1 → α₀ / 4 ≤ ∫ x, x ∂μ →
          ∃ (Aμ : Measure ℝ), IsProbabilityMeasure Aμ ∧ Aμ (Ici (0 : ℝ)) = 1 ∧
            ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂Aμ ≤ ENNReal.ofReal C₄ ∧
            IsRowRatioLimitLaw α α₀ κ β K₁ L₁ L₂ μ Aμ) ∧
        (∀ {μ μ' Aμ Aμ' : Measure ℝ}
          [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
          [IsProbabilityMeasure Aμ] [IsProbabilityMeasure Aμ'],
          μ (Icc (0 : ℝ) 1) = 1 → α₀ / 4 ≤ ∫ x, x ∂μ →
          μ' (Icc (0 : ℝ) 1) = 1 → α₀ / 4 ≤ ∫ x, x ∂μ' →
          IsRowRatioLimitLaw α α₀ κ β K₁ L₁ L₂ μ Aμ →
          IsRowRatioLimitLaw α α₀ κ β K₁ L₁ L₂ μ' Aμ' →
          transportCost (fun x y : ℝ => edist x y ^ 2) Aμ Aμ' ≤
            ENNReal.ofReal (2 * L₁ * β ^ 2 * (∫ x, x ∂μ - ∫ x, x ∂μ') ^ 2) +
            ENNReal.ofReal (4 * L₂ * β ^ 3) *
              transportCost (fun x y : ℝ => edist x y ^ 2) μ μ') := by
  have hκ1 : 1 ≤ κ := by linarith
  obtain ⟨K₀, L₀₁, L₀₂, hK₀, hL₀₁, hL₀₂, h761⟩ :=
    exists_transportCost_edist_sq_inv_sum_le α₀ κ hα₀ hκ1
  let K₁ : ℝ := 2 * K₀
  let L₁ : ℝ := 2 * L₀₁
  let L₂ : ℝ := 4 * L₀₂
  let C₄ : ℝ := 2 * (exp 1 / 10) ^ 4
  refine ⟨K₁, L₁, L₂, C₄, by positivity, by positivity, by positivity, by positivity, ?_⟩
  intro β hβ0 hβ
  have hβ_bound : 2 * (16 * exp 1 / α₀ * β) ^ 4 ≤ C₄ := by
    have h1 : 16 * exp 1 / α₀ * β ≤ exp 1 / 10 := by
      have : 16 * exp 1 / α₀ * β ≤ 16 * exp 1 / α₀ * (α₀ / 160) :=
        mul_le_mul_of_nonneg_left hβ (by positivity)
      refine this.trans_eq ?_; field_simp; ring
    have h2 : (16 * exp 1 / α₀ * β) ^ 4 ≤ (exp 1 / 10) ^ 4 :=
      pow_le_pow_left₀ (by positivity) h1 4
    simp only [C₄]; linarith
  -- Helper: given `μ` on `[0, 1]` with `∫ x dμ ≥ α₀ / 4`, build a sequence `(N k, M k, u k)` with
  -- `N k → ∞`, `β * N k ≥ 1`, `N k ≤ M k = ⌊N k (1 + α)⌋ ≤ κ N k`, `u k ∈ [0, 1]`,
  -- `M k⁻¹ ∑ u k ≥ α₀ / 4`, `Δ(empiricalMeasure (u k), μ) → 0`, `M k⁻¹ ∑ u k → ∫ x dμ`.
  have hseq_approx : ∀ {μ : Measure ℝ} [IsProbabilityMeasure μ],
      μ (Icc (0 : ℝ) 1) = 1 → α₀ / 4 ≤ ∫ x, x ∂μ →
      ∃ (N_s M_s : ℕ → ℕ) (u_s : ∀ k, Fin (M_s k) → ℝ),
        (∀ k, 1 ≤ β * N_s k) ∧
        (∀ k, N_s k ≤ M_s k) ∧
        (∀ k, (M_s k : ℝ) ≤ κ * N_s k) ∧
        Tendsto (fun k => (1 : ℝ) / (N_s k : ℝ)) atTop (𝓝 0) ∧
        Tendsto (fun k => |(M_s k : ℝ) / N_s k - (1 + α)|) atTop (𝓝 0) ∧
        (∀ k l, u_s k l ∈ Icc (0 : ℝ) 1) ∧
        (∀ k, α₀ / 4 ≤ (M_s k : ℝ)⁻¹ * ∑ l : Fin (M_s k), u_s k l) ∧
        Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2)
          (empiricalMeasure (u_s k)) μ) atTop (𝓝 0) ∧
        Tendsto (fun k => (M_s k : ℝ)⁻¹ * ∑ l : Fin (M_s k), u_s k l)
          atTop (𝓝 (∫ x, x ∂μ)) := by
    intro μ hμ_prob hμ_supp hμ_mean
    obtain ⟨w, hw_box, hw_Δ, hw_mean⟩ := exists_empirical_approx_Icc hμ_supp
    -- Choose `N_s k = k + ⌈1 / β⌉₊ + 1` and `M_s k = ⌊(N_s k : ℝ) * (1 + α)⌋₊`
    let N₀ : ℕ := Nat.ceil (1 / β) + 1
    let N_s : ℕ → ℕ := fun k => k + N₀
    let M_s : ℕ → ℕ := fun k => Nat.floor ((N_s k : ℝ) * (1 + α))
    have hNs_pos : ∀ k, 0 < N_s k := fun k => by dsimp only [N_s, N₀]; omega
    have hNs_β : ∀ k, 1 ≤ β * N_s k := fun k => by
      have h1 : (1 / β : ℝ) ≤ N_s k :=
        (Nat.le_ceil _).trans (Nat.cast_le.2 (by dsimp only [N_s, N₀]; omega))
      have := mul_le_mul_of_nonneg_left h1 hβ0.le
      rwa [mul_one_div_cancel hβ0.ne'] at this
    have hNsM : ∀ k, N_s k ≤ M_s k := fun k => by
      refine Nat.le_floor ?_
      have : (N_s k : ℝ) ≤ (N_s k : ℝ) * (1 + α) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
      exact this
    have hMs_pos : ∀ k, 0 < M_s k := fun k => (hNs_pos k).trans_le (hNsM k)
    have hMsκ : ∀ k, (M_s k : ℝ) ≤ κ * N_s k := fun k => by
      calc (M_s k : ℝ) ≤ (N_s k : ℝ) * (1 + α) := Nat.floor_le (by positivity)
        _ ≤ (N_s k : ℝ) * κ := mul_le_mul_of_nonneg_left hκ (Nat.cast_nonneg _)
        _ = κ * N_s k := mul_comm _ _
    have hNs_atTop : Tendsto (fun k => (N_s k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N₀)
    have hMs_atTop : Tendsto (fun k => M_s k - 1) atTop atTop := by
      refine tendsto_atTop_mono (fun k => Nat.sub_le_sub_right (hNsM k) 1) ?_
      exact (tendsto_sub_atTop_nat 1).comp (tendsto_add_atTop_nat N₀)
    have hNs_inv : Tendsto (fun k => (1 : ℝ) / (N_s k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hNs_atTop
    have hMs_ratio : Tendsto (fun k => |(M_s k : ℝ) / N_s k - (1 + α)|) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => abs_nonneg _) (fun k => ?_) hNs_inv
      have hN0 : (0 : ℝ) < N_s k := Nat.cast_pos.2 (hNs_pos k)
      have hfl1 : (M_s k : ℝ) ≤ (N_s k : ℝ) * (1 + α) := Nat.floor_le (by positivity)
      have hfl2 : (N_s k : ℝ) * (1 + α) - 1 < (M_s k : ℝ) := by
        linarith [Nat.lt_floor_add_one ((N_s k : ℝ) * (1 + α))]
      rw [abs_le]
      constructor
      · rw [le_sub_iff_add_le, le_div_iff₀ hN0]
        have : (-(1 / (N_s k : ℝ)) + (1 + α)) * (N_s k : ℝ) = (N_s k : ℝ) * (1 + α) - 1 := by
          field_simp; ring
        linarith
      · rw [sub_le_iff_le_add, div_le_iff₀ hN0]
        have : (1 / (N_s k : ℝ) + (1 + α)) * (N_s k : ℝ) = (N_s k : ℝ) * (1 + α) + 1 := by
          field_simp; ring
        linarith
    -- Check `∫ x dμ ≤ 1`
    have hμ_ae : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 :=
      ae_iff.2 ((prob_compl_eq_zero_iff measurableSet_Icc).2 hμ_supp)
    have hμ_int : Integrable (fun x : ℝ => x) μ :=
      Integrable.of_bound aestronglyMeasurable_id 1 (hμ_ae.mono fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
    have hmean_le1 : ∫ x, x ∂μ ≤ 1 := by
      calc ∫ x, x ∂μ ≤ ∫ _ : ℝ, (1 : ℝ) ∂μ :=
            integral_mono_ae hμ_int (integrable_const _) (hμ_ae.mono fun _ h => h.2)
        _ = 1 := by simp
    -- Split on `∫ x dμ = 1` (then `μ = δ_1`, take `u_s k ≡ 1`) vs `∫ x dμ < 1`
    rcases eq_or_lt_of_le hmean_le1 with hmean1 | hmean_lt1
    · -- `∫ x dμ = 1`: since `x ≤ 1` a.e., `x = 1` a.e., so `μ = Measure.dirac 1`
      have hμ_eq1 : ∀ᵐ x ∂μ, x = 1 := by
        have h0 : ∫ x, (1 - x) ∂μ = 0 := by
          rw [integral_sub (integrable_const _) hμ_int, integral_const, hmean1]; simp
        have hnn : 0 ≤ᵐ[μ] fun x => 1 - x := hμ_ae.mono fun x hx => sub_nonneg.2 hx.2
        have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn
          ((integrable_const _).sub hμ_int)).1 h0
        exact hae0.mono fun x hx => by dsimp at hx; linarith
      have hμ_dirac : μ = Measure.dirac 1 := by
        ext s hs
        rw [Measure.dirac_apply' _ hs]
        by_cases h1 : (1 : ℝ) ∈ s
        · simp only [Set.indicator_of_mem h1, Pi.one_apply]
          rw [← measure_univ (μ := μ)]
          exact measure_congr (hμ_eq1.mono fun x hx => by
            simp only [eq_iff_iff, Set.mem_univ, iff_true]; rwa [hx])
        · simp only [Set.indicator_of_notMem h1]
          exact measure_mono_null (fun x hx => by
            simp only [Set.mem_ofPred_eq]; intro h; exact h1 (h ▸ hx)) (ae_iff.1 hμ_eq1)
      refine ⟨N_s, M_s, fun k _ => 1, hNs_β, hNsM, hMsκ, hNs_inv, hMs_ratio,
        fun _ _ => right_mem_Icc.2 zero_le_one, fun k => ?_, ?_, ?_⟩
      · have hM0 : (0 : ℝ) < M_s k := Nat.cast_pos.2 (hMs_pos k)
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          inv_mul_cancel₀ hM0.ne']
        linarith
      · have hemp : ∀ k, empiricalMeasure (fun _ : Fin (M_s k) => (1 : ℝ)) = μ := fun k => by
          rw [hμ_dirac]
          ext s hs
          rw [empiricalMeasure_apply _ hs, Measure.dirac_apply' _ hs, sum_const, card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (hMs_pos k).ne') (ENNReal.natCast_ne_top _),
            one_mul]
        simp_rw [hemp]
        have hself : transportCost (fun x y : ℝ => edist x y ^ 2) μ μ = 0 := by
          refine le_antisymm ?_ zero_le
          refine (transportCost_le_lintegral (P := μ) (X := id) (Y := id)
            ⟨measurable_id.aemeasurable, Measure.map_id⟩
            ⟨measurable_id.aemeasurable, Measure.map_id⟩
            (measurable_edist.pow_const 2)).trans (le_of_eq ?_)
          simp
        simp_rw [hself]
        exact tendsto_const_nhds
      · have hconst : ∀ k, (M_s k : ℝ)⁻¹ * ∑ _l : Fin (M_s k), (1 : ℝ) = ∫ x, x ∂μ := fun k => by
          have hM0 : (0 : ℝ) < M_s k := Nat.cast_pos.2 (hMs_pos k)
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
            inv_mul_cancel₀ hM0.ne', hmean1]
        simp_rw [hconst]
        exact tendsto_const_nhds
    · -- `∫ x dμ < 1`: reindex `w (M_s k - 1)` to `Fin (M_s k)` and lift to ensure mean `≥ α/4`
      let w' : ∀ k, Fin (M_s k) → ℝ := fun k i =>
        w (M_s k - 1) (Fin.cast (Nat.sub_add_cancel (hMs_pos k)).symm i)
      let m_k : ℕ → ℝ := fun k => (M_s k : ℝ)⁻¹ * ∑ l : Fin (M_s k), w' k l
      have hw'_box : ∀ k l, w' k l ∈ Icc (0 : ℝ) 1 := fun k l => hw_box _ _
      have hw'_emp : ∀ k, empiricalMeasure (w' k) = empiricalMeasure (w (M_s k - 1)) := fun k => by
        have hcomp : w' k = w (M_s k - 1) ∘ finCongr (Nat.sub_add_cancel (hMs_pos k)).symm := rfl
        rw [hcomp, empiricalMeasure_comp_equiv]
      have hw'_mean_eq : ∀ k, m_k k =
          (((M_s k - 1) + 1 : ℕ) : ℝ)⁻¹ * ∑ l : Fin ((M_s k - 1) + 1), w (M_s k - 1) l :=
        fun k => by
        dsimp only [m_k]
        congr 1
        · congr 1; exact_mod_cast (Nat.sub_add_cancel (hMs_pos k)).symm
        · exact Fintype.sum_equiv (finCongr (Nat.sub_add_cancel (hMs_pos k)).symm) _ _ fun _ => rfl
      have hm_tendsto : Tendsto m_k atTop (𝓝 (∫ x, x ∂μ)) := by
        exact (hw_mean.comp hMs_atTop).congr fun k => (hw'_mean_eq k).symm
      have hw'_Δ : Tendsto (fun k => transportCost (fun a b : ℝ => edist a b ^ 2)
          (empiricalMeasure (w' k)) μ) atTop (𝓝 0) := by
        simp_rw [hw'_emp]; exact hw_Δ.comp hMs_atTop
      -- Lifting weight `t k = min 1 (max 0 ((α₀ / 4 - m_k k) / (1 - m_k k)))`
      let t : ℕ → ℝ := fun k => if m_k k < 1 then max 0 ((α₀ / 4 - m_k k) / (1 - m_k k)) else 0
      have ht_box : ∀ k, t k ∈ Icc (0 : ℝ) 1 := fun k => by
        simp only [t]
        split_ifs with hlt
        · refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
          rw [div_le_one (sub_pos.2 hlt)]
          linarith
        · exact left_mem_Icc.2 zero_le_one
      have ht_tendsto : Tendsto t atTop (𝓝 0) := by
        have h1m_pos : 0 < 1 - ∫ x, x ∂μ := sub_pos.2 hmean_lt1
        have hdiv : Tendsto (fun k => max 0 ((α₀ / 4 - m_k k) / (1 - m_k k))) atTop
            (𝓝 (max 0 ((α₀ / 4 - ∫ x, x ∂μ) / (1 - ∫ x, x ∂μ)))) :=
          tendsto_const_nhds.max ((tendsto_const_nhds.sub hm_tendsto).div
            (tendsto_const_nhds.sub hm_tendsto) h1m_pos.ne')
        have hmax0 : max 0 ((α₀ / 4 - ∫ x, x ∂μ) / (1 - ∫ x, x ∂μ)) = 0 :=
          max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) h1m_pos.le)
        rw [hmax0] at hdiv
        refine hdiv.congr' ?_
        filter_upwards [hm_tendsto.eventually (Iio_mem_nhds hmean_lt1)] with k hk
        simp only [t, ite_eq_left hk]
      let u_s : ∀ k, Fin (M_s k) → ℝ := fun k l => (1 - t k) * w' k l + t k
      have hu_box : ∀ k l, u_s k l ∈ Icc (0 : ℝ) 1 := fun k l => by
        have ht0 := (ht_box k).1; have ht1 := (ht_box k).2
        have hw0 := (hw'_box k l).1; have hw1 := (hw'_box k l).2
        exact ⟨by nlinarith, by nlinarith⟩
      have hu_mean_eq : ∀ k, (M_s k : ℝ)⁻¹ * ∑ l : Fin (M_s k), u_s k l =
          (1 - t k) * m_k k + t k := fun k => by
        have hM0 : (0 : ℝ) < M_s k := Nat.cast_pos.2 (hMs_pos k)
        simp only [u_s, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_add, m_k]
        rw [← mul_assoc ((M_s k : ℝ)⁻¹), mul_comm ((M_s k : ℝ)⁻¹) (1 - t k), mul_assoc,
          ← mul_assoc ((M_s k : ℝ)⁻¹), inv_mul_cancel₀ hM0.ne', one_mul]
      have hu_mean : ∀ k, α₀ / 4 ≤ (M_s k : ℝ)⁻¹ * ∑ l : Fin (M_s k), u_s k l := fun k => by
        rw [hu_mean_eq]
        simp only [t]
        split_ifs with hlt
        · have h1m : 0 < 1 - m_k k := sub_pos.2 hlt
          have hge : (α₀ / 4 - m_k k) / (1 - m_k k) ≤ max 0 ((α₀ / 4 - m_k k) / (1 - m_k k)) :=
            le_max_right _ _
          have hmul := mul_le_mul_of_nonneg_right hge h1m.le
          rw [div_mul_cancel₀ _ h1m.ne'] at hmul
          linarith
        · linarith
      have hu_mean_tendsto : Tendsto (fun k => (M_s k : ℝ)⁻¹ * ∑ l : Fin (M_s k), u_s k l)
          atTop (𝓝 (∫ x, x ∂μ)) := by
        simp_rw [hu_mean_eq]
        simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub ht_tendsto).mul hm_tendsto).add
          ht_tendsto
      have hu_Δ : Tendsto (fun k => transportCost (fun a b : ℝ => edist a b ^ 2)
          (empiricalMeasure (u_s k)) μ) atTop (𝓝 0) := by
        have hstep : ∀ k, transportCost (fun a b : ℝ => edist a b ^ 2)
            (empiricalMeasure (u_s k)) (empiricalMeasure (w' k)) ≤ ENNReal.ofReal (t k ^ 2) := by
          intro k
          rw [transportCost_empiricalMeasure_eq_iInf_perm (measurable_edist.pow_const 2)]
          refine (iInf_le _ (Equiv.refl _)).trans ?_
          have hpt : ∀ l : Fin (M_s k),
              edist (u_s k l) (w' k l) ^ 2 ≤ ENNReal.ofReal (t k ^ 2) := by
            intro l
            rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
            refine ENNReal.ofReal_le_ofReal ?_
            have hdiff : u_s k l - w' k l = t k * (1 - w' k l) := by simp only [u_s]; ring
            rw [hdiff, mul_pow]
            have h1 : (1 - w' k l) ^ 2 ≤ 1 := by nlinarith [(hw'_box k l).1, (hw'_box k l).2]
            nlinarith [sq_nonneg (t k)]
          calc ((Fintype.card (Fin (M_s k)) : ℝ≥0∞))⁻¹ *
                ∑ l : Fin (M_s k), edist (u_s k l) (w' k l) ^ 2
              ≤ ((M_s k : ℝ≥0∞))⁻¹ * ∑ _l : Fin (M_s k), ENNReal.ofReal (t k ^ 2) := by
                rw [Fintype.card_fin]; gcongr; exact hpt _
            _ = ENNReal.ofReal (t k ^ 2) := by
                rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
                  ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (hMs_pos k).ne')
                    (ENNReal.natCast_ne_top _), one_mul]
        have ht2_lim : Tendsto (fun k => ENNReal.ofReal (t k ^ 2)) atTop (𝓝 0) := by
          simpa using ENNReal.tendsto_ofReal (ht_tendsto.pow 2)
        have hlim : Tendsto (fun k => 2 * (ENNReal.ofReal (t k ^ 2) +
            transportCost (fun a b : ℝ => edist a b ^ 2) (empiricalMeasure (w' k)) μ))
            atTop (𝓝 0) := by
          have := ENNReal.Tendsto.const_mul (ht2_lim.add hw'_Δ)
            (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
          simpa using this
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
          fun k => by
            have : Nonempty (Fin (M_s k)) := ⟨⟨0, hMs_pos k⟩⟩
            exact (transportCost_edist_sq_le_two_mul_add _ (empiricalMeasure (w' k)) _).trans
              (by gcongr; exact hstep k)
      exact ⟨N_s, M_s, u_s, hNs_β, hNsM, hMsκ, hNs_inv, hMs_ratio, hu_box, hu_mean, hu_Δ,
        hu_mean_tendsto⟩
  constructor
  · -- Existence + (7.82)
    intro μ hμ_prob hμ_supp hμ_mean
    obtain ⟨N_s, M_s, u_s, hNs_β, hNsM, hMsκ, hNs_inv, hMs_ratio, hu_box, hu_mean, hu_Δ, hu_m⟩ :=
      hseq_approx hμ_supp hμ_mean
    let θ : ℕ → Measure ℝ := fun k =>
      (Measure.pi fun _ : Fin (M_s k) => weightLaw[β * N_s k]).map
        fun a => (∑ l : Fin (M_s k), a l * u_s k l)⁻¹
    have hθ_props : ∀ k, IsProbabilityMeasure (θ k) ∧ (θ k) (Ici (0 : ℝ)) = 1 ∧
        ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂(θ k) ≤ ENNReal.ofReal C₄ := fun k => by
      obtain ⟨h1, h2, h3⟩ := lintegral_enorm_pow_four_map_inv_sum_le hα₀ hβ0 hβ
        (hNs_β k) (hNsM k) (fun l => (hu_box k l).1) (fun l => (hu_box k l).2) (hu_mean k)
      exact ⟨h1, h2, h3.trans (ENNReal.ofReal_le_ofReal hβ_bound)⟩
    have : ∀ k, IsProbabilityMeasure (θ k) := fun k => (hθ_props k).1
    obtain ⟨φ, Aμ, hφ, hAμ_prob, hAμ_mom, hAμ_closed, hAμ_lim⟩ :=
      exists_tendsto_transportCost_edist_sq_subseq (p := 4) (by norm_num) ENNReal.ofReal_ne_top
        θ (fun k => (hθ_props k).2.2)
    refine ⟨Aμ, hAμ_prob, hAμ_closed (Ici 0) isClosed_Ici fun k => (hθ_props k).2.1, hAμ_mom, ?_⟩
    intro N M hN hNM hMκ u hu0 hu1 hmean
    let Q := Measure.pi fun _ : Fin M => weightLaw[β * N]
    let target := Q.map fun a => (∑ l : Fin M, a l * u l)⁻¹
    -- Upper bound sequence `c k` coming from Proposition 7.6.1 applied to `θ (φ k)` and `target`
    let c : ℕ → ℝ≥0∞ := fun k =>
      ENNReal.ofReal (K₀ * (1 / (N_s (φ k) : ℝ) + 1 / (N : ℝ) +
          |(M_s (φ k) : ℝ) / N_s (φ k) - (M : ℝ) / N|) +
        L₀₁ * β ^ 2 * ((M_s (φ k) : ℝ)⁻¹ * ∑ l, u_s (φ k) l - (M : ℝ)⁻¹ * ∑ l, u l) ^ 2) +
      ENNReal.ofReal (L₀₂ * β ^ 3) *
        (2 * (transportCost (fun x y : ℝ => edist x y ^ 2) (empiricalMeasure (u_s (φ k))) μ +
          transportCost (fun x y : ℝ => edist x y ^ 2) μ (empiricalMeasure u)))
    let C : ℝ≥0∞ :=
      ENNReal.ofReal (K₀ * (1 / (N : ℝ) + |(M : ℝ) / N - (1 + α)|) +
        L₀₁ * β ^ 2 * (∫ x, x ∂μ - (M : ℝ)⁻¹ * ∑ l, u l) ^ 2) +
      ENNReal.ofReal (L₀₂ * β ^ 3) *
        (2 * transportCost (fun x y : ℝ => edist x y ^ 2) μ (empiricalMeasure u))
    have hc_lim : Tendsto c atTop (𝓝 C) := by
      have hratio_lim : Tendsto (fun k => |(M_s (φ k) : ℝ) / N_s (φ k) - (M : ℝ) / N|)
          atTop (𝓝 |(1 + α) - (M : ℝ) / N|) := by
        have h1 : Tendsto (fun k => (M_s (φ k) : ℝ) / N_s (φ k)) atTop (𝓝 (1 + α)) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          exact (hMs_ratio.comp hφ.tendsto_atTop).congr fun k => by
            simp only [Function.comp_apply, Real.norm_eq_abs]
        exact (h1.sub tendsto_const_nhds).abs
      have hreal : Tendsto (fun k =>
          K₀ * (1 / (N_s (φ k) : ℝ) + 1 / (N : ℝ) +
            |(M_s (φ k) : ℝ) / N_s (φ k) - (M : ℝ) / N|) +
          L₀₁ * β ^ 2 * ((M_s (φ k) : ℝ)⁻¹ * ∑ l, u_s (φ k) l - (M : ℝ)⁻¹ * ∑ l, u l) ^ 2)
          atTop (𝓝 (K₀ * (1 / (N : ℝ) + |(M : ℝ) / N - (1 + α)|) +
            L₀₁ * β ^ 2 * (∫ x, x ∂μ - (M : ℝ)⁻¹ * ∑ l, u l) ^ 2)) := by
        have h1 := ((hNs_inv.comp hφ.tendsto_atTop).add
          (tendsto_const_nhds (x := (1 : ℝ) / (N : ℝ)))).add hratio_lim
        have h2 := ((hu_m.comp hφ.tendsto_atTop).sub
          (tendsto_const_nhds (x := (M : ℝ)⁻¹ * ∑ l, u l))).pow 2
        simpa only [Function.comp_apply, zero_add, abs_sub_comm (1 + α)] using
          (h1.const_mul K₀).add (h2.const_mul (L₀₁ * β ^ 2))
      have hΔ : Tendsto (fun k =>
          ENNReal.ofReal (L₀₂ * β ^ 3) *
            (2 * (transportCost (fun x y : ℝ => edist x y ^ 2) (empiricalMeasure (u_s (φ k))) μ +
              transportCost (fun x y : ℝ => edist x y ^ 2) μ (empiricalMeasure u))))
          atTop (𝓝 (ENNReal.ofReal (L₀₂ * β ^ 3) *
            (2 * transportCost (fun x y : ℝ => edist x y ^ 2) μ (empiricalMeasure u)))) := by
        have h1 := ENNReal.Tendsto.const_mul
          ((hu_Δ.comp hφ.tendsto_atTop).add
            (tendsto_const_nhds (x := transportCost (fun x y : ℝ => edist x y ^ 2) μ
              (empiricalMeasure u))))
          (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
        have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (L₀₂ * β ^ 3)) h1
          (Or.inr ENNReal.ofReal_ne_top)
        simpa only [Function.comp_apply, zero_add] using h2
      exact (ENNReal.tendsto_ofReal hreal).add hΔ
    have hle_c : ∀ k, transportCost (fun x y : ℝ => edist x y ^ 2) (θ (φ k)) target ≤ c k := by
      intro k
      have h1 := h761 hβ0 hβ (hNs_β (φ k)) hN (hNsM (φ k)) (hMsκ (φ k)) hNM hMκ
        (fun l => (hu_box (φ k) l).1) (fun l => (hu_box (φ k) l).2) hu0 hu1 (hu_mean (φ k)) hmean
      refine h1.trans ?_
      dsimp only [c]
      gcongr
      exact transportCost_edist_sq_le_two_mul_add (empiricalMeasure (u_s (φ k))) μ
        (empiricalMeasure u)
    have hlim := transportCost_edist_sq_le_two_mul_of_tendsto hAμ_lim hc_lim
      (Eventually.of_forall hle_c)
    refine hlim.trans (le_of_eq ?_)
    dsimp only [C]
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
    rw [mul_add, h2, ← ENNReal.ofReal_mul zero_le_two]
    congr 1
    · congr 1; simp only [K₁, L₁]; ring
    · rw [← mul_assoc, ← mul_assoc,
        mul_comm (ENNReal.ofReal 2) (ENNReal.ofReal (L₀₂ * β ^ 3)),
        mul_assoc (ENNReal.ofReal (L₀₂ * β ^ 3)), ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ L₀₂ * β ^ 3)]
      congr 2; simp only [L₂]; ring
  · -- Lipschitz bound (7.83): apply the approximating property of `Aμ` and `Aμ'` to a sequence
    -- `(N_s k, M_s k, u_s k)` approximating `μ`!
    intro μ μ' Aμ Aμ' hμp hμ'p hAμp hAμ'p hμs hμm hμ's hμ'm hAμ hAμ'
    obtain ⟨N_s, M_s, u_s, hNs_β, hNsM, hMsκ, hNs_inv, hMs_ratio, hu_box, hu_mean, hu_Δ, hu_m⟩ :=
      hseq_approx hμs hμm
    let θ : ℕ → Measure ℝ := fun k =>
      (Measure.pi fun _ : Fin (M_s k) => weightLaw[β * N_s k]).map
        fun a => (∑ l : Fin (M_s k), a l * u_s k l)⁻¹
    have : ∀ k, IsProbabilityMeasure (θ k) := fun k =>
      (lintegral_enorm_pow_four_map_inv_sum_le hα₀ hβ0 hβ (hNs_β k) (hNsM k)
        (fun l => (hu_box k l).1) (fun l => (hu_box k l).2) (hu_mean k)).1
    have hθ_Aμ : Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2) (θ k) Aμ)
        atTop (𝓝 0) := by
      have hsymm : ∀ k, transportCost (fun x y : ℝ => edist x y ^ 2) (θ k) Aμ =
          transportCost (fun x y : ℝ => edist x y ^ 2) Aμ (θ k) := fun k => by
        rw [transportCost_swap]; simp_rw [edist_comm]
      simp_rw [hsymm]
      have hrhs : Tendsto (fun k =>
          ENNReal.ofReal (K₁ * (1 / (N_s k : ℝ) + |(M_s k : ℝ) / N_s k - (1 + α)|) +
            L₁ * β ^ 2 * (∫ x, x ∂μ - (M_s k : ℝ)⁻¹ * ∑ l, u_s k l) ^ 2) +
          ENNReal.ofReal (L₂ * β ^ 3) *
            transportCost (fun x y : ℝ => edist x y ^ 2) μ (empiricalMeasure (u_s k)))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun k =>
            K₁ * (1 / (N_s k : ℝ) + |(M_s k : ℝ) / N_s k - (1 + α)|) +
            L₁ * β ^ 2 * (∫ x, x ∂μ - (M_s k : ℝ)⁻¹ * ∑ l, u_s k l) ^ 2) atTop (𝓝 0) := by
          have ha := (hNs_inv.add hMs_ratio).const_mul K₁
          have hb := (((tendsto_const_nhds (x := ∫ x, x ∂μ)).sub hu_m).pow 2).const_mul (L₁ * β ^ 2)
          simpa using ha.add hb
        have h2 : Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2) μ
            (empiricalMeasure (u_s k))) atTop (𝓝 0) := by
          refine hu_Δ.congr fun k => by rw [transportCost_swap]; simp_rw [edist_comm]
        have h3 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (L₂ * β ^ 3)) h2
          (Or.inr ENNReal.ofReal_ne_top)
        simpa using (ENNReal.tendsto_ofReal h1).add h3
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs (fun _ => zero_le)
        fun k => hAμ (hNs_β k) (hNsM k) (hMsκ k) (fun l => (hu_box k l).1)
          (fun l => (hu_box k l).2) (hu_mean k)
    let c : ℕ → ℝ≥0∞ := fun k =>
      ENNReal.ofReal (K₁ * (1 / (N_s k : ℝ) + |(M_s k : ℝ) / N_s k - (1 + α)|) +
        L₁ * β ^ 2 * (∫ x, x ∂μ' - (M_s k : ℝ)⁻¹ * ∑ l, u_s k l) ^ 2) +
      ENNReal.ofReal (L₂ * β ^ 3) *
        (2 * (transportCost (fun x y : ℝ => edist x y ^ 2) μ' μ +
          transportCost (fun x y : ℝ => edist x y ^ 2) μ (empiricalMeasure (u_s k))))
    let C : ℝ≥0∞ :=
      ENNReal.ofReal (L₁ * β ^ 2 * (∫ x, x ∂μ - ∫ x, x ∂μ') ^ 2) +
      ENNReal.ofReal (L₂ * β ^ 3) * (2 * transportCost (fun x y : ℝ => edist x y ^ 2) μ μ')
    have hc_lim : Tendsto c atTop (𝓝 C) := by
      have hreal : Tendsto (fun k =>
          K₁ * (1 / (N_s k : ℝ) + |(M_s k : ℝ) / N_s k - (1 + α)|) +
          L₁ * β ^ 2 * (∫ x, x ∂μ' - (M_s k : ℝ)⁻¹ * ∑ l, u_s k l) ^ 2)
          atTop (𝓝 (L₁ * β ^ 2 * (∫ x, x ∂μ - ∫ x, x ∂μ') ^ 2)) := by
        have ha := (hNs_inv.add hMs_ratio).const_mul K₁
        have hb := (((tendsto_const_nhds (x := ∫ x, x ∂μ')).sub hu_m).pow 2).const_mul (L₁ * β ^ 2)
        simpa [sub_sq_comm (∫ x, x ∂μ')] using ha.add hb
      have h2 : Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2) μ
          (empiricalMeasure (u_s k))) atTop (𝓝 0) := by
        refine hu_Δ.congr fun k => by rw [transportCost_swap]; simp_rw [edist_comm]
      have hsymm : transportCost (fun x y : ℝ => edist x y ^ 2) μ' μ =
          transportCost (fun x y : ℝ => edist x y ^ 2) μ μ' := by
        rw [transportCost_swap]; simp_rw [edist_comm]
      have hΔ := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (L₂ * β ^ 3))
        (ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞))
          ((tendsto_const_nhds (x := transportCost (fun x y : ℝ => edist x y ^ 2) μ' μ)).add h2)
          (Or.inr (ENNReal.ofNat_ne_top (n := 2))))
        (Or.inr ENNReal.ofReal_ne_top)
      simpa only [c, C, hsymm, add_zero] using (ENNReal.tendsto_ofReal hreal).add hΔ
    have hle_c : ∀ k, transportCost (fun x y : ℝ => edist x y ^ 2) (θ k) Aμ' ≤ c k := fun k => by
      have hsymm : transportCost (fun x y : ℝ => edist x y ^ 2) (θ k) Aμ' =
          transportCost (fun x y : ℝ => edist x y ^ 2) Aμ' (θ k) := by
        rw [transportCost_swap]; simp_rw [edist_comm]
      rw [hsymm]
      refine (hAμ' (hNs_β k) (hNsM k) (hMsκ k) (fun l => (hu_box k l).1)
        (fun l => (hu_box k l).2) (hu_mean k)).trans ?_
      dsimp only [c]
      gcongr
      exact transportCost_edist_sq_le_two_mul_add μ' μ (empiricalMeasure (u_s k))
    have hlim := transportCost_edist_sq_le_two_mul_of_tendsto hθ_Aμ hc_lim
      (Eventually.of_forall hle_c)
    refine hlim.trans (le_of_eq ?_)
    dsimp only [C]
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
    rw [mul_add, h2, ← ENNReal.ofReal_mul zero_le_two]
    congr 1
    · congr 1; ring
    · rw [← mul_assoc, ← mul_assoc,
        mul_comm (ENNReal.ofReal 2) (ENNReal.ofReal (L₂ * β ^ 3)),
        mul_assoc (ENNReal.ofReal (L₂ * β ^ 3)), ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ L₂ * β ^ 3)]
      congr 2; ring

end RowRatioLimitLaw

/-! ### Section 2: The column-ratio limit law, operator `B` (Talagrand, Proposition 7.6.5) -/

section ColumnRatioLimitLaw

/-- **Block repetition for the `B`-operator** (the analogue of Proposition 7.6.8 for `B`).
Repeating each `w k` exactly `R` times and scaling `γ` to `γ R` changes the law of
`(1 + ∑ a_γ(k) w(k))⁻¹` by at most `(9 / (4 γ²)) ∑ w² + (4 / γ⁴) (∑ w)²` in `Δ`.
Proof: couple each weight with the sum of its `R` repeated weights by Lemma 7.6.9; since both
denominators are at least `1`, the squared difference of the inverses is at most
`(∑ |Y_k - Y'_k| w_k)²`, whose mean is bounded by the variance and mean of `|Y - Y'|`.
Unlike the `A`-operator there is no analogue of term I of Proposition 7.6.7: after repeating `w`
`N'` times and `w'` `N` times, both systems have the same weight scale `β N N'`. -/
theorem transportCost_edist_sq_inv_one_add_blockRepeat_le
    {N R : ℕ} (hR : 0 < R) {γ : ℝ} (hγ : 0 < γ)
    {w : Fin N → ℝ} (hw0 : 0 ≤ w) :
    let Q₁ := Measure.pi fun _ : Fin N => weightLaw[γ]
    let Q₂ := Measure.pi fun _ : Fin N × Fin R => weightLaw[γ * R]
    transportCost (fun x y : ℝ => edist x y ^ 2)
        (Q₁.map fun a => (1 + ∑ k : Fin N, a k * w k)⁻¹)
        (Q₂.map fun b => (1 + ∑ p : Fin N × Fin R, b p * w p.1)⁻¹) ≤
      ENNReal.ofReal ((9 / (4 * γ ^ 2)) * ∑ k : Fin N, w k ^ 2 +
        (4 / γ ^ 4) * (∑ k : Fin N, w k) ^ 2) := by
  intro Q₁ Q₂
  have : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have : IsProbabilityMeasure weightLaw[γ] := isProbabilityMeasure_map_exp_neg_mul γ
  have : IsProbabilityMeasure weightLaw[γ * R] := isProbabilityMeasure_map_exp_neg_mul (γ * R)
  set unif := volume.restrict (Icc (0 : ℝ) 1)
  set ν := Measure.pi fun _ : Fin R => unif
  set P := Measure.pi fun _ : Fin N => ν
  let Y : (Fin R → ℝ) → ℝ := fun x => exp (-(γ * (1 - (1 - univ.inf' univ_nonempty x) ^ R)))
  let Y' : (Fin R → ℝ) → ℝ := fun x => ∑ r : Fin R, exp (-(γ * R * x r))
  have hYm : Measurable Y :=
    (measurable_const.mul
      (measurable_const.sub ((measurable_const.sub measurable_min).pow_const R))).neg.exp
  have hY'm : Measurable Y' :=
    Finset.measurable_sum _ fun r _ => (measurable_const.mul (measurable_pi_apply r)).neg.exp
  obtain ⟨hY_law, hD1_int, hD1_le, hD2_int, hD2_le⟩ :=
    map_exp_neg_min_coupling_and_integral_abs_sub_le hR hγ
  let S : (Fin N → Fin R → ℝ) → ℝ := fun x => 1 + ∑ k : Fin N, Y (x k) * w k
  let S' : (Fin N → Fin R → ℝ) → ℝ := fun x => 1 + ∑ k : Fin N, Y' (x k) * w k
  have hSm : Measurable S := measurable_const.add
    (Finset.measurable_sum _ fun k _ => (hYm.comp (measurable_pi_apply k)).mul measurable_const)
  have hS'm : Measurable S' := measurable_const.add
    (Finset.measurable_sum _ fun k _ => (hY'm.comp (measurable_pi_apply k)).mul measurable_const)
  -- Marginals
  have hS_law : P.map (fun x => (S x)⁻¹) = Q₁.map (fun a => (1 + ∑ k : Fin N, a k * w k)⁻¹) := by
    let Φ₁ : (Fin N → Fin R → ℝ) → (Fin N → ℝ) := fun x k => Y (x k)
    have hΦ₁m : Measurable Φ₁ := measurable_pi_iff.2 fun k => hYm.comp (measurable_pi_apply k)
    have hΦ₁_map : P.map Φ₁ = Q₁ := by
      rw [Measure.pi_map_pi fun _ => hYm.aemeasurable]; congr 1; funext _; exact hY_law
    have hcomp : (fun x => (S x)⁻¹) =
        (fun a : Fin N → ℝ => (1 + ∑ k : Fin N, a k * w k)⁻¹) ∘ Φ₁ := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) hΦ₁m, hΦ₁_map]
  have hS'_law : P.map (fun x => (S' x)⁻¹) =
      Q₂.map (fun b => (1 + ∑ p : Fin N × Fin R, b p * w p.1)⁻¹) := by
    have hmp_e : MeasurePreserving (MeasurableEquiv.curry (Fin N) (Fin R) ℝ).symm P
        (Measure.pi fun _ : Fin N × Fin R => unif) :=
      measurePreserving_curry_symm (fun (_ : Fin N) (_ : Fin R) => unif)
    let Φ₂ : (Fin N → Fin R → ℝ) → (Fin N × Fin R → ℝ) :=
      fun x p => exp (-(γ * R * x p.1 p.2))
    have hΦ₂m : Measurable Φ₂ := measurable_pi_iff.2 fun p => by
      have hcoord : Measurable (fun x : Fin N → Fin R → ℝ => x p.1 p.2) :=
        (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
      exact (measurable_const.mul hcoord).neg.exp
    have hΦ₂_map : P.map Φ₂ = Q₂ := by
      let ψ : (Fin N × Fin R → ℝ) → (Fin N × Fin R → ℝ) := fun z p => exp (-(γ * R * z p))
      have hψm : Measurable ψ := measurable_pi_iff.2 fun p =>
        (measurable_const.mul (measurable_pi_apply p)).neg.exp
      have hcomp : Φ₂ = ψ ∘ (MeasurableEquiv.curry (Fin N) (Fin R) ℝ).symm := rfl
      rw [hcomp, ← Measure.map_map hψm hmp_e.measurable, hmp_e.map_eq,
        Measure.pi_map_pi fun _ =>
          (by fun_prop : Measurable fun t : ℝ => exp (-(γ * R * t))).aemeasurable]
    have hcomp : (fun x => (S' x)⁻¹) =
        (fun b : Fin N × Fin R → ℝ => (1 + ∑ p : Fin N × Fin R, b p * w p.1)⁻¹) ∘ Φ₂ := by
      funext x; dsimp only [Function.comp_apply, S', Y', Φ₂]
      congr 2; simp only [sum_mul, Fintype.sum_prod_type]
    rw [hcomp, ← Measure.map_map (by fun_prop) hΦ₂m, hΦ₂_map]
  refine (transportCost_le_lintegral (P := P) (X := fun x => (S x)⁻¹) (Y := fun x => (S' x)⁻¹)
    ⟨hSm.inv.aemeasurable, hS_law⟩ ⟨hS'm.inv.aemeasurable, hS'_law⟩
    (measurable_edist.pow_const 2)).trans ?_
  -- Pointwise bound: `|(S x)⁻¹ - (S' x)⁻¹| ≤ ∑ w k * |Y (x k) - Y' (x k)|`
  let D : (Fin R → ℝ) → ℝ := fun z => |Y z - Y' z|
  have hDm : Measurable D := continuous_abs.measurable.comp (hYm.sub hY'm)
  have hpt : ∀ x : Fin N → Fin R → ℝ,
      edist ((S x)⁻¹) ((S' x)⁻¹) ^ 2 ≤ ENNReal.ofReal ((∑ k : Fin N, w k * D (x k)) ^ 2) := by
    intro x
    have hS1 : 1 ≤ S x := by
      have : 0 ≤ ∑ k : Fin N, Y (x k) * w k :=
        sum_nonneg fun k _ => mul_nonneg (exp_pos _).le (hw0 k)
      linarith
    have hS'1 : 1 ≤ S' x := by
      have : 0 ≤ ∑ k : Fin N, Y' (x k) * w k :=
        sum_nonneg fun k _ => mul_nonneg (sum_nonneg fun _ _ => (exp_pos _).le) (hw0 k)
      linarith
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiff : |(S x)⁻¹ - (S' x)⁻¹| ≤ ∑ k : Fin N, w k * D (x k) := by
      rw [show (S x)⁻¹ - (S' x)⁻¹ = (S' x - S x) / (S x * S' x) by field_simp,
        abs_div, abs_of_pos (by positivity : 0 < S x * S' x)]
      calc |S' x - S x| / (S x * S' x) ≤ |S' x - S x| :=
            div_le_self (abs_nonneg _) (by nlinarith)
        _ = |∑ k : Fin N, (Y' (x k) - Y (x k)) * w k| := by
            congr 1; simp only [S', S]; rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
            exact sum_congr rfl fun k _ => by ring
        _ ≤ ∑ k : Fin N, |(Y' (x k) - Y (x k)) * w k| := abs_sum_le_sum_abs _ _
        _ = ∑ k : Fin N, w k * D (x k) := sum_congr rfl fun k _ => by
            rw [abs_mul, abs_of_nonneg (hw0 k), mul_comm, abs_sub_comm]
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  refine (lintegral_mono hpt).trans ?_
  -- Apply `integral_sq_sum_mul_le` to the i.i.d. variables `ε k x = D (x k)`
  set ε : Fin N → (Fin N → Fin R → ℝ) → ℝ := fun k x => D (x k)
  have hεm : ∀ k, Measurable (ε k) := fun k => hDm.comp (measurable_pi_apply k)
  have hind : Pairwise fun k l : Fin N => IndepFun (ε k) (ε l) P :=
    fun k l hkl => (iIndepFun_pi (μ := fun _ : Fin N => ν) (X := fun _ => D)
      fun _ => hDm.aemeasurable).indepFun hkl
  have hL2 : ∀ k, MemLp (ε k) 2 P := fun k => by
    have hmp := measurePreserving_eval (fun _ : Fin N => ν) k
    have hD_L2 : MemLp D 2 ν := by
      refine memLp_two_iff_integrable_sq hDm.aestronglyMeasurable |>.2 ?_
      exact hD2_int.congr (Filter.Eventually.of_forall fun z => (sq_abs _).symm)
    exact hD_L2.comp_measurePreserving hmp
  have hmean_eq : ∀ k, ∫ x, ε k x ∂P = ∫ z, D z ∂ν := fun k => by
    have hmp := measurePreserving_eval (fun _ : Fin N => ν) k
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hDm.aestronglyMeasurable]
  have hvar : ∀ k, Var[ε k; P] ≤ 9 / (4 * γ ^ 2) := fun k => by
    refine (variance_le_expectation_sq (hεm k).aestronglyMeasurable).trans ?_
    have hmp := measurePreserving_eval (fun _ : Fin N => ν) k
    have hsq_eq : ∫ x, (ε k ^ 2) x ∂P = ∫ z, D z ^ 2 ∂ν := by
      rw [← hmp.map_eq,
        integral_map hmp.measurable.aemeasurable (hDm.pow_const 2).aestronglyMeasurable]
      rfl
    rw [hsq_eq]
    simpa only [D, sq_abs] using hD2_le
  have hsum_int : Integrable (fun x => (∑ k : Fin N, w k * ε k x) ^ 2) P := by
    have hZ : MemLp (fun x => ∑ k : Fin N, w k * ε k x) 2 P :=
      memLp_finsetSum (s := (univ : Finset (Fin N))) (f := fun k x => w k * ε k x)
        fun k _ => (hL2 k).const_mul (w k)
    exact (memLp_two_iff_integrable_sq hZ.aestronglyMeasurable).1 hZ
  rw [← ofReal_integral_eq_lintegral_ofReal hsum_int
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hkey := integral_sq_sum_mul_le hind hL2 hmean_eq hvar w
  have hED_le : ∫ z, D z ∂ν ≤ 2 / γ ^ 2 := hD1_le.trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
  have hED_nn : 0 ≤ ∫ z, D z ∂ν := integral_nonneg fun _ => abs_nonneg _
  have hED_sq : (∫ z, D z ∂ν) ^ 2 ≤ 4 / γ ^ 4 := by
    have := pow_le_pow_left₀ hED_nn hED_le 2
    refine this.trans_eq ?_; ring
  refine hkey.trans ?_
  gcongr

/-- **Scaling comparison for the finite-`N` `B`-operator** (analogue of Proposition 7.6.1 for
`B`). For `0 < β ≤ 2`, `β N ≥ 1`, `β N' ≥ 1`, and `w : Fin N → [0, ∞)`, `w' : Fin N' → [0, ∞)`:
```
Δ(L((1 + ∑ a_N w)⁻¹), L((1 + ∑ a_{N'} w')⁻¹))
  ≤ ENNReal.ofReal ((9 / (2 β^2 N) + 8 / (β^4 N^2)) * (N⁻¹ ∑ w^2)
      + (9 / (β^2 N') + 16 / (β^4 N'^2)) * (N'⁻¹ ∑ w'^2))
    + ENNReal.ofReal (8 / β^2) * Δ(empiricalMeasure w, empiricalMeasure w').
```
Here `(N⁻¹ ∑ w)^2 ≤ N⁻¹ ∑ w^2` by Cauchy-Schwarz. -/
theorem transportCost_edist_sq_inv_one_add_scaling_le
    {β : ℝ} (hβ0 : 0 < β) (hβ2 : β ≤ 2)
    {N N' : ℕ} (hN : 1 ≤ β * N) (hN' : 1 ≤ β * N')
    {w : Fin N → ℝ} (hw0 : 0 ≤ w) {w' : Fin N' → ℝ} (hw0' : 0 ≤ w') :
    let Q := Measure.pi fun _ : Fin N => weightLaw[β * N]
    let Q' := Measure.pi fun _ : Fin N' => weightLaw[β * N']
    transportCost (fun x y : ℝ => edist x y ^ 2)
        (Q.map fun a => (1 + ∑ k : Fin N, a k * w k)⁻¹)
        (Q'.map fun a => (1 + ∑ k : Fin N', a k * w' k)⁻¹) ≤
      ENNReal.ofReal ((9 / (2 * β ^ 2 * N) + 8 / (β ^ 4 * N ^ 2)) *
            ((N : ℝ)⁻¹ * ∑ k : Fin N, w k ^ 2) +
          (9 / (β ^ 2 * N') + 16 / (β ^ 4 * N' ^ 2)) *
            ((N' : ℝ)⁻¹ * ∑ k : Fin N', w' k ^ 2)) +
      ENNReal.ofReal (8 / β ^ 2) *
        transportCost (fun x y : ℝ => edist x y ^ 2)
          (empiricalMeasure w) (empiricalMeasure w') := by
  intro Q Q'
  have : IsProbabilityMeasure weightLaw[β * N] := isProbabilityMeasure_map_exp_neg_mul (β * N)
  have : IsProbabilityMeasure weightLaw[β * N'] := isProbabilityMeasure_map_exp_neg_mul (β * N')
  have hN0 : 0 < (N : ℝ) := by
    by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hβ0.le h]
  have hN'0 : 0 < (N' : ℝ) := by
    by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hβ0.le h]
  have hNpos : 0 < N := Nat.cast_pos.1 hN0
  have hN'pos : 0 < N' := Nat.cast_pos.1 hN'0
  let γ₁₂ : ℝ := β * N * N'
  have hγ₁₂_ge : 1 ≤ γ₁₂ := one_le_mul_of_one_le_of_one_le hN (Nat.one_le_cast.2 hN'pos)
  have hγ₁₂_eq : β * N' * N = γ₁₂ := by simp only [γ₁₂]; ring
  let Q₁₂ := Measure.pi fun _ : Fin (N * N') => weightLaw[γ₁₂]
  have : IsProbabilityMeasure weightLaw[γ₁₂] := isProbabilityMeasure_map_exp_neg_mul γ₁₂
  let eNN' : Fin N × Fin N' ≃ Fin (N * N') := finProdFinEquiv
  let eN'N : Fin N' × Fin N ≃ Fin (N * N') :=
    (Equiv.prodComm (Fin N') (Fin N)).trans finProdFinEquiv
  let wRep : Fin (N * N') → ℝ := fun k => w (eNN'.symm k).1
  let wRep' : Fin (N * N') → ℝ := fun k => w' (eN'N.symm k).1
  let L := Q.map fun a => (1 + ∑ k : Fin N, a k * w k)⁻¹
  let L' := Q'.map fun a => (1 + ∑ k : Fin N', a k * w' k)⁻¹
  let LRep := Q₁₂.map fun a => (1 + ∑ k : Fin (N * N'), a k * wRep k)⁻¹
  let LRep' := Q₁₂.map fun a => (1 + ∑ k : Fin (N * N'), a k * wRep' k)⁻¹
  have : IsProbabilityMeasure LRep := ⟨by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure LRep' := ⟨by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  -- Helper: `(∑ v)^2 ≤ n * ∑ v^2`
  have hCS_avg : ∀ {n : ℕ} (hn : 0 < (n : ℝ)) (v : Fin n → ℝ),
      (9 / (4 * (β * n) ^ 2)) * ∑ k : Fin n, v k ^ 2 +
        (4 / (β * n) ^ 4) * (∑ k : Fin n, v k) ^ 2 ≤
      (9 / (4 * β ^ 2 * n) + 4 / (β ^ 4 * n ^ 2)) * ((n : ℝ)⁻¹ * ∑ k : Fin n, v k ^ 2) := by
    intro n hn v
    have hCS : (∑ k : Fin n, v k) ^ 2 ≤ (n : ℝ) * ∑ k : Fin n, v k ^ 2 := by
      have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n)) (fun _ => (1 : ℝ)) v
      simpa only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] using h
    calc (9 / (4 * (β * n) ^ 2)) * ∑ k : Fin n, v k ^ 2 +
            (4 / (β * n) ^ 4) * (∑ k : Fin n, v k) ^ 2
        ≤ (9 / (4 * (β * n) ^ 2)) * ∑ k : Fin n, v k ^ 2 +
            (4 / (β * n) ^ 4) * ((n : ℝ) * ∑ k : Fin n, v k ^ 2) := by gcongr
      _ = (9 / (4 * β ^ 2 * n) + 4 / (β ^ 4 * n ^ 2)) * ((n : ℝ)⁻¹ * ∑ k : Fin n, v k ^ 2) := by
          field_simp
  -- Reindexing helper for `LRep` and `LRep'`
  have hreidx1 : (Measure.pi fun _ : Fin N × Fin N' => weightLaw[γ₁₂]).map
      (fun b => (1 + ∑ p : Fin N × Fin N', b p * w p.1)⁻¹) = LRep := by
    have hmp := measurePreserving_piCongrLeft (fun _ : Fin (N * N') => weightLaw[γ₁₂]) eNN'
    have hcomp : (fun b : Fin N × Fin N' → ℝ => (1 + ∑ p : Fin N × Fin N', b p * w p.1)⁻¹) =
        (fun a : Fin (N * N') → ℝ => (1 + ∑ k : Fin (N * N'), a k * wRep k)⁻¹) ∘
          MeasurableEquiv.piCongrLeft (fun _ => ℝ) eNN' := by
      funext b; congr 2
      exact Fintype.sum_equiv eNN' _ _ fun p => by
        simp [wRep, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rw [hcomp, ← Measure.map_map (by fun_prop) hmp.measurable, hmp.map_eq]
  have hreidx2 : (Measure.pi fun _ : Fin N' × Fin N => weightLaw[β * N' * N]).map
      (fun b => (1 + ∑ p : Fin N' × Fin N, b p * w' p.1)⁻¹) = LRep' := by
    rw [hγ₁₂_eq]
    have hmp := measurePreserving_piCongrLeft (fun _ : Fin (N * N') => weightLaw[γ₁₂]) eN'N
    have hcomp : (fun b : Fin N' × Fin N → ℝ => (1 + ∑ p : Fin N' × Fin N, b p * w' p.1)⁻¹) =
        (fun a : Fin (N * N') → ℝ => (1 + ∑ k : Fin (N * N'), a k * wRep' k)⁻¹) ∘
          MeasurableEquiv.piCongrLeft (fun _ => ℝ) eN'N := by
      funext b; congr 2
      exact Fintype.sum_equiv eN'N _ _ fun p => by
        simp [wRep', MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rw [hcomp, ← Measure.map_map (by fun_prop) hmp.measurable, hmp.map_eq]
  -- Step 1: Block repetition bounds
  have hblk1 : transportCost (fun x y : ℝ => edist x y ^ 2) L LRep ≤
      ENNReal.ofReal ((9 / (4 * β ^ 2 * N) + 4 / (β ^ 4 * N ^ 2)) *
        ((N : ℝ)⁻¹ * ∑ k : Fin N, w k ^ 2)) := by
    have h1 := transportCost_edist_sq_inv_one_add_blockRepeat_le hN'pos
      (by positivity : 0 < β * N) hw0
    dsimp only at h1
    rw [hreidx1] at h1
    exact h1.trans (ENNReal.ofReal_le_ofReal (hCS_avg hN0 w))
  have hblk2 : transportCost (fun x y : ℝ => edist x y ^ 2) L' LRep' ≤
      ENNReal.ofReal ((9 / (4 * β ^ 2 * N') + 4 / (β ^ 4 * N' ^ 2)) *
        ((N' : ℝ)⁻¹ * ∑ k : Fin N', w' k ^ 2)) := by
    have h1 := transportCost_edist_sq_inv_one_add_blockRepeat_le hNpos
      (by positivity : 0 < β * N') hw0'
    dsimp only at h1
    rw [hreidx2] at h1
    exact h1.trans (ENNReal.ofReal_le_ofReal (hCS_avg hN'0 w'))
  -- Step 2: Equal-size comparison via Lemma 7.5.3 + optimal permutation (Lemma 7.5.2)
  have hemp_blk : ∀ {A B : ℕ} (hA : 0 < A) (hB : 0 < B) (v : Fin A → ℝ),
      empiricalMeasure (fun p : Fin A × Fin B => v p.1) = empiricalMeasure v := by
    intro A B hA hB v
    have hA0 : (A : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hA.ne'
    have hB0 : (B : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hB.ne'
    have hBt : (B : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top B
    ext s hs
    rw [empiricalMeasure_apply _ hs, empiricalMeasure_apply _ hs, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl hA0) (Or.inl (ENNReal.natCast_ne_top A)), Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    rw [mul_comm ((A : ℝ≥0∞)⁻¹), mul_comm ((B : ℝ≥0∞)⁻¹), mul_assoc, ← mul_assoc ((B : ℝ≥0∞)⁻¹),
      ENNReal.inv_mul_cancel hB0 hBt, one_mul]
  have hemp1 : empiricalMeasure wRep = empiricalMeasure w := by
    have h1 : empiricalMeasure wRep = empiricalMeasure (fun p : Fin N × Fin N' => w p.1) := by
      have hcomp : (fun p : Fin N × Fin N' => w p.1) = wRep ∘ eNN' := by funext p; simp [wRep]
      rw [hcomp, empiricalMeasure_comp_equiv]
    rw [h1, hemp_blk hNpos hN'pos w]
  have hemp2 : empiricalMeasure wRep' = empiricalMeasure w' := by
    have h1 : empiricalMeasure wRep' = empiricalMeasure (fun p : Fin N' × Fin N => w' p.1) := by
      have hcomp : (fun p : Fin N' × Fin N => w' p.1) = wRep' ∘ eN'N := by funext p; simp [wRep']
      rw [hcomp, empiricalMeasure_comp_equiv]
    rw [h1, hemp_blk hN'pos hNpos w']
  obtain ⟨σ, hσ⟩ := exists_perm_transportCost_empiricalMeasure_eq
    (c := fun x y : ℝ => edist x y ^ 2) (measurable_edist.pow_const 2) wRep wRep'
  have hLRep'_perm : Q₁₂.map (fun a => (1 + ∑ k : Fin (N * N'), a k * wRep' (σ k))⁻¹) = LRep' := by
    have hmp := measurePreserving_piCongrLeft (fun _ : Fin (N * N') => weightLaw[γ₁₂]) σ
    have hcomp : (fun a : Fin (N * N') → ℝ => (1 + ∑ k : Fin (N * N'), a k * wRep' (σ k))⁻¹) =
        (fun a : Fin (N * N') → ℝ => (1 + ∑ k : Fin (N * N'), a k * wRep' k)⁻¹) ∘
          MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ := by
      funext a; congr 2
      exact Fintype.sum_equiv σ _ _ fun k => by
        simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rw [hcomp, ← Measure.map_map (by fun_prop) hmp.measurable, hmp.map_eq]
  have hmid : transportCost (fun x y : ℝ => edist x y ^ 2) LRep LRep' ≤
      ENNReal.ofReal (2 / β ^ 2) *
        transportCost (fun x y : ℝ => edist x y ^ 2)
          (empiricalMeasure w) (empiricalMeasure w') := by
    rw [← hLRep'_perm]
    refine (transportCost_le_lintegral (P := Q₁₂)
      (X := fun a => (1 + ∑ k : Fin (N * N'), a k * wRep k)⁻¹)
      (Y := fun a => (1 + ∑ k : Fin (N * N'), a k * wRep' (σ k))⁻¹)
      ⟨(by fun_prop : Measurable _).aemeasurable, rfl⟩
      ⟨(by fun_prop : Measurable _).aemeasurable, rfl⟩
      (measurable_edist.pow_const 2)).trans ?_
    -- Use `integral_sq_inv_one_add_sub_le`
    have h01 : ∀ᵐ t ∂weightLaw[γ₁₂], t ∈ Icc (0 : ℝ) 1 :=
      (ae_map_exp_neg_mul_mem_Icc (by positivity)).mono fun _ ht =>
        ⟨(exp_pos _).le.trans ht.1, ht.2⟩
    have hind : Pairwise fun k l : Fin (N * N') =>
        IndepFun (fun a : Fin (N * N') → ℝ => a k) (fun a : Fin (N * N') → ℝ => a l) Q₁₂ :=
      fun k l hkl => (iIndepFun_pi (μ := fun _ : Fin (N * N') => weightLaw[γ₁₂])
        (X := fun _ t => t) fun _ => measurable_id.aemeasurable).indepFun hkl
    have hL2 : ∀ k : Fin (N * N'), MemLp (fun a : Fin (N * N') → ℝ => a k) 2 Q₁₂ := fun k =>
      MemLp.of_bound (measurable_pi_apply k).aestronglyMeasurable 1
        ((ae_forall_mem_Icc_pi (ι := Fin (N * N')) h01).mono fun a ha => by
          rw [Real.norm_eq_abs, abs_of_nonneg (ha k).1]; exact (ha k).2)
    have hnn : ∀ k : Fin (N * N'), ∀ᵐ a ∂Q₁₂, 0 ≤ a k := fun k =>
      (ae_forall_mem_Icc_pi (ι := Fin (N * N')) h01).mono fun a ha => (ha k).1
    have hmean_eq : ∀ k : Fin (N * N'), ∫ a, a k ∂Q₁₂ = ∫ t, t ∂weightLaw[γ₁₂] := fun k => by
      have hmp := measurePreserving_eval (fun _ : Fin (N * N') => weightLaw[γ₁₂]) k
      rw [← hmp.map_eq]
      exact (integral_map hmp.measurable.aemeasurable (f := fun t : ℝ => t)
        measurable_id.aestronglyMeasurable).symm
    have hvar : ∀ k : Fin (N * N'), Var[fun a : Fin (N * N') → ℝ => a k; Q₁₂] ≤ 1 / (2 * γ₁₂) := by
      intro k
      refine (variance_le_expectation_sq (measurable_pi_apply k).aestronglyMeasurable).trans ?_
      have hmp := measurePreserving_eval (fun _ : Fin (N * N') => weightLaw[γ₁₂]) k
      have hsq : ∫ a, ((fun a : Fin (N * N') → ℝ => a k) ^ 2) a ∂Q₁₂ =
          ∫ t, t ^ 2 ∂weightLaw[γ₁₂] := by
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by fun_prop)]; rfl
      rw [hsq]
      exact integral_sq_map_exp_neg_mul_le (by positivity)
    have h753 := integral_sq_inv_one_add_sub_le hind hL2 hnn hmean_eq hvar
      (w := wRep) (w' := fun k => wRep' (σ k)) (fun k => hw0 _) (fun k => hw0' _)
    have hdiff_int : Integrable (fun a : Fin (N * N') → ℝ =>
        ((1 + ∑ k, a k * wRep k)⁻¹ - (1 + ∑ k, a k * wRep' (σ k))⁻¹) ^ 2) Q₁₂ := by
      refine Integrable.of_bound (by fun_prop) 1
        ((ae_forall_mem_Icc_pi (ι := Fin (N * N')) h01).mono fun a ha => ?_)
      have h1 : 0 ≤ (1 + ∑ k, a k * wRep k)⁻¹ ∧ (1 + ∑ k, a k * wRep k)⁻¹ ≤ 1 := by
        have hs : 0 ≤ ∑ k, a k * wRep k := sum_nonneg fun k _ => mul_nonneg (ha k).1 (hw0 _)
        exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
      have h2 : 0 ≤ (1 + ∑ k, a k * wRep' (σ k))⁻¹ ∧ (1 + ∑ k, a k * wRep' (σ k))⁻¹ ≤ 1 := by
        have hs : 0 ≤ ∑ k, a k * wRep' (σ k) := sum_nonneg fun k _ => mul_nonneg (ha k).1 (hw0' _)
        exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith
    have hpt_eq : ∀ a : Fin (N * N') → ℝ,
        edist ((1 + ∑ k, a k * wRep k)⁻¹) ((1 + ∑ k, a k * wRep' (σ k))⁻¹) ^ 2 =
          ENNReal.ofReal (((1 + ∑ k, a k * wRep k)⁻¹ - (1 + ∑ k, a k * wRep' (σ k))⁻¹) ^ 2) := by
      intro a
      rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    simp_rw [hpt_eq]
    rw [← ofReal_integral_eq_lintegral_ofReal hdiff_int
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    simp_rw [← one_div]
    have hmean_nn : 0 ≤ ∫ t, t ∂weightLaw[γ₁₂] :=
      integral_nonneg_of_ae (h01.mono fun _ h => h.1)
    have hmean_le : ∫ t, t ∂weightLaw[γ₁₂] ≤ 1 / γ₁₂ :=
      integral_map_exp_neg_mul_le (by positivity)
    have hCS : (∑ k : Fin (N * N'), (wRep k - wRep' (σ k))) ^ 2 ≤
        ((N * N' : ℕ) : ℝ) * ∑ k : Fin (N * N'), (wRep k - wRep' (σ k)) ^ 2 := by
      have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin (N * N'))) (fun _ => (1 : ℝ))
        (fun k => wRep k - wRep' (σ k))
      simpa only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] using h
    have hsum_nn : 0 ≤ ∑ k : Fin (N * N'), (wRep k - wRep' (σ k)) ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    have hle_real : ∫ a, (1 / (1 + ∑ k, a k * wRep k) - 1 / (1 + ∑ k, a k * wRep' (σ k))) ^ 2 ∂Q₁₂ ≤
        (2 / β ^ 2) * (((N * N' : ℕ) : ℝ)⁻¹ * ∑ k : Fin (N * N'), (wRep k - wRep' (σ k)) ^ 2) := by
      refine h753.trans ?_
      have hm2 : (∫ t, t ∂weightLaw[γ₁₂]) ^ 2 ≤ (1 / γ₁₂) ^ 2 :=
        pow_le_pow_left₀ hmean_nn hmean_le 2
      have hcoef : 1 / (2 * γ₁₂) + (1 / γ₁₂) ^ 2 * ((N * N' : ℕ) : ℝ) ≤
          (2 / β ^ 2) * ((N * N' : ℕ) : ℝ)⁻¹ := by
        have hNN'pos : (0 : ℝ) < ((N * N' : ℕ) : ℝ) := by positivity
        have h1 : 1 / (2 * γ₁₂) + (1 / γ₁₂) ^ 2 * ((N * N' : ℕ) : ℝ) =
            (β / 2 + 1) / β ^ 2 * ((N * N' : ℕ) : ℝ)⁻¹ := by
          simp only [γ₁₂, Nat.cast_mul]; field_simp
        rw [h1]
        have : (β / 2 + 1) / β ^ 2 ≤ 2 / β ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        exact mul_le_mul_of_nonneg_right this (by positivity)
      calc 1 / (2 * γ₁₂) * ∑ k, (wRep k - wRep' (σ k)) ^ 2 +
              (∫ t, t ∂weightLaw[γ₁₂]) ^ 2 * (∑ k, (wRep k - wRep' (σ k))) ^ 2
          ≤ 1 / (2 * γ₁₂) * ∑ k, (wRep k - wRep' (σ k)) ^ 2 +
              (1 / γ₁₂) ^ 2 * (((N * N' : ℕ) : ℝ) * ∑ k, (wRep k - wRep' (σ k)) ^ 2) := by gcongr
        _ = (1 / (2 * γ₁₂) + (1 / γ₁₂) ^ 2 * ((N * N' : ℕ) : ℝ)) *
              ∑ k, (wRep k - wRep' (σ k)) ^ 2 := by ring
        _ ≤ ((2 / β ^ 2) * ((N * N' : ℕ) : ℝ)⁻¹) * ∑ k, (wRep k - wRep' (σ k)) ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef hsum_nn
        _ = (2 / β ^ 2) * (((N * N' : ℕ) : ℝ)⁻¹ * ∑ k, (wRep k - wRep' (σ k)) ^ 2) := by ring
    refine (ENNReal.ofReal_le_ofReal hle_real).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← hemp1, ← hemp2, hσ, Fintype.card_fin]
    have hNN'pos : (0 : ℝ) < (N * N' : ℕ) := by positivity
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hNN'pos,
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    congr 1; refine sum_congr rfl fun k _ => ?_
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  -- Step 3: Glue `L - LRep - LRep' - L'`
  have hsymm : transportCost (fun x y : ℝ => edist x y ^ 2) LRep' L' =
      transportCost (fun x y : ℝ => edist x y ^ 2) L' LRep' := by
    rw [transportCost_swap]; simp_rw [edist_comm]
  have hglue : transportCost (fun x y : ℝ => edist x y ^ 2) L L' ≤
      2 * transportCost (fun x y : ℝ => edist x y ^ 2) L LRep +
      4 * transportCost (fun x y : ℝ => edist x y ^ 2) LRep LRep' +
      4 * transportCost (fun x y : ℝ => edist x y ^ 2) L' LRep' := by
    calc transportCost (fun x y : ℝ => edist x y ^ 2) L L'
        ≤ 2 * (transportCost (fun x y : ℝ => edist x y ^ 2) L LRep +
            transportCost (fun x y : ℝ => edist x y ^ 2) LRep L') :=
          transportCost_edist_sq_le_two_mul_add L LRep L'
      _ ≤ 2 * (transportCost (fun x y : ℝ => edist x y ^ 2) L LRep +
            2 * (transportCost (fun x y : ℝ => edist x y ^ 2) LRep LRep' +
              transportCost (fun x y : ℝ => edist x y ^ 2) LRep' L')) := by
          gcongr; exact transportCost_edist_sq_le_two_mul_add LRep LRep' L'
      _ = 2 * transportCost (fun x y : ℝ => edist x y ^ 2) L LRep +
            4 * transportCost (fun x y : ℝ => edist x y ^ 2) LRep LRep' +
            4 * transportCost (fun x y : ℝ => edist x y ^ 2) L' LRep' := by
          rw [hsymm]; ring
  refine hglue.trans ?_
  have hw2_nn : 0 ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, w k ^ 2 :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  have hw'2_nn : 0 ≤ (N' : ℝ)⁻¹ * ∑ k : Fin N', w' k ^ 2 :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  calc 2 * transportCost (fun x y : ℝ => edist x y ^ 2) L LRep +
        4 * transportCost (fun x y : ℝ => edist x y ^ 2) LRep LRep' +
        4 * transportCost (fun x y : ℝ => edist x y ^ 2) L' LRep'
      ≤ 2 * ENNReal.ofReal ((9 / (4 * β ^ 2 * N) + 4 / (β ^ 4 * N ^ 2)) *
            ((N : ℝ)⁻¹ * ∑ k : Fin N, w k ^ 2)) +
        4 * (ENNReal.ofReal (2 / β ^ 2) *
          transportCost (fun x y : ℝ => edist x y ^ 2) (empiricalMeasure w) (empiricalMeasure w')) +
        4 * ENNReal.ofReal ((9 / (4 * β ^ 2 * N') + 4 / (β ^ 4 * N' ^ 2)) *
            ((N' : ℝ)⁻¹ * ∑ k : Fin N', w' k ^ 2)) := by gcongr
    _ = (2 * ENNReal.ofReal ((9 / (4 * β ^ 2 * N) + 4 / (β ^ 4 * N ^ 2)) *
            ((N : ℝ)⁻¹ * ∑ k : Fin N, w k ^ 2)) +
          4 * ENNReal.ofReal ((9 / (4 * β ^ 2 * N') + 4 / (β ^ 4 * N' ^ 2)) *
            ((N' : ℝ)⁻¹ * ∑ k : Fin N', w' k ^ 2))) +
        (4 * ENNReal.ofReal (2 / β ^ 2)) *
          transportCost (fun x y : ℝ => edist x y ^ 2)
            (empiricalMeasure w) (empiricalMeasure w') := by ring
    _ = ENNReal.ofReal ((9 / (2 * β ^ 2 * N) + 8 / (β ^ 4 * N ^ 2)) *
            ((N : ℝ)⁻¹ * ∑ k : Fin N, w k ^ 2) +
          (9 / (β ^ 2 * N') + 16 / (β ^ 4 * N' ^ 2)) *
            ((N' : ℝ)⁻¹ * ∑ k : Fin N', w' k ^ 2)) +
        ENNReal.ofReal (8 / β ^ 2) *
          transportCost (fun x y : ℝ => edist x y ^ 2)
            (empiricalMeasure w) (empiricalMeasure w') := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_ofNat 4,
        ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      · congr 1; ring
      · congr 2; ring

/-- **Talagrand, Proposition 7.6.5 (existence, approximation (7.87), and Lipschitz bound (7.88)
for the operator `B`, the column-ratio limit law).**
For `0 < β ≤ 2` and any probability measure `ν` on `[0, ∞)` with finite 4th moment
`∫⁻ x, ‖x‖ₑ ^ 4 ∂ν ≤ C < ∞`, there exists a probability measure `Bν` on `[0, 1]` such that for
every `N` with `β N ≥ 1` and every `w : Fin N → [0, ∞)`,
```
Δ(Bν, L((1 + ∑_{k : Fin N} a_N(k) w(k))⁻¹))
  ≤ ENNReal.ofReal ((18 / (β^2 N) + 32 / (β^4 N^2)) * (N⁻¹ ∑ w^2))
    + ENNReal.ofReal (32 / β^2) * Δ(ν, empiricalMeasure w).
```
Moreover, if `ν'` is another probability measure on `[0, ∞)` with finite 4th moment and `Bν'`
satisfies the same property for `ν'`, then (7.88) holds:
```
Δ(Bν, Bν') ≤ ENNReal.ofReal (128 / β^2) * Δ(ν, ν').
```
Note: we state the exact dependence on `β`, `N`, and `N⁻¹ ∑ w^2` (finding F7: the book leaves
the dependence of `K` in (7.87) unspecified). -/
theorem exists_isColumnRatioLimitLaw {β : ℝ} (hβ0 : 0 < β) (hβ2 : β ≤ 2) :
    (∀ {ν : Measure ℝ} [IsProbabilityMeasure ν],
      ν (Ici (0 : ℝ)) = 1 → ∀ {C : ℝ≥0∞}, C ≠ ⊤ → ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂ν ≤ C →
      ∃ (Bν : Measure ℝ), IsProbabilityMeasure Bν ∧ Bν (Icc (0 : ℝ) 1) = 1 ∧
        IsColumnRatioLimitLaw β ν Bν) ∧
    (∀ {ν ν' Bν Bν' : Measure ℝ}
      [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
      [IsProbabilityMeasure Bν] [IsProbabilityMeasure Bν'],
      ν (Ici (0 : ℝ)) = 1 → (∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂ν ≤ C) →
      IsColumnRatioLimitLaw β ν Bν →
      IsColumnRatioLimitLaw β ν' Bν' →
      transportCost (fun x y : ℝ => edist x y ^ 2) Bν Bν' ≤
        ENNReal.ofReal (128 / β ^ 2) *
          transportCost (fun x y : ℝ => edist x y ^ 2) ν ν') := by
  -- From `Δ(emp(w k), ν) → 0` and `∫ x^4 dν ≤ C < ∞` we get a uniform bound on
  -- `(n_k)⁻¹ ∑ (w k)^2`, by `E X^2 ≤ 2 E Y^2 + 2 Δ`.
  have hsecond_moment_le : ∀ {ν : Measure ℝ} [IsProbabilityMeasure ν] {n : ℕ}
      (w : Fin (n + 1) → ℝ) {C : ℝ≥0∞} (hC : C ≠ ⊤) (hν4 : ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂ν ≤ C),
      ENNReal.ofReal (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), w i ^ 2) ≤
        2 * transportCost (fun x y : ℝ => edist x y ^ 2) (empiricalMeasure w) ν +
          2 * (C ^ (2⁻¹ : ℝ)) := by
    intro ν hνp n w C hC hν4
    -- `E_emp[x^2] = Δ(emp, δ_0) ≤ 2 (Δ(emp, ν) + Δ(ν, δ_0))`!
    have hδ0_emp : ENNReal.ofReal (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), w i ^ 2) =
        transportCost (fun x y : ℝ => edist x y ^ 2) (empiricalMeasure w) (Measure.dirac 0) := by
      have hdirac : Measure.dirac (0 : ℝ) = empiricalMeasure (fun _ : Fin (n + 1) => (0 : ℝ)) := by
        ext s hs
        rw [empiricalMeasure_apply _ hs, Measure.dirac_apply' _ hs, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n))
            (ENNReal.natCast_ne_top _), one_mul]
      rw [hdirac, transportCost_empiricalMeasure_eq_iInf_perm (measurable_edist.pow_const 2),
        Fintype.card_fin]
      have hconst : ∀ σ : Equiv.Perm (Fin (n + 1)),
          ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ i : Fin (n + 1), edist (w i) 0 ^ 2 =
            ENNReal.ofReal (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), w i ^ 2) := fun _ => by
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℕ)),
          ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
        congr 1; refine sum_congr rfl fun i _ => ?_
        rw [edist_dist, Real.dist_eq, sub_zero, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      exact ((iInf_congr hconst).trans ciInf_const).symm
    have hδ0_ν : transportCost (fun x y : ℝ => edist x y ^ 2) ν (Measure.dirac 0) ≤
        C ^ (2⁻¹ : ℝ) := by
      refine (transportCost_le_lintegral (P := ν) (X := id) (Y := fun _ => 0)
        ⟨measurable_id.aemeasurable, Measure.map_id⟩
        ⟨measurable_const.aemeasurable, by simp⟩
        (measurable_edist.pow_const 2)).trans ?_
      have hsq : (∫⁻ x, edist x 0 ^ 2 ∂ν) ^ 2 ≤ C := by
        refine (pow_lintegral_le_lintegral_pow (f := fun x => edist x 0 ^ 2)
          ((measurable_edist.comp (measurable_id.prodMk measurable_const)).pow_const 2).aemeasurable
          two_ne_zero).trans ?_
        refine (lintegral_mono fun x => ?_).trans hν4
        rw [edist_zero_right, ← pow_mul, ← ENNReal.rpow_natCast]
        norm_num
      have h1 := ENNReal.rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat,
        mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one] at h1
    rw [hδ0_emp]
    exact (transportCost_edist_sq_le_two_mul_add _ ν _).trans (by rw [mul_add]; gcongr)
  -- Helper: given `ν` on `[0, ∞)` with `∫ x^4 dν ≤ C < ∞`, build `(N_s, w_s)` with
  -- `N_s k → ∞`, `β N_s k ≥ 1`, `w_s k ≥ 0`, `Δ(emp(w_s k), ν) → 0`, and
  -- `(9/(β^2 N_s k) + 16/(β^4 (N_s k)^2)) * ((N_s k)⁻¹ ∑ (w_s k)^2) → 0`.
  have hseq_approx : ∀ {ν : Measure ℝ} [IsProbabilityMeasure ν],
      ν (Ici (0 : ℝ)) = 1 → ∀ {C : ℝ≥0∞}, C ≠ ⊤ → ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂ν ≤ C →
      ∃ (N_s : ℕ → ℕ) (w_s : ∀ k, Fin (N_s k) → ℝ),
        (∀ k, 1 ≤ β * N_s k) ∧
        (∀ k i, 0 ≤ w_s k i) ∧
        Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2)
          (empiricalMeasure (w_s k)) ν) atTop (𝓝 0) ∧
        Tendsto (fun k => (9 / (β ^ 2 * N_s k) + 16 / (β ^ 4 * (N_s k : ℝ) ^ 2)) *
          ((N_s k : ℝ)⁻¹ * ∑ i : Fin (N_s k), w_s k i ^ 2)) atTop (𝓝 0) := by
    intro ν hνp hνs C hC hν4
    obtain ⟨w, hw0, hw_Δ⟩ := exists_empirical_approx_Ici_of_moment hνs hC hν4
    let N₀ : ℕ := Nat.ceil (1 / β)
    let N_s : ℕ → ℕ := fun k => (k + N₀) + 1
    let w_s : ∀ k, Fin (N_s k) → ℝ := fun k => w (k + N₀)
    have hNs_β : ∀ k, 1 ≤ β * N_s k := fun k => by
      have h1 : (1 / β : ℝ) ≤ N_s k :=
        (Nat.le_ceil _).trans (Nat.cast_le.2 (by dsimp only [N_s, N₀]; omega))
      have := mul_le_mul_of_nonneg_left h1 hβ0.le
      rwa [mul_one_div_cancel hβ0.ne'] at this
    have hΔ_lim : Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2)
        (empiricalMeasure (w_s k)) ν) atTop (𝓝 0) :=
      hw_Δ.comp (tendsto_add_atTop_nat N₀)
    -- Bound `(N_s k)⁻¹ ∑ (w_s k)^2 ≤ M_bound` eventually (using `hsecond_moment_le`)
    have hM_ev : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k in atTop,
        (N_s k : ℝ)⁻¹ * ∑ i : Fin (N_s k), w_s k i ^ 2 ≤ M := by
      let M : ℝ := 2 + 2 * (C ^ (2⁻¹ : ℝ)).toReal
      refine ⟨M, by positivity, ?_⟩
      filter_upwards [(ENNReal.tendsto_nhds_zero.1 hΔ_lim) 1 one_pos] with k hk
      have h2 := hsecond_moment_le (w (k + N₀)) hC hν4
      have hle : ENNReal.ofReal ((N_s k : ℝ)⁻¹ * ∑ i : Fin (N_s k), w_s k i ^ 2) ≤
          ENNReal.ofReal M := by
        refine h2.trans ?_
        have hC2_fin : C ^ (2⁻¹ : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC
        have hM_eq : ENNReal.ofReal M = 2 * 1 + 2 * C ^ (2⁻¹ : ℝ) := by
          simp only [M]
          rw [ENNReal.ofReal_add zero_le_two (by positivity), ENNReal.ofReal_ofNat, mul_one,
            ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hC2_fin]
        rw [hM_eq]
        gcongr
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle
    obtain ⟨M, hM0, hM_ev⟩ := hM_ev
    have hcoef_lim : Tendsto (fun k => 9 / (β ^ 2 * N_s k) + 16 / (β ^ 4 * (N_s k : ℝ) ^ 2))
        atTop (𝓝 0) := by
      have hNs_top : Tendsto (fun k => (N_s k : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp (tendsto_add_atTop_nat N₀))
      have h1 : Tendsto (fun k => 9 / (β ^ 2 * N_s k)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (hNs_top.const_mul_atTop (sq_pos_of_pos hβ0))
      have h2 : Tendsto (fun k => 16 / (β ^ 4 * (N_s k : ℝ) ^ 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop two_ne_zero |>.comp hNs_top).const_mul_atTop
            (by positivity : 0 < β ^ 4))
      simpa using h1.add h2
    have hprod_lim : Tendsto (fun k => (9 / (β ^ 2 * N_s k) + 16 / (β ^ 4 * (N_s k : ℝ) ^ 2)) *
        ((N_s k : ℝ)⁻¹ * ∑ i : Fin (N_s k), w_s k i ^ 2)) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun k => mul_nonneg (by positivity)
        (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _))) ?_
        (by simpa using hcoef_lim.mul_const M)
      filter_upwards [hM_ev] with k hk
      exact mul_le_mul_of_nonneg_left hk (by positivity)
    exact ⟨N_s, w_s, hNs_β, fun k i => hw0 _ i, hΔ_lim, hprod_lim⟩
  constructor
  · -- Existence + (7.87)
    intro ν hνp hνs C hC hν4
    obtain ⟨N_s, w_s, hNs_β, hw_nn, hw_Δ, hw_err⟩ := hseq_approx hνs hC hν4
    let θ : ℕ → Measure ℝ := fun k =>
      (Measure.pi fun _ : Fin (N_s k) => weightLaw[β * N_s k]).map
        fun a => (1 + ∑ i : Fin (N_s k), a i * w_s k i)⁻¹
    have hθ_props : ∀ k, IsProbabilityMeasure (θ k) ∧ (θ k) (Icc (0 : ℝ) 1) = 1 ∧
        ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂(θ k) ≤ 1 := fun k => by
      have : IsProbabilityMeasure weightLaw[β * N_s k] :=
        isProbabilityMeasure_map_exp_neg_mul (β * N_s k)
      have hfm : Measurable fun a : Fin (N_s k) → ℝ =>
          (1 + ∑ i : Fin (N_s k), a i * w_s k i)⁻¹ := by fun_prop
      have hprob : IsProbabilityMeasure (θ k) := ⟨by
        rw [Measure.map_apply hfm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have h01 : ∀ᵐ t ∂weightLaw[β * N_s k], t ∈ Icc (0 : ℝ) 1 :=
        (ae_map_exp_neg_mul_mem_Icc (by positivity)).mono fun _ ht =>
          ⟨(exp_pos _).le.trans ht.1, ht.2⟩
      have hsupp : (θ k) (Icc (0 : ℝ) 1) = 1 := by
        rw [Measure.map_apply hfm measurableSet_Icc,
          ← measure_univ (μ := Measure.pi fun _ : Fin (N_s k) => weightLaw[β * N_s k])]
        refine measure_congr ((ae_forall_mem_Icc_pi (ι := Fin (N_s k)) h01).mono fun a ha => ?_)
        simp only [eq_iff_iff, Set.mem_preimage, Set.mem_Icc, Set.mem_univ, iff_true]
        have hs : 0 ≤ ∑ i : Fin (N_s k), a i * w_s k i :=
          sum_nonneg fun i _ => mul_nonneg (ha i).1 (hw_nn k i)
        exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
      have hmom : ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂(θ k) ≤ 1 := by
        have hae : ∀ᵐ x ∂(θ k), x ∈ Icc (0 : ℝ) 1 :=
          ae_iff.2 ((prob_compl_eq_zero_iff measurableSet_Icc).2 hsupp)
        calc ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂(θ k) ≤ ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂(θ k) :=
              lintegral_mono_ae (hae.mono fun x hx => by
                rw [Real.enorm_eq_ofReal hx.1]
                exact (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_one.2 hx.2) (by norm_num)).trans
                  (by simp))
          _ = 1 := by simp
      exact ⟨hprob, hsupp, hmom⟩
    have : ∀ k, IsProbabilityMeasure (θ k) := fun k => (hθ_props k).1
    obtain ⟨φ, Bν, hφ, hBν_prob, -, hBν_closed, hBν_lim⟩ :=
      exists_tendsto_transportCost_edist_sq_subseq (p := 4) (by norm_num) ENNReal.one_ne_top
        θ (fun k => (hθ_props k).2.2)
    refine ⟨Bν, hBν_prob, hBν_closed (Icc 0 1) isClosed_Icc fun k => (hθ_props k).2.1, ?_⟩
    intro N hN w hw0
    let Q := Measure.pi fun _ : Fin N => weightLaw[β * N]
    let target := Q.map fun a => (1 + ∑ k : Fin N, a k * w k)⁻¹
    let c : ℕ → ℝ≥0∞ := fun k =>
      ENNReal.ofReal ((9 / (β ^ 2 * N_s (φ k)) + 16 / (β ^ 4 * (N_s (φ k) : ℝ) ^ 2)) *
            ((N_s (φ k) : ℝ)⁻¹ * ∑ i : Fin (N_s (φ k)), w_s (φ k) i ^ 2) +
          (9 / (β ^ 2 * N) + 16 / (β ^ 4 * (N : ℝ) ^ 2)) * ((N : ℝ)⁻¹ * ∑ i : Fin N, w i ^ 2)) +
      ENNReal.ofReal (8 / β ^ 2) *
        (2 * (transportCost (fun x y : ℝ => edist x y ^ 2) (empiricalMeasure (w_s (φ k))) ν +
          transportCost (fun x y : ℝ => edist x y ^ 2) ν (empiricalMeasure w)))
    let C_lim : ℝ≥0∞ :=
      ENNReal.ofReal ((9 / (β ^ 2 * N) + 16 / (β ^ 4 * (N : ℝ) ^ 2)) *
        ((N : ℝ)⁻¹ * ∑ i : Fin N, w i ^ 2)) +
      ENNReal.ofReal (8 / β ^ 2) *
        (2 * transportCost (fun x y : ℝ => edist x y ^ 2) ν (empiricalMeasure w))
    have hc_lim : Tendsto c atTop (𝓝 C_lim) := by
      have hreal : Tendsto (fun k =>
          (9 / (β ^ 2 * N_s (φ k)) + 16 / (β ^ 4 * (N_s (φ k) : ℝ) ^ 2)) *
            ((N_s (φ k) : ℝ)⁻¹ * ∑ i : Fin (N_s (φ k)), w_s (φ k) i ^ 2) +
          (9 / (β ^ 2 * N) + 16 / (β ^ 4 * (N : ℝ) ^ 2)) * ((N : ℝ)⁻¹ * ∑ i : Fin N, w i ^ 2))
          atTop (𝓝 ((9 / (β ^ 2 * N) + 16 / (β ^ 4 * (N : ℝ) ^ 2)) *
            ((N : ℝ)⁻¹ * ∑ i : Fin N, w i ^ 2))) := by
        simpa only [Function.comp_apply, zero_add] using
          (hw_err.comp hφ.tendsto_atTop).add (tendsto_const_nhds (x :=
            (9 / (β ^ 2 * N) + 16 / (β ^ 4 * (N : ℝ) ^ 2)) * ((N : ℝ)⁻¹ * ∑ i : Fin N, w i ^ 2)))
      have hΔ1 := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞))
        ((hw_Δ.comp hφ.tendsto_atTop).add
          (tendsto_const_nhds (x := transportCost (fun x y : ℝ => edist x y ^ 2) ν
            (empiricalMeasure w))))
        (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
      have hΔ2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (8 / β ^ 2)) hΔ1
        (Or.inr ENNReal.ofReal_ne_top)
      simpa only [Function.comp_apply, zero_add] using (ENNReal.tendsto_ofReal hreal).add hΔ2
    have hle_c : ∀ k, transportCost (fun x y : ℝ => edist x y ^ 2) (θ (φ k)) target ≤ c k :=
      fun k => by
      have h1 := transportCost_edist_sq_inv_one_add_scaling_le hβ0 hβ2 (hNs_β (φ k)) hN
        (hw_nn (φ k)) hw0
      refine h1.trans ?_
      dsimp only [c]
      refine add_le_add (ENNReal.ofReal_le_ofReal ?_) ?_
      · have hw_nn_sq : 0 ≤ (N_s (φ k) : ℝ)⁻¹ * ∑ i : Fin (N_s (φ k)), w_s (φ k) i ^ 2 :=
          mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
        have hcoef : 9 / (2 * β ^ 2 * N_s (φ k)) + 8 / (β ^ 4 * (N_s (φ k) : ℝ) ^ 2) ≤
            9 / (β ^ 2 * N_s (φ k)) + 16 / (β ^ 4 * (N_s (φ k) : ℝ) ^ 2) := by
          have ha : 9 / (2 * β ^ 2 * N_s (φ k)) ≤ 9 / (β ^ 2 * N_s (φ k)) := by
            have h1 : (0 : ℝ) < β ^ 2 * N_s (φ k) := by
              have : 0 < (N_s (φ k) : ℝ) := by
                by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hβ0.le h, hNs_β (φ k)]
              positivity
            rw [show 2 * β ^ 2 * N_s (φ k) = 2 * (β ^ 2 * N_s (φ k)) by ring]
            exact div_le_div_of_nonneg_left (by norm_num) h1 (by linarith)
          have hb : 8 / (β ^ 4 * (N_s (φ k) : ℝ) ^ 2) ≤ 16 / (β ^ 4 * (N_s (φ k) : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right (by norm_num) (by positivity)
          linarith
        have := mul_le_mul_of_nonneg_right hcoef hw_nn_sq
        linarith
      · gcongr
        exact transportCost_edist_sq_le_two_mul_add (empiricalMeasure (w_s (φ k))) ν
          (empiricalMeasure w)
    have hlim := transportCost_edist_sq_le_two_mul_of_tendsto hBν_lim hc_lim
      (Eventually.of_forall hle_c)
    refine hlim.trans (le_of_eq ?_)
    dsimp only [C_lim]
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
    rw [mul_add, h2, ← ENNReal.ofReal_mul zero_le_two]
    congr 1
    · congr 1; ring
    · rw [← mul_assoc, ← mul_assoc,
        mul_comm (ENNReal.ofReal 2) (ENNReal.ofReal (8 / β ^ 2)),
        mul_assoc (ENNReal.ofReal (8 / β ^ 2)), ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 8 / β ^ 2)]
      congr 2; ring
  · -- Lipschitz bound (7.88)
    intro ν ν' Bν Bν' hνp hν'p hBνp hBν'p hνs ⟨C, hC, hν4⟩ hBν hBν'
    obtain ⟨N_s, w_s, hNs_β, hw_nn, hw_Δ, hw_err⟩ := hseq_approx hνs hC hν4
    let θ : ℕ → Measure ℝ := fun k =>
      (Measure.pi fun _ : Fin (N_s k) => weightLaw[β * N_s k]).map
        fun a => (1 + ∑ i : Fin (N_s k), a i * w_s k i)⁻¹
    have : ∀ k, IsProbabilityMeasure (θ k) := fun k => by
      have : IsProbabilityMeasure weightLaw[β * N_s k] :=
        isProbabilityMeasure_map_exp_neg_mul (β * N_s k)
      exact ⟨by
        rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have h2err : Tendsto (fun k => (18 / (β ^ 2 * N_s k) + 32 / (β ^ 4 * (N_s k : ℝ) ^ 2)) *
        ((N_s k : ℝ)⁻¹ * ∑ i : Fin (N_s k), w_s k i ^ 2)) atTop (𝓝 0) := by
      have h := hw_err.const_mul 2
      simpa only [mul_zero] using h.congr fun k => by ring
    have hθ_Bν : Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2) (θ k) Bν)
        atTop (𝓝 0) := by
      have hsymm : ∀ k, transportCost (fun x y : ℝ => edist x y ^ 2) (θ k) Bν =
          transportCost (fun x y : ℝ => edist x y ^ 2) Bν (θ k) := fun k => by
        rw [transportCost_swap]; simp_rw [edist_comm]
      simp_rw [hsymm]
      have hΔ' : Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2) ν
          (empiricalMeasure (w_s k))) atTop (𝓝 0) :=
        hw_Δ.congr fun k => by rw [transportCost_swap]; simp_rw [edist_comm]
      have hrhs : Tendsto (fun k =>
          ENNReal.ofReal ((18 / (β ^ 2 * N_s k) + 32 / (β ^ 4 * (N_s k : ℝ) ^ 2)) *
            ((N_s k : ℝ)⁻¹ * ∑ i : Fin (N_s k), w_s k i ^ 2)) +
          ENNReal.ofReal (32 / β ^ 2) *
            transportCost (fun x y : ℝ => edist x y ^ 2) ν (empiricalMeasure (w_s k)))
          atTop (𝓝 0) := by
        have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (32 / β ^ 2)) hΔ'
          (Or.inr ENNReal.ofReal_ne_top)
        simpa using (ENNReal.tendsto_ofReal h2err).add h1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs (fun _ => zero_le)
        fun k => hBν (hNs_β k) (hw_nn k)
    let c : ℕ → ℝ≥0∞ := fun k =>
      ENNReal.ofReal ((18 / (β ^ 2 * N_s k) + 32 / (β ^ 4 * (N_s k : ℝ) ^ 2)) *
        ((N_s k : ℝ)⁻¹ * ∑ i : Fin (N_s k), w_s k i ^ 2)) +
      ENNReal.ofReal (32 / β ^ 2) *
        (2 * (transportCost (fun x y : ℝ => edist x y ^ 2) ν' ν +
          transportCost (fun x y : ℝ => edist x y ^ 2) ν (empiricalMeasure (w_s k))))
    let C_lim : ℝ≥0∞ := ENNReal.ofReal (32 / β ^ 2) *
      (2 * transportCost (fun x y : ℝ => edist x y ^ 2) ν ν')
    have hc_lim : Tendsto c atTop (𝓝 C_lim) := by
      have hΔ' : Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2) ν
          (empiricalMeasure (w_s k))) atTop (𝓝 0) :=
        hw_Δ.congr fun k => by rw [transportCost_swap]; simp_rw [edist_comm]
      have hsymm : transportCost (fun x y : ℝ => edist x y ^ 2) ν' ν =
          transportCost (fun x y : ℝ => edist x y ^ 2) ν ν' := by
        rw [transportCost_swap]; simp_rw [edist_comm]
      have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (32 / β ^ 2))
        (ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞))
          ((tendsto_const_nhds (x := transportCost (fun x y : ℝ => edist x y ^ 2) ν' ν)).add hΔ')
          (Or.inr (ENNReal.ofNat_ne_top (n := 2))))
        (Or.inr ENNReal.ofReal_ne_top)
      simpa only [c, C_lim, hsymm, add_zero, ENNReal.ofReal_zero, zero_add] using
        (ENNReal.tendsto_ofReal h2err).add h1
    have hle_c : ∀ k, transportCost (fun x y : ℝ => edist x y ^ 2) (θ k) Bν' ≤ c k := fun k => by
      have hsymm : transportCost (fun x y : ℝ => edist x y ^ 2) (θ k) Bν' =
          transportCost (fun x y : ℝ => edist x y ^ 2) Bν' (θ k) := by
        rw [transportCost_swap]; simp_rw [edist_comm]
      rw [hsymm]
      refine (hBν' (hNs_β k) (hw_nn k)).trans ?_
      dsimp only [c]
      gcongr
      exact transportCost_edist_sq_le_two_mul_add ν' ν (empiricalMeasure (w_s k))
    have hlim := transportCost_edist_sq_le_two_mul_of_tendsto hθ_Bν hc_lim
      (Eventually.of_forall hle_c)
    refine hlim.trans (le_of_eq ?_)
    dsimp only [C_lim]
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
    rw [h2, ← mul_assoc, ← mul_assoc,
      mul_comm (ENNReal.ofReal 2) (ENNReal.ofReal (32 / β ^ 2)),
      mul_assoc (ENNReal.ofReal (32 / β ^ 2)), ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 32 / β ^ 2)]
    congr 2; ring

end ColumnRatioLimitLaw

end SpinGlasses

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
import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.EmpiricalConcentration
import Mathlib.Algebra.Order.Chebyshev
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostEmbedding
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostEmpirical
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostPartition
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostQuadratic
import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg

/-!
# Cavity operators A and B for the assignment problem (Talagrand, Section 7.6)

We formalize Propositions 7.6.2 and 7.6.5 of Talagrand's *Mean Field Models for Spin Glasses*
(Volume I) using the sampling-operator approach (gate G4 of the Chapter 7 plan):

* **Operator `A` (Proposition 7.6.2, `exists_isRowRatioLimitLaw`):** Let `α > 0`, `α₀ > 0`,
  `κ ≥ 1 + α` and `0 < β ≤ α₀ / 160`. For every probability measure `μ` on `[0, 1]` with
  `∫ x dμ ≥ α₀ / 4` there is a probability measure `A(μ)` on `[0, ∞)`, with finite fourth moment,
  that satisfies (7.82) for every finite family `u : Fin M → [0, 1]` with `N ≤ M ≤ κ N`,
  `β N ≥ 1` and `M⁻¹ ∑ u ≥ α₀ / 4`. It is unique and does not depend on the constants in (7.82)
  (`IsRowRatioLimitLaw.eq`). Moreover (7.83) holds
  (`transportCost_edist_sq_le_of_isRowRatioLimitLaw`):
  `Δ(A(μ), A(μ')) ≤ 2 L₁ β² (∫ x dμ - ∫ x dμ')² + 4 L₂ β³ Δ(μ, μ')`.
* **Operator `B` (Proposition 7.6.5, `exists_isColumnRatioLimitLaw`):** Let `0 < β ≤ 2`. For every
  probability measure `ν` on `[0, ∞)` with finite second moment there is a probability measure
  `B(ν)` on `[0, 1]` that satisfies (7.87) for every finite family `w : Fin N → [0, ∞)` with
  `β N ≥ 1`. It is unique (`IsColumnRatioLimitLaw.eq`), and (7.88) holds
  (`transportCost_edist_sq_le_of_isColumnRatioLimitLaw`): `Δ(B(ν), B(ν')) ≤ (128 / β²) Δ(ν, ν')`.
* Every image `ν = A(μ)` has a finite second moment
  (`lintegral_enorm_sq_lt_top_of_isRowRatioLimitLaw`), so `B` can always be applied to it.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 7.6,
  Propositions 7.6.2 and 7.6.5.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal SpinGlasses.Assignment

namespace SpinGlasses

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

/-! ### Facts about the quadratic transport cost and `ENNReal` -/

/-- Moving a factor `2` inside `ENNReal.ofReal`. -/
private lemma two_mul_ofReal_add_ofReal_mul_two_mul (a b : ℝ) (x : ℝ≥0∞) :
    2 * (ENNReal.ofReal a + ENNReal.ofReal b * (2 * x)) =
      ENNReal.ofReal (2 * a) + ENNReal.ofReal (4 * b) * x := by
  have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_four, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_ofNat, h4]
  ring

/-- The law of `(1 + S)⁻¹` is carried by `[0, 1]` when `S ≥ 0` almost surely. -/
theorem measure_map_inv_one_add_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Ω → ℝ} (hS : AEMeasurable S P) (h0 : ∀ᵐ ω ∂P, 0 ≤ S ω) :
    (P.map fun ω => (1 + S ω)⁻¹) (Icc (0 : ℝ) 1) = 1 := by
  have hm : AEMeasurable (fun ω => (1 + S ω)⁻¹) P := (hS.const_add 1).inv
  refine (mem_ae_iff_prob_eq_one measurableSet_Icc).1
    ((ae_map_iff hm measurableSet_Icc).2 (h0.mono fun ω hω => ?_))
  exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩

/-! ### Limits of sampling laws in the quadratic transport cost -/

/-- The error term of (7.82) and (7.87) converges when its two parts converge. -/
private theorem tendsto_ofReal_add_ofReal_mul {f : ℕ → ℝ} {g : ℕ → ℝ≥0∞} {a : ℝ} {b : ℝ≥0∞}
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b)) (c : ℝ) :
    Tendsto (fun k => ENNReal.ofReal (f k) + ENNReal.ofReal c * g k) atTop
      (𝓝 (ENNReal.ofReal a + ENNReal.ofReal c * b)) :=
  (ENNReal.tendsto_ofReal hf).add (ENNReal.Tendsto.const_mul hg (Or.inr ENNReal.ofReal_ne_top))

/-- If `Δ(A, θ k) ≤ f k + c Δ(μ, η k)` with `f k → 0` and `η k → μ`, then `θ k → A`. -/
private theorem tendsto_transportCost_of_approx {θ η : ℕ → Measure ℝ} {μ A : Measure ℝ}
    {f : ℕ → ℝ} {c : ℝ} (hf : Tendsto f atTop (𝓝 0))
    (hη : Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2) (η k) μ) atTop (𝓝 0))
    (h : ∀ k, transportCost (fun x y : ℝ => edist x y ^ 2) A (θ k) ≤
      ENNReal.ofReal (f k) + ENNReal.ofReal c *
        transportCost (fun x y : ℝ => edist x y ^ 2) μ (η k)) :
    Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2) (θ k) A) atTop (𝓝 0) := by
  simp_rw [transportCost_edist_sq_comm _ A]
  simp_rw [transportCost_edist_sq_comm _ μ] at hη
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using tendsto_ofReal_add_ofReal_mul hf hη c) (fun _ => zero_le) h

/-- **Comparison of two images by approximation** (the common argument of (7.82), (7.83), (7.87)
and (7.88)). Let `θ k → A` and `η k → μ` in `Δ`, and let `Δ(A', θ k) ≤ f k + c Δ(μ', η k)` with
`f k → a`. Then `Δ(A, A') ≤ 2 a + 4 c Δ(μ, μ')`. -/
private theorem transportCost_le_of_approx {θ η : ℕ → Measure ℝ} {μ μ' A A' : Measure ℝ}
    [∀ k, IsProbabilityMeasure (θ k)] [IsProbabilityMeasure μ] {f : ℕ → ℝ} {a c : ℝ}
    (hθ : Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2) (θ k) A) atTop (𝓝 0))
    (hη : Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2) (η k) μ) atTop (𝓝 0))
    (hf : Tendsto f atTop (𝓝 a))
    (h : ∀ k, transportCost (fun x y : ℝ => edist x y ^ 2) A' (θ k) ≤
      ENNReal.ofReal (f k) + ENNReal.ofReal c *
        transportCost (fun x y : ℝ => edist x y ^ 2) μ' (η k)) :
    transportCost (fun x y : ℝ => edist x y ^ 2) A A' ≤
      ENNReal.ofReal (2 * a) + ENNReal.ofReal (4 * c) *
        transportCost (fun x y : ℝ => edist x y ^ 2) μ μ' := by
  simp_rw [transportCost_edist_sq_comm _ μ] at hη
  have hg := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞))
    (hη.const_add (transportCost (fun x y : ℝ => edist x y ^ 2) μ' μ))
    (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
  rw [add_zero] at hg
  refine (transportCost_edist_sq_le_two_mul_of_tendsto hθ (tendsto_ofReal_add_ofReal_mul hf hg c)
    (Eventually.of_forall fun k => ?_)).trans_eq ?_
  · rw [transportCost_edist_sq_comm]
    refine (h k).trans ?_
    gcongr
    exact transportCost_edist_sq_le_two_mul_add μ' μ (η k)
  · rw [two_mul_ofReal_add_ofReal_mul_two_mul, transportCost_edist_sq_comm μ']

/-! ### Section 1: The row-ratio limit law, operator `A` (Talagrand, Proposition 7.6.2) -/

section RowRatioLimitLaw

/-- **Fourth moment of the inverse of a random weighted sum.** For `γ ≥ 1` and coefficients
`u ∈ [0, 1]` with `16 γ ≤ s ≤ ∑ u`, the fourth moment of `(∑ₗ a(ℓ) u(ℓ))⁻¹`, for i.i.d. weights
`a(ℓ) = exp (-γ X_ℓ)`, is at most `2 (2 e γ / s)⁴`. This is the case `q = 4` of Lemma 7.4.8. -/
theorem lintegral_enorm_inv_sum_pow_four_le {ι : Type*} [Fintype ι] {γ s : ℝ} (hγ : 1 ≤ γ)
    {u : ι → ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hus : s ≤ ∑ l, u l) (hs : 16 * γ ≤ s) :
    ∫⁻ a, ‖(∑ l, a l * u l)⁻¹‖ₑ ^ (4 : ℝ) ∂(Measure.pi fun _ : ι => weightLaw[γ]) ≤
      ENNReal.ofReal (2 * (2 * exp 1 * γ / s) ^ 4) := by
  have hγ0 : 0 < γ := one_pos.trans_le hγ
  have h01 : ∀ᵐ t ∂weightLaw[γ], t ∈ Icc (0 : ℝ) 1 :=
    (ae_map_exp_neg_mul hγ0.le).mono fun _ ht => Ioc_subset_Icc_self ht
  have hθs : 2 * (4 : ℝ) ≤ (2 * γ)⁻¹ * s := by
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨hpos, hint, hle⟩ := integral_rpow_neg_sum_mul_pi_le h01
    (by positivity : (0 : ℝ) ≤ (2 * γ)⁻¹)
    (fun t ht => integral_exp_neg_mul_map_exp_neg_mul_le hγ ht) hu0 hu1 hus four_pos hθs
  have hrew : ∀ᵐ a ∂(Measure.pi fun _ : ι => weightLaw[γ]),
      ‖(∑ l, a l * u l)⁻¹‖ₑ ^ (4 : ℝ) = ENNReal.ofReal ((∑ l, u l * a l) ^ (-4 : ℝ)) := by
    filter_upwards [hpos] with a ha
    simp_rw [mul_comm (a _)]
    rw [Real.enorm_eq_ofReal (inv_nonneg.2 ha.le),
      ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 ha.le) zero_le_four, inv_rpow ha.le,
      rpow_neg ha.le]
  rw [lintegral_congr_ae hrew,
    ← ofReal_integral_eq_lintegral_ofReal hint (hpos.mono fun a ha => rpow_nonneg ha.le _)]
  refine ENNReal.ofReal_le_ofReal (hle.trans_eq ?_)
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]
  congr 2
  field_simp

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
  have hN0 : 0 < (N : ℝ) :=
    (mul_pos_iff_of_pos_left hβ0).1 (one_pos.trans_le hN)
  have hMpos : 0 < M := (Nat.cast_pos.1 hN0).trans_le hNM
  have hM0 : 0 < (M : ℝ) := Nat.cast_pos.2 hMpos
  have hNM_r : (N : ℝ) ≤ M := Nat.cast_le.2 hNM
  have hfm : Measurable fun a : Fin M → ℝ => (∑ l : Fin M, a l * u l)⁻¹ := by fun_prop
  have hprob : IsProbabilityMeasure law := inferInstance
  have h01 : ∀ᵐ t ∂weightLaw[β * N], t ∈ Icc (0 : ℝ) 1 :=
    (ae_map_exp_neg_mul (by positivity)).mono fun _ ht => Ioc_subset_Icc_self ht
  have hbox_Q := ae_forall_mem_Icc_pi (ι := Fin M) h01
  have hsupp : law (Ici (0 : ℝ)) = 1 := by
    rw [Measure.map_apply hfm measurableSet_Ici, ← measure_univ (μ := Q)]
    refine measure_congr ?_
    filter_upwards [hbox_Q] with a ha
    simp only [eq_iff_iff, Set.mem_preimage, Set.mem_Ici, Set.mem_univ, iff_true]
    exact inv_nonneg.2 (sum_nonneg fun l _ => mul_nonneg (ha l).1 (hu0 l))
  -- Fourth-moment bound from Lemma 7.4.8
  have hsum_u : α * N / 8 ≤ ∑ l : Fin M, u l := by
    have h1 : (M : ℝ) * (α / 4) ≤ ∑ l : Fin M, u l := by
      have := mul_le_mul_of_nonneg_left hmean hM0.le
      rwa [mul_inv_cancel_left₀ hM0.ne'] at this
    nlinarith
  have hmom : ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂law ≤ ENNReal.ofReal (2 * (16 * exp 1 / α * β) ^ 4) := by
    rw [lintegral_map (continuous_enorm.measurable.pow_const 4) hfm]
    refine (lintegral_enorm_inv_sum_pow_four_le hN hu0 hu1 hsum_u (by nlinarith)).trans_eq ?_
    congr 3
    field_simp; ring
  exact ⟨hprob, hsupp, hmom⟩

/-- A probability measure on a bounded interval has an integrable first moment. -/
theorem integrable_id_of_measure_Icc {θ : Measure ℝ} [IsProbabilityMeasure θ] {a b : ℝ}
    (hθ : θ (Icc a b) = 1) : Integrable (fun x : ℝ => x) θ :=
  Integrable.of_mem_Icc a b measurable_id.aemeasurable
    ((mem_ae_iff_prob_eq_one measurableSet_Icc).2 hθ)

/-- **Raising the mean of a family in `[0, 1]`.** A family `w` in `[0, 1]` with mean `m` can be
changed to a family in `[0, 1]` with mean `max m c`, at quadratic cost at most `max m c - m`. The
new family is `w + t (1 - w)` for a suitable `t ∈ [0, 1]`. -/
private theorem exists_mean_eq_max_and_transportCost_le {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ}
    (hw : ∀ i, w i ∈ Icc (0 : ℝ) 1) {c : ℝ} (hc : c ≤ 1) :
    ∃ u : Fin n → ℝ, (∀ i, u i ∈ Icc (0 : ℝ) 1) ∧
      (n : ℝ)⁻¹ * ∑ i, u i = max ((n : ℝ)⁻¹ * ∑ i, w i) c ∧
      transportCost (fun x y : ℝ => edist x y ^ 2) (empiricalMeasure u) (empiricalMeasure w) ≤
        ENNReal.ofReal (max ((n : ℝ)⁻¹ * ∑ i, w i) c - (n : ℝ)⁻¹ * ∑ i, w i) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set m : ℝ := (n : ℝ)⁻¹ * ∑ i, w i
  have hm1 : m ≤ 1 := by
    rw [inv_mul_le_iff₀ hn0]
    exact (sum_le_sum fun i _ => (hw i).2).trans_eq (by simp)
  obtain ⟨t, ht0, ht1, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t * (1 - m) = max m c - m := by
    rcases hm1.eq_or_lt with h | h
    · exact ⟨0, le_rfl, zero_le_one, by rw [h, max_eq_left hc]; ring⟩
    · have h1 : 0 < 1 - m := sub_pos.2 h
      exact ⟨(max m c - m) / (1 - m), div_nonneg (sub_nonneg.2 (le_max_left _ _)) h1.le,
        (div_le_one h1).2 (sub_le_sub_right (max_le hm1 hc) m), div_mul_cancel₀ _ h1.ne'⟩
  have hmean : (n : ℝ)⁻¹ * ∑ i, t * (1 - w i) = t * (1 - m) := by
    rw [← mul_sum, sum_sub_distrib]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, m]
    field_simp
  refine ⟨fun i => w i + t * (1 - w i), fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact add_nonneg (hw i).1 (mul_nonneg ht0 (sub_nonneg.2 (hw i).2))
  · linarith [mul_le_of_le_one_left (sub_nonneg.2 (hw i).2) ht1]
  · rw [sum_add_distrib, mul_add, hmean, ht]; ring
  · rw [transportCost_empiricalMeasure_eq_iInf_perm (measurable_edist.pow_const 2), ← ht, ← hmean,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hn0, ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg ht0 (sub_nonneg.2 (hw i).2)]
    refine (iInf_le _ (Equiv.refl _)).trans ?_
    rw [Fintype.card_fin]
    gcongr with i
    have h0 : 0 ≤ t * (1 - w i) := mul_nonneg ht0 (sub_nonneg.2 (hw i).2)
    have h1 : t * (1 - w i) ≤ 1 := by nlinarith [(hw i).1, (hw i).2]
    rw [Real.edist_sq_eq_ofReal, Equiv.refl_apply, add_sub_cancel_left]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-- Sizes `N k → ∞` and `M k = ⌊N k (1 + α)⌋` that satisfy the conditions of (7.82). -/
private theorem exists_sizes_rowRatio {α κ β : ℝ} (hα : 0 < α) (hκ : 1 + α ≤ κ) (hβ0 : 0 < β) :
    ∃ N M : ℕ → ℕ, (∀ k, 1 ≤ β * N k) ∧ (∀ k, N k ≤ M k + 1) ∧
      (∀ k, ((M k + 1 : ℕ) : ℝ) ≤ κ * N k) ∧ Tendsto (fun k => (1 : ℝ) / N k) atTop (𝓝 0) ∧
      Tendsto (fun k => |((M k + 1 : ℕ) : ℝ) / N k - (1 + α)|) atTop (𝓝 0) ∧
      Tendsto M atTop atTop := by
  have hN_top : Tendsto (fun k => ((k + (⌈1 / β⌉₊ + 1) : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat _)
  set N : ℕ → ℕ := fun k => k + (⌈1 / β⌉₊ + 1)
  have hN : ∀ k, N k ≤ ⌊(N k : ℝ) * (1 + α)⌋₊ := fun k =>
    Nat.le_floor (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith))
  have hM : ∀ k, ⌊(N k : ℝ) * (1 + α)⌋₊ - 1 + 1 = ⌊(N k : ℝ) * (1 + α)⌋₊ := fun k =>
    Nat.sub_add_cancel ((Nat.succ_pos _).trans_le (hN k))
  refine ⟨N, fun k => ⌊(N k : ℝ) * (1 + α)⌋₊ - 1, fun k => ?_, fun k => (hN k).trans_eq (hM k).symm,
    fun k => ?_, tendsto_const_nhds.div_atTop hN_top, ?_, ?_⟩
  · have h : 1 / β ≤ N k := (Nat.le_ceil _).trans (Nat.cast_le.2 (by dsimp only [N]; omega))
    rwa [div_le_iff₀' hβ0] at h
  · rw [hM k, mul_comm κ]
    exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_left hκ (Nat.cast_nonneg _))
  · have h := ((tendsto_nat_floor_mul_div_atTop (by positivity : (0 : ℝ) ≤ 1 + α)).comp
      hN_top).sub_const (1 + α)
    simp only [hM]
    simpa only [Function.comp_apply, mul_comm (1 + α), sub_self, abs_zero] using h.abs
  · exact tendsto_atTop_mono (fun k => Nat.sub_le_sub_right (hN k) 1)
      (tendsto_atTop_mono (fun k => by dsimp only [N, id]; omega) tendsto_id)

/-- Given a probability measure `μ` on `[0, 1]` with `∫ x dμ ≥ α₀ / 4`, constructs a sequence
`(N_s k, M_s k, u_s k)` with `N_s k → ∞`, `β N_s k ≥ 1`,
`N_s k ≤ M_s k = ⌊N_s k (1 + α)⌋ ≤ κ N_s k`, `u_s k ∈ [0, 1]`,
`M_s k⁻¹ ∑ u_s k ≥ α₀ / 4`, `Δ(empiricalMeasure (u_s k), μ) → 0`, and
`M_s k⁻¹ ∑ u_s k → ∫ x dμ`. -/
private theorem exists_empirical_approx_rowRatio_seq
    {α α₀ κ β : ℝ} (hα : 0 < α) (hκ : 1 + α ≤ κ) (hβ0 : 0 < β)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_supp : μ (Icc (0 : ℝ) 1) = 1) (hμ_mean : α₀ / 4 ≤ ∫ x, x ∂μ) :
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
  obtain ⟨w, hw_box, hw_Δ, hw_mean⟩ := exists_empirical_approx_Icc hμ_supp
  obtain ⟨N, M, hNβ, hNM, hMκ, hN_inv, hMN, hM_top⟩ := exists_sizes_rowRatio hα hκ hβ0
  have hc1 : α₀ / 4 ≤ 1 := by
    have hμ_ae : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 :=
      (mem_ae_iff_prob_eq_one measurableSet_Icc).2 hμ_supp
    refine hμ_mean.trans ((integral_mono_ae (integrable_id_of_measure_Icc hμ_supp)
      (integrable_const (1 : ℝ)) (hμ_ae.mono fun _ h => h.2)).trans_eq (by simp))
  choose u hu_box hu_mean hu_Δ using fun k =>
    exists_mean_eq_max_and_transportCost_le (Nat.succ_pos (M k)) (hw_box (M k)) hc1
  -- The means of `u` tend to `max (∫ x dμ) (α₀ / 4) = ∫ x dμ`, so the added cost tends to `0`.
  have hm := hw_mean.comp hM_top
  have hmax : Tendsto (fun k => max (((M k + 1 : ℕ) : ℝ)⁻¹ * ∑ i, w (M k) i) (α₀ / 4)) atTop
      (𝓝 (∫ x, x ∂μ)) := by
    simpa only [max_eq_left hμ_mean, Function.comp_apply] using
      hm.max (tendsto_const_nhds (x := α₀ / 4))
  have hcost : Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2)
      (empiricalMeasure (u k)) (empiricalMeasure (w (M k)))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.tendsto_ofReal (hmax.sub hm)) (fun _ => zero_le) hu_Δ
  refine ⟨N, fun k => M k + 1, u, hNβ, hNM, hMκ, hN_inv, hMN, hu_box,
    fun k => (le_max_right _ _).trans_eq (hu_mean k).symm, ?_, hmax.congr fun k => (hu_mean k).symm⟩
  have hsum := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞)) (hcost.add (hw_Δ.comp hM_top))
    (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
  rw [add_zero, mul_zero] at hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun k => transportCost_edist_sq_le_two_mul_add _ (empiricalMeasure (w (M k))) _

/-- **Lipschitz bound (7.83) for the operator `A`** (the second part of Proposition 7.6.2), for
any constants `K₁`, `L₁`, `L₂` in (7.82). The second measure `μ'` needs no condition. -/
theorem transportCost_edist_sq_le_of_isRowRatioLimitLaw
    {α α₀ κ β K₁ L₁ L₂ : ℝ} (hα : 0 < α) (hκ : 1 + α ≤ κ)
    (hβ0 : 0 < β) {μ μ' Aμ Aμ' : Measure ℝ} [IsProbabilityMeasure μ]
    (hμs : μ (Icc (0 : ℝ) 1) = 1) (hμm : α₀ / 4 ≤ ∫ x, x ∂μ)
    (hAμ : IsRowRatioLimitLaw α α₀ κ β K₁ L₁ L₂ μ Aμ)
    (hAμ' : IsRowRatioLimitLaw α α₀ κ β K₁ L₁ L₂ μ' Aμ') :
    transportCost (fun x y : ℝ => edist x y ^ 2) Aμ Aμ' ≤
      ENNReal.ofReal (2 * L₁ * β ^ 2 * (∫ x, x ∂μ - ∫ x, x ∂μ') ^ 2) +
      ENNReal.ofReal (4 * L₂ * β ^ 3) *
        transportCost (fun x y : ℝ => edist x y ^ 2) μ μ' := by
  obtain ⟨N_s, M_s, u_s, hNs_β, hNsM, hMsκ, hNs_inv, hMs_ratio, hu_box, hu_mean, hu_Δ, hu_m⟩ :=
    exists_empirical_approx_rowRatio_seq hα hκ hβ0 hμs hμm
  let θ : ℕ → Measure ℝ := fun k =>
    (Measure.pi fun _ : Fin (M_s k) => weightLaw[β * N_s k]).map
      fun a => (∑ l : Fin (M_s k), a l * u_s k l)⁻¹
  have : ∀ k, IsProbabilityMeasure (θ k) := fun k => inferInstance
  have herr : ∀ m : ℝ, Tendsto (fun k =>
      K₁ * (1 / (N_s k : ℝ) + |(M_s k : ℝ) / N_s k - (1 + α)|) +
        L₁ * β ^ 2 * (m - (M_s k : ℝ)⁻¹ * ∑ l, u_s k l) ^ 2) atTop
      (𝓝 (L₁ * β ^ 2 * (m - ∫ x, x ∂μ) ^ 2)) := fun m => by
    simpa using ((hNs_inv.add hMs_ratio).const_mul K₁).add
      (((tendsto_const_nhds (x := m)).sub hu_m).pow 2 |>.const_mul (L₁ * β ^ 2))
  have hA := fun {ρ Aρ : Measure ℝ} (h : IsRowRatioLimitLaw α α₀ κ β K₁ L₁ L₂ ρ Aρ) (k : ℕ) =>
    h (hNs_β k) (hNsM k) (hMsκ k) (fun l => (hu_box k l).1) (fun l => (hu_box k l).2) (hu_mean k)
  refine (transportCost_le_of_approx (θ := θ) (tendsto_transportCost_of_approx
    (by simpa using herr (∫ x, x ∂μ)) hu_Δ (hA hAμ)) hu_Δ (herr _) (hA hAμ')).trans_eq ?_
  rw [sub_sq_comm]
  congr 2 <;> ring_nf

/-- **Talagrand, Proposition 7.6.2 (existence, uniqueness, approximation (7.82), and Lipschitz
bound (7.83) for the operator `A`, the row-ratio limit law).**
Given `α > 0`, `α₀ > 0` and `κ ≥ 1 + α`, there exist constants `K₁, L₁, L₂, C₄ ≥ 0` depending
only on `α₀` and `κ` such that for every `0 < β ≤ α₀ / 160` and every probability measure `μ` on
`[0, 1]` with `∫ x dμ ≥ α₀ / 4`, there exists a probability measure `Aμ` on `[0, ∞)` (with fourth
moment at most `C₄`; unique by `IsRowRatioLimitLaw.eq`) such that for every `N, M` with
`N ≤ M ≤ κ N`, `β N ≥ 1`, and `u : Fin M → [0, 1]`
with `M⁻¹ ∑ u ≥ α₀ / 4`,
```
Δ(Aμ, L((∑ a_N u)⁻¹)) ≤ ENNReal.ofReal (K₁ * (1 / N + |M / N - (1 + α)|)
    + L₁ * β^2 * (∫ x dμ - M⁻¹ ∑ u)^2)
  + ENNReal.ofReal (L₂ * β^3) * Δ(μ, empiricalMeasure u).
```
Moreover, if `μ'` is another probability measure on `[0, 1]` with `∫ x dμ' ≥ α₀ / 4` and `Aμ'`
satisfies the same property for `μ'`, then (7.83) holds:
```
Δ(Aμ, Aμ') ≤ ENNReal.ofReal (2 * L₁ * β^2 * (∫ x dμ - ∫ x dμ')^2)
  + ENNReal.ofReal (4 * L₂ * β^3) * Δ(μ, μ').
```
Here we include the missing hypotheses `β N ≥ 1`, `N ≤ M ≤ κ N`, and `∫ x dμ ≥ α₀ / 4`
(finding F7), and `β ≤ α₀ / 160` (finding F9). -/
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
  refine ⟨2 * K₀, 2 * L₀₁, 4 * L₀₂, 2 * (exp 1 / 10) ^ 4, by positivity, by positivity,
    by positivity, by positivity, fun {β} hβ0 hβ => ⟨fun {μ} _ hμ_supp hμ_mean => ?_,
    fun hμs hμm _ _ hAμ hAμ' =>
      transportCost_edist_sq_le_of_isRowRatioLimitLaw hα hκ hβ0 hμs hμm hAμ hAμ'⟩⟩
  have hβ_bound : 2 * (16 * exp 1 / α₀ * β) ^ 4 ≤ 2 * (exp 1 / 10) ^ 4 := by
    have h1 : 16 * exp 1 / α₀ * β ≤ exp 1 / 10 :=
      (mul_le_mul_of_nonneg_left hβ (by positivity)).trans_eq (by field_simp; ring)
    gcongr
  obtain ⟨N_s, M_s, u_s, hNs_β, hNsM, hMsκ, hNs_inv, hMs_ratio, hu_box, hu_mean, hu_Δ, hu_m⟩ :=
    exists_empirical_approx_rowRatio_seq hα hκ hβ0 hμ_supp hμ_mean
  have hθ_props := fun k => lintegral_enorm_pow_four_map_inv_sum_le hα₀ hβ0 hβ
    (hNs_β k) (hNsM k) (fun l => (hu_box k l).1) (fun l => (hu_box k l).2) (hu_mean k)
  let θ : ℕ → Measure ℝ := fun k =>
    (Measure.pi fun _ : Fin (M_s k) => weightLaw[β * N_s k]).map
      fun a => (∑ l : Fin (M_s k), a l * u_s k l)⁻¹
  have : ∀ k, IsProbabilityMeasure (θ k) := fun k => (hθ_props k).1
  obtain ⟨φ, Aμ, hφ, hAμ_prob, hAμ_mom, hAμ_closed, hAμ_lim⟩ :=
    exists_tendsto_transportCost_edist_sq_subseq (p := 4) (by norm_num) ENNReal.ofReal_ne_top
      θ (fun k => (hθ_props k).2.2.trans (ENNReal.ofReal_le_ofReal hβ_bound))
  refine ⟨Aμ, hAμ_prob, hAμ_closed (Ici 0) isClosed_Ici fun k => (hθ_props k).2.1, hAμ_mom, ?_⟩
  intro N M hN hNM hMκ u hu0 hu1 hmean
  have hφ' := hφ.tendsto_atTop
  have hratio : Tendsto (fun k => (M_s (φ k) : ℝ) / N_s (φ k)) atTop (𝓝 (1 + α)) :=
    tendsto_iff_norm_sub_tendsto_zero.2 (hMs_ratio.comp hφ')
  have herr : Tendsto (fun k =>
      K₀ * (1 / (N_s (φ k) : ℝ) + 1 / (N : ℝ) + |(M_s (φ k) : ℝ) / N_s (φ k) - (M : ℝ) / N|) +
        L₀₁ * β ^ 2 * ((M_s (φ k) : ℝ)⁻¹ * ∑ l, u_s (φ k) l - (M : ℝ)⁻¹ * ∑ l, u l) ^ 2) atTop
      (𝓝 (K₀ * (1 / (N : ℝ) + |(M : ℝ) / N - (1 + α)|) +
        L₀₁ * β ^ 2 * (∫ x, x ∂μ - (M : ℝ)⁻¹ * ∑ l, u l) ^ 2)) := by
    simpa only [Function.comp_apply, zero_add, abs_sub_comm (1 + α)] using
      ((((hNs_inv.comp hφ').add_const (1 / (N : ℝ))).add
        (hratio.sub_const ((M : ℝ) / N)).abs).const_mul K₀).add
      ((((hu_m.comp hφ').sub_const ((M : ℝ)⁻¹ * ∑ l, u l)).pow 2).const_mul (L₀₁ * β ^ 2))
  refine (transportCost_le_of_approx (θ := fun k => θ (φ k)) (c := L₀₂ * β ^ 3) hAμ_lim
    (hu_Δ.comp hφ') herr fun k => ?_).trans_eq (by congr 2 <;> ring_nf)
  rw [transportCost_edist_sq_comm, transportCost_edist_sq_comm (empiricalMeasure u)]
  exact h761 hβ0 hβ (hNs_β (φ k)) hN (hNsM (φ k)) (hMsκ (φ k)) hNM hMκ
    (fun l => (hu_box (φ k) l).1) (fun l => (hu_box (φ k) l).2) hu0 hu1 (hu_mean (φ k)) hmean

/-- **An image under the operator `A` has a finite second moment.** If `ν = A(μ)` in the sense of
(7.82) for a probability measure `μ` on `[0, 1]`, then `∫ x² dν < ∞`: compare `ν` with the law of
`(∑ₗ a(ℓ))⁻¹`, the case `u = 1`, whose fourth moment is finite. -/
theorem lintegral_enorm_sq_lt_top_of_isRowRatioLimitLaw
    {α α₀ κ β K₁ L₁ L₂ : ℝ} (hα₀ : 0 < α₀) (hα₀4 : α₀ ≤ 4) (hκ : 1 ≤ κ) (hβ0 : 0 < β)
    (hβ : β ≤ α₀ / 160) {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0 : ℝ) 1) = 1) (hA : IsRowRatioLimitLaw α α₀ κ β K₁ L₁ L₂ μ ν) :
    ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν < ⊤ := by
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / β)
  have hN1 : 1 ≤ β * N := (div_le_iff₀' hβ0).1 hN
  have hN0 : (0 : ℝ) < N := (by positivity : 0 < 1 / β).trans_le hN
  have : Nonempty (Fin N) := ⟨⟨0, Nat.cast_pos.1 hN0⟩⟩
  have hmean : α₀ / 4 ≤ (N : ℝ)⁻¹ * ∑ l : Fin N, (1 : Fin N → ℝ) l := by
    simp [hN0.ne']; linarith
  obtain ⟨hlaw_prob, -, hlaw4⟩ := lintegral_enorm_pow_four_map_inv_sum_le hα₀ hβ0 hβ hN1 le_rfl
    (u := 1) zero_le_one le_rfl hmean
  have hνlaw := hA hN1 le_rfl (by nlinarith) (u := (1 : Fin N → ℝ)) zero_le_one le_rfl hmean
  set law : Measure ℝ := (Measure.pi fun _ : Fin N => weightLaw[β * N]).map
    fun a => (∑ l : Fin N, a l * (1 : Fin N → ℝ) l)⁻¹
  have hlaw2 : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂law < ⊤ :=
    lintegral_rpow_lt_top_of_exponent_le zero_le_two (by norm_num)
      (hlaw4.trans_lt ENNReal.ofReal_lt_top)
  have hμ2 := lintegral_enorm_rpow_le_one_of_measure_Icc hμ zero_le_two
  simp only [ENNReal.rpow_two] at hlaw2 hμ2 ⊢
  have hμemp : transportCost (fun x y : ℝ => edist x y ^ 2) μ
      (empiricalMeasure (1 : Fin N → ℝ)) < ⊤ := by
    refine (transportCost_edist_sq_le_two_mul_lintegral_add _ _ 0).trans_lt ?_
    rw [lintegral_edist_sq_empiricalMeasure]
    simp only [edist_zero_right]
    exact ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.2
      ⟨hμ2.trans_lt ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩)
  have hΔ : transportCost (fun x y : ℝ => edist x y ^ 2) ν law < ⊤ :=
    hνlaw.trans_lt (ENNReal.add_lt_top.2
      ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμemp⟩)
  have hν2 := lintegral_edist_sq_le_two_mul_transportCost_add ν law 0
  simp only [edist_zero_right] at hν2
  exact hν2.trans_lt (ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top (by simp) hΔ, ENNReal.mul_lt_top (by simp) hlaw2⟩)

/-- The relation `ν = A(μ)`, that is (7.82), gets weaker when its three constants increase. -/
theorem IsRowRatioLimitLaw.mono {α α₀ κ β K₁ L₁ L₂ K₁' L₁' L₂' : ℝ} {μ ν : Measure ℝ}
    (hβ0 : 0 ≤ β) (hK : K₁ ≤ K₁') (hL₁ : L₁ ≤ L₁') (hL₂ : L₂ ≤ L₂')
    (h : IsRowRatioLimitLaw α α₀ κ β K₁ L₁ L₂ μ ν) :
    IsRowRatioLimitLaw α α₀ κ β K₁' L₁' L₂' μ ν := by
  intro N M hN hNM hMκ u hu0 hu1 hmean
  refine (h hN hNM hMκ hu0 hu1 hmean).trans ?_
  gcongr

/-- **The image under the operator `A` is unique, and it does not depend on the constants
of (7.82).** If `ν = A(μ)` and `ν' = A(μ)` hold with any two triples of constants,
then `ν = ν'`. -/
theorem IsRowRatioLimitLaw.eq {α α₀ κ β K₁ L₁ L₂ K₁' L₁' L₂' : ℝ} (hα : 0 < α)
    (hκ : 1 + α ≤ κ) (hβ0 : 0 < β) {μ ν ν' : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (hμs : μ (Icc (0 : ℝ) 1) = 1) (hμm : α₀ / 4 ≤ ∫ x, x ∂μ)
    (hν : IsRowRatioLimitLaw α α₀ κ β K₁ L₁ L₂ μ ν)
    (hν' : IsRowRatioLimitLaw α α₀ κ β K₁' L₁' L₂' μ ν') : ν = ν' := by
  have hΔμ : transportCost (fun x y : ℝ => edist x y ^ 2) μ μ = 0 :=
    transportCost_self_of_diag _ (by simp) μ
  have hΔ := transportCost_edist_sq_le_of_isRowRatioLimitLaw hα hκ hβ0 hμs hμm
    (hν.mono hβ0.le (le_max_left K₁ K₁') (le_max_left L₁ L₁') (le_max_left L₂ L₂'))
    (hν'.mono hβ0.le (le_max_right K₁ K₁') (le_max_right L₁ L₁') (le_max_right L₂ L₂'))
  rw [hΔμ, sub_self, zero_pow two_ne_zero, mul_zero, mul_zero, ENNReal.ofReal_zero, add_zero,
    nonpos_iff_eq_zero] at hΔ
  exact eq_of_transportCost_edist_sq_eq_zero hΔ

end RowRatioLimitLaw

/-! ### Section 2: The column-ratio limit law, operator `B` (Talagrand, Proposition 7.6.5) -/

section ColumnRatioLimitLaw

/-- **Second moment of a weighted sum of independent copies.** If `D` has mean at most `d₁` in
absolute value and second moment at most `d₂`, and the `x k` are independent of law `ν`, then
`E (∑ D(x k) w k)² ≤ d₂ ∑ w² + d₁² (∑ w)²`. -/
theorem lintegral_sq_sum_comp_mul_le {ι E : Type*} [Fintype ι] [MeasurableSpace E]
    {ν : Measure E} [IsProbabilityMeasure ν] {D : E → ℝ} (hDm : Measurable D) (hD : MemLp D 2 ν)
    {d₁ d₂ : ℝ} (hd₁ : |∫ z, D z ∂ν| ≤ d₁) (hd₂ : ∫ z, D z ^ 2 ∂ν ≤ d₂) (w : ι → ℝ) :
    ∫⁻ x, ENNReal.ofReal ((∑ k, D (x k) * w k) ^ 2) ∂(Measure.pi fun _ : ι => ν) ≤
      ENNReal.ofReal (d₂ * ∑ k, w k ^ 2 + d₁ ^ 2 * (∑ k, w k) ^ 2) := by
  set P := Measure.pi fun _ : ι => ν
  have hmp : ∀ k, MeasurePreserving (fun x : ι → E => x k) P ν :=
    measurePreserving_eval fun _ : ι => ν
  have hL2 : ∀ k, MemLp (fun x : ι → E => D (x k)) 2 P := fun k =>
    hD.comp_measurePreserving (hmp k)
  have hmean : ∀ k, ∫ x, D (x k) ∂P = ∫ z, D z ∂ν := fun k => by
    rw [← (hmp k).map_eq, integral_map (hmp k).measurable.aemeasurable hDm.aestronglyMeasurable]
  have hvar : ∀ k, Var[fun x : ι → E => D (x k); P] ≤ d₂ := fun k => by
    refine (variance_le_expectation_sq (hL2 k).aestronglyMeasurable).trans (le_trans ?_ hd₂)
    rw [← (hmp k).map_eq, integral_map (hmp k).measurable.aemeasurable
      (hDm.pow_const 2).aestronglyMeasurable]
    rfl
  have hind : Pairwise fun k l : ι =>
      IndepFun (fun x : ι → E => D (x k)) (fun x : ι → E => D (x l)) P := fun k l hkl =>
    (iIndepFun_pi (μ := fun _ : ι => ν) (X := fun _ => D) fun _ => hDm.aemeasurable).indepFun hkl
  simp only [mul_comm (D _)]
  have hint : Integrable (fun x : ι → E => (∑ k, w k * D (x k)) ^ 2) P :=
    (memLp_finsetSum (f := fun k (x : ι → E) => w k * D (x k)) univ
      fun k _ => (hL2 k).const_mul (w k)).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((integral_sq_sum_mul_le hind hL2 hmean hvar w).trans ?_)
  have hd₁_sq : (∫ z, D z ∂ν) ^ 2 ≤ d₁ ^ 2 := sq_le_sq.2 (hd₁.trans (le_abs_self d₁))
  gcongr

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
  obtain ⟨ν, Y, Y', Φ, hν, hYm, hY'm, hY0, hY'0, hmp₁, hmp₂, hΦ, -, hD1_le, hD2_int, hD2_le⟩ :=
    exists_coupling_weightLaw_blockRepeat (Fin N) hR hγ
  have hSm : ∀ {Z : (Fin R → ℝ) → ℝ}, Measurable Z →
      Measurable fun x : Fin N → Fin R → ℝ => (1 + ∑ k, Z (x k) * w k)⁻¹ := fun hZ =>
    (measurable_const.add (Finset.measurable_sum _ fun k _ =>
      (hZ.comp (measurable_pi_apply k)).mul_const _)).inv
  refine (transportCost_le_lintegral (P := Measure.pi fun _ : Fin N => ν)
    ⟨(hSm hYm).aemeasurable, map_comp_eq_of_measurePreserving hmp₁
      (g := fun a => (1 + ∑ k, a k * w k)⁻¹) (by fun_prop) fun _ => rfl⟩
    ⟨(hSm hY'm).aemeasurable, map_comp_eq_of_measurePreserving hmp₂
      (g := fun b => (1 + ∑ p, b p * w p.1)⁻¹) (by fun_prop) fun x => by rw [hΦ x w]⟩
    (measurable_edist.pow_const 2)).trans ?_
  -- Both sums are at least `1`, so the inverses differ by at most `∑ |Y (x k) - Y' (x k)| w k`.
  have hpt : ∀ x : Fin N → Fin R → ℝ,
      edist (1 + ∑ k, Y (x k) * w k)⁻¹ (1 + ∑ k, Y' (x k) * w k)⁻¹ ^ 2 ≤
        ENNReal.ofReal ((∑ k, |Y (x k) - Y' (x k)| * w k) ^ 2) := fun x => by
    have h1 : ∀ {Z : (Fin R → ℝ) → ℝ}, 0 ≤ Z → 1 ≤ 1 + ∑ k, Z (x k) * w k := fun hZ =>
      le_add_of_nonneg_right (sum_nonneg fun k _ => mul_nonneg (hZ _) (hw0 k))
    refine (edist_inv_inv_sq_le (one_pos.trans_le (h1 hY0)) (one_pos.trans_le (h1 hY'0))
      (by simpa only [add_sub_add_left_eq_sub] using
        abs_sum_mul_sub_sum_mul_le (fun k => Y (x k)) (fun k => Y' (x k)) hw0)).trans
      (ENNReal.ofReal_le_ofReal (div_le_self (sq_nonneg _) ?_))
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (h1 hY0)) (one_le_pow₀ (h1 hY'0))
  have hDm : Measurable fun z => |Y z - Y' z| := continuous_abs.measurable.comp (hYm.sub hY'm)
  refine (lintegral_mono hpt).trans ((lintegral_sq_sum_comp_mul_le hDm
    ((memLp_two_iff_integrable_sq hDm.aestronglyMeasurable).2 hD2_int)
    ((abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)).trans_le hD1_le) hD2_le w).trans_eq ?_)
  congr 2; ring

/-- The block-repetition bound at scale `β n`, in terms of the mean of `w²`. -/
private theorem transportCost_edist_sq_inv_one_add_blockRepeat_le_mean {β : ℝ} (hβ0 : 0 < β)
    {n R K : ℕ} (hn : 0 < n) (hR : 0 < R) {w : Fin n → ℝ} (hw0 : 0 ≤ w)
    (e : Fin n × Fin R ≃ Fin K) :
    transportCost (fun x y : ℝ => edist x y ^ 2)
        ((Measure.pi fun _ : Fin n => weightLaw[β * n]).map fun a => (1 + ∑ k, a k * w k)⁻¹)
        ((Measure.pi fun _ : Fin K => weightLaw[β * n * R]).map
          fun a => (1 + ∑ k, a k * w (e.symm k).1)⁻¹) ≤
      ENNReal.ofReal ((9 / (4 * β ^ 2 * n) + 4 / (β ^ 4 * n ^ 2)) *
        ((n : ℝ)⁻¹ * ∑ k, w k ^ 2)) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hCS : (∑ k, w k) ^ 2 ≤ n * ∑ k, w k ^ 2 := by
    simpa only [card_univ, Fintype.card_fin] using sq_sum_le_card_mul_sum_sq (s := univ) (f := w)
  have hreidx := map_sum_mul_piCongrLeft e weightLaw[β * n * R]
    (φ := fun x => (1 + x)⁻¹) (by fun_prop) fun k => w (e.symm k).1
  simp only [Equiv.symm_apply_apply] at hreidx
  rw [← hreidx]
  refine (transportCost_edist_sq_inv_one_add_blockRepeat_le hR (by positivity : 0 < β * n)
    hw0).trans (ENNReal.ofReal_le_ofReal ?_)
  calc 9 / (4 * (β * n) ^ 2) * ∑ k, w k ^ 2 + 4 / (β * n) ^ 4 * (∑ k, w k) ^ 2
      ≤ 9 / (4 * (β * n) ^ 2) * ∑ k, w k ^ 2 + 4 / (β * n) ^ 4 * (n * ∑ k, w k ^ 2) := by gcongr
    _ = (9 / (4 * β ^ 2 * n) + 4 / (β ^ 4 * n ^ 2)) * ((n : ℝ)⁻¹ * ∑ k, w k ^ 2) := by
        field_simp

/-- **Equal row counts, with the optimal pairing** (Lemmas 7.5.2 and 7.5.3). Two families of `n`
nonnegative numbers with the same weight scale `γ ∈ [1, 2 n]` give laws of `(1 + ∑ a w)⁻¹` at
distance at most `(2 n² / γ²) Δ` of the two empirical measures. -/
theorem transportCost_edist_sq_inv_one_add_le_transportCost_empiricalMeasure {ι : Type*}
    [Fintype ι] [Nonempty ι] {γ : ℝ} (hγ : 1 ≤ γ) (hγ2 : γ ≤ 2 * Fintype.card ι) {w w' : ι → ℝ}
    (hw : 0 ≤ w) (hw' : 0 ≤ w') :
    let Q := Measure.pi fun _ : ι => weightLaw[γ]
    transportCost (fun x y : ℝ => edist x y ^ 2)
        (Q.map fun a => (1 + ∑ k, a k * w k)⁻¹) (Q.map fun a => (1 + ∑ k, a k * w' k)⁻¹) ≤
      ENNReal.ofReal (2 * (Fintype.card ι : ℝ) ^ 2 / γ ^ 2) *
        transportCost (fun x y : ℝ => edist x y ^ 2)
          (empiricalMeasure w) (empiricalMeasure w') := by
  intro Q
  obtain ⟨σ, hσ⟩ := exists_perm_transportCost_empiricalMeasure_eq
    (c := fun x y : ℝ => edist x y ^ 2) (measurable_edist.pow_const 2) w w'
  have hperm : Q.map (fun a => (1 + ∑ k, a k * w' (σ k))⁻¹) =
      Q.map (fun a => (1 + ∑ k, a k * w' k)⁻¹) :=
    map_sum_mul_piCongrLeft σ weightLaw[γ] (φ := fun x => (1 + x)⁻¹) (by fun_prop) w'
  rw [← hperm, hσ]
  exact (transportCost_le_lintegral (P := Q)
    ⟨(by fun_prop : Measurable _).aemeasurable, rfl⟩
    ⟨(by fun_prop : Measurable _).aemeasurable, rfl⟩ (measurable_edist.pow_const 2)).trans
    (lintegral_edist_sq_inv_one_add_le_uniformCost hγ hγ2 hw fun k => hw' (σ k))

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
  have hN0 : 0 < (N : ℝ) := (mul_pos_iff_of_pos_left hβ0).1 (one_pos.trans_le hN)
  have hN'0 : 0 < (N' : ℝ) := (mul_pos_iff_of_pos_left hβ0).1 (one_pos.trans_le hN')
  have hNpos : 0 < N := Nat.cast_pos.1 hN0
  have hN'pos : 0 < N' := Nat.cast_pos.1 hN'0
  have : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  have : Nonempty (Fin N') := ⟨⟨0, hN'pos⟩⟩
  have : Nonempty (Fin (N * N')) := ⟨⟨0, Nat.mul_pos hNpos hN'pos⟩⟩
  -- Repeat each entry of `w` `N'` times and each entry of `w'` `N` times.
  let e : Fin N × Fin N' ≃ Fin (N * N') := finProdFinEquiv
  let e' : Fin N' × Fin N ≃ Fin (N * N') := (Equiv.prodComm (Fin N') (Fin N)).trans finProdFinEquiv
  have h1 := transportCost_edist_sq_inv_one_add_blockRepeat_le_mean hβ0 hNpos hN'pos hw0 e
  have h3 := transportCost_edist_sq_inv_one_add_blockRepeat_le_mean hβ0 hN'pos hNpos hw0' e'
  rw [mul_right_comm β (N' : ℝ)] at h3
  have hcard : (Fintype.card (Fin (N * N')) : ℝ) = N * N' := by rw [Fintype.card_fin, Nat.cast_mul]
  have h2 := transportCost_edist_sq_inv_one_add_le_transportCost_empiricalMeasure
    (ι := Fin (N * N')) (γ := β * N * N') (w := fun k => w (e.symm k).1)
    (w' := fun k => w' (e'.symm k).1)
    (one_le_mul_of_one_le_of_one_le hN (Nat.one_le_cast.2 hN'pos))
    (by rw [hcard, mul_assoc]; exact mul_le_mul_of_nonneg_right hβ2 (by positivity))
    (fun _ => hw0 _) (fun _ => hw0' _)
  rw [empiricalMeasure_blockRepeat e w, empiricalMeasure_blockRepeat e' w', hcard,
    show 2 * ((N : ℝ) * N') ^ 2 / (β * N * N') ^ 2 = 2 / β ^ 2 by field_simp,
    ← zero_add (ENNReal.ofReal _ * _), ← ENNReal.ofReal_zero] at h2
  refine (transportCost_edist_sq_le_three_step _ _ _ _).trans ((add_le_add (add_le_add
    (mul_le_mul_right h1 2) (mul_le_mul_right h2 4)) (mul_le_mul_right h3 4)).trans_eq ?_)
  have hpos : ∀ {n : ℕ} (v : Fin n → ℝ), 0 ≤ (9 / (4 * β ^ 2 * n) + 4 / (β ^ 4 * (n : ℝ) ^ 2)) *
      ((n : ℝ)⁻¹ * ∑ k, v k ^ 2) := fun v =>
    mul_nonneg (by positivity) (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _))
  rw [two_mul_ofReal_add_four_mul_add_four_mul_ofReal (hpos w) le_rfl (hpos w')]
  congr 2 <;> ring_nf

/-- Empirical approximation sequence `(N_s, w_s)` for a probability measure `ν` on `[0, ∞)` with
finite second moment, with `β N_s k ≥ 1`, `Δ(emp(w_s k), ν) → 0`, and vanishing scaling error
`(9/(β² N_s k) + 16/(β⁴ (N_s k)²)) * (N_s k)⁻¹ ∑ (w_s k)² → 0`. -/
private theorem exists_empirical_approx_columnRatio_seq {β : ℝ} (hβ0 : 0 < β)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hνs : ν (Ici (0 : ℝ)) = 1) (hν2 : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν ≠ ⊤) :
    ∃ (N_s : ℕ → ℕ) (w_s : ∀ k, Fin (N_s k) → ℝ),
      (∀ k, 1 ≤ β * N_s k) ∧
      (∀ k i, 0 ≤ w_s k i) ∧
      Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2)
        (empiricalMeasure (w_s k)) ν) atTop (𝓝 0) ∧
      Tendsto (fun k => (9 / (β ^ 2 * N_s k) + 16 / (β ^ 4 * (N_s k : ℝ) ^ 2)) *
        ((N_s k : ℝ)⁻¹ * ∑ i : Fin (N_s k), w_s k i ^ 2)) atTop (𝓝 0) := by
  obtain ⟨w, hw0, hw_Δ⟩ := exists_empirical_approx_Ici_of_moment hνs hν2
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
  let M : ℝ := 2 + 2 * (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν).toReal
  have hM_ev : ∀ᶠ k in atTop, (N_s k : ℝ)⁻¹ * ∑ i : Fin (N_s k), w_s k i ^ 2 ≤ M := by
    filter_upwards [(ENNReal.tendsto_nhds_zero.1 hΔ_lim) 1 one_pos] with k hk
    simpa only [Fintype.card_fin] using inv_card_mul_sum_sq_le_of_transportCost_le_one hν2 hk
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

/-- **Lipschitz bound (7.88) for the operator `B`** (the second part of Proposition 7.6.5). The
second measure `ν'` needs no condition. -/
theorem transportCost_edist_sq_le_of_isColumnRatioLimitLaw {β : ℝ} (hβ0 : 0 < β)
    {ν ν' Bν Bν' : Measure ℝ} [IsProbabilityMeasure ν]
    (hνs : ν (Ici (0 : ℝ)) = 1) (hν2 : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν ≠ ⊤)
    (hBν : IsColumnRatioLimitLaw β ν Bν) (hBν' : IsColumnRatioLimitLaw β ν' Bν') :
    transportCost (fun x y : ℝ => edist x y ^ 2) Bν Bν' ≤
      ENNReal.ofReal (128 / β ^ 2) *
        transportCost (fun x y : ℝ => edist x y ^ 2) ν ν' := by
  obtain ⟨N_s, w_s, hNs_β, hw_nn, hw_Δ, hw_err⟩ :=
    exists_empirical_approx_columnRatio_seq hβ0 hνs hν2
  let θ : ℕ → Measure ℝ := fun k =>
    (Measure.pi fun _ : Fin (N_s k) => weightLaw[β * N_s k]).map
      fun a => (1 + ∑ i : Fin (N_s k), a i * w_s k i)⁻¹
  have : ∀ k, IsProbabilityMeasure (θ k) := fun k => inferInstance
  have h2err : Tendsto (fun k => (18 / (β ^ 2 * N_s k) + 32 / (β ^ 4 * (N_s k : ℝ) ^ 2)) *
      ((N_s k : ℝ)⁻¹ * ∑ i : Fin (N_s k), w_s k i ^ 2)) atTop (𝓝 0) := by
    have h := hw_err.const_mul 2
    simpa only [mul_zero] using h.congr fun k => by ring
  refine (transportCost_le_of_approx (θ := θ) (tendsto_transportCost_of_approx h2err hw_Δ
    fun k => hBν (hNs_β k) (hw_nn k)) hw_Δ h2err fun k => hBν' (hNs_β k) (hw_nn k)).trans_eq ?_
  rw [mul_zero, ENNReal.ofReal_zero, zero_add]
  congr 2; ring

/-- **The image under the operator `B` is unique.** If `μ = B(ν)` and `μ' = B(ν)` in the sense of
(7.87), where `ν` is a probability measure on `[0, ∞)` with a finite second moment, then
`μ = μ'`. -/
theorem IsColumnRatioLimitLaw.eq {β : ℝ} (hβ0 : 0 < β) {ν μ μ' : Measure ℝ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hνs : ν (Ici (0 : ℝ)) = 1) (hν2 : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν ≠ ⊤)
    (hμ : IsColumnRatioLimitLaw β ν μ) (hμ' : IsColumnRatioLimitLaw β ν μ') : μ = μ' := by
  have hΔ := transportCost_edist_sq_le_of_isColumnRatioLimitLaw hβ0 hνs hν2 hμ hμ'
  rw [transportCost_self_of_diag _ (by simp) ν, mul_zero, nonpos_iff_eq_zero] at hΔ
  exact eq_of_transportCost_edist_sq_eq_zero hΔ

/-- **Talagrand, Proposition 7.6.5 (existence, approximation (7.87), and Lipschitz bound (7.88)
for the operator `B`, the column-ratio limit law).**
For `0 < β ≤ 2` and any probability measure `ν` on `[0, ∞)` with finite 2nd moment
`∫⁻ x, ‖x‖ₑ ^ 2 ∂ν ≠ ⊤`, there exists a probability measure `Bν` on `[0, 1]` such that for
every `N` with `β N ≥ 1` and every `w : Fin N → [0, ∞)`,
```
Δ(Bν, L((1 + ∑_{k : Fin N} a_N(k) w(k))⁻¹))
  ≤ ENNReal.ofReal ((18 / (β^2 N) + 32 / (β^4 N^2)) * (N⁻¹ ∑ w^2))
    + ENNReal.ofReal (32 / β^2) * Δ(ν, empiricalMeasure w).
```
Moreover, if `ν'` is another probability measure and `Bν'` satisfies the same property for `ν'`,
then (7.88) holds:
```
Δ(Bν, Bν') ≤ ENNReal.ofReal (128 / β^2) * Δ(ν, ν').
```
Note: we state the exact dependence on `β`, `N`, and `N⁻¹ ∑ w^2` (finding F7: the book leaves
the dependence of `K` in (7.87) unspecified). -/
theorem exists_isColumnRatioLimitLaw {β : ℝ} (hβ0 : 0 < β) (hβ2 : β ≤ 2) :
    (∀ {ν : Measure ℝ} [IsProbabilityMeasure ν],
      ν (Ici (0 : ℝ)) = 1 → ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν ≠ ⊤ →
      ∃ (Bν : Measure ℝ), IsProbabilityMeasure Bν ∧ Bν (Icc (0 : ℝ) 1) = 1 ∧
        IsColumnRatioLimitLaw β ν Bν) ∧
    (∀ {ν ν' Bν Bν' : Measure ℝ}
      [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
      [IsProbabilityMeasure Bν] [IsProbabilityMeasure Bν'],
      ν (Ici (0 : ℝ)) = 1 → ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν ≠ ⊤ →
      IsColumnRatioLimitLaw β ν Bν →
      IsColumnRatioLimitLaw β ν' Bν' →
      transportCost (fun x y : ℝ => edist x y ^ 2) Bν Bν' ≤
        ENNReal.ofReal (128 / β ^ 2) *
          transportCost (fun x y : ℝ => edist x y ^ 2) ν ν') := by
  refine ⟨fun {ν} _ hνs hν2 => ?_, fun hνs hν2 hBν hBν' =>
    transportCost_edist_sq_le_of_isColumnRatioLimitLaw hβ0 hνs hν2 hBν hBν'⟩
  obtain ⟨N_s, w_s, hNs_β, hw_nn, hw_Δ, hw_err⟩ :=
    exists_empirical_approx_columnRatio_seq hβ0 hνs hν2
  let θ : ℕ → Measure ℝ := fun k =>
    (Measure.pi fun _ : Fin (N_s k) => weightLaw[β * N_s k]).map
      fun a => (1 + ∑ i : Fin (N_s k), a i * w_s k i)⁻¹
  have : ∀ k, IsProbabilityMeasure (θ k) := fun k => inferInstance
  have hθ_supp : ∀ k, (θ k) (Icc (0 : ℝ) 1) = 1 := fun k =>
    measure_map_inv_one_add_Icc (S := fun a => ∑ i, a i * w_s k i)
      (Measurable.aemeasurable (by fun_prop))
      ((ae_forall_mem_Icc_pi (ι := Fin (N_s k)) ((ae_map_exp_neg_mul (by positivity)).mono
        fun _ ht => Ioc_subset_Icc_self ht)).mono fun a ha =>
          sum_nonneg fun i _ => mul_nonneg (ha i).1 (hw_nn k i))
  obtain ⟨φ, Bν, hφ, hBν_prob, -, hBν_closed, hBν_lim⟩ :=
    exists_tendsto_transportCost_edist_sq_subseq (p := 4) (by norm_num) ENNReal.one_ne_top
      θ (fun k => lintegral_enorm_rpow_le_one_of_measure_Icc (hθ_supp k) (by norm_num))
  refine ⟨Bν, hBν_prob, hBν_closed (Icc 0 1) isClosed_Icc hθ_supp, fun {N} hN {w} hw0 => ?_⟩
  refine (transportCost_le_of_approx (θ := fun k => θ (φ k)) (c := 8 / β ^ 2) hBν_lim
    (hw_Δ.comp hφ.tendsto_atTop) ((hw_err.comp hφ.tendsto_atTop).add_const
      ((9 / (β ^ 2 * N) + 16 / (β ^ 4 * (N : ℝ) ^ 2)) * ((N : ℝ)⁻¹ * ∑ i, w i ^ 2)))
    fun k => ?_).trans_eq (by congr 2 <;> ring_nf)
  rw [transportCost_edist_sq_comm, transportCost_edist_sq_comm (empiricalMeasure w)]
  refine (transportCost_edist_sq_inv_one_add_scaling_le hβ0 hβ2 (hNs_β (φ k)) hN
    (hw_nn (φ k)) hw0).trans ?_
  gcongr ENNReal.ofReal (?_ + _) + _
  rw [Function.comp_apply]
  -- The first coefficient is half of the coefficient in the statement.
  have h0 : 0 ≤ (9 / (β ^ 2 * N_s (φ k)) + 16 / (β ^ 4 * (N_s (φ k) : ℝ) ^ 2)) *
      ((N_s (φ k) : ℝ)⁻¹ * ∑ i, w_s (φ k) i ^ 2) :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _))
  refine (le_of_eq ?_).trans (half_le_self h0)
  ring

end ColumnRatioLimitLaw

end SpinGlasses

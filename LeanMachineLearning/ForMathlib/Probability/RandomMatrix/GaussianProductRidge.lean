/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import TauCeti.Analysis.Matrix.PosSemidef.Basic
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.RidgeResolvent
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.TwoPointSlope
public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.GaussianProduct

/-!
# The ridge parameter of a product of Gaussian matrices

Let `K = Yᵀ Y` for a normalised product `Y` of Gaussian layers of widths `n₀, …, n_L`, and let the
*ridge parameter* `t` solve `tr (K (K + t)⁻¹) = p`, that is, `t` is the penalty at which `K` has
`p` effective degrees of freedom. If `n_j / p → α_j > 1`, then every solution tends in probability
to `α₀ ∏_(j ≤ L) (1 - 1 / α_j)`. We also split such a product at a level.

## Main results

* `ProbabilityTheory.exists_measurePreserving_join_matrixProduct`: a product of `l + u` layers is
  the product of independent products of `l` and of `u` layers.
* `ProbabilityTheory.tendsto_measureReal_ridgeParameter_gaussianProduct`: the limit of the ridge
  parameter.
* `ProbabilityTheory.tendsto_measureReal_secondTrace_gaussianProduct`: at the ridge parameter,
  `tr ((K (K + t)⁻¹) ^ 2) / p → D / (1 + D)` with `D = ∑ j ≤ L, (α j - 1)⁻¹`.

## References

* J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*,
  PhD thesis, Harvard University, 2024, equation (12.20) with unstructured weights, derived there
  with replicas.
-/

public section

open Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator

namespace ProbabilityTheory

local notation "Γ[" n ", " L "]" => Measure.pi fun ℓ : Fin L =>
  Measure.pi fun _ : Fin (n (Fin.val ℓ + 1)) => Measure.pi fun _ : Fin (n (Fin.val ℓ)) =>
    gaussianReal 0 1

local notation "𝐊[" n ", " L ", " X "]" =>
  ((matrixProduct n L X)ᵀ * matrixProduct n L X)

/-- Appending an independent top layer to `L` layers gives `L + 1` layers. -/
private lemma measurePreserving_snoc_layer (n : ℕ → ℕ) (L : ℕ) :
    MeasurePreserving
      (fun q : (Fin (n (L + 1)) → Fin (n L) → ℝ) ×
          (∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) =>
        (Fin.snoc (α := fun ℓ : Fin (L + 1) => Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) q.2 q.1))
      ((Measure.pi fun _ : Fin (n (L + 1)) => Measure.pi fun _ : Fin (n L) =>
        gaussianReal 0 1).prod Γ[n, L]) Γ[n, L + 1] := by
  have hsplit := measurePreserving_split_last n L
  have hm : Measurable fun q : (Fin (n (L + 1)) → Fin (n L) → ℝ) ×
      (∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) =>
      (Fin.snoc (α := fun ℓ : Fin (L + 1) => Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) q.2 q.1) := by
    refine measurable_pi_iff.2 fun i => ?_
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact measurable_fst
    | cast i =>
      simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply i).comp measurable_snd
  refine ⟨hm, ?_⟩
  rw [← hsplit.map_eq, Measure.map_map hm hsplit.measurable]
  exact (congrArg (Γ[n, L + 1].map) (funext fun X => Fin.snoc_init_self X)).trans Measure.map_id

/-- The product with one more layer on top. -/
private lemma matrixProduct_snoc (n : ℕ → ℕ) (L : ℕ)
    (X : ∀ ℓ : Fin L, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) (t : Fin (n (L + 1)) → Fin (n L) → ℝ) :
    matrixProduct n (L + 1)
        (Fin.snoc (α := fun ℓ : Fin (L + 1) => Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) X t) =
      (√(n (L + 1)))⁻¹ • (Matrix.of t * matrixProduct n L X) := by
  have h : (fun ℓ : Fin L =>
      Fin.snoc (α := fun ℓ : Fin (L + 1) => Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) X t ℓ.castSucc) = X :=
    funext fun ℓ => Fin.snoc_castSucc ..
  rw [matrixProduct, h, Fin.snoc_last]

/-- **Splitting a product of Gaussian layers**: independent families of `l` lower and `u` upper
layers join to `l + u` layers, whose product is the product of the two products. -/
theorem exists_measurePreserving_join_matrixProduct (n : ℕ → ℕ) (l : ℕ) : ∀ u : ℕ,
    ∃ g : (∀ ℓ : Fin l, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) ×
          (∀ ℓ : Fin u, Fin (n (l + (ℓ + 1))) → Fin (n (l + ℓ)) → ℝ) →
        (∀ ℓ : Fin (l + u), Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ),
      MeasurePreserving g ((Γ[n, l]).prod (Γ[fun j => n (l + j), u])) Γ[n, l + u] ∧
      ∀ y, matrixProduct n (l + u) (g y) =
        matrixProduct (fun j => n (l + j)) u y.2 * matrixProduct n l y.1
  | 0 => ⟨Prod.fst, measurePreserving_fst, fun _ => (Matrix.one_mul _).symm⟩
  | u + 1 => by
    obtain ⟨g, hg, hprod⟩ := exists_measurePreserving_join_matrixProduct n l u
    set top := Measure.pi fun _ : Fin (n (l + (u + 1))) => Measure.pi fun _ : Fin (n (l + u)) =>
      gaussianReal 0 1
    have hcut := (MeasurePreserving.id (Γ[n, l])).prod
      (measurePreserving_split_last (fun j => n (l + j)) u)
    have hswap : MeasurePreserving
        (fun q : (∀ ℓ : Fin l, Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ) ×
            ((Fin (n (l + u + 1)) → Fin (n (l + u)) → ℝ) ×
              (∀ ℓ : Fin u, Fin (n (l + (ℓ + 1))) → Fin (n (l + ℓ)) → ℝ)) =>
          (q.2.1, (q.1, q.2.2)))
        ((Γ[n, l]).prod (top.prod (Γ[fun j => n (l + j), u])))
        (top.prod ((Γ[n, l]).prod (Γ[fun j => n (l + j), u]))) :=
      (measurePreserving_prodAssoc _ _ _).comp ((Measure.measurePreserving_swap.prod
        (MeasurePreserving.id _)).comp ((measurePreserving_prodAssoc _ _ _).symm _))
    have hjoin := (measurePreserving_snoc_layer n (l + u)).comp
      (((MeasurePreserving.id top).prod hg).comp (hswap.comp hcut))
    refine ⟨_, hjoin, fun y => ?_⟩
    change matrixProduct n (l + u + 1) (Fin.snoc
      (α := fun ℓ : Fin (l + u + 1) => Fin (n (ℓ + 1)) → Fin (n ℓ) → ℝ)
      (g (y.1, fun ℓ => y.2 ℓ.castSucc)) (y.2 (Fin.last u))) = _
    refine (matrixProduct_snoc n (l + u) _ _).trans ?_
    rw [hprod]
    exact ((Matrix.smul_mul _ _ _).trans (congrArg _ (Matrix.mul_assoc _ _ _))).symm

/-- If `m` solves the product equation at `λ` and the trace at `λ` stays `δ` away from `m` on the
events `A k`, then these events have vanishing probability. -/
private lemma tendsto_measureReal_of_le_abs_trace_resolvent_sub {n : ℕ → ℕ → ℕ} {L : ℕ}
    {c : ℕ → ℝ} {m lam δ : ℝ} (hc : ∀ ℓ < L, 0 < c ℓ)
    (hn0 : Tendsto (fun k => n k 0) atTop atTop)
    (hratio : ∀ ℓ < L, Tendsto (fun k => (n k 0 : ℝ) / n k (ℓ + 1)) atTop (𝓝 (c ℓ)))
    (hlam : 0 < lam) (hm : 0 ≤ m) (hcm : ∀ ℓ < L, c ℓ * m < 1)
    (heq : lam * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m)) (hδ : 0 < δ)
    (A : ∀ k, Set (∀ ℓ : Fin L, Fin (n k (ℓ + 1)) → Fin (n k ℓ) → ℝ))
    (hA : ∀ᶠ k in atTop, ∀ X ∈ A k,
      δ ≤ |(𝐊[n k, L, X] * (𝐊[n k, L, X] + lam • 1)⁻¹).trace / n k 0 - m|) :
    Tendsto (fun k => (Γ[n k, L]).real (A k)) atTop (𝓝 0) := by
  have hE := tendsto_integral_abs_trace_resolvent_sub_gaussianProduct n L hc hn0 hratio hlam hm
    hcm heq
  set g := fun k (X : ∀ ℓ : Fin L, Fin (n k (ℓ + 1)) → Fin (n k ℓ) → ℝ) =>
    |(𝐊[n k, L, X] * (𝐊[n k, L, X] + lam • 1)⁻¹).trace / n k 0 - m| with hg
  have hpsd (k X) : (𝐊[n k, L, X]).PosSemidef := by
    simpa using posSemidef_conjTranspose_mul_self (matrixProduct (n k) L X)
  have hint : ∀ᶠ k in atTop, Integrable (g k) (Γ[n k, L]) := by
    filter_upwards [hn0.eventually_gt_atTop 0] with k hk
    have : Nonempty (Fin (n k 0)) := Fin.pos_iff_nonempty.1 hk
    have hK : Continuous fun X => 𝐊[n k, L, X] :=
      (continuous_matrixProduct (n k) L).matrix_transpose.matrix_mul
        (continuous_matrixProduct (n k) L)
    have hcont : Continuous (g k) :=
      (((hK.matrix_mul (continuous_inv_add_smul_one hK (hpsd k) hlam)).matrix_trace.div_const
        _).sub continuous_const).abs
    refine Integrable.of_bound hcont.aestronglyMeasurable (1 + m) (.of_forall fun X => ?_)
    have h := (hpsd k X).trace_mul_inv_add_smul_one_div_card_mem_Icc hlam
    rw [Fintype.card_fin] at h
    rw [Real.norm_eq_abs, abs_abs, abs_sub_le_iff]
    constructor <;> linarith [h.1, h.2]
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ (by simpa using hE.div_const δ)
  filter_upwards [hint, hA] with k hi hk
  rw [le_div_iff₀' hδ]
  have hsub : A k ⊆ {X | δ ≤ g k X} := hk
  exact le_trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hδ.le)
    (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => abs_nonneg _) hi _)

/-- The solution `λ = Φ(m)` of the product equation at `m`, with `c_ℓ = α₀ / α_(ℓ+1)`. -/
local notation "Φ[" α ", " L ", " m "]" =>
  ((1 - m) * (∏ ℓ ∈ Finset.range L, (1 - α 0 / α (ℓ + 1) * m)) / m)

/-- The product equation at `m = 1 / α 0` is the ridge parameter. -/
private lemma productEquation_inv {L : ℕ} {α : ℕ → ℝ} (hα : ∀ j ≤ L, 1 < α j) :
    Φ[α, L, (α 0)⁻¹] = α 0 * ∏ j ∈ Finset.range (L + 1), (1 - (α j)⁻¹) := by
  have hα0 : 0 < α 0 := one_pos.trans (hα 0 L.zero_le)
  have hc (ℓ : ℕ) : α 0 / α (ℓ + 1) * (α 0)⁻¹ = (α (ℓ + 1))⁻¹ := by
    rw [div_mul_eq_mul_div, mul_inv_cancel₀ hα0.ne', one_div]
  simp only [hc]
  rw [Finset.prod_range_succ' _ L, div_inv_eq_mul]
  ring

/-- Solutions of the product equation on both sides of `1 / α₀`, at which the parameter is within
`ε` of `α₀ ∏_(j ≤ L) (1 - 1 / α_j)`. -/
private lemma eventually_productEquation_near {L : ℕ} {α : ℕ → ℝ} (hα : ∀ j ≤ L, 1 < α j) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ m in 𝓝 (α 0)⁻¹,
      |Φ[α, L, m] - α 0 * ∏ j ∈ Finset.range (L + 1), (1 - (α j)⁻¹)| < ε ∧ 0 < m ∧ m < 1 ∧
        ∀ ℓ < L, α 0 / α (ℓ + 1) * m < 1 := by
  have hα0 : 0 < α 0 := one_pos.trans (hα 0 L.zero_le)
  have hc (ℓ : ℕ) : α 0 / α (ℓ + 1) * (α 0)⁻¹ = (α (ℓ + 1))⁻¹ := by
    rw [div_mul_eq_mul_div, mul_inv_cancel₀ hα0.ne', one_div]
  have hcont : ContinuousAt (fun m => Φ[α, L, m]) (α 0)⁻¹ :=
    ContinuousAt.div (Continuous.continuousAt (by fun_prop)) continuousAt_id (inv_ne_zero hα0.ne')
  refine ((Metric.tendsto_nhds.1 hcont ε hε).mono fun m hm => ?_).and
    ((eventually_gt_nhds (inv_pos.2 hα0)).and ((eventually_lt_nhds
      (inv_lt_one_of_one_lt₀ (hα 0 L.zero_le))).and ?_))
  · rw [Real.dist_eq] at hm
    exact productEquation_inv hα ▸ hm
  have h := (Finset.range L).eventually_all.2 fun ℓ hℓ =>
    ((continuous_const_mul (α 0 / α (ℓ + 1))).tendsto (α 0)⁻¹).eventually_lt_const
      (u := 1) (by
        rw [hc]
        exact inv_lt_one_of_one_lt₀ (hα _ (Finset.mem_range.1 hℓ)))
  exact h.mono fun m hm ℓ hℓ => hm ℓ (Finset.mem_range.2 hℓ)

/-- `Φ(m)` is positive and solves the product equation at `m`. -/
private lemma productEquation_solution {L : ℕ} {α : ℕ → ℝ} {m : ℝ} (hm : 0 < m) (hm1 : m < 1)
    (hcm : ∀ ℓ < L, α 0 / α (ℓ + 1) * m < 1) :
    0 < Φ[α, L, m] ∧ Φ[α, L, m] * m =
      (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - α 0 / α (ℓ + 1) * m) := by
  refine ⟨div_pos (mul_pos (sub_pos.2 hm1) (Finset.prod_pos fun ℓ hℓ => ?_)) hm,
    div_mul_cancel₀ _ hm.ne'⟩
  exact sub_pos.2 (hcm ℓ (Finset.mem_range.1 hℓ))

/-- The width ratios that enter the product equation, from the widths per unit of `p`. -/
theorem tendsto_width_ratios {n : ℕ → ℕ → ℕ} {L : ℕ} {p : ℕ → ℕ} {α : ℕ → ℝ}
    (hp : Tendsto p atTop atTop) (hα : ∀ j ≤ L, 1 < α j)
    (hratio : ∀ j ≤ L, Tendsto (fun k => (n k j : ℝ) / p k) atTop (𝓝 (α j))) :
    Tendsto (fun k => n k 0) atTop atTop ∧
      (∀ ℓ < L, Tendsto (fun k => (n k 0 : ℝ) / n k (ℓ + 1)) atTop (𝓝 (α 0 / α (ℓ + 1)))) ∧
      Tendsto (fun k => (p k : ℝ) / n k 0) atTop (𝓝 (α 0)⁻¹) := by
  have hpos (j : ℕ) (hj : j ≤ L) : 0 < α j := one_pos.trans (hα j hj)
  have hp0 := hp.eventually_gt_atTop 0
  refine ⟨?_, fun ℓ hℓ => ?_, ?_⟩
  · refine tendsto_natCast_atTop_iff.1 (((hratio 0 L.zero_le).pos_mul_atTop (hpos 0 L.zero_le)
      (tendsto_natCast_atTop_atTop.comp hp)).congr' ?_)
    filter_upwards [hp0] with k hk
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hk.ne')
  · refine ((hratio 0 L.zero_le).div (hratio (ℓ + 1) hℓ) (hpos _ hℓ).ne').congr' ?_
    filter_upwards [hp0] with k hk
    exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.2 hk.ne') _ _
  · simpa only [inv_div] using (hratio 0 L.zero_le).inv₀ (hpos 0 L.zero_le).ne'

/-- No ridge parameter lies far on either side of `Φ(m)`: below it for `m > 1 / α₀`, above it for
`m < 1 / α₀`. -/
private lemma tendsto_measureReal_ridgeParameter_side {n : ℕ → ℕ → ℕ} {L : ℕ} {p : ℕ → ℕ}
    {α : ℕ → ℝ} (hp : Tendsto p atTop atTop) (hα : ∀ j ≤ L, 1 < α j)
    (hratio : ∀ j ≤ L, Tendsto (fun k => (n k j : ℝ) / p k) atTop (𝓝 (α j))) {m : ℝ}
    (hm : 0 < m) (hm1 : m < 1) (hcm : ∀ ℓ < L, α 0 / α (ℓ + 1) * m < 1) (hne : m ≠ (α 0)⁻¹) :
    Tendsto (fun k => (Γ[n k, L]).real {X | ∃ t : ℝ, 0 < t ∧
      (if (α 0)⁻¹ < m then t ≤ Φ[α, L, m] else Φ[α, L, m] ≤ t) ∧
      (𝐊[n k, L, X] * (𝐊[n k, L, X] + t • 1)⁻¹).trace = (p k : ℝ)}) atTop (𝓝 0) := by
  obtain ⟨hn0, hratio0, hstar⟩ := tendsto_width_ratios hp hα hratio
  have hc (ℓ : ℕ) (hℓ : ℓ < L) : 0 < α 0 / α (ℓ + 1) :=
    div_pos (one_pos.trans (hα 0 L.zero_le)) (one_pos.trans (hα _ hℓ))
  obtain ⟨hΦ, heq⟩ := productEquation_solution (α := α) hm hm1 hcm
  refine tendsto_measureReal_of_le_abs_trace_resolvent_sub hc hn0 hratio0 hΦ hm.le hcm heq
    (half_pos (abs_pos.2 (sub_ne_zero.2 hne))) _ ?_
  filter_upwards [Metric.tendsto_nhds.1 hstar _
    (half_pos (abs_pos.2 (sub_ne_zero.2 hne)))] with k hk X ⟨t, ht, hside, htr⟩
  have hpsd : (𝐊[n k, L, X]).PosSemidef := by
    simpa using posSemidef_conjTranspose_mul_self (matrixProduct (n k) L X)
  rw [Real.dist_eq, abs_lt] at hk
  split_ifs at hside with h
  · have h1 := hpsd.antitoneOn_trace_mul_inv_add_smul_one ht (ht.trans_le hside) hside
    simp only [htr] at h1
    have h' := div_le_div_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (n k 0))
    rw [abs_of_pos (sub_pos.2 h)] at hk ⊢
    exact le_abs.2 (Or.inr (by linarith))
  · have h1 := hpsd.antitoneOn_trace_mul_inv_add_smul_one hΦ ht hside
    simp only [htr] at h1
    have h' := div_le_div_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (n k 0))
    have hlt : m < (α 0)⁻¹ := lt_of_le_of_ne (not_lt.1 h) hne
    rw [abs_of_neg (sub_neg.2 hlt)] at hk ⊢
    exact le_abs.2 (Or.inl (by linarith))

/-- **The ridge parameter of a product of Gaussian matrices.** Let `p → ∞` and `n_j / p → α_j > 1`
for `j ≤ L`, and `K = Yᵀ Y` for the product `Y` of `L` Gaussian layers. The probability that some
`t > 0` with `tr (K (K + t)⁻¹) = p` differs from `α₀ ∏_(j ≤ L) (1 - 1 / α_j)` by `ε` or more tends
to zero. -/
theorem tendsto_measureReal_ridgeParameter_gaussianProduct {n : ℕ → ℕ → ℕ} {L : ℕ} {p : ℕ → ℕ}
    {α : ℕ → ℝ} (hp : Tendsto p atTop atTop) (hα : ∀ j ≤ L, 1 < α j)
    (hratio : ∀ j ≤ L, Tendsto (fun k => (n k j : ℝ) / p k) atTop (𝓝 (α j))) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun k => (Γ[n k, L]).real {X | ∃ t : ℝ, 0 < t ∧
      (𝐊[n k, L, X] * (𝐊[n k, L, X] + t • 1)⁻¹).trace = (p k : ℝ) ∧
      ε ≤ |t - α 0 * ∏ j ∈ Finset.range (L + 1), (1 - (α j)⁻¹)|}) atTop (𝓝 0) := by
  have hnear := eventually_productEquation_near hα hε
  obtain ⟨m1, ⟨h1ε, h1pos, h1lt, h1c⟩, h1gt⟩ :=
    ((hnear.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (α 0)⁻¹))).and
      self_mem_nhdsWithin).exists
  obtain ⟨m2, ⟨h2ε, h2pos, h2lt, h2c⟩, h2gt⟩ :=
    ((hnear.filter_mono (nhdsWithin_le_nhds (s := Set.Iio (α 0)⁻¹))).and
      self_mem_nhdsWithin).exists
  have hlow := tendsto_measureReal_ridgeParameter_side hp hα hratio h1pos h1lt h1c (ne_of_gt h1gt)
  have hhigh := tendsto_measureReal_ridgeParameter_side hp hα hratio h2pos h2lt h2c (ne_of_lt h2gt)
  simp only [ite_eq_left (show (α 0)⁻¹ < m1 from h1gt)] at hlow
  simp only [ite_eq_right (not_lt.2 (le_of_lt (show m2 < (α 0)⁻¹ from h2gt)))] at hhigh
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun k => ?_) (by simpa using hlow.add hhigh)
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  rintro X ⟨t, ht, htr, hfar⟩
  have a1 := abs_lt.1 h1ε
  have a2 := abs_lt.1 h2ε
  rcases le_abs.1 hfar with h | h
  · exact Or.inr ⟨t, ht, by linarith, htr⟩
  · exact Or.inl ⟨t, ht, by linarith, htr⟩

/-- The logarithmic derivative of the product equation at `m = 1 / α 0`. -/
private lemma logDeriv_productEquation {L : ℕ} {α : ℕ → ℝ} (hα : ∀ j ≤ L, 1 < α j) :
    logDeriv (fun m => Φ[α, L, m]) (α 0)⁻¹ =
      -(α 0 * (1 + ∑ j ∈ Finset.range (L + 1), (α j - 1)⁻¹)) := by
  have hα0 : 1 < α 0 := hα 0 L.zero_le
  have hα0' : (α 0 : ℝ) ≠ 0 := (one_pos.trans hα0).ne'
  have hm : (1 : ℝ) - (α 0)⁻¹ ≠ 0 := (sub_pos.2 (inv_lt_one_of_one_lt₀ hα0)).ne'
  have hc (ℓ : ℕ) (hℓ : ℓ ∈ Finset.range L) : 1 - α 0 / α (ℓ + 1) * (α 0)⁻¹ ≠ 0 ∧
      -(α 0 / α (ℓ + 1)) / (1 - α 0 / α (ℓ + 1) * (α 0)⁻¹) = -(α 0 * (α (ℓ + 1) - 1)⁻¹) := by
    have h1 := hα (ℓ + 1) (Finset.mem_range.1 hℓ)
    have h0 : α (ℓ + 1) ≠ 0 := (one_pos.trans h1).ne'
    have h2 : α (ℓ + 1) - 1 ≠ 0 := (sub_pos.2 h1).ne'
    have e : 1 - α 0 / α (ℓ + 1) * (α 0)⁻¹ = (α (ℓ + 1) - 1) / α (ℓ + 1) := by
      field_simp
    rw [e]
    exact ⟨div_ne_zero h2 h0, by field_simp⟩
  have hf (ℓ : ℕ) : HasDerivAt (fun m : ℝ => 1 - α 0 / α (ℓ + 1) * m) (-(α 0 / α (ℓ + 1)))
      (α 0)⁻¹ := by
    simpa using ((hasDerivAt_id (α 0)⁻¹).const_mul (α 0 / α (ℓ + 1))).const_sub 1
  have h1 : HasDerivAt (fun m : ℝ => 1 - m) (-1) (α 0)⁻¹ := (hasDerivAt_id _).const_sub 1
  have hprod : (∏ ℓ ∈ Finset.range L, (1 - α 0 / α (ℓ + 1) * (α 0)⁻¹)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun ℓ hℓ => (hc ℓ hℓ).1
  have hP : DifferentiableAt ℝ (fun m => ∏ ℓ ∈ Finset.range L, (1 - α 0 / α (ℓ + 1) * m))
      (α 0)⁻¹ := by fun_prop
  have hN : DifferentiableAt ℝ (fun m => (1 - m) * ∏ ℓ ∈ Finset.range L,
      (1 - α 0 / α (ℓ + 1) * m)) (α 0)⁻¹ := by fun_prop
  have hd : DifferentiableAt ℝ (fun m => Φ[α, L, m]) (α 0)⁻¹ :=
    hN.div differentiableAt_id (inv_ne_zero hα0')
  have hdiv : logDeriv (fun m => Φ[α, L, m]) (α 0)⁻¹ =
      logDeriv (fun m => (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - α 0 / α (ℓ + 1) * m)) (α 0)⁻¹ -
        logDeriv id (α 0)⁻¹ :=
    logDeriv_div (g := id) _ (mul_ne_zero hm hprod) (inv_ne_zero hα0') hN differentiableAt_id
  have hmul : logDeriv (fun m => (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - α 0 / α (ℓ + 1) * m))
      (α 0)⁻¹ = logDeriv (fun m : ℝ => 1 - m) (α 0)⁻¹ +
        logDeriv (fun m => ∏ ℓ ∈ Finset.range L, (1 - α 0 / α (ℓ + 1) * m)) (α 0)⁻¹ :=
    logDeriv_mul _ hm hprod h1.differentiableAt hP
  have hsum : logDeriv (fun m => ∏ ℓ ∈ Finset.range L, (1 - α 0 / α (ℓ + 1) * m)) (α 0)⁻¹ =
      ∑ ℓ ∈ Finset.range L, logDeriv (fun m : ℝ => 1 - α 0 / α (ℓ + 1) * m) (α 0)⁻¹ := by
    have h := logDeriv_prod (s := Finset.range L)
      (f := fun ℓ (m : ℝ) => 1 - α 0 / α (ℓ + 1) * m) (x := (α 0)⁻¹)
      (fun ℓ hℓ => (hc ℓ hℓ).1) fun ℓ _ => (hf ℓ).differentiableAt
    rwa [Finset.prod_fn] at h
  rw [hdiv, hmul, hsum]
  have e (ℓ : ℕ) (hℓ : ℓ ∈ Finset.range L) :
      logDeriv (fun m : ℝ => 1 - α 0 / α (ℓ + 1) * m) (α 0)⁻¹ =
        -(α 0 * (α (ℓ + 1) - 1)⁻¹) := by
    rw [logDeriv_apply, (hf ℓ).deriv, (hc ℓ hℓ).2]
  rw [Finset.sum_congr rfl e, logDeriv_apply, h1.deriv, logDeriv_id]
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_range_succ' _ L]
  have h2 : α 0 - 1 ≠ 0 := (sub_pos.2 hα0).ne'
  field_simp
  ring

/-- The derivative of the product equation at `m = 1 / α 0`. -/
private lemma hasDerivAt_productEquation {L : ℕ} {α : ℕ → ℝ} (hα : ∀ j ≤ L, 1 < α j) :
    HasDerivAt (fun m => Φ[α, L, m])
      (-(Φ[α, L, (α 0)⁻¹] * (α 0 * (1 + ∑ j ∈ Finset.range (L + 1), (α j - 1)⁻¹))))
      (α 0)⁻¹ := by
  have hα0 : 1 < α 0 := hα 0 L.zero_le
  have hα0' : (α 0 : ℝ) ≠ 0 := (one_pos.trans hα0).ne'
  have hm : (1 : ℝ) - (α 0)⁻¹ ≠ 0 := (sub_pos.2 (inv_lt_one_of_one_lt₀ hα0)).ne'
  have hval : Φ[α, L, (α 0)⁻¹] ≠ 0 := by
    refine div_ne_zero (mul_ne_zero hm (Finset.prod_ne_zero_iff.2 fun ℓ hℓ => ?_))
      (inv_ne_zero hα0')
    rw [div_mul_eq_mul_div, mul_inv_cancel₀ hα0', one_div]
    exact (sub_pos.2 (inv_lt_one_of_one_lt₀ (hα _ (Finset.mem_range.1 hℓ)))).ne'
  have hd : DifferentiableAt ℝ (fun m => Φ[α, L, m]) (α 0)⁻¹ :=
    DifferentiableAt.div (by fun_prop) differentiableAt_id (inv_ne_zero hα0')
  have hlog := logDeriv_productEquation hα
  rw [logDeriv_apply, div_eq_iff hval] at hlog
  refine hd.hasDerivAt.congr_deriv ?_
  rw [hlog]
  ring

/-- Two-point stencils around `m = 1 / α 0` at which the product equation brackets the second
trace within `ε` of its limit. -/
private lemma eventually_productEquation_stencil {L : ℕ} {α : ℕ → ℝ} (hα : ∀ j ≤ L, 1 < α j)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      let a := fun s : ℝ => Φ[α, L, (α 0)⁻¹ + s * δ]
      let T := (∑ j ∈ Finset.range (L + 1), (α j - 1)⁻¹) /
        (1 + ∑ j ∈ Finset.range (L + 1), (α j - 1)⁻¹)
      a 2 < a 1 ∧ a 1 < a 0 ∧ a 0 < a (-1) ∧ a (-1) < a (-2) ∧
        1 - a 1 * (α 0 * δ) / (a (-2) - a (-1)) < T + ε ∧
        T - ε < 1 - a (-1) * (α 0 * δ) / (a 1 - a 2) := by
  have hd := hasDerivAt_productEquation hα
  set D := ∑ j ∈ Finset.range (L + 1), (α j - 1)⁻¹ with hD
  set κ := Φ[α, L, (α 0)⁻¹] with hκdef
  have hα0 : 1 < α 0 := hα 0 L.zero_le
  have hα0' : 0 < α 0 := one_pos.trans hα0
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun j hj =>
    inv_nonneg.2 (sub_pos.2 (hα j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))).le
  have hκ : 0 < κ := by
    refine (productEquation_solution (inv_pos.2 hα0') (inv_lt_one_of_one_lt₀ hα0) fun ℓ hℓ => ?_).1
    rw [div_mul_eq_mul_div, mul_inv_cancel₀ hα0'.ne', one_div]
    exact inv_lt_one_of_one_lt₀ (hα _ hℓ)
  set d := -(κ * (α 0 * (1 + D))) with hddef
  have hdneg : d < 0 := neg_neg_of_pos (mul_pos hκ (mul_pos hα0' (by linarith)))
  let a : ℝ → ℝ → ℝ := fun s δ => Φ[α, L, (α 0)⁻¹ + s * δ]
  let T : ℝ := D / (1 + D)
  have hzero : a 0 = fun _ => κ := by
    funext δ
    simp only [a, zero_mul, add_zero, ← hκdef]
  have hdiff (s r : ℝ) :
      Tendsto (fun δ => δ⁻¹ * (a s δ - a r δ)) (𝓝[>] 0) (𝓝 ((s - r) * d)) := by
    simpa only [smul_eq_mul] using hd.tendsto_inv_smul_sub_two_points s r
      (nhdsWithin_mono (0 : ℝ) fun _ h => ne_of_gt h)
  have hlt (s r : ℝ) (h : r < s) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), a s δ < a r δ := by
    filter_upwards [(hdiff s r).eventually_lt_const (mul_neg_of_pos_of_neg (sub_pos.2 h) hdneg),
      self_mem_nhdsWithin] with δ h1 (h2 : 0 < δ)
    exact sub_neg.1 (neg_of_mul_neg_right h1 (inv_pos.2 h2).le)
  have ha (s : ℝ) : Tendsto (a s) (𝓝[>] 0) (𝓝 κ) := by
    have h : Tendsto (fun δ : ℝ => (α 0)⁻¹ + s * δ) (𝓝[>] 0) (𝓝 (α 0)⁻¹) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      exact (Continuous.tendsto' (by fun_prop) _ _ (by simp))
    exact hd.continuousAt.tendsto.comp h
  have hT : 1 - κ * α 0 / -d = T := by
    have h1 : 1 + D ≠ 0 := by linarith
    simp only [T, hddef, neg_neg]
    field_simp
    ring
  have hlim (s r u : ℝ) (hsr : (s - r) * d = -d) :
      Tendsto (fun δ => 1 - a u δ * (α 0 * δ) / (a s δ - a r δ)) (𝓝[>] 0) (𝓝 T) := by
    rw [← hT]
    have h := ((ha u).mul_const (α 0)).div (hsr ▸ hdiff s r) (neg_ne_zero.2 hdneg.ne)
    refine (h.const_sub 1).congr fun δ => ?_
    change 1 - a u δ * α 0 / (δ⁻¹ * (a s δ - a r δ)) = _
    rw [inv_mul_eq_div, div_div_eq_mul_div, mul_assoc]
  have hU := (hlim (-2) (-1) 1 (by ring)).eventually_lt_const (lt_add_of_pos_right T hε)
  have hL := (hlim 1 2 (-1) (by ring)).eventually_const_lt (sub_lt_self T hε)
  filter_upwards [hlt 2 1 one_lt_two, hlt 1 0 one_pos, hlt 0 (-1) (by norm_num),
    hlt (-1) (-2) (by norm_num), hU, hL] with δ h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- A step `δ` at which the four stencil points are admissible and bracket the second trace. -/
private lemma exists_productEquation_stencil {L : ℕ} {α : ℕ → ℝ} (hα : ∀ j ≤ L, 1 < α j) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ s ∈ ({2, 1, -1, -2} : Set ℝ), 0 < (α 0)⁻¹ + s * δ ∧
        (α 0)⁻¹ + s * δ < 1 ∧ ∀ ℓ < L, α 0 / α (ℓ + 1) * ((α 0)⁻¹ + s * δ) < 1) ∧
      let a := fun s : ℝ => Φ[α, L, (α 0)⁻¹ + s * δ]
      let T := (∑ j ∈ Finset.range (L + 1), (α j - 1)⁻¹) /
        (1 + ∑ j ∈ Finset.range (L + 1), (α j - 1)⁻¹)
      a 2 < a 1 ∧ a 1 < a 0 ∧ a 0 < a (-1) ∧ a (-1) < a (-2) ∧
        1 - a 1 * (α 0 * δ) / (a (-2) - a (-1)) < T + ε ∧
        T - ε < 1 - a (-1) * (α 0 * δ) / (a 1 - a 2) := by
  have hm (s : ℝ) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < (α 0)⁻¹ + s * δ ∧ (α 0)⁻¹ + s * δ < 1 ∧
      ∀ ℓ < L, α 0 / α (ℓ + 1) * ((α 0)⁻¹ + s * δ) < 1 := by
    have h : Tendsto (fun δ : ℝ => (α 0)⁻¹ + s * δ) (𝓝[>] 0) (𝓝 (α 0)⁻¹) :=
      tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
    exact (h.eventually (eventually_productEquation_near hα one_pos)).mono fun δ h => h.2
  obtain ⟨δ, ⟨⟨⟨⟨⟨hst, h2⟩, h1⟩, h1'⟩, h2'⟩, hδ : 0 < δ⟩⟩ :=
    ((((((eventually_productEquation_stencil hα hε).and (hm 2)).and (hm 1)).and
      (hm (-1))).and (hm (-2))).and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ, ?_, hst⟩
  rintro s (rfl | rfl | rfl | rfl)
  exacts [h2, h1, h1', h2']

/-- The strict inequalities at the stencil survive a small error `τ` in the traces and in the
width ratio `r`. -/
private lemma exists_stencil_tolerance {a2 a1 b1 b2 α0 δ T ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hU : 1 - a1 * (α0 * δ) / (b2 - b1) < T + ε / 2)
    (hL : T - ε / 2 < 1 - b1 * (α0 * δ) / (a1 - a2)) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ r in 𝓝 α0, 1 - a1 * (r * (δ - 2 * τ)) / (b2 - b1) < T + ε ∧
      T - ε < 1 - b1 * (r * (δ + 2 * τ)) / (a1 - a2) ∧ τ < δ / 2 := by
  have hwin : ∀ᶠ q : ℝ × ℝ in 𝓝 (α0, 0), 1 - a1 * (q.1 * (δ - 2 * q.2)) / (b2 - b1) < T + ε ∧
      T - ε < 1 - b1 * (q.1 * (δ + 2 * q.2)) / (a1 - a2) ∧ q.2 < δ / 2 := by
    have h1 : Continuous fun q : ℝ × ℝ => 1 - a1 * (q.1 * (δ - 2 * q.2)) / (b2 - b1) := by
      fun_prop
    have h2 : Continuous fun q : ℝ × ℝ => 1 - b1 * (q.1 * (δ + 2 * q.2)) / (a1 - a2) := by
      fun_prop
    refine ((h1.tendsto _).eventually_lt_const ?_).and
      (((h2.tendsto _).eventually_const_lt ?_).and
        ((continuous_snd.tendsto _).eventually_lt_const (half_pos hδ)))
    · simp only [mul_zero, sub_zero]
      exact hU.trans (add_lt_add_right (half_lt_self hε) T)
    · simp only [mul_zero, add_zero]
      exact (sub_lt_sub_left (half_lt_self hε) T).trans hL
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.1 hwin
  obtain ⟨τ, hτW, hτ : 0 < τ⟩ := ((Filter.eventually_of_mem (f := 𝓝[>] (0 : ℝ)) (U := W)
    (nhdsWithin_le_nhds hW) fun _ h => h).and self_mem_nhdsWithin).exists
  exact ⟨τ, hτ, Filter.mem_of_superset hV fun r hr => hVW (Set.mk_mem_prod hr hτW)⟩

/-- The deterministic step: traces close to their limits at the four stencil points trap the
second trace. -/
private lemma abs_trace_sq_div_sub_lt {d : Type*} [Fintype d] [DecidableEq d] {K : Matrix d d ℝ}
    (hK : K.PosSemidef) {p N t a2 a1 b1 b2 m δ τ T ε : ℝ} (hp : 0 < p) (hN : 0 < N)
    (ha2 : 0 < a2) (h21 : a2 < a1) (h12 : b1 < b2) (hta : a1 ≤ t) (htb : t ≤ b1)
    (htr : (K * (K + t • 1)⁻¹).trace = p) (hτδ : τ < δ / 2)
    (c2 : |(K * (K + a2 • 1)⁻¹).trace / N - (m + 2 * δ)| < τ)
    (c1 : |(K * (K + a1 • 1)⁻¹).trace / N - (m + 1 * δ)| < τ)
    (c1' : |(K * (K + b1 • 1)⁻¹).trace / N - (m + -1 * δ)| < τ)
    (c2' : |(K * (K + b2 • 1)⁻¹).trace / N - (m + -2 * δ)| < τ)
    (hU : 1 - a1 * (N / p * (δ - 2 * τ)) / (b2 - b1) < T + ε)
    (hL : T - ε < 1 - b1 * (N / p * (δ + 2 * τ)) / (a1 - a2)) :
    |((K * (K + t • 1)⁻¹) ^ 2).trace / p - T| < ε := by
  obtain ⟨hlo, hhi⟩ := hK.trace_sq_mul_inv_add_smul_one_mem ha2 h21 hta htb h12
  rw [htr] at hlo hhi
  set S := ((K * (K + t • 1)⁻¹) ^ 2).trace
  set F := fun a : ℝ => (K * (K + a • 1)⁻¹).trace with hF
  have ha1 : 0 < a1 := ha2.trans h21
  have ht : 0 < t := ha1.trans_le hta
  have hr : 0 < N / p := div_pos hN hp
  have key (a b w : ℝ) : (p - t * ((F a - F b) / w)) / p =
      1 - t * (N / p * (F a / N - F b / N)) / w := by
    field_simp
  have dlo : δ - 2 * τ ≤ F b1 / N - F b2 / N := by
    have h1 := (abs_lt.1 c1').1
    have h2 := (abs_lt.1 c2').2
    linarith
  have dhi : F a2 / N - F a1 / N ≤ δ + 2 * τ := by
    have h1 := (abs_lt.1 c2).2
    have h2 := (abs_lt.1 c1).1
    linarith
  have dhi0 : 0 ≤ F a2 / N - F a1 / N := by
    have h1 := (abs_lt.1 c2).1
    have h2 := (abs_lt.1 c1).2
    linarith
  have up : S / p ≤ 1 - a1 * (N / p * (δ - 2 * τ)) / (b2 - b1) := by
    refine (div_le_div_of_nonneg_right hhi hp.le).trans ?_
    rw [key]
    refine sub_le_sub_left (div_le_div_of_nonneg_right ?_ (sub_pos.2 h12).le) 1
    exact mul_le_mul hta (mul_le_mul_of_nonneg_left dlo hr.le)
      (mul_nonneg hr.le (by linarith)) ht.le
  have low : 1 - b1 * (N / p * (δ + 2 * τ)) / (a1 - a2) ≤ S / p := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hlo hp.le)
    rw [key]
    refine sub_le_sub_left (div_le_div_of_nonneg_right ?_ (sub_pos.2 h21).le) 1
    exact mul_le_mul htb (mul_le_mul_of_nonneg_left dhi hr.le) (mul_nonneg hr.le dhi0)
      (ht.le.trans htb)
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-- **The second trace at the ridge parameter** of a Gaussian product: if `t` solves
`tr (K (K + t)⁻¹) = p`, then `tr ((K (K + t)⁻¹) ^ 2) / p` tends to `D / (1 + D)` in
probability, where `D = ∑ j ≤ L, (α j - 1)⁻¹`. -/
theorem tendsto_measureReal_secondTrace_gaussianProduct {n : ℕ → ℕ → ℕ} {L : ℕ} {p : ℕ → ℕ}
    {α : ℕ → ℝ} (hp : Tendsto p atTop atTop) (hα : ∀ j ≤ L, 1 < α j)
    (hratio : ∀ j ≤ L, Tendsto (fun k => (n k j : ℝ) / p k) atTop (𝓝 (α j))) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun k => (Γ[n k, L]).real {X | ∃ t : ℝ, 0 < t ∧
      (𝐊[n k, L, X] * (𝐊[n k, L, X] + t • 1)⁻¹).trace = (p k : ℝ) ∧
      ε ≤ |((𝐊[n k, L, X] * (𝐊[n k, L, X] + t • 1)⁻¹) ^ 2).trace / p k -
        (∑ j ∈ Finset.range (L + 1), (α j - 1)⁻¹) /
          (1 + ∑ j ∈ Finset.range (L + 1), (α j - 1)⁻¹)|}) atTop (𝓝 0) := by
  classical
  set D := ∑ j ∈ Finset.range (L + 1), (α j - 1)⁻¹ with hD
  obtain ⟨δ, hδ, hm, hst⟩ := exists_productEquation_stencil hα (half_pos hε)
  set a := fun s : ℝ => Φ[α, L, (α 0)⁻¹ + s * δ] with ha
  set T := D / (1 + D) with hTdef
  obtain ⟨h21, h10, h01, h12, hU, hL⟩ := hst
  set κ := α 0 * ∏ j ∈ Finset.range (L + 1), (1 - (α j)⁻¹) with hκ
  have hzero : a 0 = κ := by
    simp only [a, zero_mul, add_zero, productEquation_inv hα, ← hκ]
  rw [hzero] at h10 h01
  have hα0 : 0 < α 0 := one_pos.trans (hα 0 L.zero_le)
  have hsol (s : ℝ) (h : 0 < (α 0)⁻¹ + s * δ ∧ (α 0)⁻¹ + s * δ < 1 ∧
      ∀ ℓ < L, α 0 / α (ℓ + 1) * ((α 0)⁻¹ + s * δ) < 1) :=
    productEquation_solution h.1 h.2.1 h.2.2
  have ha2 : 0 < a 2 := (hsol 2 (hm 2 (by simp))).1
  obtain ⟨τ, hτ, hwin⟩ := exists_stencil_tolerance hδ hε hU hL
  obtain ⟨hn0, hratio', hpn⟩ := tendsto_width_ratios hp hα hratio
  have hr : Tendsto (fun k => (n k 0 : ℝ) / p k) atTop (𝓝 (α 0)) := hratio 0 L.zero_le
  have hc (ℓ : ℕ) (hℓ : ℓ < L) : 0 < α 0 / α (ℓ + 1) :=
    div_pos hα0 (one_pos.trans (hα _ hℓ))
  have hB (s : ℝ) (h : 0 < (α 0)⁻¹ + s * δ ∧ (α 0)⁻¹ + s * δ < 1 ∧
      ∀ ℓ < L, α 0 / α (ℓ + 1) * ((α 0)⁻¹ + s * δ) < 1) :
      Tendsto (fun k => (Γ[n k, L]).real {X | τ ≤ |(𝐊[n k, L, X] *
        (𝐊[n k, L, X] + a s • 1)⁻¹).trace / n k 0 - ((α 0)⁻¹ + s * δ)|}) atTop (𝓝 0) :=
    tendsto_measureReal_of_le_abs_trace_resolvent_sub hc hn0 hratio' (hsol s h).1 h.1.le h.2.2
      (hsol s h).2 hτ _ (.of_forall fun _ _ hX => hX)
  have hK := tendsto_measureReal_ridgeParameter_gaussianProduct hp hα hratio
    (lt_min (sub_pos.2 h10) (sub_pos.2 h01))
  have hsum := (((hK.add (hB 2 (hm 2 (by simp)))).add (hB 1 (hm 1 (by simp)))).add
    (hB (-1) (hm (-1) (by simp)))).add (hB (-2) (hm (-2) (by simp)))
  simp only [add_zero] at hsum
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hsum
  filter_upwards [hr.eventually hwin, hp.eventually_gt_atTop 0, hn0.eventually_gt_atTop 0]
    with k hkr hkp hkn
  refine (measureReal_mono ?_).trans <| (measureReal_union_le _ _).trans <| add_le_add_left
    ((measureReal_union_le _ _).trans <| add_le_add_left ((measureReal_union_le _ _).trans <|
      add_le_add_left (measureReal_union_le _ _) _) _) _
  rintro X ⟨t, ht, htr, hfar⟩
  by_contra hcon
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_and, not_exists, not_le] at hcon
  obtain ⟨⟨⟨⟨h0, b2⟩, b1⟩, b1'⟩, b2'⟩ := hcon
  have htκ := h0 t ht htr
  have hpsd : (𝐊[n k, L, X]).PosSemidef := by
    simpa using posSemidef_conjTranspose_mul_self (matrixProduct (n k) L X)
  obtain ⟨hw1, hw2, hwτ⟩ := hkr
  refine hfar.not_gt (abs_trace_sq_div_sub_lt hpsd (Nat.cast_pos.2 hkp) (Nat.cast_pos.2 hkn)
    ha2 h21 h12 ?_ ?_ htr hwτ b2 b1 b1' b2' hw1 hw2)
  · linarith [(abs_lt.1 (htκ.trans_le (min_le_left _ _))).1]
  · linarith [(abs_lt.1 (htκ.trans_le (min_le_right _ _))).2]

end ProbabilityTheory

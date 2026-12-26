/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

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

/-- Solutions of the product equation on both sides of `1 / α₀`, at which the parameter is within
`ε` of `α₀ ∏_(j ≤ L) (1 - 1 / α_j)`. -/
private lemma eventually_productEquation_near {L : ℕ} {α : ℕ → ℝ} (hα : ∀ j ≤ L, 1 < α j) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ m in 𝓝 (α 0)⁻¹,
      |Φ[α, L, m] - α 0 * ∏ j ∈ Finset.range (L + 1), (1 - (α j)⁻¹)| < ε ∧ 0 < m ∧ m < 1 ∧
        ∀ ℓ < L, α 0 / α (ℓ + 1) * m < 1 := by
  have hα0 : 0 < α 0 := one_pos.trans (hα 0 L.zero_le)
  have hc (ℓ : ℕ) : α 0 / α (ℓ + 1) * (α 0)⁻¹ = (α (ℓ + 1))⁻¹ := by
    rw [div_mul_eq_mul_div, mul_inv_cancel₀ hα0.ne', one_div]
  have hstar : Φ[α, L, (α 0)⁻¹] = α 0 * ∏ j ∈ Finset.range (L + 1), (1 - (α j)⁻¹) := by
    simp only [hc]
    rw [Finset.prod_range_succ' _ L, div_inv_eq_mul]
    ring
  have hcont : ContinuousAt (fun m => Φ[α, L, m]) (α 0)⁻¹ :=
    ContinuousAt.div (Continuous.continuousAt (by fun_prop)) continuousAt_id (inv_ne_zero hα0.ne')
  refine ((Metric.tendsto_nhds.1 hcont ε hε).mono fun m hm => ?_).and
    ((eventually_gt_nhds (inv_pos.2 hα0)).and ((eventually_lt_nhds
      (inv_lt_one_of_one_lt₀ (hα 0 L.zero_le))).and ?_))
  · rw [Real.dist_eq] at hm
    exact hstar ▸ hm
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
private lemma tendsto_width_ratios {n : ℕ → ℕ → ℕ} {L : ℕ} {p : ℕ → ℕ} {α : ℕ → ℝ}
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

end ProbabilityTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.CavityOperators
public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.EmpiricalConcentration
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostEmpirical
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostQuadratic
import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.CavityRatioMonotonicity

/-!
# Fixed point and convergence of cavity laws (Talagrand, Section 7.6 and Theorem 7.1.2)

We formalize the main result of Chapter 7, Theorem 7.1.2, of Talagrand's *Mean Field Models for
Spin Glasses* (Volume I), together with the steps of Propositions 7.6.4 and 7.6.6 that its proof
uses:

1. **Step of Proposition 7.6.4 (`tendsto_transportCost_nuPrime_rowRatioLimitLaw_subseq`):** along a
   subsequence with `Δ(μ'_N, μ) → 0`, and given Theorem 7.5.1, `Δ(ν'_N, A(μ)) → 0`, via
   coupling (without Jensen's inequality for random measures). The printed (7.85), with
   `A(μ'_N)` in place of `A(μ)`, is not formalized.
2. **Step of Proposition 7.6.6 (`tendsto_transportCost_muPrime_columnRatioLimitLaw_subseq`):**
   the same for `Δ(μ'_N, B(ν)) → 0`; the printed (7.89) is not formalized.
3. **Theorem 7.1.2 (`existsUnique_assignment_fixedPoint_and_tendsto`):**
   For every `α > 0`, there exists `β₀ > 0` such that for every `β ∈ (0, β₀]`, there is a unique
   pair of probability measures `(μ, ν)` with `μ([0, 1]) = 1`, `∫ x dμ = α / (1 + α)`,
   `ν([0, ∞)) = 1` (with finite 4th moment), `ν = A(μ)` and `μ = B(ν)` (characterized by the
   sampling-operator limits (7.82) and (7.87), gate G4). Moreover:
   * `Δ(μ'_N, μ) → 0` and `Δ(ν'_N, ν) → 0`,
   * `Δ(L(u_{N, M_N}(j)), μ) → 0` and `Δ(L(w_{N, M_N}(i)), ν) → 0` (7.12, in `Δ`, stronger than
     weak convergence).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 7.6,
  Propositions 7.6.4 and 7.6.6, and Theorem 7.1.2.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped EmbeddingSum ENNReal SpinGlasses.Assignment

namespace SpinGlasses

/-! ### Section 2: Propositions 7.6.4 and 7.6.6 and Theorem 7.1.2 -/

section MainTheorem

/-- **Coupling the law of a single column ratio `u_{N, M}(j)` to `μ'_N`** (for the last step of
Theorem 7.1.2, avoiding Jensen's inequality for random measures).
For `0 < β ≤ α / 80`, `β ≤ 2`, `β N ≥ 1`, `M = ⌊N(1 + α)⌋`, and `j : Fin M`,
`Δ(L(u_{N, M}(j)), μ'_N) → 0` as `N → ∞`.
Proof: `u_{N, M}(j) = (1 + ∑_k a(k, j) w_{N, M-1}(k))⁻¹`, while `μ'_N` is the law of
`(1 + ∑_k c(k) w_{N, M}(k))⁻¹` with `c` independent of `a`. Couple `c` with column `j` of `a`,
apply Lemma 7.5.3 (`lintegral_edist_sq_inv_one_add_le_uniformCost`), and bound
`E (w_{N, M}(k) - w_{N, M-1}(k))² ≤ K / N` by Theorem 7.4.7 (7.48). -/
theorem tendsto_transportCost_law_u_muPrime {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ80 : β ≤ α / 80) (hβ2 : β ≤ 2) :
    let M (N : ℕ) := ⌊(N : ℝ) * (1 + α)⌋₊
    let P (N : ℕ) := weightMatrixLaw[Fin N, Fin (M N), β * N]
    let Qu (N : ℕ) := Measure.pi fun _ : Fin N => weightLaw[β * N]
    let μ' (N : ℕ) : Measure ℝ :=
      ((P N).prod (Qu N)).map (fun p =>
        (1 + ∑ k : Fin N, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ, k))⁻¹)
    ∀ (j : ∀ N, 0 < M N → Fin (M N)),
      Tendsto (fun N =>
        if hM : 0 < M N then
          transportCost (fun x y : ℝ => edist x y ^ 2)
            ((P N).map fun a => colRatio[a](Finset.univ, Finset.univ, j N hM)) (μ' N)
        else 0) atTop (𝓝 0) := by
  intro M P Qu μ' j
  -- Identify `L(u_{N, M}(j₀))` with `L((1 + ∑_k c_k w_{N, M-1}(k))⁻¹)` via
  -- `map_cavityU_insert_eq_map_inv_one_add`, then couple on `(P N).prod (Qu N)` and apply
  -- Lemma 7.5.3 + Theorem 7.4.7 (7.48).
  let Cw : ℝ := 6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6
  let K : ℝ := 2 + 2 * Cw / α
  have hbound : ∀ᶠ N : ℕ in atTop,
      (if hM : 0 < M N then
        transportCost (fun x y : ℝ => edist x y ^ 2)
          ((P N).map fun a => colRatio[a](Finset.univ, Finset.univ, j N hM)) (μ' N)
      else 0) ≤ ENNReal.ofReal ((2 / β ^ 2) * (K / (N : ℝ))) := by
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max (1 / β) (max 2 (6 / α)))
    filter_upwards [eventually_ge_atTop (max N₁ 2)] with N hN
    have hN_ge1 : (N₁ : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_left _ _) hN
    have hN_ge2 : 2 ≤ N := le_trans (le_max_right _ _) hN
    have hNpos : 0 < N := by omega
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hNpos
    have h1β : 1 / β < N := lt_of_lt_of_le ((le_max_left _ _).trans_lt hN₁) hN_ge1
    have h6α : 6 / α < N := lt_of_lt_of_le
      ((le_max_right _ _).trans (le_max_right _ _) |>.trans_lt hN₁) hN_ge1
    have hγ : 1 ≤ β * (N : ℝ) := by have := (div_lt_iff₀ hβ0).1 h1β; linarith
    have hγ0 : 0 < β * (N : ℝ) := zero_lt_one.trans_le hγ
    have hM_ge : (N : ℝ) * (1 + α) - 1 < (M N : ℝ) := Nat.sub_one_lt_floor _
    have hαN : 6 < α * N := (div_lt_iff₀ hα).1 h6α |>.trans_eq (mul_comm _ _)
    have hMN : N + 1 ≤ M N := by
      have : ((N + 1 : ℕ) : ℝ) < (M N : ℝ) := by push_cast; nlinarith
      exact (Nat.cast_lt.1 this).le
    have hMpos : 0 < M N := by omega
    rw [dite_eq_left hMpos]
    set j₀ : Fin (M N) := j N hMpos
    have : IsProbabilityMeasure weightLaw[β * (N : ℝ)] := isProbabilityMeasure_map_exp_neg_mul _
    have : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
    -- Step 1: Identify `L(u_{N, M}(j₀))` with `L((1 + ∑_k c_k w_{N, M-1}(k))⁻¹)`
    have hpos_w : ∀ᵐ t ∂weightLaw[β * (N : ℝ)], 0 < t :=
      (ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ ht => (exp_pos _).trans_le ht.1
    have hST_er : (Finset.univ : Finset (Fin N)).card ≤
        ((Finset.univ : Finset (Fin (M N))).erase j₀).card := by
      simp only [Finset.card_univ, Fintype.card_fin, card_erase_of_mem (Finset.mem_univ j₀)]
      omega
    have hlaw_eq : (P N).map (fun a => colRatio[a](Finset.univ, Finset.univ, j₀)) =
        ((P N).prod (Qu N)).map (fun p =>
          (1 + ∑ k : Fin N, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ.erase j₀, k))⁻¹) := by
      have h := map_cavityU_insert_eq_map_inv_one_add (ι := Fin N) (κ := Fin (M N))
        (ρ := weightLaw[β * (N : ℝ)]) hpos_w (S := Finset.univ)
        (T := Finset.univ.erase j₀) (j := j₀) (notMem_erase j₀ _) hST_er
      rwa [insert_erase (Finset.mem_univ j₀)] at h
    rw [hlaw_eq]
    -- Step 2: Couple on `(P N).prod (Qu N)` and apply Lemma 7.5.3 + (7.48)
    let X : (Fin N → Fin (M N) → ℝ) × (Fin N → ℝ) → ℝ := fun p =>
      (1 + ∑ k : Fin N, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ.erase j₀, k))⁻¹
    let Y : (Fin N → Fin (M N) → ℝ) × (Fin N → ℝ) → ℝ := fun p =>
      (1 + ∑ k : Fin N, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ, k))⁻¹
    have hXm : Measurable X := (measurable_const.add (Finset.measurable_sum Finset.univ fun k _ =>
      ((measurable_pi_apply k).comp measurable_snd).mul
        (((measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)).comp
          measurable_fst))).inv
    have hYm : Measurable Y := (measurable_const.add (Finset.measurable_sum Finset.univ fun k _ =>
      ((measurable_pi_apply k).comp measurable_snd).mul
        (((measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)).comp
          measurable_fst))).inv
    refine (transportCost_le_lintegral (P := (P N).prod (Qu N)) (X := X) (Y := Y)
      ⟨hXm.aemeasurable, rfl⟩ ⟨hYm.aemeasurable, rfl⟩ (measurable_edist.pow_const 2)).trans ?_
    rw [lintegral_prod (f := fun p => edist (X p) (Y p) ^ 2)
      ((measurable_edist.comp (hXm.prodMk hYm)).pow_const 2).aemeasurable]
    have hae_pos : ∀ᵐ a ∂(P N), ∀ x y, 0 < a x y :=
      ae_all_iff.2 fun x => ae_all_iff.2 fun y =>
        ((measurePreserving_eval (fun _ : Fin (M N) => weightLaw[β * (N : ℝ)]) y).comp
          (measurePreserving_eval (fun _ : Fin N =>
            Measure.pi fun _ : Fin (M N) => weightLaw[β * (N : ℝ)]) x)).quasiMeasurePreserving.ae
          hpos_w
    have hinner : ∀ᵐ a ∂(P N),
        ∫⁻ c, edist (X (a, c)) (Y (a, c)) ^ 2 ∂(Qu N) ≤
          ENNReal.ofReal (2 / β ^ 2) *
            ((N : ℝ≥0∞)⁻¹ * ∑ k : Fin N,
              edist (rowRatio[a](Finset.univ, Finset.univ.erase j₀, k))
                (rowRatio[a](Finset.univ, Finset.univ, k)) ^ 2) := by
      filter_upwards [hae_pos] with a ha
      have hw1 : 0 ≤ fun k : Fin N => rowRatio[a](Finset.univ, Finset.univ.erase j₀, k) :=
        fun k => div_nonneg (Finset.embeddingSum_nonneg fun x _ y _ => (ha x y).le)
          (Finset.embeddingSum_nonneg fun x _ y _ => (ha x y).le)
      have hw2 : 0 ≤ fun k : Fin N => rowRatio[a](Finset.univ, Finset.univ, k) :=
        fun k => div_nonneg (Finset.embeddingSum_nonneg fun x _ y _ => (ha x y).le)
          (Finset.embeddingSum_nonneg fun x _ y _ => (ha x y).le)
      have h753 := lintegral_edist_sq_inv_one_add_le_uniformCost (ι := Fin N) hγ
        (by rw [Fintype.card_fin]; nlinarith) hw1 hw2
      refine h753.trans (le_of_eq ?_)
      rw [Fintype.card_fin]
      congr 2; field_simp
    refine (lintegral_mono_ae hinner).trans ?_
    have hterm_meas : ∀ k : Fin N, Measurable (fun a : Fin N → Fin (M N) → ℝ =>
        edist (rowRatio[a](Finset.univ, Finset.univ.erase j₀, k))
          (rowRatio[a](Finset.univ, Finset.univ, k)) ^ 2) := fun k =>
      (measurable_edist.comp (((measurable_embeddingSum _ _).div
        (measurable_embeddingSum _ _)).prodMk ((measurable_embeddingSum _ _).div
        (measurable_embeddingSum _ _)))).pow_const 2
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 hNpos.ne')),
      lintegral_finsetSum _ fun k _ => hterm_meas k]
    -- Bound each `∫⁻ a, edist (w_{N, M-1} k) (w_{N, M} k) ^ 2 ∂(P N)` by `ENNReal.ofReal (K / N)`
    have h748 : ∀ k : Fin N,
        ∫⁻ a, edist (rowRatio[a](Finset.univ, Finset.univ.erase j₀, k))
            (rowRatio[a](Finset.univ, Finset.univ, k)) ^ 2 ∂(P N) ≤
          ENNReal.ofReal (K / (N : ℝ)) := fun k => by
      have hTcard : (Finset.univ : Finset (Fin (M N))).card =
          ⌊((Finset.univ : Finset (Fin N)).card : ℝ) * (1 + α)⌋₊ := by
        simp [M]
      have hγ' : 1 ≤ β * ((Finset.univ : Finset (Fin N)).card : ℝ) := by simpa using hγ
      -- Pick another column `j₁ ∈ univ.erase j₀` (exists since `M N ≥ N + 1 ≥ 3`)
      have her_ne : ((Finset.univ : Finset (Fin (M N))).erase j₀).Nonempty :=
        Finset.card_pos.1 (by rw [card_erase_of_mem (Finset.mem_univ j₀)]; simp; omega)
      obtain ⟨j₁, hj₁⟩ := her_ne
      have hdec := (assignment_decoupling_uniformCost hα hβ80 hγ' hTcard
        (Finset.mem_univ k) (Finset.mem_univ j₀) hj₁).2.2.2.2.1
      simp only [Finset.card_univ, Fintype.card_fin] at hdec
      -- Convert `lintegral edist ^ 2` to `ENNReal.ofReal (integral sq)`
      have hint_sq : Integrable (fun a : Fin N → Fin (M N) → ℝ =>
          (rowRatio[a](Finset.univ, Finset.univ, k) -
            rowRatio[a](Finset.univ, Finset.univ.erase j₀, k)) ^ 2) (P N) := by
        have hae_lo : ∀ᵐ a ∂(P N), ∀ x y, exp (-(β * (N : ℝ))) ≤ a x y :=
          ae_all_iff.2 fun x => ae_all_iff.2 fun y =>
            ((measurePreserving_eval (fun _ : Fin (M N) => weightLaw[β * (N : ℝ)]) y).comp
              (measurePreserving_eval (fun _ : Fin N =>
                Measure.pi fun _ : Fin (M N) =>
                  weightLaw[β * (N : ℝ)]) x)).quasiMeasurePreserving.ae
              ((ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ h => h.1)
        refine Integrable.of_bound (by fun_prop) ((2 * (exp (-(β * (N : ℝ))))⁻¹) ^ 2)
          (hae_lo.mono fun a ha => ?_)
        have hST : (Finset.univ : Finset (Fin N)).card ≤
            (Finset.univ : Finset (Fin (M N))).card := by simp; omega
        have hZ1 := Finset.embeddingSum_pos (S := Finset.univ.erase k) (T := Finset.univ)
          (fun x _ y _ => (exp_pos _).trans_le (ha x y))
          ((Finset.card_le_card (erase_subset _ _)).trans hST)
        have hZ2 := Finset.embeddingSum_pos (S := Finset.univ.erase k) (T := Finset.univ.erase j₀)
          (fun x _ y _ => (exp_pos _).trans_le (ha x y))
          ((Finset.card_le_card (erase_subset _ _)).trans hST_er)
        have h1 : 0 ≤ rowRatio[a](Finset.univ, Finset.univ, k) ∧
            rowRatio[a](Finset.univ, Finset.univ, k) ≤ (exp (-(β * (N : ℝ))))⁻¹ :=
          ⟨div_nonneg hZ1.le (Finset.embeddingSum_nonneg fun x _ y _ =>
              ((exp_pos _).trans_le (ha x y)).le),
            embeddingSum_erase_row_div_le_inv_of_le (exp_pos _) (Finset.mem_univ k) hST
              (fun x _ y _ => ((exp_pos _).trans_le (ha x y)).le) (fun y _ => ha k y) hZ1.ne'⟩
        have h2 : 0 ≤ rowRatio[a](Finset.univ, Finset.univ.erase j₀, k) ∧
            rowRatio[a](Finset.univ, Finset.univ.erase j₀, k) ≤ (exp (-(β * (N : ℝ))))⁻¹ :=
          ⟨div_nonneg hZ2.le (Finset.embeddingSum_nonneg fun x _ y _ =>
              ((exp_pos _).trans_le (ha x y)).le),
            embeddingSum_erase_row_div_le_inv_of_le (exp_pos _) (Finset.mem_univ k) hST_er
              (fun x _ y _ => ((exp_pos _).trans_le (ha x y)).le) (fun y _ => ha k y) hZ2.ne'⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_sub_le_iff.2 ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩) 2
      have hpt : ∀ (a : Fin N → Fin (M N) → ℝ),
          edist (rowRatio[a](Finset.univ, Finset.univ.erase j₀, k))
            (rowRatio[a](Finset.univ, Finset.univ, k)) ^ 2 =
          ENNReal.ofReal ((rowRatio[a](Finset.univ, Finset.univ, k) -
            rowRatio[a](Finset.univ, Finset.univ.erase j₀, k)) ^ 2) := fun a => by
        rw [edist_comm, edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      simp_rw [hpt]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (Eventually.of_forall fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hdec
    calc ENNReal.ofReal (2 / β ^ 2) *
          ((N : ℝ≥0∞)⁻¹ * ∑ k : Fin N,
            ∫⁻ a, edist (rowRatio[a](Finset.univ, Finset.univ.erase j₀, k))
              (rowRatio[a](Finset.univ, Finset.univ, k)) ^ 2 ∂(P N))
        ≤ ENNReal.ofReal (2 / β ^ 2) *
            ((N : ℝ≥0∞)⁻¹ * ∑ _k : Fin N, ENNReal.ofReal (K / (N : ℝ))) := by
          gcongr with k; exact h748 k
      _ = ENNReal.ofReal ((2 / β ^ 2) * (K / (N : ℝ))) := by
          rw [sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc (N : ℝ≥0∞)⁻¹,
            ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hNpos.ne') (ENNReal.natCast_ne_top N),
            one_mul, ← ENNReal.ofReal_mul (by positivity)]
  have hlim : Tendsto (fun N : ℕ => ENNReal.ofReal ((2 / β ^ 2) * (K / (N : ℝ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (2 / β ^ 2) * (K / (N : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := K)).div_atTop tendsto_natCast_atTop_atTop).const_mul
        (2 / β ^ 2)
    simpa using ENNReal.tendsto_ofReal h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) hbound

/-- **Coupling the law of a single row ratio `w_{N, M}(i)` to `ν'_N`** (for the last step of
Theorem 7.1.2, avoiding Jensen's inequality for random measures).
For `0 < β ≤ α / 80`, `β N ≥ 1`, `M = ⌊N(1 + α)⌋`, and `i : Fin N`,
`Δ(L(w_{N, M}(i)), ν'_N) → 0` as `N → ∞`.
Proof: `w_{N, M}(i) = (∑_l a(i, l) u_{N-1, M}(l))⁻¹`, so by `map_cavityW_insert_eq_map_inv_sum`
its law equals the law of `(∑_l r(l) u_{N-1, M}(l))⁻¹` with `r` independent of `a`. Coupling on
`(P N).prod (Qw N)` with `ν'_N = L((∑_l r(l) u_{N, M}(l))⁻¹)` and applying Proposition 7.4.5
(`integral_sq_inv_sub_inv_le_of_sum_sub_eq_one`, since `u_{N-1, M} ≥ u_{N, M}` and
`∑ (u_{N-1, M} - u_{N, M}) = 1`) gives `Δ(L(w_{N, M}(i)), ν'_N) ≤ C / (α N / 2) → 0`. -/
theorem tendsto_transportCost_law_w_nuPrime {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ80 : β ≤ α / 80) :
    let M (N : ℕ) := ⌊(N : ℝ) * (1 + α)⌋₊
    let P (N : ℕ) := weightMatrixLaw[Fin N, Fin (M N), β * N]
    let Qw (N : ℕ) := Measure.pi fun _ : Fin (M N) => weightLaw[β * N]
    let ν' (N : ℕ) : Measure ℝ :=
      ((P N).prod (Qw N)).map (fun p =>
        (∑ j : Fin (M N), p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹)
    ∀ (i : ∀ N, 0 < N → Fin N),
      Tendsto (fun N =>
        if hN : 0 < N then
          transportCost (fun x y : ℝ => edist x y ^ 2)
            ((P N).map fun a => rowRatio[a](Finset.univ, Finset.univ, i N hN)) (ν' N)
        else 0) atTop (𝓝 0) := by
  intro M P Qw ν' i
  let Cw : ℝ := 6 * (2 * exp 1) ^ 4 + 80 * (2 * exp 1) ^ 6
  have hbound : ∀ᶠ N : ℕ in atTop,
      (if hN : 0 < N then
        transportCost (fun x y : ℝ => edist x y ^ 2)
          ((P N).map fun a => rowRatio[a](Finset.univ, Finset.univ, i N hN)) (ν' N)
      else 0) ≤ ENNReal.ofReal (Cw / (α * (N : ℝ) / 2)) := by
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max (1 / β) (max 2 (6 / α)))
    filter_upwards [eventually_ge_atTop (max N₁ 2)] with N hN
    have hN_ge1 : (N₁ : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_left _ _) hN
    have hN_ge2 : 2 ≤ N := le_trans (le_max_right _ _) hN
    have hNpos : 0 < N := by omega
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hNpos
    have h1β : 1 / β < N := lt_of_lt_of_le ((le_max_left _ _).trans_lt hN₁) hN_ge1
    have h6α : 6 / α < N := lt_of_lt_of_le
      ((le_max_right _ _).trans (le_max_right _ _) |>.trans_lt hN₁) hN_ge1
    have hγ : 1 ≤ β * (N : ℝ) := by have := (div_lt_iff₀ hβ0).1 h1β; linarith
    have hγ0 : 0 < β * (N : ℝ) := zero_lt_one.trans_le hγ
    have hM_ge : (N : ℝ) * (1 + α) - 1 < (M N : ℝ) := Nat.sub_one_lt_floor _
    have hαN : 6 < α * N := (div_lt_iff₀ hα).1 h6α |>.trans_eq (mul_comm _ _)
    have hMN : N ≤ M N := by
      have : (N : ℝ) < (M N : ℝ) := by nlinarith
      exact (Nat.cast_lt.1 this).le
    rw [dite_eq_left hNpos]
    set i₀ : Fin N := i N hNpos
    have : IsProbabilityMeasure weightLaw[β * (N : ℝ)] := isProbabilityMeasure_map_exp_neg_mul _
    have hpos_w : ∀ᵐ t ∂weightLaw[β * (N : ℝ)], 0 < t :=
      (ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ ht => (exp_pos _).trans_le ht.1
    have hST_er : ((Finset.univ : Finset (Fin N)).erase i₀).card ≤
        (Finset.univ : Finset (Fin (M N))).card := by
      simp only [Finset.card_univ, Fintype.card_fin, card_erase_of_mem (Finset.mem_univ i₀)]
      omega
    -- Step 1: Identify `L(w_{N, M}(i₀))` with `L((∑_j r_j u_{N-1, M}(j))⁻¹)`
    have hlaw_eq : (P N).map (fun a => rowRatio[a](Finset.univ, Finset.univ, i₀)) =
        ((P N).prod (Qw N)).map (fun p =>
          (∑ j : Fin (M N), p.2 j * colRatio[p.1](Finset.univ.erase i₀, Finset.univ, j))⁻¹) := by
      have h := map_cavityW_insert_eq_map_inv_sum (ι := Fin N) (κ := Fin (M N))
        (ρ := weightLaw[β * (N : ℝ)]) hpos_w (S := Finset.univ.erase i₀)
        (T := Finset.univ) (i := i₀) (notMem_erase i₀ _) hST_er
      rwa [insert_erase (Finset.mem_univ i₀)] at h
    rw [hlaw_eq]
    -- Step 2: Couple on `(P N).prod (Qw N)` and apply Proposition 7.4.5
    let X : (Fin N → Fin (M N) → ℝ) × (Fin (M N) → ℝ) → ℝ := fun p =>
      (∑ j : Fin (M N), p.2 j * colRatio[p.1](Finset.univ.erase i₀, Finset.univ, j))⁻¹
    let Y : (Fin N → Fin (M N) → ℝ) × (Fin (M N) → ℝ) → ℝ := fun p =>
      (∑ j : Fin (M N), p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹
    have hXm : Measurable X := (Finset.measurable_sum Finset.univ fun j _ =>
      ((measurable_pi_apply j).comp measurable_snd).mul
        (((measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)).comp
          measurable_fst)).inv
    have hYm : Measurable Y := (Finset.measurable_sum Finset.univ fun j _ =>
      ((measurable_pi_apply j).comp measurable_snd).mul
        (((measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)).comp
          measurable_fst)).inv
    refine (transportCost_le_lintegral (P := (P N).prod (Qw N)) (X := X) (Y := Y)
      ⟨hXm.aemeasurable, rfl⟩ ⟨hYm.aemeasurable, rfl⟩ (measurable_edist.pow_const 2)).trans ?_
    rw [lintegral_prod (f := fun p => edist (X p) (Y p) ^ 2)
      ((measurable_edist.comp (hXm.prodMk hYm)).pow_const 2).aemeasurable]
    have hae_pos : ∀ᵐ a ∂(P N), ∀ x y, 0 < a x y :=
      ae_all_iff.2 fun x => ae_all_iff.2 fun y =>
        ((measurePreserving_eval (fun _ : Fin (M N) => weightLaw[β * (N : ℝ)]) y).comp
          (measurePreserving_eval (fun _ : Fin N =>
            Measure.pi fun _ : Fin (M N) => weightLaw[β * (N : ℝ)]) x)).quasiMeasurePreserving.ae
          hpos_w
    set s : ℝ := α * (N : ℝ) / 2 with hs_def
    have hs0 : 0 < s := by positivity
    have hγs : 24 * (β * (N : ℝ)) ≤ s := by dsimp only [s]; nlinarith
    have hs_gap : s + 2 ≤ (M N - N : ℕ) := by
      rw [Nat.cast_sub hMN]; dsimp only [s]; nlinarith
    have hinner : ∀ᵐ a ∂(P N),
        ∫⁻ r, edist (X (a, r)) (Y (a, r)) ^ 2 ∂(Qw N) ≤ ENNReal.ofReal (Cw / s) := by
      filter_upwards [hae_pos] with a ha
      have ha0 : ∀ x ∈ (Finset.univ : Finset (Fin N)),
          ∀ y ∈ (Finset.univ : Finset (Fin (M N))), 0 ≤ a x y := fun x _ y _ => (ha x y).le
      let u₁ : Fin (M N) → ℝ := fun j => colRatio[a](Finset.univ.erase i₀, Finset.univ, j)
      let u₂ : Fin (M N) → ℝ := fun j => colRatio[a](Finset.univ, Finset.univ, j)
      have hZ1 : Z[a](Finset.univ.erase i₀, (Finset.univ : Finset (Fin (M N)))) ≠ 0 :=
        (Finset.embeddingSum_pos (fun x _ y _ => ha x y) hST_er).ne'
      have hZ2 : Z[a]((Finset.univ : Finset (Fin N)), (Finset.univ : Finset (Fin (M N)))) ≠ 0 :=
        (Finset.embeddingSum_pos (fun x _ y _ => ha x y) (by simpa using hMN)).ne'
      have hu1_0 : 0 ≤ u₁ := fun j => embeddingSum_erase_div_nonneg fun x _ y _ => (ha x y).le
      have hu1_1 : u₁ ≤ 1 := fun j => embeddingSum_erase_div_le_one fun x _ y _ => (ha x y).le
      have hu2_0 : 0 ≤ u₂ := fun j => embeddingSum_erase_div_nonneg fun x _ y _ => (ha x y).le
      have hu2_1 : u₂ ≤ 1 := fun j => embeddingSum_erase_div_le_one fun x _ y _ => (ha x y).le
      have hsum1 : ∑ j : Fin (M N), u₁ j = (M N - (N - 1) : ℕ) := by
        simpa [u₁, Finset.card_univ, Fintype.card_fin, card_erase_of_mem (Finset.mem_univ i₀)]
          using sum_embeddingSum_erase_div (S := Finset.univ.erase i₀) (T := Finset.univ) a hZ1
      have hsum2 : ∑ j : Fin (M N), u₂ j = (M N - N : ℕ) := by
        simpa [u₂, Finset.card_univ, Fintype.card_fin]
          using sum_embeddingSum_erase_div (S := Finset.univ) (T := Finset.univ) a hZ2
      have hu2_le_u1 : ∀ j : Fin (M N), u₂ j ≤ u₁ j := fun j =>
        embeddingSum_erase_div_le_erase_row_div (fun x _ y _ => (ha x y).le) i₀ j
      have hdiff_sum : ∑ j : Fin (M N), (u₁ j - u₂ j) = 1 := by
        rw [sum_sub_distrib, hsum1, hsum2]
        have h1 : (M N - (N - 1) : ℕ) = (M N - N) + 1 := by omega
        rw [h1, Nat.cast_add, Nat.cast_one]; ring
      have h01 : ∀ᵐ t ∂weightLaw[β * (N : ℝ)], t ∈ Icc (0 : ℝ) 1 :=
        (ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ ht => ⟨(exp_pos _).le.trans ht.1, ht.2⟩
      have hθs : 12 ≤ (2 * (β * (N : ℝ)))⁻¹ * s := by
        rw [← div_eq_inv_mul]; exact (le_div_iff₀ (by positivity)).2 (by linarith)
      have hsum1_ge : s + 2 ≤ ∑ j : Fin (M N), u₁ j := by
        rw [hsum1]; exact hs_gap.trans (Nat.cast_le.2 (by omega))
      have hsum2_ge : s + 2 ≤ ∑ j : Fin (M N), u₂ j := by rw [hsum2]; exact hs_gap
      have hprop := integral_sq_inv_sub_inv_le_of_sum_sub_eq_one (ι := Fin (M N)) h01
        (integral_map_exp_neg_mul_le hγ0) (integral_sq_map_exp_neg_mul_le hγ0)
        (by positivity : (0 : ℝ) ≤ (2 * (β * (N : ℝ)))⁻¹)
        (fun t ht => integral_exp_neg_mul_map_exp_neg_mul_le hγ ht)
        (fun j => ⟨hu1_0 j, hu1_1 j⟩) (fun j => ⟨hu2_0 j, hu2_1 j⟩)
        hu2_le_u1 hdiff_sum hsum2_ge hθs
      -- Integrability of `(X (a, r) - Y (a, r)) ^ 2` under `Qw N`
      have hlo_r : ∀ᵐ r ∂(Qw N), ∀ j : Fin (M N), exp (-(β * (N : ℝ))) ≤ r j :=
        ae_all_iff.2 fun j => (measurePreserving_eval (fun _ : Fin (M N) =>
          weightLaw[β * (N : ℝ)]) j).quasiMeasurePreserving.ae
          ((ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ ht => ht.1)
      have hint_r : Integrable (fun r : Fin (M N) → ℝ => (X (a, r) - Y (a, r)) ^ 2) (Qw N) := by
        refine Integrable.of_bound (by fun_prop) ((2 * (exp (-(β * (N : ℝ))) * s)⁻¹) ^ 2)
          (hlo_r.mono fun r hr => ?_)
        have hS1 : exp (-(β * (N : ℝ))) * s ≤ ∑ j : Fin (M N), r j * u₁ j := calc
          exp (-(β * (N : ℝ))) * s ≤ exp (-(β * (N : ℝ))) * ∑ j, u₁ j :=
            mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
          _ = ∑ j, exp (-(β * (N : ℝ))) * u₁ j := mul_sum _ _ _
          _ ≤ ∑ j, r j * u₁ j := sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hr j) (hu1_0 j)
        have hS2 : exp (-(β * (N : ℝ))) * s ≤ ∑ j : Fin (M N), r j * u₂ j := calc
          exp (-(β * (N : ℝ))) * s ≤ exp (-(β * (N : ℝ))) * ∑ j, u₂ j :=
            mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
          _ = ∑ j, exp (-(β * (N : ℝ))) * u₂ j := mul_sum _ _ _
          _ ≤ ∑ j, r j * u₂ j := sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hr j) (hu2_0 j)
        have hp : 0 < exp (-(β * (N : ℝ))) * s := mul_pos (exp_pos _) hs0
        have h1 : 0 ≤ X (a, r) ∧ X (a, r) ≤ (exp (-(β * (N : ℝ))) * s)⁻¹ :=
          ⟨inv_nonneg.2 (hp.le.trans hS1), inv_anti₀ hp hS1⟩
        have h2 : 0 ≤ Y (a, r) ∧ Y (a, r) ≤ (exp (-(β * (N : ℝ))) * s)⁻¹ :=
          ⟨inv_nonneg.2 (hp.le.trans hS2), inv_anti₀ hp hS2⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_sub_le_iff.2 ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩) 2
      have hpt : ∀ r, edist (X (a, r)) (Y (a, r)) ^ 2 =
          ENNReal.ofReal ((X (a, r) - Y (a, r)) ^ 2) := fun r => by
        rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      simp_rw [hpt]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_r (Eventually.of_forall fun _ => sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcomm : ∫ r, (X (a, r) - Y (a, r)) ^ 2 ∂(Qw N) =
          ∫ r, (1 / ∑ j, u₁ j * r j - 1 / ∑ j, u₂ j * r j) ^ 2 ∂(Qw N) := by
        refine integral_congr_ae (Eventually.of_forall fun r => ?_)
        simp only [X, Y, u₁, u₂, one_div]
        congr 2 <;> (congr 1; exact sum_congr rfl fun j _ => mul_comm _ _)
      rw [hcomm]
      refine hprop.trans ?_
      -- Bound the 3-term RHS by `Cw / s` using `γ ≥ 1` and `24 γ ≤ s`
      set γ := β * (N : ℝ)
      have h1 : (1 / γ) ^ 2 ≤ 1 / γ := by
        have := one_div_le_one_div_of_le zero_lt_one hγ
        simpa [pow_two] using mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ 1 / γ)
      have hm : (1 / γ) ^ 2 + 1 / (2 * γ) ≤ 3 / (2 * γ) := by
        calc (1 / γ) ^ 2 + 1 / (2 * γ) ≤ 1 / γ + 1 / (2 * γ) := add_le_add h1 le_rfl
          _ = 3 / (2 * γ) := by field_simp; ring
      have hpow : ∀ n : ℕ,
          (exp 1 / ((2 * γ)⁻¹ * s)) ^ n = (2 * exp 1) ^ n * (γ / s) ^ n := fun n => by
        rw [← mul_pow]; congr 1; field_simp
      have hratio : γ / s ≤ 1 := (div_le_one hs0).2 (by linarith)
      have hs1 : 1 ≤ s := by linarith
      have hleft : 4 * (exp 1 / ((2 * γ)⁻¹ * s)) ^ 4 * ((1 / γ) ^ 2 + 1 / (2 * γ)) ≤
          6 * (2 * exp 1) ^ 4 / s := by
        calc 4 * (exp 1 / ((2 * γ)⁻¹ * s)) ^ 4 * ((1 / γ) ^ 2 + 1 / (2 * γ))
            ≤ 4 * (exp 1 / ((2 * γ)⁻¹ * s)) ^ 4 * (3 / (2 * γ)) :=
              mul_le_mul_of_nonneg_left hm (by positivity)
          _ = (6 * (2 * exp 1) ^ 4 / s) * (γ / s) ^ 3 := by rw [hpow]; field_simp; ring
          _ ≤ 6 * (2 * exp 1) ^ 4 / s :=
              mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hratio)
      have hright : 80 * (1 / γ) ^ 2 * (exp 1 / ((2 * γ)⁻¹ * s)) ^ 6 ≤
          80 * (2 * exp 1) ^ 6 / s := by
        have hrew : 80 * (1 / γ) ^ 2 * (exp 1 / ((2 * γ)⁻¹ * s)) ^ 6 =
            (80 * (2 * exp 1) ^ 6 / s) * ((γ / s) ^ 4 * (1 / s)) := by rw [hpow]; field_simp
        rw [hrew]
        refine mul_le_of_le_one_right (by positivity) ?_
        calc (γ / s) ^ 4 * (1 / s) ≤ 1 * 1 :=
              mul_le_mul (pow_le_one₀ (by positivity) hratio) ((div_le_one hs0).2 hs1)
                (by positivity) zero_le_one
          _ = 1 := one_mul 1
      rw [show Cw / s = 6 * (2 * exp 1) ^ 4 / s + 80 * (2 * exp 1) ^ 6 / s by
        dsimp only [Cw]; ring]
      linarith
    calc ∫⁻ a, ∫⁻ r, edist (X (a, r)) (Y (a, r)) ^ 2 ∂(Qw N) ∂(P N)
        ≤ ∫⁻ _ : Fin N → Fin (M N) → ℝ, ENNReal.ofReal (Cw / s) ∂(P N) := lintegral_mono_ae hinner
      _ = ENNReal.ofReal (Cw / s) := by simp
  have hlim : Tendsto (fun N : ℕ => ENNReal.ofReal (Cw / (α * (N : ℝ) / 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => Cw / (α * (N : ℝ) / 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.const_mul_atTop hα).atTop_div_const two_pos)
    simpa using ENNReal.tendsto_ofReal h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) hbound

/-- **Step of Talagrand, Proposition 7.6.4 (subsequence form, not the printed (7.85)):**
along any subsequence `(ψ k)` along which `μ' (ψ k) → μ` in `Δ` and
`E Δ(μ_emp (ψ k), μ' (ψ k)) → 0`, if `Aμ` satisfies (7.82) for `μ` (with
`∫ x dμ = α / (1 + α)`), then `Δ(ν' (ψ k), Aμ) → 0`. -/
theorem tendsto_transportCost_nuPrime_rowRatioLimitLaw_subseq
    {α β K₁ L₁ L₂ : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ80 : β ≤ α / 80)
    {μ Aμ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure Aμ]
    (hμ_mean : ∫ x, x ∂μ = α / (1 + α))
    (hAμ : IsRowRatioLimitLaw α (min α 1) (1 + α) β K₁ L₁ L₂ μ Aμ)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (h751_u : Tendsto (fun N : ℕ =>
      let M := ⌊(N : ℝ) * (1 + α)⌋₊
      let P := weightMatrixLaw[Fin N, Fin M, β * N]
      let Qu := Measure.pi fun _ : Fin N => weightLaw[β * N]
      let μ' := (P.prod Qu).map (fun p =>
        (1 + ∑ k : Fin N, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ, k))⁻¹)
      ∫⁻ a, transportCost (fun x y : ℝ => edist x y ^ 2)
        (empiricalMeasure (fun j : Fin M => colRatio[a](Finset.univ, Finset.univ, j))) μ' ∂P)
      atTop (𝓝 0))
    (hμ_lim : Tendsto (fun k =>
      let N := ψ k
      let M := ⌊(N : ℝ) * (1 + α)⌋₊
      let P := weightMatrixLaw[Fin N, Fin M, β * N]
      let Qu := Measure.pi fun _ : Fin N => weightLaw[β * N]
      let μ' := (P.prod Qu).map (fun p =>
        (1 + ∑ k : Fin N, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ, k))⁻¹)
      transportCost (fun x y : ℝ => edist x y ^ 2) μ' μ) atTop (𝓝 0)) :
    Tendsto (fun k =>
      let N := ψ k
      let M := ⌊(N : ℝ) * (1 + α)⌋₊
      let P := weightMatrixLaw[Fin N, Fin M, β * N]
      let Qw := Measure.pi fun _ : Fin M => weightLaw[β * N]
      let ν' := (P.prod Qw).map (fun p =>
        (∑ j : Fin M, p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹)
      transportCost (fun x y : ℝ => edist x y ^ 2) ν' Aμ) atTop (𝓝 0) := by
  let M (N : ℕ) := ⌊(N : ℝ) * (1 + α)⌋₊
  let P (N : ℕ) := weightMatrixLaw[Fin N, Fin (M N), β * N]
  let Qu (N : ℕ) := Measure.pi fun _ : Fin N => weightLaw[β * N]
  let Qw (N : ℕ) := Measure.pi fun _ : Fin (M N) => weightLaw[β * N]
  let μ_emp (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : Measure ℝ :=
    empiricalMeasure (fun j : Fin (M N) => colRatio[a](Finset.univ, Finset.univ, j))
  let μ' (N : ℕ) : Measure ℝ :=
    ((P N).prod (Qu N)).map (fun p =>
      (1 + ∑ k : Fin N, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ, k))⁻¹)
  let ν' (N : ℕ) : Measure ℝ :=
    ((P N).prod (Qw N)).map (fun p =>
      (∑ j : Fin (M N), p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹)
  let α₀ : ℝ := min α 1
  have hα₀_mean : α₀ / 4 < α / (1 + α) := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by positivity)]
    rcases le_total α 1 with h1 | h1
    · have : α₀ = α := min_eq_left h1; rw [this]; nlinarith
    · have : α₀ = 1 := min_eq_right h1; rw [this]; nlinarith
  let Cν : ℝ :=
    2 * (2 * exp 1) ^ 4 * (1 + α) * β ^ 3 / (α / 2) ^ 4 +
    80 * (2 * exp 1) ^ 6 * (1 + α) ^ 2 * β ^ 4 / (α / 2) ^ 6
  have hN_ev : ∀ᶠ k : ℕ in atTop,
      let N := ψ k
      1 ≤ β * (N : ℝ) ∧ 1 ≤ N ∧ N ≤ M N ∧ (M N : ℝ) ≤ (1 + α) * N ∧
      α * (N : ℝ) / 2 + 2 ≤ (M N - N : ℕ) ∧
      α₀ / 4 ≤ ((M N - N : ℕ) : ℝ) / (M N : ℝ) := by
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt
      (max (1 / β) (max 2 (max (6 / α) (2 / (α / (1 + α) - α₀ / 4)))))
    filter_upwards [hψ.tendsto_atTop.eventually (eventually_ge_atTop (max N₁ 2))] with k hN
    set N := ψ k
    have hN_ge1 : (N₁ : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_left _ _) hN
    have hN_ge2 : 2 ≤ N := le_trans (le_max_right _ _) hN
    have h1β : 1 / β < N := lt_of_lt_of_le ((le_max_left _ _).trans_lt hN₁) hN_ge1
    have h6α : 6 / α < N := lt_of_lt_of_le
      (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hN₁) hN_ge1
    have hgap_α : 2 / (α / (1 + α) - α₀ / 4) < N := lt_of_lt_of_le
      (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hN₁) hN_ge1
    have hγ : 1 ≤ β * (N : ℝ) := by have := (div_lt_iff₀ hβ0).1 h1β; linarith
    have hM_le : (M N : ℝ) ≤ (N : ℝ) * (1 + α) := Nat.floor_le (by positivity)
    have hM_ge : (N : ℝ) * (1 + α) - 1 < (M N : ℝ) := Nat.sub_one_lt_floor _
    have hαN : 6 < α * N := (div_lt_iff₀ hα).1 h6α |>.trans_eq (mul_comm _ _)
    have hMN : N ≤ M N := by
      have : (N : ℝ) < (M N : ℝ) := by nlinarith
      exact (Nat.cast_lt.1 this).le
    have hM0 : (0 : ℝ) < M N := by linarith [show (0 : ℝ) < N by positivity]
    refine ⟨hγ, by omega, hMN, by linarith, by rw [Nat.cast_sub hMN]; nlinarith, ?_⟩
    rw [Nat.cast_sub hMN, le_div_iff₀ hM0]
    have h1 : 2 < (α / (1 + α) - α₀ / 4) * N := by
      have := (div_lt_iff₀ (sub_pos.2 hα₀_mean)).1 hgap_α; linarith
    have h2 : α₀ / 4 * (M N : ℝ) ≤ α₀ / 4 * ((N : ℝ) * (1 + α)) :=
      mul_le_mul_of_nonneg_left hM_le (by positivity)
    have h3 : α * N - 1 < (M N : ℝ) - N := by linarith
    have h4 : α₀ / 4 * ((N : ℝ) * (1 + α)) ≤ α * N - 2 := by
      have h5 := mul_le_mul_of_nonneg_right h1.le (show (0 : ℝ) ≤ 1 + α by positivity)
      have heq : (α / (1 + α) - α₀ / 4) * (N : ℝ) * (1 + α) =
          α * N - α₀ / 4 * ((N : ℝ) * (1 + α)) := by field_simp
      linarith [show 2 ≤ 2 * (1 + α) by nlinarith]
    linarith
  -- Step 1: Pick a good `a` via Lemma 7.5.12 and `Δ(μ_emp a, μ') ≤ E Δ + (k+1)⁻¹`
  have hbound : ∀ᶠ k : ℕ in atTop,
      transportCost (fun x y : ℝ => edist x y ^ 2) (ν' (ψ k)) Aμ ≤
        2 * (ENNReal.ofReal Cν * (2 * ((∫⁻ b, transportCost (fun x y : ℝ => edist x y ^ 2)
              (μ_emp (ψ k) b) (μ' (ψ k)) ∂(P (ψ k))) + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ +
            ∫⁻ b, transportCost (fun x y : ℝ => edist x y ^ 2)
              (μ_emp (ψ k) b) (μ' (ψ k)) ∂(P (ψ k)))) +
          (ENNReal.ofReal (K₁ * (1 / (ψ k : ℝ) + |(M (ψ k) : ℝ) / (ψ k : ℝ) - (1 + α)|) +
              L₁ * β ^ 2 * (∫ x, x ∂μ - ((M (ψ k) - ψ k : ℕ) : ℝ) / (M (ψ k) : ℝ)) ^ 2) +
            ENNReal.ofReal (L₂ * β ^ 3) * (2 * (transportCost (fun x y : ℝ => edist x y ^ 2)
                (μ' (ψ k)) μ +
              ((∫⁻ b, transportCost (fun x y : ℝ => edist x y ^ 2)
                (μ_emp (ψ k) b) (μ' (ψ k)) ∂(P (ψ k))) + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹))))) := by
    filter_upwards [hN_ev] with k ⟨hγ, hN1, hMN, hMle, hs, hmean_lb⟩
    set N := ψ k
    have hγ0 : 0 < β * (N : ℝ) := zero_lt_one.trans_le hγ
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    have hγs : 24 * (β * (N : ℝ)) ≤ α * (N : ℝ) / 2 := by nlinarith
    have : IsProbabilityMeasure weightLaw[β * (N : ℝ)] := isProbabilityMeasure_map_exp_neg_mul _
    have hμ'p : IsProbabilityMeasure (μ' N) := ⟨by
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hpos_w : ∀ᵐ t ∂weightLaw[β * (N : ℝ)], 0 < t :=
      (ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ ht => (exp_pos _).trans_le ht.1
    have hPpos : ∀ᵐ a ∂(P N), ∀ x y, 0 < a x y :=
      ae_all_iff.2 fun x => ae_all_iff.2 fun y =>
        ((measurePreserving_eval (fun _ : Fin (M N) => weightLaw[β * (N : ℝ)]) y).comp
          (measurePreserving_eval (fun _ : Fin N =>
            Measure.pi fun _ : Fin (M N) => weightLaw[β * (N : ℝ)]) x)).quasiMeasurePreserving.ae
          hpos_w
    -- Lemma 7.5.12 a.e.
    have h7512 : ∀ᵐ a ∂(P N),
        (∀ x y, 0 < a x y) ∧
        transportCost (fun x y : ℝ => edist x y ^ 2)
          ((Qw N).map (fun r =>
            (∑ j : Fin (M N), r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹))
          (ν' N) ≤
        ENNReal.ofReal Cν *
          ∫⁻ a', transportCost (fun x y : ℝ => edist x y ^ 2) (μ_emp N a) (μ_emp N a') ∂(P N) := by
      refine hPpos.and ?_
      let X : (Fin N → Fin (M N) → ℝ) → Fin (M N) → ℝ :=
        fun a j => colRatio[a](Finset.univ, Finset.univ, j)
      let F : (Fin (M N) → ℝ) → (Fin (M N) → ℝ) → ℝ := fun r u => (∑ j : Fin (M N), r j * u j)⁻¹
      have hX : Measurable X := measurable_pi_iff.2 fun j =>
        (measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)
      have hF : Measurable (Function.uncurry F) :=
        (Finset.measurable_sum Finset.univ fun j _ =>
          ((measurable_pi_apply j).comp measurable_fst).mul
            ((measurable_pi_apply j).comp measurable_snd)).inv
      have hperm : ∀ (τ : Equiv.Perm (Fin (M N))) (r u : Fin (M N) → ℝ),
          F (r ∘ τ) u = F r (u ∘ τ.symm) := fun τ r u => by
        dsimp only [F]; congr 1; exact Fintype.sum_equiv τ _ _ fun j => by simp
      let A : Set (Fin (M N) → ℝ) :=
        {u | (∀ j, u j ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ j, u j = (M N - N : ℕ)}
      have hAperm : ∀ (τ : Equiv.Perm (Fin (M N))) {u : Fin (M N) → ℝ}, u ∈ A → u ∘ τ ∈ A :=
        fun τ u ⟨hu01, husum⟩ => ⟨fun j => hu01 (τ j),
          (Fintype.sum_equiv τ _ _ fun _ => rfl).trans husum⟩
      have hXA : ∀ᵐ a ∂(P N), X a ∈ A := hPpos.mono fun a ha => by
        have hZ : Z[a]((Finset.univ : Finset (Fin N)), (Finset.univ : Finset (Fin (M N)))) ≠ 0 :=
          (Finset.embeddingSum_pos (fun x _ y _ => ha x y) (by simpa using hMN)).ne'
        exact ⟨fun j => ⟨embeddingSum_erase_div_nonneg fun x _ y _ => (ha x y).le,
            embeddingSum_erase_div_le_one fun x _ y _ => (ha x y).le⟩,
          by simpa [X, Finset.card_univ, Fintype.card_fin] using sum_embeddingSum_erase_div a hZ⟩
      have hC : ∀ u ∈ A, ∀ u' ∈ A,
          ∫⁻ r, edist (F r u) (F r u') ^ 2 ∂(Qw N) ≤
            ENNReal.ofReal Cν *
              ((Fintype.card (Fin (M N)) : ℝ≥0∞)⁻¹ *
                ∑ j : Fin (M N), edist (u j) (u' j) ^ 2) := by
        intro u ⟨hu01, husum⟩ u' ⟨hu'01, hu'sum⟩
        have : Nonempty (Fin (M N)) := ⟨⟨0, by omega⟩⟩
        have hlin := lintegral_edist_sq_inv_sum_le_uniformCost (κ := Fin (M N)) hγ hγs
          hu01 hu'01 (husum.trans hu'sum.symm) (by rw [husum]; exact hs)
        refine hlin.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
        rw [Fintype.card_fin]
        have h1 : 2 * (2 * exp 1) ^ 4 * (M N : ℝ) * (β * (N : ℝ)) ^ 3 / (α * (N : ℝ) / 2) ^ 4 ≤
            2 * (2 * exp 1) ^ 4 * (1 + α) * β ^ 3 / (α / 2) ^ 4 := by
          have heq : 2 * (2 * exp 1) ^ 4 * ((1 + α) * (N : ℝ)) * (β * (N : ℝ)) ^ 3 /
              (α * (N : ℝ) / 2) ^ 4 =
              2 * (2 * exp 1) ^ 4 * (1 + α) * β ^ 3 / (α / 2) ^ 4 := by field_simp
          rw [← heq]; gcongr
        have h2 : 80 * (2 * exp 1) ^ 6 * (M N : ℝ) ^ 2 * (β * (N : ℝ)) ^ 4 /
            (α * (N : ℝ) / 2) ^ 6 ≤
            80 * (2 * exp 1) ^ 6 * (1 + α) ^ 2 * β ^ 4 / (α / 2) ^ 6 := by
          have heq : 80 * (2 * exp 1) ^ 6 * ((1 + α) * (N : ℝ)) ^ 2 * (β * (N : ℝ)) ^ 4 /
              (α * (N : ℝ) / 2) ^ 6 =
              80 * (2 * exp 1) ^ 6 * (1 + α) ^ 2 * β ^ 4 / (α / 2) ^ 6 := by field_simp
          rw [← heq]; gcongr
        exact add_le_add h1 h2
      exact ae_transportCost_edist_sq_map_le_of_perm_invariant (P N) weightLaw[β * (N : ℝ)]
        X hX F hF hperm hAperm hXA hC
    -- Pick one `a` with `h7512` and `Δ(μ_emp N a, μ' N) ≤ I + (k + 1)⁻¹`
    set I := ∫⁻ b, transportCost (fun x y : ℝ => edist x y ^ 2) (μ_emp N b) (μ' N) ∂(P N)
    have hex : ∃ a : Fin N → Fin (M N) → ℝ, (∀ x y, 0 < a x y) ∧
        transportCost (fun x y : ℝ => edist x y ^ 2)
          ((Qw N).map (fun r =>
            (∑ j : Fin (M N), r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹))
          (ν' N) ≤
          ENNReal.ofReal Cν *
            ∫⁻ a', transportCost (fun x y : ℝ => edist x y ^ 2) (μ_emp N a) (μ_emp N a') ∂(P N) ∧
        transportCost (fun x y : ℝ => edist x y ^ 2) (μ_emp N a) (μ' N) ≤
          I + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      by_contra! hall
      rcases eq_or_ne I ⊤ with htop | hfin
      · obtain ⟨a, ha1, ha2⟩ := h7512.exists
        have hlt := hall a ha1 ha2; rw [htop, top_add] at hlt; exact not_top_lt hlt
      · have hge : I + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ I := calc
          I + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ = ∫⁻ _ : Fin N → Fin (M N) → ℝ,
              (I + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) ∂(P N) := by
            rw [lintegral_const, measure_univ, mul_one]
          _ ≤ I := lintegral_mono_ae (h7512.mono fun a ⟨h1, h2⟩ => (hall a h1 h2).le)
        have hpos_k : (0 : ℝ≥0∞) < ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
          ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)
        exact (ENNReal.lt_add_right hfin hpos_k.ne').not_ge hge
    obtain ⟨a, ha_pos, ha_7512, ha_emp⟩ := hex
    let νbar := (Qw N).map (fun r =>
      (∑ j : Fin (M N), r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹)
    have : IsProbabilityMeasure νbar := ⟨by
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    -- Glue `ν' N - νbar - Aμ`
    have h1 : transportCost (fun x y : ℝ => edist x y ^ 2) (ν' N) νbar ≤
        ENNReal.ofReal Cν * (2 * (I + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ + I)) := by
      have hsymm : transportCost (fun x y : ℝ => edist x y ^ 2) (ν' N) νbar =
          transportCost (fun x y : ℝ => edist x y ^ 2) νbar (ν' N) := by
        rw [transportCost_edist_sq_comm]
      rw [hsymm]
      refine ha_7512.trans (mul_le_mul_right ?_ _)
      have hpt : ∀ a' : Fin N → Fin (M N) → ℝ,
          transportCost (fun x y : ℝ => edist x y ^ 2) (μ_emp N a) (μ_emp N a') ≤
            2 * transportCost (fun x y : ℝ => edist x y ^ 2) (μ_emp N a) (μ' N) +
            2 * transportCost (fun x y : ℝ => edist x y ^ 2) (μ_emp N a') (μ' N) := fun a' => by
        have hsymm' : transportCost (fun x y : ℝ => edist x y ^ 2) (μ' N) (μ_emp N a') =
            transportCost (fun x y : ℝ => edist x y ^ 2) (μ_emp N a') (μ' N) := by
          rw [transportCost_edist_sq_comm]
        rw [← mul_add, ← hsymm']
        exact transportCost_edist_sq_le_two_mul_add _ (μ' N) _
      refine (lintegral_mono hpt).trans ?_
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul' _ _ (ENNReal.ofNat_ne_top (n := 2)), mul_add]
      gcongr
    have h2 : transportCost (fun x y : ℝ => edist x y ^ 2) νbar Aμ ≤
        ENNReal.ofReal (K₁ * (1 / (N : ℝ) + |(M N : ℝ) / (N : ℝ) - (1 + α)|) +
          L₁ * β ^ 2 * (∫ x, x ∂μ - ((M N - N : ℕ) : ℝ) / (M N : ℝ)) ^ 2) +
        ENNReal.ofReal (L₂ * β ^ 3) * (2 * (transportCost (fun x y : ℝ => edist x y ^ 2) (μ' N) μ +
          (I + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹))) := by
      have hsymm : transportCost (fun x y : ℝ => edist x y ^ 2) νbar Aμ =
          transportCost (fun x y : ℝ => edist x y ^ 2) Aμ νbar := by
        rw [transportCost_edist_sq_comm]
      rw [hsymm]
      have hZ : Z[a]((Finset.univ : Finset (Fin N)), (Finset.univ : Finset (Fin (M N)))) ≠ 0 :=
        (Finset.embeddingSum_pos (fun x _ y _ => ha_pos x y) (by simpa using hMN)).ne'
      have hsum := sum_embeddingSum_erase_div (S := Finset.univ) (T := Finset.univ) a hZ
      simp only [Finset.card_univ, Fintype.card_fin] at hsum
      have hmean_eq : (M N : ℝ)⁻¹ * ∑ j : Fin (M N), colRatio[a](Finset.univ, Finset.univ, j) =
          ((M N - N : ℕ) : ℝ) / (M N : ℝ) := by rw [hsum, div_eq_inv_mul]
      have h782 := hAμ hγ hMN hMle
        (u := fun j : Fin (M N) => colRatio[a](Finset.univ, Finset.univ, j))
        (fun j => embeddingSum_erase_div_nonneg fun x _ y _ => (ha_pos x y).le)
        (fun j => embeddingSum_erase_div_le_one fun x _ y _ => (ha_pos x y).le)
        (hmean_eq ▸ hmean_lb)
      rw [hmean_eq] at h782
      refine h782.trans (add_le_add le_rfl (mul_le_mul_right ?_ _))
      have hsymm1 : transportCost (fun x y : ℝ => edist x y ^ 2) μ (μ' N) =
          transportCost (fun x y : ℝ => edist x y ^ 2) (μ' N) μ := by
        rw [transportCost_edist_sq_comm]
      have hsymm2 : transportCost (fun x y : ℝ => edist x y ^ 2) (μ' N) (μ_emp N a) =
          transportCost (fun x y : ℝ => edist x y ^ 2) (μ_emp N a) (μ' N) := by
        rw [transportCost_edist_sq_comm]
      refine (transportCost_edist_sq_le_two_mul_add μ (μ' N) (μ_emp N a)).trans ?_
      rw [hsymm1, hsymm2]
      gcongr
    exact (transportCost_edist_sq_le_two_mul_add (ν' N) νbar Aμ).trans
      (mul_le_mul_right (add_le_add h1 h2) 2)
  -- Step 2: Show the RHS tends to 0 as `k → ∞`
  have hinv : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hE_u : Tendsto (fun k => ∫⁻ b, transportCost (fun x y : ℝ => edist x y ^ 2)
      (μ_emp (ψ k) b) (μ' (ψ k)) ∂(P (ψ k))) atTop (𝓝 0) :=
    h751_u.comp hψ.tendsto_atTop
  have hN_top : Tendsto (fun k => (ψ k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop
  have h1N : Tendsto (fun k => (1 : ℝ) / (ψ k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN_top
  have hMN_lim : Tendsto (fun k => (M (ψ k) : ℝ) / (ψ k : ℝ)) atTop (𝓝 (1 + α)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1N
    filter_upwards [hN_ev] with k ⟨_, hN1, _, _, _, _⟩
    set N := ψ k
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    have hfl1 : (M N : ℝ) ≤ (N : ℝ) * (1 + α) := Nat.floor_le (by positivity)
    have hfl2 : (N : ℝ) * (1 + α) - 1 < (M N : ℝ) := by
      linarith [Nat.lt_floor_add_one ((N : ℝ) * (1 + α))]
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hN0]
      have : (-(1 / (N : ℝ)) + (1 + α)) * (N : ℝ) = (N : ℝ) * (1 + α) - 1 := by field_simp; ring
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hN0]
      have : (1 / (N : ℝ) + (1 + α)) * (N : ℝ) = (N : ℝ) * (1 + α) + 1 := by field_simp; ring
      linarith
  have hratio0 : Tendsto (fun k => |(M (ψ k) : ℝ) / (ψ k : ℝ) - (1 + α)|) atTop (𝓝 0) := by
    simpa using (hMN_lim.sub (tendsto_const_nhds (x := 1 + α))).abs
  have hmean_diff : Tendsto (fun k =>
      (∫ x, x ∂μ - ((M (ψ k) - ψ k : ℕ) : ℝ) / (M (ψ k) : ℝ)) ^ 2) atTop (𝓝 0) := by
    have heq : ∀ᶠ k in atTop, ((M (ψ k) - ψ k : ℕ) : ℝ) / (M (ψ k) : ℝ) =
        1 - ((M (ψ k) : ℝ) / (ψ k : ℝ))⁻¹ := by
      filter_upwards [hN_ev] with k ⟨_, hN1, hMN, _, _, _⟩
      have hN0 : (0 : ℝ) < ψ k := Nat.cast_pos.2 (by omega)
      have hM0 : (0 : ℝ) < M (ψ k) := Nat.cast_pos.2 (by omega)
      rw [Nat.cast_sub hMN]; field_simp
    have h1 : Tendsto (fun k => 1 - ((M (ψ k) : ℝ) / (ψ k : ℝ))⁻¹) atTop (𝓝 (α / (1 + α))) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hMN_lim.inv₀ (by positivity))
      rwa [show (1 : ℝ) - (1 + α)⁻¹ = α / (1 + α) by field_simp; ring] at h
    have h2 : Tendsto (fun k => ((M (ψ k) - ψ k : ℕ) : ℝ) / (M (ψ k) : ℝ))
        atTop (𝓝 (α / (1 + α))) := h1.congr' (heq.mono fun _ h => h.symm)
    rw [hμ_mean]
    simpa using ((tendsto_const_nhds (x := α / (1 + α))).sub h2).pow 2
  have hrhs_lim : Tendsto (fun k =>
      2 * (ENNReal.ofReal Cν * (2 * ((∫⁻ b, transportCost (fun x y : ℝ => edist x y ^ 2)
            (μ_emp (ψ k) b) (μ' (ψ k)) ∂(P (ψ k))) + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ +
          ∫⁻ b, transportCost (fun x y : ℝ => edist x y ^ 2)
            (μ_emp (ψ k) b) (μ' (ψ k)) ∂(P (ψ k)))) +
        (ENNReal.ofReal (K₁ * (1 / (ψ k : ℝ) + |(M (ψ k) : ℝ) / (ψ k : ℝ) - (1 + α)|) +
            L₁ * β ^ 2 * (∫ x, x ∂μ - ((M (ψ k) - ψ k : ℕ) : ℝ) / (M (ψ k) : ℝ)) ^ 2) +
          ENNReal.ofReal (L₂ * β ^ 3) * (2 * (transportCost (fun x y : ℝ => edist x y ^ 2)
              (μ' (ψ k)) μ +
            ((∫⁻ b, transportCost (fun x y : ℝ => edist x y ^ 2)
              (μ_emp (ψ k) b) (μ' (ψ k)) ∂(P (ψ k))) + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹))))))
      atTop (𝓝 0) := by
    have hp1 : Tendsto (fun k => ENNReal.ofReal Cν *
        (2 * ((∫⁻ b, transportCost (fun x y : ℝ => edist x y ^ 2)
              (μ_emp (ψ k) b) (μ' (ψ k)) ∂(P (ψ k))) + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ +
            ∫⁻ b, transportCost (fun x y : ℝ => edist x y ^ 2)
              (μ_emp (ψ k) b) (μ' (ψ k)) ∂(P (ψ k))))) atTop (𝓝 0) := by
      have ha := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞)) ((hE_u.add hinv).add hE_u)
        (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
      have hb := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal Cν) ha
        (Or.inr ENNReal.ofReal_ne_top)
      simpa using hb
    have hp2 : Tendsto (fun k =>
        ENNReal.ofReal (K₁ * (1 / (ψ k : ℝ) + |(M (ψ k) : ℝ) / (ψ k : ℝ) - (1 + α)|) +
            L₁ * β ^ 2 * (∫ x, x ∂μ - ((M (ψ k) - ψ k : ℕ) : ℝ) / (M (ψ k) : ℝ)) ^ 2) +
          ENNReal.ofReal (L₂ * β ^ 3) * (2 * (transportCost (fun x y : ℝ => edist x y ^ 2)
              (μ' (ψ k)) μ +
            ((∫⁻ b, transportCost (fun x y : ℝ => edist x y ^ 2)
              (μ_emp (ψ k) b) (μ' (ψ k)) ∂(P (ψ k))) + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹)))) atTop (𝓝 0) := by
      have hr : Tendsto (fun k =>
          K₁ * (1 / (ψ k : ℝ) + |(M (ψ k) : ℝ) / (ψ k : ℝ) - (1 + α)|) +
          L₁ * β ^ 2 * (∫ x, x ∂μ - ((M (ψ k) - ψ k : ℕ) : ℝ) / (M (ψ k) : ℝ)) ^ 2)
          atTop (𝓝 0) := by
        simpa using ((h1N.add hratio0).const_mul K₁).add (hmean_diff.const_mul (L₁ * β ^ 2))
      have hμ_lim' : Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2) (μ' (ψ k)) μ)
          atTop (𝓝 0) := hμ_lim
      have hd1 := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞))
        (hμ_lim'.add (hE_u.add hinv)) (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
      have hd2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (L₂ * β ^ 3)) hd1
        (Or.inr ENNReal.ofReal_ne_top)
      have hadd := (ENNReal.tendsto_ofReal hr).add hd2
      simpa only [ENNReal.ofReal_zero, zero_add, mul_zero] using hadd
    have hsum := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞)) (hp1.add hp2)
      (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
    simpa using hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_lim
    (Eventually.of_forall fun _ => zero_le) hbound

/-- **Step of Talagrand, Proposition 7.6.6 (subsequence form, not the printed (7.89)):**
along any subsequence `(ψ k)` along which `ν' (ψ k) → ν` in `Δ` and
`E Δ(ν_emp (ψ k), ν' (ψ k)) → 0`, if `Bν` satisfies (7.87) for `ν` (with finite second
moment), then `Δ(μ' (ψ k), Bν) → 0`. -/
theorem tendsto_transportCost_muPrime_columnRatioLimitLaw_subseq
    {α β : ℝ} (hβ0 : 0 < β) (hβ2 : β ≤ 2)
    {ν Bν : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure Bν]
    (hν_mom : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν ≠ ⊤)
    (hBν : IsColumnRatioLimitLaw β ν Bν)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (h751_w : Tendsto (fun N : ℕ =>
      let M := ⌊(N : ℝ) * (1 + α)⌋₊
      let P := weightMatrixLaw[Fin N, Fin M, β * N]
      let Qw := Measure.pi fun _ : Fin M => weightLaw[β * N]
      let ν' := (P.prod Qw).map (fun p =>
        (∑ j : Fin M, p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹)
      ∫⁻ a, transportCost (fun x y : ℝ => edist x y ^ 2)
        (empiricalMeasure (fun i : Fin N => rowRatio[a](Finset.univ, Finset.univ, i))) ν' ∂P)
      atTop (𝓝 0))
    (hν_lim : Tendsto (fun k =>
      let N := ψ k
      let M := ⌊(N : ℝ) * (1 + α)⌋₊
      let P := weightMatrixLaw[Fin N, Fin M, β * N]
      let Qw := Measure.pi fun _ : Fin M => weightLaw[β * N]
      let ν' := (P.prod Qw).map (fun p =>
        (∑ j : Fin M, p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹)
      transportCost (fun x y : ℝ => edist x y ^ 2) ν' ν) atTop (𝓝 0)) :
    Tendsto (fun k =>
      let N := ψ k
      let M := ⌊(N : ℝ) * (1 + α)⌋₊
      let P := weightMatrixLaw[Fin N, Fin M, β * N]
      let Qu := Measure.pi fun _ : Fin N => weightLaw[β * N]
      let μ' := (P.prod Qu).map (fun p =>
        (1 + ∑ k : Fin N, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ, k))⁻¹)
      transportCost (fun x y : ℝ => edist x y ^ 2) μ' Bν) atTop (𝓝 0) := by
  let M (N : ℕ) := ⌊(N : ℝ) * (1 + α)⌋₊
  let P (N : ℕ) := weightMatrixLaw[Fin N, Fin (M N), β * N]
  let Qu (N : ℕ) := Measure.pi fun _ : Fin N => weightLaw[β * N]
  let Qw (N : ℕ) := Measure.pi fun _ : Fin (M N) => weightLaw[β * N]
  let ν_emp (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : Measure ℝ :=
    empiricalMeasure (fun i : Fin N => rowRatio[a](Finset.univ, Finset.univ, i))
  let μ' (N : ℕ) : Measure ℝ :=
    ((P N).prod (Qu N)).map (fun p =>
      (1 + ∑ k : Fin N, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ, k))⁻¹)
  let ν' (N : ℕ) : Measure ℝ :=
    ((P N).prod (Qw N)).map (fun p =>
      (∑ j : Fin (M N), p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹)
  have hinv : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hE_w : Tendsto (fun k => ∫⁻ b, transportCost (fun x y : ℝ => edist x y ^ 2)
      (ν_emp (ψ k) b) (ν' (ψ k)) ∂(P (ψ k))) atTop (𝓝 0) :=
    h751_w.comp hψ.tendsto_atTop
  have hN_ev : ∀ᶠ k : ℕ in atTop,
      1 ≤ β * (ψ k : ℝ) ∧ 1 ≤ ψ k ∧
      2 * (transportCost (fun x y : ℝ => edist x y ^ 2) (ν' (ψ k)) ν +
        ((∫⁻ b, transportCost (fun x y : ℝ => edist x y ^ 2)
          (ν_emp (ψ k) b) (ν' (ψ k)) ∂(P (ψ k))) + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹)) ≤ 1 := by
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / β)
    have hν_lim' : Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2) (ν' (ψ k)) ν)
        atTop (𝓝 0) := hν_lim
    have hlim : Tendsto (fun k => 2 * (transportCost (fun x y : ℝ => edist x y ^ 2) (ν' (ψ k)) ν +
        ((∫⁻ b, transportCost (fun x y : ℝ => edist x y ^ 2)
          (ν_emp (ψ k) b) (ν' (ψ k)) ∂(P (ψ k))) + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹))) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞)) (hν_lim'.add (hE_w.add hinv))
        (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
      simpa only [zero_add, mul_zero] using h
    filter_upwards [hψ.tendsto_atTop.eventually (eventually_ge_atTop (max N₁ 1)),
      (ENNReal.tendsto_nhds_zero.1 hlim) 1 one_pos] with k hN hle1
    have hN_ge1 : (N₁ : ℝ) ≤ ψ k := by exact_mod_cast le_trans (le_max_left _ _) hN
    have h1β : 1 / β < ψ k := hN₁.trans_le hN_ge1
    have hγ : 1 ≤ β * (ψ k : ℝ) := by have := (div_lt_iff₀ hβ0).1 h1β; linarith
    exact ⟨hγ, le_trans (le_max_right _ _) hN, hle1⟩
  let M₂ : ℝ := 2 + 2 * (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν).toReal
  have hM₂0 : 0 ≤ M₂ := by positivity
  have hbound : ∀ᶠ k : ℕ in atTop,
      transportCost (fun x y : ℝ => edist x y ^ 2) (μ' (ψ k)) Bν ≤
        2 * (ENNReal.ofReal (2 / β ^ 2) * (2 * ((∫⁻ b, transportCost (fun x y : ℝ => edist x y ^ 2)
              (ν_emp (ψ k) b) (ν' (ψ k)) ∂(P (ψ k))) + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ +
            ∫⁻ b, transportCost (fun x y : ℝ => edist x y ^ 2)
              (ν_emp (ψ k) b) (ν' (ψ k)) ∂(P (ψ k)))) +
          (ENNReal.ofReal ((18 / (β ^ 2 * (ψ k : ℝ)) + 32 / (β ^ 4 * (ψ k : ℝ) ^ 2)) * M₂) +
            ENNReal.ofReal (32 / β ^ 2) * (2 * (transportCost (fun x y : ℝ => edist x y ^ 2)
                (ν' (ψ k)) ν +
              ((∫⁻ b, transportCost (fun x y : ℝ => edist x y ^ 2)
                (ν_emp (ψ k) b) (ν' (ψ k)) ∂(P (ψ k))) + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹))))) := by
    filter_upwards [hN_ev] with k ⟨hγ, hN1, hΔ1⟩
    set N := ψ k
    have hγ0 : 0 < β * (N : ℝ) := zero_lt_one.trans_le hγ
    have hNpos : 0 < N := by omega
    have : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
    have : IsProbabilityMeasure weightLaw[β * (N : ℝ)] := isProbabilityMeasure_map_exp_neg_mul _
    have hν'p : IsProbabilityMeasure (ν' N) := ⟨by
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hpos_w : ∀ᵐ t ∂weightLaw[β * (N : ℝ)], 0 < t :=
      (ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ ht => (exp_pos _).trans_le ht.1
    have hPpos : ∀ᵐ a ∂(P N), ∀ x y, 0 < a x y :=
      ae_all_iff.2 fun x => ae_all_iff.2 fun y =>
        ((measurePreserving_eval (fun _ : Fin (M N) => weightLaw[β * (N : ℝ)]) y).comp
          (measurePreserving_eval (fun _ : Fin N =>
            Measure.pi fun _ : Fin (M N) => weightLaw[β * (N : ℝ)]) x)).quasiMeasurePreserving.ae
          hpos_w
    have h757 : ∀ᵐ a ∂(P N),
        (∀ x y, 0 < a x y) ∧
        transportCost (fun x y : ℝ => edist x y ^ 2)
          ((Qu N).map (fun c =>
            (1 + ∑ i : Fin N, c i * rowRatio[a](Finset.univ, Finset.univ, i))⁻¹))
          (μ' N) ≤
        ENNReal.ofReal (2 / β ^ 2) *
          ∫⁻ a', transportCost (fun x y : ℝ => edist x y ^ 2) (ν_emp N a) (ν_emp N a') ∂(P N) := by
      refine hPpos.and ?_
      let X : (Fin N → Fin (M N) → ℝ) → Fin N → ℝ :=
        fun a i => rowRatio[a](Finset.univ, Finset.univ, i)
      let F : (Fin N → ℝ) → (Fin N → ℝ) → ℝ := fun c w => (1 + ∑ i : Fin N, c i * w i)⁻¹
      have hX : Measurable X := measurable_pi_iff.2 fun i =>
        (measurable_embeddingSum _ _).div (measurable_embeddingSum _ _)
      have hF : Measurable (Function.uncurry F) :=
        (measurable_const.add (Finset.measurable_sum Finset.univ fun i _ =>
          ((measurable_pi_apply i).comp measurable_fst).mul
            ((measurable_pi_apply i).comp measurable_snd))).inv
      have hperm : ∀ (τ : Equiv.Perm (Fin N)) (c w : Fin N → ℝ),
          F (c ∘ τ) w = F c (w ∘ τ.symm) := fun τ c w => by
        dsimp only [F]; congr 2; exact Fintype.sum_equiv τ _ _ fun i => by simp
      let A : Set (Fin N → ℝ) := {w | 0 ≤ w}
      have hAperm : ∀ (τ : Equiv.Perm (Fin N)) {w : Fin N → ℝ}, w ∈ A → w ∘ τ ∈ A :=
        fun τ w hw i => hw (τ i)
      have hXA : ∀ᵐ a ∂(P N), X a ∈ A := hPpos.mono fun a ha i =>
        div_nonneg (Finset.embeddingSum_nonneg fun x _ y _ => (ha x y).le)
          (Finset.embeddingSum_nonneg fun x _ y _ => (ha x y).le)
      have hC : ∀ w ∈ A, ∀ w' ∈ A,
          ∫⁻ c, edist (F c w) (F c w') ^ 2 ∂(Qu N) ≤
            ENNReal.ofReal (2 / β ^ 2) *
              ((Fintype.card (Fin N) : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (w i) (w' i) ^ 2) := by
        intro w hw w' hw'
        have hlin := lintegral_edist_sq_inv_one_add_le_uniformCost (ι := Fin N) hγ
          (by rw [Fintype.card_fin]; have : (0 : ℝ) < N := Nat.cast_pos.2 hNpos; nlinarith)
          hw hw'
        refine hlin.trans (le_of_eq ?_)
        rw [Fintype.card_fin]; congr 2; field_simp
      exact ae_transportCost_edist_sq_map_le_of_perm_invariant (P N) weightLaw[β * (N : ℝ)]
        X hX F hF hperm hAperm hXA hC
    set I := ∫⁻ b, transportCost (fun x y : ℝ => edist x y ^ 2) (ν_emp N b) (ν' N) ∂(P N)
    have hex : ∃ a : Fin N → Fin (M N) → ℝ, (∀ x y, 0 < a x y) ∧
        transportCost (fun x y : ℝ => edist x y ^ 2)
          ((Qu N).map (fun c =>
            (1 + ∑ i : Fin N, c i * rowRatio[a](Finset.univ, Finset.univ, i))⁻¹))
          (μ' N) ≤
          ENNReal.ofReal (2 / β ^ 2) *
            ∫⁻ a', transportCost (fun x y : ℝ => edist x y ^ 2) (ν_emp N a) (ν_emp N a') ∂(P N) ∧
        transportCost (fun x y : ℝ => edist x y ^ 2) (ν_emp N a) (ν' N) ≤
          I + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      by_contra! hall
      rcases eq_or_ne I ⊤ with htop | hfin
      · obtain ⟨a, ha1, ha2⟩ := h757.exists
        have hlt := hall a ha1 ha2; rw [htop, top_add] at hlt; exact not_top_lt hlt
      · have hge : I + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ I := calc
          I + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ = ∫⁻ _ : Fin N → Fin (M N) → ℝ,
              (I + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) ∂(P N) := by
            rw [lintegral_const, measure_univ, mul_one]
          _ ≤ I := lintegral_mono_ae (h757.mono fun a ⟨h1, h2⟩ => (hall a h1 h2).le)
        have hpos_k : (0 : ℝ≥0∞) < ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
          ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)
        exact (ENNReal.lt_add_right hfin hpos_k.ne').not_ge hge
    obtain ⟨a, ha_pos, ha_757, ha_emp⟩ := hex
    let μbar := (Qu N).map (fun c =>
      (1 + ∑ i : Fin N, c i * rowRatio[a](Finset.univ, Finset.univ, i))⁻¹)
    have : IsProbabilityMeasure μbar := ⟨by
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    -- Bound `Δ(ν, ν_emp N a)` and `N⁻¹ ∑ w_i^2 ≤ M₂`
    have hΔ_ν_emp : transportCost (fun x y : ℝ => edist x y ^ 2) ν (ν_emp N a) ≤
        2 * (transportCost (fun x y : ℝ => edist x y ^ 2) (ν' N) ν +
          (I + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹)) := by
      have hsymm1 : transportCost (fun x y : ℝ => edist x y ^ 2) ν (ν' N) =
          transportCost (fun x y : ℝ => edist x y ^ 2) (ν' N) ν := by
        rw [transportCost_edist_sq_comm]
      have hsymm2 : transportCost (fun x y : ℝ => edist x y ^ 2) (ν' N) (ν_emp N a) =
          transportCost (fun x y : ℝ => edist x y ^ 2) (ν_emp N a) (ν' N) := by
        rw [transportCost_edist_sq_comm]
      refine (transportCost_edist_sq_le_two_mul_add ν (ν' N) (ν_emp N a)).trans ?_
      rw [hsymm1, hsymm2]; gcongr
    have hw2_le : (N : ℝ)⁻¹ * ∑ i : Fin N, rowRatio[a](Finset.univ, Finset.univ, i) ^ 2 ≤ M₂ := by
      have hδ0_emp : ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin N,
            rowRatio[a](Finset.univ, Finset.univ, i) ^ 2) =
          transportCost (fun x y : ℝ => edist x y ^ 2) (ν_emp N a) (Measure.dirac 0) := by
        have hdirac : Measure.dirac (0 : ℝ) = empiricalMeasure (fun _ : Fin N => (0 : ℝ)) := by
          ext s hs
          rw [empiricalMeasure_apply _ hs, Measure.dirac_apply' _ hs, sum_const, card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hNpos.ne')
              (ENNReal.natCast_ne_top _), one_mul]
        rw [hdirac, transportCost_empiricalMeasure_eq_iInf_perm (measurable_edist.pow_const 2),
          Fintype.card_fin]
        have hconst : ∀ σ : Equiv.Perm (Fin N),
            (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (rowRatio[a](Finset.univ, Finset.univ, i)) 0 ^ 2 =
              ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin N,
                rowRatio[a](Finset.univ, Finset.univ, i) ^ 2) := fun _ => by
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hNpos),
            ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
          congr 1; refine sum_congr rfl fun i _ => ?_
          rw [edist_dist, Real.dist_eq, sub_zero, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
        exact ((iInf_congr hconst).trans ciInf_const).symm
      have hδ0_ν : transportCost (fun x y : ℝ => edist x y ^ 2) ν (Measure.dirac 0) ≤
          ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν := by
        refine (transportCost_le_lintegral (P := ν) (X := id) (Y := fun _ => 0)
          ⟨measurable_id.aemeasurable, Measure.map_id⟩
          ⟨measurable_const.aemeasurable, by simp⟩
          (measurable_edist.pow_const 2)).trans (lintegral_mono fun x => ?_)
        rw [id_eq, edist_zero_right, ← ENNReal.rpow_natCast]; norm_num
      have hle : ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin N,
            rowRatio[a](Finset.univ, Finset.univ, i) ^ 2) ≤ ENNReal.ofReal M₂ := by
        rw [hδ0_emp]
        have hsymm : transportCost (fun x y : ℝ => edist x y ^ 2) (ν_emp N a) ν =
            transportCost (fun x y : ℝ => edist x y ^ 2) ν (ν_emp N a) := by
          rw [transportCost_edist_sq_comm]
        refine (transportCost_edist_sq_le_two_mul_add _ ν _).trans ?_
        have hM2_eq : ENNReal.ofReal M₂ = 2 * 1 + 2 * ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν := by
          simp only [M₂]
          rw [ENNReal.ofReal_add zero_le_two (by positivity), ENNReal.ofReal_ofNat, mul_one,
            ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hν_mom]
        rw [hM2_eq, mul_add, hsymm]
        gcongr
        exact hΔ_ν_emp.trans hΔ1
      exact (ENNReal.ofReal_le_ofReal_iff hM₂0).1 hle
    have h1 : transportCost (fun x y : ℝ => edist x y ^ 2) (μ' N) μbar ≤
        ENNReal.ofReal (2 / β ^ 2) * (2 * (I + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ + I)) := by
      have hsymm : transportCost (fun x y : ℝ => edist x y ^ 2) (μ' N) μbar =
          transportCost (fun x y : ℝ => edist x y ^ 2) μbar (μ' N) := by
        rw [transportCost_edist_sq_comm]
      rw [hsymm]
      refine ha_757.trans (mul_le_mul_right ?_ _)
      have hpt : ∀ a' : Fin N → Fin (M N) → ℝ,
          transportCost (fun x y : ℝ => edist x y ^ 2) (ν_emp N a) (ν_emp N a') ≤
            2 * transportCost (fun x y : ℝ => edist x y ^ 2) (ν_emp N a) (ν' N) +
            2 * transportCost (fun x y : ℝ => edist x y ^ 2) (ν_emp N a') (ν' N) := fun a' => by
        have hsymm' : transportCost (fun x y : ℝ => edist x y ^ 2) (ν' N) (ν_emp N a') =
            transportCost (fun x y : ℝ => edist x y ^ 2) (ν_emp N a') (ν' N) := by
          rw [transportCost_edist_sq_comm]
        rw [← mul_add, ← hsymm']
        exact transportCost_edist_sq_le_two_mul_add _ (ν' N) _
      refine (lintegral_mono hpt).trans ?_
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul' _ _ (ENNReal.ofNat_ne_top (n := 2)), mul_add]
      gcongr
    have h2 : transportCost (fun x y : ℝ => edist x y ^ 2) μbar Bν ≤
        ENNReal.ofReal ((18 / (β ^ 2 * (N : ℝ)) + 32 / (β ^ 4 * (N : ℝ) ^ 2)) * M₂) +
        ENNReal.ofReal (32 / β ^ 2) * (2 * (transportCost (fun x y : ℝ => edist x y ^ 2) (ν' N) ν +
          (I + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹))) := by
      have hsymm : transportCost (fun x y : ℝ => edist x y ^ 2) μbar Bν =
          transportCost (fun x y : ℝ => edist x y ^ 2) Bν μbar := by
        rw [transportCost_edist_sq_comm]
      rw [hsymm]
      have h787 := hBν hγ (w := fun i : Fin N => rowRatio[a](Finset.univ, Finset.univ, i))
        (fun i => div_nonneg (Finset.embeddingSum_nonneg fun x _ y _ => (ha_pos x y).le)
          (Finset.embeddingSum_nonneg fun x _ y _ => (ha_pos x y).le))
      refine h787.trans (add_le_add (ENNReal.ofReal_le_ofReal ?_) (mul_le_mul_right hΔ_ν_emp _))
      exact mul_le_mul_of_nonneg_left hw2_le (by positivity)
    exact (transportCost_edist_sq_le_two_mul_add (μ' N) μbar Bν).trans
      (mul_le_mul_right (add_le_add h1 h2) 2)
  have hN_top : Tendsto (fun k => (ψ k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop
  have hcoef : Tendsto (fun k =>
      (18 / (β ^ 2 * (ψ k : ℝ)) + 32 / (β ^ 4 * (ψ k : ℝ) ^ 2)) * M₂) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => 18 / (β ^ 2 * (ψ k : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hN_top.const_mul_atTop (sq_pos_of_pos hβ0))
    have h2 : Tendsto (fun k => 32 / (β ^ 4 * (ψ k : ℝ) ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop two_ne_zero |>.comp hN_top).const_mul_atTop (by positivity : 0 < β ^ 4))
    simpa using (h1.add h2).mul_const M₂
  have hrhs_lim : Tendsto (fun k =>
      2 * (ENNReal.ofReal (2 / β ^ 2) * (2 * ((∫⁻ b, transportCost (fun x y : ℝ => edist x y ^ 2)
            (ν_emp (ψ k) b) (ν' (ψ k)) ∂(P (ψ k))) + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ +
          ∫⁻ b, transportCost (fun x y : ℝ => edist x y ^ 2)
            (ν_emp (ψ k) b) (ν' (ψ k)) ∂(P (ψ k)))) +
        (ENNReal.ofReal ((18 / (β ^ 2 * (ψ k : ℝ)) + 32 / (β ^ 4 * (ψ k : ℝ) ^ 2)) * M₂) +
          ENNReal.ofReal (32 / β ^ 2) * (2 * (transportCost (fun x y : ℝ => edist x y ^ 2)
              (ν' (ψ k)) ν +
            ((∫⁻ b, transportCost (fun x y : ℝ => edist x y ^ 2)
              (ν_emp (ψ k) b) (ν' (ψ k)) ∂(P (ψ k))) + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹))))))
      atTop (𝓝 0) := by
    have hp1 : Tendsto (fun k => ENNReal.ofReal (2 / β ^ 2) *
        (2 * ((∫⁻ b, transportCost (fun x y : ℝ => edist x y ^ 2)
              (ν_emp (ψ k) b) (ν' (ψ k)) ∂(P (ψ k))) + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ +
            ∫⁻ b, transportCost (fun x y : ℝ => edist x y ^ 2)
              (ν_emp (ψ k) b) (ν' (ψ k)) ∂(P (ψ k))))) atTop (𝓝 0) := by
      have ha := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞)) ((hE_w.add hinv).add hE_w)
        (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
      have hb := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 / β ^ 2)) ha
        (Or.inr ENNReal.ofReal_ne_top)
      simpa using hb
    have hp2 : Tendsto (fun k =>
        ENNReal.ofReal ((18 / (β ^ 2 * (ψ k : ℝ)) + 32 / (β ^ 4 * (ψ k : ℝ) ^ 2)) * M₂) +
          ENNReal.ofReal (32 / β ^ 2) * (2 * (transportCost (fun x y : ℝ => edist x y ^ 2)
              (ν' (ψ k)) ν +
            ((∫⁻ b, transportCost (fun x y : ℝ => edist x y ^ 2)
              (ν_emp (ψ k) b) (ν' (ψ k)) ∂(P (ψ k))) + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹)))) atTop (𝓝 0) := by
      have hν_lim' : Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2) (ν' (ψ k)) ν)
          atTop (𝓝 0) := hν_lim
      have hd1 := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞))
        (hν_lim'.add (hE_w.add hinv)) (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
      have hd2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (32 / β ^ 2)) hd1
        (Or.inr ENNReal.ofReal_ne_top)
      have hadd := (ENNReal.tendsto_ofReal hcoef).add hd2
      simpa only [ENNReal.ofReal_zero, zero_add, mul_zero] using hadd
    have hsum := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞)) (hp1.add hp2)
      (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
    simpa using hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_lim
    (Eventually.of_forall fun _ => zero_le) hbound

/-- **Uniqueness of fixed points** of the cavity operator pair `(A, B)` when `512 L₂ β < 1`
(Step 1 of Theorem 7.1.2). -/
private theorem eq_of_isRowRatioLimitLaw_and_isColumnRatioLimitLaw
    {α α₀ β K₁ L₁ L₂ : ℝ} (hβ0 : 0 < β) (hβ_contr : 512 * L₂ * β < 1)
    (hα₀_mean : α₀ / 4 ≤ α / (1 + α))
    (hOpA_lip : ∀ {μ μ' Aμ Aμ' : Measure ℝ}
      [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
      [IsProbabilityMeasure Aμ] [IsProbabilityMeasure Aμ'],
      μ (Icc (0 : ℝ) 1) = 1 → α₀ / 4 ≤ ∫ x, x ∂μ →
      μ' (Icc (0 : ℝ) 1) = 1 → α₀ / 4 ≤ ∫ x, x ∂μ' →
      IsRowRatioLimitLaw α α₀ (1 + α) β K₁ L₁ L₂ μ Aμ →
      IsRowRatioLimitLaw α α₀ (1 + α) β K₁ L₁ L₂ μ' Aμ' →
      transportCost (fun x y : ℝ => edist x y ^ 2) Aμ Aμ' ≤
        ENNReal.ofReal (2 * L₁ * β ^ 2 * (∫ x, x ∂μ - ∫ x, x ∂μ') ^ 2) +
        ENNReal.ofReal (4 * L₂ * β ^ 3) *
          transportCost (fun x y : ℝ => edist x y ^ 2) μ μ')
    (hOpB_lip : ∀ {ν ν' Bν Bν' : Measure ℝ}
      [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
      [IsProbabilityMeasure Bν] [IsProbabilityMeasure Bν'],
      ν (Ici (0 : ℝ)) = 1 → ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν ≠ ⊤ →
      IsColumnRatioLimitLaw β ν Bν → IsColumnRatioLimitLaw β ν' Bν' →
      transportCost (fun x y : ℝ => edist x y ^ 2) Bν Bν' ≤
        ENNReal.ofReal (128 / β ^ 2) *
          transportCost (fun x y : ℝ => edist x y ^ 2) ν ν')
    {p₁ p₂ : Measure ℝ × Measure ℝ}
    [IsProbabilityMeasure p₁.1] [IsProbabilityMeasure p₁.2]
    [IsProbabilityMeasure p₂.1] [IsProbabilityMeasure p₂.2]
    (hμ1s : p₁.1 (Icc (0 : ℝ) 1) = 1) (hμ1m : ∫ x, x ∂p₁.1 = α / (1 + α))
    (hν1s : p₁.2 (Ici (0 : ℝ)) = 1) (hν12 : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂p₁.2 < ⊤)
    (hA1 : IsRowRatioLimitLaw α α₀ (1 + α) β K₁ L₁ L₂ p₁.1 p₁.2)
    (hB1 : IsColumnRatioLimitLaw β p₁.2 p₁.1)
    (hμ2s : p₂.1 (Icc (0 : ℝ) 1) = 1) (hμ2m : ∫ x, x ∂p₂.1 = α / (1 + α))
    (hA2 : IsRowRatioLimitLaw α α₀ (1 + α) β K₁ L₁ L₂ p₂.1 p₂.2)
    (hB2 : IsColumnRatioLimitLaw β p₂.2 p₂.1) :
    p₁ = p₂ := by
  rcases p₁ with ⟨μ₁, ν₁⟩
  rcases p₂ with ⟨μ₂, ν₂⟩
  have hΔν : transportCost (fun x y : ℝ => edist x y ^ 2) ν₁ ν₂ ≤
      ENNReal.ofReal (4 * L₂ * β ^ 3) *
        transportCost (fun x y : ℝ => edist x y ^ 2) μ₁ μ₂ := by
    have h := hOpA_lip hμ1s (hμ1m ▸ hα₀_mean) hμ2s (hμ2m ▸ hα₀_mean) hA1 hA2
    simpa only [hμ1m, hμ2m, sub_self, zero_pow two_ne_zero, mul_zero, ENNReal.ofReal_zero,
      zero_add] using h
  have hΔμ : transportCost (fun x y : ℝ => edist x y ^ 2) μ₁ μ₂ ≤
      ENNReal.ofReal (128 / β ^ 2) *
        transportCost (fun x y : ℝ => edist x y ^ 2) ν₁ ν₂ :=
    hOpB_lip hν1s hν12.ne hB1 hB2
  have hcontr : transportCost (fun x y : ℝ => edist x y ^ 2) μ₁ μ₂ ≤
      ENNReal.ofReal (512 * L₂ * β) *
        transportCost (fun x y : ℝ => edist x y ^ 2) μ₁ μ₂ := by
    refine hΔμ.trans ((mul_le_mul_right hΔν _).trans (le_of_eq ?_))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; field_simp; ring
  have hfin : transportCost (fun x y : ℝ => edist x y ^ 2) μ₁ μ₂ ≠ ⊤ := by
    have hle1 : transportCost (fun x y : ℝ => edist x y ^ 2) μ₁ μ₂ ≤ 1 := by
      refine (transportCost_le_lintegral (P := μ₁.prod μ₂) (X := Prod.fst) (Y := Prod.snd)
        ⟨measurable_fst.aemeasurable, Measure.map_fst_prod.trans (by simp)⟩
        ⟨measurable_snd.aemeasurable, Measure.map_snd_prod.trans (by simp)⟩
        (measurable_edist.pow_const 2)).trans ?_
      have h1 : ∀ᵐ x ∂μ₁, x ∈ Icc (0 : ℝ) 1 :=
        ae_iff.2 ((prob_compl_eq_zero_iff measurableSet_Icc).2 hμ1s)
      have h2 : ∀ᵐ y ∂μ₂, y ∈ Icc (0 : ℝ) 1 :=
        ae_iff.2 ((prob_compl_eq_zero_iff measurableSet_Icc).2 hμ2s)
      have hprod : ∀ᵐ p ∂(μ₁.prod μ₂), p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 :=
        (Measure.quasiMeasurePreserving_fst.ae h1).and (Measure.quasiMeasurePreserving_snd.ae h2)
      calc ∫⁻ p, edist p.1 p.2 ^ 2 ∂(μ₁.prod μ₂) ≤ ∫⁻ _ : ℝ × ℝ, (1 : ℝ≥0∞) ∂(μ₁.prod μ₂) :=
            lintegral_mono_ae (hprod.mono fun p ⟨hp1, hp2⟩ => by
              rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _),
                ← ENNReal.ofReal_one]
              refine ENNReal.ofReal_le_ofReal ?_
              have : |p.1 - p.2| ≤ 1 := by
                rw [abs_le]; constructor <;> linarith [hp1.1, hp1.2, hp2.1, hp2.2]
              simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) this 2)
        _ = 1 := by simp
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle1
  have hμ0 : transportCost (fun x y : ℝ => edist x y ^ 2) μ₁ μ₂ = 0 :=
    eq_zero_of_le_mul_self hfin (ENNReal.ofReal_lt_one.2 hβ_contr) hcontr
  have hν0 : transportCost (fun x y : ℝ => edist x y ^ 2) ν₁ ν₂ = 0 := by
    rw [hμ0, mul_zero] at hΔν; exact le_antisymm hΔν zero_le
  have hμ_eq : μ₁ = μ₂ := by
    have hW1 := transportCost_edist_sq_le μ₁ μ₂
    rw [hμ0, nonpos_iff_eq_zero, sq_eq_zero_iff] at hW1
    exact eq_of_transportCost_edist_eq_zero hW1
  have hν_eq : ν₁ = ν₂ := by
    have hW1 := transportCost_edist_sq_le ν₁ ν₂
    rw [hν0, nonpos_iff_eq_zero, sq_eq_zero_iff] at hW1
    exact eq_of_transportCost_edist_eq_zero hW1
  exact Prod.ext hμ_eq hν_eq

/-- Support and probability properties of the auxiliary column-ratio law `μ'_N`. -/
private theorem isProbabilityMeasure_and_support_muPrime {α β : ℝ} (hβ0 : 0 < β) (N : ℕ) :
    let M := ⌊(N : ℝ) * (1 + α)⌋₊
    let P := weightMatrixLaw[Fin N, Fin M, β * N]
    let Qu := Measure.pi fun _ : Fin N => weightLaw[β * N]
    let μ' : Measure ℝ :=
      (P.prod Qu).map (fun p =>
        (1 + ∑ k : Fin N, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ, k))⁻¹)
    IsProbabilityMeasure μ' ∧ μ' (Icc (0 : ℝ) 1) = 1 := by
  intro M P Qu μ'
  have : IsProbabilityMeasure weightLaw[β * (N : ℝ)] := isProbabilityMeasure_map_exp_neg_mul _
  have hfm : Measurable (fun p : (Fin N → Fin M → ℝ) × (Fin N → ℝ) =>
      (1 + ∑ k : Fin N, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ, k))⁻¹) := by fun_prop
  have hprob : IsProbabilityMeasure μ' := ⟨by
    rw [Measure.map_apply hfm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have h01 : ∀ᵐ t ∂weightLaw[β * (N : ℝ)], 0 ≤ t :=
    (ae_map_exp_neg_mul_mem_Icc (by positivity)).mono fun _ ht => (exp_pos _).le.trans ht.1
  have hP0 : ∀ᵐ a ∂P, ∀ x y, 0 ≤ a x y :=
    ae_all_iff.2 fun x => ae_all_iff.2 fun y =>
      ((measurePreserving_eval (fun _ : Fin M => weightLaw[β * (N : ℝ)]) y).comp
        (measurePreserving_eval (fun _ : Fin N =>
          Measure.pi fun _ : Fin M => weightLaw[β * (N : ℝ)]) x)).quasiMeasurePreserving.ae
        h01
  have hQ0 : ∀ᵐ c ∂Qu, ∀ k, 0 ≤ c k :=
    ae_all_iff.2 fun k => (measurePreserving_eval (fun _ : Fin N =>
      weightLaw[β * (N : ℝ)]) k).quasiMeasurePreserving.ae h01
  have hprod : ∀ᵐ p ∂(P.prod Qu), (∀ x y, 0 ≤ p.1 x y) ∧ (∀ k, 0 ≤ p.2 k) :=
    (Measure.quasiMeasurePreserving_fst.ae hP0).and (Measure.quasiMeasurePreserving_snd.ae hQ0)
  have hsupp : μ' (Icc (0 : ℝ) 1) = 1 := by
    rw [Measure.map_apply hfm measurableSet_Icc, ← measure_univ (μ := P.prod Qu)]
    refine measure_congr (hprod.mono fun p ⟨h1, h2⟩ => ?_)
    simp only [eq_iff_iff, Set.mem_preimage, Set.mem_Icc, Set.mem_univ, iff_true]
    have hs : 0 ≤ ∑ k : Fin N, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ, k) :=
      sum_nonneg fun k _ => mul_nonneg (h2 k) (div_nonneg
        (Finset.embeddingSum_nonneg fun x _ y _ => h1 x y)
        (Finset.embeddingSum_nonneg fun x _ y _ => h1 x y))
    exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
  exact ⟨hprob, hsupp⟩

/-- Support and uniform fourth-moment bound for the auxiliary row-ratio law `ν'_N`. -/
private theorem isProbabilityMeasure_and_moment_nuPrime {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ80 : β ≤ α / 80) {N : ℕ} (hγ : 1 ≤ β * (N : ℝ)) (hMN : N ≤ ⌊(N : ℝ) * (1 + α)⌋₊)
    (hs : α * (N : ℝ) / 2 + 2 ≤ ((⌊(N : ℝ) * (1 + α)⌋₊ - N : ℕ) : ℝ)) :
    let M := ⌊(N : ℝ) * (1 + α)⌋₊
    let P := weightMatrixLaw[Fin N, Fin M, β * N]
    let Qw := Measure.pi fun _ : Fin M => weightLaw[β * N]
    let ν' : Measure ℝ :=
      (P.prod Qw).map (fun p =>
        (∑ j : Fin M, p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹)
    IsProbabilityMeasure ν' ∧ ν' (Ici (0 : ℝ)) = 1 ∧
      ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂ν' ≤ ENNReal.ofReal (2 * (4 * exp 1 * β / α) ^ 4) := by
  intro M P Qw ν'
  have hγ0 : 0 < β * (N : ℝ) := zero_lt_one.trans_le hγ
  have hN0 : 0 < (N : ℝ) := by
    by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hβ0.le h]
  have : IsProbabilityMeasure weightLaw[β * (N : ℝ)] := isProbabilityMeasure_map_exp_neg_mul _
  have hfm : Measurable (fun p : (Fin N → Fin M → ℝ) × (Fin M → ℝ) =>
      (∑ j : Fin M, p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹) := by fun_prop
  have hprob : IsProbabilityMeasure ν' := ⟨by
    rw [Measure.map_apply hfm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hpos_w : ∀ᵐ t ∂weightLaw[β * (N : ℝ)], 0 < t :=
    (ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ ht => (exp_pos _).trans_le ht.1
  have hPpos : ∀ᵐ a ∂P, ∀ x y, 0 < a x y :=
    ae_all_iff.2 fun x => ae_all_iff.2 fun y =>
      ((measurePreserving_eval (fun _ : Fin M => weightLaw[β * (N : ℝ)]) y).comp
        (measurePreserving_eval (fun _ : Fin N =>
          Measure.pi fun _ : Fin M => weightLaw[β * (N : ℝ)]) x)).quasiMeasurePreserving.ae
        hpos_w
  have hQpos : ∀ᵐ r ∂Qw, ∀ j, 0 < r j :=
    ae_all_iff.2 fun j => (measurePreserving_eval (fun _ : Fin M =>
      weightLaw[β * (N : ℝ)]) j).quasiMeasurePreserving.ae hpos_w
  have hprod : ∀ᵐ p ∂(P.prod Qw), (∀ x y, 0 < p.1 x y) ∧ (∀ j, 0 < p.2 j) :=
    (Measure.quasiMeasurePreserving_fst.ae hPpos).and (Measure.quasiMeasurePreserving_snd.ae hQpos)
  have hsupp : ν' (Ici (0 : ℝ)) = 1 := by
    rw [Measure.map_apply hfm measurableSet_Ici, ← measure_univ (μ := P.prod Qw)]
    refine measure_congr (hprod.mono fun p ⟨h1, h2⟩ => ?_)
    simp only [eq_iff_iff, Set.mem_preimage, Set.mem_Ici, Set.mem_univ, iff_true]
    exact inv_nonneg.2 (sum_nonneg fun j _ => mul_nonneg (h2 j).le (div_nonneg
      (Finset.embeddingSum_nonneg fun x _ y _ => (h1 x y).le)
      (Finset.embeddingSum_nonneg fun x _ y _ => (h1 x y).le)))
  have hmom : ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂ν' ≤ ENNReal.ofReal (2 * (4 * exp 1 * β / α) ^ 4) := by
    rw [lintegral_map (continuous_enorm.measurable.pow_const 4) hfm,
      lintegral_prod (f := fun p : (Fin N → Fin M → ℝ) × (Fin M → ℝ) =>
        ‖(∑ j : Fin M, p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹‖ₑ ^ (4 : ℝ))
        (((continuous_enorm.measurable.pow_const 4).comp hfm)).aemeasurable]
    have hinner : ∀ᵐ a ∂P,
        ∫⁻ r, ‖(∑ j : Fin M, r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹‖ₑ ^ (4 : ℝ) ∂Qw ≤
          ENNReal.ofReal (2 * (4 * exp 1 * β / α) ^ 4) := by
      filter_upwards [hPpos] with a ha
      have hZ : Z[a]((Finset.univ : Finset (Fin N)), (Finset.univ : Finset (Fin M))) ≠ 0 :=
        (Finset.embeddingSum_pos (fun x _ y _ => ha x y) (by simpa using hMN)).ne'
      let u : Fin M → ℝ := fun j => colRatio[a](Finset.univ, Finset.univ, j)
      have hu0 : 0 ≤ u := fun j => embeddingSum_erase_div_nonneg fun x _ y _ => (ha x y).le
      have hu1 : u ≤ 1 := fun j => embeddingSum_erase_div_le_one fun x _ y _ => (ha x y).le
      have husum : α * (N : ℝ) / 2 ≤ ∑ j : Fin M, u j := by
        have := sum_embeddingSum_erase_div (S := Finset.univ) (T := Finset.univ) a hZ
        simp only [Finset.card_univ, Fintype.card_fin] at this
        rw [this]; linarith
      have h01 : ∀ᵐ t ∂weightLaw[β * (N : ℝ)], t ∈ Icc (0 : ℝ) 1 :=
        (ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ ht => ⟨(exp_pos _).le.trans ht.1, ht.2⟩
      have hθs : 8 ≤ (2 * (β * (N : ℝ)))⁻¹ * (α * (N : ℝ) / 2) := by
        rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        nlinarith
      obtain ⟨hpos_r, hint_r, hle_r⟩ := integral_rpow_neg_sum_mul_pi_le (ι := Fin M) h01
        (by positivity : (0 : ℝ) ≤ (2 * (β * (N : ℝ)))⁻¹)
        (fun t ht => integral_exp_neg_mul_map_exp_neg_mul_le hγ ht) hu0 hu1 husum (q := 4)
        (by norm_num) (by linarith)
      have hrew : ∀ᵐ r ∂Qw,
          ‖(∑ j : Fin M, r j * u j)⁻¹‖ₑ ^ (4 : ℝ) =
            ENNReal.ofReal ((∑ j : Fin M, u j * r j) ^ (-4 : ℝ)) := by
        filter_upwards [hpos_r] with r hr
        have hcomm : ∑ j : Fin M, r j * u j = ∑ j : Fin M, u j * r j :=
          sum_congr rfl fun j _ => mul_comm _ _
        rw [hcomm, Real.enorm_eq_ofReal (inv_nonneg.2 hr.le),
          ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 hr.le) (by norm_num),
          inv_rpow hr.le, rpow_neg hr.le]
      rw [lintegral_congr_ae hrew,
        ← ofReal_integral_eq_lintegral_ofReal hint_r (hpos_r.mono fun _ h => rpow_nonneg h.le _)]
      refine ENNReal.ofReal_le_ofReal (hle_r.trans_eq ?_)
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]
      congr 2; field_simp; ring
    calc ∫⁻ a, ∫⁻ r, ‖(∑ j, r j * colRatio[a](Finset.univ, Finset.univ, j))⁻¹‖ₑ ^ (4 : ℝ) ∂Qw ∂P
        ≤ ∫⁻ _ : Fin N → Fin M → ℝ, ENNReal.ofReal (2 * (4 * exp 1 * β / α) ^ 4) ∂P :=
          lintegral_mono_ae hinner
      _ = ENNReal.ofReal (2 * (4 * exp 1 * β / α) ^ 4) := by simp
  exact ⟨hprob, hsupp, hmom⟩

/-- **Talagrand, Theorem 7.1.2 (existence, uniqueness, and `Δ`-convergence of the cavity laws).**
For every `α > 0`, there exists `β₀ > 0` such that for every `β ∈ (0, β₀]`, with
`M(N) = ⌊N(1 + α)⌋` and weights `a(i, j) = exp (-β N c(i, j))`:

1. There exists a unique pair `(μ, ν)` of probability measures on `ℝ` such that:
   * `μ` is supported on `[0, 1]` with mean `∫ x dμ = α / (1 + α)`;
   * `ν` is supported on `[0, ∞)` with finite 4th moment `∫⁻ x, ‖x‖ₑ ^ 4 ∂ν < ⊤`;
   * `ν = A(μ)` (satisfying the sampling-operator approximation (7.82) of Proposition 7.6.2);
   * `μ = B(ν)` (satisfying the sampling-operator approximation (7.87) of Proposition 7.6.5).
2. The auxiliary laws converge in `Δ`: `Δ(μ'_N, μ) → 0` and `Δ(ν'_N, ν) → 0`.
3. The laws of the cavity ratios converge in `Δ` (stronger than weak convergence, (7.12)):
   * for any column selection `j N`, `Δ(L(u_{N, M(N)}(j N)), μ) → 0`;
   * for any row selection `i N`, `Δ(L(w_{N, M(N)}(i N)), ν) → 0`.

This formalizes Theorem 7.1.2 in the sampling-operator form of gate G4 (Propositions 7.6.2, 7.6.4,
7.6.5, and 7.6.6 are established inside the proof). It holds for all `α > 0` (removing the book's
`α ≤ 1` restriction, gate G3). -/
theorem existsUnique_assignment_fixedPoint_and_tendsto {α : ℝ} (hα : 0 < α) :
    ∃ (K₁ L₁ L₂ : ℝ), 0 ≤ K₁ ∧ 0 ≤ L₁ ∧ 0 ≤ L₂ ∧
    ∃ β₀ > 0, ∀ β ∈ Set.Ioc 0 β₀,
      let M (N : ℕ) := ⌊(N : ℝ) * (1 + α)⌋₊
      let P (N : ℕ) := weightMatrixLaw[Fin N, Fin (M N), β * N]
      let Qu (N : ℕ) := Measure.pi fun _ : Fin N => weightLaw[β * N]
      let Qw (N : ℕ) := Measure.pi fun _ : Fin (M N) => weightLaw[β * N]
      let μ' (N : ℕ) : Measure ℝ :=
        ((P N).prod (Qu N)).map (fun p =>
          (1 + ∑ k : Fin N, p.2 k * rowRatio[p.1](Finset.univ, Finset.univ, k))⁻¹)
      let ν' (N : ℕ) : Measure ℝ :=
        ((P N).prod (Qw N)).map (fun p =>
          (∑ j : Fin (M N), p.2 j * colRatio[p.1](Finset.univ, Finset.univ, j))⁻¹)
      ∃! p : Measure ℝ × Measure ℝ,
        IsProbabilityMeasure p.1 ∧ p.1 (Icc (0 : ℝ) 1) = 1 ∧ ∫ x, x ∂p.1 = α / (1 + α) ∧
        IsProbabilityMeasure p.2 ∧ p.2 (Ici (0 : ℝ)) = 1 ∧
        ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂p.2 < ⊤ ∧
        IsRowRatioLimitLaw α (min α 1) (1 + α) β K₁ L₁ L₂ p.1 p.2 ∧
        IsColumnRatioLimitLaw β p.2 p.1 ∧
        Tendsto (fun N => transportCost (fun x y : ℝ => edist x y ^ 2) (μ' N) p.1) atTop (𝓝 0) ∧
        Tendsto (fun N => transportCost (fun x y : ℝ => edist x y ^ 2) (ν' N) p.2) atTop (𝓝 0) ∧
        (∀ (j : ∀ N, 0 < M N → Fin (M N)),
          Tendsto (fun N =>
            if hM : 0 < M N then
              transportCost (fun x y : ℝ => edist x y ^ 2)
                ((P N).map fun a => colRatio[a](Finset.univ, Finset.univ, j N hM)) p.1
            else 0) atTop (𝓝 0)) ∧
        (∀ (i : ∀ N, 0 < N → Fin N),
          Tendsto (fun N =>
            if hN : 0 < N then
              transportCost (fun x y : ℝ => edist x y ^ 2)
                ((P N).map fun a => rowRatio[a](Finset.univ, Finset.univ, i N hN)) p.2
            else 0) atTop (𝓝 0)) := by
  -- Step 0: Collect constants from Theorem 7.5.1 and Prop. 7.6.2 (`α₀ = min α 1`, `κ = 1 + α`)
  let α₀ : ℝ := min α 1
  have hα₀ : 0 < α₀ := lt_min hα zero_lt_one
  have hα₀_mean : α₀ / 4 < α / (1 + α) := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by positivity)]
    rcases le_total α 1 with h1 | h1
    · have : α₀ = α := min_eq_left h1; rw [this]; nlinarith
    · have : α₀ = 1 := min_eq_right h1; rw [this]; nlinarith
  obtain ⟨K₁, L₁, L₂, C₄, hK₁, hL₁, hL₂, -, hOpA⟩ :=
    exists_isRowRatioLimitLaw α α₀ (1 + α) hα hα₀ le_rfl
  obtain ⟨β₇₅₁, hβ₇₅₁_pos, h751⟩ := tendsto_lintegral_transportCost_empirical_u_and_w hα
  let β₀ : ℝ := min (min β₇₅₁ (α₀ / 160)) (min 2 (1 / (1024 * L₂ + 1)))
  have hβ₀_pos : 0 < β₀ := lt_min (lt_min hβ₇₅₁_pos (by positivity))
    (lt_min two_pos (by positivity))
  refine ⟨K₁, L₁, L₂, hK₁, hL₁, hL₂, β₀, hβ₀_pos, fun β ⟨hβ0, hβ_le⟩ => ?_⟩
  intro M P Qu Qw μ' ν'
  let IsA (μ ν : Measure ℝ) : Prop := IsRowRatioLimitLaw α α₀ (1 + α) β K₁ L₁ L₂ μ ν
  let IsB (ν μ : Measure ℝ) : Prop := IsColumnRatioLimitLaw β ν μ
  have hβ_751 : β ∈ Set.Ioc 0 β₇₅₁ :=
    ⟨hβ0, hβ_le.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hβ_160 : β ≤ α₀ / 160 := hβ_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hβ_80 : β ≤ α / 80 := by
    have h1 : α₀ ≤ α := min_le_left α 1
    linarith
  have hβ_2 : β ≤ 2 := hβ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hβ_contr : 512 * L₂ * β < 1 := by
    have h1 : β ≤ 1 / (1024 * L₂ + 1) := hβ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : β * (1024 * L₂ + 1) ≤ 1 := (le_div_iff₀ (by positivity)).1 h1
    nlinarith
  obtain ⟨hOpA_ex, hOpA_lip⟩ := hOpA hβ0 hβ_160
  obtain ⟨hOpB_ex, hOpB_lip⟩ := exists_isColumnRatioLimitLaw hβ0 hβ_2
  obtain ⟨h751_u, h751_w⟩ := h751 β hβ_751
  let μ_emp (N : ℕ) (a : Fin N → Fin (M N) → ℝ) : Measure ℝ :=
    empiricalMeasure (fun j : Fin (M N) => colRatio[a](Finset.univ, Finset.univ, j))
  -- Step 1: Uniqueness of fixed points `(μ, ν)` satisfying `(7.11)` + `IsA` + `IsB`
  have huniq : ∀ p₁ p₂ : Measure ℝ × Measure ℝ,
      IsProbabilityMeasure p₁.1 → p₁.1 (Icc (0 : ℝ) 1) = 1 → ∫ x, x ∂p₁.1 = α / (1 + α) →
      IsProbabilityMeasure p₁.2 → p₁.2 (Ici (0 : ℝ)) = 1 →
      ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂p₁.2 < ⊤ → IsA p₁.1 p₁.2 → IsB p₁.2 p₁.1 →
      IsProbabilityMeasure p₂.1 → p₂.1 (Icc (0 : ℝ) 1) = 1 → ∫ x, x ∂p₂.1 = α / (1 + α) →
      IsProbabilityMeasure p₂.2 → p₂.2 (Ici (0 : ℝ)) = 1 →
      IsA p₂.1 p₂.2 → IsB p₂.2 p₂.1 →
      p₁ = p₂ := by
    rintro ⟨μ₁, ν₁⟩ ⟨μ₂, ν₂⟩ hμ1p hμ1s hμ1m hν1p hν1s hν12 hA1 hB1
      hμ2p hμ2s hμ2m hν2p _ hA2 hB2
    exact eq_of_isRowRatioLimitLaw_and_isColumnRatioLimitLaw hβ0 hβ_contr hα₀_mean.le
      hOpA_lip hOpB_lip hμ1s hμ1m hν1s hν12 hA1 hB1 hμ2s hμ2m hA2 hB2
  -- Step 2: Uniform properties of `μ' N` and `ν' N` for large `N`
  have hN_ev : ∀ᶠ N : ℕ in atTop,
      1 ≤ β * (N : ℝ) ∧ 1 ≤ N ∧ N ≤ M N ∧ (M N : ℝ) ≤ (1 + α) * N ∧
      α * (N : ℝ) / 2 + 2 ≤ (M N - N : ℕ) ∧
      α₀ / 4 ≤ ((M N - N : ℕ) : ℝ) / (M N : ℝ) := by
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt
      (max (1 / β) (max 2 (max (6 / α) (2 / (α / (1 + α) - α₀ / 4)))))
    filter_upwards [eventually_ge_atTop (max N₁ 2)] with N hN
    have hN_ge1 : (N₁ : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_left _ _) hN
    have hN_ge2 : 2 ≤ N := le_trans (le_max_right _ _) hN
    have h1β : 1 / β < N := lt_of_lt_of_le ((le_max_left _ _).trans_lt hN₁) hN_ge1
    have h6α : 6 / α < N := lt_of_lt_of_le
      (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hN₁) hN_ge1
    have hgap_α : 2 / (α / (1 + α) - α₀ / 4) < N := lt_of_lt_of_le
      (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hN₁) hN_ge1
    have hγ : 1 ≤ β * (N : ℝ) := by have := (div_lt_iff₀ hβ0).1 h1β; linarith
    have hM_le : (M N : ℝ) ≤ (N : ℝ) * (1 + α) := Nat.floor_le (by positivity)
    have hM_ge : (N : ℝ) * (1 + α) - 1 < (M N : ℝ) := Nat.sub_one_lt_floor _
    have hαN : 6 < α * N := (div_lt_iff₀ hα).1 h6α |>.trans_eq (mul_comm _ _)
    have hMN : N ≤ M N := by
      have : (N : ℝ) < (M N : ℝ) := by nlinarith
      exact (Nat.cast_lt.1 this).le
    have hM0 : (0 : ℝ) < M N := by linarith [show (0 : ℝ) < N by positivity]
    refine ⟨hγ, by omega, hMN, by linarith, by rw [Nat.cast_sub hMN]; nlinarith, ?_⟩
    rw [Nat.cast_sub hMN, le_div_iff₀ hM0]
    have h1 : 2 < (α / (1 + α) - α₀ / 4) * N := by
      have := (div_lt_iff₀ (sub_pos.2 hα₀_mean)).1 hgap_α; linarith
    have h2 : α₀ / 4 * (M N : ℝ) ≤ α₀ / 4 * ((N : ℝ) * (1 + α)) :=
      mul_le_mul_of_nonneg_left hM_le (by positivity)
    have h3 : α * N - 1 < (M N : ℝ) - N := by linarith
    have h4 : α₀ / 4 * ((N : ℝ) * (1 + α)) ≤ α * N - 2 := by
      have h5 := mul_le_mul_of_nonneg_right h1.le (show (0 : ℝ) ≤ 1 + α by positivity)
      have heq : (α / (1 + α) - α₀ / 4) * (N : ℝ) * (1 + α) =
          α * N - α₀ / 4 * ((N : ℝ) * (1 + α)) := by field_simp
      linarith [show 2 ≤ 2 * (1 + α) by nlinarith]
    linarith
  -- Step 3: Support and fourth-moment bounds for `μ' N` and `ν' N`
  let M4 : ℝ := 2 * (4 * exp 1 * β / α) ^ 4
  have hμ'_props : ∀ N, IsProbabilityMeasure (μ' N) ∧ (μ' N) (Icc (0 : ℝ) 1) = 1 := fun N =>
    isProbabilityMeasure_and_support_muPrime hβ0 N
  have hν'_props : ∀ᶠ N in atTop,
      IsProbabilityMeasure (ν' N) ∧ (ν' N) (Ici (0 : ℝ)) = 1 ∧
      ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂(ν' N) ≤ ENNReal.ofReal M4 :=
    hN_ev.mono fun N ⟨hγ, _, hMN, _, hs, _⟩ =>
      isProbabilityMeasure_and_moment_nuPrime hα hβ0 hβ_80 hγ hMN hs
  -- Step 4: Every subsequence `(μ' (ψ k), ν' (ψ k))` has a further subsequence converging in `Δ`
  -- to a pair `(μ, ν)` satisfying all fixed-point conditions.
  have hsubseq_fp : ∀ (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ (φ : ℕ → ℕ) (μ ν : Measure ℝ), StrictMono φ ∧
        IsProbabilityMeasure μ ∧ μ (Icc (0 : ℝ) 1) = 1 ∧ ∫ x, x ∂μ = α / (1 + α) ∧
        IsProbabilityMeasure ν ∧ ν (Ici (0 : ℝ)) = 1 ∧
        ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂ν ≤ ENNReal.ofReal M4 ∧
        IsA μ ν ∧ IsB ν μ ∧
        Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2) (μ' (ψ (φ k))) μ)
          atTop (𝓝 0) ∧
        Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2) (ν' (ψ (φ k))) ν)
          atTop (𝓝 0) := by
    intro ψ hψ
    -- Shift past `N_ev` so all `ν' (ψ (k + k₀))` have 4th moment `≤ M4`
    obtain ⟨k₀, hk₀'⟩ := eventually_atTop.1
      (hψ.tendsto_atTop.eventually (hN_ev.and hν'_props))
    let ψ' : ℕ → ℕ := fun k => ψ (k + k₀)
    have hψ' : StrictMono ψ' := hψ.comp (strictMono_id.add_const k₀)
    have hk₀ : ∀ k, (1 ≤ β * (ψ' k : ℝ) ∧ 1 ≤ ψ' k ∧ ψ' k ≤ M (ψ' k) ∧
        (M (ψ' k) : ℝ) ≤ (1 + α) * ψ' k ∧ α * (ψ' k : ℝ) / 2 + 2 ≤ (M (ψ' k) - ψ' k : ℕ) ∧
        α₀ / 4 ≤ ((M (ψ' k) - ψ' k : ℕ) : ℝ) / (M (ψ' k) : ℝ)) ∧
        IsProbabilityMeasure (ν' (ψ' k)) ∧ (ν' (ψ' k)) (Ici (0 : ℝ)) = 1 ∧
        ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂(ν' (ψ' k)) ≤ ENNReal.ofReal M4 :=
      fun k => hk₀' (k + k₀) (Nat.le_add_left k₀ k)
    have hμ'_prob : ∀ k, IsProbabilityMeasure (μ' (ψ' k)) := fun k => (hμ'_props (ψ' k)).1
    have hν'_prob : ∀ k, IsProbabilityMeasure (ν' (ψ' k)) := fun k => (hk₀ k).2.1
    have hμ'_mom : ∀ k, ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂(μ' (ψ' k)) ≤ 1 := fun k => by
      have hae : ∀ᵐ x ∂(μ' (ψ' k)), x ∈ Icc (0 : ℝ) 1 :=
        ae_iff.2 ((prob_compl_eq_zero_iff measurableSet_Icc).2 (hμ'_props (ψ' k)).2)
      calc ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂(μ' (ψ' k)) ≤ ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂(μ' (ψ' k)) :=
            lintegral_mono_ae (hae.mono fun x hx => by
              rw [Real.enorm_eq_ofReal hx.1]
              exact (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_one.2 hx.2) (by norm_num)).trans
                (by simp))
        _ = 1 := by simp
    -- Compactness (Lemma 7.6.3) for `μ'` then for `ν'`
    obtain ⟨φ₁, μ, hφ₁, hμp, -, hμ_cl, hμ_lim⟩ :=
      exists_tendsto_transportCost_edist_sq_subseq (p := 4) (by norm_num) ENNReal.one_ne_top
        (fun k => μ' (ψ' k)) hμ'_mom
    obtain ⟨φ₂, ν, hφ₂, hνp, hν_mom, hν_cl, hν_lim⟩ :=
      exists_tendsto_transportCost_edist_sq_subseq (p := 4) (by norm_num) ENNReal.ofReal_ne_top
        (fun k => ν' (ψ' (φ₁ k))) (fun k => (hk₀ (φ₁ k)).2.2.2)
    let φ : ℕ → ℕ := fun k => φ₁ (φ₂ k) + k₀
    have hφ : StrictMono φ := (hφ₁.comp hφ₂).add_const k₀
    have hμ_lim' : Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2)
        (μ' (ψ (φ k))) μ) atTop (𝓝 0) := hμ_lim.comp hφ₂.tendsto_atTop
    have hν_lim' : Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2)
        (ν' (ψ (φ k))) ν) atTop (𝓝 0) := hν_lim
    have hμs : μ (Icc (0 : ℝ) 1) = 1 := hμ_cl (Icc 0 1) isClosed_Icc fun k => (hμ'_props (ψ' k)).2
    have hνs : ν (Ici (0 : ℝ)) = 1 :=
      hν_cl (Ici 0) isClosed_Ici fun k => (hk₀ (φ₁ k)).2.2.1
    -- Mean of `μ`: by Theorem 7.5.1 and (7.26), `∫ x d(μ_emp N) = (M N - N) / M N → α / (1 + α)`
    have hμ_mean : ∫ x, x ∂μ = α / (1 + α) := by
      have hμ_int : Integrable (fun x : ℝ => x) μ :=
        Integrable.of_bound aestronglyMeasurable_id 1
          ((ae_iff.2 ((prob_compl_eq_zero_iff measurableSet_Icc).2 hμs)).mono fun x hx => by
            rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
      -- For each `k`, pick a matrix `a_k` with `Δ(μ_emp (ψ (φ k)) a_k, μ' (ψ (φ k))) → 0`
      -- and `∀ x y, 0 < a_k x y`
      have hpick_a : ∀ k : ℕ, ∃ a : Fin (ψ (φ k)) → Fin (M (ψ (φ k))) → ℝ,
          (∀ x y, 0 < a x y) ∧
          transportCost (fun x y : ℝ => edist x y ^ 2) (μ_emp (ψ (φ k)) a) (μ' (ψ (φ k))) ≤
            (∫⁻ b, transportCost (fun x y : ℝ => edist x y ^ 2)
              (μ_emp (ψ (φ k)) b) (μ' (ψ (φ k))) ∂(P (ψ (φ k)))) + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        intro k
        set N := ψ (φ k)
        have hNprop := (hk₀ (φ₁ (φ₂ k))).1
        have hγ0 : 0 < β * (N : ℝ) := zero_lt_one.trans_le hNprop.1
        have : IsProbabilityMeasure weightLaw[β * (N : ℝ)] := isProbabilityMeasure_map_exp_neg_mul _
        have hpos_w : ∀ᵐ t ∂weightLaw[β * (N : ℝ)], 0 < t :=
          (ae_map_exp_neg_mul_mem_Icc hγ0.le).mono fun _ ht => (exp_pos _).trans_le ht.1
        have hPpos : ∀ᵐ a ∂(P N), ∀ x y, 0 < a x y :=
          ae_all_iff.2 fun x => ae_all_iff.2 fun y =>
            ((measurePreserving_eval (fun _ : Fin (M N) => weightLaw[β * (N : ℝ)]) y).comp
              (measurePreserving_eval (fun _ : Fin N =>
                Measure.pi fun _ : Fin (M N) =>
                  weightLaw[β * (N : ℝ)]) x)).quasiMeasurePreserving.ae
              hpos_w
        set I := ∫⁻ b, transportCost (fun x y : ℝ => edist x y ^ 2) (μ_emp N b) (μ' N) ∂(P N)
        by_contra! hall
        rcases eq_or_ne I ⊤ with htop | hfin
        · obtain ⟨a, ha⟩ := hPpos.exists
          have hlt := hall a ha; rw [htop, top_add] at hlt; exact not_top_lt hlt
        · have hge : I + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ I := calc
            I + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ = ∫⁻ _ : Fin N → Fin (M N) → ℝ,
                (I + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) ∂(P N) := by
              rw [lintegral_const, measure_univ, mul_one]
            _ ≤ I := lintegral_mono_ae (hPpos.mono fun a ha => (hall a ha).le)
          have hpos_k : (0 : ℝ≥0∞) < ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
            ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)
          exact (ENNReal.lt_add_right hfin hpos_k.ne').not_ge hge
      choose a_k ha_pos ha_le using hpick_a
      have hΔ_emp_μ : Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2)
          (μ_emp (ψ (φ k)) (a_k k)) μ) atTop (𝓝 0) := by
        have hinv : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
          ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
        have h1 : Tendsto (fun k => transportCost (fun x y : ℝ => edist x y ^ 2)
            (μ_emp (ψ (φ k)) (a_k k)) (μ' (ψ (φ k)))) atTop (𝓝 0) := by
          have hrhs : Tendsto (fun k =>
              (∫⁻ b, transportCost (fun x y : ℝ => edist x y ^ 2)
                (μ_emp (ψ (φ k)) b) (μ' (ψ (φ k))) ∂(P (ψ (φ k)))) + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹)
              atTop (𝓝 0) := by
            have hadd := (h751_u.comp (hψ.comp hφ).tendsto_atTop).add hinv
            rwa [zero_add] at hadd
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
            (fun _ => zero_le) ha_le
        have h2 : Tendsto (fun k => 2 * (transportCost (fun x y : ℝ => edist x y ^ 2)
            (μ_emp (ψ (φ k)) (a_k k)) (μ' (ψ (φ k))) +
            transportCost (fun x y : ℝ => edist x y ^ 2) (μ' (ψ (φ k))) μ)) atTop (𝓝 0) := by
          have := ENNReal.Tendsto.const_mul (h1.add hμ_lim')
            (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
          simpa using this
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
          fun k => by
            have := hμ'_prob (φ₁ (φ₂ k))
            exact transportCost_edist_sq_le_two_mul_add _ (μ' (ψ (φ k))) _
      -- Mean of `μ_emp (ψ (φ k)) (a_k k)` is `(M N - N) / M N → α / (1 + α)` AND `→ ∫ x, x ∂μ`
      have hmean_emp : ∀ k, ∫ x, x ∂(μ_emp (ψ (φ k)) (a_k k)) =
          ((M (ψ (φ k)) - ψ (φ k) : ℕ) : ℝ) / (M (ψ (φ k)) : ℝ) := fun k => by
        set N := ψ (φ k)
        have hNprop := (hk₀ (φ₁ (φ₂ k))).1
        have hMpos : 0 < M N := lt_of_lt_of_le (by have := hNprop.2.1; omega) hNprop.2.2.1
        have : Nonempty (Fin (M N)) := ⟨⟨0, hMpos⟩⟩
        rw [integral_empiricalMeasure _ (fun x => x), Fintype.card_fin]
        have hZ : Z[a_k k]((Finset.univ : Finset (Fin N)),
            (Finset.univ : Finset (Fin (M N)))) ≠ 0 :=
          (Finset.embeddingSum_pos (fun x _ y _ => ha_pos k x y) (by simpa using hNprop.2.2.1)).ne'
        have hsum := sum_embeddingSum_erase_div (S := Finset.univ) (T := Finset.univ) (a_k k) hZ
        simp only [Finset.card_univ, Fintype.card_fin] at hsum
        rw [hsum, smul_eq_mul, div_eq_inv_mul]
      have hmean_lim1 : Tendsto (fun k => ∫ x, x ∂(μ_emp (ψ (φ k)) (a_k k)))
          atTop (𝓝 (α / (1 + α))) := by
        simp_rw [hmean_emp]
        have hN_top : Tendsto (fun k => (ψ (φ k) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (hψ.comp hφ).tendsto_atTop
        have hMN_lim : Tendsto (fun k => (M (ψ (φ k)) : ℝ) / (ψ (φ k) : ℝ))
            atTop (𝓝 (1 + α)) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
            (tendsto_const_nhds.div_atTop hN_top : Tendsto (fun k => (1 : ℝ) / (ψ (φ k) : ℝ))
              atTop (𝓝 0))
          set N := ψ (φ k)
          have hNprop := (hk₀ (φ₁ (φ₂ k))).1
          have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hNprop.2.1)
          have hfl1 : (M N : ℝ) ≤ (N : ℝ) * (1 + α) := Nat.floor_le (by positivity)
          have hfl2 : (N : ℝ) * (1 + α) - 1 < (M N : ℝ) := by
            linarith [Nat.lt_floor_add_one ((N : ℝ) * (1 + α))]
          rw [Real.norm_eq_abs, abs_le]
          constructor
          · rw [le_sub_iff_add_le, le_div_iff₀ hN0]
            have : (-(1 / (N : ℝ)) + (1 + α)) * (N : ℝ) = (N : ℝ) * (1 + α) - 1 := by
              field_simp; ring
            linarith
          · rw [sub_le_iff_le_add, div_le_iff₀ hN0]
            have : (1 / (N : ℝ) + (1 + α)) * (N : ℝ) = (N : ℝ) * (1 + α) + 1 := by
              field_simp; ring
            linarith
        have heq : ∀ k, ((M (ψ (φ k)) - ψ (φ k) : ℕ) : ℝ) / (M (ψ (φ k)) : ℝ) =
            1 - ((M (ψ (φ k)) : ℝ) / (ψ (φ k) : ℝ))⁻¹ := fun k => by
          have hNprop := (hk₀ (φ₁ (φ₂ k))).1
          have hNpos : 0 < ψ (φ k) := Nat.lt_of_lt_of_le Nat.zero_lt_one hNprop.2.1
          have hMpos : 0 < M (ψ (φ k)) := lt_of_lt_of_le hNpos hNprop.2.2.1
          have hN0 : (0 : ℝ) < ψ (φ k) := Nat.cast_pos.2 hNpos
          have hM0 : (0 : ℝ) < M (ψ (φ k)) := Nat.cast_pos.2 hMpos
          rw [Nat.cast_sub hNprop.2.2.1]; field_simp; ring
        simp_rw [heq]
        have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (hMN_lim.inv₀ (by positivity))
        rwa [show (1 : ℝ) - (1 + α)⁻¹ = α / (1 + α) by field_simp; ring] at h1
      have hmean_lim2 : Tendsto (fun k => ∫ x, x ∂(μ_emp (ψ (φ k)) (a_k k)))
          atTop (𝓝 (∫ x, x ∂μ)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hε2 : 0 < ENNReal.ofReal ((ε / 2) ^ 2) := ENNReal.ofReal_pos.2 (by positivity)
        filter_upwards [(ENNReal.tendsto_nhds_zero.1 hΔ_emp_μ)
          (ENNReal.ofReal ((ε / 2) ^ 2)) hε2] with k hk
        set N := ψ (φ k)
        have hNprop := (hk₀ (φ₁ (φ₂ k))).1
        have hMpos : 0 < M N := lt_of_lt_of_le (by have := hNprop.2.1; omega) hNprop.2.2.1
        have : Nonempty (Fin (M N)) := ⟨⟨0, hMpos⟩⟩
        have hη_int : Integrable (fun x : ℝ => x) (μ_emp N (a_k k)) := by
          refine Integrable.of_bound aestronglyMeasurable_id 1 ?_
          have hm : MeasurableSet {a : ℝ | ¬‖a‖ ≤ 1} :=
            (isClosed_le continuous_norm continuous_const).measurableSet.compl
          rw [ae_iff, empiricalMeasure_apply _ hm]
          simp only [mul_eq_zero, ENNReal.inv_eq_zero, ENNReal.natCast_ne_top, false_or,
            Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies]
          intro j
          rw [Set.indicator_of_notMem]
          have h0 : 0 ≤ colRatio[a_k k](Finset.univ, Finset.univ, j) :=
            embeddingSum_erase_div_nonneg fun x _ y _ => (ha_pos k x y).le
          have h1 : colRatio[a_k k](Finset.univ, Finset.univ, j) ≤ 1 :=
            embeddingSum_erase_div_le_one fun x _ y _ => (ha_pos k x y).le
          simp only [Set.mem_ofPred_eq, not_not, Real.norm_eq_abs]
          rwa [abs_of_nonneg h0]
        have hsq := ofReal_sq_integral_sub_le_transportCost (g := id) LipschitzWith.id hη_int hμ_int
        simp only [ENNReal.coe_one, one_pow, one_mul, id_eq] at hsq
        have hsq_le : (∫ x, x ∂(μ_emp N (a_k k)) - ∫ x, x ∂μ) ^ 2 ≤ (ε / 2) ^ 2 :=
          (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hsq.trans hk)
        rw [Real.dist_eq]
        nlinarith [sq_abs (∫ x, x ∂(μ_emp N (a_k k)) - ∫ x, x ∂μ),
          abs_nonneg (∫ x, x ∂(μ_emp N (a_k k)) - ∫ x, x ∂μ)]
      exact tendsto_nhds_unique hmean_lim2 hmean_lim1
    -- Proposition 7.6.4 along the subsequence: `IsA μ ν` (by showing `ν = Aμ`)
    have hIsA : IsA μ ν := by
      obtain ⟨Aμ, hAμp, _, _, hAμ⟩ := hOpA_ex hμs (hμ_mean ▸ hα₀_mean.le)
      have hν'_Aμ := tendsto_transportCost_nuPrime_rowRatioLimitLaw_subseq hα hβ0 hβ_80
        hμ_mean hAμ (hψ.comp hφ) h751_u hμ_lim'
      have hν_eq : ν = Aμ := eq_of_tendsto_transportCost_edist_sq hν_lim' hν'_Aμ
      rw [hν_eq]
      intro N m hN hNm hm u hu0 hu1 hmean
      exact hAμ hN hNm hm hu0 hu1 hmean
    -- Finite 2nd moment of `ν` follows from finite 4th moment via Jensen (`(∫ x²)² ≤ ∫ x⁴`)
    have hν_mom2 : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν < ⊤ := by
      have hsq : (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν) ^ 2 ≤ ENNReal.ofReal M4 := by
        refine (pow_lintegral_le_lintegral_pow (f := fun x => ‖x‖ₑ ^ (2 : ℝ))
          (continuous_enorm.measurable.pow_const _).aemeasurable two_ne_zero).trans ?_
        refine (lintegral_mono fun x => ?_).trans hν_mom
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
      have hsq_lt : (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν) ^ 2 < ⊤ := hsq.trans_lt ENNReal.ofReal_lt_top
      exact (ENNReal.pow_lt_top_iff.1 hsq_lt).resolve_right two_ne_zero
    -- Proposition 7.6.6 along the subsequence: `IsB ν μ` (by showing `μ = Bν`)
    have hIsB : IsB ν μ := by
      obtain ⟨Bν, hBνp, _, hBν⟩ := hOpB_ex hνs hν_mom2.ne
      have hμ'_Bν := tendsto_transportCost_muPrime_columnRatioLimitLaw_subseq hβ0 hβ_2
        hν_mom2.ne hBν (hψ.comp hφ) h751_w hν_lim'
      have hμ_eq : μ = Bν := eq_of_tendsto_transportCost_edist_sq hμ_lim' hμ'_Bν
      rw [hμ_eq]
      intro N hN w hw0
      exact hBν hN hw0
    exact ⟨φ, μ, ν, hφ, hμp, hμs, hμ_mean, hνp, hνs, hν_mom, hIsA, hIsB, hμ_lim', hν_lim'⟩
  -- Step 5: From `hsubseq_fp` + `huniq`, deduce existence, uniqueness, and full convergence.
  obtain ⟨φ₀, μ, ν, hφ₀, hμp, hμs, hμm, hνp, hνs, hν_mom, hIsA, hIsB, _, _⟩ :=
    hsubseq_fp id strictMono_id
  have hmom2_of_mom4 : ∀ {θ : Measure ℝ} [IsProbabilityMeasure θ],
      ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂θ ≤ ENNReal.ofReal M4 → ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂θ < ⊤ := by
    intro θ _ h4
    have hsq : (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂θ) ^ 2 ≤ ENNReal.ofReal M4 := by
      refine (pow_lintegral_le_lintegral_pow (f := fun x => ‖x‖ₑ ^ (2 : ℝ))
        (continuous_enorm.measurable.pow_const _).aemeasurable two_ne_zero).trans ?_
      refine (lintegral_mono fun x => ?_).trans h4
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    exact (ENNReal.pow_lt_top_iff.1 (hsq.trans_lt ENNReal.ofReal_lt_top)).resolve_right two_ne_zero
  -- Full convergence `Δ(μ' N, μ) → 0` and `Δ(ν' N, ν) → 0` by the subsequence principle:
  -- if not, some subsequence stays `≥ ε > 0`, contradicting `hsubseq_fp` + `huniq`.
  have hμ'_lim : Tendsto (fun N => transportCost (fun x y : ℝ => edist x y ^ 2) (μ' N) μ)
      atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hfreq : ∃ᶠ N in atTop, ε < transportCost (fun x y : ℝ => edist x y ^ 2) (μ' N) μ :=
      hnot.mono fun _ h => lt_of_not_ge h
    obtain ⟨ψ, hψ, hψ_gt⟩ := Filter.extraction_of_frequently_atTop hfreq
    obtain ⟨φ, μ₁, ν₁, hφ, hμ1p, hμ1s, hμ1m, hν1p, hν1s, hν1m, hA1, hB1, hμ1_lim, _⟩ :=
      hsubseq_fp ψ hψ
    have heq := huniq (μ₁, ν₁) (μ, ν) hμ1p hμ1s hμ1m hν1p hν1s (hmom2_of_mom4 hν1m)
      hA1 hB1 hμp hμs hμm hνp hνs hIsA hIsB
    have hμeq : μ₁ = μ := congrArg Prod.fst heq
    rw [hμeq] at hμ1_lim
    obtain ⟨k, hk⟩ := ((ENNReal.tendsto_nhds_zero.1 hμ1_lim) ε hε).exists
    exact (hψ_gt (φ k)).not_ge hk
  have hν'_lim : Tendsto (fun N => transportCost (fun x y : ℝ => edist x y ^ 2) (ν' N) ν)
      atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hfreq : ∃ᶠ N in atTop, ε < transportCost (fun x y : ℝ => edist x y ^ 2) (ν' N) ν :=
      hnot.mono fun _ h => lt_of_not_ge h
    obtain ⟨ψ, hψ, hψ_gt⟩ := Filter.extraction_of_frequently_atTop hfreq
    obtain ⟨φ, μ₁, ν₁, hφ, hμ1p, hμ1s, hμ1m, hν1p, hν1s, hν1m, hA1, hB1, _, hν1_lim⟩ :=
      hsubseq_fp ψ hψ
    have heq := huniq (μ₁, ν₁) (μ, ν) hμ1p hμ1s hμ1m hν1p hν1s (hmom2_of_mom4 hν1m)
      hA1 hB1 hμp hμs hμm hνp hνs hIsA hIsB
    have hνeq : ν₁ = ν := congrArg Prod.snd heq
    rw [hνeq] at hν1_lim
    obtain ⟨k, hk⟩ := ((ENNReal.tendsto_nhds_zero.1 hν1_lim) ε hε).exists
    exact (hψ_gt (φ k)).not_ge hk
  -- Combine with `tendsto_transportCost_law_u_muPrime` and `tendsto_transportCost_law_w_nuPrime`
  have hlaw_u : ∀ (j : ∀ N, 0 < M N → Fin (M N)),
      Tendsto (fun N =>
        if hM : 0 < M N then
          transportCost (fun x y : ℝ => edist x y ^ 2)
            ((P N).map fun a => colRatio[a](Finset.univ, Finset.univ, j N hM)) μ
        else 0) atTop (𝓝 0) := fun j => by
    have h1 := tendsto_transportCost_law_u_muPrime hα hβ0 hβ_80 hβ_2 j
    have h2 : Tendsto (fun N =>
        2 * ((if hM : 0 < M N then
          transportCost (fun x y : ℝ => edist x y ^ 2)
            ((P N).map fun a => colRatio[a](Finset.univ, Finset.univ, j N hM)) (μ' N)
        else 0) + transportCost (fun x y : ℝ => edist x y ^ 2) (μ' N) μ)) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞)) (h1.add hμ'_lim)
        (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
      rwa [zero_add, mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun _ => zero_le) fun N => ?_
    by_cases hM : 0 < M N
    · rw [dite_eq_left hM, dite_eq_left hM]
      have := (hμ'_props N).1
      exact transportCost_edist_sq_le_two_mul_add _ (μ' N) _
    · rw [dite_eq_right hM]; exact zero_le
  have hlaw_w : ∀ (i : ∀ N, 0 < N → Fin N),
      Tendsto (fun N =>
        if hN : 0 < N then
          transportCost (fun x y : ℝ => edist x y ^ 2)
            ((P N).map fun a => rowRatio[a](Finset.univ, Finset.univ, i N hN)) ν
        else 0) atTop (𝓝 0) := fun i => by
    have h1 := tendsto_transportCost_law_w_nuPrime hα hβ0 hβ_80 i
    have h2 : Tendsto (fun N =>
        2 * ((if hN : 0 < N then
          transportCost (fun x y : ℝ => edist x y ^ 2)
            ((P N).map fun a => rowRatio[a](Finset.univ, Finset.univ, i N hN)) (ν' N)
        else 0) + transportCost (fun x y : ℝ => edist x y ^ 2) (ν' N) ν)) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞)) (h1.add hν'_lim)
        (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
      rwa [zero_add, mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hν'_props] with N ⟨hν'p, _, _⟩
    by_cases hN : 0 < N
    · rw [dite_eq_left hN, dite_eq_left hN]
      exact transportCost_edist_sq_le_two_mul_add _ (ν' N) _
    · rw [dite_eq_right hN]; exact zero_le
  refine ⟨(μ, ν), ⟨hμp, hμs, hμm, hνp, hνs, hmom2_of_mom4 hν_mom,
    hIsA, hIsB, hμ'_lim, hν'_lim, hlaw_u, hlaw_w⟩, ?_⟩
  rintro ⟨μ₁, ν₁⟩ ⟨hμ1p, hμ1s, hμ1m, hν1p, hν1s, hν12, hA1, hB1, _, _, _, _⟩
  exact huniq (μ₁, ν₁) (μ, ν) hμ1p hμ1s hμ1m hν1p hν1s hν12 hA1 hB1
    hμp hμs hμm hνp hνs hIsA hIsB

end MainTheorem

end SpinGlasses

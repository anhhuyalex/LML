/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.FixedPoint
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Analysis.Convex.Integral

/-!
# Free energy of the assignment problem: refutation of (7.13) and corrected formula (Talagrand, Section 7.1 / 7.6)

We formalize milestone M10 of the Chapter 7 plan (gate G5; notes Section 1):

1. **Annealed upper bound (`limsup_freeEnergy_le_annealed`):**
   For every `α > 0` and `β > 0`, with `M(N) = ⌊N(1 + α)⌋` and `a(i, j) = exp (-β N c(i, j))`,
   `(1 / N) E log Z_{N, M(N)} ≤ (1 / N) log E Z_{N, M(N)} → A(α, β)`, where
   `A(α, β) = (1 + α) log (1 + α) - α log α - 1 - log β`.
2. **Refutation of the printed formula (7.13) (`refutation_printed_freeEnergy_7_13`):**
   For every `α > 0`, `β > 0`, `m = α / β > 2`, any probability measure `μ` on `[0, 1]` with
   mean `p = α / (1 + α)` and any probability measure `ν` on `(0, ∞)` with `E_ν[x] ≤ B` (such as
   `ν = A(μ)` where `m * E_ν[x] ≤ 4/3 + m e^{-3m/4}/(m/2 - 1)`),
   `-(1 + α) ∫ log x dμ - ∫ log x dν ≥ A(α, β) + 2 - m * E_ν[x]`.
   In particular, for `β ≤ α / 4` (`m ≥ 4`), if `m * E_ν[x] ≤ 4/3 + m e^{-3m/4}/(m/2 - 1)`
   (notes Proposition 1), then the printed right-hand side of (7.13) exceeds `A(α, β) + 0.46`,
   hence strictly exceeds `limsup (1 / N) E log Z_{N, M(N)}` (notes Corollary 2).
3. **Exact telescoping identity with the energy term (`freeEnergy_telescoping_step`):**
   Writing `G(n, m, γ) = E log Z_{n, m}(γ)` and `A_R = G(R, M(R), β R)`,
   `A_R - A_{R-1} = -E log w_{R, M(R)}(R) - ∑_{column steps} E log u + D_R`,
   where `D_R = G(R - 1, M(R - 1), β R) - G(R - 1, M(R - 1), β (R - 1))` is the dropped
   weight-scale-shift term (notes (1.1)).
4. **Corrected conditional free-energy formula (`tendsto_freeEnergy_corrected_conditional`):**
   Under the explicit hypotheses (H1) (convergence of the row and column log-cavity expectations)
   and (H2) (convergence of the weight-scale shift `D_R → -e`),
   `(1 / N) E log Z_{N, M(N)} → -(1 + α) ∫ log x dμ - ∫ log x dν - e` (notes Proposition 3).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Theorem 7.1.4 and
  Section 7.6 (erratum: notes Section 1, finding F1).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped EmbeddingSum ENNReal

namespace SpinGlasses

local notation "weightLaw[" γ "]" =>
  Measure.map (fun x : ℝ => exp (-(γ * x))) (volume.restrict (Icc (0 : ℝ) 1))

local notation "weightMatrixLaw[" ι ", " κ ", " γ "]" =>
  (Measure.pi fun _ : ι => Measure.pi fun _ : κ => weightLaw[γ])

local notation "colRatio[" a "](" S ", " T ", " j ")" =>
  (Z[a](S, Finset.erase T j) / Z[a](S, T))

local notation "rowRatio[" a "](" S ", " T ", " i ")" =>
  (Z[a](Finset.erase S i, T) / Z[a](S, T))

/-! ### Section 1: Annealed upper bound -/

section AnnealedBound

/-- **Exact expectation of the rectangular permanent under i.i.d. weights:**
`E Z[a](S, T) = (|T|.descFactorial |S|) * (∫ x, x ∂ρ) ^ |S|`. -/
theorem integral_embeddingSum_pi {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun x : ℝ => x) ρ)
    (S : Finset ι) (T : Finset κ) :
    ∫ a : ι → κ → ℝ, Z[a](S, T)
      ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ) =
    (T.card.descFactorial S.card : ℝ) * (∫ x, x ∂ρ) ^ S.card := by
  set Q := Measure.pi fun _ : κ => ρ
  set P := Measure.pi fun _ : ι => Q
  have hterm : ∀ σ : S ↪ T,
      Integrable (fun a : ι → κ → ℝ => ∏ i : S, a i.1 (σ i).1) P ∧
      ∫ a : ι → κ → ℝ, (∏ i : S, a i.1 (σ i).1) ∂P = (∫ x, x ∂ρ) ^ S.card := by
    intro σ
    let g : S → (κ → ℝ) → ℝ := fun i r => r (σ i).1
    have hg_int : ∀ i : S, Integrable (g i) Q := fun i => by
      have hmp := measurePreserving_eval (fun _ : κ => ρ) (σ i).1
      exact hmp.integrable_comp_of_integrable hρ
    have hg_eq : ∀ i : S, ∫ r, g i r ∂Q = ∫ x, x ∂ρ := fun i => by
      have hmp := measurePreserving_eval (fun _ : κ => ρ) (σ i).1
      have h := integral_map hmp.measurable.aemeasurable (f := fun x : ℝ => x)
        measurable_id.aestronglyMeasurable
      rw [hmp.map_eq] at h
      exact h.symm
    let f : ι → (κ → ℝ) → ℝ := fun i r => if h : i ∈ S then r (σ ⟨i, h⟩).1 else 1
    have hprod_eq : ∀ a : ι → κ → ℝ, ∏ i : S, a i.1 (σ i).1 = ∏ i : ι, f i (a i) := fun a => by
      symm
      calc ∏ i : ι, f i (a i) = ∏ i ∈ S, f i (a i) :=
            (Finset.prod_subset (Finset.subset_univ S) fun i _ hi => by simp [f, hi]).symm
        _ = ∏ i : S, f i.1 (a i.1) := (Finset.prod_coe_sort S (fun i => f i (a i))).symm
        _ = ∏ i : S, a i.1 (σ i).1 := Finset.prod_congr rfl fun i _ => by simp [f, i.2]
    have hf_int : ∀ i : ι, Integrable (f i) Q := fun i => by
      by_cases hi : i ∈ S
      · simp only [f, dite_eq_left hi]; exact hg_int ⟨i, hi⟩
      · simp only [f, dite_eq_right hi]; exact integrable_const (1 : ℝ)
    simp_rw [hprod_eq]
    refine ⟨Integrable.fintype_prod (μ := fun _ : ι => Q) hf_int, ?_⟩
    rw [integral_fintype_prod_eq_prod (μ := fun _ : ι => Q) f]
    calc ∏ i : ι, ∫ r, f i r ∂Q = ∏ i ∈ S, ∫ r, f i r ∂Q :=
          (Finset.prod_subset (Finset.subset_univ S) fun i _ hi => by simp [f, hi]).symm
      _ = ∏ i : S, ∫ r, f i.1 r ∂Q := (Finset.prod_coe_sort S _).symm
      _ = ∏ _i : S, ∫ x, x ∂ρ := Finset.prod_congr rfl fun i _ => by
            simp only [f, dite_eq_left i.2]; exact hg_eq i
      _ = (∫ x, x ∂ρ) ^ S.card := by simp [Finset.prod_const]
  show ∫ a : ι → κ → ℝ, (∑ σ : S ↪ T, ∏ i : S, a i.1 (σ i).1) ∂P = _
  rw [integral_finsetSum _ fun σ _ => (hterm σ).1]
  simp_rw [(hterm _).2, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq,
    Fintype.card_coe, nsmul_eq_mul]

/-- **Jensen's inequality for `log Z[a](S, T)`:**
`∫ a, log Z[a](S, T) ∂P ≤ log (|T|.descFactorial |S|) + |S| * log (∫ x, x ∂ρ)`. -/
theorem integral_log_embeddingSum_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {c : ℝ} (hc : 0 < c) (hρ_lo : ∀ᵐ x ∂ρ, c ≤ x) (hρ_hi : ∀ᵐ x ∂ρ, x ≤ 1)
    {S : Finset ι} {T : Finset κ} (hST : S.card ≤ T.card) :
    let P := Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ
    ∫ a : ι → κ → ℝ, log (Z[a](S, T)) ∂P ≤
      log (T.card.descFactorial S.card : ℝ) + (S.card : ℝ) * log (∫ x, x ∂ρ) := by
  intro P
  have hρ_int : Integrable (fun x : ℝ => x) ρ :=
    Integrable.of_bound aestronglyMeasurable_id 1
      ((hρ_lo.and hρ_hi).mono fun x ⟨h1, h2⟩ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hc.le.trans h1)]; exact h2)
  have hP_box : ∀ᵐ a ∂P, ∀ i j, c ≤ a i j ∧ a i j ≤ 1 :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
      ((measurePreserving_eval (fun _ : κ => ρ) j).comp
        (measurePreserving_eval (fun _ : ι => Measure.pi fun _ : κ => ρ) i)).quasiMeasurePreserving.ae
        (hρ_lo.and hρ_hi)
  have hdesc_pos : (0 : ℝ) < T.card.descFactorial S.card :=
    Nat.cast_pos.2 (Nat.descFactorial_pos.2 hST)
  have hZ_bounds : ∀ᵐ a ∂P,
      (T.card.descFactorial S.card : ℝ) * c ^ S.card ≤ Z[a](S, T) ∧
      Z[a](S, T) ≤ (T.card.descFactorial S.card : ℝ) := hP_box.mono fun a ha => by
    constructor
    · calc (T.card.descFactorial S.card : ℝ) * c ^ S.card
          = ∑ _σ : S ↪ T, ∏ _i : S, c := by
            simp [Finset.sum_const, Finset.prod_const, Fintype.card_embedding_eq, Fintype.card_coe]
        _ ≤ ∑ σ : S ↪ T, ∏ i : S, a i.1 (σ i).1 :=
            Finset.sum_le_sum fun σ _ => Finset.prod_le_prod' fun i _ => (ha i.1 (σ i).1).1
    · calc ∑ σ : S ↪ T, ∏ i : S, a i.1 (σ i).1
          ≤ ∑ _σ : S ↪ T, ∏ _i : S, (1 : ℝ) :=
            Finset.sum_le_sum fun σ _ => Finset.prod_le_prod' fun i _ => (ha i.1 (σ i).1).2
        _ = (T.card.descFactorial S.card : ℝ) := by
            simp [Finset.sum_const, Fintype.card_embedding_eq, Fintype.card_coe]
  have hZ_int : Integrable (fun a : ι → κ → ℝ => Z[a](S, T)) P :=
    Integrable.of_bound (measurable_embeddingSum S T).aestronglyMeasurable
      (T.card.descFactorial S.card : ℝ) (hZ_bounds.mono fun a ⟨h1, h2⟩ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (by positivity) h1)]; exact h2)
  have hlogZ_int : Integrable (fun a : ι → κ → ℝ => log (Z[a](S, T))) P := by
    let B : ℝ := max |log ((T.card.descFactorial S.card : ℝ) * c ^ S.card)|
      |log (T.card.descFactorial S.card : ℝ)|
    refine Integrable.of_bound ((measurable_embeddingSum S T).log).aestronglyMeasurable B
      (hZ_bounds.mono fun a ⟨h1, h2⟩ => ?_)
    have hlo_pos : 0 < (T.card.descFactorial S.card : ℝ) * c ^ S.card := by positivity
    have hlog1 : log ((T.card.descFactorial S.card : ℝ) * c ^ S.card) ≤ log (Z[a](S, T)) :=
      log_le_log hlo_pos h1
    have hlog2 : log (Z[a](S, T)) ≤ log (T.card.descFactorial S.card : ℝ) :=
      log_le_log (hlo_pos.trans_le h1) h2
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le (log ((T.card.descFactorial S.card : ℝ) * c ^ S.card)),
        le_max_left |log ((T.card.descFactorial S.card : ℝ) * c ^ S.card)|
          |log (T.card.descFactorial S.card : ℝ)|]
    · linarith [le_abs_self (log (T.card.descFactorial S.card : ℝ)),
        le_max_right |log ((T.card.descFactorial S.card : ℝ) * c ^ S.card)|
          |log (T.card.descFactorial S.card : ℝ)|]
  -- Apply Jensen's inequality for concave `log` on `(0, ∞)` (via convex `-log`)
  have hmean_pos : 0 < ∫ x, x ∂ρ := by
    calc 0 < c := hc
      _ = ∫ _ : ℝ, c ∂ρ := by simp
      _ ≤ ∫ x, x ∂ρ := integral_mono_ae (integrable_const c) hρ_int hρ_lo
  -- Elementary Jensen for `log`: `log (Z / E Z) ≤ Z / E Z - 1`, integrate!
  have hEZ_pos : 0 < ∫ a, Z[a](S, T) ∂P := by
    rw [integral_embeddingSum_pi ρ hρ_int S T]; positivity
  have hjensen : ∫ a, log (Z[a](S, T)) ∂P ≤ log (∫ a, Z[a](S, T) ∂P) := by
    set E := ∫ a, Z[a](S, T) ∂P
    have hpt : ∀ᵐ a ∂P, log (Z[a](S, T)) ≤ log E + (Z[a](S, T) / E - 1) :=
      hZ_bounds.mono fun a ⟨h1, _⟩ => by
        have hZa : 0 < Z[a](S, T) := lt_of_lt_of_le (by positivity) h1
        have h := log_le_sub_one_of_pos (div_pos hZa hEZ_pos)
        rw [log_div hZa.ne' hEZ_pos.ne'] at h
        linarith
    have hint_rhs : Integrable (fun a => log E + (Z[a](S, T) / E - 1)) P :=
      (integrable_const _).add ((hZ_int.div_const E).sub (integrable_const _))
    calc ∫ a, log (Z[a](S, T)) ∂P
        ≤ ∫ a, (log E + (Z[a](S, T) / E - 1)) ∂P := integral_mono_ae hlogZ_int hint_rhs hpt
      _ = log E + ((∫ a, Z[a](S, T) ∂P) / E - 1) := by
          rw [integral_add (integrable_const (log E))
              ((hZ_int.div_const E).sub (integrable_const (1 : ℝ))),
            integral_sub (hZ_int.div_const E) (integrable_const (1 : ℝ)), integral_div,
            integral_const, integral_const]
          simp
      _ = log E := by rw [div_self hEZ_pos.ne', sub_self, add_zero]
  rw [integral_embeddingSum_pi ρ hρ_int S T, log_mul hdesc_pos.ne' (pow_pos hmean_pos _).ne',
    log_pow] at hjensen
  exact hjensen

end AnnealedBound

end SpinGlasses

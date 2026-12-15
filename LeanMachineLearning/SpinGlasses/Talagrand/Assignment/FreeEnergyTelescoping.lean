/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.FreeEnergyAnnealedBound
import LeanMachineLearning.ForMathlib.Analysis.Cesaro
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpSlope
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.CoordinateAverageBound
import LeanMachineLearning.SpinGlasses.Talagrand.Assignment.MatrixExchangeability

/-!
# Telescoping for the free energy of the assignment problem (Talagrand, Section 7.6)

Let `G(n, m, γ) = E log Z` for `n` rows, `m` columns and the weights `exp (-γ c i j)` with uniform
costs. The free energy for `n` rows and `M(n) = ⌊n(1 + α)⌋` columns at the scale `γ = β n` is a sum
over `n` of increments. Each increment has three parts: adding one row gives `-E log w` for a row
ratio `w`, adding the columns gives `-E log u` for column ratios `u`, and the change of the scale
from `β n` to `β (n + 1)` gives the term `D_{n+1} = G(n, M(n), β(n+1)) - G(n, M(n), βn)`. The book
drops `D_{n+1}`. It does not tend to `0`: by convexity in `γ` it is close to `-β` times the mean
total cost.

## Main statements

* `SpinGlasses.integral_log_embeddingSum_sub_erase_row`,
  `SpinGlasses.integral_log_embeddingSum_sub_erase_col`: the increment of `E log Z` for one row or
  one column is `-E log` of the cavity ratio.
* `SpinGlasses.assignment_freeEnergy_telescoping_step`: the three parts of one increment.
* `SpinGlasses.tendsto_assignment_freeEnergy_of_cavity_and_scale_limits`: the limit of the free
  energy, if the three parts converge.
* `SpinGlasses.log_embeddingSum_exp_sub_bounds`, `SpinGlasses.assignment_scale_shift_bounds`: the
  increment of `log Z` in `γ` is between two multiples of mean costs.
* `SpinGlasses.tendsto_scaleShift_of_tendsto_meanCost`: `D_{n+1} → -e` if `β` times the mean cost
  tends to `e` at the scales `βn` and `β(n + 1)`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 7.6.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Filter Topology
open scoped EmbeddingSum SpinGlasses.Assignment

namespace SpinGlasses

/-! ### Removing one row or one column -/

section RemoveOne

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {S S' : Finset ι} {T T' : Finset κ}

/-- `E log Z(S, T) - E log Z(S', T') = -E log (Z(S', T') / Z(S, T))` for i.i.d. entries in `[c, d]`,
`c > 0`. -/
private lemma integral_log_embeddingSum_sub (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {c d : ℝ}
    (hc : 0 < c) (hρ_lo : ∀ᵐ x ∂ρ, c ≤ x) (hρ_hi : ∀ᵐ x ∂ρ, x ≤ d) (hST : S.card ≤ T.card)
    (hST' : S'.card ≤ T'.card) :
    (∫ a : ι → κ → ℝ, log (Z[a](S, T)) ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ)) -
        ∫ a : ι → κ → ℝ, log (Z[a](S', T')) ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ) =
      -∫ a : ι → κ → ℝ, log (Z[a](S', T') / Z[a](S, T))
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ) := by
  rw [← integral_sub (integrable_log_embeddingSum_pi ρ hc hρ_lo hρ_hi hST)
    (integrable_log_embeddingSum_pi ρ hc hρ_lo hρ_hi hST'), ← integral_neg]
  refine integral_congr_ae ((ae_forall_forall_pi_pi (ι := ι) (κ := κ) hρ_lo).mono fun a ha => ?_)
  dsimp only
  rw [log_div (Finset.embeddingSum_pos (fun x _ y _ => hc.trans_le (ha x y)) hST').ne'
    (Finset.embeddingSum_pos (fun x _ y _ => hc.trans_le (ha x y)) hST).ne', neg_sub]

/-- **Exact row-removal identity for `E log Z`** (notes Section 1.4):
`E log Z(S, T) - E log Z(S.erase i, T) = -E log w(S, T, i)`. -/
theorem integral_log_embeddingSum_sub_erase_row [DecidableEq ι] (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] {c d : ℝ} (hc : 0 < c) (hρ_lo : ∀ᵐ x ∂ρ, c ≤ x)
    (hρ_hi : ∀ᵐ x ∂ρ, x ≤ d) {i : ι} (hST : S.card ≤ T.card) :
    (∫ a : ι → κ → ℝ, log (Z[a](S, T)) ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ)) -
        (∫ a : ι → κ → ℝ, log (Z[a](S.erase i, T))
          ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ)) =
      -∫ a : ι → κ → ℝ, log (rowRatio[a](S, T, i))
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ) :=
  integral_log_embeddingSum_sub ρ hc hρ_lo hρ_hi hST
    ((Finset.card_le_card (erase_subset _ _)).trans hST)

/-- **Exact column-removal identity for `E log Z`:**
`E log Z(S, T) - E log Z(S, T.erase j) = -E log u(S, T, j)`. -/
theorem integral_log_embeddingSum_sub_erase_col [DecidableEq κ] (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] {c d : ℝ} (hc : 0 < c) (hρ_lo : ∀ᵐ x ∂ρ, c ≤ x)
    (hρ_hi : ∀ᵐ x ∂ρ, x ≤ d) {j : κ} (hST : S.card ≤ (T.erase j).card) :
    (∫ a : ι → κ → ℝ, log (Z[a](S, T)) ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ)) -
        (∫ a : ι → κ → ℝ, log (Z[a](S, T.erase j))
          ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ)) =
      -∫ a : ι → κ → ℝ, log (colRatio[a](S, T, j))
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => ρ) :=
  integral_log_embeddingSum_sub ρ hc hρ_lo hρ_hi
    (hST.trans (Finset.card_le_card (erase_subset _ _))) hST

end RemoveOne

/-! ### The telescoping sum -/

/-- **Averages over blocks of steps.** If `u R j` is close to `l` for all `j < M R - M (R - 1)` when
`R` is large, where `M n = ⌊n a⌋`, then the sum of `u R j` over the blocks `R ≤ N`, divided by `N`,
tends to `a l`. -/
private lemma tendsto_inv_mul_sum_Icc_sum_range_floor {a l : ℝ} (ha : 0 ≤ a) {u : ℕ → ℕ → ℝ}
    (hu : ∀ ε > 0, ∀ᶠ R : ℕ in atTop,
      ∀ j < ⌊(R : ℝ) * a⌋₊ - ⌊((R - 1 : ℕ) : ℝ) * a⌋₊, |u R j - l| ≤ ε) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ R ∈ Finset.Icc 1 N,
      ∑ j ∈ Finset.range (⌊(R : ℝ) * a⌋₊ - ⌊((R - 1 : ℕ) : ℝ) * a⌋₊), u R j) atTop (𝓝 (a * l)) := by
  let M (n : ℕ) := ⌊(n : ℝ) * a⌋₊
  have hmono (R : ℕ) : M (R - 1) ≤ M R :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le R 1)) ha)
  have hsum (N : ℕ) : ∑ R ∈ Finset.Icc 1 N, ((M R - M (R - 1) : ℕ) : ℝ) = M N := by
    simp_rw [Nat.cast_sub (hmono _)]
    exact (Finset.eq_sum_Icc_sub_of_eq_zero (A := fun n => (M n : ℝ)) (by simp [M]) N).symm
  have hsplit (N : ℕ) :
      (N : ℝ)⁻¹ * ∑ R ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range (M R - M (R - 1)), u R j =
        (M N : ℝ) / N * l + (N : ℝ)⁻¹ * ∑ R ∈ Finset.Icc 1 N,
          ∑ j ∈ Finset.range (M R - M (R - 1)), (u R j - l) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← Finset.sum_mul, hsum]
    ring
  have hrem := Filter.tendsto_inv_mul_sum_Icc_sum_range_of_abs_le
    (d := fun R => M R - M (R - 1)) (v := fun R j => u R j - l) (C := a)
    (fun N => (hsum N).le.trans ((Nat.floor_le (by positivity)).trans_eq (mul_comm _ _))) hu
  simpa only [add_zero] using
    (((tendsto_natFloor_natCast_mul_div ha).mul_const l).add hrem).congr fun N => (hsplit N).symm

/-- **Corrected conditional free-energy formula (notes Proposition 3, gate G5).**
Let `α > 0`, `M(N) = ⌊N(1 + α)⌋`, and let `A_N = G(N, M(N), β N)` be the free energy of the
`N × M(N)` system at weight scale `γ = β N`. Suppose we have the exact telescoping decomposition
`A_R - A_{R-1} = w_step(R) + ∑_{j=1}^{M(R)-M(R-1)} u_step(R, j) + D_R` (`R ≥ 1`, `A_0 = 0`), where:
* **(H1a)** `w_step(R) → -∫ log x dν` (row-removal log-cavity limit);
* **(H1b)** `u_step(R, j) → -∫ log x dμ` uniformly in the `M(R) - M(R - 1)` column steps;
* **(H2)** `D_R → -e` (limit of the weight-scale-shift energy term `D_R`).

Then `(1 / N) A_N → -(1 + α) ∫ log x dμ - ∫ log x dν - e`.

This theorem is explicitly conditional on (H1) and (H2), as required by gate G5. -/
theorem tendsto_freeEnergy_of_cavity_limits
    {α : ℝ} (hα : 0 ≤ 1 + α)
    {A w_step D : ℕ → ℝ} {u_step : ℕ → ℕ → ℝ}
    {Iμ Iν e : ℝ}
    (hA0 : A 0 = 0)
    (htel : ∀ R : ℕ, 1 ≤ R →
      A R - A (R - 1) = w_step R +
        (∑ j ∈ Finset.range (⌊(R : ℝ) * (1 + α)⌋₊ - ⌊((R - 1 : ℕ) : ℝ) * (1 + α)⌋₊), u_step R j) +
        D R)
    (hH1a : Tendsto w_step atTop (𝓝 (-Iν)))
    (hH1b : ∀ ε > 0, ∀ᶠ R : ℕ in atTop,
      ∀ j < ⌊(R : ℝ) * (1 + α)⌋₊ - ⌊((R - 1 : ℕ) : ℝ) * (1 + α)⌋₊, |u_step R j - (-Iμ)| ≤ ε)
    (hH2 : Tendsto D atTop (𝓝 (-e))) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * A N) atTop (𝓝 (-(1 + α) * Iμ - Iν - e)) := by
  have hA (N : ℕ) : (N : ℝ)⁻¹ * A N =
      (N : ℝ)⁻¹ * (∑ R ∈ Finset.Icc 1 N, w_step R) +
      (N : ℝ)⁻¹ * (∑ R ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range
        (⌊(R : ℝ) * (1 + α)⌋₊ - ⌊((R - 1 : ℕ) : ℝ) * (1 + α)⌋₊), u_step R j) +
      (N : ℝ)⁻¹ * (∑ R ∈ Finset.Icc 1 N, D R) := by
    rw [Finset.eq_sum_Icc_sub_of_eq_zero hA0 N, ← mul_add, ← mul_add, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun R hR => htel R (Finset.mem_Icc.1 hR).1)
  have h := (hH1a.inv_mul_sum_Icc_one.add
    (tendsto_inv_mul_sum_Icc_sum_range_floor hα hH1b)).add hH2.inv_mul_sum_Icc_one
  rw [show -Iν + (1 + α) * -Iμ + -e = -(1 + α) * Iμ - Iν - e by ring] at h
  exact h.congr fun N => (hA N).symm

/-- `E log Z(S, T)` depends only on the numbers of rows and columns. -/
private lemma integral_log_embeddingSum_eq_of_card_eq {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ]
    [Fintype ι'] [Fintype κ'] {γ : ℝ} {S : Finset ι} {T : Finset κ} {S' : Finset ι'}
    {T' : Finset κ'} (hS : S.card = S'.card) (hT : T.card = T'.card) :
    ∫ a : ι → κ → ℝ, log (Z[a](S, T)) ∂weightMatrixLaw[ι, κ, γ] =
      ∫ a : ι' → κ' → ℝ, log (Z[a](S', T')) ∂weightMatrixLaw[ι', κ', γ] :=
  ((identDistrib_embeddingSum_of_card_eq (μ := weightLaw[γ]) (φ := fun x : ℝ => x) measurable_id
    hS hT).comp measurable_log).integral_eq

/-- The weights `exp (-γ c)`, `c ∈ [0, 1]`, lie in `[exp (-|γ|), exp |γ|]` for every real `γ`. -/
private lemma ae_weightLaw_mem_Icc (γ : ℝ) :
    ∀ᵐ x ∂weightLaw[γ], x ∈ Set.Icc (exp (-|γ|)) (exp |γ|) :=
  (ae_map_iff (by fun_prop) measurableSet_Icc).2
    (ae_restrict_of_forall_mem measurableSet_Icc fun c hc => by
      have h : |γ * c| ≤ |γ| := by
        rw [abs_mul, abs_of_nonneg hc.1]; exact mul_le_of_le_one_right (abs_nonneg _) hc.2
      exact ⟨exp_le_exp.2 (neg_le_neg ((le_abs_self _).trans h)),
        exp_le_exp.2 ((neg_le_abs _).trans h)⟩)

/-- Adding one row: `G(n + 1, m, γ) - G(n, m, γ) = -E log w_{n+1, m}(last)`. -/
private lemma integral_log_embeddingSum_succ_row_sub {n m : ℕ} (hnm : n + 1 ≤ m) (γ : ℝ) :
    (∫ a : Fin (n + 1) → Fin m → ℝ, log (Z[a](Finset.univ, Finset.univ))
        ∂weightMatrixLaw[Fin (n + 1), Fin m, γ]) -
      (∫ a : Fin n → Fin m → ℝ, log (Z[a](Finset.univ, Finset.univ))
        ∂weightMatrixLaw[Fin n, Fin m, γ]) =
      -∫ a : Fin (n + 1) → Fin m → ℝ, log (rowRatio[a](Finset.univ, Finset.univ, Fin.last n))
        ∂weightMatrixLaw[Fin (n + 1), Fin m, γ] := by
  rw [← integral_log_embeddingSum_sub_erase_row weightLaw[γ] (exp_pos _)
    ((ae_weightLaw_mem_Icc γ).mono fun _ h => h.1) ((ae_weightLaw_mem_Icc γ).mono fun _ h => h.2)
    (i := Fin.last n) (by simpa using hnm)]
  exact congrArg _ (integral_log_embeddingSum_eq_of_card_eq (by simp) rfl)

/-- Adding one column: `G(n, m + 1, γ) - G(n, m, γ) = -E log u_{n, m+1}(last)`. -/
private lemma integral_log_embeddingSum_succ_col_sub {n m : ℕ} (hnm : n ≤ m) (γ : ℝ) :
    (∫ a : Fin n → Fin (m + 1) → ℝ, log (Z[a](Finset.univ, Finset.univ))
        ∂weightMatrixLaw[Fin n, Fin (m + 1), γ]) -
      (∫ a : Fin n → Fin m → ℝ, log (Z[a](Finset.univ, Finset.univ))
        ∂weightMatrixLaw[Fin n, Fin m, γ]) =
      -∫ a : Fin n → Fin (m + 1) → ℝ, log (colRatio[a](Finset.univ, Finset.univ, Fin.last m))
        ∂weightMatrixLaw[Fin n, Fin (m + 1), γ] := by
  rw [← integral_log_embeddingSum_sub_erase_col weightLaw[γ] (exp_pos _)
    ((ae_weightLaw_mem_Icc γ).mono fun _ h => h.1) ((ae_weightLaw_mem_Icc γ).mono fun _ h => h.2)
    (j := Fin.last m) (by simpa using hnm)]
  exact congrArg _ (integral_log_embeddingSum_eq_of_card_eq rfl (by simp))

/-- **Exact telescoping step for the assignment free energy** (notes Section 1.4, (1.1)):
For any `n, m, m' : ℕ` with `n ≤ m ≤ m'` and any `γ, γ' ≥ 0`, writing
For any `n, m, m' : ℕ` with `n ≤ m ≤ m'` and any `γ, γ'`, writing
the increment `G(n + 1, m', γ') - G(n, m, γ)` decomposes into:
1. the row-removal term `-∫ log w_{n + 1, m'}(last) ∂weightMatrixLaw[Fin (n + 1), Fin m', γ']`;
2. the column-removal telescoping sum
   `∑_{j < m' - m} (-∫ log u_{n, m + j + 1}(last) ∂weightMatrixLaw[Fin n, Fin (m + j + 1), γ'])`;
3. the weight-scale-shift term `G(n, m, γ') - G(n, m, γ)`. -/
theorem assignment_freeEnergy_telescoping_step {n m m' : ℕ} (hnm : n ≤ m) (hmm' : m ≤ m')
    (hnm' : n + 1 ≤ m') (γ γ' : ℝ) :
    (∫ a : Fin (n + 1) → Fin m' → ℝ, log (Z[a](Finset.univ, Finset.univ))
        ∂weightMatrixLaw[Fin (n + 1), Fin m', γ']) -
      (∫ a : Fin n → Fin m → ℝ, log (Z[a](Finset.univ, Finset.univ))
        ∂weightMatrixLaw[Fin n, Fin m, γ]) =
      (-∫ a : Fin (n + 1) → Fin m' → ℝ,
          log (rowRatio[a](Finset.univ, Finset.univ, Fin.last n))
          ∂weightMatrixLaw[Fin (n + 1), Fin m', γ']) +
      (∑ j ∈ Finset.range (m' - m),
        -∫ a : Fin n → Fin (m + j + 1) → ℝ,
          log (colRatio[a](Finset.univ, Finset.univ, Fin.last (m + j)))
          ∂weightMatrixLaw[Fin n, Fin (m + j + 1), γ']) +
      ((∫ a : Fin n → Fin m → ℝ, log (Z[a](Finset.univ, Finset.univ))
          ∂weightMatrixLaw[Fin n, Fin m, γ']) -
        (∫ a : Fin n → Fin m → ℝ, log (Z[a](Finset.univ, Finset.univ))
          ∂weightMatrixLaw[Fin n, Fin m, γ])) := by
  let G (k : ℕ) : ℝ := ∫ a : Fin n → Fin k → ℝ, log (Z[a](Finset.univ, Finset.univ))
    ∂weightMatrixLaw[Fin n, Fin k, γ']
  have hcol : ∑ j ∈ Finset.range (m' - m), (G (m + j + 1) - G (m + j)) = G m' - G m := by
    simpa only [Nat.add_sub_of_le hmm', add_zero, ← add_assoc] using
      Finset.sum_range_sub (fun j => G (m + j)) (m' - m)
  rw [← Finset.sum_congr rfl fun j _ => integral_log_embeddingSum_succ_col_sub
    (hnm.trans (Nat.le_add_right m j)) γ', ← integral_log_embeddingSum_succ_row_sub hnm' γ']
  linear_combination -hcol

/-- **Corrected conditional free-energy formula for the assignment model** (notes Proposition 3,
gate G5): derives the exact telescoping decomposition from `assignment_freeEnergy_telescoping_step`
and assumes only (H1a), (H1b) and (H2). -/
theorem tendsto_assignment_freeEnergy_of_cavity_and_scale_limits
    {α β Iμ Iν e : ℝ} (hα : 0 ≤ α)
    (hH1a : Tendsto (fun n : ℕ =>
      -∫ a : Fin (n + 1) → Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ → ℝ,
        log (rowRatio[a](Finset.univ, Finset.univ, Fin.last n))
        ∂weightMatrixLaw[Fin (n + 1), Fin ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊,
          β * ((n + 1 : ℕ) : ℝ)]) atTop (𝓝 (-Iν)))
    (hH1b : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      ∀ j < ⌊((n + 1 : ℕ) : ℝ) * (1 + α)⌋₊ - ⌊(n : ℝ) * (1 + α)⌋₊,
        |(-∫ a : Fin n → Fin (⌊(n : ℝ) * (1 + α)⌋₊ + j + 1) → ℝ,
            log (colRatio[a](Finset.univ, Finset.univ,
              Fin.last (⌊(n : ℝ) * (1 + α)⌋₊ + j)))
            ∂weightMatrixLaw[Fin n,
              Fin (⌊(n : ℝ) * (1 + α)⌋₊ + j + 1), β * ((n + 1 : ℕ) : ℝ)]) - (-Iμ)| ≤ ε)
    (hH2 : Tendsto (fun n : ℕ =>
      (∫ a : Fin n → Fin ⌊(n : ℝ) * (1 + α)⌋₊ → ℝ,
        log (Z[a](Finset.univ, Finset.univ))
        ∂weightMatrixLaw[Fin n, Fin ⌊(n : ℝ) * (1 + α)⌋₊, β * ((n + 1 : ℕ) : ℝ)]) -
      (∫ a : Fin n → Fin ⌊(n : ℝ) * (1 + α)⌋₊ → ℝ,
        log (Z[a](Finset.univ, Finset.univ))
        ∂weightMatrixLaw[Fin n, Fin ⌊(n : ℝ) * (1 + α)⌋₊, β * (n : ℝ)])) atTop (𝓝 (-e))) :
    Tendsto (fun N : ℕ =>
      (N : ℝ)⁻¹ * ∫ a : Fin N → Fin ⌊(N : ℝ) * (1 + α)⌋₊ → ℝ,
        log (Z[a](Finset.univ, Finset.univ))
        ∂weightMatrixLaw[Fin N, Fin ⌊(N : ℝ) * (1 + α)⌋₊, β * N])
      atTop (𝓝 (-(1 + α) * Iμ - Iν - e)) := by
  let M (n : ℕ) : ℕ := ⌊(n : ℝ) * (1 + α)⌋₊
  let A (n : ℕ) : ℝ := ∫ a : Fin n → Fin (M n) → ℝ, log (Z[a](Finset.univ, Finset.univ))
    ∂weightMatrixLaw[Fin n, Fin (M n), β * n]
  have hM {n k : ℕ} (hnk : n ≤ k) : n ≤ M k := Nat.le_floor (((Nat.cast_le (α := ℝ)).2 hnk).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg k) (by linarith)))
  refine tendsto_freeEnergy_of_cavity_limits (A := A) (by linarith) (by simp [A, M])
    (fun R hR => ?_) (hH1a.comp (tendsto_sub_atTop_nat 1))
    (u_step := fun R j => -∫ a : Fin (R - 1) → Fin (M (R - 1) + j + 1) → ℝ,
      log (colRatio[a](Finset.univ, Finset.univ, Fin.last (M (R - 1) + j)))
      ∂weightMatrixLaw[Fin (R - 1), Fin (M (R - 1) + j + 1), β * ((R - 1 + 1 : ℕ) : ℝ)])
    (fun ε hε => ?_) (hH2.comp (tendsto_sub_atTop_nat 1))
  · obtain ⟨n, rfl⟩ : ∃ n, R = n + 1 := ⟨R - 1, by omega⟩
    exact assignment_freeEnergy_telescoping_step (hM le_rfl)
      (Nat.floor_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.2 n.le_succ) (by linarith)))
      (hM le_rfl) (β * (n : ℝ)) (β * ((n + 1 : ℕ) : ℝ))
  · filter_upwards [(tendsto_sub_atTop_nat 1).eventually (hH1b ε hε), eventually_ge_atTop 1]
      with R hR hR1 j hj
    exact hR j (by rwa [Nat.sub_add_cancel hR1])

/-! ### The change of the scale and the energy -/

/-! ### Section 4: Convexity in weight scale and the energy bound (1.1) -/

/-- The sum over the injections of the whole index types. -/
private lemma embeddingSum_univ {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [CommSemiring R] (a : ι → κ → R) :
    Z[a](Finset.univ, Finset.univ) = ∑ σ : ι ↪ κ, ∏ i, a i (σ i) :=
  Fintype.sum_equiv (Equiv.embeddingCongr (Equiv.subtypeUnivEquiv Finset.mem_univ)
    (Equiv.subtypeUnivEquiv Finset.mem_univ)) _ _ fun _ =>
      Fintype.prod_equiv (Equiv.subtypeUnivEquiv Finset.mem_univ) _ _ fun _ => rfl

/-- **Slope bounds for `γ ↦ log Z(exp (-γ c))`** (notes Section 1.4, (1.1)):
For any cost matrix `c` with at least as many columns as rows and any real `γ₀`, `γ₁`, the increment
`log Z(γ₁) - log Z(γ₀)` is between `-(γ₁ - γ₀) ⟨Σ c⟩_{γ₀}` and `-(γ₁ - γ₀) ⟨Σ c⟩_{γ₁}`, where
`⟨Σ c⟩_γ` is the Gibbs average of `σ ↦ ∑ i, c i (σ i)`. The numbers `γ₀` and `γ₁` can be in any
order. -/
theorem log_embeddingSum_exp_sub_bounds {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hικ : Fintype.card ι ≤ Fintype.card κ) (c : ι → κ → ℝ) (γ₀ γ₁ : ℝ) :
    -(γ₁ - γ₀) * ((∑ σ : ι ↪ κ, exp (-(γ₀ * ∑ i, c i (σ i))) * ∑ i, c i (σ i)) /
          ∑ σ : ι ↪ κ, exp (-(γ₀ * ∑ i, c i (σ i)))) ≤
        log (Z[fun i j => exp (-(γ₁ * c i j))](Finset.univ, Finset.univ)) -
          log (Z[fun i j => exp (-(γ₀ * c i j))](Finset.univ, Finset.univ)) ∧
      log (Z[fun i j => exp (-(γ₁ * c i j))](Finset.univ, Finset.univ)) -
          log (Z[fun i j => exp (-(γ₀ * c i j))](Finset.univ, Finset.univ)) ≤
        -(γ₁ - γ₀) * ((∑ σ : ι ↪ κ, exp (-(γ₁ * ∑ i, c i (σ i))) * ∑ i, c i (σ i)) /
          ∑ σ : ι ↪ κ, exp (-(γ₁ * ∑ i, c i (σ i)))) := by
  have : Nonempty (ι ↪ κ) := Function.Embedding.nonempty_of_card_le hικ
  have h := log_sum_exp_mul_sub_bounds (fun σ : ι ↪ κ => -∑ i, c i (σ i)) γ₀ γ₁
  have hZ (γ : ℝ) : Z[fun i j => exp (-(γ * c i j))](Finset.univ, Finset.univ) =
      ∑ σ : ι ↪ κ, exp (-(γ * ∑ i, c i (σ i))) := by
    refine (embeddingSum_univ fun i j => exp (-(γ * c i j))).trans
      (Finset.sum_congr rfl fun σ _ => ?_)
    rw [← exp_sum, Finset.sum_neg_distrib, Finset.mul_sum]
  simpa only [hZ, Finset.sum_neg_distrib, mul_neg, neg_div, neg_mul] using h

namespace Assignment

/-- The expected Gibbs average `E⟨∑ i, c i (σ i)⟩` of the total cost of an assignment, for `n`
rows, `m` columns, i.i.d. costs `c i j` uniform on `[0, 1]` and Gibbs weights
`exp (-γ ∑ i, c i (σ i))`. -/
scoped notation "meanCost[" n ", " m ", " γ "]" =>
  ∫ c : Fin n → Fin m → ℝ,
    ((∑ σ : Fin n ↪ Fin m, exp (-(γ * ∑ i : Fin n, c i (σ i))) * ∑ i : Fin n, c i (σ i)) /
      ∑ σ : Fin n ↪ Fin m, exp (-(γ * ∑ i : Fin n, c i (σ i))))
    ∂(Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin m => volume.restrict (Set.Icc (0 : ℝ) 1))

end Assignment

/-- The law of an i.i.d. weight matrix at scale `γ` is the image of the law of an i.i.d. cost
matrix, with costs uniform on `[0, 1]`, under `c ↦ exp (-γ c)`. -/
theorem weightMatrixLaw_eq_map_costs (ι κ : Type*) [Fintype ι] [Fintype κ] (γ : ℝ) :
    weightMatrixLaw[ι, κ, γ] =
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => volume.restrict (Set.Icc (0 : ℝ) 1)).map
        fun c i j => exp (-(γ * c i j)) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hrow : Measure.pi (fun _ : κ => weightLaw[γ]) =
      (Measure.pi fun _ : κ => volume.restrict (Set.Icc (0 : ℝ) 1)).map
        fun r j => exp (-(γ * r j)) :=
    (Measure.pi_map_pi fun _ =>
      (by fun_prop : Measurable fun x : ℝ => exp (-(γ * x))).aemeasurable).symm
  rw [hrow]
  exact (Measure.pi_map_pi fun _ => (by fun_prop : Measurable fun (r : κ → ℝ) (j : κ) =>
    exp (-(γ * r j))).aemeasurable).symm

/-- Expectations over the weight matrix are expectations over the cost matrix. -/
theorem integral_weightMatrixLaw_eq_integral_costs {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (γ : ℝ) {g : (ι → κ → ℝ) → E}
    (hg : StronglyMeasurable g) :
    ∫ a, g a ∂weightMatrixLaw[ι, κ, γ] = ∫ c : ι → κ → ℝ, g (fun i j => exp (-(γ * c i j)))
      ∂(Measure.pi fun _ => Measure.pi fun _ => volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  rw [weightMatrixLaw_eq_map_costs]
  exact integral_map
    (by fun_prop : Measurable fun (c : ι → κ → ℝ) i j => exp (-(γ * c i j))).aemeasurable
    hg.aestronglyMeasurable

/-- A weighted average of numbers in `[0, C]` is in `[0, C]`. -/
private lemma abs_sum_mul_div_sum_le {S : Type*} [Fintype S] [Nonempty S] {w E : S → ℝ} {C : ℝ}
    (hw : ∀ s, 0 < w s) (hE : ∀ s, E s ∈ Set.Icc 0 C) :
    |(∑ s, w s * E s) / ∑ s, w s| ≤ C := by
  have hpos : 0 < ∑ s, w s := Finset.sum_pos (fun s _ => hw s) Finset.univ_nonempty
  rw [abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun s _ =>
    mul_nonneg (hw s).le (hE s).1) hpos.le), div_le_iff₀ hpos, Finset.mul_sum]
  exact Finset.sum_le_sum fun s _ => (mul_le_mul_of_nonneg_left (hE s).2 (hw s).le).trans_eq
    (mul_comm _ _)

/-- The Gibbs average of the total cost is integrable for i.i.d. uniform costs, because it is at
most the number of rows. -/
private lemma integrable_gibbsAverage_cost {n m : ℕ} (hnm : n ≤ m) (γ : ℝ) :
    Integrable (fun c : Fin n → Fin m → ℝ =>
      (∑ σ : Fin n ↪ Fin m, exp (-(γ * ∑ i, c i (σ i))) * ∑ i, c i (σ i)) /
        ∑ σ : Fin n ↪ Fin m, exp (-(γ * ∑ i, c i (σ i))))
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin m =>
        volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have : Nonempty (Fin n ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hnm)
  have hE (σ : Fin n ↪ Fin m) : Measurable fun c : Fin n → Fin m → ℝ => ∑ i, c i (σ i) := by
    fun_prop
  refine Integrable.of_bound (Measurable.aestronglyMeasurable
    ((Finset.measurable_sum _ fun σ _ => ((hE σ).const_mul γ).neg.exp.mul (hE σ)).div
      (Finset.measurable_sum _ fun σ _ => ((hE σ).const_mul γ).neg.exp))) (n : ℝ)
    ((ae_forall_forall_pi_pi (ae_restrict_mem measurableSet_Icc)).mono fun c hc =>
      abs_sum_mul_div_sum_le (fun _ => exp_pos _) fun σ =>
        ⟨Finset.sum_nonneg fun i _ => (hc i (σ i)).1, ?_⟩)
  simpa using Finset.sum_le_card_nsmul Finset.univ _ (1 : ℝ) fun i _ => (hc i (σ i)).2

/-- `log Z` is integrable for the weights `exp (-γ c i j)` as a function of the costs. -/
private lemma integrable_log_embeddingSum_costs {n m : ℕ} (hnm : n ≤ m) (γ : ℝ) :
    Integrable (fun c : Fin n → Fin m → ℝ =>
      log (Z[fun i j => exp (-(γ * c i j))](Finset.univ, Finset.univ)))
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin m =>
        volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have h := integrable_log_embeddingSum_pi (S := (Finset.univ : Finset (Fin n)))
    (T := (Finset.univ : Finset (Fin m))) weightLaw[γ] (exp_pos _)
    ((ae_weightLaw_mem_Icc γ).mono fun _ h => h.1) ((ae_weightLaw_mem_Icc γ).mono fun _ h => h.2)
    (by simpa using hnm)
  rw [weightMatrixLaw_eq_map_costs] at h
  exact h.comp_measurable (by fun_prop)

/-- **Expected scale-shift energy bound (notes (1.1)):**
For `n ≤ m` and real numbers `γ₀`, `γ₁` in any order, let
`G(γ) = ∫ log Z ∂weightMatrixLaw[Fin n, Fin m, γ]` and let
`meanCost[n, m, γ] = E⟨∑ i, c i (σ i)⟩_γ` be the expected Gibbs average of the total cost. Then
`-(γ₁ - γ₀) * meanCost[n, m, γ₀] ≤ G(γ₁) - G(γ₀) ≤ -(γ₁ - γ₀) * meanCost[n, m, γ₁]`. -/
theorem assignment_scale_shift_bounds {n m : ℕ} (hnm : n ≤ m) (γ₀ γ₁ : ℝ) :
    -(γ₁ - γ₀) * meanCost[n, m, γ₀] ≤
        (∫ a : Fin n → Fin m → ℝ, log (Z[a](Finset.univ, Finset.univ))
            ∂weightMatrixLaw[Fin n, Fin m, γ₁]) -
          (∫ a : Fin n → Fin m → ℝ, log (Z[a](Finset.univ, Finset.univ))
            ∂weightMatrixLaw[Fin n, Fin m, γ₀]) ∧
      (∫ a : Fin n → Fin m → ℝ, log (Z[a](Finset.univ, Finset.univ))
          ∂weightMatrixLaw[Fin n, Fin m, γ₁]) -
        (∫ a : Fin n → Fin m → ℝ, log (Z[a](Finset.univ, Finset.univ))
          ∂weightMatrixLaw[Fin n, Fin m, γ₀]) ≤
        -(γ₁ - γ₀) * meanCost[n, m, γ₁] := by
  have hlog (γ : ℝ) := integral_weightMatrixLaw_eq_integral_costs (ι := Fin n) (κ := Fin m) γ
    (measurable_embeddingSum Finset.univ Finset.univ).log.stronglyMeasurable
  have hZ := integrable_log_embeddingSum_costs hnm
  have hE := integrable_gibbsAverage_cost hnm
  rw [hlog, hlog, ← integral_sub (hZ γ₁) (hZ γ₀), ← integral_const_mul, ← integral_const_mul]
  have key (c : Fin n → Fin m → ℝ) := log_embeddingSum_exp_sub_bounds (by simpa using hnm) c γ₀ γ₁
  exact ⟨integral_mono ((hE γ₀).const_mul _) ((hZ γ₁).sub (hZ γ₀)) fun c => (key c).1,
    integral_mono ((hZ γ₁).sub (hZ γ₀)) ((hE γ₁).const_mul _) fun c => (key c).2⟩

/-- **The scale-shift term and the energy.** The book's telescoping drops the term
`D_{n+1} = G(n, M(n), β(n+1)) - G(n, M(n), βn)`. It tends to `-e` as soon as `β` times the mean
total cost tends to `e` at the two weight scales `βn` and `β(n+1)`: by the energy bound (1.1),
`assignment_scale_shift_bounds`, it lies between two sequences with the limit `-e`. -/
theorem tendsto_scaleShift_of_tendsto_meanCost {α β e : ℝ} (hα : 0 ≤ α)
    (h₀ : Tendsto (fun n : ℕ => β * meanCost[n, ⌊(n : ℝ) * (1 + α)⌋₊, β * n]) atTop (𝓝 e))
    (h₁ : Tendsto (fun n : ℕ =>
      β * meanCost[n, ⌊(n : ℝ) * (1 + α)⌋₊, β * ((n + 1 : ℕ) : ℝ)]) atTop (𝓝 e)) :
    Tendsto (fun n : ℕ =>
      (∫ a : Fin n → Fin ⌊(n : ℝ) * (1 + α)⌋₊ → ℝ, log (Z[a](Finset.univ, Finset.univ))
        ∂weightMatrixLaw[Fin n, Fin ⌊(n : ℝ) * (1 + α)⌋₊, β * ((n + 1 : ℕ) : ℝ)]) -
      (∫ a : Fin n → Fin ⌊(n : ℝ) * (1 + α)⌋₊ → ℝ, log (Z[a](Finset.univ, Finset.univ))
        ∂weightMatrixLaw[Fin n, Fin ⌊(n : ℝ) * (1 + α)⌋₊, β * (n : ℝ)])) atTop (𝓝 (-e)) := by
  have key (n : ℕ) := assignment_scale_shift_bounds (n := n) (m := ⌊(n : ℝ) * (1 + α)⌋₊)
    (Nat.le_floor (le_mul_of_one_le_right (Nat.cast_nonneg n) (by linarith)))
    (β * n) (β * ((n + 1 : ℕ) : ℝ))
  have hd (n : ℕ) : β * ((n + 1 : ℕ) : ℝ) - β * n = β := by push_cast; ring
  simp only [hd, neg_mul] at key
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h₀.neg h₁.neg (fun n => (key n).1)
    fun n => (key n).2


end SpinGlasses

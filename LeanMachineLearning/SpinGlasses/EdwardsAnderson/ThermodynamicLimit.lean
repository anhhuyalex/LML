/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.NearlyAdditive
import LeanMachineLearning.SpinGlasses.EdwardsAnderson.Superadditivity
import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.DegreeBound
import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import LeanMachineLearning.SpinGlasses.EdwardsAnderson.FreeEnergy
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi
public import TauCeti.Combinatorics.SimpleGraph.LatticeGraph

/-!
# The thermodynamic limit of the Edwards–Anderson model on a lattice

Let `L` be a graph on `ℤ^ι` that is invariant under translations and has bounded degrees, for
example the graph of the nearest neighbours. Let the couplings be independent with a common
integrable law of mean zero. Then the free energy of the model on the cube of side `n` converges as
`n → ∞`, and the limit is a lower bound for the free energy of every cube.

The cube of side `N ≥ k n` contains `k ^ |ι|` disjoint copies of the cube of side `n`, so the total
free energy is subadditive. This is the inequality of `Superadditivity.lean`.

## Main results

* `SpinGlasses.exists_tendsto_edwardsAndersonFreeEnergy_cube`: the limit exists, and it is at most
  the free energy of each cube.
* `SpinGlasses.exists_tendsto_edwardsAndersonFreeEnergy_latticeGraph`: the nearest neighbours in
  `ℤ^d` with Gaussian couplings, with an explicit lower bound for the limit.

## References

* [P. Contucci, S. Graffi, *Monotonicity and thermodynamic limit for short range disordered models*,
  J. Stat. Phys. 115, 2004], for Gaussian couplings.
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Topology

namespace SpinGlasses

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : SimpleGraph (ι → ℤ)} [DecidableRel L.Adj]
  {μ : Measure ℝ}

/-- The sites of the cube of side `n`. -/
local notation "Λ " n:max => (Fintype.piFinset fun _ : ι => Finset.Ico (0 : ℤ) ((n : ℕ) : ℤ))

/-- The graph on the cube of side `n`. -/
local notation "𝔾 " n:max => (SimpleGraph.comap (Subtype.val : (Λ n) → ι → ℤ) L)

omit [DecidableRel L.Adj] in
private theorem card_cube (n : ℕ) : Fintype.card (Λ n) = n ^ Fintype.card ι := by
  simp [Fintype.card_coe]

omit [DecidableRel L.Adj] in
/-- The translates of the cube of side `n` by the vectors `n j`, for `j ∈ {0, …, k - 1}^ι`, are
disjoint subsets of the cube of side `N` if `k n ≤ N`. -/
private theorem exists_injective_translate {n k N : ℕ} (hn : 0 < n) (hkN : k * n ≤ N)
    (hL : ∀ v x y, L.Adj x y → L.Adj (x + v) (y + v)) :
    ∃ φ : (ι → Fin k) → (𝔾 n →g 𝔾 N),
      Function.Injective fun p : Σ _ : ι → Fin k, (Λ n) => φ p.1 p.2 := by
  let s (j : ι → Fin k) (i : ι) : ℤ := n * (j i : ℕ)
  have hmem (j : ι → Fin k) (a : Λ n) : a.val + s j ∈ Λ N := by
    refine Fintype.mem_piFinset.2 fun i => ?_
    have ha := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 a.property i)
    have h : n * ((j i : ℕ) + 1) ≤ N :=
      (Nat.mul_le_mul_left n (j i).isLt).trans ((mul_comm _ _).trans_le hkN)
    have h' : (n : ℤ) * (j i : ℕ) + n ≤ N := by exact_mod_cast h
    have h0 : (0 : ℤ) ≤ n * (j i : ℕ) := by positivity
    simp only [Pi.add_apply, Finset.mem_Ico, s]
    omega
  refine ⟨fun j => ⟨fun a => ⟨a.val + s j, hmem j a⟩, fun h => hL _ _ _ h⟩, ?_⟩
  rintro ⟨j, a⟩ ⟨j', a'⟩ h
  have hi (i : ι) : a.val i + n * ((j i : ℕ) : ℤ) = a'.val i + n * ((j' i : ℕ) : ℤ) :=
    congrFun (congrArg Subtype.val h) i
  have hq (j : ι → Fin k) (a : Λ n) (i : ι) : (a.val i + n * ((j i : ℕ) : ℤ)) / n = (j i : ℕ) := by
    have ha := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 a.property i)
    rw [Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt ha.1 ha.2, zero_add]
  obtain rfl : j = j' := funext fun i => Fin.ext (by
    exact_mod_cast (hq j a i).symm.trans ((congrArg (· / (n : ℤ)) (hi i)).trans (hq j' a' i)))
  obtain rfl : a = a' := Subtype.ext (funext fun i => add_right_cancel (hi i))
  rfl

/-- **The thermodynamic limit of the Edwards–Anderson model.** Let `L` be a graph on `ℤ^ι` that is
invariant under translations and has degrees at most `Δ`. Let the couplings be independent with a
common integrable law of mean zero. Then the free energy of the cube of side `n` converges as
`n → ∞`, and the limit is at most the free energy of every nonempty cube. -/
theorem exists_tendsto_edwardsAndersonFreeEnergy_cube [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x => x) μ) (h0 : ∫ x, x ∂μ = 0)
    (hL : ∀ v x y, L.Adj x y → L.Adj (x + v) (y + v)) [L.LocallyFinite] {Δ : ℕ}
    (hΔ : ∀ x, L.degree x ≤ Δ) (t : ℝ) :
    ∃ F, Tendsto (fun n : ℕ => edwardsAndersonFreeEnergy (𝔾 n) μ t) atTop (𝓝 F) ∧
      ∀ n : ℕ, 0 < n → F ≤ edwardsAndersonFreeEnergy (𝔾 n) μ t := by
  let f (n : ℕ) : ℝ := edwardsAndersonFreeEnergy (𝔾 n) μ t
  have hcard (n : ℕ) : (Fintype.card (Λ n) : ℝ) = (n : ℝ) ^ Fintype.card ι := by
    rw [card_cube, Nat.cast_pow]
  have hpos {n : ℕ} (hn : 0 < n) : 0 < (n : ℝ) ^ Fintype.card ι := by positivity
  have hsub {n k N : ℕ} (hn : 0 < n) (hkN : k * n ≤ N) : (N : ℝ) ^ Fintype.card ι * f N ≤
      (k : ℝ) ^ Fintype.card ι * ((n : ℝ) ^ Fintype.card ι * f n) -
        ((N : ℝ) ^ Fintype.card ι - (k : ℝ) ^ Fintype.card ι * (n : ℝ) ^ Fintype.card ι) *
          log 2 := by
    obtain ⟨φ, hφ⟩ := exists_injective_translate (L := L) hn hkN hL
    have h := card_mul_edwardsAndersonFreeEnergy_le_sum hμ h0 φ hφ t
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Fintype.card_fun,
      Fintype.card_fin, Nat.cast_pow] using h
  have hle (n : ℕ) : 0 ≤ -((n : ℝ) ^ Fintype.card ι * f n) := by
    rcases isEmpty_or_nonempty (Λ n) with h | h
    · simp [← hcard n]
    · exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        ((edwardsAndersonFreeEnergy_le_neg_log_two hμ h0 t).trans
          (neg_nonpos.2 (log_nonneg one_le_two))))
  have hC (n : ℕ) (hn : 0 < n) : -((n : ℝ) ^ Fintype.card ι * f n) / n ^ Fintype.card ι ≤
      log 2 + Δ / 2 * (|t| * ∫ x, |x| ∂μ) := by
    rw [neg_div, mul_div_cancel_left₀ _ (hpos hn).ne']
    have h := neg_log_two_sub_abs_le_edwardsAndersonFreeEnergy_of_degree_le (G := 𝔾 n) hμ
      (fun v => (L.degree_comap_le Subtype.val_injective v).trans (hΔ v.val)) t
    linarith
  have hsup (n k N : ℕ) (hn : 0 < n) (hkN : k * n ≤ N) : (k : ℝ) ^ Fintype.card ι *
      -((n : ℝ) ^ Fintype.card ι * f n) ≤ -((N : ℝ) ^ Fintype.card ι * f N) := by
    have h1 : (k : ℝ) ^ Fintype.card ι * (n : ℝ) ^ Fintype.card ι ≤ (N : ℝ) ^ Fintype.card ι := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hkN) _
    have h2 := mul_nonneg (sub_nonneg.2 h1) (log_nonneg one_le_two)
    linarith [hsub hn hkN]
  obtain ⟨p, hp⟩ := exists_tendsto_div_pow_of_pow_mul_le hle hC hsup
  have h1 (n : ℕ) (hn : 0 < n) : -((n : ℝ) ^ Fintype.card ι * f n) / n ^ Fintype.card ι = -f n := by
    rw [neg_div, mul_div_cancel_left₀ _ (hpos hn).ne']
  have hlim : Tendsto f atTop (𝓝 (-p)) := hp.neg.congr' (by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [h1 n hn, neg_neg])
  refine ⟨-p, hlim, fun n hn => ?_⟩
  have hmul : Tendsto (fun k : ℕ => f (k * n)) atTop (𝓝 (-p)) :=
    hlim.comp (tendsto_id.atTop_mul_const' hn)
  refine le_of_tendsto hmul ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have h := hsub (k := k) hn le_rfl
  simp only [Nat.cast_mul, mul_pow, sub_self, zero_mul, sub_zero, ← mul_assoc] at h
  exact le_of_mul_le_mul_left h (mul_pos (hpos hk) (hpos hn))

/-- **The thermodynamic limit for the nearest neighbours in `ℤ^d`** with Gaussian couplings of the
variance `1 / (2 d)`. The limit `F` is at most the free energy of every nonempty cube, and
`-log 2 - β² / 4 + β⁴ / (16 d) - β⁶ / (24 d²) ≤ F`. So for small `β ≠ 0` it differs from the limit
`-log 2 - β² / 4` of the Sherrington–Kirkpatrick model. -/
theorem exists_tendsto_edwardsAndersonFreeEnergy_latticeGraph (d : ℕ) (β : ℝ) :
    ∃ F, Tendsto (fun n : ℕ => edwardsAndersonFreeEnergy (SimpleGraph.comap
        (Subtype.val : (Fintype.piFinset fun _ : Fin d => Finset.Ico (0 : ℤ) n) → Fin d → ℤ)
        (TauCeti.latticeGraph d)) (gaussianReal 0 1) (β / √(2 * d))) atTop (𝓝 F) ∧
      (∀ n : ℕ, 0 < n → F ≤ edwardsAndersonFreeEnergy (SimpleGraph.comap
        (Subtype.val : (Fintype.piFinset fun _ : Fin d => Finset.Ico (0 : ℤ) n) → Fin d → ℤ)
        (TauCeti.latticeGraph d)) (gaussianReal 0 1) (β / √(2 * d))) ∧
      -log 2 - β ^ 2 / 4 + β ^ 4 / (16 * d) - β ^ 6 / (24 * d ^ 2) ≤ F := by
  have hdeg (x : Fin d → ℤ) : (TauCeti.latticeGraph d).degree x ≤ 2 * d :=
    (TauCeti.latticeGraph_degree x).le
  obtain ⟨F, hF, hle⟩ := exists_tendsto_edwardsAndersonFreeEnergy_cube (L := TauCeti.latticeGraph d)
    (μ := gaussianReal 0 1) ((memLp_id_gaussianReal 1).integrable le_rfl) integral_id_gaussianReal
    (fun v x y h => by simpa [TauCeti.latticeGraph_adj] using h) hdeg (β / √(2 * d))
  refine ⟨F, hF, hle, ge_of_tendsto hF (.of_forall fun n => ?_)⟩
  have h := neg_log_two_sub_sq_add_le_edwardsAndersonFreeEnergy (z := 2 * d)
    (fun v : (Fintype.piFinset fun _ : Fin d => Finset.Ico (0 : ℤ) n) =>
      ((TauCeti.latticeGraph d).degree_comap_le Subtype.val_injective v).trans (hdeg _)) β
  push_cast at h
  refine le_of_eq_of_le ?_ h
  ring

end SpinGlasses

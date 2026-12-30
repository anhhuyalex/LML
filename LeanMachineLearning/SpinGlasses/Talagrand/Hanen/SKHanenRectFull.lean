/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenPairingBasic
import LeanMachineLearning.Optimization.Renormalization.PairingRestrict
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenSpinContraction
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiDisjointSupports
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.BlockProducts
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.CoordinatePair
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Full rectangles: truncation plus spin correction (Talagrand, Eq. (1.347)-(1.348))

Spin-level ingredients for Proposition 1.11.11. The full rectangle of two difference labels
on `N + 1` sites is the truncated rectangle of the first `N` sites plus `(N+1)^{-1}` times the
product of the two last-site spin differences. The block expansion (1.347) and the block-product
bookkeeping are model-free and live in `ForMathlib/Algebra/BigOperators/BlockProducts.lean`
(`Finset.prod_mul_prod_add_mul_eq_sum_powerset` and its companions).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Matrix
namespace SpinGlasses

/-- **Eq. (1.348), one block.** The full rectangle on `N + 1` sites equals the truncated rectangle
plus `(N+1)^{-1}` times the product of the last-site spin differences of the two labels. -/
theorem full_rect_eq_skCavityRectTrunc_add_last_spin (N n m : ℕ) (q : ℝ)
    (pairMap : Fin (2 * m) → Fin n × Fin n) (σ : Fin n → Fin (N + 1) → ℤˣ)
    (a b : Fin (2 * m)) :
    (N + 1 : ℝ)⁻¹ * (∑ i : Fin (N + 1), (σ (pairMap a).1 i : ℝ) * (σ (pairMap b).1 i : ℝ)) -
      (N + 1 : ℝ)⁻¹ * (∑ i : Fin (N + 1), (σ (pairMap a).2 i : ℝ) * (σ (pairMap b).1 i : ℝ)) -
      (N + 1 : ℝ)⁻¹ * (∑ i : Fin (N + 1), (σ (pairMap a).1 i : ℝ) * (σ (pairMap b).2 i : ℝ)) +
      (N + 1 : ℝ)⁻¹ * (∑ i : Fin (N + 1), (σ (pairMap a).2 i : ℝ) * (σ (pairMap b).2 i : ℝ)) =
    skCavityRectTrunc N n m q pairMap a b (fun r i => σ r i.castSucc) +
      (N + 1 : ℝ)⁻¹ * (((σ (pairMap a).1 (Fin.last N) : ℝ) - (σ (pairMap a).2 (Fin.last N) : ℝ)) *
        ((σ (pairMap b).1 (Fin.last N) : ℝ) - (σ (pairMap b).2 (Fin.last N) : ℝ))) := by
  simp only [skCavityRectTrunc, Fin.sum_univ_castSucc, dotProduct]
  ring

/-- **One spin difference squared.** For two distinct replicas the mean of the squared spin
difference under independent tilted spins is `2 (cosh Y)^{-2} = 2 - 2 tanh² Y`. -/
theorem integral_spin_diff_sq {ι : Type*} [Fintype ι] (Y : ℝ) (x y : ι)
    (hxy : x ≠ y) :
    (∫ ε : ι → ℤˣ, ((ε x : ℝ) - (ε y : ℝ)) ^ 2
      ∂(Measure.pi fun _ : ι => Measure.count.tilted fun s : ℤˣ => (s : ℝ) * Y)) =
      2 * ((Real.cosh Y)⁻¹) ^ 2 := by
  classical
  have h := integral_pi_mul_pair_of_invariant
    (fun _ : ι => Measure.count.tilted fun s : ℤˣ => (s : ℝ) * Y) x y hxy
    (fun a b : ℤˣ => ((a : ℝ) - (b : ℝ)) ^ 2) (fun _ => 1) (fun _ _ => rfl) (fun _ _ => rfl)
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h
  rw [h]
  have hin (a : ℤˣ) :
      (∫ b : ℤˣ, ((a : ℝ) - (b : ℝ)) ^ 2
        ∂Measure.count.tilted (fun s : ℤˣ => (s : ℝ) * Y)) =
      2 - 2 * (a : ℝ) * Real.tanh Y := by
    have hsq (b : ℤˣ) : ((a : ℝ) - (b : ℝ)) ^ 2 = 2 - 2 * (a : ℝ) * (b : ℝ) := by
      have ha := Int.units_cast_sq (R := ℝ) a
      have hb := Int.units_cast_sq (R := ℝ) b
      nlinarith [ha, hb]
    simp_rw [hsq]
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
      integral_count_tilted_units_int_eq_tanh]
    simp only [integral_const, probReal_univ, one_smul]
  simp_rw [hin]
  rw [integral_sub Integrable.of_finite Integrable.of_finite]
  simp only [integral_const, probReal_univ, one_smul]
  have hm : (∫ a : ℤˣ, 2 * (a : ℝ) * Real.tanh Y
      ∂Measure.count.tilted (fun s : ℤˣ => (s : ℝ) * Y)) = 2 * Real.tanh Y ^ 2 := by
    simp_rw [mul_assoc]
    rw [integral_const_mul, integral_mul_const, integral_count_tilted_units_int_eq_tanh]
    ring
  rw [hm]
  have : 1 - Real.tanh Y ^ 2 = ((Real.cosh Y)⁻¹) ^ 2 := by
    rw [Real.one_sub_tanh_sq, one_div, ← inv_pow]
  nlinarith [this]

/-- **A product of squared spin differences of disjoint replica pairs.** The mean under
independent tilted spins of `∏_{v ∈ Λ} (ε_{x v} - ε_{y v})²` is `(2 (cosh Y)^{-2})^{|Λ|}`. -/
theorem integral_prod_spin_diff_sq {ι κ : Type*} [Fintype κ]
    (Y : ℝ) (x y : ι → κ) (hxy : ∀ v, x v ≠ y v)
    (hdisj : ∀ u v : ι, u ≠ v → x u ≠ x v ∧ x u ≠ y v ∧ y u ≠ x v ∧ y u ≠ y v)
    (Λ : Finset ι) :
    (∫ ε : κ → ℤˣ, ∏ v ∈ Λ, ((ε (x v) : ℝ) - (ε (y v) : ℝ)) ^ 2
      ∂(Measure.pi fun _ : κ => Measure.count.tilted fun s : ℤˣ => (s : ℝ) * Y)) =
      (2 * ((Real.cosh Y)⁻¹) ^ 2) ^ Λ.card := by
  classical
  have : Inhabited ℤˣ := ⟨1⟩
  have h := integral_pi_prod_of_disjoint_supports (D := κ) (V := ι)
    (fun _ => Measure.count.tilted fun s : ℤˣ => (s : ℝ) * Y)
    (fun v => ({x v, y v} : Finset κ))
    (fun v ε => ((ε (x v) : ℝ) - (ε (y v) : ℝ)) ^ 2) Λ
    (fun u _ v _ huv => by
      have := hdisj u v huv
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with h | h
      · exact this.1 h
      · exact this.2.1 h
      · exact this.2.2.1 h
      · exact this.2.2.2 h)
    (fun v _ => measurable_of_finite _)
    (fun v _ ε ε' h => by
      simp only [h (x v) (by simp), h (y v) (by simp)])
  rw [h]
  rw [Finset.prod_congr rfl (fun v _ => integral_spin_diff_sq Y (x v) (y v) (hxy v)),
    Finset.prod_const]

end SpinGlasses

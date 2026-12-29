/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MulAddBound
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FieldSiteSymmetry
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceBase
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityModel

/-!
# Section 5.5, second part: site symmetry and the bridge to the original model

Talagrand, *Spin Glasses* Vol. I, Section 5.5, proof of (5.83).

* `integral_overlap_sq_smartPath_eq_gibbs`: at `t = 1` the smart-path overlap variance
  `𝔼₂⟨(R₁₂ - q)²⟩` is `GibbsOverlapVar[N, M, u, q]`, the overlap variance of the original Gibbs
  measure (terminal identity of Section 5.4);
* `integral_integral_overlap_sq_le_two_div_add`: the combinatorial form of (5.84) for an abstract
  site-symmetric family of two-replica laws;
* `overlap_sq_le_two_div_add`: (5.84), `ν((R₁₂ - q)²) ≤ 2/(N+1) + ν((ε₁ε₂ - q)(R⁻₁₂ - q))`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal SpinGlasses.FieldEnergyNotation

namespace SpinGlasses

/-- **Bridge: smart path at `t = 1` is the original model.**  For symmetric `u`,
`𝔼₂⟨(R₁₂ - q)²⟩` at `t = 1` (any `v`) equals `GibbsOverlapVar`.
Proof: `integral_integral_pi_pairFieldEnergy_one_eq` with `F = (overlap - q)²`; the identity
`∑_{i : Fin (N+1)} (snoc s a) i * (snoc s' a') i = ∑_{i : Fin N} s i s' i + a a'` is
`Fin.sum_univ_castSucc` with `Fin.snoc_castSucc`, `Fin.snoc_last`. -/
theorem integral_overlap_sq_smartPath_eq_gibbs {u : ℝ → ℝ → ℝ} (hu : ∀ x y, u x y = u y x)
    (N M : ℕ) (v : ℝ≥0) (q : ℝ) :
    𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, 1,
        smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v] = GibbsOverlapVar[N, M, u, q] := by
  have h := integral_integral_pi_pairFieldEnergy_one_eq (N := N) (M := M) (R := Fin 2)
    (1 / ((N : ℝ) + 1)) hu v
    (fun σ => ((∑ i, (((σ 0 i : ℤˣ) : ℤ) : ℝ) * (((σ 1 i : ℤˣ) : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) ^ 2)
  refine Eq.trans ?_ (h.trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun ω => integral_congr_ae (ae_of_all _ fun x => ?_))
    simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  · rfl

/-- **(5.84), combinatorial form.**  Let `κ ω` be a family of probability laws of two replicas of
`N + 1` signs, whose disorder average is invariant under every common permutation of the sites and
whose replica averages are integrable in `ω`.  Then for `|q| ≤ 1`
`ν((R₁₂ - q)²) ≤ 2/(N+1) + ν((ε₁ε₂ - q)(R⁻₁₂ - q))`, `ε` the last spin and `R⁻₁₂` the overlap of
the first `N` spins divided by `N + 1`.  Proof: summing the site-swap invariance over the sites
gives `ν((R₁₂ - q)²) = ν((ε₁ε₂ - q)(R₁₂ - q))`; then `R₁₂ = R⁻₁₂ + ε₁ε₂/(N+1)` and
`(ε₁ε₂ - q) ε₁ε₂ = 1 - q ε₁ε₂ ≤ 2`. -/
theorem integral_integral_overlap_sq_le_two_div_add {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (κ : Ω → Measure (Fin 2 → Fin (N + 1) → ℤˣ))
    [∀ ω, IsProbabilityMeasure (κ ω)]
    (hsym : ∀ (pm : Equiv.Perm (Fin (N + 1))) (Θ : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ),
      ∫ ω, ∫ σ, Θ (fun r i => σ r (pm i)) ∂κ ω ∂P = ∫ ω, ∫ σ, Θ σ ∂κ ω ∂P)
    (hint : ∀ Θ : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ, Integrable (fun ω => ∫ σ, Θ σ ∂κ ω) P)
    {q : ℝ} (hq : |q| ≤ 1) :
    ∫ ω, ∫ σ, ((∑ i, (((σ 0 i : ℤˣ) : ℤ) : ℝ) * (((σ 1 i : ℤˣ) : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) ^ 2
        ∂κ ω ∂P ≤
      2 / ((N : ℝ) + 1) +
        ∫ ω, ∫ σ, ((((σ 0 (Fin.last N) : ℤˣ) : ℤ) : ℝ) * (((σ 1 (Fin.last N) : ℤˣ) : ℤ) : ℝ) - q) *
          ((∑ i : Fin N, (((σ 0 i.castSucc : ℤˣ) : ℤ) : ℝ) * (((σ 1 i.castSucc : ℤˣ) : ℤ) : ℝ)) /
            ((N : ℝ) + 1) - q) ∂κ ω ∂P := by
  have hm : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  obtain ⟨x, hx⟩ : ∃ x : Fin (N + 1) → (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ, ∀ i σ,
      x i σ = (((σ 0 i : ℤˣ) : ℤ) : ℝ) * (((σ 1 i : ℤˣ) : ℤ) : ℝ) := ⟨_, fun _ _ => rfl⟩
  have hsite (i : Fin (N + 1)) :
      ∫ ω, ∫ σ, (x i σ - q) * ((∑ j, x j σ) / ((N : ℝ) + 1) - q) ∂κ ω ∂P =
        ∫ ω, ∫ σ, (x (Fin.last N) σ - q) * ((∑ j, x j σ) / ((N : ℝ) + 1) - q) ∂κ ω ∂P := by
    rw [← hsym (Equiv.swap i (Fin.last N))
      fun σ => (x (Fin.last N) σ - q) * ((∑ j, x j σ) / ((N : ℝ) + 1) - q)]
    have hsum (σ : Fin 2 → Fin (N + 1) → ℤˣ) :
        ∑ j, x j (fun r j' => σ r (Equiv.swap i (Fin.last N) j')) = ∑ j, x j σ := by
      simp only [hx]
      exact Equiv.sum_comp (Equiv.swap i (Fin.last N)) fun j =>
        (((σ 0 j : ℤˣ) : ℤ) : ℝ) * (((σ 1 j : ℤˣ) : ℤ) : ℝ)
    simp only [hsum]
    simp only [hx, Equiv.swap_apply_right]
  have hmain : ∫ ω, ∫ σ, ((∑ i, x i σ) / ((N : ℝ) + 1) - q) ^ 2 ∂κ ω ∂P =
      ∫ ω, ∫ σ, (x (Fin.last N) σ - q) * ((∑ j, x j σ) / ((N : ℝ) + 1) - q) ∂κ ω ∂P := by
    have hpt (σ : Fin 2 → Fin (N + 1) → ℤˣ) : ((∑ i, x i σ) / ((N : ℝ) + 1) - q) ^ 2 =
        ((N : ℝ) + 1)⁻¹ * ∑ i, (x i σ - q) * ((∑ j, x j σ) / ((N : ℝ) + 1) - q) := by
      have hs : ∑ i, (x i σ - q) = ∑ i, x i σ - ((N : ℝ) + 1) * q := by
        simp [Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, hs]
      field_simp
    simp only [hpt, integral_const_mul]
    rw [integral_integral_finset_sum P κ Finset.univ _ (fun _ _ _ => Integrable.of_finite)
      (fun i _ => hint _), Finset.sum_congr rfl fun i _ => hsite i]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact inv_mul_cancel_left₀ hm.ne' _
  simp only [← hx]
  refine hmain.trans_le ((integral_integral_le_mul_integral_integral_add (a := 1)
    (c := 2 / ((N : ℝ) + 1)) (fun _ => Integrable.of_finite) (fun _ => Integrable.of_finite)
    (hint _) (hint _) fun _ σ => ?_).trans_eq (by rw [one_mul]; exact add_comm _ _))
  have hx1 : |x (Fin.last N) σ| ≤ 1 := by
    simp only [hx, abs_mul, abs_unit_intCast, one_mul, le_refl]
  have h2 : (x (Fin.last N) σ - q) * x (Fin.last N) σ ≤ 2 := by
    have h := abs_mul_le_mul_of_abs_le hq hx1
    nlinarith [neg_le_of_abs_le h, sq_le_one_iff_abs_le_one _ |>.2 hx1]
  have hlast : (∑ j, x j σ) / ((N : ℝ) + 1) - q =
      (∑ j : Fin N, x j.castSucc σ) / ((N : ℝ) + 1) - q + x (Fin.last N) σ / ((N : ℝ) + 1) := by
    rw [Fin.sum_univ_castSucc, add_div, add_sub_right_comm]
  rw [hlast, mul_add, one_mul]
  refine add_le_add le_rfl ?_
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right h2 hm.le

/-- **Site symmetry (5.84).**  For a symmetric measurable `u` and `|q| ≤ 1`, at the end `t = 1` of
the smart path
`ν((R₁₂ - q)²) ≤ 2/(N+1) + ν((ε₁ε₂ - q)(R⁻₁₂ - q))`.
Proof: by the terminal identity `integral_integral_pi_pairFieldEnergy_one_eq` pass to the Gibbs
law on `Fin (N+1) → ℤˣ`, which is invariant under permutations of the sites
(`integral_integral_pi_count_tilted_field_comp_perm`), so
`ν((R₁₂-q)²) = ν((ε₁ε₂-q)(R₁₂-q))` (`integral_integral_overlap_sq_le_two_div_add`); then
`R₁₂ - q = (R⁻₁₂ - q) + ε₁ε₂/(N+1)` and `|(ε₁ε₂ - q) ε₁ε₂| ≤ 2`. -/
theorem overlap_sq_le_two_div_add {u : ℝ → ℝ → ℝ} (hu : ∀ x y, u x y = u y x)
    (hum : Measurable (uncurry u)) (N M : ℕ) (v : ℝ≥0) (q : ℝ) (hq : |q| ≤ 1) :
    𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, 1,
        smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v] ≤
      2 / ((N : ℝ) + 1) +
        𝔼ᴿ⟨gObs[N, (fun r => (σ r).1), q]⟩[ω, σ; Fin 2,
          pairFieldEnergy (1 / ((N : ℝ) + 1)) u, 1,
          smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
            gaussianReal 0 1) v] := by
  rw [integral_overlap_sq_smartPath_eq_gibbs hu N M v q]
  have h := integral_integral_pi_pairFieldEnergy_one_eq (N := N) (M := M) (R := Fin 2)
    (1 / ((N : ℝ) + 1)) hu v
    (fun σ => (((((σ 0 (Fin.last N) : ℤˣ) : ℤ) : ℝ) * (((σ 1 (Fin.last N) : ℤˣ) : ℤ) : ℝ)) - q) *
      ((∑ i : Fin N, (((σ 0 i.castSucc : ℤˣ) : ℤ) : ℝ) * (((σ 1 i.castSucc : ℤˣ) : ℤ) : ℝ)) /
        ((N : ℝ) + 1) - q))
  obtain ⟨V, hV⟩ : ∃ V : (Fin M → ℝ) → ℝ, ∀ S, V S = 1 / ((N : ℝ) + 1) *
      ∑ p : Fin M × Fin M with Prod.fst p < Prod.snd p, u (S (Prod.fst p)) (S (Prod.snd p)) :=
    ⟨fun S => _, fun _ => rfl⟩
  have hVm : Measurable V := by
    have hp (p : Fin M × Fin M) : Measurable fun S : Fin M → ℝ => u (S p.1) (S p.2) :=
      (hum.comp ((measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2)) :
        Measurable fun S : Fin M → ℝ => uncurry u (S p.1, S p.2))
    rw [show V = _ from funext hV]
    exact (Finset.measurable_sum _ fun p _ => hp p).const_mul _
  have hsym := integral_integral_pi_count_tilted_field_comp_perm (κ := Fin M)
    (ι := Fin (N + 1)) (R := Fin 2) (F := ℝ) (ν := gaussianReal 0 1)
    (Real.sqrt (N + 1 : ℕ))⁻¹ V
  have hint := fun Θ : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ =>
    integrable_integral_pi_count_tilted_det (R := Fin 2) (P := Measure.pi fun _ : Fin M =>
      Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
      (g := fun (τ : Fin (N + 1) → ℤˣ) (g : Fin M → Fin (N + 1) → ℝ) =>
        V fun k => (Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g k i * ((τ i : ℤ) : ℝ))
      (fun τ => (hVm.comp (by fun_prop)).aemeasurable) Θ
  simp_rw [hV] at hsym hint
  refine (integral_integral_overlap_sq_le_two_div_add _ hsym hint hq).trans_eq
    (congrArg _ (h.symm.trans ?_))
  refine integral_congr_ae (ae_of_all _ fun ω => integral_congr_ae (ae_of_all _ fun x => ?_))
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

end SpinGlasses

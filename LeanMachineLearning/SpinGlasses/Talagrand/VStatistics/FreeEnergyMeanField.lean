/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyFieldMoment
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FreshFieldSecondOrder
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyBase
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.ExpectedTiltedProd
import LeanMachineLearning.ForMathlib.Probability.Gibbs.CenteredFieldSum
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityModel
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyDensity
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyIncrement
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# The exact mean field of the auxiliary V-statistics system (Exercise 5.5.9)

Talagrand, *Spin Glasses* Vol. I, Section 5.5. The repository's `N + 1` is the book's `N` and
`c = 1 / (N + 1)`; the statements below hold for any interaction scale `c ≥ 0`.

For `m` constraints, `θ_k = √q z_k + √(1-q) ξ_k` and the Gibbs average `⟨·⟩_m` of
`c ∑_{k<l} u(θ_k, θ_l)` over `ξ`, the **exact mean field** is
`meanField[c, u, q, m] y = E⟨c ∑_k u(θ_k, y)⟩_m`. It differs from the fixed point
`γ_{cm, q}` of Lemma 5.4.2 by `O(c)`, not only `O(√c)`:

* `SpinGlasses.integral_integral_sq_sub_meanField_le`: the empirical field fluctuates around the
  mean field with second moment at most `8 c D` (from (5.98): a variance is at most any second
  moment);
* `SpinGlasses.abs_meanField_succ_sub_tiltedFieldOperator_le`: one cavity step,
  `|g_{m+1} - U_{c(m+1)}(g_m)| ≤ 6 c D` (second-order cavity expansion,
  `abs_integral_integral_integral_tilted_prod_sub_le`);
* `SpinGlasses.abs_meanField_sub_fieldFixedPoint_le`: `|g_m - γ_{cm, q}| ≤ 14 c D` for every
  `m` with `4 e⁴ c m D ≤ 1` (contraction of `U` and Lipschitz dependence of its fixed point on
  the density).

These are the first-moment estimates behind the rate `K/N` in (5.100) and (5.91)
(Exercise 5.5.9).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped SpinGlasses.FreeEnergyNotation SpinGlasses.StdGaussianNotation

namespace SpinGlasses

namespace FreeEnergyNotation

/-- The exact mean field `g_m(y) = E⟨c ∑_k u(θ_k, y)⟩_m` of the auxiliary system with `m`
constraints, `θ_k = √q z_k + √(1-q) ξ_k`, as a function of `y`. -/
scoped macro "meanField[" c:term ", " u:term ", " q:term ", " m:term "]" : term =>
  `(fun y : ℝ => 𝔼ξ⟨$c * ∑ k, $u (√$q * z k + √(1 - $q) * ξ k) y⟩[z, ξ : Fin $m;
    pairFieldEnergy $c $u, $q])

end FreeEnergyNotation

variable {u : ℝ → ℝ → ℝ} {D c : ℝ}

/-- The Gibbs average of the empirical field `c ∑_k u(θ_k, y)` at a point `y` is jointly
measurable in the disorder and `y`. -/
theorem measurable_integral_pi_tilted_empiricalField {m : ℕ}
    (hum : Measurable (Function.uncurry u)) (c q : ℝ) :
    Measurable fun p : (Fin m → ℝ) × ℝ => ∫ ξ, c * ∑ k, u (√q * p.1 k + √(1 - q) * ξ k) p.2
      ∂((Measure.pi fun _ : Fin m => γ).tilted
        fun ξ => pairFieldEnergy c u fun k => √q * p.1 k + √(1 - q) * ξ k) := by
  have he : Measurable fun p : ((Fin m → ℝ) × ℝ) × (Fin m → ℝ) =>
      pairFieldEnergy c u fun k => √q * p.1.1 k + √(1 - q) * p.2 k :=
    (measurable_pairFieldSum hum c univ measurable_pi_apply).comp
      (measurable_pi_iff.mpr fun k => by fun_prop)
  have hY : Measurable fun p : ((Fin m → ℝ) × ℝ) × (Fin m → ℝ) =>
      c * ∑ k, u (√q * p.1.1 k + √(1 - q) * p.2 k) p.1.2 :=
    (Finset.measurable_sum univ fun k _ => hum.comp
      (Measurable.prodMk (by fun_prop) (by fun_prop))).const_mul c
  exact measurable_integral_tilted_dep (μ := Measure.pi fun _ : Fin m => γ)
    (e := fun (p : (Fin m → ℝ) × ℝ) (ξ : Fin m → ℝ) =>
      pairFieldEnergy c u fun k => √q * p.1 k + √(1 - q) * ξ k)
    (Y := fun (p : (Fin m → ℝ) × ℝ) (ξ : Fin m → ℝ) =>
      c * ∑ k, u (√q * p.1 k + √(1 - q) * ξ k) p.2) he hY

/-- The mean field is measurable and bounded by `c m D`. -/
theorem measurable_meanField_and_abs_le {m : ℕ} (hum : Measurable (Function.uncurry u))
    (hu : ∀ x y, |u x y| ≤ D) (hc : 0 ≤ c) (q : ℝ) :
    Measurable meanField[c, u, q, m] ∧ ∀ y, |meanField[c, u, q, m] y| ≤ c * m * D := by
  refine ⟨(measurable_integral_pi_tilted_empiricalField hum c q).stronglyMeasurable
    |>.integral_prod_left'.measurable, fun y => ?_⟩
  refine abs_integral_le_of_forall_abs_le _ fun z => ?_
  have := isProbabilityMeasure_pi_tilted_pairFieldEnergy (m := m) hum hu c q z
  refine abs_integral_le_of_forall_abs_le _ fun ξ => ?_
  simpa using Finset.abs_mul_sum_le_mul_card_mul_of_abs_le hc (univ : Finset (Fin m)) _
      fun k _ => hu _ y

/-- **Fluctuation of the empirical field around the mean field.** Under `4 e⁴ c m D ≤ 1`, the
empirical field `c ∑_k u(θ_k, x)` has Gibbs second moment at most `8 c D` around the exact mean
field `g_m(x)`, at every point `x`. Proof: a variance is at most the second moment around the
fixed point `γ_{cm, q}`, which is (5.98). -/
theorem integral_integral_sq_sub_meanField_le {m : ℕ} (hum : Measurable (Function.uncurry u))
    (hu : ∀ x y, |u x y| ≤ D) (huc : ∀ x, Continuous (u x)) (hsymm : ∀ x y, u x y = u y x)
    (hc : 0 ≤ c) (q : ℝ) (hsmall : 4 * Real.exp 4 * (c * m * D) ≤ 1) (x : ℝ) :
    𝔼ξ⟨(c * ∑ k, u (√q * z k + √(1 - q) * ξ k) x - meanField[c, u, q, m] x) ^ 2⟩[z, ξ : Fin m;
      pairFieldEnergy c u, q] ≤ 8 * (c * D) := by
  have hum' : ∀ x, Measurable (u · x) := fun x => hum.comp (measurable_id.prodMk measurable_const)
  obtain ⟨hψ, -, hfix⟩ := fieldFixedPoint_spec hu hum' huc (by positivity)
    (by rwa [← mul_assoc] at hsmall) q (α := c * m)
  have h98 := integral_integral_sq_empiricalField_le hum hu hsymm hc q hsmall hψ hfix x
  have hG (z) := isProbabilityMeasure_pi_tilted_pairFieldEnergy (m := m) hum hu c q z
  have hE : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) =>
      pairFieldEnergy c u fun k => √q * p.1 k + √(1 - q) * p.2 k :=
    measurable_pairFieldEnergy_mul_add_mul hum c _ _
  have hX : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) =>
      c * ∑ k, u (√q * p.1 k + √(1 - q) * p.2 k) x :=
    (Finset.measurable_sum univ fun k _ => hum.comp
      (Measurable.prodMk (by fun_prop) measurable_const)).const_mul c
  have hXb (z ξ : Fin m → ℝ) : ‖c * ∑ k, u (√q * z k + √(1 - q) * ξ k) x‖ ≤ c * m * D := by
    simpa using Finset.abs_mul_sum_le_mul_card_mul_of_abs_le hc (univ : Finset (Fin m)) _
      fun k _ => hu _ x
  have hint {Y : (Fin m → ℝ) → (Fin m → ℝ) → ℝ} {C : ℝ} (hY : Measurable (Function.uncurry Y))
      (hYb : ∀ z ξ, ‖Y z ξ‖ ≤ C) :=
    integrable_integral_of_bound_of_measure_univ_le_one
      (P := Measure.pi fun _ : Fin m => γ) (ae_of_all _ fun z => (hG z).measure_univ.le)
      (measurable_integral_tilted_dep (μ := Measure.pi fun _ : Fin m => γ) hE
        hY).aestronglyMeasurable C (ae_of_all _ fun z => ae_of_all _ (hYb z))
  refine (integral_integral_sub_mean_sq_le_sub_const_sq (ae_of_all _ fun z =>
    .of_bound (hX.comp measurable_prodMk_left).aestronglyMeasurable _ (ae_of_all _ (hXb z)))
    (hint hX hXb) (fieldFixedPoint u (c * m) q x) (hint (C := (c * m * D + ‖fieldFixedPoint u
      (c * m) q x‖) ^ 2) ((hX.sub_const _).pow_const 2) fun z ξ => ?_)).trans h98
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_of_le (hXb z ξ) le_rfl) 2

/-- **Exchangeability.** The mean field is `c (m + 1)` times the average of the last constraint. -/
theorem meanField_succ_eq_mul_integral_last {m : ℕ} (hum : Measurable (Function.uncurry u))
    (hu : ∀ x y, |u x y| ≤ D) (c q y : ℝ) :
    meanField[c, u, q, m + 1] y = c * (m + 1 : ℕ) *
      𝔼ξ⟨u (√q * z (Fin.last m) + √(1 - q) * ξ (Fin.last m)) y⟩[z, ξ : Fin (m + 1);
        pairFieldEnergy c u, q] := by
  have h := integral_integral_pi_tilted_sum_eq_card_mul γ γ
    (θ := fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) (by fun_prop)
    (V := pairFieldEnergy c u) (measurable_pairFieldEnergy hum c)
    (K := univ) (mem_univ (Fin.last m)) (fun π _ s => pairFieldEnergy_comp_perm c u π s)
    (f := (u · y)) (hum.comp (measurable_id.prodMk measurable_const)) (fun t => hu t y)
  simp only [card_univ, Fintype.card_fin] at h
  simp only [integral_const_mul]
  rw [h, mul_assoc]

/-- **Splitting off the last constraint.** The quenched average of a function of the last field
`θ_{m+1}` is an average for the old Gibbs law times the fresh coordinate, tilted by the fresh field
`c ∑_{k ≤ m} u(θ_k, θ_{m+1})`. -/
theorem integral_integral_last_eq_integral_tilted_prod {m : ℕ}
    (hum : Measurable (Function.uncurry u)) (hu : ∀ x y, |u x y| ≤ D)
    (hsymm : ∀ x y, u x y = u y x) (hc : 0 ≤ c) (q : ℝ) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hfC : ∀ x, |f x| ≤ C) :
    𝔼ξ⟨f (√q * z (Fin.last m) + √(1 - q) * ξ (Fin.last m))⟩[z, ξ : Fin (m + 1);
        pairFieldEnergy c u, q] =
      ∫ ω, ∫ z, ∫ x, f (√q * z + √(1 - q) * x.2)
        ∂((((Measure.pi fun _ : Fin m => γ).tilted fun ξ =>
          pairFieldEnergy c u fun k => √q * ω k + √(1 - q) * ξ k).prod γ).tilted fun x =>
            c * ∑ k, u (√q * ω k + √(1 - q) * x.1 k) (√q * z + √(1 - q) * x.2))
        ∂γ ∂(Measure.pi fun _ : Fin m => γ) := by
  have hg : Measurable fun p : ((Fin m → ℝ) × ℝ) × ((Fin m → ℝ) × ℝ) =>
      f (√q * p.1.2 + √(1 - q) * p.2.2) := hf.comp (by fun_prop)
  have h := integral_integral_tilted_pairFieldEnergy_succ_eq c √q √(1 - q) hum hsymm
    (μ := γ) (ν := γ) (h := fun p t => f (√q * p.2 + √(1 - q) * t.2)) hg
  simp only [MeasurableEquiv.finSuccProd_apply] at h
  refine h.trans (integral_integral_tilted_prod_eq_integral_tilted_prod_tilted
    (E := fun z ξ => pairFieldEnergy c u fun k => √q * z k + √(1 - q) * ξ k)
    (W := fun (p t : (Fin m → ℝ) × ℝ) =>
      c * ∑ k, u (√q * p.1 k + √(1 - q) * t.1 k) (√q * p.2 + √(1 - q) * t.2))
    (g := fun p t => f (√q * p.2 + √(1 - q) * t.2))
    (measurable_pairFieldEnergy_mul_add_mul hum c √q √(1 - q))
    (measurable_freshPairField hum c √q √(1 - q)) hg
    (fun z ξ => (le_abs_self _).trans (abs_pairFieldEnergy_le hu _))
    (fun p t => (le_abs_self _).trans
      (Finset.abs_mul_sum_le_mul_card_mul_of_abs_le hc univ _ fun k _ => hu _ _))
    fun p t => hfC _)

/-- **One cavity step for the mean field.** Under `4 e⁴ c (m+1) D ≤ 1`, the mean field with
`m + 1` constraints is the field operator `U_{c(m+1)}` of (5.46) applied to the mean field with
`m` constraints, up to `6 c D`. Proof: by exchangeability `g_{m+1}(y) = c(m+1) E⟨u(θ_{m+1}, y)⟩`;
splitting off the last constraint, its Gibbs law is the old Gibbs law times the fresh coordinate,
tilted by the fresh field `c ∑_{k ≤ m} u(θ_k, θ_{m+1})`, whose mean is `g_m(θ_{m+1})`; the
second-order cavity estimate `abs_integral_integral_integral_tilted_prod_sub_le` with the
fluctuation bound `integral_integral_sq_sub_meanField_le` gives the error. -/
theorem abs_meanField_succ_sub_tiltedFieldOperator_le {m : ℕ}
    (hum : Measurable (Function.uncurry u)) (hu : ∀ x y, |u x y| ≤ D)
    (huc : ∀ x, Continuous (u x)) (hsymm : ∀ x y, u x y = u y x) (hc : 0 ≤ c) (q : ℝ)
    (hsmall : 4 * Real.exp 4 * (c * (m + 1 : ℕ) * D) ≤ 1) (y : ℝ) :
    |meanField[c, u, q, m + 1] y - tiltedFieldOperator γ γ
      (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) (c * (m + 1 : ℕ)) u
      meanField[c, u, q, m] y| ≤ 6 * (c * D) := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu 0 0)
  have hT : Measurable fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2 := by fun_prop
  have hm1 : c * m * D ≤ c * (m + 1 : ℕ) * D := by gcongr; exact m.le_succ
  have hmD : c * (m + 1 : ℕ) * D ≤ 1 :=
    le_one_of_four_mul_exp_four_mul_le_one (by positivity) hsmall
  have hFb (s : Fin m → ℝ) (x : ℝ) : |c * ∑ k, u (s k) x| ≤ 1 := by
    have := Finset.abs_mul_sum_le_mul_card_mul_of_abs_le hc univ _ fun k _ => hu (s k) x
    rw [card_univ, Fintype.card_fin] at this
    exact this.trans (hm1.trans hmD)
  have huy : Measurable (u · y) := hum.comp (measurable_id.prodMk measurable_const)
  -- the second-order cavity estimate for the old Gibbs laws as a kernel
  let κ : Kernel (Fin m → ℝ) (Fin m → ℝ) :=
    ⟨fun z => (Measure.pi fun _ : Fin m => γ).tilted fun ξ =>
      pairFieldEnergy c u fun k => √q * z k + √(1 - q) * ξ k, Measure.measurable_tilted _
        (measurable_pairFieldEnergy_mul_add_mul hum c √q √(1 - q))⟩
  have : IsMarkovKernel κ := ⟨fun z => isProbabilityMeasure_pi_tilted_pairFieldEnergy hum hu c q z⟩
  have hcav := abs_integral_integral_integral_tilted_prod_sub_le (κ := κ)
    (P := Measure.pi fun _ : Fin m => γ) (ρ := γ) (ν := γ)
    (F := fun z a z' ξ' => c * ∑ k, u (√q * z k + √(1 - q) * a k) (√q * z' + √(1 - q) * ξ'))
    ((measurable_freshPairField hum c √q √(1 - q)).comp
      (f := fun p : (((Fin m → ℝ) × (Fin m → ℝ)) × ℝ) × ℝ =>
        ((p.1.1.1, p.1.2), (p.1.1.2, p.2))) (by fun_prop)) (fun _ _ _ _ => hFb _ _)
    (G := fun z ξ => meanField[c, u, q, m] (√q * z + √(1 - q) * ξ)) (fun z ξ => rfl)
    (S := 8 * (c * D)) (fun z ξ => integral_integral_sq_sub_meanField_le hum hu huc hsymm hc q
      (by nlinarith [Real.exp_pos 4]) (√q * z + √(1 - q) * ξ))
    (f := fun z ξ => u (√q * z + √(1 - q) * ξ) y) (huy.comp hT) (fun z ξ => hu _ y)
  rw [meanField_succ_eq_mul_integral_last hum hu,
    integral_integral_last_eq_integral_tilted_prod hum hu hsymm hc q huy fun x => hu x y,
    tiltedFieldOperator_def]
  refine ((congrArg abs (mul_sub _ _ _).symm).trans (abs_mul _ _)).trans_le ?_
  rw [abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hcav (by positivity)).trans ?_
  rw [show c * (m + 1 : ℕ) * (3 * Real.exp (4 * 1) * D * (8 * (c * D))) =
      6 * (c * D) * (4 * Real.exp 4 * (c * (m + 1 : ℕ) * D)) by ring_nf]
  exact mul_le_of_le_one_right (by positivity) hsmall

/-- **The mean field is `O(c)`-close to the fixed point of (5.46).** If `4 e⁴ c M D ≤ 1`, then for
every `m ≤ M` the exact mean field `g_m(y) = E⟨c ∑_k u(θ_k, y)⟩_m` satisfies
`|g_m(y) - γ_{cm, q}(y)| ≤ 14 c D`. Proof by induction on `m`: `g_0 = 0 = γ_{0, q}`; a cavity step
(`abs_meanField_succ_sub_tiltedFieldOperator_le`) costs `6 c D`, the operator `U_{c(m+1)}`
halves distances (`abs_tiltedFieldOperator_sub_le_half`) and the fixed point moves by `2 c D`
when the density moves by `c` (`abs_sub_le_two_mul_of_tiltedFieldOperator_fixedPoint_density`):
`e_{m+1} ≤ 6 c D + (e_m + 2 c D) / 2`. -/
theorem abs_meanField_sub_fieldFixedPoint_le {M : ℕ} (hum : Measurable (Function.uncurry u))
    (hu : ∀ x y, |u x y| ≤ D) (huc : ∀ x, Continuous (u x)) (hsymm : ∀ x y, u x y = u y x)
    (hc : 0 ≤ c) (q : ℝ) (hsmall : 4 * Real.exp 4 * (c * M * D) ≤ 1) :
    ∀ m ≤ M, ∀ y, |meanField[c, u, q, m] y - fieldFixedPoint u (c * m) q y| ≤ 14 * (c * D) := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu 0 0)
  have hum' : ∀ x, Measurable (u · x) := fun x => hum.comp (measurable_id.prodMk measurable_const)
  have hθ : Measurable fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2 := by fun_prop
  have h4 : (1 : ℝ) ≤ 4 * Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hsm (m : ℕ) (hm : m ≤ M) : 4 * Real.exp 4 * (c * m) * D ≤ 1 := by
    rw [mul_assoc]
    refine le_trans ?_ hsmall
    gcongr
  intro m
  induction m with
  | zero =>
    intro _ y
    obtain ⟨-, -, hfix⟩ := fieldFixedPoint_spec hu hum' huc (by simp) (by simp) q
      (α := c * (0 : ℕ))
    rw [hfix y, tiltedFieldOperator_def]
    simp only [CharP.cast_eq_zero, mul_zero, zero_mul, Finset.univ_eq_empty, Finset.sum_empty,
      integral_zero, sub_self, abs_zero]
    positivity
  | succ m ih =>
    intro hm y
    have hmM : m ≤ M := (Nat.le_succ m).trans hm
    obtain ⟨hγ₀m, hγ₀1, hγ₀⟩ := fieldFixedPoint_spec hu hum' huc (by positivity) (hsm m hmM) q
    obtain ⟨hγ₁m, hγ₁1, hγ₁⟩ := fieldFixedPoint_spec hu hum' huc (by positivity) (hsm _ hm) q
    obtain ⟨hgm, hgb⟩ := measurable_meanField_and_abs_le (m := m) hum hu hc q
    have hg1 (t : ℝ) : |meanField[c, u, q, m] t| ≤ 1 :=
      (hgb t).trans ((le_mul_of_one_le_left (by positivity) h4).trans
        (by rw [← mul_assoc]; exact hsm m hmM))
    have hcav := abs_meanField_succ_sub_tiltedFieldOperator_le hum hu huc hsymm hc q
      (by rw [← mul_assoc]; exact hsm _ hm) y
    have hdist (t : ℝ) : |meanField[c, u, q, m] t - fieldFixedPoint u (c * (m + 1 : ℕ)) q t| ≤
        16 * (c * D) := by
      have hmove := abs_sub_le_two_mul_of_tiltedFieldOperator_fixedPoint_density (μ := γ)
        (ν := γ) hθ hu hum' (by positivity) (hsm m hmM) hγ₀m hγ₁m hγ₀1 hγ₁1 hγ₀ hγ₁ t
      have hstep : |c * ((m + 1 : ℕ) : ℝ) - c * m| = c := by
        push_cast; rw [mul_add, mul_one, add_sub_cancel_left, abs_of_nonneg hc]
      rw [hstep] at hmove
      exact ((abs_sub_le _ _ _).trans (add_le_add (ih hmM t) hmove)).trans_eq (by ring)
    have hhalf := abs_tiltedFieldOperator_sub_le_half (μ := γ) (ν := γ) hθ hu hum'
      (by positivity) (hsm _ hm) hgm hγ₁m hg1 hγ₁1 hdist y
    rw [← hγ₁ y] at hhalf
    calc _ ≤ |meanField[c, u, q, m + 1] y - tiltedFieldOperator γ γ
            (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) (c * (m + 1 : ℕ)) u
            meanField[c, u, q, m] y| + |tiltedFieldOperator γ γ
            (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) (c * (m + 1 : ℕ)) u
            meanField[c, u, q, m] y - fieldFixedPoint u (c * (m + 1 : ℕ)) q y| := abs_sub_le _ _ _
      _ ≤ 6 * (c * D) + 16 * (c * D) / 2 := add_le_add hcav hhalf
      _ = 14 * (c * D) := by ring

end SpinGlasses

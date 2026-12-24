/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyDensity
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyIncrement
public import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.ExpectedTiltedProd
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaTransport

/-!
# The second moment of the auxiliary V-statistics field

* `SpinGlasses.isProbabilityMeasure_pi_tilted_pairFieldEnergy`: the Gibbs laws of the auxiliary
  system are probability measures;
* `SpinGlasses.integral_integral_sq_empiricalField_le`: the empirical field has squared error at
  most `8 c D` around a fixed point of the field operator;
* `SpinGlasses.integral_integral_sq_empiricalField_sub_fieldFixedPoint_le`: Talagrand (5.98),
  the case `c = 1 / (N + 1)` with the selected fixed point.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Set
open scoped SpinGlasses.StdGaussianNotation

namespace SpinGlasses

/-- The Gibbs laws of the auxiliary system are probability measures: for a jointly measurable
bounded `u`, the energy `pairFieldEnergy c u` of `θ_k = √q z_k + √(1-q) ξ_k` is bounded. -/
theorem isProbabilityMeasure_pi_tilted_pairFieldEnergy {u : ℝ → ℝ → ℝ} {D : ℝ} {m : ℕ}
    (hum : Measurable (Function.uncurry u)) (hu : ∀ x y, |u x y| ≤ D) (c q : ℝ) (z : Fin m → ℝ) :
    IsProbabilityMeasure ((Measure.pi fun _ : Fin m => γ).tilted
      fun ξ => pairFieldEnergy c u fun k => √q * z k + √(1 - q) * ξ k) :=
  isProbabilityMeasure_tilted_of_ae_le
    ((measurable_pairFieldSum hum c univ measurable_pi_apply).comp
      (measurable_pi_iff.mpr fun k => by fun_prop)).aemeasurable
    (ae_of_all _ fun ξ => (le_abs_self _).trans (by
      simpa only [pairFieldEnergy_def, card_univ, Fintype.card_fin] using
        abs_pairFieldSum_le (c := c) hu (univ : Finset (Fin m)) _))

/-- **Talagrand (5.99) with the last constraint split off.** The Gibbs second moment of the
auxiliary empirical field around `g` is at most the cavity term, in which the fresh constraint
`(p.2, t.2)` and the empirical field of the old ones are separate factors. -/
theorem sq_empiricalField_succ_le_cavity_prod {m : ℕ} {u : ℝ → ℝ → ℝ} {c D g : ℝ}
    (hum : Measurable (Function.uncurry u)) (hu : ∀ x y, |u x y| ≤ D) (hsymm : ∀ x y, u x y = u y x)
    (hc : 0 ≤ c) (q x : ℝ) (hg : |g| ≤ c * (m + 1 : ℕ) * D) :
    ∫ p, ∫ t, (c * ∑ k, u (√q * p.1 k + √(1 - q) * t.1 k) x - g +
        c * u (√q * p.2 + √(1 - q) * t.2) x) ^ 2
      ∂(((Measure.pi fun _ : Fin m => γ).prod γ).tilted fun t =>
        pairFieldEnergy c u (fun k => √q * p.1 k + √(1 - q) * t.1 k) +
          c * ∑ k, u (√q * p.1 k + √(1 - q) * t.1 k) (√q * p.2 + √(1 - q) * t.2))
      ∂((Measure.pi fun _ : Fin m => γ).prod γ) ≤
    ∫ p, ∫ t, (c * (m + 1 : ℕ) * u (√q * p.2 + √(1 - q) * t.2) x - g) *
        (c * ∑ k, u (√q * p.1 k + √(1 - q) * t.1 k) x - g)
      ∂(((Measure.pi fun _ : Fin m => γ).prod γ).tilted fun t =>
        pairFieldEnergy c u (fun k => √q * p.1 k + √(1 - q) * t.1 k) +
          c * ∑ k, u (√q * p.1 k + √(1 - q) * t.1 k) (√q * p.2 + √(1 - q) * t.2))
      ∂((Measure.pi fun _ : Fin m => γ).prod γ) +
      2 * (c * (m + 1 : ℕ) * D) * (c * D) := by
  have hF : Measurable fun p : ((Fin m → ℝ) × ℝ) × ((Fin m → ℝ) × ℝ) =>
      c * ∑ k, u (√q * p.1.1 k + √(1 - q) * p.2.1 k) x - g :=
    ((Finset.measurable_sum univ fun k _ => hum.comp
      (Measurable.prodMk (by fun_prop) measurable_const)).const_mul c).sub_const g
  have hU : Measurable fun p : ((Fin m → ℝ) × ℝ) × ((Fin m → ℝ) × ℝ) =>
      u (√q * p.1.2 + √(1 - q) * p.2.2) x :=
    hum.comp (Measurable.prodMk (by fun_prop) measurable_const)
  have hcav := sq_empiricalField_le_auxiliary_cavity_term (M := m + 1) hum hu hc q x hg
    (Fin.last m)
  have h₁ := integral_integral_tilted_pairFieldEnergy_succ_eq c √q √(1 - q) hum hsymm
    (μ := γ) (ν := γ)
    (h := fun p t => (c * ∑ k, u (√q * p.1 k + √(1 - q) * t.1 k) x - g +
      c * u (√q * p.2 + √(1 - q) * t.2) x) ^ 2) ((hF.add (hU.const_mul c)).pow_const 2)
  have h₂ := integral_integral_tilted_pairFieldEnergy_succ_eq c √q √(1 - q) hum hsymm
    (μ := γ) (ν := γ)
    (h := fun p t => (c * (m + 1 : ℕ) * u (√q * p.2 + √(1 - q) * t.2) x - g) *
      (c * ∑ k, u (√q * p.1 k + √(1 - q) * t.1 k) x - g))
    (((hU.const_mul _).sub_const g).mul hF)
  rw [← h₁, ← h₂]
  convert hcav using 7
  · simp only [Fin.sum_univ_castSucc, MeasurableEquiv.finSuccProd_apply]
    ring
  · simp
  · simp [sum_erase_eq_sub, Fin.sum_univ_castSucc]

/-- **(5.98) for at least one constraint.** The auxiliary empirical field has squared error at
most `8 c D` around a measurable fixed point `ψ` of the field operator with `|ψ| ≤ c (m + 1) D`. -/
theorem integral_integral_sq_empiricalField_succ_le {m : ℕ} {c D : ℝ} {u : ℝ → ℝ → ℝ}
    (hum : Measurable (Function.uncurry u)) (hu : ∀ x y, |u x y| ≤ D)
    (hsymm : ∀ x y, u x y = u y x) (hc : 0 ≤ c) (q : ℝ) (hw : 0 < c * (m + 1 : ℕ) * D)
    (hsmall : 4 * Real.exp 4 * (c * (m + 1 : ℕ) * D) ≤ 1) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (hψb : ∀ x, |ψ x| ≤ c * (m + 1 : ℕ) * D)
    (hfix : ∀ y, ψ y = tiltedFieldOperator γ γ
      (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) (c * (m + 1 : ℕ)) u ψ y) (y : ℝ) :
    ∫ z, ∫ ξ, (c * ∑ k, u (√q * z k + √(1 - q) * ξ k) y - ψ y) ^ 2
      ∂((Measure.pi fun _ : Fin (m + 1) => γ).tilted
        fun ξ => pairFieldEnergy c u fun k => √q * z k + √(1 - q) * ξ k)
      ∂(Measure.pi fun _ : Fin (m + 1) => γ) ≤ 8 * (c * D) := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu 0 0)
  have hsum {n : ℕ} (s : Fin n → ℝ) (x : ℝ) : |c * ∑ k, u (s k) x| ≤ c * n * D := by
    simpa using abs_mul_sum_le_mul_card_mul_of_abs_le hc univ _ fun k _ => hu (s k) x
  have hm (s : Fin m → ℝ) (x : ℝ) : |c * ∑ k, u (s k) x| ≤ c * (m + 1 : ℕ) * D :=
    (hsum s x).trans (by gcongr; exact m.le_succ)
  have hT : Measurable fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2 := by fun_prop
  have hux (x : ℝ) : Measurable (u · x) := hum.comp (measurable_id.prodMk measurable_const)
  have hFm (x : ℝ) : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) =>
      c * ∑ k, u (√q * p.1 k + √(1 - q) * p.2 k) x - ψ x :=
    ((Finset.measurable_sum univ fun k _ => (hux x).comp (by fun_prop)).const_mul c).sub_const _
  have hUm (x : ℝ) : Measurable fun p : ((Fin m → ℝ) × ℝ) × ((Fin m → ℝ) × ℝ) =>
      c * u (√q * p.1.2 + √(1 - q) * p.2.2) x := ((hux x).comp (by fun_prop)).const_mul c
  have hAm (x : ℝ) := ((hFm x).comp (f := fun p : ((Fin m → ℝ) × ℝ) × ((Fin m → ℝ) × ℝ) =>
    (p.1.1, p.2.1)) (by fun_prop)).add (hUm x)
  have hU (t x : ℝ) : |c * u t x| ≤ c * D := by
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hu _ _) hc
  have h₁ := integral_integral_tilted_pairFieldEnergy_succ_eq c √q √(1 - q) hum hsymm
    (μ := γ) (ν := γ) (h := fun p t => (c * ∑ k, u (√q * p.1 k + √(1 - q) * t.1 k) y - ψ y +
      c * u (√q * p.2 + √(1 - q) * t.2) y) ^ 2) ((hAm y).pow_const 2)
  have h := integral_integral_tilted_sq_le_of_centered_prod
    (P := Measure.pi fun _ : Fin m => γ) (μ := Measure.pi fun _ : Fin m => γ) (ρ := γ) (ν := γ)
    (E₀ := fun z ξ => pairFieldEnergy c u fun k => √q * z k + √(1 - q) * ξ k)
    (W := fun p t => c * ∑ k, u (√q * p.1 k + √(1 - q) * t.1 k) (√q * p.2 + √(1 - q) * t.2))
    (G := fun x z ξ => c * (m + 1 : ℕ) * u (√q * z + √(1 - q) * ξ) x - ψ x)
    (B := fun z ξ => ψ (√q * z + √(1 - q) * ξ))
    (F := fun x z ξ => c * ∑ k, u (√q * z k + √(1 - q) * ξ k) x - ψ x)
    (A := fun x p t => c * ∑ k, u (√q * p.1 k + √(1 - q) * t.1 k) x - ψ x +
      c * u (√q * p.2 + √(1 - q) * t.2) x)
    (measurable_pairFieldEnergy_mul_add_mul hum c _ _) (measurable_freshPairField hum c _ _)
    (hψ.comp hT) hFm hAm (fun x => (((hux x).comp hT).const_mul _).sub_const _) hw
    (mul_nonneg hc hD) hsmall
    (fun z ξ => (le_abs_self _).trans (abs_pairFieldEnergy_le hu _)) (fun p t => hm _ _)
    (fun z ξ => hψb _)
    (fun x z ξ => (abs_sub _ _).trans ((add_le_add (hm _ x) (hψb x)).trans_eq (by ring)))
    (fun x p t => ?_) (fun x z ξ => ?_) (fun x p t => by simpa using hU _ x) (fun x => ?_)
    (fun z ξ => √q * z + √(1 - q) * ξ) (fun _ _ _ _ => rfl) y fun x =>
      sq_empiricalField_succ_le_cavity_prod hum hu hsymm hc q x (hψb x)
  · refine le_trans (le_of_eq (Eq.trans ?_ h₁)) h
    simp only [Fin.sum_univ_castSucc, MeasurableEquiv.finSuccProd_apply, mul_add,
      add_sub_right_comm]
  · have := (abs_sub _ _).trans (add_le_add (hsum (Fin.snoc (α := fun _ => ℝ)
      (fun k => √q * p.1 k + √(1 - q) * t.1 k) (√q * p.2 + √(1 - q) * t.2)) x) (hψb x))
    simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] at this
    convert this using 1 <;> ring_nf
  · refine (abs_sub _ _).trans ((add_le_add ?_ (hψb x)).trans_eq (two_mul _).symm)
    grw [abs_mul, abs_of_nonneg (by positivity), hu]
  · have hx := integral_integral_sub_tiltedFieldOperator_eq_zero (μ := γ) (ν := γ) hT hψ
      (fun t => (le_abs_self _).trans (hψb t)) (c * (m + 1 : ℕ)) x (fun t => hu t x) (hux x)
    rwa [← hfix x] at hx

/-- The auxiliary empirical field has squared error at most `8 c D` around any measurable
fixed point of the field operator. The argument applies to a general nonnegative interaction
scale `c` and allows zero constraints. -/
theorem integral_integral_sq_empiricalField_le {M : ℕ} {c D : ℝ} {u : ℝ → ℝ → ℝ}
    (hum : Measurable (Function.uncurry u)) (hu : ∀ x y, |u x y| ≤ D)
    (hsymm : ∀ x y, u x y = u y x) (hc : 0 ≤ c) (q : ℝ)
    (hsmall : 4 * Real.exp 4 * (c * M * D) ≤ 1)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (hfix : ∀ y, ψ y = tiltedFieldOperator γ γ
      (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) (c * M) u ψ y) (y : ℝ) :
    let P := Measure.pi fun _ : Fin M => γ
    let θ (z ξ : Fin M → ℝ) (k : Fin M) := √q * z k + √(1 - q) * ξ k
    (∫ z, ∫ ξ, (c * ∑ k, u (θ z ξ k) y - ψ y) ^ 2
      ∂(P.tilted fun ξ => pairFieldEnergy c u (θ z ξ)) ∂P) ≤ 8 * (c * D) := by
  intro P θ
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu 0 0)
  have hψb (x : ℝ) : |ψ x| ≤ c * M * D := by
    nth_rw 1 [hfix x]
    exact abs_tiltedFieldOperator_le (by positivity) hu ψ x
  rcases (by positivity : 0 ≤ c * M * D).eq_or_lt with hw | hw
  · have hzero (z ξ : Fin M → ℝ) : c * ∑ k, u (θ z ξ k) y - ψ y = 0 := by
      have h := abs_mul_sum_le_mul_card_mul_of_abs_le hc univ (fun k => u (θ z ξ k) y)
        fun k _ => hu (θ z ξ k) y
      rw [card_univ, Fintype.card_fin, ← hw] at h
      rw [abs_nonpos_iff.1 h, abs_nonpos_iff.1 ((hψb y).trans_eq hw.symm), sub_zero]
    simp only [hzero, zero_pow two_ne_zero, integral_zero]
    positivity
  cases M with
  | zero => simp at hw
  | succ m =>
    exact integral_integral_sq_empiricalField_succ_le hum hu hsymm hc q hw hsmall hψ hψb hfix y

/-- **Talagrand (5.98).** The selected field has squared error at most `8 D/(N+1)`
in the auxiliary Gibbs law, uniformly in the evaluation point and in the mixing parameter. -/
theorem integral_integral_sq_empiricalField_sub_fieldFixedPoint_le {N M : ℕ} {D : ℝ}
    {u : ℝ → ℝ → ℝ} (hum : Measurable (Function.uncurry u)) (hu : ∀ x y, |u x y| ≤ D)
    (huc : ∀ x, Continuous (u x)) (hsymm : ∀ x y, u x y = u y x) (q : ℝ)
    (hsmall : 4 * Real.exp 4 * ((M : ℝ) / ((N : ℝ) + 1)) * D ≤ 1) (y : ℝ) :
    let c := 1 / ((N : ℝ) + 1)
    let P := Measure.pi fun _ : Fin M => γ
    let θ (z ξ : Fin M → ℝ) (k : Fin M) := √q * z k + √(1 - q) * ξ k
    (∫ z, ∫ ξ, (c * ∑ k, u (θ z ξ k) y - fieldFixedPoint u (c * M) q y) ^ 2
      ∂(P.tilted fun ξ => pairFieldEnergy c u (θ z ξ)) ∂P) ≤ 8 * (c * D) := by
  intro c P θ
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hmass : c * (M : ℝ) = M / ((N : ℝ) + 1) := by simp [c, div_eq_mul_inv, mul_comm]
  have hsmall' : 4 * Real.exp 4 * (c * M) * D ≤ 1 := by rwa [hmass]
  obtain ⟨hψ, -, hfix⟩ := fieldFixedPoint_spec hu
    (fun x => hum.comp (measurable_id.prodMk measurable_const)) huc (by positivity) hsmall' q
  apply integral_integral_sq_empiricalField_le hum hu hsymm hc q _ hψ hfix y
  rwa [← mul_assoc]

end SpinGlasses

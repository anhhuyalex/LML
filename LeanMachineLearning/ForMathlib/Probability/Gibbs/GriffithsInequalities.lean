/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# The Griffiths–Kelly–Sherman inequalities for characters

Let `μ` be a finite left invariant measure on a group `Ω` and `χ c : Ω →* ℤˣ` finitely many
characters. The Gibbs measure with couplings `K` is `μ.tilted fun x => ∑ c, K c * χ c x`.
The Ising model on any hypergraph is the case `Ω = V → ℤˣ` with the counting measure and
`χ c x = ∏ i ∈ c, x i`; the characters of one site are the magnetic fields.

All inequalities follow by writing the second copy of the system as `x * y`.

## Main results

* `MeasureTheory.integral_character_mul_exp_nonneg`: the first inequality, `0 ≤ ⟨ψ⟩_K` for
  `K ≥ 0`.
* `MeasureTheory.abs_integral_tilted_character_le`: **Ginibre's comparison**,
  `|⟨ψ⟩_K'| ≤ ⟨ψ⟩_K` when `|K'| ≤ K`; hence correlations increase with the couplings, and any
  boundary condition is dominated by the positive one.
* `MeasureTheory.abs_integral_tilted_character_cross_le`: Ginibre's inequality for two systems,
  `|⟨α⟩_K ⟨β⟩_K' + s ⟨β⟩_K ⟨α⟩_K'| ≤ ⟨α β⟩_K + s ⟨α β⟩_K'` for `|K'| ≤ K` and `s = ±1`.
* `MeasureTheory.tanh_le_integral_tilted_character`: the character of a bond has mean at least
  `tanh` of its coupling.
* `MeasureTheory.integral_tilted_character_mul_le`: the second inequality,
  `⟨ψ⟩_K * ⟨φ⟩_K ≤ ⟨ψ * φ⟩_K` for `K ≥ 0`.

## References

* [J. Ginibre, *General formulation of Griffiths' inequalities*, 1970].
-/

@[expose] public section

open Real Finset

namespace MeasureTheory

variable {Ω κ : Type*} [Group Ω] [Fintype κ] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] {χ : κ → Ω →* ℤˣ} {K K' : κ → ℝ}

private theorem measurable_intCast_comp {α : Type*} [MeasurableSpace α] {f : α → ℤˣ}
    (hf : Measurable f) : Measurable fun x => ((f x : ℤ) : ℝ) :=
  (measurable_of_countable fun u : ℤˣ => ((u : ℤ) : ℝ)).comp hf

omit [IsFiniteMeasure μ] in
/-- The integral of a `±1`-valued character against an invariant measure is nonnegative: it is the
total mass or zero. -/
private theorem integral_character_nonneg [MeasurableMul Ω] (ψ : Ω →* ℤˣ) :
    0 ≤ ∫ x, ((ψ x : ℤ) : ℝ) ∂μ := by
  by_cases h : ∀ g, ψ g = 1
  · simp [h]
  obtain ⟨g, hg⟩ := not_forall.1 h
  rw [integral_eq_zero_of_mul_left_eq_neg (g := g) fun x => by
    simp [map_mul, (Int.units_eq_one_or (ψ g)).resolve_left hg]]

omit [μ.IsMulLeftInvariant] in
/-- The Boltzmann factor is bounded and measurable, hence integrable against any character. -/
private theorem integrable_character_mul_exp {ψ : Ω →* ℤˣ} (hψ : Measurable ψ)
    (hχ : ∀ c, Measurable (χ c)) (L : κ → ℝ) :
    Integrable (fun x => ((ψ x : ℤ) : ℝ) * exp (∑ c, L c * ((χ c x : ℤ) : ℝ))) μ := by
  refine .of_bound ((measurable_intCast_comp hψ).mul (Finset.measurable_sum _ fun c _ =>
    (measurable_intCast_comp (hχ c)).const_mul _).exp).aestronglyMeasurable
    (exp (∑ c, |L c|)) (.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs, abs_unit_intCast, one_mul, Real.norm_eq_abs, abs_exp,
    exp_le_exp]
  refine sum_le_sum fun c _ => (le_abs_self _).trans_eq ?_
  rw [abs_mul, abs_unit_intCast, mul_one]

/-- **The first Griffiths inequality**: with nonnegative couplings, every character has a
nonnegative mean. -/
theorem integral_character_mul_exp_nonneg [MeasurableMul Ω] {ψ : Ω →* ℤˣ} (hψ : Measurable ψ)
    (hχ : ∀ c, Measurable (χ c)) (hK : ∀ c, 0 ≤ K c) :
    0 ≤ ∫ x, ((ψ x : ℤ) : ℝ) * exp (∑ c, K c * ((χ c x : ℤ) : ℝ)) ∂μ := by
  classical
  -- expand the Boltzmann factor into characters with nonnegative coefficients
  have hexp : ∀ x, exp (∑ c, K c * ((χ c x : ℤ) : ℝ)) =
      ∑ S ∈ (univ : Finset κ).powerset, ((∏ c ∈ S, sinh (K c)) * ∏ c ∈ univ \ S, cosh (K c)) *
        ((((∏ c ∈ S, χ c) x : ℤˣ) : ℤ) : ℝ) := fun x => by
    have h1 : ∀ c, exp (K c * ((χ c x : ℤ) : ℝ)) =
        sinh (K c) * ((χ c x : ℤ) : ℝ) + cosh (K c) := fun c => by
      rcases Int.units_cast_eq_one_or (R := ℝ) (χ c x) with h | h <;> rw [h]
      · rw [mul_one, mul_one, sinh_add_cosh]
      · rw [mul_neg_one, mul_neg_one, neg_add_eq_sub, cosh_sub_sinh]
    rw [exp_sum, prod_congr rfl fun c _ => h1 c, prod_add]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_mul_distrib, prod_apply, Units.coe_prod, Int.cast_prod]
    ring
  have hmeas : ∀ S : Finset κ, Measurable fun x => (ψ * ∏ c ∈ S, χ c) x := fun S => by
    simp only [mul_apply, prod_apply]
    exact hψ.mul (Finset.measurable_prod S fun c _ => hχ c)
  have hint : ∀ S : Finset κ, Integrable (fun x =>
      (((ψ * ∏ c ∈ S, χ c) x : ℤˣ) : ℤ) * (1 : ℝ)) μ := fun S => by
    refine .of_bound ((measurable_intCast_comp (hmeas S)).mul_const _).aestronglyMeasurable 1
      (.of_forall fun x => ?_)
    rw [mul_one, Real.norm_eq_abs, abs_unit_intCast]
  have hsplit : ∀ x, ((ψ x : ℤ) : ℝ) * exp (∑ c, K c * ((χ c x : ℤ) : ℝ)) =
      ∑ S ∈ (univ : Finset κ).powerset, ((∏ c ∈ S, sinh (K c)) * ∏ c ∈ univ \ S, cosh (K c)) *
        ((((ψ * ∏ c ∈ S, χ c) x : ℤˣ) : ℤ) * (1 : ℝ)) := fun x => by
    rw [hexp, mul_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [mul_apply, Units.val_mul, Int.cast_mul]
    ring
  rw [integral_congr_ae (.of_forall hsplit),
    integral_finsetSum _ fun S _ => (hint S).const_mul _]
  refine sum_nonneg fun S _ => ?_
  rw [integral_const_mul]
  refine mul_nonneg (mul_nonneg (prod_nonneg fun c _ => sinh_nonneg_iff.2 (hK c))
    (prod_nonneg fun c _ => (cosh_pos _).le)) ?_
  simpa only [mul_one] using integral_character_nonneg _

omit [μ.IsMulLeftInvariant] in
/-- The density of the duplicated system is integrable. -/
private theorem integrable_duplicated_mul {ψ α β : Ω →* ℤˣ} (hψ : Measurable ψ)
    (hα : Measurable α) (hβ : Measurable β) (hχ : ∀ c, Measurable (χ c)) {ε δ : ℝ} (hε : |ε| = 1)
    (hδ : |δ| = 1) :
    Integrable (fun p : Ω × Ω => ((ψ p.1 : ℤ) : ℝ) * exp (∑ c, K c * ((χ c p.1 : ℤ) : ℝ)) *
      exp (∑ c, K' c * ((χ c p.2 : ℤ) : ℝ)) *
      ((1 + ε * (((α p.1 : ℤ) : ℝ) * ((α p.2 : ℤ) : ℝ))) *
        (1 + δ * (((β p.1 : ℤ) : ℝ) * ((β p.2 : ℤ) : ℝ))))) (μ.prod μ) := by
  have hwm (L : κ → ℝ) : Measurable fun x => exp (∑ c, L c * ((χ c x : ℤ) : ℝ)) :=
    (Finset.measurable_sum _ fun c _ => (measurable_intCast_comp (hχ c)).const_mul _).exp
  have hwb (L : κ → ℝ) (x : Ω) :
      exp (∑ c, L c * ((χ c x : ℤ) : ℝ)) ≤ exp (∑ c, |L c|) := by
    refine exp_le_exp.2 (sum_le_sum fun c _ => (le_abs_self _).trans_eq ?_)
    rw [abs_mul, abs_unit_intCast, mul_one]
  have hfac {η : Ω →* ℤˣ} {r : ℝ} (hr : |r| = 1) (x y : Ω) :
      ‖1 + r * (((η x : ℤ) : ℝ) * ((η y : ℤ) : ℝ))‖ ≤ 2 := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_one, norm_mul, norm_mul, Real.norm_eq_abs, hr, Real.norm_eq_abs, abs_unit_intCast,
      Real.norm_eq_abs, abs_unit_intCast]
    norm_num
  have h1 {η : Ω →* ℤˣ} (hη : Measurable η) :
      Measurable fun p : Ω × Ω => ((η p.1 : ℤ) : ℝ) * ((η p.2 : ℤ) : ℝ) :=
    (measurable_intCast_comp (hη.comp measurable_fst)).mul
      (measurable_intCast_comp (hη.comp measurable_snd))
  refine .of_bound ((((measurable_intCast_comp (hψ.comp measurable_fst)).mul
      ((hwm K).comp measurable_fst)).mul ((hwm K').comp measurable_snd)).mul
        ((((h1 hα).const_mul ε).const_add 1).mul
          (((h1 hβ).const_mul δ).const_add 1))).aestronglyMeasurable
    (exp (∑ c, |K c|) * exp (∑ c, |K' c|) * (2 * 2)) (.of_forall fun p => ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Real.norm_eq_abs, abs_unit_intCast, one_mul,
    Real.norm_of_nonneg (exp_pos _).le, Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul (mul_le_mul (hwb K _) (hwb K' _) (exp_pos _).le (exp_pos _).le)
    (mul_le_mul (hfac hε _ _) (hfac hδ _ _) (norm_nonneg _) zero_le_two)
    (by positivity) (by positivity)

/-- **The duplicated system.** For `|K'| ≤ K` and `ε, δ = ±1`, the integral of
`ψ x (1 + ε α x α x') (1 + δ β x β x')` against the two systems is nonnegative: substituting
`x' = x * y` turns it into an average over `y` of first Griffiths inequalities with couplings
`K + K' χ y`. -/
private theorem integral_duplicated_mul_nonneg [MeasurableMul₂ Ω] {ψ α β : Ω →* ℤˣ}
    (hψ : Measurable ψ) (hα : Measurable α) (hβ : Measurable β) (hχ : ∀ c, Measurable (χ c))
    (hK : ∀ c, |K' c| ≤ K c) {ε δ : ℝ} (hε : |ε| = 1) (hδ : |δ| = 1) :
    0 ≤ ∫ p : Ω × Ω, ((ψ p.1 : ℤ) : ℝ) * exp (∑ c, K c * ((χ c p.1 : ℤ) : ℝ)) *
        exp (∑ c, K' c * ((χ c p.2 : ℤ) : ℝ)) *
        ((1 + ε * (((α p.1 : ℤ) : ℝ) * ((α p.2 : ℤ) : ℝ))) *
          (1 + δ * (((β p.1 : ℤ) : ℝ) * ((β p.2 : ℤ) : ℝ)))) ∂μ.prod μ := by
  set w : (κ → ℝ) → Ω → ℝ := fun L x => exp (∑ c, L c * ((χ c x : ℤ) : ℝ)) with hw
  set g : Ω × Ω → ℝ := fun p => ((ψ p.1 : ℤ) : ℝ) * w K p.1 * w K' p.2 *
    ((1 + ε * (((α p.1 : ℤ) : ℝ) * ((α p.2 : ℤ) : ℝ))) *
      (1 + δ * (((β p.1 : ℤ) : ℝ) * ((β p.2 : ℤ) : ℝ)))) with hg
  change 0 ≤ ∫ p, g p ∂μ.prod μ
  have hgi : Integrable g (μ.prod μ) := integrable_duplicated_mul hψ hα hβ hχ hε hδ
  have hmp := measurePreserving_prod_mul μ μ
  have hsub : ∫ p, g p ∂μ.prod μ = ∫ p, g (p.1, p.1 * p.2) ∂μ.prod μ := by
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hgi.1)
  rw [hsub, integral_prod_symm (fun p => g (p.1, p.1 * p.2))
    (hmp.integrable_comp_of_integrable hgi)]
  refine integral_nonneg fun y => ?_
  have hself (η : Ω →* ℤˣ) (x : Ω) :
      ((η x : ℤ) : ℝ) * ((η (x * y) : ℤ) : ℝ) = ((η y : ℤ) : ℝ) := by
    rw [map_mul, Units.val_mul, Int.cast_mul, ← mul_assoc]
    rcases Int.units_cast_eq_one_or (R := ℝ) (η x) with h | h <;> rw [h] <;> ring
  have hfix : ∀ x, g (x, x * y) =
      ((1 + ε * ((α y : ℤ) : ℝ)) * (1 + δ * ((β y : ℤ) : ℝ))) *
        (((ψ x : ℤ) : ℝ) * w (fun c => K c + K' c * ((χ c y : ℤ) : ℝ)) x) := fun x => by
    have hmerge : w K x * w K' (x * y) = w (fun c => K c + K' c * ((χ c y : ℤ) : ℝ)) x := by
      simp only [hw]
      rw [← exp_add, ← sum_add_distrib]
      refine congrArg exp (sum_congr rfl fun c _ => ?_)
      rw [map_mul, Units.val_mul, Int.cast_mul]
      ring
    rw [← hmerge]
    simp only [hg, hself]
    ring
  simp only [Pi.zero_apply, hfix]
  rw [integral_const_mul]
  have h1 {r : ℝ} (hr : |r| = 1) (η : Ω →* ℤˣ) : 0 ≤ 1 + r * ((η y : ℤ) : ℝ) := by
    have h : |r * ((η y : ℤ) : ℝ)| = 1 := by rw [abs_mul, hr, abs_unit_intCast, one_mul]
    linarith [(abs_le.1 h.le).1]
  refine mul_nonneg (mul_nonneg (h1 hε α) (h1 hδ β))
    (integral_character_mul_exp_nonneg hψ hχ fun c => ?_)
  have h : |K' c * ((χ c y : ℤ) : ℝ)| ≤ K c := by
    rw [abs_mul, abs_unit_intCast, mul_one]; exact hK c
  linarith [(abs_le.1 h).1]

omit [μ.IsMulLeftInvariant] in
/-- The duplicated system expanded into products of integrals over one system. -/
private theorem integral_duplicated_mul_eq {ψ α β : Ω →* ℤˣ} (hψ : Measurable ψ)
    (hα : Measurable α) (hβ : Measurable β) (hχ : ∀ c, Measurable (χ c)) (ε δ : ℝ) :
    ∫ p : Ω × Ω, ((ψ p.1 : ℤ) : ℝ) * exp (∑ c, K c * ((χ c p.1 : ℤ) : ℝ)) *
        exp (∑ c, K' c * ((χ c p.2 : ℤ) : ℝ)) *
        ((1 + ε * (((α p.1 : ℤ) : ℝ) * ((α p.2 : ℤ) : ℝ))) *
          (1 + δ * (((β p.1 : ℤ) : ℝ) * ((β p.2 : ℤ) : ℝ)))) ∂μ.prod μ =
      (∫ x, ((ψ x : ℤ) : ℝ) * exp (∑ c, K c * ((χ c x : ℤ) : ℝ)) ∂μ) *
          (∫ x, exp (∑ c, K' c * ((χ c x : ℤ) : ℝ)) ∂μ) +
        ε * ((∫ x, (((ψ * α) x : ℤ) : ℝ) * exp (∑ c, K c * ((χ c x : ℤ) : ℝ)) ∂μ) *
          ∫ x, ((α x : ℤ) : ℝ) * exp (∑ c, K' c * ((χ c x : ℤ) : ℝ)) ∂μ) +
        δ * ((∫ x, (((ψ * β) x : ℤ) : ℝ) * exp (∑ c, K c * ((χ c x : ℤ) : ℝ)) ∂μ) *
          ∫ x, ((β x : ℤ) : ℝ) * exp (∑ c, K' c * ((χ c x : ℤ) : ℝ)) ∂μ) +
        ε * δ * ((∫ x, (((ψ * α * β) x : ℤ) : ℝ) * exp (∑ c, K c * ((χ c x : ℤ) : ℝ)) ∂μ) *
          ∫ x, (((α * β) x : ℤ) : ℝ) * exp (∑ c, K' c * ((χ c x : ℤ) : ℝ)) ∂μ) := by
  set w : (κ → ℝ) → Ω → ℝ := fun L x => exp (∑ c, L c * ((χ c x : ℤ) : ℝ)) with hw
  have hint {η : Ω →* ℤˣ} (hη : Measurable η) (L : κ → ℝ) :
      Integrable (fun x => ((η x : ℤ) : ℝ) * w L x) μ := integrable_character_mul_exp hη hχ L
  have hw' : Integrable (w K') μ := by simpa using hint (η := 1) measurable_const K'
  have hψα : Measurable (ψ * α) := hψ.mul hα
  have hψβ : Measurable (ψ * β) := hψ.mul hβ
  have hψαβ : Measurable (ψ * α * β) := hψα.mul hβ
  have hαβ : Measurable (α * β) := hα.mul hβ
  have h0 := (hint hψ K).mul_prod hw'
  have h1 := ((hint hψα K).mul_prod (hint hα K')).const_mul ε
  have h2 := ((hint hψβ K).mul_prod (hint hβ K')).const_mul δ
  have h3 := ((hint hψαβ K).mul_prod (hint hαβ K')).const_mul (ε * δ)
  have h01 : Integrable (fun p : Ω × Ω => ((ψ p.1 : ℤ) : ℝ) * w K p.1 * w K' p.2 +
      ε * (((((ψ * α) p.1 : ℤ) : ℝ) * w K p.1) * (((α p.2 : ℤ) : ℝ) * w K' p.2)))
      (μ.prod μ) := h0.add h1
  have h012 : Integrable (fun p : Ω × Ω => ((ψ p.1 : ℤ) : ℝ) * w K p.1 * w K' p.2 +
      ε * (((((ψ * α) p.1 : ℤ) : ℝ) * w K p.1) * (((α p.2 : ℤ) : ℝ) * w K' p.2)) +
      δ * (((((ψ * β) p.1 : ℤ) : ℝ) * w K p.1) * (((β p.2 : ℤ) : ℝ) * w K' p.2)))
      (μ.prod μ) := h01.add h2
  have hpt (p : Ω × Ω) : ((ψ p.1 : ℤ) : ℝ) * w K p.1 * w K' p.2 *
      ((1 + ε * (((α p.1 : ℤ) : ℝ) * ((α p.2 : ℤ) : ℝ))) *
        (1 + δ * (((β p.1 : ℤ) : ℝ) * ((β p.2 : ℤ) : ℝ)))) =
      ((ψ p.1 : ℤ) : ℝ) * w K p.1 * w K' p.2 +
        ε * (((((ψ * α) p.1 : ℤ) : ℝ) * w K p.1) * (((α p.2 : ℤ) : ℝ) * w K' p.2)) +
        δ * (((((ψ * β) p.1 : ℤ) : ℝ) * w K p.1) * (((β p.2 : ℤ) : ℝ) * w K' p.2)) +
        ε * δ * (((((ψ * α * β) p.1 : ℤ) : ℝ) * w K p.1) *
          ((((α * β) p.2 : ℤ) : ℝ) * w K' p.2)) := by
    simp only [mul_apply, Units.val_mul, Int.cast_mul]
    ring
  rw [integral_congr_ae (.of_forall hpt), integral_add h012 h3, integral_add h01 h2,
    integral_add h0 h1, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_prod_mul (fun x => ((ψ x : ℤ) : ℝ) * w K x) (w K'),
    integral_prod_mul (fun x => (((ψ * α) x : ℤ) : ℝ) * w K x)
      (fun x => ((α x : ℤ) : ℝ) * w K' x),
    integral_prod_mul (fun x => (((ψ * β) x : ℤ) : ℝ) * w K x)
      (fun x => ((β x : ℤ) : ℝ) * w K' x),
    integral_prod_mul (fun x => (((ψ * α * β) x : ℤ) : ℝ) * w K x)
      (fun x => (((α * β) x : ℤ) : ℝ) * w K' x)]

/-- The case of one factor of the duplicated system. -/
private theorem integral_duplicated_nonneg [MeasurableMul₂ Ω] {ψ φ : Ω →* ℤˣ}
    (hψ : Measurable ψ) (hφ : Measurable φ) (hχ : ∀ c, Measurable (χ c))
    (hK : ∀ c, |K' c| ≤ K c) {ε : ℝ} (hε : |ε| = 1) :
    0 ≤ (∫ x, (((ψ * φ) x : ℤ) : ℝ) * exp (∑ c, K c * ((χ c x : ℤ) : ℝ)) ∂μ) *
          (∫ x, exp (∑ c, K' c * ((χ c x : ℤ) : ℝ)) ∂μ) +
        ε * ((∫ x, ((ψ x : ℤ) : ℝ) * exp (∑ c, K c * ((χ c x : ℤ) : ℝ)) ∂μ) *
          ∫ x, ((φ x : ℤ) : ℝ) * exp (∑ c, K' c * ((χ c x : ℤ) : ℝ)) ∂μ) := by
  have hψφ : Measurable (ψ * φ) := hψ.mul hφ
  have h := integral_duplicated_mul_nonneg (μ := μ) (α := φ) (β := 1) hψφ hφ measurable_const hχ
    hK hε abs_one
  rw [integral_duplicated_mul_eq hψφ hφ (β := 1) measurable_const hχ ε 1] at h
  have h2 : ψ * φ * φ = ψ := by
    ext x : 1
    simp [mul_assoc, Int.units_mul_self]
  simp only [mul_one, h2] at h
  simp only [one_apply, Units.val_one, Int.cast_one, one_mul] at h
  linarith

omit [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] in
/-- The mean of a character in the Gibbs measure, as a ratio of integrals. -/
theorem integral_tilted_character (ψ : Ω →* ℤˣ) (L : κ → ℝ) :
    ∫ x, ((ψ x : ℤ) : ℝ) ∂μ.tilted (fun x => ∑ c, L c * ((χ c x : ℤ) : ℝ)) =
      (∫ x, ((ψ x : ℤ) : ℝ) * exp (∑ c, L c * ((χ c x : ℤ) : ℝ)) ∂μ) /
        ∫ x, exp (∑ c, L c * ((χ c x : ℤ) : ℝ)) ∂μ := by
  rw [integral_tilted, ← integral_div]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  ring

/-- **Ginibre's comparison inequality.** If `|K'| ≤ K`, the mean of a character with couplings
`K'` is at most its mean with couplings `K` in absolute value. -/
theorem abs_integral_tilted_character_le [MeasurableMul₂ Ω] {ψ : Ω →* ℤˣ} (hψ : Measurable ψ)
    (hχ : ∀ c, Measurable (χ c)) (hK : ∀ c, |K' c| ≤ K c) :
    |∫ x, ((ψ x : ℤ) : ℝ) ∂μ.tilted (fun x => ∑ c, K' c * ((χ c x : ℤ) : ℝ))| ≤
      ∫ x, ((ψ x : ℤ) : ℝ) ∂μ.tilted (fun x => ∑ c, K c * ((χ c x : ℤ) : ℝ)) := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  have : NeZero μ := ⟨hμ⟩
  have hpos : ∀ L : κ → ℝ, 0 < ∫ x, exp (∑ c, L c * ((χ c x : ℤ) : ℝ)) ∂μ := fun L =>
    integral_exp_pos (by
      simpa using integrable_character_mul_exp (μ := μ) (ψ := 1) measurable_const hχ L)
  rw [integral_tilted_character, integral_tilted_character, abs_div, abs_of_pos (hpos K'),
    div_le_div_iff₀ (hpos K') (hpos K)]
  have h : ∀ ε : ℝ, |ε| = 1 →
      0 ≤ (∫ x, ((ψ x : ℤ) : ℝ) * exp (∑ c, K c * ((χ c x : ℤ) : ℝ)) ∂μ) *
          (∫ x, exp (∑ c, K' c * ((χ c x : ℤ) : ℝ)) ∂μ) +
        ε * ((∫ x, exp (∑ c, K c * ((χ c x : ℤ) : ℝ)) ∂μ) *
          ∫ x, ((ψ x : ℤ) : ℝ) * exp (∑ c, K' c * ((χ c x : ℤ) : ℝ)) ∂μ) := fun ε hε => by
    simpa using integral_duplicated_nonneg (μ := μ) (ψ := 1) (φ := ψ) measurable_const hψ hχ
      hK hε
  have h1 := h 1 abs_one
  have h2 := h (-1) (by simp)
  have hZ := hpos K
  set Z := ∫ x, exp (∑ c, K c * ((χ c x : ℤ) : ℝ)) ∂μ
  set A' := ∫ x, ((ψ x : ℤ) : ℝ) * exp (∑ c, K' c * ((χ c x : ℤ) : ℝ)) ∂μ
  rcases abs_cases A' with ⟨hA, -⟩ | ⟨hA, -⟩ <;> rw [hA] <;> linarith

/-- **Ginibre's inequality for two systems.** For `|K'| ≤ K` and `s = ±1`,
`|⟨α⟩_K ⟨β⟩_K' + s ⟨β⟩_K ⟨α⟩_K'| ≤ ⟨α β⟩_K + s ⟨α β⟩_K'`. -/
theorem abs_integral_tilted_character_cross_le [MeasurableMul₂ Ω] {α β : Ω →* ℤˣ}
    (hα : Measurable α) (hβ : Measurable β) (hχ : ∀ c, Measurable (χ c))
    (hK : ∀ c, |K' c| ≤ K c) {s : ℝ} (hs : |s| = 1) :
    |(∫ x, ((α x : ℤ) : ℝ) ∂μ.tilted (fun x => ∑ c, K c * ((χ c x : ℤ) : ℝ))) *
          (∫ x, ((β x : ℤ) : ℝ) ∂μ.tilted (fun x => ∑ c, K' c * ((χ c x : ℤ) : ℝ))) +
        s * ((∫ x, ((β x : ℤ) : ℝ) ∂μ.tilted (fun x => ∑ c, K c * ((χ c x : ℤ) : ℝ))) *
          ∫ x, ((α x : ℤ) : ℝ) ∂μ.tilted (fun x => ∑ c, K' c * ((χ c x : ℤ) : ℝ)))| ≤
      (∫ x, (((α * β) x : ℤ) : ℝ) ∂μ.tilted (fun x => ∑ c, K c * ((χ c x : ℤ) : ℝ))) +
        s * ∫ x, (((α * β) x : ℤ) : ℝ) ∂μ.tilted (fun x => ∑ c, K' c * ((χ c x : ℤ) : ℝ)) := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  have : NeZero μ := ⟨hμ⟩
  have hpos (L : κ → ℝ) : 0 < ∫ x, exp (∑ c, L c * ((χ c x : ℤ) : ℝ)) ∂μ := integral_exp_pos (by
    simpa using integrable_character_mul_exp (μ := μ) (ψ := 1) measurable_const hχ L)
  have hαβ : Measurable (α * β) := hα.mul hβ
  have hself (η : Ω →* ℤˣ) : η * η = 1 := by
    ext x : 1
    simp [Int.units_mul_self]
  have h1 : α * β * β = α := by rw [mul_assoc, hself, mul_one]
  have h2 : α * β * α = β := by rw [mul_comm α β, mul_assoc, hself, mul_one]
  have h (e : ℝ) (he : |e| = 1) := by
    have hd : |e * s| = 1 := by rw [abs_mul, he, hs, one_mul]
    have h := integral_duplicated_mul_nonneg (μ := μ) hαβ hβ hα hχ hK he hd
    rw [integral_duplicated_mul_eq hαβ hβ hα hχ e (e * s)] at h
    have hee : e * (e * s) = s := by
      rcases abs_eq (zero_le_one' ℝ) |>.1 he with rfl | rfl <;> ring
    simp only [h1, h2, hself, hee, mul_comm β α] at h
    simp only [one_apply, Units.val_one, Int.cast_one, one_mul] at h
    exact h
  simp only [integral_tilted_character]
  set Z := ∫ x, exp (∑ c, K c * ((χ c x : ℤ) : ℝ)) ∂μ with hZ
  set Z' := ∫ x, exp (∑ c, K' c * ((χ c x : ℤ) : ℝ)) ∂μ with hZ'
  have hZ0 : Z ≠ 0 := (hpos K).ne'
  have hZ0' : Z' ≠ 0 := (hpos K').ne'
  generalize ∫ x, ((α x : ℤ) : ℝ) * exp (∑ c, K c * ((χ c x : ℤ) : ℝ)) ∂μ = a at h ⊢
  generalize ∫ x, ((β x : ℤ) : ℝ) * exp (∑ c, K c * ((χ c x : ℤ) : ℝ)) ∂μ = b at h ⊢
  generalize ∫ x, ((α x : ℤ) : ℝ) * exp (∑ c, K' c * ((χ c x : ℤ) : ℝ)) ∂μ = a' at h ⊢
  generalize ∫ x, ((β x : ℤ) : ℝ) * exp (∑ c, K' c * ((χ c x : ℤ) : ℝ)) ∂μ = b' at h ⊢
  generalize ∫ x, (((α * β) x : ℤ) : ℝ) * exp (∑ c, K c * ((χ c x : ℤ) : ℝ)) ∂μ = q at h ⊢
  generalize ∫ x, (((α * β) x : ℤ) : ℝ) * exp (∑ c, K' c * ((χ c x : ℤ) : ℝ)) ∂μ = q' at h ⊢
  have key (e : ℝ) (he : |e| = 1) :
      0 ≤ q / Z + s * (q' / Z') + e * (a / Z * (b' / Z') + s * (b / Z * (a' / Z'))) := by
    refine (div_nonneg (h e he) (mul_pos (hpos K) (hpos K')).le).trans_eq ?_
    rw [← hZ, ← hZ']
    field_simp
    ring
  have hp := key 1 abs_one
  have hm := key (-1) (by simp)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The second Griffiths inequality**: with nonnegative couplings, characters are positively
correlated. -/
theorem integral_tilted_character_mul_le [MeasurableMul₂ Ω] {ψ φ : Ω →* ℤˣ} (hψ : Measurable ψ)
    (hφ : Measurable φ) (hχ : ∀ c, Measurable (χ c)) (hK : ∀ c, 0 ≤ K c) :
    (∫ x, ((ψ x : ℤ) : ℝ) ∂μ.tilted (fun x => ∑ c, K c * ((χ c x : ℤ) : ℝ))) *
        ∫ x, ((φ x : ℤ) : ℝ) ∂μ.tilted (fun x => ∑ c, K c * ((χ c x : ℤ) : ℝ)) ≤
      ∫ x, (((ψ * φ) x : ℤ) : ℝ) ∂μ.tilted (fun x => ∑ c, K c * ((χ c x : ℤ) : ℝ)) := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  have : NeZero μ := ⟨hμ⟩
  have hZ : 0 < ∫ x, exp (∑ c, K c * ((χ c x : ℤ) : ℝ)) ∂μ := integral_exp_pos (by
    simpa using integrable_character_mul_exp (μ := μ) (ψ := 1) measurable_const hχ K)
  have h := integral_duplicated_nonneg (μ := μ) hψ hφ hχ (K := K) (K' := K)
    (fun c => (abs_of_nonneg (hK c)).le) (ε := -1) (by simp)
  rw [integral_tilted_character, integral_tilted_character, integral_tilted_character,
    div_mul_div_comm, div_le_div_iff₀ (mul_pos hZ hZ) hZ]
  nlinarith [mul_le_mul_of_nonneg_right (show
    (∫ x, ((ψ x : ℤ) : ℝ) * exp (∑ c, K c * ((χ c x : ℤ) : ℝ)) ∂μ) *
      (∫ x, ((φ x : ℤ) : ℝ) * exp (∑ c, K c * ((χ c x : ℤ) : ℝ)) ∂μ) ≤
    (∫ x, (((ψ * φ) x : ℤ) : ℝ) * exp (∑ c, K c * ((χ c x : ℤ) : ℝ)) ∂μ) *
      ∫ x, exp (∑ c, K c * ((χ c x : ℤ) : ℝ)) ∂μ by linarith) hZ.le]

/-- **A bond is at least as correlated as if it were alone**: with nonnegative couplings, the mean
of the character `χ c` of a bond is at least `tanh (K c)`, unless that character is trivial. -/
theorem tanh_le_integral_tilted_character [MeasurableMul₂ Ω] [NeZero μ] (hχ : ∀ c, Measurable (χ c))
    (hK : ∀ c, 0 ≤ K c) {c : κ} (hc : χ c ≠ 1) :
    tanh (K c) ≤ ∫ x, ((χ c x : ℤ) : ℝ) ∂μ.tilted (fun x => ∑ c, K c * ((χ c x : ℤ) : ℝ)) := by
  classical
  have h := (le_abs_self _).trans <| abs_integral_tilted_character_le (μ := μ) (χ := χ)
    (K := K) (K' := Pi.single c (K c)) (hχ c) hχ fun d => by
      rcases eq_or_ne d c with rfl | hd
      · rw [Pi.single_eq_same, abs_of_nonneg (hK d)]
      · rw [Pi.single_eq_of_ne hd, abs_zero]; exact hK d
  refine le_trans (le_of_eq ?_) h
  have hsum : ∀ x, ∑ d, (Pi.single c (K c) : κ → ℝ) d * ((χ d x : ℤ) : ℝ) =
      K c * ((χ c x : ℤ) : ℝ) := fun x => by
    rw [Fintype.sum_eq_single c fun d hd => by rw [Pi.single_eq_of_ne hd, zero_mul],
      Pi.single_eq_same]
  have h0 : ∫ x, ((χ c x : ℤ) : ℝ) ∂μ = 0 := by
    obtain ⟨g, hg⟩ := not_forall.1 fun h => hc (MonoidHom.ext h)
    exact integral_eq_zero_of_mul_left_eq_neg (g := g) fun x => by
      simp [map_mul, (Int.units_eq_one_or (χ c g)).resolve_left hg]
  have hint : Integrable (fun x => ((χ c x : ℤ) : ℝ)) μ :=
    .of_bound (measurable_intCast_comp (hχ c)).aestronglyMeasurable 1 (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_unit_intCast])
  have hexp : ∀ x, exp (K c * ((χ c x : ℤ) : ℝ)) =
      cosh (K c) + sinh (K c) * ((χ c x : ℤ) : ℝ) ∧
      ((χ c x : ℤ) : ℝ) * exp (K c * ((χ c x : ℤ) : ℝ)) =
        sinh (K c) + cosh (K c) * ((χ c x : ℤ) : ℝ) := fun x => by
    rcases Int.units_cast_eq_one_or (R := ℝ) (χ c x) with h | h <;> rw [h]
    · simp [cosh_add_sinh, sinh_add_cosh]
    · constructor
      · rw [mul_neg_one, mul_neg_one, ← sub_eq_add_neg, cosh_sub_sinh]
      · rw [mul_neg_one, mul_neg_one, neg_one_mul, ← sub_eq_add_neg, sinh_sub_cosh]
  rw [integral_tilted_character]
  simp only [hsum]
  rw [integral_congr_ae (.of_forall fun x => (hexp x).2),
    integral_congr_ae (.of_forall fun x => (hexp x).1),
    integral_add (integrable_const _) (hint.const_mul _),
    integral_add (integrable_const _) (hint.const_mul _), integral_const_mul, integral_const_mul,
    h0, mul_zero, mul_zero, add_zero, add_zero, integral_const, integral_const, smul_eq_mul,
    smul_eq_mul, mul_div_mul_left _ _ measureReal_univ_ne_zero,
    tanh_eq_sinh_div_cosh]

/-- The second Griffiths inequality for finitely many characters: the product of their means is at
most the mean of their product. -/
theorem prod_integral_tilted_character_le [MeasurableMul₂ Ω] [NeZero μ] {ι : Type*}
    {ψ : ι → Ω →* ℤˣ} (s : Finset ι) (hψ : ∀ i, Measurable (ψ i)) (hχ : ∀ c, Measurable (χ c))
    (hK : ∀ c, 0 ≤ K c) :
    ∏ i ∈ s, ∫ x, ((ψ i x : ℤ) : ℝ) ∂μ.tilted (fun x => ∑ c, K c * ((χ c x : ℤ) : ℝ)) ≤
      ∫ x, (((∏ i ∈ s, ψ i) x : ℤ) : ℝ)
        ∂μ.tilted (fun x => ∑ c, K c * ((χ c x : ℤ) : ℝ)) := by
  have hZ : Integrable (fun x => exp (∑ c, K c * ((χ c x : ℤ) : ℝ))) μ := by
    simpa using integrable_character_mul_exp (μ := μ) (ψ := 1) measurable_const hχ K
  have := isProbabilityMeasure_tilted hZ
  have h0 (φ : Ω →* ℤˣ) (hφ : Measurable φ) :
      0 ≤ ∫ x, ((φ x : ℤ) : ℝ) ∂μ.tilted (fun x => ∑ c, K c * ((χ c x : ℤ) : ℝ)) := by
    rw [integral_tilted_character]
    exact div_nonneg (integral_character_mul_exp_nonneg hφ hχ hK)
      (integral_nonneg fun _ => (exp_pos _).le)
  have hprod (t : Finset ι) : Measurable (∏ i ∈ t, ψ i : Ω →* ℤˣ) := by
    have h : ⇑(∏ i ∈ t, ψ i) = fun x => ∏ i ∈ t, ψ i x := by
      ext1 x
      simp
    rw [h]
    exact Finset.measurable_prod t fun i _ => hψ i
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (mul_le_mul_of_nonneg_left ih (h0 _ (hψ i))).trans
      (integral_tilted_character_mul_le (hψ i) (hprod t) hχ hK)

end MeasureTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpDeriv
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianTanhLargeMean
public import LeanMachineLearning.ForMathlib.Probability.Moments.RandomWeightedSum
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalConvexity
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.MaxMagnetization

/-!
# The free energy of the Hopfield model as a function of the field

For the Hopfield model with first pattern identically one, let
`p_N(h) = N⁻¹ 𝔼 log ∑ σ, exp (-H_h(σ))`.

* `SpinGlasses.hasDerivAt_hopfield_freeEnergy`: the derivative of `p_N` in `h` is the mean
  magnetization along the first pattern, which lies in `[-1, 1]`.
* `SpinGlasses.le_hopfield_freeEnergy`, `SpinGlasses.hopfield_freeEnergy_le`: `p_N(h) - h` is close
  to `(β / 2) (1 + (M - 1) / N)` when `h` and `N` are large. The configuration `σ = 1` gives the
  lower bound. The upper bound compares `‖m(σ)‖²` with `‖m(1)‖²`: the difference `m(σ) - m(1)` is a
  sum of rows over the `n` negative spins, and its squared norm is at most a constant times `n / N`,
  by the bound of the operator norm of the pattern matrix. This error costs less than the field
  energy `2 h n`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace SpinGlasses

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype ι] [Fintype κ]

/-- For a pattern matrix whose column `k₀` is identically one, the derivative of `log Z / N` in the
uniform field is the Gibbs average of the magnetization along this column. -/
theorem hasDerivAt_log_sum_exp_neg_hopfieldHamiltonian [DecidableEq ι] (k₀ : κ) (η : ι → κ → ℤˣ)
    (hη : ∀ i, η i k₀ = 1) (β h : ℝ) :
    HasDerivAt (fun h => (Fintype.card ι : ℝ)⁻¹ * Real.log (∑ σ : ι → ℤˣ,
        Real.exp (-hopfieldHamiltonian β (fun _ => h) η σ)))
      (∫ σ, hopfieldMagnetization η σ k₀ ∂(Measure.count.tilted fun σ : ι → ℤˣ =>
        -hopfieldHamiltonian β (fun _ => h) η σ)) h := by
  have hH (t : ℝ) (σ : ι → ℤˣ) : -hopfieldHamiltonian β (fun _ => t) η σ =
      β / (2 * Fintype.card ι) * ∑ k, (∑ i, ((η i k : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)) ^ 2 +
        t * ∑ i, ((σ i : ℤ) : ℝ) := by
    rw [hopfieldHamiltonian_def, Finset.mul_sum (a := t)]
    ring
  have hmag (σ : ι → ℤˣ) : hopfieldMagnetization η σ k₀ =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ) := by
    simp [hopfieldMagnetization_def, hη]
  simp only [hH, integral_count_tilted_smul, hmag]
  refine ((hasDerivAt_log_sum_exp_add_mul _ _ h).const_mul _).congr_deriv ?_
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_eq_mul]
  ring

omit [Fintype κ] in
/-- The Gibbs average of the magnetization along a column of ones is at most one in absolute
value. -/
theorem abs_integral_hopfieldMagnetization_le_one (k₀ : κ) (η : ι → κ → ℤˣ) (f : (ι → ℤˣ) → ℝ)
    (hη : ∀ i, η i k₀ = 1) :
    |∫ σ, hopfieldMagnetization η σ k₀ ∂(Measure.count.tilted f)| ≤ 1 := by
  refine abs_integral_count_tilted_le_of_forall _ _ fun σ => ?_
  have hmag : hopfieldMagnetization η σ k₀ = (Fintype.card ι : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ) := by
    simp [hopfieldMagnetization_def, hη]
  rw [hmag, abs_mul, abs_of_nonneg (by positivity)]
  have h1 : |∑ i, ((σ i : ℤ) : ℝ)| ≤ Fintype.card ι := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    simp [abs_unit_intCast]
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans inv_mul_le_one

/-- **The derivative of the free energy in the field is the mean magnetization** along the first
pattern. Only the measurability of the free entries is used. -/
theorem hasDerivAt_hopfield_freeEnergy [DecidableEq ι] (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}
    (hpiv : ∀ i ω, ζ (i, k₀) ω = 1) (hm : ∀ q : {p : ι × κ // p.2 ≠ k₀}, AEMeasurable (ζ q.val) P)
    (β h : ℝ) :
    HasDerivAt (fun h => (Fintype.card ι : ℝ)⁻¹ * ∫ ω, Real.log (∑ σ : ι → ℤˣ,
        Real.exp (-hopfieldHamiltonian β (fun _ => h) (fun i k => ζ (i, k) ω) σ)) ∂P)
      (∫ ω, ∫ σ, hopfieldMagnetization (fun i k => ζ (i, k) ω) σ k₀
        ∂(Measure.count.tilted fun σ : ι → ℤˣ =>
          -hopfieldHamiltonian β (fun _ => h) (fun i k => ζ (i, k) ω) σ) ∂P) h := by
  simp only [← integral_const_mul]
  have hint (Φ : (ι × κ → ℤˣ) → ℝ) : Integrable (fun ω => Φ fun p => ζ p ω) P :=
    integrable_comp_pivot_array k₀ hpiv hm Φ
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => 1)
    (F' := fun t ω => ∫ σ, hopfieldMagnetization (fun i k => ζ (i, k) ω) σ k₀
      ∂(Measure.count.tilted fun σ : ι → ℤˣ =>
        -hopfieldHamiltonian β (fun _ => t) (fun i k => ζ (i, k) ω) σ)) Filter.univ_mem
    (Filter.Eventually.of_forall fun t => (hint fun a => (Fintype.card ι : ℝ)⁻¹ * Real.log
      (∑ σ : ι → ℤˣ, Real.exp (-hopfieldHamiltonian β (fun _ => t) (fun i k => a (i, k)) σ))).1)
    (hint fun a => (Fintype.card ι : ℝ)⁻¹ * Real.log
      (∑ σ : ι → ℤˣ, Real.exp (-hopfieldHamiltonian β (fun _ => h) (fun i k => a (i, k)) σ)))
    (hint fun a => ∫ σ, hopfieldMagnetization (fun i k => a (i, k)) σ k₀
      ∂(Measure.count.tilted fun σ : ι → ℤˣ =>
        -hopfieldHamiltonian β (fun _ => h) (fun i k => a (i, k)) σ)).1
    (Filter.Eventually.of_forall fun ω t _ => ?_) (integrable_const _)
    (Filter.Eventually.of_forall fun ω t _ => ?_)).2
  · exact abs_integral_hopfieldMagnetization_le_one k₀ _ _ fun i => hpiv i ω
  · exact hasDerivAt_log_sum_exp_neg_hopfieldHamiltonian k₀ _ (fun i => hpiv i ω) β t

/-- The magnetization of any configuration compared with the one of `σ = 1`, when the rows satisfy
`∑ i, ⟪η i, v⟫² ≤ 1281 N ‖v‖²`. -/
theorem norm_sq_hopfieldMagnetization_le_add (η : ι → κ → ℤˣ) (σ : ι → ℤˣ)
    (hN : 0 < Fintype.card ι) {ε A : ℝ} (hε : 0 < ε) (hA : 0 ≤ A)
    (hrow : ∀ v : EuclideanSpace ℝ κ,
      ∑ i, ⟪(WithLp.toLp 2 fun k => ((η i k : ℤ) : ℝ) : EuclideanSpace ℝ κ), v⟫ ^ 2 ≤
        (A * Fintype.card ι) * ‖v‖ ^ 2) :
    ‖hopfieldMagnetization η σ‖ ^ 2 ≤ (1 + ε) * ‖hopfieldMagnetization η 1‖ ^ 2 +
      (1 + ε⁻¹) * (2 * A * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, (1 - ((σ i : ℤ) : ℝ)))) := by
  have hNr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  have hdiff : hopfieldMagnetization η σ - hopfieldMagnetization η 1 =
      ∑ i, ((Fintype.card ι : ℝ)⁻¹ * (((σ i : ℤ) : ℝ) - 1)) •
        (WithLp.toLp 2 fun k => ((η i k : ℤ) : ℝ) : EuclideanSpace ℝ κ) := by
    simp only [hopfieldMagnetization_def, ← Finset.sum_sub_distrib, ← sub_smul,
      Finset.smul_sum, smul_smul, Pi.one_apply, Units.val_one, Int.cast_one, mul_sub, mul_one]
  have hc : ∑ i, ((Fintype.card ι : ℝ)⁻¹ * (((σ i : ℤ) : ℝ) - 1)) ^ 2 ≤
      2 * ((Fintype.card ι : ℝ)⁻¹) ^ 2 * ∑ i, (1 - ((σ i : ℤ) : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => le_of_eq ?_
    have := Int.units_cast_sq (R := ℝ) (σ i)
    linear_combination ((Fintype.card ι : ℝ)⁻¹) ^ 2 * this
  have h1 := norm_sum_smul_sq_le_of_sum_sq_inner_le _ _ (by positivity) hc hrow
  rw [← hdiff] at h1
  set a := hopfieldMagnetization η 1
  set b := hopfieldMagnetization η σ
  have h2 : ‖b‖ ≤ ‖a‖ + ‖b - a‖ := norm_le_norm_add_norm_sub' b a
  have h3 : ‖b‖ ^ 2 ≤ (1 + ε) * ‖a‖ ^ 2 + (1 + ε⁻¹) * ‖b - a‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
    have h4 : (1 + ε) * ‖a‖ ^ 2 + (1 + ε⁻¹) * ‖b - a‖ ^ 2 - (‖a‖ + ‖b - a‖) ^ 2 =
        ε⁻¹ * (ε * ‖a‖ - ‖b - a‖) ^ 2 := by
      field_simp
      ring
    linarith [mul_nonneg (inv_nonneg.2 hε.le) (sq_nonneg (ε * ‖a‖ - ‖b - a‖))]
  refine h3.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h1.trans_eq ?_) (by positivity)))
  field_simp

/-- **Upper bound of the pressure on the good event.** If the rows satisfy
`∑ i, ⟪η i, v⟫² ≤ A N ‖v‖²` and `c = β A (1 + ε⁻¹)`, then
`N⁻¹ log Z ≤ (1 + ε) (β / 2) ‖m(1)‖² + h + exp (-2 (h - c))`. -/
theorem inv_mul_log_sum_exp_neg_hopfieldHamiltonian_le [DecidableEq ι] (η : ι → κ → ℤˣ)
    (hN : 0 < Fintype.card ι) {β ε A : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε) (hA : 0 ≤ A)
    (hrow : ∀ v : EuclideanSpace ℝ κ,
      ∑ i, ⟪(WithLp.toLp 2 fun k => ((η i k : ℤ) : ℝ) : EuclideanSpace ℝ κ), v⟫ ^ 2 ≤
        (A * Fintype.card ι) * ‖v‖ ^ 2) (h : ℝ) :
    (Fintype.card ι : ℝ)⁻¹ * Real.log (∑ σ : ι → ℤˣ,
        Real.exp (-hopfieldHamiltonian β (fun _ => h) η σ)) ≤
      (1 + ε) * (β / 2 * ‖hopfieldMagnetization η 1‖ ^ 2) + h +
        Real.exp (-2 * (h - β * A * (1 + ε⁻¹))) := by
  have hNr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  set c := β * A * (1 + ε⁻¹) with hc
  set I := (1 + ε) * (β / 2 * ‖hopfieldMagnetization η 1‖ ^ 2) with hI
  have hE (σ : ι → ℤˣ) : -hopfieldHamiltonian β (fun _ => h) η σ ≤
      Fintype.card ι * (I + c) + ∑ i, ((σ i : ℤ) : ℝ) * (h - c) := by
    have h1 := norm_sq_hopfieldMagnetization_le_add η σ hN hε hA hrow
    rw [neg_hopfieldHamiltonian_eq_magnetization _ _ _ _ hN, ← hopfieldMagnetization_def,
      ← Finset.mul_sum, ← Finset.sum_mul]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ β * Fintype.card ι / 2)
    refine (add_le_add_left h2 _).trans (le_of_eq ?_)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hI, hc]
    field_simp
    ring
  have hZ : ∑ σ : ι → ℤˣ, Real.exp (-hopfieldHamiltonian β (fun _ => h) η σ) ≤
      Real.exp (Fintype.card ι * (I + c)) * (2 * Real.cosh (h - c)) ^ Fintype.card ι := by
    refine (Finset.sum_le_sum fun σ _ => Real.exp_le_exp.2 (hE σ)).trans (le_of_eq ?_)
    simp only [Real.exp_add, ← Finset.mul_sum]
    rw [Real.sum_exp_sum_units_mul_eq_prod, Finset.prod_const, Finset.card_univ]
  have hcosh := Real.cosh_pos (h - c)
  have h3 := Real.log_le_log (Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty) hZ
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow,
    Real.log_mul two_ne_zero hcosh.ne'] at h3
  have h4 := (Real.log_cosh_mem_Icc (h - c)).2
  rw [inv_mul_le_iff₀ hNr]
  refine h3.trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith) hNr.le

/-- **Lower bound of the pressure**, by the configuration `σ = 1`:
`(β / 2) ‖m(1)‖² + h ≤ N⁻¹ log Z`. -/
theorem le_inv_mul_log_sum_exp_neg_hopfieldHamiltonian [DecidableEq ι] (η : ι → κ → ℤˣ)
    (hN : 0 < Fintype.card ι) (β h : ℝ) :
    β / 2 * ‖hopfieldMagnetization η 1‖ ^ 2 + h ≤ (Fintype.card ι : ℝ)⁻¹ *
      Real.log (∑ σ : ι → ℤˣ, Real.exp (-hopfieldHamiltonian β (fun _ => h) η σ)) := by
  have hNr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  rw [le_inv_mul_iff₀ hNr, Real.le_log_iff_exp_le
    (Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty)]
  refine le_trans (le_of_eq (congrArg Real.exp ?_)) (Finset.single_le_sum
    (f := fun σ => Real.exp (-hopfieldHamiltonian β (fun _ => h) η σ))
    (fun σ _ => (Real.exp_pos _).le) (Finset.mem_univ 1))
  rw [neg_hopfieldHamiltonian_eq_magnetization _ _ _ _ hN, ← hopfieldMagnetization_def]
  simp only [Pi.one_apply, Units.val_one, Int.cast_one, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

/-- **The crude upper bound of the pressure**: `N⁻¹ log Z ≤ log 2 + β M / 2 + h` for `h ≥ 0`. -/
theorem inv_mul_log_sum_exp_neg_hopfieldHamiltonian_le_card [DecidableEq ι] (η : ι → κ → ℤˣ)
    (hN : 0 < Fintype.card ι) {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h) :
    (Fintype.card ι : ℝ)⁻¹ * Real.log (∑ σ : ι → ℤˣ,
        Real.exp (-hopfieldHamiltonian β (fun _ => h) η σ)) ≤
      Real.log 2 + β * Fintype.card κ / 2 + h := by
  have hNr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  have hE (σ : ι → ℤˣ) : -hopfieldHamiltonian β (fun _ => h) η σ ≤
      Fintype.card ι * (β * Fintype.card κ / 2 + h) := by
    rw [neg_hopfieldHamiltonian_eq_magnetization _ _ _ _ hN, ← hopfieldMagnetization_def,
      ← Finset.mul_sum]
    have h1 := norm_sq_hopfieldMagnetization_le η σ
    have h2 : ∑ i, ((σ i : ℤ) : ℝ) ≤ Fintype.card ι := by
      refine (Finset.sum_le_sum fun i _ => (le_abs_self _).trans (abs_unit_intCast _).le).trans ?_
      simp
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ β * Fintype.card ι / 2)
    have h4 := mul_le_mul_of_nonneg_left h2 hh
    linarith
  have hZ : ∑ σ : ι → ℤˣ, Real.exp (-hopfieldHamiltonian β (fun _ => h) η σ) ≤
      2 ^ Fintype.card ι * Real.exp (Fintype.card ι * (β * Fintype.card κ / 2 + h)) := by
    refine (Finset.sum_le_sum fun σ _ => Real.exp_le_exp.2 (hE σ)).trans (le_of_eq ?_)
    simp [Fintype.card_units_int]
  have h3 := Real.log_le_log (Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty) hZ
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at h3
  rw [inv_mul_le_iff₀ hNr]
  linarith

/-- **The mean energy of the first pattern**: `E ‖m(1)‖² = 1 + (M - 1) / N` when the first pattern
is identically one and the other entries are independent uniform signs. -/
theorem integral_norm_sq_hopfieldMagnetization_one (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}
    (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (hN : 0 < Fintype.card ι) :
    ∫ ω, ‖hopfieldMagnetization (fun i k => ζ (i, k) ω) 1‖ ^ 2 ∂P =
      1 + ((Fintype.card κ : ℝ) - 1) / Fintype.card ι := by
  classical
  have hNr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  have hcoord (ω : Ω) : ‖hopfieldMagnetization (fun i k => ζ (i, k) ω) 1‖ ^ 2 =
      ∑ k, (∑ i, (Fintype.card ι : ℝ)⁻¹ * ((ζ (i, k) ω : ℤ) : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [hopfieldMagnetization_def, Finset.mul_sum]
  have hk {k : κ} (hk : k ≠ k₀) :
      ∫ ω, (∑ i, (Fintype.card ι : ℝ)⁻¹ * ((ζ (i, k) ω : ℤ) : ℝ)) ^ 2 ∂P =
        (Fintype.card ι : ℝ)⁻¹ := by
    have hcast : Measurable fun u : ℤˣ => ((u : ℤ) : ℝ) := measurable_of_finite _
    have hL (i : ι) := hlaw ⟨(i, k), hk⟩
    have hmean (i : ι) : ∫ ω, ((ζ (i, k) ω : ℤ) : ℝ) ∂P = 0 :=
      ((hL i).integral_comp hcast.aestronglyMeasurable).trans integral_cast_units_uniform
    have hmem (i : ι) : MemLp (fun ω => ((ζ (i, k) ω : ℤ) : ℝ)) 2 P :=
      MemLp.of_bound (hcast.comp_aemeasurable (hL i).aemeasurable).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω => (abs_unit_intCast _).le)
    have hvar (i : ι) : Var[fun ω => ((ζ (i, k) ω : ℤ) : ℝ); P] = 1 := by
      rw [variance_eq_sub (hmem i), hmean i]
      simp
    have hpair : Pairwise fun i j => IndepFun (fun ω => ((ζ (i, k) ω : ℤ) : ℝ))
        (fun ω => ((ζ (j, k) ω : ℤ) : ℝ)) P := fun i j hij =>
      (hind.indepFun (i := ⟨(i, k), hk⟩) (j := ⟨(j, k), hk⟩) (by simpa using hij)).comp hcast hcast
    rw [integral_sq_sum_mul_eq hpair hmem]
    simp only [hvar, hmean, mul_one, mul_zero, Finset.sum_const_zero, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  have hint (k : κ) : Integrable (fun ω =>
      (∑ i, (Fintype.card ι : ℝ)⁻¹ * ((ζ (i, k) ω : ℤ) : ℝ)) ^ 2) P :=
    integrable_comp_pivot_array k₀ hpiv (fun q => (hlaw q).aemeasurable)
      fun a : ι × κ → ℤˣ => (∑ i, (Fintype.card ι : ℝ)⁻¹ * ((a (i, k) : ℤ) : ℝ)) ^ 2
  simp only [hcoord]
  rw [integral_finsetSum _ fun k _ => hint k, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
    Finset.sum_congr rfl fun k hk' => hk (Finset.ne_of_mem_erase hk')]
  have h1 : (Fintype.card ι : ℝ) * (Fintype.card ι : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hNr.ne'
  simp [hpiv, h1, Finset.card_erase_of_mem, Nat.cast_sub (Fintype.card_pos_iff.2 ⟨k₀⟩),
    div_eq_mul_inv]

/-- **Lower bound of the free energy in a field**: `(β / 2) (1 + (M - 1) / N) + h ≤ p_N(h)`. -/
theorem le_hopfield_freeEnergy [DecidableEq ι] (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}
    (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (hN : 0 < Fintype.card ι) (β h : ℝ) :
    β / 2 * (1 + ((Fintype.card κ : ℝ) - 1) / Fintype.card ι) + h ≤
      (Fintype.card ι : ℝ)⁻¹ * ∫ ω, Real.log (∑ σ : ι → ℤˣ,
        Real.exp (-hopfieldHamiltonian β (fun _ => h) (fun i k => ζ (i, k) ω) σ)) ∂P := by
  have hint (Φ : (ι × κ → ℤˣ) → ℝ) : Integrable (fun ω => Φ fun p => ζ p ω) P :=
    integrable_comp_pivot_array k₀ hpiv (fun q => (hlaw q).aemeasurable) Φ
  have h1 : Integrable (fun ω => β / 2 * ‖hopfieldMagnetization (fun i k => ζ (i, k) ω) 1‖ ^ 2) P :=
    hint fun a => β / 2 * ‖hopfieldMagnetization (fun i k => a (i, k)) 1‖ ^ 2
  have h2 : ∫ ω, (β / 2 * ‖hopfieldMagnetization (fun i k => ζ (i, k) ω) 1‖ ^ 2 + h) ∂P =
      β / 2 * (1 + ((Fintype.card κ : ℝ) - 1) / Fintype.card ι) + h := by
    rw [integral_add h1 (integrable_const _), integral_const_mul,
      integral_norm_sq_hopfieldMagnetization_one k₀ hpiv hind hlaw hN]
    simp
  rw [← h2, ← integral_const_mul]
  exact integral_mono (h1.add (integrable_const _))
    (hint fun a => (Fintype.card ι : ℝ)⁻¹ * Real.log (∑ σ : ι → ℤˣ,
      Real.exp (-hopfieldHamiltonian β (fun _ => h) (fun i k => a (i, k)) σ)))
    fun ω => le_inv_mul_log_sum_exp_neg_hopfieldHamiltonian _ hN β h

/-- **Upper bound of the pressure on both events.** The bound of
`inv_mul_log_sum_exp_neg_hopfieldHamiltonian_le` with `A = 1281` holds unless the centered matrix of
the patterns has operator norm more than `1280 N`; in this case the crude bound holds. -/
theorem inv_mul_log_sum_exp_neg_hopfieldHamiltonian_le_add_indicator [DecidableEq ι]
    (η : ι → κ → ℤˣ) (hN : 0 < Fintype.card ι) {β ε h : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε)
    (hh : 0 ≤ h) :
    (Fintype.card ι : ℝ)⁻¹ * Real.log (∑ σ : ι → ℤˣ,
        Real.exp (-hopfieldHamiltonian β (fun _ => h) η σ)) ≤
      (1 + ε) * (β / 2 * ‖hopfieldMagnetization η 1‖ ^ 2) + h +
        Real.exp (-2 * (h - β * 1281 * (1 + ε⁻¹))) +
        {η : ι → κ → ℤˣ | 1280 * (Fintype.card ι : ℝ) < ‖∑ i,
          ((innerSL ℝ (WithLp.toLp 2 fun k => ((η i k : ℤ) : ℝ) :
            EuclideanSpace ℝ κ)).smulRight
            (WithLp.toLp 2 fun k => ((η i k : ℤ) : ℝ) : EuclideanSpace ℝ κ) -
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ κ))‖}.indicator
          (fun _ => Real.log 2 + β * Fintype.card κ / 2) η := by
  rw [Set.indicator_apply]
  split_ifs with hω
  · have h1 := inv_mul_log_sum_exp_neg_hopfieldHamiltonian_le_card η hN hβ hh
    have h2 : 0 ≤ (1 + ε) * (β / 2 * ‖hopfieldMagnetization η 1‖ ^ 2) := by positivity
    have h3 := (Real.exp_pos (-2 * (h - β * 1281 * (1 + ε⁻¹)))).le
    linarith
  · rw [add_zero]
    refine inv_mul_log_sum_exp_neg_hopfieldHamiltonian_le _ hN hβ hε (by norm_num) (fun v => ?_) h
    have h1 := sum_sq_inner_le_of_norm_sum_rankOne_sub_id_le
      (fun i => (WithLp.toLp 2 fun k => ((η i k : ℤ) : ℝ) : EuclideanSpace ℝ κ))
      Finset.univ (not_lt.1 hω) v
    rw [Finset.card_univ] at h1
    linarith

/-- **Upper bound of the free energy in a field**, uniform in `N ≥ M`: for every `ε > 0`,
`p_N(h) ≤ (1 + ε) (β / 2) (1 + (M - 1) / N) + h + exp (-2 (h - c_ε)) + 4 (log 2 + β M / 2) e^{-6 N}`
with `c_ε = 1281 β (1 + ε⁻¹)`. -/
theorem hopfield_freeEnergy_le [DecidableEq ι] (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}
    (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (hN : 0 < Fintype.card ι) (hload : Fintype.card κ ≤ Fintype.card ι) {β ε h : ℝ} (hβ : 0 ≤ β)
    (hε : 0 < ε) (hh : 0 ≤ h) :
    (Fintype.card ι : ℝ)⁻¹ * ∫ ω, Real.log (∑ σ : ι → ℤˣ,
        Real.exp (-hopfieldHamiltonian β (fun _ => h) (fun i k => ζ (i, k) ω) σ)) ∂P ≤
      (1 + ε) * (β / 2 * (1 + ((Fintype.card κ : ℝ) - 1) / Fintype.card ι)) + h +
        Real.exp (-2 * (h - β * 1281 * (1 + ε⁻¹))) +
        (Real.log 2 + β * Fintype.card κ / 2) * (4 * Real.exp (-(6 * Fintype.card ι))) := by
  have hm : ∀ q : {p : ι × κ // p.2 ≠ k₀}, AEMeasurable (ζ q.val) P :=
    fun q => (hlaw q).aemeasurable
  have hint (Φ : (ι × κ → ℤˣ) → ℝ) : Integrable (fun ω => Φ fun p => ζ p ω) P :=
    integrable_comp_pivot_array k₀ hpiv hm Φ
  set S : Set (ι → κ → ℤˣ) := {η | 1280 * (Fintype.card ι : ℝ) < ‖∑ i,
    ((innerSL ℝ (WithLp.toLp 2 fun k => ((η i k : ℤ) : ℝ) : EuclideanSpace ℝ κ)).smulRight
      (WithLp.toLp 2 fun k => ((η i k : ℤ) : ℝ) : EuclideanSpace ℝ κ) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ κ))‖}
  have hS : NullMeasurableSet {ω | (fun i k => ζ (i, k) ω) ∈ S} P :=
    (aemeasurable_pivot_array k₀ hpiv hm).nullMeasurableSet_preimage
      (Set.toFinite {a : ι × κ → ℤˣ | (fun i k => a (i, k)) ∈ S}).measurableSet
  have hSle : P.real {ω | (fun i k => ζ (i, k) ω) ∈ S} ≤ 4 * Real.exp (-(6 * Fintype.card ι)) := by
    have hM : (Fintype.card κ : ℝ) ≤ Fintype.card ι * (1 : ℝ) ^ 2 := by
      simpa using (Nat.cast_le (α := ℝ)).2 hload
    have h1 := measureReal_opNorm_sum_rankOne_sub_id_gt_le_of_load k₀ hpiv
      hind hlaw zero_lt_one le_rfl hM
    rwa [mul_one, one_pow, mul_one] at h1
  have hb0 : 0 ≤ Real.log 2 + β * Fintype.card κ / 2 := by
    have := Real.log_nonneg one_le_two
    positivity
  set b := Real.log 2 + β * Fintype.card κ / 2
  set e := Real.exp (-2 * (h - β * 1281 * (1 + ε⁻¹)))
  have hI : Integrable (fun ω => (1 + ε) *
      (β / 2 * ‖hopfieldMagnetization (fun i k => ζ (i, k) ω) 1‖ ^ 2) + h + e) P :=
    hint fun a => (1 + ε) * (β / 2 * ‖hopfieldMagnetization (fun i k => a (i, k)) 1‖ ^ 2) + h + e
  have hI' : Integrable (fun ω => (1 + ε) *
      (β / 2 * ‖hopfieldMagnetization (fun i k => ζ (i, k) ω) 1‖ ^ 2)) P :=
    hint fun a => (1 + ε) * (β / 2 * ‖hopfieldMagnetization (fun i k => a (i, k)) 1‖ ^ 2)
  have hJ : Integrable ({ω | (fun i k => ζ (i, k) ω) ∈ S}.indicator fun _ => b) P :=
    (integrable_const b).indicator₀ hS
  rw [← integral_const_mul]
  refine (integral_mono (hint fun a => (Fintype.card ι : ℝ)⁻¹ * Real.log (∑ σ : ι → ℤˣ,
    Real.exp (-hopfieldHamiltonian β (fun _ => h) (fun i k => a (i, k)) σ))) (hI.add hJ)
    fun ω => inv_mul_log_sum_exp_neg_hopfieldHamiltonian_le_add_indicator _ hN hβ hε hh).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hI hJ, integral_indicator₀ hS]
  simp only [add_assoc _ h e]
  rw [integral_add hI' (integrable_const _), integral_const_mul, integral_const_mul,
    integral_norm_sq_hopfieldMagnetization_one k₀ hpiv hind hlaw hN]
  simp only [integral_const, probReal_univ, one_mul, measureReal_restrict_apply_univ, smul_eq_mul]
  rw [mul_comm (P.real _)]
  gcongr

end SpinGlasses

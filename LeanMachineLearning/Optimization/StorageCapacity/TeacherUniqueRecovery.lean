/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SparseSubsetSum
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiNeg
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TwoRoundUnionBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.UnionBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelVersionSpace
import LeanMachineLearning.Optimization.NTK.ReLU.HalfSpaceAgreement
import LeanMachineLearning.SpinGlasses.Basic
import TauCeti.InformationTheory.Hamming.Ball
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Exact recovery of a perceptron teacher with weights `±1`

A teacher has `n` weights `±1`. We see the labels `±1` that it gives to `m` examples with Gaussian
inputs. If `m / n` tends to a number `a > 5 / 4`, then with probability tending to `1` the teacher
is the only weight vector `±1` that gives these labels.

The proof has two parts.

* A weight vector that differs from the teacher in `k` places gives the label of the teacher to one
  example with probability at most `1 - (2 / π) √(k / n)`. For `k ≤ ε n` the union bound over all
  such weight vectors is at most `n exp (-c √n)`.
* For `k > ε n` this union bound is too large. We use `5 n / 4` examples first. They leave only
  `exp (o(n))` weight vectors by `ProbabilityTheory.tendsto_integral_log_card_sign_label_zero`, and
  the union bound over these works for the remaining examples.

The law of the examples does not change if the signs of some coordinates are changed. So the mean
logarithm of the number of remaining weight vectors is the same for every teacher, and the theorem
holds for every sequence of teachers.

## Main results

* `ProbabilityTheory.tendsto_measureReal_exists_ne_sign_label`: exact recovery.
* `ProbabilityTheory.measureReal_exists_sign_label_hammingDist_le`: weight vectors close to the
  teacher, for fixed `m` and `n`.
* `ProbabilityTheory.measureReal_exists_sign_label_lt_hammingDist`: weight vectors far from the
  teacher, for fixed `m` and `n`.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane, L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS 116 (2019), for the formula
  behind the number of weight vectors after the first round, and for the numerical value `1.249` of
  the threshold.
-/

public section

open MeasureTheory Real Set Filter
open scoped Topology

namespace ProbabilityTheory

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- The designs on which two weight vectors `±1` give the same labels form a measurable set. -/
theorem measurableSet_forall_sign_label_iff {κ : Type*} [Countable κ] (σ τ : ι → ℤˣ) :
    MeasurableSet {Φ : κ → ι → ℝ |
      ∀ k, 0 ≤ ∑ i, Φ k i * ((τ i : ℤ) : ℝ) ↔ 0 ≤ ∑ i, Φ k i * ((σ i : ℤ) : ℝ)} := by
  have h (ρ : ι → ℤˣ) (k : κ) :
      Measurable fun Φ : κ → ι → ℝ => 0 ≤ ∑ i, Φ k i * ((ρ i : ℤ) : ℝ) :=
    measurableSet_setOfPred.1 (measurableSet_le measurable_const (by fun_prop))
  exact measurableSet_setOfPred.2 (.forall fun k => (h τ k).iff (h σ k))

/-- Two weight vectors `±1` with the Hamming distance `h` have the same label on all of `m` Gaussian
examples with probability at most `exp (-(2 / π) √(h / n) m)`. -/
theorem measureReal_forall_sign_label_iff_le [Nonempty ι] (σ τ : ι → ℤˣ) :
    (Measure.pi fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1).real
      {Φ | ∀ k, 0 ≤ ∑ i, Φ k i * ((τ i : ℤ) : ℝ) ↔ 0 ≤ ∑ i, Φ k i * ((σ i : ℤ) : ℝ)} ≤
      exp (-(2 / π) * √(hammingDist σ τ / Fintype.card ι) * Fintype.card κ) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hd (s : ι → ℤˣ) : (fun i => ((s i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((s i : ℤ) : ℝ)) =
      Fintype.card ι := by
    simpa using SpinGlasses.units_dotProduct_eq_card_sub_two_mul s s
  have hu : (hammingDist σ τ / Fintype.card ι : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hammingDist_le_card_fintype) hn.le
  have h1 := measureReal_pi_gaussianReal_sign_iff (x := fun i => ((τ i : ℤ) : ℝ))
    (y := fun i => ((σ i : ℤ) : ℝ)) (by rwa [hd]) (by rwa [hd])
  simp only [hd, sqrt_mul_self hn.le] at h1
  rw [dotProduct_comm, SpinGlasses.units_dotProduct_eq_card_sub_two_mul] at h1
  have h2 : (Measure.pi fun _ : ι => gaussianReal 0 1).real
      {u | 0 ≤ (fun i => ((τ i : ℤ) : ℝ)) ⬝ᵥ u ↔ 0 ≤ (fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ u} ≤
        exp (-(2 / π) * √(hammingDist σ τ / Fintype.card ι)) := by
    have h3 := two_mul_sqrt_le_arccos (u := hammingDist σ τ / Fintype.card ι) (by positivity) hu
    have h4 := add_one_le_exp (-(2 / π) * √(hammingDist σ τ / Fintype.card ι))
    have h5 : (Fintype.card ι - 2 * ((Finset.univ.filter fun i => σ i ≠ τ i).card : ℝ)) /
        Fintype.card ι = 1 - 2 * (hammingDist σ τ / Fintype.card ι) := by
      rw [sub_div, div_self hn.ne', mul_div_assoc]
      rfl
    rw [h1, h5]
    have h6 := div_le_div_of_nonneg_right h3 pi_pos.le
    linarith [show 2 * √(hammingDist σ τ / Fintype.card ι) / π =
      2 / π * √(hammingDist σ τ / Fintype.card ι) by ring]
  have h3 : {Φ : κ → ι → ℝ | ∀ k, 0 ≤ ∑ i, Φ k i * ((τ i : ℤ) : ℝ) ↔
      0 ≤ ∑ i, Φ k i * ((σ i : ℤ) : ℝ)} = Set.pi univ fun _ =>
        {u | 0 ≤ (fun i => ((τ i : ℤ) : ℝ)) ⬝ᵥ u ↔ 0 ≤ (fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ u} := by
    ext Φ
    simp [dotProduct, mul_comm]
  rw [h3, mul_comm _ (Fintype.card κ : ℝ), exp_natCast_mul]
  simp only [measureReal_def, Measure.pi_pi, ENNReal.toReal_pow, Finset.prod_const,
    Finset.card_univ]
  exact pow_le_pow_left₀ measureReal_nonneg h2 _

/-- **No other weight vector close to the teacher.** Let there be at least `a n` examples. With high
probability no weight vector that differs from the teacher in at least one and at most `ε n` places
agrees with the teacher on all examples. -/
theorem measureReal_exists_sign_label_hammingDist_le [Nonempty ι] (σ : ι → ℤˣ) {a ε : ℝ}
    (ha : 0 < a) (hm : a * Fintype.card ι ≤ Fintype.card κ)
    (hε : ∀ u ∈ Ioc 0 ε, √u * (1 - log u) ≤ 2 / π * a / 2) :
    (Measure.pi fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1).real
      {Φ | ∃ τ, (τ ≠ σ ∧ (hammingDist σ τ : ℝ) ≤ ε * Fintype.card ι) ∧
        ∀ k, 0 ≤ ∑ i, Φ k i * ((τ i : ℤ) : ℝ) ↔ 0 ≤ ∑ i, Φ k i * ((σ i : ℤ) : ℝ)} ≤
      Fintype.card ι * exp (-(2 / π * a / 2) * √(Fintype.card ι)) := by
  classical
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine le_trans ?_ (sum_choose_mul_exp_neg_le (by positivity) hε (Fintype.card ι))
  have h1 : {Φ : κ → ι → ℝ | ∃ τ, (τ ≠ σ ∧ (hammingDist σ τ : ℝ) ≤ ε * Fintype.card ι) ∧
      ∀ k, 0 ≤ ∑ i, Φ k i * ((τ i : ℤ) : ℝ) ↔ 0 ≤ ∑ i, Φ k i * ((σ i : ℤ) : ℝ)} =
      ⋃ τ ∈ Finset.univ.filter fun τ : ι → ℤˣ =>
        τ ≠ σ ∧ (hammingDist σ τ : ℝ) ≤ ε * Fintype.card ι,
          {Φ | ∀ k, 0 ≤ ∑ i, Φ k i * ((τ i : ℤ) : ℝ) ↔ 0 ≤ ∑ i, Φ k i * ((σ i : ℤ) : ℝ)} := by
    ext Φ
    simp
  rw [h1]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have h2 (τ : ι → ℤˣ) : (Measure.pi fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1).real
      {Φ | ∀ k, 0 ≤ ∑ i, Φ k i * ((τ i : ℤ) : ℝ) ↔ 0 ≤ ∑ i, Φ k i * ((σ i : ℤ) : ℝ)} ≤
        exp (-(2 / π * a) * √(hammingDist σ τ * Fintype.card ι)) := by
    refine (measureReal_forall_sign_label_iff_le σ τ).trans (exp_le_exp.2 ?_)
    have h3 : √(hammingDist σ τ * Fintype.card ι : ℝ) =
        √(hammingDist σ τ / Fintype.card ι) * Fintype.card ι := by
      conv_rhs => rw [← sqrt_sq hn.le, ← sqrt_mul (by positivity), sqrt_sq hn.le]
      congr 1
      field_simp
    rw [h3]
    have h4 := mul_le_mul_of_nonneg_left hm
      (show 0 ≤ 2 / π * √(hammingDist σ τ / Fintype.card ι : ℝ) by positivity)
    linarith
  refine (Finset.sum_le_sum fun τ _ => h2 τ).trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.Icc 1 (Fintype.card ι)).filter
    fun k : ℕ => (k : ℝ) ≤ ε * Fintype.card ι) (g := hammingDist σ) fun τ hτ => ?_]
  · refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.sum_congr rfl fun τ hτ => by rw [(Finset.mem_filter.1 hτ).2], Finset.sum_const,
      nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    have h3 := TauCeti.card_filter_hammingDist_eq σ k
    rw [Fintype.card_units_int, Nat.add_one_sub_one, one_pow, mul_one] at h3
    rw [← h3]
    exact_mod_cast Finset.card_le_card fun τ hτ => by simpa using (Finset.mem_filter.1 hτ).2
  · obtain ⟨h3, h4⟩ := (Finset.mem_filter.1 hτ).2
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨?_, hammingDist_le_card_fintype⟩, h4⟩
    exact hammingDist_pos.2 h3.symm

/-- The number of weight vectors that agree with the teacher has the same law for every teacher,
because the law of the examples is invariant under changes of sign of the coordinates. Here this is
stated for the mean logarithm. -/
theorem integral_log_natCard_sign_label_eq (σ τ : ι → ℤˣ) :
    ∫ Φ : κ → ι → ℝ, log (Nat.card {σ' : ι → ℤˣ // ∀ k, 0 ≤ ∑ i, Φ k i * ((σ' i : ℤ) : ℝ) ↔
      0 ≤ ∑ i, Φ k i * ((σ i : ℤ) : ℝ)}) ∂(Measure.pi fun _ => Measure.pi fun _ =>
        gaussianReal 0 1) =
    ∫ Φ : κ → ι → ℝ, log (Nat.card {σ' : ι → ℤˣ // ∀ k, 0 ≤ ∑ i, Φ k i * ((σ' i : ℤ) : ℝ) ↔
      0 ≤ ∑ i, Φ k i * ((τ i : ℤ) : ℝ)}) ∂(Measure.pi fun _ => Measure.pi fun _ =>
        gaussianReal 0 1) := by
  have hT : MeasurePreserving (fun (Φ : κ → ι → ℝ) k i => (((σ * τ) i : ℤˣ) : ℤ) • Φ k i)
      (Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1)
      (Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1) :=
    measurePreserving_pi _ _ fun _ => measurePreserving_units_zsmul_pi _ (σ * τ)
  rw [← hT.integral_comp_of_aestronglyMeasurable
    (measurable_natCard_sign_label σ).log.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun Φ => ?_)
  beta_reduce
  have h (ρ : ι → ℤˣ) (k : κ) : ∑ i, (((σ * τ) i : ℤˣ) : ℤ) • Φ k i * ((ρ i : ℤ) : ℝ) =
      ∑ i, Φ k i * (((σ * τ * ρ) i : ℤˣ) : ℤ) :=
    Finset.sum_congr rfl fun i _ => by
      simp only [Pi.mul_apply, Units.val_mul, zsmul_eq_mul, Int.cast_mul]
      ring
  have h1 : σ * τ * σ = τ := by
    funext i
    simp only [Pi.mul_apply]
    rw [mul_right_comm, Int.units_mul_self, one_mul]
  simp only [h, h1]
  congr 2
  exact Nat.card_congr ((Equiv.mulLeft (σ * τ)).subtypeEquiv fun σ' => Iff.rfl)

/-- The mean over all teachers is the value for one teacher. -/
theorem integral_integral_log_natCard_sign_label_eq (σ : ι → ℤˣ) :
    ∫ Φ : κ → ι → ℝ, ∫ τ, log (Nat.card {σ' : ι → ℤˣ // ∀ k, 0 ≤ ∑ i, Φ k i * ((σ' i : ℤ) : ℝ) ↔
      0 ≤ ∑ i, Φ k i * ((τ i : ℤ) : ℝ)}) ∂uniformOn (univ : Set (ι → ℤˣ))
        ∂(Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1) =
    ∫ Φ : κ → ι → ℝ, log (Nat.card {σ' : ι → ℤˣ // ∀ k, 0 ≤ ∑ i, Φ k i * ((σ' i : ℤ) : ℝ) ↔
      0 ≤ ∑ i, Φ k i * ((σ i : ℤ) : ℝ)}) ∂(Measure.pi fun _ => Measure.pi fun _ =>
        gaussianReal 0 1) := by
  classical
  have hi (τ : ι → ℤˣ) := integrable_log_natCard_sign_label (κ := κ) τ
  calc _ = ∫ τ, ∫ Φ : κ → ι → ℝ, log (Nat.card {σ' : ι → ℤˣ //
        ∀ k, 0 ≤ ∑ i, Φ k i * ((σ' i : ℤ) : ℝ) ↔ 0 ≤ ∑ i, Φ k i * ((τ i : ℤ) : ℝ)})
          ∂(Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1)
            ∂uniformOn (univ : Set (ι → ℤˣ)) := by
        simp only [integral_fintype Integrable.of_finite]
        rw [integral_finsetSum _ fun τ _ => (hi τ).fun_smul _]
        simp only [integral_smul]
    _ = _ := by
        simp_rw [integral_log_natCard_sign_label_eq (κ := κ) _ σ]
        rw [integral_const, probReal_univ, one_smul]

/-- **No other weight vector far from the teacher.** Split the examples into a set `s` and the
others. If the mean logarithm of the number of weight vectors that agree with the teacher on `s` is
small, then with high probability no weight vector that differs from the teacher in more than `ε n`
places agrees with it on all examples. -/
theorem measureReal_exists_sign_label_lt_hammingDist [Nonempty ι] (σ : ι → ℤˣ) (s : Finset κ)
    {ε η : ℝ} (hη : 0 < η) :
    (Measure.pi fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1).real
      {Φ | ∃ τ, ε * Fintype.card ι < hammingDist σ τ ∧
        ∀ k, 0 ≤ ∑ i, Φ k i * ((τ i : ℤ) : ℝ) ↔ 0 ≤ ∑ i, Φ k i * ((σ i : ℤ) : ℝ)} ≤
      (∫ Φ : s → ι → ℝ, log (Nat.card {σ' : ι → ℤˣ // ∀ k, 0 ≤ ∑ i, Φ k i * ((σ' i : ℤ) : ℝ) ↔
        0 ≤ ∑ i, Φ k i * ((σ i : ℤ) : ℝ)}) ∂(Measure.pi fun _ => Measure.pi fun _ =>
          gaussianReal 0 1)) / (η * Fintype.card ι) +
      exp (η * Fintype.card ι - 2 / π * √ε * (Fintype.card κ - s.card)) := by
  classical
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hT : MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ => ι → ℝ) (· ∈ s))
      (Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1)
      ((Measure.pi fun _ : {k // k ∈ s} => Measure.pi fun _ : ι => gaussianReal 0 1).prod
        (Measure.pi fun _ : {k // k ∉ s} => Measure.pi fun _ : ι => gaussianReal 0 1)) := by
    convert measurePreserving_piEquivPiSubtypeProd
      (fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1) (· ∈ s)
  have hc : (Fintype.card {k // k ∉ s} : ℝ) = Fintype.card κ - s.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Nat.cast_sub (Finset.card_le_univ s)]
  -- the two rounds of elimination
  have h1 := measureReal_prod_exists_mem_and_mem_le
    (μ := Measure.pi fun _ : {k // k ∈ s} => Measure.pi fun _ : ι => gaussianReal 0 1)
    (ν := Measure.pi fun _ : {k // k ∉ s} => Measure.pi fun _ : ι => gaussianReal 0 1)
    (X := {τ : ι → ℤˣ // ε * Fintype.card ι < hammingDist σ τ})
    (fun τ => measurableSet_forall_sign_label_iff σ τ.val)
    (fun τ => measurableSet_forall_sign_label_iff σ τ.val)
    (exp_pos (-(2 / π * √ε * (Fintype.card κ - s.card)))).le
    (exp_pos (η * Fintype.card ι)).le fun τ =>
      (measureReal_forall_sign_label_iff_le σ τ.val).trans (exp_le_exp.2 (by
        rw [hc, neg_mul, neg_mul, neg_le_neg_iff]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (sqrt_le_sqrt ((le_div_iff₀ hn).2 τ.property.le)) (by positivity)) ?_
        rw [← hc]
        positivity))
  rw [← exp_add, ← sub_eq_add_neg] at h1
  have h2 := mul_meas_ge_le_integral_of_nonneg (.of_forall fun Φ =>
    log_nonneg (natCard_sign_label_mem_Icc Φ σ).1)
      (integrable_log_natCard_sign_label (κ := {k // k ∈ s}) σ) (η * Fintype.card ι)
  have hS : MeasurableSet {ω : ({k // k ∈ s} → ι → ℝ) × ({k // k ∉ s} → ι → ℝ) |
      ∃ τ : {τ : ι → ℤˣ // ε * Fintype.card ι < hammingDist σ τ},
        ω.1 ∈ {Φ | ∀ k, 0 ≤ ∑ i, Φ k i * ((τ.val i : ℤ) : ℝ) ↔
          0 ≤ ∑ i, Φ k i * ((σ i : ℤ) : ℝ)} ∧
        ω.2 ∈ {Φ | ∀ k, 0 ≤ ∑ i, Φ k i * ((τ.val i : ℤ) : ℝ) ↔
          0 ≤ ∑ i, Φ k i * ((σ i : ℤ) : ℝ)}} := by
    rw [ofPred_exists]
    exact .iUnion fun τ => (measurable_fst (measurableSet_forall_sign_label_iff σ τ.val)).inter
      (measurable_snd (measurableSet_forall_sign_label_iff σ τ.val))
  refine le_trans ?_ (h1.trans (add_le_add_left ((measureReal_mono fun Φ hΦ => ?_).trans
    ((le_div_iff₀' (by positivity)).2 h2)) _))
  · rw [← hT.map_eq, map_measureReal_apply hT.measurable hS]
    refine measureReal_mono fun Φ hΦ => ?_
    exact hΦ.elim fun τ h => ⟨⟨τ, h.1⟩, fun k => h.2 k, fun k => h.2 k⟩
  · refine (le_log_iff_exp_le (by linarith [(natCard_sign_label_mem_Icc Φ σ).1])).2
      (le_trans (le_of_lt hΦ) ?_)
    exact_mod_cast Nat.card_le_card_of_injective
      (fun τ : {τ : {τ : ι → ℤˣ // ε * Fintype.card ι < hammingDist σ τ} // _} =>
        (⟨τ.val.val, τ.property⟩ : {σ' : ι → ℤˣ // ∀ k, 0 ≤ ∑ i, Φ k i * ((σ' i : ℤ) : ℝ) ↔
          0 ≤ ∑ i, Φ k i * ((σ i : ℤ) : ℝ)}))
      fun τ τ' h => Subtype.ext (Subtype.ext (by simpa using h))

/-- **Exact recovery.** Let the number of Gaussian examples divided by the number of weights tend to
`a > 5 / 4`. Then, for every sequence of teachers `σ` with weights `±1`, the probability that
another weight vector `±1` gives the same label to all examples tends to `0`. -/
theorem tendsto_measureReal_exists_ne_sign_label {Ι : Type*} {l : Filter Ι} {κ ι : Ι → Type*}
    [∀ i, Fintype (κ i)] [∀ i, Fintype (ι i)] {a : ℝ} (ha : 5 / 4 < a)
    (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 a))
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) (σ : ∀ i, ι i → ℤˣ) :
    Tendsto (fun i => (Measure.pi fun _ : κ i => Measure.pi fun _ : ι i => gaussianReal 0 1).real
      {Φ | ∃ τ, τ ≠ σ i ∧ ∀ k, 0 ≤ ∑ j, Φ k j * ((τ j : ℤ) : ℝ) ↔
        0 ≤ ∑ j, Φ k j * ((σ i j : ℤ) : ℝ)}) l (𝓝 0) := by
  have hn : Tendsto (fun i => (Fintype.card (ι i) : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hcard
  -- the examples of the first round
  choose s _ hs using fun i => Finset.exists_subset_card_eq
    (show min (Fintype.card (κ i)) ⌈5 / 4 * (Fintype.card (ι i) : ℝ)⌉₊ ≤
      (Finset.univ : Finset (κ i)).card from min_le_left _ _)
  have hs' : Tendsto (fun i => (Fintype.card (s i) : ℝ) / Fintype.card (ι i)) l (𝓝 (5 / 4)) := by
    have h := hlim.min ((tendsto_nat_ceil_mul_div_atTop (by norm_num : (0 : ℝ) ≤ 5 / 4)).comp hn)
    rw [min_eq_right ha.le] at h
    refine h.congr fun i => ?_
    rw [Fintype.card_coe, hs, Nat.cast_min]
    exact min_div_div_right (Nat.cast_nonneg _) _ _
  have hE := tendsto_integral_log_card_sign_label_zero le_rfl hs' hcard
  simp only [integral_integral_log_natCard_sign_label_eq (σ _)] at hE
  obtain ⟨ε, hε, hclose⟩ := exists_forall_sqrt_mul_one_sub_log_le (c := 2 / π * 1 / 2)
    (by positivity)
  obtain ⟨δ, hδ, hδa⟩ := exists_between (sub_pos.2 ha)
  have hε' := sqrt_pos.2 hε.1
  have hη : 0 < 2 / π * √ε * δ / 2 := by positivity
  have hfar := (hE.div_const (2 / π * √ε * δ / 2)).add
    (tendsto_exp_neg_atTop_nhds_zero.comp (hn.const_mul_atTop hη))
  have hnear : Tendsto (fun i => (Fintype.card (ι i) : ℝ) *
      exp (-(2 / π * 1 / 2) * √(Fintype.card (ι i)))) l (𝓝 0) := by
    have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp ((tendsto_sqrt_atTop.comp
      hn).const_mul_atTop (show 0 < 2 / π * 1 / 2 by positivity))
    replace h := h.mul_const ((2 / π * 1 / 2) ^ 2)⁻¹
    rw [zero_mul] at h
    refine h.congr fun i => ?_
    simp only [Function.comp_apply, mul_pow, sq_sqrt (Nat.cast_nonneg _), neg_mul]
    field_simp
  have hsum := hnear.add hfar
  rw [zero_div, add_zero, add_zero] at hsum
  refine squeeze_zero' (.of_forall fun i => measureReal_nonneg) ?_ hsum
  filter_upwards [hcard.eventually_ge_atTop 1, hlim.eventually_const_le (by linarith : 1 < a),
    (hlim.sub hs').eventually_const_le hδa] with i h1 h2 h3
  have : Nonempty (ι i) := Fintype.card_pos_iff.1 h1
  have hi : (0 : ℝ) < Fintype.card (ι i) := by exact_mod_cast h1
  rw [le_div_iff₀ hi] at h2
  rw [← sub_div, le_div_iff₀ hi, Fintype.card_coe] at h3
  have h4 := measureReal_exists_sign_label_hammingDist_le (σ i) one_pos h2 hclose
  have h5 := measureReal_exists_sign_label_lt_hammingDist (σ i) (s i) (ε := ε) hη
  refine (measureReal_mono fun Φ hΦ => ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add h4 (h5.trans (add_le_add (le_of_eq ?_) (exp_le_exp.2 ?_)))))
  · obtain ⟨τ, hτ, h⟩ := hΦ
    rcases le_or_gt (hammingDist (σ i) τ : ℝ) (ε * Fintype.card (ι i)) with h' | h'
    · exact .inl ⟨τ, ⟨hτ, h'⟩, h⟩
    · exact .inr ⟨τ, h', h⟩
  · field_simp
  · have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 / π * √ε by positivity)
    linarith

end ProbabilityTheory

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogCoshShift
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathRecursion
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ReplicaSymmetricFreeEnergy

/-!
# The variational formula of the Ising perceptron

The Ising perceptron with `N` spins, `M` Gaussian patterns `g j` and the activation `f` has the
partition function `2⁻ᴺ ∑ σ, exp (∑ j, f(g j · σ / √N))`. Its limiting free energy per spin, for
`M / N → α`, is the variational formula

`𝒫(α) = inf_q (α V(q) + S(q))`, `S(q) = sup_h (ℓ(h) + ½ ∫ h q)`,

over nondecreasing step paths `q` with values in `[0, 1]` and nonnegative nondecreasing step paths
`h`. This file defines the functionals and proves their first properties. The limit theorem itself
is not stated here.

* `V(q)` is `stepPathRecursion f 1` at `q`: the recursion starts from `f`, and the total variance
  is `1`.
* `ℓ(h)` is `isingFieldFunctional` at `h`: the recursion starts from `log cosh x - h_max / 2`, and
  the total variance is the largest value `h_max` of the path.

Both are values of the same recursion. The paths are given by their data; see `IsStepPath`.

## Main declarations

* `SpinGlasses.isingFieldFunctional`, `SpinGlasses.isingEntropy`,
  `SpinGlasses.perceptronParisiValue`: the functionals `ℓ`, `S` and `𝒫`.
* `SpinGlasses.isingFieldFunctional_eq_stepPathRecursion`: the total variance of `ℓ` may be any
  number `T ≥ h_max`.
* `SpinGlasses.isingFieldFunctional_eq_of_ae_eq`: independence of the partition.
* `SpinGlasses.stepPathRecursion_of_one_interval`,
  `SpinGlasses.isingFieldFunctional_of_one_interval`: the values at constant paths.
* `SpinGlasses.isingFieldFunctional_nonpos`, `SpinGlasses.isingEntropy_nonneg`,
  `SpinGlasses.isingEntropy_le_of_forall_integral_le`, `SpinGlasses.isingEntropy_mono`,
  `SpinGlasses.isingEntropy_zero`.
* `SpinGlasses.coe_perceptronParisiValue`: the variational value is finite.
* `SpinGlasses.neg_mul_le_perceptronParisiValue`, `SpinGlasses.perceptronParisiValue_le`:
  `-α ‖f‖ ≤ 𝒫(α) ≤ α log 𝔼 exp f(G)`.
* `SpinGlasses.perceptronRSFunctional_eq_stepPathRecursion_add`: at constant paths the expression
  under the infimum and the supremum is the replica-symmetric functional, up to `log 2`.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set

namespace SpinGlasses

/-- **The field functional `ℓ`** (Eq. (2.5)): the value of the recursion of the path `h` that starts
from `log cosh x - h_max / 2`, with the total variance `h_max = h k`. -/
noncomputable def isingFieldFunctional (k : ℕ) (ζ h : ℕ → ℝ) : ℝ :=
  stepPathRecursion (fun x => Real.log (Real.cosh x) - h k / 2) (h k) k ζ h

/-- **The Ising entropy `S`** (Definition 2.2): the supremum over step paths `h` of
`ℓ(h) + ½ ∫₀¹ h(u) q(u) du`, for any function `q`, with values in `[-∞, ∞]`. -/
noncomputable def isingEntropy (q : ℝ → ℝ) : EReal :=
  ⨆ (k : ℕ) (ζ : ℕ → ℝ) (h : ℕ → ℝ) (_ : IsStepPath k ζ h),
    ((isingFieldFunctional k ζ h + (∫ u in (0 : ℝ)..1, stepPath k ζ h u * q u) / 2 : ℝ) : EReal)

/-- **The variational value of an energy functional `V` for Ising spins:** the infimum over step
paths `q` with values in `[0, 1]` of `V(q) + S(q)`, where `S` is the Ising entropy. For the
perceptron, `V(q)` is `α` times the value of the recursion of the activation function; for patterns
with random activation functions it is `α` times the mean of these values. The infimum is taken in
`[-∞, ∞]`, because `S` may be infinite; it is finite if `V` is bounded below, by
`coe_isingParisiValue`. -/
noncomputable def isingParisiValue (V : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ) : ℝ :=
  (⨅ (k : ℕ) (ζ : ℕ → ℝ) (q : ℕ → ℝ) (_ : IsStepPath k ζ q) (_ : q k ≤ 1),
    ((V k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q)).toReal

/-- **The variational value `𝒫(α)`** of the Ising perceptron with the activation `f` (Eq. (2.9)):
the infimum over step paths `q` with values in `[0, 1]` of `α V(q) + S(q)`. -/
noncomputable def perceptronParisiValue (f : ℝ → ℝ) (α : ℝ) : ℝ :=
  isingParisiValue fun k ζ q => α * stepPathRecursion f 1 k ζ q

variable {f : ℝ → ℝ} {α T C : ℝ} {k : ℕ} {ζ q h : ℕ → ℝ}

theorem isingFieldFunctional_def (k : ℕ) (ζ h : ℕ → ℝ) : isingFieldFunctional k ζ h =
    stepPathRecursion (fun x => Real.log (Real.cosh x) - h k / 2) (h k) k ζ h := rfl

/-! ### The field functional -/

/-- The terminal functions of the field functional have the Lipschitz constant `1`. -/
theorem lipschitzWith_log_cosh_sub_const (c : ℝ) :
    LipschitzWith 1 fun x => Real.log (Real.cosh x) - c :=
  .of_dist_le_mul fun x y => by simpa using Real.lipschitzWith_log_cosh.dist_le_mul x y

/-- One step with the weight `1` and the variance `T - s` takes `log cosh x - T / 2` to
`log cosh x - s / 2`. -/
theorem log_integral_exp_log_cosh_sub {s : ℝ} (hs : s ≤ T) (x : ℝ) :
    Real.log (∫ y, Real.exp (Real.log (Real.cosh (x + √(T - s) * y)) - T / 2) ∂gaussianReal 0 1) =
      Real.log (Real.cosh x) - s / 2 := by
  have hL := Real.lipschitzWith_log_cosh
  have h := logMeanExp_add_const (t := 1) (c := -(T / 2))
    (fun _ => hL.integrable_comp_add_mul_gaussianReal x √(T - s))
    (hL.integrable_exp_mul_gaussianReal (m := 0) (v := 1) 1 x √(T - s))
  rw [logMeanExp_log_cosh_gaussianReal, Real.sq_sqrt (sub_nonneg.2 hs), logMeanExp_one] at h
  simp only [sub_eq_add_neg _ (T / 2)]
  rw [h]
  ring

/-- **The field functional as a recursion with `k` levels** (Eq. (2.5)), and for any total variance
`T ≥ h k`: the Gaussian average with the weight `1` only adds a constant to `log cosh`. -/
theorem stepPathRecursion_log_cosh_sub (hh : IsStepPath k ζ h) (hT : h k ≤ T) :
    stepPathRecursion (fun x => Real.log (Real.cosh x) - T / 2) T k ζ h =
      parisiRecursion (fun x => Real.log (Real.cosh x) - h k / 2) k ζ
        (fun p => √(h (p + 1) - h p)) 0 := by
  simp only [stepPathRecursion_eq_parisiRecursion _ T hh, log_integral_exp_log_cosh_sub hT]

/-- **The total variance in the field functional is arbitrary,** as long as it is at least the
largest value of the path. So two paths can be compared with the same terminal function. -/
theorem isingFieldFunctional_eq_stepPathRecursion (hh : IsStepPath k ζ h) (hT : h k ≤ T) :
    isingFieldFunctional k ζ h =
      stepPathRecursion (fun x => Real.log (Real.cosh x) - T / 2) T k ζ h :=
  (stepPathRecursion_log_cosh_sub hh le_rfl).trans (stepPathRecursion_log_cosh_sub hh hT).symm

/-- **The field functional does not depend on the partition.** -/
theorem isingFieldFunctional_eq_of_ae_eq {k' : ℕ} {ζ' h' : ℕ → ℝ} (hh : IsStepPath k ζ h)
    (hh' : IsStepPath k' ζ' h')
    (hae : stepPath k ζ h =ᵐ[volume.restrict (Ioo 0 1)] stepPath k' ζ' h') :
    isingFieldFunctional k ζ h = isingFieldFunctional k' ζ' h' := by
  have hL := lipschitzWith_log_cosh_sub_const (max (h k) (h' k') / 2)
  rw [isingFieldFunctional_eq_stepPathRecursion hh (le_max_left _ (h' k')),
    isingFieldFunctional_eq_stepPathRecursion hh' (le_max_right (h k) _)]
  exact stepPathRecursion_eq_of_ae_eq hL.continuous.measurable hL.isBigO_one_add_abs hh hh'
    (le_max_left _ _) (le_max_right _ _) hae

/-- **The field functional at a constant path** (Eq. (2.7)): for the constant path `H = h 1` it is
`𝔼 log cosh(√H G) - H / 2`. -/
theorem isingFieldFunctional_of_one_interval (hh : IsStepPath 1 ζ h) :
    isingFieldFunctional 1 ζ h =
      ∫ x, Real.log (Real.cosh (√(h 1) * x)) ∂gaussianReal 0 1 - h 1 / 2 := by
  rw [isingFieldFunctional_def, stepPathRecursion_of_one_interval _ _ hh]
  have hi : Integrable (fun x => Real.log (Real.cosh (√(h 1) * x))) (gaussianReal 0 1) := by
    simpa using Real.lipschitzWith_log_cosh.integrable_comp_add_mul_gaussianReal 0 √(h 1)
  simp only [log_integral_exp_log_cosh_sub le_rfl]
  rw [integral_sub hi (integrable_const _)]
  simp

/-- **The field functional is nonpositive.** It is at most the annealed value, which is `0`. -/
theorem isingFieldFunctional_nonpos (hh : IsStepPath k ζ h) : isingFieldFunctional k ζ h ≤ 0 := by
  have hL := lipschitzWith_log_cosh_sub_const (h k / 2)
  refine (stepPathRecursion_le_log_integral_exp hL.continuous.measurable hL.isBigO_one_add_abs hh
    le_rfl).trans_eq ?_
  have := log_integral_exp_log_cosh_sub (hh.value_nonneg le_rfl) 0
  simpa using this

/-! ### The entropy -/

theorem le_isingEntropy (q : ℝ → ℝ) (hh : IsStepPath k ζ h) :
    ((isingFieldFunctional k ζ h + (∫ u in (0 : ℝ)..1, stepPath k ζ h u * q u) / 2 : ℝ) : EReal) ≤
      isingEntropy q :=
  le_iSup₂_of_le k ζ (le_iSup₂_of_le h hh le_rfl)

/-- The entropy depends only on the values of the path almost everywhere on `(0, 1)`. -/
theorem isingEntropy_congr_ae {q q' : ℝ → ℝ} (h : q =ᵐ[volume.restrict (Ioo 0 1)] q') :
    isingEntropy q = isingEntropy q' := by
  refine iSup_congr fun k => iSup_congr fun ζ => iSup_congr fun h' => iSup_congr fun _ => ?_
  rw [intervalIntegral.integral_congr_ae]
  rw [uIoc_of_le zero_le_one, ← ae_restrict_iff' measurableSet_Ioc,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [h] with u hu
  rw [hu]

/-- The constant path `0` as a function. -/
theorem stepPath_const_zero (k : ℕ) (ζ : ℕ → ℝ) : stepPath k ζ (fun _ => 0) = fun _ => 0 :=
  funext fun u => by simp [stepPath_def]

/-- The constant path `0` is a step path. -/
theorem isStepPath_zero : IsStepPath 1 (fun p => p) fun _ => 0 := by
  simpa using isStepPath_const le_rfl

/-- **The entropy is nonnegative,** by the trial path `h = 0`. -/
theorem isingEntropy_nonneg (q : ℝ → ℝ) : 0 ≤ isingEntropy q := by
  refine le_trans (le_of_eq ?_) (le_isingEntropy q isStepPath_zero)
  simp [isingFieldFunctional_of_one_interval isStepPath_zero, stepPath_const_zero]

/-- A step path times an integrable function is integrable. -/
theorem IsStepPath.intervalIntegrable_mul (hh : IsStepPath k ζ h) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) :
    IntervalIntegrable (fun u => stepPath k ζ h u * q u) volume 0 1 := by
  have hb : ∀ u, ‖stepPath k ζ h u‖ ≤ h k := fun u => by
    rw [Real.norm_of_nonneg (hh.stepPath_nonneg u)]
    exact hh.stepPath_le u
  have hm := measurable_stepPath k ζ h
  exact ⟨hq.1.bdd_mul hm.aestronglyMeasurable (ae_of_all _ hb),
    hq.2.bdd_mul hm.aestronglyMeasurable (ae_of_all _ hb)⟩

/-- **The integral of a step path times a function** `q` is a combination of the tail integrals of
`q` at the nodes of the partition, with the increments of the path as coefficients. -/
theorem IsStepPath.integral_mul_eq_sum_tail (hh : IsStepPath k ζ h) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) :
    ∫ u in (0 : ℝ)..1, stepPath k ζ h u * q u =
      ∑ p ∈ Finset.range k, (h (p + 1) - h p) * ∫ u in ζ p..1, q u := by
  have hq' := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hq
  have e (p : ℕ) (hp : p < k) (u : ℝ) : (if ζ p ≤ u then h (p + 1) - h p else 0) * q u =
      (h (p + 1) - h p) * (Ici (ζ p)).indicator q u := by
    by_cases hu : ζ p ≤ u <;> simp [hu]
  have hi (p : ℕ) : IntervalIntegrable ((Ici (ζ p)).indicator q) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (hq'.indicator measurableSet_Ici)
  simp only [stepPath_def, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum fun p hp => by
    simpa only [e p (Finset.mem_range.1 hp)] using (hi p).const_mul _]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp := Finset.mem_range.1 hp
  simp only [e p hp]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le (hh.weight_le_one hp.le),
    setIntegral_indicator measurableSet_Ici]
  congr 1
  refine setIntegral_congr_set ?_
  have h0 := hh.weight_nonneg hp.le
  exact (EventuallyEqSet.inter .rfl Ioi_ae_eq_Ici.symm).trans
    (.of_eq (by rw [Ioc_inter_Ioi, max_eq_right h0]))

/-- **The entropy is nondecreasing in the tail order:** if `∫ q ≤ ∫ q'` over `[s, 1]` for every
`s ∈ [0, 1]`, then `S(q) ≤ S(q')`, because the fields are nonnegative and nondecreasing. -/
theorem isingEntropy_le_of_forall_integral_le {q q' : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (hq' : IntervalIntegrable q' volume 0 1)
    (hle : ∀ s ∈ Icc (0 : ℝ) 1, ∫ u in s..1, q u ≤ ∫ u in s..1, q' u) :
    isingEntropy q ≤ isingEntropy q' := by
  refine iSup_mono fun k => iSup_mono fun ζ => iSup_mono fun h => iSup_mono fun hh => ?_
  refine EReal.coe_le_coe_iff.2 (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ two_pos.le))
  rw [hh.integral_mul_eq_sum_tail hq, hh.integral_mul_eq_sum_tail hq']
  refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_
    (sub_nonneg.2 (hh.value_le_succ (Finset.mem_range.1 hp)))
  have hp := (Finset.mem_range.1 hp).le
  exact hle _ ⟨hh.weight_nonneg hp, hh.weight_le_one hp⟩

/-- The entropy is nondecreasing in the pointwise order of the paths. -/
theorem isingEntropy_mono {q q' : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (hq' : IntervalIntegrable q' volume 0 1) (h : ∀ u ∈ Ioo (0 : ℝ) 1, q u ≤ q' u) :
    isingEntropy q ≤ isingEntropy q' :=
  isingEntropy_le_of_forall_integral_le hq hq' fun s hs => by
    have hs' : uIcc s 1 ⊆ uIcc 0 1 := by
      rw [uIcc_of_le hs.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hs.1
    exact intervalIntegral.integral_mono_on_of_le_Ioo hs.2 (hq.mono_set hs') (hq'.mono_set hs')
      fun u hu => h u ⟨hs.1.trans_lt hu.1, hu.2⟩

/-- **The entropy of the zero path is `0`.** -/
theorem isingEntropy_zero : isingEntropy (fun _ => 0) = 0 := by
  refine le_antisymm (iSup_le fun k => iSup_le fun ζ => iSup_le fun h => iSup_le fun hh => ?_)
    (isingEntropy_nonneg _)
  simpa using isingFieldFunctional_nonpos hh

/-! ### The variational value -/

/-- The value of the pattern functional at the zero path is the annealed value. -/
theorem stepPathRecursion_zero_path (f : ℝ → ℝ) :
    stepPathRecursion f 1 1 (fun p => p) (fun _ => 0) =
      Real.log (∫ y, Real.exp (f y) ∂gaussianReal 0 1) := by
  simp [stepPathRecursion_of_one_interval f 1 isStepPath_zero]

theorem isingParisiValue_def (V : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ) : isingParisiValue V =
    (⨅ (k : ℕ) (ζ : ℕ → ℝ) (q : ℕ → ℝ) (_ : IsStepPath k ζ q) (_ : q k ≤ 1),
      ((V k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q)).toReal := rfl

theorem perceptronParisiValue_def (f : ℝ → ℝ) (α : ℝ) :
    perceptronParisiValue f α = isingParisiValue fun k ζ q => α * stepPathRecursion f 1 k ζ q := rfl

section GeneralFunctional

variable {V W : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ} {c d ε : ℝ}

/-- The two bounds of the infimum in `[-∞, ∞]`. -/
private theorem iInf_stepPath_bounds
    (hV : ∀ k ζ q, IsStepPath k ζ q → q k ≤ 1 → c ≤ V k ζ q) :
    (c : EReal) ≤ (⨅ (k : ℕ) (ζ : ℕ → ℝ) (q : ℕ → ℝ) (_ : IsStepPath k ζ q) (_ : q k ≤ 1),
      ((V k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q)) ∧
    (⨅ (k : ℕ) (ζ : ℕ → ℝ) (q : ℕ → ℝ) (_ : IsStepPath k ζ q) (_ : q k ≤ 1),
      ((V k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q)) ≤
        (V 1 (fun p => p) fun _ => 0 : ℝ) := by
  constructor
  · refine le_iInf fun k => le_iInf fun ζ => le_iInf fun q => le_iInf fun h => le_iInf fun hq => ?_
    rw [← add_zero (c : EReal)]
    exact add_le_add (EReal.coe_le_coe_iff.2 (hV k ζ q h hq)) (isingEntropy_nonneg _)
  · refine iInf₂_le_of_le 1 (fun p => p) (iInf₂_le_of_le (fun _ => 0) isStepPath_zero
      (iInf_le_of_le zero_le_one (le_of_eq ?_)))
    rw [stepPath_const_zero, isingEntropy_zero, add_zero]

/-- **The variational value is finite** if the functional is bounded below: it is equal to the
infimum in `[-∞, ∞]`. -/
theorem coe_isingParisiValue (hV : ∀ k ζ q, IsStepPath k ζ q → q k ≤ 1 → c ≤ V k ζ q) :
    (isingParisiValue V : EReal) =
      ⨅ (k : ℕ) (ζ : ℕ → ℝ) (q : ℕ → ℝ) (_ : IsStepPath k ζ q) (_ : q k ≤ 1),
        ((V k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q) := by
  obtain ⟨h1, h2⟩ := iInf_stepPath_bounds hV
  exact EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) h2)
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h1)

/-- The variational value is at most the value of the functional at any step path. -/
theorem coe_isingParisiValue_le (hV : ∀ k ζ q, IsStepPath k ζ q → q k ≤ 1 → c ≤ V k ζ q)
    (h : IsStepPath k ζ q) (hq : q k ≤ 1) :
    (isingParisiValue V : EReal) ≤ ((V k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q) := by
  rw [coe_isingParisiValue hV]
  exact iInf₂_le_of_le k ζ (iInf₂_le_of_le q h (iInf_le_of_le hq le_rfl))

/-- **The two bounds of the variational value:** a lower bound of the functional, and its value at
the path `0`, where the entropy is `0`. -/
theorem isingParisiValue_mem_Icc (hV : ∀ k ζ q, IsStepPath k ζ q → q k ≤ 1 → c ≤ V k ζ q) :
    isingParisiValue V ∈ Icc c (V 1 (fun p => p) fun _ => 0) := by
  rw [mem_Icc, ← EReal.coe_le_coe_iff, ← EReal.coe_le_coe_iff, coe_isingParisiValue hV]
  exact iInf_stepPath_bounds hV

/-- **Comparison of two variational values:** if `V(q) ≤ W(q) + ε` for all paths, then the value of
`V` is at most the value of `W` plus `ε`. -/
theorem isingParisiValue_le_add (hV : ∀ k ζ q, IsStepPath k ζ q → q k ≤ 1 → c ≤ V k ζ q)
    (hW : ∀ k ζ q, IsStepPath k ζ q → q k ≤ 1 → d ≤ W k ζ q)
    (h : ∀ k ζ q, IsStepPath k ζ q → q k ≤ 1 → V k ζ q ≤ W k ζ q + ε) :
    isingParisiValue V ≤ isingParisiValue W + ε := by
  rw [← sub_le_iff_le_add, ← EReal.coe_le_coe_iff, coe_isingParisiValue hW]
  refine le_iInf fun k => le_iInf fun ζ => le_iInf fun q => le_iInf fun hq =>
    le_iInf fun hq1 => ?_
  have h1 := coe_isingParisiValue_le hV hq hq1
  calc ((isingParisiValue V - ε : ℝ) : EReal)
      = ((-ε : ℝ) : EReal) + isingParisiValue V := by
        rw [← EReal.coe_add]
        exact congrArg _ (by ring)
    _ ≤ ((-ε : ℝ) : EReal) + (((V k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q)) := by gcongr
    _ = ((-ε + V k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q) := by
        rw [← add_assoc, ← EReal.coe_add]
    _ ≤ _ := by
        gcongr
        linarith [h k ζ q hq hq1]

end GeneralFunctional

/-- The functional of the perceptron is at least `α 𝔼 f(G)`. -/
private theorem mul_integral_le_mul_stepPathRecursion (hf : Measurable f)
    (hi : Integrable f (gaussianReal 0 1))
    (he : Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1)) (hα : 0 ≤ α) (k : ℕ)
    (ζ q : ℕ → ℝ) (h : IsStepPath k ζ q) (hq : q k ≤ 1) :
    α * ∫ y, f y ∂gaussianReal 0 1 ≤ α * stepPathRecursion f 1 k ζ q := by
  refine mul_le_mul_of_nonneg_left ?_ hα
  simpa using (stepPathRecursion_mem_Icc_of_integrable hf (T := 1) (by simpa using hi)
    (by simpa using he) h hq).1

/-- **The variational value is finite** if `f(G)` and `exp f(G)` are integrable: it is equal to the
infimum in `[-∞, ∞]`. -/
theorem coe_perceptronParisiValue_of_integrable (hf : Measurable f)
    (hi : Integrable f (gaussianReal 0 1))
    (he : Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1)) (hα : 0 ≤ α) :
    (perceptronParisiValue f α : EReal) =
      ⨅ (k : ℕ) (ζ : ℕ → ℝ) (q : ℕ → ℝ) (_ : IsStepPath k ζ q) (_ : q k ≤ 1),
        ((α * stepPathRecursion f 1 k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q) :=
  coe_isingParisiValue (mul_integral_le_mul_stepPathRecursion hf hi he hα)

/-- The variational value is at most the value of the functional at any step path, if `f(G)` and
`exp f(G)` are integrable. -/
theorem perceptronParisiValue_le_stepPathRecursion_add_isingEntropy_of_integrable
    (hf : Measurable f) (hi : Integrable f (gaussianReal 0 1))
    (he : Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1)) (hα : 0 ≤ α)
    (h : IsStepPath k ζ q) (hq : q k ≤ 1) : (perceptronParisiValue f α : EReal) ≤
      ((α * stepPathRecursion f 1 k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q) :=
  coe_isingParisiValue_le (mul_integral_le_mul_stepPathRecursion hf hi he hα) h hq

/-- **The two bounds of the variational value:** `α 𝔼 f(G) ≤ 𝒫(α) ≤ α log 𝔼 exp f(G)`, if both
means are finite. -/
theorem perceptronParisiValue_mem_Icc_of_integrable (hf : Measurable f)
    (hi : Integrable f (gaussianReal 0 1))
    (he : Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1)) (hα : 0 ≤ α) :
    perceptronParisiValue f α ∈ Icc (α * ∫ y, f y ∂gaussianReal 0 1)
      (α * Real.log (∫ y, Real.exp (f y) ∂gaussianReal 0 1)) := by
  rw [← stepPathRecursion_zero_path f]
  exact isingParisiValue_mem_Icc (mul_integral_le_mul_stepPathRecursion hf hi he hα)

/-- **Comparison of two variational values:** if the values of all paths satisfy
`V_f(q) ≤ V_g(q) + ε`, then `𝒫_f(α) ≤ 𝒫_g(α) + α ε`. -/
theorem perceptronParisiValue_le_add_of_integrable {g : ℝ → ℝ} {ε : ℝ} (hf : Measurable f)
    (hfi : Integrable f (gaussianReal 0 1))
    (hfe : Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1)) (hg : Measurable g)
    (hgi : Integrable g (gaussianReal 0 1))
    (hge : Integrable (fun y => Real.exp (g y)) (gaussianReal 0 1)) (hα : 0 ≤ α)
    (h : ∀ (k : ℕ) (ζ q : ℕ → ℝ), IsStepPath k ζ q → q k ≤ 1 →
      stepPathRecursion f 1 k ζ q ≤ stepPathRecursion g 1 k ζ q + ε) :
    perceptronParisiValue f α ≤ perceptronParisiValue g α + α * ε :=
  isingParisiValue_le_add (mul_integral_le_mul_stepPathRecursion hf hfi hfe hα)
    (mul_integral_le_mul_stepPathRecursion hg hgi hge hα) fun k ζ q hq hq1 => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (h k ζ q hq hq1) hα

/-- A measurable function of linear growth and its exponential are integrable for the Gaussian
law. -/
theorem integrable_and_integrable_exp_of_isBigO (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) : Integrable f (gaussianReal 0 1) ∧
      Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1) :=
  ⟨by simpa using integrable_comp_gaussianReal_of_isBigO hf hO 0 1,
    by simpa using integrable_exp_mul_comp_gaussianReal_of_isBigO hf hO 1 0 1⟩

/-- **The variational value is finite** for measurable functions of linear growth. -/
theorem coe_perceptronParisiValue (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hα : 0 ≤ α) : (perceptronParisiValue f α : EReal) =
      ⨅ (k : ℕ) (ζ : ℕ → ℝ) (q : ℕ → ℝ) (_ : IsStepPath k ζ q) (_ : q k ≤ 1),
        ((α * stepPathRecursion f 1 k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q) :=
  have h := integrable_and_integrable_exp_of_isBigO hf hO
  coe_perceptronParisiValue_of_integrable hf h.1 h.2 hα

/-- The variational value is at most the value of the functional at any step path. -/
theorem perceptronParisiValue_le_stepPathRecursion_add_isingEntropy (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) (hα : 0 ≤ α) (h : IsStepPath k ζ q) (hq : q k ≤ 1) :
    (perceptronParisiValue f α : EReal) ≤
      ((α * stepPathRecursion f 1 k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q) :=
  have hi := integrable_and_integrable_exp_of_isBigO hf hO
  perceptronParisiValue_le_stepPathRecursion_add_isingEntropy_of_integrable hf hi.1 hi.2 hα h hq

/-- **The lower bound by the mean:** `α 𝔼 f(G) ≤ 𝒫(α)`. -/
theorem mul_integral_le_perceptronParisiValue (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hα : 0 ≤ α) : α * ∫ y, f y ∂gaussianReal 0 1 ≤ perceptronParisiValue f α :=
  have h := integrable_and_integrable_exp_of_isBigO hf hO
  (perceptronParisiValue_mem_Icc_of_integrable hf h.1 h.2 hα).1

/-- **The lower bound in (2.10):** `-α ‖f‖ ≤ 𝒫(α)` for a bounded measurable activation. -/
theorem neg_mul_le_perceptronParisiValue (hf : Measurable f) (hC : ∀ x, |f x| ≤ C) (hα : 0 ≤ α) :
    -(α * C) ≤ perceptronParisiValue f α := by
  refine le_trans ?_ (mul_integral_le_perceptronParisiValue hf
    (isBigO_one_add_abs_of_forall_abs_le hC) hα)
  rw [← mul_neg]
  refine mul_le_mul_of_nonneg_left (neg_le_of_abs_le ?_) hα
  simpa using norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1) (f := f) (ae_of_all _ hC)

/-- **The annealed bound in (2.10):** `𝒫(α) ≤ α log 𝔼 exp f(G)`. -/
theorem perceptronParisiValue_le (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hα : 0 ≤ α) :
    perceptronParisiValue f α ≤ α * Real.log (∫ y, Real.exp (f y) ∂gaussianReal 0 1) :=
  have h := integrable_and_integrable_exp_of_isBigO hf hO
  (perceptronParisiValue_mem_Icc_of_integrable hf h.1 h.2 hα).2

/-! ### The replica-symmetric functional -/

/-- **The replica-symmetric functional is the functional at constant paths,** up to `log 2`. For the
constant paths `q` and `r`, `F(α, r, q) = log 2 + α V(q) + ℓ(r) + ½ r q`. The term `log 2` appears
because `perceptronRSFunctional` belongs to the sum over the spins, and the variational formula to
the uniform mean over the spins. -/
theorem perceptronRSFunctional_eq_stepPathRecursion_add (f : ℝ → ℝ) (α : ℝ) {r s : ℝ} (hr : 0 ≤ r)
    (hs : 0 ≤ s) : perceptronRSFunctional f α r s = Real.log 2 +
      (α * stepPathRecursion f 1 1 (fun p => p) (fun p => if p = 0 then 0 else s) +
        (isingFieldFunctional 1 (fun p => p) (fun p => if p = 0 then 0 else r) + r * s / 2)) := by
  rw [perceptronRSFunctional_eq_log_two_add, isingFieldFunctional_of_one_interval
    (isStepPath_const hr), stepPathRecursion_of_one_interval _ _ (isStepPath_const hs)]
  simp only [one_ne_zero, ite_false, mul_comm √r]
  ring

/-- **The replica-symmetric functional is a lower bound of the functional at a constant path** `s`,
for every field parameter `r ≥ 0`. -/
theorem perceptronRSFunctional_sub_log_two_le (f : ℝ → ℝ) (α : ℝ) {r s : ℝ} (hr : 0 ≤ r)
    (hs : 0 ≤ s) : ((perceptronRSFunctional f α r s - Real.log 2 : ℝ) : EReal) ≤
      ((α * stepPathRecursion f 1 1 (fun p => p) (fun p => if p = 0 then 0 else s) : ℝ) : EReal) +
        isingEntropy (stepPath 1 (fun p => p) fun p => if p = 0 then 0 else s) := by
  have hint : ∫ u in (0 : ℝ)..1, stepPath 1 (fun p => p) (fun p => if p = 0 then 0 else r) u *
      stepPath 1 (fun p => p) (fun p => if p = 0 then 0 else s) u = r * s := by
    rw [intervalIntegral.integral_congr (g := fun _ => r * s) fun u hu => by
      rw [uIcc_of_le zero_le_one] at hu
      simp only [stepPath_const _ hu.1]]
    simp
  have h := le_isingEntropy (stepPath 1 (fun p => p) fun p => if p = 0 then 0 else s)
    (isStepPath_const hr)
  rw [hint] at h
  rw [perceptronRSFunctional_eq_stepPathRecursion_add f α hr hs, add_sub_cancel_left, EReal.coe_add]
  exact add_le_add le_rfl h

end SpinGlasses

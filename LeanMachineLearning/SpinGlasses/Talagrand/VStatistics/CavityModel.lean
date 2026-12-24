/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Update
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.FDerivProdMeasurable
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.MillsRatio
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaComparison
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathEndpoints
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathExchangeable
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityDerivativeBound

/-!
# Book-facing cavity statements for the V-statistics model

This file completes the Chapter 5 Section 5.2--5.3 bridges between the general smart-path / cavity
machinery (`SmartPathDerivative`, `CavityPath`, `CavityDerivativeBound`) and the book's model data:

* **Two-body partial sums on arbitrary constraint subsets `K`:**
  helper lemmas directly for `c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S k₁) (S k₂)` (used for
  both the full system `K = univ` and the deleted systems `M - 3` and `M - 4`), including
  `abs_pairFieldSum_sub_of_subset` (with `pairFieldSum_erase_add`, `pairFieldSum_comp_perm` from
  `SmartPathDerivative`).
* **Gaussian row data:** permutation invariance (`gaussianRows_map_perm`), standard Gaussian
  coordinates (`isStdGaussianCoord_gaussianRows`), and entry integrability
  (`integrable_gaussianRows_entry`).
* **Terminal `t = 1` identity:** `integral_integral_pi_smartPathFieldEnergy_one_eq` for a general
  field energy `V`, and `integral_integral_pi_pairFieldEnergy_one_eq` for the V-statistics model.
* **Second half of Lemma 5.3.3 (`(5.38)`):**
  `integral_integral_pi_tilted_deleted_pairFieldEnergy_le_exp_mul` compares the deleted
  `K = univ \ J` system with `ν_t`, and
  `integral_integral_pi_tilted_pairFieldEnergy_le_exp_mul_deleted` gives the reverse bound.
* **Specialization of `(5.37)` to `B_v f` from `(5.36)`:** via `ReplicaFieldObservable` combinators
  (`replicaFieldObservable_of_coords`, `ReplicaFieldObservable.mul`,
  `ReplicaFieldObservable.mul_spin`) and `PairPotentialTwo`, giving
  `exists_replicaFieldObservable_pairTriple` (the observable `B_v f` with its dominations).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal

namespace SpinGlasses

section PairPartialSum

variable {κ : Type*} [DecidableEq κ]

/-- Measurability of the two-body partial sum on a finite subset `K` of constraints. -/
theorem measurable_pairFieldSum {u : ℝ → ℝ → ℝ} (hu : Measurable (uncurry u))
    (c : ℝ) (K : Finset κ) [MeasurableSpace (κ → ℝ)]
    (hcoord : ∀ k : κ, Measurable fun S : κ → ℝ => S k) :
    Measurable fun S : κ → ℝ => c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S k₁) (S k₂) :=
  (Finset.measurable_sum K fun k₁ _ =>
    Finset.measurable_sum (K.erase k₁) fun k₂ _ =>
      hu.comp ((hcoord k₁).prodMk (hcoord k₂))).const_mul (c / 2)

/-- Uniform bound on the two-body partial sum over `K`. -/
theorem abs_pairFieldSum_le {c D : ℝ} {u : ℝ → ℝ → ℝ} (hu : ∀ x y, |u x y| ≤ D)
    (K : Finset κ) (S : κ → ℝ) :
    |c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S k₁) (S k₂)| ≤ |c| / 2 * K.card ^ 2 * D := by
  rw [abs_mul, abs_div, abs_two]
  have hsum : |∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S k₁) (S k₂)| ≤ K.card ^ 2 * D := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun k₁ _ => (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset k₁ K)
        fun _ _ _ => abs_nonneg _).trans
        (Finset.sum_le_sum fun k₂ _ => hu (S k₁) (S k₂)))).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]
  calc |c| / 2 * |∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S k₁) (S k₂)|
      ≤ |c| / 2 * (K.card ^ 2 * D) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- The V-statistics field energy of a jointly measurable `u` is measurable. -/
theorem measurable_pairFieldEnergy {M : ℕ} {u : ℝ → ℝ → ℝ} (hu : Measurable (uncurry u))
    (c : ℝ) : Measurable (pairFieldEnergy (M := M) c u) :=
  measurable_pairFieldSum hu c Finset.univ measurable_pi_apply

/-- The V-statistics field energy of `M` constraints is at most `|c| M² D / 2`. -/
theorem abs_pairFieldEnergy_le {M : ℕ} {c D : ℝ} {u : ℝ → ℝ → ℝ} (hu : ∀ x y, |u x y| ≤ D)
    (S : Fin M → ℝ) : |pairFieldEnergy c u S| ≤ |c| / 2 * (M : ℝ) ^ 2 * D := by
  simpa only [pairFieldEnergy_def, card_univ, Fintype.card_fin] using
    abs_pairFieldSum_le (c := c) hu univ S

/-- Comparing two-body field sums for `K₀ ⊆ K₁`. Terms inside `K₀` cancel identically, leaving at
most `2 |K₁ \ K₀| |K₁|` ordered pairs and the sharp bound `|c| * (K₁ \ K₀).card * K₁.card * D`
(with `c = 1/N`, `|K₁ \ K₀| = 3`: `3 α D`). -/
theorem abs_pairFieldSum_sub_of_subset {c D : ℝ} {u : ℝ → ℝ → ℝ} (hu : ∀ x y, |u x y| ≤ D)
    {K₀ K₁ : Finset κ} (hsub : K₀ ⊆ K₁) (S : κ → ℝ) :
    |c / 2 * (∑ k₁ ∈ K₁, ∑ k₂ ∈ K₁.erase k₁, u (S k₁) (S k₂)) -
        c / 2 * (∑ k₁ ∈ K₀, ∑ k₂ ∈ K₀.erase k₁, u (S k₁) (S k₂))| ≤
      |c| * (K₁ \ K₀).card * K₁.card * D := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu 0 0)
  have hsplit₁ :
      ∑ k₁ ∈ K₁, ∑ k₂ ∈ K₁.erase k₁, u (S k₁) (S k₂) =
        (∑ k₁ ∈ K₁ \ K₀, ∑ k₂ ∈ K₁.erase k₁, u (S k₁) (S k₂)) +
          ∑ k₁ ∈ K₀, ∑ k₂ ∈ K₁.erase k₁, u (S k₁) (S k₂) :=
    (Finset.sum_sdiff hsub).symm
  have hrow (k₁ : κ) :
      ∑ k₂ ∈ K₁.erase k₁, u (S k₁) (S k₂) =
        (∑ k₂ ∈ K₁.erase k₁ \ K₀.erase k₁, u (S k₁) (S k₂)) +
          ∑ k₂ ∈ K₀.erase k₁, u (S k₁) (S k₂) :=
    (Finset.sum_sdiff (Finset.erase_subset_erase k₁ hsub)).symm
  have hdiff :
      (∑ k₁ ∈ K₁, ∑ k₂ ∈ K₁.erase k₁, u (S k₁) (S k₂)) -
          (∑ k₁ ∈ K₀, ∑ k₂ ∈ K₀.erase k₁, u (S k₁) (S k₂)) =
        (∑ k₁ ∈ K₁ \ K₀, ∑ k₂ ∈ K₁.erase k₁, u (S k₁) (S k₂)) +
          ∑ k₁ ∈ K₀, ∑ k₂ ∈ K₁.erase k₁ \ K₀.erase k₁, u (S k₁) (S k₂) := by
    rw [hsplit₁]
    simp_rw [hrow, Finset.sum_add_distrib]
    ring
  have hb₁ :
      |∑ k₁ ∈ K₁ \ K₀, ∑ k₂ ∈ K₁.erase k₁, u (S k₁) (S k₂)| ≤
        ((K₁ \ K₀).card : ℝ) * K₁.card * D := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun k₁ _ => (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset k₁ K₁)
        fun _ _ _ => abs_nonneg _).trans
        (Finset.sum_le_sum fun k₂ _ => hu (S k₁) (S k₂)))).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hsdiff_sub (k₁ : κ) : K₁.erase k₁ \ K₀.erase k₁ ⊆ K₁ \ K₀ := by
    intro k₂ hk₂
    simp only [Finset.mem_sdiff, Finset.mem_erase] at hk₂ ⊢
    exact ⟨hk₂.1.2, fun hk => hk₂.2 ⟨hk₂.1.1, hk⟩⟩
  have hb₂ :
      |∑ k₁ ∈ K₀, ∑ k₂ ∈ K₁.erase k₁ \ K₀.erase k₁, u (S k₁) (S k₂)| ≤
        ((K₁ \ K₀).card : ℝ) * K₁.card * D := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun k₁ _ => (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (hsdiff_sub k₁)
        fun _ _ _ => abs_nonneg _).trans
        (Finset.sum_le_sum fun k₂ _ => hu (S k₁) (S k₂)))).trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hK₀K₁ : (K₀.card : ℝ) ≤ K₁.card := by exact_mod_cast Finset.card_le_card hsub
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (K₁ \ K₀).card) hD]
  rw [← mul_sub, abs_mul, abs_div, abs_two, hdiff]
  have hsum : |(∑ k₁ ∈ K₁ \ K₀, ∑ k₂ ∈ K₁.erase k₁, u (S k₁) (S k₂)) +
      ∑ k₁ ∈ K₀, ∑ k₂ ∈ K₁.erase k₁ \ K₀.erase k₁, u (S k₁) (S k₂)| ≤
      2 * ((K₁ \ K₀).card : ℝ) * K₁.card * D :=
    (abs_add_le _ _).trans (by linarith)
  calc |c| / 2 * |(∑ k₁ ∈ K₁ \ K₀, ∑ k₂ ∈ K₁.erase k₁, u (S k₁) (S k₂)) +
          ∑ k₁ ∈ K₀, ∑ k₂ ∈ K₁.erase k₁ \ K₀.erase k₁, u (S k₁) (S k₂)|
      ≤ |c| / 2 * (2 * ((K₁ \ K₀).card : ℝ) * K₁.card * D) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

end PairPartialSum

section PairFieldPotentialOn

/-- **The subset V-statistics energy satisfies `SmartPathFieldPotential`** on any subset
`K : Finset (Fin M)`, with partials `c ∑_{k' ∈ K.erase k} w(S_k, S_{k'})` for `k ∈ K` (and `0`
outside `K`), second partials `c ∑_{k' ∈ K.erase k} w₁(S_k, S_{k'})`, and bounds
`|V| ≤ |c| |K|² D / 2`, `|∂_k V|, |∂_k ∂_k V| ≤ |c| |K| D`. -/
theorem PairPotential.toFieldOn {M : ℕ} {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotential u w w₁ D) (c : ℝ) (K : Finset (Fin M)) :
    let V : (Fin M → ℝ) → ℝ :=
      fun S => c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S k₁) (S k₂)
    let V' : Fin M → (Fin M → ℝ) → ℝ :=
      fun k S => if k ∈ K then c * ∑ k' ∈ K.erase k, w (S k) (S k') else 0
    let V'' : Fin M → (Fin M → ℝ) → ℝ :=
      fun k S => if k ∈ K then c * ∑ k' ∈ K.erase k, w₁ (S k) (S k') else 0
    SmartPathFieldPotential V V' V''
      (|c| * (K.card : ℝ) ^ 2 * D / 2) (|c| * (K.card : ℝ) * D) (|c| * (K.card : ℝ) * D) := by
  intro V V' V''
  have hD : 0 ≤ D := hu.D_nonneg
  refine
    { hasFDerivAt := fun S => ?_
      hasDerivAt_partial := fun k S => ?_
      abs_le := fun S => ?_
      abs_partial_le := fun k S => ?_
      abs_partial₂_le := fun k S => ?_ }
  · have h := (HasFDerivAt.fun_sum (u := K) fun k₁ _ =>
        HasFDerivAt.fun_sum (u := K.erase k₁) fun k₂ _ =>
        hu.hasFDerivAt_comp_apply S k₁ k₂).const_mul (c / 2)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
    simp only [_root_.smul_apply, _root_.sum_apply, _root_.add_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_add_distrib]
    have hswap : (∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, w (S k₂) (S k₁) * h k₂) =
        ∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, w (S k₁) (S k₂) * h k₁ := by
      have hfil (g : Fin M → Fin M → ℝ) :
          (∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, g k₁ k₂) =
            ∑ k₁ ∈ K, ∑ k₂ ∈ K, if k₂ ≠ k₁ then g k₁ k₂ else 0 :=
        Finset.sum_congr rfl fun k₁ _ => by
          rw [← Finset.filter_ne', Finset.sum_filter]
      rw [hfil, Finset.sum_comm, hfil]
      refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
      by_cases heq : k₁ = k₂
      · subst heq; simp
      · simp [heq, Ne.symm heq]
    rw [hswap, ← two_mul, ← mul_assoc, div_mul_cancel₀ _ two_ne_zero, Finset.mul_sum,
      ← Finset.sum_subset (Finset.subset_univ K) (fun k _ hk => by simp [V', hk])]
    refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
    simp only [V', hk₁, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k₂ _ => by ring
  · by_cases hk : k ∈ K
    · simp only [V'', hk, ↓reduceIte]
      have h := (HasDerivAt.fun_sum fun k' (_ : k' ∈ K.erase k) =>
          hu.hasDerivAt_partial (S k) (S k')).const_mul c
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
      simp only [V', hk, ↓reduceIte, update_self]
      rw [Finset.sum_erase_apply_update K (fun _ => w r)]
    · simpa [V', V'', hk] using hasDerivAt_const (S k) (0 : ℝ)
  · have h := abs_pairFieldSum_le (c := c) (u := u) (D := D) hu.abs_le K S
    exact h.trans_eq (by ring)
  · dsimp only [V']
    split_ifs
    · rw [abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg c)
      refine (Finset.sum_le_card_nsmul _ _ D fun k' _ => hu.abs_partial_le _ _).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 Finset.card_erase_le) hD
    · rw [abs_zero]; positivity
  · dsimp only [V'']
    split_ifs
    · rw [abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg c)
      refine (Finset.sum_le_card_nsmul _ _ D fun k' _ => hu.abs_partial₂_le _ _).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 Finset.card_erase_le) hD
    · rw [abs_zero]; positivity
end PairFieldPotentialOn

section BookData

/-- I.i.d. standard Gaussian entries in an arbitrary product matrix are integrable. -/
theorem integrable_gaussianRows_entry {κ ι : Type*} [Fintype κ] [Fintype ι] (k : κ) (i : ι) :
    Integrable (fun g : κ → ι → ℝ => g k i)
      (Measure.pi fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have hid : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hrow : Integrable (fun row : ι → ℝ => row i)
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    integrable_comp_eval (μ := fun _ : ι => gaussianReal 0 1) hid
  exact integrable_comp_eval (μ := fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1)
    hrow

/-- I.i.d. product rows are exchangeable under constraint permutations. -/
theorem gaussianRows_map_perm {κ ι : Type*} [Fintype κ] [Fintype ι] (π : Equiv.Perm κ) :
    (Measure.pi fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1).map
        (fun g : κ → ι → ℝ => fun l => g (π l)) =
      Measure.pi fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1 := by
  have hmp := measurePreserving_pi_comp_injective
    (Measure.pi fun _ : ι => gaussianReal 0 1) π.injective
  exact hmp.map_eq

end BookData

section TerminalEndpoint

universe uR

/-- **Terminal identity `ν_1(F) = ν(F)` for a general field energy and spin/field observable.**
At `t = 1`, `smartPathField 1` matches the `(N + 1)`-spin constraint fields and
`smartPathFieldEnergy` yields the `(N + 1)`-spin Gibbs law with field energy `V`. -/
theorem integral_integral_pi_smartPathFieldEnergy_one_field_eq {N M : ℕ} {R : Type uR}
    [Fintype R] (V : (Fin M → ℝ) → ℝ) (v : ℝ≥0)
    (F : (R → Fin (N + 1) → ℤˣ) → (R → Fin M → ℝ) → ℝ) :
    let P := smartPathDisorder
      (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1) v
    ∫ ω, ∫ x : R → SmartPathState N M,
        F (fun r => Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (x r).1.1 (x r).1.2)
          (fun r => smartPathField 1 ω (x r))
        ∂(Measure.pi fun _ : R => (smartPathBase N M).tilted (smartPathFieldEnergy V 1 ω)) ∂P =
      ∫ g : Fin M → Fin (N + 1) → ℝ, ∫ σ : R → Fin (N + 1) → ℤˣ,
        F σ (fun r k => (Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g k i * ((σ r i : ℤ) : ℝ))
        ∂(Measure.pi fun _ : R =>
          (Measure.count : Measure (Fin (N + 1) → ℤˣ)).tilted
            fun τ : Fin (N + 1) → ℤˣ =>
              V fun k => (Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g k i * ((τ i : ℤ) : ℝ))
        ∂(Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) := by
  intro P
  let γ₁ : Measure ℝ := gaussianReal 0 1
  let Ψ : (Fin M → Fin N → ℝ) × (Fin M → ℝ) → ℝ := fun ga =>
    ∫ x : R → SmartPathState N M,
      F (fun r => Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (x r).1.1 (x r).1.2)
        (fun r => smartPathField 1 (ga, 0) (x r))
      ∂(Measure.pi fun _ : R => (smartPathBase N M).tilted (smartPathFieldEnergy V 1 (ga, 0)))
  have hpt_y (ω : SmartPathDisorder N M) :
      (∫ x : R → SmartPathState N M,
        F (fun r => Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (x r).1.1 (x r).1.2)
          (fun r => smartPathField 1 ω (x r))
        ∂(Measure.pi fun _ : R => (smartPathBase N M).tilted (smartPathFieldEnergy V 1 ω))) =
      Ψ ω.1 := by
    dsimp only [Ψ]
    have hEn : smartPathFieldEnergy V 1 ω = smartPathFieldEnergy V 1 (ω.1, 0) := by
      funext x
      simp [smartPathFieldEnergy_eq, smartPathField_eq, smartPathFieldNoAux_eq]
    have hFd (x : SmartPathState N M) :
        smartPathField 1 ω x = smartPathField 1 (ω.1, 0) x := rfl
    simp_rw [hEn, hFd]
  simp_rw [hpt_y]
  dsimp only [P]
  rw [smartPathDisorder_eq, integral_prod_fun_fst_of_isProbabilityMeasure]
  rw [← integral_pi_pi_finSuccProd (fun _ : Fin M => γ₁) N Ψ]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  dsimp only [Ψ]
  have hfield (σ : SmartPathState N M) (k : Fin M) :
      smartPathField 1 ((fun k i => g k i.castSucc, fun k => g k (Fin.last N)), (0 : ℝ)) σ k =
        (Real.sqrt (N + 1 : ℕ))⁻¹ *
          ∑ i, g k i * (((Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) σ.1.1 σ.1.2) i : ℤ) : ℝ) := by
    rw [smartPathField_eq, smartPathFieldNoAux_eq]
    have hsqrt : Real.sqrt (1 / ((N : ℝ) + 1)) = (Real.sqrt (N + 1 : ℕ))⁻¹ := by
      rw [one_div, Real.sqrt_inv]
      push_cast; rfl
    simp only [sub_self, zero_div, Real.sqrt_zero, zero_mul, add_zero, hsqrt, Fin.sum_univ_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last, mul_add, mul_assoc]
  have heq_int : (∫ x : R → SmartPathState N M,
      F (fun r => Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (x r).1.1 (x r).1.2)
        (fun r => smartPathField 1 ((fun k i => g k i.castSucc, fun k => g k (Fin.last N)), 0)
          (x r))
      ∂(Measure.pi fun _ : R => (smartPathBase N M).tilted (smartPathFieldEnergy V 1
        ((fun k i => g k i.castSucc, fun k => g k (Fin.last N)), 0)))) =
      ∫ x : R → SmartPathState N M,
        F (fun r => Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (x r).1.1 (x r).1.2)
          (fun r k => (Real.sqrt (N + 1 : ℕ))⁻¹ *
            ∑ i, g k i * (((Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ)
              (x r).1.1 (x r).1.2) i : ℤ) : ℝ))
        ∂(Measure.pi fun _ : R => (smartPathBase N M).tilted (smartPathFieldEnergy V 1
          ((fun k i => g k i.castSucc, fun k => g k (Fin.last N)), 0))) := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    exact congrArg (F _) (funext fun r => funext fun k => hfield (x r) k)
  rw [heq_int]
  exact integral_pi_smartPathFieldEnergy_one V g 0
    (fun σ => F σ (fun r k => (Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g k i * ((σ r i : ℤ) : ℝ)))

/-- **Terminal identity `ν_1(F) = ν(F)` for a general field energy.** Specialization of
`integral_integral_pi_smartPathFieldEnergy_one_field_eq` to spin-only observables. -/
theorem integral_integral_pi_smartPathFieldEnergy_one_eq {N M : ℕ} {R : Type uR} [Fintype R]
    (V : (Fin M → ℝ) → ℝ) (v : ℝ≥0) (F : (R → Fin (N + 1) → ℤˣ) → ℝ) :
    let P := smartPathDisorder
      (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1) v
    ∫ ω, ∫ x : R → SmartPathState N M,
        F (fun r => Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (x r).1.1 (x r).1.2)
        ∂(Measure.pi fun _ : R => (smartPathBase N M).tilted (smartPathFieldEnergy V 1 ω)) ∂P =
      ∫ g : Fin M → Fin (N + 1) → ℝ, ∫ σ : R → Fin (N + 1) → ℤˣ, F σ
        ∂(Measure.pi fun _ : R =>
          (Measure.count : Measure (Fin (N + 1) → ℤˣ)).tilted
            fun τ : Fin (N + 1) → ℤˣ =>
              V fun k => (Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g k i * ((τ i : ℤ) : ℝ))
        ∂(Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) :=
  integral_integral_pi_smartPathFieldEnergy_one_field_eq V v (fun σ _ => F σ)

/-- **Terminal `t = 1` identity for the V-statistics model (5.1)–(5.3).** -/
theorem integral_integral_pi_pairFieldEnergy_one_eq {N M : ℕ} {R : Type uR} [Fintype R]
    (c : ℝ) {u : ℝ → ℝ → ℝ} (hu : ∀ x y, u x y = u y x) (v : ℝ≥0)
    (F : (R → Fin (N + 1) → ℤˣ) → ℝ) :
    let P := smartPathDisorder
      (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1) v
    ∫ ω, ∫ x : R → SmartPathState N M,
        F (fun r => Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (x r).1.1 (x r).1.2)
        ∂(Measure.pi fun _ : R => (smartPathBase N M).tilted
          (smartPathFieldEnergy (pairFieldEnergy c u) 1 ω)) ∂P =
      ∫ g : Fin M → Fin (N + 1) → ℝ, ∫ σ : R → Fin (N + 1) → ℤˣ, F σ
        ∂(Measure.pi fun _ : R =>
          (Measure.count : Measure (Fin (N + 1) → ℤˣ)).tilted
            fun τ : Fin (N + 1) → ℤˣ =>
              c * ∑ p : Fin M × Fin M with p.1 < p.2,
                u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g p.1 i * ((τ i : ℤ) : ℝ))
                  ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g p.2 i * ((τ i : ℤ) : ℝ)))
        ∂(Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) := by
  have h := integral_integral_pi_smartPathFieldEnergy_one_eq (N := N) (M := M) (R := R)
    (pairFieldEnergy c u) v F
  simp_rw [pairFieldEnergy_eq_sum_lt c hu] at h
  exact h

end TerminalEndpoint

section DeletedComparison

variable {N M : ℕ}

/-- **Second half of Lemma 5.3.3, Eq. (5.38):** comparing any deleted-energy smart-path system
`V_del` with the full system `V` when `|V - V_del| ≤ δ`. -/
theorem integral_integral_pi_tilted_deleted_le_exp_mul {R : Type*} [Fintype R]
    {V V_del : (Fin M → ℝ) → ℝ} (hVm : Measurable V) (hVdm : Measurable V_del) {B : ℝ}
    (hB : ∀ S, V S ≤ B) {δ : ℝ} (hδ : ∀ S, |V S - V_del S| ≤ δ)
    (t : ℝ) {P : Measure (SmartPathDisorder N M)} [IsProbabilityMeasure P]
    (f : (R → PerceptronSpin N) → ℝ) (hf0 : ∀ σ, 0 ≤ f σ) :
    ∫ ω, ∫ σ, f (fun r => (σ r).1) ∂(Measure.pi fun _ : R =>
        (smartPathBase N M).tilted (smartPathFieldEnergy V_del t ω)) ∂P ≤
      Real.exp (2 * Fintype.card R * δ) *
        ∫ ω, ∫ σ, f (fun r => (σ r).1) ∂(Measure.pi fun _ : R =>
          (smartPathBase N M).tilted (smartPathFieldEnergy V t ω)) ∂P := by
  obtain ⟨K, hK⟩ := exists_abs_le_of_finite f
  have hG : Measurable fun p : SmartPathDisorder N M × (R → SmartPathState N M) =>
      f fun r => (p.2 r).1 := (measurable_of_finite f).comp (by fun_prop)
  exact integral_integral_pi_tilted_le_exp_mul_of_abs_sub_le (ι := R)
    (μ := smartPathBase N M)
    (E₀ := fun ω => smartPathFieldEnergy V t ω)
    (E₁ := fun ω => smartPathFieldEnergy V_del t ω)
    (measurable_smartPathFieldEnergy hVm t) (measurable_smartPathFieldEnergy hVdm t)
    (B := fun ω => B + Real.sqrt (1 - t) * |ω.2|)
    (fun ω x => smartPathFieldEnergy_le hB t ω x)
    (fun ω x => by
      rw [smartPathFieldEnergy_eq, smartPathFieldEnergy_eq, add_sub_add_left_eq_sub, abs_sub_comm]
      exact hδ _)
    (P := P) hG (fun _ σ => hf0 _) (fun _ σ => (le_abs_self _).trans (hK _))

private theorem pairFieldSum_measurable_and_le {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotential u w w₁ D) (c : ℝ) (K : Finset (Fin M)) :
    Measurable (fun S : Fin M → ℝ => c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S k₁) (S k₂)) ∧
      ∀ S : Fin M → ℝ, c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S k₁) (S k₂) ≤
        |c| / 2 * (M : ℝ) ^ 2 * D := by
  refine ⟨measurable_pairFieldSum hu.measurable_uncurry c K measurable_pi_apply, fun S => ?_⟩
  have hK : (K.card : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
    have hle : (K.card : ℝ) ≤ M := by
      exact_mod_cast (Finset.card_le_univ K).trans_eq (Fintype.card_fin M)
    exact sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) K.card]) hle
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu.abs_le 0 0)
  exact ((le_abs_self _).trans (abs_pairFieldSum_le hu.abs_le K S)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK (by positivity)) hD)

/-- Specialization of `integral_integral_pi_tilted_deleted_le_exp_mul` to the deleted two-body
sum on `K ⊆ univ` against `pairFieldEnergy c u`, with the sharp factor `exp (2 n |c| |Kᶜ| M D)`
(`= exp (6 n α D)` for `c = 1 / (N + 1)` and `|Kᶜ| = 3`). -/
theorem integral_integral_pi_tilted_deleted_pairFieldEnergy_le_exp_mul {R : Type*} [Fintype R]
    {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ} (hu : PairPotential u w w₁ D) (c : ℝ) (K : Finset (Fin M))
    (t : ℝ) (v : ℝ≥0) {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold]
    (f : (R → PerceptronSpin N) → ℝ) (hf0 : ∀ σ, 0 ≤ f σ) :
    let P := smartPathDisorder Pold v
    let V_del (S : Fin M → ℝ) := c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S k₁) (S k₂)
    ∫ ω, ∫ σ, f (fun r => (σ r).1) ∂(Measure.pi fun _ : R =>
        (smartPathBase N M).tilted (smartPathFieldEnergy V_del t ω)) ∂P ≤
      Real.exp (2 * Fintype.card R * (|c| * ((Finset.univ \ K).card : ℝ) * M * D)) *
        ∫ ω, ∫ σ, f (fun r => (σ r).1) ∂(Measure.pi fun _ : R =>
          (smartPathBase N M).tilted (smartPathFieldEnergy (pairFieldEnergy c u) t ω)) ∂P := by
  obtain ⟨hVdm, -⟩ := pairFieldSum_measurable_and_le (M := M) hu c K
  obtain ⟨hVm, hB⟩ := pairFieldSum_measurable_and_le (M := M) hu c Finset.univ
  have hVm' : Measurable (pairFieldEnergy c u) := hVm
  have hB' : ∀ S, pairFieldEnergy c u S ≤ |c| / 2 * (M : ℝ) ^ 2 * D := hB
  refine integral_integral_pi_tilted_deleted_le_exp_mul hVm' hVdm hB' (fun S => ?_) t f hf0
  simpa [pairFieldEnergy_def, Fintype.card_fin] using
    abs_pairFieldSum_sub_of_subset hu.abs_le (Finset.subset_univ K) S

/-- **Reverse direction in (5.38):** `ν_t(f) ≤ exp (2 n |c| |Kᶜ| M D) E⟨f⟩_{t,~}` for `f ≥ 0`. -/
theorem integral_integral_pi_tilted_pairFieldEnergy_le_exp_mul_deleted {R : Type*} [Fintype R]
    {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ} (hu : PairPotential u w w₁ D) (c : ℝ) (K : Finset (Fin M))
    (t : ℝ) (v : ℝ≥0) {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold]
    (f : (R → PerceptronSpin N) → ℝ) (hf0 : ∀ σ, 0 ≤ f σ) :
    let P := smartPathDisorder Pold v
    let V_del (S : Fin M → ℝ) := c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S k₁) (S k₂)
    ∫ ω, ∫ σ, f (fun r => (σ r).1) ∂(Measure.pi fun _ : R =>
        (smartPathBase N M).tilted (smartPathFieldEnergy (pairFieldEnergy c u) t ω)) ∂P ≤
      Real.exp (2 * Fintype.card R * (|c| * ((Finset.univ \ K).card : ℝ) * M * D)) *
        ∫ ω, ∫ σ, f (fun r => (σ r).1) ∂(Measure.pi fun _ : R =>
          (smartPathBase N M).tilted (smartPathFieldEnergy V_del t ω)) ∂P := by
  obtain ⟨hVdm, hBd⟩ := pairFieldSum_measurable_and_le (M := M) hu c K
  obtain ⟨hVm, -⟩ := pairFieldSum_measurable_and_le (M := M) hu c Finset.univ
  have hVm' : Measurable (pairFieldEnergy c u) := hVm
  exact integral_integral_pi_tilted_deleted_le_exp_mul hVdm hVm' hBd (fun S => by
    rw [abs_sub_comm]
    simpa [pairFieldEnergy_def, Fintype.card_fin] using
      abs_pairFieldSum_sub_of_subset hu.abs_le (Finset.subset_univ K) S) t f hf0

end DeletedComparison

section PairObservableComb

/-- Second-order partial-derivative hypotheses for `w : ℝ → ℝ → ℝ` (`PairPotentialTwo`),
extending `PairPotential`: `w` has Fréchet partials `(w₁, w₂)`, `w₁` has partials `(w₁₁, w₁₂)`,
and `w₂` has partials `(w₁₂, w₂₂)`, all bounded by `D` (the partials are then measurable, see
`PairPotentialTwo.measurable_w₂`). In Talagrand (5.4), `u`
has partials of order `≤ 6` bounded by `D`; (5.36)–(5.37) use order `≤ 3` (`w` plus order `≤ 2`
partials). -/
structure PairPotentialTwo (u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ) (D : ℝ) : Prop
    extends PairPotential u w w₁ D where
  hasFDerivAt_w : ∀ x y, HasFDerivAt (uncurry w)
    (w₁ x y • ContinuousLinearMap.fst ℝ ℝ ℝ + w₂ x y • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y)
  hasFDerivAt_w₁ : ∀ x y, HasFDerivAt (uncurry w₁)
    (w₁₁ x y • ContinuousLinearMap.fst ℝ ℝ ℝ + w₁₂ x y • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y)
  hasFDerivAt_w₂ : ∀ x y, HasFDerivAt (uncurry w₂)
    (w₁₂ x y • ContinuousLinearMap.fst ℝ ℝ ℝ + w₂₂ x y • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y)
  abs_w₂_le : ∀ x y, |w₂ x y| ≤ D
  abs_w₁₁_le : ∀ x y, |w₁₁ x y| ≤ D
  abs_w₁₂_le : ∀ x y, |w₁₂ x y| ≤ D
  abs_w₂₂_le : ∀ x y, |w₂₂ x y| ≤ D

namespace PairPotentialTwo

variable {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ}

/-- The partial `w₂` is measurable: it is a coefficient of the Fréchet derivative of `w`. -/
theorem measurable_w₂ (hu : PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D) : Measurable (uncurry w₂) :=
  (measurable_of_hasFDerivAt_fst_snd hu.hasFDerivAt_w).2

/-- The second partial `w₁₁` is measurable. -/
theorem measurable_w₁₁ (hu : PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D) :
    Measurable (uncurry w₁₁) :=
  (measurable_of_hasFDerivAt_fst_snd hu.hasFDerivAt_w₁).1

/-- The mixed second partial `w₁₂` is measurable. -/
theorem measurable_w₁₂ (hu : PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D) :
    Measurable (uncurry w₁₂) :=
  (measurable_of_hasFDerivAt_fst_snd hu.hasFDerivAt_w₁).2

/-- The second partial `w₂₂` is measurable. -/
theorem measurable_w₂₂ (hu : PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D) :
    Measurable (uncurry w₂₂) :=
  (measurable_of_hasFDerivAt_fst_snd hu.hasFDerivAt_w₂).2

end PairPotentialTwo

/-- Product of two `ReplicaFieldObservable`s preserves all regularity and derivative axioms. -/
theorem ReplicaFieldObservable.mul {X R ι : Type*} [MeasurableSpace X] [Fintype R] [Fintype ι]
    [DecidableEq ι] {Φ₁ Φ₂ : X → (R → ι → ℝ) → ℝ}
    {Φ₁' Φ₂' : ι → R → X → (R → ι → ℝ) → ℝ}
    {Φ₁'' Φ₂'' : ι → R → R → X → (R → ι → ℝ) → ℝ}
    {C₁ C₁' C₁'' C₂ C₂' C₂'' : ℝ}
    (h₁ : ReplicaFieldObservable Φ₁ Φ₁' Φ₁'' C₁ C₁' C₁'')
    (h₂ : ReplicaFieldObservable Φ₂ Φ₂' Φ₂'' C₂ C₂' C₂'') :
    ReplicaFieldObservable
      (fun x Y => Φ₁ x Y * Φ₂ x Y)
      (fun k r x Y => Φ₁' k r x Y * Φ₂ x Y + Φ₁ x Y * Φ₂' k r x Y)
      (fun k r₀ r x Y => Φ₁'' k r₀ r x Y * Φ₂ x Y + Φ₁' k r₀ x Y * Φ₂' k r x Y +
        Φ₁' k r x Y * Φ₂' k r₀ x Y + Φ₁ x Y * Φ₂'' k r₀ r x Y)
      (C₁ * C₂) (C₁' * C₂ + C₁ * C₂') (C₁'' * C₂ + C₁' * C₂' + C₁' * C₂' + C₁ * C₂'') where
  measurable := h₁.measurable.mul h₂.measurable
  measurable_partial := fun k r =>
    ((h₁.measurable_partial k r).mul h₂.measurable).add
      (h₁.measurable.mul (h₂.measurable_partial k r))
  measurable_partial₂ := fun k r r' =>
    ((((h₁.measurable_partial₂ k r r').mul h₂.measurable).add
      ((h₁.measurable_partial k r).mul (h₂.measurable_partial k r'))).add
      ((h₁.measurable_partial k r').mul (h₂.measurable_partial k r))).add
      (h₁.measurable.mul (h₂.measurable_partial₂ k r r'))
  abs_le := fun x Y =>
    abs_mul_le_mul_of_abs_le (h₁.abs_le x Y) (h₂.abs_le x Y)
  abs_partial_le := fun k r x Y => by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact abs_mul_le_mul_of_abs_le (h₁.abs_partial_le k r x Y) (h₂.abs_le x Y)
    · exact abs_mul_le_mul_of_abs_le (h₁.abs_le x Y) (h₂.abs_partial_le k r x Y)
  abs_partial₂_le := fun k r r' x Y => by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
    · exact abs_mul_le_mul_of_abs_le (h₁.abs_partial₂_le k r r' x Y) (h₂.abs_le x Y)
    · exact abs_mul_le_mul_of_abs_le (h₁.abs_partial_le k r x Y) (h₂.abs_partial_le k r' x Y)
    · exact abs_mul_le_mul_of_abs_le (h₁.abs_partial_le k r' x Y) (h₂.abs_partial_le k r x Y)
    · exact abs_mul_le_mul_of_abs_le (h₁.abs_le x Y) (h₂.abs_partial₂_le k r r' x Y)
  hasFDerivAt := fun x Y => by
    refine ((h₁.hasFDerivAt x Y).mul (h₂.hasFDerivAt x Y)).congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, add_apply, FunLike.coe_sum, ContinuousLinearMap.coe_comp,
      Pi.smul_apply, Finset.sum_apply, comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    have hmul₁ : Φ₁ x Y * ∑ r : R, ∑ k : ι, Φ₂' k r x Y * v r k =
        ∑ r : R, ∑ k : ι, (Φ₁ x Y * Φ₂' k r x Y) * v r k := by
      simp_rw [Finset.mul_sum, mul_assoc]
    have hmul₂ : Φ₂ x Y * ∑ r : R, ∑ k : ι, Φ₁' k r x Y * v r k =
        ∑ r : R, ∑ k : ι, (Φ₁' k r x Y * Φ₂ x Y) * v r k := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring
    have hadd (r : R) : ∑ k : ι, (Φ₁' k r x Y * Φ₂ x Y + Φ₁ x Y * Φ₂' k r x Y) * v r k =
        (∑ k : ι, (Φ₁' k r x Y * Φ₂ x Y) * v r k) +
          ∑ k : ι, (Φ₁ x Y * Φ₂' k r x Y) * v r k := by
      simp_rw [add_mul, Finset.sum_add_distrib]
    simp_rw [hadd, Finset.sum_add_distrib]
    linarith [hmul₁, hmul₂]
  hasDerivAt_partial := fun k r₀ x Y c => by
    have hd1 := h₁.hasDerivAt_partial k r₀ x Y c
    have hd2 := h₂.hasDerivAt_line k x Y c
    have hd3 := h₁.hasDerivAt_line k x Y c
    have hd4 := h₂.hasDerivAt_partial k r₀ x Y c
    refine ((hd1.mul hd2).add (hd3.mul hd4)).congr_deriv ?_
    simp_rw [mul_zero, add_zero, update_eq_self, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring

/-- Multiplying a `ReplicaFieldObservable` by a bounded measurable factor of `x` only. -/
theorem ReplicaFieldObservable.mul_spin {X R ι : Type*} [MeasurableSpace X] [Fintype R]
    [Fintype ι] [DecidableEq ι] {Φ : X → (R → ι → ℝ) → ℝ} {Φ' : ι → R → X → (R → ι → ℝ) → ℝ}
    {Φ'' : ι → R → R → X → (R → ι → ℝ) → ℝ} {C C' C'' : ℝ}
    (h : ReplicaFieldObservable Φ Φ' Φ'' C C' C'') {f : X → ℝ} (hf : Measurable f) {Cf : ℝ}
    (hfb : ∀ x, |f x| ≤ Cf) :
    ReplicaFieldObservable
      (fun x Y => Φ x Y * f x)
      (fun k r x Y => Φ' k r x Y * f x)
      (fun k r₀ r x Y => Φ'' k r₀ r x Y * f x)
      (C * Cf) (C' * Cf) (C'' * Cf) where
  measurable := h.measurable.mul (hf.comp measurable_fst)
  measurable_partial := fun k r => (h.measurable_partial k r).mul (hf.comp measurable_fst)
  measurable_partial₂ := fun k r r' =>
    (h.measurable_partial₂ k r r').mul (hf.comp measurable_fst)
  abs_le := fun x Y =>
    abs_mul_le_mul_of_abs_le (h.abs_le x Y) (hfb x)
  abs_partial_le := fun k r x Y =>
    abs_mul_le_mul_of_abs_le (h.abs_partial_le k r x Y) (hfb x)
  abs_partial₂_le := fun k r r' x Y =>
    abs_mul_le_mul_of_abs_le (h.abs_partial₂_le k r r' x Y) (hfb x)
  hasFDerivAt := fun x Y => by
    refine ((h.hasFDerivAt x Y).mul_const (f x)).congr_fderiv ?_
    ext v
    simp only [FunLike.coe_sum, ContinuousLinearMap.coe_comp, FunLike.coe_smul, Pi.smul_apply,
      Finset.sum_apply, comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  hasDerivAt_partial := fun k r₀ x Y c => by
    refine ((h.hasDerivAt_partial k r₀ x Y c).mul_const (f x)).congr_deriv ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by ring

/-- **The chain rule along a line that moves one field coordinate of all replicas.** If `g` is a
function of the field coordinates `e i = (r, k')`, `i ∈ κ`, and every field `Y r` moves in the
coordinate `k` with speed `c r`, only the indices `i` with `(e i).2 = k` contribute. -/
theorem hasDerivAt_comp_coords_update {R ι κ : Type*} [Fintype R] [Finite ι] [DecidableEq ι]
    [DecidableEq R] [Fintype κ] (e : κ → R × ι) {g : (κ → ℝ) → ℝ} {g' : κ → ℝ} (Y : R → ι → ℝ)
    (hg : HasFDerivAt g (∑ i, g' i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) i)
      fun i => Y (e i).1 (e i).2) (k : ι) (c : R → ℝ) :
    HasDerivAt (fun τ => g fun i => update (Y (e i).1) k (Y (e i).1 k + c (e i).1 * τ) (e i).2)
      (∑ r, c r * ∑ i, if (r, k) = e i then g' i else 0) 0 := by
  have := Fintype.ofFinite ι
  have hline (i : κ) := hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_update_add_mul Y k c)
    (e i).1) (e i).2
  refine (hg.comp_hasDerivAt_of_eq 0 (hasDerivAt_pi.2 hline) (by simp)).congr_deriv ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum, Pi.single_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : k = (e j).2 <;> simp [Prod.ext_iff, hj, Ne.symm, eq_comm, mul_comm]

/-- **A smooth function of finitely many field coordinates of the replicas.** For a family of
coordinates `(e i).2` of the replicas `(e i).1`, `i ∈ κ`, and a function `g` of `κ` variables with
bounded partial derivatives of first and second order, `Y ↦ g (i ↦ Y (e i).1 (e i).2)` is a
`ReplicaFieldObservable`. The partial in the coordinate `k` of the replica `r` collects the indices
`i` with `e i = (r, k)`. -/
theorem replicaFieldObservable_of_coords {X R ι κ : Type*} [MeasurableSpace X] [Fintype R]
    [Fintype ι] [DecidableEq ι] [DecidableEq R] [Fintype κ] (e : κ → R × ι) {g : (κ → ℝ) → ℝ}
    {g' : κ → (κ → ℝ) → ℝ} {g'' : κ → κ → (κ → ℝ) → ℝ} {D : ℝ}
    (hg : ∀ x, HasFDerivAt g
      (∑ i, g' i x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) i) x)
    (hg' : ∀ i x, HasFDerivAt (g' i)
      (∑ j, g'' i j x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) j) x)
    (hg''m : ∀ i j, Measurable (g'' i j)) (hgb : ∀ x, |g x| ≤ D) (hg'b : ∀ i x, |g' i x| ≤ D)
    (hg''b : ∀ i j x, |g'' i j x| ≤ D) :
    ReplicaFieldObservable (fun (_ : X) Y => g fun i => Y (e i).1 (e i).2)
      (fun k r _ Y => ∑ i, if (r, k) = e i then g' i fun i => Y (e i).1 (e i).2 else 0)
      (fun k r r' _ Y => ∑ i, if (r, k) = e i then
        ∑ j, if (r', k) = e j then g'' i j fun i => Y (e i).1 (e i).2 else 0 else 0)
      D (Fintype.card κ * D) (Fintype.card κ * (Fintype.card κ * D)) := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hgb 0)
  have hsum {f : κ → ℝ} {p : κ → Prop} [DecidablePred p] {K : ℝ} (hK : 0 ≤ K)
      (hf : ∀ i, |f i| ≤ K) : |∑ i, if p i then f i else 0| ≤ Fintype.card κ * K :=
    abs_sum_le_card_mul_of_abs_le _ fun i => by split_ifs; exacts [hf i, by rwa [abs_zero]]
  have hm {h : (κ → ℝ) → ℝ} (hh : Measurable h) :
      Measurable fun p : X × (R → ι → ℝ) => h fun i => p.2 (e i).1 (e i).2 :=
    hh.comp (by fun_prop)
  have hgm : Measurable g :=
    (continuous_iff_continuousAt.2 fun x => (hg x).continuousAt).measurable
  have hg'm (i : κ) : Measurable (g' i) :=
    (continuous_iff_continuousAt.2 fun x => (hg' i x).continuousAt).measurable
  have hite {p : Prop} [Decidable p] {h : X × (R → ι → ℝ) → ℝ} (hh : Measurable h) :
      Measurable fun x => if p then h x else 0 := by
    split_ifs; exacts [hh, measurable_const]
  refine ⟨hm hgm, fun k r => Finset.measurable_sum _ fun i _ => hite (hm (hg'm i)),
    fun k r r' => Finset.measurable_sum _ fun i _ => hite (Finset.measurable_sum _ fun j _ =>
      hite (hm (hg''m i j))), fun _ _ => hgb _, fun k r _ _ => hsum hD fun i => hg'b i _,
    fun k r r' _ _ => hsum (by positivity) fun i => hsum hD fun j => hg''b i j _,
    fun x Y => ?_, fun k r₀ x Y c => ?_⟩
  · refine ((hg _).comp Y (hasFDerivAt_pi.2 fun i => (((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : ι => ℝ) (e i).2).comp (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : R => ι → ℝ) (e i).1)).hasFDerivAt))).congr_fderiv ?_
    ext v
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.coe_comp, comp_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      ContinuousLinearMap.pi_apply, Finset.sum_mul, ite_mul, zero_mul]
    rw [← Fintype.sum_prod_type' (f := fun r k => ∑ i, if (r, k) = e i then
      g' i (fun i => Y (e i).1 (e i).2) * v r k else 0), Finset.sum_comm]
    simp only [Prod.mk.eta, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · have hi (i : κ) : HasDerivAt (fun τ => if (r₀, k) = e i then g' i fun i =>
          update (Y (e i).1) k (Y (e i).1 k + c (e i).1 * τ) (e i).2 else 0)
        (∑ r, c r * if (r₀, k) = e i then ∑ j, if (r, k) = e j then
          g'' i j fun i => Y (e i).1 (e i).2 else 0 else 0) 0 := by
      split_ifs
      · exact hasDerivAt_comp_coords_update e Y (hg' i _) k c
      · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    refine (HasDerivAt.fun_sum fun i _ => hi i).congr_deriv ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_comm

/-- Constant `ReplicaFieldObservable`: the case `f = const` of `replicaFieldObservable_of_spin`. -/
theorem replicaFieldObservable_const {X R ι : Type*} [MeasurableSpace X] [Fintype R]
    [Fintype ι] [DecidableEq ι] (c : ℝ) :
    ReplicaFieldObservable (fun (_ : X) (_ : R → ι → ℝ) => c)
      (fun _ _ _ _ => 0) (fun _ _ _ _ _ => 0) |c| 0 0 :=
  replicaFieldObservable_of_spin (f := fun _ : X => c) measurable_const fun _ => le_rfl

/-- Scaling a `ReplicaFieldObservable` by a real constant. -/
theorem ReplicaFieldObservable.smul {X R ι : Type*} [MeasurableSpace X] [Fintype R]
    [Fintype ι] [DecidableEq ι] {Φ : X → (R → ι → ℝ) → ℝ} {Φ' : ι → R → X → (R → ι → ℝ) → ℝ}
    {Φ'' : ι → R → R → X → (R → ι → ℝ) → ℝ} {C C' C'' : ℝ}
    (h : ReplicaFieldObservable Φ Φ' Φ'' C C' C'') (a : ℝ) :
    ReplicaFieldObservable (fun x Y => a * Φ x Y) (fun k r x Y => a * Φ' k r x Y)
      (fun k r₀ r x Y => a * Φ'' k r₀ r x Y) (|a| * C) (|a| * C') (|a| * C'') where
  measurable := measurable_const.mul h.measurable
  measurable_partial := fun k r => measurable_const.mul (h.measurable_partial k r)
  measurable_partial₂ := fun k r r' => measurable_const.mul (h.measurable_partial₂ k r r')
  abs_le := fun x Y => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h.abs_le x Y) (abs_nonneg a)
  abs_partial_le := fun k r x Y => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h.abs_partial_le k r x Y) (abs_nonneg a)
  abs_partial₂_le := fun k r r' x Y => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h.abs_partial₂_le k r r' x Y) (abs_nonneg a)
  hasFDerivAt := fun x Y => by
    refine ((h.hasFDerivAt x Y).const_mul a).congr_fderiv ?_
    ext v
    simp only [_root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.coe_comp, comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  hasDerivAt_partial := fun k r₀ x Y c => by
    refine ((h.hasDerivAt_partial k r₀ x Y c).const_mul a).congr_deriv ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- Sum of two `ReplicaFieldObservable`s. -/
theorem ReplicaFieldObservable.add {X R ι : Type*} [MeasurableSpace X] [Fintype R]
    [Fintype ι] [DecidableEq ι] {Φ₁ Φ₂ : X → (R → ι → ℝ) → ℝ}
    {Φ₁' Φ₂' : ι → R → X → (R → ι → ℝ) → ℝ}
    {Φ₁'' Φ₂'' : ι → R → R → X → (R → ι → ℝ) → ℝ}
    {C₁ C₁' C₁'' C₂ C₂' C₂'' : ℝ}
    (h₁ : ReplicaFieldObservable Φ₁ Φ₁' Φ₁'' C₁ C₁' C₁'')
    (h₂ : ReplicaFieldObservable Φ₂ Φ₂' Φ₂'' C₂ C₂' C₂'') :
    ReplicaFieldObservable
      (fun x Y => Φ₁ x Y + Φ₂ x Y)
      (fun k r x Y => Φ₁' k r x Y + Φ₂' k r x Y)
      (fun k r₀ r x Y => Φ₁'' k r₀ r x Y + Φ₂'' k r₀ r x Y)
      (C₁ + C₂) (C₁' + C₂') (C₁'' + C₂'') where
  measurable := h₁.measurable.add h₂.measurable
  measurable_partial := fun k r => (h₁.measurable_partial k r).add (h₂.measurable_partial k r)
  measurable_partial₂ := fun k r r' =>
    (h₁.measurable_partial₂ k r r').add (h₂.measurable_partial₂ k r r')
  abs_le := fun x Y => (abs_add_le _ _).trans (add_le_add (h₁.abs_le x Y) (h₂.abs_le x Y))
  abs_partial_le := fun k r x Y =>
    (abs_add_le _ _).trans (add_le_add (h₁.abs_partial_le k r x Y) (h₂.abs_partial_le k r x Y))
  abs_partial₂_le := fun k r r' x Y =>
    (abs_add_le _ _).trans
      (add_le_add (h₁.abs_partial₂_le k r r' x Y) (h₂.abs_partial₂_le k r r' x Y))
  hasFDerivAt := fun x Y => by
    refine ((h₁.hasFDerivAt x Y).add (h₂.hasFDerivAt x Y)).congr_fderiv ?_
    ext v
    simp only [add_apply, _root_.sum_apply, ContinuousLinearMap.coe_comp, comp_apply,
      _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib]
  hasDerivAt_partial := fun k r₀ x Y c => by
    refine ((h₁.hasDerivAt_partial k r₀ x Y c).fun_add
      (h₂.hasDerivAt_partial k r₀ x Y c)).congr_deriv ?_
    simp only [mul_add, Finset.sum_add_distrib]

/-- Finite sum of `ReplicaFieldObservable`s. -/
theorem ReplicaFieldObservable.sum {X R ι α : Type*} [MeasurableSpace X] [Fintype R]
    [Fintype ι] [DecidableEq ι] (s : Finset α)
    {Φ : α → X → (R → ι → ℝ) → ℝ} {Φ' : α → ι → R → X → (R → ι → ℝ) → ℝ}
    {Φ'' : α → ι → R → R → X → (R → ι → ℝ) → ℝ} {C C' C'' : α → ℝ}
    (h : ∀ j ∈ s, ReplicaFieldObservable (Φ j) (Φ' j) (Φ'' j) (C j) (C' j) (C'' j)) :
    ReplicaFieldObservable
      (fun x Y => ∑ j ∈ s, Φ j x Y)
      (fun k r x Y => ∑ j ∈ s, Φ' j k r x Y)
      (fun k r₀ r x Y => ∑ j ∈ s, Φ'' j k r₀ r x Y)
      (∑ j ∈ s, C j) (∑ j ∈ s, C' j) (∑ j ∈ s, C'' j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using replicaFieldObservable_const 0
  | @insert j s hj ih =>
    have hj' := h j (Finset.mem_insert_self j s)
    have hs' := ih fun j' hj'' => h j' (Finset.mem_insert_of_mem hj'')
    simpa only [Finset.sum_insert hj] using hj'.add hs'

end PairObservableComb

section PairTripleCavityBound

variable {N M : ℕ}

/-- **The observable `B_v f` of (5.36) as a `ReplicaFieldObservable`.** For
`B_v = w(Y^{r₁}_{k₀}, Y^{r₁}_{k₁}) w(Y^{r₂}_{k₀}, Y^{r₂}_{k₂})` and any spin observable `f`, the
observable `Φ(σ, Y) = B_v f(σ)` has field partials of both orders dominated by `16 D² |f|`
(the hypotheses of Lemma 5.3.2, (5.37)). -/
theorem exists_replicaFieldObservable_pairTriple {R : Type*} [Fintype R]
    {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D) (k₀ k₁ k₂ : Fin M) (r₁ r₂ : R)
    (f : (R → PerceptronSpin N) → ℝ) :
    ∃ (Φ' : Fin M → R → (R → PerceptronSpin N) → (R → Fin M → ℝ) → ℝ)
      (Φ'' : Fin M → R → R → (R → PerceptronSpin N) → (R → Fin M → ℝ) → ℝ) (C C' C'' : ℝ),
      ReplicaFieldObservable (fun (σ : R → PerceptronSpin N) (Y : R → Fin M → ℝ) =>
        w (Y r₁ k₀) (Y r₁ k₁) * w (Y r₂ k₀) (Y r₂ k₂) * f σ) Φ' Φ'' C C' C'' ∧
      (∀ (x : R → PerceptronSpin N) (Y : R → Fin M → ℝ),
        |w (Y r₁ k₀) (Y r₁ k₁) * w (Y r₂ k₀) (Y r₂ k₂) * f x| ≤ 16 * D ^ 2 * |f x|) ∧
      (∀ k r (x : R → PerceptronSpin N) (Y : R → Fin M → ℝ),
        |Φ' k r x Y| ≤ 16 * D ^ 2 * |f x|) ∧
      (∀ k r r' (x : R → PerceptronSpin N) (Y : R → Fin M → ℝ),
        |Φ'' k r r' x Y| ≤ 16 * D ^ 2 * |f x|) := by
  classical
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu.abs_le 0 0)
  obtain ⟨Cf, hCf⟩ := exists_abs_le_of_finite f
  have hc {g g₁ g₂ : ℝ → ℝ → ℝ} (h : ∀ x y, HasFDerivAt (uncurry g)
      (g₁ x y • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ x y • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y))
      (x : Fin 2 → ℝ) : HasFDerivAt (fun x : Fin 2 → ℝ => g (x 0) (x 1))
        (∑ i, ![fun x : Fin 2 → ℝ => g₁ (x 0) (x 1), fun x => g₂ (x 0) (x 1)] i x •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i) x := by
    rw [Fin.sum_univ_two]
    exact (h _ _).comp x ((hasFDerivAt_apply 0 x).prodMk (hasFDerivAt_apply 1 x))
  obtain ⟨hm₁₁, hm₁₂⟩ := measurable_of_hasFDerivAt_fst_snd hu.hasFDerivAt_w₁
  obtain ⟨-, hm₂₂⟩ := measurable_of_hasFDerivAt_fst_snd hu.hasFDerivAt_w₂
  have hcm {g : ℝ → ℝ → ℝ} (hg : Measurable (uncurry g)) :
      Measurable fun x : Fin 2 → ℝ => g (x 0) (x 1) :=
    hg.comp (by fun_prop : Measurable fun x : Fin 2 → ℝ => (x 0, x 1))
  have hobs (r : R) (k k' : Fin M) := replicaFieldObservable_of_coords (X := R → PerceptronSpin N)
    ![(r, k), (r, k')] (g := fun x => w (x 0) (x 1))
    (g' := ![fun x => w₁ (x 0) (x 1), fun x => w₂ (x 0) (x 1)])
    (g'' := ![![fun x => w₁₁ (x 0) (x 1), fun x => w₁₂ (x 0) (x 1)],
      ![fun x => w₁₂ (x 0) (x 1), fun x => w₂₂ (x 0) (x 1)]]) (D := D)
    (hc hu.hasFDerivAt_w)
    (Fin.forall_fin_two.2 ⟨hc hu.hasFDerivAt_w₁, hc hu.hasFDerivAt_w₂⟩)
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨hcm hm₁₁, hcm hm₁₂⟩,
      Fin.forall_fin_two.2 ⟨hcm hm₁₂, hcm hm₂₂⟩⟩)
    (fun x => hu.abs_partial_le _ _)
    (Fin.forall_fin_two.2 ⟨fun x => hu.abs_partial₂_le (x 0) (x 1),
      fun x => hu.abs_w₂_le (x 0) (x 1)⟩)
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun x => hu.abs_w₁₁_le (x 0) (x 1),
      fun x => hu.abs_w₁₂_le (x 0) (x 1)⟩, Fin.forall_fin_two.2
        ⟨fun x => hu.abs_w₁₂_le (x 0) (x 1), fun x => hu.abs_w₂₂_le (x 0) (x 1)⟩⟩)
  simp only [Fintype.card_fin] at hobs
  have hobs12 := (hobs r₁ k₀ k₁).mul (hobs r₂ k₀ k₂)
  have hobs := hobs12.mul_spin (measurable_of_finite f) hCf
  have hdom : ∀ {g : ℝ} (hg : |g| ≤ D * D) {x}, |g * f x| ≤ 16 * D ^ 2 * |f x| := by
    intro g hg x
    exact abs_mul_le_mul_of_abs_le (hg.trans (by nlinarith [sq_nonneg D])) le_rfl
  have hdom' : ∀ {g : ℝ} (hg : |g| ≤ 2 * D * D + D * (2 * D)) {x},
      |g * f x| ≤ 16 * D ^ 2 * |f x| := by
    intro g hg x
    exact abs_mul_le_mul_of_abs_le (hg.trans (by nlinarith [sq_nonneg D])) le_rfl
  have hdom'' : ∀ {g : ℝ}
      (hg : |g| ≤ 2 * (2 * D) * D + 2 * D * (2 * D) + 2 * D * (2 * D) + D * (2 * (2 * D))) {x},
      |g * f x| ≤ 16 * D ^ 2 * |f x| := by
    intro g hg x
    exact abs_mul_le_mul_of_abs_le (hg.trans (by nlinarith [sq_nonneg D])) le_rfl
  exact ⟨_, _, _, _, _, hobs, fun x Y => hdom (hobs12.abs_le x Y),
    fun k r x Y => hdom' (hobs12.abs_partial_le k r x Y),
    fun k r r' x Y => hdom'' (hobs12.abs_partial₂_le k r r' x Y)⟩

end PairTripleCavityBound

end SpinGlasses

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.MillsRatio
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
  (`ReplicaFieldObservable.of_twoCoords`, `ReplicaFieldObservable.mul`,
  `ReplicaFieldObservable.mul_spin`) and `PairPotentialTwo`, giving
  `exists_replicaFieldObservable_pairTriple` (the observable `B_v f` with its dominations) and
  `abs_deriv_integral_integral_pi_tilted_cavityFieldEnergy_pairTriple_le`.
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
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu 0 0)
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
      abs_partial₂_le := fun k S => ?_
      measurable_partial := fun k => ?_
      measurable_partial₂ := fun k => ?_ }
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
      congr 1
      refine Finset.sum_congr rfl fun k' hk' => ?_
      rw [update_of_ne (Finset.ne_of_mem_erase hk')]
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
  · dsimp only [V']
    split_ifs
    · refine (Finset.measurable_sum _ fun k' _ => ?_).const_mul c
      have hpair : Measurable fun S : Fin M → ℝ => (S k, S k') :=
        ((continuous_apply k).prodMk (continuous_apply k')).measurable
      exact hu.measurable_partial.comp hpair
    · exact measurable_const
  · dsimp only [V'']
    split_ifs
    · refine (Finset.measurable_sum _ fun k' _ => ?_).const_mul c
      have hpair : Measurable fun S : Fin M → ℝ => (S k, S k') :=
        ((continuous_apply k).prodMk (continuous_apply k')).measurable
      exact hu.measurable_partial₂.comp hpair
    · exact measurable_const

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
  let e_row : (Fin (N + 1) → ℝ) ≃ᵐ (Fin N → ℝ) × ℝ := MeasurableEquiv.finSuccProd ℝ N
  let e_rows : (Fin M → Fin (N + 1) → ℝ) ≃ᵐ (Fin M → (Fin N → ℝ) × ℝ) :=
    MeasurableEquiv.piCongrRight fun _ => e_row
  let e_split : (Fin M → Fin (N + 1) → ℝ) ≃ᵐ (Fin M → Fin N → ℝ) × (Fin M → ℝ) :=
    e_rows.trans (MeasurableEquiv.arrowProdEquivProdArrow _ _ _)
  have hmp_split : MeasurePreserving ⇑e_split
      (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => γ₁)
      ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => γ₁).prod
        (Measure.pi fun _ : Fin M => γ₁)) :=
    measurePreserving_pi_finSuccProd (fun _ : Fin M => γ₁) N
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
  have hmap_eq : ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => γ₁).prod
      (Measure.pi fun _ : Fin M => γ₁)) =
      (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => γ₁).map e_split :=
    hmp_split.map_eq.symm
  rw [hmap_eq, integral_map_equiv e_split]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  dsimp only [Ψ]
  have he_g : e_split g = (fun k i => g k i.castSucc, fun k => g k (Fin.last N)) := by
    refine Prod.ext (funext fun k => funext fun i => ?_) (funext fun k => ?_)
    · change (MeasurableEquiv.finSuccProd ℝ N (g k)).1 i = g k i.castSucc
      rw [MeasurableEquiv.finSuccProd_apply]
    · change (MeasurableEquiv.finSuccProd ℝ N (g k)).2 = g k (Fin.last N)
      rw [MeasurableEquiv.finSuccProd_apply]
  rw [he_g]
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
    (hB : ∀ S, V S ≤ B) (hBd : ∀ S, V_del S ≤ B) {δ : ℝ} (hδ : ∀ S, |V S - V_del S| ≤ δ)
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
    (fun ω x => smartPathFieldEnergy_le hBd t ω x)
    (fun ω x => by
      rw [smartPathFieldEnergy_eq, smartPathFieldEnergy_eq, add_sub_add_left_eq_sub, abs_sub_comm]
      exact hδ _)
    (P := P) hG (fun _ σ => hf0 _) (fun _ σ => (le_abs_self _).trans (hK _))

private theorem pairFieldSum_measurable_and_le {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotential u w w₁ D) (c : ℝ) (K : Finset (Fin M)) :
    Measurable (fun S : Fin M → ℝ => c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S k₁) (S k₂)) ∧
      ∀ S : Fin M → ℝ, c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S k₁) (S k₂) ≤
        |c| / 2 * (M : ℝ) ^ 2 * D := by
  have hUm : Measurable (uncurry u) :=
    (continuous_iff_continuousAt.2 fun p => (hu.hasFDerivAt p.1 p.2).continuousAt).measurable
  refine ⟨measurable_pairFieldSum hUm c K measurable_pi_apply, fun S => ?_⟩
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
  have : IsProbabilityMeasure (smartPathDisorder Pold v) := by
    rw [smartPathDisorder_eq]; infer_instance
  obtain ⟨hVdm, hBd⟩ := pairFieldSum_measurable_and_le (M := M) hu c K
  obtain ⟨hVm, hB⟩ := pairFieldSum_measurable_and_le (M := M) hu c Finset.univ
  have hVm' : Measurable (pairFieldEnergy c u) := hVm
  have hB' : ∀ S, pairFieldEnergy c u S ≤ |c| / 2 * (M : ℝ) ^ 2 * D := hB
  refine integral_integral_pi_tilted_deleted_le_exp_mul hVm' hVdm hB' hBd (fun S => ?_) t f hf0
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
  have : IsProbabilityMeasure (smartPathDisorder Pold v) := by
    rw [smartPathDisorder_eq]; infer_instance
  obtain ⟨hVdm, hBd⟩ := pairFieldSum_measurable_and_le (M := M) hu c K
  obtain ⟨hVm, hB⟩ := pairFieldSum_measurable_and_le (M := M) hu c Finset.univ
  have hVm' : Measurable (pairFieldEnergy c u) := hVm
  have hB' : ∀ S, pairFieldEnergy c u S ≤ |c| / 2 * (M : ℝ) ^ 2 * D := hB
  exact integral_integral_pi_tilted_deleted_le_exp_mul hVdm hVm' hBd hB' (fun S => by
    rw [abs_sub_comm]
    simpa [pairFieldEnergy_def, Fintype.card_fin] using
      abs_pairFieldSum_sub_of_subset hu.abs_le (Finset.subset_univ K) S) t f hf0

end DeletedComparison

section PairObservableComb

/-- Second-order partial-derivative hypotheses for `w : ℝ → ℝ → ℝ` (`PairPotentialTwo`),
extending `PairPotential`: `w` has Fréchet partials `(w₁, w₂)`, `w₁` has partials `(w₁₁, w₁₂)`,
and `w₂` has partials `(w₁₂, w₂₂)`, all bounded by `D` and measurable. In Talagrand (5.4), `u`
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
  measurable_w₂ : Measurable (uncurry w₂)
  measurable_w₁₁ : Measurable (uncurry w₁₁)
  measurable_w₁₂ : Measurable (uncurry w₁₂)
  measurable_w₂₂ : Measurable (uncurry w₂₂)

/-- Product of two `ReplicaFieldObservable`s preserves all regularity and derivative axioms. -/
theorem ReplicaFieldObservable.mul {X R ι : Type*} [MeasurableSpace X] [Fintype R] [Fintype ι]
    [DecidableEq ι] {Φ₁ Φ₂ : X → (R → ι → ℝ) → ℝ}
    {Φ₁' Φ₂' : ι → R → X → (R → ι → ℝ) → ℝ}
    {Φ₁'' Φ₂'' : ι → R → R → X → (R → ι → ℝ) → ℝ}
    {C₁ C₁' C₁'' C₂ C₂' C₂'' : ℝ}
    (h₁ : ReplicaFieldObservable Φ₁ Φ₁' Φ₁'' C₁ C₁' C₁'')
    (h₂ : ReplicaFieldObservable Φ₂ Φ₂' Φ₂'' C₂ C₂' C₂'') (hC₁ : 0 ≤ C₁) (hC₁' : 0 ≤ C₁')
    (hC₁'' : 0 ≤ C₁'') :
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
  abs_le := fun x Y => by
    rw [abs_mul]
    exact mul_le_mul (h₁.abs_le x Y) (h₂.abs_le x Y) (abs_nonneg _) hC₁
  abs_partial_le := fun k r x Y => by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul (h₁.abs_partial_le k r x Y) (h₂.abs_le x Y) (abs_nonneg _) hC₁'
    · rw [abs_mul]
      exact mul_le_mul (h₁.abs_le x Y) (h₂.abs_partial_le k r x Y) (abs_nonneg _) hC₁
  abs_partial₂_le := fun k r r' x Y => by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
    · rw [abs_mul]
      exact mul_le_mul (h₁.abs_partial₂_le k r r' x Y) (h₂.abs_le x Y) (abs_nonneg _) hC₁''
    · rw [abs_mul]
      exact mul_le_mul (h₁.abs_partial_le k r x Y) (h₂.abs_partial_le k r' x Y)
        (abs_nonneg _) hC₁'
    · rw [abs_mul]
      exact mul_le_mul (h₁.abs_partial_le k r' x Y) (h₂.abs_partial_le k r x Y)
        (abs_nonneg _) hC₁'
    · rw [abs_mul]
      exact mul_le_mul (h₁.abs_le x Y) (h₂.abs_partial₂_le k r r' x Y) (abs_nonneg _) hC₁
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
    (hfb : ∀ x, |f x| ≤ Cf) (hC : 0 ≤ C) (hC' : 0 ≤ C') (hC'' : 0 ≤ C'') :
    ReplicaFieldObservable
      (fun x Y => Φ x Y * f x)
      (fun k r x Y => Φ' k r x Y * f x)
      (fun k r₀ r x Y => Φ'' k r₀ r x Y * f x)
      (C * Cf) (C' * Cf) (C'' * Cf) where
  measurable := h.measurable.mul (hf.comp measurable_fst)
  measurable_partial := fun k r => (h.measurable_partial k r).mul (hf.comp measurable_fst)
  measurable_partial₂ := fun k r r' =>
    (h.measurable_partial₂ k r r').mul (hf.comp measurable_fst)
  abs_le := fun x Y => by
    rw [abs_mul]; exact mul_le_mul (h.abs_le x Y) (hfb x) (abs_nonneg _) hC
  abs_partial_le := fun k r x Y => by
    rw [abs_mul]; exact mul_le_mul (h.abs_partial_le k r x Y) (hfb x) (abs_nonneg _) hC'
  abs_partial₂_le := fun k r r' x Y => by
    rw [abs_mul]; exact mul_le_mul (h.abs_partial₂_le k r r' x Y) (hfb x) (abs_nonneg _) hC''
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

/-- Two-coordinate smooth observable `Y ↦ g (Y r₀ a) (Y r₀ b)` on replica `r₀` and field
coordinates `a, b`, for any `C²`-bounded `g : ℝ → ℝ → ℝ`. -/
theorem replicaFieldObservable_of_twoCoords {X R ι : Type*} [MeasurableSpace X] [Fintype R]
    [Fintype ι] [DecidableEq ι] [DecidableEq R] (r₀ : R) (a b : ι)
    {g g₁ g₂ g₁₁ g₁₂ g₂₂ : ℝ → ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hg : ∀ x y, HasFDerivAt (uncurry g)
      (g₁ x y • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ x y • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y))
    (hg₁ : ∀ x y, HasFDerivAt (uncurry g₁)
      (g₁₁ x y • ContinuousLinearMap.fst ℝ ℝ ℝ + g₁₂ x y • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y))
    (hg₂ : ∀ x y, HasFDerivAt (uncurry g₂)
      (g₁₂ x y • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂₂ x y • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y))
    (hgb : ∀ x y, |g x y| ≤ D) (hg₁b : ∀ x y, |g₁ x y| ≤ D) (hg₂b : ∀ x y, |g₂ x y| ≤ D)
    (hg₁₁b : ∀ x y, |g₁₁ x y| ≤ D) (hg₁₂b : ∀ x y, |g₁₂ x y| ≤ D)
    (hg₂₂b : ∀ x y, |g₂₂ x y| ≤ D)
    (hgm : Measurable (uncurry g)) (hg₁m : Measurable (uncurry g₁))
    (hg₂m : Measurable (uncurry g₂)) (hg₁₁m : Measurable (uncurry g₁₁))
    (hg₁₂m : Measurable (uncurry g₁₂)) (hg₂₂m : Measurable (uncurry g₂₂)) :
    let Φ : X → (R → ι → ℝ) → ℝ := fun _ Y => g (Y r₀ a) (Y r₀ b)
    let Φ' : ι → R → X → (R → ι → ℝ) → ℝ := fun k r _ Y =>
      if r = r₀ then (if k = a then g₁ (Y r₀ a) (Y r₀ b) else 0) +
        (if k = b then g₂ (Y r₀ a) (Y r₀ b) else 0) else 0
    let Φ'' : ι → R → R → X → (R → ι → ℝ) → ℝ := fun k s₁ s₂ _ Y =>
      if s₁ = r₀ ∧ s₂ = r₀ then
        (if k = a then (if k = a then g₁₁ (Y r₀ a) (Y r₀ b) else 0) +
          (if k = b then g₁₂ (Y r₀ a) (Y r₀ b) else 0) else 0) +
        (if k = b then (if k = a then g₁₂ (Y r₀ a) (Y r₀ b) else 0) +
          (if k = b then g₂₂ (Y r₀ a) (Y r₀ b) else 0) else 0)
      else 0
    ReplicaFieldObservable Φ Φ' Φ'' D (2 * D) (4 * D) := by
  intro Φ Φ' Φ''
  have hcomp_meas (h : ℝ → ℝ → ℝ) (hm : Measurable (uncurry h)) :
      Measurable fun p : X × (R → ι → ℝ) => h (p.2 r₀ a) (p.2 r₀ b) := by
    have hcoord (j : ι) : Measurable fun p : X × (R → ι → ℝ) => p.2 r₀ j :=
      (measurable_pi_apply j).comp ((measurable_pi_apply r₀).comp measurable_snd)
    exact hm.comp ((hcoord a).prodMk (hcoord b))
  refine
    { measurable := hcomp_meas g hgm
      measurable_partial := fun k r => by
        dsimp only [Φ', uncurry]
        split_ifs <;> try simp only [add_zero, zero_add]
        all_goals first
          | exact (hcomp_meas g₁ hg₁m).add (hcomp_meas g₂ hg₂m)
          | exact hcomp_meas g₁ hg₁m
          | exact hcomp_meas g₂ hg₂m
          | exact measurable_const
      measurable_partial₂ := fun k s₁ s₂ => by
        dsimp only [Φ'', uncurry]
        split_ifs <;> try simp only [add_zero, zero_add]
        all_goals first
          | exact ((hcomp_meas g₁₁ hg₁₁m).add (hcomp_meas g₁₂ hg₁₂m)).add
              ((hcomp_meas g₁₂ hg₁₂m).add (hcomp_meas g₂₂ hg₂₂m))
          | exact hcomp_meas g₁₁ hg₁₁m
          | exact hcomp_meas g₂₂ hg₂₂m
          | exact measurable_const
      abs_le := fun _ Y => hgb _ _
      abs_partial_le := fun k r _ Y => by
        dsimp only [Φ']
        split_ifs <;> try simp only [add_zero, zero_add, abs_zero]
        · exact (abs_add_le _ _).trans ((add_le_add (hg₁b _ _) (hg₂b _ _)).trans_eq (by ring))
        · exact (hg₁b _ _).trans (by linarith)
        · exact (hg₂b _ _).trans (by linarith)
        all_goals linarith
      abs_partial₂_le := fun k s₁ s₂ _ Y => by
        dsimp only [Φ'']
        split_ifs <;> try simp only [add_zero, zero_add, abs_zero]
        · exact (abs_add_le _ _).trans ((add_le_add
            ((abs_add_le _ _).trans (add_le_add (hg₁₁b _ _) (hg₁₂b _ _)))
            ((abs_add_le _ _).trans (add_le_add (hg₁₂b _ _) (hg₂₂b _ _)))).trans_eq (by ring))
        all_goals first
          | exact (hg₁₁b _ _).trans (by linarith)
          | exact (hg₂₂b _ _).trans (by linarith)
          | linarith
      hasFDerivAt := fun x Y => by
        let La : (R → ι → ℝ) →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) a).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : R => ι → ℝ) r₀)
        let Lb : (R → ι → ℝ) →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) b).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : R => ι → ℝ) r₀)
        have hcomp := (hg (Y r₀ a) (Y r₀ b)).comp Y (La.prod Lb).hasFDerivAt
        refine hcomp.congr_fderiv ?_
        ext v
        have hL : ((g₁ (Y r₀ a) (Y r₀ b) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            g₂ (Y r₀ a) (Y r₀ b) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp (La.prod Lb)) v =
            g₁ (Y r₀ a) (Y r₀ b) * v r₀ a + g₂ (Y r₀ a) (Y r₀ b) * v r₀ b := rfl
        have hR : (∑ r : R, ∑ k : ι, Φ' k r x Y •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) k).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : R => ι → ℝ) r)) v =
            g₁ (Y r₀ a) (Y r₀ b) * v r₀ a + g₂ (Y r₀ a) (Y r₀ b) * v r₀ b := by
          simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.coe_comp, comp_apply,
            FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Φ',
            ite_mul, zero_mul, add_mul]
          rw [Finset.sum_eq_single r₀ (fun r _ hr => by simp [hr])
            (fun h => absurd (Finset.mem_univ r₀) h)]
          simp only [↓reduceIte]
          rw [Finset.sum_add_distrib,
            Finset.sum_eq_single a (fun k _ hk => by simp [hk])
              (fun h => absurd (Finset.mem_univ a) h),
            Finset.sum_eq_single b (fun k _ hk => by simp [hk])
              (fun h => absurd (Finset.mem_univ b) h)]
          simp only [↓reduceIte]
        exact hL.trans hR.symm
      hasDerivAt_partial := fun k s₁ _ Y c => by
        dsimp only [Φ', Φ'']
        by_cases hs : s₁ = r₀
        · simp only [hs, ↓reduceIte, true_and]
          have hp (hfn : ℝ × ℝ → ℝ) (hf1 hf2 : ℝ → ℝ → ℝ)
              (hf : ∀ x y, HasFDerivAt hfn
                (hf1 x y • ContinuousLinearMap.fst ℝ ℝ ℝ +
                  hf2 x y • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y)) :
              HasDerivAt (fun τ => hfn (if k = a then Y r₀ a + c r₀ * τ else Y r₀ a,
                  if k = b then Y r₀ b + c r₀ * τ else Y r₀ b))
                (c r₀ * ((if k = a then hf1 (Y r₀ a) (Y r₀ b) else 0) +
                  (if k = b then hf2 (Y r₀ a) (Y r₀ b) else 0))) 0 := by
            have h1 : HasDerivAt (fun τ : ℝ => if k = a then Y r₀ a + c r₀ * τ else Y r₀ a)
                (if k = a then c r₀ else 0) 0 := by
              split_ifs
              · simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (c r₀)).const_add (Y r₀ a)
              · exact hasDerivAt_const 0 (Y r₀ a)
            have h2 : HasDerivAt (fun τ : ℝ => if k = b then Y r₀ b + c r₀ * τ else Y r₀ b)
                (if k = b then c r₀ else 0) 0 := by
              split_ifs
              · simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (c r₀)).const_add (Y r₀ b)
              · exact hasDerivAt_const 0 (Y r₀ b)
            have hpair := h1.prodMk h2
            have heval0 : ((if k = a then Y r₀ a + c r₀ * 0 else Y r₀ a),
                (if k = b then Y r₀ b + c r₀ * 0 else Y r₀ b)) = (Y r₀ a, Y r₀ b) := by
              simp
            refine ((hf (Y r₀ a) (Y r₀ b)).comp_hasDerivAt_of_eq 0 hpair heval0.symm).congr_deriv ?_
            have hval :
                (hf1 (Y r₀ a) (Y r₀ b) • ContinuousLinearMap.fst ℝ ℝ ℝ +
                  hf2 (Y r₀ a) (Y r₀ b) • ContinuousLinearMap.snd ℝ ℝ ℝ)
                  ((if k = a then c r₀ else 0), (if k = b then c r₀ else 0)) =
                hf1 (Y r₀ a) (Y r₀ b) * (if k = a then c r₀ else 0) +
                  hf2 (Y r₀ a) (Y r₀ b) * (if k = b then c r₀ else 0) := rfl
            rw [hval]
            split_ifs <;> ring
          have hd1 := hp (uncurry g₁) g₁₁ g₁₂ hg₁
          have hd2 := hp (uncurry g₂) g₁₂ g₂₂ hg₂
          have hup (τ : ℝ) (j : ι) : update (Y r₀) k (Y r₀ k + c r₀ * τ) j =
              if k = j then Y r₀ j + c r₀ * τ else Y r₀ j := by
            by_cases hkj : k = j
            · subst hkj; simp
            · simp [Function.update_of_ne (Ne.symm hkj), hkj]
          have hgoal : (fun τ =>
              (if k = a then g₁ (update (Y r₀) k (Y r₀ k + c r₀ * τ) a)
                  (update (Y r₀) k (Y r₀ k + c r₀ * τ) b) else 0) +
                (if k = b then g₂ (update (Y r₀) k (Y r₀ k + c r₀ * τ) a)
                  (update (Y r₀) k (Y r₀ k + c r₀ * τ) b) else 0)) =
              fun τ =>
                (if k = a then uncurry g₁ (if k = a then Y r₀ a + c r₀ * τ else Y r₀ a,
                  if k = b then Y r₀ b + c r₀ * τ else Y r₀ b) else 0) +
                (if k = b then uncurry g₂ (if k = a then Y r₀ a + c r₀ * τ else Y r₀ a,
                  if k = b then Y r₀ b + c r₀ * τ else Y r₀ b) else 0) := by
            funext τ; simp only [hup, uncurry]
          rw [hgoal]
          have ht1 : HasDerivAt (fun τ =>
              if k = a then uncurry g₁ (if k = a then Y r₀ a + c r₀ * τ else Y r₀ a,
                if k = b then Y r₀ b + c r₀ * τ else Y r₀ b) else 0)
              (if k = a then c r₀ * ((if k = a then g₁₁ (Y r₀ a) (Y r₀ b) else 0) +
                (if k = b then g₁₂ (Y r₀ a) (Y r₀ b) else 0)) else 0) 0 := by
            by_cases hka : k = a
            · simpa only [hka, ↓reduceIte] using hd1
            · simpa only [hka, ↓reduceIte] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
          have ht2 : HasDerivAt (fun τ =>
              if k = b then uncurry g₂ (if k = a then Y r₀ a + c r₀ * τ else Y r₀ a,
                if k = b then Y r₀ b + c r₀ * τ else Y r₀ b) else 0)
              (if k = b then c r₀ * ((if k = a then g₁₂ (Y r₀ a) (Y r₀ b) else 0) +
                (if k = b then g₂₂ (Y r₀ a) (Y r₀ b) else 0)) else 0) 0 := by
            by_cases hkb : k = b
            · simpa only [hkb, ↓reduceIte] using hd2
            · simpa only [hkb, ↓reduceIte] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
          refine (ht1.fun_add ht2).congr_deriv ?_
          rw [Finset.sum_eq_single r₀ (fun r _ hr => by simp [hr])
            (fun h => absurd (Finset.mem_univ r₀) h)]
          simp only [↓reduceIte]
          split_ifs <;> ring
        · simp only [hs, ↓reduceIte, false_and, mul_zero, Finset.sum_const_zero]
          exact hasDerivAt_const 0 (0 : ℝ) }

/-- Constant `ReplicaFieldObservable`. -/
theorem replicaFieldObservable_const {X R ι : Type*} [MeasurableSpace X] [Fintype R]
    [Fintype ι] [DecidableEq ι] (c : ℝ) :
    ReplicaFieldObservable (fun (_ : X) (_ : R → ι → ℝ) => c)
      (fun _ _ _ _ => 0) (fun _ _ _ _ _ => 0) |c| 0 0 where
  measurable := measurable_const
  measurable_partial := fun _ _ => measurable_const
  measurable_partial₂ := fun _ _ _ => measurable_const
  abs_le := fun _ _ => le_rfl
  abs_partial_le := fun _ _ _ _ => by simp
  abs_partial₂_le := fun _ _ _ _ _ => by simp
  hasFDerivAt := fun _ Y => by
    simpa only [zero_smul, Finset.sum_const_zero] using hasFDerivAt_const c Y
  hasDerivAt_partial := fun _ _ _ _ _ => by
    simpa only [mul_zero, Finset.sum_const_zero] using hasDerivAt_const (0 : ℝ) (0 : ℝ)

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

/-- One-coordinate smooth observable `Y ↦ g (Y r₀ a)` on replica `r₀` and field coordinate `a`,
for any `C²`-bounded `g : ℝ → ℝ`. -/
theorem replicaFieldObservable_of_oneCoord {X R ι : Type*} [MeasurableSpace X] [Fintype R]
    [Fintype ι] [DecidableEq ι] [DecidableEq R] (r₀ : R) (a : ι) {g g₁ g₁₁ : ℝ → ℝ} {D : ℝ}
    (hg : ∀ x, HasDerivAt g (g₁ x) x) (hg₁ : ∀ x, HasDerivAt g₁ (g₁₁ x) x)
    (hgb : ∀ x, |g x| ≤ D) (hg₁b : ∀ x, |g₁ x| ≤ D) (hg₁₁b : ∀ x, |g₁₁ x| ≤ D)
    (hgm : Measurable g) (hg₁m : Measurable g₁) (hg₁₁m : Measurable g₁₁) :
    let Φ : X → (R → ι → ℝ) → ℝ := fun _ Y => g (Y r₀ a)
    let Φ' : ι → R → X → (R → ι → ℝ) → ℝ :=
      fun k r _ Y => if r = r₀ ∧ k = a then g₁ (Y r₀ a) else 0
    let Φ'' : ι → R → R → X → (R → ι → ℝ) → ℝ :=
      fun k s₁ s₂ _ Y => if s₁ = r₀ ∧ s₂ = r₀ ∧ k = a then g₁₁ (Y r₀ a) else 0
    ReplicaFieldObservable Φ Φ' Φ'' D D D := by
  intro Φ Φ' Φ''
  have hD : 0 ≤ D := (abs_nonneg _).trans (hgb 0)
  have hcoord : Measurable fun p : X × (R → ι → ℝ) => p.2 r₀ a :=
    (measurable_pi_apply a).comp ((measurable_pi_apply r₀).comp measurable_snd)
  exact
    { measurable := hgm.comp hcoord
      measurable_partial := fun k r => by
        dsimp only [Φ', uncurry]
        split_ifs
        · exact hg₁m.comp hcoord
        · exact measurable_const
      measurable_partial₂ := fun k s₁ s₂ => by
        dsimp only [Φ'', uncurry]
        split_ifs
        · exact hg₁₁m.comp hcoord
        · exact measurable_const
      abs_le := fun _ Y => hgb _
      abs_partial_le := fun k r _ Y => by
        dsimp only [Φ']
        split_ifs
        · exact hg₁b _
        · simpa
      abs_partial₂_le := fun k s₁ s₂ _ Y => by
        dsimp only [Φ'']
        split_ifs
        · exact hg₁₁b _
        · simpa
      hasFDerivAt := fun x Y => by
        let La : (R → ι → ℝ) →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) a).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : R => ι → ℝ) r₀)
        refine ((hg (Y r₀ a)).comp_hasFDerivAt Y La.hasFDerivAt).congr_fderiv ?_
        ext v
        have hL : (g₁ (Y r₀ a) • La) v = g₁ (Y r₀ a) * v r₀ a := rfl
        have hR : (∑ r : R, ∑ k : ι, Φ' k r x Y •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) k).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : R => ι → ℝ) r)) v =
            g₁ (Y r₀ a) * v r₀ a := by
          simp only [_root_.sum_apply, ContinuousLinearMap.coe_comp, comp_apply, _root_.smul_apply,
            ContinuousLinearMap.proj_apply, smul_eq_mul, Φ', ite_mul, zero_mul]
          rw [Finset.sum_eq_single r₀ (fun r _ hr => by simp [hr])
            (fun h => absurd (Finset.mem_univ r₀) h)]
          simp only [true_and]
          rw [Finset.sum_eq_single a (fun k _ hk => by simp [hk])
            (fun h => absurd (Finset.mem_univ a) h)]
          simp
        exact hL.trans hR.symm
      hasDerivAt_partial := fun k s₁ _ Y c => by
        dsimp only [Φ', Φ'']
        by_cases hcond : s₁ = r₀ ∧ k = a
        · obtain ⟨hs, hk⟩ := hcond
          rw [hs, hk]
          simp only [and_self, ↓reduceIte]
          have hd_arg : HasDerivAt (fun τ : ℝ => Y r₀ a + c r₀ * τ) (1 * c r₀) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (c r₀)).const_add (Y r₀ a)
          have hd := (by simpa using hg₁ (Y r₀ a + c r₀ * 0) :
            HasDerivAt g₁ (g₁₁ (Y r₀ a)) (Y r₀ a + c r₀ * 0)).comp (0 : ℝ) hd_arg
          have heq : (fun τ => g₁ (update (Y r₀) a (Y r₀ a + c r₀ * τ) a)) =
              fun τ => g₁ (Y r₀ a + c r₀ * τ) := by
            funext τ; simp
          rw [heq]
          refine hd.congr_deriv ?_
          rw [Finset.sum_eq_single r₀ (fun r _ hr => by simp [hr])
            (fun h => absurd (Finset.mem_univ r₀) h)]
          simp [mul_comm]
        · have heq : (fun τ => if s₁ = r₀ ∧ k = a then
              g₁ (update (Y r₀) k (Y r₀ k + c r₀ * τ) a) else 0) = fun _ => 0 := by
            funext τ; simp [hcond]
          rw [heq]
          have hsum : (∑ r : R, c r * if s₁ = r₀ ∧ r = r₀ ∧ k = a then
              g₁₁ (Y r₀ a) else 0) = 0 :=
            Finset.sum_eq_zero fun r _ => by
              split_ifs with h
              · exact absurd ⟨h.1, h.2.2⟩ hcond
              · ring
          rw [hsum]
          exact hasDerivAt_const 0 (0 : ℝ) }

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
  have hobs₁ := replicaFieldObservable_of_twoCoords (X := R → PerceptronSpin N)
    r₁ k₀ k₁ hD hu.hasFDerivAt_w hu.hasFDerivAt_w₁ hu.hasFDerivAt_w₂
    hu.abs_partial_le hu.abs_partial₂_le hu.abs_w₂_le
    hu.abs_w₁₁_le hu.abs_w₁₂_le hu.abs_w₂₂_le
    hu.measurable_partial hu.measurable_partial₂ hu.measurable_w₂
    hu.measurable_w₁₁ hu.measurable_w₁₂ hu.measurable_w₂₂
  have hobs₂ := replicaFieldObservable_of_twoCoords (X := R → PerceptronSpin N)
    r₂ k₀ k₂ hD hu.hasFDerivAt_w hu.hasFDerivAt_w₁ hu.hasFDerivAt_w₂
    hu.abs_partial_le hu.abs_partial₂_le hu.abs_w₂_le
    hu.abs_w₁₁_le hu.abs_w₁₂_le hu.abs_w₂₂_le
    hu.measurable_partial hu.measurable_partial₂ hu.measurable_w₂
    hu.measurable_w₁₁ hu.measurable_w₁₂ hu.measurable_w₂₂
  have hobs12 := hobs₁.mul hobs₂ hD (by positivity) (by positivity)
  have hobs := hobs12.mul_spin (measurable_of_finite f) hCf (by positivity) (by positivity)
    (by positivity)
  have hdom : ∀ {g : ℝ} (hg : |g| ≤ D * D) {x}, |g * f x| ≤ 16 * D ^ 2 * |f x| := by
    intro g hg x
    rw [abs_mul]
    exact mul_le_mul (hg.trans (by nlinarith [sq_nonneg D])) le_rfl (abs_nonneg _) (by positivity)
  have hdom' : ∀ {g : ℝ} (hg : |g| ≤ 2 * D * D + D * (2 * D)) {x},
      |g * f x| ≤ 16 * D ^ 2 * |f x| := by
    intro g hg x
    rw [abs_mul]
    exact mul_le_mul (hg.trans (by nlinarith [sq_nonneg D])) le_rfl (abs_nonneg _) (by positivity)
  have hdom'' : ∀ {g : ℝ}
      (hg : |g| ≤ 4 * D * D + 2 * D * (2 * D) + 2 * D * (2 * D) + D * (4 * D)) {x},
      |g * f x| ≤ 16 * D ^ 2 * |f x| := by
    intro g hg x
    rw [abs_mul]
    exact mul_le_mul (hg.trans (by nlinarith [sq_nonneg D])) le_rfl (abs_nonneg _) (by positivity)
  exact ⟨_, _, _, _, _, hobs, fun x Y => hdom (hobs12.abs_le x Y),
    fun k r x Y => hdom' (hobs12.abs_partial_le k r x Y),
    fun k r r' x Y => hdom'' (hobs12.abs_partial₂_le k r r' x Y)⟩

/-- **Lemma 5.3.2, Eq. (5.37) specialized to `B_v f` of Eq. (5.36)** for the book's standard
Gaussian rows and any spin-only observable `f` on `R` replicas (`n = Fintype.card R`), where
`B_v = w(S^{r₁}_{k₀,v}, S^{r₁}_{k₁,v}) * w(S^{r₂}_{k₀,v}, S^{r₂}_{k₂,v})` (with `k₀, k₁, k₂ ∈ J`
in the book). The partials are bounded uniformly by `16 * D ^ 2 * |f|`. -/
theorem abs_deriv_integral_integral_pi_tilted_cavityFieldEnergy_pairTriple_le
    {R : Type*} [Fintype R]
    {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D)
    {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {B DV DV₂ : ℝ}
    (hV : SmartPathFieldPotential V V' V'' B DV DV₂) (J : Finset (Fin M))
    (k₀ k₁ k₂ : Fin M) (r₁ r₂ : R)
    {t q : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (v : ℝ≥0)
    (f : (R → PerceptronSpin N) → ℝ) {p₁ p₂ : ℝ} (hp : p₁.HolderConjugate p₂) (s : ℝ) :
    let Pold : Measure (Fin M → Fin N → ℝ) :=
      Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1
    let P := (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let Φ : (R → PerceptronSpin N) → (R → Fin M → ℝ) → ℝ :=
      fun σ Y => w (Y r₁ k₀) (Y r₁ k₁) * w (Y r₂ k₀) (Y r₂ k₂) * f σ
    |deriv (fun s => ∫ p, ∫ σ, Φ (fun r => (σ r).1.1)
        (fun r => cavityFieldVec J t q s p.1 p.2 (σ r)) ∂(Measure.pi fun _ : R =>
          ((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
            (cavityFieldEnergy V J t q s p.1 p.2)) ∂P) s| ≤
      2 * (Fintype.card R : ℝ) * (2 * (Fintype.card R : ℝ) + 1) *
        (#J * ((16 * D ^ 2) * (1 + DV) ^ 2 * |Real.sin s * Real.cos s|)) *
        ((∫ p, ∫ σ, |f (fun r => (σ r).1.1)| ^ p₁
            ∂(Measure.pi fun _ : R =>
            ((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
              (cavityFieldEnergy V J t q s p.1 p.2)) ∂P) ^ (1 / p₁) *
          (∫ p, ∫ τ : Fin 2 → SmartPathState N M × (Fin M → ℝ),
            |((∑ i, (((τ 0).1.1.1 i : ℤ) : ℝ) * (((τ 1).1.1.1 i : ℤ) : ℝ)) +
              (((τ 0).1.1.2 : ℤ) : ℝ) * (((τ 1).1.1.2 : ℤ) : ℝ)) / (N + 1) - q| ^ p₂
            ∂(Measure.pi fun _ : Fin 2 =>
              ((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
                (cavityFieldEnergy V J t q s p.1 p.2)) ∂P) ^ (1 / p₂) +
          1 / (N + 1) * ∫ p, ∫ σ, |f (fun r => (σ r).1.1)|
            ∂(Measure.pi fun _ : R =>
            ((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
              (cavityFieldEnergy V J t q s p.1 p.2)) ∂P) := by
  classical
  intro Pold P Φ
  have hPold : ∀ k ∈ J, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
      (fun g τ => update g k (update (g k) i τ)) :=
    fun k _ i => isStdGaussianCoord_gaussianRows k i
  have hPoldi : ∀ k i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold :=
    fun k i => integrable_gaussianRows_entry k i
  obtain ⟨Cf, hCf⟩ := exists_abs_le_of_finite f
  obtain ⟨Φ', Φ'', C, C', C'', hobs, hΦf, hΦ'f, hΦ''f⟩ :=
    exists_replicaFieldObservable_pairTriple (R := R) (N := N) hu k₀ k₁ k₂ r₁ r₂ f
  simpa using abs_deriv_integral_integral_pi_tilted_cavityFieldEnergy_field_le
    hV J ht hq v hPold hPoldi (f := fun σ _ => f σ)
    ((measurable_of_finite f).comp measurable_fst) (fun x _ => hCf x)
    hobs (by positivity) hΦf (fun k _ r x Y => hΦ'f k r x Y)
    (fun k _ r r' x Y => hΦ''f k r r' x Y) hp s

end PairTripleCavityBound

end SpinGlasses

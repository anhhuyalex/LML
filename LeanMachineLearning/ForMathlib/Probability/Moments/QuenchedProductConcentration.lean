/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.ProductPerturbation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.Variance
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionRemovedTerm

/-!
# Products of bounded variables concentrate on the product of the means

If bounded variables `X s` have small fluctuations, the expectation of their product is close to
the product of their expectations (`abs_integral_prod_sub_prod_le`); the quenched version for a
random Gibbs measure `G ω` bounds `|E ⟨∏_s X s⟩ - ∏_s E ⟨X s⟩|` by `C ^ (|S| - 1) ∑_s √(E ⟨(X s -
E ⟨X s⟩)²⟩)` (`abs_integral_integral_prod_sub_prod_le`). This is the step "replacing in turn each
`R_s` by `E ⟨R_s⟩`" in the proof of Talagrand's Theorem 6.7.8.
-/

@[expose] public section

open MeasureTheory Finset

namespace MeasureTheory

variable {Ω S : Type*} [MeasurableSpace Ω] [Fintype S] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **A product of bounded variables is close to the product of constants.** If `|X s| ≤ C` and
`|c s| ≤ C`, then `|∫ ∏_s X s - ∏_s c s| ≤ C ^ (|S| - 1) ∑_s ∫ |X s - c s|`. -/
theorem abs_integral_prod_sub_prod_le {X : S → Ω → ℝ} {c : S → ℝ} {C : ℝ}
    (hX : ∀ s, Measurable (X s)) (hXb : ∀ s ω, |X s ω| ≤ C) (hc : ∀ s, |c s| ≤ C) :
    |∫ ω, ∏ s, X s ω ∂μ - ∏ s, c s| ≤ C ^ (Fintype.card S - 1) * ∑ s, ∫ ω, |X s ω - c s| ∂μ := by
  have hbd : ∀ s, Integrable (fun ω => |X s ω - c s|) μ := fun s =>
    Integrable.of_bound (continuous_abs.measurable.comp ((hX s).sub_const _)).aestronglyMeasurable
      (2 * C)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_abs]
        calc |X s ω - c s| ≤ |X s ω| + |c s| := abs_sub _ _
          _ ≤ 2 * C := by linarith [hXb s ω, hc s])
  have hint : Integrable (fun ω => ∏ s, X s ω) μ :=
    Integrable.of_bound (Finset.measurable_prod _ fun s _ => hX s).aestronglyMeasurable
      (C ^ Fintype.card S)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, Finset.abs_prod]
        calc ∏ s, |X s ω| ≤ ∏ _s : S, C :=
              Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun s _ => hXb s ω
          _ = _ := by simp)
  have e : ∫ ω, ∏ s, X s ω ∂μ - ∏ s, c s = ∫ ω, (∏ s, X s ω - ∏ s, c s) ∂μ := by
    rw [integral_sub hint (integrable_const _)]
    simp
  rw [e]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ ω, |∏ s, X s ω - ∏ s, c s| ∂μ
      ≤ ∫ ω, C ^ (Fintype.card S - 1) * ∑ s, |X s ω - c s| ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun ω => abs_nonneg _)
          ((integrable_finsetSum _ fun s _ => hbd s).const_mul _) (ae_of_all _ fun ω => ?_)
        simpa using abs_prod_sub_prod_le_pow_mul_sum (s := (univ : Finset S)) (a := fun s => X s ω)
          (b := c) (D := C) (fun s _ => hXb s ω) (fun s _ => hc s)
    _ = _ := by
        rw [integral_const_mul, integral_finsetSum _ fun s _ => hbd s]

section Quenched

variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω}
  [IsProbabilityMeasure P] {G : Ω → Measure Z} [∀ ω, IsProbabilityMeasure (G ω)]

/-- **A quenched product of bounded observables concentrates on the product of the means.**
Let `G ω` be probability measures on `Z` depending measurably on the disorder `ω ~ P` (the Gibbs
averages of measurable functions are measurable), `|X s| ≤ C`, and `c s = E ⟨X s⟩`. If the
fluctuations are small, `E ⟨(X s - c s)²⟩ ≤ v s`, then
`|E ⟨∏_s X s⟩ - ∏_s c s| ≤ C ^ (|S| - 1) ∑_s √(v s)`. -/
theorem abs_integral_integral_prod_sub_prod_le
    (hG : ∀ g : Z → ℝ, Measurable g → Measurable fun ω => ∫ z, g z ∂G ω)
    {X : S → Z → ℝ} {C : ℝ} (hX : ∀ s, Measurable (X s)) (hXb : ∀ s z, |X s z| ≤ C)
    {v : S → ℝ}
    (hv : ∀ s, ∫ ω, ∫ z, (X s z - ∫ ω', ∫ z', X s z' ∂G ω' ∂P) ^ 2 ∂G ω ∂P ≤ v s) :
    |∫ ω, ∫ z, ∏ s, X s z ∂G ω ∂P - ∏ s, ∫ ω, ∫ z, X s z ∂G ω ∂P| ≤
      C ^ (Fintype.card S - 1) * ∑ s, √(v s) := by
  set c : S → ℝ := fun s => ∫ ω, ∫ z, X s z ∂G ω ∂P with hc
  have hbdd : ∀ (g : Z → ℝ) (B : ℝ), (∀ z, |g z| ≤ B) → ∀ ω, |∫ z, g z ∂G ω| ≤ B :=
      fun g B hB ω => by
    have := norm_integral_le_of_norm_le_const (μ := G ω) (f := g) (C := B)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hB z)
    simpa using this
  have hmeas_int : ∀ g : Z → ℝ, Measurable g → ∀ B : ℝ, (∀ z, |g z| ≤ B) →
      Integrable (fun ω => ∫ z, g z ∂G ω) P := fun g hg B hB =>
    Integrable.of_bound (hG g hg).aestronglyMeasurable B (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact hbdd g B hB ω)
  have hcb : ∀ s, |c s| ≤ C := fun s => by
    have := norm_integral_le_of_norm_le_const (μ := P)
      (f := fun ω => ∫ z, X s z ∂G ω) (C := C) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]; exact hbdd (X s) C (hXb s) ω)
    simpa using this
  set a : S → Ω → ℝ := fun s ω => ∫ z, (X s z - c s) ^ 2 ∂G ω with ha
  have hXc : ∀ s z, |X s z - c s| ≤ 2 * C := fun s z => by
    calc |X s z - c s| ≤ |X s z| + |c s| := abs_sub _ _
      _ ≤ 2 * C := by linarith [hXb s z, hcb s]
  have hsq : ∀ s z, |(X s z - c s) ^ 2| ≤ (2 * C) ^ 2 := fun s z => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hXc s z) 2
  have ham : ∀ s, Measurable (a s) := fun s => hG _ (((hX s).sub_const _).pow_const 2)
  have ha0 : ∀ s ω, 0 ≤ a s ω := fun s ω => integral_nonneg fun z => sq_nonneg _
  have hab : ∀ s ω, a s ω ≤ (2 * C) ^ 2 := fun s ω => (le_abs_self _).trans (hbdd _ _ (hsq s) ω)
  have hF : ∀ s ω, ∫ z, |X s z - c s| ∂G ω ≤ √(a s ω) := fun s ω => by
    refine Real.le_sqrt_of_sq_le ?_
    refine le_trans (sq_integral_abs_le_integral_sq (ρ := G ω) (e := fun z => X s z - c s) ?_)
      le_rfl
    exact memLp_of_bounded (a := -(2 * C)) (b := 2 * C) (ae_of_all _ fun z => abs_le.1 (hXc s z))
      ((hX s).sub_const _).aestronglyMeasurable 2
  have hCp : 0 ≤ C ^ (Fintype.card S - 1) := by
    rcases isEmpty_or_nonempty S with h | ⟨⟨s⟩⟩
    · simp [Fintype.card_eq_zero]
    · have : 0 ≤ C := (abs_nonneg _).trans (hcb s)
      positivity
  have hpt : ∀ ω, |∫ z, ∏ s, X s z ∂G ω - ∏ s, c s| ≤
      C ^ (Fintype.card S - 1) * ∑ s, √(a s ω) := fun ω =>
    (abs_integral_prod_sub_prod_le (μ := G ω) hX hXb hcb).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hF s ω) hCp)
  have hint1 : Integrable (fun ω => ∫ z, ∏ s, X s z ∂G ω) P :=
    hmeas_int _ (Finset.measurable_prod _ fun s _ => hX s) (C ^ Fintype.card S) fun z => by
      rw [Finset.abs_prod]
      calc ∏ s, |X s z| ≤ ∏ _s : S, C :=
            Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun s _ => hXb s z
        _ = _ := by simp
  have hsa : ∀ s, Integrable (fun ω => √(a s ω)) P := fun s =>
    Integrable.of_bound (Real.continuous_sqrt.measurable.comp (ham s)).aestronglyMeasurable
      |2 * C| (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        calc √(a s ω) ≤ √((2 * C) ^ 2) := Real.sqrt_le_sqrt (hab s ω)
          _ = _ := Real.sqrt_sq_eq_abs _)
  have hsv : ∀ s, ∫ ω, √(a s ω) ∂P ≤ √(v s) := fun s => by
    refine Real.le_sqrt_of_sq_le ?_
    have hm : MemLp (fun ω => √(a s ω)) 2 P :=
      memLp_of_bounded (a := 0) (b := |2 * C|) (ae_of_all _ fun ω => ⟨Real.sqrt_nonneg _, by
        calc √(a s ω) ≤ √((2 * C) ^ 2) := Real.sqrt_le_sqrt (hab s ω)
          _ = _ := Real.sqrt_sq_eq_abs _⟩)
        (Real.continuous_sqrt.measurable.comp (ham s)).aestronglyMeasurable 2
    have h := sq_integral_abs_le_integral_sq (ρ := P) hm
    simp only [abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (ha0 _ _)] at h
    exact h.trans (hv s)
  have e : ∫ ω, ∫ z, ∏ s, X s z ∂G ω ∂P - ∏ s, c s =
      ∫ ω, (∫ z, ∏ s, X s z ∂G ω - ∏ s, c s) ∂P := by
    rw [integral_sub hint1 (integrable_const _)]
    simp
  rw [e]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ ω, |∫ z, ∏ s, X s z ∂G ω - ∏ s, c s| ∂P
      ≤ ∫ ω, C ^ (Fintype.card S - 1) * ∑ s, √(a s ω) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun ω => abs_nonneg _)
          ((integrable_finsetSum _ fun s _ => hsa s).const_mul _) (ae_of_all _ hpt)
    _ = C ^ (Fintype.card S - 1) * ∑ s, ∫ ω, √(a s ω) ∂P := by
        rw [integral_const_mul, integral_finsetSum _ fun s _ => hsa s]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hsv s) hCp

end Quenched

section QuenchedStability

variable {Ω Z J : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [Fintype J] {P : Measure Ω}
  [IsProbabilityMeasure P] {G : Ω → Measure Z} [∀ ω, IsProbabilityMeasure (G ω)]

/-- **Stability of a quenched function of Gibbs averages.** Let `G ω` be probability measures
depending measurably on the disorder `ω ~ P`, `U j`, `Ũ j` measurable observables bounded by `C`,
and `V` measurable and `L`-Lipschitz for the `ℓ¹` distance on the cube `[-C, C]^J`. Then
`|E V (⟨U j⟩) - E V (⟨Ũ j⟩)| ≤ L ∑_j E ⟨|U j - Ũ j|⟩`. -/
theorem abs_integral_apply_integral_sub_le
    (hG : ∀ g : Z → ℝ, Measurable g → Measurable fun ω => ∫ z, g z ∂G ω)
    {U Ũ : J → Z → ℝ} (hU : ∀ j, Measurable (U j)) (hŨ : ∀ j, Measurable (Ũ j)) {C : ℝ}
    (hC : 0 ≤ C) (hUb : ∀ j z, |U j z| ≤ C) (hŨb : ∀ j z, |Ũ j z| ≤ C) {V : (J → ℝ) → ℝ}
    (hVm : Measurable V) {L : ℝ} (hL : 0 ≤ L)
    (hV : ∀ a b : J → ℝ, (∀ j, |a j| ≤ C) → (∀ j, |b j| ≤ C) →
      |V a - V b| ≤ L * ∑ j, |a j - b j|) :
    |∫ ω, V (fun j => ∫ z, U j z ∂G ω) ∂P - ∫ ω, V (fun j => ∫ z, Ũ j z ∂G ω) ∂P| ≤
      L * ∑ j, ∫ ω, ∫ z, |U j z - Ũ j z| ∂G ω ∂P := by
  have hbd : ∀ (W : J → Z → ℝ), (∀ j, Measurable (W j)) → (∀ j z, |W j z| ≤ C) →
      ∀ ω j, |∫ z, W j z ∂G ω| ≤ C := fun W hW hWb ω j => by
    have := norm_integral_le_of_norm_le_const (μ := G ω) (f := W j) (C := C)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hWb j z)
    simpa using this
  have hxm : ∀ (W : J → Z → ℝ), (∀ j, Measurable (W j)) →
      Measurable fun ω => fun j => ∫ z, W j z ∂G ω := fun W hW =>
    measurable_pi_iff.2 fun j => hG _ (hW j)
  have hVb : ∀ (W : J → Z → ℝ), (∀ j, Measurable (W j)) → (∀ j z, |W j z| ≤ C) →
      Integrable (fun ω => V (fun j => ∫ z, W j z ∂G ω)) P := fun W hW hWb =>
    Integrable.of_bound (hVm.comp (hxm W hW)).aestronglyMeasurable
      (|V 0| + L * ∑ _j : J, C) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]
        have h1 := hV (fun j => ∫ z, W j z ∂G ω) 0 (hbd W hW hWb ω) (fun j => by simpa using hC)
        have h2 : ∑ j, |(∫ z, W j z ∂G ω) - (0 : J → ℝ) j| ≤ ∑ _j : J, C :=
          Finset.sum_le_sum fun j _ => by simpa using hbd W hW hWb ω j
        have h3 := abs_sub_abs_le_abs_sub (V fun j => ∫ z, W j z ∂G ω) (V 0)
        have h4 := mul_le_mul_of_nonneg_left h2 hL
        linarith)
  have hei : ∀ j, Integrable (fun ω => ∫ z, |U j z - Ũ j z| ∂G ω) P := fun j =>
    Integrable.of_bound
      (hG _ (continuous_abs.measurable.comp ((hU j).sub (hŨ j)))).aestronglyMeasurable (2 * C)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]
        have := norm_integral_le_of_norm_le_const (μ := G ω) (f := fun z => |U j z - Ũ j z|)
          (C := 2 * C) (ae_of_all _ fun z => by
            rw [Real.norm_eq_abs, abs_abs]
            calc |U j z - Ũ j z| ≤ |U j z| + |Ũ j z| := abs_sub _ _
              _ ≤ 2 * C := by linarith [hUb j z, hŨb j z])
        simpa using this)
  rw [← integral_sub (hVb U hU hUb) (hVb Ũ hŨ hŨb)]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ ω, |V (fun j => ∫ z, U j z ∂G ω) - V (fun j => ∫ z, Ũ j z ∂G ω)| ∂P
      ≤ ∫ ω, L * ∑ j, ∫ z, |U j z - Ũ j z| ∂G ω ∂P := by
        refine integral_mono_of_nonneg (ae_of_all _ fun ω => abs_nonneg _)
          ((integrable_finsetSum _ fun j _ => hei j).const_mul _) (ae_of_all _ fun ω => ?_)
        refine (hV _ _ (hbd U hU hUb ω) (hbd Ũ hŨ hŨb ω)).trans ?_
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hL
        have hi : ∀ (W : J → Z → ℝ), (∀ j, Measurable (W j)) → (∀ j z, |W j z| ≤ C) →
            Integrable (W j) (G ω) := fun W hW hWb =>
          Integrable.of_bound (hW j).aestronglyMeasurable C (ae_of_all _ fun z => by
            rw [Real.norm_eq_abs]; exact hWb j z)
        rw [← integral_sub (hi U hU hUb) (hi Ũ hŨ hŨb)]
        exact abs_integral_le_integral_abs
    _ = _ := by rw [integral_const_mul, integral_finsetSum _ fun j _ => hei j]

end QuenchedStability

section ContinuousComp

variable {Ω J : Type*} [MeasurableSpace Ω] [Finite J] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- A continuous function of a bounded measurable vector-valued map is integrable. -/
theorem integrable_comp_of_continuous_of_abs_le {V : (J → ℝ) → ℝ} (hV : Continuous V)
    {x : Ω → J → ℝ} (hx : Measurable x) {C : ℝ} (hxb : ∀ ω j, |x ω j| ≤ C) :
    Integrable (fun ω => V (x ω)) μ := by
  have hK : IsCompact (Set.pi Set.univ fun _ : J => Set.Icc (-C) C) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hV.continuousOn
  exact Integrable.of_bound (hV.measurable.comp hx).aestronglyMeasurable B
    (ae_of_all _ fun ω => hB _ fun j _ => abs_le.1 (hxb ω j))

end ContinuousComp

section QuenchedTail

variable {Ω Z J : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [Fintype J] {P : Measure Ω}
  [IsProbabilityMeasure P] {G : Ω → Measure Z} [∀ ω, IsProbabilityMeasure (G ω)]

/-- **Stability of a quenched function of Gibbs averages under a tail perturbation.** In the
setting of `abs_integral_apply_integral_sub_le`, suppose that
`|U j z - Ũ j z| ≤ δ + m E z` for a function `E` which is integrable for every `G ω`, has an
integrable Gibbs average and `E ∫ E dG ≤ Kt`. Then
`|E V (⟨U⟩) - E V (⟨Ũ⟩)| ≤ L |J| (δ + m Kt)`. -/
theorem abs_integral_apply_integral_sub_le_of_tail
    (hG : ∀ g : Z → ℝ, Measurable g → Measurable fun ω => ∫ z, g z ∂G ω)
    {U Ũ : J → Z → ℝ} (hU : ∀ j, Measurable (U j)) (hŨ : ∀ j, Measurable (Ũ j)) {C : ℝ}
    (hC : 0 ≤ C) (hUb : ∀ j z, |U j z| ≤ C) (hŨb : ∀ j z, |Ũ j z| ≤ C) {V : (J → ℝ) → ℝ}
    (hVm : Measurable V) {L : ℝ} (hL : 0 ≤ L)
    (hV : ∀ a b : J → ℝ, (∀ j, |a j| ≤ C) → (∀ j, |b j| ≤ C) →
      |V a - V b| ≤ L * ∑ j, |a j - b j|)
    {E : Z → ℝ}
    (hEi : ∀ ω, Integrable E (G ω)) (hEi2 : Integrable (fun ω => ∫ z, E z ∂G ω) P) {Kt : ℝ}
    (hKt : ∫ ω, ∫ z, E z ∂G ω ∂P ≤ Kt) {δ m : ℝ} (hm : 0 ≤ m)
    (hpt : ∀ j z, |U j z - Ũ j z| ≤ δ + m * E z) :
    |∫ ω, V (fun j => ∫ z, U j z ∂G ω) ∂P - ∫ ω, V (fun j => ∫ z, Ũ j z ∂G ω) ∂P| ≤
      L * (Fintype.card J * (δ + m * Kt)) := by
  refine (abs_integral_apply_integral_sub_le hG hU hŨ hC hUb hŨb hVm hL hV).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hL
  have hj : ∀ j, ∫ ω, ∫ z, |U j z - Ũ j z| ∂G ω ∂P ≤ δ + m * Kt := fun j => by
    have hint : ∀ ω, Integrable (fun z => |U j z - Ũ j z|) (G ω) := fun ω =>
      Integrable.of_bound (continuous_abs.measurable.comp ((hU j).sub (hŨ j))).aestronglyMeasurable
        (2 * C) (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_abs]
          calc |U j z - Ũ j z| ≤ |U j z| + |Ũ j z| := abs_sub _ _
            _ ≤ 2 * C := by linarith [hUb j z, hŨb j z])
    have h1 : ∀ ω, ∫ z, |U j z - Ũ j z| ∂G ω ≤ δ + m * ∫ z, E z ∂G ω := fun ω => by
      calc ∫ z, |U j z - Ũ j z| ∂G ω ≤ ∫ z, (δ + m * E z) ∂G ω :=
            integral_mono (hint ω) ((integrable_const δ).add ((hEi ω).const_mul m)) (hpt j)
        _ = δ + m * ∫ z, E z ∂G ω := by
            rw [integral_add (integrable_const δ) ((hEi ω).const_mul m), integral_const_mul]
            simp
    have hlhs : Integrable (fun ω => ∫ z, |U j z - Ũ j z| ∂G ω) P := by
      refine Integrable.of_bound
        (hG _ (continuous_abs.measurable.comp ((hU j).sub (hŨ j)))).aestronglyMeasurable
        (2 * C) (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs]
      have := norm_integral_le_of_norm_le_const (μ := G ω) (f := fun z => |U j z - Ũ j z|)
        (C := 2 * C) (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_abs]
          calc |U j z - Ũ j z| ≤ |U j z| + |Ũ j z| := abs_sub _ _
            _ ≤ 2 * C := by linarith [hUb j z, hŨb j z])
      simpa using this
    calc ∫ ω, ∫ z, |U j z - Ũ j z| ∂G ω ∂P ≤ ∫ ω, (δ + m * ∫ z, E z ∂G ω) ∂P :=
          integral_mono hlhs ((integrable_const δ).add (hEi2.const_mul m)) h1
      _ = δ + m * ∫ ω, ∫ z, E z ∂G ω ∂P := by
          rw [integral_add (integrable_const δ) (hEi2.const_mul m), integral_const_mul]
          simp
      _ ≤ δ + m * Kt := by linarith [mul_le_mul_of_nonneg_left hKt hm]
  calc ∑ j, ∫ ω, ∫ z, |U j z - Ũ j z| ∂G ω ∂P ≤ ∑ _j : J, (δ + m * Kt) :=
        Finset.sum_le_sum fun j _ => hj j
    _ = _ := by simp [mul_add]

end QuenchedTail

end MeasureTheory

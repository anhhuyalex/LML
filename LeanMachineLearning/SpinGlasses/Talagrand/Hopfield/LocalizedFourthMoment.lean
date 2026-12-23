/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedMoments
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurvatureConcentration
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalizedOverlapVariance

/-!
# Fourth moments for the localized Gibbs measure

The rows `x j` are independent copies of a random vector and `⟨·⟩` is the average for the localized
Gibbs measure. If the exponent plus `κ ‖z‖²` is concave, then a Lipschitz function `F` satisfies
`𝔼 ⟨(F - 𝔼 ⟨F⟩)⁴⟩ ≤ C (N / κ)² / κ²`, which is of order `N⁻²` if `κ` is of order `N`.

The fluctuations inside the Gibbs measure are bounded by concavity. For the fluctuations of the
random variable `X = ⟨F⟩ - 𝔼 ⟨F⟩` we use `𝔼 X⁴ = Var (X²) + (𝔼 X²)²` and the Efron--Stein inequality
for `X²`. The removal of one row changes `X²` by `(2 X + Δ) Δ`, where the second and the fourth
moments of `Δ` are of order `N⁻²` and `N⁻⁴`.

## Main results

* `SpinGlasses.integral_pow_four_localizedGibbs_sub_erase_le`: the fourth moment of the change of
  `⟨F⟩` when a random row is removed.
* `SpinGlasses.integral_pow_four_integral_localizedGibbs_le`: the fourth moment of `⟨F⟩` if the
  mean `𝔼 ⟨F⟩` vanishes.
* `SpinGlasses.integral_integral_pow_four_sub_mean_localizedGibbs_le`: the total fourth moment.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Theorem 10.4.1. The book proves
  exponential integrability of `N m_k²` by adding one pattern.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace SpinGlasses

variable {ι E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X] {ν : Measure X}
  [IsProbabilityMeasure ν] {r : X → E} {B : Set E} {β a h κ R : ℝ}

/-- `sinh y ^ 4 ≤ cosh (4 y)`. -/
private theorem sinh_pow_four_le (y : ℝ) : Real.sinh y ^ 4 ≤ Real.cosh (4 * y) := by
  have h1 : Real.sinh y ^ 2 ≤ Real.cosh (2 * y) := by
    rw [Real.cosh_two_mul]; linarith [sq_nonneg (Real.cosh y)]
  have h2 : Real.cosh (2 * y) ^ 2 ≤ Real.cosh (4 * y) := by
    rw [show 4 * y = 2 * (2 * y) by ring, Real.cosh_two_mul (2 * y)]
    linarith [sq_nonneg (Real.sinh (2 * y))]
  calc Real.sinh y ^ 4 = (Real.sinh y ^ 2) ^ 2 := by ring
    _ ≤ Real.cosh (2 * y) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ ≤ _ := h2

/-- `q ^ 4 ≤ 48 cosh q`. -/
private theorem pow_four_le_cosh (q : ℝ) : q ^ 4 ≤ 48 * Real.cosh q := by
  have h := Real.pow_div_factorial_le_exp |q| (abs_nonneg q) 4
  have h2 : Real.exp |q| ≤ 2 * Real.cosh q := by
    rw [← Real.cosh_abs q, Real.cosh_eq]
    linarith [Real.exp_pos (-|q|)]
  rw [(by decide : Even 4).pow_abs, div_le_iff₀ (by positivity)] at h
  norm_num [Nat.factorial] at h
  linarith

/-- **The gradient of the weight of a random row in a fixed direction, fourth moments.** For
`‖z‖ ≤ R` the fourth moment of `⟪β sinh (β ⟪r, z⟫ + h) r, v⟫` is bounded by a constant that does not
depend on the dimension. -/
theorem integral_inner_sinh_smul_pow_four_le
    (hr : ∀ u, ∫ e, Real.exp ⟪r e, u⟫ ∂ν ≤ Real.exp (‖u‖ + ‖u‖ ^ 2 / 2)) {z : E}
    (hz : ‖z‖ ≤ R) (v : E) :
    ∫ e, ⟪(β * Real.sinh (β * ⟪r e, z⟫ + h)) • r e, v⟫ ^ 4 ∂ν ≤
      24 * β ^ 2 * rowMomentBound β h R * ‖v‖ ^ 4 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  set p := 4 * |β| * R + 1 with hp
  set w := ‖v‖⁻¹ • v with hw
  have hw1 : ‖w‖ = 1 := by simp [hw, norm_smul, hv0.ne']
  have hbd : ∀ τ : ℝ, |τ| = 1 → ∫ e, Real.cosh (⟪r e, (4 * β) • z + τ • w⟫ + 4 * h) ∂ν ≤
      Real.exp (4 * |h|) * Real.exp (p + p ^ 2 / 2) := fun τ hτ => by
    have hn : ‖(4 * β) • z + τ • w‖ ≤ p := (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, hw1, Real.norm_eq_abs, Real.norm_eq_abs, hτ, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 4), hp]
      have := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 4 * |β|)
      linarith)
    refine (integral_cosh_inner_add_le hr _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    gcongr
  have hpt : ∀ e, ⟪(β * Real.sinh (β * ⟪r e, z⟫ + h)) • r e, v⟫ ^ 4 ≤ 24 * β ^ 4 * ‖v‖ ^ 4 *
      (Real.cosh (⟪r e, (4 * β) • z + (1 : ℝ) • w⟫ + 4 * h) +
        Real.cosh (⟪r e, (4 * β) • z + (-1 : ℝ) • w⟫ + 4 * h)) := fun e => by
    set y := β * ⟪r e, z⟫ + h with hy
    set q := ⟪r e, w⟫ with hq
    have e0 : ⟪r e, v⟫ = ‖v‖ * q := by
      rw [hq, hw, inner_smul_right, mul_inv_cancel_left₀ hv0.ne']
    have e1 : ⟪r e, (4 * β) • z + (1 : ℝ) • w⟫ + 4 * h = 4 * y + q := by
      rw [inner_add_right, inner_smul_right, inner_smul_right]; ring
    have e2 : ⟪r e, (4 * β) • z + (-1 : ℝ) • w⟫ + 4 * h = 4 * y - q := by
      rw [inner_add_right, inner_smul_right, inner_smul_right]; ring
    rw [e1, e2, Real.cosh_add, Real.cosh_sub, inner_smul_left, e0]
    have hmul := mul_le_mul (sinh_pow_four_le y) (pow_four_le_cosh q) (by positivity)
      (Real.cosh_pos _).le
    calc _ = β ^ 4 * ‖v‖ ^ 4 * (Real.sinh y ^ 4 * q ^ 4) := by simp; ring
      _ ≤ β ^ 4 * ‖v‖ ^ 4 * (Real.cosh (4 * y) * (48 * Real.cosh q)) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = _ := by ring
  calc _ ≤ ∫ e, 24 * β ^ 4 * ‖v‖ ^ 4 *
        (Real.cosh (⟪r e, (4 * β) • z + (1 : ℝ) • w⟫ + 4 * h) +
          Real.cosh (⟪r e, (4 * β) • z + (-1 : ℝ) • w⟫ + 4 * h)) ∂ν :=
        integral_mono .of_finite .of_finite hpt
    _ ≤ 24 * β ^ 4 * ‖v‖ ^ 4 * (Real.exp (4 * |h|) * Real.exp (p + p ^ 2 / 2) +
          Real.exp (4 * |h|) * Real.exp (p + p ^ 2 / 2)) := by
        rw [integral_const_mul, integral_add .of_finite .of_finite]
        gcongr
        · exact hbd 1 (by simp)
        · exact hbd (-1) (by simp)
    _ = 24 * β ^ 2 * (2 * β ^ 2 * Real.exp (4 * |h|) * Real.exp (p + p ^ 2 / 2)) * ‖v‖ ^ 4 := by
        ring
    _ ≤ 24 * β ^ 2 * rowMomentBound β h R * ‖v‖ ^ 4 := by
        rw [rowMomentBound_def, ← hp]
        gcongr
        linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Removing a random row, fourth moments.** In the setting of
`integral_sq_localizedGibbs_sub_erase_le` the fourth moment of the change of the average of a
function that is `A`-Lipschitz on `B` is at most `(32 A / κ)⁴ (24 β² rowMomentBound β h R)`. -/
theorem integral_pow_four_localizedGibbs_sub_erase_le [DecidableEq ι] {s : Finset ι} {x : ι → E}
    {i : ι} (hr : ∀ u, ∫ e, Real.exp ⟪r e, u⟫ ∂ν ≤ Real.exp (‖u‖ + ‖u‖ ^ 2 / 2))
    (hB : IsCompact B) (hB0 : volume B ≠ 0) (hBR : ∀ z ∈ B, ‖z‖ ≤ R) (hi : i ∈ s) (hκ : 0 < κ)
    (hconc : ConcaveOn ℝ B fun z => ∑ j ∈ s.erase i, Real.log (Real.cosh (β * ⟪x j, z⟫ + h)) -
      a / 2 * ‖z‖ ^ 2 + κ * ‖z‖ ^ 2)
    {F : E → ℝ} (hF : Continuous F) {A : ℝ} (hA : 0 ≤ A)
    (hlip : ∀ y ∈ B, ∀ z ∈ B, |F y - F z| ≤ A * ‖y - z‖) :
    ∫ e, (∫ z, F z ∂localizedGibbs B β a h s (Function.update x i (r e)) -
        ∫ z, F z ∂localizedGibbs B β a h (s.erase i) x) ^ 4 ∂ν ≤
      (32 * A / κ) ^ 4 * (24 * β ^ 2 * rowMomentBound β h R) := by
  have := isProbabilityMeasure_localizedGibbs (β := β) (a := a) (h := h) (s := s.erase i)
    (x := x) hB hB0
  have hμ := variance_localizedGibbs_le hB hB0 hκ hconc
  have hc : (0 : ℝ) ≤ 32 / κ := by positivity
  have hQ : 0 ≤ 24 * β ^ 2 * rowMomentBound β h R :=
    mul_nonneg (by positivity) (rowMomentBound_pos β h R).le
  have hw : ∀ e, MemLp (fun z => Real.cosh (β * ⟪r e, z⟫ + h)) 2
      (localizedGibbs B β a h (s.erase i) x) := fun e =>
    memLp_localizedGibbs hB hB0 (by fun_prop) 2
  have hw1 : ∀ e, 1 ≤ ∫ z, Real.cosh (β * ⟪r e, z⟫ + h) ∂localizedGibbs B β a h (s.erase i) x :=
    fun e => by
      simpa using integral_mono (integrable_const (1 : ℝ)) ((hw e).integrable (by norm_num))
        fun z => Real.one_le_cosh _
  have key := integral_pow_four_reweighted_mean_sub_le (ν := ν) hconc.1 hc hμ
    (memLp_localizedGibbs hB hB0 hF 2) hw (fun e z _ => hasFDerivWithinAt_cosh_inner (r e) B z)
    hQ (fun z hz => integral_inner_sinh_smul_pow_four_le hr (hBR z hz)) one_pos hw1
  simp only [integral_localizedGibbs_update_eq_div hB hi]
  refine key.trans ?_
  have hv : 32 / κ * Var[F; localizedGibbs B β a h (s.erase i) x] ≤ 32 / κ * (32 / κ * A ^ 2) :=
    mul_le_mul_of_nonneg_left (hμ F A hA hlip) hc
  calc _ ≤ (32 / κ * (32 / κ * A ^ 2)) ^ 2 * (24 * β ^ 2 * rowMomentBound β h R) / 1 ^ 4 := by
        have := mul_nonneg hc (variance_nonneg F (localizedGibbs B β a h (s.erase i) x))
        gcongr
    _ = _ := by ring

/-- **Fourth moments inside the Gibbs measure.** If the exponent plus `κ ‖z‖²` is concave on `B`, a
function that is `A`-Lipschitz on `B` satisfies `⟨(F - ⟨F⟩)⁴⟩ ≤ 4 (16 A² / κ)²`. -/
theorem integral_sub_integral_pow_four_localizedGibbs_le [Fintype ι] {x : ι → E}
    (hB : IsCompact B) (hB0 : volume B ≠ 0) (hκ : 0 < κ) (hconc : ConcaveOn ℝ B fun z =>
      ∑ j, Real.log (Real.cosh (β * ⟪x j, z⟫ + h)) - a / 2 * ‖z‖ ^ 2 + κ * ‖z‖ ^ 2)
    {F : E → ℝ} {A : ℝ} (hA : 0 ≤ A) (hlip : ∀ y ∈ B, ∀ z ∈ B, |F y - F z| ≤ A * ‖y - z‖) :
    ∫ z, (F z - ∫ y, F y ∂localizedGibbs B β a h Finset.univ x) ^ 4
        ∂localizedGibbs B β a h Finset.univ x ≤ 4 * (16 * A ^ 2 / κ) ^ 2 := by
  have key := (integral_sub_integral_pow_le_tilted_of_concaveOn (μ₀ := volume) hB.measurableSet hB0
    x (fun _ => h) (LinearMap.id) (fun _ => le_rfl) 0 le_rfl le_rfl hκ hconc
    (by simpa using integrableOn_exp_localizedGibbs hB) hA hlip 2).2
  simp only [zero_mul, inner_zero_left, add_zero, sub_zero] at key
  rw [localizedGibbs_def]
  norm_num at key ⊢
  exact key

variable [Fintype ι] [DecidableEq ι]

/-- **The effect of one row on the square of the average.** With `δ` a bound for the probability
that the exponent plus `κ ‖z‖²` is not concave on `B`, and `|F| ≤ D` on `B`, the mean of
`(⟨F⟩² - ⟨F⟩₋ᵢ²)²`, where the row `i` is removed in `⟨·⟩₋ᵢ`, is at most
`8 (32 A / κ)² C 𝔼 ⟨F⟩₋ᵢ² + 48 (32 A / κ)⁴ β² C + D⁴ δ`, with `C = rowMomentBound β h R`. -/
private theorem integral_sq_sq_localizedGibbs_sub_erase_le
    (hr : ∀ u, ∫ e, Real.exp ⟪r e, u⟫ ∂ν ≤ Real.exp (‖u‖ + ‖u‖ ^ 2 / 2))
    (hB : IsCompact B) (hB0 : volume B ≠ 0) (hBR : ∀ z ∈ B, ‖z‖ ≤ R) (hκ : 0 < κ)
    {F : E → ℝ} (hF : Continuous F) {A D : ℝ} (hA : 0 ≤ A)
    (hlip : ∀ y ∈ B, ∀ z ∈ B, |F y - F z| ≤ A * ‖y - z‖) (hD : ∀ z ∈ B, |F z| ≤ D) {δ : ℝ}
    (hδ : (Measure.pi fun _ : ι => ν).real {ω | ¬ ConcaveOn ℝ B fun z =>
      ∑ j, Real.log (Real.cosh (β * ⟪r (ω j), z⟫ + h)) - a / 2 * ‖z‖ ^ 2 + κ * ‖z‖ ^ 2} ≤ δ)
    (i : ι) :
    ∫ ω, ((∫ z, F z ∂localizedGibbs B β a h Finset.univ (fun j => r (ω j))) ^ 2 -
        (∫ z, F z ∂localizedGibbs B β a h (Finset.univ.erase i) (fun j => r (ω j))) ^ 2) ^ 2
        ∂Measure.pi (fun _ : ι => ν) ≤
      8 * ((32 * A / κ) ^ 2 * rowMomentBound β h R) *
          ∫ ω, (∫ z, F z ∂localizedGibbs B β a h (Finset.univ.erase i) (fun j => r (ω j))) ^ 2
            ∂Measure.pi (fun _ : ι => ν) +
        2 * ((32 * A / κ) ^ 4 * (24 * β ^ 2 * rowMomentBound β h R)) + D ^ 4 * δ := by
  have hup : ∀ (ω : ι → X) e, (fun j => r (Function.update ω i e j)) =
      Function.update (fun j => r (ω j)) i (r e) := fun ω e => Function.comp_update r ω i e
  have hcongr : ∀ (ω : ι → X) e, localizedGibbs B β a h (Finset.univ.erase i)
      (fun j => r (Function.update ω i e j)) =
        localizedGibbs B β a h (Finset.univ.erase i) (fun j => r (ω j)) := fun ω e =>
    localizedGibbs_congr fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hC := (rowMomentBound_pos β h R).le
  have hbd := fun s (ω : ι → X) => (Real.norm_eq_abs _).symm.trans_le
    (norm_integral_localizedGibbs_le (β := β) (a := a) (h := h) hB hB0 (T := F) hD s
      fun j => r (ω j))
  refine (integral_sq_sq_sub_sq_le_of_update (fun _ : ι => ν) .of_discrete .of_discrete i
    (φ := fun ω => ∫ z, F z ∂localizedGibbs B β a h Finset.univ fun j => r (ω j))
    (ψ := fun ω => ∫ z, F z ∂localizedGibbs B β a h (Finset.univ.erase i) fun j => r (ω j))
    (S := {ω | ConcaveOn ℝ B fun z => ∑ j ∈ Finset.univ.erase i,
      Real.log (Real.cosh (β * ⟪r (ω j), z⟫ + h)) - a / 2 * ‖z‖ ^ 2 + κ * ‖z‖ ^ 2})
    (c₂ := (32 * A / κ) ^ 2 * rowMomentBound β h R)
    (c₄ := (32 * A / κ) ^ 4 * (24 * β ^ 2 * rowMomentBound β h R)) (D := D)
    (Set.toFinite _).measurableSet (fun ω e => ?_) (fun ω e => by rw [hcongr]) (by positivity)
    (by positivity) (fun ω hω => ?_) (fun ω hω => ?_) (fun _ => .of_finite) (fun _ => .of_finite)
    (hbd _) (hbd _)).trans ?_
  · have hsum : ∀ z, ∑ j ∈ Finset.univ.erase i,
        Real.log (Real.cosh (β * ⟪r (Function.update ω i e j), z⟫ + h)) =
        ∑ j ∈ Finset.univ.erase i, Real.log (Real.cosh (β * ⟪r (ω j), z⟫ + h)) := fun z =>
      Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    simp only [Set.mem_ofPred_eq, hsum]
  · simp only [hup]
    exact integral_sq_localizedGibbs_sub_erase_le hr hB hB0 hBR (Finset.mem_univ i) hκ hω hF hA hlip
  · simp only [hup]
    exact integral_pow_four_localizedGibbs_sub_erase_le hr hB hB0 hBR (Finset.mem_univ i) hκ hω hF
      hA hlip
  · gcongr
    refine le_trans (measureReal_mono ?_) hδ
    exact fun ω hω hc => hω (concaveOn_localizedGibbs_exponent_mono (Finset.erase_subset _ _) hc)

omit [DecidableEq ι] in
/-- **The fourth moment of the average of a Lipschitz function.** Let `F` be `A`-Lipschitz on `B`
with `|F| ≤ D` there, let `N` be the number of rows, `δ` a bound for the probability that the
exponent plus `κ ‖z‖²` is not concave on `B`, and let `V` be at least `N` times the bound
`(32 A / κ)² C + 4 D² δ` for the effect of one row, with `C = rowMomentBound β h R`. If `𝔼 ⟨F⟩ = 0`,
the fourth moment of `⟨F⟩` is at most `33 V² + N (48 (32 A / κ)⁴ β² C + D⁴ δ)`. -/
theorem integral_pow_four_integral_localizedGibbs_le [Nonempty ι]
    (hr : ∀ u, ∫ e, Real.exp ⟪r e, u⟫ ∂ν ≤ Real.exp (‖u‖ + ‖u‖ ^ 2 / 2))
    (hB : IsCompact B) (hB0 : volume B ≠ 0) (hBR : ∀ z ∈ B, ‖z‖ ≤ R) (hκ : 0 < κ)
    {F : E → ℝ} (hF : Continuous F) {A D : ℝ} (hA : 0 ≤ A)
    (hlip : ∀ y ∈ B, ∀ z ∈ B, |F y - F z| ≤ A * ‖y - z‖) (hD : ∀ z ∈ B, |F z| ≤ D)
    (hmean : ∫ ω, ∫ z, F z ∂localizedGibbs B β a h Finset.univ (fun j => r (ω j))
      ∂Measure.pi (fun _ : ι => ν) = 0) {δ V : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : (Measure.pi fun _ : ι => ν).real {ω | ¬ ConcaveOn ℝ B fun z =>
      ∑ j, Real.log (Real.cosh (β * ⟪r (ω j), z⟫ + h)) - a / 2 * ‖z‖ ^ 2 + κ * ‖z‖ ^ 2} ≤ δ)
    (hV : Fintype.card ι * ((32 * A / κ) ^ 2 * rowMomentBound β h R + (2 * D) ^ 2 * δ) ≤ V) :
    ∫ ω, (∫ z, F z ∂localizedGibbs B β a h Finset.univ (fun j => r (ω j))) ^ 4
        ∂Measure.pi (fun _ : ι => ν) ≤
      33 * V ^ 2 + Fintype.card ι * (2 * ((32 * A / κ) ^ 4 * (24 * β ^ 2 * rowMomentBound β h R)) +
        D ^ 4 * δ) := by
  classical
  set c := (32 * A / κ) ^ 2 * rowMomentBound β h R with hc
  have hC := (rowMomentBound_pos β h R).le
  have hc0 : 0 ≤ c := by positivity
  have hN : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
  have hcδ : c + (2 * D) ^ 2 * δ ≤ V := (le_mul_of_one_le_left (by positivity) hN).trans hV
  let φ : (ι → X) → ℝ := fun ω => ∫ z, F z ∂localizedGibbs B β a h Finset.univ fun j => r (ω j)
  let ψ : ι → (ι → X) → ℝ := fun i ω =>
    ∫ z, F z ∂localizedGibbs B β a h (Finset.univ.erase i) fun j => r (ω j)
  have hψi : ∀ i ω e, ψ i (Function.update ω i e) = ψ i ω := fun i ω e =>
    congrArg (fun μ => ∫ z, F z ∂μ) (localizedGibbs_congr fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  have h1 : ∀ i, ∫ ω, (φ ω - ψ i ω) ^ 2 ∂Measure.pi (fun _ : ι => ν) ≤ c + (2 * D) ^ 2 * δ :=
    fun i => (integral_sq_localizedGibbs_univ_sub_erase_le hr hB hB0 hBR hκ hF hA hlip hD i).trans
      (by gcongr)
  have h2 : ∫ ω, φ ω ^ 2 ∂Measure.pi (fun _ : ι => ν) ≤ V := by
    have h := integral_sq_sub_integral_le_sum_of_update_eq (fun _ : ι => ν) (φ := φ) (ψ := ψ)
      .of_discrete (fun _ => .of_discrete) (fun _ => .of_discrete) hψi
    simp only [φ, hmean, sub_zero] at h
    refine h.trans ((Finset.sum_le_sum fun i _ => h1 i).trans ?_)
    rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h3 : ∀ i, ∫ ω, ψ i ω ^ 2 ∂Measure.pi (fun _ : ι => ν) ≤ 4 * V := fun i => by
    have h : ∀ ω, ψ i ω ^ 2 ≤ 2 * φ ω ^ 2 + 2 * (φ ω - ψ i ω) ^ 2 := fun ω => by
      linarith [sq_nonneg (2 * φ ω - ψ i ω)]
    refine (integral_mono .of_finite .of_finite h).trans ?_
    rw [integral_add .of_finite .of_finite, integral_const_mul, integral_const_mul]
    linarith [h1 i]
  refine (integral_pow_four_le_of_update_eq (fun _ : ι => ν) (φ := φ) (ψ := ψ) .of_discrete
    (fun _ => .of_discrete) (fun _ => .of_discrete) hψi).trans ?_
  have h4 : (∫ ω, φ ω ^ 2 ∂Measure.pi (fun _ : ι => ν)) ^ 2 ≤ V ^ 2 :=
    pow_le_pow_left₀ (integral_nonneg fun ω => sq_nonneg _) h2 2
  have h5 : ∀ i, _ := fun i =>
    integral_sq_sq_localizedGibbs_sub_erase_le hr hB hB0 hBR hκ hF hA hlip hD hδ i
  have hV0 : 0 ≤ V := (by positivity : 0 ≤ c + (2 * D) ^ 2 * δ).trans hcδ
  have h6 : Fintype.card ι * c ≤ V := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (by positivity)) (by positivity)).trans hV
  refine (add_le_add h4 (Finset.sum_le_sum fun i _ => (h5 i).trans (add_le_add_left (add_le_add_left
    (mul_le_mul_of_nonneg_left (h3 i) (by positivity)) _) _))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_right h6 hV0]

omit [DecidableEq ι] in
/-- **The total fourth moment of a Lipschitz function.** Let `F` be `A`-Lipschitz on `B` with
`|F| ≤ D` there, let `N` be the number of rows, `δ` a bound for the probability that the exponent
plus `κ ‖z‖²` is not concave on `B`, and `C = rowMomentBound β h R`. The mean of
`⟨(F - 𝔼 ⟨F⟩)⁴⟩` is bounded by the fluctuations inside the Gibbs measure and those of `⟨F⟩`. -/
theorem integral_integral_pow_four_sub_mean_localizedGibbs_le [Nonempty ι]
    (hr : ∀ u, ∫ e, Real.exp ⟪r e, u⟫ ∂ν ≤ Real.exp (‖u‖ + ‖u‖ ^ 2 / 2))
    (hB : IsCompact B) (hB0 : volume B ≠ 0) (hBR : ∀ z ∈ B, ‖z‖ ≤ R) (hκ : 0 < κ)
    {F : E → ℝ} (hF : Continuous F) {A D : ℝ} (hA : 0 ≤ A)
    (hlip : ∀ y ∈ B, ∀ z ∈ B, |F y - F z| ≤ A * ‖y - z‖) (hD : ∀ z ∈ B, |F z| ≤ D)
    {δ V : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : (Measure.pi fun _ : ι => ν).real {ω | ¬ ConcaveOn ℝ B fun z =>
      ∑ j, Real.log (Real.cosh (β * ⟪r (ω j), z⟫ + h)) - a / 2 * ‖z‖ ^ 2 + κ * ‖z‖ ^ 2} ≤ δ)
    (hV : Fintype.card ι * ((32 * A / κ) ^ 2 * rowMomentBound β h R + (4 * D) ^ 2 * δ) ≤ V) :
    ∫ ω, ∫ z, (F z - ∫ ω', ∫ y, F y ∂localizedGibbs B β a h Finset.univ (fun j => r (ω' j))
          ∂Measure.pi (fun _ : ι => ν)) ^ 4
        ∂localizedGibbs B β a h Finset.univ (fun j => r (ω j)) ∂Measure.pi (fun _ : ι => ν) ≤
      8 * (4 * (16 * A ^ 2 / κ) ^ 2 + (2 * D) ^ 4 * δ) + 8 * (33 * V ^ 2 + Fintype.card ι *
        (2 * ((32 * A / κ) ^ 4 * (24 * β ^ 2 * rowMomentBound β h R)) + (2 * D) ^ 4 * δ)) := by
  classical
  set c := ∫ ω', ∫ y, F y ∂localizedGibbs B β a h Finset.univ (fun j => r (ω' j))
    ∂Measure.pi (fun _ : ι => ν) with hc
  let S : Set (ι → X) := {ω | ¬ ConcaveOn ℝ B fun z =>
    ∑ j, Real.log (Real.cosh (β * ⟪r (ω j), z⟫ + h)) - a / 2 * ‖z‖ ^ 2 + κ * ‖z‖ ^ 2}
  have hS : MeasurableSet S := (Set.toFinite _).measurableSet
  have hprob := fun ω : ι → X => isProbabilityMeasure_localizedGibbs (β := β) (a := a) (h := h)
    (s := Finset.univ) (x := fun j => r (ω j)) hB hB0
  have hbd : ∀ ω : ι → X, |∫ y, F y ∂localizedGibbs B β a h Finset.univ (fun j => r (ω j))| ≤ D :=
    fun ω => (Real.norm_eq_abs _).symm.trans_le (norm_integral_localizedGibbs_le hB hB0 hD _ _)
  have hcD : |c| ≤ D := by
    simpa using norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : ι => ν)
      (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hbd ω))
  have hint : ∀ (ω : ι → X) (b : ℝ) (n : ℕ), Integrable (fun z => (F z - b) ^ n)
      (localizedGibbs B β a h Finset.univ (fun j => r (ω j))) := fun ω b n =>
    memLp_one_iff_integrable.1 (memLp_localizedGibbs hB hB0 (by fun_prop) 1)
  have hFi := fun ω : ι → X => by simpa using hint ω 0 1
  have hX : ∀ ω : ι → X, ∫ z, (F z - c) ∂localizedGibbs B β a h Finset.univ (fun j => r (ω j)) =
      ∫ z, F z ∂localizedGibbs B β a h Finset.univ (fun j => r (ω j)) - c := fun ω => by
    rw [integral_sub (hFi ω) (integrable_const _)]; simp
  have hin : ∀ ω : ι → X, ∫ z, (F z - ∫ y, F y ∂localizedGibbs B β a h Finset.univ
      (fun j => r (ω j))) ^ 4 ∂localizedGibbs B β a h Finset.univ (fun j => r (ω j)) ≤
      4 * (16 * A ^ 2 / κ) ^ 2 + S.indicator (fun _ => (2 * D) ^ 4) ω := fun ω => by
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]
      refine le_add_of_nonneg_of_le (by positivity) ((integral_mono_ae (hint ω _ 4)
        (integrable_const ((2 * D) ^ 4)) ?_).trans_eq (by simp))
      filter_upwards [ae_mem_localizedGibbs hB] with z hz
      rw [← (by decide : Even 4).pow_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans ((add_le_add (hD z hz) (hbd ω)).trans_eq (two_mul D).symm)) 4
    · rw [Set.indicator_of_notMem hω, add_zero]
      exact integral_sub_integral_pow_four_localizedGibbs_le hB hB0 hκ (not_not.1 hω) hA hlip
  have hsplit : ∀ ω : ι → X, ∫ z, (F z - c) ^ 4 ∂localizedGibbs B β a h Finset.univ
      (fun j => r (ω j)) ≤ 8 * (4 * (16 * A ^ 2 / κ) ^ 2 + S.indicator (fun _ => (2 * D) ^ 4) ω) +
        8 * (∫ z, (F z - c) ∂localizedGibbs B β a h Finset.univ (fun j => r (ω j))) ^ 4 :=
    fun ω => by
    rw [hX]
    have h1 := integral_sub_pow_le_two_pow_mul_add hF.aestronglyMeasurable
      ((ae_mem_localizedGibbs (β := β) (a := a) (h := h) (s := Finset.univ)
        (x := fun j => r (ω j)) hB).mono fun z hz => abs_le.1 (hD z hz)) c 2
    norm_num [mul_add] at h1
    linarith [hin ω]
  have hmean : ∫ ω, ∫ z, (F z - c) ∂localizedGibbs B β a h Finset.univ (fun j => r (ω j))
      ∂Measure.pi (fun _ : ι => ν) = 0 := by
    simp only [hX]
    rw [integral_sub .of_finite .of_finite, ← hc]; simp
  have key := integral_pow_four_integral_localizedGibbs_le (F := fun z => F z - c) (V := V) hr hB
    hB0 hBR hκ (hF.sub continuous_const) hA (fun y hy z hz => by simpa using hlip y hy z hz) (D :=
        2 * D)
    (fun z hz => (abs_sub _ _).trans ((add_le_add (hD z hz) hcD).trans_eq (two_mul D).symm))
    hmean hδ0 hδ (by rwa [← mul_assoc 2 2 D, (by norm_num : (2 : ℝ) * 2 = 4)])
  refine (integral_mono .of_finite .of_finite hsplit).trans ?_
  rw [integral_add .of_finite .of_finite, integral_const_mul, integral_const_mul,
    integral_add .of_finite .of_finite, integral_indicator_const _ hS]
  refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add (by simp) ?_) (by norm_num))
    (mul_le_mul_of_nonneg_left key (by norm_num))
  rw [smul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left hδ (by positivity)

end SpinGlasses

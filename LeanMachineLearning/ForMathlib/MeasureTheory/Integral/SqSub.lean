/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Expanding the integral of a squared difference

For `RCLike`-valued functions `f`, `g` with `f²`, `g²` and `f g` integrable,
`∫ (f - g)² = ∫ f² - 2 ∫ f g + ∫ g²`, and the analogue for squared distances in an inner product
space. Also: integrability of powers of bounded functions (and of integrals of bounded functions,
`integrable_pow_integral_of_abs_le`), and three-term triangle inequalities in
`L²` and `L^{2k}`, stated for functions in a normed group with real corollaries.
-/

@[expose] public section

namespace MeasureTheory

/-- If the `m`-th power of the distance from one center is integrable for a finite measure, then
so is the `m`-th power of the distance from any other center. -/
theorem integrable_norm_sub_pow_of_integrable_norm_sub_pow {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → E}
    (hX : AEStronglyMeasurable X P) {c : E} {m : ℕ}
    (h : Integrable (fun ω => ‖X ω - c‖ ^ m) P) (a : E) :
    Integrable (fun ω => ‖X ω - a‖ ^ m) P := by
  refine ((h.add (integrable_const (‖c - a‖ ^ m))).const_mul (2 ^ (m - 1))).mono'
    ((hX.sub aestronglyMeasurable_const).norm.pow m) (Filter.Eventually.of_forall fun ω => ?_)
  rw [norm_pow, norm_norm]
  have h1 : ‖X ω - a‖ ≤ ‖X ω - c‖ + ‖c - a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 m).trans ?_
  exact add_pow_le (norm_nonneg _) (norm_nonneg _) m

/-- A function whose centered `m`-th power is integrable has integrable `m`-th power about every
other center (real-valued form of `integrable_norm_sub_pow_of_integrable_norm_sub_pow`). -/
theorem integrable_sub_pow_of_integrable_abs_pow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} (hX : AEStronglyMeasurable X P) {c : ℝ}
    {m : ℕ} (h : Integrable (fun ω => |X ω - c| ^ m) P) (a : ℝ) :
    Integrable (fun ω => (X ω - a) ^ m) P := by
  have h' := integrable_norm_sub_pow_of_integrable_norm_sub_pow hX
    (c := c) (m := m) (by simpa only [Real.norm_eq_abs] using h) a
  exact (integrable_norm_iff ((hX.sub aestronglyMeasurable_const).pow m)).1
    (by simpa only [Pi.sub_apply, Pi.pow_apply, norm_pow] using h')


/-- The integral of a squared distance in an inner product space over `𝕜 = ℝ` or `ℂ` expands as
`∫ ‖f‖² - 2 ∫ re ⟪f, g⟫ + ∫ ‖g‖²`. -/
theorem integral_norm_sub_sq {Ω 𝕜 E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {f g : Ω → E}
    (hf : Integrable (fun ω => ‖f ω‖ ^ 2) μ) (hg : Integrable (fun ω => ‖g ω‖ ^ 2) μ)
    (hfg : Integrable (fun ω => RCLike.re (inner 𝕜 (f ω) (g ω))) μ) :
    ∫ ω, ‖f ω - g ω‖ ^ 2 ∂μ = ∫ ω, ‖f ω‖ ^ 2 ∂μ -
      2 * ∫ ω, RCLike.re (inner 𝕜 (f ω) (g ω)) ∂μ + ∫ ω, ‖g ω‖ ^ 2 ∂μ := by
  have h1 : Integrable (fun ω => ‖f ω‖ ^ 2 - 2 * RCLike.re (inner 𝕜 (f ω) (g ω))) μ :=
    hf.sub (hfg.const_mul 2)
  simp_rw [@norm_sub_sq 𝕜]
  rw [integral_add h1 hg, integral_sub hf (hfg.const_mul 2), integral_const_mul]

/-- The integral of a squared distance in a real inner product space expands as
`∫ ‖f‖² - 2 ∫ ⟪f, g⟫ + ∫ ‖g‖²`. -/
theorem integral_norm_sub_sq_real {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : Ω → E}
    (hf : Integrable (fun ω => ‖f ω‖ ^ 2) μ) (hg : Integrable (fun ω => ‖g ω‖ ^ 2) μ)
    (hfg : Integrable (fun ω => inner ℝ (f ω) (g ω)) μ) :
    ∫ ω, ‖f ω - g ω‖ ^ 2 ∂μ =
      ∫ ω, ‖f ω‖ ^ 2 ∂μ - 2 * ∫ ω, inner ℝ (f ω) (g ω) ∂μ + ∫ ω, ‖g ω‖ ^ 2 ∂μ := by
  have h1 : Integrable (fun ω => ‖f ω‖ ^ 2 - 2 * inner ℝ (f ω) (g ω)) μ :=
    hf.sub (hfg.const_mul 2)
  simp_rw [norm_sub_sq_real]
  rw [integral_add h1 hg, integral_sub hf (hfg.const_mul 2), integral_const_mul]

/-- The integral of a squared difference expands as `∫ f² - 2 ∫ f g + ∫ g²`. The functions may
take values in any `RCLike` field. -/
theorem integral_sq_sub {Ω 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → 𝕜}
    (hf : Integrable (fun ω => f ω ^ 2) μ) (hg : Integrable (fun ω => g ω ^ 2) μ)
    (hfg : Integrable (fun ω => f ω * g ω) μ) :
    ∫ ω, (f ω - g ω) ^ 2 ∂μ = ∫ ω, f ω ^ 2 ∂μ - 2 * ∫ ω, f ω * g ω ∂μ + ∫ ω, g ω ^ 2 ∂μ := by
  have e : ∀ ω, (f ω - g ω) ^ 2 = (f ω ^ 2 - 2 * (f ω * g ω)) + g ω ^ 2 := fun ω => by ring
  simp_rw [e]
  have h1 : Integrable (fun ω => f ω ^ 2 - 2 * (f ω * g ω)) μ := hf.sub (hfg.const_mul 2)
  rw [integral_add h1 hg, integral_sub hf (hfg.const_mul 2), integral_const_mul]

/-- Every power of an a.e. bounded function with values in a normed ring is integrable for a
finite measure. -/
theorem integrable_pow_of_ae_norm_le {Ω R : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedRing R] [NormOneClass R] [IsFiniteMeasure μ] {f : Ω → R}
    (hf : AEStronglyMeasurable f μ) (n : ℕ) {C : ℝ} (hC : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ C) :
    Integrable (fun ω => f ω ^ n) μ :=
  Integrable.of_bound (hf.pow n) (C ^ n)
    (hC.mono fun _ h => (norm_pow_le _ n).trans (pow_le_pow_left₀ (norm_nonneg _) h n))

/-- Every power of a bounded real function is integrable for a finite measure (real form of
`integrable_pow_of_ae_norm_le`). -/
theorem integrable_pow_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (n : ℕ) {C : ℝ}
    (hC : ∀ ω, |f ω| ≤ C) : Integrable (fun ω => f ω ^ n) μ :=
  integrable_pow_of_ae_norm_le hf n
    (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hC ω)

/-- **Powers of an integral of a bounded function.**  If `φ` is jointly strongly measurable and
`|φ y a| ≤ B`, then every power of `y ↦ ∫ φ y a dν(a)` is integrable against a finite measure `P`,
for every finite measure `ν`. -/
theorem integrable_pow_integral_of_abs_le {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsFiniteMeasure P] {ν : Measure α} [IsFiniteMeasure ν] {φ : Ω → α → ℝ}
    (hφ : StronglyMeasurable (Function.uncurry φ)) {B : ℝ} (hB : ∀ y a, |φ y a| ≤ B) (m : ℕ) :
    Integrable (fun y => (∫ a, φ y a ∂ν) ^ m) P :=
  integrable_pow_of_abs_le hφ.integral_prod_right'.aestronglyMeasurable m fun y => by
    simpa using norm_integral_le_of_norm_le_const (μ := ν) (C := B)
      (ae_of_all _ fun a => (Real.norm_eq_abs _).trans_le (hB y a))

/-- The square of a bounded real function is integrable for a finite measure. -/
theorem integrable_sq_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) :
    Integrable (fun ω => f ω ^ 2) μ :=
  integrable_pow_of_abs_le hf 2 hC

/-- Powers of `tanh ∘ Y` are integrable for any finite measure and
almost-everywhere measurable `Y`. -/
theorem integrable_tanh_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (Y : Ω → ℝ) (hY : AEMeasurable Y μ) (k : ℕ) :
    Integrable (fun ω => Real.tanh (Y ω) ^ k) μ := by
  refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun ω => ?_)
  · exact ((continuous_pow k).comp Real.continuous_tanh).aestronglyMeasurable.comp_aemeasurable hY
  · rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_tanh_lt_one (Y ω)).le

/-- `tanh² ∘ Y` is integrable for any finite measure and almost-everywhere measurable `Y`. -/
theorem integrable_tanh_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (Y : Ω → ℝ) (hY : AEMeasurable Y μ) :
    Integrable (fun ω => Real.tanh (Y ω) ^ 2) μ :=
  integrable_tanh_pow Y hY 2

/-- `𝔼 tanh² Y ∈ [0, 1]` for a probability measure (no measurability is needed: the integral of a
non-integrable function is `0`). -/
theorem integral_tanh_sq_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Y : Ω → ℝ) :
    ∫ ω, Real.tanh (Y ω) ^ 2 ∂P ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun ω => sq_nonneg _, ?_⟩
  calc ∫ ω, Real.tanh (Y ω) ^ 2 ∂P ≤ ∫ _ω, (1 : ℝ) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) (integrable_const _)
          (ae_of_all _ fun ω => (Real.tanh_sq_lt_one _).le)
    _ = 1 := by simp

/-- `𝔼 tanh⁴ Y ≤ 𝔼 tanh² Y` for any finite measure. -/
theorem integral_tanh_pow_four_le_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (Y : Ω → ℝ) (hY : AEMeasurable Y μ) :
    ∫ ω, Real.tanh (Y ω) ^ 4 ∂μ ≤ ∫ ω, Real.tanh (Y ω) ^ 2 ∂μ := by
  refine integral_mono (integrable_tanh_pow Y hY 4) (integrable_tanh_pow Y hY 2) fun ω => ?_
  nlinarith [(Real.tanh_sq_lt_one (Y ω)).le]

/-- **Quartic expansion:** if `X⁴` is integrable for a finite measure `μ`, then
`𝔼 X⁴ - 2 𝔼 X² + μ(univ) = 𝔼 (1 - X²)²`. Integrability of `X²` follows: `X² = √(X⁴)` is
a.e. strongly measurable and `X² ≤ 1 + X⁴`. -/
theorem integral_pow_four_sub_two_mul_add_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (h4 : Integrable (fun ω => X ω ^ 4) μ) :
    (∫ ω, X ω ^ 4 ∂μ) - 2 * (∫ ω, X ω ^ 2 ∂μ) + μ.real Set.univ =
      ∫ ω, (1 - X ω ^ 2) ^ 2 ∂μ := by
  have h2 : Integrable (fun ω => X ω ^ 2) μ := by
    refine ((integrable_const 1).add h4).mono' ?_ (ae_of_all _ fun ω => ?_)
    · refine (Real.continuous_sqrt.measurable.comp_aemeasurable
        h4.aestronglyMeasurable.aemeasurable).aestronglyMeasurable.congr
        (ae_of_all _ fun ω => ?_)
      change √(X ω ^ 4) = X ω ^ 2
      rw [show X ω ^ 4 = (X ω ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
    · rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
      nlinarith [sq_nonneg (X ω ^ 2 - 1)]
  have e : ∀ ω, (1 - X ω ^ 2) ^ 2 = (X ω ^ 4 - 2 * X ω ^ 2) + 1 := fun ω => by ring
  simp_rw [e]
  have hi : Integrable (fun ω => X ω ^ 4 - 2 * X ω ^ 2) μ := h4.sub (h2.const_mul 2)
  rw [integral_add hi (integrable_const _), integral_sub h4 (h2.const_mul 2),
    integral_const_mul]
  simp

/-- **Reciprocal-cosh identity:** `𝔼 tanh⁴ Y - 2 𝔼 tanh² Y + μ(univ) = 𝔼 (cosh Y)⁻⁴` for any
finite measure. -/
theorem integral_tanh_pow_four_sub_two_mul_add_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (Y : Ω → ℝ) (hY : AEMeasurable Y μ) :
    (∫ ω, Real.tanh (Y ω) ^ 4 ∂μ) - 2 * (∫ ω, Real.tanh (Y ω) ^ 2 ∂μ) + μ.real Set.univ =
      ∫ ω, ((Real.cosh (Y ω))⁻¹) ^ 4 ∂μ := by
  rw [integral_pow_four_sub_two_mul_add_eq (integrable_tanh_pow Y hY 4)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Real.one_sub_tanh_sq, one_div, ← inv_pow]
  ring

/-- **Three-term triangle inequality in `L²`**, in any normed group:
`∫ ‖a + b + c‖² ≤ 3 ∫ ‖a‖² + 3 ∫ ‖b‖² + 3 ∫ ‖c‖²` when `‖a‖², ‖b‖², ‖c‖²` are integrable. No
measurability of `a + b + c` is needed. -/
theorem integral_norm_add_add_sq_le {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {a b c : Ω → E} (ha : Integrable (fun ω => ‖a ω‖ ^ 2) μ)
    (hb : Integrable (fun ω => ‖b ω‖ ^ 2) μ) (hc : Integrable (fun ω => ‖c ω‖ ^ 2) μ) :
    ∫ ω, ‖a ω + b ω + c ω‖ ^ 2 ∂μ ≤
      3 * ∫ ω, ‖a ω‖ ^ 2 ∂μ + 3 * ∫ ω, ‖b ω‖ ^ 2 ∂μ + 3 * ∫ ω, ‖c ω‖ ^ 2 ∂μ := by
  have hab : Integrable (fun ω => 3 * ‖a ω‖ ^ 2 + 3 * ‖b ω‖ ^ 2) μ :=
    (ha.const_mul 3).add (hb.const_mul 3)
  have hint : Integrable (fun ω => 3 * ‖a ω‖ ^ 2 + 3 * ‖b ω‖ ^ 2 + 3 * ‖c ω‖ ^ 2) μ :=
    hab.add (hc.const_mul 3)
  calc ∫ ω, ‖a ω + b ω + c ω‖ ^ 2 ∂μ
        ≤ ∫ ω, (3 * ‖a ω‖ ^ 2 + 3 * ‖b ω‖ ^ 2 + 3 * ‖c ω‖ ^ 2) ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => sq_nonneg _) hint
          (Filter.Eventually.of_forall fun ω => by
            have h := norm_add₃_le (a := a ω) (b := b ω) (c := c ω)
            have h0 := norm_nonneg (a ω + b ω + c ω)
            nlinarith [sq_nonneg (‖a ω‖ - ‖b ω‖), sq_nonneg (‖a ω‖ - ‖c ω‖),
              sq_nonneg (‖b ω‖ - ‖c ω‖), norm_nonneg (a ω), norm_nonneg (b ω),
              norm_nonneg (c ω)])
    _ = _ := by
        rw [integral_add hab (hc.const_mul 3), integral_add (ha.const_mul 3) (hb.const_mul 3),
          integral_const_mul, integral_const_mul, integral_const_mul]

/-- **Three-term triangle inequality in `L²`:**
`∫ (a + b + c)² ≤ 3 ∫ a² + 3 ∫ b² + 3 ∫ c²` for square-integrable real `a, b, c` (real form of
`integral_norm_add_add_sq_le`). -/
theorem integral_sq_add_add_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b c : Ω → ℝ} (ha : Integrable (fun ω => a ω ^ 2) μ) (hb : Integrable (fun ω => b ω ^ 2) μ)
    (hc : Integrable (fun ω => c ω ^ 2) μ) :
    ∫ ω, (a ω + b ω + c ω) ^ 2 ∂μ ≤
      3 * ∫ ω, a ω ^ 2 ∂μ + 3 * ∫ ω, b ω ^ 2 ∂μ + 3 * ∫ ω, c ω ^ 2 ∂μ := by
  simpa only [Real.norm_eq_abs, sq_abs] using integral_norm_add_add_sq_le (μ := μ)
    (a := a) (b := b) (c := c) (by simpa only [Real.norm_eq_abs, sq_abs] using ha)
    (by simpa only [Real.norm_eq_abs, sq_abs] using hb)
    (by simpa only [Real.norm_eq_abs, sq_abs] using hc)

/-- **Three-term triangle inequality in `L^{2k}`**, vector-valued: if `‖Δ‖ ≤ a + b + c` almost
everywhere and `a^{2k}, b^{2k}, c^{2k}` are integrable then
`∫ ‖Δ‖^{2k} ≤ 2^{2k-1} ∫ a^{2k} + 2^{2k-1} (2^{2k-1} ∫ b^{2k} + 2^{2k-1} ∫ c^{2k})`. -/
theorem integral_norm_pow_le_of_ae_norm_le_add_add {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup E] {k : ℕ} {Δ : Ω → E} {a b c : Ω → ℝ}
    (hΔ : ∀ᵐ ω ∂μ, ‖Δ ω‖ ≤ a ω + b ω + c ω)
    (ha : Integrable (fun ω => a ω ^ (2 * k)) μ) (hb : Integrable (fun ω => b ω ^ (2 * k)) μ)
    (hc : Integrable (fun ω => c ω ^ (2 * k)) μ) :
    ∫ ω, ‖Δ ω‖ ^ (2 * k) ∂μ ≤ 2 ^ (2 * k - 1) * ∫ ω, a ω ^ (2 * k) ∂μ +
      2 ^ (2 * k - 1) * (2 ^ (2 * k - 1) * ∫ ω, b ω ^ (2 * k) ∂μ +
        2 ^ (2 * k - 1) * ∫ ω, c ω ^ (2 * k) ∂μ) := by
  have hbc : Integrable (fun ω => 2 ^ (2 * k - 1) * b ω ^ (2 * k) +
      2 ^ (2 * k - 1) * c ω ^ (2 * k)) μ := (hb.const_mul _).add (hc.const_mul _)
  have hint : Integrable (fun ω => 2 ^ (2 * k - 1) * a ω ^ (2 * k) +
      2 ^ (2 * k - 1) * (2 ^ (2 * k - 1) * b ω ^ (2 * k) +
        2 ^ (2 * k - 1) * c ω ^ (2 * k))) μ :=
    (ha.const_mul _).add (hbc.const_mul _)
  have he : Even (2 * k) := ⟨k, by ring⟩
  calc ∫ ω, ‖Δ ω‖ ^ (2 * k) ∂μ ≤ _ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => by positivity) hint
          (hΔ.mono fun ω h => by
            beta_reduce
            refine (pow_le_pow_left₀ (norm_nonneg _) h _).trans ?_
            rw [add_assoc]
            refine (add_pow_two_mul_le (k := k) _ _).trans ?_
            have := add_pow_two_mul_le (k := k) (b ω) (c ω)
            nlinarith [pow_pos (two_pos : (0:ℝ) < 2) (2 * k - 1), this,
              he.pow_nonneg (a ω)])
    _ = _ := by
        rw [integral_add (ha.const_mul _) (hbc.const_mul _), integral_const_mul,
          integral_const_mul, integral_add (hb.const_mul _) (hc.const_mul _),
          integral_const_mul, integral_const_mul]

/-- **Three-term triangle inequality in `L^{2k}`:** if `|Δ| ≤ a + b + c` almost everywhere and
`a^{2k}, b^{2k}, c^{2k}` are integrable then (real form of
`integral_norm_pow_le_of_ae_norm_le_add_add`)
`∫ Δ^{2k} ≤ 2^{2k-1} ∫ a^{2k} + 2^{2k-1} (2^{2k-1} ∫ b^{2k} + 2^{2k-1} ∫ c^{2k})`. -/
theorem integral_pow_le_of_abs_le_add_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : ℕ} {Δ a b c : Ω → ℝ} (hΔ : ∀ᵐ ω ∂μ, |Δ ω| ≤ a ω + b ω + c ω)
    (ha : Integrable (fun ω => a ω ^ (2 * k)) μ) (hb : Integrable (fun ω => b ω ^ (2 * k)) μ)
    (hc : Integrable (fun ω => c ω ^ (2 * k)) μ) :
    ∫ ω, Δ ω ^ (2 * k) ∂μ ≤ 2 ^ (2 * k - 1) * ∫ ω, a ω ^ (2 * k) ∂μ +
      2 ^ (2 * k - 1) * (2 ^ (2 * k - 1) * ∫ ω, b ω ^ (2 * k) ∂μ +
        2 ^ (2 * k - 1) * ∫ ω, c ω ^ (2 * k) ∂μ) := by
  have he : Even (2 * k) := ⟨k, by ring⟩
  simpa only [Real.norm_eq_abs, he.pow_abs] using
    integral_norm_pow_le_of_ae_norm_le_add_add (k := k) (Δ := Δ)
      (by simpa only [Real.norm_eq_abs] using hΔ) ha hb hc

end MeasureTheory

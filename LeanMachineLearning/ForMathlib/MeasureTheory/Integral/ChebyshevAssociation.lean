/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Chebyshev's association inequality

If two real functions `a, b` on a probability space are similarly ordered, i.e.
`(a x - a y) * (b x - b y) ≥ 0` for all `x, y` (for instance two monotone functions of a common
variable), then `𝔼 a * 𝔼 b ≤ 𝔼 (a * b)`.  Two monotone functions of a common random
variable are the standard example.

The inequality is a case of `integral_mul_comp_le_of_involutive`, which compares `(a ∘ θ) * b` with
`a * b` for an involution `θ` that preserves the measure. For two powers of the norm of a
random vector the association inequality is `integral_norm_pow_mul_integral_norm_pow_le`.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

/-- **The association inequality for a measure-preserving involution.**  Let `θ` be an involution
that preserves `μ`, and let `K ≥ 0` be a `θ`-invariant weight. If `a` and `b` are similarly
ordered on almost every pair `(x, θ x)`, then `∫ K * (a ∘ θ) * b ≤ ∫ K * a * b`. The measure need
not be finite.

For the exchange of the coordinates of `μ.prod μ` and `K = 1` this is Chebyshev's inequality. If
`(X, Y)` are two successive points of a stationary reversible Markov chain, then it says that one
step of the chain decreases the correlation of two similarly ordered functions. -/
theorem integral_mul_comp_le_of_involutive {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {θ : Ω → Ω} (hθ : MeasurePreserving θ μ μ) (hinv : Function.Involutive θ)
    {K a b : Ω → ℝ} (hK0 : ∀ x, 0 ≤ K x) (hK : ∀ x, K (θ x) = K x)
    (h1 : Integrable (fun x => K x * (a x * b x)) μ)
    (h2 : Integrable (fun x => K x * (a (θ x) * b x)) μ)
    (h : ∀ᵐ x ∂μ, 0 ≤ (a x - a (θ x)) * (b x - b (θ x))) :
    ∫ x, K x * (a (θ x) * b x) ∂μ ≤ ∫ x, K x * (a x * b x) ∂μ := by
  have he := (MeasurableEquiv.ofInvolutive θ hinv hθ.measurable).measurableEmbedding
  have h1' : Integrable (fun x => K x * (a (θ x) * b (θ x))) μ := by
    simpa only [Function.comp_def, hK] using (hθ.integrable_comp_emb he).2 h1
  have h2' : Integrable (fun x => K x * (a x * b (θ x))) μ := by
    simpa only [Function.comp_def, hK, hinv _] using (hθ.integrable_comp_emb he).2 h2
  have e1 : ∫ x, K x * (a (θ x) * b (θ x)) ∂μ = ∫ x, K x * (a x * b x) ∂μ := by
    simpa only [hK] using hθ.integral_comp he fun x => K x * (a x * b x)
  have e2 : ∫ x, K x * (a x * b (θ x)) ∂μ = ∫ x, K x * (a (θ x) * b x) ∂μ := by
    simpa only [hK, hinv _] using hθ.integral_comp he fun x => K x * (a (θ x) * b x)
  have hnn : 0 ≤ ∫ x, ((K x * (a x * b x) + K x * (a (θ x) * b (θ x))) -
      (K x * (a (θ x) * b x) + K x * (a x * b (θ x)))) ∂μ :=
    integral_nonneg_of_ae (h.mono fun x hx => by
      have := mul_nonneg (hK0 x) hx
      simp only [Pi.zero_apply]
      linarith)
  have h3 := integral_sub (h1.add h1') (h2.add h2')
  simp only [Pi.add_apply] at h3
  rw [h3, integral_add h1 h1', integral_add h2 h2', e1, e2] at hnn
  linarith

/-- **Chebyshev's association inequality** for a finite measure: if the integrable functions
`a, b` are similarly ordered for `μ.prod μ`-almost every pair, then
`∫ a * ∫ b ≤ μ(univ) * ∫ a * b`. -/
theorem integral_mul_integral_le_measureReal_univ_mul_integral_mul {Ω : Type*}
    {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {a b : Ω → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hab : Integrable (fun x => a x * b x) μ)
    (h : ∀ᵐ z ∂μ.prod μ, 0 ≤ (a z.1 - a z.2) * (b z.1 - b z.2)) :
    (∫ x, a x ∂μ) * ∫ x, b x ∂μ ≤ μ.real Set.univ * ∫ x, a x * b x ∂μ := by
  have key := integral_mul_comp_le_of_involutive (K := fun _ => 1) (a := fun z : Ω × Ω => a z.1)
    (b := fun z => b z.1) Measure.measurePreserving_swap Prod.swap_swap (fun _ => zero_le_one)
    (fun _ => rfl) (by simpa only [one_mul] using hab.comp_fst μ)
    (by simpa only [one_mul, Prod.fst_swap, mul_comm (b _)] using hb.mul_prod ha) h
  simp only [one_mul, Prod.fst_swap] at key
  rw [integral_fun_fst (fun x => a x * b x), integral_congr_ae
    (ae_of_all _ fun z : Ω × Ω => mul_comm (a z.2) (b z.1)), integral_prod_mul b a] at key
  simpa only [mul_comm, smul_eq_mul] using key

/-- **Chebyshev's association inequality with a nonnegative weight** `p`: if `a` and `b` are
similarly ordered, then `∫ p * a * ∫ p * b ≤ ∫ p * ∫ p * (a * b)`. -/
theorem integral_mul_mul_integral_mul_le_integral_mul_integral_mul_mul {Ω : Type*}
    {m : MeasurableSpace Ω} {μ : Measure Ω} {p a b : Ω → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hpi : Integrable p μ) (ha : Integrable (fun x => p x * a x) μ)
    (hb : Integrable (fun x => p x * b x) μ) (hab : Integrable (fun x => p x * (a x * b x)) μ)
    (h : ∀ x y, 0 ≤ (a x - a y) * (b x - b y)) :
    (∫ x, p x * a x ∂μ) * ∫ x, p x * b x ∂μ ≤ (∫ x, p x ∂μ) * ∫ x, p x * (a x * b x) ∂μ := by
  have hm : AEMeasurable (fun x => ENNReal.ofReal (p x)) μ := hpi.aemeasurable.ennreal_ofReal
  have hlt : ∀ᵐ x ∂μ, ENNReal.ofReal (p x) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have := isFiniteMeasure_withDensity_ofReal hpi.2
  have hi {f : Ω → ℝ} (hf : Integrable (fun x => p x * f x) μ) :
      Integrable f (μ.withDensity fun x => ENNReal.ofReal (p x)) := by
    rw [integrable_withDensity_iff_integrable_smul₀' hm hlt]
    simpa only [ENNReal.toReal_ofReal (hp _), smul_eq_mul] using hf
  have e (f : Ω → ℝ) : ∫ x, f x ∂μ.withDensity (fun x => ENNReal.ofReal (p x)) =
      ∫ x, p x * f x ∂μ := by
    simp only [integral_withDensity_eq_integral_toReal_smul₀ hm hlt, ENNReal.toReal_ofReal (hp _),
      smul_eq_mul]
  have key := integral_mul_integral_le_measureReal_univ_mul_integral_mul (hi ha) (hi hb) (hi hab)
    (ae_of_all _ fun z => h z.1 z.2)
  have e1 := e fun _ => 1
  simp only [integral_const, smul_eq_mul, mul_one] at e1
  rwa [e, e, e, e1] at key

/-- **A weight that is ordered oppositely decreases the integral.** Let `f` and `g` be ordered
oppositely, for example `f` antitone and `g` monotone, and let `h ≥ 0` with `∫ h f ≤ ∫ h`. If
`∫ h g ≥ 0`, then `∫ h f g ≤ ∫ h g`. The last condition is missing in Exercise 2.26 of Boucheron,
Lugosi and Massart, and `h = 1`, `f = 0`, `g = -1` is a counterexample without it. -/
theorem integral_mul_mul_le_of_antivary {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    {h f g : Ω → ℝ} (hh : ∀ x, 0 ≤ h x) (hhi : Integrable h μ)
    (hf : Integrable (fun x ↦ h x * f x) μ) (hg : Integrable (fun x ↦ h x * g x) μ)
    (hfg : Integrable (fun x ↦ h x * (f x * g x)) μ)
    (hanti : ∀ x y, (f x - f y) * (g x - g y) ≤ 0) (hle : ∫ x, h x * f x ∂μ ≤ ∫ x, h x ∂μ)
    (h0 : 0 ≤ ∫ x, h x * g x ∂μ) :
    ∫ x, h x * (f x * g x) ∂μ ≤ ∫ x, h x * g x ∂μ := by
  have h1 := integral_mul_mul_integral_mul_le_integral_mul_integral_mul_mul (b := fun x ↦ -g x)
    hh hhi hf (by simpa using hg.neg) (by simpa using hfg.neg) fun x y ↦ by
      linarith [hanti x y]
  simp only [mul_neg, integral_neg] at h1
  rcases (integral_nonneg fun x ↦ hh x : 0 ≤ ∫ x, h x ∂μ).eq_or_lt with h2 | h2
  · have h3 := (integral_eq_zero_iff_of_nonneg (fun x ↦ hh x) hhi).1 h2.symm
    refine (integral_congr_ae (h3.mono fun x hx ↦ ?_)).le
    simp only [hx, Pi.zero_apply, zero_mul]
  · refine le_of_mul_le_mul_left ?_ h2
    linarith [mul_le_mul_of_nonneg_right hle h0]

/-- **Chebyshev's association inequality** on a probability space: similarly ordered integrable
functions are nonnegatively correlated, `∫ a * ∫ b ≤ ∫ a * b`. -/
theorem integral_mul_integral_le_integral_mul {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a b : Ω → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (hab : Integrable (fun x => a x * b x) μ)
    (h : ∀ x y, 0 ≤ (a x - a y) * (b x - b y)) :
    (∫ x, a x ∂μ) * ∫ x, b x ∂μ ≤ ∫ x, a x * b x ∂μ := by
  simpa only [probReal_univ, one_mul] using
    integral_mul_integral_le_measureReal_univ_mul_integral_mul ha hb hab
      (ae_of_all _ fun z => h z.1 z.2)

/-- The product of two absolute moments of a random vector on a probability space is at most the
moment whose order is the sum of the two orders. -/
theorem integral_norm_pow_mul_integral_norm_pow_le {Ω E : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] {X : Ω → E} {p q : ℕ}
    (hX : AEStronglyMeasurable X μ) (h : Integrable (fun x => ‖X x‖ ^ (p + q)) μ) :
    (∫ x, ‖X x‖ ^ p ∂μ) * ∫ x, ‖X x‖ ^ q ∂μ ≤ ∫ x, ‖X x‖ ^ (p + q) ∂μ := by
  simp only [pow_add] at h ⊢
  refine integral_mul_integral_le_integral_mul
    (integrable_norm_pow_of_le hX (p.le_add_right q) (by simpa only [pow_add] using h))
    (integrable_norm_pow_of_le hX (q.le_add_left p) (by simpa only [pow_add] using h)) h
    fun x y => ?_
  rcases le_total ‖X x‖ ‖X y‖ with hxy | hxy
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (by gcongr)) (sub_nonpos.2 (by gcongr))
  · exact mul_nonneg (sub_nonneg.2 (by gcongr)) (sub_nonneg.2 (by gcongr))

/-- **Chebyshev's association inequality for monotone functions of a common variable** with
values in a totally preordered type, for a finite measure: `f` and `g` need only be monotone on the
range of `X`. -/
theorem integral_comp_mul_integral_comp_le_of_monotoneOn {Ω β : Type*} [Preorder β]
    [@Std.Total β (· ≤ ·)] {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → β}
    {f g : β → ℝ}
    (hf : MonotoneOn f (Set.range X)) (hg : MonotoneOn g (Set.range X))
    (ha : Integrable (fun x => f (X x)) μ) (hb : Integrable (fun x => g (X x)) μ)
    (hab : Integrable (fun x => f (X x) * g (X x)) μ) :
    (∫ x, f (X x) ∂μ) * ∫ x, g (X x) ∂μ ≤ μ.real Set.univ * ∫ x, f (X x) * g (X x) ∂μ :=
  integral_mul_integral_le_measureReal_univ_mul_integral_mul ha hb hab
    (ae_of_all _ fun z => by
      have hx : X z.1 ∈ Set.range X := ⟨_, rfl⟩
      have hy : X z.2 ∈ Set.range X := ⟨_, rfl⟩
      rcases total_of (· ≤ ·) (X z.1) (X z.2) with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hf hx hy h))
          (sub_nonpos.2 (hg hx hy h))
      · exact mul_nonneg (sub_nonneg.2 (hf hy hx h)) (sub_nonneg.2 (hg hy hx h)))

/-- **Chebyshev's association inequality for monotone functions of a common variable**:
`∫ f (X x) * ∫ g (X x) ≤ ∫ f (X x) * g (X x)` for monotone `f, g`. The variable `X` may take
values in any totally preordered type. -/
theorem integral_comp_mul_integral_comp_le {Ω β : Type*} [Preorder β]
    [@Std.Total β (· ≤ ·)] {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → β} {f g : β → ℝ} (hf : Monotone f) (hg : Monotone g)
    (ha : Integrable (fun x => f (X x)) μ) (hb : Integrable (fun x => g (X x)) μ)
    (hab : Integrable (fun x => f (X x) * g (X x)) μ) :
    (∫ x, f (X x) ∂μ) * ∫ x, g (X x) ∂μ ≤ ∫ x, f (X x) * g (X x) ∂μ := by
  simpa only [probReal_univ, one_mul] using
    integral_comp_mul_integral_comp_le_of_monotoneOn (hf.monotoneOn _) (hg.monotoneOn _) ha hb hab

end MeasureTheory

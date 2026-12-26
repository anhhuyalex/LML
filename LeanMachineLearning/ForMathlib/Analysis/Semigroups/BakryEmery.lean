/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The Bakry–Émery criterion and local Poincaré inequalities

Let `A` be a commutative real Banach algebra with a closed order, for example the bounded continuous
functions on a space, or all functions on a finite set. Let `L` be a bounded operator on `A` such
that the operators `P t = exp (t L)`, `t ≥ 0`, are positive. The *carré du champ* of `L` is
`Γ(f, g) = (L (f g) - f L g - g L f) / 2`, and the iterated one is
`Γ₂(f, g) = (L Γ(f, g) - Γ(f, L g) - Γ(L f, g)) / 2`.

For every real `κ` the following are equivalent:

1. `κ Γ(f, f) ≤ Γ₂(f, f)` for all `f` (the Bakry–Émery criterion);
2. `Γ(P t f, P t f) ≤ exp (-2 κ t) P t Γ(f, f)` for all `f` and `t ≥ 0` (local ergodicity);
3. `P t (f²) - (P t f)² ≤ 2 (∫₀ᵗ exp (-2 κ s) ds) P t Γ(f, f)` for all `f` and `t ≥ 0` (the local
   Poincaré inequality).

If `κ > 0` and `P t f` converges to `m f` as `t → ∞`, then `m (f²) - (m f)² ≤ κ⁻¹ m Γ(f, f)`, the
Poincaré inequality for the stationary state. It is not assumed that `L 1 = 0`.

## Main definitions

* `carreDuChamp`, `iteratedCarreDuChamp`: the forms `Γ` and `Γ₂` of an operator.

## Main results

* `exp_smul_apply_nonneg_of_nonneg_add_smul`: `exp (t L)` is positive if `L + c` is positive.
* `exp_smul_mul_self_sub_eq_integral`: the variance identity
  `P t (f²) - (P t f)² = 2 ∫₀ᵗ P (t - s) Γ(P s f, P s f) ds`.
* `exp_smul_mul_self_sub_le_of_carreDuChamp_le`: a gradient bound gives a local Poincaré inequality.
* `tfae_bakryEmery`: the equivalence; `tfae_bakryEmery_of_pos`: the form of the notes.
* `mul_self_sub_le_of_bakryEmery`: the Poincaré inequality for the stationary state.

## References

* R. van Handel, *Probability in High Dimension*, Problems 2.12 and 2.13, Theorem 2.35.
-/

open Filter MeasureTheory NormedSpace Set
open scoped Topology

public section

section Algebra

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- The **carré du champ** `Γ(f, g) = (L (f g) - f L g - g L f) / 2` of an operator `L` on a real
algebra. -/
noncomputable def carreDuChamp (L : A → A) (f g : A) : A :=
  (2⁻¹ : ℝ) • (L (f * g) - f * L g - g * L f)

/-- The **iterated carré du champ** `Γ₂(f, g) = (L Γ(f, g) - Γ(f, L g) - Γ(L f, g)) / 2`. -/
noncomputable def iteratedCarreDuChamp (L : A → A) (f g : A) : A :=
  (2⁻¹ : ℝ) • (L (carreDuChamp L f g) - carreDuChamp L f (L g) - carreDuChamp L (L f) g)

theorem carreDuChamp_def (L : A → A) (f g : A) :
    carreDuChamp L f g = (2⁻¹ : ℝ) • (L (f * g) - f * L g - g * L f) := by rfl

theorem iteratedCarreDuChamp_def (L : A → A) (f g : A) : iteratedCarreDuChamp L f g =
    (2⁻¹ : ℝ) • (L (carreDuChamp L f g) - carreDuChamp L f (L g) - carreDuChamp L (L f) g) := by rfl

theorem carreDuChamp_comm (L : A → A) (f g : A) : carreDuChamp L f g = carreDuChamp L g f := by
  rw [carreDuChamp_def, carreDuChamp_def, mul_comm f g, sub_right_comm]

end Algebra

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem exp_zero_smul_apply (L : E →L[ℝ] E) (f : E) : exp ((0 : ℝ) • L) f = f := by
  rw [zero_smul, exp_zero]
  rfl

private theorem exp_sub_smul_apply_exp_smul_apply [CompleteSpace E] (L : E →L[ℝ] E) (s t : ℝ)
    (f : E) : exp ((t - s) • L) (exp (s • L) f) = exp (t • L) f := by
  let : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
  have h : exp (t • L) = exp ((t - s) • L) * exp (s • L) := by
    rw [← exp_add_of_commute (((Commute.refl L).smul_left _).smul_right _), ← add_smul,
      sub_add_cancel]
  rw [h]
  rfl

/-- The derivative of `s ↦ exp ((t - s) L) (u s)` is `exp ((t - s) L) (u' s - L (u s))`. -/
theorem HasDerivAt.exp_sub_smul_apply [CompleteSpace E] (L : E →L[ℝ] E) {u : ℝ → E} {u' : E}
    {s : ℝ} (hu : HasDerivAt u u' s) (t : ℝ) :
    HasDerivAt (fun s ↦ exp ((t - s) • L) (u s)) (exp ((t - s) • L) (u' - L (u s))) s := by
  have h := ((hasDerivAt_exp_smul_const (𝕂 := ℝ) L (t - s)).scomp s
    ((hasDerivAt_id s).const_sub t)).clm_apply hu
  refine h.congr_deriv ?_
  simp [sub_eq_neg_add]

variable [PartialOrder E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [OrderClosedTopology E]

/-- A function with values in an ordered Banach space, with a continuous nonnegative derivative on
`[a, b]`, satisfies `f a ≤ f b`. -/
theorem le_of_hasDerivAt_nonneg [CompleteSpace E] {f f' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hc : ContinuousOn f' (Icc a b))
    (h0 : ∀ x ∈ Icc a b, 0 ≤ f' x) : f a ≤ f b := by
  have : IsOrderedModule ℝ E := .of_smul_nonneg fun _ ha _ hb ↦ smul_nonneg ha hb
  rw [← sub_nonneg, ← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hf x (uIcc_of_le hab ▸ hx)) (hc.intervalIntegrable_of_Icc hab),
    intervalIntegral.integral_of_le hab]
  exact integral_nonneg_of_ae ((ae_restrict_iff' measurableSet_Ioc).2
    (.of_forall fun x hx ↦ h0 x (Ioc_subset_Icc_self hx)))

omit [IsOrderedAddMonoid E] in
/-- **The second derivative test at the end point of an interval**: if `f ≤ 0` on `[0, ∞)`, and `f`
and its derivative vanish at `0`, then the second derivative at `0` is nonpositive. -/
theorem nonpos_of_hasDerivAt_of_forall_nonpos {f f' : ℝ → E} {f'' : E} (h0 : f 0 = 0)
    (h0' : f' 0 = 0) (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : HasDerivAt f' f'' 0)
    (hle : ∀ x, 0 ≤ x → f x ≤ 0) : f'' ≤ 0 := by
  have key : Tendsto (fun t : ℝ ↦ (2 * (t ^ 2)⁻¹) • f t) (𝓝[>] 0) (𝓝 f'') := by
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
    intro ε hε
    have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), ‖f' x - x • f''‖ ≤ ε / 4 * |x| := by
      have := (hasDerivAt_iff_isLittleO.1 hf').def (show 0 < ε / 4 by positivity)
      simpa [h0'] using this
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h1
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    have ht0 : (0 : ℝ) < t := ht.1
    have h2 : ‖(f t - (t ^ 2 / 2) • f'') - (f 0 - ((0 : ℝ) ^ 2 / 2) • f'')‖ ≤
        ε / 4 * t * ‖t - 0‖ := by
      refine (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun x ↦ f x - (x ^ 2 / 2) • f'') (f' := fun x ↦ f' x - x • f'')
        (fun x _ ↦ ?_) (fun x hx ↦ ?_)
        (left_mem_Icc.2 ht0.le) (right_mem_Icc.2 ht0.le)
      · have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) x x := by
          simpa using ((hasDerivAt_id x).pow 2).div_const 2
        exact ((hf x).sub (h3.smul_const f'')).hasDerivWithinAt
      · refine (hball ?_).trans ?_
        · rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
          exact hx.2.trans_lt ht.2
        · rw [abs_of_nonneg hx.1]
          gcongr
          exact hx.2
    have h4 : (2 * (t ^ 2)⁻¹) • f t - f'' = (2 * (t ^ 2)⁻¹) • (f t - (t ^ 2 / 2) • f'') := by
      rw [smul_sub, smul_smul]
      field_simp
      simp
    simp only [Real.dist_eq, sub_zero, abs_norm]
    rw [h4, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc 2 * (t ^ 2)⁻¹ * ‖f t - (t ^ 2 / 2) • f''‖
      _ ≤ 2 * (t ^ 2)⁻¹ * (ε / 4 * t * t) := by
          gcongr
          simpa [h0, abs_of_pos ht0] using h2
      _ = ε / 2 := by field_simp; norm_num
      _ < ε := half_lt_self hε
  refine le_of_tendsto key (eventually_mem_nhdsWithin.mono fun t ht ↦ ?_)
  exact smul_nonpos_of_nonneg_of_nonpos (by positivity) (hle t (le_of_lt ht))

/-- **A sufficient condition for the positivity of a semigroup**: if `L + c` maps nonnegative
elements to nonnegative ones, so does `exp (t L)` for `t ≥ 0`. For a matrix the condition says that
the entries off the diagonal are nonnegative. -/
theorem exp_smul_apply_nonneg_of_nonneg_add_smul [CompleteSpace E] {L : E →L[ℝ] E} {c : ℝ}
    (hL : ∀ f, 0 ≤ f → 0 ≤ L f + c • f) {t : ℝ} (ht : 0 ≤ t) {f : E} (hf : 0 ≤ f) :
    0 ≤ exp (t • L) f := by
  set B : E →L[ℝ] E := L + c • 1
  have hB (n : ℕ) : 0 ≤ (B ^ n) f := by
    induction n with
    | zero => simpa using hf
    | succ n ih =>
      have h : (B ^ (n + 1)) f = L ((B ^ n) f) + c • (B ^ n) f := by simp [pow_succ', B]
      exact h ▸ hL _ ih
  have hexp : exp (t • L) = Real.exp (-(c * t)) • exp (t • B) := by
    have h1 : t • L = (-(c * t)) • (1 : E →L[ℝ] E) + t • B := by
      simp only [B, smul_add, smul_smul, neg_smul, mul_comm c t]
      abel
    let : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
    have h2 (r : ℝ) : exp (r • (1 : E →L[ℝ] E)) = Real.exp r • 1 := by
      rw [← Algebra.algebraMap_eq_smul_one, ← algebraMap_exp_comm, Real.exp_eq_exp_ℝ,
        Algebra.algebraMap_eq_smul_one]
    rw [h1, exp_add_of_commute ((Commute.one_left _).smul_left _), h2, smul_one_mul]
  have hsum : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • (t • B) ^ n) f) (exp (t • B) f) :=
    (exp_series_hasSum_exp' (𝕂 := ℝ) (t • B)).mapL (ContinuousLinearMap.apply ℝ E f)
  have h1 : exp (t • L) f = Real.exp (-(c * t)) • exp (t • B) f := by simp [hexp]
  rw [h1]
  refine smul_nonneg (Real.exp_pos _).le (hsum.nonneg fun n ↦ ?_)
  have h2 : ((n.factorial : ℝ)⁻¹ • (t • B) ^ n) f = ((n.factorial : ℝ)⁻¹ * t ^ n) • (B ^ n) f := by
    simp [smul_pow, smul_smul]
  exact h2 ▸ smul_nonneg (by positivity) (hB n)

end Calculus

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A] (L : A →L[ℝ] A)

/-- The semigroup `exp (t L)` solves the equation `u' = L u`. -/
private theorem hasDerivAt_exp_smul_apply (f : A) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ exp (t • L) f) (L (exp (t • L) f)) t :=
  (hasDerivAt_exp_smul_const' (𝕂 := ℝ) L t).clm_apply (hasDerivAt_const t f) |>.congr_deriv
    (by simp)

private theorem continuous_exp_smul_apply (f : A) : Continuous fun t : ℝ ↦ exp (t • L) f :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_exp_smul_apply L f t).continuousAt

/-- `exp ((t - s) L)` applied to a continuous path is continuous. -/
private theorem continuous_exp_sub_smul_apply {u : ℝ → A} (hu : Continuous u) (t : ℝ) :
    Continuous fun s : ℝ ↦ exp ((t - s) • L) (u s) :=
  ((differentiable_exp_smul_const ℝ L).continuous.comp
    (continuous_const.sub continuous_id)).clm_apply hu

omit [CompleteSpace A] in
private theorem continuous_carreDuChamp {u v : ℝ → A} (hu : Continuous u) (hv : Continuous v) :
    Continuous fun s ↦ carreDuChamp L (u s) (v s) := by
  simp only [carreDuChamp_def]
  fun_prop

omit [CompleteSpace A] in
/-- The derivative of `Γ(u, u)` along a path is `Γ(u, u') + Γ(u', u)`. -/
private theorem HasDerivAt.carreDuChamp {u : ℝ → A} {u' : A} {s : ℝ} (hu : HasDerivAt u u' s) :
    HasDerivAt (fun s ↦ _root_.carreDuChamp L (u s) (u s))
      (_root_.carreDuChamp L (u s) u' + _root_.carreDuChamp L u' (u s)) s := by
  simp only [carreDuChamp_def]
  have hL {v : ℝ → A} {v' : A} (hv : HasDerivAt v v' s) : HasDerivAt (fun s ↦ L (v s)) (L v') s :=
    L.hasFDerivAt.comp_hasDerivAt s hv
  refine (((hL (hu.mul hu)).sub (hu.mul (hL hu))).sub (hu.mul (hL hu))).const_smul (2⁻¹ : ℝ)
    |>.congr_deriv ?_
  rw [← smul_add, map_add]
  congr 1
  ring

/-- **The variance identity** (van Handel, Problem 2.12(a)): for `P t = exp (t L)`,
`P t (f²) - (P t f)² = 2 ∫₀ᵗ P (t - s) Γ(P s f, P s f) ds`. -/
theorem exp_smul_mul_self_sub_eq_integral (f : A) (t : ℝ) :
    exp (t • L) (f * f) - exp (t • L) f * exp (t • L) f =
      (2 : ℝ) • ∫ s in 0..t, exp ((t - s) • L)
        (carreDuChamp L (exp (s • L) f) (exp (s • L) f)) := by
  have hu := hasDerivAt_exp_smul_apply L f
  have hc := continuous_exp_smul_apply L f
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (f := fun s ↦ exp ((t - s) • L) (exp (s • L) f * exp (s • L) f))
    (f' := fun s ↦ -((2 : ℝ) • exp ((t - s) • L)
      (carreDuChamp L (exp (s • L) f) (exp (s • L) f)))) (fun s _ ↦ ?_) ?_
  · rw [intervalIntegral.integral_neg, intervalIntegral.integral_smul] at h
    rw [← neg_inj, h]
    simp [exp_zero_smul_apply]
  · refine (((hu s).mul (hu s)).exp_sub_smul_apply L t).congr_deriv ?_
    rw [← map_smul, ← map_neg, carreDuChamp_def, smul_smul]
    congr 1
    norm_num
    ring
  · exact (((continuous_exp_sub_smul_apply L (continuous_carreDuChamp L hc hc) t).const_smul
      (2 : ℝ)).neg).intervalIntegrable _ _

variable {L} [PartialOrder A] [IsOrderedAddMonoid A] [PosSMulMono ℝ A] [OrderClosedTopology A]

/-- **A gradient bound gives a local Poincaré inequality** (van Handel, Problem 2.12(b)): if
`Γ(P s f, P s f) ≤ α s P s Γ(f, f)` for `0 ≤ s ≤ t`, then
`P t (f²) - (P t f)² ≤ 2 (∫₀ᵗ α) P t Γ(f, f)`. -/
theorem exp_smul_mul_self_sub_le_of_carreDuChamp_le
    (hP : ∀ t : ℝ, 0 ≤ t → ∀ f, 0 ≤ f → 0 ≤ exp (t • L) f) {f : A} {t : ℝ} (ht : 0 ≤ t)
    {α : ℝ → ℝ} (hα : IntervalIntegrable α volume 0 t)
    (h : ∀ s ∈ Icc 0 t, carreDuChamp L (exp (s • L) f) (exp (s • L) f) ≤
      α s • exp (s • L) (carreDuChamp L f f)) :
    exp (t • L) (f * f) - exp (t • L) f * exp (t • L) f ≤
      (2 * ∫ s in 0..t, α s) • exp (t • L) (carreDuChamp L f f) := by
  have : IsOrderedModule ℝ A := .of_smul_nonneg fun _ ha _ hb ↦ smul_nonneg ha hb
  have hc := continuous_exp_smul_apply L f
  rw [exp_smul_mul_self_sub_eq_integral, mul_smul, ← intervalIntegral.integral_smul_const]
  refine smul_le_smul_of_nonneg_left ?_ zero_le_two
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  refine setIntegral_mono_on ((continuous_exp_sub_smul_apply L
    (continuous_carreDuChamp L hc hc) t).intervalIntegrable 0 t).1
    (hα.1.smul_const _) measurableSet_Ioc fun s hs ↦ ?_
  have hs' := Ioc_subset_Icc_self hs
  have h1 := hP (t - s) (sub_nonneg.2 hs.2) _ (sub_nonneg.2 (h s hs'))
  rw [map_sub, map_smul, sub_nonneg] at h1
  refine h1.trans_eq ?_
  rw [exp_sub_smul_apply_exp_smul_apply]

/-- The Bakry–Émery criterion gives the gradient bound: the derivative of
`s ↦ exp (2 κ s) P (t - s) Γ(P s f, P s f)` is `-2 exp (2 κ s) P (t - s) (Γ₂ - κ Γ)`. -/
private theorem carreDuChamp_exp_smul_le (hP : ∀ t : ℝ, 0 ≤ t → ∀ f, 0 ≤ f → 0 ≤ exp (t • L) f)
    {κ : ℝ} (h : ∀ f, κ • carreDuChamp L f f ≤ iteratedCarreDuChamp L f f) (f : A) {t : ℝ}
    (ht : 0 ≤ t) : carreDuChamp L (exp (t • L) f) (exp (t • L) f) ≤
      Real.exp (-(2 * κ * t)) • exp (t • L) (carreDuChamp L f f) := by
  set u := fun s : ℝ ↦ exp (s • L) f
  have hu (s : ℝ) : HasDerivAt u (L (u s)) s := hasDerivAt_exp_smul_apply L f s
  have hc : Continuous u := continuous_exp_smul_apply L f
  have hcL : Continuous fun s ↦ L (u s) := L.continuous.comp hc
  let D (s : ℝ) : A := iteratedCarreDuChamp L (u s) (u s) - κ • carreDuChamp L (u s) (u s)
  have hD : Continuous D := by
    simp only [D, iteratedCarreDuChamp_def]
    have h1 := continuous_carreDuChamp L hc hc
    have h2 := continuous_carreDuChamp L hc hcL
    have h3 := continuous_carreDuChamp L hcL hc
    fun_prop
  have hderiv (s : ℝ) : HasDerivAt
      (fun s ↦ -(Real.exp (2 * κ * s) • exp ((t - s) • L) (carreDuChamp L (u s) (u s))))
      ((2 * Real.exp (2 * κ * s)) • exp ((t - s) • L) (D s)) s := by
    have h1 : HasDerivAt (fun s ↦ Real.exp (2 * κ * s)) (Real.exp (2 * κ * s) * (2 * κ)) s := by
      simpa using (((hasDerivAt_id s).const_mul (2 * κ)).exp)
    refine (h1.smul (((hu s).carreDuChamp L).exp_sub_smul_apply L t)).neg.congr_deriv ?_
    have h2 : carreDuChamp L (u s) (L (u s)) + carreDuChamp L (L (u s)) (u s) -
        L (carreDuChamp L (u s) (u s)) = -((2 : ℝ) • iteratedCarreDuChamp L (u s) (u s)) := by
      rw [iteratedCarreDuChamp_def, smul_smul]
      norm_num
      abel
    rw [h2]
    simp only [D, map_sub, map_neg, map_smul]
    module
  have hmono := le_of_hasDerivAt_nonneg ht (fun s _ ↦ hderiv s)
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul 2 |>.smul
      (continuous_exp_sub_smul_apply L hD t)).continuousOn) fun s hs ↦
      smul_nonneg (by positivity) (hP _ (sub_nonneg.2 hs.2) _ (sub_nonneg.2 (h _)))
  have hmono' := neg_le_neg_iff.1 hmono
  have := smul_le_smul_of_nonneg_left hmono' (Real.exp_pos (-(2 * κ * t))).le
  simpa [u, smul_smul, ← Real.exp_add, exp_zero_smul_apply] using this

/-- The local Poincaré inequality gives the Bakry–Émery criterion: compare the second derivatives at
`t = 0`. -/
private theorem carreDuChamp_le_of_localPoincare {κ : ℝ} (f : A)
    (h : ∀ t : ℝ, 0 ≤ t → exp (t • L) (f * f) - exp (t • L) f * exp (t • L) f ≤
      (2 * ∫ s in 0..t, Real.exp (-(2 * κ * s))) • exp (t • L) (carreDuChamp L f f)) :
    κ • carreDuChamp L f f ≤ iteratedCarreDuChamp L f f := by
  set G := carreDuChamp L f f with hG
  let e (t : ℝ) : ℝ := Real.exp (-(2 * κ * t))
  let a (t : ℝ) : ℝ := 2 * ∫ s in 0..t, e s
  have he (t : ℝ) : HasDerivAt e (e t * -(2 * κ)) t := by
    simpa [e] using ((hasDerivAt_id t).const_mul (2 * κ)).fun_neg.exp
  have hec : Continuous e := continuous_iff_continuousAt.2 fun t ↦ (he t).continuousAt
  have ha (t : ℝ) : HasDerivAt a (2 * e t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hec.intervalIntegrable _ _)
      (hec.stronglyMeasurableAtFilter _ _) hec.continuousAt).const_mul 2
  have hu := hasDerivAt_exp_smul_apply L
  have hL {v : ℝ → A} {v' : A} {s : ℝ} (hv : HasDerivAt v v' s) :
      HasDerivAt (fun s ↦ L (v s)) (L v') s := L.hasFDerivAt.comp_hasDerivAt s hv
  let F (t : ℝ) : A := exp (t • L) (f * f) - exp (t • L) f * exp (t • L) f - a t • exp (t • L) G
  let F' (t : ℝ) : A := L (exp (t • L) (f * f)) -
    (L (exp (t • L) f) * exp (t • L) f + exp (t • L) f * L (exp (t • L) f)) -
      (a t • L (exp (t • L) G) + (2 * e t) • exp (t • L) G)
  have hF (t : ℝ) : HasDerivAt F (F' t) t :=
    ((hu (f * f) t).sub ((hu f t).mul (hu f t))).sub ((ha t).smul (hu G t))
  have ha0 : a 0 = 0 := by simp [a]
  have he0 : e 0 = 1 := by simp [e]
  have hF' := ((hL (hu (f * f) 0)).sub (((hL (hu f 0)).mul (hu f 0)).add
    ((hu f 0).mul (hL (hu f 0))))).sub (((ha 0).smul (hL (hu G 0))).add
      (((he 0).const_mul 2).smul (hu G 0)))
  have hle := nonpos_of_hasDerivAt_of_forall_nonpos (f := F) (f' := F')
    (by simp [F, ha0, exp_zero_smul_apply]) ?_ hF hF' fun t ht ↦ sub_nonpos.2 (h t ht)
  · simp only [exp_zero_smul_apply, ha0, he0] at hle
    have h4 : L (L (f * f)) = (2 : ℝ) • L G + (2 : ℝ) • L (f * L f) := by
      simp only [hG, carreDuChamp_def, map_smul, map_sub, smul_smul]
      norm_num
      module
    have key : κ • G - iteratedCarreDuChamp L f f = (4⁻¹ : ℝ) •
        (L (L (f * f)) - (L (L f) * f + L f * L f + (L f * L f + f * L (L f))) -
          ((0 : ℝ) • L (L G) + (2 * 1 : ℝ) • L G + ((2 * 1 : ℝ) • L G +
            (2 * (1 * -(2 * κ))) • G))) := by
      rw [h4, iteratedCarreDuChamp_def, ← hG]
      simp only [carreDuChamp_def L f (L f), carreDuChamp_def L (L f) f, mul_comm (L f) f,
        mul_comm (L (L f)) f]
      module
    rw [← sub_nonpos, key]
    exact smul_nonpos_of_nonneg_of_nonpos (by norm_num) hle
  · simp only [F', exp_zero_smul_apply, ha0, he0, hG, carreDuChamp_def, mul_comm (L f) f]
    module

/-- **The Bakry–Émery criterion** (van Handel, Theorem 2.35): for a positive semigroup
`P t = exp (t L)` and a real number `κ`, the inequality `κ Γ ≤ Γ₂`, the gradient bound
`Γ(P t f, P t f) ≤ exp (-2 κ t) P t Γ(f, f)` and the local Poincaré inequality are equivalent. -/
theorem tfae_bakryEmery (hP : ∀ t : ℝ, 0 ≤ t → ∀ f, 0 ≤ f → 0 ≤ exp (t • L) f) (κ : ℝ) :
    List.TFAE [
      ∀ f, κ • carreDuChamp L f f ≤ iteratedCarreDuChamp L f f,
      ∀ f, ∀ t : ℝ, 0 ≤ t → carreDuChamp L (exp (t • L) f) (exp (t • L) f) ≤
        Real.exp (-(2 * κ * t)) • exp (t • L) (carreDuChamp L f f),
      ∀ f, ∀ t : ℝ, 0 ≤ t → exp (t • L) (f * f) - exp (t • L) f * exp (t • L) f ≤
        (2 * ∫ s in 0..t, Real.exp (-(2 * κ * s))) • exp (t • L) (carreDuChamp L f f)] := by
  tfae_have 1 → 2 := fun h f t ht ↦ carreDuChamp_exp_smul_le hP h f ht
  tfae_have 2 → 3 := fun h f t ht ↦ exp_smul_mul_self_sub_le_of_carreDuChamp_le hP ht
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs ↦ h f s hs.1
  tfae_have 3 → 1 := fun h f ↦ carreDuChamp_le_of_localPoincare f (h f)
  tfae_finish

/-- The constant in the local Poincaré inequality. -/
private theorem two_mul_integral_exp_neg {κ : ℝ} (hκ : κ ≠ 0) (t : ℝ) :
    2 * ∫ s in 0..t, Real.exp (-(2 * κ * s)) = κ⁻¹ * (1 - Real.exp (-(2 * κ * t))) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (f := fun s ↦ -(2 * κ)⁻¹ * Real.exp (-(2 * κ * s))) (f' := fun s ↦ Real.exp (-(2 * κ * s)))
    (fun s _ ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
  · rw [h]
    field_simp
    simp
    ring
  · refine ((((hasDerivAt_id s).const_mul (2 * κ)).neg).exp.const_mul (-(2 * κ)⁻¹)).congr_deriv ?_
    simp
    field_simp

/-- **The Bakry–Émery criterion with a constant `c > 0`**, in the form of van Handel,
Theorem 2.35. -/
theorem tfae_bakryEmery_of_pos (hP : ∀ t : ℝ, 0 ≤ t → ∀ f, 0 ≤ f → 0 ≤ exp (t • L) f) {c : ℝ}
    (hc : 0 < c) :
    List.TFAE [
      ∀ f, carreDuChamp L f f ≤ c • iteratedCarreDuChamp L f f,
      ∀ f, ∀ t : ℝ, 0 ≤ t → carreDuChamp L (exp (t • L) f) (exp (t • L) f) ≤
        Real.exp (-(2 * t / c)) • exp (t • L) (carreDuChamp L f f),
      ∀ f, ∀ t : ℝ, 0 ≤ t → exp (t • L) (f * f) - exp (t • L) f * exp (t • L) f ≤
        (c * (1 - Real.exp (-(2 * t / c)))) • exp (t • L) (carreDuChamp L f f)] := by
  have h := tfae_bakryEmery hP c⁻¹
  have h1 (t : ℝ) : 2 * c⁻¹ * t = 2 * t / c := by ring
  simp only [two_mul_integral_exp_neg (inv_ne_zero hc.ne')] at h
  simpa only [inv_inv, h1, inv_smul_le_iff_of_pos hc] using h

/-- **The Bakry–Émery criterion implies a Poincaré inequality** (van Handel, Problem 2.13): if
`κ Γ ≤ Γ₂`, `κ > 0`, and `P t f → m f` as `t → ∞` for all `f`, then
`m (f²) - (m f)² ≤ κ⁻¹ m Γ(f, f)`. For an ergodic semigroup `m f` is the mean of `f`. -/
theorem mul_self_sub_le_of_bakryEmery
    (hP : ∀ t : ℝ, 0 ≤ t → ∀ f, 0 ≤ f → 0 ≤ exp (t • L) f) {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ f, κ • carreDuChamp L f f ≤ iteratedCarreDuChamp L f f) {m : A → A}
    (hm : ∀ f, Tendsto (fun t : ℝ ↦ exp (t • L) f) atTop (𝓝 (m f))) (f : A) :
    m (f * f) - m f * m f ≤ κ⁻¹ • m (carreDuChamp L f f) := by
  have h3 := ((tfae_bakryEmery hP κ).out 1 3 rfl rfl).1 h f
  simp only [two_mul_integral_exp_neg hκ.ne'] at h3
  have hexp : Tendsto (fun t : ℝ ↦ κ⁻¹ * (1 - Real.exp (-(2 * κ * t)))) atTop (𝓝 κ⁻¹) := by
    have : Tendsto (fun t : ℝ ↦ Real.exp (-(2 * κ * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by positivity))
    simpa using (this.const_sub 1).const_mul κ⁻¹
  exact le_of_tendsto_of_tendsto ((hm _).sub ((hm f).mul (hm f))) (hexp.smul (hm _))
    ((eventually_ge_atTop 0).mono h3)

/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedTilted
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct

/-!
# Differentiation of an environment-averaged exponential tilt

A bounded energy controls the normalized Gibbs density from above and below. A separable
bound on its derivative then yields an integrable bound on the covariance derivative.
The outer measure is any finite measure; no Gaussian or finite-state assumption is needed.
The `_moving_` versions let the observable move with the parameter, with a derivative envelope
`B ω * b₂` of the same separable form as the energy derivative.
`abs_integral_integral_tilted_add_sub_le_weighted` integrates the covariance along a linear path of
bounded extra tilts: the change of an environment-averaged tilted average is controlled by second
moments under the base tilt.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology BigOperators

namespace MeasureTheory

/-- The average of `‖X‖` under a bounded tilt is at most `exp (2 c) / μ(univ)` times the integral
of an envelope of `‖X‖`. -/
private theorem integral_norm_tilted_le_of_norm_le {α W : Type*} [MeasurableSpace α]
    [NormedAddCommGroup W] {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ] {e : α → ℝ}
    (he : AEMeasurable e μ) {c : ℝ} (heb : ∀ᵐ a ∂μ, |e a| ≤ c) {X : α → W}
    (hX : AEStronglyMeasurable X μ) {β : α → ℝ} (hβ : Integrable β μ) (hXb : ∀ᵐ a ∂μ, ‖X a‖ ≤ β a) :
    ∫ a, ‖X a‖ ∂μ.tilted e ≤ Real.exp (2 * c) / μ.real Set.univ * ∫ a, β a ∂μ := by
  have hi : Integrable (fun a => ‖X a‖) μ := (hβ.mono' hX hXb).norm
  have h := abs_integral_tilted_le_exp_mul_integral_abs he heb hi
  simp only [abs_norm] at h
  exact (le_abs_self _).trans (h.trans
    (mul_le_mul_of_nonneg_left (integral_mono_ae hi hβ hXb) (by positivity)))

/-- The covariance of an integrable real function `Y` with a vector-valued function bounded by `C`
is at most `2 |C| ∫ |Y|`. -/
private theorem norm_integral_smul_sub_integral_smul_integral_le {α V : Type*} [MeasurableSpace α]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {ν : Measure α} [IsProbabilityMeasure ν] {Y : α → ℝ}
    (hY : Integrable Y ν) {F : α → V} {C : ℝ} (hF : ∀ᵐ a ∂ν, ‖F a‖ ≤ C) :
    ‖(∫ a, Y a • F a ∂ν) - (∫ a, Y a ∂ν) • ∫ a, F a ∂ν‖ ≤ 2 * |C| * ∫ a, ‖Y a‖ ∂ν := by
  have hF' : ∀ᵐ a ∂ν, ‖F a‖ ≤ |C| := hF.mono fun a h => h.trans (le_abs_self C)
  have h1 : ‖∫ a, Y a • F a ∂ν‖ ≤ (∫ a, ‖Y a‖ ∂ν) * |C| := by
    rw [← integral_mul_const]
    exact norm_integral_le_of_norm_le (hY.norm.mul_const _) (hF'.mono fun a h =>
      (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _)))
  have h2 : ‖∫ a, F a ∂ν‖ ≤ |C| := by
    simpa using norm_integral_le_of_norm_le_const hF'
  refine (norm_sub_le _ _).trans ((add_le_add h1 ((norm_smul_le _ _).trans (mul_le_mul
    (norm_integral_le_integral_norm Y) h2 (norm_nonneg _)
      (integral_nonneg fun _ => norm_nonneg _)))).trans_eq (by ring))

/-- The derivative of a moving Gibbs average at a point `r` near `t` and its bound, for one fixed
environment. The envelopes of the derivatives of the energy and of the observable are `c b` and
`c b₂`. -/
private theorem hasDerivAt_and_norm_tilted_moving_le {α V : Type*} [MeasurableSpace α]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ]
    {E E' : ℝ → α → ℝ} {r : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 r) (hE : ∀ q ∈ s, Measurable (E q))
    (hE' : Measurable (E' r)) {A c : ℝ} {b b₂ : α → ℝ} (hEb : ∀ᵐ a ∂μ, ∀ q ∈ s, |E q a| ≤ A)
    (hb : Integrable b μ) (hdb : ∀ᵐ a ∂μ, ∀ q ∈ s, |E' q a| ≤ c * b a)
    (hd : ∀ᵐ a ∂μ, ∀ q ∈ s, HasDerivAt (fun q => E q a) (E' q a) q) {F F' : ℝ → α → V}
    (hF : ∀ q ∈ s, AEStronglyMeasurable (F q) μ) (hF' : AEStronglyMeasurable (F' r) μ) {C : ℝ}
    (hFb : ∀ᵐ a ∂μ, ∀ q ∈ s, ‖F q a‖ ≤ C) (hb₂ : Integrable b₂ μ)
    (hF'b : ∀ᵐ a ∂μ, ∀ q ∈ s, ‖F' q a‖ ≤ c * b₂ a)
    (hFd : ∀ᵐ a ∂μ, ∀ q ∈ s, HasDerivAt (fun q => F q a) (F' q a) q) :
    HasDerivAt (fun q => ∫ a, F q a ∂μ.tilted (E q))
        ((∫ a, F' r a ∂μ.tilted (E r)) + ((∫ a, E' r a • F r a ∂μ.tilted (E r)) -
          (∫ a, E' r a ∂μ.tilted (E r)) • ∫ a, F r a ∂μ.tilted (E r))) r ∧
      ‖(∫ a, F' r a ∂μ.tilted (E r)) + ((∫ a, E' r a • F r a ∂μ.tilted (E r)) -
          (∫ a, E' r a ∂μ.tilted (E r)) • ∫ a, F r a ∂μ.tilted (E r))‖ ≤
        ((∫ a, b₂ a ∂μ) + 2 * |C| * ∫ a, b a ∂μ) / μ.real Set.univ * (Real.exp (2 * A) * c) := by
  have hr := mem_of_mem_nhds hs
  refine ⟨hasDerivAt_integral_tilted_of_ae_integrable_moving hs
    (fun q hq => (hE q hq).aestronglyMeasurable) hE'.aestronglyMeasurable
    (hEb.mono fun a h q hq => le_of_abs_le (h q hq)) (hb.const_mul c) hdb hd hF hF' hFb
    (hb₂.const_mul c) hF'b hFd, ?_⟩
  have heb : ∀ᵐ a ∂μ, |E r a| ≤ A := hEb.mono fun a h => h r hr
  have heub : ∀ᵐ a ∂μ, E r a ≤ A := heb.mono fun a h => le_of_abs_le h
  have hEm := (hE r hr).aemeasurable (μ := μ)
  have := isProbabilityMeasure_tilted_of_ae_le hEm heub
  have hY : ∀ᵐ a ∂μ, ‖E' r a‖ ≤ c * b a := hdb.mono fun a h => h r hr
  have h1 := norm_integral_smul_sub_integral_smul_integral_le (ν := μ.tilted (E r))
    (integrable_tilted_of_ae_le hEm heub
      ((hb.const_mul c).mono' hE'.aestronglyMeasurable hY))
    ((tilted_absolutelyContinuous μ _).ae_le (hFb.mono fun a h => h r hr))
  have h2 := integral_norm_tilted_le_of_norm_le hEm heb hE'.aestronglyMeasurable
    (hb.const_mul c) hY
  have h3 := integral_norm_tilted_le_of_norm_le hEm heb hF' (hb₂.const_mul c)
    (hF'b.mono fun a h => h r hr)
  refine (norm_add_le _ _).trans ((add_le_add ((norm_integral_le_integral_norm _).trans h3)
    (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))).trans_eq ?_)
  simp only [integral_const_mul]
  ring

/-- **Differentiating an environment average of a moving Gibbs average**, for vector-valued
observables and conditions almost everywhere. On a neighbourhood `s` of `t`, the energy satisfies
`|E r ω a| ≤ A ω` and `|E' r ω a| ≤ B ω * b a`, the observable is bounded by `C`, and its parameter
derivative satisfies `‖F' r ω a‖ ≤ B ω * b₂ a`, with `b`, `b₂` integrable and `exp (2 A) * B`
integrable on the environment. Then the derivative of `r ↦ 𝔼 ⟨F r⟩_{E r}` is
`𝔼 [⟨F' t⟩ + ⟨E' t • F t⟩ − ⟨E' t⟩ • ⟨F t⟩]`. -/
theorem hasDerivAt_integral_integral_tilted_moving_smul_of_dominated
    {Ω α V : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {P : Measure Ω} [IsFiniteMeasure P] {μ : Measure α} [IsFiniteMeasure μ]
    [NeZero μ] {E E' : ℝ → Ω → α → ℝ} {t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t)
    (hE : ∀ r ∈ s, Measurable (Function.uncurry (E r)))
    (hE' : ∀ r ∈ s, Measurable (Function.uncurry (E' r))) {A B : Ω → ℝ} {b b₂ : α → ℝ}
    (hEb : ∀ᵐ ω ∂P, ∀ᵐ a ∂μ, ∀ r ∈ s, |E r ω a| ≤ A ω) (hb : Integrable b μ)
    (hdb : ∀ᵐ ω ∂P, ∀ᵐ a ∂μ, ∀ r ∈ s, |E' r ω a| ≤ B ω * b a)
    (hd : ∀ᵐ ω ∂P, ∀ᵐ a ∂μ, ∀ r ∈ s, HasDerivAt (fun q => E q ω a) (E' r ω a) r)
    {F F' : ℝ → Ω → α → V} (hF : ∀ r ∈ s, StronglyMeasurable (Function.uncurry (F r)))
    (hF' : ∀ r ∈ s, StronglyMeasurable (Function.uncurry (F' r))) {C : ℝ}
    (hFb : ∀ᵐ ω ∂P, ∀ᵐ a ∂μ, ∀ r ∈ s, ‖F r ω a‖ ≤ C) (hb₂ : Integrable b₂ μ)
    (hF'b : ∀ᵐ ω ∂P, ∀ᵐ a ∂μ, ∀ r ∈ s, ‖F' r ω a‖ ≤ B ω * b₂ a)
    (hFd : ∀ᵐ ω ∂P, ∀ᵐ a ∂μ, ∀ r ∈ s, HasDerivAt (fun q => F q ω a) (F' r ω a) r)
    (houter : Integrable (fun ω => Real.exp (2 * A ω) * B ω) P) :
    HasDerivAt (fun r => ∫ ω, ∫ a, F r ω a ∂μ.tilted (E r ω) ∂P)
      (∫ ω, ((∫ a, F' t ω a ∂μ.tilted (E t ω)) +
        ((∫ a, E' t ω a • F t ω a ∂μ.tilted (E t ω)) -
          (∫ a, E' t ω a ∂μ.tilted (E t ω)) • ∫ a, F t ω a ∂μ.tilted (E t ω))) ∂P) t := by
  have ht := mem_of_mem_nhds hs
  have hmI (r : ℝ) (hr : r ∈ s) := stronglyMeasurable_integral_tilted_dep (μ := μ) (hE r hr)
    (hF r hr)
  have key (ω : Ω) (r : ℝ) (hr : r ∈ interior s) h1 h2 h3 h4 h5 h6 :=
      hasDerivAt_and_norm_tilted_moving_le (A := A ω) (c := B ω) (C := C) (E := fun q => E q ω)
      (E' := fun q => E' q ω)
      (F := fun q => F q ω) (F' := fun q => F' q ω) (mem_interior_iff_mem_nhds.1 hr)
      (fun q hq => (hE q hq).of_uncurry_left) (hE' r (interior_subset hr)).of_uncurry_left h1 hb
      h2 h3 (fun q hq => (hF q hq).of_uncurry_left.aestronglyMeasurable)
      (hF' r (interior_subset hr)).of_uncurry_left.aestronglyMeasurable h4 hb₂ h5 h6
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun r ω => (∫ a, F' r ω a ∂μ.tilted (E r ω)) +
      ((∫ a, E' r ω a • F r ω a ∂μ.tilted (E r ω)) -
        (∫ a, E' r ω a ∂μ.tilted (E r ω)) • ∫ a, F r ω a ∂μ.tilted (E r ω)))
    (interior_mem_nhds.2 hs)
    (Filter.eventually_of_mem hs fun r hr => (hmI r hr).aestronglyMeasurable) ?_
    (((stronglyMeasurable_integral_tilted_dep (hE t ht) (hF' t ht)).add
      ((stronglyMeasurable_integral_tilted_dep (hE t ht)
        ((hE' t ht).stronglyMeasurable.smul (hF t ht))).sub
      ((stronglyMeasurable_integral_tilted_dep (hE t ht)
        (hE' t ht).stronglyMeasurable).smul (hmI t ht)))).aestronglyMeasurable)
    (bound := fun ω => ((∫ a, b₂ a ∂μ) + 2 * |C| * ∫ a, b a ∂μ) / μ.real Set.univ *
      (Real.exp (2 * A ω) * B ω)) ?_ (houter.const_mul _) ?_).2
  rotate_left
  · filter_upwards [hEb, hdb, hd, hFb, hF'b, hFd] with ω h1 h2 h3 h4 h5 h6 r hr
    exact (key ω r hr h1 h2 h3 h4 h5 h6).2
  · filter_upwards [hEb, hdb, hd, hFb, hF'b, hFd] with ω h1 h2 h3 h4 h5 h6 r hr
    exact (key ω r hr h1 h2 h3 h4 h5 h6).1
  refine (integrable_const |C|).mono' (hmI t ht).aestronglyMeasurable ?_
  filter_upwards [hEb, hFb] with ω h1 h2
  exact norm_integral_tilted_le_of_ae_norm_le
    (integrable_exp_of_ae_le (hE t ht).of_uncurry_left.aemeasurable
      (h1.mono fun a h => le_of_abs_le (h t ht)))
    (h2.mono fun a h => (h t ht).trans (le_abs_self C))

/-- Differentiate an average over random exponential tilts of a vector-valued observable. On a
neighbourhood of `t`, `|E r ω a| ≤ A ω` and `|E' r ω a| ≤ B ω * b a` almost everywhere.
Integrability of `b` on the finite base and `exp (2 A) * B` on the finite environment justifies
both differentiation steps. The derivative is the environment average of the covariance with the
energy derivative. -/
theorem hasDerivAt_integral_integral_tilted_smul_of_dominated
    {Ω α V : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {P : Measure Ω} [IsFiniteMeasure P] {μ : Measure α} [IsFiniteMeasure μ]
    [NeZero μ] {E E' : ℝ → Ω → α → ℝ} {t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t)
    (hE : ∀ r ∈ s, Measurable fun p : Ω × α => E r p.1 p.2)
    (hE' : ∀ r ∈ s, Measurable fun p : Ω × α => E' r p.1 p.2)
    {A B : Ω → ℝ} {b : α → ℝ}
    (hEb : ∀ᵐ ω ∂P, ∀ᵐ a ∂μ, ∀ r ∈ s, |E r ω a| ≤ A ω)
    (hb : Integrable b μ)
    (hdb : ∀ᵐ ω ∂P, ∀ᵐ a ∂μ, ∀ r ∈ s, |E' r ω a| ≤ B ω * b a)
    (houter : Integrable (fun ω => Real.exp (2 * A ω) * B ω) P)
    (hd : ∀ᵐ ω ∂P, ∀ᵐ a ∂μ, ∀ r ∈ s, HasDerivAt (fun q => E q ω a) (E' r ω a) r)
    {F : α → V} (hF : StronglyMeasurable F) {C : ℝ} (hFb : ∀ᵐ a ∂μ, ‖F a‖ ≤ C) :
    HasDerivAt (fun r => ∫ ω, ∫ a, F a ∂μ.tilted (E r ω) ∂P)
      (∫ ω, (∫ a, E' t ω a • F a ∂μ.tilted (E t ω)) -
        (∫ a, E' t ω a ∂μ.tilted (E t ω)) • (∫ a, F a ∂μ.tilted (E t ω)) ∂P) t := by
  have hFp : StronglyMeasurable (Function.uncurry fun (_ : Ω) => F) :=
    hF.comp_measurable measurable_snd
  simpa only [integral_zero, zero_add] using
    hasDerivAt_integral_integral_tilted_moving_smul_of_dominated (F := fun _ _ => F)
      (F' := fun _ _ _ => 0) (b₂ := 0) hs hE hE' hEb hb hdb hd (fun _ _ => hFp)
      (fun _ _ => stronglyMeasurable_const) (ae_of_all _ fun _ => hFb.mono fun _ h _ _ => h)
      (integrable_zero _ _ _) (ae_of_all _ fun _ => ae_of_all _ fun _ _ _ => by simp)
      (ae_of_all _ fun _ => ae_of_all _ fun a r _ => hasDerivAt_const r (F a)) houter

/-- Differentiate an average over random exponential tilts. On a common open neighborhood,
`|E r ω a| ≤ A ω` and `|E' r ω a| ≤ B ω * b a`. Integrability of `b` on the finite base and
`exp (2 A) * B` on the finite environment justifies both differentiation steps. The derivative
is the environment average of the covariance with the energy derivative. -/
theorem hasDerivAt_integral_integral_tilted_of_dominated
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsFiniteMeasure P] {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ]
    {E E' : ℝ → Ω → α → ℝ} {t : ℝ} {s : Set ℝ} (hs : IsOpen s) (ht : t ∈ s)
    (hE : ∀ r ∈ s, Measurable fun p : Ω × α => E r p.1 p.2)
    (hE' : ∀ r ∈ s, Measurable fun p : Ω × α => E' r p.1 p.2)
    {A B : Ω → ℝ} {b : α → ℝ}
    (hEb : ∀ r ∈ s, ∀ ω a, |E r ω a| ≤ A ω)
    (hb : Integrable b μ)
    (hdb : ∀ r ∈ s, ∀ ω a, |E' r ω a| ≤ B ω * b a)
    (houter : Integrable (fun ω => Real.exp (2 * A ω) * B ω) P)
    (hd : ∀ ω a, ∀ r ∈ s, HasDerivAt (fun q => E q ω a) (E' r ω a) r)
    {F : α → ℝ} (hF : Measurable F) {C : ℝ} (hFb : ∀ a, |F a| ≤ C) :
    HasDerivAt (fun r => ∫ ω, ∫ a, F a ∂μ.tilted (E r ω) ∂P)
      (∫ ω, (∫ a, F a * E' t ω a ∂μ.tilted (E t ω)) -
        (∫ a, F a ∂μ.tilted (E t ω)) * (∫ a, E' t ω a ∂μ.tilted (E t ω)) ∂P) t := by
  have h := hasDerivAt_integral_integral_tilted_smul_of_dominated (P := P) (μ := μ)
    (hs.mem_nhds ht) hE hE'
    (ae_of_all _ fun ω => ae_of_all _ fun a r hr => hEb r hr ω a) hb
    (ae_of_all _ fun ω => ae_of_all _ fun a r hr => hdb r hr ω a) houter
    (ae_of_all _ fun ω => ae_of_all _ (hd ω)) hF.stronglyMeasurable (C := C)
    (ae_of_all _ fun a => by simpa only [Real.norm_eq_abs] using hFb a)
  simpa only [smul_eq_mul, mul_comm] using h

/-- **Differentiating an environment average of a moving Gibbs average.** On a neighbourhood
`s` of `t`, the energy satisfies `|E r ω a| ≤ A ω` and `|E' r ω a| ≤ B ω * b a`, the observable is
bounded by `C`, and its parameter derivative satisfies `|F' r ω a| ≤ B ω * b₂ a`, with `b`, `b₂`
integrable and `exp (2 A) * B` integrable on the environment. Then the derivative of
`r ↦ 𝔼 ⟨F r⟩_{E r}` is `𝔼 [⟨F' t⟩ + ⟨F t · E' t⟩ − ⟨F t⟩ ⟨E' t⟩]`. -/
theorem hasDerivAt_integral_integral_tilted_moving_of_dominated
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω} [IsFiniteMeasure P]
    {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ] {E E' : ℝ → Ω → α → ℝ} {t : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 t) (hE : ∀ r ∈ s, Measurable (Function.uncurry (E r)))
    (hE' : ∀ r ∈ s, Measurable (Function.uncurry (E' r))) {A B : Ω → ℝ} {b b₂ : α → ℝ}
    (hEb : ∀ r ∈ s, ∀ ω a, |E r ω a| ≤ A ω) (hb : Integrable b μ)
    (hdb : ∀ r ∈ s, ∀ ω a, |E' r ω a| ≤ B ω * b a)
    (hd : ∀ ω a, ∀ r ∈ s, HasDerivAt (fun q => E q ω a) (E' r ω a) r)
    {F F' : ℝ → Ω → α → ℝ} (hF : ∀ r ∈ s, Measurable (Function.uncurry (F r)))
    (hF' : ∀ r ∈ s, Measurable (Function.uncurry (F' r))) {C : ℝ}
    (hFb : ∀ r ∈ s, ∀ ω a, |F r ω a| ≤ C)
    (hb₂ : Integrable b₂ μ) (hF'b : ∀ r ∈ s, ∀ ω a, |F' r ω a| ≤ B ω * b₂ a)
    (hFd : ∀ ω a, ∀ r ∈ s, HasDerivAt (fun q => F q ω a) (F' r ω a) r)
    (houter : Integrable (fun ω => Real.exp (2 * A ω) * B ω) P) :
    HasDerivAt (fun r => ∫ ω, ∫ a, F r ω a ∂μ.tilted (E r ω) ∂P)
      (∫ ω, ((∫ a, F' t ω a ∂μ.tilted (E t ω)) +
        ((∫ a, F t ω a * E' t ω a ∂μ.tilted (E t ω)) -
          (∫ a, F t ω a ∂μ.tilted (E t ω)) * ∫ a, E' t ω a ∂μ.tilted (E t ω))) ∂P) t := by
  have h := hasDerivAt_integral_integral_tilted_moving_smul_of_dominated (P := P) (μ := μ) hs hE
    hE' (ae_of_all _ fun ω => ae_of_all _ fun a r hr => hEb r hr ω a) hb
    (ae_of_all _ fun ω => ae_of_all _ fun a r hr => hdb r hr ω a)
    (ae_of_all _ fun ω => ae_of_all _ (hd ω)) (fun r hr => (hF r hr).stronglyMeasurable)
    (fun r hr => (hF' r hr).stronglyMeasurable) (C := C)
    (ae_of_all _ fun ω => ae_of_all _ fun a r hr => by
      simpa only [Real.norm_eq_abs] using hFb r hr ω a) hb₂
    (ae_of_all _ fun ω => ae_of_all _ fun a r hr => by
      simpa only [Real.norm_eq_abs] using hF'b r hr ω a)
    (ae_of_all _ fun ω => ae_of_all _ (hFd ω)) houter
  simpa only [smul_eq_mul, mul_comm] using h

/-- Replica version of `hasDerivAt_integral_integral_tilted_moving_of_dominated`: only
single-replica energy envelopes are assumed, and the observable's derivative has an envelope
`B ω * b₂ σ` on the replicas. -/
theorem hasDerivAt_integral_integral_pi_tilted_moving_of_dominated
    {Ω α R : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype R] {P : Measure Ω}
    [IsFiniteMeasure P] {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ]
    {E E' : ℝ → Ω → α → ℝ} {t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t)
    (hE : ∀ r ∈ s, Measurable (Function.uncurry (E r)))
    (hE' : ∀ r ∈ s, Measurable (Function.uncurry (E' r)))
    {A B : Ω → ℝ} {b : α → ℝ} (hEb : ∀ r ∈ s, ∀ ω a, |E r ω a| ≤ A ω) (hb : Integrable b μ)
    (hdb : ∀ r ∈ s, ∀ ω a, |E' r ω a| ≤ B ω * b a)
    (hd : ∀ ω a, ∀ r ∈ s, HasDerivAt (fun q => E q ω a) (E' r ω a) r)
    {Ψ Ψ' : ℝ → Ω → (R → α) → ℝ} (hΨ : ∀ r ∈ s, Measurable (Function.uncurry (Ψ r)))
    (hΨ' : ∀ r ∈ s, Measurable (Function.uncurry (Ψ' r))) {C : ℝ}
    (hΨb : ∀ r ∈ s, ∀ ω σ, |Ψ r ω σ| ≤ C)
    {b₂ : (R → α) → ℝ} (hb₂ : Integrable b₂ (Measure.pi fun _ : R => μ))
    (hΨ'b : ∀ r ∈ s, ∀ ω σ, |Ψ' r ω σ| ≤ B ω * b₂ σ)
    (hΨd : ∀ ω σ, ∀ r ∈ s, HasDerivAt (fun q => Ψ q ω σ) (Ψ' r ω σ) r)
    (houter : Integrable (fun ω => Real.exp (2 * ((Fintype.card R : ℝ) * A ω)) * B ω) P) :
    HasDerivAt (fun r => ∫ ω, ∫ σ, Ψ r ω σ ∂(Measure.pi fun _ : R => μ.tilted (E r ω)) ∂P)
      (∫ ω, ((∫ σ, Ψ' t ω σ ∂(Measure.pi fun _ : R => μ.tilted (E t ω))) +
        ((∫ σ, Ψ t ω σ * (∑ i, E' t ω (σ i)) ∂(Measure.pi fun _ : R => μ.tilted (E t ω))) -
          (∫ σ, Ψ t ω σ ∂(Measure.pi fun _ : R => μ.tilted (E t ω))) *
            ∫ σ, (∑ i, E' t ω (σ i)) ∂(Measure.pi fun _ : R => μ.tilted (E t ω)))) ∂P) t := by
  have hres := hasDerivAt_integral_integral_tilted_moving_of_dominated (P := P)
    (μ := Measure.pi fun _ : R => μ) (E := fun r ω σ => ∑ i, E r ω (σ i))
    (E' := fun r ω σ => ∑ i, E' r ω (σ i)) (A := fun ω => (Fintype.card R : ℝ) * A ω)
    (b := fun σ => ∑ i, b (σ i)) hs (fun r hr => by have := hE r hr; fun_prop)
    (fun r hr => by have := hE' r hr; fun_prop)
    (fun r hr ω σ => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) (fun i _ => hEb r hr ω (σ i)))
    (integrable_finsetSum _ fun i _ => integrable_comp_eval hb)
    (fun r hr ω σ => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hdb r hr ω (σ i))
    (fun ω σ r hr => HasDerivAt.fun_sum fun i _ => hd ω (σ i) r hr) hΨ hΨ' hΨb hb₂ hΨ'b hΨd
    houter
  simpa only [← pi_tilted_eq_tilted_pi] using hres

/-- Replica version of `hasDerivAt_integral_integral_tilted_of_dominated`: only single-replica
envelopes are assumed. -/
theorem hasDerivAt_integral_integral_pi_tilted_of_dominated
    {Ω α R : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype R]
    {P : Measure Ω} [IsFiniteMeasure P] {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ]
    {E E' : ℝ → Ω → α → ℝ} {t : ℝ} {s : Set ℝ} (hs : IsOpen s) (ht : t ∈ s)
    (hE : ∀ r ∈ s, Measurable fun p : Ω × α => E r p.1 p.2)
    (hE' : ∀ r ∈ s, Measurable fun p : Ω × α => E' r p.1 p.2)
    {A B : Ω → ℝ} {b : α → ℝ}
    (hEb : ∀ r ∈ s, ∀ ω a, |E r ω a| ≤ A ω)
    (hb : Integrable b μ)
    (hdb : ∀ r ∈ s, ∀ ω a, |E' r ω a| ≤ B ω * b a)
    (houter : Integrable (fun ω => Real.exp (2 * ((Fintype.card R : ℝ) * A ω)) * B ω) P)
    (hd : ∀ ω a, ∀ r ∈ s, HasDerivAt (fun q => E q ω a) (E' r ω a) r)
    {F : (R → α) → ℝ} (hF : Measurable F) {C : ℝ} (hFb : ∀ σ, |F σ| ≤ C) :
    HasDerivAt (fun r => ∫ ω, ∫ σ, F σ ∂(Measure.pi fun _ : R => μ.tilted (E r ω)) ∂P)
      (∫ ω, (∑ i, ∫ σ : Option R → α, F (fun j => σ (some j)) * E' t ω (σ (some i))
          ∂(Measure.pi fun _ : Option R => μ.tilted (E t ω))) -
        (Fintype.card R : ℝ) * ∫ σ : Option R → α,
          F (fun j => σ (some j)) * E' t ω (σ none)
          ∂(Measure.pi fun _ : Option R => μ.tilted (E t ω)) ∂P) t := by
  have hres := hasDerivAt_integral_integral_pi_tilted_moving_of_dominated (P := P) (μ := μ)
    (hs.mem_nhds ht) hE hE' hEb hb hdb hd (Ψ := fun _ _ => F) (Ψ' := fun _ _ _ => 0)
    (fun _ _ => hF.comp measurable_snd) (fun _ _ => measurable_const) (fun _ _ _ => hFb)
    (b₂ := 0) (integrable_zero _ _ _) (fun _ _ _ _ => by simp)
    (fun _ σ r _ => hasDerivAt_const r (F σ)) houter
  simp only [integral_zero, zero_add] at hres
  convert hres using 1
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have hmEω : Measurable (E t ω) := (hE t ht).of_uncurry_left
  have hiTilt : Integrable (E' t ω) (μ.tilted (E t ω)) :=
    integrable_tilted_of_abs_le_envelope hmEω.aemeasurable
      (hE' t ht).of_uncurry_left.aestronglyMeasurable (hb.const_mul (B ω))
      (ae_of_all _ fun a => le_of_abs_le (hEb t ht ω a)) (ae_of_all _ (hdb t ht ω))
  have := integral_pi_cov_sum_eq_sum_sub_fresh (μ.tilted (E t ω)) F hF.aestronglyMeasurable hFb
    (E' t ω) hiTilt
  exact this.symm

/-- **Environment-averaged version.** Let `μ` be a measure, `P` finite, `E ω` an energy whose tilt
is a probability measure, and `W₀ ω`, `W₁ ω` two extra potentials bounded by `w`. For a bounded
observable `g` and any `l > 0`, the environment averages of `g` under `μ.tilted (E ω + W₁ ω)` and
`μ.tilted (E ω + W₀ ω)` differ by at most
`e^{2w} (l 𝔼⟨g²⟩ + l⁻¹ 𝔼⟨(W₁ - W₀)²⟩) / 2`, where `⟨·⟩` is the average under `μ.tilted (E ω)`. -/
theorem abs_integral_integral_tilted_add_sub_le_weighted {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure α} {P : Measure Ω} [IsFiniteMeasure P]
    {E W₀ W₁ g : Ω → α → ℝ} (hE : Measurable fun p : Ω × α => E p.1 p.2)
    (hprob : ∀ ω, IsProbabilityMeasure (μ.tilted (E ω)))
    (hW₀ : Measurable fun p : Ω × α => W₀ p.1 p.2) (hW₁ : Measurable fun p : Ω × α => W₁ p.1 p.2)
    (hg : Measurable fun p : Ω × α => g p.1 p.2) {w G : ℝ} (hW₀b : ∀ ω a, |W₀ ω a| ≤ w)
    (hW₁b : ∀ ω a, |W₁ ω a| ≤ w) (hgb : ∀ ω a, |g ω a| ≤ G) {l : ℝ} (hl : 0 < l) :
    |(∫ ω, ∫ a, g ω a ∂μ.tilted (fun a => E ω a + W₁ ω a) ∂P) -
        ∫ ω, ∫ a, g ω a ∂μ.tilted (fun a => E ω a + W₀ ω a) ∂P| ≤
      Real.exp (2 * w) * ((l * ∫ ω, ∫ a, g ω a ^ 2 ∂μ.tilted (E ω) ∂P +
        l⁻¹ * ∫ ω, ∫ a, (W₁ ω a - W₀ ω a) ^ 2 ∂μ.tilted (E ω) ∂P) / 2) := by
  have hint (ω : Ω) : Integrable (fun a => Real.exp (E ω a)) μ := by
    by_contra h
    have h0 := tilted_of_not_integrable h
    have := (hprob ω).measure_univ
    rw [h0] at this
    simp at this
  have hsl {F : Ω → α → ℝ} (hF : Measurable fun p : Ω × α => F p.1 p.2) (ω : Ω) :
      Measurable (F ω) :=
    hF.comp (f := fun a : α => (ω, a)) (measurable_const.prodMk measurable_id)
  have htt {W : Ω → α → ℝ} (ω : Ω) :
      μ.tilted (fun a => E ω a + W ω a) = (μ.tilted (E ω)).tilted (W ω) := by
    rw [tilted_tilted (hint ω)]
    rfl
  -- integrability in the environment of bounded tilted averages
  have hout {F e : Ω → α → ℝ} (hF : Measurable fun p : Ω × α => F p.1 p.2)
      (he : Measurable fun p : Ω × α => e p.1 p.2) {M : ℝ} (hFb : ∀ ω a, |F ω a| ≤ M)
      (hpe : ∀ ω, IsProbabilityMeasure (μ.tilted (e ω))) :
      Integrable (fun ω => ∫ a, F ω a ∂μ.tilted (e ω)) P := by
    refine Integrable.of_bound (measurable_integral_tilted_dep he hF).aestronglyMeasurable M
      (ae_of_all _ fun ω => ?_)
    have := hpe ω
    exact abs_integral_le_of_forall_abs_le _ (hFb ω)
  have hpW {W : Ω → α → ℝ} (hW : Measurable fun p : Ω × α => W p.1 p.2)
      (hWb : ∀ ω a, |W ω a| ≤ w) (ω : Ω) :
      IsProbabilityMeasure (μ.tilted (fun a => E ω a + W ω a)) := by
    rw [htt ω]
    exact isProbabilityMeasure_tilted_of_ae_le (hsl hW ω).aemeasurable
      (ae_of_all _ fun a => le_of_abs_le (hWb ω a))
  have hEW {W : Ω → α → ℝ} (hW : Measurable fun p : Ω × α => W p.1 p.2) :
      Measurable fun p : Ω × α => E p.1 p.2 + W p.1 p.2 := hE.add hW
  have h1 := hout hg (hEW hW₁) hgb (hpW hW₁ hW₁b)
  have h0 := hout hg (hEW hW₀) hgb (hpW hW₀ hW₀b)
  have hg2 := hout (hg.pow_const 2) hE (M := G ^ 2) (fun ω a => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hgb ω a) 2) hprob
  have hhb (ω : Ω) (a : α) := abs_sub_le_add_of_abs_le (hW₁b ω a) (hW₀b ω a)
  have hh2 := hout ((hW₁.sub hW₀).pow_const 2) hE (M := (w + w) ^ 2) (fun ω a => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hhb ω a) 2) hprob
  rw [← integral_sub h1 h0]
  refine (abs_integral_le_integral_abs).trans ?_
  have hbd : Integrable (fun ω => Real.exp (2 * w) * ((l * ∫ a, g ω a ^ 2 ∂μ.tilted (E ω) +
      l⁻¹ * ∫ a, (W₁ ω a - W₀ ω a) ^ 2 ∂μ.tilted (E ω)) / 2)) P :=
    (((hg2.const_mul l).add (hh2.const_mul l⁻¹)).div_const 2).const_mul _
  refine (integral_mono (h1.sub h0).abs hbd fun ω => ?_).trans_eq ?_
  · have := hprob ω
    rw [Pi.sub_apply, htt ω, htt ω]
    exact abs_integral_tilted_sub_integral_tilted_le_weighted (hsl hW₀ ω).aemeasurable
      (hsl hW₁ ω).aemeasurable (hsl hg ω).aemeasurable (ae_of_all _ (hW₀b ω))
      (ae_of_all _ (hW₁b ω)) (ae_of_all _ (hgb ω)) hl
  · rw [integral_const_mul, integral_div, integral_add (hg2.const_mul l) (hh2.const_mul l⁻¹),
      integral_const_mul, integral_const_mul]

end MeasureTheory

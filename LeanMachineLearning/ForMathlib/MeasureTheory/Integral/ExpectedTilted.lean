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
  set u := interior s with hu
  have huo : IsOpen u := isOpen_interior
  have htu : t ∈ u := mem_interior_iff_mem_nhds.2 hs
  have hus : u ⊆ s := interior_subset
  set D := fun r ω => (∫ a, E' r ω a • F a ∂μ.tilted (E r ω)) -
    (∫ a, E' r ω a ∂μ.tilted (E r ω)) • (∫ a, F a ∂μ.tilted (E r ω)) with hD
  have hmE (r : ℝ) (hr : r ∈ s) (ω : Ω) : Measurable (E r ω) := (hE r hr).of_uncurry_left
  have hmE' (r : ℝ) (hr : r ∈ s) (ω : Ω) : Measurable (E' r ω) := (hE' r hr).of_uncurry_left
  have hFp : StronglyMeasurable fun p : Ω × α => F p.2 := hF.comp_measurable measurable_snd
  have hmF (r : ℝ) (hr : r ∈ s) :
      StronglyMeasurable fun ω => ∫ a, F a ∂μ.tilted (E r ω) :=
    stronglyMeasurable_integral_tilted_dep (hE r hr) hFp
  have hmD (r : ℝ) (hr : r ∈ s) : StronglyMeasurable (D r) :=
    (stronglyMeasurable_integral_tilted_dep (hE r hr)
      ((hE' r hr).stronglyMeasurable.smul hFp)).sub
      ((stronglyMeasurable_integral_tilted_dep (hE r hr)
        (hE' r hr).stronglyMeasurable).smul (hmF r hr))
  have hm : 0 < μ.real Set.univ := measureReal_univ_pos
  have hae : ∀ᵐ ω ∂P, ∀ r ∈ u,
      HasDerivAt (fun q => ∫ a, F a ∂μ.tilted (E q ω)) (D r ω) r ∧
        ‖D r ω‖ ≤ (2 * |C| / μ.real Set.univ * ∫ a, b a ∂μ) *
          (Real.exp (2 * A ω) * B ω) := by
    filter_upwards [hEb, hdb, hd] with ω h1 h2 h3 r hr
    have hrs := hus hr
    have heb : ∀ᵐ a ∂μ, |E r ω a| ≤ A ω := h1.mono fun a h => h r hrs
    have heub : ∀ᵐ a ∂μ, E r ω a ≤ A ω := heb.mono fun a h => le_of_abs_le h
    have hiE' : Integrable (E' r ω) μ :=
      (hb.const_mul (B ω)).mono' (hmE' r hrs ω).aestronglyMeasurable
        (h2.mono fun a h => by simpa only [Real.norm_eq_abs] using h r hrs)
    refine ⟨hasDerivAt_integral_tilted_of_ae_bounded (E := fun q => E q ω)
      (E' := fun q => E' q ω) (huo.mem_nhds hr)
      (fun q hq => (hmE q (hus hq) ω).aestronglyMeasurable) (hmE' r hrs ω).aestronglyMeasurable
      (h1.mono fun a h q hq => le_of_abs_le (h q (hus hq))) (hb.const_mul (B ω))
      (h2.mono fun a h q hq => h q (hus hq)) (h3.mono fun a h q hq => h q (hus hq))
      hF.aestronglyMeasurable hFb, ?_⟩
    have hiExp := integrable_exp_of_ae_le (hmE r hrs ω).aemeasurable heub
    have : IsProbabilityMeasure (μ.tilted (E r ω)) := isProbabilityMeasure_tilted hiExp
    have hFt : ∀ᵐ a ∂μ.tilted (E r ω), ‖F a‖ ≤ |C| :=
      (tilted_absolutelyContinuous μ _).ae_le (hFb.mono fun a h => h.trans (le_abs_self C))
    have hiYt : Integrable (E' r ω) (μ.tilted (E r ω)) :=
      integrable_tilted_of_ae_le (hmE r hrs ω).aemeasurable heub hiE'
    have h4 : ‖∫ a, E' r ω a • F a ∂μ.tilted (E r ω)‖ ≤
        |C| * ∫ a, |E' r ω a| ∂μ.tilted (E r ω) := by
      rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le (hiYt.abs.const_mul _) (hFt.mono fun a h => ?_)
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
    have h5 : ‖(∫ a, E' r ω a ∂μ.tilted (E r ω)) • (∫ a, F a ∂μ.tilted (E r ω))‖ ≤
        |C| * ∫ a, |E' r ω a| ∂μ.tilted (E r ω) := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul (norm_integral_tilted_le_of_ae_norm_le hiExp
        (hFb.mono fun a h => h.trans (le_abs_self C))) abs_integral_le_integral_abs
        (abs_nonneg _) (abs_nonneg _)
    have h6 : ∫ a, |E' r ω a| ∂μ.tilted (E r ω) ≤
        Real.exp (2 * A ω) / μ.real Set.univ * (B ω * ∫ a, b a ∂μ) := by
      have htilt := abs_integral_tilted_le_exp_mul_integral_abs (hmE r hrs ω).aemeasurable
        heb hiE'.abs
      simp only [abs_abs] at htilt
      refine (le_abs_self _).trans (htilt.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      rw [← integral_const_mul]
      exact integral_mono_ae hiE'.abs (hb.const_mul _) (h2.mono fun a h => h r hrs)
    calc ‖D r ω‖ ≤ |C| * (∫ a, |E' r ω a| ∂μ.tilted (E r ω)) +
          |C| * ∫ a, |E' r ω a| ∂μ.tilted (E r ω) :=
          (norm_sub_le _ _).trans (add_le_add h4 h5)
      _ = 2 * |C| * ∫ a, |E' r ω a| ∂μ.tilted (E r ω) := by ring
      _ ≤ 2 * |C| * (Real.exp (2 * A ω) / μ.real Set.univ * (B ω * ∫ a, b a ∂μ)) :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = _ := by ring
  have hiF : Integrable (fun ω => ∫ a, F a ∂μ.tilted (E t ω)) P := by
    refine (integrable_const |C|).mono' (hmF t (hus htu)).aestronglyMeasurable
      (hEb.mono fun ω h => ?_)
    exact norm_integral_tilted_le_of_ae_norm_le
      (integrable_exp_of_ae_le (hmE t (hus htu) ω).aemeasurable
        (h.mono fun a h => le_of_abs_le (h t (hus htu))))
      (hFb.mono fun a h => h.trans (le_abs_self C))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r ω => ∫ a, F a ∂μ.tilted (E r ω)) (F' := D)
    (bound := fun ω => (2 * |C| / μ.real Set.univ * ∫ a, b a ∂μ) *
      (Real.exp (2 * A ω) * B ω)) (huo.mem_nhds htu)
    (Filter.eventually_of_mem (huo.mem_nhds htu) fun r hr =>
      (hmF r (hus hr)).aestronglyMeasurable)
    hiF (hmD t (hus htu)).aestronglyMeasurable
    (hae.mono fun ω h r hr => (h r hr).2)
    (houter.const_mul _) (hae.mono fun ω h r hr => (h r hr).1)).2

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
  let J := fun (r : ℝ) (ω : Ω) (σ : R → α) => ∑ i, E r ω (σ i)
  let J' := fun (r : ℝ) (ω : Ω) (σ : R → α) => ∑ i, E' r ω (σ i)
  let b' := fun σ : R → α => ∑ i, b (σ i)
  have : NeZero (Measure.pi fun _ : R => μ) := neZero_measure_pi μ
  have hmJ (r : ℝ) (hr : r ∈ s) : Measurable fun p : Ω × (R → α) => J r p.1 p.2 := by
    refine Finset.measurable_sum _ fun i _ => ?_
    simpa only [Function.comp_def] using (hE r hr).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hmJ' (r : ℝ) (hr : r ∈ s) : Measurable fun p : Ω × (R → α) => J' r p.1 p.2 := by
    refine Finset.measurable_sum _ fun i _ => ?_
    simpa only [Function.comp_def] using (hE' r hr).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hb' : Integrable b' (Measure.pi fun _ : R => μ) :=
    integrable_finsetSum _ fun i _ => integrable_comp_eval hb
  have hres := hasDerivAt_integral_integral_tilted_of_dominated (P := P)
    (μ := Measure.pi fun _ : R => μ) (E := J) (E' := J')
    (A := fun ω => (Fintype.card R : ℝ) * A ω)
    (B := B) (b := b') hs ht hmJ hmJ'
    (fun r hr ω σ => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) (fun i _ => hEb r hr ω (σ i)))
    hb'
    (fun r hr ω σ => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hdb r hr ω (σ i))
    houter (fun ω σ r hr => HasDerivAt.fun_sum fun i _ => hd ω (σ i) r hr) hF hFb
  simp only [J, ← pi_tilted_eq_tilted_pi] at hres
  convert hres using 1
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have hmEω : Measurable (E t ω) := (hE t ht).of_uncurry_left
  have hiTilt : Integrable (E' t ω) (μ.tilted (E t ω)) :=
    integrable_tilted_of_abs_le_envelope hmEω.aemeasurable
      (hE' t ht).of_uncurry_left.aestronglyMeasurable (hb.const_mul (B ω))
      (ae_of_all _ fun a => le_of_abs_le (hEb t ht ω a)) (ae_of_all _ (hdb t ht ω))
  have hprob : IsProbabilityMeasure (μ.tilted (E t ω)) :=
    isProbabilityMeasure_tilted_of_ae_le hmEω.aemeasurable
      (ae_of_all _ fun a => le_of_abs_le (hEb t ht ω a))
  have := integral_pi_cov_sum_eq_sum_sub_fresh (μ.tilted (E t ω)) F hF.aestronglyMeasurable hFb
    (E' t ω) hiTilt
  simp only [J']
  exact this.symm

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
  set u := interior s
  have huo : IsOpen u := isOpen_interior
  have htu : t ∈ u := mem_interior_iff_mem_nhds.2 hs
  have hus : u ⊆ s := interior_subset
  set D := fun r ω => (∫ a, F' r ω a ∂μ.tilted (E r ω)) +
    ((∫ a, F r ω a * E' r ω a ∂μ.tilted (E r ω)) -
      (∫ a, F r ω a ∂μ.tilted (E r ω)) * ∫ a, E' r ω a ∂μ.tilted (E r ω)) with hD
  have hm : 0 < μ.real Set.univ := measureReal_univ_pos
  set K := ((∫ a, b₂ a ∂μ) + 2 * |C| * ∫ a, b a ∂μ) / μ.real Set.univ
  have hae (ω : Ω) (r : ℝ) (hr : r ∈ u) :
      HasDerivAt (fun q => ∫ a, F q ω a ∂μ.tilted (E q ω)) (D r ω) r ∧
        ‖D r ω‖ ≤ K * (Real.exp (2 * A ω) * B ω) := by
    have hrs := hus hr
    have hmE : Measurable (E r ω) := (hE r hrs).of_uncurry_left
    have hmE' : Measurable (E' r ω) := (hE' r hrs).of_uncurry_left
    have hmF : Measurable (F r ω) := (hF r hrs).of_uncurry_left
    have hmF' : Measurable (F' r ω) := (hF' r hrs).of_uncurry_left
    refine ⟨hasDerivAt_integral_tilted_of_integrable_moving (E := fun q => E q ω)
      (E' := fun q => E' q ω) (F := fun q => F q ω) (F' := fun q => F' q ω) (huo.mem_nhds hr)
      (fun q hq => (hE q (hus hq)).of_uncurry_left) hmE'
      (fun q hq a => le_of_abs_le (hEb q (hus hq) ω a)) (hb.const_mul (B ω))
      (fun q hq a => hdb q (hus hq) ω a) (fun a q hq => hd ω a q (hus hq))
      (fun q hq => (hF q (hus hq)).of_uncurry_left) hmF' (fun q hq a => hFb q (hus hq) ω a)
      (hb₂.const_mul (B ω)) (fun q hq a => hF'b q (hus hq) ω a)
      (fun a q hq => hFd ω a q (hus hq)), ?_⟩
    have heb : ∀ᵐ a ∂μ, |E r ω a| ≤ A ω := ae_of_all _ (hEb r hrs ω)
    have hiE' : Integrable (E' r ω) μ :=
      (hb.const_mul (B ω)).mono' hmE'.aestronglyMeasurable
        (ae_of_all _ fun a => by simpa only [Real.norm_eq_abs] using hdb r hrs ω a)
    have hiF' : Integrable (F' r ω) μ :=
      (hb₂.const_mul (B ω)).mono' hmF'.aestronglyMeasurable
        (ae_of_all _ fun a => by simpa only [Real.norm_eq_abs] using hF'b r hrs ω a)
    have hiFE' : Integrable (fun a => F r ω a * E' r ω a) μ :=
      hiE'.bdd_mul_of_abs_le hmF.aestronglyMeasurable (ae_of_all _ (hFb r hrs ω))
    have hiExp := integrable_exp_of_ae_le hmE.aemeasurable (heb.mono fun a h => le_of_abs_le h)
    set c := Real.exp (2 * A ω) / μ.real Set.univ
    have h1 : |∫ a, F' r ω a ∂μ.tilted (E r ω)| ≤ c * (B ω * ∫ a, b₂ a ∂μ) := by
      refine (abs_integral_tilted_le_exp_mul_integral_abs hmE.aemeasurable heb hiF').trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← integral_const_mul]
      exact integral_mono hiF'.abs (hb₂.const_mul _) fun a => hF'b r hrs ω a
    have h2 : |∫ a, F r ω a * E' r ω a ∂μ.tilted (E r ω)| ≤ c * (|C| * (B ω * ∫ a, b a ∂μ)) := by
      refine (abs_integral_tilted_le_exp_mul_integral_abs hmE.aemeasurable heb hiFE').trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_mono hiFE'.abs ((hb.const_mul _).const_mul _) fun a => ?_
      rw [abs_mul]
      exact mul_le_mul ((hFb r hrs ω a).trans (le_abs_self C)) (hdb r hrs ω a) (abs_nonneg _)
        (abs_nonneg _)
    have h3 : |∫ a, E' r ω a ∂μ.tilted (E r ω)| ≤ c * (B ω * ∫ a, b a ∂μ) := by
      refine (abs_integral_tilted_le_exp_mul_integral_abs hmE.aemeasurable heb hiE').trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← integral_const_mul]
      exact integral_mono hiE'.abs (hb.const_mul _) fun a => hdb r hrs ω a
    have h4 : |∫ a, F r ω a ∂μ.tilted (E r ω)| ≤ |C| := by
      simpa only [Real.norm_eq_abs] using norm_integral_tilted_le_of_ae_norm_le hiExp
        (Y := F r ω) (ae_of_all _ fun a => by
          simpa only [Real.norm_eq_abs] using (hFb r hrs ω a).trans (le_abs_self C))
    rw [Real.norm_eq_abs]
    calc |D r ω| ≤ c * (B ω * ∫ a, b₂ a ∂μ) + (c * (|C| * (B ω * ∫ a, b a ∂μ)) +
          |C| * (c * (B ω * ∫ a, b a ∂μ))) :=
          (abs_add_le _ _).trans (add_le_add h1 ((abs_sub _ _).trans (add_le_add h2
            (by rw [abs_mul]; exact mul_le_mul h4 h3 (abs_nonneg _) (abs_nonneg _)))))
      _ = K * (Real.exp (2 * A ω) * B ω) := by
          simp only [c, K]
          field_simp
          ring
  have hmI (r : ℝ) (hr : r ∈ s) : StronglyMeasurable fun ω => ∫ a, F r ω a ∂μ.tilted (E r ω) :=
    stronglyMeasurable_integral_tilted_dep (hE r hr) (hF r hr).stronglyMeasurable
  have hmD : StronglyMeasurable (D t) :=
    (stronglyMeasurable_integral_tilted_dep (hE t (hus htu))
      (hF' t (hus htu)).stronglyMeasurable).add
    ((stronglyMeasurable_integral_tilted_dep (hE t (hus htu))
      ((hF t (hus htu)).mul (hE' t (hus htu))).stronglyMeasurable).sub
    ((hmI t (hus htu)).mul (stronglyMeasurable_integral_tilted_dep (hE t (hus htu))
      (hE' t (hus htu)).stronglyMeasurable)))
  have hiF : Integrable (fun ω => ∫ a, F t ω a ∂μ.tilted (E t ω)) P := by
    refine (integrable_const |C|).mono' (hmI t (hus htu)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    exact norm_integral_tilted_le_of_ae_norm_le
      (integrable_exp_of_ae_le ((hE t (hus htu)).of_uncurry_left).aemeasurable
        (ae_of_all _ fun a => le_of_abs_le (hEb t (hus htu) ω a)))
      (ae_of_all _ fun a => by
        simpa only [Real.norm_eq_abs] using (hFb t (hus htu) ω a).trans (le_abs_self C))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r ω => ∫ a, F r ω a ∂μ.tilted (E r ω)) (F' := D)
    (bound := fun ω => K * (Real.exp (2 * A ω) * B ω)) (huo.mem_nhds htu)
    (Filter.eventually_of_mem (huo.mem_nhds htu) fun r hr =>
      (hmI r (hus hr)).aestronglyMeasurable)
    hiF hmD.aestronglyMeasurable (ae_of_all _ fun ω r hr => (hae ω r hr).2)
    (houter.const_mul _) (ae_of_all _ fun ω r hr => (hae ω r hr).1)).2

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
  have : NeZero (Measure.pi fun _ : R => μ) := neZero_measure_pi μ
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

/-- **Environment-averaged version.** Let `μ` be finite, `P` finite, `E ω` an energy whose tilt is
a probability measure, and `W₀ ω`, `W₁ ω` two extra potentials bounded by `w`. For a bounded
observable `g` and any `l > 0`, the environment averages of `g` under `μ.tilted (E ω + W₁ ω)` and
`μ.tilted (E ω + W₀ ω)` differ by at most
`e^{2w} (l 𝔼⟨g²⟩ + l⁻¹ 𝔼⟨(W₁ - W₀)²⟩) / 2`, where `⟨·⟩` is the average under `μ.tilted (E ω)`. -/
theorem abs_integral_integral_tilted_add_sub_le_weighted {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {P : Measure Ω} [IsFiniteMeasure P]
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
    rw [Real.norm_eq_abs]
    exact (abs_integral_le_integral_abs).trans ((integral_mono
      (integrable_of_measurable_bound (continuous_abs.measurable.comp (hsl hF ω)) (M := M)
        fun a => by simp only [Function.comp_apply, abs_abs]; exact hFb ω a)
      (integrable_const M) fun a => hFb ω a).trans_eq
      (by simp))
  have hpW {W : Ω → α → ℝ} (hW : Measurable fun p : Ω × α => W p.1 p.2)
      (hWb : ∀ ω a, |W ω a| ≤ w) (ω : Ω) :
      IsProbabilityMeasure (μ.tilted (fun a => E ω a + W ω a)) := by
    rw [htt ω]
    have := hprob ω
    exact isProbabilityMeasure_tilted_of_ae_le (hsl hW ω).aemeasurable
      (ae_of_all _ fun a => le_of_abs_le (hWb ω a))
  have hEW {W : Ω → α → ℝ} (hW : Measurable fun p : Ω × α => W p.1 p.2) :
      Measurable fun p : Ω × α => E p.1 p.2 + W p.1 p.2 := hE.add hW
  have h1 := hout hg (hEW hW₁) hgb (hpW hW₁ hW₁b)
  have h0 := hout hg (hEW hW₀) hgb (hpW hW₀ hW₀b)
  have hg2 := hout (hg.pow_const 2) hE (M := G ^ 2) (fun ω a => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hgb ω a) 2) hprob
  have hhb (ω : Ω) (a : α) : |W₁ ω a - W₀ ω a| ≤ 2 * w :=
    (abs_sub _ _).trans ((add_le_add (hW₁b ω a) (hW₀b ω a)).trans_eq (by ring))
  have hh2 := hout ((hW₁.sub hW₀).pow_const 2) hE (M := (2 * w) ^ 2) (fun ω a => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hhb ω a) 2) hprob
  rw [← integral_sub h1 h0]
  refine (abs_integral_le_integral_abs).trans ?_
  have hbd : Integrable (fun ω => Real.exp (2 * w) * ((l * ∫ a, g ω a ^ 2 ∂μ.tilted (E ω) +
      l⁻¹ * ∫ a, (W₁ ω a - W₀ ω a) ^ 2 ∂μ.tilted (E ω)) / 2)) P :=
    (((hg2.const_mul l).add (hh2.const_mul l⁻¹)).div_const 2).const_mul _
  refine (integral_mono (h1.sub h0).abs hbd fun ω => ?_).trans_eq ?_
  · have := hprob ω
    rw [Pi.sub_apply, htt ω, htt ω]
    exact abs_integral_tilted_sub_integral_tilted_le_weighted (hsl hW₀ ω) (hsl hW₁ ω) (hsl hg ω)
      (hW₀b ω) (hW₁b ω) (hgb ω) hl
  · rw [integral_const_mul, integral_div, integral_add (hg2.const_mul l) (hh2.const_mul l⁻¹),
      integral_const_mul, integral_const_mul]

end MeasureTheory

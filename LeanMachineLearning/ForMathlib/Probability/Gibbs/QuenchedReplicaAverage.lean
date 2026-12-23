/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.SingleReplicaVariational
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianCoord

/-!
# Quenched replica averages of integrable observables

Let `P` be the law of a disorder `ω`, let `μ` be a nonzero finite base law and let `E ω` be a
jointly measurable energy with `|E| ≤ A`. The quenched average `𝔼 ⟨X⟩` of an observable `X (ω, σ)`
of the disorder and of `|ι|` replicas is one integral over `P ⊗ μ^ι`, with the density
`exp (∑ i, E ω (σ i) - |ι| log Z ω)`, where `Z ω = ∫ exp (E ω ·) dμ`. This density is bounded, so
`X` only has to be integrable for `P ⊗ μ^ι`. The calculus of quenched averages is then the calculus
of this density: differentiation in a parameter is differentiation under one integral, and Gaussian
integration by parts is Stein's identity in one coordinate of the disorder.

## Main statements

* `MeasureTheory.integrable_and_integral_integral_pi_tilted_eq`: the density formula;
* `MeasureTheory.integral_integral_pi_tilted_finset_sum_mul`: `𝔼 [⟨·⟩ h]` commutes with finite sums;
* `MeasureTheory.hasDerivAt_exp_sum_sub_card_mul_log_mul`: the derivative of the density times an
  observable and a function of `log Z`, for fixed replicas;
* `MeasureTheory.hasDerivAt_integral_integral_pi_tilted_of_integrable_envelope`: the derivative of
  `𝔼 ⟨Ψ⟩` in a parameter of the energy and of the observable;
* `ProbabilityTheory.IsStdGaussianCoord.integral_integral_pi_tilted_mul_comp_log`: Gaussian
  integration by parts in a coordinate of the disorder for `𝔼 [⟨Ψ⟩ g (log Z)]`.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace MeasureTheory

variable {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype ι]
  {P : Measure Ω} {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ]

omit [IsFiniteMeasure μ] [NeZero μ] in
/-- The normalized Gibbs density of `|ι|` replicas is the exponential of the total energy minus
`|ι|` times the log partition function of one replica. -/
theorem exp_sum_div_integral_pi_exp_sum [SigmaFinite μ] {E : α → ℝ}
    (hZ : 0 < ∫ a, Real.exp (E a) ∂μ) (σ : ι → α) :
    Real.exp (∑ i, E (σ i)) / ∫ σ : ι → α, Real.exp (∑ i, E (σ i)) ∂(Measure.pi fun _ => μ) =
      Real.exp (∑ i, E (σ i) - Fintype.card ι * Real.log (∫ a, Real.exp (E a) ∂μ)) := by
  rw [integral_pi_exp_sum, Real.exp_sub, mul_comm (Fintype.card ι : ℝ), Real.exp_mul,
    Real.exp_log hZ, Real.rpow_natCast]

/-- **The density formula for a quenched replica average.** Let the energy be jointly measurable and
bounded, and let `X` be integrable for `P ⊗ μ^ι`. Then the density
`exp (∑ i, E ω (σ i) - |ι| log ∫ exp (E ω ·) dμ)` times `X` is integrable, and its integral is the
quenched average `∫ ω, ⟨X (ω, ·)⟩ ∂P`. -/
theorem integrable_and_integral_integral_pi_tilted_eq [SFinite P] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {E : Ω → α → ℝ}
    (hE : Measurable fun p : Ω × α => E p.1 p.2) {A : ℝ} (hA : ∀ ω a, |E ω a| ≤ A)
    {X : Ω × (ι → α) → V} (hX : Integrable X (P.prod (Measure.pi fun _ => μ))) :
    Integrable (fun p : Ω × (ι → α) => Real.exp (∑ i, E p.1 (p.2 i) -
      Fintype.card ι * Real.log (∫ a, Real.exp (E p.1 a) ∂μ)) • X p)
      (P.prod (Measure.pi fun _ => μ)) ∧
    ∫ ω, ∫ σ, X (ω, σ) ∂(Measure.pi fun _ : ι => μ.tilted (E ω)) ∂P =
      ∫ p : Ω × (ι → α), Real.exp (∑ i, E p.1 (p.2 i) -
        Fintype.card ι * Real.log (∫ a, Real.exp (E p.1 a) ∂μ)) • X p
        ∂(P.prod (Measure.pi fun _ => μ)) := by
  have hZ ω : 0 < ∫ a, Real.exp (E ω a) ∂μ :=
    integral_exp_pos_of_ae_le (hE.comp measurable_prodMk_left).aemeasurable
      (ae_of_all _ fun a => le_of_abs_le (hA ω a))
  have : NeZero (Measure.pi fun _ : ι => μ) := ⟨fun h0 => by
    have h1 : (Measure.pi fun _ : ι => μ) Set.univ = 0 := by rw [h0]; rfl
    rw [Measure.pi_univ, Finset.prod_const] at h1
    exact pow_ne_zero _ (NeZero.ne (μ Set.univ)) h1⟩
  have hJ : Measurable fun p : Ω × (ι → α) => ∑ i, E p.1 (p.2 i) :=
    Finset.measurable_sum _ fun i _ => hE.comp (measurable_fst.prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  have hJb ω (σ : ι → α) : |∑ i, E ω (σ i)| ≤ Fintype.card ι * A :=
    Finset.abs_sum_le_card_mul_of_abs_le _ fun i => hA ω (σ i)
  have h := integrable_tilted_density_smul (E := fun ω (σ : ι → α) => ∑ i, E ω (σ i))
    (Y := fun ω σ => X (ω, σ)) hJ hJb hX
  have h' := integral_integral_tilted_eq_integral_prod_smul
    (E := fun ω (σ : ι → α) => ∑ i, E ω (σ i)) (Y := fun ω σ => X (ω, σ)) h
  have hW (p : Ω × (ι → α)) := exp_sum_div_integral_pi_exp_sum (hZ p.1) p.2
  simp only [hW] at h h'
  refine ⟨h, Eq.trans ?_ h'⟩
  exact integral_congr_ae (ae_of_all _ fun ω => by simp only [pi_tilted_eq_tilted_pi])

/-- The quenched average `𝔼 [⟨X⟩ h]`, with a bounded function `h` of the disorder, commutes with
finite sums of observables that are integrable for `P ⊗ μ^ι`. -/
theorem integral_integral_pi_tilted_finset_sum_mul [SFinite P] {κ : Type*} (s : Finset κ)
    {E : Ω → α → ℝ} (hE : Measurable fun p : Ω × α => E p.1 p.2) {A : ℝ}
    (hA : ∀ ω a, |E ω a| ≤ A) {X : κ → Ω × (ι → α) → ℝ}
    (hX : ∀ k ∈ s, Integrable (X k) (P.prod (Measure.pi fun _ => μ)))
    {h : Ω → ℝ} (hh : Measurable h) {C : ℝ} (hC : ∀ ω, |h ω| ≤ C) :
    ∫ ω, (∫ σ, ∑ k ∈ s, X k (ω, σ) ∂(Measure.pi fun _ : ι => μ.tilted (E ω))) * h ω ∂P =
      ∑ k ∈ s, ∫ ω, (∫ σ, X k (ω, σ) ∂(Measure.pi fun _ : ι => μ.tilted (E ω))) * h ω ∂P := by
  have hXh k (hk : k ∈ s) : Integrable (fun p : Ω × (ι → α) => X k p * h p.1)
      (P.prod (Measure.pi fun _ => μ)) :=
    ((hX k hk).bdd_mul_of_abs_le (F := fun p => h p.1) (hh.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun p => hC p.1)).congr (ae_of_all _ fun p => mul_comm _ _)
  have h1 k (hk : k ∈ s) := integrable_and_integral_integral_pi_tilted_eq hE hA (hXh k hk)
  have h2 := integrable_and_integral_integral_pi_tilted_eq hE hA (integrable_finsetSum s hXh)
  simp only [← integral_mul_const, Finset.sum_mul]
  rw [h2.2, Finset.sum_congr rfl fun k hk => (h1 k hk).2,
    ← integral_finsetSum s fun k hk => (h1 k hk).1]
  simp only [Finset.smul_sum]

/-- The quenched average `𝔼 [⟨X⟩ h]`, with a bounded function `h` of the disorder, is additive in
observables that are integrable for `P ⊗ μ^ι`. -/
theorem integral_integral_pi_tilted_add_mul [SFinite P] {E : Ω → α → ℝ}
    (hE : Measurable fun p : Ω × α => E p.1 p.2) {A : ℝ} (hA : ∀ ω a, |E ω a| ≤ A)
    {X Y : Ω × (ι → α) → ℝ} (hX : Integrable X (P.prod (Measure.pi fun _ => μ)))
    (hY : Integrable Y (P.prod (Measure.pi fun _ => μ)))
    {h : Ω → ℝ} (hh : Measurable h) {C : ℝ} (hC : ∀ ω, |h ω| ≤ C) :
    ∫ ω, (∫ σ, (X (ω, σ) + Y (ω, σ)) ∂(Measure.pi fun _ : ι => μ.tilted (E ω))) * h ω ∂P =
      ∫ ω, (∫ σ, X (ω, σ) ∂(Measure.pi fun _ : ι => μ.tilted (E ω))) * h ω ∂P +
        ∫ ω, (∫ σ, Y (ω, σ) ∂(Measure.pi fun _ : ι => μ.tilted (E ω))) * h ω ∂P := by
  simpa using integral_integral_pi_tilted_finset_sum_mul Finset.univ hE hA
    (X := fun b : Bool => bif b then X else Y) (by rintro (_ | _) -; exacts [hY, hX]) hh hC

/-- For an energy with `|E| ≤ A`, the density of `|ι|` replicas is at most
`exp (|ι| (2 A - log μ univ))`. -/
theorem exp_sum_sub_card_mul_log_le {E : α → ℝ} (hE : Measurable E) {A : ℝ}
    (hA : ∀ a, |E a| ≤ A) (σ : ι → α) :
    Real.exp (∑ i, E (σ i) - Fintype.card ι * Real.log (∫ a, Real.exp (E a) ∂μ)) ≤
      Real.exp (Fintype.card ι * (2 * A - Real.log (μ.real Set.univ))) := by
  refine Real.exp_le_exp.2 ?_
  have h1 := Finset.abs_sum_le_card_mul_of_abs_le (fun i => E (σ i)) fun i => hA (σ i)
  have h2 := abs_log_integral_exp_sub_log_measureReal_le (μ := μ) hE.aemeasurable (ae_of_all _ hA)
  have h3 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le h2) (Nat.cast_nonneg (Fintype.card ι))
  linarith [le_of_abs_le h1]

/-- **Derivative of a weighted replica density at fixed replicas.** Let the energies `e r` be
bounded and have the derivative `e' r`, with an integrable envelope, near `t`. Then the density of
the replicas `σ` times `ψ r * g (log Z r)` has at `t` the derivative
`density * ((ψ' + ψ ∑ i, e' (σ i)) g (log Z) + ψ ⟨e'⟩ (g' - |ι| g) (log Z))`. -/
theorem hasDerivAt_exp_sum_sub_card_mul_log_mul {e e' : ℝ → α → ℝ} {t : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 t) (he : ∀ r ∈ s, Measurable (e r)) (he' : Measurable (e' t)) {A : ℝ}
    (hA : ∀ r ∈ s, ∀ a, |e r a| ≤ A) {b : α → ℝ} (hb : Integrable b μ)
    (he'b : ∀ r ∈ s, ∀ a, |e' r a| ≤ b a)
    (hd : ∀ a, ∀ r ∈ s, HasDerivAt (fun q => e q a) (e' r a) r)
    {ψ : ℝ → ℝ} {ψ' : ℝ} (hψ : HasDerivAt ψ ψ' t) {g : ℝ → ℝ} {g' : ℝ}
    (hg : HasDerivAt g g' (Real.log (∫ a, Real.exp (e t a) ∂μ))) (σ : ι → α) :
    HasDerivAt (fun r => Real.exp (∑ i, e r (σ i) -
        Fintype.card ι * Real.log (∫ a, Real.exp (e r a) ∂μ)) *
        (ψ r * g (Real.log (∫ a, Real.exp (e r a) ∂μ))))
      (Real.exp (∑ i, e t (σ i) - Fintype.card ι * Real.log (∫ a, Real.exp (e t a) ∂μ)) *
        ((ψ' + ψ t * ∑ i, e' t (σ i)) * g (Real.log (∫ a, Real.exp (e t a) ∂μ)) +
          ψ t * (∫ a, e' t a ∂μ.tilted (e t)) *
            (g' - Fintype.card ι * g (Real.log (∫ a, Real.exp (e t a) ∂μ))))) t := by
  have ht := mem_of_mem_nhds hs
  have hL : HasDerivAt (fun r => Real.log (∫ a, Real.exp (e r a) ∂μ))
      (∫ a, e' t a ∂μ.tilted (e t)) t :=
    hasDerivAt_log_integral_exp_of_dominated hs
      (eventually_of_mem hs fun r hr => (he r hr).exp.aestronglyMeasurable)
      (integrable_exp_of_ae_le (he t ht).aemeasurable
        (ae_of_all _ fun a => le_of_abs_le (hA t ht a)))
      (he'.mul (he t ht).exp).aestronglyMeasurable (hb.mul_const (Real.exp A))
      (ae_of_all _ fun a r hr => abs_mul_exp_le (he'b r hr a) (le_of_abs_le (hA r hr a)))
      (ae_of_all _ hd)
  have hS : HasDerivAt (fun r => ∑ i, e r (σ i)) (∑ i, e' t (σ i)) t :=
    HasDerivAt.fun_sum fun i _ => hd (σ i) t ht
  exact ((hS.sub (hL.const_mul (Fintype.card ι : ℝ))).exp.mul
    (hψ.mul (hg.comp t hL))).congr_deriv (by
      simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply]; ring)

omit [NeZero μ] in
/-- For almost every disorder, a replica average times the Gibbs average of a one-replica observable
is one average with a fresh replica `none`. -/
theorem ae_integral_pi_tilted_mul_integral_tilted {E : Ω → α → ℝ}
    {Ψ : Ω → (ι → α) → ℝ}
    (hΨ : AEStronglyMeasurable (fun p : Ω × (ι → α) => Ψ p.1 p.2) (P.prod (Measure.pi fun _ => μ)))
    {e : Ω → α → ℝ} (he : ∀ ω, Measurable (e ω)) :
    ∀ᵐ ω ∂P, (∫ σ, Ψ ω σ ∂(Measure.pi fun _ : ι => μ.tilted (E ω))) *
        ∫ a, e ω a ∂μ.tilted (E ω) =
      ∫ σ : Option ι → α, Ψ ω (fun i => σ (some i)) * e ω (σ none)
        ∂(Measure.pi fun _ : Option ι => μ.tilted (E ω)) := by
  filter_upwards [hΨ.prodMk_left] with ω hω
  refine (integral_pi_fresh_replica_mul _ (Option.some_injective ι)
    (fun i => Option.some_ne_none i) _ _ ?_ (he ω).aestronglyMeasurable).symm
  rw [pi_tilted_eq_tilted_pi]
  exact hω.mono_ac (tilted_absolutelyContinuous _ _)

/-- **Derivative of a quenched replica average.** Near `t` the energy is bounded and has a
derivative `E'` with an envelope `b`, and the observable `Ψ` and its derivative `Ψ'` have the
envelopes `c` and `β`. If `c`, `β`, `c b(σ_i)` and `c ∫ b dμ` are integrable for `P ⊗ μ^ι`, then
`d/dt 𝔼 ⟨Ψ⟩ = 𝔼 ⟨Ψ' + Ψ ∑ i, E'(σ_i)⟩ - |ι| 𝔼 ⟨Ψ E'(σ_none)⟩`, where the replica `none` is fresh.
Neither `Ψ` nor `E'` has to be bounded. -/
theorem hasDerivAt_integral_integral_pi_tilted_of_integrable_envelope [SFinite P]
    {E E' : ℝ → Ω → α → ℝ} {t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t)
    (hE : ∀ r ∈ s, Measurable fun p : Ω × α => E r p.1 p.2)
    (hE' : ∀ r ∈ s, Measurable fun p : Ω × α => E' r p.1 p.2)
    {A : ℝ} (hA : ∀ r ∈ s, ∀ ω a, |E r ω a| ≤ A)
    {b : Ω → α → ℝ} (hb : ∀ ω, Integrable (b ω) μ) (hE'b : ∀ r ∈ s, ∀ ω a, |E' r ω a| ≤ b ω a)
    (hd : ∀ ω a, ∀ r ∈ s, HasDerivAt (fun q => E q ω a) (E' r ω a) r)
    {Ψ Ψ' : ℝ → Ω → (ι → α) → ℝ}
    (hΨ : ∀ r ∈ s, AEStronglyMeasurable (fun p : Ω × (ι → α) => Ψ r p.1 p.2)
      (P.prod (Measure.pi fun _ => μ)))
    (hΨ' : AEStronglyMeasurable (fun p : Ω × (ι → α) => Ψ' t p.1 p.2)
      (P.prod (Measure.pi fun _ => μ)))
    {c β : Ω → (ι → α) → ℝ} (hΨc : ∀ r ∈ s, ∀ ω σ, |Ψ r ω σ| ≤ c ω σ)
    (hΨ'β : ∀ r ∈ s, ∀ ω σ, |Ψ' r ω σ| ≤ β ω σ)
    (hΨd : ∀ ω σ, ∀ r ∈ s, HasDerivAt (fun q => Ψ q ω σ) (Ψ' r ω σ) r)
    (hc : Integrable (fun p : Ω × (ι → α) => c p.1 p.2) (P.prod (Measure.pi fun _ => μ)))
    (hβ : Integrable (fun p : Ω × (ι → α) => β p.1 p.2) (P.prod (Measure.pi fun _ => μ)))
    (hcb : ∀ i, Integrable (fun p : Ω × (ι → α) => c p.1 p.2 * b p.1 (p.2 i))
      (P.prod (Measure.pi fun _ => μ)))
    (hcμ : Integrable (fun p : Ω × (ι → α) => c p.1 p.2 * ∫ a, b p.1 a ∂μ)
      (P.prod (Measure.pi fun _ => μ))) :
    HasDerivAt (fun r => ∫ ω, ∫ σ, Ψ r ω σ ∂(Measure.pi fun _ : ι => μ.tilted (E r ω)) ∂P)
      (∫ ω, ∫ σ, (Ψ' t ω σ + Ψ t ω σ * ∑ i, E' t ω (σ i))
          ∂(Measure.pi fun _ : ι => μ.tilted (E t ω)) ∂P -
        Fintype.card ι * ∫ ω, ∫ σ : Option ι → α, Ψ t ω (fun i => σ (some i)) * E' t ω (σ none)
          ∂(Measure.pi fun _ : Option ι => μ.tilted (E t ω)) ∂P) t := by
  have ht := mem_of_mem_nhds hs
  have hEm r (hr : r ∈ s) ω : Measurable (E r ω) := (hE r hr).comp measurable_prodMk_left
  have hE'm' r (hr : r ∈ s) ω : Measurable (E' r ω) := (hE' r hr).comp measurable_prodMk_left
  have hE'm := hE'm' t ht
  replace hE' := hE' t ht
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  set K := Real.exp (n * (2 * A - Real.log (μ.real Set.univ)))
  set K₁ := Real.exp (2 * A) / μ.real Set.univ
  have hWK r (hr : r ∈ s) ω (σ : ι → α) := exp_sum_sub_card_mul_log_le (μ := μ) (hEm r hr ω)
    (hA r hr ω) σ
  have hΨi r (hr : r ∈ s) : Integrable (fun p : Ω × (ι → α) => Ψ r p.1 p.2)
      (P.prod (Measure.pi fun _ => μ)) :=
    hc.mono' (hΨ r hr) (ae_of_all _ fun p => hΨc r hr p.1 p.2)
  have hX₁ : Integrable (fun p : Ω × (ι → α) => Ψ' t p.1 p.2 + Ψ t p.1 p.2 * ∑ i, E' t p.1 (p.2 i))
      (P.prod (Measure.pi fun _ => μ)) := by
    refine (hβ.mono' hΨ' (ae_of_all _ fun p => hΨ'β t ht p.1 p.2)).add ?_
    simp_rw [Finset.mul_sum]
    refine integrable_finsetSum _ fun i _ => (hcb i).mono' ((hΨ t ht).mul (hE'.comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).aestronglyMeasurable)
      (ae_of_all _ fun p => ?_)
    exact abs_mul_le_mul_of_abs_le (hΨc t ht _ _) (hE'b t ht _ _)
  have hMb r (hr : r ∈ s) (hm : ∀ ω, Measurable (E' r ω)) ω :
      |∫ a, E' r ω a ∂μ.tilted (E r ω)| ≤ K₁ * ∫ a, b ω a ∂μ := by
    have hi : Integrable (E' r ω) μ := (hb ω).mono' (hm ω).aestronglyMeasurable
      (ae_of_all _ (hE'b r hr ω))
    exact (abs_integral_tilted_le_exp_mul_integral_abs (hEm r hr ω).aemeasurable
      (ae_of_all _ (hA r hr ω)) hi).trans (mul_le_mul_of_nonneg_left
        (integral_mono hi.abs (hb ω) (hE'b r hr ω)) (by positivity))
  have hmm : Measurable fun ω => ∫ a, E' t ω a ∂μ.tilted (E t ω) :=
    (stronglyMeasurable_integral_tilted_dep (hE t ht) hE'.stronglyMeasurable).measurable
  have hX₂ : Integrable (fun p : Ω × (ι → α) =>
      Ψ t p.1 p.2 * (∫ a, E' t p.1 a ∂μ.tilted (E t p.1)) * (-n))
      (P.prod (Measure.pi fun _ => μ)) := by
    refine ((hcμ.const_mul K₁).mono' ((hΨ t ht).mul (hmm.comp measurable_fst).aestronglyMeasurable)
      (ae_of_all _ fun p => ?_)).mul_const _
    refine (abs_mul_le_mul_of_abs_le (hΨc t ht _ _) (hMb t ht hE'm p.1)).trans_eq (by ring)
  have h₁ := integrable_and_integral_integral_pi_tilted_eq (hE t ht) (hA t ht) hX₁
  have h₂ := integrable_and_integral_integral_pi_tilted_eq (hE t ht) (hA t ht) hX₂
  have hder ω (σ : ι → α) r (hr : r ∈ interior s) :=
    hasDerivAt_exp_sum_sub_card_mul_log_mul (μ := μ)
    (mem_interior_iff_mem_nhds.1 hr) (e := fun q => E q ω) (e' := fun q => E' q ω)
    (fun q hq => hEm q hq ω) (hE'm' r (interior_subset hr) ω) (fun q hq => hA q hq ω) (hb ω)
    (fun q hq => hE'b q hq ω) (fun a q hq => hd ω a q hq) (hΨd ω σ r (interior_subset hr))
    (hasDerivAt_const (Real.log (∫ a, Real.exp (E r ω a) ∂μ)) (1 : ℝ)) σ
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := P.prod (Measure.pi fun _ => μ))
    (F := fun r (p : Ω × (ι → α)) => Real.exp (∑ i, E r p.1 (p.2 i) -
        Fintype.card ι * Real.log (∫ a, Real.exp (E r p.1 a) ∂μ)) * (Ψ r p.1 p.2 * 1))
    (bound := fun p => K * (β p.1 p.2 + ∑ i, c p.1 p.2 * b p.1 (p.2 i) +
      n * (K₁ * (c p.1 p.2 * ∫ a, b p.1 a ∂μ))))
    (interior_mem_nhds.2 hs)
    (eventually_of_mem hs fun r hr => by
      simpa only [mul_one, smul_eq_mul] using
        (integrable_and_integral_integral_pi_tilted_eq (hE r hr) (hA r hr) (hΨi r hr)).1.1)
    (by simpa only [mul_one, smul_eq_mul] using
        (integrable_and_integral_integral_pi_tilted_eq (hE t ht) (hA t ht) (hΨi t ht)).1)
    ((h₁.1.add h₂.1).1.congr (ae_of_all _ fun p => by
      simp only [Pi.add_apply, smul_eq_mul, zero_sub, mul_one, hn]; ring))
    (ae_of_all _ fun p r hr => by
      have hrs := interior_subset hr
      rw [Real.norm_eq_abs]
      refine abs_mul_le_mul_of_abs_le ((abs_of_pos (Real.exp_pos _)).trans_le (hWK r hrs _ _)) ?_
      simp only [mul_one, zero_sub, mul_neg, ← sub_eq_add_neg]
      refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (hΨ'β r hrs _ _) ?_)) ?_)
      · rw [Finset.mul_sum]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
          abs_mul_le_mul_of_abs_le (hΨc r hrs _ _) (hE'b r hrs _ _))
      · rw [mul_comm, abs_mul, Nat.abs_cast]
        gcongr
        exact (abs_mul_le_mul_of_abs_le (hΨc r hrs _ _) (hMb r hrs (hE'm' r hrs) p.1)).trans_eq
          (by ring))
    (((hβ.add (integrable_finsetSum _ fun i _ => hcb i)).add
      ((hcμ.const_mul K₁).const_mul n)).const_mul K)
    (ae_of_all _ fun p r hr => hder p.1 p.2 r hr)).2
  refine (hmain.congr_of_eventuallyEq (eventually_of_mem hs fun r hr => ?_)).congr_deriv ?_
  · simpa only [mul_one, smul_eq_mul] using
      (integrable_and_integral_integral_pi_tilted_eq (hE r hr) (hA r hr) (hΨi r hr)).2
  · have hfresh := ae_integral_pi_tilted_mul_integral_tilted (E := E t) (hΨ t ht) hE'm
    refine (integral_congr_ae (ae_of_all _ fun p => ?_)).trans ((integral_add h₁.1 h₂.1).trans ?_)
    · simp only [smul_eq_mul, zero_sub, mul_one, hn]; ring
    · rw [← h₁.2, ← h₂.2, sub_eq_add_neg, ← neg_mul, mul_comm (-n)]
      simp only [integral_mul_const]
      rw [integral_congr_ae hfresh]

/-- **Gaussian integration by parts for a quenched replica average, in one coordinate of the
disorder.** Let `c` be a standard Gaussian coordinate of `P`, and let `E'` and `Ψ'` be the
derivatives of the energy and of the observable along its lines. Then
`𝔼 [⟨c Ψ⟩ g(log Z)] = 𝔼 [⟨Ψ' + Ψ ∑ i, E'(σ_i)⟩ g(log Z)] +
𝔼 [⟨Ψ E'(σ_none)⟩ (g' - |ι| g)(log Z)]`, where the replica `none` is fresh. The energy and `E'` are
bounded, and `c Ψ`, `Ψ` and `Ψ'` only have to be integrable for `P ⊗ μ^ι`. -/
theorem _root_.ProbabilityTheory.IsStdGaussianCoord.integral_integral_pi_tilted_mul_comp_log
    [SFinite P] {c : Ω → ℝ} {upd : Ω → ℝ → Ω} (hP : ProbabilityTheory.IsStdGaussianCoord P c upd)
    (hupd : ∀ ω, upd ω (c ω) = ω) {E E' : Ω → α → ℝ}
    (hE : Measurable fun p : Ω × α => E p.1 p.2) (hE' : Measurable fun p : Ω × α => E' p.1 p.2)
    {A D : ℝ} (hA : ∀ ω a, |E ω a| ≤ A) (hD : ∀ ω a, |E' ω a| ≤ D)
    (hd : ∀ ω a τ, HasDerivAt (fun q => E (upd ω q) a) (E' (upd ω τ) a) τ)
    {Ψ Ψ' : Ω → (ι → α) → ℝ}
    (hcΨ : Integrable (fun p : Ω × (ι → α) => c p.1 * Ψ p.1 p.2) (P.prod (Measure.pi fun _ => μ)))
    (hΨ : Integrable (fun p : Ω × (ι → α) => Ψ p.1 p.2) (P.prod (Measure.pi fun _ => μ)))
    (hΨ' : Integrable (fun p : Ω × (ι → α) => Ψ' p.1 p.2) (P.prod (Measure.pi fun _ => μ)))
    (hΨd : ∀ ω σ, HasDerivAt (fun q => Ψ (upd ω q) σ) (Ψ' ω σ) (c ω))
    {g : ℝ → ℝ} (hg : Differentiable ℝ g) {C C' : ℝ}
    (hgC : ∀ ω, |g (Real.log (∫ a, Real.exp (E ω a) ∂μ))| ≤ C)
    (hgC' : ∀ ω, |deriv g (Real.log (∫ a, Real.exp (E ω a) ∂μ))| ≤ C') :
    ∫ ω, (∫ σ, c ω * Ψ ω σ ∂(Measure.pi fun _ : ι => μ.tilted (E ω))) *
        g (Real.log (∫ a, Real.exp (E ω a) ∂μ)) ∂P =
      ∫ ω, (∫ σ, (Ψ' ω σ + Ψ ω σ * ∑ i, E' ω (σ i))
          ∂(Measure.pi fun _ : ι => μ.tilted (E ω))) *
          g (Real.log (∫ a, Real.exp (E ω a) ∂μ)) ∂P +
        ∫ ω, (∫ σ : Option ι → α, Ψ ω (fun i => σ (some i)) * E' ω (σ none)
          ∂(Measure.pi fun _ : Option ι => μ.tilted (E ω))) *
          (deriv g (Real.log (∫ a, Real.exp (E ω a) ∂μ)) -
            Fintype.card ι * g (Real.log (∫ a, Real.exp (E ω a) ∂μ))) ∂P := by
  have hEm ω : Measurable (E ω) := hE.comp measurable_prodMk_left
  have hE'm ω : Measurable (E' ω) := hE'.comp measurable_prodMk_left
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  set L := fun ω => Real.log (∫ a, Real.exp (E ω a) ∂μ) with hL
  set m := fun ω => ∫ a, E' ω a ∂μ.tilted (E ω) with hm
  have hLm : Measurable L :=
    (hE.exp.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.log
  have hmm : Measurable m :=
    (stronglyMeasurable_integral_tilted_dep hE hE'.stronglyMeasurable).measurable
  have hmD ω : |m ω| ≤ |D| := by
    simpa only [Real.norm_eq_abs] using norm_integral_tilted_le_of_ae_norm_le
      (integrable_exp_of_ae_le (hEm ω).aemeasurable (ae_of_all _ fun a => le_of_abs_le (hA ω a)))
      (Y := E' ω) (ae_of_all _ fun a => (hD ω a).trans (le_abs_self D))
  have hS : Integrable (fun p : Ω × (ι → α) => Ψ' p.1 p.2 + Ψ p.1 p.2 * ∑ i, E' p.1 (p.2 i))
      (P.prod (Measure.pi fun _ => μ)) := by
    refine hΨ'.add ((hΨ.bdd_mul_of_abs_le (F := fun p => ∑ i, E' p.1 (p.2 i)) (C := n * D)
      (Finset.measurable_sum _ fun i _ => hE'.comp (measurable_fst.prodMk
        ((measurable_pi_apply i).comp measurable_snd))).aestronglyMeasurable
      (ae_of_all _ fun p => Finset.abs_sum_le_card_mul_of_abs_le _ fun i => hD _ _)).congr
      (ae_of_all _ fun p => mul_comm _ _))
  have hbdd {X : Ω × (ι → α) → ℝ} (hX : Integrable X (P.prod (Measure.pi fun _ => μ))) {h : Ω → ℝ}
      (hh : Measurable h) {B : ℝ} (hB : ∀ ω, |h ω| ≤ B) :
      Integrable (fun p => X p * h p.1) (P.prod (Measure.pi fun _ => μ)) :=
    (hX.bdd_mul_of_abs_le (F := fun p => h p.1) (hh.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun p => hB p.1)).congr (ae_of_all _ fun p => mul_comm _ _)
  have hgm : Measurable fun ω => g (L ω) := hg.continuous.measurable.comp hLm
  have hg'm : Measurable fun ω => deriv g (L ω) - n * g (L ω) :=
    ((measurable_deriv g).comp hLm).sub (hgm.const_mul n)
  have hg'b ω : |deriv g (L ω) - n * g (L ω)| ≤ C' + n * C := by
    refine (abs_sub _ _).trans (add_le_add (hgC' ω) ?_)
    rw [abs_mul, Nat.abs_cast]
    gcongr
    exact hgC ω
  have h₁ := integrable_and_integral_integral_pi_tilted_eq hE hA (hbdd hcΨ hgm hgC)
  have h₂ := integrable_and_integral_integral_pi_tilted_eq hE hA (hbdd hS hgm hgC)
  have h₃ := integrable_and_integral_integral_pi_tilted_eq hE hA (hbdd (hbdd hΨ hmm hmD) hg'm hg'b)
  have hstein := hP.prod_left (Q := Measure.pi fun _ : ι => μ)
    (fun p => Real.exp (∑ i, E p.1 (p.2 i) - n * L p.1) * (Ψ p.1 p.2 * g (L p.1))) _
    (h₁.1.congr (ae_of_all _ fun p => by simp only [smul_eq_mul]; ring))
    (h₂.1.add h₃.1) (fun p => by
      have h := hasDerivAt_exp_sum_sub_card_mul_log_mul (μ := μ) (t := c p.1) univ_mem
        (e := fun q => E (upd p.1 q)) (e' := fun q => E' (upd p.1 q)) (fun q _ => hEm _) (hE'm _)
        (fun q _ => hA _) (integrable_const D) (fun q _ => hD _) (fun a q _ => hd p.1 a q)
        (hΨd p.1 p.2) (hg _).hasDerivAt p.2
      simp only [hupd] at h
      exact h.congr_deriv (by simp only [Pi.add_apply, smul_eq_mul, hm, hL, hn]; ring))
  have hfresh := ae_integral_pi_tilted_mul_integral_tilted (E := E) hΨ.aestronglyMeasurable hE'm
  calc _ = ∫ ω, ∫ σ, c ω * Ψ ω σ * g (L ω) ∂(Measure.pi fun _ : ι => μ.tilted (E ω)) ∂P := by
        simp only [integral_mul_const, hL]
    _ = _ := h₁.2
    _ = _ := (integral_congr_ae (ae_of_all _ fun p => by
      simp only [smul_eq_mul]; ring)).trans hstein
    _ = _ := by
        simp only [Pi.add_apply]
        rw [integral_add h₂.1 h₃.1, ← h₂.2, ← h₃.2]
        simp only [integral_mul_const]
        congr 1
        refine integral_congr_ae (hfresh.mono fun ω hω => ?_)
        simp only [hm] at hω ⊢
        rw [hω]

end MeasureTheory

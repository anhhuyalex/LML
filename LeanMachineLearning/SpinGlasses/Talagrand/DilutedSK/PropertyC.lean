/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Disorder
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.PureState
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RareEvent
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegralRatio

/-!
# The diluted SK model: Property `C` and the induction step (Proposition 6.2.6)

Talagrand's Property `C(N, γ₀, B, B*)` (Definition 6.2.1) is an approximate independence
property of the Gibbs measure: for two functions `f ≥ 0` and `f'` of `n` replicas that depend on
`k` sites, with `|f'| ≤ Q f` and `f'` changing sign when two replicas are swapped at one site `i`,

`E |⟨f'⟩ / ⟨f⟩| ≤ (k B + B*) Q / N`.

The disorder is the per-clause representation of `DilutedSK/Model.lean`: every clause (a
`p`-subset of the sites) carries an independent Poisson count of mean `λ` and i.i.d. parameters of
law `ν`, so that `γ = λ binom(N - 1, p - 1)` is the mean number of terms through a given site. The
property quantifies over all finite linearly ordered site types of size `N` (so the cavity system
on the sites `≠ i` is again covered), all finite replica types, and all rates with `γ ≤ γ₀`. The
functions `f` are measurable and bounded (on Talagrand's `Σ_N^n` every function is), and Gibbs
averages enter only through the ratio `⟨f'⟩ / ⟨f⟩` of unnormalized integrals.

## Main declarations

* `SpinGlasses.DilutedPropertyC`: Property `C(N, γ₀, B, B*)`, Definition 6.2.1.
* `SpinGlasses.integral_abs_gibbs_ratio_eq_cavity`: the cavity form (6.22) of `E |⟨f'⟩ / ⟨f⟩|`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.2,
  Definition 6.2.1, Proposition 6.2.6.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

universe u v

variable {X T : Type*} [MeasurableSpace X] [MeasurableSpace T]

/-- **Property `C(N, γ₀, B, B*)`** (Talagrand, Definition 6.2.1). For every site type `ι` of size
`N`, every finite replica type `κ`, and every rate `λ` with `γ = λ binom(N - 1, p - 1) ≤ γ₀`: if
`f ≥ 0` is measurable and bounded, `f'` is measurable, both depend only on the sites of `K`, `f'`
changes sign when the replicas `a` and `b` are swapped at the site `i`, and `|f'| ≤ Q f`, then
`E |⟨f'⟩ / ⟨f⟩| ≤ (|K| B + B*) Q / N`. Here `⟨·⟩` is the unnormalized replica Gibbs integral for
the disorder `ω` (clause counts `(ω I).1`, parameters `(ω I).2`), and `E` is over i.i.d. clauses
with law `Po(λ) ⊗ ν^ℕ`. -/
def DilutedPropertyC (p : ℕ) (θ : T → (Fin p → X) → ℝ) (ν : Measure T) (η : Measure X)
    (N : ℕ) (γ₀ B B' : ℝ) : Prop :=
  ∀ (ι : Type u) [Fintype ι] [LinearOrder ι], Fintype.card ι = N →
  ∀ (κ : Type v) [Fintype κ] [DecidableEq κ] (lam : ℝ≥0),
    (lam : ℝ) * (N - 1).choose (p - 1) ≤ γ₀ →
  ∀ (K : Finset ι) (i : ι) (a b : κ) {f f' : (ι → κ → X) → ℝ} {Q : ℝ}, 0 ≤ Q →
    Measurable f → (∃ M, ∀ σ, f σ ≤ M) → (∀ σ, 0 ≤ f σ) → Measurable f' →
    (∀ σ σ', (∀ j ∈ K, σ j = σ' j) → f σ = f σ') →
    (∀ σ σ', (∀ j ∈ K, σ j = σ' j) → f' σ = f' σ') →
    (∀ σ, f' (Function.update σ i (σ i ∘ Equiv.swap a b)) = -f' σ) →
    (∀ σ, |f' σ| ≤ Q * f σ) →
    ∫ ω, |(∫ σ, f' σ * exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
          fun j => σ j l) ∂Measure.pi fun _ : ι => Measure.pi fun _ : κ => η) /
        ∫ σ, f σ * exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
          fun j => σ j l) ∂Measure.pi fun _ : ι => Measure.pi fun _ : κ => η|
      ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
      (K.card * B + B') * Q / N

section Moments

variable {T : Type*} [MeasurableSpace T] {ν : Measure T} {Sθ : T → ℝ}

/-- If `E S e^{4S} < ∞` then `E e^{4S} < ∞`, for a measurable `S ≥ 0`. -/
theorem integrable_exp_four_mul (hSm : Measurable Sθ) (hS0 : ∀ t, 0 ≤ Sθ t)
    [IsFiniteMeasure ν] (hU : Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν) :
    Integrable (fun t => exp (4 * Sθ t)) ν := by
  refine (hU.add (integrable_const (exp 4))).mono'
    (measurable_exp.comp (hSm.const_mul 4)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), Pi.add_apply]
  rcases le_total 1 (Sθ t) with h | h
  · have := mul_le_mul_of_nonneg_right h (exp_pos (4 * Sθ t)).le
    linarith [exp_pos 4]
  · have : exp (4 * Sθ t) ≤ exp 4 := exp_le_exp.2 (by linarith)
    linarith [mul_nonneg (hS0 t) (exp_pos (4 * Sθ t)).le]

/-- `V = E e^{4S} ≥ 1` for `S ≥ 0`. -/
theorem one_le_integral_exp_four_mul (hS0 : ∀ t, 0 ≤ Sθ t) [IsProbabilityMeasure ν]
    (hV : Integrable (fun t => exp (4 * Sθ t)) ν) : 1 ≤ ∫ t, exp (4 * Sθ t) ∂ν := by
  have h := integral_mono (integrable_const (1 : ℝ)) hV fun t => one_le_exp (by linarith [hS0 t])
  simpa using h

/-- `V ≤ 1 + 4 U`, where `V = E e^{4S}` and `U = E S e^{4S}` (from `e^x ≤ 1 + x e^x`). -/
theorem integral_exp_four_mul_le [IsProbabilityMeasure ν]
    (hV : Integrable (fun t => exp (4 * Sθ t)) ν)
    (hU : Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν) :
    ∫ t, exp (4 * Sθ t) ∂ν ≤ 1 + 4 * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν := by
  have h := integral_mono hV ((integrable_const 1).add (hU.const_mul 4)) fun t => by
    have := Real.exp_sub_exp_le_exp_mul_sub (4 * Sθ t) 0
    simp only [exp_zero, sub_zero] at this
    simp only [Pi.add_apply]
    linarith
  simp only [Pi.add_apply] at h
  rwa [integral_add (integrable_const 1) (hU.const_mul 4), integral_const_mul,
    integral_const, probReal_univ, one_smul] at h

end Moments

section Integrability

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ]

omit [MeasurableSpace T] in
/-- A bounded function times the replica Boltzmann factor is integrable for any finite measure:
the energy of a fixed disorder is bounded. -/
theorem integrable_mul_exp_sum_dilutedEnergy (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθm : ∀ t, Measurable (θ t)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] {G : α → ℝ}
    {y : α → ι → κ → X} (hG : AEStronglyMeasurable G μ) (hy : Measurable y) {M : ℝ}
    (hGb : ∀ x, |G x| ≤ M) :
    Integrable (fun x => G x * exp (∑ l, dilutedEnergy p θ r t fun j => y x j l)) μ := by
  set s := ∑ I, ∑ k ∈ range (r I), Sθ (t I k)
  refine (integrable_const (M * exp (Fintype.card κ * s))).mono'
    (hG.mul ((measurable_exp_sum_dilutedEnergy p hθm r t).comp hy).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  refine mul_le_mul (hGb x) (exp_le_exp.2 ?_) (exp_pos _).le ((abs_nonneg _).trans (hGb x))
  exact (sum_le_sum fun l _ => le_of_abs_le (abs_dilutedEnergy_le p θ r t hθ univ _)).trans
    (by simp [s])

omit [MeasurableSpace T] in
/-- **The crude bound (6.23).** If `|f'| ≤ Q f` with `f ≥ 0` bounded, then `|⟨f'⟩ / ⟨f⟩| ≤ Q` for
every disorder. -/
theorem abs_gibbs_ratio_le (p : ℕ) {θ : T → (Fin p → X) → ℝ} (hθm : ∀ t, Measurable (θ t))
    {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t) (μ : Measure (ι → κ → X)) [IsFiniteMeasure μ]
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    {f f' : (ι → κ → X) → ℝ} {Q M : ℝ} (hQ : 0 ≤ Q) (hfm : Measurable f)
    (hfb : ∀ σ, |f σ| ≤ M) (hf' : ∀ σ, |f' σ| ≤ Q * f σ) :
    |(∫ σ, f' σ * exp (∑ l, dilutedEnergy p θ r t fun j => σ j l) ∂μ) /
      ∫ σ, f σ * exp (∑ l, dilutedEnergy p θ r t fun j => σ j l) ∂μ| ≤ Q := by
  refine abs_integral_div_integral_le hQ (integrable_mul_exp_sum_dilutedEnergy p hθm hθ _ _ μ
    hfm.aestronglyMeasurable measurable_id hfb) fun σ => ?_
  rw [abs_mul, abs_of_pos (exp_pos _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf' σ) (exp_pos _).le

/-- The ratio `|⟨f'⟩ / ⟨f⟩|` is an integrable function of the disorder, bounded by `Q`. -/
theorem integrable_abs_gibbs_ratio (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (P : Measure ({I : Finset ι // I.card = p} → ℕ × (ℕ → T))) [IsFiniteMeasure P]
    (μ : Measure (ι → κ → X)) [IsFiniteMeasure μ] {f f' : (ι → κ → X) → ℝ} {Q M : ℝ}
    (hQ : 0 ≤ Q) (hfm : Measurable f) (hf'm : Measurable f') (hfb : ∀ σ, |f σ| ≤ M)
    (hf' : ∀ σ, |f' σ| ≤ Q * f σ) :
    Integrable (fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      |(∫ σ, f' σ * exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
          fun j => σ j l) ∂μ) /
        ∫ σ, f σ * exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
          fun j => σ j l) ∂μ|) P :=
  (integrable_const Q).mono' ((continuous_abs.measurable.comp
    ((measurable_integral_mul_exp_dilutedEnergy p hθm hf'm μ).div
      (measurable_integral_mul_exp_dilutedEnergy p hθm hfm μ))).aestronglyMeasurable)
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_abs]
      exact abs_gibbs_ratio_le p (fun t => hθm.comp measurable_prodMk_left) hθ μ _ _ hQ hfm hfb
        hf')

/-- **The crude bound (6.23) in expectation:** `E |⟨f'⟩ / ⟨f⟩| ≤ Q`. -/
theorem integral_abs_gibbs_ratio_le (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (P : Measure ({I : Finset ι // I.card = p} → ℕ × (ℕ → T))) [IsProbabilityMeasure P]
    (μ : Measure (ι → κ → X)) [IsFiniteMeasure μ] {f f' : (ι → κ → X) → ℝ} {Q M : ℝ}
    (hQ : 0 ≤ Q) (hfm : Measurable f) (hfb : ∀ σ, |f σ| ≤ M) (hf' : ∀ σ, |f' σ| ≤ Q * f σ) :
    ∫ ω, |(∫ σ, f' σ * exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
          fun j => σ j l) ∂μ) /
        ∫ σ, f σ * exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
          fun j => σ j l) ∂μ| ∂P ≤ Q :=
  (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const Q)
    (ae_of_all _ fun ω => abs_gibbs_ratio_le p (fun t => hθm.comp measurable_prodMk_left) hθ μ _ _
      hQ hfm hfb hf')).trans (by simp)

end Integrability

section Cavity

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ]

omit [MeasurableSpace T] in
/-- **The cavity identity for a glued disorder.** Glue a disorder `ω₀` of the clauses avoiding `A`
and a disorder `ω₁` of the clauses meeting `A`. The Gibbs integral of `g` is the Gibbs integral, for
the cavity system with disorder `ω₀`, of the cavity average of `g ℰ`, where `ℰ` only depends on
`ω₁` (the parameters of the clauses avoiding `A`, which carry no term of `ℰ`, are replaced by
any `t₀`). -/
theorem integral_mul_exp_dilutedEnergy_glue_eq_cavity (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθm : ∀ t, Measurable (θ t)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (η : Measure X) [IsProbabilityMeasure η] (A : Finset ι) (t₀ : ℕ → T)
    (ω₀ : {J : Finset {j // j ∉ A} // J.card = p} → ℕ × (ℕ → T))
    (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A} → ℕ × (ℕ → T))
    {g : (ι → κ → X) → ℝ} {Mg : ℝ} (hgm : Measurable g) (hgb : ∀ σ, |g σ| ≤ Mg) :
    ∫ σ, g σ * exp (∑ l, dilutedEnergy p θ
        (fun I => ((fun I => if h : Disjoint I.1 A then
          ω₀ ((restrictClauseEquiv p A).symm ⟨I, h⟩) else ω₁ ⟨I, h⟩) I).1)
        (fun I => ((fun I => if h : Disjoint I.1 A then
          ω₀ ((restrictClauseEquiv p A).symm ⟨I, h⟩) else ω₁ ⟨I, h⟩) I).2)
        fun j => σ j l) ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => η) =
    ∫ ρ, (∫ τ, g ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm
          (ρ, τ)) * exp (∑ l, dilutedEnergy p θ
            (fun I => if h : Disjoint I.1 A then 0 else (ω₁ ⟨I, h⟩).1)
            (fun I => if h : Disjoint I.1 A then t₀ else (ω₁ ⟨I, h⟩).2) fun j =>
              (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm
                (ρ, τ) j l)
          ∂Measure.pi fun _ : {j // ¬ j ∉ A} => Measure.pi fun _ : κ => η) *
        exp (∑ l, dilutedEnergy p θ (fun J => (ω₀ J).1) (fun J => (ω₀ J).2) fun j => ρ j l)
        ∂Measure.pi fun _ : {j // j ∉ A} => Measure.pi fun _ : κ => η := by
  set ω := fun I : {I : Finset ι // I.card = p} => if h : Disjoint I.1 A then
    ω₀ ((restrictClauseEquiv p A).symm ⟨I, h⟩) else ω₁ ⟨I, h⟩
  have hr : (fun I => (ω I).1) ∘ restrictClause A = fun J => (ω₀ J).1 :=
    funext fun J => congrArg Prod.fst (dite_disjoint_restrictClause p A ω₀ ω₁ J)
  have ht : (fun I => (ω I).2) ∘ restrictClause A = fun J => (ω₀ J).2 :=
    funext fun J => congrArg Prod.snd (dite_disjoint_restrictClause p A ω₀ ω₁ J)
  have hE : ∀ y : ι → X, dilutedEnergy p θ (fun I => if Disjoint I.1 A then 0 else (ω I).1)
      (fun I => (ω I).2) y = dilutedEnergy p θ
        (fun I => if h : Disjoint I.1 A then 0 else (ω₁ ⟨I, h⟩).1)
        (fun I => if h : Disjoint I.1 A then t₀ else (ω₁ ⟨I, h⟩).2) y := fun y => by
    have hr' : (fun I => if Disjoint I.1 A then 0 else (ω I).1) =
        fun I => if h : Disjoint I.1 A then 0 else (ω₁ ⟨I, h⟩).1 := by
      funext I; by_cases h : Disjoint I.1 A <;> simp [ω, h]
    rw [hr']
    refine dilutedEnergy_congr_param p θ _ (fun I k hk => ?_) _
    by_cases h : Disjoint I.1 A
    · simp [h] at hk
    · simp [ω, h]
  rw [integral_mul_exp_dilutedEnergy_eq_cavity p θ _ _ A η
    (integrable_mul_exp_sum_dilutedEnergy p hθm hθ _ _ _ hgm.aestronglyMeasurable
      measurable_id hgb), hr, ht]
  simp_rw [hE]

/-- **The cavity form (6.22) of `E |⟨f'⟩ / ⟨f⟩|`.** Removing a set `A` of sites, the expectation
over the disorder splits into the expectation over the clauses meeting `A` (outer) and over the
clauses of the remaining sites (inner); the ratio of Gibbs integrals becomes a ratio of Gibbs
integrals of the cavity system of the cavity averages `Av (f' ℰ)` and `Av (f ℰ)`. The parameters
of the clauses avoiding `A` are irrelevant in `ℰ` and are replaced by any `t₀`. -/
theorem integral_abs_gibbs_ratio_eq_cavity (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (ν : Measure T) [IsProbabilityMeasure ν] (η : Measure X) [IsProbabilityMeasure η]
    (lam : ℝ≥0) (A : Finset ι) (t₀ : ℕ → T) {f f' : (ι → κ → X) → ℝ} {Q M : ℝ} (hQ : 0 ≤ Q)
    (hfm : Measurable f) (hf'm : Measurable f') (hfb : ∀ σ, |f σ| ≤ M)
    (hf' : ∀ σ, |f' σ| ≤ Q * f σ) :
    ∫ ω, |(∫ σ, f' σ * exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
          fun j => σ j l) ∂Measure.pi fun _ : ι => Measure.pi fun _ : κ => η) /
        ∫ σ, f σ * exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
          fun j => σ j l) ∂Measure.pi fun _ : ι => Measure.pi fun _ : κ => η|
      ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) =
    ∫ ω₁, ∫ ω₀,
      |(∫ ρ, (∫ τ, f' ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm
            (ρ, τ)) * exp (∑ l, dilutedEnergy p θ
              (fun I => if h : Disjoint I.1 A then 0 else (ω₁ ⟨I, h⟩).1)
              (fun I => if h : Disjoint I.1 A then t₀ else (ω₁ ⟨I, h⟩).2) fun j =>
                (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm
                  (ρ, τ) j l)
            ∂Measure.pi fun _ : {j // ¬ j ∉ A} => Measure.pi fun _ : κ => η) *
          exp (∑ l, dilutedEnergy p θ (fun J => (ω₀ J).1) (fun J => (ω₀ J).2) fun j => ρ j l)
          ∂Measure.pi fun _ : {j // j ∉ A} => Measure.pi fun _ : κ => η) /
        ∫ ρ, (∫ τ, f ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm
            (ρ, τ)) * exp (∑ l, dilutedEnergy p θ
              (fun I => if h : Disjoint I.1 A then 0 else (ω₁ ⟨I, h⟩).1)
              (fun I => if h : Disjoint I.1 A then t₀ else (ω₁ ⟨I, h⟩).2) fun j =>
                (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)).symm
                  (ρ, τ) j l)
            ∂Measure.pi fun _ : {j // ¬ j ∉ A} => Measure.pi fun _ : κ => η) *
          exp (∑ l, dilutedEnergy p θ (fun J => (ω₀ J).1) (fun J => (ω₀ J).2) fun j => ρ j l)
          ∂Measure.pi fun _ : {j // j ∉ A} => Measure.pi fun _ : κ => η|
      ∂Measure.pi (fun _ : {J : Finset {j // j ∉ A} // J.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))
      ∂Measure.pi (fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) := by
  have hθm' : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  have hf'b : ∀ σ, |f' σ| ≤ Q * M := fun σ =>
    (hf' σ).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hfb σ)) hQ)
  set μ := Measure.pi fun _ : ι => Measure.pi fun _ : κ => η
  have hint := integrable_abs_gibbs_ratio p hθm hθ (Measure.pi fun _ =>
    (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) μ hQ hfm hf'm hfb hf'
  rw [integral_pi_clause_eq_integral_integral p A _ hint]
  refine integral_congr_ae (ae_of_all _ fun ω₁ => integral_congr_ae (ae_of_all _ fun ω₀ => ?_))
  simp only
  rw [integral_mul_exp_dilutedEnergy_glue_eq_cavity p hθm' hθ η A t₀ ω₀ ω₁ hf'm hf'b,
    integral_mul_exp_dilutedEnergy_glue_eq_cavity p hθm' hθ η A t₀ ω₀ ω₁ hfm hfb]

end Cavity

section Combinatorics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A clause through `i` contains `p - 1` other sites, so summing over the sites `v ≠ i` the
weights of the clauses through `v` counts each clause through `i` exactly `p - 1` times. -/
theorem sum_sum_filter_mem_clause_le (p : ℕ) (i : ι) {x : {I : Finset ι // I.card = p} → ℝ}
    (hx : ∀ I, x I ≠ 0 → i ∈ I.1) :
    ∑ v : {j // j ∉ ({i} : Finset ι)}, ∑ I with v.1 ∈ I.1, x I ≤ (p - 1 : ℕ) * ∑ I, x I := by
  rw [sum_comm' (t' := univ) (s' := fun I => {v : {j // j ∉ ({i} : Finset ι)} | v.1 ∈ I.1})
    (by intro v I; simp), mul_sum]
  refine sum_le_sum fun I _ => ?_
  rw [sum_const, nsmul_eq_mul]
  by_cases h : x I = 0
  · simp [h]
  have hcard : #{v : {j // j ∉ ({i} : Finset ι)} | v.1 ∈ I.1} = p - 1 := by
    rw [← card_map (Function.Embedding.subtype _)]
    have hmap : ({v : {j // j ∉ ({i} : Finset ι)} | v.1 ∈ I.1} : Finset _).map
        (Function.Embedding.subtype _) = I.1.erase i := by
      ext j; simp [and_comm]
    rw [hmap, card_erase_of_mem (hx I h), I.2]
  rw [hcard]

end Combinatorics

section Induction

/-- **Proposition 6.2.6 on the good event.** Remove the site `i`, and let the cavity energy (counts
`rc`, parameters `tc`) consist of clauses through `i` that avoid the other sites of `K` (the
complement of Talagrand's rare event `Ω`). If Property `C` holds for the systems of `N - 1` sites,
then `E₋ |⟨Av f' ℰ⟩₋ / ⟨Av f ℰ⟩₋| ≤ 2 Q (p - 1) ((k + (p - 1) r) B + B*) e^{4S} S / (N - 1)`,
where `r` is the number of cavity terms and `S` the sum of their bounds. Two terms may share a
site: the book's second rare event `Ω₂` is not needed, because Lemma 6.2.5 bounds the effect of a
swap at `v` by the bounds of all the terms through `v`. -/
theorem integral_abs_cavity_ratio_le_of_propertyC (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (ν : Measure T) [IsProbabilityMeasure ν] (η : Measure X) [IsProbabilityMeasure η]
    {γ₀ B B' : ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B') {ι : Type u} [Fintype ι] [LinearOrder ι]
    {κ : Type v} [Fintype κ] [DecidableEq κ]
    (hC : DilutedPropertyC.{u, v} p θ ν η (Fintype.card ι - 1) γ₀ B B')
    (lam : ℝ≥0) (hlam : (lam : ℝ) * (Fintype.card ι - 1 - 1).choose (p - 1) ≤ γ₀)
    (K : Finset ι) (i : ι) (a b : κ) {f f' : (ι → κ → X) → ℝ} {Q M : ℝ} (hQ : 0 ≤ Q)
    (hfm : Measurable f) (hfb : ∀ σ, f σ ≤ M) (hf0 : ∀ σ, 0 ≤ f σ) (hf'm : Measurable f')
    (hfK : ∀ σ σ', (∀ j ∈ K, σ j = σ' j) → f σ = f σ')
    (hf'K : ∀ σ σ', (∀ j ∈ K, σ j = σ' j) → f' σ = f' σ')
    (hf'i : ∀ σ, f' (Function.update σ i (σ i ∘ Equiv.swap a b)) = -f' σ)
    (hf' : ∀ σ, |f' σ| ≤ Q * f σ)
    (rc : {I : Finset ι // I.card = p} → ℕ) (tc : {I : Finset ι // I.card = p} → ℕ → T)
    (hrc : ∀ I, rc I ≠ 0 → i ∈ I.1 ∧ Disjoint (I.1.erase i) K) :
    ∫ ω₀, |(∫ ρ, (∫ τ, f' ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X)
            (· ∉ ({i} : Finset ι))).symm (ρ, τ)) * exp (∑ l, dilutedEnergy p θ rc tc fun j =>
              (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X)
                (· ∉ ({i} : Finset ι))).symm (ρ, τ) j l)
            ∂Measure.pi fun _ : {j // ¬ j ∉ ({i} : Finset ι)} => Measure.pi fun _ : κ => η) *
          exp (∑ l, dilutedEnergy p θ (fun J => (ω₀ J).1) (fun J => (ω₀ J).2) fun j => ρ j l)
          ∂Measure.pi fun _ : {j // j ∉ ({i} : Finset ι)} => Measure.pi fun _ : κ => η) /
        ∫ ρ, (∫ τ, f ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X)
            (· ∉ ({i} : Finset ι))).symm (ρ, τ)) * exp (∑ l, dilutedEnergy p θ rc tc fun j =>
              (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X)
                (· ∉ ({i} : Finset ι))).symm (ρ, τ) j l)
            ∂Measure.pi fun _ : {j // ¬ j ∉ ({i} : Finset ι)} => Measure.pi fun _ : κ => η) *
          exp (∑ l, dilutedEnergy p θ (fun J => (ω₀ J).1) (fun J => (ω₀ J).2) fun j => ρ j l)
          ∂Measure.pi fun _ : {j // j ∉ ({i} : Finset ι)} => Measure.pi fun _ : κ => η|
      ∂Measure.pi (fun _ : {J : Finset {j // j ∉ ({i} : Finset ι)} // J.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
      2 * Q * (p - 1 : ℕ) / (Fintype.card ι - 1 : ℕ) *
        ((K.card + (p - 1 : ℕ) * ∑ I, (rc I : ℝ)) * B + B') *
        exp (4 * ∑ I, ∑ k ∈ range (rc I), Sθ (tc I k)) * ∑ I, ∑ k ∈ range (rc I), Sθ (tc I k) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure η
  have hθm' : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => Classical.arbitrary X)
  set A : Finset ι := {i}
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X) (· ∉ A)
  set μτ := Measure.pi fun _ : {j // ¬ j ∉ A} => Measure.pi fun _ : κ => η
  set μρ := Measure.pi fun _ : {j // j ∉ A} => Measure.pi fun _ : κ => η
  set P := Measure.pi (fun _ : {J : Finset {j // j ∉ A} // J.card = p} =>
    (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))
  set s := ∑ I, ∑ k ∈ range (rc I), Sθ (tc I k)
  have hs0 : 0 ≤ s := sum_nonneg fun I _ => sum_nonneg fun k _ => hS0 _
  set Ec : (ι → κ → X) → ℝ := fun σ => exp (∑ l, dilutedEnergy p θ rc tc fun j => σ j l)
  have hEcm : Measurable Ec := measurable_exp_sum_dilutedEnergy p hθm' rc tc
  have hEc0 : ∀ σ, 0 < Ec σ := fun σ => exp_pos _
  have hEcb : ∀ σ, Ec σ ≤ exp (Fintype.card κ * s) := fun σ => exp_le_exp.2 <|
    (sum_le_sum fun l _ => le_of_abs_le (abs_dilutedEnergy_le p θ rc tc hθ univ _)).trans
      (by simp [s])
  have he : Measurable fun z : ({j // j ∉ A} → κ → X) × ({j // ¬ j ∉ A} → κ → X) => e.symm z :=
    e.symm.measurable
  -- the cavity averages `Av (f' ℰ)` and `Av (f ℰ)`
  set F' : ({j // j ∉ A} → κ → X) → ℝ := fun ρ => ∫ τ, f' (e.symm (ρ, τ)) * Ec (e.symm (ρ, τ)) ∂μτ
  set F : ({j // j ∉ A} → κ → X) → ℝ := fun ρ => ∫ τ, f (e.symm (ρ, τ)) * Ec (e.symm (ρ, τ)) ∂μτ
  have hFm : Measurable F := (StronglyMeasurable.integral_prod_right'
    (f := fun z => f (e.symm z) * Ec (e.symm z)) ((hfm.comp he).mul
      (hEcm.comp he)).stronglyMeasurable).measurable
  have hF'm : Measurable F' := (StronglyMeasurable.integral_prod_right'
    (f := fun z => f' (e.symm z) * Ec (e.symm z)) ((hf'm.comp he).mul
      (hEcm.comp he)).stronglyMeasurable).measurable
  have hF0 : ∀ ρ, 0 ≤ F ρ := fun ρ => integral_nonneg fun τ => mul_nonneg (hf0 _) (hEc0 _).le
  have hFb : ∀ ρ, F ρ ≤ M * exp (Fintype.card κ * s) := fun ρ => by
    refine (integral_mono_of_nonneg (ae_of_all _ fun τ => mul_nonneg (hf0 _) (hEc0 _).le)
      (integrable_const (M * exp (Fintype.card κ * s))) (ae_of_all _ fun τ => ?_)).trans
      (by simp)
    exact mul_le_mul (hfb _) (hEcb _) (hEc0 _).le ((hf0 (e.symm (ρ, τ))).trans (hfb _))
  have hfτ : ∀ ρ, Integrable (fun τ => f (e.symm (ρ, τ))) μτ := fun ρ =>
    (integrable_const M).mono' (hfm.comp (he.comp measurable_prodMk_left)).aestronglyMeasurable
      (ae_of_all _ fun τ => by rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _)]; exact hfb _)
  -- the sites of the cavity clauses, other than `i`
  set J : Finset {j // j ∉ A} := {j | ∃ I, rc I ≠ 0 ∧ j.1 ∈ I.1}
  set K' : Finset {j // j ∉ A} := {j | j.1 ∈ K}
  have hJK : ∀ j ∈ J, j.1 ∉ K := fun j hj hjK => by
    obtain ⟨I, hI, hjI⟩ := (mem_filter.1 hj).2
    exact disjoint_left.1 (hrc I hI).2 (mem_erase.2 ⟨fun h => j.2 (by simp [A, h]), hjI⟩) hjK
  have hf'J : ∀ S ⊆ J, ∀ σ, f' ((S.map (Function.Embedding.subtype _)).piecewise
      (fun j => σ j ∘ Equiv.swap a b) σ) = f' σ := fun S hS σ =>
    hf'K _ _ fun j hj => Finset.piecewise_eq_of_notMem _ _ _ fun hjS => by
      obtain ⟨x, hx, rfl⟩ := mem_map.1 hjS
      exact hJK x (hS hx) hj
  have hact : ∀ I, rc I ≠ 0 → I.1 ⊆ J.map (Function.Embedding.subtype _) ∪ A := fun I hI j hj => by
    by_cases hji : j ∈ A
    · exact mem_union_right _ hji
    · exact mem_union_left _ (mem_map.2 ⟨⟨j, hji⟩, mem_filter.2 ⟨mem_univ _, I, hI, hj⟩, rfl⟩)
  -- Lemma 6.2.4 and the decomposition (6.31)
  have hanti : ∀ ρ, F' (J.piecewise (fun j => ρ j ∘ Equiv.swap a b) ρ) = -F' ρ := fun ρ =>
    integral_mul_exp_dilutedEnergy_piecewise_swap_eq_neg p θ rc tc A η J a b (hf'J J subset_rfl)
      (fun σ => by rw [Finset.piecewise_singleton]; exact hf'i σ) hact ρ
  obtain ⟨Fv, hFv⟩ : ∃ Fv : {j // j ∉ A} → ({j // j ∉ A} → κ → X) → ℝ, ∀ v ρ, Fv v ρ =
      F' ({x ∈ J | x < v}.piecewise (fun j => ρ j ∘ Equiv.swap a b) ρ) -
        F' ({x ∈ J | x ≤ v}.piecewise (fun j => ρ j ∘ Equiv.swap a b) ρ) :=
    ⟨_, fun _ _ => rfl⟩
  have hdec : ∀ ρ, F' ρ = (∑ v ∈ J, Fv v ρ) / 2 := fun ρ => by
    rw [eq_sum_piecewise_swap_sub_div_two (J := J) a b (F := F') hanti ρ]
    simp only [hFv]
  have hFvm : ∀ v, Measurable (Fv v) := fun v => by
    rw [show Fv v = _ from funext (hFv v)]
    exact (hF'm.comp (measurable_piecewise_swap _ _ _)).sub
      (hF'm.comp (measurable_piecewise_swap _ _ _))
  -- Lemma 6.2.5: the increments are bounded by `Q_v F`
  obtain ⟨Sv, hSv⟩ : ∃ Sv : {j // j ∉ A} → ℝ, ∀ v,
      Sv v = ∑ I with v.1 ∈ I.1, ∑ k ∈ range (rc I), Sθ (tc I k) := ⟨_, fun _ => rfl⟩
  have hSv0 : ∀ v, 0 ≤ Sv v := fun v => by
    rw [hSv]; exact sum_nonneg fun I _ => sum_nonneg fun k _ => hS0 _
  have hQv0 : ∀ v, 0 ≤ 4 * Q * Sv v * exp (4 * s) := fun v => by
    have := hSv0 v; positivity
  have hFvb : ∀ v ∈ J, ∀ ρ, |Fv v ρ| ≤ 4 * Q * Sv v * exp (4 * s) * F ρ := fun v hv ρ => by
    have hins : insert v {x ∈ J | x < v} = {x ∈ J | x ≤ v} := by
      ext x; simp only [mem_filter, mem_insert]
      constructor
      · rintro (rfl | ⟨hx, hxv⟩); exacts [⟨hv, le_rfl⟩, ⟨hx, hxv.le⟩]
      · rintro ⟨hx, hxv⟩; exact hxv.eq_or_lt.imp id fun h => ⟨hx, h⟩
    have h := abs_integral_mul_exp_dilutedEnergy_piecewise_swap_sub_le p hθm' rc tc hθ A η
      (S := {x ∈ J | x < v}) (j := v) (by simp) a b hf'm hfm hf'
      (hf'J _ (filter_subset _ _)) (hf'J _ (by rw [hins]; exact filter_subset _ _)) ρ (hfτ ρ)
    rw [hins] at h
    rw [hFv, hSv]
    exact h
  -- the functions depend only on the sites of `K' ∪ J`
  have hglue : ∀ ρ ρ' τ, (∀ j ∈ K' ∪ J, ρ j = ρ' j) → ∀ j : ι,
      (j ∈ K ∨ ∃ I, rc I ≠ 0 ∧ j ∈ I.1) → e.symm (ρ, τ) j = e.symm (ρ', τ) j := by
    intro ρ ρ' τ hρ j hj
    by_cases hjA : j ∉ A
    · rw [piEquivPiSubtypeProd_symm_comp_val (α := fun _ : ι => κ → X) _ ρ τ ⟨j, hjA⟩,
        piEquivPiSubtypeProd_symm_comp_val (α := fun _ : ι => κ → X) _ ρ' τ ⟨j, hjA⟩]
      refine hρ _ ?_
      rcases hj with hjK | ⟨I, hI, hjI⟩
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hjK⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, I, hI, hjI⟩)
    · simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, not_not.1 hjA]
  have hEcK : ∀ ρ ρ' τ, (∀ j ∈ K' ∪ J, ρ j = ρ' j) → Ec (e.symm (ρ, τ)) = Ec (e.symm (ρ', τ)) :=
    fun ρ ρ' τ hρ => by
      simp only [Ec]
      congr 2
      funext l
      exact dilutedEnergy_congr_spin p θ rc tc fun I hI j hj =>
        congrFun (hglue ρ ρ' τ hρ j (Or.inr ⟨I, hI, hj⟩)) l
  have hF'K : ∀ ρ ρ', (∀ j ∈ K' ∪ J, ρ j = ρ' j) → F' ρ = F' ρ' := fun ρ ρ' hρ =>
    integral_congr_ae (ae_of_all _ fun τ => by
      simp only
      rw [hf'K _ _ fun j hj => hglue ρ ρ' τ hρ j (Or.inl hj), hEcK ρ ρ' τ hρ])
  have hFK : ∀ ρ ρ', (∀ j ∈ K' ∪ J, ρ j = ρ' j) → F ρ = F ρ' := fun ρ ρ' hρ =>
    integral_congr_ae (ae_of_all _ fun τ => by
      simp only
      rw [hfK _ _ fun j hj => hglue ρ ρ' τ hρ j (Or.inl hj), hEcK ρ ρ' τ hρ])
  have hpw : ∀ (S : Finset {j // j ∉ A}) (ρ ρ' : {j // j ∉ A} → κ → X),
      (∀ j ∈ K' ∪ J, ρ j = ρ' j) → ∀ j ∈ K' ∪ J,
      S.piecewise (fun j => ρ j ∘ Equiv.swap a b) ρ j =
        S.piecewise (fun j => ρ' j ∘ Equiv.swap a b) ρ' j := fun S ρ ρ' hρ j hj => by
    by_cases hjS : j ∈ S
    · simp [Finset.piecewise_eq_of_mem _ _ _ hjS, hρ j hj]
    · simp [Finset.piecewise_eq_of_notMem _ _ _ hjS, hρ j hj]
  have hFvK : ∀ v ρ ρ', (∀ j ∈ K' ∪ J, ρ j = ρ' j) → Fv v ρ = Fv v ρ' := fun v ρ ρ' hρ => by
    rw [hFv, hFv, hF'K _ _ (hpw _ ρ ρ' hρ), hF'K _ _ (hpw _ ρ ρ' hρ)]
  have hFvanti : ∀ v ∈ J, ∀ ρ, Fv v (Function.update ρ v (ρ v ∘ Equiv.swap a b)) = -Fv v ρ :=
    fun v hv ρ => by
      simp only [hFv]
      exact piecewise_swap_filter_sub_update hv a b F' ρ
  -- Gibbs integrals of the cavity system
  obtain ⟨w, hw⟩ : ∃ w : ({J : Finset {j // j ∉ A} // J.card = p} → ℕ × (ℕ → T)) →
      ({j // j ∉ A} → κ → X) → ℝ, ∀ ω₀ ρ,
      w ω₀ ρ = exp (∑ l, dilutedEnergy p θ (fun J => (ω₀ J).1) (fun J => (ω₀ J).2)
        fun j => ρ j l) := ⟨_, fun _ _ => rfl⟩
  simp only [← hw]
  have hwint : ∀ ω₀ {g : ({j // j ∉ A} → κ → X) → ℝ} {Mg : ℝ}, Measurable g →
      (∀ ρ, |g ρ| ≤ Mg) → Integrable (fun ρ => g ρ * w ω₀ ρ) μρ := fun ω₀ g Mg hg hgb => by
    simp only [hw]
    exact integrable_mul_exp_sum_dilutedEnergy p hθm' hθ _ _ μρ hg.aestronglyMeasurable
      measurable_id hgb
  have hFabs : ∀ ρ, |F ρ| ≤ M * exp (Fintype.card κ * s) := fun ρ => by
    rw [abs_of_nonneg (hF0 ρ)]; exact hFb ρ
  have hFvabs : ∀ v ∈ J, ∀ ρ, |Fv v ρ| ≤ 4 * Q * Sv v * exp (4 * s) *
      (M * exp (Fintype.card κ * s)) := fun v hv ρ =>
    (hFvb v hv ρ).trans (mul_le_mul_of_nonneg_left (hFb ρ) (hQv0 v))
  have hgm : ∀ {g : ({j // j ∉ A} → κ → X) → ℝ}, Measurable g →
      Measurable fun ω₀ => ∫ ρ, g ρ * w ω₀ ρ ∂μρ := fun {g} hg => by
    simp only [hw]; exact measurable_integral_mul_exp_dilutedEnergy p hθm hg μρ
  -- each ratio is bounded, hence integrable in the disorder
  have hratio : ∀ v ∈ J, ∀ ω₀, |(∫ ρ, Fv v ρ * w ω₀ ρ ∂μρ) / ∫ ρ, F ρ * w ω₀ ρ ∂μρ| ≤
      4 * Q * Sv v * exp (4 * s) := fun v hv ω₀ =>
    abs_integral_div_integral_le (hQv0 v) (hwint ω₀ hFm hFabs) fun ρ => by
      have hw0 : 0 < w ω₀ ρ := by rw [hw]; exact exp_pos _
      rw [abs_mul, abs_of_pos hw0, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hFvb v hv ρ) hw0.le
  have hratioint : ∀ v ∈ J, Integrable (fun ω₀ =>
      |(∫ ρ, Fv v ρ * w ω₀ ρ ∂μρ) / ∫ ρ, F ρ * w ω₀ ρ ∂μρ|) P := fun v hv =>
    (integrable_const (4 * Q * Sv v * exp (4 * s))).mono'
      (continuous_abs.measurable.comp ((hgm (hFvm v)).div (hgm hFm))).aestronglyMeasurable
      (ae_of_all _ fun ω₀ => by rw [Real.norm_eq_abs, abs_abs]; exact hratio v hv ω₀)
  -- the decomposition of `⟨Av f' ℰ⟩₋`
  have hsplit : ∀ ω₀, |(∫ ρ, F' ρ * w ω₀ ρ ∂μρ) / ∫ ρ, F ρ * w ω₀ ρ ∂μρ| ≤
      (∑ v ∈ J, |(∫ ρ, Fv v ρ * w ω₀ ρ ∂μρ) / ∫ ρ, F ρ * w ω₀ ρ ∂μρ|) / 2 := fun ω₀ => by
    have h : ∫ ρ, F' ρ * w ω₀ ρ ∂μρ = (∑ v ∈ J, ∫ ρ, Fv v ρ * w ω₀ ρ ∂μρ) / 2 := by
      simp_rw [hdec, div_mul_eq_mul_div, sum_mul]
      rw [integral_div, integral_finsetSum _ fun v hv => hwint ω₀ (hFvm v) (hFvabs v hv)]
    rw [h, div_right_comm, sum_div, abs_div, abs_two]
    gcongr
    exact abs_sum_le_sum_abs _ _
  -- Property `C` for the cavity system
  have hcard : Fintype.card {j // j ∉ A} = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, card_singleton]
  have hIH : ∀ v ∈ J, ∫ ω₀, |(∫ ρ, Fv v ρ * w ω₀ ρ ∂μρ) / ∫ ρ, F ρ * w ω₀ ρ ∂μρ| ∂P ≤
      ((K' ∪ J).card * B + B') * (4 * Q * Sv v * exp (4 * s)) / (Fintype.card ι - 1 : ℕ) :=
    fun v hv => by
      have h := hC {j // j ∉ A} hcard κ lam hlam (K' ∪ J) v a b (hQv0 v) hFm ⟨_, hFb⟩ hF0
        (hFvm v) hFK (hFvK v) (fun ρ => by convert hFvanti v hv ρ) (hFvb v hv)
      simp only [← hw] at h
      exact h
  -- counting
  have hsumS : ∑ v ∈ J, Sv v ≤ (p - 1 : ℕ) * s := by
    refine (sum_le_univ_sum_of_nonneg fun v => hSv0 v).trans ?_
    simp only [hSv]
    refine sum_sum_filter_mem_clause_le p i fun I hI => (hrc I fun h => hI ?_).1
    simp [h]
  have hcardJ : (J.card : ℝ) ≤ (p - 1 : ℕ) * ∑ I, (rc I : ℝ) := by
    refine le_trans ?_ (sum_sum_filter_mem_clause_le p i (x := fun I => (rc I : ℝ))
      fun I hI => (hrc I fun h => hI (by simp [h])).1)
    rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine (sum_le_sum fun v hv => ?_).trans (sum_le_univ_sum_of_nonneg fun v =>
      sum_nonneg fun I _ => Nat.cast_nonneg _)
    obtain ⟨I, hI, hvI⟩ := (mem_filter.1 hv).2
    exact le_trans (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hI)
      (single_le_sum (f := fun I => (rc I : ℝ)) (fun I _ => Nat.cast_nonneg _)
        (mem_filter.2 ⟨mem_univ I, hvI⟩))
  have hcardK' : K'.card ≤ K.card := by
    rw [← card_map (Function.Embedding.subtype _)]
    refine card_le_card fun j hj => ?_
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hj
    exact (mem_filter.1 hx).2
  have hcardKJ : ((K' ∪ J).card : ℝ) ≤ K.card + (p - 1 : ℕ) * ∑ I, (rc I : ℝ) := by
    have h : ((K' ∪ J).card : ℝ) ≤ K'.card + J.card := by exact_mod_cast card_union_le _ _
    have h' : (K'.card : ℝ) ≤ K.card := by exact_mod_cast hcardK'
    linarith
  set c := ((K.card + (p - 1 : ℕ) * ∑ I, (rc I : ℝ)) * B + B')
  have hc : 0 ≤ c := add_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (mul_nonneg
    (Nat.cast_nonneg _) (sum_nonneg fun I _ => Nat.cast_nonneg _))) hB) hB'
  set D : ℝ := ((Fintype.card ι - 1 : ℕ) : ℝ)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  calc ∫ ω₀, |(∫ ρ, F' ρ * w ω₀ ρ ∂μρ) / ∫ ρ, F ρ * w ω₀ ρ ∂μρ| ∂P
      ≤ ∫ ω₀, (∑ v ∈ J, |(∫ ρ, Fv v ρ * w ω₀ ρ ∂μρ) / ∫ ρ, F ρ * w ω₀ ρ ∂μρ|) / 2 ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          ((integrable_finsetSum _ hratioint).div_const 2) (ae_of_all _ hsplit)
    _ = (∑ v ∈ J, ∫ ω₀, |(∫ ρ, Fv v ρ * w ω₀ ρ ∂μρ) / ∫ ρ, F ρ * w ω₀ ρ ∂μρ| ∂P) / 2 := by
        rw [integral_div, integral_finsetSum _ hratioint]
    _ ≤ (∑ v ∈ J, c * (4 * Q * Sv v * exp (4 * s)) / D) / 2 :=
        div_le_div_of_nonneg_right (sum_le_sum fun v hv => (hIH v hv).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (add_le_add (mul_le_mul_of_nonneg_right hcardKJ hB) le_rfl) (hQv0 v)) hD))
          two_pos.le
    _ = c * 4 * Q * exp (4 * s) / D * (∑ v ∈ J, Sv v) / 2 := by
        rw [Finset.mul_sum J (fun v => Sv v) (c * 4 * Q * exp (4 * s) / D)]
        congr 1
        exact sum_congr rfl fun v _ => by ring
    _ ≤ c * 4 * Q * exp (4 * s) / D * ((p - 1 : ℕ) * s) / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsumS (div_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg hc (by norm_num)) hQ) (exp_pos _).le) hD))
          two_pos.le
    _ = _ := by ring

/-- Sums over the clauses meeting `A` of a function vanishing on the clauses avoiding `A`. -/
theorem sum_dite_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} (A : Finset ι)
    (φ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A} → ℝ) :
    ∑ I, (if h : Disjoint I.1 A then 0 else φ ⟨I, h⟩) = ∑ C, φ C := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun I : {I : Finset ι // I.card = p} =>
    Disjoint I.1 A), sum_eq_zero fun I _ => dite_eq_left I.2, zero_add]
  exact sum_congr rfl fun C _ => dite_eq_right C.2

/-- **Proposition 6.2.6, for a fixed disorder of the clauses through `i`.** On Talagrand's rare
event `Ω` (some cavity term meets another site of `K`) the inner expectation is at most `Q`; off
it, it is bounded through Property `C` for the cavity system
(`integral_abs_cavity_ratio_le_of_propertyC`). The bound is written in the form of the compound
Poisson functional `lintegral_ofReal_affine_mul_prod_mul_sum_pi_poisson_infinitePi`. -/
theorem integral_abs_cavity_ratio_le_indicator_add (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (ν : Measure T) [IsProbabilityMeasure ν] (η : Measure X) [IsProbabilityMeasure η]
    {γ₀ B B' : ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B') {ι : Type u} [Fintype ι] [LinearOrder ι]
    {κ : Type v} [Fintype κ] [DecidableEq κ]
    (hC : DilutedPropertyC.{u, v} p θ ν η (Fintype.card ι - 1) γ₀ B B')
    (lam : ℝ≥0) (hlam : (lam : ℝ) * (Fintype.card ι - 1 - 1).choose (p - 1) ≤ γ₀)
    (K : Finset ι) (i : ι) (a b : κ) {f f' : (ι → κ → X) → ℝ} {Q M : ℝ} (hQ : 0 ≤ Q)
    (hfm : Measurable f) (hfb : ∀ σ, f σ ≤ M) (hf0 : ∀ σ, 0 ≤ f σ) (hf'm : Measurable f')
    (hfK : ∀ σ σ', (∀ j ∈ K, σ j = σ' j) → f σ = f σ')
    (hf'K : ∀ σ σ', (∀ j ∈ K, σ j = σ' j) → f' σ = f' σ')
    (hf'i : ∀ σ, f' (Function.update σ i (σ i ∘ Equiv.swap a b)) = -f' σ)
    (hf' : ∀ σ, |f' σ| ≤ Q * f σ) (t₀ : ℕ → T)
    (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 {i}} → ℕ × (ℕ → T)) :
    ∫ ω₀, |(∫ ρ, (∫ τ, f' ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X)
            (· ∉ ({i} : Finset ι))).symm (ρ, τ)) * exp (∑ l, dilutedEnergy p θ
              (fun I => if h : Disjoint I.1 {i} then 0 else (ω₁ ⟨I, h⟩).1)
              (fun I => if h : Disjoint I.1 {i} then t₀ else (ω₁ ⟨I, h⟩).2) fun j =>
                (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X)
                  (· ∉ ({i} : Finset ι))).symm (ρ, τ) j l)
            ∂Measure.pi fun _ : {j // ¬ j ∉ ({i} : Finset ι)} => Measure.pi fun _ : κ => η) *
          exp (∑ l, dilutedEnergy p θ (fun J => (ω₀ J).1) (fun J => (ω₀ J).2) fun j => ρ j l)
          ∂Measure.pi fun _ : {j // j ∉ ({i} : Finset ι)} => Measure.pi fun _ : κ => η) /
        ∫ ρ, (∫ τ, f ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X)
            (· ∉ ({i} : Finset ι))).symm (ρ, τ)) * exp (∑ l, dilutedEnergy p θ
              (fun I => if h : Disjoint I.1 {i} then 0 else (ω₁ ⟨I, h⟩).1)
              (fun I => if h : Disjoint I.1 {i} then t₀ else (ω₁ ⟨I, h⟩).2) fun j =>
                (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => κ → X)
                  (· ∉ ({i} : Finset ι))).symm (ρ, τ) j l)
            ∂Measure.pi fun _ : {j // ¬ j ∉ ({i} : Finset ι)} => Measure.pi fun _ : κ => η) *
          exp (∑ l, dilutedEnergy p θ (fun J => (ω₀ J).1) (fun J => (ω₀ J).2) fun j => ρ j l)
          ∂Measure.pi fun _ : {j // j ∉ ({i} : Finset ι)} => Measure.pi fun _ : κ => η|
      ∂Measure.pi (fun _ : {J : Finset {j // j ∉ ({i} : Finset ι)} // J.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
      {ω | ∃ C, (ω C).1 ≠ 0 ∧ ¬ Disjoint (C.1.1.erase i) K}.indicator (fun _ => Q) ω₁ +
        2 * Q * (p - 1 : ℕ) / (Fintype.card ι - 1 : ℕ) *
          ((K.card * B + B' + (p - 1 : ℕ) * B * ∑ C, (ω₁ C).1) *
            (∏ C, ∏ k ∈ range (ω₁ C).1, exp (4 * Sθ ((ω₁ C).2 k))) *
            ∑ C, ∑ k ∈ range (ω₁ C).1, Sθ ((ω₁ C).2 k)) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure η
  have hθm' : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => Classical.arbitrary X)
  have hfabs : ∀ σ, |f σ| ≤ M := fun σ => by rw [abs_of_nonneg (hf0 σ)]; exact hfb σ
  have hf'b : ∀ σ, |f' σ| ≤ Q * M := fun σ =>
    (hf' σ).trans (mul_le_mul_of_nonneg_left (hfb σ) hQ)
  have hbound : 0 ≤ 2 * Q * (p - 1 : ℕ) / (Fintype.card ι - 1 : ℕ) *
      ((K.card * B + B' + (p - 1 : ℕ) * B * ∑ C, (ω₁ C).1) *
        (∏ C, ∏ k ∈ range (ω₁ C).1, exp (4 * Sθ ((ω₁ C).2 k))) *
        ∑ C, ∑ k ∈ range (ω₁ C).1, Sθ ((ω₁ C).2 k)) := by
    have h1 : 0 ≤ ∑ C, ∑ k ∈ range (ω₁ C).1, Sθ ((ω₁ C).2 k) :=
      sum_nonneg fun C _ => sum_nonneg fun k _ => hS0 _
    have h2 : 0 ≤ ∏ C, ∏ k ∈ range (ω₁ C).1, exp (4 * Sθ ((ω₁ C).2 k)) :=
      prod_nonneg fun C _ => prod_nonneg fun k _ => (exp_pos _).le
    have h3 : (0 : ℝ) ≤ ∑ C, ((ω₁ C).1 : ℝ) := sum_nonneg fun C _ => Nat.cast_nonneg _
    positivity
  by_cases hΩ : ∃ C, (ω₁ C).1 ≠ 0 ∧ ¬ Disjoint (C.1.1.erase i) K
  · -- the crude bound (6.23)
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hΩ, ↓reduceIte]
    refine le_add_of_le_of_nonneg ?_ hbound
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const Q)
      (ae_of_all _ fun ω₀ => ?_)).trans (by simp)
    simp only
    rw [← integral_mul_exp_dilutedEnergy_glue_eq_cavity p hθm' hθ η {i} t₀ ω₀ ω₁ hf'm hf'b,
      ← integral_mul_exp_dilutedEnergy_glue_eq_cavity p hθm' hθ η {i} t₀ ω₀ ω₁ hfm hfabs]
    exact abs_gibbs_ratio_le p hθm' hθ _ _ _ hQ hfm hfabs hf'
  · -- off the rare event: Property `C` for the cavity system
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hΩ, ↓reduceIte, zero_add]
    have hrc : ∀ I, (if h : Disjoint I.1 {i} then 0 else (ω₁ ⟨I, h⟩).1) ≠ 0 →
        i ∈ I.1 ∧ Disjoint (I.1.erase i) K := fun I hI => by
      by_cases h : Disjoint I.1 {i}
      · simp [h] at hI
      · rw [dite_eq_right h] at hI
        refine ⟨by simpa [disjoint_singleton_right] using h, ?_⟩
        by_contra hK
        exact hΩ ⟨⟨I, h⟩, hI, hK⟩
    refine (integral_abs_cavity_ratio_le_of_propertyC p hθm hθ ν η hB hB' hC lam hlam K i a b hQ
      hfm hfb hf0 hf'm hfK hf'K hf'i hf' _ _ hrc).trans_eq ?_
    have hR : ∑ I, (((if h : Disjoint I.1 {i} then 0 else (ω₁ ⟨I, h⟩).1 : ℕ)) : ℝ) =
        ∑ C, ((ω₁ C).1 : ℝ) := by
      rw [← sum_dite_disjoint {i}]
      exact sum_congr rfl fun I _ => by split_ifs <;> simp
    have hS : ∑ I, ∑ k ∈ range (if h : Disjoint I.1 {i} then 0 else (ω₁ ⟨I, h⟩).1),
        Sθ ((if h : Disjoint I.1 {i} then t₀ else (ω₁ ⟨I, h⟩).2) k) =
        ∑ C, ∑ k ∈ range (ω₁ C).1, Sθ ((ω₁ C).2 k) := by
      rw [← sum_dite_disjoint {i}]
      exact sum_congr rfl fun I _ => by split_ifs <;> simp
    have hE : exp (4 * ∑ C, ∑ k ∈ range (ω₁ C).1, Sθ ((ω₁ C).2 k)) =
        ∏ C, ∏ k ∈ range (ω₁ C).1, exp (4 * Sθ ((ω₁ C).2 k)) := by
      rw [mul_sum, exp_sum]
      simp_rw [mul_sum, exp_sum]
    rw [hR, hS, hE]
    push_cast
    ring

/-- **Proposition 6.2.6** (Talagrand (6.39), sharpened). Assume Property `C(N - 1, γ₀, B, B*)`,
`N ≥ 2`, and `γ = λ binom(N - 1, p - 1) ≤ γ₀` (any upper bound `γ` of the mean number of terms
through a site may be used). For `f`, `f'` as in Definition 6.2.1, depending on the sites of `K`,

`E |⟨f'⟩ / ⟨f⟩| ≤ Q (p - 1) / (N - 1) · (|K| γ + 2 c γ U e^{γ (V - 1)})`,
`c = |K| B + B* + (p - 1) B (1 + γ V)`,

with `U = E S e^{4S}` and `V = E e^{4S}`. Compared with (6.39), the term `p γ²` coming from the
book's second rare event `Ω₂` is absent; the closed form
`E r² V^{r - 1} = γ (1 + γ V) e^{γ (V - 1)}` is evaluated; and `e^{γ (V - 1)} ≤ e^{4D}` is left to
the induction (Theorem 6.2.2). -/
theorem integral_abs_gibbs_ratio_le_of_propertyC (p : ℕ) {θ : T → (Fin p → X) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hSm : Measurable Sθ)
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν]
    (hU : Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν) (η : Measure X)
    [IsProbabilityMeasure η] {γ₀ B B' : ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B') {ι : Type u} [Fintype ι]
    [LinearOrder ι] (hN : 2 ≤ Fintype.card ι) {κ : Type v} [Fintype κ] [DecidableEq κ]
    (hC : DilutedPropertyC.{u, v} p θ ν η (Fintype.card ι - 1) γ₀ B B')
    (lam : ℝ≥0) {γ : ℝ} (hγ : (lam : ℝ) * (Fintype.card ι - 1).choose (p - 1) ≤ γ)
    (hγ₀ : γ ≤ γ₀) (K : Finset ι) (i : ι) (a b : κ) {f f' : (ι → κ → X) → ℝ} {Q M : ℝ}
    (hQ : 0 ≤ Q) (hfm : Measurable f) (hfb : ∀ σ, f σ ≤ M) (hf0 : ∀ σ, 0 ≤ f σ)
    (hf'm : Measurable f') (hfK : ∀ σ σ', (∀ j ∈ K, σ j = σ' j) → f σ = f σ')
    (hf'K : ∀ σ σ', (∀ j ∈ K, σ j = σ' j) → f' σ = f' σ')
    (hf'i : ∀ σ, f' (Function.update σ i (σ i ∘ Equiv.swap a b)) = -f' σ)
    (hf' : ∀ σ, |f' σ| ≤ Q * f σ) :
    ∫ ω, |(∫ σ, f' σ * exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
          fun j => σ j l) ∂Measure.pi fun _ : ι => Measure.pi fun _ : κ => η) /
        ∫ σ, f σ * exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
          fun j => σ j l) ∂Measure.pi fun _ : ι => Measure.pi fun _ : κ => η|
      ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
      Q * (p - 1 : ℕ) / (Fintype.card ι - 1 : ℕ) * (K.card * γ +
        2 * (K.card * B + B' + (p - 1 : ℕ) * B * (1 + γ * ∫ t, exp (4 * Sθ t) ∂ν)) * γ *
          (∫ t, Sθ t * exp (4 * Sθ t) ∂ν) * exp (γ * ((∫ t, exp (4 * Sθ t) ∂ν) - 1))) := by
  have : Nonempty T := nonempty_of_isProbabilityMeasure ν
  have : Nonempty X := nonempty_of_isProbabilityMeasure η
  have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => Classical.arbitrary X)
  have hfabs : ∀ σ, |f σ| ≤ M := fun σ => by rw [abs_of_nonneg (hf0 σ)]; exact hfb σ
  have hγ0 : 0 ≤ γ := le_trans (by positivity) hγ
  have hhm : Measurable fun t => exp (4 * Sθ t) := measurable_exp.comp (hSm.const_mul 4)
  have hVi := integrable_exp_four_mul hSm hS0 hU
  have hUi : Integrable (fun t => exp (4 * Sθ t) * Sθ t) ν := by
    simp_rw [mul_comm (exp _)]; exact hU
  set U := ∫ t, Sθ t * exp (4 * Sθ t) ∂ν with hUdef
  set V := ∫ t, exp (4 * Sθ t) ∂ν with hVdef
  have hUU : ∫ t, exp (4 * Sθ t) * Sθ t ∂ν = U :=
    integral_congr_ae (ae_of_all _ fun t => mul_comm _ _)
  have hU0 : 0 ≤ U := integral_nonneg fun t => mul_nonneg (hS0 t) (exp_pos _).le
  have hV1 : 1 ≤ V := one_le_integral_exp_four_mul hS0 hVi
  have hlam' : (lam : ℝ) * (Fintype.card ι - 1 - 1).choose (p - 1) ≤ γ₀ :=
    le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_choose _ (Nat.sub_le _ _))
      lam.2) (hγ.trans hγ₀)
  have hpt := integral_abs_cavity_ratio_le_indicator_add p hθm hθ ν η hB hB' hC lam hlam' K i a b hQ
    hfm hfb hf0 hf'm hfK hf'K hf'i hf' (fun _ => Classical.arbitrary T)
  set D : ℝ := ((Fintype.card ι - 1 : ℕ) : ℝ) with hDdef
  have hD : 0 < D := Nat.cast_pos.2 (by omega)
  set q : ℝ := ((p - 1 : ℕ) : ℝ)
  have hq : 0 ≤ q := Nat.cast_nonneg _
  rw [integral_abs_gibbs_ratio_eq_cavity p hθm hθ ν η lam {i} (fun _ => Classical.arbitrary T) hQ
    hfm hf'm hfabs hf']
  set Pm := Measure.pi (fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 {i}} =>
    (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))
  set Ω₁ := {ω : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 {i}} → ℕ × (ℕ → T) |
    ∃ C, (ω C).1 ≠ 0 ∧ ¬ Disjoint (C.1.1.erase i) K}
  have hΩm : MeasurableSet Ω₁ := by
    have h : Ω₁ = ⋃ C ∈ (univ.filter fun C : {I : {I : Finset ι // I.card = p} //
        ¬ Disjoint I.1 {i}} => ¬ Disjoint (C.1.1.erase i) K), {ω | (ω C).1 ≠ 0} := by
      ext ω; simp [Ω₁, and_comm]
    rw [h]
    exact Finset.measurableSet_biUnion _ fun C _ =>
      (measurable_fst.comp (measurable_pi_apply C)) (measurableSet_singleton 0).compl
  obtain ⟨Xf, hXf⟩ : ∃ Xf : ({I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 {i}} →
      ℕ × (ℕ → T)) → ℝ, ∀ ω, Xf ω = (K.card * B + B' + q * B * ∑ C, (ω C).1) *
        (∏ C, ∏ k ∈ range (ω C).1, exp (4 * Sθ ((ω C).2 k))) *
        ∑ C, ∑ k ∈ range (ω C).1, Sθ ((ω C).2 k) := ⟨_, fun _ => rfl⟩
  have hX0 : ∀ ω, 0 ≤ Xf ω := fun ω => by
    rw [hXf]
    have h1 : 0 ≤ ∑ C, ∑ k ∈ range (ω C).1, Sθ ((ω C).2 k) :=
      sum_nonneg fun C _ => sum_nonneg fun k _ => hS0 _
    have h2 : 0 ≤ ∏ C, ∏ k ∈ range (ω C).1, exp (4 * Sθ ((ω C).2 k)) :=
      prod_nonneg fun C _ => prod_nonneg fun k _ => (exp_pos _).le
    positivity
  simp only [← hXf] at hpt
  set c₀ := 2 * Q * q / D
  have hc₀ : 0 ≤ c₀ := by positivity
  -- the compound Poisson expectation
  have hcomp := lintegral_ofReal_affine_mul_prod_mul_sum_pi_poisson_infinitePi ν
    (fun _ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 {i}} => lam)
    (a := K.card * B + B') (b := q * B) (by positivity) (by positivity) hSm hhm hS0
    (fun _ => (exp_pos _).le) hVi hUi
  simp only [← hXf, hUU] at hcomp
  set Λ : ℝ := ((∑ _C : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 {i}}, lam : ℝ≥0) : ℝ)
  have hΛ : Λ ≤ γ := by
    refine le_trans ?_ hγ
    have hcard : Fintype.card {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 {i}} =
        #{I : {I : Finset ι // I.card = p} | ({i} : Finset ι) ⊆ I.1} := by
      rw [Fintype.card_subtype]
      congr 1; ext I; simp [disjoint_singleton_right]
    have h := card_filter_subset_clause_le p ({i} : Finset ι)
    rw [card_singleton, ← hcard] at h
    have h' : (Fintype.card {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 {i}} : ℝ) ≤
        ((Fintype.card ι - 1).choose (p - 1) : ℕ) := by exact_mod_cast h
    simp only [Λ, NNReal.coe_sum, sum_const, card_univ, nsmul_eq_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h' lam.2
  have hΛ0 : 0 ≤ Λ := NNReal.coe_nonneg _
  -- the rare event
  have hP : Pm Ω₁ ≤ ENNReal.ofReal (K.card * q * γ / D) := by
    have h := measure_exists_clause_ne_zero_not_disjoint_le p ν lam i K
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)]
    have h' := ENNReal.toReal_mono (by finiteness) h
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal] at h'
    rw [le_div_iff₀ hD]
    have hK : ((K.erase i).card : ℝ) ≤ K.card := by exact_mod_cast card_erase_le
    calc (Pm Ω₁).toReal * D = D * (Pm Ω₁).toReal := mul_comm _ _
      _ ≤ lam * ((K.erase i).card * ((p - 1 : ℕ) * (Fintype.card ι - 1).choose (p - 1)) : ℕ) :=
          h'
      _ = (K.erase i).card * q * ((lam : ℝ) * (Fintype.card ι - 1).choose (p - 1)) := by
          push_cast; ring
      _ ≤ K.card * q * γ := mul_le_mul (mul_le_mul_of_nonneg_right hK hq) hγ (by positivity)
          (by positivity)
  have hmono : (K.card * B + B' + q * B * (1 + Λ * V)) * Λ * U * exp (Λ * (V - 1)) ≤
      (K.card * B + B' + q * B * (1 + γ * V)) * γ * U * exp (γ * (V - 1)) := by
    have hV0 : 0 ≤ V := by linarith
    have hV1' : 0 ≤ V - 1 := by linarith
    have h1 : K.card * B + B' + q * B * (1 + Λ * V) ≤ K.card * B + B' + q * B * (1 + γ * V) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hΛ hV0)) (mul_nonneg hq hB))
    have h0 : 0 ≤ K.card * B + B' + q * B * (1 + Λ * V) := by positivity
    exact mul_le_mul (mul_le_mul (mul_le_mul h1 hΛ hΛ0 (h0.trans h1)) le_rfl hU0
      (mul_nonneg (h0.trans h1) hγ0)) (exp_le_exp.2 (mul_le_mul_of_nonneg_right hΛ hV1'))
      (exp_pos _).le (mul_nonneg (mul_nonneg (h0.trans h1) hγ0) hU0)
  have htarget : 0 ≤ Q * q / D * (K.card * γ + 2 * (K.card * B + B' + q * B * (1 + γ * V)) *
      γ * U * exp (γ * (V - 1))) := by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff htarget]
  refine ofReal_integral_le_lintegral_ofReal.trans ?_
  calc _ ≤ ∫⁻ ω₁, (Ω₁.indicator (fun _ => ENNReal.ofReal Q) ω₁ +
        ENNReal.ofReal c₀ * ENNReal.ofReal (Xf ω₁)) ∂Pm := by
        refine lintegral_mono fun ω₁ => (ENNReal.ofReal_le_ofReal (hpt ω₁)).trans_eq ?_
        rw [ENNReal.ofReal_add (Set.indicator_nonneg (fun _ _ => hQ) ω₁)
          (mul_nonneg hc₀ (hX0 ω₁)), ENNReal.ofReal_mul hc₀]
        congr 1
        rw [Set.indicator_apply, Set.indicator_apply]
        split_ifs <;> simp
    _ = ENNReal.ofReal Q * Pm Ω₁ + ENNReal.ofReal c₀ *
        ENNReal.ofReal ((K.card * B + B' + q * B * (1 + Λ * V)) * Λ * U * exp (Λ * (V - 1))) := by
        rw [lintegral_add_left (measurable_const.indicator hΩm), lintegral_indicator_const hΩm,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hcomp]
    _ ≤ ENNReal.ofReal Q * ENNReal.ofReal (K.card * q * γ / D) + ENNReal.ofReal c₀ *
        ENNReal.ofReal ((K.card * B + B' + q * B * (1 + γ * V)) * γ * U * exp (γ * (V - 1))) :=
        add_le_add (mul_le_mul_of_nonneg_left hP zero_le)
          (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hmono) zero_le)
    _ = _ := by
        rw [← ENNReal.ofReal_mul hQ, ← ENNReal.ofReal_mul hc₀, ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        congr 1
        simp only [c₀]
        field_simp

end Induction

end SpinGlasses

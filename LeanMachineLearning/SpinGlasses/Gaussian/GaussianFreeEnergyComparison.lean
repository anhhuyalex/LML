/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SinCosEndpoint
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianVector
public import LeanMachineLearning.SpinGlasses.Gaussian.GaussianInterpolationReplica

/-!
# Comparison of the free energies of two Gaussian fields

Let `X` and `Y` be centered, jointly Gaussian, uncorrelated fields on a finite set, with
covariances `A` and `B`, and let `h` be a bias.  The free energy `𝔼 log ∑ₐ exp (· + h)` of
`cos s X + sin s Y` has derivative `sin s cos s 𝔼 ⟨(B - A)(σ¹, σ¹) - (B - A)(σ¹, σ²)⟩_s`, so an
upper bound on the bracket bounds the difference of the two free energies.  The bound may hold at
every pair of configurations or only on average over the interpolating Gibbs measures; the second
form is what Guerra's bound needs, where the bracket is at most a multiple of the negative part
of the overlap.

## Main declarations

* `SpinGlasses.integral_log_sum_exp_sub_le_of_forall_integral_le`: the comparison when the bracket
  is at most `e(σ¹, σ²)` and the average of `e` is at most `δ` along the path.  The bias may be
  random, independent of the two fields.
* `SpinGlasses.integral_log_sum_exp_sub_le_half_of_covariance`: the case of a constant bound `δ`.
* `SpinGlasses.integral_log_sum_exp_le_of_covariance_le`: the case `δ = 0`, the smooth form of
  Slepian's inequality used by the Guerra–Toninelli theorem.
* `SpinGlasses.integral_log_sum_exp_add_le_of_covariance_le`: its superadditive form, comparing a
  field on `α × β` with the independent sum of fields on `α` and on `β`.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], §1.2, §3.5.
* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, §1.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

section Comparison

variable {α Ω Ω₀ : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {mΩ : MeasurableSpace Ω} [MeasurableSpace Ω₀] {P : Measure Ω} {P₀ : Measure Ω₀}
  [IsProbabilityMeasure P₀] {X Y : α → Ω → ℝ} {δ : ℝ}

/-- **Comparison of two free energies with an error term.**  Let `(X, Y)` be a centered jointly
Gaussian pair of fields on a finite set with `𝔼 X(a) Y(b) = 0`, and let `B η` be a random bias
independent of them.  Suppose that
`(𝔼 Y(a)² - 𝔼 X(a)²) - (𝔼 Y(a) Y(b) - 𝔼 X(a) X(b)) ≤ e a b`
and that the average of `e(σ¹, σ²)` over two replicas from the Gibbs measure of
`cos s X + sin s Y + B` is at most `δ` for every `s ∈ [0, π/2]`.  Then
`𝔼 log ∑ₐ exp (Y(a) + B(a)) ≤ 𝔼 log ∑ₐ exp (X(a) + B(a)) + δ / 2`. -/
theorem integral_log_sum_exp_sub_le_of_forall_integral_le
    (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P)
    (hX : ∀ a, ∫ ω, X a ω ∂P = 0) (hY : ∀ a, ∫ ω, Y a ω ∂P = 0)
    (h0 : ∀ a b, ∫ ω, X a ω * Y b ω ∂P = 0) {B : Ω₀ → α → ℝ}
    (hB : ∀ a, Integrable (fun η => B η a) P₀) {e : α → α → ℝ}
    (he : ∀ a b, (∫ ω, Y a ω * Y a ω ∂P - ∫ ω, X a ω * X a ω ∂P) -
      (∫ ω, Y a ω * Y b ω ∂P - ∫ ω, X a ω * X b ω ∂P) ≤ e a b)
    (hδ : ∀ s ∈ Set.Icc 0 (Real.pi / 2), ∫ x, ∫ σ, e (σ 0) (σ 1) ∂(Measure.pi fun _ : Fin 2 =>
      Measure.count.tilted fun a => Real.cos s * X a x.2 + Real.sin s * Y a x.2 + B x.1 a)
        ∂(P₀.prod P) ≤ δ) :
    ∫ x, Real.log (∑ a, Real.exp (Y a x.2 + B x.1 a)) ∂(P₀.prod P) -
      ∫ x, Real.log (∑ a, Real.exp (X a x.2 + B x.1 a)) ∂(P₀.prod P) ≤ δ / 2 := by
  have := hXY.isProbabilityMeasure
  let d : α → α → ℝ := fun a b => (∫ ω, Y a ω * Y a ω ∂P - ∫ ω, X a ω * X a ω ∂P) -
    (∫ ω, Y a ω * Y b ω ∂P - ∫ ω, X a ω * X b ω ∂P)
  let E : ℝ → Ω₀ × Ω → α → ℝ := fun s x a =>
    Real.cos s * X a x.2 + Real.sin s * Y a x.2 + B x.1 a
  have hE (s : ℝ) (a : α) : Integrable (fun x => E s x a) (P₀.prod P) :=
    (((hXY.eval (Sum.inl a)).integrable.comp_snd P₀).const_mul _).add
      (((hXY.eval (Sum.inr a)).integrable.comp_snd P₀).const_mul _) |>.add ((hB a).comp_fst P)
  have hI (s : ℝ) (f : α → α → ℝ) : Integrable (fun x => ∫ σ, f (σ 0) (σ 1)
      ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (E s x))) (P₀.prod P) := by
    obtain ⟨M, hM⟩ : ∃ M, ∀ σ : Fin 2 → α, |f (σ 0) (σ 1)| ≤ M :=
      (Set.finite_range fun σ : Fin 2 → α => |f (σ 0) (σ 1)|).bddAbove.imp fun _ h σ => h ⟨σ, rfl⟩
    exact (memLp_integral_pi_count_tilted_of_bound 1 _ (fun a => (hE s a).aemeasurable)
      (fun _ (σ : Fin 2 → α) => f (σ 0) (σ 1))
      (fun _ => aemeasurable_const) M (ae_of_all _ fun _ => hM)).integrable le_rfl
  have key := Real.sub_le_half_of_deriv_le (K := δ)
    (fun s => hasDerivAt_integral_conditional_log_sum_exp_trig P₀ hXY hX hY h0 B hB s)
    fun s hs => by
      have hsc : 0 ≤ Real.sin s * Real.cos s := mul_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (hs.2.trans (by linarith [Real.pi_pos])))
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩)
      have hd : ∀ x, ∫ p : α × α, d p.1 p.2 ∂((Measure.count.tilted (E s x)).prod
          (Measure.count.tilted (E s x))) = ∫ σ, d (σ 0) (σ 1)
            ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (E s x)) := fun x =>
        ((measurePreserving_finTwoArrow _).integral_comp' fun p : α × α => d p.1 p.2).symm
      calc _ = Real.sin s * Real.cos s * ∫ x, ∫ σ, d (σ 0) (σ 1)
            ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (E s x)) ∂(P₀.prod P) := by
            rw [integral_prod _ (hI s d)]
            simp_rw [← hd, integral_const_mul]
            rfl
        _ ≤ Real.sin s * Real.cos s * δ := by
            refine mul_le_mul_of_nonneg_left (le_trans ?_ (hδ s hs)) hsc
            exact integral_mono (hI s d) (hI s e) fun x =>
              integral_mono Integrable.of_finite Integrable.of_finite fun σ => he _ _
        _ = δ * (Real.sin s * Real.cos s) := mul_comm _ _
  have hY' := integrable_log_sum_exp (hE (Real.pi / 2))
  have hX' := integrable_log_sum_exp (hE 0)
  simp only [E, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_zero, Real.cos_zero,
    zero_mul, one_mul, zero_add, add_zero] at key hX' hY'
  rwa [integral_prod _ hX', integral_prod _ hY']

/-- **Comparison of two free energies with a constant error.**  If the bracket
`(𝔼 Y(a)² - 𝔼 X(a)²) - (𝔼 Y(a) Y(b) - 𝔼 X(a) X(b))` is at most `δ` for all `a, b`, then the free
energy of `Y` exceeds that of `X` by at most `δ / 2`, for every bias `h`. -/
theorem integral_log_sum_exp_sub_le_half_of_covariance
    {α : Type*} [Fintype α] [Nonempty α] {X Y : α → Ω → ℝ}
    (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P)
    (hX : ∀ a, ∫ ω, X a ω ∂P = 0) (hY : ∀ a, ∫ ω, Y a ω ∂P = 0)
    (h0 : ∀ a b, ∫ ω, X a ω * Y b ω ∂P = 0)
    (hδ : ∀ a b, (∫ ω, Y a ω * Y a ω ∂P - ∫ ω, X a ω * X a ω ∂P) -
      (∫ ω, Y a ω * Y b ω ∂P - ∫ ω, X a ω * X b ω ∂P) ≤ δ) (h : α → ℝ) :
    ∫ ω, Real.log (∑ a, Real.exp (Y a ω + h a)) ∂P -
      ∫ ω, Real.log (∑ a, Real.exp (X a ω + h a)) ∂P ≤ δ / 2 := by
  let _ : MeasurableSpace α := ⊤
  have := hXY.isProbabilityMeasure
  have key := integral_log_sum_exp_sub_le_of_forall_integral_le (P₀ := Measure.dirac ()) (δ := δ)
    hXY hX hY h0 (B := fun _ => h) (fun _ => integrable_const _) hδ fun s _ => by simp
  rwa [integral_fun_snd fun ω => Real.log (∑ a, Real.exp (Y a ω + h a)),
    integral_fun_snd fun ω => Real.log (∑ a, Real.exp (X a ω + h a)), probReal_univ, one_smul,
    one_smul] at key

/-- **Gaussian comparison for the free energy** (the smooth form of Slepian's inequality).
Let `(X, Y)` be a centered jointly Gaussian pair of fields on a finite set with `𝔼 X(a) Y(b) = 0`,
equal variances `𝔼 X(a)² = 𝔼 Y(a)²` and `𝔼 X(a) X(b) ≤ 𝔼 Y(a) Y(b)`.  Then for every bias `h`,
`𝔼 log ∑ₐ exp (Y(a) + h(a)) ≤ 𝔼 log ∑ₐ exp (X(a) + h(a))`. -/
theorem integral_log_sum_exp_le_of_covariance_le {κ : Type*} [Fintype κ] [Nonempty κ]
    {X Y : κ → Ω → ℝ} (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P)
    (hX : ∀ a, ∫ ω, X a ω ∂P = 0) (hY : ∀ a, ∫ ω, Y a ω ∂P = 0)
    (h0 : ∀ a b, ∫ ω, X a ω * Y b ω ∂P = 0)
    (hdiag : ∀ a, ∫ ω, Y a ω * Y a ω ∂P = ∫ ω, X a ω * X a ω ∂P)
    (hle : ∀ a b, ∫ ω, X a ω * X b ω ∂P ≤ ∫ ω, Y a ω * Y b ω ∂P) (h : κ → ℝ) :
    ∫ ω, Real.log (∑ a, Real.exp (Y a ω + h a)) ∂P ≤
      ∫ ω, Real.log (∑ a, Real.exp (X a ω + h a)) ∂P := by
  have key := integral_log_sum_exp_sub_le_half_of_covariance hXY hX hY h0 (δ := 0)
    (fun a b => by linarith [hdiag a, hle a b]) h
  linarith

end Comparison

section Superadditivity

/-- **Superadditivity of the expected log-partition function from Gaussian comparison.**  Let `Y₁`
(indexed by `α`, on `(Ω₁, P₁)`) and `Y₂` (indexed by `β`, on `(Ω₂, P₂)`) be centered Gaussian
fields, and let `X` (indexed by `α × β`, on `(Ω, P)`) be a centered Gaussian field with the same
variances as the independent sum `Y₁(a) + Y₂(b)` and a smaller covariance:
`𝔼 X(p) X(q) ≤ 𝔼 Y₁(p₁) Y₁(q₁) + 𝔼 Y₂(p₂) Y₂(q₂)`.  Then
`𝔼 log ∑ₐ exp Y₁(a) + 𝔼 log ∑_b exp Y₂(b) ≤ 𝔼 log ∑_{(a, b)} exp X(a, b)`.
The proof realizes the three fields independently on `Ω × (Ω₁ × Ω₂)`, where
`log ∑_{(a, b)} exp (Y₁(a) + Y₂(b)) = log ∑ₐ exp Y₁(a) + log ∑_b exp Y₂(b)`, and applies the
Gaussian comparison `integral_log_sum_exp_le_of_covariance_le`. -/
theorem integral_log_sum_exp_add_le_of_covariance_le {α β Ω Ω₁ Ω₂ : Type*} [Fintype α]
    [Fintype β] [Nonempty α] [Nonempty β] [MeasurableSpace Ω] [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P : Measure Ω} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X : α × β → Ω → ℝ} {Y₁ : α → Ω₁ → ℝ} {Y₂ : β → Ω₂ → ℝ}
    (hX : HasGaussianLaw (fun ω p => X p ω) P) (hY₁ : HasGaussianLaw (fun ω a => Y₁ a ω) P₁)
    (hY₂ : HasGaussianLaw (fun ω b => Y₂ b ω) P₂) (hX0 : ∀ p, ∫ ω, X p ω ∂P = 0)
    (hY₁0 : ∀ a, ∫ ω, Y₁ a ω ∂P₁ = 0) (hY₂0 : ∀ b, ∫ ω, Y₂ b ω ∂P₂ = 0)
    (hdiag : ∀ p, ∫ ω, X p ω * X p ω ∂P =
      ∫ ω, Y₁ p.1 ω * Y₁ p.1 ω ∂P₁ + ∫ ω, Y₂ p.2 ω * Y₂ p.2 ω ∂P₂)
    (hle : ∀ p q, ∫ ω, X p ω * X q ω ∂P ≤
      ∫ ω, Y₁ p.1 ω * Y₁ q.1 ω ∂P₁ + ∫ ω, Y₂ p.2 ω * Y₂ q.2 ω ∂P₂) :
    ∫ ω, Real.log (∑ a, Real.exp (Y₁ a ω)) ∂P₁ + ∫ ω, Real.log (∑ b, Real.exp (Y₂ b ω)) ∂P₂ ≤
      ∫ ω, Real.log (∑ p, Real.exp (X p ω)) ∂P := by
  have := hX.isProbabilityMeasure
  have := hY₁.isProbabilityMeasure
  have := hY₂.isProbabilityMeasure
  -- the three fields, independent on the product space
  have hW := hX.prodMk_prod (hY₁.prodMk_prod hY₂)
  set μ : Measure (Ω × (Ω₁ × Ω₂)) := P.prod (P₁.prod P₂) with hμ
  have hfst : ∀ f : Ω → ℝ, ∫ ω, f ω.1 ∂μ = ∫ ω, f ω ∂P := fun f => by
    simp [hμ, integral_fun_fst]
  have hsnd1 : ∀ f : Ω₁ → ℝ, ∫ ω, f ω.2.1 ∂μ = ∫ ω, f ω ∂P₁ := fun f => by
    simpa [hμ, integral_fun_fst] using
      integral_fun_snd (μ := P) (ν := P₁.prod P₂) (fun w : Ω₁ × Ω₂ => f w.1)
  have hsnd2 : ∀ f : Ω₂ → ℝ, ∫ ω, f ω.2.2 ∂μ = ∫ ω, f ω ∂P₂ := fun f => by
    simpa [hμ, integral_fun_snd] using
      integral_fun_snd (μ := P) (ν := P₁.prod P₂) (fun w : Ω₁ × Ω₂ => f w.2)
  set X' : α × β → Ω × (Ω₁ × Ω₂) → ℝ := fun p ω => X p ω.1 with hX'
  set Y' : α × β → Ω × (Ω₁ × Ω₂) → ℝ := fun p ω => Y₁ p.1 ω.2.1 + Y₂ p.2 ω.2.2 with hY'
  set Y₁' : α × β → Ω × (Ω₁ × Ω₂) → ℝ := fun p ω => Y₁ p.1 ω.2.1 with hY₁'
  set Y₂' : α × β → Ω × (Ω₁ × Ω₂) → ℝ := fun p ω => Y₂ p.2 ω.2.2 with hY₂'
  have hXY : HasGaussianLaw (fun ω s => Sum.elim X' Y' s ω) μ := by
    let L : ((α × β → ℝ) × ((α → ℝ) × (β → ℝ))) →L[ℝ] ((α × β) ⊕ (α × β) → ℝ) :=
      ContinuousLinearMap.pi (Sum.elim
        (fun p => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α × β => ℝ) p).comp
          (ContinuousLinearMap.fst ℝ _ _))
        (fun p => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α => ℝ) p.1).comp
            ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) +
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : β => ℝ) p.2).comp
            ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))
    convert hW.map_fun L using 1
    ext ω (p | p) <;> simp [L, hX', hY']
  have hY12 : HasGaussianLaw (fun ω s => Sum.elim Y₁' Y₂' s ω) μ := by
    let L : ((α × β → ℝ) × ((α → ℝ) × (β → ℝ))) →L[ℝ] ((α × β) ⊕ (α × β) → ℝ) :=
      ContinuousLinearMap.pi (Sum.elim
        (fun p => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α => ℝ) p.1).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
        (fun p => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : β => ℝ) p.2).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))
    convert hW.map_fun L using 1
    ext ω (p | p) <;> simp [L, hY₁', hY₂']
  -- centering, independence and covariances on the product space
  have hX'0 : ∀ p, ∫ ω, X' p ω ∂μ = 0 := fun p => (hfst (X p)).trans (hX0 p)
  have hY'0 : ∀ p, ∫ ω, Y' p ω ∂μ = 0 := fun p => by
    rw [integral_add ((hY₁.eval p.1).integrable.comp_fst P₂ |>.comp_snd P)
      ((hY₂.eval p.2).integrable.comp_snd P₁ |>.comp_snd P), hsnd1 (Y₁ p.1), hsnd2 (Y₂ p.2),
      hY₁0, hY₂0, add_zero]
  have h0XY : ∀ p q, ∫ ω, X' p ω * Y' q ω ∂μ = 0 := fun p q => by
    rw [hμ, integral_prod_mul (μ := P) (ν := P₁.prod P₂) (X p)
      (fun w : Ω₁ × Ω₂ => Y₁ q.1 w.1 + Y₂ q.2 w.2), hX0, zero_mul]
  have h012 : ∀ p q, ∫ ω, Y₁' p ω * Y₂' q ω ∂μ = 0 := fun p q => by
    have h1 := integral_fun_snd (μ := P) (ν := P₁.prod P₂)
      (fun w : Ω₁ × Ω₂ => Y₁ p.1 w.1 * Y₂ q.2 w.2)
    have h2 := integral_prod_mul (μ := P₁) (ν := P₂) (Y₁ p.1) (Y₂ q.2)
    simp only [hμ, hY₁', hY₂']
    rw [h1]
    simp [h2, hY₁0]
  have hXX : ∀ p q, ∫ ω, X' p ω * X' q ω ∂μ = ∫ ω, X p ω * X q ω ∂P := fun p q =>
    hfst fun ω => X p ω * X q ω
  have hYY : ∀ p q, ∫ ω, Y' p ω * Y' q ω ∂μ =
      ∫ ω, Y₁ p.1 ω * Y₁ q.1 ω ∂P₁ + ∫ ω, Y₂ p.2 ω * Y₂ q.2 ω ∂P₂ := fun p q => by
    have := integral_lincomb_mul_lincomb (fun i => (hY12.eval i).memLp_two) h012 1 1 1 1 p q
    simp only [one_mul] at this
    rw [this, hsnd1 fun ω => Y₁ p.1 ω * Y₁ q.1 ω, hsnd2 fun ω => Y₂ p.2 ω * Y₂ q.2 ω]
  have key := integral_log_sum_exp_le_of_covariance_le hXY hX'0 hY'0 h0XY
    (fun p => by rw [hYY, hXX, hdiag]) (fun p q => by rw [hXX, hYY]; exact hle p q)
    (fun _ => (0 : ℝ))
  -- back to the three fields
  have hZ₁ : ∀ ω, 0 < ∑ a, Real.exp (Y₁ a ω) := fun ω =>
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hZ₂ : ∀ ω, 0 < ∑ b, Real.exp (Y₂ b ω) := fun ω =>
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hint₁ : Integrable (fun ω => Real.log (∑ a, Real.exp (Y₁ a ω))) P₁ :=
    integrable_log_sum_exp fun a => (hY₁.eval a).integrable
  have hint₂ : Integrable (fun ω => Real.log (∑ b, Real.exp (Y₂ b ω))) P₂ :=
    integrable_log_sum_exp fun b => (hY₂.eval b).integrable
  calc ∫ ω, Real.log (∑ a, Real.exp (Y₁ a ω)) ∂P₁ + ∫ ω, Real.log (∑ b, Real.exp (Y₂ b ω)) ∂P₂
      = ∫ ω, (Real.log (∑ a, Real.exp (Y₁ a ω.2.1)) +
          Real.log (∑ b, Real.exp (Y₂ b ω.2.2))) ∂μ := by
        rw [integral_add ((hint₁.comp_fst P₂).comp_snd P) ((hint₂.comp_snd P₁).comp_snd P),
          hsnd1 fun ω => Real.log (∑ a, Real.exp (Y₁ a ω)),
          hsnd2 fun ω => Real.log (∑ b, Real.exp (Y₂ b ω))]
    _ = ∫ ω, Real.log (∑ p, Real.exp (Y' p ω + (fun _ => (0 : ℝ)) p)) ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        simp only [add_zero, hY', Real.exp_add, Fintype.sum_prod_type, ← Finset.sum_mul_sum]
        rw [Real.log_mul (hZ₁ ω.2.1).ne' (hZ₂ ω.2.2).ne']
    _ ≤ ∫ ω, Real.log (∑ p, Real.exp (X' p ω + (fun _ => (0 : ℝ)) p)) ∂μ := key
    _ = ∫ ω, Real.log (∑ p, Real.exp (X p ω)) ∂P := by
        simpa only [add_zero, hX'] using hfst fun ω => Real.log (∑ p, Real.exp (X p ω))

end Superadditivity

end SpinGlasses
